import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s1199742 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106113677861009) (lf 14027399305) (lf 2039929)) (node (lf 43433863553039) (lf 12685025453) (lf 123709085556881) (lf 3162411)) (node (lf 7748434236364146507923) (lf 12416622741) (lf 9150562459341049888920) (lf 3375481)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 1117020816129196200) (lf 1687630))) (node (node (lf 13355835527) (lf 10847144912192706764806) (lf 14027432139) (lf 16443613405)) (node (lf 113810124955787) (lf 1071953480082833550) (lf 14832804051) (lf 3277117)) (node (lf 47832446984211) (lf 100617327796375) (lf 14967038159) (lf 1179664)) (node (lf 88521357615255) (lf 12953559197) (lf 1941709) (lf 136355548954736))) (node (node (lf 2885787659) (lf 3825541129) (lf 114912858300559) (lf 3227907)) (node (lf 79724190736521) (lf 106114751783057) (lf 135804116066455) (lf 3342667)) (node (lf 118209782210711) (lf 35737953443865) (lf 1013431976714764448) (lf 86871887822876)) (node (lf 53328528793629) (lf 1745101) (lf 62129454063665) (lf 53328528793629))) (node (node (lf 7453250302387237781643) (lf 11745468587) (lf 62128917192781) (lf 3244315)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 66526963769369) (lf 3514795)) (node (lf 1269787) (lf 106115288604825) (lf 9076870068535266394278) (lf 113261375242286)) (node (lf 53330676293649) (lf 1035945575865450695) (lf 811091) (lf 53330676293649)))) (node (node (node (lf 9799024774) (lf 7084274890716363292816) (lf 1663051) (lf 1693419988130136120)) (node (lf 43433863536647) (lf 15906218125) (lf 132505178546321) (lf 3359023)) (node (lf 99516339658901) (lf 9002857885867424759956) (lf 1567303803253391388) (lf 3187075)) (node (lf 121506572230797) (lf 12953559221) (lf 15906463915) (lf 1753174))) (node (node (lf 7305658333200028598407) (lf 127005875314855) (lf 14832771277) (lf 16376496348)) (node (lf 113811198697607) (lf 35737416622121) (lf 16443449557) (lf 3440961)) (node (lf 87421443301523) (lf 1107986675685277862) (lf 1843297) (lf 136349106503696)) (node (lf 87421577519247) (lf 35737953509409) (lf 132507057627309) (lf 87421577519247))) (node (node (lf 5033385995) (lf 12416524455) (lf 8191291231262545068174) (lf 3449251)) (node (lf 97316511015049) (lf 132503030833297) (lf 9076770979996205891734) (lf 3490127)) (node (lf 7896026205551422750854) (lf 106115288719541) (lf 1884387) (lf 136349911810076)) (node (lf 35736342749201) (lf 56630687899719) (lf 1657386792259289136) (lf 35736342749201))) (node (node (lf 42333143965709) (lf 11745452171) (lf 53331750363153) (lf 3440927)) (node (lf 1812127763) (lf 12148170899) (lf 136903762043081) (lf 3457383)) (node (lf 10671595675) (lf 9150449853405433594008) (lf 1908841) (lf 136351119769646)) (node (lf 88521357598865) (lf 5973286983) (lf 8121131061) (lf 88521357598865)))) (node (node (node (lf 2617434119) (lf 160532187676712) (lf 113263389532298) (lf 136905641238745)) (node (lf 113809185431691) (lf 11142049619144025096206) (lf 5839167571) (lf 3522863)) (node (lf 1237015) (lf 1396146674501828646) (lf 123709890863261) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 12685058205) (lf 1071986468854513834) (lf 136353804124246))) (node (node (lf 92918464454791) (lf 127005875298439) (lf 1695823) (lf 134156258083004)) (node (lf 7600842271574581174410) (lf 35737416572945) (lf 16443416725) (lf 3547567)) (node (lf 100615985504407) (lf 1515577) (lf 1585320401323032608) (lf 100065759117336)) (node (lf 999887088878043286) (lf 106115288670369) (lf 16175194319) (lf 999887088878043286))) (node (node (lf 11476770955) (lf 11879653513) (lf 8781650092016033906830) (lf 3383707)) (node (lf 114910844559501) (lf 132504104607889) (lf 53332287348821) (lf 3490135)) (node (lf 119307817394327) (lf 106115288719513) (lf 1612345848116297766) (lf 113260301500446)) (node (lf 35736342732825) (lf 12027736550504451858438) (lf 1085498367919587536) (lf 35736342732825))) (node (node (lf 112710479126669) (lf 4094009387) (lf 114912858316945) (lf 3178789)) (node (lf 10403094675) (lf 4094074931) (lf 123709622493337) (lf 3285391)) (node (lf 10671579275) (lf 12685041835) (lf 132506789404873) (lf 136351656640566)) (node (lf 123705863954577) (lf 5973286921) (lf 136355885252788) (lf 123705863954577)))) (node (node (node (lf 11208302727) (lf 12081004712) (lf 7315529805) (lf 1121531563521933496)) (node (lf 96217938927759) (lf 1360112928808026126) (lf 6241820755) (lf 3473719)) (node (lf 47830836387863) (lf 101717107957927) (lf 1008927826794610844) (lf 100065222246416)) (node (lf 1288047087694594070) (lf 1548445) (lf 1941613) (lf 2031736))) (node (node (lf 110511187435657) (lf 1035927981531652230) (lf 1504246261309030414) (lf 16510730462)) (node (lf 82208726765350394861289480) (lf 132503030849709) (lf 1540279456911376406) (lf 3293509)) (node (lf 118208171532435) (lf 66524816023607) (lf 123710025212065) (lf 1245208)) (node (lf 1318945) (lf 106115221553312) (lf 16040911055) (lf 1318945))) (node (node (lf 13624270987) (lf 15637749897) (lf 53331750412361) (lf 3457297)) (node (lf 7674566190327676371080) (lf 8855301943827497320592) (lf 66526426882073) (lf 3375457)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 135805324288199) (lf 126454441230366)) (node (lf 53330676293661) (lf 127008023109831) (lf 1085497268139327664) (lf 53330676293661))) (node (node (lf 1171471) (lf 7315365933) (lf 132506252353743) (lf 3309861)) (node (lf 14161207443) (lf 12685058227) (lf 136904298930329) (lf 3482023)) (node (lf 33537051025421) (lf 12617924778) (lf 136905372803273) (lf 123158187999296)) (node (lf 123705863938201) (lf 15638012103) (lf 16577781975) (lf 123705863938201))))) (node (node (node (node (lf 1138823) (lf 123705863905425) (lf 15638143177) (lf 66527500640313)) (node (lf 25840603750411) (lf 11879686285) (lf 132505178579089) (lf 3244331)) (node (lf 15944596496403) (lf 16443187381) (lf 1810525) (lf 3424633)) (node (lf 85837127663781805736280076) (lf 35738221977629) (lf 1117024664621220008) (lf 123159127523406))) (node (node (lf 11208417415) (lf 100617059377319) (lf 14832738507) (lf 16443613373)) (node (lf 113811198697611) (lf 1071952929991475342) (lf 16443416787) (lf 3350935)) (node (lf 30238650327047) (lf 135801968418983) (lf 14967038111) (lf 123154966773776)) (node (lf 88521357615247) (lf 12684992669) (lf 1941677) (lf 88521357615247))) (node (node (lf 1812062219) (lf 7046897705) (lf 122609573945543) (lf 3293443)) (node (lf 97316511015053) (lf 132504104607919) (lf 9076798002144061571270) (lf 3359055)) (node (lf 118209782145159) (lf 66524816023593) (lf 1013431976714698912) (lf 95667980976156)) (node (lf 18144022437905) (lf 14228750536) (lf 1657386792527921232) (lf 18144022437905))) (node (node (lf 1155085) (lf 11745468587) (lf 53331750395921) (lf 3391773)) (node (lf 1204243) (lf 3557187603) (lf 136903762043093) (lf 3539297)) (node (lf 17044376608787) (lf 136902151184553) (lf 8781695141208057757862) (lf 1425454)) (node (lf 88521357631641) (lf 963883583378350214) (lf 811059) (lf 88521357631641)))) (node (node (node (lf 1105927) (lf 8264866511433774596240) (lf 181424519471114) (lf 1693419987324829752)) (node (lf 43433863667727) (lf 8707709976289488486540) (lf 8855446076609906966728) (lf 3440943)) (node (lf 117108525703317) (lf 1499191) (lf 15101305045) (lf 3219847)) (node (lf 121508719763613) (lf 12953559213) (lf 15235375275) (lf 123159664394326))) (node (node (lf 40133852274697) (lf 127004935774343) (lf 15906611405) (lf 16376496316)) (node (lf 113811198828687) (lf 35737416622097) (lf 14564368533) (lf 3473729)) (node (lf 100615582834835) (lf 1107986675685277846) (lf 53332555800657) (lf 85772107743256)) (node (lf 122606218076303) (lf 1441187618913452064) (lf 15906480301) (lf 122606218076303))) (node (node (lf 5033517067) (lf 11342766217) (lf 8781587041621250719886) (lf 3482023)) (node (lf 97317584773263) (lf 106114751733905) (lf 9076798002144061472918) (lf 3539279)) (node (lf 1253401) (lf 101717107974297) (lf 1892455) (lf 95668115193886)) (node (lf 53328528793617) (lf 56630687948871) (lf 132507057856721) (lf 53328528793617))) (node (node (lf 9887797121271134789642) (lf 1433771) (lf 62128917192721) (lf 3473695)) (node (lf 3422773267) (lf 12282388627) (lf 119311441666201) (lf 3539303)) (node (lf 10537361555) (lf 9150418326558640242840) (lf 66528037642343) (lf 105565330604086)) (node (lf 106113677910169) (lf 7047028807) (lf 16712114389) (lf 106113677910169)))) (node (node (node (lf 4765048839) (lf 1417385) (lf 6241755211) (lf 136905641238713)) (node (lf 87420906365063) (lf 1360113478899417126) (lf 5839151123) (lf 3424565)) (node (lf 17044108140563) (lf 1396146674501828630) (lf 15101304989) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 1548469) (lf 130857723052202) (lf 1835104))) (node (node (lf 110510650499207) (lf 819750800968704134) (lf 44535523106831) (lf 2023663)) (node (lf 7600842271574581174406) (lf 62126769446929) (lf 1761367) (lf 3178821)) (node (lf 100615582834823) (lf 35737953558581) (lf 1585320401054597152) (lf 105563317338136)) (node (lf 999887088878043278) (lf 106115490054320) (lf 1958119) (lf 999887088878043278))) (node (node (lf 13624254603) (lf 15637815465) (lf 1712209) (lf 3211529)) (node (lf 97317584773257) (lf 7084346957107568115856) (lf 53332287348809) (lf 3539287)) (node (lf 119309428072601) (lf 136902151184567) (lf 1612345848116068390) (lf 117658348077086)) (node (lf 53328528777241) (lf 127007486189767) (lf 1085498367919587504) (lf 53328528777241))) (node (node (lf 918820095555379338) (lf 3020251149) (lf 123709085573321) (lf 3195173)) (node (lf 12013707411) (lf 4094107701) (lf 136903762026649) (lf 3375473)) (node (lf 711654513434574986) (lf 12685041819) (lf 132506789404841) (lf 113262583201856)) (node (lf 123708011454623) (lf 7047028745) (lf 16712130791) (lf 123708011454623)))) (node (node (node (lf 13355786375) (lf 1368103) (lf 7315628109) (lf 1121531563521802424)) (node (lf 113810124972175) (lf 97318524477583) (lf 6241853525) (lf 3506487)) (node (lf 47832447000599) (lf 101717107957911) (lf 15101321431) (lf 105562780467216)) (node (lf 1288047087694594062) (lf 106115557138589) (lf 200118431744044) (lf 131956428636256))) (node (node (lf 110512261243017) (lf 1384489) (lf 1504245711217672206) (lf 3162371)) (node (lf 82209907429036952849072140) (lf 106114751783081) (lf 1540278906820018198) (lf 3342661)) (node (lf 118209782145171) (lf 66524279136281) (lf 123710025179345) (lf 123155503644696)) (node (lf 18144022470681) (lf 178126521466952) (lf 16040911023) (lf 18144022470681))) (node (node (lf 11476885643) (lf 8560118009301034123400) (lf 62128917192783) (lf 3490065)) (node (lf 7674638247921714299016) (lf 8855301943827497287824) (lf 66526963769429) (lf 3440993)) (node (lf 7969822186296669536392) (lf 106115288703129) (lf 128108608413863) (lf 131951999451166)) (node (lf 35736342700049) (lf 118211393151111) (lf 958547) (lf 35736342700049))) (node (node (lf 43431850270727) (lf 7315234829) (lf 123709085573265) (lf 3326245)) (node (lf 12013756563) (lf 12148170901) (lf 136903761928345) (lf 3506545)) (node (lf 51131384569883) (lf 12617924762) (lf 136905372803241) (lf 131954281152576)) (node (lf 106113677893777) (lf 13490512009) (lf 16577781943) (lf 106113677893777))))) (node (node (node (node (lf 1204359) (lf 123708011454617) (lf 14564270217) (lf 1693419988130267224)) (node (lf 43433863536651) (lf 15906250925) (lf 132506252353737) (lf 3309867)) (node (lf 29139004497941) (lf 16443220149) (lf 53332555767837) (lf 3449251)) (node (lf 121506840682651) (lf 35738221912093) (lf 16040960171) (lf 131955220676686))) (node (node (lf 13355901063) (lf 127005338443943) (lf 15906480331) (lf 16443482301)) (node (lf 96217938911367) (lf 1450033) (lf 14295916693) (lf 3375425)) (node (lf 47830836371463) (lf 135801968418967) (lf 14966972575) (lf 126453501706256)) (node (lf 122606352326811) (lf 1581121) (lf 16175177933) (lf 122606352326811))) (node (node (lf 2885804043) (lf 7046766601) (lf 122609439694991) (lf 3326211)) (node (lf 114908697059469) (lf 106114751766673) (lf 8191327264458147414166) (lf 3440975)) (node (lf 7895918115861830975622) (lf 66524816023577) (lf 1013431976446263456) (lf 105563585773596)) (node (lf 35736342749209) (lf 1630279) (lf 1657386792527921200) (lf 35736342749209))) (node (node (lf 15944059559947) (lf 11611234443) (lf 62127843418129) (lf 3359007)) (node (lf 1812111379) (lf 3691405331) (lf 119311441764505) (lf 3359079)) (node (lf 17044376608779) (lf 136902151184537) (lf 9076870068535266164902) (lf 126455514972206)) (node (lf 106113677910173) (lf 1035941177416278150) (lf 679987) (lf 106113677910173)))) (node (node (node (lf 2617319431) (lf 8265006124671624773784) (lf 13893214411) (lf 136905775554777)) (node (lf 87420906365067) (lf 1433647) (lf 8265082710607389065360) (lf 3457327)) (node (lf 117110136316053) (lf 31339772698647) (lf 123709890928797) (lf 3416479)) (node (lf 6936696433977169445004) (lf 12953559197) (lf 130857723248842) (lf 126458199326806))) (node (node (lf 9740205152083657170950) (lf 127005875364007) (lf 14832738445) (lf 16376365244)) (node (lf 6420178585566483398790) (lf 62126769446959) (lf 16443482325) (lf 3506497)) (node (lf 118207768879251) (lf 1107986675685179542) (lf 1585320401323098192) (lf 86871619387416)) (node (lf 122606218043535) (lf 1441187618913386528) (lf 1974511) (lf 122606218043535))) (node (node (lf 9597722763) (lf 15637749927) (lf 8781650092566125297806) (lf 3514795)) (node (lf 114909770817679) (lf 132504104607913) (lf 9076798001593970114710) (lf 3359063)) (node (lf 48932092846089) (lf 136901614297269) (lf 57731273252903) (lf 100066161770526)) (node (lf 53330676293663) (lf 56630151012359) (lf 132507057660081) (lf 53330676293663))) (node (node (lf 86321394720907) (lf 1400971) (lf 123709085573325) (lf 3490079)) (node (lf 5570256915) (lf 100067639189650) (lf 136903762043033) (lf 3342697)) (node (lf 10537361547) (lf 9150449853405433495704) (lf 13282196222757367775272) (lf 117659958689846)) (node (lf 123705863954585) (lf 4899528713) (lf 16712114357) (lf 123705863954585)))) (node (node (node (lf 9597689991) (lf 1482921) (lf 5167996941) (lf 136905641107641)) (node (lf 96216999387271) (lf 1360113478899417102) (lf 14228807826) (lf 3359031)) (node (lf 17044108140551) (lf 1396146674501730326) (lf 14832803997) (lf 86871082516496)) (node (lf 1302559) (lf 12684992669) (lf 129757540335786) (lf 1884262))) (node (node (lf 92919001325703) (lf 1035923583082487942) (lf 1504246261309063238) (lf 2023647)) (node (lf 7600842271574514024582) (lf 106114751783085) (lf 1540279456911474758) (lf 3195205)) (node (lf 118209782161559) (lf 35737953558569) (lf 123710025212121) (lf 113259898847256)) (node (lf 999887088878010510) (lf 106115490054304) (lf 1958095) (lf 999887088878010510))) (node (node (lf 10403045515) (lf 12416524425) (lf 53331750412365) (lf 3326217)) (node (lf 114910844690577) (lf 8855301943827497320616) (lf 66526963769431) (lf 3244381)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 1612345298024710182) (lf 1294366)) (node (lf 35736342732817) (lf 113812943986823) (lf 1085498367919390896) (lf 35736342732817))) (node (node (lf 918828891648401546) (lf 7315234859) (lf 132505178595529) (lf 3227941)) (node (lf 10403111059) (lf 93091568025198314593337364) (lf 136904298930377) (lf 3441009)) (node (lf 1286173) (lf 12684976283) (lf 136904835915977) (lf 117660629778496)) (node (lf 88521223381137) (lf 14027399367) (lf 16712130775) (lf 88521223381137)))) (node (node (node (lf 10134610055) (lf 30239724216359) (lf 6241755149) (lf 1121531562716496056)) (node (lf 113811198713999) (lf 1071953480082866342) (lf 7852499029) (lf 3522871)) (node (lf 30238650327059) (lf 135802102669491) (lf 15101321423) (lf 113259361976336)) (node (lf 1288047087694561294) (lf 12953559221) (lf 1974509) (lf 136354475212896))) (node (node (lf 900812294115631238) (lf 3825541159) (lf 114912858300615) (lf 3187075)) (node (lf 82209907429036952849072136) (lf 97318524493969) (lf 122610110881943) (lf 3211591)) (node (lf 100615985488007) (lf 35737953542169) (lf 123709890896033) (lf 131951596797976)) (node (lf 18144022470673) (lf 1679561) (lf 16040714415) (lf 18144022470673))) (node (node (lf 13624369291) (lf 1400875) (lf 53331750412305) (lf 3522833)) (node (lf 7674638256168252850316) (lf 8855301943827363070096) (lf 66526963769417) (lf 3473761)) (node (lf 7969822190145161576584) (lf 136902151184565) (lf 135805190037671) (lf 136350046027806)) (node (lf 53328528744465) (lf 127007486173319) (lf 958515) (lf 53328528744465))) (node (node (lf 25840603766799) (lf 11879686315) (lf 132505178595473) (lf 3309863)) (node (lf 14161240211) (lf 16443154611) (lf 9150593986187843240136) (lf 3539313)) (node (lf 51129237020685) (lf 12617859226) (lf 136904835670185) (lf 136352327729216)) (node (lf 123705863938193) (lf 14564335817) (lf 16577650871) (lf 123705863938193))))) (node (node (node (node (lf 1204363) (lf 123708011454609) (lf 8560262142083443769480) (lf 1693419988130267192)) (node (lf 25840603750407) (lf 15906349229) (lf 123709085524113) (lf 3326251)) (node (lf 86321931657363) (lf 16443154581) (lf 53332555702301) (lf 3539321)) (node (lf 121506572230805) (lf 1423171020843745308) (lf 15906660523) (lf 136353267253326))) (node (node (lf 13356032135) (lf 100616656707719) (lf 13758980237) (lf 15906611389)) (node (lf 113810124955783) (lf 35737416622125) (lf 14832836821) (lf 3408193)) (node (lf 47832447049751) (lf 828762948696850582) (lf 1008928926440472734) (lf 131951059927056)) (node (lf 122606352326807) (lf 35738222010417) (lf 16175177901) (lf 122606352326807))) (node (node (lf 2885902347) (lf 11879653543) (lf 8781650092566125297862) (lf 3350935)) (node (lf 88520417992841) (lf 132504104607917) (lf 9076798002144061571222) (lf 3457359)) (node (lf 7896026202252887867526) (lf 94300641405253634983526424) (lf 1013430876934635680) (lf 1277980)) (node (lf 53328528793625) (lf 47834058006599) (lf 1657386792527724592) (lf 53328528793625))) (node (node (lf 24740957921293) (lf 1417387) (lf 62128917192777) (lf 3408159)) (node (lf 3422724115) (lf 12282405043) (lf 123709622509721) (lf 3424615)) (node (lf 1270030489893355530) (lf 136901614182553) (lf 9076870067985174806694) (lf 131953073193006)) (node (lf 123705863954589) (lf 1035945575462789254) (lf 2007157) (lf 123705863954589)))) (node (node (node (lf 4764852231) (lf 8265006124671624773776) (lf 13893197963) (lf 136905775554745)) (node (lf 96216999387275) (lf 26941189316623) (lf 8855446076609772716176) (lf 3506479)) (node (lf 954862087519248530) (lf 30239992635415) (lf 15101305037) (lf 3383707)) (node (lf 8117414157133615939724) (lf 1581245) (lf 130857723248810) (lf 131955757547606))) (node (node (lf 84122371432583) (lf 127005338427527) (lf 15906480269) (lf 15839494332)) (node (lf 7600842263877932630150) (lf 62125695688721) (lf 14832803989) (lf 3522881)) (node (lf 87421443301511) (lf 1107986125593821334) (lf 1585320401323098144) (lf 95667712540696)) (node (lf 720663361889681550) (lf 1441187618644951072) (lf 16175194343) (lf 720663361889681550))) (node (node (lf 10403029131) (lf 12416589993) (lf 8781650092566125265038) (lf 3547567)) (node (lf 114909770817677) (lf 132503030800529) (lf 1777753) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 106115288719529) (lf 1612345848116297798) (lf 105563719991326)) (node (lf 18143888220177) (lf 12027736546106405347334) (lf 132506789224625) (lf 18143888220177))) (node (node (lf 95118293082253) (lf 1417261) (lf 132505178595533) (lf 3522847)) (node (lf 10134659219) (lf 1482805) (lf 136904298930389) (lf 3244397)) (node (lf 10671579283) (lf 9150449853405299277976) (lf 136905372803303) (lf 1490998)) (node (lf 106113677910161) (lf 7047159881) (lf 16443416757) (lf 106113677910161)))) (node (node (node (lf 10134560903) (lf 1482925) (lf 6241787981) (lf 1121531563521933528)) (node (lf 113809185431687) (lf 1360113478899384334) (lf 1744981) (lf 3424567)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 14832738461) (lf 95667175669776)) (node (lf 10551681742394114621454) (lf 1548461) (lf 130857051963562) (lf 1966192))) (node (node (lf 92919001391241) (lf 1035927981128999046) (lf 1504246261309063182) (lf 1958111)) (node (lf 1187857) (lf 97318524526737) (lf 1540279456911474710) (lf 3227973)) (node (lf 100615985488019) (lf 35737953558553) (lf 123710025212113) (lf 117657945423896)) (node (lf 999886538786652302) (lf 106115489988768) (lf 1958063) (lf 999886538786652302))) (node (node (lf 11476787339) (lf 15637881001) (lf 62127843434573) (lf 3293453)) (node (lf 6493974569610265067656) (lf 8855234388183685070992) (lf 53332287348761) (lf 3318163)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 135805324288227) (lf 123155906297886)) (node (lf 53328528777233) (lf 127008023060679) (lf 1085498367650955440) (lf 53328528777233))) (node (node (lf 918828892453707914) (lf 4094009357) (lf 114912858284177) (lf 3260709)) (node (lf 12013723795) (lf 12416622771) (lf 123709622395033) (lf 3457393)) (node (lf 51129237069845) (lf 12013887643) (lf 136904835915945) (lf 1572928)) (node (lf 106113677893785) (lf 14564270279) (lf 16712130743) (lf 106113677893785)))) (node (node (node (lf 11208351879) (lf 56628540203047) (lf 7315496973) (lf 1121530463204868280)) (node (lf 96217938911371) (lf 1071953480082866318) (lf 14564368595) (lf 3211577)) (node (lf 47830836371475) (lf 135802102669463) (lf 15101321375) (lf 117657408552976)) (node (lf 1288046537603203086) (lf 12953559213) (lf 16175177901) (lf 131956831289446))) (node (node (lf 1138699) (lf 2751782921) (lf 122609573945547) (lf 3195139)) (node (lf 82209907429036952849055752) (lf 132503030849705) (lf 122609976533143) (lf 3342663)) (node (lf 118208171532423) (lf 66524816023605) (lf 1013431976714764496) (lf 136349643374616)) (node (lf 35736342749213) (lf 1745097) (lf 1974385) (lf 35736342749213))) (node (node (lf 13624500363) (lf 163830185680906) (lf 62127843434513) (lf 3424537)) (node (lf 7674638256168252850312) (lf 1466419) (lf 53332287234073) (lf 3490145)) (node (lf 7969822190145161560200) (lf 136901614280857) (lf 9076870068535266394310) (lf 105564793733166)) (node (lf 53330676293657) (lf 127008023044231) (lf 7852417075) (lf 53330676293657))) (node (node (lf 43432789811215) (lf 15906218155) (lf 132506252353741) (lf 3326247)) (node (lf 14161436819) (lf 12685090997) (lf 8265118743802991411352) (lf 3252619)) (node (lf 85835946946058649289785356) (lf 11946770586) (lf 1080992019110232232) (lf 117661569302606)) (node (lf 123708011454621) (lf 15638077641) (lf 1117028512710705334) (lf 123708011454621))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7e15782b30ebd 0x1d7c38b82ad0e35 0x1e8e1fe83c28ebf 0x1e9622883f50899) (w 0x1992372c70f0dc9 0x1ea635287a78e1e 0x1c1434547ab8332 0x1a923d7c6e70f5b)) (q (w 0x138439e47b18e1e 0x2b239ec7a10f36 0x11c4226479b80ae 0x1abe32786ae8f67) (w 0x193435647b5875e 0x1c0a3dbc66d075e 0x1eee35487b98e0a 0xf0a3dec3af0c0e))) (q (q (w 0x1c3c34447bf89d6 0x1c0c38286da8f83 0x1f0e30485330e07 0x18123e2c1cd0a65) (w 0x1e9c36c47c78ad6 0x1c023e5c19d0f93 0x1ec434447cd8e1e 0x1f363e686948f63)) (q (w 0x1e8a2c1c24d0b05 0xf0a3e7c44f0842 0xa223bc47108ee 0x19ba200c4410802) (w 0x1bfc377466f8c9e 0x1f462cd86750ddf 0xeec2cd86ef0d6d 0x196e370865a8b37)))) (q (q (q (w 0xa4a377c26b0545 0x9741be47d3843e 0x1a240cd829502c2 0x1bca328c6510cca) (w 0xab41d746658f82 0x1a3437c866a8d13 0x11ac0ee85328fab 0x1f3e3e784508faf)) (q (w 0x1c8e0e681c90e45 0x14cc3ecc4d50f11 0x180c2e447db8372 0x1b6437983af0a66) (w 0xf643ca46038d4a 0x11ec22747dd8f12 0x1f860a081b68fbf 0x8d23f1c3390621))) (q (q (w 0x66a3f2c02707ae 0x7cc0da47e78faa 0x16742e847e98a3e 0x1fb6276861c8fd7) (w 0x1fbe1d687a90339 0x15123f8c35b0431 0x1b8436f47f388f2 0x14c43fbc6ad0feb)) (q (w 0x1fee37c86c68ff3 0x1a5a364c6e10d91 0x1f2429847fd8c92 0x144c1d081928fff) (w 0x5ac0b680089003 0x20060ff88009007 0x19ec1dd86470d75 0x142c23983c2900b))))) (q (q (q (q (w 0x201e2a085450a1e 0xf0c287846d0a85 0x147440384f709e2 0x143c28583c29013) (w 0x18bc14283b69017 0xd843f8480d873e 0x139627287be8fe3 0x1e023dfc8090f01)) (q (w 0x1e02407c7630156 0x1a32050c0090142 0x1aac14b868d8c96 0x11b623683c29023) (w 0x182234ac70f0d29 0x1a5435248138f76 0xcaa40bc315102b 0x193434d48198bfa))) (q (q (w 0x207633683151037 0x19a440fc7050d9d 0x1b32411c4b91043 0x209638086cd8e1e) (w 0x1bf2413c7fd0cd1 0x1a42414c5c90c9e 0x20ae14b864f8c9e 0x10e425c881f0d89)) (q (w 0x20b636686d88d8b 0x186a326c64d0cd9 0x1c2c339466d89da 0xa7a34fc2110d3e) (w 0x1acc1dd482f8156 0x844323867a9063 0x5bc09481b08c8f 0x20ce28d86388cf7)))) (q (q (q (w 0xe2c1d9827d06f1 0xdec02d8378906b 0x20e61c783b4906f 0x1b6241dc38f06f9) (w 0x1fdc1d6483d8f82 0x21060b78008907f 0x9ac14e484382e2 0x211e1358592908b)) (q (w 0x842424c2c30765 0x20441d647d18fa2 0x1b0e38786c29097 0x213621c870f8db2) (w 0x213e3ad84851015 0x86234bc7ad0d2d 0x186c30e830504a6 0xb1c1db47ad8502))) (q (q (w 0x17dc3d64851873e 0x8141da83b909f2 0x208c0ce47ad86a2 0x1d4c362875090a7) (w 0x21562b585528d8b 0x1dfa3dbc7b70339 0x1b3c36384b90872 0x19a433586490c96)) (q (w 0xd1a324c6c5033a 0x61c08743478d3e 0x43a0c3c0f1095e 0x1f540ce469f85f6) (w 0xb9c1bc46c5852e 0xbac19546c78712 0x100c2eb46cf8256 0x192c37b485787fa)))))) (q (q (q (q (q (w 0x216e02e859290b3 0xda41b5824f076d 0x113a42ec3030c1e 0x8541b4485f87ba) (w 0xaac1d7436986da 0x218633285c486db 0x1e52431c24f05a5 0xb7c1bc4865843e)) (q (w 0x21a61c0886784ba 0xdea435c453089d 0x18ea436c2f705fe 0x4338886f8e12) (w 0x24c39048718422 0x138430448739086 0x21de255810e90eb 0x21e614a87b10759))) (q (q (w 0x18ee31e863b0001 0x182a31ec3f507cd 0x11323e6c3150f9a 0x1cfa31ec4510c7a) (w 0xf0a43dc3370672 0xcec43a487d88ea 0x21fe10f855490eb 0x1a62440c0a70369)) (q (w 0x1742cb48838c96 0x221e319888580b6 0x1232444c5990b1d 0x222e2e985d507fe) (w 0x223602b80590b2d 0x163a447c339075d 0x192c35548918b3a 0x224e2f386288c97)))) (q (q (q (w 0x1bda44ac4ad0a31 0x1bde1d7864b8c96 0x179c44bc3810c59 0x226e23585c89133) (w 0x152244ec59d0c51 0x17ec2a4489f8be6 0x218643082949143 0xc4a451c4a90be1)) (q (w 0x229e1d588a5902a 0x18b2449c5991125 0xa7a454c5030bce 0xbf42f848ab848e) (w 0x1ba644186e8915b 0x113a441c34f0765 0x166431748af88ea 0x1742459c3811163))) (q (q (w 0x199414a45718ae2 0x22d6256862e8ccb 0x153a45bc5e70c11 0xaac393454f8ad2) (w 0xa3415688b98ece 0x22e63af88b89177 0xf923bec33b0ef9 0x22f626684c707ee)) (q (w 0x1332373c7050dcd 0xf0a45fc023004e 0x94c2c048c1894e 0x1332461c5d10baa) (w 0x13d41e148c587b6 0x23261fb83c2918f 0x1522380c701116d 0x18222cac5950b66))))) (q (q (q (q (w 0x84c16c48b789b2 0xb7c1bf42d985b6 0x154c374831485b7 0x128625084948dd3) (w 0x185c30d82570afd 0x11b6239846c9197 0x1a42239c6650b8d 0x92411a46659052)) (q (w 0xee417f83b68d23 0x443786b29053 0x12141e146b38776 0x21be04681b2890b) (w 0x14042a284290a81 0xca2280c3bd0782 0x18cc10a8349046a 0x233e1c5837c919b))) (q (q (w 0xed2402c8050421 0x18a2468c3b90502 0x15f430b48d38952 0x20fc29748d58c66) (w 0x235e2358532907f 0x19ea46cc6e10df5 0x14ba46dc51f03da 0x95c30d48dd89ae)) (q (w 0x208425b48df8c2e 0x9ec40248e18332 0x23963e4852e91c7 0x4640cc48e78332) (w 0x23ae2fc854891d3 0x23b618988270339 0x175a409c8130755 0x23c631b88ef8ade)))) (q (q (q (w 0x20b625c882d0a65 0xf0a479c1f70769 0x175a47ac4f709e2 0x13bc46348f78ad2) (w 0x121623f848489df 0x231e17e830506f1 0x66c47cc7c90a65 0x14841ec84cc91f7)) (q (w 0x22ae45582a291fb 0x23fe02e80550899 0x1b4236fc8d90dbd 0xc4a40dc3131036) (w 0x20840ce4827904e 0x23e40cc4821896e 0x49c411819891b3 0x8a42b985609047))) (q (q (w 0x116622c85329203 0xed2481c2cb0771 0xd5419649058742 0xe344794907844e) (w 0x1aee35d83ba9213 0x242e08d81df1059 0x1a72368c6e10da1 0x84223469d8d62)) (q (w 0x8141da46e1889a 0x243e16683b2921b 0x111e22386e107cd 0x171a488c7c90335) (w 0x8c11a491388b6 0x66248ac3290656 0x1adc1dd4917824e 0x158401383e28d6f))))))) (q (q (q (q (q (q (w 0x160c2b349198abe 0x15bc30b45838abe 0x97420485929237 0x247e126857e923b) (w 0x14ca35cc6b90775 0x49c189484d909a 0x248e2d688c29243 0x163c2c6805f0821)) (q (w 0x24961ec84c280bf 0xeba493c56f0ba1 0x8c1944929866e 0xd4c30d492b8656) (w 0x1a7e079869e925b 0x246a45cc3a51171 0x17e447e491b8be6 0x231629088c491fb))) (q (q (w 0x1002483c133120d 0x1474403440187aa 0x242e26b890a900f 0x2321c6430001) (w 0x18fc00046458c8a 0x632080008c7f 0x842320c6710421 0x19d410846718ce6)) (q (w 0x19d633b82108ce7 0xbd2108c6790421 0x1ad41dd42f58d26 0x198e38686628777) (w 0xbd232fc7050cbd 0x1be432c42f58e0a 0x1976358865c8cb3 0x18fa33bc7090d01)))) (q (q (q (w 0x1c2c338463f8e16 0xeee38583ba8ce3 0x19ca000c6ff0001 0x1bfc35b46738dfe) (w 0x19d637886748cf3 0x190a32bc6d70cad 0x1b5c35c46438dae 0x195635186548d03)) (q (w 0x1a1a33fc6a30cfd 0x1a8c32246878d46 0x1a4e25188ac8c8b 0xcba351c05b10b5) (w 0x5cc1bd46918d22 0x182441284b68d63 0x1ade2dc86388d6b 0x191235cc16906f5))) (q (q (w 0x1b5e0ce8125023e 0x117c378c8590b8d 0x12040fe85428df3 0x1eec30541fd8a22) (w 0xa942b486ff875e 0x18ba382c5d50ba2 0xf3421c4709871e 0x16cc31c407b80f6)) (q (w 0x1ad608d86b4879b 0x1632385c5b50c71 0x46c25b470d8b32 0x209600f80088f77) (w 0x208235ac33b0d69 0x208626c81190386 0x18e242dc59d00bd 0x6d2456c5af0bf6))))) (q (q (q (q (w 0x177c304492f8126 0x8a401e49318626 0xa0416b493382b6 0x1c2a49ac3b9076a) (w 0x58448b49378a3a 0xebc32585c89273 0x24f61a782d69277 0x17c249fc3050c5d)) (q (w 0x2506314862f060a 0x250e28a85170785 0x129c46949458c5e 0x130c07c849491a7) (w 0xffc2e949478996 0xb2c10c49498baa 0x1b54284494b873a 0x17ec19545098cf2))) (q (q (w 0x253621380d88dab 0x1bb23f5c5ad0fd5 0x1fdc29746ed8c8e 0x16b431c494f8756) (w 0x254e2ed87c692a3 0x102421b44b5896a 0x255e2ed84b692ab 0x25662b383f90ac1)) (q (w 0x132a4adc5f90799 0xbb24aec5f907be 0x25861be895f85f2 0x1faa3ffc7ff0331) (w 0xdf24b1c3fd0806 0xcaa4b2c26d02da 0x99c1be496781f6 0x251a4b5c38b12d3)))) (q (q (q (w 0xf5e1df85f907ae 0x5740af80ef021d 0x226644c83aa81df 0xeaa4b6c5f30799) (w 0x4fc4ae496f8662 0x25c61a983b292bb 0x15842af80270465 0x124c08f84ba92e7)) (q (w 0x25d62bc83c2823f 0x25de27d84f30785 0x1e8e25384290f45 0x18ba4bcc5a10785) (w 0x18b24bdc5a3072e 0xbb24bec5ed0726 0x26061be897f81f6 0x1024386498386f2))) (q (q (w 0x2616175832e8e1b 0x13224c3c5690aa5 0x186c19684a30ab6 0x26261ac81350c3a) (w 0x262e1c882e706f5 0x17cc2bb83570c39 0x174c127861c931b 0x263e2ce85ad0af6)) (q (w 0x14ca4c8c4850fd5 0x45c0cc49938fee 0x265e08884cc932b 0x18aa4ccc7f50a65) (w 0xe2c1d9499b8b4e 0x267e20683c2933b 0x232e1df85eb1195 0x1eea4d0c5a30c55)))))) (q (q (q (q (q (w 0x59436b47bb89ae 0x6c0ad46d78336 0x171a1f3c3e7004a 0x269629889a38dbe) (w 0x269e1e185a11281 0x103c2cb80570899 0xffc2c149a98b6a 0x1c0e381852e9357)) (q (w 0x66a4d6c3bf0a31 0x49c0ce49af82c2 0x26ce0fd83b49363 0x15924dac3530769) (w 0x10343d949b78ad2 0x11be237887c8f67 0x16744b188d30785 0x234e1e284b890fb))) (q (q (w 0x170c4b1c6df0a65 0x26ee24f84949373 0x26f62af84030b05 0x26fe1e085a51281) (w 0x15dc4e0c3670c39 0x9c432345778be6 0x271636f85c89387 0x6c24e3c46b11ae)) (q (w 0x202c4d349c9826e 0x272e2f6861a934f 0x15142a184f51015 0x273e08b88ec939b) (w 0x169431486110ba1 0x274e2fb863893a3 0x275623589a311ad 0x224ebc5f70c39)))) (q (q (q (w 0x97a07cc02301f2 0x132a4ecc6410cee 0xd143b844e789ce 0x276e37185308ee3) (w 0xdfa4eec26b06fd 0xd144a749df84da 0x1ec414a494f89c2 0x144428683c293c3)) (q (w 0xa9c15482108a23 0x2796285862e93c7 0xdf24f3c3990c5d 0xbe431649e984d6) (w 0x214e08c885285f3 0x165c2c784250821 0x10da4f6c63313d7 0xd841dc470f8e1e))) (q (q (w 0x8624f8c2cb13df 0xd6c1da49f3858a 0x23221cdc39b13eb 0x18d4226844f0846) (w 0x17d42c048c98c66 0x18d42ac83f9088e 0x15ac37f44478c66 0x13040a34559855a)) (q (w 0x89414e4147804a 0xdf407d8378844b 0x160625185f08983 0x113237fc1d70e81) (w 0x25c22749f7815a 0x86c14b49f987b6 0x27f617e82ec93f7 0x132a4ffc5990b8d))))) (q (q (q (q (w 0x2207cc4c301f2 0xa52500c0f7003a 0x199414b4a038c9e 0x2816210848c8ccb) (w 0x132a40bc817075d 0x3dc0044a079376 0x282e13888709413 0x205a506c22d0659)) (q (w 0x4e40044817866e 0x11f43904a0f827e 0x284615682ab0f2e 0x2062509c1df0e71) (w 0x127c26546918d22 0x217a24fc3db118a 0x93c1da485f8b72 0x4e40d84a1585ae))) (q (q (w 0x285e50384cc8273 0x18ac50cc42b0a31 0x97416d4a1b8c5a 0x1a5450ec293062e) (w 0x15242c84a1f8f82 0x190633b86408b23 0x24a2247c429091d 0x1ec41494677855a)) (q (w 0x2886163899c9253 0x288e35286950621 0xcb4194813d1411 0x16c41ea88ae944b) (w 0x289e1fc844e915f 0x23da514c21b0525 0x4bc00448f788a6 0x29c42f4a2b8252)))) (q (q (q (w 0x16ae2d5862e945b 0x196032806710e1 0x19e2c784250b2d 0x1c52212c2ad10c1) (w 0x1c72430c0810116 0x2186430875100fa 0x26e2517c45f0b91 0x1c3c29949b988b6)) (q (w 0x49c25b470f88b6 0x1d3c0e5871a9463 0x167c2c747798ef2 0x1c8c3bc459f8b5a) (w 0x23b2391c1b901c2 0x116c21b4779824e 0x116c15687729467 0x1d022e1c5c30b8a))) (q (q (w 0xad410c4a3583b2 0x15441242b58576 0x220214fc29f053a 0x5c41be48258a4a) (w 0xdf4260829e9103 0x17c2130c261053f 0x18bc51bc62b095a 0x28ee05280089473)) (q (w 0x28f6094816f036d 0x6d204fc09f1475 0x1c0c304415382a6 0xf761ee80288e07) (w 0xde251dc95907c5 0x228418e858f050e 0x27b251fc2670c66 0xbfc1bc4a419142)))))))) (q (q (q (q (q (q (q (w 0x93c124829c9487 0x168c51b897a948b 0x7a44974a37872e 0x291e1cb8982925f) (w 0x163a45ac8b50be1 0x98e1318a498b46 0x2552525c5b30ac9 0xbdc5214a4d8d86)) (q (w 0x117423587849487 0x147c0f681b48f0b 0x7c0a980f883db 0xddc004832f004e) (w 0x17f4291805b02de 0xefc24a40f98262 0x54e4dd84cb07ca 0x1e64197c4e10e71))) (q (q (w 0x29462ce85d2949f 0x4e6291816f0271 0x22fe45f8027140d 0x281e2fe85f506d1) (w 0x294e267845d0a65 0x2252ac5b713d5 0x6da52bc08d0126 0x285a504ca09015e)) (q (w 0x15c1be4a178042 0xdea02bc1710366 0x15e02b81b31402 0xd40ae887702a9) (w 0xe241da4877825e 0x29661358a429403 0x4a60b78129035d 0x1bba52ac26b14a9)))) (q (q (q (w 0x29641da46ef8b6e 0x7744ea4a598712 0x121c1e14a5b89c2 0xae410c44818902) (w 0x202c28c4a5d857e 0x297e25689430852 0x186430d8403123d 0xfc4006802c923f)) (q (w 0x298624a84c8801b 0xdea531c24f0ba5 0xbf418288c700b6 0x299e22d853094cb) (w 0xab4534c56b0b89 0xb24167821894d7 0x29be1c783b294db 0x21641d688b30b8d))) (q (q (w 0x14cc37186dd0d5e 0x139e28d84e69167 0x24fe2ce893f1139 0x18ba2b8c5af0ae1) (w 0x174a52fc62b14be 0x18aa538c56f0b5e 0x1674539c5ed0726 0x1884127861e94eb)) (q (w 0x29de2bd85d10bae 0x1874310824f0bb1 0x13d453b863311aa 0x15ec2df880b109e) (w 0x213e3d187ea89eb 0x213a46ac57b131e 0x2184415484f8af6 0x17ac298846f0dc6))))) (q (q (q (q (w 0x1d3c30f81e1043e 0xb3412787150e96 0x15ec1528a6d14ba 0x29dc52884530e9a) (w 0x17dc2f98759109e 0x13d43ab88d50c66 0x294227ac57b0a06 0x14fa415c57b0c66)) (q (w 0x242c396484f890a 0x1d4410780ef0796 0x114c2e6846f13ce 0x17ac42787570fd6) (w 0x93c128874f0c3e 0x15ec4158a6d059a 0x17dc3a6863509ea 0x17cc3ac85f50ea6))) (q (q (w 0x3bc306889c81df 0x114c3f540ef89ea 0x183635687f50a66 0xeb415285ad0ba5) (w 0xe041cc874103b2 0x28d4306482b8c5e 0x1674317882b0732 0x18362bd84f5099e)) (q (w 0x1d3c415c2cd14dd 0x13d444e86150c1a 0xe6410489cc8c1b 0x18bc3848a6d0c6e) (w 0x11fc2d285d913a2 0x18343ab84ef09f2 0x3bc4c784f50af6 0x275a077ca750432)))) (q (q (q (w 0x1674315420986ae 0x13d62e5862888ff 0x1ad22e5c4890785 0x140c31745d989b2) (w 0x112431b844a8c1b 0x112e2d885d68893 0x275a35ac3530651 0x136439d475786a6)) (q (w 0x135c3ce473b89aa 0x1cda39dc73b0e7e 0x1cec3c8878b09c2 0x1cee2db86388e6f) (w 0x117414a891d086d 0x1d2c38a875110c2 0xb3416382188e7f 0xd8c1ae82188f17))) (q (q (w 0x213e42187e08f3b 0x187246ac1bb1329 0x242e2fa84c307f2 0x24760b782e906f5) (w 0x265625c83cb0f29 0x102c12f86870d81 0xd961b289048d0f 0x57a458c8b10b8d)) (q (w 0x1b844fb49d18212 0x23ee22d88fa8dc3 0x211a07ec0fd0941 0x16bc49344a18b6e) (w 0x1f8629187e0908f 0x27c21cdc1f70735 0x149451649278402 0x3611f800c93cf)))))) (q (q (q (q (q (w 0x24920fbc1f706c9 0x14844fc43658a42 0x127e290849e924b 0x24b2112c5bb0449) (w 0x4bc497492d8bee 0x24be2d68a50825f 0x242a4fbc217146d 0x17f434844e989d2)) (q (w 0x1c8e0ca87228d23 0x21da464c4a71191 0x138c4c44877842a 0x2c400180b29217) (w 0x2ce2fc83648163 0x21da1b2c7a31191 0x148c4274877800a 0x23262fe890a909f))) (q (q (w 0x10e2485c1df129d 0x253e1e5845d0102 0xeca4c4c55d0a91 0xeca4fcc349073a) (w 0xd341954a2d8692 0x28de2108410946b 0xd3c528c3490431 0x4dc4b389c894bb)) (q (w 0x29de09881b092cf 0x15b2482c1e51209 0x29c457456d8dda 0x28362fd8a0c8ddb) (w 0x18f22b3ca3b0acd 0xed231ec003081e 0x9ac14f4a3b83e6 0x29ee07a817294f3)))) (q (q (q (w 0x86253ec42f00ed 0xdea53fc38b0712 0x8d41934a8181ea 0x1c22541c00501ea) (w 0xb344414a858b3a 0x2a1e09a88189107 0x18ba544c5fd1065 0x22d44cd4a8b8b4e)) (q (w 0x9fc1bc4a8d8b4e 0x2a4612e8378951f 0x1a82549c2e70431 0x1740b946758cea) (w 0x268a350c4c106fa 0x41403249a388d6 0x40e0c181810206 0x4160b281630c89))) (q (q (w 0xed41dc838b1295 0x60e11383268303 0xdfc1be83951525 0x25604a82a28717) (w 0x164a1cac2bd1525 0x252e20485958b2a 0x2a5616282cb1525 0x8c1138a930655)) (q (w 0x1a4c07e862c952f 0x2a6e52189829533 0x2a762f584a70c35 0x2a7e00f801d0659) (w 0xff61ff83fd0c39 0xde2550c3d50891 0x16dc2cb4aa385d6 0x1bbc2db888c954b))))) (q (q (q (q (w 0x2aa61428a38954f 0x2a4a555c2af0e29 0x17ec195832d0452 0x6061008180955b) (w 0x1f322b3c2290acd 0x1f3619d84d90236 0x2012557c39306f5 0x9dc12083f109a2)) (q (w 0xebc3e28531083a 0x1b6405d80bd075a 0x19ac3d386590d4a 0xfc6290878084ef) (w 0x174c2eb85a50919 0x186431185d2883b 0x1ebe3d78296891b 0x243c23f85ed0431))) (q (q (w 0x20161c783b3058e 0xde2487c9770c3d 0x16b44484ab1871e 0x2ace1c7862a9123) (w 0x24ba3cec79d1009 0xb1c402862b0c26 0x1e762ce879d073e 0x1c42374c21f0dd1)) (q (w 0xa520ebc1d703a6 0x11f42254ab5907a 0x299c04587ca956f 0x2aee045843a9573) (w 0x49c18a4abd8796 0xa4c0228a0a957f 0x7bc1db4ac1852e 0xab437b8a6a9587)))) (q (q (q (w 0x29261338a488def 0x205a562c2ad0759 0x7141d54ac78236 0x2a5c1964ac9866e) (w 0x29945408008952f 0xca41958023060a 0x8e17e86350606 0x1eda182c08b0d89)) (q (w 0x1dea565c2ab00fa 0xb523bdc8bb0ebe 0x94416a48bb849e 0x862566c0dd01b2) (w 0x2b461af8acf86ce 0x229619b88a50ced 0x372569c2c5076d 0x6c256ac289050a))) (q (q (w 0x2b5e0b4805780ae 0xa4c14b804504bd 0x116626e8458808b 0x2b6611881330659) (w 0x15a56dc16b0011 0x6ca02bc16903ce 0x106c2cd40998132 0x14c40b0891083cf)) (q (w 0x150428684808b37 0x7f60fe88f50a8a 0x24ba286c1230c75 0x1664306463b8ae6) (w 0x1fd42e385311223 0x2b7635586ad10b2 0x187256fc4db0d75 0xd9c2d2857b12ee))))))) (q (q (q (q (q (q (w 0x17ac240854695c3 0x12a43164ae389f2 0x2b9623585c68953 0x15042a184f10901) (w 0x2524310861695cf 0x113230bc57910ae 0x2432247c7a5091e 0x7ac4f747a586b6)) (q (w 0x27be1cf8218921b 0x672574c48300bd 0x4742864aeb861a 0x1fce28e87f28a1b) (w 0xa5a576c5eb08dd 0x20c3214aef854a 0x16b42ea4af1810e 0x1bcc5354af38b3a))) (q (q (w 0x1f5414a4af58f82 0x9f414285928fab 0x175c2d4897495ef 0x120c2e545a98baa) (w 0xcb22d4c5a90b97 0x4443e0897593f6 0x8624fdc7ef0d4a 0xbfc3154af98592)) (q (w 0x4ac00442ff8606 0x133c2b489d695f7 0x15c6244857095fb 0x2512480c5fb1201) (w 0x13ec4eb45718ae2 0x29aa4a2c3590aea 0x289c461464b8c96 0x86c088832c944f)))) (q (q (q (w 0x80c5734aff833a 0x2c0600c815a95cf 0x14ca447c2ab111d 0x86c1484b038f96) (w 0x4441be832d04ba 0x66c0ce838102c2 0x1abc327866f075a 0x9f41c542918c6a)) (q (w 0x5ec1d5438b85a6 0x1fd435289170a5e 0x2c1634d86950c9a 0x59e000866102cd) (w 0x2fa330c27f06f9 0xa843b140bf805a 0xa9403c821b051e 0xa8603e8720851f))) (q (q (w 0x1e436688d30891 0x234e1d687ef0d4a 0xac619a82b1075d 0x209e0938827122d) (w 0x1fba1c3c675070d 0xf2c43f467580fa 0x2c1e01b815a90ff 0x187204ac26b0129)) (q (w 0x29c2584c3c30afa 0x26c2140c2870502 0x11c14c428791ca 0x2c2e3e489b091cb) (w 0x19d2586c0a90545 0x135414346758556 0x1c9a143c7990542 0x1e163c2871d08b6))))) (q (q (q (q (w 0x233e4ce827d119d 0x1e62147c28f1361 0xdea587c52f09aa 0x229a0c5c18b030a) (w 0x13fa453c3370236 0x186c30c84a70806 0x2c4627f861c8807 0x11f42bd82cf0bad)) (q (w 0x2c563fb87da9627 0x1cc643d87710e61 0x1dc643d877d0e65 0x59a2cfc2670b3d) (w 0x3c0b3477d81da 0x12dc25c80ed0086 0x19bc36688e9033a 0x3e08c86e30db2))) (q (q (w 0x464021c08b0339 0x21ee31a892a81db 0x5ac0c2897d05d9 0xaac3ea89b091d3) (w 0x1d543b787210542 0xd7c30d492b8ec6 0x2c6631a8b178bda 0x168403a4b1b92fe)) (q (w 0x9fc00381070322 0x24aa0c8c62f05da 0xe640fa837d04ba 0x3dc0ad492b8372) (w 0x237c2f582ed0d3e 0x2c6431a803706ce 0x2c7e1338218963b 0x24ac3bb4b2186fa)))) (q (q (q (w 0x2c82495c52511d2 0x2c7410c839712fe 0x2c64292892b041e 0x208c3aa492b899e) (w 0x11c422483c50ede 0x83c350809112ee 0x3ec4748b1b02e6 0x6e40b0837706e6)) (q (w 0x1264284497f8a4a 0x118c518852f1637 0x9dc40f86d908d2 0x1de417986690f4e) (w 0x49c15586751362 0x7d43b787210542 0xb7c3b181b902ea 0x2c6458e82189643))) (q (q (w 0x14bc5788b0a963b 0xe141c185030422 0x10342d088d30c5e 0xbb4071897708e2) (w 0x8ec5898797055a 0x49c3b186370432 0x28645394b0b8ede 0x2c742798b0b12fa)) (q (w 0x2c2e3a3837d04ce 0x119c48b81050d75 0x21c35288b30f4e 0xeb428185050a0e) (w 0x1e5c156883f0fde 0xe4c591c2191626 0x49c5858381072e 0x1d8c31b876f0e8e)))))) (q (q (q (q (q (w 0x6e4590820f1617 0x1d54292892b12fe 0x24ae3c987770a4a 0x2c224bfc57d0785) (w 0x25dc584c3670c6a 0x9fc2f582190b42 0xde44be862f0c5a 0x56a590c3990316)) (q (w 0x2c7c592c03706ce 0x20dc0b980f501e2 0x2c64292837b06f2 0x1752593c4cf163f) (w 0xcc43cb861b0c46 0xeac15282ad1422 0xe0431b8635075a 0x1e5c23085309423))) (q (q (w 0x86435d8b130a0e 0x5940b180870c8a 0x1e9c3fa89171362 0x1d1c50886a50d5a) (w 0x28461cb86370ede 0x56a4cfc99f0b19 0x28445934b29821e 0x134c2678b190ec6)) (q (w 0x1ddc292875509a2 0x245c3b74a118f26 0x140c29786e30cde 0x25dc3c985a10c5e) (w 0x1d541bd8161163e 0x49c5914b1f8a4a 0x1d8c31b876f0e8e 0xe4c1cb8b238702)))) (q (q (q (w 0x14940dc87770eaa 0x83c5088b1f0f26 0x6e44958b210a4a 0x169c2e287969257) (w 0x1e5a58fc62f0b32 0xe2c229846b0baa 0x140c0c286210a62 0x6e431b8213163e)) (q (w 0x1e5a1c5c7210732 0xe2c549857b1136 0xaac14886e30dfa 0x6e43bb87210542) (w 0x15a431a861b0ec6 0xe2e1ac81f513ae 0x1e4c29284cf0eaa 0x91c225489b9256))) (q (q (w 0x18b42d386111526 0x140c22987970c5e 0x1b8c297853311ae 0x1c8415082ab0522) (w 0xe2c0a8832d0eee 0x18d41ac87630372 0x226c3c981f50732 0xe2e29287551256)) (q (w 0x21ec225c8370011 0x1b3c1cc838b0c23 0xe2e495863506b2 0x99c2d186a10b25) (w 0x164244dc5250c6e 0xf0c206826d0b42 0x241c4c6857d0012 0x1b3c31b889b1526))))) (q (q (q (q (w 0x275c31a861b0bd6 0x25e44cf459186b2 0x26342a4858e92f3 0xe5c1b886231526) (w 0xd6431b861b0b22 0x15244bc45918c6a 0x2c7e31b889b155a 0x152448f8623133d)) (q (w 0xe5c5498aad1626 0x13ec279832d163e 0xd6431b859102a2 0x247e292820f0c6a) (w 0x247a58fc5a112ed 0x8621c5c92b0716 0x9340048837072e 0x21ec0a88b1913ae))) (q (q (w 0x1b3c1c5832b0652 0xe2e31a892b06b2 0x250c1e185a50c5d 0x186c4eb85eb0af2) (w 0xe4c10c45798c6a 0x20c248fc3970b4b 0x1e22495c0830a1a 0x1d1a1c5c5210716)) (q (w 0xc4c1508b0503ea 0x135419c81270ef2 0x1d543cc876f0eee 0xbf451c4b218372) (w 0x9c414a4b278c56 0x14ba595c3870d1a 0x1ee43fa86091152 0x842454c6a90d5a)))) (q (q (q (w 0xd0c19f8b2d870a 0xcfe1568689075a 0xe2c2928b210ec5 0xcc41b64b2185be) (w 0x2cbe15586af0522 0xaac4ea859d0f2d 0x1d8c3cc872109aa 0x16743934b318b32)) (q (w 0xe645988a389667 0x2cd60dc81f50eee 0x12443528681067d 0x23843d3846108ce) (w 0x2ab4088819911b2 0xdf42cb81610a92 0x241c004826d081e 0x1674549879706aa))) (q (q (w 0xbac31b863513ee 0x234a59bc79909aa 0x15240678aad0222 0x1e5c2cb8061055a) (w 0x24048859d081e 0xdc45498355120e 0x2cdc1c0839706e6 0xbac0dc86370c6a)) (q (w 0x1863b1879909aa 0x24067c40f0b25 0xe5c1b88a93120e 0x18d43a380611472) (w 0x1ddc17382eb0c6e 0x2c841738b35041e 0x14943aa85250716 0x1e5c26a89d480c3))))))))) (q (q (q (q (q (q (q (q (w 0x1dec2cc87990e42 0xe64317859d1643 0x1d8c0dc81f50316 0x18dc23e8704966b) (w 0x19bc14783ae966f 0x26da147c6370d5e 0x1c1c25c860b078a 0x87c3ca828f0da6)) (q (w 0xce45828abf0436 0x1ddc3a3812709aa 0x18d43aa87990ede 0x2cb41d649b78c6e) (w 0x6e459a89b6960b 0x1841c585250ec6 0xe64598862e936f 0x62e0dc81f50316))) (q (q (w 0x234e46984531165 0x20dc20783810c4e 0xcac43d81110012 0x14943aa86350d9e) (w 0x862596c59d0f2e 0x2cb459ac3550696 0x168c2ce8797055a 0x2cb626a87630372)) (q (w 0x33a547c397151d 0x22067c63704da 0x2ce631a86cf10f6 0x86459dc3971135) (w 0x2ce459ec3550696 0x1ddc0c58b2d019e 0x26dc030838b0f32 0xe4c011862a80c3)))) (q (q (q (w 0x18d459a832a8047 0x179c28187028317 0x11f41678af28717 0x1e240308792936f) (w 0x6441bd40618a42 0x85c13f89808323 0x15a456886189303 0xeb435588590b86)) (q (w 0x174a2e1c635055a 0x174e31b857b059e 0x22ca4b4c39712d1 0x149a596c2ad08b6) (w 0x2cfe2598b3980c2 0x1e5a330c3970cc1 0x188c2e1821915c2 0x166431a83810726))) (q (q (w 0x1e5c04084728b87 0x1e143bd87810e42 0x170c1be825d0b3a 0x1ddc3b186610b32) (w 0x2d0655a85308b87 0x18bc1be850304ba 0x165452686a49687 0x2d0c1c08371075a)) (q (w 0x1c8422e82ab0102 0x1d8c2e18a4d8f02 0x20443c45c38eee 0x1e043908b458556) (w 0xe0412e87770ec6 0x6e42e1837b06fe 0x2cfc0f481a500c2 0xe5c54545c38f26))))) (q (q (q (q (w 0x18d457085d29517 0x2b863308a388ba7 0x135422e8993111d 0x264e3cc876f0e42) (w 0x1e4c3bb87630f02 0x1840dc852703d2 0x19aa59fc5c30966 0x2b743444b478de2)) (q (w 0x14ca5a4c2ad08b6 0x244a47bc2cf11ee 0xa4437e4913855a 0x2d2e04582ad1226) (w 0x1fd42e48afd0a65 0xeb435586ad10b2 0x2a5a57ec2ad08b6 0x2d3631a83590266))) (q (q (w 0xab44fdc9fb0759 0x2c865908762969f 0x215c5944b519472 0x9345a8841d077e) (w 0x198410c824b048e 0xb9c36786371472 0x107631a832d0656 0x1522330c59d1641)) (q (w 0xdc4330858f155a 0x18d4195841d072e 0x2b8410c441d8c6e 0xd2c10c83970cc3) (w 0x10743c9485786aa 0x6940d381e910ae 0x1840dc852703c6 0x78e2e18b3f0966)))) (q (q (q (w 0xdf220ec6e30a65 0x1b7c53345c384da 0x3c4258810e8dbf 0x116c4e28a6695c3) (w 0x12c434f4b21855a 0x1e143bd8b409653 0x11743fc4b3f8ec6 0x2d0602a81728ff3)) (q (w 0x1fde53387f70d11 0x19bc1b68aeb052d 0x2bae15586af0c9e 0x1b8c1be866f135d) (w 0x1e1459f853104ba 0x2d460f18788967f 0x1c8422e8aeb13b5 0x9c411e838693b7))) (q (q (w 0xa5414b8b5385e6 0x1abc327836d075a 0x117415585310dc6 0x276c3b147198e32) (w 0xccc138838696ab 0xdb415883ad052a 0x14c437186af0c9e 0x2d5438a845d0556)) (q (w 0x1ddc3b188610e32 0xe640c8837c96ab 0xd9c4bf87ec8323 0x23a454782190b42) (w 0x18b431785eb0322 0xe641f88b550a06 0x148c58c820f02ea 0x6e431a8b5109da)))))) (q (q (q (q (q (w 0x276c38c419180c2 0x1c663b1877702ea 0x1d7438a87f9111d 0x218438c874f0e9a) (w 0x1c663b1852707e2 0x104c24d83e90a11 0x1b8c21b84390a66 0x1c8422e8aeb0d96)) (q (w 0x1c643aa87770ede 0x21840ba852707e2 0x1c663b181b9041e 0x1e4422e8b15111d) (w 0x1dd43bf876d0e3e 0x6e40c887190a46 0x1e4c3b181e300c2 0x194632886a48323))) (q (q (w 0x48c186864f1581 0x14c455c86e3023a 0x16645a3471988b6 0x140c0bd862f0336) (w 0xccc19a83ad0e32 0x116c0458b4915ba 0x26045474719855a 0x1db613389828e9b)) (q (w 0x86409680f11649 0x2c7441b837b02e6 0x18ba078c4ed1632 0x15a459085030e9a) (w 0x18d45a483310fda 0x17542418518825b 0x169c16485eb0e9b 0x1dd631b8a8b1336)))) (q (q (q (w 0x1dd43cb812d0eed 0x270410c40f181e2 0x1aac42c85c90ad2 0x18d422d82ad075a) (w 0x15ec3cb8777025b 0xe5c10c83670fda 0x2c641f880f10702 0x6e431a852709da)) (q (w 0x1dd23fcc1e903ea 0x1fe43c94775872e 0x194632883ae8ff3 0x414474c45515bd) (w 0x66c22c85310a5e 0x1a9435687a70fea 0x299c20d840a92ff 0x1aea4e0c9131466))) (q (q (w 0x14ba282c5070a0a 0x1d22474c53111d2 0x1dbc5a483390e32 0x2a2c256874c8e33) (w 0x1d2631b899b0b4e 0x18bc31584831129 0x1d223a6c59d15e6 0x1a5c3f147498592)) (q (w 0xa943a646978532 0x22c3cc83390ca2 0x1c643cb876f0ec6 0x1c663bb87550ec6) (w 0x244c20485990b25 0x97436188591466 0xeb443c86a50d56 0x244e0458637055a))))) (q (q (q (q (w 0x594322850512fd 0x116407481230e8e 0x1e9c3fa819b033a 0xce41d586a50d5a) (w 0x22c3cc876f1337 0x1c641c087770eaa 0xfc43c987198ec6 0x7d40f487f90a4e)) (q (w 0x1840dc87630322 0x42c58082348323 0xcb412684ed1192 0xd6431a87ed026a) (w 0x276e28185308ff3 0x1f942ad85790afd 0x1fe41cc84950992 0x1fb4107832d049a))) (q (q (w 0x1e2429184ed026a 0x6441ac86cf03c6 0x7a459c41e38c6a 0x156c530457983c6) (w 0xbc11a88c90ab7 0xcb41268b2902b6 0x13b409a87ed0c36 0x78c0fa8579150e)) (q (w 0x64431a83590d9e 0x1b8c22c88e883c7 0xcc41a182910c8e 0xe041c183850ca2) (w 0x4414b45798116 0x1fbc352897f0f82 0x15e60458579075a 0x191c36c84590a09)))) (q (q (q (w 0x19440cd83430f4e 0xe041c1838502f6 0x191428247e58116 0x116407481650022) (w 0x1f043fa819b052e 0x1fbc35286ad0f4e 0x1f9604587e5075a 0x2cca3fcc2ab0e41)) (q (w 0xb9c2988a3908ba 0xcc41488a870dc6 0x2cfc2df87f90ca2 0x1d8c291886107e2) (w 0x9c49983e48523 0x17c426483bf0216 0xcb417386931146 0x1fe609a8635150e))) (q (q (w 0x194410c85a71171 0x1fe419883550696 0xa44281862f0c5a 0x1d8c1cc852310c2) (w 0x6e43c985230eaa 0x148c10781e30322 0xa463bb806116a2 0xd54196824d125d)) (q (w 0x1d341cb818b1526 0x15e415282ad0f2e 0x13221a5c6350e8e 0x56c1e183e5094a) (w 0x9342eb84e50912 0xd54483832d155a 0x26fc0c58a93006e 0xa9415687971516))))))) (q (q (q (q (q (q (w 0x18dc31a87470fca 0xd2e09a834b0a06 0x12263b187990f26 0x1d522bcca930315) (w 0x1840dc83f10912 0x6445a8852303c6 0x1863bb829103ea 0x1e6439083391595)) (q (w 0xe1411e83468323 0xeb41d782970706 0x26620f1c68f0d5a 0x1f2c2974291899e) (w 0x191c19685050222 0xe1419883430436 0xeb41d782970706 0x14943aa43438c6a))) (q (q (w 0x2bcc4a48a04868f 0x122631b859d0b26 0x86c2c9c3310659 0x18d42ebc297075e) (w 0x19ac3d3868d0d4a 0x1f2e2b7861c8e9b 0x1e9c35283870759 0x8f413882f3039a)) (q (w 0xa5c14a836d075a 0x19ac3d3868d0d4a 0x1f41558175039a 0x1e24093876e8fcb) (w 0x1f43f2819d0ff3 0x1f963b18721039a 0x2d343a689af12d1 0x7344b280090266)))) (q (q (q (w 0xaac31a83590d9e 0x18d44fd474d80fa 0x22e603e82ab039a 0xd6445c83810e99) (w 0x1d363b187e50e42 0x7343b787f90321 0x2c3c598860c8323 0x1d8c03e8b2f0dc6)) (q (w 0x1d8c0c88399039a 0x6463a687210f12 0x141434084d10a5d 0x191c108846308d2) (w 0xe0c1c2833504ee 0x2bac33a8acb0dc6 0x1d1c3b787f91362 0x1d8c03e82ab039a))) (q (q (w 0x9de3c487210322 0x194c23482410059 0x49431f80bb0172 0x19440b1817902ca) (w 0x19341c0819b033a 0x1d1c0f188b90cb6 0xaac18581cd0296 0xd64300876300fa)) (q (w 0x1a941a1402d8f12 0x1b5c33587a70d1a 0x13543e284690a0a 0x7343a38799161e) (w 0x1b8c3b1807d0556 0x7343b1807d165e 0x9dc390802d0f12 0x2a3c10c402d8322))))) (q (q (q (q (w 0x2e44c082188173 0x1a2440a8abe824b 0x1df45184179839a 0x1b6433786cd122e) (w 0x8620c8c52f0dc6 0x9bc56680711612 0x114c23086810422 0x271429841e38b7e)) (q (w 0xcd430e856903c6 0x5e446583310666 0x1e431a85bf055a 0x133c58c84d109a6) (w 0x5d404380830322 0x1dbc10f854b039a 0x2be457941e38ec6 0x78c3cb847d1626))) (q (q (w 0x6442678b190c6e 0x1dbc3b180870106 0x8620f1c1cd02ea 0x1e542bb82418eda) (w 0x133c1cc8b1903c6 0x1d8c04380830322 0x6463b78175039a 0x97416f839906f1)) (q (w 0x19a43fe8299062e 0x7344d8866b0d1a 0xccc4e186ba83c7 0x1a2423087ef052a) (w 0x1eda13bc1cd055a 0x23c430e82a50662 0x1e5413b87970ade 0x114c0f1821d043e)))) (q (q (q (w 0x14c426784d309a2 0x1a3435286d90a5e 0x6444d8866b0f4e 0x1dbc0e687630c6a) (w 0x3ac56041918ff2 0x1a741d68917062e 0x734357864f0cde 0x5e419a8333055a)) (q (w 0x18742b485c881d7 0x78e31a84cf0a56 0x12641e484170a11 0x78c51884b90f8a) (w 0x3ac36986e30dfa 0x87c15681790662 0x78e092862e81d7 0x2c4c1cc827792fa))) (q (q (w 0x18dc04380eb0f2e 0x3ae3b7850302ea 0x2adc2b485e30aa1 0x1ff43738797062e) (w 0x1b1433482a5055a 0x73410f80eb1362 0xe640f140eb8ede 0x1e542678b190aee)) (q (w 0xd0e038897683c7 0x2b540928acd0aee 0x25f4459862f08a6 0x73403c81e30732) (w 0x1d8c15685bf0f2a 0x8741998b2a83c7 0x1b143f787b70cd6 0x73415681e31362)))))) (q (q (q (q (q (w 0x3ac281876f02ea 0xd0c0c941e38ec6 0xe441af81090c3a 0x15bc47882c90432) (w 0x78c3cb847d1626 0x64428180eb0f2a 0x1d8c31b86350ff2 0x15dc58c824081d7)) (q (w 0x3ae07587888323 0xc5c14988690759 0x1e9c3fe868d0d4a 0x1a920f1c6690cd6) (w 0x8441c283ad143e 0x245c0b0816315e2 0x5e4199833503c6 0x9061568127039a))) (q (q (w 0x47c47083e9079d 0x84435f8af10926 0xeb419983850c8e 0x1e9c40f86a50d12) (w 0x21c0e689170cd2 0x47e1568747024e 0xdec0c884cf1615 0x2c745084343839a)) (q (w 0xe4c5918383899e 0x47c0b089690686 0x90410f821d0f2a 0x47e3b18747039a) (w 0x2bc403180e702fd 0xe9c15289e301ba 0x2afc0f183170666 0x199c331812700f2)))) (q (q (q (w 0x73448b86690ffa 0x1e542b787ea80c7 0x1d1c3b18063043e 0x2c2c557821880c7) (w 0x2c4c0e687750706 0x11f403181610c6e 0x1dbc030811f0f2e 0x5cc01f825e80c7)) (q (w 0x19cc260837d0d06 0xcd41c0838504ba 0x1a243f782950666 0x1d1c0e68195055a) (w 0x14bc281897c81cf 0x2c4c3ba83830432 0x1d8c31b80e70f2e 0x1b64352866b0d1a))) (q (q (w 0x73409389b10f4e 0xb403080eb00c6 0x28c2031c7890ede 0x1b4c38386951262) (w 0x5e4344828f0d4a 0xce426a8127039a 0x1e5c2ce8b3681cf 0x1e6426a833901ce)) (q (w 0xb43b781cd0ec6 0x11f4579406380c6 0x149c031878881cf 0x11c406c4063832a) (w 0x2d340ae806f12ee 0x25c1ac802f0266 0x3ae4b2800880df 0xd64367839900de))))) (q (q (q (q (w 0x2c6410c406f8c6a 0x16842a48977131a 0x18dc59d80cf0b2e 0x1b3c0b9805b00ba) (w 0x47e0ca863506b2 0x16841bf89770b21 0x1b3c00480cf04da 0x2cec5a6863506b2)) (q (w 0x18d456c411f823e 0xe5c132837c82f3 0x184037811e82ff 0x362037c063005a) (w 0x27dc2bc411f88a6 0x18d44018133120e 0x9064fb8a9283c7 0x241c147c2eb01d5))) (q (q (w 0x262c1cc866106f6 0x5ca0f1c63503c6 0x20da1a1c003000a 0x2cec10c8a930726) (w 0x15942a485968707 0x35c221824704a6 0x1741c1803701b2 0x5cc048805b009e)) (q (w 0x65431b86350d9e 0x18c03781e3167a 0x1a7a027c061005a 0x2460ae81550956) (w 0x35e017813310f6 0xe0e10c8a93155d 0x1354156811111a5 0x15243cc8797155a)))) (q (q (q (w 0xdf42cb83810c4e 0x33c136840f0b3a 0x35c004817f0f12 0x1d8c31b86350d9e) (w 0x13c42b81e3039a 0x18c016806100de 0x59a016c1950a4e 0xbf410c404f808e)) (q (w 0xcb400c809080c7 0x1be31a813310f6 0x65401684310a4d 0x33e2bd861c805b) (w 0x35e1d185170b55 0xeba0bfc24b0659 0x18c31641e39152 0xe461f8802c80c7))) (q (q (w 0x5841d1c9690431 0x57432682590336 0xc1414b81110d1e 0x1fb40c88795043e) (w 0x22c31a86510662 0x9662768b190ede 0x1e5c1b3857b0fd9 0xe041cb89130432)) (q (w 0x73431a8b1904b2 0x2ba212cc76309da 0x15bc2a48af30b3a 0x148431b86350fda) (w 0x9dc30b8942874f 0x247c31b863501e2 0x1e5c39083a706ce 0xab415281cd032a)))))))) (q (q (q (q (q (q (q (w 0xb41c882590556 0xa62078c76300c2 0x1ff4346831110ce 0x8d212cc6690cd6) (w 0x93400c84b10ab6 0x1fb430d815d02b2 0x4d41ac832d0d9e 0x18431a84ed01e2)) (q (w 0xd545564019805a 0x643cc40f18af2 0x5d4027819a8033 0x48c4cd88790f4e) (w 0x1edc1c086a5023a 0x22c0e68651075e 0x23940b3404f8672 0x96434c819b0d1a))) (q (q (w 0x23b4091811d0fc6 0x16742b8411d8672 0xbc408e821f0f2a 0xe0438c8175070e) (w 0xa9c04581cd032a 0xab43cb82ab0e42 0xfc43b7804f0552 0xb400c86010ec6)) (q (w 0xeec26d860a809f 0x1e542b286bd0ad2 0x87c1e283d108aa 0xa6421d84370436) (w 0x48c0b380470092 0x66c0ce845901d2 0x1f0436187b90fea 0x1a9435486ad0f4e)))) (q (q (q (w 0x13c4cd83ab02ea 0x18dc31a876f0672 0xfc404584b3039a 0x1263b1802d0032) (w 0x2d2a027c59d1471 0x13c51c87970b32 0x62c2bc82e706aa 0xe0430081cd13ee)) (q (w 0x8a08ec1350ec6 0x2932027c04f0b3a 0xd2c0c5859d06e6 0x1e5c0278399072e) (w 0x244c09a86010a42 0x641f88049023a 0x1e4c0e68763005a 0x95c12485608033))) (q (q (w 0x1e02016c6370c6a 0x28ac0d74049868e 0x552027c16912ca 0x18dc4f5411d806e) (w 0xc5c090887084b3 0x178c19a8333070a 0x1a942aa83af075a 0x1a2c3e087fd0dce)) (q (w 0xf2c12c825d0526 0x2143ca8549043e 0x10b406c40858112 0x25dc2d0862f14be) (w 0xbc042819109f6 0x20439081711086 0x21603c804f0e8e 0xdf40d7826d1455))))) (q (q (q (q (w 0x13c3a381d9010a 0x14b2042c78900f2 0x1fd428184b90866 0x14434d818f0da2) (w 0xb7c0888a2b0626 0x5a41bd837d035e 0xce40f181d90e8e 0x1e24042879909aa)) (q (w 0xd1c03087630eaa 0x14603c80190092 0x2165398b1f1631 0x210c10c836710ed) (w 0xbb41bc837b04ce 0x2ba027c129009e 0x140798367023a 0x25a4176826d0432))) (q (q (w 0x6ac0d6837b06fa 0x18aa027c085009e 0x15a42f385610b0e 0x1ee43ca860b0c12) (w 0x1a5c345821b043e 0xdf416f825d052a 0x7643a3816906f6 0x1e6426a833903c6)) (q (w 0x1443aa8789009e 0x18dc31a83470ede 0x13e03080190ec6 0x5a40b8806f0011) (w 0x22028c6350d9e 0xdf44b4826d169a 0x18d41ac86cf00a2 0x1be03080190eaa)))) (q (q (q (w 0xbac02885c30011 0x15e40c58355120e 0x1d54098806f13ee 0x13c03080190c6a) (w 0x1462918754809f 0x33a027c019009e 0x182a037c63506ce 0x1e5a042c33909aa)) (q (w 0xffc52f4089855a 0x2244978af30b3a 0x13e02782a50ec6 0x1e62067c54f13ad) (w 0x4863b7811d8672 0xeb409682910d59 0x1e5c3a3845b03b2 0xe041c983970092))) (q (q (w 0x140c59641298732 0x4840ec84d50fee 0x1e243cb87470f32 0x4a61cc81290092) (w 0x174c0378a530e41 0xeb435687f5123e 0xe04024874703b2 0x23dc042406f8732)) (q (w 0x1e6448f899309aa 0x1fd431b80490ede 0x4b635486ad0f72 0xe043a381d9075a) (w 0x4a403787890732 0x1232037c0190ec6 0x18dc31a857b06ce 0xeaa094c2a50432)))))) (q (q (q (q (q (w 0x1d1c09081d9025a 0x29f2090c3990702 0x175407080df009a 0x4a4090878881c3) (w 0xe4c1cb806f0112 0x1be02780190ec6 0x1be037801900a1 0xd1c3ad8afd0ea1)) (q (w 0x76410c835501de 0xdc07040898e82 0x116c38a875b059e 0x124299845308ba) (w 0x18dc1d686ad0fea 0x149a077c74103b2 0x1c5401b80e108fa 0xa9415682ab0eb6))) (q (q (w 0x2243ae84d501de 0xe0431b87530432 0x2261cb83990726 0xd54196824b0121) (w 0x22409882190316 0x18d41c98399072e 0x13c03080190ec6 0x6600c805100de)) (q (w 0x572027c6350cd9 0x643c9405182fe 0x18dc52440198eee 0x1be24886b280c3) (w 0x1d12044c0610431 0x27dc10c40918382 0x3be13e821881c3 0x4861c781251471)))) (q (q (q (w 0x1c4a092c39f1519 0x1d6a094c1c10396 0xe244fa412d9556 0x85410b82d682ff) (w 0x63e4ed862e8317 0x4a609486ff0e29 0x24d40c8c2470659 0x18d40f581310772)) (q (w 0x22c43cb41ad86a2 0x216436c85310a06 0x8620f1c66b0f4e 0x8044f8817f10a2) (w 0x1fc413384888497 0x86212cc24b14de 0x14ba0bfc1eb02fe 0x56c2678a030dc6))) (q (q (w 0x5cc1de8a81007a 0x9741bd83430a32 0x17bc18382fd0372 0x140c3c988c714ca) (w 0x18bc31583b50432 0x2184152838f0b3a 0x96416682c702fe 0x643b189090496)) (q (w 0x6412c82c70fe2 0x7ac468817e807b 0x99c3508af682ff 0xecc10082d704b3) (w 0x24240bf838f076a 0x9de01e80190c6e 0xd6c1c7876d0fe1 0x20e213bc01904ee))))) (q (q (q (q (w 0x6413b836103d6 0xa9e1c780188523 0x2d0c12e859908e5 0x66c0b087971076) (w 0x1e143aa81e383c6 0xed40dc879310c2 0x14ca154c3b3054a 0xa9c15442f1956a)) (q (w 0x9dc1b08291124e 0xf600c8763007a 0x2a1c17382590431 0x29fc1d986370a4e) (w 0xf41a8890902fe 0xb340d6417f8032 0x271a0d6c927121a 0x1c543a9875d09aa))) (q (q (w 0x29ba12cc12d0eb6 0x18d409a832d048e 0x5fc0d6852706a2 0xa1a01ec019007a) (w 0x5fe3b787210396 0x18bc315840d1129 0x80416b828515ee 0x6b631b83b50766)) (q (w 0x92c542850302fd 0xf43ce8763068e 0xf429087890032 0x7dc090417f8f26) (w 0x1fc40d641218736 0x5fc1c781211136 0x78a090c019007a 0x1e5c39082a108d6)))) (q (q (q (w 0xd1c0bfc38f0252 0x1d8c53782a5059a 0x48449383611212 0x1e4c01e85250032) (w 0x2a4c099844a8243 0xb1c31a86cf0af2 0x4841a88a7f0766 0x242453f81ad0032)) (q (w 0x640908351007a 0xb341a88a6e835b 0x78e00c81ad0242 0xd1c53782a502fd) (w 0x14941a88909124e 0x78c00c8121035a 0x663c98763007a 0xf62f684030c59))) (q (q (w 0x4860e681c70e65 0x1cb2031ca8b00c5 0x1f5a0bfc1cd03be 0x1c843cb819d0f92) (w 0x14843c484d70542 0x6b408c8788835b 0xed40fd87390a42 0xa3400c8353100a)) (q (w 0x2c6a0d6c3a10a52 0x14cc2978469082e 0x20840ce87a70db2 0x78e08c82a10e42) (w 0x7de16282cb14a1 0x78c0fd83b7076a 0xe843c481750f32 0x14a414680190e6e))))))) (q (q (q (q (q (q (w 0xa3400c81ad0e72 0x6b63aa85210a52 0x72c0e389f30e21 0x93c1a4834703c7) (w 0x6b40dc83b7076a 0x14a414680190742 0xb1401e8218835b 0x25c41da820b0596)) (q (w 0x20dc53d832a807b 0xed41058a9506f6 0x382125c6350766 0xa1e1a48277869e) (w 0xa46294838f0496 0xa441a9838f0079 0x148414680190c6a 0x1caa01ec529035a))) (q (q (w 0x1d020d6c1c70382 0x6b60d6872d03a6 0xed41d982d10415 0xf601e87768383) (w 0x3b6076845b11f1 0x9da148c5290a4d 0x1e5a13bc34906a6 0xa9e1f8808b11f6)) (q (w 0xaa642887490415 0xb4639a84e10f0d 0x5841548a4f054d 0xa3400c86610432) (w 0xd3c1a485290522 0xa9e1a4834f13de 0x14a414680190495 0x2862125c38f054e)))) (q (q (q (w 0x24b4316862b09c6 0xb1416582190bda 0xd4c1da83b30416 0x64148824b071e) (w 0x6b43aa8529051a 0x6b6294828d0032 0x18c40681fb0f09 0x140c31780b91526)) (q (w 0x1e9c36c852f0a66 0x5843c0808b0336 0x1322031c3a10cc2 0x18b405c831b0d26) (w 0x10e428183c50c5e 0x2e631a845b14ce 0x864545818510a1 0x1fec36c80b90e7a))) (q (q (w 0x22c0cd866b0f4e 0x58403184cf05a2 0x14a414680190cc2 0xd3c1a983490742) (w 0x2e60fd8ad280c7 0x2e42d382c71115 0x35e1d0863701ae 0x18e0d680630521)) (q (w 0x193c3378aff052d 0x1e140c7424b8c6a 0x14a406b8291850a 0x138438842a78742) (w 0x14c4168845d0e52 0x140c49f42a98a5e 0xb5c3ce82190552 0xa9c294828d0032))))) (q (q (q (q (w 0xecc1da81fb0dc6 0x27fc39e42a98742 0x133c28189d70c5e 0x94c3c285330a62) (w 0x1b8c37e82a9059a 0x7ec15288610496 0x6403183b50766 0x6b41d08529051a)) (q (w 0xd241a781e280c7 0x18c0dc83b5076e 0xe84294828d0032 0x166451c4063835a) (w 0x4b43ad81e393aa 0x2e406b84e10e2a 0xd4c1a782190eba 0x1cb40d683a10692))) (q (q (w 0x18c294828d0032 0x193c361873e8173 0xa1415386e30db2 0xed40fd86370432) (w 0x35e1d083b3054a 0x1d64270856b138d 0x12fc4eb85650eba 0x18d41968637097a)) (q (w 0x35c12382530a4e 0x64396878b0eb6 0x1c541d982a50a52 0x35e1d083b503f6) (w 0x105403586570421 0x10dc0258273047e 0xa5c14a80bd0176 0x1b64327865d0d86)))) (q (q (q (w 0x1d7427085330dc6 0x35c177818b0f3a 0xa94430871508ba 0x2e41da83b303f6) (w 0x1cb40d683a102ea 0x1d44294828d0032 0x7dc38a406b80c6 0x6e40ee83b5076e)) (q (w 0xe84031872d00d6 0x14a41468019035a 0x272a01ec03d0eee 0xe845544063869a) (w 0x2682035c3530432 0x1ee43cc86090bce 0xd4c198839f0db6 0x35e1628ac28173))) (q (q (w 0xecc0d382a512e9 0x2e2096c635076a 0xe7c09683530e6e 0x148c294828d0032) (w 0x1c8205cc6e30c9e 0x2e406b812d8102 0x14ca05cc219073e 0x14a439b81250f0a)) (q (w 0x20141488970835b 0xe7c06b81ad06a6 0x2e410c85250a46 0x124294828d0032) (w 0xb9c19540b9832a 0xd241ce83b5034e 0x64205cc6350172 0x18d41da83b3034e)))))) (q (q (q (q (w 0x7bc4814191869e 0x2e41c78190834f 0xedc1a4806a8173 0x1ae05c81b90742) (w 0x75c39581dd0e25 0x8641cf80d68323 0x641a4806b0322 0x1ae05c8529051a)) (q (w 0x6e40358a7f0769 0x69c0c8406b8172 0x2e4035834f120a 0x1ddc294828d0032) (w 0x16644ea403d807a 0x2e6096878080d7 0x1c8405c82af052d 0x5a41be40d78f2e))) (q (q (w 0x3b60768796825b 0x64643087851605 0x4920d3c3a11365 0x17ec1e64125842e) (w 0x75e54a8914835b 0x7020fbc5fb0d6d 0xd2449f83b5030a 0x494549837b0432)) (q (w 0x1e02092c38f0f3a 0x3b626b81c701da 0x2a0c16b81fb02e5 0xd24516826d076a) (w 0x2a4c10c837906f6 0xe3c38585f713ee 0xa3409280ed03ee 0x52c1d2803d0a52)))) (w 0x1db 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(6,1188999232510689289),(7,106690950599778759396786201),(12,123160269013145),(17,129757338853557),(22,1040455773703315625),(30,1004403328727646255),(33,10551893420373096783894),(34,11143175519600959127590),(36,14965915678),(39,9187577549626411516057),(40,609131788111892356002198266006),(43,1013431974566813853),(47,1071986468854546636),(48,15168430253),(49,1121531561642483893),(50,15717511525130361974661126),(51,130857051988138),(53,71633024213224982548054033),(55,26297199078447575642226694),(61,12322888955985366491143),(66,113643491624268673533354039),(68,124259780690088),(72,7084252339176946802719),(74,1071952929722867847),(76,8191142586633432547473),(79,96217938935951),(80,716152614698401870),(88,927837191354318991),(89,1040450275608510671),(92,113259361722383),(95,370271081356612996638333846223948859146246),(103,886440331730425490280087830598),(107,11142914397690499817510),(112,16644473000),(115,132505044123793),(117,103364630298758),(118,3914958190339864872841145898754073),(119,98967926169768),(120,8523400165387574386838),(124,64986588923846341399109785),(126,14832787611),(129,47189459980612944594928172468646584326),(130,1841989291971141638),(142,136343804387383),(143,5903611203607747166289),(144,864774697848676383),(146,72846045642421774327201944),(148,711654512695975969),(150,103365502820509),(151,999886538719502471),(156,118208238706835),(163,9113587888804125139090),(169,4990042282019698238153872857251974),(179,126115634181390342),(188,8523400165938068398215),(191,711652310518341665),(192,106115221364881),(193,6789226075724801294471),(195,121508115734677),(197,1080963428250927248),(199,12987570780764187000864),(200,39881018441158405753972531368120541206),(211,106115221397649),(214,15503966391),(235,4990042273253842221698510474248337),(241,5030503101566216851838797198131217),(243,490943492311810092),(246,1013397337601654926),(251,127008492871863),(254,8302034720258042044561),(260,1121523865061089449),(264,222104838832168),(274,1040428282691272873),(288,136351724232872),(300,41210936177523363158068022637291110430),(304,1071960077219782829),(305,130857051742381),(315,12953526455),(320,1121528813870096557),(323,136352395370679),(327,846777347273367686),(335,1071960077219782826),(336,79167991570447),(344,11806208971389213605905),(346,106114953126063),(364,1080969475564880016),(365,11409768499),(376,240186966941090545589257764878),(378,127243722429311588778786836),(380,134155184021683),(383,15839207605),(386,23878056036510077672480790),(407,83571004678233),(415,1000352270272777440785355505693),(417,86871888846983),(419,14966972446),(434,1112510618559701134),(436,1116998273120780440),(438,11806208971939372072977),(449,100616858042522),(451,274748167525040156),(453,74054860457265503704383520),(458,6752314572629519728785),(465,12080971930),(486,16510673118),(491,1040453574210543817),(494,69823103782471361639809159),(499,569517707961641409315949715604),(504,14967038030),(510,1121531561172869304),(512,63174011941252126548869255),(526,1945608371244236832),(530,34156139369243293977493518),(547,74659766480804235693318312),(548,936862535504150670),(566,123709286916303),(567,132505379938511),(571,116562259992721),(575,16376537276),(576,123709286916241),(578,132506252378321),(583,4868367632043137990955483775762574),(591,9076766475296865173639),(592,15839346863),(596,120960843423932),(602,931034277164804046744938274886),(608,12617859219),(626,119311441690777),(627,9076811512392046551190),(628,9187478466036227449016),(631,136904298930380),(634,1099010815867715793),(640,74961702850856956909060248),(642,1837521980522823709),(646,1751930493697449994),(648,123709890822301),(684,299615645461891771489036132384),(691,4990062091780815740251609593356422),(694,36271648864101102147436584),(699,1121523315305160857),(704,136355885244596),(705,614092617278964055144870248646),(713,1107986124788383801),(714,15839346858),(717,46849454592792328503812110),(719,16175087789),(722,12684984488),(724,75264524673627465488638097),(737,12617728139),(741,132505379938449),(747,53175245728218750939590761496292098062),(748,4464634531228745654297),(769,1020099166546597742856454406176),(776,8228094634771757809810),(797,132506654736553),(798,71939572769261121201881227),(800,164380478373928),(801,222652312666118),(802,224851335921670),(803,224853617901608),(804,4340945734233459909459250740641806),(805,97020761645105967415173167),(806,3514655),(807,3547439),(810,3350793),(812,3481873),(813,3514641),(814,3547409),(815,3449113),(817,3416349),(818,34155991687194967395319822),(823,3547423),(824,216057524879400),(825,218256548134952),(826,19647258389713345988182033),(827,96718234826095207838384153),(828,218258695880776),(829,999887088878035091),(831,3350823),(832,222656742391880),(835,342314806319341578),(836,11806425149669892284448),(838,3481903),(840,69521167552049472674644102),(841,136355885244595),(842,3383607),(846,3547447),(847,116560246309013),(848,914334089859023004),(849,130857722667147),(855,3547457),(856,6936777499320352129162),(858,9187586540330844307622),(860,103366039691421),(861,224306009833544),(865,3383631),(866,14508844000472858901004302),(867,106115154485418),(868,3514703),(870,3383639),(871,1107986675685073043),(874,1040432681274720406),(879,13614206086488030568480),(880,4827763193918320751571526701154442),(882,3383655),(884,31435871654542306642878486),(886,8892330556458223788167),(887,11745411214),(888,1914091971287842864),(891,299615645646426766220542205984),(892,15680241428789941633041),(896,1855617744771940408),(897,36574286124867380446691360),(898,4888650045273050160963861810184224),(900,15839494337),(901,16510599375),(902,130857051201611),(903,34155733468823776722681870),(913,554660008826812758685718421535),(920,1116992773347090489),(923,1117015867252736089),(925,16510599343),(939,1121523865061171383),(943,864786795631353905),(952,1116998270905163831),(956,26296202859679909463449614),(957,8855301942176215605295),(962,1080977169931051089),(965,132504104632497),(973,6420237140058287759494),(974,16712081601),(977,14832836817),(978,1013416031648391321),(979,3383583),(980,2629919),(981,1445673074652561430),(982,1121520015226888345),(983,1616818657659502606),(984,2629935),(985,8781650092016234799246),(986,1950094376537817120),(987,19647110820264355939139598),(988,3449209),(989,12618009843415447429145),(990,36574286156377732283760672),(991,123705796796494),(992,3383599),(993,36574286124865180886564896),(994,12986944725439260139551),(995,13872496542763753201752),(997,9187586566722344911032),(998,4464580488031405129753),(999,71939277598836844201033870),(1000,490934144315260968),(1001,11142297321521979711530),(1002,1292559484488859662),(1003,12987016787981636935697),(1004,117655865139289),(1005,12987471686730588627024),(1006,113812808974422),(1007,71939388301816535211712654),(1008,968374535870169230),(1011,1364608281359892494),(1012,1013416029701980302),(1013,16175136976),(1014,9187586561773468582041),(1015,19647258394216945615552526),(1016,106115288629401),(1017,1085491219751624864),(1018,3514721),(1020,117659958239255),(1021,3481935),(1023,29319845686869884500394006),(1024,1013416029567746188),(1025,10537361542),(1027,123709555335328),(1028,123708950970521),(1029,15101305032),(1031,87420771614766),(1032,1445681871819423758),(1033,36574286084320138514333728),(1035,19647073926779507122053142),(1036,968375087236792470),(1037,1544765462205054998),(1038,1292563883072208918),(1039,3449175),(1041,26599578080272879938953242),(1042,932333094467453063),(1043,26296202859679909463449626),(1044,106115020226720),(1045,132504104665257),(1046,29319698144468883111936022),(1047,8781582520977380950175),(1048,213310893555784),(1049,135255903969495),(1050,106115221569709),(1051,12617924747),(1052,12953518240),(1053,12953403546),(1054,2892079),(1055,29319845722916825407553568),(1056,87421577412742),(1057,10671579270),(1058,130853696299174),(1059,1121528814205984976),(1060,1085473625686343855),(1061,19647258394225192422604814),(1062,29319698112943135964528654),(1063,968374535870070918),(1065,26599578080260235488075790),(1066,13208413754460270542886),(1068,3481969),(1069,1085498367248285900),(1070,74660209112577916204744856),(1071,8523395675534191083655),(1072,927828394320977935),(1073,7084382987553988771984),(1074,126447528566823),(1077,8781650092015765012561),(1078,12416622746),(1079,8191075032088930558091),(1081,87421577453584),(1082,13872496542762679066649),(1083,55616823422433217888854151),(1084,19647258394225192691040270),(1086,16175014092),(1087,108202661326189092844003375),(1088,103365502820491),(1089,1085473625686335657),(1090,130857051578507),(1091,135804853903499),(1092,130857051701357),(1094,130857051480203),(1095,96718529974000387191210001),(1096,16175087786),(1097,14764908653),(1098,1103505068840812700),(1099,16376365117),(1100,11806907063417927303200),(1102,16376537308),(1103,16712130787),(1104,16577749175),(1105,136355885293748),(1106,279794095952431733781381193750),(1107,26296534923593984359268377),(1109,1071952929991499918),(1110,132506655113399),(1111,8892330556458223648903),(1114,1117027413601517748),(1115,13872496542762007986201),(1117,8855301948225745174700),(1118,609136020754357694537386868870),(1119,74357129229034160458449031),(1120,121510599164104),(1121,74962293218737005958660296),(1122,9076766473647597731975),(1123,16443154602),(1125,9187586566172521988309),(1126,591804859134307083280771825798),(1127,106115221528730),(1130,10551785325185745502233),(1131,12987016787981636993041),(1132,29319698112917294823981078),(1133,123705729687699),(1134,12986944727638752886809),(1135,1121531563521802409),(1136,26599578134303431016529942),(1137,32946327979816185804161037),(1139,29319845722898681519357974),(1141,16577749207),(1142,16926990841650492131688462),(1143,9187564047074940551344),(1145,869298094524833945),(1146,123709622419609),(1150,1040449725517127830),(1151,8781650092566124912779),(1152,8892402627248079167657),(1154,106115221414045),(1155,1107986124989735047),(1156,106115221397657),(1157,4464548965583463874585),(1159,9187577554573475643545),(1160,12617359453),(1162,74357424237336549335089320),(1163,10551929453568162258970),(1164,609138438975003871660595593416),(1165,1121530463808970968),(1166,103366241018003),(1167,1548456),(1168,11437373169657520209951),(1169,9150670557827942711496),(1170,8781618567368733237383),(1172,1445681871819456550),(1173,207996898847095434571656912911),(1175,16175136944),(1178,72542670448848202592682128),(1179,16510623951),(1180,10552235715936553009183),(1181,34155991687204313848217632),(1182,594269556353898501132059508880),(1183,16175038645),(1184,136355281338580),(1185,14832697501),(1186,1121523314298642585),(1187,9076798002144061587654),(1188,1085498367919333552),(1189,15839084619),(1190,62871706699349633019265160),(1191,100949106403997718168330257),(1192,16510755038),(1193,13872496541113814548563),(1194,1504313881341321230),(1195,1540295399897227286),(1196,9076870067985174831270),(1197,15503966423),(1198,8523395679932774604935),(1199,103916064104594),(1200,819753549881884818),(1201,1661881594719895584),(1202,12617752715),(1203,74357129089431368774181011),(1204,1417370),(1205,12953428122),(1206,16711999710),(1207,1441253589946695712),(1208,1121502422705299632),(1209,609138438975003871658447847592),(1211,136903761952921),(1212,1071980970356891848),(1213,1802413),(1214,16711909557),(1217,103366308298922),(1218,1107986124788383891),(1219,1612416766616059942),(1220,16577749159),(1222,1121523315305275561),(1223,1121531563320475817),(1224,132506722246868),(1226,12618608822715979259926),(1227,9076798001593970114583),(1230,106115221553325),(1231,8781713152856848720072),(1232,16376103085),(1233,13023910282176974159889),(1234,34156139337732942207516704),(1235,136354543075528),(1236,1017935575536754827),(1237,5030646720749273548756726855639238),(1238,1008927826257715356),(1240,10551929453568162258958),(1242,1121502422705299616),(1243,132505044066449),(1244,34156139369260888915304480),(1245,14564352146),(1246,614092617278964055144870387910),(1247,136355616882893),(1248,4103816289604221638392339583088330153618685962),(1251,34155991763778151360233489),(1252,8191178615430451511443),(1253,1121531561642492085),(1254,1121520017173250208),(1255,16926990841650492131713038),(1256,65288783476248604570755208),(1257,136905171386551),(1258,34156139337730741036646417),(1259,1121523865061097655),(1260,234211372765085706),(1262,11946811546),(1263,11946639499),(1264,1445681871819456526),(1266,129757473317052),(1267,1040445877024710791),(1268,12617900186),(1270,1112513366600269962),(1275,2031789),(1276,106115154485424),(1278,134702389682322),(1280,106115221594272),(1283,1112507318346915992),(1284,4503205017412707021638867528794246),(1285,18438037404183536125165574),(1286,1040432681274695830),(1287,118208171532426),(1289,83569393803297),(1290,594269556464551942327150837904),(1291,74357129229024814341152903),(1293,1099001468609331356),(1294,767614103938161574013628104726),(1296,132504104665261),(1297,1445686270402904102),(1298,9076626847212990881930),(1299,41210956519377666033007152452238696590),(1300,1360178899908419626),(1301,87421443301514),(1302,869298094457921712),(1303,13577312602188029493265),(1306,9187586534833151950998),(1307,114912791191690),(1308,136355281076404),(1309,1013416031648415903),(1310,999886538719518862),(1311,135802102669485),(1312,1112502369940488330),(1313,12416622762),(1314,1071958427885191337),(1315,100067639140522),(1316,15973761197),(1317,1108013067185733798),(1319,136349643186265),(1322,124258639798410),(1323,87420973490319),(1324,106115020218528),(1325,36574175493945280184918033),(1326,106115288719532),(1327,129756399468732),(1329,8892402629997260906665),(1331,12987016787981905813536),(1332,13577348635934797389872),(1333,111225640025577860217970735),(1334,132503232192657),(1335,12953518256),(1336,1121528814205984944),(1337,16712040629),(1338,16712081589),(1339,8191178615430451511449),(1340,130854501613743),(1341,711654513434615946),(1342,1067447680156934282),(1344,103366039625875),(1345,569508035411287266775788642451),(1346,16175038657),(1348,130856984961207),(1350,1117025211356971181),(1352,12617924651),(1353,100617327837352),(1354,869295345410384017),(1355,9076626847213393461383),(1356,1117008718682546331),(1357,103366509641898),(1358,1121531561978273976),(1359,1107986675684991111),(1360,7674777890850203615367),(1361,103366375325843),(1362,124258371362986),(1363,124256559349899),(1366,1040432681274671254),(1367,12148162714),(1368,12953469098),(1369,16376496321),(1370,1589797059895312398),(1372,279803768724178316658479456278),(1373,12322780866295170981919),(1374,100949106358957323512569887),(1375,11437373169657520111647),(1377,869298093987979409),(1378,11806425149670160719904),(1379,26296534901072137126412313),(1380,11806208974138932191257),(1381,19647110815760756311769105),(1382,4868293345967603203088656224075916),(1383,1121498024121827481),(1384,136901614207129),(1387,999902482107981981),(1389,86322065784966),(1390,97023233508805795637493792),(1392,1103480875222524053),(1393,75264672189037656981840017),(1394,13577312604388260708369),(1395,1013431976714248337),(1398,1121531013564604623),(1399,1360184397399375886),(1400,1823983689688825871),(1401,16174940336),(1402,91580595456840136128995375),(1403,130855441146029),(1405,824242854582894726),(1409,29319698112917294823948302),(1410,1000352268206467375606297526301),(1411,65288783422201560281809041),(1414,8781582520427289559175),(1416,5050929127934556985538511864529048),(1419,1121531561642467481),(1420,1121518917258748057),(1427,136355281076403),(1434,101717107900569),(1437,122609439449244),(1440,711654513434574991),(1442,23878683284360327426474001),(1443,1292595222710714416),(1444,465499610504731267044357824544),(1447,40877493286873443930350338685677068302),(1449,274750916236992540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1199742,get4 s1199742 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1199742 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c843cb800f11ad 0xb2c166820b02ea 0xd3c1c78a6f076a 0x52c29484d701da) (w 0x9c45e400f838e 0x1c3a076c32d099a 0xf5c2c141c18116 0x1e420fdc3d9137a)) (q (w 0x2c0a11fc5fd0bee 0x1dfc125c08b08b6 0x2a544ce42918f1e 0x20d410c42a79526) (w 0x2bbc1d942a7854e 0x82c371838d0c9e 0x21843c289350a66 0x165a154c529051a))) (q (q (w 0xd3c41542c584da 0x4960a58529024a 0x168c45a839f1341 0xf40d642c7873e) (w 0x91c15442d1874a 0xcac1968a950436 0x2a5446682a68553 0xa440c881430596)) (q (w 0x25c431c82a90222 0xf414685f706a6 0x75a148c38f074a 0x4440c881d78596) (w 0x6461468a6f0552 0x642153c34f0431 0x26e20c8c9f714ba 0x1dfc2b581c10e1a)))) (q (q (q (w 0x17f411f878d0f1e 0x152414881910c66 0x6144b5419185a2 0x2a54549820b12f6) (w 0x26d43ab8253122a 0x7061c7835312e2 0xcac19682471525 0x704527429194de)) (q (w 0x64426784e1047e 0x52c294828d05a2 0x496092800f038e 0x1c2c0c8c5fd0f11) (w 0x3c09283a5007a 0x4965418172801f 0x706558837b04da 0xb5a007c00f0ea9))) (q (q (w 0xabc2e4423f850a 0x8d2154c56b08d6 0x1bcc2e442ef804e 0xd3615789c68697) (w 0x1ce21adc7e70529 0x140c2cd4361801e 0x218413e87091076 0x7dc16b823f0f0a)) (q (w 0xe9401e828d115a 0xe3c1da81b914de 0x288454981c083ef 0x1a842ca41c1871e) (w 0xb5c11fc23f04fa 0x29bc14681f70382 0x7de1b08909071e 0x66c33586f10f2d))))) (q (q (q (q (w 0x20ec3c2886102c2 0x28e42cc85850e16 0x18e414881510eae 0xe3c1da81b9054a) (w 0xd841298213042a 0x7dc16683a5007a 0x2b943d0438994de 0x1a842cb43918e52)) (q (w 0xa5412e839b871e 0xe4403e86fd0c9e 0xe4653782a50e52 0x14cc2e384d50f1d) (w 0x1a3c3e087f50de6 0xe7e3c28861052a 0x14cc03e84d50e3d 0x1bec32787f5052a))) (q (q (w 0x1b821d0c5c70dfa 0xe7c3cb83a108a6 0xe6c12e858904da 0x17dc51c85990722) (w 0x15241c486330bfa 0x7dc10a82cd035a 0xf414683611212 0x6e453782a5074a)) (q (w 0x4920fbc38f076a 0x2ac41bd826d035a 0x7dc0d382cb152a 0xe9401e828d14de) (w 0x602092c277071e 0xb340e0418186a2 0x8620fbca6f115a 0x8fe0c5838f047e)))) (q (q (q (w 0x17dc3ab81510521 0x5461a8838f076a 0x9642fe81350521 0x94c0a8875d0ad6) (w 0xb443ac823f0426 0x242409481f70eb6 0x1cb41a8818114de 0xf4146800f024a)) (q (w 0xa2453e400f874a 0x4a61838ae0824b 0x1ad20a8c5250dd9 0xa343bd41818bee) (w 0x9662d78900847f 0x1eca13bc5f50fd9 0x16f458642898b6a 0xb1e10b82c685a3))) (q (q (w 0x18f21b0c0f71501 0x85c54643898b6a 0xe6e07d8a828723 0x7f21cfc5fb0acd) (w 0x72433a41fd83ea 0xe9e0e48aca8743 0x7ea076c5fd01d9 0x73c08141fb8a42)) (q (w 0x2562db80948207 0x7ea0e7c2c90b51 0x1b1c10c41fb8bf2 0x254451f82188593) (w 0x4f409b80088773 0x68c45f884e826f 0xbc21ddc1410bfa 0x1e400480a70f0a)))))) (q (q (q (q (q (w 0x161431c8325036e 0x2a4c51c826d059a 0x97413e82e705d6 0xe9401e883b06f6) (w 0xa940f781b9071e 0x14a400781eb0e6e 0x1e5c534879885e3 0xf3e42c87950793)) (q (w 0x16643cb89d50e41 0x1cdc152818b1472 0x17bc28c43d18a52 0x8642c6862b0846) (w 0xf44166859d150a 0x6b414885490c66 0xa3417881a113ee 0xe3c1d2803d0a52))) (q (q (w 0x7ac0f781e50372 0x2892178ca6f001e 0x233c10c824704da 0xf462fb8a6f1076) (w 0x14641f4c4230b29 0xa1413e862f153a 0x62c1e881a10522 0x29bc17885f70f3a)) (q (w 0x7941c78529051a 0x862178c00f03de 0x9041bc427f84fe 0xd241a98a3904fe) (w 0x9061c782f1069e 0x9041da89b5050d 0x18cc4614241871e 0x146448a83bd0852)))) (q (q (q (w 0x18bc31584ad05fa 0xbc62358720850f 0xe761ce818b1459 0xa421e8c3491401) (w 0xe742fe89f7054e 0x904007814103de 0x17f44a84403851a 0xf41208403082b)) (q (w 0xeec4674403874a 0xcb440c829105d6 0xd4c219c1410bfa 0x9041d2803d0806) (w 0x295c49e4403801e 0x4e41da83b7050a 0x6d41e8838f1472 0x2a7c00441398282))) (q (q (w 0x6d402a85fd12ce 0x4e20a0c1410362 0x100c0a08353082a 0xa3401e800f0482) (w 0x7cc3c9400f874a 0xd241dc403d801e 0x1d5209cc1f7069e 0x3c3c94141807a)) (q (w 0x1c944a9872683ef 0xa9453742418e52 0x97413f8295069e 0x1e842ed86048773) (w 0x119435d44038b8a 0x88424885c70cfe 0x100c1f5854d0f3e 0x214c25b82410026))))) (q (q (q (q (w 0x207c33588590f72 0x4e08c819d0cd2 0xa5c00984d90f31 0x8ec1a78a6f054a) (w 0x1a341dc8ab11526 0xc2c08c819d0cd6 0xa341ce8a390b32 0x1e2439c82a1071e)) (q (w 0x6e414681ad0272 0x7fc1638141007a 0x4e0fb8205040e 0x20ea01ec1f30ea9) (w 0xbac12e81450686 0x1a340c0832d052a 0x674362866b0436 0xa942fb87390232))) (q (q (w 0x21843c4835314de 0x81c0ff81b9126e 0x7dc01e81f30f5a 0xde2009c0130bee) (w 0x16d4208403d863a 0x1ce209cc5950b1e 0x5063aa87210386 0xb220c0c0131071)) (q (w 0xd3c51c85a304fe 0x4c1e881810387 0xe3c4da4181871e 0x2112009c0130302) (w 0x220c0c2230b6e 0x4ac35841f785d6 0x9ac1644241864e 0xee62dd86388593)))) (q (q (q (w 0x163a009c0130ec5 0x53430243eb8b6e 0x19743dc80bd0c0e 0x117c51786fd0dea) (w 0x1ec0b18064829b 0x197436181970176 0x1bf437985e90cde 0x1fc22f85c9029a)) (q (w 0x1ee2dc81fa80cb 0x19aa03fc0eb0415 0x21843aa819d079e 0x15ac03240eb8372) (w 0x1d843a587430e2e 0x1d9c3b487650e5e 0xb5c0ff823b01d6 0xe7451c859900fe))) (q (q (w 0x4d40a1813b03ae 0xec421982910222 0xb1c0dc838f054a 0x4c2fe86390b6a) (w 0x29bc51682a68027 0x4e1c782c70026 0x4c1e881c30769 0x7cc28c4013871e)) (q (w 0x16340e085ef0846 0x16b42ce81850c56 0xf445578349150a 0x15241c882191526) (w 0x4e009838f1106 0xb1c16482bb0301 0x202c31740138026 0x4e0d6801280cb))))))) (q (q (q (q (q (q (w 0x156203fc1cb11ad 0x5fc3a740eb868a 0x1b410641218242 0x1c6a036c0df01b6) (w 0x4ec34840db83ba 0x7a433d414d85d6 0xdf41cb838282c7 0x65e1aa8b0682ff)) (q (w 0x5fe0bf82650705 0x7061cc828f06f5 0x6720e1c0130eed 0x116c04586030f4e) (w 0x15643ca41cb855a 0x70c3b18739068a 0xe6456b41d7865e 0x7640ef81210e56))) (q (q (w 0x70c00981d70372 0x9741c088788243 0x1e020ebc37f06f6 0x224c53541dd8712) (w 0x140c3dc88590f8e 0xeb441f86a90d56 0xab42e181fb8702 0x8360e187630f2a)) (q (w 0x7ec0fbc1f706f5 0x8343ca8763055a 0x26a43c0420d8386 0x72c46c845304cb) (w 0x72e08885490eaa 0x7742da8a9901d9 0x165c2ca85991372 0x1d8c2b585590662)))) (q (q (q (w 0xde42a4805500ba 0x221c19541dd80b6 0x15640ee833106e6 0x5c40e585490f2a) (w 0x8340b081c30ec6 0xa4c2cc8af48397 0x97410a821b1472 0xbac551839b0482)) (q (w 0xcc440182ad02e6 0x1e540fd87630ab2 0x72c3b182ad1086 0x72e09081c3041a) (w 0x99209ac1350f11 0x21642e4845308b6 0xeb43ca86ab0ad6 0xab42a485c30702))) (q (q (w 0x83a0eec7630386 0x1461aa8051032e 0x1a9419387c11451 0x97410c83ad06aa) (w 0xdfc5578381072e 0x2bec00482eb03ee 0x1d8c0e182ad03ba 0x164c37b41978242)) (q (w 0x18c40288599046a 0x125407e8693094a 0x17f434884c706e6 0x5b409a87950f12) (w 0x14a4009800702e2 0x5343c440518ec6 0x13540cb80510012 0x4840e181cb099e))))) (q (q (q (q (w 0x29dc0e0874080a3 0x7340ec81b90242 0x1d0207ec1c300a2 0x1d02090c17102da) (w 0x3f4090884115b6 0x70c02881d9039a 0x24a41d640518f2e 0x4864b185c881fb)) (q (w 0x29dc43780db0e65 0x7d40aa40db8372 0x2443a74135820e 0x65e319832c8123) (w 0x152410c8223154d 0x9a41be8393072e 0x152455241c180a2 0x704028805b00ba))) (q (q (w 0x9ac175837e80b7 0x16c02880090383 0x88c52283268387 0x13041c983970432) (w 0x3d407d85b704d6 0x14402d81c30012 0x7640e6874080a3 0x24656d805b8122)) (q (w 0x1e620e1c38112dd 0x53400441cb80a2 0x54e0a988bc829b 0xd54497824d064d) (w 0x20fc39c82a50256 0x1ce20eec2eb1216 0x204c08083450256 0x25042f385810962)))) (q (q (q (w 0x13540ee8503113a 0xe041c987890432 0x240fb814d05d6 0x27dc2ce826b04da) (w 0x4c3bb85491122 0xbf417c41018396 0x16b44428008829b 0x85417f828683bb)) (q (w 0x22441ba826b1472 0x7740b585490b3a 0x4040e585290a92 0x72e22084108203) (w 0x21bc0f081df0e21 0x36e0dc80db0262 0x7363aa81cd0eed 0x27240d880db0011))) (q (q (w 0x4c08081cd0372 0x2420eec84301b7 0x36c0ee805b02da 0x1ba02dc1010026) (w 0x1254462406f8926 0x285a048c49f000a 0x15f410440db800a 0x7761a286f68203)) (q (w 0x20420efc26b05a5 0x1bda0fdc689055a 0xa0c03b420d8b32 0x94c13e81de80ef) (w 0x77e2ea858f0ba2 0x1c72107c7710ed5 0x7863c1877303c2 0x8d63aa81bf0e8d)))))) (q (q (q (q (q (w 0x1eaa120ca130eed 0x1e4a132cac9022e 0x15ec1044269839a 0xa0e291895c8413) (w 0xa1e0e381171571 0xa3e24382030a89 0x2522153c81d0331 0x26b2164c59d0b5a)) (q (w 0xabc1a542d3877a 0x35c39087c108be 0xa7a17cc7970f02 0xa7e1d582a50702) (w 0xbf621584230941 0x10a197c83d14cd 0x197c354434b903a 0xa7e14f83ae8707))) (q (q (w 0x212416182610fe1 0x297c4914261871e 0x1ea456243918b3a 0x2a4c521832a8737) (w 0x74151439d8432 0xf3e17583210012 0x101a1e8c51f13a5 0x1dba201c021002a)) (q (w 0x1a845524407939e 0x9e42b6441584d6 0x672215c5c90b8e 0x115c205443380fa) (w 0x14c420d85c68877 0x106e23086d90de6 0x2f2225c08b0871 0x2b741d7445588d6)))) (q (q (q (w 0x118e3ea819c88b3 0x1c0a2446580fa 0xe0c0a741458006 0x8f4505414f8d12) (w 0xa5407480470022 0x193c0ce819b052e 0x23ba1c1c2f30cde 0x11c32244718b5e)) (q (w 0xa5c14a80e90022 0x1e9c3e080430336 0x17ac48d40118116 0x211c142847081d3) (w 0xebc1c183ac850b 0x193c2eb43838d5e 0x62406c44718d5e 0x346068819288e7))) (q (q (w 0x121e2a0818702ad 0x22da244c17113bd 0x1e9c3dc86a51132 0xeb2246c3450cd2) (w 0x1a9414b83af16a6 0xd6c33587a70d1a 0x1246156808b0336 0x213224cc5a10b29)) (q (w 0x23d42a3449f88b6 0x16644a544a58406 0x72e21081ca8957 0x1262259c63b0a91) (w 0xf3c1964499881a 0x16dc13582230652 0xbf435184108447 0x168c4bd89690942))))) (q (q (q (q (w 0xe0c37e43298c6e 0x14d4080880a897b 0x12fe4a285488203 0xcac17580f506fd) (w 0xb4207ac63505d6 0xc8e17580090646 0x131e2fb83570655 0x148c2fe83bb0659)) (q (w 0x18ba09fc13f02de 0x147431b805f0a1e 0x167416480648777 0x132600c8b1080cb) (w 0x66a268c4230821 0xbfc10c44d38cde 0x11bc2f5861f049e 0x138613e85cf0b9a))) (q (q (w 0x26fa107c731041d 0x12042a144e38a1e 0xe6402b450983e2 0x145e2f5861e80af) (w 0x14962f5850b0c51 0x263a293c485108d 0x3a4293452b8be6 0x13d627a861e8a4f)) (q (w 0xdb435687f5031d 0x1e0c0f082b90ec2 0x149c53884530e3a 0x169c14281cf0502) (w 0x16bc07487730432 0xcc448d85ed0a56 0x8620c7c5f30f96 0x17b40c7846f050a)))) (q (q (q (w 0x3a648d80e90a56 0x63e3f5857b0431 0x22420b8c17102fd 0x63c2ea827d0a92) (w 0x3a453a85b10b3a 0x63e576889c81d3 0x16942bd8a630c3d 0xe5c2d886270c4a)) (q (w 0x7862ce8a5e839f 0x3a40c78475039e 0x1634210805e81d3 0x18e2fb8062831f) (w 0x18c10c85490b3d 0x3a43c041cf8412 0x45c0e2881681d3 0x17b4521861a8413))) (q (q (w 0xa062f284ba84fb 0x6fc041850d0331 0x9960e28264837f 0xa7a142c51d0f01) (w 0xfd42af429f84d6 0x4ac078450d9232 0x25a402e84d08257 0x17631b8af712f6)) (q (w 0x1282293c54914a9 0xbcc3e844a18b32 0x1752296c27b075e 0x1d8a29ac47d0b62) (w 0x129214fc36d053e 0x37c21780390a22 0x62443640dd81ba 0x1c447a84a513a2)))))))) (q (q (q (q (q (q (q (w 0x250c25484fc80e3 0x47c3ff43f787ee 0x37a08fc111003a 0x41c0a4801d0902) (w 0x57c0ae82530216 0xdc0fa83670c3a 0xebc2e08532820f 0x1ee435286d90c16)) (q (w 0x862217c6690f4e 0x12bc08744a590da 0xe361c6837c821f 0x12a610a821705a9) (w 0x6227ec01909fd 0x22c4f044ff840a 0x822288c2ad0d12 0x1a7450e4547855a))) (q (q (w 0x147c00c454f8c9e 0xfcc24d88e28ab7 0x171c29880bb048a 0x106c22a88d70cca) (w 0x1a3c3fa865b08d6 0xabc14b87c10de6 0xfce2358530848b 0x114c22f82850a7d)) (q (w 0x106e267800d017a 0x202c147c4f7051d 0x231c315445595ce 0xbfc51c455f8726) (w 0xa942b487bc8ac3 0x14aa2b2c5d50ba2 0x16743178a390f46 0x15242b987eb042a)))) (q (q (q (w 0x18b40e184f48a57 0x17bc55941c38bd6 0x159e2ce82fe89eb 0x66c0ce81230209) (w 0x15b632a85048247 0x67e3aa87f9033d 0xebc02283350c81 0x93c0774045843e)) (q (w 0x14ca2b8c3b7076a 0xd04582457389ae 0xa8c02a83ce8683 0x1e9c0cc43cf8642) (w 0x160611a87768af3 0x164625c87f90ea9 0x164e244826d12c1 0xa4a16dc2db1241))) (q (q (w 0x16dc522459b855a 0x18242ef84b68b3f 0x235433487b9103e 0x169626c8117104e) (w 0x169e4148a590315 0x158454d824f04fd 0xe3c1db83b50b4e 0x169e43e80e884ff)) (q (w 0x97436189550b29 0xe045628b450d4a 0x2d1c0cd45a98c5e 0x25322d5c07d08d6) (w 0x94c3f545af8842 0x21b42b845b195e6 0xe641be81e5120a 0x1fe423241e582d2))))) (q (q (q (q (w 0x27f22dcc7210eaa 0x16f655985bb801e 0x170619b81170f6d 0x12862e384090941) (w 0x170e28981f90a85 0xeda2e2c4d901d5 0x142c29e8481142a 0x9ac2db88aa8b9b)) (q (w 0x18b446389828b9f 0x4b61cc812c8ba3 0xafc15c855f0431 0x1d1a15cc26b0b3a) (w 0x7340ec85d3825a 0xe542e841d9874a 0x144c3908a7906f2 0x1d5411a81c90732))) (q (q (w 0x1e4c404851f0652 0x6e413585b703b2 0x7542e9875483b3 0x210c04c43298392) (w 0x11543c94099825e 0xca43908099039a 0x6e413583a503b2 0xed41a88a9a8133)) (q (w 0x6e404c8777071e 0x268c1f9409984d6 0x1e9428185990f26 0xad4390814d0abe) (w 0x29e43cb82a50582 0x16dc1c78ab104c2 0x5d428c41d984d6 0x90c3158387095a)))) (q (q (q (w 0x171c2e4859904f2 0xbf41f986dd10b2 0xbcc23585290a06 0xcb41918a408487) (w 0x91c2e783cf00aa 0x18b416e89fd04c3 0xeb4198824312f6 0x1ddc2358add08b2)) (q (w 0xde44f4809903b2 0x1e5c152826b0982 0x2dc2db8a790572 0x27f452282608487) (w 0x29e44bd862d05ba 0x13041bc89e90b6e 0x12fc1f5426184d6 0x188446389fd0be2))) (q (q (w 0x9e613584c106f2 0x9444c183cf02b5 0x168c16e82150b3e 0x23d434f82790c56) (w 0x144c287850b1016 0x2dc121879304c2 0xde44f4809903b2 0x16dc53c82b904d6)) (q (w 0x23d401c815e8487 0x1d52130c2031016 0x200c0c48155023e 0xb4c01c812d03ea) (w 0x47e3c9850302c2 0x52439d845b07e1 0x10541a189890ffe 0x7a408886ef0eaa)))))) (q (q (q (q (q (w 0x13040af815b0196 0x2a4c15c879702c2 0x129c4a187930a06 0xbec130811f0786) (w 0xbf404c89e91486 0xaf415b8219029a 0x16dc53c82430e42 0xa9a0afc26b06f2)) (q (w 0x1d544ad804f023a 0x8dc0a4821b0222 0xbc37781591086 0x129c0af80c901a6) (w 0xbf4130811f0786 0x290c46382fb0ede 0xadc10c8a93029a 0x5841218721057a))) (q (q (w 0x29e44f483790982 0x7643bb826b0b6e 0x894293404f8132 0x9ac15e809d011e) (w 0x17d41e4408f8b9e 0x1fbc35587f910b2 0xacc3aa8639075a 0x1e5c2cc882f088a)) (q (w 0xfac552888d14aa 0x9342a48795125e 0x16dc14e8181044a 0x2640ec877704d6) (w 0x1c842e780790702 0xe4c1cb8219011e 0x243c1e4409d809e 0xfac064c5990c46)))) (q (q (q (w 0x16dc2a4879500ce 0x139405940d384d6 0x28344ee87f901fe 0x1fbc0cd811102c2) (w 0xb4405580090eaa 0x173c03c84990146 0x34c35287a7048e 0xe041d686ab10b2)) (q (w 0x94c04c81d90eee 0x291404e82a50572 0x9ac1c983970432 0x10da059c04f0b6e) (w 0x1e04069c45f0942 0x1aac36188590166 0xae41d687970d4a 0x23c390809d054a))) (q (q (w 0xe5c10c85cf00f2 0x1ddc02783810726 0x1e5a027c09903b2 0x23c49787210566) (w 0xe3c48f824d0eee 0x16dc1528a79053a 0x2ac208409984d6 0x19c552888d0eaa)) (q (w 0x86c3b785490412 0x16dc14e8181044a 0x264027873904d6 0x1b0c069409d8b9e) (w 0x2ae35588590d4a 0x17040b081c10edd 0x2a43aa80090336 0xa343c0880f0146))))) (q (q (q (q (w 0x76c2e780790132 0x13c39c808f0e42 0x26435280ab0f4e 0x23c39085cf00f2) (w 0x27604e82bf0f2e 0x9ac52285f70445 0x1e6402a89830b6e 0xebc1c0834513d2)) (q (w 0x1c840ed809d075a 0x9ac10a85cf011e 0x23e04c804f0e72 0x17ec549805d0771) (w 0x29542e085490ede 0x25405487550282 0xa6c02a8009014a 0x264027873900f2))) (q (q (w 0xde44f485b714f2 0x9ac047891f0982 0x8b42a48262812b 0xeba04ec5b71526) (w 0x4b4352874703a2 0x82418887550d2a 0x86c04e876f066e 0xde416f80950dde)) (q (w 0x1ce4135808f123e 0x293a047c099009e 0x15fc4ea84a70c3e 0x8bc3c98a1b05a6) (w 0x1e5c1c7884303e6 0x18e204ac1850372 0x82c20a85391312 0xb0439082bb012a)))) (q (q (q (w 0x5340c288c71486 0x16641618a591076 0x29e455882b50abe 0x25613585b7071e) (w 0xa8c02a809f02e5 0x29640a68185012a 0x2ac453c84c1056a 0x23c3bb838f1076)) (q (w 0x16dc135804f0132 0x23e07d8b40809f 0x2a4c2fe834f0659 0x45c08c876f0f12) (w 0xbb204ac1bb08c6 0x16f4007859d0316 0x81410087930133 0x1ce43f88a6f076a))) (q (q (w 0x1d8c004801d012a 0x9741c78079009e 0x80439c409d84da 0xba43cd80950ae2) (w 0x97404e800506c2 0x1d1c047896b1076 0xe3c03c804f0ec6 0x1fc447940958eaa)) (q (w 0x45c007876e813b 0x6e40ff84630f26 0xed417b8570813f 0x97404e8739013e) (w 0x13c3b1838d12d6 0xb1c1ce409d871e 0x2a6c1a9803d069e 0x16ec316403d871e))))))) (q (q (q (q (q (q (w 0xed40ff81850f26 0xddc401801d007a 0x1d5404a809d01f6 0xe3c03c804f0ec6) (w 0xfcc48885c6812b 0xba43c5879708d6 0x1f043fa86f30132 0x1e4c12e82950d1e)) (q (w 0x68c0f987211076 0x29bc1da81b903de 0xe3c03c804f0ec6 0x166452d8796813b) (w 0x95c3cc8a39125e 0x25ac3c9821906c6 0xec40f987210e72 0xe3c0f781eb0346))) (q (q (w 0x20ec0d4803c813f 0x27417b809f0ae2 0x24ba04ac38f012a 0xabc10c879704ae) (w 0x2b0c0d1872112d6 0xecc1db804f0ec6 0x101a04fc38f054a 0x1fc410c8739069e)) (q (w 0x61404740a38662 0x1d54051896b12f6 0xecc0dc82f7013e 0xb7c04a82a5076e) (w 0x256a04ac38f00f2 0x161c3c48795005a 0x1e6451c88b7043e 0xd3c1b185dd0ede)))) (q (q (q (w 0x13c3b182190146 0x1fc439c8331071e 0x81c3c9409f84ce 0xabc2ee872110ea) (w 0x1dbc3cb8799139e 0x27c4fc856706ba 0x19ac3dc868d0532 0xec41ad819b0cd2)) (q (w 0x97402787630372 0xcc41c7837b02c2 0x2ac413387f10e72 0x1e4c4008746813f) (w 0xb5c0e381bb0186 0x93c2b3830106b6 0x27c1db8571054a 0x97403c804f0ec6))) (q (q (w 0x1ce41c7837b02c2 0x29655882670fe2 0x2dc127856705ad 0x68c43983b70ae2) (w 0xdec02780a50eaa 0x2965588267071e 0x6e40d1835b0ea9 0x29453783b5054a)) (q (w 0x2ac41bd825d02c2 0xe3c03c804f0ec6 0xdf40b6808e814b 0x32c04e879b015a) (w 0x13c53783b5054a 0x29404a801f071e 0x92418c8232813b 0x25400f809d0153))))) (q (q (q (q (w 0x2a204ac04f014a 0x7144e7409d803e 0x1fe447e8794814b 0x1dbc0fd88ed043e) (w 0x7343df87928153 0x10c439c80a90372 0x1d8c3aa80b5014a 0x2543bb8079009e)) (q (w 0x9043c940ab8ede 0x6e40d8851f0ab6 0x25b429187888167 0x1dbc39c83690236) (w 0x1e4c17887da816f 0x1e640d8895b02c6 0x2dc1b3855b11b6 0x1a543fa87950626))) (q (q (w 0x7ec35286ad043e 0x1dbc03c80b3075e 0x1d8c04a8777055a 0x95c49787970156) (w 0x13c07d83a3049e 0x1400380ff01ee 0xb7c19882f705da 0x34e268862e816f)) (q (w 0x168c0048595014e 0x247c10c817104ce 0x47e05b82eb05ee 0x117c3ca856b1275) (w 0x1c843c08a4b03b6 0xab404980a70042 0x13c3b180950eee 0x166437e85c68043)))) (q (q (q (w 0x1c842ca847108be 0x9b404680590166 0x8400480a11086 0x1e40278763055a) (w 0x863cc80950eee 0x84096c92f0f2d 0x93c12b83550e72 0x274198811f06ae)) (q (w 0xc6c18e82eb009e 0x9d45354021816e 0x19f4342822104be 0x66c14a80470c86) (w 0x45408987a70f82 0x11c43db86a50dfa 0x1e5c156868903f6 0x93c12b8799125e))) (q (q (w 0xc2c198823b06ae 0x100c4a1409d838a 0x185426884410012 0x165402a808f0c26) (w 0x168c1be862f0c56 0x247c10c836f04ce 0x13c3b18739013a 0xbdc04a877700f2)) (q (w 0x2dc18d831d05d6 0x382010c0210eaa 0x2dc010835906aa 0x22842c7402185ee) (w 0x7c54f80b7832e 0xdf402a8009003a 0x247c10c82670b46 0x1c8c2d5879281c3)))))) (q (q (q (q (q (w 0x1c8416c875f0b86 0x11043cb80750b32 0x19c2cb858f012e 0x18d44508a411122) (w 0x7400a8a9f032e 0x1540478009044e 0x19e109876302c2 0x1e5c2cc864b1589)) (q (w 0x22442c787990f2a 0x18cc45085f70bf6 0x25e5a7879680eb 0x2402c85950b3a) (w 0xe6411a8075153e 0x1d8c033837d0702 0x2543bb8079009e 0x8417382eb01c2))) (q (q (w 0x15ac21240678eaa 0x28e42cc859d0f2e 0x2ab42fb87950f32 0xdc4004801d153e) (w 0xb9c03c825d04da 0x17143cb407585d6 0x22443cc87890f2a 0x22842fb85fd0bf6)) (q (w 0x16741c08096823f 0x16402a859506fa 0x71408f8a9f0012 0x1e43aa80670e72) (w 0xbac070821300ea 0x2543bb802105ce 0x1aaa033c04f0ec6 0x16741d687970df2)))) (q (q (q (w 0xe0419482ab0b32 0x1641be87210b2a 0x240508843011a 0x2543bb804f0ec6) (w 0x29c5208a9e811b 0x1d4033808d0006 0xb9c17580e10426 0x2543bb804f0ec6)) (q (w 0x46c3c440678042 0x27b439c88eb114a 0x5419481550f2e 0x21cc0d4859d014e) (w 0x157c02a88430346 0x257c176837d05f6 0x2543bb804f0ec6 0x19c3b7802105be))) (q (q (w 0x26242ab825a80eb 0x27b406380cb0a92 0x1e5a046c6351412 0x235c2b484530fd6) (w 0x1e4c26a80850fb6 0x1e64453873911b6 0x1fd44ad896d0f12 0x1aa435687950f72)) (q (w 0xaac42583ad043e 0x247c046809b0e42 0x13040d880b30702 0x1400380fb01ee) (w 0x1e4027876300ea 0x8416f80950eee 0x1d631a80670ede 0x2163f7830d1095))))) (q (q (q (q (w 0x2363b782ad0152 0x8d404689b70f2d 0x2d41c08399123e 0x3fc07b84c1015a) (w 0x13c3b18005000e 0xb7c04a877700f2 0x25e03a875500ce 0xab40aa85c10e71)) (q (w 0x1e5c00e8015039a 0x144c2ce80090f26 0x157c02a808f030a 0xbb41be82fb029a) (w 0x1d43aa809712be 0x1ddc03c804f0ec6 0x19c3b78021012a 0x1c8403f879280eb))) (q (q (w 0xdf203fc1f503f2 0x56c267807f011e 0xe0c39c86e302aa 0x1dbc01080790b82) (w 0xbb417d895f0eaa 0xab400a801d00ce 0x13c3b180950eee 0x7140aa873880ff)) (q (w 0xcdc052408f8372 0x56420288c0812f 0x1541be409b82aa 0x26c0dc807f0012) (w 0x1d5404b87390042 0xbec03c82df0ede 0x2543bb847f0f2e 0x18ac2d082ed029a)))) (q (q (q (w 0x1fe033895f13fa 0x23b40dc818d0b01 0x13430d87990672 0x52400484e500aa) (w 0x168403f8111003a 0x1ce403a80210c56 0xb7c3b78755012e 0x257c03c80950eee)) (q (w 0x19c17682fb13fa 0x56c0638158809b 0x1e6419c80aa80ab 0x15443e89770f2e) (w 0x3cc05680b50932 0x1400380ff01ee 0x1d5404b8739009a 0x2543bb8079009e))) (q (q (w 0x19c3b7802105be 0x11ac47e87da809b 0x1e4c39080af0f2e 0x236c0b1867b12a2) (w 0x1fe00380050ab6 0x229c3c4852312b5 0x87c3ca807f0e72 0x1ab434a87f50622)) (q (w 0x1e6419c83ab0d4a 0x1dbc16f87770ec6 0x2cc07f807500ce 0x13c04a80fb01ee) (w 0x1fe02684c10702 0x1334274870b07c9 0x2ba04dc52312b6 0x1ce42ad81630e16))))))))) (q (q (q (q (q (q (q (q (w 0x1fc04d8789114e 0x3dc26080b30702 0x1400380fb01fe 0xb7c04a8777009e) (w 0x1d4033876f0042 0x46c452407f809a 0xca40aa87890e72 0x6a43cb801501b6)) (q (w 0x210c0d188730356 0x27f41be82fb08fe 0x13403f895f05da 0x1ddc027876300ea) (w 0x1dbc01082df012a 0x107c296404d80ce 0x1bcc05d82b10b8e 0x1a3c3e0865b0d4a))) (q (q (w 0x2cc43c829508be 0x1e5c390823f0f02 0x11fc04980a7003a 0x13c3b189fd0012) (w 0x1dbc04a877700f2 0xdc4136825d00ce 0x91203ac04d06ee 0x1e4c390896d10ca)) (q (w 0x156c46d81630f32 0x1a2439c83390666 0xa543e086a50cee 0x1ddc03c8763055a) (w 0x2cc12e80670ede 0x1341bb807501ee 0x63a03fc04f012a 0x16c423f8a3915da)))) (q (q (q (w 0x1e5c2d6859d0a56 0x1d4174821900fe 0x1d6026837104ce 0xd6c371817b0a5d) (w 0x1e5c156808d0706 0x33410185b10f26 0x23c09a81550e8e 0x2d402a8037099e)) (q (w 0x3dc07982190f36 0x1d8c00282e901fe 0x9b412e8021009e 0x25c39c804d04ce) (w 0x19c3b780750eaa 0x1e404a877705be 0x13b408e868880ab 0x118c3e087f90d4a))) (q (q (w 0x23c0ad82ad052a 0x11fc00e80150f2e 0xbb44fe800905f6 0x1d5404b873900aa) (w 0x974136837100ea 0x84033876f009a 0x1e4027876305be 0x2aba010c0950eee)) (q (w 0x13c3b1835b02c2 0x84548802100f2 0x2543bb82ad0eaa 0x1361c9804f0ec6) (w 0x64c06280c100e1 0x1c843c981090a26 0x7140e481cd0e72 0xe4c02681b90b02))))) (q (q (q (q (w 0x1363aa80950eee 0x17c400e84b102ad 0x2b8c004803711ea 0x18b441b82190b42) (w 0x1e4c289897b0c5e 0x7341cc87390e42 0x6e42c081c50392 0x1d5401080950eee)) (q (w 0x58412e835a803b 0x1e402ac1d706f2 0x1ddc15687550042 0x740278763012a) (w 0x5840eb4067809a 0x2b1435287a70336 0x13400e80670702 0x1e40278763055a))) (q (q (w 0x1d5401080950eee 0x16602c81ca809b 0x152443c82a50c75 0x1642ca858d04ba) (w 0x1d8c1c0891f0b62 0x2543bb8079009e 0x2c202cc59d0b5a 0x152033c5cb08de)) (q (w 0x12b40338af3054a 0x1d8c02c862f08fe 0x2543bb8079009e 0x1e5c2ce87550042) (w 0x144c49f4067809a 0x16040e6801d0f26 0x254026879700ce 0x1360b5818c803b)))) (q (q (q (w 0xc1c026823500a9 0x29b4065891f08fe 0x14d415282cf0186 0x1ddc03c87630b3a) (w 0x2b43aa8021012a 0x740028007016a 0xe6c0cd404d809e 0x75c02a81610702)) (q (w 0x8403c8067855a 0x1ddc02687970eaa 0x1360278763012a 0x1ce4038c8090f25) (w 0x1340dc81c5039a 0x740028007016a 0x2543bb804f0eaa 0x1c8415581d6800f))) (q (q (w 0x1d8c0b781630166 0x13cc50d401d8ab6 0x5743cc891f0252 0xcc419c887702aa) (w 0x28ac00e8009002a 0x13c03c80950eee 0x5a40d180210912 0x15b4006404d800e)) (q (w 0x2f4298853307da 0x19643fa82970872 0x1aac35687c10d86 0x1dba006c45d0d4a) (w 0xcc40268075864e 0x52c3c9800d075e 0x1d1c0538781003e 0x1c8415581d702d2)))))) (q (q (q (q (q (w 0x28ac00e80090126 0x1e402787630912 0x1c04a87770042 0x23d4287862c809b) (w 0x5540ae891f0252 0x269a03fc16910ee 0xd9c046c4f109ee 0xde4521891f090e)) (q (w 0x1a943e0829504ba 0x13403f833106da 0x542ad81d70346 0x2404987210556) (w 0x122403c8a2b003a 0x13c3b180070042 0x1d1a00ac0950eee 0x5405981d502d2))) (q (q (w 0x7400480930e42 0x1ddc03c804f1456 0x1c0108489012a 0x1d1c28f8056802b) (w 0x7612081d10f26 0x1d2026c3990d71 0x1a941d78331066e 0x7c15582950f82)) (q (w 0x210c43981a904ba 0x7e03c837b06f2 0x117c21b84ab0b8d 0x1b0c42c80a70f02) (w 0x1aac421887306ea 0xab456281d70d4a 0x7c1c080590f2e 0x1c00a8739003a)))) (q (q (q (w 0x1e404a87770042 0x1a1a003c04f0ec6 0x2ec025841304e6 0x16c43cb4015886e) (w 0x54229845f003f 0x1dbc4e983c8802b 0x1e542c7821f0b32 0x16d42d889e70a92)) (q (w 0xcf417182f48043 0x19e40008673093a 0x1a40be825f0d06 0x2ec015804104e6) (w 0x1240108453017a 0x196408180150f02 0x1aac361866310b2 0x21e435286a70d52))) (q (q (w 0x1d8c155884b075a 0x1d1c1c08195009e 0x58448f823b0732 0x74421800b06ea) (w 0x61c787770e72 0x14c413a84df03cd 0x1e5c3c985c70a66 0x11dc23e847b092e)) (q (w 0x1e04024802108a6 0x247c0ca804f0ec6 0x1aac42c83751086 0xe041d686ad0fea) (w 0xe3c3bb8739003a 0x16742e38796802b 0x10dc20485950b32 0x150c21680768057))))) (q (q (q (q (w 0x7c428f80df01b2 0x16c43cb845b0f26 0x216400a802b08a6 0x21e435286ab0d86) (w 0x13c3b1884b075a 0xdd41cc8381000e 0xe3c3bb8739003a 0x247c00087210062)) (q (w 0x12cc44840019086 0x5615282ad0f2e 0x11e439b85330f25 0x28dc21f896d12b6) (w 0x16c42ca854908a6 0x229a020c59d1122 0x83c3c488b70bba 0x22842fc87990ede))) (q (q (w 0x10f421f8a4b12da 0x6840144057946e 0x10d401885af078a 0x279c3c080b90822) (w 0x15a42ca840900ae 0x1c2e385c90b32 0x1ee435286c30002 0x1e5c35588590d52)) (q (w 0xeb435687f50082 0xe040278763002a 0xe3c3bb8739003a 0x210c48f822b06ea) (w 0x364280807680af 0x147c4e6895b01be 0x116c018879303e2 0x114c4f387810172)))) (q (q (q (w 0xe64003804f0ec6 0x15c4444031923e 0x210c2d980310b8e 0x1e5c35588590002) (w 0xeb435687f50082 0xe040278763002a 0xe3c3bb8739003a 0x1e22018c91f06ea)) (q (w 0x6841e283cb099a 0x2e424a8acd086a 0xf0421384210f02 0x102431b86330b6a) (w 0x16642ca858f0272 0x5bc1cb80070b8e 0x216435286c30002 0x1fd402087970d56))) (q (q (w 0x1d8c00a83ad0d5a 0x1ce400e8381009e 0x247c1ba838f0eee 0x15e01887950a92) (w 0x142402cc45b0f25 0xf0421187810172 0x163c09c86370b6a 0x1a602787630b2a)) (q (w 0x237c3c084ef00b1 0x1e2202cc6330b6a 0x274c1ed876f158e 0x10441a3844f0042) (w 0x188c1e480590b2e 0x114c03485990b42 0xc42a4879500ae 0x21643fa80410f2e))))))) (q (q (q (q (q (q (w 0xeb400086ab0d5a 0x6540038739003a 0xdd400a88430702 0x1d8c48f838f0eee) (w 0x11ac00f4001809e 0x1574014402188a6 0x16542a48a37087a 0x167444885b112a2)) (q (w 0x9ec32a80be8053 0x17241f781e70a0a 0x126c01487970b8e 0x1fd401085330a62) (w 0x1aac35688590cb2 0x4bc0dc8721075a 0x156c01a81b50f26 0x40a58a2b03da))) (q (q (w 0x210c1ba800b002a 0xe04003804f0ec6 0xe3c3bb83990e8e 0x6da000c91f0476) (w 0x1e62005ca2b0ab6 0x1e5445b802992da 0x229c19b821f0bba 0x283c09b87890ede)) (q (w 0x1ee412e80fd036e 0x1e22018c3ad0d52 0x148c3c9845b0ae6 0x1fd4018851f0092) (w 0x65415683ad0d5a 0x1c84536863a8083 0x1240c78b450a92 0xe040278763068e)))) (q (q (q (w 0x16b41c787770726 0x15e48f85b10b3a 0x18ec497857b0bfd 0x25445078137054a) (w 0x1e5c02b81b70062 0x2c39c801d0082 0x1224000837f04ba 0x654003804f0ec6)) (q (w 0xe3c3bb891f0702 0x1e642f080ce8003 0xf2c26784d90976 0x1e541c48781132a) (w 0x22da018c789000e 0x1e641a284d912ae 0x243c4803112da 0x257c09e831b0fc2))) (q (q (w 0x1c0db811101ee 0x1a9437286cd06e6 0x741d686a90f72 0xdc400a83810e72) (w 0x13c3b1891f0002 0x7a018c38f0eee 0x135c299845308b6 0x12429187930f12)) (q (w 0x1ab43fa80310a3e 0x65439c801d075a 0x41b880150702 0x1d8c48f838f0eee) (w 0x4c42c9401f809e 0x156c0058a3d036e 0x13c0008373003e 0x9b44404001800e))))) (q (q (q (q (w 0x2904238841c803f 0xaac218808108ba 0x8642d1828a8063 0x1064a8890705b2) (w 0x22442c7806b0f2d 0x126403980411142 0x5a401887810b6a 0x7b43c981b90016)) (q (w 0x6d40f587770556 0x4bc39087631456 0x1c51e801f0012 0xde4173804f0ab6) (w 0x86c17c40318002 0x65c4a8870b0ad2 0xd642fb89d713a6 0xcc4006836c8083))) (q (q (w 0x24409f87810172 0x1e6426a87890bfa 0x52c01884cf0082 0x6e400581690e8e) (w 0x1ddc15581ed0f26 0x1d8c51581b503d6 0x7c004812f0e42 0x156c0038a3d0002)) (q (w 0x16644d2400d809e 0x11ac0a6855f0a06 0xbb44fe847f0f2e 0x1e4c0dc8379001a) (w 0x7ac3bb82ab03da 0x1c843b18a2b036a 0x400f8009025e 0x13c2ad8007147a)))) (q (q (q (w 0x1e6426287d8801b 0x17bc2f6801b092a 0x6e267830902b6 0x6c094810d1435) (w 0x43c316401b8f26 0x86401a815b0252 0x2b7200dc4cf0036 0xdb42ce879708d6)) (q (w 0xaac1988ad10ac2 0xc6133804f0ec6 0x2e43ca845310bd 0x1fd414a87d30a66) (w 0xd635286ad0f82 0x14bc29984690a09 0x1e54022868f0fea 0xe143cc864712da))) (q (q (w 0xeb444782b10666 0x1c841558035075e 0xd4018801a806b 0x1e4c0dc81690e8e) (w 0x6d40f5877703da 0x4bc39087631456 0x9742ad8a3d0012 0x2c006837704ce)) (q (w 0x13c0038001003e 0xddc07c88188063 0x14cc4358780806b 0x1a3c36487f5129e) (w 0x18cc3ca801b0526 0x1b5410d822705de 0x1e2459a83270656 0xddc018876f006a)))))) (q (q (q (q (q (w 0xaac006825d04ce 0x6e40f587930eee 0x4bc0da81ed0e42 0x2c0048a2b02d2) (w 0x13c3b1855b147a 0x2e000801f000e 0x16343828475146d 0x3ac3cb859d0722)) (q (w 0x1ddc0e8834509b2 0x4c3a387890f32 0x184440c86330bee 0x2a4c48a891d009a) (w 0x1ce402787630432 0x2ab43ca85490016 0x99c000801f026e 0xc9c1138842801b))) (q (q (w 0x18d4512401b86f6 0xddc0fb81b7044e 0x1c09b800d0036 0x1dda006c001003e) (w 0x1e5c2cc81b903ba 0x163c0da80130f32 0x1e5431a85f71122 0x2ab451281970a92)) (q (w 0x13c3b18213044e 0x4f40058739000e 0x7c00684c10012 0x2dc51240138002) (w 0x4e4211897a8037 0x165400d82310a92 0x4f400982190b46 0xde426082e70012)))) (q (q (q (w 0x36000801f001a 0x7419b8a230ced 0x7bc16b4013874a 0x265a00dca6f076a) (w 0xa0c1ef85f91376 0x87c3c487950a46 0x7445280130236 0x11fc3cb801b0eee)) (q (w 0x27f44218215042e 0xdf4260898305be 0x4027876306f2 0x343b7800b0e72) (w 0x1e6421488468027 0x12b4381804d0a32 0x11fc28185e713fa 0x2d243cb859d0c5e))) (q (q (w 0x1d8c1d2801d066e 0x1243b78001009e 0x147c3c984d7032a 0x148c3c4800b0e72) (w 0xd604c837a8063 0x29bc1da81ef034a 0x147c3c980310eee 0x34000804f0ec6)) (q (w 0x2a141c5847e8063 0x1e5c0c581e28083 0x1e4c15287210082 0x13c3f48a6f03de) (w 0xcec0dc8001000e 0x1dbc00587390f32 0x17942ec4041801a 0x1c0423f40458bba))))) (q (q (q (q (w 0x229418987970d2a 0x13640208777008a 0x17e419d87890236 0x25b41e681b90f32) (w 0x13c3b18031036a 0x2c39c8001000e 0x166a020c00d0ede 0x267a02bc6770f62)) (q (w 0x163425684d102a2 0x16b42ce862f08fe 0x22543844059803e 0x15c3bb87e91566) (w 0x10340db81b902d2 0x13c3b18347104a 0x2c39c8195000e 0x4c12e800d0ede))) (q (q (w 0x87c000801f01a6 0x343b7804f0ec6 0x1e4c19780d680d3 0x15c3bb87e903de) (w 0x18bc3c081b90a06 0x163431b85b5036a 0x2c39c800700d2 0x1d8c10f801304ba)) (q (w 0x1e5c006876f009e 0x1e4a034c00100b2 0x5a428f874703a6 0x1ae0dc81af036a) (w 0x1c843e086f315c9 0x1e4c15282cb0526 0x1ddc3f48a6f0036 0x1a42cc806b00ae)))) (q (q (q (w 0x1e5410f80590f2e 0x13c3b180410a92 0x1dbc0058739000e 0x4c133825d001a) (w 0x106000801f0012 0x1a942f286cd0f75 0xd2034c677114a 0x6c1da82cb0342)) (q (w 0x1e5c034877714de 0x2c39c804f0ec6 0x4c133800d0ede 0x10450787890222) (w 0x1faa00dc001003e 0xf34169855714be 0x27f42a4804d0062 0x1674317847f00b2))) (q (q (w 0x2400687930036 0x264200dc001003e 0x25444f285490aae 0xc628f859d00b2) (w 0x87c02280290f29 0x1dda014c057114a 0xc43cb80291476 0x13c3b1801b0a3e)) (q (w 0x343b7800b0e72 0x444004801304ba 0x7c0208a0f0f12 0x743bb401b8002) (w 0xed400ec00b0e72 0x1f5a014c0010372 0x1c8405c8797156a 0x29bc16582a5059a)))))))) (q (q (q (q (w 0x2c9c1fe81e08063 0x22943cb859d0b62 0x135c08d80310eee 0x148c10c87930f12) (w 0xb7c31a851f068e 0xd841bd81b7123a 0x99c014801b02de 0x343b7801304ba)) (q (w 0x654003804f0ec6 0x3600587390002 0x1e4c4978b490f2d 0x147c0248257049e) (w 0x21b40db82670432 0x6540b783610982 0x2d2402440138662 0x1e642fb876e8037))) (q (q (w 0x135c25c85590236 0x281c1e287950f12 0x16d4385844f13ce 0x2d2422c878108a6) (w 0x4c004800b0e72 0x1b34156801f000e 0x7400d86890d4a 0x400683310eee)) (q (w 0x1e5c0278763032a 0x10c451b8af68037 0x3a44238a710432 0x158430a85490a56) (w 0x167423f805905fe 0xa52014c01f0b5a 0x1654240825d0172 0x28dc2e3859913ca)))) (q (q (w 0x6c3c982ad08a6 0x1aac42c86a50f82 0x2401487970d12 0x400f80070026) (w 0x13c3b1801d0eee 0x10e2018c00d0662 0x35c22f8a2f0a9a 0x27340f887210172)) (w 0x147c3cb896d0f2a 0x358862 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1548447),(3,143),(5,1302681),(6,1507487),(7,106115153797167),(8,124836680667673518697349151),(9,465521373457186882615949778976),(10,765704849748009007),(12,123160269013145),(13,131954281537633),(14,12886204449),(15,12617769099),(16,92915242770449),(17,129757338853557),(20,8892195438022968467591),(21,111233498595243044473536526),(22,1040455773703315625),(24,114912791101599),(26,500951145502349705442000892040357913952303),(30,106115288613014),(33,10551893420373096783894),(34,544983387359043609),(36,14965915678),(39,175),(40,614090803521227667738425499745),(42,465519254368568762565371617294),(45,74961887318280646809296993),(46,122609372373165),(47,1071986468854546636),(48,15168430253),(49,136903694672053),(50,132506252181680),(51,53801368229771473083162638),(52,2292152471876795022750956793307158),(54,37222603098597377640259602120770150536),(55,3210107309380807507974),(56,113810192146528),(61,9150666051479267893455),(66,1318505194271295110744755803512846),(68,124259780690088),(70,136354543116441),(71,55616122392102570905837599),(76,477898961125515649468987088943),(78,40877513569299975679464377970067709966),(79,7121276476250290118670),(81,477900774624916475871676850190),(100,61149356171264710400407634475930673200),(104,544756790596415182150296567953),(110,4807488211953760906136128318480526),(115,132505044123793),(117,299615645461891771488432029721),(118,569519521387309359251695526038),(119,98967926169768),(120,8523400165387574386838),(122,1004403884255690899),(126,19647258394225192691089440),(128,9187491981233894121641),(130,1841989291971141638),(131,338962115778202111375456756156732825346193),(142,136343804387383),(143,74657921635182003169263641),(144,34155991763778153507848224),(145,123623216840921568749264910),(146,130302598029450),(148,134700644655253),(149,8523400165387574386835),(150,15570698352),(154,55616380669045303061651592),(156,1062973770564976778),(162,963857191877664907),(163,9113587888804125139090),(166,14765433011),(167,2292130182306663800595177550299156),(169,609136020754357692334605484166),(179,126115634181390342),(188,8523400165938068398215),(191,100616589492363),(193,6789226075724801294471),(195,121508115734677),(197,1080963428250927248),(199,1071986468854571214),(200,16577388630),(207,10552501480548282351630),(211,106115221397649),(214,15503966391),(223,7890565457170044954704782051983375),(225,6490987640153996827108491680817184),(230,105563720261665),(231,1121528813803208887),(239,72846562344934264356208784),(242,12953313437),(251,846777345595490438),(253,34154552733070276633559054),(254,1013431972486389905),(260,2398324453952576544793),(262,586820152796741659992583954464),(264,222104838832168),(282,86871888109601),(293,279803768576604364068803043350),(300,1085494518957400233),(306,2398346975798534291481),(308,123158188507169),(315,1121523864993988761),(318,1121531561642467498),(319,9150666030585593725072),(320,1540278906014556182),(322,15101321294),(323,279803768724178321057532600345),(324,999912930488230030),(327,1013431975439179921),(328,9076667380160533987478),(335,11806988099623313473553),(336,79167991570447),(340,111225640025575111036100625),(354,130857051963531),(356,16174882992),(361,123160135016604),(364,1080969475564880016),(365,93698023606720997416689695),(376,79172421296209),(383,15839207605),(386,23878056036510077672480790),(415,1000352270272777440785355505693),(416,8194885781147565226426322986967065),(417,86871888846983),(421,195611453197918226425913270294),(422,34155991763778151293124625),(429,14508844018487257410519054),(432,12617703571),(434,1112510618559701134),(436,1116998273120780440),(438,11806208971939372072977),(449,130868618266211813188427790),(451,274748167525040156),(456,1117025214175707324),(462,9076622337566318067862),(463,589329282504815960585776996486),(464,2398346971400487747601),(467,2398328957001978265617),(477,1062973771974697148),(484,13577920662906461806640),(488,1121527164199952543),(491,1040453574210543817),(494,69823103782471361639809159),(499,569517707961641409315949715604),(500,129757204816042),(504,14967038030),(507,74961665934850810950680733),(512,63174011941252126548869255),(525,3033260722568633049631186550623923759432736782),(530,34156139369243293977493518),(533,61146921975063847792725458119500890152),(535,710614156725252678529719926816),(537,10551749296938616537105),(541,12175360039941720072202),(547,74659766480804235693318312),(548,936862535504150670),(549,12322785372643577421855),(554,123709957546129),(556,465499610504735770643985203232),(561,14508844018487257410486286),(562,14508844018487257410486289),(566,123709286916303),(569,547232367410423296172934414472),(571,116562259992721),(575,16376537276),(578,132506252378321),(582,86748544669725463517855769),(583,4868367632043137990955483775762574),(584,279798327561721747412397293594),(588,13893214378),(591,34155733468823776454246414),(594,101716369670298),(596,1080969475833340078),(602,931034277164804046744938274886),(606,111525805152377746393128974),(608,12617859219),(611,1121496924475957398),(612,41377211416039891157581896318392402094),(616,121509860958346),(617,1950076232918056974),(624,75264524574546626499453099),(625,136355616923853),(627,9076811512392046551190),(634,129756667846837),(638,67708074123674889355853998),(639,1004408831453962393),(642,1837521980522823709),(646,609138438975003871660595617998),(648,279798327561762288056119066655),(651,1121523865061335224),(658,136905037193429),(661,132506386399401),(666,1085497266461343889),(675,34154552728566677006180377),(679,130871901818182681642713110),(684,299615645461891771489036132384),(688,136355281076409),(690,4888650045273050160979254972973088),(691,16174751925),(696,869298094256513184),(699,1121523315305160857),(700,1860004240370647062),(704,105563720744993),(705,614092617278964055144870248646),(712,103371053603256341631787078),(714,15839346858),(722,2454386980535678538050598802243609),(723,1121528812058181710),(724,39216688285566451927922134846808399886),(728,16174940329),(732,529893348768754895314267488288),(736,19647073926776208520060942),(738,299615645461887267888804659225),(742,594279229088738093859889070252),(744,120958897012906),(797,132506654736553),(802,224851335921670),(804,4340945734233459909459250740641806),(806,3514655),(807,3547439),(812,3481873),(823,3547423),(824,216057524879400),(827,96718234826095207838384153),(832,222656742391880),(836,11806425149669892284448),(842,3383607),(847,116560246309013),(848,914334089859023004),(849,130857722667147),(855,3547457),(865,3383631),(866,14508844000472858901004302),(870,3383639),(871,1107986675685073043),(879,13614206086488030568480),(882,3383655),(884,31435871654542306642878486),(891,299615645646426766220542205984),(901,16510599375),(956,26296202859679909463449614),(965,132504104632497),(974,16712081601),(977,14832836817),(979,3383583),(983,1616818657659502606),(986,1950094376537817120),(987,19647110820264355939139598),(988,3449209),(991,123705796796494),(992,3383599),(993,36574286124865180886564896),(994,12986944725439260139551),(998,4464580488031405129753),(999,71939277598836844201033870),(1001,11142297321521979711530),(1006,113812808974422),(1007,71939388301816535211712654),(1012,1013416029701980302),(1013,16175136976),(1015,19647258394216945615552526),(1016,106115288629401),(1017,1085491219751624864),(1018,3514721),(1020,117659958239255),(1021,3481935),(1025,10537361542),(1027,123709555335328),(1028,123708950970521),(1029,15101305032),(1032,1445681871819423758),(1033,36574286084320138514333728),(1037,1544765462205054998),(1041,26599578080272879938953242),(1046,29319698144468883111936022),(1048,213310893555784),(1049,135255903969495),(1051,12617924747),(1057,10671579270),(1061,19647258394225192422604814),(1066,13208413754460270542886),(1068,3481969),(1069,1085498367248285900),(1070,74660209112577916204744856),(1073,7084382987553988771984),(1078,12416622746),(1084,19647258394225192691040270),(1087,108202661326189092844003375),(1096,16175087786),(1099,16376365117),(1103,16712130787),(1104,16577749175),(1105,136355885293748),(1106,279794095952431733781381193750),(1107,26296534923593984359268377),(1110,132506655113399),(1111,8892330556458223648903),(1117,8855301948225745174700),(1125,9187586566172521988309),(1130,10551785325185745502233),(1132,29319698112917294823981078),(1134,12986944727638752886809),(1136,26599578134303431016529942),(1139,29319845722898681519357974),(1146,123709622419609),(1151,8781650092566124912779),(1159,9187577554573475643545),(1163,10551929453568162258970),(1167,1548456),(1168,11437373169657520209951),(1170,8781618567368733237383),(1173,207996898847095434571656912911),(1175,16175136944),(1179,16510623951),(1180,10552235715936553009183),(1181,34155991687204313848217632),(1185,14832697501),(1186,1121523314298642585),(1187,9076798002144061587654),(1192,16510755038),(1196,9076870067985174831270),(1197,15503966423),(1202,12617752715),(1204,1417370),(1206,16711999710),(1209,609138438975003871658447847592),(1211,136903761952921),(1212,1071980970356891848),(1213,1802413),(1214,16711909557),(1217,103366308298922),(1218,1107986124788383891),(1219,1612416766616059942),(1222,1121523315305275561),(1231,8781713152856848720072),(1235,136354543075528),(1237,5030646720749273548756726855639238),(1240,10551929453568162258958),(1244,34156139369260888915304480),(1248,4103816289604221638392339583088330153618685962),(1253,1121531561642492085),(1259,1121523865061097655),(1260,234211372765085706),(1266,129757473317052),(1275,2031789),(1278,134702389682322),(1293,1099001468609331356),(1299,41210956519377666033007152452238696590),(1303,13577312602188029493265),(1306,9187586534833151950998),(1308,136355281076404),(1315,100067639140522),(1316,15973761197),(1317,1108013067185733798),(1319,136349643186265),(1326,106115288719532),(1327,129756399468732),(1332,13577348635934797389872),(1333,111225640025577860217970735),(1334,132503232192657),(1335,12953518256),(1336,1121528814205984944),(1337,16712040629),(1341,711654513434615946),(1348,130856984961207),(1353,100617327837352),(1354,869295345410384017),(1355,9076626847213393461383),(1357,103366509641898),(1358,1121531561978273976),(1360,7674777890850203615367),(1366,1040432681274671254),(1373,12322780866295170981919),(1374,100949106358957323512569887),(1375,11437373169657520111647),(1378,11806425149670160719904),(1383,1121498024121827481),(1393,75264672189037656981840017),(1395,1013431976714248337),(1400,1823983689688825871),(1401,16174940336),(1419,1121531561642467481),(1420,1121518917258748057),(1434,101717107900569),(1437,122609439449244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1199742 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x6b42cc8a690f29 0x1063cc83690ac2 0x1f0421880310069 0x216402086a50d86) (w 0x147c19886890d56 0x1e5c156801b0f26 0x7400980090052 0x13c3b180070eee)) (q (w 0x4005800d003e 0x2a6c12e87d28063 0x1e042da83d10ede 0x1044b687950062) (w 0x1aac28f87c110b2 0xab434487930d4a 0x2401487970036 0x1d8c3bb801d0026))) (q (q (w 0x400f8007009e 0x4e00683310016 0x217440383650c59 0x6e3f481f3063e) (w 0x51c315858908a1 0x16d40da885d06c2 0x1624247401d8e16 0x16d423f862b0c5a)) (q (w 0x293c01087c28053 0xc0c307836b0f32 0x7bc39080290bce 0x3c0e98a9b003a) (w 0x124385801b0f26 0x1c02787630f02 0x2c39c8001032a 0x7943a3800d0662)))) (q (q (q (w 0x293c3e1401b8026 0xc0c10c83630f32 0x34198800b0bce 0x7bc390845d0372) (w 0x6c00981f30f26 0xabc36f85c6803b 0x18b43cb85990a06 0x117400e847f0c56)) (q (w 0x7cc0f787930e42 0x402787630372 0x122a00ec01b0026 0x18b406c85cd05a6) (w 0x62c00b85a1024a 0x210c2b382ff0606 0x6d40d983b70ae2 0x1c0278267003a))) (q (q (w 0x7940068001003e 0x5e00d84310026 0xde454d831b0079 0x4c0068001003f) (w 0x15ac4b987948043 0x161c3cc89b90ad2 0x74c52787970b32 0x159c17f834906ba)) (q (w 0xedc2b88793049e 0x7431a86370a3e 0x6c0108267002e 0x3400981e50e8e) (w 0x13c000800b0e72 0x71c52788e68003 0x1140dd87788017 0x144c3c4808b0e8e))))) (q (q (q (q (w 0x2c3c98833050a 0x18b40b087990a06 0x1d8c181886d06ba 0x18dc31a8331071e) (w 0xfc43c4400d822e 0x15ac10f834b0f9a 0x1e5c2c3802d0f2a 0x6e449787990ac2)) (q (w 0x15c412b8363049e 0x1d8c08b800d0432 0xe3c0008755009e 0x99c3f887390662) (w 0x4e2b586e8801b 0x1364022881b0b21 0x4c3ca87dd00f6 0x13c3b18451078a))) (q (q (w 0x1d543b78117000e 0x4e3cb87990002 0x22c04f82df0145 0x161c2c280130f02) (w 0x6e449785610b12 0x15c412b8363049e 0x1d5402787630432 0x1ce4198838f0002)) (q (w 0x29743b7800d0fe2 0x49406c401784ce 0x144c13f8545080a 0x1e4c04f85cd1016) (w 0x140c3c0800b0116 0x161431681610026 0x21b41ae85890b0e 0xbdc2b382ff0606)))) (q (q (q (w 0x1dbc08b800d002e 0xcc43f8873914ba 0x1d54003804f0ec6 0x99c136838f0002) (w 0x18bc27a8518801b 0xe3c22682890b12 0x140c46e40138b6a 0x1a6c1bd87f5029a)) (q (w 0x1142d2831302c2 0x1e4c00983f10f12 0x3543c087470432 0x22c0d382cb040e) (w 0xcec23284630e42 0x1c0278763022e 0x99c12e80010eaa 0xed40dc8a6f054a))) (q (q (w 0x1e2a009c38f001a 0xaa404c879705d2 0x1f040b086f306f6 0x256c14a835b0f2a) (w 0x1c842dc879300fa 0x1ce4100820509fe 0x1d5402787630026 0x29bc152825d0002)) (q (w 0xe3c00683b50372 0x45c39c40138ede 0x1c842dc846504ee 0x13c3b182530596) (w 0xa9412e80010eaa 0x341da81b914de 0x4c3cc876f071e 0x2a74223861e802f)))))) (q (q (q (q (q (w 0x129c14387810892 0x286c28187930e72 0x81c06a82010b12 0x29cc2f6897d034e) (w 0x1e5c00b821905ae 0x1dbc00987990f3a 0x1d54003804f0ec6 0xed453782670002)) (q (w 0xa42009c38f001a 0x119408881190322 0x81410387390e42 0x6e4009800f0f26) (w 0x3453783b5054a 0x13c3b1825d04ce 0x361c780010eaa 0x1e0414285b511fd))) (q (q (w 0x1e5c2e3845308be 0x5cc2ca85990b3a 0x13041be80010d42 0x2972007c38f001a) (w 0x7fc28983b512f6 0x134c37e4013871e 0x5843a3800f037a 0x1f41c7800d06fa)) (q (w 0x13c3b180010eaa 0x4c54d83b4801f 0x2643c9800f03fe 0xde40278763054a) (w 0x1c841c7800d0982 0xe3c006801e801f 0x272c2fa87888027 0x129c36c800b11ba)))) (q (q (q (w 0x53450d87a70a06 0x260c4fe811711aa 0x1d1c3c987390ede 0x69c1038201152a) (w 0x29bc1da800f0372 0xdf426081610026 0x1d541c7800d06f2 0x11fc254400b8002)) (q (w 0x13044c189fd001b 0x34176400f86f2 0x45c452400d93fa 0x80c2538a1a8027) (w 0x1ce40ad813502aa 0x18b43cb82d90026 0x23c027876308fe 0x2c3bb80010eaa))) (q (q (w 0xa241258780802f 0x25dc3c980190ff2 0x133c451820304ee 0x4c39c815b02aa) (w 0x13c3b1879705b2 0x1d54047876f000e 0x4e00587770002 0x28e40c787a309c1)) (q (w 0x167431785b10a56 0x94400b80130b5a 0xba407980ef04a6 0x1dbc16f800d06c2) (w 0x36027800b001e 0x29cc3cc83390ac9 0x1c843c08a6d08fa 0x1d8c02a807d0116))))) (q (q (q (q (w 0x1ddc0008755009e 0x16742d682a50016 0x1e4a00dc47f0bce 0x762c081cd0a26) (w 0x42ce862f0036 0x614239401b8016 0x227c1f884c8803f 0xb4c28c899f0512)) (q (w 0xa3c39c40218b6a 0xe14405828504ca 0x2bc417082110042 0x5cc53d80e30026) (w 0x1e0423b801f0e8e 0x61c00e80550116 0x18ac3178a39095a 0x43aa80070ec6))) (q (q (w 0x58413682a50eee 0x8ec16c84a906f6 0x6c16a825104a6 0x3c133876f001a) (w 0x15e2010c00b009e 0xeb407e86a5061e 0x2bc41708211070a 0x29ec07180170053)) (q (w 0x13c3b1874702e6 0x2c3bb80010eaa 0x584136825d054a 0x145423b801e802f) (w 0x1540458781002e 0x1d8c3108187003a 0x1ddc0008755000e 0xb64254837b054a)))) (q (q (q (w 0x6c16a82510476 0x5e0058267009e 0x293a00fc0d501a1 0x1e4c00c88230bd6) (w 0x14741e287890786 0x113422489251542 0x11dc258801e805b 0xb428e8268803f)) (q (w 0x67a00fc01f089a 0x1e4c32681fd0a36 0x7140e6868f0e72 0x1e040458491052a) (w 0x1d8c0ba8803003e 0x43aa8007009e 0xa943b7800b0eee 0x4a00fc62d02c2))) (q (q (w 0x4a402a80e30052 0x1d1c11a817314f6 0x161400b862d003e 0x94401085a10b12) (w 0xb6416a823b04a6 0x58400d87970952 0x1d543b1800d06f6 0xa943b787770002)) (q (w 0x3c133826d04ba 0x29b2006c04f0016 0x3445d88630ace 0x13c005800f04ce) (w 0x1b2c37e802a801b 0x1d8c045845b0706 0x1ddc0008755009e 0x10f43c0400f8016))))))) (q (q (q (q (q (q (w 0x102403e8a4b086e 0x165439084530a92 0x167453685b11122 0x43aa804f0ec6) (w 0x102a009c24704a6 0x115c28886c10096 0x2aea00bc0111576 0x4c1e287970876)) (q (w 0x1e5401585f91496 0x1fe410f825d008e 0x212c43c819b0d82 0x1d8c04580110086) (w 0xe4c3b78755009e 0x1e9c48f824704a6 0x1aac42c86a50d86 0x41cc8235075a))) (q (q (w 0x1ddc0068381054a 0x9dc3fc40118016 0x178c2cc83170792 0x974448858f0e72) (w 0x1f4c2a482090aaa 0x13c3b1854b043e 0x94c127876f0eaa 0x1b9434a87c1123e)) (q (w 0xeb435588590d4a 0xa940008399046a 0x2c3bb800d0702 0x4e00887810b6a) (w 0x1ce419c85770f31 0x133c2f288a71242 0xf6409385910976 0xf1400987950fba)))) (q (q (q (w 0x1a5448f876f0eaa 0x8d41d686a50d9a 0xe0415280010732 0x1e040058777001a) (w 0x58416d40138022 0x1e642c589170672 0x17e42f984510f12 0x16d452585630c6a)) (q (w 0x2244064858e8037 0x82412e87390932 0x15243ca821f0fa6 0x1e042da80130036) (w 0x1f0434a88590022 0xeb435286ab0f4e 0x8d41278253048e 0x341c08399123e))) (q (q (w 0x1c0278763054a 0x2c3bb80010eaa 0x1f4362400d8ede 0x9dc01b87f90e42) (w 0x187a008c36704b6 0x17b44be861906ca 0x2bc4108826f0432 0xc5c199833505ca)) (q (w 0x1e243fc8abf0d8a 0x25f400e876f04ee 0x1c82009c21906be 0x4412d81c9006e) (w 0x2924009401b86ce 0x14c26840138b6a 0x168c4bd828b0b2a 0x1684487401f84ce))))) (q (q (q (q (w 0x861af8a730bda 0x247c009801f0431 0xab42a58549000e 0x1e5c2a387390042) (w 0x43aa800d125e 0x1ddc0278763043e 0x21fa009c76f0016 0x7e10f808b0f5e)) (q (w 0xa60dc81cd00e1 0xa2423b89770a2d 0x62016c5b5089e 0x1c8401680318a3a) (w 0x1e0401486c500fa 0x1fe418b85e3003e 0x4c1b382770f12 0x1e5c15685470e72))) (q (q (w 0x43aa8007125e 0x87c006800b0eee 0x4e3b7804f0ec6 0x1fe433789390a9d) (w 0x17242fa86fd0f12 0xf0c3cb88cb055a 0x114c1ff85a712ee 0x152c228844f081a)) (q (w 0x10c42b4876f043e 0x1d8c01480310b6a 0x45c19b8314803f 0xa5c1d4819c8063) (w 0x1544375864f0cde 0x87c18b83150bc6 0x132c2738018806b 0x1fe42fa803d89da)))) (q (q (q (w 0x1e0404580350222 0x15a40188739003e 0x43aa80070026 0x1d8c10f800b0eee) (w 0x1ce2009c76f009e 0x1fe408b85f5007a 0x43aa804f0222 0x2b3c01640318ede)) (q (w 0x7c3908a490042 0x6743c0807d0b6a 0x1e4c00c81cd0086 0x1d54003804f0ec6) (w 0x152400587770002 0x4c34d864d0a96 0x724219401f8062 0x10c0838580806b))) (q (q (w 0x18458c87bf0432 0x115410186350a36 0x152c2a4801f09f2 0x193401880350e42) (w 0x2c3bb80130d36 0x13c3b180010eaa 0x1e5c0738780803f 0x7142a38043007b)) (q (w 0xd4390801f0e72 0x4c34d864d0062 0x2c3bb80010eaa 0x13c3b1821f001a) (w 0x1a2401e40138ede 0x1d8c1d387210086 0x1ddc0008755009e 0x29ac3cb401f8016)))))) (q (q (q (q (q (w 0x1e4c31780650b32 0x16040e6801d0732 0x216432686a5003e 0xc5434c869b0d2a) (w 0x1d8c10f800d0002 0x2c3bb8339009e 0x146c22a401f8ede 0x7240e687210f26)) (q (w 0x1f4408829e8063 0x18cc22a87210556 0xdb201ac4e70a36 0xf6155807d1022) (w 0x1062b4856b0259 0x2bcc241853500bd 0x24aa021c5ad0b3a 0x24ec26e84db0832))) (q (q (w 0xab42ac86f703f6 0xd43c980430f2e 0xce401e87210222 0x1ce40188041043e) (w 0x1e6400f87f9022e 0x1d8c2a585490026 0x1ddc0008755009e 0x4e006876f0016)) (q (w 0x21c4188105037d 0x1d1c28281230a0e 0x1a941cc83ef0f4e 0xab434484591276) (w 0x25f410c40358936 0xce439c87990aee 0x140c4bd8035066e 0x1ddc3aa804f0ec6)))) (q (q (q (w 0x133c0058001039a 0xcd41f7842a806b 0x2b142e483330672 0x1b743578859075e) (w 0x1e5401a85310dc6 0x13c3b18777055a 0xd60058001039a 0x1ce43c487f900d1)) (q (w 0x1e04227801907e2 0x13c3b1845308b6 0x1dbc3bb8755000e 0x14a400987950b66) (w 0xf60058001039a 0x1e043cc80190059 0xcc419c87390e42 0xebc33b807d0116))) (q (q (w 0x1b8c2b486af0706 0xf401a85330242 0x1d540038529039a 0x2c3bb82ad0002) (w 0x1dbc009804f0ec6 0x179c0428812805b 0x149431483810f32 0x113c236853d13ca)) (q (w 0x1154390807d1012 0x16e427583d6806b 0xac2d4825d1016 0x171c2cc80350f02) (w 0x1f41c186cb0dfa 0x1d5400384550e42 0x1ddc15685b30002 0x1e5402787630016))))) (q (q (q (q (w 0xb43c9876f0026 0x1bf41e3842a8057 0x192410e83330672 0x1b143db87ef0706) (w 0xa143c487f90116 0xab43b7851d0a36 0x1c843ef8780806b 0xcdc2e083a70116)) (q (w 0xd40158739022e 0x1dbc0008755000e 0xab400987950b66 0x13c3b1800b0eee) (w 0x113a015c02d0f26 0xd60038781050a 0x202c231825d0ba1 0xdc01c87f9123e))) (q (q (w 0x80c22a80df0a36 0x117c2e087210e72 0xac22980350116 0x340008755000e) (w 0x2c3bb82ad0b66 0x4c3ca804f0ec6 0xae01687930ede 0x161c57189ab0a19)) (q (w 0xc401480dd0c6a 0x18bc57385d10c5a 0x741cc87390e42 0x6e42c081c50392) (w 0x1ddc0008755000e 0x16fc2d9800d0016 0xb43c980130f2a 0x1e6413e8982806f)))) (q (q (q (w 0x118c19c838104ba 0x1fe404587b70fde 0x1d8c31a851b050a 0x1ddc0008755009e) (w 0x106a01cc76f0016 0x1c842ba86531016 0x115432c8a4b0ce2 0x86c10e833304e2)) (q (w 0x1fbc23187390cd6 0x17044d886c50f6e 0x1ddc15680010eaa 0x17cc02787630016) (w 0x1e0423d8034807b 0x1d8c03e808b0e42 0xd60008755009e 0x1fe43db803d0239))) (q (q (w 0x1dbc00087550f12 0xdc01584cf0072 0x1d8c0058777055a 0xb43c98035009e) (w 0xf600987950b66 0x202c25188970741 0x130c4a387210222 0x11542fc84cb07ae)) (q (w 0xd42e08739007a 0xdc01584cf0072 0x1d8c156802d0f26 0x1ddc0008755009e) (w 0x1e542d9876f0016 0x247c52f402b8026 0x167457982c90c76 0x4c3ca802b0f2e)))))))) (q (q (q (q (q (q (q (w 0x10f42c64013801a 0x247c31d8549031e 0x167457982c914be 0xae009800d0b5a) (w 0xf0c2f583670c3d 0x12642b4879912ee 0x1b943c0855310aa 0x3f4352808b04ba)) (q (w 0x247c11a8ac51096 0x4c1e283810732 0x87c2a38739055a 0x43aa804f0ec6) (w 0x2c3bb802b0f2e 0x12bc1f3402d8ede 0xd9c465862d0bea 0xce410640358bd6))) (q (q (w 0x25e201bc7991472 0x13cc01a403d8b6a 0x1e5c0148037007a 0xd610a87950a92) (w 0xdc00d86eb130d 0x22c01880270706 0xd43c083e107ca 0x4c1e2800d042a)) (q (w 0x87c2a38739055a 0x43aa804f0ec6 0x2c3bb802b0f2e 0x6e3ca802d0ede) (w 0x9e10c8267148d 0x1fe437580310f69 0xf1419c801f10aa 0x151c39c82ad0026)))) (q (q (q (w 0x1d540278763043e 0x1ddc01587970002 0x9da00fc76f0016 0x9c00d83670afa) (w 0x1ce42fa84ed162e 0x13c3b1821f0a8e 0xac3cb80010eaa 0x1e643b7800b0eee)) (q (w 0x9a016c795003e 0xf5401082390022 0x1ce4009800d07f2 0x1e0400f87990a8e) (w 0x87c01687f9060a 0x1e5c156876f0f2a 0x1d8c00587770056 0x460008755009e))) (q (q (w 0x6c2bf8021004d 0x1d8c10f85470e72 0x1e5c0008755009e 0x1dbc00587770056) (w 0x6e3ca801f0f32 0x6e40e480df0e41 0x6c1fa83fb0022 0x1ddc0008755000e)) (q (w 0x46009800d0016 0x1a9436180170895 0x248200bc2ad075e 0xf643ee87f90502) (w 0x1a5436680170f02 0x43aa83af0d4a 0xab400983c50ede 0x2c3bb802b0f2e))))) (q (q (q (q (w 0x442a5804f0ec6 0x14342b48424802f 0x374045825d0b0e 0x1efc31a85d10b32) (w 0x2b9c31780310052 0xe6439c87210f26 0x7140e481cd003a 0x13c3b181b90b02)) (q (w 0x1ddc0008755000e 0xac3cb800d0016 0xe2006c0110b66 0x1e4c390845509f2) (w 0x1b2c225845b08be 0x43aa808b0706 0x1e5c1568013078a 0x1ce402787630056))) (q (q (w 0x5c19c8799066e 0x1dbc0058777001a 0x15dc4bd82188037 0x1ce427c880b162e) (w 0xce43cc85f3066e 0x2c3bb800d002e 0x6c3c083d30ede 0x9a00fc0130022)) (q (w 0x862f98b170aee 0x25dc416828905e1 0x1e4c00c8021099e 0xf643ee87f9003e) (w 0x1ce43cc801b0f02 0x3400b83370672 0xac3cb80110a96 0x13c3b78013078a)))) (q (q (q (w 0x1ddc0008755000e 0x22c24f400d8016 0x1e543cb87810796 0x6b44a8870b039a) (w 0x13ec27e87930f12 0x133c27984f909da 0x43aa804f0ec6 0x4600685f70016)) (q (w 0x4e1c186fd0b91 0x5e156808b08b6 0x254438587970f02 0x1d8c3c98019039a) (w 0x1ddc0008755009e 0x275c2b485f70016 0x6e00683590022 0x80c57181010111))) (q (q (w 0x1bf4517872108aa 0x7e04582ad0706 0x72400e8ae30e41 0x25ec54940218372) (w 0x15244a2898d1016 0x15a4031801f00ce 0x24dc3c0808b13ae 0x6c010804f0ec6)) (q (w 0xd642fb80110c36 0x1d540058777001a 0x15bc0e7401b8002 0x444eb801b0f2e) (w 0x1fba008c00d06b2 0xe640458015046a 0x8643c0826d0702 0x44449b80091472)))))) (q (q (q (q (q (w 0x1b3c00c81790046 0x152445088ad01e2 0x43aa804f0ec6 0x27dc59a800b0eee) (w 0x6e2ce800d0022 0x96400c891f0775 0x1674006804f115a 0x80c0ef401f8036)) (q (w 0x138c42d87f308f2 0x60a010c59d0b5a 0x9e006891f06e2 0xe4431788af09a1) (w 0x6402d8133004e 0x1e64003804f0f26 0x3400889f7166a 0x9b42ce85ad0b1a))) (q (q (w 0x7e00f801b1122 0x7c27188f50041 0x6e008800b0036 0x6e4229807d0025) (w 0x11542a0853f0e42 0x102455e4013855a 0x1bcc12e86c30b2e 0x1e242cc8a6b084a)) (q (w 0x147428d808b00be 0x15ac0098637050a 0x5e41f140138f2e 0x6b42c18a89126e) (w 0x4c3ca85b30bf6 0x1d8c40589a70782 0x1ddc0008755009e 0x27dc59a87990016)))) (q (q (q (w 0x44046801b001a 0xc8448f8836803f 0x5e44ac839f0012 0x18d4367863701e2) (w 0x12f2010c00d166a 0x1e540098a6b003a 0x22c02f85990042 0x18dc142851d0a36)) (q (w 0x27dc3cc80010eaa 0x1ddc00d8797055a 0x23402787630016 0x7600f83bd0022) (w 0x56c3c08325126d 0x2a4c37e803b145e 0x144c03383830d3e 0x15ac00981c900fa))) (q (q (w 0x6b422a87950e42 0x7c1de83bf003a 0x1e640008755011a 0x3400889f7166a) (w 0x1ddc00d8797055a 0x4e02787630016 0x763c484d50241 0x1f3c22784c508a6)) (q (w 0x7e1df85b507aa 0x1e04076845b0039 0x1c1df8495003e 0x1d8c3bb82ad001a) (w 0x2c00081cd009e 0x1600287950ad6 0x7636987070969 0x1d1c1fb810b02b5))))) (q (q (q (q (w 0x1abc562833f0702 0x113c34083c5003a 0x114c2338461005e 0x13541a681210e42) (w 0x1c2c24b85fd0f12 0x5c3c085b5007a 0x1442b58133000a 0x640e681ad0f2a)) (q (w 0x1d5400380130f26 0x27dc59a87990002 0x1e5c156800d0022 0x1d8c00587770036) (w 0xbcc4ec4005809e 0x1fbc3db823d04e2 0x2592009c4630d8a 0xfc00985810732))) (q (q (w 0xa1408880090116 0x3c409581790032 0xab40028549035a 0x27dc59a801b0f2e) (w 0x1d5402787630022 0x3400587770002 0xe1c0ba8172800b 0x9c4179803f06fa)) (q (w 0x4c12e823d0702 0x118c36287ef0f6e 0x99c1988a968023 0x584023837d0a22) (w 0x4e0ba83990922 0x1a941be83811589 0x66c1ad87a704ba 0x4c3a3834302ca)))) (q (q (q (w 0x19c17580110222 0xcb2009c2ad0116 0x4e200bc227013a 0x99c2d1897b07d2) (w 0x16cc2a480171526 0x1b044e087931512 0x1b2c00480130c8a 0x4441c186fd0dc6)) (q (w 0x1e242fe8113022a 0x19c17580110232 0x1ddc0e282ad0116 0x1d5402787630016) (w 0x3400287390002 0x146c2d981528027 0x9b400787931512 0x1e242fe80130006))) (q (q (w 0xbac00881110232 0x34218808b00ce 0x1d540028739038a 0x2c3bb82ad0002) (w 0x1b2001c04f0ec6 0x95c52582a10886 0x8a4127809d04aa 0x168c2a4839d155a)) (q (w 0x1654162870b126e 0x1d8c136840f023e 0x7140068007009e 0x43aa80050e72) (w 0x3e2da800b0eee 0x261412a83dd0011 0x4e1098229155a 0x8c4200803301b1))))))) (q (q (q (q (q (w 0x242ca8943030a 0x168c4bd8b3b0312 0x247c1ce837d0982 0x1c2c00780070026) (w 0x89c0044017801a 0xd5c19680f50033 0x2924075839d0f32 0x1d8c00b85490f2a)) (q (w 0x43aa81c5009e 0x3c2da800b0eee 0x1c2c1f8878909ae 0xc3c089370f26) (w 0x5e0028739001a 0x131c19682eb0031 0x28d410c401986ae 0x129200cc0191526))) (q (q (w 0x6640098aad02c2 0xd14075842f0f2a 0x4e0e280190f32 0x130400b82a10021) (w 0x135c009839704ce 0xfc43c987890232 0x34003870b126e 0x1d540028739038a)) (q (w 0x2c3bb82ad0002 0x1e04007804f0ec6 0x17143c4400f8006 0x17ec2fe87990f2a) (w 0x5dc46e40138bee 0x1ab407281670fea 0x135c15683af029e 0x942c48448802f)))) (q (q (q (w 0xe041be81f70c5e 0x12dc36986af158a 0x105c229846700de 0x44446e85330a06) (w 0xd040b3401989ae 0x1b3425b849315e2 0x6437186d90d5e 0xab40b08017067a)) (q (w 0x24dc3c984d70222 0x21c04181c50026 0x119c230806e802f 0x21c00b88d911c2) (w 0x1e4c26b81110106 0x5e0e28013126e 0x5c03382eb0021 0xfc40888789028a))) (q (q (w 0x1e04009870b001e 0x13c3b182ad0006 0x1ce40e2800d000e 0x1ddc0008755000a) (w 0x16c410c40038016 0x14cc281845312f6 0x1ce40e284d711ba 0x1ddc0008755000a)) (q (w 0x3e00187970016 0x16c4579805d0431 0x70c24687988027 0x4c242853b0a6e) (w 0x8c0078793126e 0x1ce40e2800d12a2 0x1ddc0008755000a 0xc3cb859d0016))))) (q (q (q (q (w 0x3e3d386d90d4a 0x136430582a50081 0x1e643ca8463068a 0x47c2fb85fb04ba) (w 0x67433487b9001e 0x714006804f0ec6 0x43aa80050e72 0x289a007c00b0eee)) (q (w 0x1fac0118a73035a 0x1e0429a847d14da 0x1d8c03e808b0e42 0x43aa8007009e) (w 0x1e5c2ce85ad001a 0x1a8c0bf40078006 0x24008826d002a 0x3c3c481430276))) (q (q (w 0x3402787630222 0x1d540028739038a 0x16b400587770002 0x1c00187970b3a) (w 0x26340778a708013 0x10242678a4f0b2a 0x1fec36c84370f8a 0x43aa866b0f4e)) (q (w 0x1c002800b0eee 0x114c1f88a890f26 0x8c009818f0a92 0x342fe89510a42) (w 0xc3cb859d0b5a 0x86404e8aac8023 0x440cd816112d2 0x8c009818f0a92)))) (q (q (w 0x1d8c2fe89510a42 0x1ce40e2800d009e 0x1ddc0008755000a 0x1e5c2ce85ad0016) (w 0xe00480070006 0xc3c48119001d 0x1d540028739000e 0x2)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h57 h59 h61 h95 h97 h109 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u63 (R u61 (R u57 Z3125 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3135 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3136 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3137 57) 61) 63)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u93 := (R (R (R Z4055 u29 29) u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u117 := (R (R (R Z4128 u45 45) u53 53) u109 109)
  have u126 := (R (R (R Z4132 u45 45) u62 62) u109 109)
  have good : Claims4 f s1199742 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z820,(R u98 Z1838 98),Z3071⟩,⟨Z310,(R u82 Z1113 82),Z2052,Z3517⟩,⟨Z455,(R u82 Z1328 82),Z2273,Z3858⟩,⟨Z694,Z1500,(R Z2697 u114 114),(R (R Z4104 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z127 65),(R Z941 u17 17),(R u98 Z1932 98),(R u126 Z3220 126)⟩,⟨Z341,(R Z1180 u95 95),(R u98 Z2148 98),Z3602⟩,⟨Z528,Z1381,(R u127 Z2425 127),(R (R Z3908 u45 45) u109 109)⟩,⟨Z751,(R u126 Z1542 126),(R u126 (R u117 Z2787 117) 126),Z4163⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z984 18),Z1988,Z3321⟩,⟨Z380,Z1216,Z2216,Z3670⟩,⟨Z557,Z1411,(R Z2484 u128 128),Z3940⟩,⟨Z781,(R u98 Z1739 98),Z2878,Z781⟩⟩,⟨⟨Z244,(R u93 Z1051 93),Z2025,Z3445⟩,⟨Z405,(R u57 Z1239 57),Z2242,Z3763⟩,⟨Z618,Z1437,Z2642,Z4022⟩,⟨Z797,(R Z1793 u97 97),(R u61 (R u57 Z2929 57) 61),Z797⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z824,Z1852,(R (R Z3094 u59 59) u64 64)⟩,⟨Z319,(R u82 Z1121 82),Z2056,Z3536⟩,⟨Z497,Z1337,(R (R Z2354 u45 45) u62 62),Z3866⟩,⟨Z706,(R u93 Z1527 93),(R u117 Z2736 117),(R (R Z4114 u45 45) u109 109)⟩⟩,⟨⟨Z139,Z952,(R u98 Z1942 98),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z345,Z1187,(R u98 Z2157 98),Z3616⟩,⟨Z539,(R Z1389 u95 95),Z2435,Z3916⟩,⟨Z761,Z1623,Z2795,Z761⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z998 82),Z2006,Z3333⟩,⟨Z385,Z1224,Z2220,Z3686⟩,⟨Z564,Z1421,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3959⟩,⟨Z785,Z1754,(R (R Z2884 u55 55) u64 64),Z785⟩⟩,⟨⟨Z262,(R u93 Z1063 93),Z2029,Z3463⟩,⟨(R u1 Z417 1),(R u93 Z1267 93),Z2257,Z3789⟩,⟨(R u93 Z647 93),Z1443,Z2647,Z4032⟩,⟨Z808,(R u34 Z1801 34),(R u57 Z2969 57),Z808⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1900 u97 97) u109 109),Z3111⟩,⟨Z330,(R Z1150 u31 31),(R u57 Z2067 57),Z3543⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),Z2370,Z3895⟩,⟨Z722,(R u93 Z1532 93),(R u117 Z2749 117),Z4122⟩⟩,⟨⟨Z173,Z963,Z1958,(R u126 (R Z3228 u125 125) 126)⟩,⟨Z350,Z1199,(R u98 Z2163 98),Z3620⟩,⟨Z544,Z1394,(R (R Z2459 u47 47) u64 64),Z3923⟩,⟨(R Z773 u95 95),Z1649,(R u127 Z2840 127),(R Z773 u95 95)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1008 82),Z2010,Z3341⟩,⟨Z395,Z1228,Z2224,Z3722⟩,⟨Z598,Z1426,(R (R Z2616 u55 55) u59 59),Z3969⟩,⟨Z789,(R Z1770 u33 33),(R Z2906 u128 128),Z789⟩⟩,⟨⟨Z288,(R u18 Z1081 18),Z2041,Z3488⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),Z2262,Z3823⟩,⟨(R u93 Z658 93),(R u93 Z1478 93),Z2679,Z4048⟩,⟨Z812,(R u34 Z1814 34),(R (R Z3015 u114 114) u121 121),Z812⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1917 34),(R Z3119 u128 128)⟩,⟨Z334,(R (R Z1155 u31 31) u55 55),(R u34 Z2122 34),Z3577⟩,⟨Z519,Z1369,(R Z2377 u109 109),Z3901⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 (R u93 Z1536 93) 126),Z2753,(R (R Z4131 u45 45) u109 109)⟩⟩,⟨⟨Z185,(R Z969 u81 81),(R (R Z1983 u47 47) u55 55),(R (R u127 (R (R Z3263 u95 95) u125 125) 127) u128 128)⟩,⟨Z374,Z1212,(R (R Z2195 u47 47) u59 59),Z3639⟩,⟨Z551,Z1401,Z2465,(R (R Z3930 u45 45) u109 109)⟩,⟨Z777,(R (R Z1657 u95 95) u128 128),(R u127 Z2849 127),Z777⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1012 82),Z2016,Z3395⟩,⟨Z401,Z1232,Z2233,Z3758⟩,⟨Z614,Z1430,Z2628,Z3975⟩,⟨Z793,Z1789,(R Z2911 u128 128),Z793⟩⟩,⟨⟨Z300,(R u18 Z1094 18),Z2045,Z3495⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),Z2268,Z3830⟩,⟨Z679,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2690,Z4070⟩,⟨Z816,(R u98 Z1828 98),(R u127 Z3061 127),Z816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z821,(R u98 Z1839 98),Z3091⟩,⟨Z314,(R u82 Z1114 82),Z2053,Z3521⟩,⟨Z460,(R u82 Z1329 82),Z2329,Z3860⟩,⟨Z695,Z1512,(R Z2699 u114 114),Z4105⟩⟩,⟨⟨(R u65 Z128 65),Z948,(R u98 Z1936 98),(R u126 Z3221 126)⟩,⟨Z342,(R Z1181 u95 95),(R u98 Z2151 98),Z3613⟩,⟨Z529,Z1382,(R u127 Z2427 127),Z3909⟩,⟨Z752,(R u126 Z1546 126),(R u126 (R u117 Z2788 117) 126),Z752⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z985 18),Z1989,Z3325⟩,⟨Z382,Z1217,Z2217,Z3680⟩,⟨Z558,Z1412,(R Z2485 u128 128),Z3943⟩,⟨Z782,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2880 u55 55) u64 64),Z782⟩⟩,⟨⟨Z247,(R u117 Z1053 117),Z2026,Z3452⟩,⟨Z406,(R u57 Z1245 57),Z2252,Z3764⟩,⟨Z619,Z1438,Z2643,(R (R Z4024 u45 45) u109 109)⟩,⟨Z804,(R Z1794 u97 97),(R u61 (R u57 Z2930 57) 61),Z804⟩⟩⟩,⟨⟨⟨Z88,Z825,(R (R (R Z1877 u33 33) u45 45) u53 53),(R (R Z3096 u59 59) u64 64)⟩,⟨Z320,Z1126,Z2058,Z3539⟩,⟨Z498,Z1341,(R u126 Z2367 126),Z3868⟩,⟨Z713,(R u93 Z1528 93),(R u117 Z2745 117),Z4115⟩⟩,⟨⟨Z159,Z953,(R u98 Z1948 98),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z346,Z1190,(R u98 Z2158 98),Z3617⟩,⟨Z541,(R Z1390 u95 95),Z2446,Z3918⟩,⟨Z765,(R (R Z1629 u31 31) u64 64),(R u126 Z2799 126),Z765⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z999 82),Z2007,Z3335⟩,⟨Z387,Z1225,Z2221,Z3688⟩,⟨Z565,Z1423,Z2594,Z3963⟩,⟨Z786,Z1763,Z2897,Z786⟩⟩,⟨⟨(R Z272 u2 2),(R u117 (R u93 Z1064 93) 117),Z2031,Z3464⟩,⟨(R u1 Z423 1),(R u93 Z1273 93),Z2258,Z3792⟩,⟨(R u93 Z650 93),Z1444,Z2652,Z4035⟩,⟨Z809,(R u34 Z1802 34),(R u126 Z3003 126),Z809⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z906 82),(R u34 Z1910 34),Z3112⟩,⟨Z331,(R (R Z1151 u31 31) u55 55),(R u57 Z2080 57),Z3566⟩,⟨Z513,(R (R Z1364 u31 31) u59 59),(R u126 Z2371 126),Z3896⟩,⟨Z723,(R u126 (R u93 Z1533 93) 126),(R (R u117 Z2750 117) u125 125),(R (R Z4124 u45 45) u109 109)⟩⟩,⟨⟨Z174,(R Z964 u81 81),Z1965,(R u127 Z3257 127)⟩,⟨Z351,Z1202,Z2170,Z3632⟩,⟨Z546,Z1395,(R (R Z2460 u47 47) u64 64),Z3925⟩,⟨(R Z774 u95 95),(R (R Z1654 u95 95) u128 128),(R u127 (R u117 Z2843 117) 127),(R Z774 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1009 82),Z2011,Z3352⟩,⟨Z396,Z1229,Z2228,Z3724⟩,⟨Z610,Z1427,(R (R Z2619 u55 55) u59 59),Z3970⟩,⟨Z790,Z1778,(R Z2907 u128 128),Z790⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1082 18),Z2042,Z3489⟩,⟨(R u65 Z440 65),(R u18 Z1299 18),Z2265,Z3826⟩,⟨(R Z666 u109 109),(R u93 Z1479 93),Z2680,Z4067⟩,⟨Z813,(R u34 Z1815 34),(R u127 Z3049 127),Z813⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z917,(R u34 Z1922 34),(R Z3120 u128 128)⟩,⟨Z335,Z1161,(R u34 Z2128 34),Z3578⟩,⟨Z522,Z1370,(R u127 Z2414 127),Z3903⟩,⟨(R (R Z748 u31 31) u47 47),Z1538,(R (R (R Z2778 u50 50) u53 53) u62 62),Z4137⟩⟩,⟨⟨Z187,Z970,(R (R Z1984 u47 47) u55 55),Z3317⟩,⟨Z377,Z1213,(R (R Z2196 u47 47) u59 59),Z3641⟩,⟨Z554,Z1404,Z2466,Z3931⟩,⟨Z778,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z2850 127),Z778⟩⟩,⟨⟨(R u65 Z237 65),Z1021,Z2019,Z3397⟩,⟨Z402,Z1233,Z2235,Z3760⟩,⟨Z615,Z1432,Z2630,Z3977⟩,⟨Z794,Z1790,(R u61 (R u57 Z2918 57) 61),Z794⟩⟩,⟨⟨Z307,(R u18 Z1095 18),Z2046,Z3496⟩,⟨(R u65 Z449 65),(R u82 Z1322 82),Z2269,Z3831⟩,⟨Z681,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2691,Z4075⟩,⟨Z817,(R u98 Z1829 98),(R u127 Z3062 127),Z817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z822,(R u98 Z1840 98),(R (R Z3092 u59 59) u64 64)⟩,⟨Z316,(R u82 Z1115 82),Z2054,Z3524⟩,⟨Z471,(R u82 Z1332 82),Z2342,Z3861⟩,⟨Z701,Z1514,(R u117 Z2730 117),Z4110⟩⟩,⟨⟨(R u65 Z129 65),Z950,(R u98 Z1937 98),(R u126 Z3222 126)⟩,⟨Z343,Z1182,(R u98 Z2152 98),Z3614⟩,⟨Z530,Z1383,(R u127 Z2428 127),Z3912⟩,⟨Z754,Z1606,(R u126 Z2793 126),Z754⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z986 18),Z1999,Z3327⟩,⟨Z383,Z1222,Z2218,Z3683⟩,⟨Z560,Z1413,(R Z2486 u128 128),Z3946⟩,⟨Z783,Z1746,(R (R Z2881 u55 55) u64 64),Z783⟩⟩,⟨⟨Z249,(R u93 Z1057 93),Z2027,Z3460⟩,⟨(R u1 Z411 1),(R u57 Z1251 57),Z2253,Z3784⟩,⟨Z620,Z1439,Z2645,Z4028⟩,⟨Z806,(R Z1795 u97 97),(R u61 (R u57 Z2931 57) 61),Z806⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z826,(R u117 Z1881 117),Z3100⟩,⟨Z328,Z1129,Z2059,Z3540⟩,⟨Z501,Z1349,Z2368,Z3875⟩,⟨Z718,(R u93 Z1529 93),(R (R u117 Z2747 117) u125 125),Z4118⟩⟩,⟨⟨(R Z165 u2 2),Z961,(R u98 Z1949 98),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z347,Z1191,(R u98 Z2160 98),Z3618⟩,⟨Z542,(R Z1392 u95 95),(R (R Z2456 u47 47) u64 64),Z3919⟩,⟨Z768,(R (R Z1630 u31 31) u64 64),(R u127 (R u117 Z2834 117) 127),Z768⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1000 82),Z2008,Z3337⟩,⟨Z388,Z1226,Z2222,Z3716⟩,⟨Z585,Z1424,Z2604,Z3964⟩,⟨Z787,Z1765,Z2901,Z787⟩⟩,⟨⟨Z275,(R u117 (R u93 Z1069 93) 117),Z2039,Z3465⟩,⟨(R u1 Z424 1),(R (R Z1285 u81 81) u121 121),Z2259,Z3800⟩,⟨(R u93 Z652 93),Z1445,(R Z2671 u50 50),Z4039⟩,⟨Z810,(R u34 Z1803 34),(R u126 Z3004 126),Z810⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z907 82),(R u34 Z1912 34),Z3113⟩,⟨Z332,(R (R Z1153 u31 31) u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3572⟩,⟨Z517,(R (R Z1366 u31 31) u59 59),(R u126 Z2374 126),Z3897⟩,⟨Z724,(R u93 Z1534 93),(R (R u117 Z2751 117) u125 125),(R (R Z4127 u45 45) u109 109)⟩⟩,⟨⟨Z175,(R Z966 u81 81),(R (R Z1979 u47 47) u55 55),(R u127 Z3258 127)⟩,⟨Z352,Z1210,(R (R Z2191 u47 47) u59 59),Z3633⟩,⟨Z548,Z1399,Z2462,Z3928⟩,⟨(R Z775 u95 95),(R (R Z1655 u95 95) u128 128),(R u127 (R u117 Z2846 117) 127),(R Z775 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1010 82),Z2013,Z3359⟩,⟨Z399,Z1230,Z2229,Z3745⟩,⟨Z612,Z1428,(R (R Z2620 u55 55) u59 59),(R (R Z3971 u45 45) u109 109)⟩,⟨Z791,Z1779,(R Z2909 u128 128),Z791⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1083 18),Z2043,Z3491⟩,⟨(R u65 Z443 65),Z1311,Z2266,Z3828⟩,⟨Z671,(R u93 Z1481 93),Z2681,Z4068⟩,⟨Z814,(R u98 Z1826 98),(R u127 Z3050 127),Z814⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z922,(R u34 Z1923 34),(R Z3122 u128 128)⟩,⟨Z336,(R Z1177 u95 95),(R u34 Z2134 34),Z3579⟩,⟨Z524,Z1371,(R u127 Z2416 127),Z3906⟩,⟨(R (R Z749 u31 31) u47 47),(R u126 Z1539 126),(R u126 (R u117 Z2781 117) 126),Z4139⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z972 18),Z1985,Z3318⟩,⟨Z378,Z1214,Z2203,Z3644⟩,⟨Z555,Z1406,Z2476,Z3936⟩,⟨Z779,(R u98 Z1735 98),(R u127 Z2852 127),Z779⟩⟩,⟨⟨(R u65 Z238 65),Z1023,Z2020,Z3399⟩,⟨Z403,Z1234,Z2240,Z3761⟩,⟨Z616,Z1433,Z2635,Z3979⟩,⟨Z795,Z1791,(R u61 (R u57 Z2919 57) 61),Z795⟩⟩,⟨⟨Z308,(R u82 Z1103 82),Z2047,Z3505⟩,⟨(R u65 Z450 65),(R u82 Z1323 82),Z2270,Z3832⟩,⟨Z689,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2693,Z4077⟩,⟨Z818,(R u98 Z1836 98),(R u127 Z3063 127),Z818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z823,Z1850,(R (R Z3093 u59 59) u64 64)⟩,⟨Z317,(R u82 Z1120 82),Z2055,Z3525⟩,⟨Z486,(R u82 Z1334 82),Z2344,Z3864⟩,⟨Z704,(R (R Z1525 u29 29) u62 62),(R u117 Z2733 117),Z4112⟩⟩,⟨⟨(R u65 Z130 65),Z951,(R u98 Z1938 98),(R u126 Z3223 126)⟩,⟨Z344,Z1184,(R u98 Z2154 98),Z3615⟩,⟨Z531,(R Z1388 u95 95),(R Z2430 u109 109),Z3914⟩,⟨Z757,Z1617,(R u126 Z2794 126),Z757⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z997 82),Z2005,Z3328⟩,⟨Z384,Z1223,Z2219,Z3684⟩,⟨Z562,Z1418,(R Z2487 u128 128),(R (R Z3951 u45 45) u109 109)⟩,⟨Z784,Z1751,(R (R Z2883 u55 55) u64 64),Z784⟩⟩,⟨⟨Z261,(R u117 (R u93 Z1058 93) 117),Z2028,Z3462⟩,⟨(R u1 Z414 1),(R u93 Z1262 93),Z2256,Z3787⟩,⟨(R (R Z643 u29 29) u45 45),Z1440,Z2646,Z4030⟩,⟨Z807,(R Z1796 u97 97),Z2965,Z807⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z827,(R u117 Z1894 117),Z3101⟩,⟨Z329,Z1135,Z2063,Z3542⟩,⟨(R Z510 u66 66),Z1355,(R u126 Z2369 126),Z3881⟩,⟨Z721,(R u126 (R u93 Z1530 93) 126),(R (R u117 Z2748 117) u125 125),Z4120⟩⟩,⟨⟨Z172,Z962,(R u98 Z1950 98),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z349,Z1192,(R u98 Z2161 98),Z3619⟩,⟨Z543,(R Z1393 u95 95),(R (R Z2458 u47 47) u64 64),Z3922⟩,⟨(R Z771 u95 95),(R (R Z1631 u31 31) u64 64),(R u127 Z2837 127),(R Z771 u95 95)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1007 82),Z2009,Z3339⟩,⟨Z394,Z1227,Z2223,Z3719⟩,⟨Z588,Z1425,(R (R Z2615 u55 55) u59 59),Z3966⟩,⟨Z788,(R Z1769 u33 33),Z2904,Z788⟩⟩,⟨⟨Z287,Z1076,Z2040,Z3467⟩,⟨(R u65 Z434 65),Z1288,Z2261,Z3813⟩,⟨(R u93 Z656 93),Z1446,Z2678,(R (R Z4040 u45 45) u109 109)⟩,⟨Z811,(R u34 Z1813 34),(R u126 Z3010 126),Z811⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z910 82),(R u34 Z1916 34),(R Z3118 u128 128)⟩,⟨Z333,(R (R Z1154 u31 31) u55 55),Z2117,Z3575⟩,⟨Z518,(R (R Z1367 u31 31) u59 59),(R u126 Z2375 126),Z3900⟩,⟨(R Z746 u47 47),(R u126 (R u93 Z1535 93) 126),(R (R u117 Z2752 117) u125 125),(R (R Z4129 u45 45) u109 109)⟩⟩,⟨⟨Z184,(R Z967 u81 81),(R (R Z1982 u47 47) u55 55),(R u127 Z3260 127)⟩,⟨Z353,Z1211,(R (R Z2193 u47 47) u59 59),Z3635⟩,⟨Z550,Z1400,Z2463,Z3929⟩,⟨(R Z776 u95 95),(R (R Z1656 u95 95) u128 128),(R u127 (R u117 Z2847 117) 127),(R Z776 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1011 82),Z2014,Z3378⟩,⟨Z400,Z1231,Z2230,Z3756⟩,⟨Z613,Z1429,Z2622,Z3972⟩,⟨Z792,Z1780,(R Z2910 u128 128),Z792⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1093 18),Z2044,Z3493⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),Z2267,Z3829⟩,⟨Z678,(R u93 Z1490 93),Z2682,(R (R Z4069 u45 45) u109 109)⟩,⟨Z815,(R u98 Z1827 98),(R u127 Z3051 127),Z815⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z935,(R u34 Z1924 34),(R Z3123 u128 128)⟩,⟨Z340,(R Z1179 u95 95),(R u98 Z2145 98),Z3582⟩,⟨Z525,Z1377,(R u127 Z2418 127),Z3907⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 Z1541 126),(R u117 Z2783 117),Z4154⟩⟩,⟨⟨Z194,(R u18 Z973 18),Z1986,Z3319⟩,⟨Z379,Z1215,Z2214,Z3651⟩,⟨Z556,Z1407,(R Z2482 u128 128),Z3938⟩,⟨Z780,(R u98 Z1736 98),Z2859,Z780⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1048 u17 17) u29 29) u53 53),Z2021,Z3434⟩,⟨Z404,Z1235,Z2241,Z3762⟩,⟨Z617,Z1436,Z2641,Z4019⟩,⟨Z796,Z1792,(R u57 Z2922 57),Z796⟩⟩,⟨⟨Z309,(R u82 Z1109 82),Z2051,Z3506⟩,⟨(R u65 Z452 65),(R u82 Z1325 82),Z2271,Z3854⟩,⟨Z692,(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z2696 u114 114),Z4103⟩,⟨Z819,(R u98 Z1837 98),(R Z3068 u121 121),Z819⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
