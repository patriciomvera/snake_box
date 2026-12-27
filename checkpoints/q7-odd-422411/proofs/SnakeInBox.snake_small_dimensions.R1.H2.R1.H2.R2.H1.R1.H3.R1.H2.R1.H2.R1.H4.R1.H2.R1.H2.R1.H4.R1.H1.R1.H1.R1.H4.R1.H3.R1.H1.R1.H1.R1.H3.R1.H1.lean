import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2568819 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96218878664843) (lf 6510288981) (lf 102264245534736)) (node (lf 96217938911367) (lf 168228769128466) (lf 1585320401054597152) (lf 2064508)) (node (lf 50029859676187) (lf 9298023808194401697964) (lf 2007157) (lf 50029859676187)) (node (lf 35736342732825) (lf 114912858267791) (lf 3457327) (lf 35736342732825))) (node (node (lf 13356032135) (lf 11879686285) (lf 1558295504352788506) (lf 131951596797976)) (node (lf 7674566190327676371080) (lf 1098981675319574676) (lf 130857454813382) (lf 7674566190327676371080)) (node (lf 120407194820755) (lf 1745097) (lf 16980599003) (lf 120407194820755)) (node (lf 123705863954577) (lf 62128917192777) (lf 3522881) (lf 123705863954577))) (node (node (lf 11476787339) (lf 1450033) (lf 68725987057741) (lf 1294366)) (node (lf 14161436819) (lf 846779546229620890) (lf 68727060930637) (lf 14161436819)) (node (lf 103914654638235) (lf 15638077641) (lf 2056415) (lf 103914654638235)) (node (lf 8265006124671490523280) (lf 123709085524113) (lf 3244381) (lf 8265006124671490523280))) (node (node (lf 43431850270727) (lf 132503030849705) (lf 139103053717661) (lf 123158187999296)) (node (lf 10671562903) (lf 106115557187765) (lf 132507057856689) (lf 10671562903)) (node (lf 720663361889681550) (lf 5436448781) (lf 3391773) (lf 720663361889681550)) (node (lf 3825541159) (lf 14832804051) (lf 3539313) (lf 3825541159)))) (node (node (node (lf 9799024774) (lf 95669055742090) (lf 5973286937) (lf 123154966773776)) (node (lf 6420178585566483398790) (lf 12550824083) (lf 123710025179297) (lf 6420178585566483398790)) (node (lf 32437673615371) (lf 9298023808193998979228) (lf 2007221) (lf 32437673615371)) (node (lf 53330676293661) (lf 8781587041621250719886) (lf 3326259) (lf 53330676293661))) (node (node (lf 92919001391241) (lf 15906218125) (lf 9224371956933029675210) (lf 105563585773596)) (node (lf 1204243) (lf 1458326) (lf 130857051930790) (lf 1204243)) (node (lf 120409073868947) (lf 13893181639) (lf 16846119099) (lf 120409073868947)) (node (lf 123705863938201) (lf 132505178595533) (lf 3293509) (lf 123705863938201))) (node (node (lf 13624500363) (lf 62126769446959) (lf 123709890978005) (lf 123156980039726)) (node (lf 86321931657363) (lf 1126002723126591642) (lf 139104396091597) (lf 86321931657363)) (node (lf 8117414157133615939732) (lf 1486230763086635018) (lf 3187075) (lf 8117414157133615939732)) (node (lf 1482921) (lf 8855378520966094717072) (lf 3473761) (lf 1482921))) (node (node (lf 43432789794823) (lf 132503030833297) (lf 9298167940976408625308) (lf 123159127523406)) (node (lf 711652314142883974) (lf 103916399665309) (lf 1085498367650955440) (lf 711652314142883974)) (node (lf 999886538786652302) (lf 14832738507) (lf 3408159) (lf 999886538786652302)) (node (lf 3825541129) (lf 16443449557) (lf 3449251) (lf 3825541129)))) (node (node (node (lf 9597689991) (lf 7315234859) (lf 15101272265) (lf 85772107743256)) (node (lf 44533509398541) (lf 7852171315) (lf 1013431976714698912) (lf 44533509398541)) (node (lf 102815008792731) (lf 1441187618644951072) (lf 16443416757) (lf 102815008792731)) (node (lf 53330676293649) (lf 1712209) (lf 3391803) (lf 53330676293649))) (node (node (lf 1138699) (lf 1360113478899417102) (lf 9224371956382669815962) (lf 1277980)) (node (lf 10134659219) (lf 35737953542169) (lf 16175145161) (lf 10134659219)) (node (lf 8043618172539944263826) (lf 7047159881) (lf 1711436585126035516) (lf 8043618172539944263826)) (node (lf 106113677861009) (lf 114912858284177) (lf 3359055) (lf 106113677861009))) (node (node (lf 86321394720907) (lf 35737416572945) (lf 121510733455517) (lf 113262180548666)) (node (lf 954862087519248530) (lf 35738222026781) (lf 138554371571884) (lf 954862087519248530)) (node (lf 1302559) (lf 120410416439435) (lf 3514795) (lf 1302559)) (node (lf 161630893957126) (lf 14698586323) (lf 3309929) (lf 161630893957126))) (node (node (lf 87420906365063) (lf 132504104607889) (lf 14967070927) (lf 123159932829786)) (node (lf 119307817394327) (lf 106115557138589) (lf 16443400371) (lf 119307817394327)) (node (lf 35736342749213) (lf 15906513101) (lf 3522847) (lf 35736342749213)) (node (lf 11342766217) (lf 16443416725) (lf 3391869) (lf 11342766217)))) (node (node (node (lf 11208351879) (lf 11879686315) (lf 1008925627771322520) (lf 113259898847256)) (node (lf 114909770817677) (lf 12148170901) (lf 15638225063) (lf 114909770817677)) (node (lf 102814874558603) (lf 106115489988768) (lf 1999064) (lf 102814874558603)) (node (lf 123705863954589) (lf 53331750412305) (lf 3375425) (lf 123705863954589))) (node (node (lf 10403029131) (lf 1071953480082866342) (lf 53332555816989) (lf 105563719991326)) (node (lf 12013723795) (lf 1531963) (lf 16175145161) (lf 12013723795)) (node (lf 51131384569883) (lf 14564270279) (lf 1139548161054572732) (lf 51131384569883)) (node (lf 7084274890716363292816) (lf 132506252353741) (lf 3424599) (lf 7084274890716363292816))) (node (node (lf 112710479126669) (lf 97318524526737) (lf 139103322218709) (lf 131953878499386)) (node (lf 2080563207) (lf 68723839311925) (lf 1958063) (lf 2080563207)) (node (lf 88521357615255) (lf 1679437) (lf 3457297) (lf 88521357615255)) (node (lf 1384615) (lf 6241853525) (lf 3375473) (lf 1384615))) (node (node (lf 113811198713999) (lf 8855301943827497320592) (lf 1843297) (lf 1835104)) (node (lf 972865490711117960) (lf 139101174472861) (lf 137455329886386) (lf 972865490711117960)) (node (lf 53328528793625) (lf 8707854109071898132620) (lf 3326245) (lf 53328528793625)) (node (lf 1400875) (lf 679959) (lf 83572547584016) (lf 1400875))))) (node (node (node (node (lf 1138823) (lf 102815948431499) (lf 5973385241) (lf 105562780467216)) (node (lf 113810124955783) (lf 12550840499) (lf 123710025212121) (lf 138554572243056)) (node (lf 50029725442067) (lf 9298023808194401697948) (lf 204517015191604) (lf 50029725442067)) (node (lf 53328528777241) (lf 122609439662223) (lf 3506479) (lf 53328528777241))) (node (node (lf 13745036271623) (lf 15906250925) (lf 122610379350227) (lf 138548666662936)) (node (lf 7674638247921714299016) (lf 12013854871) (lf 130857454813350) (lf 7674638247921714299016)) (node (lf 102815008776331) (lf 1745101) (lf 16980598971) (lf 102815008776331)) (node (lf 123708011454623) (lf 53331750363153) (lf 3547567) (lf 123708011454623))) (node (node (lf 13624270987) (lf 35737416622125) (lf 53332555702301) (lf 131951999451166)) (node (lf 1220629) (lf 1126003273486450858) (lf 68727060930605) (lf 1220629)) (node (lf 121508719763613) (lf 15638143177) (lf 1958111) (lf 121508719763613)) (node (lf 434217) (lf 132505178546321) (lf 3318163) (lf 434217))) (node (node (lf 25840603766799) (lf 132504104607919) (lf 139103053652125) (lf 1572928)) (node (lf 10268893319) (lf 106115557187757) (lf 1085498367919587536) (lf 10268893319)) (node (lf 999887088878043286) (lf 7315628109) (lf 3490077) (lf 999887088878043286)) (node (lf 2751782921) (lf 16443416787) (lf 3309941) (lf 2751782921)))) (node (node (node (lf 2617319431) (lf 102266125508746) (lf 15101272277) (lf 1179664)) (node (lf 7600770206283894702214) (lf 1532083) (lf 123710025113761) (lf 7600770206283894702214)) (node (lf 50031738740763) (lf 1581121) (lf 16980549813) (lf 50031738740763)) (node (lf 35736342700049) (lf 8781650092566125297806) (lf 3178809) (lf 35736342700049))) (node (node (lf 110511187435657) (lf 8707709976289488486540) (lf 9224371956933029675162) (lf 113260167282716)) (node (lf 1543675923) (lf 11946737814) (lf 1908841) (lf 1543675923)) (node (lf 120409073868939) (lf 13893165191) (lf 2072701) (lf 120409073868939)) (node (lf 106113677893777) (lf 114912858316945) (lf 3342661) (lf 106113677893777))) (node (node (lf 7453250302387237781643) (lf 62125695688721) (lf 123709890977997) (lf 1425454)) (node (lf 99516339658901) (lf 1548349) (lf 139104396091565) (lf 99516339658901)) (node (lf 8117414157133615939724) (lf 1486237360156401674) (lf 3326211) (lf 8117414157133615939724)) (node (lf 1482925) (lf 8855446076609772716176) (lf 3490145) (lf 1482925))) (node (node (lf 43433863667727) (lf 106114751733905) (lf 15101321435) (lf 1687630)) (node (lf 1253401) (lf 139100906021045) (lf 16846332131) (lf 1253401)) (node (lf 1318945) (lf 15906480331) (lf 3440927) (lf 1318945)) (node (lf 7046897705) (lf 14564368533) (lf 3187075) (lf 7046897705)))) (node (node (node (lf 10134560903) (lf 4094009357) (lf 123709622395033) (lf 86871619387416)) (node (lf 82209907429036952849072140) (lf 4094107701) (lf 1013431976446263456) (lf 82209907429036952849072140)) (node (lf 120407194837147) (lf 106115557105825) (lf 16443580633) (lf 120407194837147)) (node (lf 88521357631641) (lf 53331750412365) (lf 3506491) (lf 88521357631641))) (node (node (lf 1006739467) (lf 1360113478899384334) (lf 1810525) (lf 131951865233436)) (node (lf 10403094675) (lf 35737953443865) (lf 16175145129) (lf 10403094675)) (node (lf 8043618172539944263818) (lf 5973286921) (lf 139104127525053) (lf 8043618172539944263818)) (node (lf 123705863905425) (lf 132506252353743) (lf 3457359) (lf 123705863905425))) (node (node (lf 95118293049483) (lf 62126769446953) (lf 139103053766861) (lf 119859250413626)) (node (lf 1237015) (lf 68723839311931) (lf 1974511) (lf 1237015)) (node (lf 1288047087694594070) (lf 119860593524939) (lf 3547567) (lf 1288047087694594070)) (node (lf 11745435815) (lf 14698569875) (lf 3342697) (lf 11745435815))) (node (node (lf 113809185431687) (lf 7084346957107568115856) (lf 14967070879) (lf 1785946)) (node (lf 720660063086346376) (lf 139101174472885) (lf 16846184627) (lf 720660063086346376)) (node (lf 53328528793629) (lf 14027432077) (lf 3178789) (lf 53328528793629)) (node (lf 15637749927) (lf 729171) (lf 3416479) (lf 15637749927)))) (node (node (node (lf 13355835527) (lf 12684992683) (lf 1794139) (lf 119856968712216)) (node (lf 114910844559497) (lf 16443154611) (lf 16040927399) (lf 114910844559497)) (node (lf 120407060603019) (lf 12953452704) (lf 16376463576) (lf 120407060603019)) (node (lf 88521357598865) (lf 62127843434513) (lf 3408193) (lf 88521357598865))) (node (node (lf 11476770955) (lf 1071953480082866318) (lf 68725718605853) (lf 113260301500446)) (node (lf 14161207443) (lf 1414163272303001626) (lf 16175145129) (lf 14161207443)) (node (lf 85835946946058649289785356) (lf 15638012103) (lf 1139548160517701820) (lf 85835946946058649289785356)) (node (lf 8264866511433774596240) (lf 123709085556881) (lf 3539287) (lf 8264866511433774596240))) (node (node (lf 112711552966797) (lf 132503030849709) (lf 123709890928797) (lf 138550948364346)) (node (lf 87421443301523) (lf 35738221912093) (lf 16040714415) (lf 87421443301523)) (node (lf 122606352326811) (lf 6241755211) (lf 3490065) (lf 122606352326811)) (node (lf 11745419399) (lf 7852466261) (lf 3457393) (lf 11745419399))) (node (node (lf 96217938911371) (lf 8855301943827497287824) (lf 53332555800657) (lf 131956428636256)) (node (lf 1269787) (lf 139100905971869) (lf 137455329755314) (lf 1269787)) (node (lf 35736342749201) (lf 1695823) (lf 3211559) (lf 35736342749201)) (node (lf 32438747504683) (lf 581655) (lf 85771570872336) (lf 32438747504683))))) (node (node (node (node (lf 1204359) (lf 102816082649227) (lf 6510288969) (lf 113259361976336)) (node (lf 113811198697607) (lf 12148170899) (lf 123710025212113) (lf 113811198697607)) (node (lf 50031738724379) (lf 9298023808194401632412) (lf 2072821) (lf 50031738724379)) (node (lf 35736342732817) (lf 8781650092566125297862) (lf 3522863) (lf 35736342732817))) (node (node (lf 9740205152083657170950) (lf 12684992653) (lf 138003542139091) (lf 86871887822876)) (node (lf 7674638256168252850316) (lf 11946737814) (lf 127558517047462) (lf 7674638256168252850316)) (node (lf 120407194820747) (lf 14228750536) (lf 2056411) (lf 120407194820747)) (node (lf 88521223381137) (lf 62128917192721) (lf 3178821) (lf 88521223381137))) (node (node (lf 11476885643) (lf 35737416622121) (lf 68725987057693) (lf 138549069316126)) (node (lf 15944596496403) (lf 1126003273486450842) (lf 1639371844329504812) (lf 15944596496403)) (node (lf 6936696433977169445004) (lf 14564270217) (lf 16779165918) (lf 6936696433977169445004)) (node (lf 160532187676712) (lf 132506252353681) (lf 3375457) (lf 160532187676712))) (node (node (lf 43432789811215) (lf 106114751766673) (lf 9298167940976811344076) (lf 131954281152576)) (node (lf 10671546515) (lf 106115557187741) (lf 1085498367919587504) (lf 10671546515)) (node (lf 999887088878043278) (lf 6241755149) (lf 3522845) (lf 999887088878043278)) (node (lf 7046766631) (lf 14295916693) (lf 3342709) (lf 7046766631)))) (node (node (node (lf 1543626759) (lf 1417261) (lf 123709622493337) (lf 131951059927056)) (node (lf 7600842263877932630150) (lf 1466515) (lf 1013431976714764496) (lf 7600842263877932630150)) (node (lf 87421711769747) (lf 1441187618913452064) (lf 16980549845) (lf 87421711769747)) (node (lf 53328528744465) (lf 8781650092566125265038) (lf 3211577) (lf 53328528744465))) (node (node (lf 900812294115631238) (lf 1433647) (lf 9224371956933029609626) (lf 119857237147676)) (node (lf 1812127763) (lf 1360022) (lf 197919140020264) (lf 1812127763)) (node (lf 6862900449933387776138) (lf 113263121064070) (lf 1711436585663037532) (lf 6862900449933387776138)) (node (lf 123705863938193) (lf 123709085573321) (lf 3162443) (lf 123705863938193))) (node (node (lf 1155085) (lf 35737416605713) (lf 123709890977949) (lf 131953073193006)) (node (lf 117108525703317) (lf 35738222026805) (lf 132507057627309) (lf 117108525703317)) (node (lf 8117414155484147122316) (lf 120410416455883) (lf 3350935) (lf 8117414155484147122316)) (node (lf 12081004712) (lf 1728595) (lf 3514795) (lf 12081004712))) (node (node (lf 87420906365067) (lf 132504104607913) (lf 15101321423) (lf 131955220676686)) (node (lf 48929945346057) (lf 103916399599773) (lf 16846332083) (lf 48929945346057)) (node (lf 18144022470681) (lf 13758980237) (lf 3473695) (lf 18144022470681)) (node (lf 7046766601) (lf 16443482325) (lf 3219847) (lf 7046766601)))) (node (node (node (lf 11208302727) (lf 7315365933) (lf 15101272217) (lf 102264782405656)) (node (lf 82209907429036952849072136) (lf 7852204085) (lf 1013430876934635680) (lf 82209907429036952849072136)) (node (lf 102814874558611) (lf 12953551024) (lf 16376463576) (lf 102814874558611)) (node (lf 88521357631633) (lf 53331750412361) (lf 3522875) (lf 88521357631633))) (node (node (lf 1812045835) (lf 1360112928808026126) (lf 53332555817045) (lf 138548935098396)) (node (lf 12013707411) (lf 1405158271937314856) (lf 1908937) (lf 12013707411)) (node (lf 8043618171440365453450) (lf 7047028745) (lf 1139548161054703836) (lf 8043618171440365453450)) (node (lf 123708011454617) (lf 123709085573265) (lf 3539279) (lf 123708011454617))) (node (node (lf 112710479093899) (lf 62126769446929) (lf 121510733389981) (lf 123157785346106)) (node (lf 2080579607) (lf 68723570860061) (lf 16175194319) (lf 2080579607)) (node (lf 1288047087694594062) (lf 113263389532298) (lf 3178761) (lf 1288047087694594062)) (node (lf 11745435815) (lf 119860996235410) (lf 3244397) (lf 11745435815))) (node (node (lf 96217938927759) (lf 8855301943827497320616) (lf 14966972575) (lf 131956025983066)) (node (lf 972865490711134356) (lf 106115557073053) (lf 15235440819) (lf 972865490711134356)) (node (lf 18144022437905) (lf 15906611405) (lf 3195173) (lf 18144022437905)) (node (lf 11879653513) (lf 729159) (lf 3539325) (lf 11879653513)))) (node (node (node (lf 11208417415) (lf 15906218155) (lf 1558296054712647754) (lf 123155503644696)) (node (lf 114910844690577) (lf 12685058197) (lf 15637995687) (lf 114910844690577)) (node (lf 120409073885339) (lf 178126521466952) (lf 1900760) (lf 120409073885339)) (node (lf 106113677910169) (lf 62128917192781) (lf 3473729) (lf 106113677910169))) (node (node (lf 13624254603) (lf 1071953480082833550) (lf 68725987057749) (lf 119857371365406)) (node (lf 12013756563) (lf 1414163272302936090) (lf 15638012073) (lf 12013756563)) (node (lf 85837127663781805736280084) (lf 13490512009) (lf 1139544861982818492) (lf 85837127663781805736280084)) (node (lf 8265006124671624773776) (lf 132505178579089) (lf 3359067) (lf 8265006124671624773776))) (node (node (lf 918828891648401546) (lf 106114751783081) (lf 139103322218701) (lf 113262583201856)) (node (lf 10268893331) (lf 68723839311917) (lf 1657386792527724592) (lf 10268893331)) (node (lf 88521357582479) (lf 6241787981) (lf 3522833) (lf 88521357582479)) (node (lf 1433767) (lf 7852433429) (lf 3482023) (lf 1433767))) (node (node (lf 113810124955787) (lf 8855301943827363070096) (lf 1585320401323098144) (lf 138553498501216)) (node (lf 17044376608779) (lf 139100905906333) (lf 134155586912434) (lf 17044376608779)) (node (lf 53328528793617) (lf 1504246261309063182) (lf 3359023) (lf 53328528793617)) (node (lf 32438747488267) (lf 1540279456575832086) (lf 86871082516496) (lf 32438747488267))))) (node (node (node (node (lf 1204363) (lf 102266259734699) (lf 6510288921) (lf 119856431841296)) (node (lf 113811198828687) (lf 1482931) (lf 123710025179345) (lf 113811198828687)) (node (lf 32437673615379) (lf 9298010295745849426076) (lf 2007253) (lf 32437673615379)) (node (lf 53328528777233) (lf 8191291231262545068174) (lf 3162419) (lf 53328528777233))) (node (node (lf 84122371432583) (lf 15906349229) (lf 121510733439131) (lf 102265050841116)) (node (lf 7674638256168252833928) (lf 1458342) (lf 130857454583974) (lf 7674638256168252833928)) (node (lf 120409073901723) (lf 1630279) (lf 2056379) (lf 120409073901723)) (node (lf 106113677893785) (lf 123709085573325) (lf 3227973) (lf 106113677893785))) (node (node (lf 13624369291) (lf 35737416622097) (lf 105181121531399715324264476) (lf 105564793733166)) (node (lf 46731190542357) (lf 1126003273486385306) (lf 1639378441399271468) (lf 46731190542357)) (node (lf 8117288054694580748428) (lf 1663051) (lf 3162371) (lf 8117288054694580748428)) (node (lf 1417385) (lf 8265082710607389065360) (lf 3408225) (lf 1417385))) (node (node (lf 43433863553039) (lf 132504104607917) (lf 8265136760400524181660) (lf 119860592590926)) (node (lf 10671546503) (lf 139101174472891) (lf 1085498367919390896) (lf 10671546503)) (node (lf 999887088878010510) (lf 14027432139) (lf 3359007) (lf 999887088878010510)) (node (lf 3825606697) (lf 14832836821) (lf 3252619) (lf 3825606697)))) (node (node (node (lf 2617434119) (lf 4094009387) (lf 14564368537) (lf 138548129792016)) (node (lf 1187857) (lf 3825639475) (lf 1013431976714764448) (lf 1187857)) (node (lf 87421711769739) (lf 1441187618913386528) (lf 16980549813) (lf 87421711769739)) (node (lf 53330676293657) (lf 8781650092016033906830) (lf 3359035) (lf 53330676293657))) (node (node (lf 900812294652502150) (lf 1360113478899417126) (lf 9224362949183415074970) (lf 123155772080156)) (node (lf 5570453523) (lf 11946737814) (lf 1974505) (lf 5570453523)) (node (lf 8043492070650799079562) (lf 5973352521) (lf 1711436585662906428) (lf 8043492070650799079562)) (node (lf 123708011454621) (lf 132505178595529) (lf 3195211) (lf 123708011454621))) (node (node (lf 9887797121271134789642) (lf 62126769446957) (lf 139103053766869) (lf 105565599039546)) (node (lf 954862087250813074) (lf 35738222026797) (lf 131957301805228) (lf 954862087250813074)) (node (lf 8117414157133615890572) (lf 113813212455051) (lf 3482023) (lf 8117414157133615890572)) (node (lf 1368103) (lf 6107603027) (lf 3539297) (lf 1368103))) (node (node (lf 113809185431691) (lf 132503030800529) (lf 15101321375) (lf 138552290541646)) (node (lf 119307280507029) (lf 139100906021037) (lf 16443531443) (lf 119307280507029)) (node (lf 18144022470673) (lf 14832771277) (lf 3490079) (lf 18144022470673)) (node (lf 11879653543) (lf 14832803989) (lf 3375485) (lf 11879653543)))) (node (node (node (lf 10134610055) (lf 7315234829) (lf 14564270233) (lf 105563317338136)) (node (lf 97317584773263) (lf 12685058227) (lf 16040927459) (lf 97317584773263)) (node (lf 120407060603027) (lf 12953551008) (lf 1999080) (lf 120407060603027)) (node (lf 106113677910173) (lf 62128917192783) (lf 3350935) (lf 106113677910173))) (node (node (lf 2885902347) (lf 97318524510375) (lf 68725987057755) (lf 102265185058846)) (node (lf 10403111059) (lf 1405154423310975000) (lf 1908905) (lf 10403111059)) (node (lf 8043618172539877081226) (lf 14027399367) (lf 1139548161054703804) (lf 8043618172539877081226)) (node (lf 123708011454609) (lf 132505178595473) (lf 3359063) (lf 123708011454609))) (node (node (lf 95118293082253) (lf 106114751783085) (lf 139103053766813) (lf 1523770)) (node (lf 2080563219) (lf 35738221977629) (lf 1958095) (lf 2080563219)) (node (lf 1288047087694561294) (lf 119860459298954) (lf 3178765) (lf 1288047087694561294)) (node (lf 11342766215) (lf 7852433491) (lf 3309933) (lf 11342766215))) (node (node (lf 113810124972175) (lf 8855234388183685070992) (lf 1008928926708908190) (lf 138553095848026)) (node (lf 972865490711134344) (lf 139101174472877) (lf 137455329886418) (lf 972865490711134344)) (node (lf 35736342749209) (lf 15906480269) (lf 3309861) (lf 35736342749209)) (node (lf 15637815465) (lf 729111) (lf 3383707) (lf 15637815465)))) (node (node (node (lf 13355901063) (lf 12685025453) (lf 1558296054712647706) (lf 1245208)) (node (lf 6493974569610265067656) (lf 16443220149) (lf 16040878247) (lf 6493974569610265067656)) (node (lf 102815008776339) (lf 1679561) (lf 2072827) (lf 102815008776339)) (node (lf 106113677910161) (lf 53331750395921) (lf 3506497) (lf 106113677910161))) (node (node (lf 10403045515) (lf 1071952929991475342) (lf 53332555767837) (lf 123155906297886)) (node (lf 14161240211) (lf 103916399583387) (lf 1941613) (lf 14161240211)) (node (lf 85837127663781805736280076) (lf 14564335817) (lf 2056431) (lf 85837127663781805736280076)) (node (lf 8265006124671624741008) (lf 132506252353737) (lf 3391835) (lf 8265006124671624741008))) (node (node (lf 1171471) (lf 97318524493969) (lf 123709890863261) (lf 119859653066816)) (node (lf 87421443301511) (lf 68723839311901) (lf 1657386792259289136) (lf 87421443301511)) (node (lf 122606352326807) (lf 7315529805) (lf 3375389) (lf 122606352326807)) (node (lf 1368199) (lf 14564368595) (lf 3506545) (lf 1368199))) (node (node (lf 113811198697611) (lf 1466419) (lf 1585320401323032608) (lf 1966192)) (node (lf 32437673631771) (lf 7084401006900703232156) (lf 137454121795762) (lf 32437673631771)) (node (lf 53330676293663) (lf 1504246261309030414) (lf 3408175) (lf 53330676293663)) (node (lf 102816082665643) (lf 1777753) (lf 95667175669776) (lf 102816082665643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1926304824b0c91 0x191e12582550c8d 0x191c2ff82490c05 0x191e19f83248bff) (w 0x1a161c783370715 0x16642b3c5f70acd 0x1a262fb85988d0f 0x1682345c687061d)) (q (w 0x15442cf45a18aa6 0x15f2346c56f0622 0x5fc240468f8bee 0x1a4e2b385c48d23) (w 0x17dc2c7469582ae 0x190c1d285fc8b1f 0x15f6344857c8d2f 0xe341b3c3670c8d))) (q (q (w 0xeac1d883248d13 0x1a6e1bc83248d33 0x175234ec5530ae1 0xc7426385a70bce) (w 0x156e2e6855a898f 0x17562c085dd0ad9 0xaa234fc2d10c65 0x34c15446a181ba)) (q (w 0x1a9608581548d47 0x1822344c689071d 0x59a353c17f02f6 0x17ac2c346a98342) (w 0x71414085730b0f 0x12441ef83668d57 0x11ac216842b091e 0x1ab628284fa86cf)))) (q (q (q (w 0x1abe187868702ad 0x1ac62f885f30b8d 0x172a359c08702c9 0x1ade2cf86b58b9a) (w 0x17742d946b988fe 0x1aee17981cc8b67 0x166a35ec69308fd 0x2235fc5f10be6)) (q (w 0x16f2360c1170236 0x1b0e2e285bd8bee 0x15a42c8c5f30b21 0x1b1e35c830e8d8b) (w 0x1b26086810f0011 0xc6c365c21f060d 0x15342d546cd862e 0xc92367c579063a))) (q (q (w 0xd22368c45d08b2 0xc742d285490b5a 0x16062a785808693 0x1b4e2ce85ad8466) (w 0x4c609980070261 0x1034099c3a70649 0x1b5624784910826 0x16e236bc3590649)) (q (w 0x17dc2db45b98bd2 0x137c2a985e08b6f 0x1b662a985848bd3 0xc9236dc1dd055d) (w 0x17cc2f846dd88a6 0x15462a8856e8be3 0x7322b7c1f70399 0x17b42ba46df83e6))))) (q (q (q (q (w 0x5922bac1c50b1a 0x95c0e6458d80fa 0x1b8e2d2831c8dc3 0x15e2372c46f0a89) (w 0x222a6c1c50a9a 0x58a2bcc123023e 0x1462373c11f01b6 0x97437046e98a0a)) (q (w 0xc5410c82c28dc3 0x142436f46eb85c6 0x732376c5190a3a 0x11416146ef85c2) (w 0x1a3c2e246f1858a 0xc3a379c47f0466 0xda41aa46b78d6e 0xade2ba82b68deb))) (q (q (w 0x18822bac50509f1 0x1b4c18746f789be 0x1be623685448da7 0x17142d8c5f70b61) (w 0x16fa37dc37f0bef 0x12bc34146fd8be6 0x1c0628285148dff 0x1c0e1bf85b30ad9)) (q (w 0x15ba382c1d30399 0x87c28c851d053e 0x6d418b831b082a 0x1c0e38181568adf) (w 0xe341c280430111 0xe141b483248e0f 0xa5c15347098922 0x1c261d387088e17)))) (q (q (q (w 0x1b860ee870b0dc1 0x124386c1dd047d 0x1c3e03f84db0716 0x1c4616982d10c69) (w 0x342346c68d02ad 0x11540a340d18532 0x8cc2ea81568e27 0xb8414182c28e2b)) (q (w 0x37414482a88e2f 0xcfc1a184e88e33 0x1c762a785da8e37 0x18bc33e843b0ce1) (w 0xc8419183ca8e3f 0x1c8e195838c8e43 0x13a4272837109a1 0x10ac37a84308e4b))) (q (q (w 0x1c9e10d82088deb 0x151a394c2c50592 0x42b985eb8bd6 0x21c3254573838a) (w 0xd161a2802c8e57 0x1cb6118857d061d 0x151e2a485470001 0x152607380e50011)) (q (w 0x8fc11e82190415 0x1cc618383148e5f 0x1652399c3af0649 0x20c0b345538aa6) (w 0x176c2a7859c8107 0x113e22786dc8a9f 0x87c11d45958852 0x7bc11d45db8436)))))) (q (q (q (q (q (w 0x1934123860c8dbb 0x1cd611682490c9b 0xc92326c5ff0c99 0x72c13e444b8896) (w 0x1ce60cc84908e6f 0x112a39dc4110649 0x89c26744498892 0x9e2225c5350a72)) (q (w 0x4ca13cc27b038e 0x17a42c24133875a 0x42f585a484f7 0xefc19243ad863a) (w 0x16160368164877f 0x1696249836f091d 0x14fc2f4c28b0591 0x1cf617182c68bd7))) (q (q (w 0xc5a367c6cf0389 0x59239fc31b043e 0xcb23a0c06d0342 0x1adc23e47438672) (w 0x1d161d284808d6f 0x11f22efc5cd0bbd 0x85c3674747880e 0x1d2e06a81528e93)) (q (w 0x1d36293828b09fd 0x15a23a7c2850551 0xcdc25347518be6 0x1b1415e47538682) (w 0x1d5e11385348eab 0x13423acc2df0619 0x49c162475b86ea 0x1d7e25784e88ebb)))) (q (q (q (w 0x42c0a947618a86 0x1d961fb847c8ec7 0x16fa3b3c1a7062d 0x103419245bf8ea2) (w 0x102c39d47518826 0xee61dc83be8e77 0x13a427182230eb5 0x13942668324877f)) (q (w 0xa7c161475b8e36 0x1a4c24047698536 0xe643b6c1550ed7 0x3fc0a9476f80ca) (w 0x1dce29385448ee3 0xba3bac51f0a69 0x4605380a50022 0xe2a36ec6dd047d))) (q (q (w 0x11f23bbc047007e 0x172a361c41f0d86 0x44c0b245cb8bbe 0x1de60cd81608bbf) (w 0x1dac0a9477b80da 0x76425984a28efb 0x1e06135831a8eff 0xab23c1c2f9062d)) (q (w 0x16ac18e478583ae 0x1e1e17c87668b57 0x11fa35fc6bf0a61 0x1a4c0a947898722) (w 0xe2c00d83848f17 0x1e3e16a82ba8f1b 0x13723c8c69302a9 0x2ec1544793872e))))) (q (q (q (q (w 0x1e5e25b851c8f2b 0x1e6625b81d90945 0x1e6e284828709f1 0xcb22d3c5a70639) (w 0x8625084a30042 0x14523cec32b0951 0x14143ba4515895e 0x1e7e280852e8eeb)) (q (w 0x1e86284828709f5 0x55a18ec5a90639 0x15c62d180d30ae2 0x5522d4c4af09c5) (w 0x7415347a380ca 0x2d406847a58552 0x1936185864c81a3 0x1e123a0c46f0e81))) (q (q (w 0xc7c384478581c6 0x62a580008e13 0x15820e2c5770389 0x17742ac454b8be6) (w 0x15862e685628ab3 0x15922aec5a30ab9 0x17b42d745638b46 0x15de2f385a68acb)) (q (w 0x162218ec5c30639 0x165c00045898b2e 0x165e0be876e8003 0xc322d1c1050f1d) (w 0x11410445a785a2 0x170e39382c48b5f 0x173600380bf0e51 0x13fa2eec307062d)))) (q (q (q (w 0x15122f3c4f907c6 0x10c1ab45ed89a6 0x13422f9c38d070a 0x134627184e90446) (w 0x2393c1110589 0x60ab80d901ae 0xc3a06bc5070a29 0x137206cc2d30a9e)) (q (w 0x1afc187476f8e3a 0x1e3e05d83d48d7f 0x33a3d3c0c107a9 0x51c0a580b1053a) (w 0x6b424847a982c6 0x8223d5c45f0776 0x99c0e647ad8082 0x1ec61e684fa8f5f))) (q (q (w 0xaa23d9c1010e95 0xa9a3dac28d01ca 0x12bc1df47b78932 0x1ee613f82a8877f) (w 0x13a425f82410d7d 0x17aa35fc4af09c6 0x35a2e1c28b0b86 0x16fc20f45eb8816)) (q (w 0x1ef600c80088f77 0x7323dfc27f0d45 0xc742eb47c184da 0x1c40b344c5898a) (w 0x1f0e07180088baf 0x87c3e2c2f10399 0x87c13b47c784d6 0x112a3e4c31b062e))))))) (q (q (q (q (q (q (w 0x12bc010444b8a1a 0x40421d841e8f97 0x1e5606087948f9b 0x53c0a580b3019d) (w 0x1f3e10f81cc8167 0x118623084630649 0x1f46273834109c9 0x13423e9c1d90559)) (q (w 0x134c18f84b18962 0x1f5e14381cc8fab 0xbcc3ecc26b0399 0x174e2a685d28fb7) (w 0x1ac629786b108f9 0x128a3eec34706f9 0xaa23efc4a90676 0x3042e647e1817a))) (q (q (w 0x173614582a68183 0x54a3f1c2ef0399 0x15342f247bb8f76 0x115422883248fcb) (w 0x1fa6138831a8fcf 0x14bc3f5c5010a2d 0xe4423f85c70be2 0x14d235fc4af0d7e)) (q (w 0x134c1df47ed8992 0x1fbe1ff8518877f 0x12823f8c4b90649 0xce401047f3896a) (w 0x103c19240218942 0x1f1c18d4339882e 0x12bc28e47c78ece 0xf9c1b786468feb)))) (q (q (q (w 0x1fde25c851c8c8f 0x3b604a80ed02ad 0x10aa3fcc2d30619 0xb4c18747fb822e) (w 0x1ffe28785168ffb 0x200617482830589 0x137a401c50f0399 0xbf40e640d981b2)) (q (w 0x1ada403c2fb100b 0x7c3a1480985a6 0x20361c884e69017 0x1afa407c5090a31) (w 0xcfc3ea46bf85a6 0xdd41b584289023 0xd561aa842e9027 0xb1240ac36f0649))) (q (q (w 0x1e9c27c48178516 0xb8c18a47a789ee 0x1dc0ca81649033 0x207628685189037) (w 0x1cc40fc06f0011 0x208e28683249043 0xb12225c44b0649 0x3f400048258172)) (q (w 0x172c26e40fd82aa 0x20a63f3842c904f 0x1f6a415c0410715 0x1f6e18d831704ca) (w 0x1532416c2f70d75 0x140a127c24f04a6 0xdac27142538fca 0xea61d4873286d7))))) (q (q (q (q (w 0x135419283af0961 0x1cce02381648963 0x12021b5c36b09a1 0x77c3ce47e58b96) (w 0x14941e987fa8f3b 0x77c19584a68ff7 0x135c19487f2905f 0x20c61b883248fe7)) (q (w 0x137a419c4b70a2d 0xe943a288358b96 0x20e617a81cc906f 0x55a41dc0e502c5) (w 0x20b418b483d81aa 0x21062878518907f 0x1f02421c3ed0649 0xdd427147c184ce))) (q (q (w 0xe9c39d4845864a 0x14d428984e2874f 0x88c29b48478992 0xe9441387449093) (w 0x11140c386b0904f 0x212e07081668d63 0x107a426c07702cd 0x10dc404484f820a)) (q (w 0x10dc35c87fc9013 0x214616a85308d73 0x214e17682e90399 0xb6418682950a5d) (w 0x117c22d8324852b 0x215e29385ec90ab 0xc3616682b10619 0x1b0a42cc2970591)))) (q (q (q (w 0xf7c27b485b8872 0x1fc1c744f787d2 0x217e1ef83d490bb 0x10a2430c2970a71) (w 0x1e3a431c42d017e 0x17dc1be478f87be 0x21961da84908bef 0xc5a3e2c2f50f89)) (q (w 0xb8c377486785e2 0x21ae080815490d3 0x22436c3290649 0x61c312486f807e) (w 0x1656290859490e3 0x22439c1cf0465 0x21ca43ac07f010a 0x9ec11948778db2))) (q (q (w 0x21e605c800884f7 0x10c421683e11029 0x21ee022872e902b 0x1cba107c20f0ae5) (w 0x774156457383b6 0x21fe388865690fb 0x91c33a83b70c0d 0x61418748818492)) (q (w 0xedc304488385a2 0x221612482470cf6 0x2052391c4d70e45 0x221e1c7838b066e) (w 0x1512444c12502c9 0xdd4233488b8a3e 0x223e1258600911b 0xf2a448c2490c95)))))) (q (q (q (q (q (w 0x15f4117489386de 0x15f610c8206845f 0x6e00c801b0951 0xab415380e710f1) (w 0x225e26a8544912b 0xebc268833b0719 0x12bc25143af89aa 0x124c22d813289a3)) (q (w 0x89c0e64899891e 0x40c062813c9137 0x19c03585fc818b 0x18ec03186048207) (w 0xe6c26f41038206 0xe5c2fb84808c0b 0x18e40be86028bef 0x3fc315489d8cc2))) (q (q (w 0x18ca44fc6510c76 0x228632c864301fe 0xb22451c44508f9 0x1ef2452c1270a52) (w 0x8ee11d8239007e 0x20a3dec2e30399 0x38c157408388ea 0x86c16248a783b6)) (q (w 0x1f7c19648a98592 0x22ae0cd85d68fbf 0xf5243dc87b047d 0x176c16348ad87c2) (w 0x14a421641ff83fe 0xe641d2866c915f 0x10dc21c86348cdb 0x24040872e9163)))) (q (q (q (w 0x195421c86268103 0x22d61cc84809167 0x22c431684450ced 0xb0610482c0916f) (w 0x14da45cc2190399 0x135c1c748bb8a0a 0x22fe1708316917b 0x14e429b8375099d)) (q (w 0x47c06d81609183 0x1ec628087b0823f 0xf5238fc8b70e3d 0xf0419248c388d6) (w 0x7411e43bb8776 0x21e42a188c5802e 0x732463c2ad054e 0x119a130c26104b6))) (q (q (w 0x11841b786d1089e 0x2c012446787da 0xc8c1e3400b8666 0x1da402282c4804b) (w 0x23262a0829b053e 0x82a465c39708fd 0xc52105c23d0082 0x119c29d48cd85ce)) (q (w 0x134c27244678a6e 0x11c0964537895e 0x23461e18324919f 0x128a469c2fb0a71) (w 0x12d419248d5896e 0x2366023813691af 0xe2a46dc4d70a89 0x1e623683b500f2))))) (q (q (q (q (w 0xe1e1c385430711 0xc0e18181cb0609 0x22182c51f0ae9 0xd04421438981ce) (w 0x11bc24985a5091e 0x18622bac5190a3a 0xa6c15345a5880e 0x1c3626c870c9087)) (q (w 0x187a46ec1a30c81 0xc5246fc679080e 0x8e2470c25705ee 0x172020c23d0082) (w 0x53c29d803906ee 0x7cc11e405d8292 0xc7c1d748e383ee 0x239625d8724875f))) (q (q (w 0x147245dc51f1175 0x81443c48e787fe 0x151243cc2c5058e 0x10ac38f48e989b2) (w 0x64431f48eb8866 0xc92353c6a70bfa 0x11341b348ed8a22 0x23be06580f886cf)) (q (w 0x30c13f85010541 0x17c409e82bb0a5e 0x30e16a854b0b22 0x1b1a150c3970901) (w 0x23ba363c2d10312 0xc8c20c48f18672 0x16a247ac31f11e7 0x1a9c44e45a989a6)))) (q (q (q (w 0x23de0d38866913b 0x1e2005c1e30015 0x11d440d407989b6 0x177e23985de83c7) (w 0x1eca40dc0df1155 0xc8c38447b382da 0x170e29385c28e13 0x1c22443c471110d)) (q (w 0x874267470988da 0x133e1b883c6843b 0xc52455c8e30399 0xe6430748e385e6) (w 0xe6431548f98cde 0x3943a748fb8bf6 0x23ce47983c68e9f 0xab247ec2970551))) (q (q (w 0x82c11c48ff802e 0x2406086883a8417 0xabe072828d055d 0x8ea481c1830c51) (w 0x6dc2fe423b808a 0x1d3c0e649058c7e 0x3943f0883a8e9f 0x1512483c0090fc3)) (q (w 0x242e23989098a4a 0x1b3a486c0e102c5 0x18404a40c7818e 0x243e0cb878280c3) (w 0x13e22e9c5d30959 0x65c43344f9893e 0x244e14f85169223 0x2456304839b0cd1)))))))) (q (q (q (q (q (q (q (w 0x22354c0750d51 0xa1c153491780fe 0x1f7e3ef84a89233 0x10b248dc0b7025d) (w 0x454004491d88d6 0x1c05b82c0923f 0x1c5c2d782c48583 0xc52490c2e10396)) (q (w 0x149c161492384da 0x249e14181cc924b 0xc52494c2571031 0x8de1708717046e) (w 0x1c5e0e689271241 0xc6c17182e10fb1 0x1e7c28c47d9862e 0x99413589268f3f))) (q (q (w 0x249614589249257 0xa2c2e6801d0551 0x75c49382a8925b 0x93c2d541d7803a) (w 0x2e44628008849f 0x6600c88fe918b 0xcfe1a0833f0a39 0x176a47fc41501d1)) (q (w 0x8fa497c2c9007e 0x24bc161493183b6 0x24ce17587e2925f 0x2249ac0b70551) (w 0x92c2fe49378032 0x24ee01f89369273 0x249a49ec1dd054d 0x24fe15482ad03b2)))) (q (q (q (w 0x14ba4a0c0f101d1 0xc6a3d8c41f0f62 0x135c37c41b5836a 0x148c17582c48df3) (w 0x250e1fd815685d7 0x1d5c4a2c5210a71 0x7a436745218a42 0xc4423f83650426)) (q (w 0x17140498095061e 0x101420085590b32 0x1e8c2cb856d0ace 0x1b3a3abc0650732) (w 0x84c0f483330802 0xc44348847f06ca 0x17140498095061e 0x15b42b385590b32))) (q (q (w 0x13a426483c683d3 0x119c273421389ca 0xcce28683250992 0x18b2142c285054d) (w 0x554352836581fe 0x22ec2708516878f 0x99c4918803062a 0x12ac3f54467862a)) (q (w 0x119e416846689c3 0x145a367c0ff0c61 0x119c25d87eb8a0a 0xd96085836488cf) (w 0x17e2401c4390c61 0x248e31881870306 0x251e082810b0c49 0x252630a80d50c6d))))) (q (q (q (q (w 0x252e30580630c81 0x58a18cc19f0631 0x924187494d802e 0x75e0eb82ac929f) (w 0x224a8c1e50959 0xa7c0e588c90582 0xa6c15382a9003a 0x254e03587148583)) (q (w 0x5240a2805908c9 0x255e257872492ab 0x1a3612380630d19 0xa0428185890bc9) (w 0x10542ba45898522 0x11f428087ee8aeb 0x17fc33245e58a5e 0x117c3a845ff8e6a))) (q (q (w 0x2840fa82748e6b 0x8dc15341f5814a 0x24a412e81cd124e 0x249211bc541062a) (w 0x13ea3a8c2e30406 0x136410447ef8516 0x8a411180a49253 0x42c03181548453)) (q (w 0x256e21e831c92b3 0x257612c825f0399 0x257e220843d0b55 0xab24adc44112b5) (w 0x174a4b0c1df01c6 0x4ac00441eb83d6 0x24be102892e8ba7 0x1c8a4b1c0d302a5)))) (q (q (q (w 0x38c07a496580e6 0x25a603a816492cf 0x11fa263c363098d 0x6c3ef496b886e) (w 0x25be042872e92db 0xe2a2c2c10f0b09 0x25ce037897186a2 0x145a2a3c1090a8d)) (q (w 0x105428c4975895e 0x23560ea88d492ef 0x25e623683b50925 0xf524bdc2550c09) (w 0xee22f3c4ff0bce 0x1bf43d845eb8bd6 0xe944b546fd8be2 0x25ae1dd84928f63))) (q (q (w 0xf0c19c80d70649 0xeb206bc761077a 0xf74055800d065e 0x11fc29783610066) (w 0x4f40aa815308fa 0x154435a85ef027e 0xaec2c9858f0ac2 0x3616a80ff088a)) (q (w 0xd12019c39d049d 0xa7407a80f3002a 0x93e3e8844e8157 0x8aa14ec1330919) (w 0x10e4363404d809a 0x124420683ba8457 0x141429c4345891e 0x224c1c543618a3e)))))) (q (q (q (q (q (w 0x1e2427343ad8d0a 0x103625b87ea8787 0x151a2b0c3e90eb5 0x1f1418b4107820e) (w 0x4cc39d84928a8f 0x1cea363c45b08be 0x1d6e248849308be 0xf160d083c50921)) (q (w 0x1fc2057c0af0b11 0x133627384e9099a 0x13341dec3bd11a1 0x1f4643982ac899b) (w 0x1abc2cc80d30d1e 0x10446247f1861e 0x21ce0ee887d054e 0x1d8c449c7bf0575))) (q (q (w 0xc3c2cc85670b1e 0x10446348c58216 0xd841a18460918f 0x1472230c6e90fd6) (w 0x25f61ff88d18956 0x25fe25a84170a39 0x1a924c0c00f020d 0x1cec247498380d6)) (q (w 0x73c06982ac930b 0x6cc1a2498782ae 0x26e04d88ee868b 0xa92477c0cb0601) (w 0x2ae14b81c90156 0xdfa152c6950901 0x4a4004498987ea 0xb2410d83089317)))) (q (q (q (w 0x263e2a0898d858a 0x7e40ab85d50469 0xaa416481cf01a6 0x222eac541054e) (w 0x18c38a4991925a 0x265634381549327 0x1792455c8ab0c95 0x159c2e285690be2)) (q (w 0x265e11e864a8bcb 0x18c08184710c0d 0x266e25d84e89333 0x16ac23f835f0a59) (w 0xd7e202840112be 0x1b0c23e83f90f15 0xfcc1fb87ba8a5b 0x250c1bf452d8a5a))) (q (q (w 0x171434e85b10d87 0xfd4381478b8b9e 0x1c0e3c5848107ee 0xaa23c5c3a50d05) (w 0x4643ddc28b0f86 0x1b7c28e47c38e32 0xa9c17482ed01e2 0x1f0c14582c50552)) (q (w 0x18c35746df8a82 0xb742a6835e8f87 0x14042b485f10bca 0x171423e83ff0a32) (w 0x66c32042dd8ace 0x1894239862c86bf 0x267e19c8518933b 0x268645884451339))))) (q (q (q (q (w 0x268e113821f0a6d 0xaa24d2c2cb1249 0x26a606989a78516 0x1144d285e502a6) (w 0x3ec238871f025e 0x4ac38c87ba825f 0x4be38c812f08ee 0x1eee0b5815b0c82)) (q (w 0x263c15480f1101d 0x1b7c34087bb0516 0x1eee46481cc8dbf 0x1f0a464c085047d) (w 0x1b7c33c47c3848e 0x269628481cc8dbf 0x1a02336c66d0c15 0x23924d5c631088a))) (q (q (w 0x9b44cd48e584da 0x206410c873c9337 0x7cc3dd80088e7b 0x3c4071851d0a32) (w 0x150415482a70dd6 0x1cf23ddc28b0e32 0x1eec36f473d8a82 0x1bc62a086f08dbf)) (q (w 0x10623ddc4b7094d 0x145c1f389ad8686 0x25d433a49af8a32 0x12ec13784e89363) (w 0x17dc33f49b3876e 0x1c3432545f78cd6 0x26de0358156936b 0x74c11e49b981aa)))) (q (q (q (w 0x14143d349bb84be 0xd8444688ba937b 0x1e943788008911b 0x270626584e6937f) (w 0x1bc24e1c1010a59 0x14740f980090fc6 0xa9c3d280f11082 0x1b7c38c828b0552)) (q (w 0xb0c37882088fc7 0x19c39642098a82 0x105c227472d848e 0x1dbe3b7856c938b) (w 0x12023c9c2490f25 0x1c7435a84df12fa 0xe5c187859d0b3e 0x38c0eb497d8492))) (q (q (w 0x271e03585d483af 0x172e3c985cb1195 0x20d61cb88351195 0x19d24e4c5e502a9) (w 0x181a4e5c683086e 0x20d24e6c60f086e 0xfc406848358492 0x15c62b885ce87e3)) (q (w 0x273e31982df0d05 0x16aa468c8d109bd 0x11fa221c443087e 0x73c37949d18866) (w 0x21de43b82ac8de7 0xb4c34049d38b9e 0x275e085852c93ab 0x199a4ecc0630c15))))))) (q (q (q (q (q (q (w 0x19024edc62b0456 0x35c33f49dd88e6 0x277e23a864081af 0x1c5416c81e105b9) (w 0x91c3e1868d02ae 0x274c3b242d980c6 0x91c21b82d901a6 0x274c34842d980c6)) (q (w 0x195a16ec3ff01e2 0x270c313468d8fc6 0x274e1ff86e88f87 0x1a4423e83950885) (w 0x3f62a886b501fa 0xb5c16d81e1056d 0x167c18783110466 0x211c19c42b78b06))) (q (q (w 0x110e4e689d685b7 0x27860a880631332 0x1fc2221c4430c0d 0x2784221824713aa) (w 0xd824eac4710c96 0x231646289e18596 0x12e425d88050665 0x150428e85191082)) (q (w 0x14144ba43338a86 0x2314402c64d0973 0x5ac4cc89d70866 0x1182462c1510c96) (w 0x182a4f1c7f10596 0x275446289e3048e 0x1a34325816b037a 0x1a8c3b848c582a2)))) (q (q (q (w 0x34351c5e504fe 0x1c444eb862d0cee 0x224c3b849e38e3e 0xc3c2cc85670b1e) (w 0x279607f889385a2 0x92444087610ce9 0x2794238864b0482 0x275a440c4710c5a)) (q (w 0x694401c8811006 0x2206346816b118a 0x12ac1fb88370dfd 0xb740f4851d02ae) (w 0xb4c166860f11f2 0x544081816b0fe2 0x1d84267853683d3 0x7a4120864d12fe))) (q (q (w 0x11143b2877083d3 0x19bc31585670d6a 0xc3c03585990b3e 0x35a166c7110fe2) (w 0xb3406bc2490482 0x5ac0f481a5059b 0x27843f841e98c96 0x73216ec1510206)) (q (w 0x144c4a2852105f6 0xccc20b82130976 0x115c16e82410c9a 0x11dc0b58543037a) (w 0x22040f4864b02a2 0x227c44941bd8d1a 0x1ba2109c1510c56 0x1fc41658361138a))))) (q (q (q (q (w 0x35c109c21300d6 0x7a40de81a501af 0x5ac0a8888108ee 0x6f634687e30c96) (w 0x1fac1ff84ab106d 0x14bc47c41e98dd2 0x17c435a850108fe 0xffc2cd859f0a32)) (q (w 0x1c7c38886b7061e 0x11cc0b584770326 0x1c7c35f42dd8c82 0x183c2fe819308e6) (w 0x150c16e864d048e 0x1afc32142dd82d6 0x18ec322844512fa 0x6940cd87110c4a))) (q (q (w 0xb760b5854305ba 0x25f416881e90bf5 0x19d4115863283d3 0x12e433689db03d2) (w 0x19040c98473100a 0x6f44ef82dd02d6 0x6f41af864b0d1a 0x7dc13941bd8cf2)) (q (w 0x189c45989c283d3 0xb764ac860a8457 0x1f420dec1bd0cc5 0x26fa199c56d0b02) (w 0x5fc3f8435f8516 0x1a360318247099f 0x1ade34682cb06bd 0x173237fc71906bd)))) (q (q (q (w 0x17523b0c1cd03b2 0x1adc32545d58516 0x217c3f746b78e32 0x182a3b2c5050dd2) (w 0x11ec46846b78d6e 0x12f441147e387fe 0x103c44647ef839a 0xbac0e647f18dd2)) (q (w 0xa40f7809e85d7 0xba417681cd00a2 0x1c642e6835f1322 0xce41d580a08053) (w 0x38c0eb80f700ae 0x17c01441d7804e 0x2403981d68053 0xa42ea87190232))) (q (q (w 0xbaa014c17f0c96 0x14b433b41d7924e 0x22dc0bf8151025e 0x145a097c47101f6) (w 0x179c4c782c10932 0x4bc2a0828b0b9a 0x6f435b80290e32 0x15043b2402988e2)) (q (w 0xb0610182c6825f 0x11c438c812f0051 0x4be2a088008053 0x3dc07983eb01a1) (w 0xbae095898a81a3 0xb02014c0290cd5 0x22160c54105da 0x1ac267435f8192)))))) (q (q (q (q (q (w 0x133e14589c687d7 0x175608e864b02fe 0x1ade08e812f0399 0xa41bd85d508ed) (w 0x150435645d582a2 0xab400a80d08ecb 0x1a32068c0e30f4a 0x1c642e9480185be)) (q (w 0xdec23b80d1099e 0x192c0de817f02a2 0x4da014c5d50052 0x1462068c003000a) (w 0x23c419c802b11da 0xda40258008899f 0x5140a580cd08ca 0x2940138219043e))) (q (q (w 0xc922e9c0570142 0x20840fa45d5819a 0x133c2318538900b 0x208e2a0850f05f6) (w 0x146241bc4bd0399 0x53a3f7c51d0fde 0x1fdc1924881853e 0x12ec28e47f78672)) (q (w 0xac021869a911b 0x51a34dc0a7014a 0x194a449c14b11de 0x275432d860105b2) (w 0xb66238817f0c96 0xc84066802d01f1 0x223407cc3390fee 0x2f435048b38672)))) (q (q (q (w 0xcec2ea814e8d43 0x2960528387043e 0xcee1d885070649 0x294232c3ed08c9) (w 0xce428e85190676 0x14b433940a588e2 0xeac11483790866 0x296238817f014a)) (q (w 0x7d41d5833b133d 0xefc440897483eb 0xedc4d981cd0196 0xfc16c80a503ea) (w 0x1a8409b88d90072 0x5440de854301f6 0x259a052c4710052 0xce43fb80f9019a))) (q (q (w 0x138a07cc8b30f0a 0x7a62a184e703d2 0xc941d8802b014d 0x51c0a580cd043e) (w 0xce428c846500ae 0x20842e941f588e2 0xa34154422988e2 0x7d41d5822901ba)) (q (w 0x3341f6814883eb 0x147428c8837064a 0x8a626783390602 0x255415482970601) (w 0x201219dc0c901ba 0x224c1ba833b0b52 0x8a419183ab00b2 0x11c405282d903ea))))) (q (q (q (q (w 0x51a052c029037a 0x3ca066c451019a 0x29433541f58196 0xb6617e8460814b) (w 0xcee19c88410fdd 0x1721bcc40d0399 0x1762a080cb05f6 0x3bc15681f30fd5)) (q (w 0x1e140048055028e 0xbee23186e9039a 0x73415681f101e5 0x3ce17d80c901ba) (w 0xcec231805d06f1 0x208c1bc42fb85b2 0x6f405282fb05b2 0x240718332814b))) (q (q (w 0x3ec08d811702aa 0x19b438142fb82fe 0x1ac1bd817f01f2 0x258400440f98c96) (w 0x1932199c11b022e 0x89c10f83eb0a6e 0x52a228c64b0596 0x3e4199845500b6)) (q (w 0x6404f405b88a2 0xbec0048241004e 0x9e02b811b022e 0x52c21988350cfd) (w 0xac19f80a7043e 0x147425587f7064a 0x15c325817f0672 0x258434d8008813f)))) (q (q (q (w 0x89c10f87030722 0x1c4c22a80c90296 0x5fc01380cd013e 0x16c02b864b00d6) (w 0x73400a81f4804f 0x560718785055a 0xfac165835f0291 0xddc1b981e90bfe)) (q (w 0x3e422a889300aa 0x9c00a86c10c96 0x16422a889280ab 0x5436080550452) (w 0x7c41564027804e 0x3cc411805c80ab 0xb6419d80150d82 0xdec23b802708ae))) (q (q (w 0xa40a881bd014a 0x5fc3e18652802b 0x9e0bf89e3116e 0x196c30088010c4d) (w 0x3fc22289c880b3 0x1c4434685fb0c1e 0x192c0a8810300b2 0xb34328405982fe)) (q (w 0x141c28c405b82fe 0x133404fc40f00bb 0x196412089570a86 0x189c16f897d07d6) (w 0x192c0bf85430cb6 0x11c402c805b059a 0x9e0bf864b004e 0x200c0bf822b0ca5))))))))) (q (q (q (q (q (q (q (q (w 0x11fa02cc17f08e2 0xb5c35a87570272 0x91c1cc868d056e 0x5fc32886010c4e) (w 0x14da02dc1510206 0xa7c17f40a58996 0x114c264853b0a6a 0x2962a080a50676)) (q (w 0x16c10982410c9a 0x16e0bf864b01d6 0x90412480a50cb1 0x1ac4e980fd056e) (w 0x5fc07586510c4e 0x11dc02d80d70c96 0x54400a802700b2 0x56014817f0c96))) (q (q (w 0x19e2013c7970399 0x1440504015802a 0x11c423a863c8053 0x18ec239866680b3) (w 0x6442fd405b80b2 0x1c40b040a18312 0xe5c33f40a581be 0x43c3bd40c98cd6)) (q (w 0xae0158028819b 0x1a0406bc4370ce5 0xc04112814681bf 0x3ce4d181cc81c7) (w 0x1e9a07cc50912e9 0x146428b840f0932 0x33400440fd8a82 0x3dc07a802d07e2)))) (q (q (q (w 0x3f427784a10a26 0x25840ec832d0f6a 0x38415682a912fe 0x6f423984750a86) (w 0x3da00ac0150c82 0x54331405580aa 0x3362848516802b 0x139207ac1730c51)) (q (w 0x3fc0aa4117844e 0x1f1a0b0c1730273 0xb7432041bd834e 0x1ac0b041e98cae) (w 0x195c33586410c62 0x21aa0f8c69d02c3 0x18320fac4390d7a 0x5f42fd421389be))) (q (q (w 0x92c305422982e6 0x24e4321422b8cfe 0xb363498160856f 0xb5e32d86a50c89) (w 0x1faa16cc0e10559 0xb7618d883f03ee 0x232a17dc4670029 0x165c38e85c50fc6)) (q (w 0x92c07f856d0ace 0x1904305863102c2 0xcce32b866b0cfe 0xcee0e481cb04ed) (w 0xcca1afc9d10a75 0x5ac0d8819d05f6 0x54325878705ba 0xbee0d887e885bb))))) (q (q (q (q (w 0x18c40b084450bc9 0x5ac16e81618d02 0x67418a82cb034e 0xcce32580150636) (w 0x8a611488710bf9 0x40c11487150c81 0x2ac0e780d301c2 0x90432583130e16)) (q (w 0x99c17d81cd11ee 0xbee00a833304da 0x1a0431882d502c1 0x192c0b581618cae) (w 0x23dc17d8317033a 0xccc133826d039a 0x254a17dc2dd002a 0x19ac320863102e6))) (q (q (w 0x194403586368667 0x34c070833286ef 0xc1c38581cf11fa 0xc6c10f8241037a) (w 0x5432581b1062e 0x5f438141bd85ba 0x40c305866b0c82 0x1f240f782ad01c2)) (q (w 0x19b432581a70636 0xfae0f782ac8667 0x674070831b0f92 0x1146447865887e3) (w 0xccc1f8822902c1 0x192c16e82fb037a 0xa0c1044161802a 0xb9c46682670f82)))) (q (q (q (w 0x82636f831a837b 0x824133826d0e2d 0x58400a8541037a 0x5417386fe837b) (w 0x1ef418b42dd82c2 0x6c43ec42e7917e 0xcce0f785cc85f7 0x82417d82e304ee)) (q (w 0x540b081bd05ba 0x6f436f8316837b 0x19e400a816105ba 0x6f60b9877082c3) (w 0xc5a104c24b0c09 0x111446542dd85c6 0x5be0b7862e85f7 0x15043d282eb0589))) (q (q (w 0x7a60f4867287e3 0x19cc229c9d70f85 0x1e1c41687f088ab 0x103400a816108e2) (w 0x11863e2876688af 0x3f2231c9df02c1 0x9940e6870b053e 0x5ac114831b062e)) (q (w 0x11c400a847508c2 0x34c0de40fd82c2 0x3416a86a288cb 0x1286329862d0cee) (w 0x1c7c23180fd08a6 0x11c422b801508c2 0x1b7c17340fd82c2 0x3f600a845701fa)))))) (q (q (q (q (q (w 0x150c28b84ef0f31 0xc6c0fb81ef054e 0x17342ee4161834e 0x7bc28e82ad01e2) (w 0x69e0e381c903ee 0xc5418d86df060d 0x5840e381c9034e 0x19e422b801501fa)) (q (w 0x143c4d78538802b 0x5fc0bc861681fb 0x5fc0c7861282c3 0x14144d78360834f) (w 0xbe423c822d002a 0xbe60b5831685cf 0x73222bc40d1059 0x6ec135826501fa))) (q (q (w 0x11e422b8315062e 0x11e411680150a82 0x115e48d82a881fb 0x6ec49582c50de2) (w 0x118e2a08315062e 0x184207ec2e701f9 0x1892173c17902e6 0x60e17386130306)) (q (w 0xc5c18a82710375 0x3f607e866285cf 0x13264dc83970ed5 0x1ac1cb80ff0ed9) (w 0x184431086190c2a 0xc5449583f0899b 0x133e0d5866c87e3 0x1b6434e89870465)))) (q (q (q (w 0x88c336835e89c7 0x1a742ae80ec86bf 0xc66132831881db 0xc540af82410fa1) (w 0x1b6417b84e5862e 0x19c305452d8b9e 0x73417b852d0632 0x119c1af83148a5b)) (q (w 0x11d42a082f70632 0x11d4335852d039a 0x67c233833a8633 0xc641798315062e) (w 0x57c1f542f3845a 0x1e0218cc317062a 0x1034179435f833e 0xbcc0b5883e85e7))) (q (q (w 0x243c1af892287d7 0x8b400a82f307d6 0x3f607e866308f2 0x1802179c0df08f9) (w 0x19121afc15700c6 0x1d2a1f5c6231372 0x1842296c619113e 0xfac22289a11372)) (q (w 0x14d623c822d002a 0x14ee31584450cdd 0x42c4ac874b0bf1 0x174c4a4835e8ba7) (w 0x40c271864086bf 0x19022eac2410ba7 0x173c34e85dd86be 0x1a3623c822d002a))))) (q (q (q (q (w 0x17e2179c41b05e5 0x1fd431086230f62 0x1a3417983ff080e 0xbce23c822d002a) (w 0x277c30d89991079 0x173c34e85d508e2 0x175623c822d002a 0x99c346c0f90399)) (q (w 0x1bda349c4810cda 0x239c3fa84ab0cda 0x178434983ff080e 0x11e4116801509c6) (w 0x101c45a44e38482 0x138c30985fd0c76 0x11e411680150206 0x5ac0d582f30baa))) (q (q (w 0x26c2271c315062e 0x19d413381cd0a12 0x186c30384070e8a 0xbcc2ea84e308e2) (w 0x11e411680150356 0xbce18a831702d6 0x138e34184450c65 0x11f4266853b0992)) (q (w 0x13241ff880e8993 0x133623c822d002a 0x18ec32189a11195 0x13340e645d58c8a) (w 0x1c7c3a344cd8baa 0x5426684710c36 0x1282266c479045a 0x11c402c84a18e3e)))) (q (q (q (w 0x11e426685cf03e2 0x1336203861283e3 0x8b400a847d08a6 0x1a6e458869388f2) (w 0x30a350c8b108a5 0x18dc31281cd128e 0x1a6c2e386a10c8a 0x6ec13281f11162)) (q (w 0xc540b582f305ce 0x11e41168015062e 0x27343a289ca8187 0x120423e866d08e2) (w 0x3a400f84a683e3 0x7dc15682a70172 0x150c061831503de 0x30e23c822d002a))) (q (q (w 0xb9e23c86b708ed 0xb9a179c3ff0fe9 0x47423b42e784ce 0x6ec17382770e7a) (w 0x47623c822d002a 0x4740d583f108c5 0x30c23c822d002a 0x118a08ec315062e)) (q (w 0x4544df42e78356 0x99c0e68927025e 0x101c3114115862a 0x9dc14586ea825f) (w 0xc5c2a081bb022a 0x8b400a80c3062a 0x47423882e708f2 0x11e41168015062e))))))) (q (q (q (q (q (q (w 0x106c23b41158186 0x1ac06a8618823b 0xc520ddc15502a6 0x30e06181150666) (w 0xf7c00380b706a9 0x11dc07489af0646 0x146428b84b50832 0xa5c14f82a90f4a)) (q (w 0x14ec23e41158a82 0x203426442e78b4a 0x8b400a85430902 0xbec310435588f2) (w 0xbee09784070c22 0xbec27383911311 0x542a182e700d6 0x12821f8c479045a))) (q (q (w 0x14d43c4446388f2 0x16d417d869d09ce 0x150c1aa83f105ce 0xd5623c822d002a) (w 0x19142ea89a10785 0xbd4166854306aa 0x7340618227043e 0x11e41168015022a)) (q (w 0x118c02c41158186 0x2ec27d42cd88e2 0xa7c15487a501d2 0x8b400a8541052e) (w 0x16221aac0c308f2 0x213c2d180c507ae 0x184c31b86250a5e 0x16f42f884530c8a)))) (q (q (q (w 0x17142e385630aa6 0x1c7c16686930b9e 0x8b400a81cd05ea 0x11c406182cb08f2) (w 0x30c4348355022a 0x3143e28182818b 0x30c23c822d002a 0x4562a1899a818b)) (q (w 0xb3613581ab0635 0x12040f883911335 0x1c6c2fb43558a86 0x11e42178419068e) (w 0x50c33985430a82 0x145c18d83e909e2 0xaa40f981ef0a3a 0x55c07d80d3055a))) (q (q (w 0x11e411680150376 0x174a0ddc2cd0206 0x1a740dd88e5056e 0x71c2a183550b9e) (w 0x6ee06282cd0186 0x150421787dd0b49 0x181c1048674856f 0x1c742d982b70cce)) (q (w 0x19b423c822d002a 0x15b40ab84cc8413 0x50406984f10412 0xc6c15682a70286) (w 0x12ac0fb81f30976 0x6ec1ff85190a3a 0x30c23c822d002a 0x47406282cd0206))))) (q (q (q (q (w 0x1a540f8411d88f2 0x186c472840701aa 0x542a180591332 0x11c40e38479045a) (w 0x4bc21b85e480b3 0x17742b385c506aa 0x11e4116801500b2 0xb2c17282cd023a)) (q (w 0x138a02cc0c50186 0x12041cb8391022a 0x14ea08ac2e708fa 0xfac337411d8a6a) (w 0x14bc28088328283 0x17c408e81410377 0x4542e785c70d3a 0x164165822d002a))) (q (q (w 0x4560618479018a 0xbec03585710559 0x239c2d281f30976 0x19041168015022a) (w 0x45623c80c500b2 0x11f42e385f10375 0x5433b861b080e 0x47623c871f045a)) (q (w 0x18d20a0c3ff0f2d 0x17c40dd86230f66 0x11f42e785c70d3a 0x11c438f811d0282) (w 0xb2c1168015022a 0x11e406280590c82 0x63430940598186 0x5e42fc40c382fa)))) (q (q (q (w 0x60c16680c30bfa 0x8b400a80c500b2 0x244441c405988f2 0x164061c197062e) (w 0x14743a184a6818b 0x7bc0fb82ad01ce 0x65c06281158636 0x31602c84750a86)) (q (w 0x57c13387d70551 0x25d208ec317062a 0x1a04165852f0a02 0x11f42e385f1023a) (w 0x11cc23c80c50e3e 0x181a08ec2f300b2 0x18c20a0c66700ce 0x6ee32b86810b46))) (q (q (w 0x67c154827f0282 0x11cc18b84e502be 0x217c3d041f188ea 0x7ce2398541101e) (w 0x181c0a0824b0465 0x73c13f81bb0cea 0x57c0cf82ad0552 0x7cc0e6821f0636)) (q (w 0x7c423a84730f6a 0x11f42e786d90aa6 0x47423c80c50e3e 0x84a0a0c05908e6) (w 0x67c12080670cda 0xb2c18b831509ca 0x1b6438e85f10a5e 0x14042e785c90b8e)))))) (q (q (q (q (q (w 0x4bc28c84ab05f6 0x5041ff88e70b4a 0x31438f822d002a 0x11d408e847308f2) (w 0x1cf449f414180b2 0x9da0ddc15f02b6 0xc540ad819f0e7a 0x8b40a08869062e)) (q (w 0xc6a08ec11d00b2 0xc6418383330376 0x31408e81c9038e 0x1d3c0f940c580b2) (w 0xc5c18d821f060e 0x164062816b0186 0x30c43482f88187 0x3140b58115018a))) (q (q (w 0x198c2a1805908ea 0xfbc067405981fa 0x151a061c1450296 0x17b433680c58356) (w 0x219a07ec2e70a4a 0x132433681cd0356 0x12042a284d30c86 0x190c26784c8822b)) (q (w 0x4542a2873f09a6 0x120407e83970a4a 0x31408140fd81d6 0x18ec29680d502ae) (w 0x26e4320411581d6 0x3f42e7869d022a 0x45626b890881fb 0x5e432040fd81fa)))) (q (q (q (w 0x31431640fd81fa 0x195c4eb81bd0886 0x173c34e815700c6 0x3f406a80df08fa) (w 0x14942f640c582f2 0x476185805901fb 0x506081866d0549 0x56e13582cd0e61)) (q (w 0x71c0e4811d0282 0x31406a8179022a 0xc2c02c84070a56 0xd7c0318606822b) (w 0x11f42e7869d02ae 0x101c0bc80eb01ae 0x71c08a815b01aa 0x16429580c50392))) (q (q (w 0x1aea08ac4070616 0x47628283610a42 0x3ac23c8505135e 0x125c27b87a68283) (w 0x222c28287eb0dd2 0x101c06281410a3e 0x222a062c30b00b2 0x1034340414189ae)) (q (w 0x170a062c115018a 0xaa40748007016e 0x314145892d0ee6 0x3ac1858059045a) (w 0x26bc4168360818b 0x126c28e40eb8a0a 0x56e16b8676822b 0x5e628b849909f9))))) (q (q (q (q (w 0x14fc13381170629 0x273406b878a822f 0x19da06bc48108fa 0xa920d5c65b0216) (w 0x24820ddc06b072e 0x12dc07541f18506 0x42c33340eb8fd6 0x55c0a9806b06ee)) (q (w 0x82642488c083e7 0x2392062c0c50c81 0x45c4d24213838e 0x134c25789750426) (w 0x31430f41178bda 0x18c3c8874484d7 0x195c318860b01fe 0x1d9c18b81b10cfe))) (q (q (w 0xa9647b88388507 0x173c154869d08c9 0x1114006847d04fe 0x195c34082a50c62) (w 0x126c484885e856f 0xaa428b817901ba 0x203c14385090e16 0x9ac15b8282859b)) (q (w 0x45e1858059022e 0x13bc46d880b0949 0xab4153851709da 0xa0e0ec8797096e) (w 0x60e0e682f10305 0x60c15282cd060d 0x5ac18b831b043e 0xa0c08b81838506)))) (q (q (q (w 0x9da08bc30b00b2 0x40432942778446 0xbd418b42a58c4e 0x18ac0068650856f) (w 0x45a166c27f0cde 0xa7c18a42d785e6 0x1c0c16642e58676 0x126c081866d054e)) (q (w 0xc2c02c854511b6 0x11e438f8454859b 0xb9c29282cc85cf 0x1e5c30f84610a3a) (w 0x60c16b811707fe 0x60e1858059018a 0xc6c18b8265060d 0x118440781830362))) (q (q (w 0x45c1ff87970c3e 0x472062c641018a 0x125c20787a7089e 0x1ba428284b7096a) (w 0x9ac08bc51f0fd6 0x31418580591116 0x7c43a881cc818b 0x173449681d90012)) (q (w 0x9ac38c811d8a4e 0x732062c22d018a 0xc6c17082e30666 0x7dc2514183862e) (w 0x141c20c41b183b2 0x11e43fa89751022 0x65c14187c883e3 0xc2c02c822d018a)))))))) (q (q (q (q (q (q (q (w 0x1384358419783e2 0x18c416a824b09be 0x195c340867f0c16 0x12042e4871d04d7) (w 0x101c31042cd8cda 0xc5412084df05af 0x1c742f8852f0596 0x23ac23f85c90b8e)) (q (w 0xa9c15684f102b2 0x4bc47384ab0936 0x314185805908f2 0xb341ff85190a02) (w 0x248c2a288db0cda 0x16414187c9032e 0xa0e11681f10616 0x19fc30583a504d5))) (q (q (w 0x17ec1d2863284d7 0x172438e826a859b 0xa0c29288df01ae 0x65c49181f108f2) (w 0x65e087858c81af 0x58c0b3810f126d 0x16140f8c7b50712 0xf7c4d6426b833e)) (q (w 0xa1c407851702f2 0x994183870b053e 0x67c23c83170636 0x16406280d704d6) (w 0x1b444440d78616 0x240ef889482f3 0x1b60368732833f 0xb2135c0e70bad)))) (q (q (q (w 0x59a016c0f700aa 0x240407081631276 0x2ac3654055833a 0x67402a83170636) (w 0xfc483405581c2 0x15440d816302ce 0x16406b819d01c2 0x5a202ac0c50616)) (q (w 0x8b42ff40ab80fa 0x3de269877e81af 0xf120cec1190581 0x136c464428388de) (w 0xb8e29589a08583 0x5e2173c1950b09 0x1364439417988e6 0xbce2a188c685e3))) (q (q (w 0x1b1a006c1730019 0x5d407642f588da 0xbe623786a881db 0x1afa0b9c17303e9) (w 0xc8401241f589a6 0x1543da811c804b 0xc5202ac0c5045a 0x216a062c8190dde)) (q (w 0xb9c0044105820a 0xd2c2b2857a823b 0x222c08b80ea85f7 0x154185805908f2) (w 0x1dc202cc67900ab 0x39c04140eb81aa 0x45e14f89748107 0x192a183c70b0399))))) (q (q (q (q (w 0xbc4325430b89b2 0x18240b7863e8633 0x1e8c306416f8452 0x132114c6431142) (w 0x6dc114404d897e 0x1bf2114c16b0346 0x3fc15d43338876 0x13e21a5c2d50677)) (q (w 0x16432543558a7e 0xd7e12e82f080b3 0x18ea1e1c1b70cf1 0x6bc11443c58a5a) (w 0x5840d386388453 0x6360c68602834f 0x20a21ebc1951075 0xbbc0eb43eb8236))) (q (q (w 0x75a163c523058e 0xc3a0ebc2c70406 0x1f9426f4203845e 0x6360c68616845f) (w 0x51207ac0f50c71 0x5fc3124145834a 0x198a07ac0f50312 0x149c2f4417f82fe)) (q (w 0xfbe0c9890c858f 0x93a1f8c0491055 0xb4c32b424f8a66 0xa6e14d8860881f) (w 0x13fa221c3a90709 0x1902229c0bd017e 0x63c2fc445582a6 0xf7c19244618322)))) (q (q (q (w 0x18a40c3860288c7 0xedc4b940a18142 0x1ee415d43b789aa 0xd3439d44658b26) (w 0x21426d872e8937 0x494055408583b6 0x128610282c88157 0x10b21e4c33f0791)) (q (w 0x16b225dc3510eee 0x6142fc44c98496 0x6040c585fa899b 0x13362668610899f) (w 0x1332270c71d12f5 0xda41a944cd899e 0x133e03285fa86a7 0x138e0bd81710bf5))) (q (q (w 0x183a272c10b083d 0x16fc27244e780ca 0x5fc33c44e58ec6 0x644305417f8c82) (w 0x187c0c086308323 0x5b431c44f18cc6 0x18c20b6c6290c2e 0x5b427bc64102e2)) (q (w 0x13e60c7861e82db 0x64433c45218cc6 0x148e28485148323 0x118430e818b0c11) (w 0x16642b3898288c3 0x14ce25a851c8a5b 0xcfc42a453590aa 0x158e035864a8a8f)))))) (q (q (q (q (q (w 0x159633383970ce9 0x124a2b8c87d0c95 0x19e22bdc3c10366 0x3d433c45858a42) (w 0x11840c6866081eb 0x118634f8664831b 0x173227bc4f70cc5 0x11448f458983ba)) (q (w 0xaa22c6c925102e 0x7543dd45ad8f1e 0x136446a45c389b2 0x17564a7867e8ba7) (w 0x124a0cec19d0399 0x17f22ebc3c10342 0x24922eec625030a 0x16322f2c817008a))) (q (q (w 0x138c2ee45e9925a 0x17de00b89308bbb 0x73227ec5ad09f9 0x122428c45238a46) (w 0x16b603281568913 0x51a2ffc2df0a5d 0x1a1c3fc462180a2 0x1ff2316c6a50c53)) (q (w 0xc62343c5670b32 0x1a4e187894f0482 0x146234ac2b30a99 0x7c196469b9086) (w 0x1e5c2e1841110fa 0x1a863e7831a8d3f 0x1a8e07f89951105 0x1372354c06f0719)))) (q (q (q (w 0x17142ec847f06c6 0xe9404a4363873a 0xc00380e8812b 0x3c0f0820e8d63) (w 0x8cc11880ad006e 0x1a7436c815702aa 0x134c3af40378526 0x7862868514815b)) (q (w 0x83e2d482230159 0x16841888037061d 0xa60378028806f 0x55a111c0070475) (w 0x1bec24042318d3a 0x143616f894e8477 0x22ba1c1c3830479 0xb0448b46b7824e))) (q (q (w 0xa2405b82c88583 0x7fc36e81cc8513 0xecc10741ff840a 0x1afe04e83ca8d77) (w 0x29e10f8225014d 0x82210c5bf0841 0x12a010c4af09a6 0xd443bb83f100fe)) (q (w 0x85410882bc8b7f 0x6841dd84908423 0x12460bb89b8842b 0x112a363c51f1379) (w 0x83c0e6444b8646 0x1e5c287866b0752 0x75a0f0c51503c2 0x1f44b841d78246))))) (q (q (q (q (w 0x1b2e236866a8a1f 0x1372179c1d305e5 0x6bc15b46dd84aa 0x1b7e2a088a8856f) (w 0x1bbe14589351321 0x13ea1fcc3f902a5 0x1bc62a0829f052e 0x8da37bc1b70fb5)) (q (w 0x3542d6423785c2 0x202c28e42e18c22 0x205a37fc2ad0df7 0x134c27447038a4e) (w 0x72c13a44b38966 0x5420c42758392 0x1c4e237801489d3 0x7b419a83d90e91))) (q (q (w 0x9ec26e847f0126 0xe941b180950e8a 0x17642c186b50ab6 0x7b612582330d1e) (w 0xe2c1c6834d10d9 0xe9423f427b8d32 0xd36209857a866b 0xb0e16285af0585)) (q (w 0x16aa162c22b0465 0x17221b1c401080a 0xf6604984810ab2 0x104e21488cf0855) (w 0x18c2214c4110a65 0x25e2215c6810876 0x58433044dd882a 0xd2e362834a82c3)))) (q (q (q (w 0x552299c54f0f25 0x153e03183a50ede 0x1c09480c10de9 0x4a605b88248183) (w 0x192a299c533129d 0x149427e455b847e 0x25dc074457b8f36 0x18fc0bb81608b5f)) (q (w 0x26120b0c1a70c3a 0x69e42a87ab035a 0x3a2268c4d309a1 0xb5c33d45c98672) (w 0x13a44d7844a85af 0xc3a225c5410a26 0x3a230ec665139e 0x102c40e46c5802a))) (q (q (w 0x227408c86208e63 0x19ea08cc16b01ea 0x1c12399c66d122a 0x150438b4237846e) (w 0x150437581d9046e 0xbca11bc28b054e 0x24f2179c1cd04ba 0x77411c4705850e)) (q (w 0x95c2a183150436 0xb5c1cb85a48473 0x18d409c86448e2f 0x77434d473d8cb6) (w 0x1cba39fc87d01e2 0x8dc07486b10032 0x21f40af873f050a 0xc5a0afc1dd0a86))))))) (q (q (q (q (q (q (w 0x57e0af831b0dc2 0x1640af823905e5 0x4041fc87cc82bf 0x190411bc5bd0ace) (w 0x11422b42398b32 0x189c38189250516 0x253c3fe82cb050b 0xa12179c6330492)) (q (w 0x1c92142c2cb05a6 0xfe64ba87f50ac2 0x12bc142830f0482 0xa1629582f309a6) (w 0x190c26984af07f1 0xbce18782410d26 0x14c410b83dd04a5 0x4fc09e85ff052a))) (q (q (w 0x40411b855f0bde 0x79c21d852b05e6 0x198c3ac82df061e 0xbb42f4413d8472) (w 0x24bc48d413f8a4e 0x258a10bc4d90db6 0xa142cc82a90ace 0x263407d82170c96)) (q (w 0x14ac20d813f0c4a 0x72c2938663027a 0x17ac107413f8516 0x8de1cd837e842f) (w 0x8e63a687950bcd 0x18ca129c28b0a4e 0x924174829f12ea 0x73c0ec8203039a)))) (q (q (q (w 0xb1c2e681f90596 0x149c14582c30c96 0x1e843c7851a850b 0x12640e6876911fa) (w 0xa1415f85cd03b2 0xa2c29385890586 0x4f420d813f04a6 0x3340e6413f8cc6)) (q (w 0xa160ec8499019b 0x195a118c05f0461 0xed43ad413f827e 0xa561bd81ad0d96) (w 0x1cba15fc4150a39 0x13643ef80030036 0x90c18c401b83ba 0x162c15a86ab0482))) (q (q (w 0xa3c0f382810b0e 0x1c6c1dc841883cf 0x25d43fa80ad07d2 0x114386428189a6) (w 0xad60ee864a851f 0x95c161c7d71279 0x147212ec2f104ba 0xe3c0ac849d1282)) (q (w 0x24192834f0096 0x276438a4159803a 0x1fcc0ac80e50c82 0x73c069850709d6) (w 0x13f20acc54502d6 0x56428c85170932 0x1514151864b0a4a 0x884132831702b3))))) (q (q (q (q (w 0x7bc45c81cd043e 0x8ac0ac42658482 0x89410d864b036e 0xc6c0ec81cd062a) (w 0x192c02a867904ca 0x145c24c857a82b3 0x8ae28482258a32 0x562112c29f0449)) (q (w 0x18fa0acc2a30456 0x8ae33d86490e2a 0x224115856f0d61 0x7643e4816b02ba) (w 0x17c00e81cf01a6 0xc5a115c64b00aa 0x89204bc315012e 0x56411580970546))) (q (q (w 0x1e04350422589ae 0x8ac04b82250786 0x192c02a84d702b2 0xc6c10f87d6812f) (w 0xf0c1538781062e 0x1414104415980aa 0xd2c3b842098a3e 0x6400f8688844b)) (q (w 0x13b428c85af0816 0x68c46d80b90a7e 0x25c15380550cf2 0x13b446d422b8c96) (w 0xc6c3e481f70a2e 0x25c15381590456 0x252c16240978c96 0xaec367864082b3)))) (q (q (q (w 0x8ae0ac857f0b22 0x6dc0d781a30cae 0xc6c0f787ce84cb 0x9fc0e782cb04ca) (w 0x18dc4a4899284cb 0x18c41e42e98c02 0xbce31285fb0c22 0xb5431180eb0c89)) (q (w 0x160c2a882f30456 0x6bc0d182e902b2 0xc5c120816b036e 0x992075c56f062a) (w 0x73c32580eb052e 0x25c154827f055a 0x5660d7878281d7 0x8ac16582090629))) (q (q (w 0xaa413f81cf0c96 0x3ac0ac8097055a 0xc6c0f787c882b3 0x56422882e88413) (w 0x1bdc104816b0346 0xab40e7864b01d6 0x15433c80970ade 0x15612e866b0c96)) (q (w 0x89204bc1a311fd 0xa9c156827f01a6 0x566385831681d7 0x225c15384ed12e9) (w 0xebc20c420980aa 0x3c404b80e902ba 0x2241b5838a82bb 0xea40ae800701ca)))))) (q (q (q (q (q (w 0x743fa89750a22 0x9c414382a9095e 0x45c18a401d89aa 0x3cc18a401d803a) (w 0x45c18b40898f5e 0x1541048089003a 0x119c02a84d50426 0xbc200ec66b00aa)) (q (w 0x7602a801d04c6 0x7600e86cb02bd 0x15600e858900b1 0x1ca2044c5890039) (w 0x1bb404b86b1016e 0xa2c49686eb0552 0x15bc0d185cd0a4e 0x7402a80890306))) (q (q (w 0xa2410d8128803b 0x226094800880ab 0x25e32084e30cc5 0x24a2044c5270111) (w 0x1c293828900aa 0x24b41754055934e 0x54c2b483330cce 0x18ac337863b02e2)) (q (w 0x263407d82cb0cba 0x72c177828b05da 0x34c26b8527003a 0x3cc091838881e7) (w 0x72c17782ed131a 0x1541458527003a 0xa7c1aa870a80ab 0x269c02a828b0ec2)))) (q (q (q (w 0x24b404440558ee6 0x149c4d380550bca 0x3ce26a844280ab 0x247421684730d89) (w 0x4a63548706822f 0x576235893d0029 0xeda0afc1790011 0x149c2f2417988e2)) (q (w 0x82623986b68307 0x1d72109c4750d65 0x136c42e42258a52 0x2ae23880aa8457) (w 0x175a086c10d07ad 0x11c4287425d88de 0x2260c1808884c7 0x1632132c4710975))) (q (q (w 0x136c2df42718a4e 0xa5e0d984dc8513 0x8520f9c15103e5 0x5c4351421588de) (w 0x30629480c082e3 0x4a2147c03f051d 0x48c0ff41298006 0xba6143857a83ff)) (q (w 0xe2a176c24b0a9d 0xed403b847509ae 0xab437d84a485df 0x12dc0ec84a309ae) (w 0xa26238828885e7 0xba20ffc07b03fd 0x1a2c0aa42e98a12 0x128218cc063048e))))) (q (q (q (q (w 0xdd445d43338256 0x12d449983250a72 0xe2a1a5c505096e 0x186a1a7c6851062) (w 0x139c322435581aa 0xe264d4815686eb 0x1834032816b0452 0x68c321801d036e)) (q (w 0x9de13b88ba8453 0xa7c28c849905d1 0x87c0e681591226 0xbca0acc31b062e) (w 0xa9c0fb851709de 0x5660ac831b03de 0x1324325429f91ba 0x4e40e781dd0ada))) (q (q (w 0x18c400e806501d6 0xa7c34081af02d6 0xa7e32b867f02b2 0x4e42b685810589) (w 0x73c0ee864b0206 0x1804307890501d6 0x741bd829f0bf6 0x6dc0d1816b08f2)) (q (w 0x182a075c159035e 0x1baa0d7c159036e 0xb9414581cd0a4e 0x17340ee81d90a2e) (w 0x17643028228853f 0x8cc2c1868f0aa2 0xa7c25581af039e 0x17340ee864b0206)))) (q (q (q (w 0x5640d181b701d6 0x314120801d06f6 0x7607585cd03b2 0x10340db831304ed) (w 0x1f6c3e440c5803a 0x31600e840d018a 0x103406288e10585 0xbdc1bc40c5803a)) (q (w 0x74062831511c6 0x1f5a062c059003b 0x314178835f04ae 0x77402c40c5854e) (w 0x255a00ec01d018a 0x9b434640599346 0x162062c01d04ce 0x119c062831509a6))) (q (q (w 0x10dc30d401d803a 0x120423f8407025e 0x4c401c814e80b3 0x38c0a44039826e) (w 0x183c35c8606818b 0x18e2071c6010c06 0x18f431b86450d72 0x195c388866281d7)) (q (w 0xf1c1528154825f 0x1cbc100823e8263 0x226c3ba41378a86 0x89c3ba414f86c2) (w 0x19b4071415986c2 0x9542fe40e38c12 0x3ae07586390c86 0x5220d1c50b11a5)))))))))) (q (q (q (q (q (w 0xb0411f40398072 0x6de26d864a835f 0xfaa0cac19504d5 0x191c422422786a2) (w 0x614304422987ce 0x286050862f0cc2 0x1ab211fc3970cb1 0x13ea05ec0bf017a)) (q (w 0x734285829b08c6 0x12041ca895e817f 0xf040d3425588fa 0x13740b641a78eb6) (w 0x235a12bc16b0bba 0x189a133c45d08b2 0xd943298101128e 0x120c13387008203))) (q (q (w 0xbfc24c870a84cf 0x5641b087eb0d8e 0x9b6398826708d6 0x9b213bc4150fe9) (w 0xbf41bc426d803a 0x150413681a306c2 0xd2c3f5426784ce 0x1ba420582670a82)) (q (w 0x9b61cd86dc84cf 0xa6e29b83710159 0x18c0b8801d0cc1 0x19ec317863f0496) (w 0x17144518682853f 0x4e43b68567074a 0xa96320806301fe 0x8cc0ab89810aad)))) (q (q (q (w 0x1b6434e8035009e 0x130c26083d90eda 0x92c41380630b9e 0xb3431286350e8a) (w 0x5bc14f82a50c66 0xcbc2624035811e 0x11fc0fd83db073e 0xaf419a88510a5e)) (q (w 0x164407f82d5088a 0x159c2e285690be2 0x131a027c0630272 0x137c108843f0662) (w 0xe9412582ed066a 0x1c742e2804f0d06 0x15a42b685670b22 0x190403180ff0272))) (q (q (w 0x3c0838554809f 0x55c0aa80950016 0x1a742ae80ed0466 0x2e031824b0db2) (w 0x25440f681c30959 0x137c198895b0ba2 0x2c2e785e1066a 0x189431a824b00c6)) (q (w 0xd40278633059a 0x2e047816f053e 0x18fc33081710ca9 0x5ec18c400f8c5e) (w 0x13e0c0862e806b 0xd8a047c8550e71 0xd3422440018002 0x11cc4a685de812b))))) (q (w 0x135c41740ed8226 0x70e00e866281ff 0x740b5808302c1 0x7ee26b879c83db) (w 0x18e1238063006d 0x25ba108c37b00a9 0xc0ed84db125a 0x3b7))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,708131022206225908286032560138),(5,623994323613861535828511416337),(6,4612122900030191558685),(7,4543735176413940246811616043212814),(8,515043509127709532471063355532),(10,123160269013145),(12,1171591),(13,124258639888559),(14,193),(16,132506319528142),(18,1008923428546789520),(19,14496989356),(20,62871780292669494613074056),(21,515043810768819082324989821067),(22,65289373677479522341093510),(25,279803768429039432424491483185),(26,2398346971400487780369),(27,130868618266211813188427790),(28,4462669911486872350414054800654482),(32,1071953480082833547),(38,6936768500368373817357),(39,8264843959344669401113),(42,14899699790),(44,106394770266968805148852256),(45,122601586933790),(46,1769685),(48,673463562802440916150167601159),(49,15975173127648921772049),(54,8191268687422998847627),(60,1013423729169260689),(64,71937949244087060774666378),(65,113810192195719),(66,932347389192257671),(68,103366643605638),(71,8302034746649206841501),(74,8302034753797307441297),(75,864778000343892001),(77,534853270023877722919169892497),(79,1745049),(80,1008911880117420065),(82,5903674260600472608903),(83,7674696810111240904840),(85,986402128519151755),(86,16174940336),(87,64327068049459),(89,544757697290793403921059741836),(94,139104999399571),(95,626473225859673119137327317160),(96,8191340770307683500179),(97,465519862336850895076083253388),(98,5111711971772808855189187672096916),(99,188188648554790429151388180501),(100,131955220553809),(102,15570665640),(104,981886983952621703),(107,1080969473349263407),(108,309519165813032273038830600224),(111,138553095626845),(113,343044507239979073989135416893476788502544),(117,343044507118220237439298888728319677956126),(118,986376289995956359),(121,8892330559207405863110),(122,1008911880251736097),(123,16175087785),(124,1974453),(126,16175055067),(127,15570952327),(128,8043618172539943247899),(129,927828394320977935),(130,29319808829438023770046493),(131,1751932692720738310),(134,999886538987954321),(138,16040788135),(139,5071147160726345065525502102618246),(140,554663635604321152065554440225),(142,8191070527389254688902),(143,6899802946929194852494),(148,589326561757607511420547874955),(151,1135012671697158205),(152,86446239720617418101612558),(153,123709286916303),(155,8228085622624029556878),(156,10551803340134145040398),(158,7084261361771176263709),(159,7084261361771176476704),(160,16980361423),(162,56825306493165181198278796),(167,139102986338472),(172,16980345005),(173,708177872841491411418101317646),(174,122610244796569),(175,8080394567646136377478),(176,1008911880251703329),(182,864778000343957537),(183,1008893188419747873),(184,19647221500728248306376718),(185,3579078221848289452046),(188,1085487920612253835),(191,123158188507169),(193,12617998475),(198,1008911879848984609),(200,123154966519841),(202,999886538987937927),(203,8191286701821508427915),(206,8228090128972100378763),(207,10671505546),(209,1139548159443640477),(211,1013431972687749265),(213,9298140900131283918875),(215,8781582520427289559186),(216,130857051758761),(218,123708011577497),(219,16040714286),(221,279803768576604364068803043350),(222,10551974491763392094230),(225,64),(226,222104838832168),(235,1139513521337524363),(237,13892968583),(240,139104395919438),(241,932332544577454225),(243,31339504345106),(244,86446239720618525129564192),(245,472917547118133292),(246,1008920126186119201),(248,999887088878067850),(249,708167596529302768272017711126),(250,72842392754699580916326432),(253,15168299143),(255,75566645218365507275841675),(257,19647258394225192691089440),(260,990912328102273183),(261,8781487945385206186150),(263,16174940333),(264,14899863739),(265,932341340871843994),(266,1013430876665798801),(267,16175079597),(270,131957301805227),(273,1071953480082743435),(274,986391685037965471),(275,75566055066685181730726027),(276,8892402627797499715784),(277,8191286724913870004363),(279,34155991763778153507848224),(280,1950137255880548374),(283,12322933991431280402446),(284,1126024166287827122),(285,29319698112943135964528654),(287,8855274878243026100282),(295,76473450493247045351481520),(297,15168389307),(298,123323420671523352985853984),(299,68009715170147407174836257),(302,1013428676904345745),(304,132503232192687),(305,8781636581767242834059),(306,75566645367005737670795403),(307,16980386015),(309,999887088877969543),(310,13577312604387052888081),(312,103366643654790),(314,1080969475833340078),(315,16175079577),(316,1080969475564880016),(317,71939277607844043455340686),(320,16174678168),(321,1085491220019667089),(322,15235121319),(324,8080610766818475344011),(327,11745321099),(330,123708950945937),(331,123708950913169),(333,16174915760),(334,8302034753247350784207),(336,12987016787981637378080),(343,11141374099),(346,1368110),(347,123708011552925),(351,15571099801),(355,12550750362),(363,1080987066072694873),(364,11141374105),(365,626473226634530954622537433241),(366,106115422855328),(368,708148856186368488152645206033),(369,8227950487142316875806),(371,999886538987937931),(373,120409073868934),(375,1013423729169129617),(376,1441967),(378,1013431426086076573),(380,1013406134097330321),(381,1328611373198434314),(385,1135012671898730652),(386,16980394162),(387,103915392925862),(389,1957934),(390,11806208973589042167833),(396,19647258389713345988214801),(398,222656742391880),(409,9224358427989453955211),(410,12987016787981905428497),(412,14564294809),(413,11584825526706189361181),(415,1712329),(418,1013431976714248337),(420,3099404326940615180298),(423,71939831023677053624467598),(425,121510666289355),(426,981868287690530839),(432,16980345020),(435,9224385467178196115610),(437,9298244511517264969931),(442,9297870661063897899023),(443,7600896314764337471503),(449,71939314447281846440288422),(451,936862535504150670),(452,1288132299912896526),(467,123709622460623),(468,132505379938511),(470,4868367632043137990955483775762574),(477,123709286916241),(478,132505379938449),(479,138554640146640),(482,708163969013848120577982316576),(484,1080978823360118928),(503,999886538988011673),(504,8781650092566125043851),(518,2072745),(519,102262970523709),(521,5071152112789361013395944358772882),(528,1292583126337929242),(532,1843401),(533,138548934844507),(548,123709890977992),(549,5132043911370923738109804799180952),(551,139103053766856),(553,137454121345171),(554,1288116356994252822),(560,8855301932278463569979),(562,1927623107913670682),(563,16980517057),(580,134155519910049),(584,10551893430269708066841),(589,1013430327245922507),(600,1135039611477287116),(601,132505111232681),(604,2072817),(614,702645114417717281),(615,5756032712776511356943),(616,16175087782),(624,15680241426590918516753),(626,27808651527885493341773846),(628,8265145767050023076014),(632,105563586494497),(635,105563720744993),(636,83569393803297),(646,96718677764131256539545629),(650,16376537304),(656,105563317608481),(657,132505648070824),(662,97019654687312215718232095),(665,279807093454649707523289243680),(666,123709890953373),(669,9298086840441269624910),(675,123709890896029),(676,10671546506),(677,3416349),(678,224853617901608),(680,3514655),(681,3547451),(684,3481873),(685,1071950180943773742),(689,95662813470735),(690,8855419053355559501905),(691,3383583),(696,1228846),(697,8781487944833235501191),(698,123705796845721),(699,218258695880776),(700,102815008776326),(702,102266461077675),(704,3481903),(706,123158188458017),(711,3383611),(712,3416379),(714,9335052420824927125704),(715,3579064710499651502097),(720,3547457),(721,11585118278274758623261),(722,927825092632322126),(723,11806208973589243494429),(724,16175169744),(725,224306009833544),(726,10551893412126692392977),(728,3383631),(729,3481935),(731,3383639),(732,3449175),(734,3383643),(737,13288988841),(740,8006805749185482211462),(741,279807093454708262015361998880),(742,1532070),(745,15168037033),(746,11806997106822836772896),(749,1071960626908471438),(751,986376289995956366),(758,16779190494),(760,3416445),(761,71939277603338244805198022),(763,1071952929991352455),(782,792357796324581029851909455904),(784,66496823744058005491163275),(788,10588994084000791724064),(790,309512515282083774287235506190),(803,14832836817),(806,1080959577744744497),(822,1080977169931051089),(834,8781650092016033931406),(835,10588994084000791658528),(840,12986944725439260139551),(841,1441214007528095776),(842,15089729417609763717145),(843,8855148803293056737310),(844,116562259992721),(845,14496997542),(846,3547423),(847,123708883984553),(850,10551947470165694996494),(851,1008893187613794337),(854,139104999850162),(855,19647258394216945615552526),(856,86871620378763),(858,3514721),(860,309514329630138468605683433504),(861,132506252337325),(862,1292586425543950368),(863,72543814259587258091184289),(864,120407060603014),(865,100955857835763100998164494),(867,139103389302996),(868,87421711769734),(869,15101321294),(870,9298028310144358809756),(872,139103322218696),(873,19647258394225192422604814),(874,8302034753246746378393),(875,14228717645),(879,1004405533187612826),(881,213310893555784),(882,137454927224991),(883,8191196629828960985235),(884,2072792),(887,12550627466),(888,122609640906933),(889,413501292967003890497974697998),(890,75566055066686831400796298),(892,16779059407),(894,1032517557195336954366952701978),(895,127557174878374),(896,16980443352),(897,12617998490),(898,1482927),(900,8781663602815117344928),(901,12685058214),(902,11745443982),(903,999913480378507403),(905,122607224742041),(907,72543814246047864993816657),(908,12550611091),(910,3481969),(911,1135030266030686301),(912,1080987070167130256),(913,999913480378237063),(915,9224218816401005338781),(917,113810124955694),(918,23878683284360327426474001),(919,8781487944834846146698),(921,1080987069696835665),(922,1013431426757140633),(923,8855301946026721869968),(925,15101272268),(926,708177871660773688811612012558),(928,1013397337668722827),(929,119310837670022),(930,12987016787981636993041),(933,1288047087694594073),(937,130855911104678),(938,1292566082363932698),(941,1013431975908999325),(945,10551947470165694996502),(946,139103187910834),(950,29319698112917294823981070),(953,15973728443),(954,16980476124),(955,8781650092566124912779),(956,5866758253904959512718),(957,5866758253904959512715),(958,29319698112917294823981078),(966,8781650092566125297799),(967,119861331779735),(970,1728659),(971,1769641),(975,1711486614045950012),(976,16778936501),(978,1458311),(980,4503239689706928515274841466798220),(982,95669055742095),(986,1302675),(987,15638225074),(991,417815),(997,1085498367248285896),(1001,1384598),(1002,138554640040137),(1007,1071980969953902726),(1008,122056529404051),(1011,121510733349021),(1013,2072808),(1014,9335178535360469369037),(1018,1974488),(1020,11806479192865622130720),(1021,999920078253432979),(1022,11806479192865622065184),(1023,16980443317),(1027,139100905865373),(1028,309514329630174497402702397472),(1031,1769653),(1032,138554640113865),(1033,9224439512026951860429),(1034,75566055066686281376923802),(1037,999886538719502471),(1039,932325396946477190),(1049,1999017),(1056,16980312245),(1057,16443154598),(1059,626473226634530954622537433293),(1061,999887088878035086),(1062,8191286701821508370577),(1063,12765561280206010277917),(1065,103916399558813),(1066,123709890822301),(1067,16175055035),(1068,9224223320000834125978),(1071,119861331779730),(1073,9224371956933029609619),(1074,8302034753246746378385),(1079,85221950218374),(1082,113811198722191),(1083,1950141105245118478),(1084,75564800543955386132258950),(1085,8781487944834846253198),(1086,1433750),(1087,1135009371148263485),(1089,11806208973588706598929),(1090,67707557569739948162424879),(1091,75566645362495540570570894),(1093,16980492510),(1094,16175005865),(1096,95665095450673),(1100,8302034751047723122845),(1102,1008911880251637793),(1103,7600896314770914394139),(1105,12987070831177165439005),(1106,986391134678106271),(1107,97868280176775),(1109,8781699616766514282542),(1110,121510666330258),(1116,98967926169768),(1117,16980476092),(1118,999912930287337614),(1121,1013432525933666450),(1125,12987016787981905813536),(1128,1657443417712099376),(1133,16779034831),(1135,15033630809),(1140,16779034799),(1145,67707852726712808970059920),(1146,123159866613912),(1148,9298086833846011830353),(1149,7600761199081552486428),(1152,999887088878067859),(1153,7084252339176946802713),(1156,15973728475),(1157,15973703839),(1158,999887088878043289),(1164,1482918),(1167,842259452384067718),(1174,1532039),(1182,1458351),(1185,1288068528238485518),(1188,837756402310529047),(1191,11806425149670160719904),(1198,98967926202513),(1200,1253511),(1202,999913480378261639),(1204,8191142586633432547473),(1205,8302034751048058667153),(1206,1071980969953902735),(1207,71938724056882700748931207),(1210,1999089),(1211,16376406169),(1213,13577312602188029632529),(1215,1646745),(1217,86441553765684210439553055),(1220,1504251209178537998),(1227,1071953479478657070),(1230,1004388484850630684),(1235,1532054),(1237,138548934877277),(1239,134155452784792),(1242,11409670190),(1243,10551893420373096783894),(1244,10551893420373096783897),(1245,1071952929924194446),(1248,9335137999663073198253),(1257,2072665),(1259,3579082731497109848095),(1262,14967070750),(1263,14966972446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568819,get4 s2568819 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568819 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92e1b783690f19 0x146214fc4af01fd 0xd5c277832309d2 0x1c8c1c384710f4a) (w 0x12d4255822f0722 0x92419580ff03f6 0x76c32580030386 0xa7c33f41db88f2)) (q (w 0x135c2388908845f 0xaf63fe8680854b 0x17cc1e58073071d 0x258420c832306ae) (w 0x12d419584d70006 0x1ce14f82a501fe 0xc3c2cc856703d1 0x33c326814d0596))) (q (q (w 0x21f4155864b050e 0xa9449680d10386 0x6e40b5824b0816 0xa7c0cf801d0e12) (w 0x144c4bb80050006 0xe9c3c6836d12ca 0x77c039873b09ae 0x1c8c00b80ff0656)) (q (w 0x8ba039c073074e 0x25840f683ff03b6 0x67e039801908da 0x19ec44280d90cf9) (w 0xe1c1c8819f0caa 0x192c225832306ae 0x25bc00c81ed0832 0x135c039846d12c2)))) (q (q (q (w 0x24b407f84ab096a 0xc14f82a50386 0x1462039c32b03be 0x7ec0ef82a709de) (w 0xc042407380e6 0x19140d5874a810b 0x1d1433240d98c46 0x8e207fc6610c06)) (q (w 0xa5c04b419f8516 0x3d600e816d01ea 0x1cda0edc07b0c95 0x81442c41ed8392) (w 0x7320fdc87903fe 0x6844b441ff9066 0x8e0118060840b 0x21f2030c46b0029))) (q (q (w 0xa1c130422f81c2 0x24f211cc93d05e2 0x48c0fd424b84fe 0x9861b783c883f7) (w 0x1faa14bc5b506fd 0x222a14fc305092e 0x83c29142a584ce 0x199c09e862a8583)) (q (w 0x246445c42c38cde 0x1a7c0ee870d047a 0x150c02f806b0c96 0x4f434042c588da) (w 0x9dc14042cd84ce 0xc3c34982410cfe 0xe24098427785be 0xb1413b85990ace))))) (q (q (q (q (w 0xb0c33182cd0cee 0x13dc236846b04ce 0x1612098c6410c62 0x9de23c8015003a) (w 0x2272161c01d0a41 0xbc4117828712ba 0x9dc23c801d127a 0x141c4bb42778586)) (q (w 0xb3627787b68587 0xb3427f82a30951 0xcb401680dd1186 0x11b42a1854112c2) (w 0xb0c1a0848b090e 0xeea016c2bf12ee 0xaa2016c02d0586 0xb406780b1016a))) (q (q (w 0x121c28c85070a12 0x198c01a8640805b 0xeec01c82cb0c16 0x31432580fb08a6) (w 0xadc166819f0036 0x1214237826708da 0x150423581cd0916 0x141c28e84b70a12)) (q (w 0xb601684870a32 0xb409882dd0d99 0x99c2378509039a 0x147425b85190916) (w 0x87c059402d890e 0x5dc2fc40358442 0x5ec30940b18bfa 0xaea058c0b10316)))) (q (q (q (w 0xd12059c10b05a6 0x118432c4095812a 0xce1d08032816b 0x37619283730f51) (w 0x136412f80750479 0x87c180417b83aa 0xa8e20a880e8443 0xd9a047c46f011d)) (q (w 0xade0cc81130a4a 0x93a15fc2cb061d 0x132c0ac88bb043e 0x93e23a884c843f) (w 0x1982027c18f009d 0x13e30f804f1206 0x183c47c818708fd 0x41431941878cfa))) (q (q (w 0x1d43bc41058cb2 0xffc3fa8716831f 0x9a613482808587 0x2272166c4331195) (w 0x1a641c342dd903e 0x42c21042e580de 0x1cc00442e98ec6 0x113436a42ed8176)) (q (w 0x14fc40a42f388e2 0x22741c783870762 0x3d408d82f305ba 0xc00e847106a2) (w 0x11c45e42f382d6 0xb7444e8051028e 0x7427b816b0006 0xf4023814685ef)))))) (q (q (q (q (q (w 0x5ac24782f6808f 0x88c04d81cc85ef 0x14401c81470bb6 0x227408c89bb070e) (w 0x150c236801505ba 0xf9427b804705ee 0xbcc42f88ad07aa 0xe6001801d02d6)) (q (w 0xf541f1885f0a31 0x22f204dc0bb008f 0x3c3044119807e 0xe44099805f08fe) (w 0x35c26b8129071e 0x3e079822b0c96 0x135c2e78231071d 0x4642168433001e))) (q (q (w 0x3e1a882e508e2 0x1494007897f044d 0xe400e80d307a2 0x2ec10886410d62) (w 0x3e176809b08e2 0x1434301800b0c9d 0x1f9c31886810c3a 0xefc19480d70892)) (q (w 0x16641fe83ff0dd2 0x192c2b585670b72 0x1bc1c0807f02ae 0xc9c00e83cd00be) (w 0xe626b88868017 0x109c29283510016 0xcf4014889c8017 0x3d4113844d066e)))) (q (q (q (w 0x11c400e800b02d6 0x1434331400b8a4a 0x35c30e86310d02 0x9941a783a90eea) (w 0x159c2cc84d704f6 0x46c32584f702a6 0x10b407d828f007e 0x741e885250016)) (q (w 0x11c4108835108e2 0x2e007864101a6 0x1462014c1a50c41 0x2c023409b87c6) (w 0x3c00f80090176 0x109437c400b8176 0x11d405d848d115a 0x149437c400f8016))) (q (q (w 0x3e05d800f10be 0x11e09983df0135 0x3a04dc1dd0479 0x136c04d400f808e) (w 0x14944434047810e 0x1c3a04dc3d506a2 0x26c19083230d7e 0x241478165008e)) (q (w 0x11d405d84db010e 0x11e00580e7001e 0x1ad4043c0590cf1 0x41433a41198b3e) (w 0xc3c4a7888505ae 0xe4408c8663020b 0x86c29e812f009e 0xf340258207043a))))) (q (q (q (q (w 0xf8c1d582110c96 0x38400e800f07c2 0xf4402381650132 0x2c23a82e70d32) (w 0x107402c86708133 0x16642cf85bd0d6a 0x4bc38f8663020a 0xd1c374804f0722)) (q (w 0x84432583cd0132 0x3c23a82e707be 0x11c00580e1003a 0x197a04cc69907a2) (w 0x16842de8105083e 0x21c02785cf0b8a 0x494374812f0e3e 0xf7c027809901f6))) (q (q (w 0x3c1e6869905ce 0x11c32580e1003a 0x2c23a82110722 0xf54092809a810f) (w 0x3c05d80870e42 0xbb403e84d70016 0xafc07f40878016 0x1c7c0f1814d01ae)) (q (w 0x16dc2d085c508fa 0x222c46f83fd0b76 0x59401e83e502d6 0xe2c19383d5115a) (w 0x135c1c682630eee 0x7400783cd01a6 0x11d403e864b01c2 0x11c00580870176)))) (q (q (q (w 0x2c2a4800f0cf2 0xf61f18514801f 0xf52023c3a907be 0x11c131878f007a) (w 0xbb400784d50176 0x10cc0a7400b8016 0x173c03181c2801f 0x14942168433066a)) (q (w 0x99c474403d82fa 0x11d40cb40478a3e 0x21e168833a80c7 0x26608681950239) (w 0x26e21688630259 0x215205dc75502a5 0x105428e8495097a 0x18e207fc46f0262))) (q (q (w 0x2c430b860302ea 0x540e982d88163 0x174c277893c820b 0x170a086c1f70a2e) (w 0x11dc2a181d50706 0x4160828015021a 0x3fa075c69701d5 0x7dc0da81310352)) (q (w 0x11bc01684150a3a 0x1bfc25340ff820a 0x41625b854303b2 0x2e42e4410d88da) (w 0x1f4c23a8073054e 0x3fc47a810503b2 0x169a07fc797021a 0x24f432541198302))))))) (q (q (q (q (q (q (w 0x12c1a9814a823b 0x1ec0c9810f0bb6 0x804029854308ee 0x214c1384053802a) (w 0xbc42ea864a80f7 0x4b616987fd0482 0x16432084750585 0x4b42cf86b508fa)) (q (w 0x10dc20d89d703ea 0x14ac23c81c304ee 0x1644ba865880b3 0x10dc29785010d26) (w 0x173c2d081c309f2 0x70c20785c70be2 0x60c377870280b3 0x1b7c142412d8596))) (q (q (w 0x4b437e80fb0b9a 0x171c02c828b033e 0x16621b841b0a82 0x13e402c88df08f9) (w 0x16621b84790386 0x1972096c46b0cf1 0xaa400e827f010e 0x1a742a981bd01a6)) (q (w 0xffc0f0853a828f 0x1e7a0a5c48108fe 0x11ec0f0818705aa 0xb6c0f0414f87fe) (w 0x228c23e866f0866 0x15040a58391029e 0x14ea0a5c62b0a86 0x120423f83ff0dd2)))) (q (q (q (w 0x173c2fa814b0e66 0x16c328862b028e 0x11cc0b784710836 0xb8a0a3c12d08d6) (w 0x52e1ba8445099e 0xffc37483f506fe 0x11c4399848108fe 0x16d4235847302de)) (q (w 0x16d44c48480829f 0x1ba43f6833882eb 0x150421989ab0a0a 0x5f60968147029e) (w 0x21040e6825b1381 0x140a0c0c88d0a86 0xb54006852f0522 0xc742f18181030e))) (q (q (w 0xe641c986010bfa 0x1014200839111f6 0x5f423e847f07fe 0x5bc23885f5029e) (w 0x4b4235801508e6 0x1efc0de414f828e 0x23e430085fd001a 0x1202006c8fb0732)) (q (w 0x189c0aa81090002 0x1cf422282e30882 0x11c4006847f0296 0x4b4235847302de) (w 0x60a7869d028e 0x11cc0b789d30901 0x36000812d08d6 0x105c19c844f108d))))) (q (q (q (q (w 0x341c8866d0302 0x11c42a185410002 0x6096846b002a 0xaa4301827f010d) (w 0x17ec0de80d3003a 0x21f2006c6010bfa 0x27742d6808781a6 0x154c0068147002a)) (q (w 0x4b400085cf0d3a 0x6239846b02de 0x2522006c2e11339 0x190403285ad0272) (w 0x11c420d83c5001a 0x11cc235800102de 0x1962038480801b 0x31c09d41098cf2))) (q (q (w 0xc34048824d04a2 0x15a42a582d11106 0x19e2048c5670b32 0x159c2e281090732) (w 0x5bc000800d0c3e 0x1972063c47308d6 0xe8c337809108ce 0x19433688a3073e)) (q (w 0x169430c8651113e 0x5bc23880c70cd2 0x1714000846b08e6 0x1842048c00d0ace) (w 0x24431788fb00ca 0x11c400685670b8a 0x4235847302de 0x11ac04a400d8c16)))) (q (q (q (w 0x24628f80bc80cb 0x1b5204ac1dd055d 0x2f60d488990e6a 0x1faa063c46d10c9) (w 0x1ab2084c3050932 0x424155412d8a3e 0x4060a881008213 0x4c209dc46f0409)) (q (w 0x147c0d1413188de 0x3d60a880f4828f 0xa720a5c4d30f95 0x72c01a414f88da) (w 0x55626d81ae806b 0x2fa0b7c00303f5 0x2c21840bf8a3e 0xd4423881250156))) (q (q (w 0x1a6426b87768157 0x190c05a83190c1a 0x192c07d801d0cca 0xfdc22a40b5851e) (w 0x159c35a86790902 0x192c4a785990b3e 0xb2c45d887e82fb 0xe44099866302fa)) (q (w 0xd4426b838b069e 0x13dc05a803f01f6 0x2ac1e8811b003a 0xa3c1bd80550a4a) (w 0xea41c540b588e2 0x11c401f80b509aa 0x5c205ac3d106a2 0x195c318860b048e)))))) (q (q (q (q (q (w 0x89c331864b0c82 0xdec02a801d0652 0xf4407981790156 0x1fc02f84710862) (w 0x14941a884d5110e 0xb7434c802a81e7 0x89c22686a702c2 0xc238816b09ee)) (q (w 0x28a015c525000e 0xcf402582890afa 0x1bc34c82e500a2 0xd4401c404b86a2) (w 0x1bcc3a941718a4a 0x135c19483850722 0x1fc326864b0cf2 0x154025817100be))) (q (q (w 0xac079843306f6 0x10b421883d10386 0x1494055847106a2 0xd04380402b803a) (w 0x135c19483850c8e 0xf4418f802b08d2 0x11c41a8842d0862 0xf433c402b8a4a)) (q (w 0x1bc33f86410c16 0xe4325847106a2 0x3cc01588150e1e 0x1494055847106a2) (w 0x135c19481288057 0x4cc224817100fe 0x10c421683d10056 0x1494055847106a2)))) (q (q (q (w 0xd4426b86848057 0xe6238802b007e 0x166423f86930cc1 0xaec2c9858f0d6a) (w 0x13dc07d867f0cae 0x165409784490866 0x13ec13f8391003a 0xe2c1b7832507da)) (q (w 0xe41a8803f09ae 0x154003811b0826 0x2d423880ab06f6 0x198a003c5250056) (w 0xf6320860b0632 0x1c34325800702f2 0x13dc01c8595025e 0x11408d803f016a))) (q (q (w 0x154055802b01f6 0xd44238837b0a4a 0xa1c45c4007803a 0x1c3408282f102ba) (w 0x1e5442f402b80c2 0x30a01cc80f0f42 0xfe02b81ad014e 0x1852025c72f0c95)) (q (w 0x18632886370922 0x1be2a180030ae5 0x1e9424182990291 0x1c2c421869b0912) (w 0x29e237846b01a2 0x15b430584e10cfd 0x12ac365864103e6 0xfc05884a7042e))))) (q (q (q (q (w 0x140698013003e 0x11ac068846d005a 0x74098896108de 0xc397864b0396) (w 0x1615685430032 0x77c00280a70399 0x11ac00e813101fe 0x1a92002c92d0386)) (q (w 0x7aa009c4370d7a 0xc4415082930662 0x662cc85c5061e 0x182a00fc26f0965) (w 0x2574325403f846e 0x2ae076815e814f 0x15042a1816f0e25 0x2d608882e70ef6))) (q (q (w 0x47c37380750e25 0x44405280b50012 0x58c0c78712814b 0x51445686f0816b) (w 0x14c0e680cb0052 0xb9c028871302f6 0x2d406d80ab0012 0x1c4a014c6c903c6)) (q (w 0xa440d807100de 0x6440c48631014a 0x11e4331817f0b0a 0x23a2014c01d02d6) (w 0x247c36f40518a4a 0x1b7a029c1cd033a 0xc72037c28b05d6 0x71425a85070dae)))) (q (q (q (w 0xacc158851d0a32 0x192c0ee813680e3 0x159c0ab89b900be 0x24b403740a58b32) (w 0x1fe408c844680df 0xc342a685c10566 0xd6c2cc85ab0aee 0xba43b184e50ace)) (q (w 0x170c32540ab81aa 0x1403d8130816b 0x1a04272813e8187 0x74237826707e6) (w 0x19fa065c8df0866 0xfd42b685b3007e 0xffc16282c102ae 0x12540d6810d005a))) (q (q (w 0x4c401683ff0196 0x2aa01fc8df003a 0xfc328865d07e6 0x100c204846d08f2) (w 0x734106801d01aa 0x237c08683ff101e 0x1c431481568157 0x199c329865f058a)) (q (w 0x73410680ab0cee 0x99c1ff801d101e 0x354201840908da 0x190446f846b021a) (w 0x4c2038c8df08de 0x14407828b00a6 0xffc038810d003a 0xfdc01f405391be)))))))) (q (q (q (q (q (q (q (w 0x11bc309846b0c36 0x237c23680530c32 0xfc0bb81c2807f 0x187c46f846f0c82) (w 0x14e167830e807f 0x1a02038c1470399 0x153412a40ab80b2 0x9142cc85c5061a)) (q (w 0x26e435785670486 0x32e16980d500d6 0x562068c5410071 0x3ce28280db935e) (w 0xe8418886950b55 0xc3410786830066 0x16641c8835d086a 0x196c2b3877d13ae))) (q (q (w 0xfc02c80d90356 0xce10680d502a2 0x1664ba85070751 0xcc33940d9841e) (w 0x364349867a8067 0x1d8c16985670b32 0xcc33886550cfa 0x11dc06881cd01e6)) (q (w 0x3fc06a81510386 0x150401c81cc8067 0x2a4074403981fe 0x1ff416981e708ca) (w 0x4fc316810b0166 0x15a42c8855102a2 0x3540ab85670b32 0x19d416986928153)))) (q (q (q (w 0x159c2cc80a90ca6 0x1a0433180d502ae 0xe410b86cb058a 0x160198267000a) (w 0x1ba43b2809110bd 0x4fc23e86708067 0x171401986810e3e 0x1b7c07d874b0ace)) (q (w 0x34403981cd00f6 0x3fc0a8803f08ee 0x30c002828b0572 0x2fa002c0ff000a) (w 0x1ffc47a84230686 0x15040e6880f0f42 0x141420680db08d6 0xd0c192403388d6))) (q (q (w 0x1e8447a851707a2 0x15040e6880f0a12 0x191c01a407b88d6 0x1fd400681bf004a) (w 0x11c4134820f0502 0x32c32c400d88d6 0x17da048c0d50376 0x24f405c80e90432)) (q (w 0x2a62a1887d05e2 0x2a432580910cd5 0x11c40a8803f001a 0x54400640918d02) (w 0x19ec0528692801b 0x19a432a82d3001a 0x11ac23880d50122 0x11c4082807b0d02))))) (q (q (q (q (w 0x3600280330386 0x1bc238810500f5 0x23ca002c005001a 0x83c13487f5067e) (w 0xce0028640801b 0x3440e680f30155 0x19e4019846f01fe 0x1c9a037c03308de)) (q (w 0xb4c4ce86530516 0x168434982cb05be 0x3433a82a10b9e 0xfc2a080f30cee) (w 0x197c237867100b6 0xcc06881cd00de 0x144ee800501fe 0x42002c00513be))) (q (q (w 0x1254208840b006a 0x120c29a400d80ae 0x2c40168039001a 0x140b5816102da) (w 0x11bc2c2400d81fe 0x582006c005001a 0x14006846b08e6 0x275a002c61f003a)) (q (w 0x552006c67301be 0xbc40e6828d0432 0x77438280ff127a 0x4623b8005002a) (w 0x44002822f0029 0x1438280148023 0x73412c82f08067 0x1400080150066)))) (q (q (q (w 0x97c10540338022 0x542a181c703aa 0x140008033000a 0x10c21740018022) (w 0xa3400484f50d82 0x6c015815d0fce 0x542a0896112fe 0x40088471000a)) (q (w 0x229c38c80088003 0x542a0828b0666 0x60008011000a 0x461fb83fb0475) (w 0x116c22f897f0649 0x6a40168415092a 0x7400080050262 0x164412580b28003))) (q (q (w 0x1604387630ad2 0x561cb801909bd 0x661c9844108fd 0x166402985d90029) (w 0x1c34024872e802b 0xae00080508037 0x2c2016c00101f9 0x40b580bd018e)) (q (w 0xd6042864a8067 0x19bc30781ab0b2d 0x843fa40398cfa 0xfe44682c08043) (w 0x14600084eb0a89 0x134c3ea89750296 0x1ff432b40538972 0x173c14d85a10482)))))) (q (q (q (q (q (w 0x204401c8691064a 0x9433c87f507fe 0x9625c80530722 0x12bc107801f0199) (w 0x141c28b401f804a 0x12bc012801f077a 0x1a4c296864a803f 0x19f433d82d3000a)) (q (w 0x9632a86690ce2 0x4e00980050ac5 0x18aa01cc23f0ca1 0x10cc21c815900e2) (w 0x19fc1cb805393ae 0x141441985650072 0x15e00088e88073 0x201c23f843306c1))) (q (q (w 0x5cc01b86270b9e 0x194c32c83770492 0x16cc4c4405b82a2 0x260c035856d0eda) (w 0x42c28f80570c96 0x14e282883300a6 0x1ac2b38011136d 0x9240298667002a)) (q (w 0x19e401c805b0cfe 0x141441980570c96 0x4c34040118a3e 0x1444886b88027) (w 0x14009866e800b 0x54a002c6570cfe 0xfdc03486e3020e 0x6421e8175080a)))) (q (q (q (w 0x159c35a869108fe 0x1a4c2cc859f0b42 0x199c33b867505a6 0x9406480050ca6) (w 0x402002c01f0022 0x7fa008c0fb018a 0x3e42698505043e 0x5600085448027)) (q (w 0x92401b85cf02e9 0x192c035867f072e 0x19ac002802d0056 0xa433c40058cf2) (w 0x7e00081408033 0x1232012c0010925 0x424740298002 0xe60008430805b))) (q (q (w 0x59a029c0010715 0x40b4405b8002 0x1be000816280d3 0x1dca038c00102c9) (w 0x42f6407b8002 0x21e0008812810b 0x1fea048c00110ad 0x437a40a58002)) (q (w 0x2ae00087e08153 0x222a059c0011201 0x41d640b98002 0x2fe000875a817b) (w 0x7c2061c00111b5 0x403640c58002 0x31e000826a80db 0xfc2064c0011219))))) (q (q (q (q (w 0x41f740cb8002 0x30600080c0819b 0x25aa02ac00100a9 0x40d340d18002) (w 0x366000884a81ab 0x26206dc00101b9 0x404d40998002 0x600088988137)) (q (w 0x26e003849b0135 0x1a0431885a30ce5 0x236116808c81bb 0x192a074c22d04e5) (w 0x1fc325407580ea 0x3ce116827880ff 0x192a07dc2010c95 0x104325407980f2))) (q (q (w 0x3f643a864a8083 0x192a02bc0570c95 0x8b43d640ff85f2 0x41e2e9864a820b) (w 0x302085c2130c95 0x8b413a40c1845a 0x466147864a821b 0x192a08bc22d022d)) (q (w 0x4ec32540818102 0x47e11c864a8237 0x192a094c87b0c95 0x2543254047808e) (w 0xae015864a812b 0x192a098c22f0c95 0x6b406a401b8036 0x5ac17a80328267)))) (q (q (q (w 0x41d380be8067 0x3ac31f40018332 0xb343ba40eb803a 0x14cc2cf84bf0d6a) (w 0x12fc2e54137929e 0xb2c1b088bb0866 0x27c0684137826e 0x182c0c28630813f)) (q (w 0x27e20a809e8277 0x506305818b0c3d 0x440a6812f0175 0x13bc28d80ef01e2) (w 0x22ac08380eb017a 0xa1c0e680a70442 0x46401d86b1023a 0x6c06981f901f6))) (q (q (w 0x15c44da89970096 0xad40158657003a 0x472008c1b70172 0x4407e80a7851a) (w 0x33c110814c8023 0x1c840f680bd0382 0x42c065803b013a 0x156c4cb804b0036)) (q (w 0x1cac09880950252 0x7415a80b90022 0xd52008c019036e 0x9a00cc1570d4a) (w 0x1ac407d82a3082a 0xad42b889b50096 0x1fc0538008804f 0xd40db8011004e))))))) (q (q (q (q (q (q (w 0x6c4279811c806b 0x3ec03c827d0186 0x156c02589970036 0x7415a80350e56) (w 0x1842008c011036e 0x47c008401b8272 0x2403682ee8023 0x16c06c80e50282)) (q (w 0x2cc004403582d6 0xd403b807d0276 0x2201ac16b0cf2 0x93a025c0b300c6) (w 0x5ac050804f01c2 0x12e0b580830096 0xd604180350385 0x1ba2007c7a1001d))) (q (q (w 0xf4c096406390be 0x1cc0038009051a 0x18c00789d680db 0x20cc28f86790ce6) (w 0x3e32b806d0a0a 0xa34096800b0211 0x294318400b801e 0x17c42978433088a)) (q (w 0x1a0416987fd0b36 0xf4c27d85010cf2 0x1c2928009051a 0x3e008824900e6) (w 0x3c006c00d0cf1 0x19fc0e186570016 0xa54318400b8c82 0x3e005801103d2)))) (q (q (q (w 0x13ec04d8507029d 0x149414683d3014a 0x1cc00384490012 0x4f400740638852) (w 0x2c031801d0ce6 0x1a043fe85990ace 0x70c1248657003e 0x5fa005c67f0022)) (q (w 0xcc005800f803a 0x1904005801d01ea 0xce01982568017 0x12c41d480870b51) (w 0xa341e984fb0a0e 0x1c00485250026 0xdac029401380e6 0x7c006865680a7))) (q (q (w 0x36320800b0026 0x73407b80511065 0x3426a86bb01f2 0x36007800b8016) (w 0x2c00680330385 0xd2420e400b803a 0xe841ce83f30802 0x19cc06f86b91012)) (q (w 0x1a043fe85990b7a 0x441bd82490cae 0x19e433f80070062 0x1cc00f80090386) (w 0x2e2003c00b0f6a 0x14a006c00709aa 0x2403e805909aa 0x12bc005800d00e6))))) (q (q (q (q (w 0x1e00587b5000e 0x1c26b82a50d01 0x14bc1e780ae801b 0x19cc06e842b109e) (w 0x17c4318800d001f 0x16642cd858f0b7a 0x195c48581c30d26 0x2c1528001025e)) (q (w 0x19fc00e800709ae 0x21427584d08003 0xa0c074897503de 0x1aec056803f0452) (w 0x10a400083b3095e 0x4400e800709ae 0x5ac01a40018016 0x2c000804b08f2))) (q (q (w 0x143314001803a 0x163208001003a 0xa5a003c0010cd5 0x1d0c05a400b90ee) (w 0x13bc45c88ab0a36 0x26d407d811d050e 0x1f7c04081db0082 0xad404a857101ce)) (q (w 0x14006c0010616 0x244b0861e8023 0x17c0348121024a 0x92420383f50016) (w 0x70c0038005072e 0x168415e40138022 0x4c00fc2a10b9e 0x1c32b81370492)))) (q (q (q (w 0x7a009c0110386 0x4dc12480e111be 0x70c00380050cae 0x66c07140318022) (w 0x2c02f806700b6 0x92400e83f511be 0x1c0028137072e 0x4c00880010386)) (q (w 0x4dc32b801f0062 0x440e18249000e 0x232002c6790cfe 0x3b403781170086) (w 0x66422681130bbe 0x4cc05c812e8017 0x46002830b003a 0x56c31e813d0c49))) (q (q (w 0x9c069805f02ae 0x1a4c2cc85670ae2 0xc2c00e81330022 0x14023802b0386) (w 0x13ac4bb86b08023 0x9c00b896d0116 0xad402b80110ae2 0x4600280010616)) (q (w 0x159c32089830ce5 0xb2009c94f0b32 0x1764468401784c2 0x26e4035801a803f) (w 0x159c1e280610c82 0x6e0e1894f0b32 0x400e86e9025e 0xd8409740278022)))))) (q (q (q (q (q (w 0x6c015c01d0596 0x19401384110892 0x1400880010266 0x1904361866a8037) (w 0x35c00f85670b62 0x6c0008103003a 0x25fc0dc401f8022 0x94014844d0892)) (q (w 0x1400e801f0722 0x16d411b401f8036 0x250c4dc85f9006e 0xb2c1b08680804b) (w 0x159c2cc86930ffa 0x40c0038657004a 0x112432080258002 0x70c00f8411082a))) (q (q (w 0x4400e801b01ae 0x6cc04f401b800a 0x4bc368802a803f 0x4c0304029803a) (w 0xa44a785990ace 0x7c0138411000e 0x6c0e180010266 0xf2003c011000a)) (q (w 0x74320812f0202 0x6c00886e9000e 0x6a442a802c8027 0x1a1c00c401f92fe) (w 0x408182490cae 0x4c00f86410033 0x6c0e186e90d02 0x4e0088007000a)))) (q (q (q (w 0x9400c86d10d01 0x4c20884150c82 0x6c0e18249000e 0x1e33f80050022) (w 0x68412e84490059 0x4d402289b48023 0x46c03a8525016e 0x852009c05701fe)) (q (w 0x4420584110892 0x68402e80d08023 0x1a0200cc005000e 0x17c4007c631001e) (w 0x16642cd858f0b7a 0x1b4432b8663129e 0x102c20882150052 0x4cc00980110032))) (q (q (w 0x460038005003a 0x9b404981f90099 0x7341cd80670e5a 0x1c742ac860b0cd6) (w 0x203c0e1894f0b3a 0x1ba409783030f2e 0x3cc06b82b70002 0x1c002852500ae)) (q (w 0x742009c011003a 0xdf40fe81e505f6 0x1cb44bd80230da6 0x19ac30f839b00ce) (w 0x1c742ac86570c16 0x253c2cc859d0b62 0x1cec01483590386 0x35c0098411082a))))) (q (q (q (q (w 0x106c15b852500ae 0x1c0028001003a 0x151c01640118022 0x140038199017e) (w 0x17c400786568027 0x16642cd858f0b7a 0x4c007c12f129e 0x3400e86e90386)) (q (w 0xc1a009c0070022 0x5641b0849f1066 0x1b1c28280b90da2 0x6e08780c48033) (w 0x66442a808f01b6 0x10540e18019001e 0x34009840b0822 0x1c002801d0022))) (q (q (w 0x740bf80058cfe 0x35404f816c800f 0x140b5801d000e 0x2fc20a8016800f) (w 0x7444e80970162 0x1c002816b0002 0x364055886e800f 0x264027400d8192)) (q (w 0x3e0b580c7001a 0x2840c6801b0199 0x3e0b5801d001e 0x31c06a800d09e1) (w 0x1c007816b003a 0x5040e1400d800a 0x1c007816b0aea 0x25d2002c00d000a)))) (q (q (q (w 0x4042802109d6 0x1615c8001800a 0x2003c12b0001 0x48c000400d824e) (w 0x460888000801f 0x2009c2c90001 0x149c00040178a52 0x6e14580008033)) (q (w 0x200fc5790001 0x244000402180f6 0x962e680008047 0x2013c9a70001) (w 0xb1c0004029925a 0xb610480008057 0x2018c1d70001 0x30400040338e06))) (q (q (w 0x16002813e806b 0x201bc0550001 0x894000403d8112 0x1061298000807f) (w 0x2c2000c8a50001 0x92021c16d0266 0x7640124045856a 0xe40248012808f)) (q (w 0x9a009c0170152 0xdc02289b701a6 0x8cc0e78024802f 0x2e201cc0450492) (w 0x19fa025c01b053e 0x15b42c080390046 0xdc022806b002e 0x136320866302c2))))))))) (q (q (q (q (w 0x1ac2b685810071 0xe601b8045002e 0x10c01c80850cfd 0x1904331804d0032) (w 0x10e2a480268073 0x28a018c0470061 0xdbc0e4810d005e 0xc42348309063e)) (q (w 0x1c41e881430382 0x41401d8013005a 0xfc001821b0092 0x11400680430002) (w 0x146a001c01b0072 0x126428487a110be 0x640238025039a 0x3c015821b0082))) (q (q (w 0x39c072803d0a92 0x8c0018039004e 0x80c0e7870a8007 0xb2c00580d70612) (w 0xd43a081f90436 0x340218001007e 0x6022801b0032 0x64372849f0049)) (q (w 0xe402580010082 0x412000c0030cc6 0xac01980710436 0x31c2664003808a) (w 0x5ac0018011003e 0xe433180230002 0x426b80208003 0x1c0154001803a)))) (q (q (w 0x73c004823503f2 0xdec01a80250052 0x1ac00b856d0b02 0x19ca001c045006e) (w 0x12c3408003000a 0x52001c17f0c82 0x6420a8025022a 0x9a001c0030002)) (q (w 0x74000800301c2 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h53 h59 h92 h95 h107 h117 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u43 := (R (R (R Z4119 u53 53) u107 107) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u60 := (R u63 (R u59 (R u43 Z3024 43) 59) 63)
  have u57 := (R u63 (R u59 (R u43 Z3030 43) 59) 63)
  have u51 := (R u63 (R u59 (R u43 Z3035 43) 59) 63)
  have u27 := (R u63 (R u59 (R u43 Z3037 43) 59) 63)
  have u91 := (R (R (R Z4045 u27 27) u53 53) u117 117)
  have u115 := (R (R (R Z4153 u51 51) u53 53) u117 117)
  have u121 := (R (R (R Z4159 u53 53) u57 57) u117 117)
  have u124 := (R (R (R Z4160 u53 53) u60 60) u117 117)
  have good : Claims4 f s2568819 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1052,(R u43 Z2224 43),Z3902⟩,⟨Z343,(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R Z2460 u47 47) u64 64),(R (R Z4161 u53 53) u117 117)⟩,⟨Z622,Z1548,Z2965,Z622⟩,⟨Z789,Z1991,Z3540,Z789⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1114 82),(R (R Z2302 u47 47) u61 61),Z3936⟩,⟨Z401,(R Z1337 u92 92),(R (R u115 Z2641 115) u123 123),Z401⟩,⟨Z657,(R u98 Z1736 98),(R u127 Z3153 127),Z657⟩,⟨Z812,Z2028,Z3619,Z812⟩⟩,⟨⟨(R u65 Z232 65),Z1182,Z2343,(R (R Z3976 u53 53) u117 117)⟩,⟨(R u65 Z452 65),(R Z1494 u95 95),Z2767,(R u65 Z452 65)⟩,⟨Z700,(R u98 Z1837 98),(R u127 Z3255 127),Z700⟩,⟨Z829,Z2055,Z3745,Z829⟩⟩,⟨⟨Z307,Z1215,Z2374,Z4070⟩,⟨(R u91 Z544 91),Z1527,Z2898,(R u91 Z544 91)⟩,⟨(R Z771 u95 95),(R u34 Z1918 34),Z3452,(R Z771 u95 95)⟩,⟨(R u18 Z972 18),(R u98 Z2148 98),Z3832,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1072 u81 81) u117 117),(R u43 Z2232 43),Z3909⟩,⟨Z347,(R u91 Z1273 91),Z2468,Z347⟩,⟨Z632,Z1552,(R u124 (R u121 Z2995 121) 124),Z632⟩,⟨Z793,Z2007,Z3561,Z793⟩⟩,⟨⟨Z184,(R u82 Z1121 82),Z2323,Z3946⟩,⟨Z406,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R u115 Z2646 115) u123 123),Z406⟩,⟨Z663,(R u115 Z1778 115),(R u127 Z3166 127),Z663⟩,⟨Z816,Z2040,Z3639,Z816⟩⟩,⟨⟨(R u65 Z239 65),Z1191,Z2356,Z4025⟩,⟨Z486,(R Z1499 u95 95),Z2793,Z486⟩,⟨Z720,(R (R Z1875 u33 33) u53 53),Z3318,Z720⟩,⟨(R u82 Z907 82),Z2060,Z3761,(R u82 Z907 82)⟩⟩,⟨⟨Z318,Z1224,Z2381,Z4105⟩,⟨(R Z560 u107 107),Z1532,(R Z2910 u128 128),(R Z560 u107 107)⟩,⟨(R Z776 u95 95),(R u98 Z1936 98),Z3462,(R Z776 u95 95)⟩,⟨(R u18 Z984 18),(R u98 Z2157 98),Z3861,(R u18 Z984 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1083 18),(R u124 Z2266 124),Z3918⟩,⟨Z369,(R u18 Z1297 18),(R Z2485 u128 128),Z369⟩,⟨Z647,(R (R Z1631 u31 31) u64 64),(R u124 Z3007 124),Z647⟩,⟨Z797,Z2011,Z3591,Z797⟩⟩,⟨⟨Z194,(R (R Z1153 u31 31) u55 55),Z2328,(R (R Z3956 u53 53) u117 117)⟩,⟨(R u65 Z434 65),Z1406,(R u115 Z2679 115),(R u65 Z434 65)⟩,⟨Z667,(R u34 Z1813 34),(R (R Z3201 u61 61) u64 64),Z667⟩,⟨Z820,Z2044,Z3680,Z820⟩⟩,⟨⟨Z275,Z1199,Z2362,Z4053⟩,⟨(R Z510 u66 66),Z1503,(R (R Z2804 u114 114) u117 117),(R Z510 u66 66)⟩,⟨Z724,Z1893,Z3337,Z724⟩,⟨(R (R (R Z941 u17 17) u27 27) u51 51),(R u121 Z2096 121),Z3799,(R (R (R Z941 u17 17) u27 27) u51 51)⟩⟩,⟨⟨Z331,Z1228,(R u127 Z2422 127),Z4124⟩,⟨Z598,Z1538,(R u121 Z2948 121),Z598⟩,⟨Z780,(R u98 Z1943 98),Z3467,Z780⟩,⟨(R u82 Z999 82),(R u98 Z2163 98),Z3874,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R Z2271 u107 107),Z3928⟩,⟨Z394,(R u82 Z1322 82),(R u115 Z2624 115),Z394⟩,⟨Z652,(R (R Z1656 u95 95) u128 128),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z652⟩,⟨Z807,Z2020,Z3614,Z807⟩⟩,⟨⟨(R u65 Z225 65),(R Z1177 u95 95),Z2333,Z3966⟩,⟨(R u65 Z446 65),Z1447,(R u124 Z2690 124),(R u65 Z446 65)⟩,⟨Z681,(R u98 Z1827 98),(R Z3226 u128 128),Z681⟩,⟨Z824,Z2051,Z3719,Z824⟩⟩,⟨⟨Z288,Z1211,Z2367,Z4061⟩,⟨(R u43 Z530 43),Z1513,(R u127 (R u115 Z2850 115) 127),(R u43 Z530 43)⟩,⟨Z751,Z1905,Z3395,Z751⟩,⟨(R u115 (R u91 Z952 91) 115),(R u34 Z2128 34),Z3826,(R u115 (R u91 Z952 91) 115)⟩⟩,⟨⟨Z336,Z1232,Z2435,(R (R Z4136 u53 53) u117 117)⟩,⟨(R Z617 u92 92),Z1542,(R (R u121 Z2960 121) u123 123),(R Z617 u92 92)⟩,⟨Z784,Z1955,Z3496,Z784⟩,⟨Z1023,(R u59 (R u43 Z2186 43) 59),Z3895,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1057,(R u43 Z2227 43),Z3903⟩,⟨Z344,(R u91 Z1262 91),Z2462,Z4164⟩,⟨Z625,Z1549,(R (R (R Z2989 u50 50) u57 57) u60 60),Z625⟩,⟨Z790,Z2002,Z3542,Z790⟩⟩,⟨⟨Z146,(R u82 Z1115 82),Z2303,Z3939⟩,⟨Z402,(R u91 Z1381 91),(R (R u115 Z2642 115) u123 123),Z402⟩,⟨Z658,(R u98 Z1739 98),(R u127 Z3154 127),Z658⟩,⟨Z813,Z2029,Z3620,Z813⟩⟩,⟨⟨(R u65 Z233 65),Z1184,Z2344,Z3977⟩,⟨Z459,(R Z1495 u95 95),Z2768,Z459⟩,⟨Z713,(R u98 Z1839 98),(R u127 Z3260 127),Z713⟩,⟨(R u18 Z891 18),Z2056,Z3756,(R u18 Z891 18)⟩⟩,⟨⟨Z308,Z1217,Z2375,(R (R Z4074 u53 53) u117 117)⟩,⟨(R u91 Z546 91),Z1528,(R Z2906 u128 128),(R u91 Z546 91)⟩,⟨(R Z773 u95 95),(R u34 Z1922 34),Z3456,(R Z773 u95 95)⟩,⟨(R u18 Z973 18),(R u98 Z2151 98),Z3848,(R u18 Z973 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1074 u81 81) u117 117),(R u124 Z2261 124),(R (R Z3913 u53 53) u117 117)⟩,⟨Z348,(R u121 (R u91 Z1274 91) 121),Z2470,Z348⟩,⟨Z634,Z1606,(R u121 Z2998 121),Z634⟩,⟨Z794,Z2008,Z3581,Z794⟩⟩,⟨⟨Z185,Z1126,Z2325,Z3949⟩,⟨(R u1 Z408 1),(R (R (R u91 Z1391 91) u92 92) u123 123),Z2647,(R u1 Z408 1)⟩,⟨Z664,(R u115 Z1791 115),Z3177,Z664⟩,⟨Z817,Z2041,Z3641,Z817⟩⟩,⟨⟨Z244,Z1192,Z2357,(R (R Z4029 u53 53) u117 117)⟩,⟨Z497,Z1500,Z2794,Z497⟩,⟨Z721,(R (R Z1877 u33 33) u53 53),Z3327,Z721⟩,⟨(R u82 Z910 82),Z2063,Z3762,(R u82 Z910 82)⟩⟩,⟨⟨Z320,Z1225,(R u127 Z2411 127),(R (R Z4109 u53 53) u117 117)⟩,⟨Z565,Z1533,(R u121 Z2943 121),Z565⟩,⟨Z777,(R u98 Z1937 98),Z3463,Z777⟩,⟨(R u18 Z985 18),(R u98 Z2158 98),Z3866,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1093 18),Z2267,Z3919⟩,⟨Z377,(R u18 Z1299 18),(R Z2486 u128 128),Z377⟩,⟨Z648,Z1646,(R u124 Z3111 124),Z648⟩,⟨Z804,Z2013,Z3595,Z804⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1154 u31 31) u55 55),Z2329,Z3957⟩,⟨(R u65 Z437 65),Z1411,(R u115 Z2680 115),(R u65 Z437 65)⟩,⟨Z668,(R u34 Z1814 34),Z3223,Z668⟩,⟨Z821,Z2045,Z3684,Z821⟩⟩,⟨⟨Z281,Z1200,Z2363,Z4055⟩,⟨Z512,Z1504,(R u127 (R u115 Z2837 115) 127),Z512⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1899 u97 97) u117 117),Z3339,(R (R Z747 u31 31) u47 47)⟩,⟨(R u91 Z948 91),(R u121 Z2109 121),Z3800,(R u91 Z948 91)⟩⟩,⟨⟨Z333,Z1229,(R u127 Z2424 127),(R (R Z4128 u53 53) u117 117)⟩,⟨(R Z612 u92 92),Z1539,(R u121 Z2956 121),(R Z612 u92 92)⟩,⟨Z781,(R u98 Z1944 98),Z3488,Z781⟩,⟨(R u82 Z1000 82),(R u59 (R u43 Z2173 43) 59),Z3875,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1107 82),Z2276,Z3930⟩,⟨Z398,(R u82 Z1323 82),(R u115 Z2627 115),Z398⟩,⟨Z653,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u124 (R (R Z3121 u92 92) u123 123) 124),Z653⟩,⟨Z808,Z2021,Z3615,Z808⟩⟩,⟨⟨(R u65 Z226 65),(R Z1179 u95 95),Z2339,Z3969⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u61 61),(R u124 Z2691 124),(R u65 Z447 65)⟩,⟨Z692,(R u98 Z1828 98),(R Z3227 u128 128),Z692⟩,⟨Z825,Z2052,Z3724,Z825⟩⟩,⟨⟨Z293,Z1212,Z2368,Z4064⟩,⟨Z539,Z1514,(R u127 Z2852 127),Z539⟩,⟨Z754,(R u34 Z1910 34),Z3397,Z754⟩,⟨(R u91 Z960 91),(R u34 Z2131 34),Z3829,(R u91 Z960 91)⟩⟩,⟨⟨Z340,Z1233,Z2446,Z4137⟩,⟨Z618,Z1545,(R (R u121 Z2961 121) u123 123),Z618⟩,⟨Z785,Z1958,Z3500,Z785⟩,⟨Z1025,(R u59 (R u43 Z2190 43) 59),Z3896,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1063,(R u43 Z2228 43),Z3906⟩,⟨Z345,(R u91 Z1264 91),Z2463,Z345⟩,⟨Z628,Z1550,(R u124 (R u121 Z2992 121) 124),Z628⟩,⟨Z791,Z2005,Z3543,Z791⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1119 82),Z2308,Z3940⟩,⟨Z403,(R (R (R u91 Z1388 91) u92 92) u95 95),(R (R u115 Z2644 115) u123 123),Z403⟩,⟨Z659,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u121 Z3162 121) 127),Z659⟩,⟨Z814,Z2031,Z3632,Z814⟩⟩,⟨⟨(R u65 Z237 65),Z1187,Z2345,Z3980⟩,⟨Z460,(R Z1496 u95 95),(R (R Z2776 u50 50) u53 53),Z460⟩,⟨Z718,(R u98 Z1840 98),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z718⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2057,Z3758,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z309,Z1222,Z2376,Z4075⟩,⟨(R u91 Z550 91),Z1529,(R Z2907 u128 128),(R u91 Z550 91)⟩,⟨(R Z774 u95 95),(R u34 Z1923 34),Z3458,(R Z774 u95 95)⟩,⟨(R u18 Z974 18),(R u98 Z2152 98),Z3849,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1076,Z2262,Z3914⟩,⟨Z349,(R u121 (R u91 Z1277 91) 121),(R Z2482 u128 128),Z349⟩,⟨Z645,(R (R Z1629 u31 31) u64 64),(R u124 Z3003 124),Z645⟩,⟨Z795,Z2009,Z3582,Z795⟩⟩,⟨⟨(R Z190 u66 66),Z1129,Z2326,Z3951⟩,⟨(R u1 Z417 1),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R Z2671 u50 50) u51 51) u60 60),(R u1 Z417 1)⟩,⟨Z665,(R (R Z1794 u97 97) u107 107),(R (R Z3198 u61 61) u64 64),Z665⟩,⟨Z818,Z2042,Z3661,Z818⟩⟩,⟨⟨Z247,Z1196,Z2359,Z4030⟩,⟨Z498,Z1501,Z2795,Z498⟩,⟨Z722,Z1880,Z3328,Z722⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2064,Z3763,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z328,Z1226,(R u127 Z2416 127),Z4110⟩,⟨Z574,Z1534,(R u121 Z2945 121),Z574⟩,⟨Z778,(R u98 Z1938 98),Z3464,Z778⟩,⟨(R u18 Z986 18),(R u98 Z2160 98),Z3868,(R u18 Z986 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1094 18),(R u124 Z2268 124),Z3924⟩,⟨Z378,(R u18 Z1303 18),(R Z2487 u128 128),Z378⟩,⟨Z650,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z650⟩,⟨Z805,Z2016,Z3596,Z805⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1155 u31 31) u55 55),Z2330,Z3960⟩,⟨(R u65 Z440 65),(R (R Z1416 u27 27) u60 60),(R u124 (R u115 Z2681 115) 124),(R u65 Z440 65)⟩,⟨Z669,(R u34 Z1815 34),(R Z3224 u128 128),Z669⟩,⟨Z822,Z2046,Z3688,Z822⟩⟩,⟨⟨Z282,Z1202,Z2364,Z4056⟩,⟨(R u43 Z519 43),Z1510,(R u127 Z2840 127),(R u43 Z519 43)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1901 u97 97) u117 117),Z3351,(R (R Z748 u31 31) u47 47)⟩,⟨(R u115 Z950 115),(R (R Z2112 u97 97) u107 107),Z3813,(R u115 Z950 115)⟩⟩,⟨⟨Z334,Z1230,(R u127 Z2428 127),Z4129⟩,⟨(R Z614 u92 92),Z1540,(R u121 Z2958 121),(R Z614 u92 92)⟩,⟨Z782,(R u98 Z1948 98),Z3489,Z782⟩,⟨(R u82 Z1008 82),(R u59 (R u43 Z2178 43) 59),Z3879,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1109 82),(R (R Z2297 u47 47) u61 61),Z3931⟩,⟨Z399,(R u82 Z1331 82),(R u115 Z2630 115),Z399⟩,⟨Z654,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z654⟩,⟨Z809,Z2025,Z3617,Z809⟩⟩,⟨⟨(R u65 Z227 65),(R Z1180 u95 95),Z2341,Z3971⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),(R u124 Z2693 124),(R u65 Z449 65)⟩,⟨Z694,(R u98 Z1829 98),(R Z3229 u128 128),Z694⟩,⟨Z827,Z2053,Z3733,Z827⟩⟩,⟨⟨(R Z296 u66 66),Z1213,Z2369,Z4067⟩,⟨(R u91 Z541 91),Z1515,(R (R Z2883 u55 55) u64 64),(R u91 Z541 91)⟩,⟨Z755,(R u34 Z1916 34),Z3399,Z755⟩,⟨(R u115 (R u91 Z961 91) 115),(R u34 Z2137 34),Z3830,(R u115 (R u91 Z961 91) 115)⟩⟩,⟨⟨Z341,Z1234,(R (R Z2458 u47 47) u64 64),Z4140⟩,⟨Z620,Z1546,(R (R u121 Z2962 121) u123 123),Z620⟩,⟨Z786,(R (R Z1982 u47 47) u55 55),Z3536,Z786⟩,⟨Z1037,(R (R u43 Z2192 43) u47 47),Z3897,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1071 u81 81) u117 117),(R u43 Z2230 43),Z3908⟩,⟨Z346,(R u121 (R u91 Z1265 91) 121),Z2466,Z346⟩,⟨Z630,Z1551,(R u124 (R u121 Z2994 121) 124),Z630⟩,⟨Z792,Z2006,Z3553,Z792⟩⟩,⟨⟨Z172,(R u82 Z1120 82),Z2309,Z3945⟩,⟨Z405,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R u115 Z2645 115) u123 123),Z405⟩,⟨Z660,Z1746,(R u127 (R u121 Z3163 121) 127),Z660⟩,⟨Z815,Z2039,Z3635,Z815⟩⟩,⟨⟨(R u65 Z238 65),Z1190,Z2355,Z4019⟩,⟨Z472,(R Z1497 u95 95),(R (R Z2778 u50 50) u53 53),Z472⟩,⟨Z719,Z1852,Z3317,Z719⟩,⟨(R u82 Z906 82),Z2059,Z3759,(R u82 Z906 82)⟩⟩,⟨⟨Z310,Z1223,Z2377,Z4104⟩,⟨(R u91 Z555 91),Z1530,(R Z2909 u128 128),(R u91 Z555 91)⟩,⟨(R Z775 u95 95),(R u98 Z1932 98),Z3460,(R Z775 u95 95)⟩,⟨(R u18 Z981 18),(R u98 Z2154 98),Z3854,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1081 18),(R u124 Z2265 124),Z3917⟩,⟨Z353,(R u18 Z1290 18),(R Z2484 u128 128),Z353⟩,⟨Z646,(R (R Z1630 u31 31) u64 64),(R u124 Z3004 124),Z646⟩,⟨Z796,Z2010,Z3589,Z796⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1151 u31 31) u55 55),Z2327,Z3952⟩,⟨(R u1 Z426 1),(R (R (R u91 Z1393 91) u95 95) u123 123),(R u124 (R u115 Z2678 115) 124),(R u1 Z426 1)⟩,⟨Z666,(R u34 Z1810 34),(R (R Z3200 u61 61) u64 64),Z666⟩,⟨Z819,Z2043,Z3663,Z819⟩⟩,⟨⟨(R Z272 u2 2),Z1197,Z2361,Z4050⟩,⟨(R Z509 u66 66),Z1502,(R (R Z2802 u114 114) u117 117),(R Z509 u66 66)⟩,⟨Z723,Z1882,Z3335,Z723⟩,⟨Z917,(R u43 Z2065 43),Z3764,Z917⟩⟩,⟨⟨Z330,Z1227,(R u127 Z2418 127),Z4113⟩,⟨Z595,Z1535,(R u121 Z2947 121),Z595⟩,⟨Z779,(R u98 Z1942 98),Z3465,Z779⟩,⟨(R u82 Z997 82),(R u98 Z2161 98),Z3873,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1095 18),(R u124 Z2269 124),Z3925⟩,⟨Z387,(R u82 Z1319 82),(R u115 Z2621 115),Z387⟩,⟨Z651,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z651⟩,⟨Z806,Z2019,Z3613,Z806⟩⟩,⟨⟨(R u1 Z211 1),Z1156,Z2332,Z3965⟩,⟨(R u65 Z443 65),(R (R Z1418 u27 27) u60 60),(R u124 (R u115 Z2682 115) 124),(R u65 Z443 65)⟩,⟨Z670,(R u98 Z1826 98),(R Z3225 u128 128),Z670⟩,⟨Z823,Z2047,Z3716,Z823⟩⟩,⟨⟨Z287,Z1210,Z2365,(R (R Z4060 u53 53) u117 117)⟩,⟨(R u43 Z525 43),Z1512,(R u127 (R u115 Z2849 115) 127),(R u43 Z525 43)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1903 u97 97) u117 117),Z3372,(R (R Z749 u31 31) u47 47)⟩,⟨(R u91 Z951 91),(R u34 Z2125 34),Z3816,(R u91 Z951 91)⟩⟩,⟨⟨Z335,Z1231,(R Z2430 u107 107),Z4132⟩,⟨(R Z616 u92 92),Z1541,(R (R u121 Z2959 121) u123 123),(R Z616 u92 92)⟩,⟨Z783,(R u98 Z1950 98),Z3495,Z783⟩,⟨(R u82 Z1009 82),(R u59 (R u43 Z2180 43) 59),Z3881,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1113 82),(R (R Z2299 u47 47) u61 61),(R (R Z3935 u53 53) u117 117)⟩,⟨Z400,(R u82 Z1332 82),(R u115 Z2633 115),Z400⟩,⟨Z656,(R u98 Z1735 98),(R u127 (R u121 Z3151 121) 127),Z656⟩,⟨Z811,Z2026,Z3618,Z811⟩⟩,⟨⟨(R u65 Z231 65),(R Z1181 u95 95),Z2342,Z3972⟩,⟨(R u65 Z450 65),Z1481,Z2753,(R u65 Z450 65)⟩,⟨Z695,(R u98 Z1836 98),(R u127 Z3254 127),Z695⟩,⟨Z828,Z2054,Z3735,Z828⟩⟩,⟨⟨Z300,Z1214,Z2370,Z4069⟩,⟨Z543,Z1516,(R (R Z2884 u55 55) u64 64),Z543⟩,⟨Z757,(R u34 Z1917 34),Z3451,Z757⟩,⟨(R u115 (R u91 Z963 91) 115),(R u98 Z2145 98),Z3831,(R u115 (R u91 Z963 91) 115)⟩⟩,⟨⟨Z342,Z1235,(R (R Z2459 u47 47) u64 64),(R (R Z4158 u53 53) u117 117)⟩,⟨Z621,Z1547,(R (R u121 Z2964 121) u123 123),Z621⟩,⟨Z787,(R (R Z1983 u47 47) u55 55),Z3538,Z787⟩,⟨Z1051,Z2223,Z3900,Z1051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
