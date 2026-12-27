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
private def s1968016 : Store4 := (node (node (node (node (node (lf 90119) (lf 106114751766673) (lf 136905372803273) (lf 90119)) (node (lf 114909770817679) (lf 103916399648923) (lf 136905641238745) (lf 114909770817679)) (node (lf 483355) (lf 5973286921) (lf 3277117) (lf 483355)) (node (lf 1035923583082487942) (lf 1777815) (lf 100065222246416) (lf 1035923583082487942))) (node (node (lf 11208417415) (lf 102816619585683) (lf 1657386792527921232) (lf 11208417415)) (node (lf 12013707411) (lf 35738221912093) (lf 3162371) (lf 12013707411)) (node (lf 8117414157133615939732) (lf 5436448781) (lf 3211591) (lf 8117414157133615939732)) (node (lf 96218878664843) (lf 14564270233) (lf 138548666662936) (lf 96218878664843))) (node (node (lf 13624270987) (lf 16443154611) (lf 134706483585203) (lf 13624270987)) (node (lf 3691192343) (lf 139101174472877) (lf 3522833) (lf 3691192343)) (node (lf 270353) (lf 7583965201) (lf 3490145) (lf 270353)) (node (lf 15906349229) (lf 139103053717661) (lf 1490998) (lf 15906349229))) (node (node (lf 3154255887) (lf 12282282134) (lf 139104933028021) (lf 3154255887)) (node (lf 48932092846103) (lf 106115489988768) (lf 3309861) (lf 48932092846103)) (node (lf 1417385) (lf 7852433491) (lf 3277173) (lf 1417385)) (node (lf 35737416622097) (lf 128108608643271) (lf 138551351017536) (lf 35737416622097)))) (node (node (node (lf 1204363) (lf 132504104607913) (lf 1117024664621220008) (lf 1204363)) (node (lf 114910844690577) (lf 103366643826842) (lf 16712007896) (lf 114910844690577)) (node (lf 102265051635858) (lf 14564335817) (lf 3408193) (lf 102265051635858)) (node (lf 3825606697) (lf 1630359) (lf 1179664) (lf 3825606697))) (node (node (lf 84122371432583) (lf 837769598330101906) (lf 132507057856689) (lf 84122371432583)) (node (lf 12013756563) (lf 106115557187765) (lf 3326211) (lf 12013756563)) (node (lf 157232310468630) (lf 15906513101) (lf 3539279) (lf 157232310468630)) (node (lf 102266125508746) (lf 1117012018828214424) (lf 126454307012636) (lf 102266125508746))) (node (node (lf 9887797121271134789642) (lf 1098981675319574676) (lf 134156727763122) (lf 9887797121271134789642)) (node (lf 100615582834835) (lf 9298023808194401697964) (lf 3490077) (lf 100615582834835)) (node (lf 4362346521) (lf 131955422757064) (lf 3211625) (lf 4362346521)) (node (lf 1360113478899417102) (lf 138553297895580) (lf 138550679928886) (lf 1360113478899417102))) (node (node (lf 96216999387275) (lf 66524279136281) (lf 991347) (lf 96216999387275)) (node (lf 720660063086346376) (lf 1745097) (lf 3408175) (lf 720660063086346376)) (node (lf 1368103) (lf 14564368595) (lf 3449251) (lf 1368103)) (node (lf 62126769446957) (lf 127558852821190) (lf 136354877866086) (lf 62126769446957)))) (node (node (node (lf 1543626759) (lf 8855301943827363070096) (lf 139104396091597) (lf 1543626759)) (node (lf 7674638256168252850316) (lf 35738222026805) (lf 1711436585126035516) (lf 7674638256168252850316)) (node (lf 85837127663781805736280084) (lf 14564270217) (lf 3547567) (lf 85837127663781805736280084)) (node (lf 11879653513) (lf 5973385241) (lf 85772107743256) (lf 11879653513))) (node (node (lf 900812294115631238) (lf 3825639475) (lf 132506722107568) (lf 900812294115631238)) (node (lf 86321931657363) (lf 103916399665309) (lf 3514795) (lf 86321931657363)) (node (lf 1318945) (lf 183623811153934) (lf 3277145) (lf 1318945)) (node (lf 11879686315) (lf 190221686226970) (lf 136349911810076) (lf 11879686315))) (node (node (lf 112711552835723) (lf 3825655847) (lf 13724918087124272185396) (lf 112711552835723)) (node (lf 12282175639) (lf 9298023808193998979228) (lf 3440927) (lf 12282175639)) (node (lf 106113677893777) (lf 1728595) (lf 3285391) (lf 106113677893777)) (node (lf 97318524477583) (lf 193520221224992) (lf 133053390143546) (lf 97318524477583))) (node (node (lf 95667176464522) (lf 66524816023593) (lf 942135) (lf 95667176464522)) (node (lf 972865490711134344) (lf 1468229558448218118) (lf 3162419) (lf 972865490711134344)) (node (lf 100616656707719) (lf 16443449557) (lf 3391869) (lf 100616656707719)) (node (lf 97318524526737) (lf 127008761233574) (lf 2031736) (lf 97318524526737)))) (node (node (node (lf 13355786375) (lf 102816619602099) (lf 138554573168812) (lf 13355786375)) (node (lf 5570224147) (lf 68723570860077) (lf 139104597410012) (lf 5570224147)) (node (lf 103914654638229) (lf 614411) (lf 3260741) (lf 103914654638229)) (node (lf 32438747504683) (lf 12691900403601361141784) (lf 126454038577176) (lf 32438747504683))) (node (node (lf 10403029131) (lf 7852204085) (lf 7718199347) (lf 10403029131)) (node (lf 954862087519248530) (lf 139100906021021) (lf 3260681) (lf 954862087519248530)) (node (lf 2214797329) (lf 663629) (lf 3318163) (lf 2214797329)) (node (lf 12685025453) (lf 1024093) (lf 131953073193006) (lf 12685025453))) (node (node (lf 918828891648401546) (lf 100617327796375) (lf 136905641320629) (lf 918828891648401546)) (node (lf 1253401) (lf 1441187618644951072) (lf 3178789) (lf 1253401)) (node (lf 105563922071696) (lf 16309199059) (lf 3482023) (lf 105563922071696)) (node (lf 96218677297294) (lf 1884387) (lf 1572928) (lf 96218677297294))) (node (node (lf 82209907356971112272592904) (lf 1414163272303001642) (lf 8121131065) (lf 82209907356971112272592904)) (node (lf 237595) (lf 1646665) (lf 3359035) (lf 237595)) (node (lf 127005875364007) (lf 9003002018649834406036) (lf 3383707) (lf 127005875364007)) (node (lf 132503030849705) (lf 132506789404873) (lf 138554572243056) (lf 132503030849705))))) (node (node (node (node (lf 141838208024582) (lf 132504104607917) (lf 136905372803241) (lf 141838208024582)) (node (lf 114909770817677) (lf 102816351084699) (lf 136905574121688) (lf 114909770817677)) (node (lf 102814874558611) (lf 14027399367) (lf 3326269) (lf 102814874558611)) (node (lf 1384489) (lf 14564253847) (lf 102264245534736) (lf 1384489))) (node (node (lf 13356032135) (lf 133603213631667) (lf 1657386792527724592) (lf 13356032135)) (node (lf 10403111059) (lf 68723839311917) (lf 3187075) (lf 10403111059)) (node (lf 8117414157133615939724) (lf 7315628109) (lf 3342663) (lf 8117414157133615939724)) (node (lf 102815948431499) (lf 16711884953) (lf 100066027552796) (lf 102815948431499))) (node (node (lf 11476885643) (lf 12685058197) (lf 133605898215603) (lf 11476885643)) (node (lf 3691175955) (lf 139101174472861) (lf 3424531) (lf 3691175955)) (node (lf 532513) (lf 7583965201) (lf 3514795) (lf 532513)) (node (lf 15906218125) (lf 139103053652125) (lf 131953610063926) (lf 15906218125))) (node (node (lf 122891) (lf 100617260679318) (lf 139104664330421) (lf 122891)) (node (lf 48932092846101) (lf 12953452704) (lf 3326245) (lf 48932092846101)) (node (lf 1482921) (lf 6241853525) (lf 3309941) (lf 1482921)) (node (lf 62126769446959) (lf 128108608643239) (lf 1884262) (lf 62126769446959)))) (node (node (node (lf 9799024774) (lf 132503030800529) (lf 1941613) (lf 9799024774)) (node (lf 6493974569610265067656) (lf 103366643761306) (lf 2072701) (lf 6493974569610265067656)) (node (lf 102265051635850) (lf 15638077641) (lf 3473729) (lf 102265051635850)) (node (lf 7046897705) (lf 118761350283414) (lf 131951059927056) (lf 7046897705))) (node (node (lf 92919001325703) (lf 1089971177462849682) (lf 132506990739664) (lf 92919001325703)) (node (lf 14161240211) (lf 106115557187757) (lf 3350935) (lf 14161240211)) (node (lf 157232310468622) (lf 15906611405) (lf 3162451) (lf 157232310468622)) (node (lf 3288703019) (lf 6241804363) (lf 1277980) (lf 3288703019))) (node (node (lf 86321394720907) (lf 1499191) (lf 133605831098546) (lf 86321394720907)) (node (lf 10268893331) (lf 9298023808194401697948) (lf 3522845) (lf 10268893331)) (node (lf 4362346513) (lf 114912656949392) (lf 3342697) (lf 4362346513)) (node (lf 1360113478899384334) (lf 138553297830044) (lf 126456320278586) (lf 1360113478899384334))) (node (node (lf 96216999387271) (lf 35737953542169) (lf 991335) (lf 96216999387271)) (node (lf 7969714099905612644488) (lf 1745101) (lf 3457327) (lf 7969714099905612644488)) (node (lf 56628003266567) (lf 14832804051) (lf 3187075) (lf 56628003266567)) (node (lf 62126769446953) (lf 127558852821158) (lf 138553901154406) (lf 62126769446953)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 139104396091565) (lf 2617434119)) (node (lf 7674638256168252850312) (lf 35738222026797) (lf 139104664527069) (lf 7674638256168252850312)) (node (lf 85837127663781805736280076) (lf 15638012041) (lf 3178821) (lf 85837127663781805736280076)) (node (lf 15637815465) (lf 8120901705) (lf 100065759117336) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 3557187605) (lf 1990771) (lf 900812294652502150)) (node (lf 99516339658901) (lf 139100906021045) (lf 3547567) (lf 99516339658901)) (node (lf 2214830105) (lf 183623811121166) (lf 3359067) (lf 2214830105)) (node (lf 12684992683) (lf 1810525) (lf 138548935098396) (lf 12684992683))) (node (node (lf 95118293082253) (lf 3825655831) (lf 13724936103172250435636) (lf 95118293082253)) (node (lf 12282159251) (lf 1581121) (lf 3473695) (lf 12282159251)) (node (lf 106113677861009) (lf 7718215763) (lf 3375473) (lf 106113677861009)) (node (lf 96768768688294) (lf 193520221159456) (lf 136351925076026) (lf 96768768688294))) (node (node (lf 95667176464518) (lf 66524816023577) (lf 843831) (lf 95667176464518)) (node (lf 972865490711117960) (lf 15503794375) (lf 3326259) (lf 972865490711117960)) (node (lf 127005875314855) (lf 16443482325) (lf 3416479) (lf 127005875314855)) (node (lf 132503030849709) (lf 1908841) (lf 2064508) (lf 132503030849709)))) (node (node (node (lf 10134610055) (lf 133602945179827) (lf 131957301805228) (lf 10134610055)) (node (lf 5570453523) (lf 68723570860061) (lf 139104597409980) (lf 5570453523)) (node (lf 103914654638221) (lf 1663114) (lf 3293509) (lf 103914654638221)) (node (lf 32438747488267) (lf 16711885013) (lf 1245208) (lf 32438747488267))) (node (node (lf 11476770955) (lf 7852236853) (lf 13651113095330339110962) (lf 11476770955)) (node (lf 1237015) (lf 106115557138589) (lf 3244301) (lf 1237015)) (node (lf 4362346521) (lf 663625) (lf 3375457) (lf 4362346521)) (node (lf 11879686285) (lf 761885) (lf 102266795671606) (lf 11879686285))) (node (node (lf 1171471) (lf 100617260679318) (lf 139104664576213) (lf 1171471)) (node (lf 31337759301653) (lf 106115557105825) (lf 3195173) (lf 31337759301653)) (node (lf 105563922038928) (lf 16309182611) (lf 3506545) (lf 105563922038928)) (node (lf 1450033) (lf 1982691) (lf 131954281152576) (lf 1450033))) (node (node (lf 82209907429036952849072140) (lf 1414163272303001626) (lf 8121032793) (lf 82209907429036952849072140)) (node (lf 3959660571) (lf 5973286983) (lf 3391803) (lf 3959660571)) (node (lf 127005338427527) (lf 1777875) (lf 83572547584016) (lf 127005338427527)) (node (lf 106114751783057) (lf 132506789404841) (lf 136355683172466) (lf 106114751783057))))) (node (node (node (node (lf 1138823) (lf 132503030833297) (lf 1080992019110232232) (lf 1138823)) (node (lf 97317584773257) (lf 846779546229620890) (lf 16712106216) (lf 97317584773257)) (node (lf 102814874558603) (lf 14564270279) (lf 3350935) (lf 102814874558603)) (node (lf 3825541159) (lf 1728711) (lf 105562780467216) (lf 3825541159))) (node (node (lf 13745036271623) (lf 133602945163411) (lf 1657386792259289136) (lf 13745036271623)) (node (lf 12013723795) (lf 68723839311901) (lf 3195139) (lf 12013723795)) (node (lf 8117414155484147122316) (lf 6241755149) (lf 3359055) (lf 8117414155484147122316)) (node (lf 102816082649227) (lf 136903762026649) (lf 102265050841116) (lf 102816082649227))) (node (node (lf 13624369291) (lf 16443220149) (lf 134156727894226) (lf 13624369291)) (node (lf 3691175943) (lf 139100905971869) (lf 3211543) (lf 3691175943)) (node (lf 2214830105) (lf 132505178579089) (lf 3539297) (lf 2214830105)) (node (lf 8707709976289488486540) (lf 138553297895628) (lf 133053121708086) (lf 8707709976289488486540))) (node (node (lf 122887) (lf 35737953558553) (lf 1135041812513849524) (lf 122887)) (node (lf 88520954929289) (lf 178126521466952) (lf 3162411) (lf 88520954929289)) (node (lf 1482925) (lf 7852466261) (lf 3342709) (lf 1482925)) (node (lf 62125695688721) (lf 128108608413863) (lf 131956831289446) (lf 62125695688721)))) (node (node (node (lf 2617319431) (lf 132504104607889) (lf 1639371844329504812) (lf 2617319431)) (node (lf 7674566190327676371080) (lf 102816283967642) (lf 1711436585663037532) (lf 7674566190327676371080)) (node (lf 102264984453258) (lf 14027399305) (lf 3506497) (lf 102264984453258)) (node (lf 11879653543) (lf 1777753) (lf 136349106503696) (lf 11879653543))) (node (node (lf 92919001391241) (lf 1089973376486105234) (lf 132506990739632) (lf 92919001391241)) (node (lf 14161436819) (lf 106115557187741) (lf 3449251) (lf 14161436819)) (node (lf 157232310435854) (lf 14832738445) (lf 3277139) (lf 157232310435854)) (node (lf 4094009387) (lf 6241738779) (lf 131951865233436) (lf 4094009387))) (node (node (lf 95117487743115) (lf 3825655859) (lf 2007157) (lf 95117487743115)) (node (lf 100615582834823) (lf 9298023808194401632412) (lf 3359007) (lf 100615582834823)) (node (lf 88521223381137) (lf 131955422757008) (lf 3244397) (lf 88521223381137)) (node (lf 1360112928808026126) (lf 6241853521) (lf 1523770) (lf 1360112928808026126))) (node (node (lf 783705509597364358) (lf 66524816023605) (lf 991287) (lf 783705509597364358)) (node (lf 972865490711134356) (lf 14228750536) (lf 3506479) (lf 972865490711134356)) (node (lf 100617059377319) (lf 16443416787) (lf 3219847) (lf 100617059377319)) (node (lf 62126769446929) (lf 1044962122311188646) (lf 1966192) (lf 62126769446929)))) (node (node (node (lf 4765048839) (lf 32439284441139) (lf 132507057627309) (lf 4765048839)) (node (lf 1543675923) (lf 35738222026781) (lf 139104664527037) (lf 1543675923)) (node (lf 88521223397525) (lf 1663051) (lf 3195205) (lf 88521223397525)) (node (lf 15637749897) (lf 5973286937) (lf 102264782405656) (lf 15637749897))) (node (node (lf 1006739467) (lf 7852171315) (lf 7852679251) (lf 1006739467)) (node (lf 117108525703317) (lf 103916399599773) (lf 3383707) (lf 117108525703317)) (node (lf 4362346525) (lf 183623408467982) (lf 3391835) (lf 4362346525)) (node (lf 11611234445) (lf 761941) (lf 105564793733166) (lf 11611234445))) (node (node (lf 112711552868493) (lf 3691307031) (lf 139104933028083) (lf 112711552868493)) (node (lf 12282159239) (lf 1441187618913452064) (lf 3490079) (lf 12282159239)) (node (lf 88521156264080) (lf 7718199315) (lf 3408241) (lf 88521156264080)) (node (lf 96768768688270) (lf 193519952724000) (lf 138550948364346) (lf 96768768688270))) (node (node (lf 95667109314694) (lf 94300641405253634983526424) (lf 2039929) (lf 95667109314694)) (node (lf 1269787) (lf 15503777927) (lf 3424567) (lf 1269787)) (node (lf 127004935774343) (lf 14832803989) (lf 3506557) (lf 127004935774343)) (node (lf 106114751783081) (lf 13282196222757367775272) (lf 133057014022256) (lf 106114751783081)))) (node (node (node (lf 11208351879) (lf 133603213615283) (lf 138554371571884) (lf 11208351879)) (node (lf 82814444134824463330082835) (lf 35738221977629) (lf 139104597278908) (lf 82814444134824463330082835)) (node (lf 6936696433977169445004) (lf 5436448843) (lf 3342661) (lf 6936696433977169445004)) (node (lf 1342104577746755594) (lf 14564368537) (lf 131951596797976) (lf 1342104577746755594))) (node (node (lf 10403045515) (lf 12685058227) (lf 134706483716307) (lf 10403045515)) (node (lf 1677910035) (lf 139101174472885) (lf 3326221) (lf 1677910035)) (node (lf 270361) (lf 925777) (lf 3408225) (lf 270361)) (node (lf 15906250925) (lf 8389369885) (lf 105565330604086) (lf 15906250925))) (node (node (lf 3154255887) (lf 12282380454) (lf 139104664576181) (lf 3154255887)) (node (lf 31337759301641) (lf 12953551024) (lf 3227941) (lf 31337759301641)) (node (lf 368681) (lf 133055135768722) (lf 3539313) (lf 368681)) (node (lf 35737416622125) (lf 7047274567) (lf 133053792796736) (lf 35737416622125))) (node (node (lf 82209907429036952849072136) (lf 1414163272302936090) (lf 8121032761) (lf 82209907429036952849072136)) (node (lf 221203) (lf 5973352521) (lf 3506491) (lf 221203)) (node (lf 127005875298439) (lf 14564352151) (lf 85771570872336) (lf 127005875298439)) (node (lf 132504104607919) (lf 136904835915977) (lf 138554706460786) (lf 132504104607919))))) (node (node (node (node (lf 1204359) (lf 106114751733905) (lf 1117020816129196200) (lf 1204359)) (node (lf 114909770817673) (lf 103366643826858) (lf 16712106200) (lf 114909770817673)) (node (lf 85772310036618) (lf 15638012103) (lf 3375425) (lf 85772310036618)) (node (lf 2751782921) (lf 1728663) (lf 126453501706256) (lf 2751782921))) (node (node (lf 9740205152083657170950) (lf 133603213598867) (lf 132507057856721) (lf 9740205152083657170950)) (node (lf 14161207443) (lf 95509714816837451367415836) (lf 3285391) (lf 14161207443)) (node (lf 8117414157133615890572) (lf 14832771277) (lf 3457359) (lf 8117414157133615890572)) (node (lf 95669055742090) (lf 136903761928345) (lf 105563585773596) (lf 95669055742090))) (node (node (lf 7453250302387237781643) (lf 16443154581) (lf 134156727894194) (lf 7453250302387237781643)) (node (lf 10256632912558071889926) (lf 139100905906333) (lf 3391773) (lf 10256632912558071889926)) (node (lf 4362346525) (lf 132505178546321) (lf 3162467) (lf 4362346525)) (node (lf 1433647) (lf 121510263619740) (lf 136351656640566) (lf 1433647))) (node (node (lf 385039) (lf 66524816023607) (lf 1135043461982617780) (lf 385039)) (node (lf 119307817394325) (lf 1679561) (lf 3359023) (lf 119307817394325)) (node (lf 12081004712) (lf 7852433429) (lf 3252619) (lf 12081004712)) (node (lf 35737416605713) (lf 127008828350631) (lf 133056342933606) (lf 35737416605713)))) (node (node (node (lf 4764803079) (lf 8855234388183685070992) (lf 1639378441399271468) (lf 4764803079)) (node (lf 7674638247921714299016) (lf 1548349) (lf 1711436585662906428) (lf 7674638247921714299016)) (node (lf 1286173) (lf 15638143177) (lf 3522881) (lf 1286173)) (node (lf 15637749927) (lf 8120901717) (lf 138548129792016) (lf 15637749927))) (node (node (lf 110511187435657) (lf 1482805) (lf 132506990543024) (lf 110511187435657)) (node (lf 1220629) (lf 139101174472891) (lf 3482023) (lf 1220629)) (node (lf 157231907782670) (lf 8707854109071898132620) (lf 3211609) (lf 157231907782670)) (node (lf 7315365933) (lf 190221686292506) (lf 133051376877596) (lf 7315365933))) (node (node (lf 95118293049483) (lf 31339772698647) (lf 68727597867123) (lf 95118293049483)) (node (lf 10268893319) (lf 9298010295745849426076) (lf 3408159) (lf 10268893319)) (node (lf 106113677893785) (lf 131955422724240) (lf 3309933) (lf 106113677893785)) (node (lf 97318524510375) (lf 193520221225040) (lf 131953878499386) (lf 97318524510375))) (node (node (lf 79174434898054) (lf 35737953443865) (lf 942183) (lf 79174434898054)) (node (lf 972861642219094152) (lf 1630279) (lf 3522863) (lf 972861642219094152)) (node (lf 127005338443943) (lf 14832836821) (lf 3375485) (lf 127005338443943)) (node (lf 106114751783085) (lf 127558852591782) (lf 1982578) (lf 106114751783085)))) (node (node (node (lf 11208302727) (lf 11289920813158069854226) (lf 139104127393965) (lf 11208302727)) (node (lf 1812127763) (lf 68723839311931) (lf 139104664395965) (lf 1812127763)) (node (lf 121506840682651) (lf 630859) (lf 3227973) (lf 121506840682651)) (node (lf 1400875) (lf 8120901657) (lf 105563317338136) (lf 1400875))) (node (node (lf 2885902347) (lf 4094107701) (lf 64329148424243) (lf 2885902347)) (node (lf 954862087250813074) (lf 139100906021037) (lf 3227913) (lf 954862087250813074)) (node (lf 270365) (lf 1712209) (lf 3539291) (lf 270365)) (node (lf 15906218155) (lf 761933) (lf 1425454) (lf 15906218155))) (node (node (lf 112711552966797) (lf 11437233557518980268054) (lf 136905641320661) (lf 112711552966797)) (node (lf 819738705199775878) (lf 1441187618913386528) (lf 3522847) (lf 819738705199775878)) (node (lf 105563922071704) (lf 1522279351851835410) (lf 3457393) (lf 105563922071704)) (node (lf 96768768655502) (lf 23757373539) (lf 126456722931776) (lf 96768768655502))) (node (node (lf 1187857) (lf 1531963) (lf 8121131097) (lf 1187857)) (node (lf 3959660571) (lf 126457260597382) (lf 3211577) (lf 3959660571)) (node (lf 100617059360903) (lf 16443416725) (lf 3539325) (lf 100617059360903)) (node (lf 97318524493969) (lf 136905372803303) (lf 136355548954736) (lf 97318524493969)))) (node (node (node (lf 13355835527) (lf 133602810945683) (lf 1974385) (lf 13355835527)) (node (lf 10403094675) (lf 68723839311925) (lf 139104060407996) (lf 10403094675)) (node (lf 8117288054694580748428) (lf 6241755211) (lf 3162439) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 16711885001) (lf 136349643374616) (lf 102816082665643))) (node (node (lf 11476787339) (lf 12148170901) (lf 134706483716275) (lf 11476787339)) (node (lf 1677910023) (lf 106115557073053) (lf 3457297) (lf 1677910023)) (node (lf 4362346513) (lf 663569) (lf 3473761) (lf 4362346513)) (node (lf 12684992653) (lf 8389369885) (lf 126456051843126) (lf 12684992653))) (node (node (lf 139279) (lf 12282380438) (lf 139104933028053) (lf 139279)) (node (lf 48929945346057) (lf 12953551008) (lf 3260709) (lf 48929945346057)) (node (lf 160532187676712) (lf 5973385299) (lf 3391859) (lf 160532187676712)) (node (lf 35737416622121) (lf 6912794663) (lf 136352327729216) (lf 35737416622121))) (node (node (lf 88520417992841) (lf 103916399648939) (lf 8120901689) (lf 88520417992841)) (node (lf 221195) (lf 7047159881) (lf 3522875) (lf 221195)) (node (lf 819750800968704134) (lf 1777863) (lf 95667175669776) (lf 819750800968704134)) (node (lf 132503030849681) (lf 136904835915945) (lf 138555109113976) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d60f281ed0b69 0x16d42bf81e30b09 0x16d618482ec8aff 0x141c300c5790999) (w 0x18161cb85988c07 0x181e2fb83970b39 0x17a2287c4b30a1d 0x12c428646058c0a)) (q (w 0xbb2304c4d505b2 0x15e4273460b8742 0x183e0a183d48c1b 0x4b4308c6010a75) (w 0x13e62bc84f88c27 0xd0e2f283430b0d 0x154a30ac18f0811 0x12cc26b46178af2))) (q (q (w 0x145c2b3854c89af 0xa2a207c2e5081e 0x4ac0e480f5032e 0x139e25a84cd09ce) (w 0x33428bc17704c1 0x18660f182d8819b 0x134a30dc3bb0b59 0x97a30ec4eb0ab2)) (q (w 0x404095461f8176 0x16fa311c1430c43 0x17a2312c46b08da 0x17a631285c708e6) (w 0x13c2312c2270015 0x57c10b84d90ad6 0x8c179818089e3 0xc0e18182f68c4f)))) (q (q (q (w 0x4b2314c61d0255 0x126a315c13d0182 0x141a316c1b3036e 0x137c0af462f89f2) (w 0xe8c24444df894e 0x18ce22a84488c63 0x180e16b86030259 0x129e253851905c9)) (q (w 0xa2c11081a50015 0x15cc29e45198512 0x12d42b746358ae2 0x18de2a18540896b) (w 0x18ee1e986398a1a 0x59a293c5590a4d 0x12b427a463d857a 0x12d625a84cc895b))) (q (q (w 0x142227ac61107a5 0x2a31fc5710ae6 0x14ca320c103020a 0x190e29d85338af2) (w 0xb3a27dc57309f5 0x191616f82e30372 0x138c17284ab0a39 0x182e1ce860a8c8f)) (q (w 0x13aa324c17903a5 0x142c0e584eb895e 0x42c00481088c97 0x42e109827a8213) (w 0x13ba266c6170999 0x7bc17044ef8966 0x19360bc82628c2f 0x13522b8c5730ae1))))) (q (q (q (q (w 0xe8c243464f8962 0x194e0c981668ca3 0x57c27b856d09b5 0x12c42a083d289b7) (w 0x19560f7816689ef 0x13540e584b109d9 0x135628982e48963 0x12ae0af84ab09c5)) (q (w 0x121a271c03d03b1 0x7d432a465788aa 0xb740d882868cab 0xaa40b346598556) (w 0xa2402182868cb7 0x197e31c82d68cbb 0x177a13ac4db04e9 0xb7226dc5bd08da))) (q (q (w 0x1154223466183fa 0x1996021800a8cc7 0xb5a333c2210015 0x5e40eb464b8c96) (w 0x14962bc85248cd3 0x15cc29a45798a76 0x17ac1fb85f88cd7 0xccc29384d28cdb)) (q (w 0x19c60b681668cdf 0x19ce0b783fb07dd 0x195433ac23d04b9 0x5e41f7467782f2) (w 0xa5c14a85b28cf3 0x19f6304812c8cf7 0x138e0d284e30515 0x4b233fc23f0171)))) (q (q (q (w 0x101a340c1cb0c3a 0x1a0e217842d0616 0x1a161548219050d 0x326064822104bd) (w 0x1a1e184830f0861 0xb62344c4af0aad 0x2a4115468b83c2 0xca420e468d8516)) (q (w 0xb52347c431085a 0x18bc13d46918c7e 0xa340d981a68c5f 0x15ac25046938512) (w 0x57c00184d90d2b 0x157e2b9855e8d2f 0xa188c3110061 0x1552250c4a30942))) (q (q (w 0x6c40d444a38ae2 0x167a2aac1d903ae 0x13fa34cc26504ce 0x13e42b744b38966) (w 0x155c257850a89ff 0x6cc0dc81d4895f 0x1a6e15e849c8aaf 0x10aa34ec40b093d)) (q (w 0x15ac295469f87f2 0x7842c5452b8a26 0x16e60e381e30b72 0x101a134c2690bbd) (w 0x101e215842f0326 0x126424e81c10835 0x1a8e0c984888d43 0xb9400186950a25)))))) (q (q (q (q (q (w 0x125c12284668a27 0x1a9611182628d2b 0x57a353c2ab0515 0x6e416f46478c8e) (w 0x197c1e846a985c6 0xf2417583ca8cbf 0xf2e2a1855a8793 0xb5a355c3730889)) (q (w 0x18441e8462f8c5e 0x88c22546ad8252 0x1ac62b984ce8d5f 0x1ace18b83190a25) (w 0x107235ac2a505a9 0x824216441d8656 0x1ae61fb84308d6f 0xb7a35dc1010251))) (q (q (w 0xa5c2e446bd829e 0x14d635885348d7f 0x10c421581bd0839 0x1ac60d08166883b) (w 0x5ec0b786c18016 0x10b420a82ec8d87 0x91414346c58d0e 0x18441ea46c78482)) (q (w 0xcfc365c12b0d93 0x3dc09446cd80be 0x1b461dc83b08d9f 0x190e1d7864307a1) (w 0x111a1e5c3cb0a81 0xcf421045418446 0x1b5619d83d48da7 0x1af236bc20705c5)))) (q (q (q (w 0x147417246d9855a 0x1b6e16186bc8a3b 0xf4a31fc63f0921 0x143c35a46dd866e) (w 0xa6c13d46b58a8a 0x1b8619e84228dbf 0x97412f80210301 0x29e053825e8dc7)) (q (w 0x1232372c3ff0911 0xfc2210c4210946 0x120a251c3e90c2a 0x115424c461587ee) (w 0x1ba60c784048dcf 0x1bae22c821b0891 0xb92376c1010761 0x904233451b8a36))) (q (q (w 0xf4a377c4450896 0x1bc602f83310af2 0xb92379c1b1085d 0x2d41bc452b8a56) (w 0x1ad635a83d086f3 0x4aa37ac3f70855 0xbbc19946f780be 0x1bee13282d88df3)) (q (w 0x1bf612f802104b9 0x17c337c66f0255 0x19fe050867e8dff 0xa34ac3730d29) (w 0x129400144a98952 0x276261809c8007 0x57a252c4d902bd 0x13840af44c389ba))))) (q (q (q (q (w 0xb9628a82e482bf 0x272263c573098d 0x156425f409d8ad2 0x13262a184c8897f) (w 0x132a260c5110981 0x15ac2a344cb8a22 0x13762b5851e89b3 0xa270c56b09c9)) (q (w 0x15b417240038ada 0x12de2b384b685cb 0x12e2261c5670985 0x14e428d44b98aa2) (w 0x12f628284bc89cb 0x140a279c50509e5 0x141425445038a0a 0x14160a086cc8953))) (q (q (w 0x10ba288c0fb0dbd 0x10c0d345158656 0x2405586928a37 0x14e61b586aa8a3f) (w 0x150e223836d0895 0x12422a3c4570c29 0x18fc16b44b5896a 0x156623384488aa3)) (q (w 0x84c2b3c3510891 0x15ae0cb86c68ad3 0x97a20ec3f70839 0x76c2a8456d8426) (w 0xfdc21584310816 0x34c06a800a8aa3 0x18561aa86b28ae7 0x18fe248840b085d)))) (q (q (q (w 0x59a355c01d0015 0x13942a746cd8412 0xaec0b3454f881a 0x1c0610381b90dbf) (w 0xb8c16f81b9041d 0x144427f848e8e07 0xef61de8439086a 0x29a21ac45f0d41)) (q (w 0x14ac1ab44ff815a 0xf041e182ec8a23 0x127a382c49f0a57 0xd641bc47078372) (w 0x1534206437988b6 0xbcc1fc83e8881b 0x1c2612082888a9b 0xfa2385c20d05c1))) (q (q (w 0xc2c216470d85e6 0xd64222470f885e 0x5cc130471188b6 0x9c6138815e8e27) (w 0x152a38ac20702cd 0x18d41e844ab8956 0x18e41e8454b891e 0x19fc077463985aa)) (q (w 0xfc418383ea8e2f 0x1c6e157828a8e33 0xa2a38ec4f50251 0x32c005471f820a) (w 0x2b428f4721819e 0x1c8e111825c8a3f 0xb8a392c2b702cd 0x11342424727841a))))))) (q (q (q (q (q (q (w 0xf4c29e8571091e 0x15461fb8551066e 0x121a394c20d085d 0x1004176472b871a) (w 0xe7c1cd82ec8e5b 0x1c361fe870c8e5f 0x1cc61d383a505d9 0x1c0635e870105c5)) (q (w 0x16d2399c3f70911 0x121a2dac36f064e 0x37c096473588ca 0xa5c16b40df80fa) (w 0x1184159849c8e6f 0xdb41f2838a8e73 0x344244848704c2 0xac410c82888e77))) (q (q (w 0x1cfe163849e8e7b 0x59a3a0c02d01e1 0xd4c30a474388c2 0x18561bf83e886a7) (w 0x123a3a2c459090d 0xdf412f46918d22 0x1d1e0e0849c86fb 0x11223a4c2230511)) (q (w 0x126a3a5c459043a 0xaac16e474d8826 0x1d4611186e28e9f 0xfc23a9c1930809) (w 0x10d4176475587b6 0x9041228288886b 0x148617285208eaf 0xf1a31ec2c10c79)))) (q (q (q (w 0x158c228475985d2 0x1d6e1b2856389ca 0x115c222423b8476 0x8ec246475d86b2) (w 0xfec35b423b8922 0x1d8610984468ebf 0xd723b1c3cb07a9 0xc3c251476586d2)) (q (w 0xf2c21244a387d2 0x1da631282888ecf 0x121a3b5c63d05bd 0x118424e476d88c2) (w 0x1b3610186cc8edf 0x12143b8c37108c9 0x1dd607d83ae8ee7 0x171a35ac3bf0d69))) (q (q (w 0x15141e9477784e6 0xee431d87368ef3 0xe5c13986388ef7 0x191e1c786468efb) (w 0xa7c16a8239091d 0x7740ef84a48473 0xa4413582d4894b 0x7740ef815e8eff)) (q (w 0x1e061dd864282bf 0xda61b883690889 0x7521b8c06b03ad 0x8f424e478383e6) (w 0x1e1e0b783ea8f0b 0x1b7a2bcc5790661 0xaec16f46df857e 0x1e2e11382888f13))))) (q (q (q (q (w 0x1e36091809f024d 0x1e3e10e8459088d 0x196a3c8c16f03a5 0x2a4143465b8556) (w 0x6fc02c47938516 0x4aa02cc11f0242 0x5a40e5479581f2 0x1e6620584228f2f)) (q (w 0x1e6e0dc823d05a1 0x8a23cec0a50015 0x1e7e22584450482 0x1a5a3d0c1b702cd) (w 0x1cbc2434697835a 0x1e960bc82608f47 0x5fa3d3c1b70859 0x1ea61f483f1031e))) (q (q (w 0x126c3d5c32b078d 0x78c37d47ad893a 0x1ebe101874e8df7 0x7e00e801f07e1) (w 0x127a3d8c3f707d5 0x7040b347b3882e 0x1ede1f281808f6b 0x121a3dcc43307b5)) (q (w 0x11542a047bb86e6 0x1efe1a084248f7b 0x16122bcc57907a9 0xefc1e847c18282) (w 0x1f16060867c8f87 0xcc23e0c1430f81 0x6cc0d447c7867a 0xf435547c983a6)))) (q (q (q (w 0x59a355c1d503a6 0x1e4c35547cb833e 0xa223e6c19f0516 0x16ca3e7c28d0366) (w 0x16423e8c3b90776 0x59a3e9c5b1072e 0xa123eac58903e2 0x6c40b34285834e)) (q (w 0x1f6622a849a8faf 0x106a3edc2a905bd 0x106e24e849b0656 0x2a2b3c44d0acd) (w 0x109c1a447dd80d2 0x75a194c3290616 0xd263ce801b0042 0x59a213c26104ba))) (q (q (w 0x1f860fc87df83e6 0xdcc2958327078d 0x6dc24f862d0fc7 0xc3c37447e58366) (w 0x9a374c485090e 0xd3a006c301001a 0xd2a1a6c34d05ce 0x10c144434f85d6)) (q (w 0x1f9e12082450d8e 0x1fa60db81bd03a5 0x6a23f5c33d07a5 0x3aa3f6c1d7007e) (w 0xabc16e47ef805e 0xc0400780268fe3 0xcfc03e83d50666 0x126c3f1849e801f)))))) (q (q (q (q (q (w 0x93421c84f0804f 0x10e61fb842c8603 0xbb2278c38104c1 0xb1424e47e3868e) (w 0x1fd61ff83ea8fe7 0x4323fbc3b3093d 0x5941664045808a 0x185c0b342cb8596)) (q (w 0x7d417142cd8dbe 0x1104056822c8ff3 0x90412e47fb8482 0x1ffe3fd825e8ffb) (w 0xb72400c313011d 0x59c401c1ef0582 0xfe01f81d2900b 0x98412e80a50459))) (q (q (w 0xfe01f81d6900f 0x59a404c4030d1d 0x1e72405c3d902de 0x2036144828b034a) (w 0x1c5234ec69d0845 0x1134124480f8402 0x9ec24780af0426 0x131c27d85710222)) (q (w 0xcf41ea40af8536 0x118e23182ec8493 0x1b5a408c14f0f11 0x61c00646d782a6) (w 0x61e1ce8378801b 0x1cea1bcc1611011 0x14039473b8736 0xf040c3407180e2)))) (q (q (q (w 0x61e14d83bc80e7 0x111a1dec1490ef9 0x1b7a1e0c54308ce 0x1df617182df03ea) (w 0x2026005817b0aa9 0xb72409c63707a1 0xcfc2c74815857a 0xfc0db81a8902f)) (q (w 0x8f412f41a983a6 0x8b400381809033 0x206e3f681d2845b 0x2a40ec1790dd1) (w 0x894360481f8342 0x207413046c18436 0x199633286aa9043 0x1022411c0430d55))) (q (q (w 0x178a38cc3eb0e32 0x12ac1fa482582f2 0x209e12284848957 0x20a6242824104bd) (w 0x41a415c24102cd 0x6a4217482d8146 0x20c61898032905f 0xa12419c1030015)) (q (w 0xa22142c0090146 0x82416e451b8a36 0x20de068825e906b 0x59a41cc413093d) (w 0x5cc1ec483b8e9e 0xf0611187230782 0x59a41ec1b7050d 0x7bc3a7483f8432))))) (q (q (q (q (w 0x1a140e782dc9083 0x137c28041cf8552 0x210e0fa82dc8a03 0x1c52422c0bf0951) (w 0xb7c17182ab0552 0xa2c15a883e8e2b 0x81c41f4847851a 0x88c14348498402)) (q (w 0x1c8c010825e9097 0xbd41f7484d8446 0xc24244484f87b2 0x86423243098616) (w 0xf42ab48518446 0xfa429c287051a 0xacc39248558372 0x69e00481a690af))) (q (q (w 0x97242cc0d304bd 0x5cc41f485b82f2 0x123a42ec25f04c2 0x12222b3c3af0ace) (w 0x35413047738ee6 0xfdc1c0848890bf 0x218e159828890c3 0x1efa432c16d04c1)) (q (w 0x134c37f868907ba 0x17c1a086210202 0x126c21484848683 0x80c41a874305ba) (w 0x1d0e31e83dd85ba 0x178a3dfc4550909 0x21a62f7886788de 0xf7424284950ebe)))) (q (q (q (w 0xf763a184030f7e 0x17023a1c2af0935 0xe5c2f8475f88e2 0x11a42f7486b8b36) (w 0x21be07c85a490db 0x1882438c75f0bdd 0x17c230ec1c90c3a 0x19c309487388d2)) (q (w 0x6e40e948758fd6 0x21e60f182d690ef 0x2a43dc0cf0015 0x9140b287e7050a) (w 0x90412e825f0042 0x21f60338680850b 0x85c22884f30ac9 0x11343954217846a))) (q (q (w 0x176a11ac48f07a2 0x972228c5b90afe 0x7d40b3883f039e 0xb820e7c2dd1082) (w 0x88c22444f383f6 0x15fe10082e08acb 0x4aa2dcc1790fd1 0x1d8243fc10100ba)) (q (w 0xe4c36a4761889a 0x1b5621988068727 0x1392440c18b0955 0x694429438f871e) (w 0xc8e191840e90a7 0x29e11280a70895 0x4aa207c52305e1 0x11fc409452380ce)))))))) (q (q (q (q (q (q (q (w 0x15d624786910aea 0x15d423c84770c71 0x15d61fb848488f3 0x103231cc16f0fe9) (w 0x6dc347440d8986 0xbf42b144c38872 0xf4410a831d06be 0x1b441d7848f07a6)) (q (w 0x19ac2b8853b04f6 0xee4267860109f6 0x15c43358566842b 0x158e3f68790863b) (w 0x18042b3c53b0fd5 0x31606284a08da3 0xd1c398854705d9 0x144a3f6c6b9068a))) (q (q (w 0xd9c04a801105fa 0xf4c2478321006a 0x444095812907a2 0x193c31b856f0226) (w 0x9ec27e84f90992 0x4614d80f7077e 0xd608083b90e39 0xb6204ac23d0cc1)) (q (w 0x1c3c29541138c76 0x1fda190c413093e 0x18dc21183d30816 0xd9e285850d0d12) (w 0x3b407480170621 0xeec3ba40e98486 0x100c39884888623 0x115424e43bf8822)))) (q (q (q (w 0xb54126827a8993 0x15be36e842e8a27 0xbb231dc3ff0f7d 0x1a1e21786870656) (w 0x312127c24f0259 0xee424740c38186 0x1b7620882ec818b 0x1a1a056c0ad0451)) (q (w 0x40418e468786de 0x1fd6080810b0772 0x14be172852f0731 0x10bc21884150e59) (w 0x1cb61a287e2882b 0x1e5c13047e3882a 0x1244205856e8f2f 0x142428685710c6e))) (q (q (w 0xcec19c875a8adf 0xf4c1e88239091e 0x1ac635881d48eb7 0xd223fbc0bb0d75) (w 0x5e43d2825d007e 0x9c613882d88693 0x9a213c03f084d 0xc3c3a9470f8e1e)) (q (w 0x14aa3a9c6570f7e 0x195c3df84c9061e 0x220e1f984889027 0x3ba34fc3470d3d) (w 0xcf421248858176 0xfe41a38430910f 0x1a7e34f8704868f 0x982382c0670c41))))) (q (q (q (q (w 0x222609681690176 0x8f40b180e904b5 0xfdc0fe86e281d3 0x16bc22785b284b7) (w 0x78403081c8889f 0x99c16a40618bc2 0x17fa2f0c5e10b92 0x5c077488b8772)) (q (w 0x184e30983d4911b 0xb4238fc1a50e3d 0x223e144828d0366 0x704448c1b70515) (w 0x59c20185c29127 0x133c2b88234912b 0xa9a11ac6010a76 0x17430145018a02))) (q (q (w 0x3bc22b867e80bb 0x19b42444897890e 0x22661e887eb071a 0x10e244dc0670b6d) (w 0x1f8a44ec1c10372 0x1f9c0b3489f840a 0x1760f0805c8fcf 0x2286372845902cd)) (q (w 0x170a451c33f0b11 0x59a452c5bf07ee 0x6c435348a78806 0x63c13046a78e9e) (w 0x1ab607c86ac9153 0x10c2455c3ff07dd 0x752456c4030416 0x2002457c19f03e2)))) (q (q (q (w 0x1a40ea43098612 0x1a643bb85929003 0x1a6413485968b27 0x1a66033812c84d3) (w 0x7de0fb816d03ad 0x45c39c84c90455 0x69a3bbc2b90206 0x132424f822b036e)) (q (w 0x19fc05280ee834f 0x121c32b845f0456 0x1db40b3876d005a 0x13243d587d89163) (w 0xb601680ee8fb3 0x2a280c1850a01 0x197237ec6fd0cba 0x104424f47258e4a))) (q (q (w 0x117c200852b05da 0x72a459c4870912 0xc26248b584a2 0xadc41e4003818e) (w 0xacc142849a818f 0x13161dd86ac850b 0x1a320d3c1a70511 0xa1a346c165036e)) (q (w 0x82c216451b8a36 0xadc44846ad8806 0x117c3878414907b 0x20f4145874d0362) (w 0xadc41c4415856e 0xefe1df86ac8e1f 0x78c19e83670c31 0x1ab60f186e086cf)))))) (q (q (q (q (q (w 0x178a1dfc3bf02cd 0xfc4370c5c108e6 0xe2c1b68465087a 0xc4c01880170032) (w 0x18c40b0816501de 0x45443d83a3090e 0x660ac81050206 0xbc04287e30809)) (q (w 0x1e4c115889708ae 0x5340b08165050e 0xc2417b4103890e 0x1c28f80750716) (w 0x10c0d881b5020e 0x18c41d1814d0206 0x1fac1e586d28207 0x2140e2840b0bda))) (q (q (w 0x8ac0838897009a 0x59409882870f26 0x18c41f983a3029a 0x14940338332822b) (w 0x17b419e87eb0a76 0x147c1c582ef0797 0xfdc08a8043020e 0xe8c0a681310206)) (q (w 0x2e2081c5b70c62 0xba401780ef013e 0x27c1bb80b8822b 0xfc421e83da8a3f) (w 0x10141e582ef0716 0xa4043817f085e 0x6e40e0811501de 0x5842db81310206)))) (q (q (q (w 0xe8c243851f0c62 0x1faa081c165029a 0x180a08ac33d0ece 0x16b403385db054a) (w 0xc240ed81150bf2 0x1ea444f83f3080a 0x16dc115843f08ae 0xc26243816102ca)) (q (w 0x6e404783370e39 0x13401e83090cba 0x32c0728389020e 0x4c408180bb019e) (w 0x18c41d1814d01ea 0x6600c814d0fa2 0xf4c21283b90bf1 0x13b430686370aa6))) (q (q (w 0x16dc45184510392 0x40e1dc858e81cb 0xf4c08183b900c1 0x14a429284ef0a76) (w 0x1c8437c838a80c3 0xbac232844100c2 0x100421783370696 0x16dc0cb806701ca)) (q (w 0x18c424383f30746 0x6c40d181b70746 0x4c415a828b0512 0x1860ac801902ca) (w 0x8d2175c1e30229 0x19c3ca85f9054a 0x19fa1a5c2eb0b5a 0x1b443ca43cb86ee))))) (q (q (q (q (w 0xd2c03385a70bb6 0x32c1c483088697 0x20407780bb019e 0x81421780870106) (w 0xfcc2db81310696 0xe8c24383cb0c62 0x224c0a687d1029a 0x64030814d111e)) (q (w 0x9540e5401982ca 0x16b2030c5070c1a 0x228c1e9408381f2 0x170a043c6010a76) (w 0xac4384430984a6 0xbac453830888cb 0x16dc043812d07e6 0x228c22881128613))) (q (q (w 0x119418488a70b6e 0x19c043812b01ea 0x12e429840878b6e 0x14ec1cc8183001e) (w 0xbec0b384bf0a4e 0x1bfc269860106c6 0x4c407a812b0a0a 0x221402e400f867e)) (q (w 0x59c1478119032a 0x364363800f0516 0x1192007c1e10262 0x193c0b3812b01ea) (w 0x72407284ed0806 0x40c0f0800f032e 0x121c0338475010e 0x4c431883f30746)))) (q (q (q (w 0x22842ee400f8b6e 0x16f423984710bae 0x641d18487001e 0x1a2c12781ca801f) (w 0x78428784ef09ae 0x39617d852e810f 0xe2a007c00f02b1 0x32c055811385ee)) (q (w 0x59a08cc107000e 0xfdc3f381190eae 0xfcc1a584030802 0x1f441d18631090e) (w 0x4c400c800f029a 0x11b42c6400f8b6e 0x6208cc33f0033 0x4641e98545010e))) (q (q (w 0x172208cc0670b82 0xee4127c5ff08da 0x46609884db0232 0x15c4283853b0eb5) (w 0x1e5423884cf0c02 0x11b403385b1054a 0xc26152847885f7 0xbee17d85a30b8e)) (q (w 0x77c14e83390c8d 0xe4c1e983d103ba 0x141c29d82d90bc2 0x16cc13387950c02) (w 0x19c17d85ff0b92 0x4640a687d109b6 0x3e2db8131001e 0x46619f80870ef1))))))) (q (q (q (q (q (q (w 0x6b428042678b12 0xb5c0e481cb046e 0x151428784ef0d16 0x160419f81e107a6) (w 0x6b413385b6835b 0x16dc033848b04ee 0xd8c07241ad8bb2 0xcc419983d5063e)) (q (w 0xcfc04385290a8a 0xae40d3828a810f 0x1ddc063851a81cb 0x6b41d9849f01ca) (w 0x1db40ac810f0572 0x39600781310746 0x17040d3c46d0be1 0x141a072c0e5035b))) (q (q (w 0x1a34063426789ce 0x32c04f802c85f7 0x1974144810702ce 0xb61d1876d1162) (w 0xbac1d982fb093d 0xe8c318865707e6 0x10bc1a283c6813f 0x1d34209820508be)) (q (w 0x27c2ec42fb8e1e 0xb601682fb0bda 0x1a2417dc8830849 0xcf40f182d70a16) (w 0x170c23885f4863f 0x16f423885dc8697 0x18c4201834b063e 0xa3c15b865702ce)))) (q (q (q (w 0x4c41d1876d005a 0x99c16c402d829a 0x1f1c1d687ea84cf 0x180429286370256) (w 0x78c16b85070a1a 0xb40d6431f80ce 0x3e2db800f01ca 0x1cec05a888d0301)) (q (w 0x344130818f0746 0xecc1e9402d8c62 0x121c0168850816b 0x3c41b83a302b2) (w 0xf94459840481cb 0xae41ae838b0c4e 0x88c130818f005a 0xe8c068863102b2))) (q (q (w 0x3c06480e5106e 0xf941ae838a805b 0xa40c0873b01cb 0x9840c783cb01de) (w 0x3443188223090e 0xb40a688370746 0x20da016c00f0192 0x17c41a5c86d0446)) (q (w 0x17ca007c00f005a 0xa542d5402d8772 0xe663b6816686c7 0xa84232c18504e9) (w 0xb5c16c81cb053a 0x1b3a14ec4ed0a1a 0xa8611a82130c3e 0x180429d82351131))))) (q (q (q (q (w 0xb5411882748973 0x13ec28384e784f6 0x1622280c4cf0c02 0x21c08c450b90fe) (w 0x21e06c85c108ea 0x162208cc2970429 0x1eda043c067010e 0x1fec0c7838b0046)) (q (w 0x20dc318848704c2 0x16dc1d1808701a2 0x3425b84ba810f 0x72c1e983250092) (w 0x13ac29d807d00f6 0x18040cd8199097e 0x1c1430e850509a6 0x360f0833f0202))) (q (q (w 0x19c00680190b01 0x134c2758796801b 0x16240f087050033 0x1734043800d01a2) (w 0x16dc033813101b2 0x1ee0ac810f001e 0x16bc08c86570b65 0x43e23a85a308e2)) (q (w 0x7740ef82330601 0xb5413d81110136 0xa541dd831105ae 0x19ac27d84c7021e) (w 0x43e3008507099e 0xbc01483e505ed 0xf2c3fd80ef0716 0x20dc1308631090e)))) (q (q (q (w 0xe8c080810f01a2 0xa62db80670c42 0xbe2d1846d0b61 0xb5413d824d0b81) (w 0x133c27d802f052a 0x188408086010a0e 0xf4418b838e821f 0x139208cc3930dda)) (q (w 0xe4c08c83b7076a 0x9b414882d48233 0x6662d8811902be 0x66e13d8213106d) (w 0x3443cb8199052a 0x14ec0148101021e 0x13ec33584eb0a0e 0x188426784d30c02))) (q (q (w 0x16dc09885cd00ce 0x176403d814d001e 0x59c0b98722801f 0xa7432787948053) (w 0x59a03dc1430b46 0x1a340b34199818e 0xf3417d41998332 0x66424f4215871a)) (q (w 0x157410a41998992 0x8ce10e851a842b 0x13ac0f188b50c31 0x936300850709a6) (w 0x9b632b83a50fb1 0xa7641f886302cd 0x9c217dc1a30515 0x1c083427182be)))))) (q (q (q (q (q (w 0xad417d4301800a 0xc46234858c85f7 0x4320ccc7390331 0x1fba192c005000e) (w 0x1e341e1852b0e62 0x2c602982c70162 0x1eca1c7c4030911 0x201a1c9c2c70786)) (q (w 0xe962448657031e 0x946128825310f9 0x94416c80610cf9 0xa2a030c0670286) (w 0x102c07a83370de6 0x123409583d302ce 0x15c432786370166 0x13a427685c301da))) (q (q (w 0x72c22682eb0176 0x121c0c1818b10fa 0xa8c1338275030a 0x50c06c828f053e) (w 0xcd20c1c06700c2 0x3f41b2833b0d66 0x123c1e983df02d6 0x18dc2df812b0396)) (q (w 0x180430685250ae2 0x141c284850d0aa2 0xc7c16b865f0b86 0x18403d83b90306) (w 0x16dc033814301b2 0x1b9404f816682d7 0x171423785bf114a 0x1db415c86310cae)))) (q (q (q (w 0x36403085c900f6 0x5ac03383a30286 0x8ea03dc5b70746 0xf4c19c833b081a) (w 0x18042b8853b07a2 0x30a04fc3b9099e 0x27c096812b01fe 0x78c0338143094a)) (q (w 0x11c414f81df03ba 0x1134243409f8b82 0x12e409682530d22 0x122c033814308e6) (w 0x225422b87e28187 0x18c4243822f0b8a 0xb542df827508de 0x170c2c0856f0aa2))) (q (q (w 0x3641dc809f0186 0x78c0ed83a30286 0x27e0ef81e103ba 0x224c20183990cd9) (w 0x178a061c42f0862 0x14ec1e983370d72 0x100c0cc416b8c02 0x5aa0c1c6310cda)) (q (w 0x11cc2f681830766 0x60c24984388317 0x11542e2846f0b7e 0x62c2e485c3090e) (w 0xcdc05a418b8746 0x18dc2f680c30306 0x11cc12a81cd09da 0xa2c0cb83a30b6e))))) (q (q (q (q (w 0x8ac05883be8187 0x168c3b6848708aa 0x30c2e485c30b02 0x1e5405d80f50512) (w 0xe8c0c5812d0256 0x179a058c5b700ce 0x195c24a85f50872 0x30e23984710cda)) (q (w 0x30c2e482b71129 0xe8c3188487048a 0x76c0a1809f0162 0x3c03d81e103c6) (w 0x195c2e2407b8b6e 0xddc0728180813f 0x3b40c780170446 0x324318848701e2))) (q (q (w 0x1ec068826104be 0xbb203dc00f0746 0x1a7c2fd841100e6 0x171c2f48471068e) (w 0x1ee03d85f080e7 0x1a7a001c0130005 0x1ea058c3470dba 0xa061c5c108da)) (q (w 0x4ac0e580ff01fa 0x180c28386010c1a 0x11b42e0400385ae 0x396111825e8193) (w 0x1ee03d834b0185 0x63c00b87b70715 0x121c13080f10ff6 0x144a061c631106e)))) (q (q (q (w 0x133c30084fb0a0e 0x21e0a180868307 0x172c2e887ed0b9d 0x17ac3f685fc8317) (w 0x21c0c582970bf2 0x11cc23881db03c6 0x16ea0ccc5b700c2 0x17b20ccc1990d7e)) (q (w 0x5ae26483b302d6 0x104c115c6e502cd 0x5ac2fa85e70872 0x78c043818b0e0a) (w 0x184239847103b6 0x1db414781430b6e 0x72a043c3a30332 0x5ae0f1836708ca))) (q (q (w 0x27c23787330b7d 0x134c275816b0b86 0x16ec38282930522 0x3641d18199010e) (w 0x16dc03d80670286 0x1cc2fb4087851e 0x93400685ff03b6 0x1c1414a829700c2)) (q (w 0x21c2e985c7021e 0x19c0a180d9051e 0x160a006c5b700f6 0x60c38240738316) (w 0x76c0f080730202 0x16dc030847308e2 0x77c28040618286 0xc080870503ba))))))))) (q (q (q (q (q (q (q (q (w 0x182039c0670b76 0x17c40a185b7063e 0x50c06c800d00e6 0x30a006c5b700f6) (w 0x20da030c0d10746 0x2cc07640738436 0x101a043c74102ce 0xe8420883450162)) (q (w 0xc84043860b073a 0xa5414b85b10bfe 0x163427380d1051e 0x7740f081df0bee) (w 0x13ec28381db03c6 0x19c26786010032 0x1842e981010e0a 0x364006824b01a2))) (q (q (w 0x1ec0a185b7001e 0x3e23685ba801b 0x141c29d811904e1 0xa4426786010cd6) (w 0x50c00787050526 0x464118815e801f 0x141c29d827b05aa 0x133c30084fb0cd6)) (q (w 0x16ec00181010e0a 0x50c007806708da 0xc82001c5b701b2 0x4640af400f858e) (w 0x180429d84cf0cd6 0x1c1400c81430e0a 0x50c2e6829100ce 0x1ec006800301a2)))) (q (q (q (w 0x13ec0cd40198b6e 0x17340808705099e 0xc0a185b70032 0x121a001c07b001a) (w 0xd4c1d7400d90a2 0xcf42f640198762 0x1ee3f585f680c3 0x21e16481bf023d)) (q (w 0x27e22280ad088d 0x1212001c0030bb1 0x4dc2d340ad887e 0x4dc07b812a8163) (w 0x30e0a787008167 0xe9c04f81630809 0xf7432b84550f7e 0xc43883d90bd2))) (q (q (w 0x43e28585cc81ef 0x17342d580670165 0xb7c1ff863c8167 0x135c05941198f7e) (w 0xeec27a879482d7 0x19c0c5c02f0307 0x6641d186568333 0x4c40a781531146)) (q (w 0x81c45181988337 0x18f4017813705c6 0x66c08c82df0586 0x3dc43885b70006) (w 0x64c0c683ea81ef 0x4dc0a0857c8233 0x66e36480b28333 0x77e0b282bd0835))))) (q (q (q (q (w 0x1b32117c2af05bd 0x1fc4118c2030466 0x1d4c2f44233855e 0xc3f888710466) (w 0x10fc08c423b81ee 0x46628d841b041e 0x10fc180817f0e31 0x196435381bd0e86)) (q (w 0x8ec136811902c2 0x8cc0a782af0fe2 0x21c407b822f02a6 0x7942c440f78006) (w 0xdec07641198bda 0x1844059417f870e 0x90c0bf84488167 0xf4a117c23d048a))) (q (q (w 0x18c2119c7d10166 0x6e4408823b8ca6 0x90e00182df05c6 0x90c16784590ca1) (w 0xb7c17181b910e2 0x3c2121c0f70006 0x17a41f7838906fe 0x1b7c0c88193031a)) (q (w 0x1602078c2e305be 0x4ac097814104aa 0x4be27784d70396 0x4bc2ae84250bd9) (w 0xba41e2812301ea 0x228c1f9840905ce 0xb7c11782ce8323 0xf4c45182e30402)))) (q (q (q (w 0x1f4401781370166 0x16dc001824301e2 0x1752078c0f710e2 0x228c119422f8c42) (w 0x3c4098814f02a6 0x3c607b85b70006 0xaa416e82a90461 0x8ce1bc883a8463)) (q (w 0x1a3c0b383fb0bd1 0x8c436682330e9e 0x3c407b88710006 0xb7c155823a8463) (w 0x60a119c2e30fb6 0x59c10388a300ce 0x1f6c36c802f026e 0x16dc078823305c6))) (q (q (w 0xe341c5423b8006 0x15141e784430487 0x4bc0c883b907d2 0x33c2f4824f05ea) (w 0x19c45181050c4a 0x6640c140cf81ea 0xa2c14380cf005e 0x6c40dd88a300ce)) (q (w 0x8ec0b082ab0402 0xc17181db0466 0x8c407888710b6e 0x7942c7402f81ee) (w 0x15c42f6848f022a 0xf4c22683f30a7a 0x228c3e886510c62 0x19c0c582dd051e)))))) (q (q (q (q (q (w 0x64c31840cf9146 0x4bc2a24191841e 0x1a9c07a87d107a6 0x62c06781db0322) (w 0x53c0a988a300ce 0x3c4118802f0262 0xbe2db800301ee 0x33e0c680d104c1)) (q (w 0x60a078c2e30ed6 0x3de2c485ab067e 0x4be0688717106d 0x19c09886db01ed) (w 0x16dc01780f102a6 0x19c07b40f18006 0x2d605a849e81ef 0x3da0c5c1530e4d))) (q (q (w 0xb8c0a781918262 0x8c62db80030316 0x2ec03381990d01 0xb6c33a80e902d2) (w 0x59c40881db0b6e 0x8c410482030316 0x16da074c003005e 0x204407482df0322)) (q (w 0x8c4101820902ce 0x21f2074c0030316 0x206405d85ab026e 0x30c167867502d2) (w 0xb7c17181b903b6 0xc01785b702a6 0x33c38140c381e2 0x982067c14f05c6)))) (q (q (q (w 0x66407b40f1831a 0x16dc07480c3019e 0x1c52061c003005e 0x217443340cf82a6) (w 0x34412f82230bde 0x3d409540f78e9e 0x83c27686a70c9e 0x9840b4818d0396)) (q (w 0x66407b81db01a2 0x1b6407480cf00ce 0xc01785b70186 0xbe3ca85a48007) (w 0x1a7430d40c38c42 0x1a2429d83d30766 0x722067c4d30c02 0xaac16f40e989de))) (q (q (w 0x59422e841a81ef 0x646155857e8317 0x173c008829b0541 0x1fd2118c5f90b5a) (w 0x5242ed423389f6 0x4f42cb423b8b3a 0x1854372424d8286 0x94e09882de84a3)) (q (w 0x5cc1ff87bf100d 0x99e26285b084ab 0xa2432e882d04bd 0xb7416f81551092) (w 0x4f409b859084db 0xb74106815484e3 0xcf40c1427585be 0xa463e9860700ce))))) (q (q (q (q (w 0x66e2f6833d0335 0x14ec19e861b07a1 0x19c0618601019e 0xb7413681db0522) (w 0x33e0e3800304ea 0x201c1ec83870889 0x12540c783fb04c2 0x186c104842f0862)) (q (w 0xf441ea8337067a 0x19c06186010a76 0x33c31e82bd055e 0x33e0e3800310d6) (w 0x127424d839b0f55 0x81c0b38461090e 0xb7c16e81550402 0xe941c6819a84eb))) (q (q (w 0x9d415782bd0c7a 0x71c00180cf07ba 0x33e0e3800304e2 0x72a0cdc3970ba5) (w 0x9d627784d71112 0xb0c0de88a30169 0xf6c1c483e8816b 0x90422e825f0dc6)) (q (w 0xa4624f849d0852 0xcfc2c683970af5 0xa42149c3d107a6 0xf740b382930766) (w 0x2d40e38003041e 0xb7416f81510a8a 0x1e6430340b58586 0xe341d98489093e)))) (q (q (q (w 0x64c45183d507a6 0x15142ae80b50412 0x5440ed806704ea 0x71c00182df05ba) (w 0xb0c12980cf0586 0x130406f40b5819e 0x2d42ec40cf89ae 0x16841cb85fe816b)) (q (w 0xbe033802e81bf 0xa6c248816b0aed 0x66c2ca416b8fa6 0xcdc39486068337) (w 0xa4c1e987eb0816 0xc0cd80b302d6 0x71c00180df038e 0x135c087416b8fa2))) (q (q (w 0xee440b410f8a8a 0x43c148c3d507a2 0x43c1dc8292853f 0x71c001829f01be) (w 0xa7e0338274821f 0x96a150c54503b6 0x121c24482031056 0x17e413a821484b7)) (q (w 0x96c45183d30772 0x76c0338291071a 0x54408782a1042b 0x96e16e82df0262) (w 0x97c0b480bb10f9 0x121c0b3824104ba 0x1f441e8838d02d6 0x151426b87048543))))))) (q (q (q (q (q (q (w 0xa842a284d7005e 0x76c12d81550402 0xc16f82dd0262 0x1224087402f838e) (w 0x228c1ea4201871a 0x96c14f854484b7 0x76c10381930402 0xbc16f82dd0262)) (q (w 0xa4c1dc80de805f 0xc14882150403 0x5441364215838e 0xbc0e38003042a) (w 0xa4210ac2dd05be 0xc13642018402 0x96e0e382df02a2 0x3a6342819701d1))) (q (q (w 0x4140b4885f0015 0x196435381cb0442 0x55407486cd041e 0x71c001825b00ce) (w 0xb740ed82df09de 0x3a601782150a8a 0x19c10082750a89 0x1c8c3b981c70006)) (q (w 0x76c103818d0326 0xbc074816305ba 0xe04243402f84a6 0x3a611e824504be) (w 0xcdc21787eb0461 0x70405987d107a6 0x3a40b382bf0372 0x5ac1e840e9805e)))) (q (q (q (w 0xaec059c0b30fa2 0xafc059416b805e 0xbc074816b02ce 0x9c2059c02f0cb6) (w 0x71c00180b30dbe 0x54417140b3805e 0xe0445440e9840e 0x8ba0b5c487090a)) (q (w 0x14f426b8571018a 0x7941a042078a8a 0x40c2ea85f90bd6 0x100c45183d30772) (w 0xa441c686e50912 0x19c0b5844d040e 0xab4059828f01d2 0xbc156810f005e))) (q (q (w 0x17ca087c0b301d2 0x2ec34c87d1046a 0xe34244818f04c2 0x1f44017828f07a2) (w 0x1e520f2c0b3021e 0x83e2d9820780ce 0x14f426b8571091e 0x5ac22681e50a8a)) (q (w 0x2cc087828f0fa2 0xcdc31f416b805e 0x14ec1e883d301be 0x79626786010ae2) (w 0x2ec13384c5089d 0x1adc0c782610e46 0x15c424784910816 0x83c3e883d10a7a))))) (q (q (q (q (w 0x7940b08163059e 0x43c3e880b30412 0xc017828f02d6 0x81c3e94215838e) (w 0xc10481e5042a 0xbc059828f038e 0x79608787d102d6 0xf4c10ac33d0c0d)) (q (w 0x88c227423187a2 0x1e5405d85b104be 0x83c2478067025a 0x151429e84d70ae2) (w 0xc3e881e50462 0x43c167828f038e 0xbc059816102c6 0x4f42bd402f82d6))) (q (q (w 0x9c4074810f8282 0x71c00180b3005e 0x16740a285ac805f 0x2d401785d88167) (w 0x48c1ba80b6805f 0x54439340b5823a 0x4760a886a881d3 0x4920a2c1510e15)) (q (w 0x5ae15f82dd0376 0x17520ddc3e50911 0xc9c1e241e58202 0x17c423585e2841f) (w 0x94e1c18488846b 0x96e234846b0bcd 0x442d842678be2 0x184a008c5d30bfe)))) (q (q (q (w 0x1cd2136c067067a 0x1dcc20282e9061e 0x179213ac6e30432 0xa4e2fa829188de) (w 0x1a3a14fc2d3005d 0x58410482a187f6 0x66440881668547 0xbae011818085b7)) (q (w 0x8b6371822d100d 0xca18fc6290391 0x22e0458091061a 0x1142048c1951061) (w 0x41417d4195838e 0x9461ff825085f7 0xf0202ec13f00b9 0x4e4067413f82c6))) (q (q (w 0xc360b183a4819f 0x131212ac16304a9 0x51c35a4321826e 0x60e09b8182828f) (w 0xd3a19ac33f0661 0xeec2be434185d2 0xd2e07d8780868b 0x1c621a7c4b304f5)) (q (w 0xd242db435382f2 0xd9e25a85f286cb 0xdd60b3816d1035 0xd4a1ccc67705bd) (w 0x7f417143a187b6 0xee41e843a58b6e 0xec615f8616874f 0x5e4170803f0f91)))))) (q (q (q (q (q (w 0x15a43ba42e18732 0xe6627c853304f6 0xafc1dfc1ef05b9 0xf3614f85b68783) (w 0xd221efc66b075d 0x135c3fb440983ea 0x106e32a86b0881b 0x55a214c22510b1)) (q (w 0x113e049808f0096 0x24e049811b011d 0x175a08dc0670399 0x9cc2cd445188d6) (w 0x1186235860484e7 0xa72232c3b90a95 0x1c8a23ac28b056e 0xacc15b816702da))) (q (q (w 0xa72248c1a51096 0xa2214ec4750346 0x143c30c44758cce 0x12963b18424892b) (w 0x12942a2847d0929 0x186223ec1e307aa 0x11ec23f8425095e 0xd64224447b83c6)) (q (w 0x2c60a180b088ff 0x2c224ac1430bb1 0xa541de44a59066 0x3ae0ac80ea896b) (w 0x1e1225bc16d03a5 0x2ac22544b98482 0x5242bd40a98152 0x41425240ab8296)))) (q (q (q (w 0xa5c3fa414b8162 0x15b413d44a589f6 0xa942d244bb89fa 0x116e22d847e898b) (w 0x166a183c30705ed 0x97c2e0447f8182 0x9a42de41a7834e 0x16ec23985ca84d3)) (q (w 0x14b40c484de898f 0xd5c39b82390356 0x62616a848f06c2 0x6220d5c29b0b55) (w 0x9f41ef827b0136 0xd5e08083ae8473 0x175a1efc6bb0a6a 0x165a26fc5bd08e6))) (q (q (w 0x16aa099c5a70266 0x622099c133026a 0xd5c14b827d0132 0x15c42ec81010d76) (w 0x143c26b84b30a66 0xf442a2853b0a7a 0x17c3154135892a 0x42e085831c8313)) (q (w 0x9f617382e90789 0x139e39b84a50a11 0x1074274c4790be1 0x13f2280c2970766) (w 0x40413d84f789ee 0xdac1b984490426 0x140419b8327078a 0x139a280c2970766))))) (q (q (q (q (w 0xc9c195842f03b6 0x14041ec8539078a 0x42a280c4950bb2 0x42e283850909f2) (w 0x13e619f84f50ded 0x83a284c3270a29 0xd22107c41d0a8e 0x142e14f85b703fa)) (q (w 0x51636f81450b01 0x512074c0e90b19 0x13e4074846d0a16 0xa8c08083c90766) (w 0x51414f83a48a17 0x4c40a080e908da 0x3a61e482a30a16 0xf14193832b080d))) (q (q (w 0x3a41ec8539028b 0x8342c440e984fa 0x4041d984f90a12 0x83416d810e8547) (w 0xf1428482090406 0xf1415183d90a72 0x3a410783d90a72 0x1762074c5f30a02)) (q (w 0x1d842474203852e 0x11442ef420984f6 0x11e429e807a8547 0xecc14b84a50286) (w 0x162203dc0e90bb2 0x4c40a882db89f2 0x4042db85e305c2 0x6b42f8829f08d6)))) (q (q (q (w 0x1ec13b83b30792 0x14f4259823880f7 0x1fac31a87eb0a8a 0x176408081430216) (w 0x3a41d984330bda 0xa3c16f410b8406 0x8e611984ce8407 0xb8624183e10889)) (q (w 0xf8609e80c110e9 0x4c40a8810105b5 0xc08782da880f 0x4040b3811d0762) (w 0xf242438459080e 0x1ec08583b30dca 0x140635182e288a3 0x101c28084050911))) (q (q (w 0xecc22883c904fa 0x17cc03d810b01d2 0x166c1f085c080f7 0xecc09a40e98bda) (w 0x42e03d838d0866 0x20441d887f902cd 0xc0858451829e 0xdbc13e83c90752)) (q (w 0x1204222410b80f6 0x107421583d90a03 0x4d621981348857 0x14f425982030fe9) (w 0x17b419e83cf0a8a 0x1e942db4203880e 0x4d410183c8880f 0xdbc1e2832b0856)))))))) (q (q (q (q (q (q (q (w 0xecc1c6837b0b6a 0x1ee2f9807b0216 0x11f2085c4730b91 0x12d42cd413588f6) (w 0x8d2101c5ab0be2 0xd1c3f2442b85e6 0x219441781d302ce 0x1cc068817903fe)) (q (w 0xa541de859b0006 0x9dc2d585f10b12 0x6b42ec810109f2 0x126a14ac07b0766) (w 0x10fc2dc862d10ee 0x5e41a9816704c6 0xc03980d110ca 0x98c10185d884c7))) (q (q (w 0x1ec1d98295035a 0x7fc1a34203846a 0x1514206838a852b 0x40432183d106a2) (w 0x19e4001886a868f 0x6b417983f9068e 0x26435943538766 0xd5c376806506be)) (q (w 0x135c299871d0c42 0x181c2a2853b067a 0xd1c0d682630462 0xbe417983530202) (w 0x80c11a83b30a56 0x98c0d6409980f6 0xa8a131c003052a 0x93429582630286)))) (q (q (q (w 0x1ec04c87c10162 0x50e17387588133 0xd1a131c34f0a89 0xe24068871d042a) (w 0x26210ac1010176 0xe2a04cc07b0cae 0x14cc2b3429585c2 0x4c4279810e8547)) (q (w 0x20ba173c23105c3 0x18f40b387e9004e 0x14e41ec840902f2 0x7f440a8509078e) (w 0x1ec13b83cd0286 0x9de080827a804f 0x75c011817905ed 0x2ec02d838b0caa))) (q (q (w 0xebc1a886bb0c42 0x151429d84d70a66 0x4040c582e10462 0x14ec1cc85aa8047) (w 0xa3c24b82710462 0xecc08081430046 0x1cc43288048047 0x8e01182f781a2)) (q (w 0x8c17cc02f0b6d 0x26403d802705a6 0x3c0b34023835a 0xb0c41a81fd102a) (w 0x26401181ad079a 0x10ac1c5400f80f6 0xd5c1a8852b042a 0xb84173853b0a66))))) (q (q (q (q (w 0xb0c0d686bd0766 0x1ec00780990046 0x6b404c82d305f2 0x8d2007c07b0cae) (w 0x2c410140238cf2 0x8e01185b6804f 0x135c18781ad0e0a 0xe3412683d10a8a)) (q (w 0x9c29583c30c16 0xecc03d800f06fe 0xc17b81ac804f 0xdbc03d81430752) (w 0x8a04cc027001e 0xc3c18281ad005e 0xb4c00780990a56 0x8ea011c07b004e))) (q (q (w 0x9e1e883cf067a 0x40413b8569075d 0x14ec29985450966 0xf6437a80268133) (w 0xe341bd84450132 0xf1c19583270746 0x11541b787ad051e 0xecc03d800f0046)) (q (w 0x16ac07d8398804f 0xcf405940998a76 0xf7404c83d1079e 0xe8c1c683b3004e) (w 0x11541b787ad051e 0x14ac007802300f6 0x3c011839f00f6 0xea2011c5cd001f)))) (q (q (q (w 0x9e13e836f083a 0x1bc203dc21d0f95 0x5841504099867e 0x80e38f87688287) (w 0x1ee145807b0511 0x1a4a10ac17b06e1 0x354352423b8c4a 0x10c419427782fa)) (q (w 0x59a150c84b0e92 0xa8415882b5027e 0x8c1e481ad04ee 0xf141938026827f) (w 0x4fc107836f0746 0x14e413e8144804f 0x14220a2c02707b2 0x8c3c783c50fc2))) (q (q (w 0x51401383d90a72 0x9f601386e0841f 0x1abc1be838f0ea1 0x83c011827d0446) (w 0x9e01383d9028a 0x51638f88330405 0x5cc101c3870d49 0x1f2c0ec420f8aca)) (q (w 0xe2c1f7801b07fe 0x8aa13ec2f502f6 0x1d2c13e8145056a 0x8ac21e84868457) (w 0x3d43e082da8457 0x1ec0cf81c503e2 0x5ec42783ff02ce 0x5bc455427d828a)))))) (q (q (q (q (q (w 0x59c15a827c8587 0xcac196874b0586 0x8ac397837b06fe 0xfc2115c3b30b9a) (w 0x59a13ec2f502f6 0x9f40a282b50c72 0x3c2e6822b0f1e 0x166a0a2c3c9027e)) (q (w 0x17642e085ed0df6 0x4c41e885450a1e 0xe340058105016a 0x4160308332816b) (w 0x1f0403384d70255 0x45c1d7808d0a6e 0xa52046c3b301ea 0x110c21f803b016a))) (q (q (w 0xa2c00580d7043a 0xa84320878b0512 0xec13b80e88077 0x5142e680030b6e) (w 0x3c01383c9027e 0x152c2f9403b8766 0x9340568449089a 0x1b941c683a306f6)) (q (w 0xac40b383ff051e 0xf242e6803b056a 0xee09f83b3001e 0x121a056c2770541) (w 0xbec0b340b58882 0xa26320823a8457 0xd44220808d0d25 0x121c01080170716)))) (q (q (q (w 0x173417a801f07e2 0x94411582890b6e 0x17343c7832d064e 0x16740608698802f) (w 0x14041f4401f8b86 0xf1400b837b06fe 0x4fc0a2803b0a72 0x26200bc3c9001e)) (q (w 0x45c16f40218282 0xee156884300f6 0x16dc36c83b301d1 0x1734156803b015a) (w 0x9c1e4800f002e 0x9e2a085e8802f 0x17aa01dc0170dc1 0xe1c072407b8216))) (q (q (w 0x173401d808d8d5e 0x3e00b83d9001e 0x5e1b583730ac9 0x16a201dc03f0c49) (w 0xdbc3dd4099840e 0x3a620187be815b 0xdec222863b07b1 0xacc15b8167090e)) (q (w 0x8c22a80ad0f5a 0x18ca056c00f035a 0xae4409410b86f6 0x3c01181ad015a) (w 0x1d24021884a815b 0x12442b986a4822f 0x125c107413f82f2 0x516111865d0e4a))))) (q (q (q (q (w 0x8ec07280d3020d 0x9dc09f8285028a 0x5e00b83c70656 0x1a543a48117020d) (w 0x5c1ec80a70a82 0x5e0568023001e 0x5c15c884d0541 0x5e056800f0046)) (q (w 0x45c15982b70051 0x15941ad82770016 0x8c3de83d908aa 0x3e00780ad002e) (w 0x8a200bc85509c5 0xb7411e81670556 0x4a435d886e8047 0x2b602f812c8053))) (q (q (w 0x109421181af0955 0x17c0f6860281a7 0xe441ca851c820f 0x21e40ed8364822f) (w 0x1ff4243413f85ae 0x7b61af8510828b 0x81e19c83b707a5 0x1a5a107c0bd0951)) (q (w 0x25c01b8013030a 0x4b409581cb0392 0x4e11b84d709de 0xde37a81bd0d71) (w 0x143c16c801305ad 0x25e00488228027 0x2a0c2c069115d 0x28c146423b90a6)))) (q (q (q (w 0x28e110825f0442 0xfc2142c0410635 0x1e9c3c1428982f2 0x164c13441f383e6) (w 0xa36209873e84d3 0x128214ac16d084d 0x8f422442a181fa 0xaa40e742b1848a)) (q (w 0xb4e1fd84308567 0x1cca0efc24103bd 0x72a16dc5750ee2 0x1a410841198232) (w 0x8460d2803f03b2 0x17ba170c1010b9d 0x12bc35642e788de 0x9943e242f790f2))) (q (q (w 0x3bc03f80ec85f3 0xc162da868680ff 0xb9c2eb81070b0d 0x64c21383cc820f) (w 0x1c2193c48904b2 0x59c3a788411092 0x9d2038c219064e 0xf438d83830eaa)) (q (w 0x1ebc0d8884900da 0x88c0b3874f1082 0x1c400d82590432 0x210c13f81d280db) (w 0x96403683cd03ea 0x1c612c803e80db 0xfa083c28f020d 0x121213ac2590d46))))))) (q (q (q (q (q (q (w 0x9d43b880710326 0x2032038c2190446 0xd2416d82110372 0x3200dc03d0036) (w 0x1dcc20282e9061e 0x74a006c2190446 0x1c400d800d0fbe 0x69412c82190446)) (q (w 0x2124171401b80da 0x1c6098810f049a 0x1762108c0d50ccd 0x88c434427583c6) (w 0x96411183db0f62 0x69412c81d885b7 0x18e408341a58422 0x6c034829d0a32))) (q (q (w 0xf6c0d2803d00da 0x17b410880050176 0x6e038822305b6 0x16da036c36d06b9) (w 0x1c200dc0d10036 0x1b94434410781a2 0x88c20b8167034b 0xff4434430f8432)) (q (w 0x121c22f830f05da 0x127c11183810912 0x76c08a85ec861f 0xe40d28167038a) (w 0x12241f981070516 0xe0424384930766 0x84410c82db061e 0x69414e41078446)))) (q (q (q (w 0xe040838283034b 0x21a2083c2110446 0x41c10c877307fe 0xe241f8429d8446) (w 0xa7400683db061f 0x41c16d82590446 0x1d940368486820f 0x5841e682d080db)) (q (w 0x9641ed830f001a 0xa0410c81c7034a 0x88c108801b020e 0xc842d6400d85b6) (w 0x17640f1865e834b 0xa3c05d80b1034a 0x41c3e8800d071a 0x71c1e682db0036))) (q (q (w 0x9b40d242118036 0xe3410882af0162 0x6c08380bb001a 0x21e42eb400d85b6) (w 0x1a6430082e70a0e 0xc03841a58526 0x211c3b983ff034a 0x86400682ad0572)) (q (w 0x9fc140828f0176 0xb6c00d81c7020e 0x134045400d8446 0x34130401b800a) (w 0x1c642083cc809b 0x41e14f81cf0b6d 0x8640b381f5096d 0x1c4083827f079a))))) (q (q (q (q (w 0xf34159867080e3 0x1c6038825d0cb2 0x41e0b381f50529 0x77a0d2c2c1057a) (w 0x73e12e81a50cc2 0x73c0bc818b04b5 0x69442181670cc2 0x13e20c5c5f11006)) (q (w 0x4c40a8858d0202 0x1c42e983b90efa 0x85a0d2c18b0bfe 0x152c04d8361086e) (w 0x73e14d83b90696 0x7b418e853d040d 0xee404d81870bf6 0x26e10980fb0536))) (q (q (w 0x26a0c3c61f07bd 0x61c41b859f072a 0x17fc1dc80110426 0x26e03885d30b62) (w 0x26c3e181cf04c5 0x3ec2ff829b0496 0x4dc03885d30b62 0x26e0c581a50b62)) (q (w 0x4c417181fb0331 0x3ec3c482cc81f7 0x4de2db81310ff2 0x17ba0c3c77d0b6d) (w 0x66604d846900e6 0x97c3d2821b04b5 0x151426b86bb0176 0xd2423041a587a2)))) (q (q (q (w 0x40427c857b03f6 0x66404d81a5072e 0x6662db8137020e 0x37c2c781010a09) (w 0x1f440c3881102a2 0x62c08381990772 0x61e03885cd0b6e 0xb720ccc0710b99)) (q (w 0x17aa0d2c1ef0aae 0x10bc20585b9091a 0xf4c1e8833708ee 0x133c30085710a76) (w 0x73e23581ef0c42 0xd241a181530b31 0x14ec1e983d1072e 0x11ac0f786210c02))) (q (q (w 0x26c0d2805b039e 0x14ec100409b8316 0x8bc08e814f0c02 0x1c404d83b90fa2) (w 0xb8c0d2805b0316 0x4dc0c381ef0332 0xec407d409b8b6e 0x71c04d40fb8262)) (q (w 0xf4c19e85f8826f 0x11343e8814f891e 0x1f441e94187903a 0x61c0e0842f066e) (w 0x180429d84cf0ae2 0x200c07d828f0782 0x7bc16e81b303a6 0x16c3ca4187826e)))))) (q (q (q (q (w 0x18842d2418b8aae 0xf042ab805b0316 0x7bc03882dd01f6 0x86c1d040fb830e) (w 0x61e0bc885b028a 0x90410d882104cd 0x25612f87a5012a 0x4dc1c386eb05cd)) (q (w 0xe043b6418b812a 0x17ac1a180348333 0x4dc0cc818b0b96 0x2ec03881fd03f6) (w 0x26a038c131012a 0xb741228381090e 0x1c604a81c700e2 0xd240fe8381030d))) (q (q (w 0x1c60b1809500e2 0x91433b86e9026d 0xe9417182df0cea 0x41a038c1c700e2) (w 0x1c61e6807101f6 0x20b204ac2750849 0x15d204dc64d10a6 0x97207dc89f08ae)) (q (w 0x1fac2f6404d809a 0x4de22a8444820f 0x6a09dc13b05f1 0xe8c097401b82c2) (w 0x58e0a084f8825f 0x5cc130825307d9 0x564079418787fe 0x62e42b849c81e7)))) (q (q (q (w 0x1a6209dc13b0b35 0x66613d84fd0c9e 0x2ec0cc805d0b05 0x3d4192818104c2) (w 0x1b8c109815b023e 0x1c401780030156 0xbb4284805d8b6e 0x115c00180b70e5a)) (q (w 0x6e421781bf051e 0x8b411282cb0382 0x22740b086e302ca 0xdec22240ab80e2) (w 0xf400d419987b2 0x5940cc822c8037 0x2ac243889d02c2 0x52404c40ab8802))) (q (q (w 0x151426b82e70b32 0x1f440368243079e 0x16dc0178221001a 0xbac15a87510006) (w 0x2ac0b0889d009a 0x7040dc842f066e 0x3644e81610dc6 0x340e081b90859)) (w 0x195c18286e6801b 0x59400682b7045a 0x70444e81b902c2 0x1b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425561),(6,9187564020133684166829),(7,1990877),(8,76171477058537498595442720),(9,15975173128199684227086),(11,842269349196906635),(12,12765664863546524254214),(13,53199119357154349924098187),(15,86447051359340069157986336),(16,6174621713),(17,7121262966002171576466),(19,9150684072475115667643),(20,1288131758478589974),(22,2064477),(23,12281446447),(26,562993937846108182),(27,1121528813870252205),(29,73449143430113391803678854),(31,96768768655499),(34,111612913737874),(38,136901748514982),(44,544755278406032920444406988938),(46,313096335110128796500870607957836814188604),(48,1966161),(54,136905439731858),(56,1581239),(57,133602945179801),(61,138553901629564),(63,7969682573058819367055),(65,131951865233435),(67,41875144472763757057525538908229812372),(69,435805674616520401644369838214),(70,133605830910135),(72,128103306305670),(73,62871116281940435107168392),(74,13577668391508072071215),(75,96768768565387),(77,571984822184222738847559286939),(78,127242468005662085500534803),(79,9003105606937009897652),(81,102816619511955),(83,133605830877331),(84,133605830647955),(86,157232310435857),(87,8458230324886023307713366859161626),(88,12886179873),(89,1080949682677350433),(90,1121529912375271603),(97,1288131758478589966),(98,208915598835772),(99,1139541010403442861),(100,1491065),(102,100617059246215),(103,130869503854043088608698382),(105,61146921975063847792725458119500890152),(111,1135043455740772441),(114,133603213631638),(116,1139547611231821993),(117,534848131166699065170480726152),(120,100617193595030),(121,65289078511559944344567944),(123,106115422855328),(125,9187573055923462447249),(129,138548129538064),(130,183634548539406),(131,193530153369632),(132,12483526811),(133,1139547611231625394),(135,10201727009),(137,8486475166888049688710),(138,508963938671919136),(139,224306345377817),(140,11142914363599129722894),(141,166029410254886),(142,106114483200145),(151,9187433412444143427720),(153,105563586494497),(154,4464621016580431929376),(155,1139547611231699154),(157,684582881179598862),(159,96722588789153246367678496),(161,1135039612752101545),(162,1121515066753458342),(163,562998336295469085),(165,864793943195303969),(167,940940824627255037128740405280),(175,1819489987075645487),(177,6174228497),(181,8117436682278578372756),(191,116009215402132),(193,5368946702),(194,842269349196734603),(195,1121523315976364201),(196,157233853964305),(197,1139544860908806312),(200,869297544030847121),(202,1080969473349263407),(204,134156727927001),(205,1116994972370542650),(211,16644456598),(212,1067455378080784550),(213,85770296074299),(214,2031798),(221,1121523315305406631),(242,138550948364315),(249,1085495065290580110),(251,824254950418817166),(256,12987642871347265273888),(257,1094490720478617766),(259,23622950944),(260,7708093149182888012823166202634266),(263,1841985993033465862),(266,1040428282691068039),(277,842272097640358027),(280,12987624852550708854816),(281,1878134643665371195),(282,2031846),(284,1292666692107206715),(285,6899884020519922712710),(292,193521630511136),(294,12886147105),(295,138555109589116),(296,136904701657257),(298,9335174024610325127337),(307,16644980966),(308,1116998272919207993),(312,10470228001),(313,83571004416057),(314,105560699969583),(315,1094501715594895495),(318,127008761045127),(322,1663119),(324,1040455772025577647),(326,1139543211641249949),(328,131956831314032),(336,213856823623686),(337,190772851474464),(344,133604757184693),(353,1121523314097250473),(361,1085494517749383337),(368,131953878499355),(370,216059672625224),(379,4169450585156269498400),(381,102815948316811),(384,10470252679),(385,126457864577158),(387,128108541304966),(388,4612231004564196950045),(390,9335174016363987919017),(391,127008760971415),(392,136349106462736),(399,1771099123350495248398),(400,5905817622),(401,4575283473772280610860),(402,12483518599),(404,15906709713),(410,183623408033806),(416,14295900304),(418,85771571404816),(420,127005875372207),(422,16107839632),(433,85766269542459),(435,1292671638768943164),(436,133605831155925),(442,6863013053119621095596),(444,1135044011469701289),(455,136905372663977),(457,139101979648157),(467,193522435817504),(472,869290946961080477),(479,106115489980589),(485,134702188167317),(496,508957339119116313),(515,127005875159086),(519,1837524727892598790),(522,9335174030107950293146),(525,7121253956603356496011),(528,37783212016548400826384464),(532,16308953235),(538,9335174029560409325768),(540,1121528814205984944),(551,515041091275998237371667669128),(552,106114617417881),(557,139104530112690),(561,1139545409590984885),(562,563013731001794592),(570,6936818045460759527558),(572,4612231004564197179424),(575,10200997911),(586,1572897),(592,213856219643910),(593,9150666051479267909830),(594,1878134643665412155),(595,220457719136328),(596,224851335921670),(598,3449143),(600,1292559484488826894),(604,139102986346675),(605,15791237168294584082458),(606,3350797),(607,3481873),(608,3547409),(609,76171514199765414411894955),(610,6862891425685662310458),(611,126456320933946),(612,1139547611231649980),(613,3547421),(614,3023135),(618,213310893555784),(619,3547423),(620,3187043),(621,136352328237120),(622,3187015),(623,126456723587136),(624,3186987),(626,222656742391880),(627,8965680605514351116320),(628,9150148061095256358944),(629,3481903),(631,3547439),(632,14564122790),(634,157786093256736),(635,173179256045600),(637,3416379),(639,14161469587),(641,3350845),(642,5905793041),(647,3547457),(651,100617059221639),(656,179775788908616),(657,157233317150746),(658,3383631),(659,3481935),(661,139103053611165),(665,3383643),(666,2842911),(673,133605831123122),(678,132506655146185),(679,4132561611054912176172),(682,837765749099577482),(683,103915594293390),(684,76171477315273469722001586),(687,3416435),(689,69822329064270008021229734),(693,134702725242923),(696,3416445),(697,12282159242),(698,136905574195431),(700,396360752640032782),(730,14832836817),(732,1067480117562171565),(756,16644882614),(768,3383583),(769,2398346971950310670350),(772,1292568830941724704),(773,14564294809),(775,193519952724033),(781,131951865233501),(784,157234122457102),(785,157234525331470),(786,1094477525801844870),(788,166578159304718),(791,19647258443766438262210586),(792,16712007833),(795,3514721),(797,1139547611231740073),(800,102814874558598),(802,9298028310144358809756),(804,1040432131049119914),(805,19647258394225192422604814),(807,3514655),(808,16712106137),(811,139104933011672),(812,106115422896301),(814,103366643826827),(817,1139547611231699122),(818,792729752087707782),(820,1040432131049119886),(821,3416411),(823,360326455244308494),(825,1085494517078286505),(829,1134992872366907451),(831,116560246309013),(833,9150670557827942449320),(836,3481969),(839,1135039612819210412),(844,157233317150742),(845,1139544860908855477),(848,1139544862251253964),(851,106115422855322),(853,792729753094414482),(855,1094498968359362743),(860,1121528813870252208),(861,157234122457110),(864,73448995856160252103032966),(865,8523206506205483950226),(866,8892375597952793968813),(869,396360749821411342),(873,202317723697256),(874,837770148085809267),(875,106114214731921),(880,1884342),(882,136904701575337),(883,1139547611231781084),(885,1121529911972389045),(887,9298276039463033012434),(891,157232310468625),(894,846779546565230738),(899,1139540462862213293),(902,136904701657289),(904,139104530219221),(905,127005875314838),(908,9150666051479267508390),(910,414375148330893334),(912,10268893322),(913,133603213631654),(917,16712106073),(918,132505379938449),(919,16711885004),(921,136905372786904),(926,842273747780214938),(930,136905506881717),(931,1139544862049927341),(933,1121529911972421813),(935,106115422879917),(942,136905506963669),(943,1491059),(950,139104932790453),(951,1139547609687883957),(953,1135044011537268916),(957,4612046342135665262624),(959,11806208973589042167833),(963,1044962122311000233),(966,8117414157133615882380),(968,1040428282691272873),(970,157232310493198),(973,9298023808193931911324),(974,98416425255046),(975,8966135548799832473746),(976,130304208887976),(977,16712106188),(978,127005875363990),(980,8523413684433464967302),(986,130304812941480),(988,1859699),(992,12886081569),(998,846779546095444141),(999,102816283992218),(1000,16912711773),(1001,1116978479696125980),(1002,810745251451174928),(1003,98967926169768),(1006,788210208870621318),(1007,1085466478122492072),(1012,130303873360038),(1013,193521630543904),(1016,139101174456496),(1017,1139544860908757149),(1021,134704335896755),(1023,1103497919666249878),(1024,792729753094332555),(1028,8523233527801570246794),(1029,1022416083205062823),(1031,106114953126033),(1032,106115020071065),(1039,788225054022451334),(1042,100617059360870),(1043,136904768463029),(1044,1121523862846480534),(1051,12282380441),(1056,106115422871725),(1058,1841985993033531402),(1059,6899906535768945041562),(1065,842270998598623371),(1069,127005875388591),(1072,136905372786839),(1074,100617059377302),(1075,1884275),(1081,2031731),(1086,216198623187435542),(1088,36271648864101102483046444),(1091,202317723664432),(1093,138555109081181),(1097,130304678666394),(1101,1425423),(1102,1121528813870096557),(1103,1121528812594897041),(1105,1179729),(1108,128105386942614),(1110,1121528812326428817),(1111,842269349196734606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968016,get4 s1968016 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968016 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x10b4240889d0331 0x112a04cc1c10372 0x1ffa055c38b04b2 0xf6424380ab070e) (w 0x5dc44e80990606 0x3421781b303a6 0x8ea04cc1b90382 0x5dc04c82230146)) (q (w 0x340dc81b303a6 0x17cc0168208801b 0x4ac26784fb0ae2 0x1f0403381010133) (w 0x2ae3e881068147 0x188432785730975 0xbc2e6867b0202 0x17cc43084e8820f))) (q (q (w 0x26432783d90976 0x173433d81010c42 0x16dc01780b10fa2 0x9cc2f8409980e2) (w 0x12ec16a83810cae 0x141c0a4c363005e 0x40431086010c9e 0x1c401780b10b9a)) (q (w 0x2aa04cc5b70132 0x141c29d80990292 0x40431086010c9e 0x2c42db802f0b9a) (w 0x6ac119409980e2 0x2ae31084cf0be6 0x17020a4c2710b9a 0x4420ccc32108fe)))) (q (q (q (w 0x1764152814701b6 0x1c407c83210b36 0xf442a284cb0332 0xac40b340db84e2) (w 0x16dc0fb83510382 0x16241d786e70992 0x17cc02d806700be 0x151426b879501f2)) (q (w 0x9c4007853b0a66 0x9c41e880db0332 0x116c17640db8b56 0x6a401f84110c4a) (w 0x10b40a182f305ea 0xfec0fc867302de 0xebc29a812a8223 0xa5c11c8622828f))) (q (q (w 0x4c409081328333 0x6963ae82348267 0x1c4c01f87df0e31 0x29c06881790016) (w 0x694001827d0eba 0x155403f806e8353 0x11e433d84c48357 0x1f4400885d9049e)) (q (w 0x3b40188131029a 0x2940d5816f01de 0x9f40d4879f0012 0x84c1b482e90006) (w 0x11141bb875d0a86 0x460d2871106b2 0x49a0d4c75d0359 0x42608681090072))))) (q (q (q (q (w 0x6ae2db80670131 0x71e0bc830f0f49 0x13a2043c0870241 0x17cc01785cd052e) (w 0x1d740e3824d0b6e 0x6a400881a50e22 0x6b2008c711005a 0x443ae81a580e2)) (q (w 0x6a611181ac8023 0x462a180110eba 0x5bc3c381930075 0xbcc251838a8077) (w 0x3c35082ed0882 0x1114240838a82df 0x73c1bd80b4839f 0x89c11180d707d2))) (q (q (w 0x1f4413a8114816b 0x35e13885b70bda 0x1d3c16f880f02a9 0xf9400b80d70556) (w 0x4dc24483f307ee 0x8ac05a837f070a 0x6a412881670c4a 0x2d601880ea802f)) (q (w 0x6141e5803101e5 0x59c00188410456 0x1c3411384450016 0xc600b82510746) (w 0x8ac0c2867f0169 0xc41c386251082 0x94438683a302ce 0xc600b80030022)))) (q (q (q (w 0xadc24f81bd0f99 0x19fc0ac817f0dde 0x3c11581851082 0x18940b380030022) (w 0xc01d8031002e 0x8c2ec4017802e 0x76c256825704ca 0x84c34c887d09a2)) (q (w 0x89c11180c1027a 0x88c2e083f102d2 0xbd41f881750b36 0x5c13e80030b6e) (w 0x17b415183ae802f 0x1f3c07a802d092a 0xfa433183f70cb2 0x8e2258351070a))) (q (q (w 0xc615b80c7093d 0x59c018802308cd 0xe141f483f1031e 0x3c00b844b088e) (w 0xd3419740178022 0xe435581f1037a 0x11408687a90342 0x1dec2c74023864a)) (q (w 0x8201cc5830b0a 0x1f044518039005a 0x106c0ea81db03e2 0x1082010c3150082) (w 0x228c0f282e1005a 0x1a2436985ec8077 0x1f0401d812b09a6 0xcbc20581c105ba)))))) (q (q (q (q (q (w 0x16c0e88069069a 0x1443d48021008e 0x63c0b383f3000a 0x462010c3f107d2) (w 0x51a01dc10f0c52 0x47c1384041805a 0xec02a80410262 0xee33183f700ce)) (q (w 0xec020c1010b99 0x1b0c010800a8077 0x8c331844d04fa 0xbb41c3844704be) (w 0x59c1fb80110e1a 0xe141f883e9031e 0x3c00b844b06b6 0x16dc05b803a8043))) (q (q (w 0x5a41a880210006 0xbb41c3825f0046 0x59c1fb80110e1a 0xe141f883e9031e) (w 0x3c00b844b06b6 0x841c381a68043 0x23c0ad40218896 0x6ac0928127007a)) (q (w 0x3c0de81c30652 0x6aa011c0710006 0x12c4095403b8006 0x4c40e281db00ce) (w 0x49409380f50086 0x13c2db800f0046 0x28c2c140238076 0x7842f6842f0e5a)))) (q (q (q (w 0x11e033864b03c6 0x4c4087801b010d 0x6e40e080470037 0x5a401d8023051e) (w 0x4405b8091005e 0x5cc0b3817d0016 0xfc40bc80030b6e 0xfa41ad822900e2)) (q (w 0x3c00b8021070a 0x8c3a384988047 0x8a41f8817302ce 0x3c1ad83850ff6) (w 0x5ba011c021002e 0x104c20b871904b2 0x192401d404782c2 0x127c16381b30372))) (q (q (w 0xee0078455008e 0x11e1f8838904c1 0xfa2028c37f0375 0x9640288069839e) (w 0x5cc023408f808e 0x23c233803b02ce 0x111401080170022 0x11540d6403b8046)) (q (w 0x11e01184450076 0x155c15f805b0291 0x173427b8278811f 0x173433d85d88147) (w 0x47c09987d10146 0x2040cb81b305be 0x1fc19781d3066e 0x1554037805503e2))))) (q (q (q (q (w 0x15618d800f0fd2 0x7a03fc0670291 0x149426b8553012a 0xcdc03383330a52) (w 0x56c09881b90126 0x15c08f816b024a 0x16dc03a803300fe 0xfdc00780550006)) (q (w 0xdfc02883eb07e6 0x59c176806905de 0x11c37782510e1a 0x2405480a1014a) (w 0x8c01d879f000e 0x4400b80210426 0x4c4171824c802f 0x173c0cc85da8043))) (q (q (w 0x63427840238bf2 0x1a3a019c379071e 0x1bbc1c380f11152 0x221a019c1610066) (w 0x1a24033802303c6 0xfcc01dc69909a6 0x1bbc01784890042 0x3441c083870b6e)) (q (w 0x1c8c13083750176 0x44019816100e2 0x2c025815a8043 0x4ac07a8121024a) (w 0x11e0e584ed0c9e 0x14609881090265 0x26401181e3008d 0x3c164805100ce)))) (q (q (q (w 0x1c42db802f0006 0x5b400180b7011a 0x584053816902e2 0x1aba019c0110066) (w 0x64c01040478406 0xe041c386ef0912 0xcc13080330022 0x19c04381068043)) (q (w 0x1c400787c102b6 0xf601e810c8067 0x227c2db803b005d 0x10c01e815b03b2) (w 0x1440928127021a 0x43402c403b80e2 0x14c027805702b6 0x180c0f180228087))) (q (q (w 0x113c017801b00b6 0xc2c2db805d0f3a 0x6e40d9840503a6 0x10c01d828f001a) (w 0x11c0388017001e 0x59c05380b70176 0x122404883f30042 0xe1c37783810896)) (q (w 0x98406a80d10022 0x15540d081d8801b 0x340d5814900b6 0x11c13080d102ce) (w 0xe1c225400d8042 0x3412f801b84b2 0x40433d862e8077 0x7542e681db0bb2))))))) (q (q (q (q (q (q (w 0x226c0388177103e 0x16c01d821302ce 0x3401080a70292 0x44a01dc0710162) (w 0xe8c31883130882 0x44233812f106e 0xc0bb801b002e 0x1b044004047801a)) (q (w 0x3b40778159010a 0x111c222800b06f6 0xec0018177008e 0x29c03880110172) (w 0xee006801b0042 0x11e2e681990bb1 0x194411a404f8be6 0xc1c1c54051802e))) (q (q (w 0x20dc1d186310882 0xc0bb805108ce 0x3400d80170022 0x21c01e855680a3) (w 0x684086403d824e 0x7c42ab81d5024a 0xf40ad87dd0086 0xf6038804302ee)) (q (w 0x19c01181e30c95 0x21c14781310047 0xc94019889f024a 0x16dc0c0802f000a) (w 0x3c0b38043007a 0x5a40108071002e 0x14405b803b001a 0x8a002c0a70022)))) (q (q (q (w 0xa3c0dc81c10d06 0x6040178325024a 0x1c4021803d0b6e 0x14126816702d2) (w 0x3c01d8051016e 0x1c405380170022 0x6c072800d0042 0x1600b86e1001a)) (q (w 0x53a006c0170dc1 0x133c30085710a76 0x74c0d982dc8023 0x1ba00dc00303de) (w 0x43a003c0070012 0x11542f440098006 0x5c11a4021813e 0xc06888648047))) (q (q (w 0x4dc1bd830c8067 0x1b9a011c0050046 0x8c11a84c90f6a 0x840078017000a) (w 0x121a010c005002e 0x1422a813706f6 0x8400b8026800b 0x97c0064005800a)) (q (w 0x161c380050882 0x1401086af0019 0x1f540168162800b 0x10fc0c581670f9a) (w 0xa2c07a800f000a 0x14ec01683d2801b 0x228c00bc12b0c02 0x5a010c067021e))))) (q (q (q (q (w 0x93200bc06700c2 0x8400b81310322 0xc2db83d90aea 0xa2c07a81a9001a) (w 0x1421f818b02ce 0x10e40d6400d801e 0x7c01687ea802f 0x25200fc64f0c6e)) (q (w 0x17b41f9833d0d4e 0x156c0e6816907de 0x7e033801f09da 0x4c41268191021d) (w 0x16dc17a8017003e 0x68c00583d90006 0x67c0db82830fae 0x89c0b3800d032e))) (q (q (w 0x1421f818b0446 0x1cac06d400d801e 0x863e881ad003f 0xcbc30584830359) (w 0xf8c0058185069a 0x155c0e98285003a 0x88c11380210006 0x7040df879b04fe)) (q (w 0xad4007843f0316 0xf640b3800d0556 0x88c1ec8017000a 0x10fc0c581c10f36) (w 0x3415582b5001e 0x148a006c00502ce 0x65418f40178022 0x6d43eb808b00ce)))) (q (q (q (w 0x19741438075032e 0x7c2268017051e 0x3d400185b702ae 0xc0400780310fa2) (w 0x5e0b3800d0f9e 0x112422680110255 0xa3c2ab835b00b6 0x67c42982870016)) (q (w 0xc43e880f5002e 0x343e78301001e 0x1b14244400b82ce 0x3ec14383410fae) (w 0x4644e83f7006e 0x2ec19b802d0e39 0x115c176838b065e 0x122424383fd087a))) (q (q (w 0x46a00bc3d9001e 0xfbc2a2816909de 0x112419b848107aa 0xe34397837b065e) (w 0x6dc0da85b7002e 0xa1c17a8197033e 0xbec15a86410636 0x1f3c07a80110016)) (q (w 0x3c0b3800d0062 0x3432c800507b2 0x1ac457400b82ce 0x52c12687c10006) (w 0x463e7813101ee 0x34008800b0359 0xc243e9400b82ce 0xcdc2f680370be2)))))) (q (q (q (q (q (w 0x17cc1e987eb07a2 0x19c09586010a76 0xc2db802f0fa2 0x9dc32080b10136) (w 0x1f3c07a800b00e2 0x3c0b3800d0062 0xefa005c00507b2 0x360b3800b011e)) (q (w 0xe8c00d83e30911 0x140b383d9034a 0xdec1ce85588023 0x36008800c802f) (w 0x462c4804102c5 0x474055401b805a 0x173401680670022 0x2c0b3800d0b6e))) (q (q (w 0x4741d88008801b 0x2c32240098262 0x59c00681310012 0x127c0de82dc8013) (w 0x59c00780090582 0x13240e086e68013 0x760b381ad001b 0x17c0234021801e)) (q (w 0x17cc3e088a30072 0x1732011c1db03e2 0xf4c29e85d9094a 0x48a013c5f30772) (w 0x534029878d0cca 0xcdc21780608063 0xc2013c023004e 0xc63e080b1042a)))) (q (q (q (w 0x32c1c583a30359 0x5ec1f387dd06b6 0x8c01880270fd2 0xe600183d9001e) (w 0x30c2e6867b06cd 0x6b201dc7d10bb2 0x49409180e70912 0xe400386ab0076)) (q (w 0x1fa40ea83e300b6 0x9c20587a10386 0x8c1ec800f0062 0x2c00480030042) (w 0x13a011c00502ce 0x84011855700b6 0xc004800b02ce 0x8e005801a8043))) (q (q (w 0x9e004800b009d 0x166c2e080c10069 0x17cc2f685cd067a 0x16c0eb83e303e6) (w 0xf640058021004e 0x14011816703e2 0x17cc03380468047 0x2c01185b7004f)) (q (w 0x740048021049a 0x16e4383401d801e 0x4d401740218692 0x6ac14685ed067a) (w 0x9341ec80210b6e 0x3c00685f1001e 0x19c33485b6801b 0x139c0cc81db00b6))))) (q (q (q (q (w 0x9342f985cd0bb2 0xa006c00d07b2 0x341ec80d10f4a 0x59c0058009003a) (w 0x1c4c1ec4009800a 0x17b2005c009000a 0x1274205828f05ee 0x10fc01780270932)) (q (w 0xfc12e87230b6e 0x15cc1f783fb0326 0x5cc126800b0712 0xf64004800f0066) (w 0xdfc244400b800a 0x6b2006c3ff0586 0xf64004800d0016 0x78c09d401d800a))) (q (q (w 0x16dc2f685d90b82 0x19c005801d0006 0x136a00ec01d0b6e 0x8042a2850f05b2) (w 0xfbc1bf873304d2 0x50c0ed818d0416 0x6b2010c24d07f6 0x2c004801d01d2)) (q (w 0x444001800b0042 0x2400283d9003a 0xe2c1ac80b88017 0x5c17a802b01de) (w 0x1c8413f806f000e 0x1e44006803f03ae 0x58416783d91016 0xb7400284510dae)))) (q (q (q (w 0x24005800303ea 0xf644058562800f 0x7d400387f102c2 0x2c00480050006) (w 0xf6431d81ac800f 0x2c0388009000a 0xb741478464801b 0xdfc22683ef031a)) (q (w 0xffc3728485071a 0xf6403885f3035a 0x3400580050012 0x1409e859a800b) (w 0x42c3b64005800e 0x1e002800f0972 0xc842c781510b65 0xb7c0f280c10a0a))) (q (q (w 0xe8c158874b0b42 0x1d142e4838d06f6 0x93a004c005000e 0x1400780090d36) (w 0x116422e824e8013 0x30a004c0050012 0x13bc26b81c90ad6 0x1f4403382310a8a)) (q (w 0x7ec0a8820d0b6e 0xb740ed82df0262 0x17c0c1400b848a 0x54c2d8858d1146) (w 0x622006c2df1022 0x8042c6854509ae 0x342cf800b002f 0xb7c09880c90b8e)))))))) (q (q (q (q (q (q (q (w 0x122c0028459048a 0x4f400b400b8012 0xf842fb400d8b3e 0x5e0fd820d0b6e) (w 0xaec01482390ba5 0x5c16e828f0552 0x167c09e80c1001a 0x32424585c71116)) (q (w 0x7c0a88010801b 0xac416f874b0772 0x2c006874506f6 0x6b2004c0050012) (w 0x2c004800d8ca2 0x2e22c81ac8013 0x116400f8005001a 0x6b400387d1000a))) (q (q (w 0x3622e87f2800f 0x3410e8009004d 0x460078005000e 0x5e2ec84e70b99) (w 0x172423687a30bfd 0x22420c832f002e 0x25c02281db03fe 0x6c0258127024a)) (q (w 0x3c003800d02ca 0x87c11e823f043a 0x442db80050482 0x13c02d88090012) (w 0x8740078007001a 0x2400885b7043e 0x129429e4011800a 0x1ec26f83a7098e)))) (q (q (q (w 0x442f48487071a 0x3c003800d0012 0x26002821d0482 0x22006c1090241) (w 0x8f410f800d0262 0x1c002821d047e 0x121c0d64007801e 0x2c003844906f6)) (q (w 0xe1c12f4007800a 0x2600380050436 0x342a284d70051 0x2e126815b0402) (w 0x66c06f80f9015d 0x180429d83d10fa6 0x363e88029099e 0x12341af82990a9d))) (q (q (w 0x107c1d780c5040e 0x8c417e819b01be 0x15c4335871d07a2 0x4a4300853b099e) (w 0x12c09280f5005a 0x2ec2b9800b001a 0x1174214825f0dfa 0x1124375844d048e)) (q (w 0x1cc12680090562 0x1400380710436 0x4042d24005801e 0x5cc026400781f2) (w 0x2e03885d88013 0x11c4002c0050bdd 0x3e1078116801b 0x2b2008c3f70985))))) (q (q (q (q (w 0xedc26a40178272 0x1cbc3b6401b876a 0x7e00585bc803b 0x8619f84f50159) (w 0x1dca011c43304cd 0x10cc03640278866 0xae038875e8053 0x127c24e841108c5)) (q (w 0xbe0788166805b 0x4aa006c00d003d 0x211200fc06301fe 0xffc0134031817a) (w 0xd6304812a8067 0x82c0b388270edd 0xe601b86b907ee 0x16dc45781f702cd))) (q (q (w 0xf4201dc05b00ce 0x8201ec61b0166 0xedc08b40218282 0x1282020c60f07a6) (w 0x72021c01b00c6 0x76162876f0786 0x92411b82ff1101 0x141c29d82d705b2)) (q (w 0x1ee43868434808b 0x6c40dc828a808f 0xb14295802c8097 0x13e3dc8004805b) (w 0x14636a83810289 0x22b4029c01d02cd 0xe601c85a9051a 0x1401687b90a99)))) (q (q (q (w 0x59c10582d2805b 0x16c4011828d005a 0x14234846f0072 0x22b441481668047) (w 0x17fc1fb803710c2 0x11a423780230bd6 0xe4c0234023800a 0x2412a4039800a)) (q (w 0x17e401c80530013 0x11a42fb8291007a 0xb40b3403d800a 0x40c2c3828d0012) (w 0xf40118311068a 0xf441d383b30776 0x8e002846f01b2 0xdc4308829005d))) (q (q (w 0x62016c6b907ee 0x4a403280bd0086 0x19400c402f8256 0xde07c87950033) (w 0x21ca00cc0190255 0x103a01ec005005a 0x4b408280bf0062 0x3d4170873d0076)) (q (w 0xee002801f08de 0x20a017c33b005d 0x162c017803b8076 0x14942998867007a) (w 0x8c2a2853b09ae 0x8e00283370676 0x4a403380bb080d 0xf542a284d70d96)))))) (q (q (q (q (q (w 0x1cb41cd8732805f 0xca021c5f1005a 0x105400840338012 0xcc0b388470096) (w 0x10c18885830e7a 0x11bc07a81010bc6 0x178a008c00508d2 0x142378011005e)) (q (w 0x81444984388087 0x2184414803302ce 0x3e400385b107ee 0x219c234802f01ea) (w 0x17b40218589000a 0x3e401740078046 0xa3c23a4023867a 0x4fc39e822b02fa))) (q (q (w 0x17c42e6818707e2 0x11a419982ef0f72 0xcf4038800d000a 0x151429d85250a1e) (w 0xce08080f50492 0x19c2db804f038d 0x16ac19e802f0066 0x11bc00385e30046)) (q (w 0x37403e4007800a 0x784203402385b2 0x130401080bb0046 0x178c2a283ad0a1e) (w 0x17c28283d50af2 0x142378007067e 0x1ba003c071001a 0x5e40eb803f0a2e)))) (q (q (q (w 0x7842f180bb0b6e 0x135c067801703b6 0x1c4006800508de 0x12200bc05f00ee) (w 0x12fc03e807903ce 0x1bdc17884d3004a 0x13541d684bd09ba 0x81c1e980410632)) (q (w 0x14a42a283350666 0x5c19f805f0306 0x34002846f067e 0x1c1ca839100e2) (w 0x2fc1db800e802f 0xbc418b85208043 0x14ec29283330662 0x4b405f802107a6))) (q (q (w 0xe541c884d7003e 0xc8c369401f867a 0x860f581e907ea 0x109421181af0089) (w 0x1804283802105ae 0xee41d685490256 0xcc410383d305ca 0x7c29485450aba)) (q (w 0x7e19e83950722 0x862ae83230845 0x9ac07086bb054d 0x143c26b82d705b2) (w 0x133409440218042 0x12a41fa80fd084a 0x1524010815d0062 0xedc08b82e50a06))))) (q (q (q (q (w 0xe541c883b90776 0x7c0328063067a 0x9ac13780d28043 0x143c34482d705b2) (w 0x841e985450a7e 0x75a010c33d072a 0x16dc01081db104a 0x11bc00f805b00ce)) (q (w 0x84c04e401f88d2 0x76c16c80e310b6 0x141c2f1817903ae 0x4a41aa84d10c02) (w 0x18c2db800f0942 0x6c1db805b00ce 0xa82007c66f072a 0x1374178800f01fe))) (q (q (w 0x10ea007c3950036 0x9ac42d84530426 0x860e580350b6e 0x8e00287b90511) (w 0x7340af877f0339 0x8401185b703ba 0xeac1d683d70bc6 0xccc19882ef002a)) (q (w 0x157c27585270a0e 0x4b426784d30c02 0x3c0008065017e 0x1c4006846908de) (w 0x136427283b9000a 0x129c2b0801b09c2 0x1c1c88395076e 0x135c01d858a8003)))) (q (q (q (w 0x3e29d85250a8a 0xdc00780110b55 0x7c00b83950032 0x14038800d000e) (w 0x14ec299854509ae 0x17b2000c00107a6 0x44338337007a 0x1c038800d003e)) (q (w 0x6002875f000a 0x104c24f85b50e65 0xfdc4148167113a 0x142003c02d10c2) (w 0x140bc87a5009a 0x9a007c003001b 0x1443083f71052 0x1fac00985448023))) (q (q (w 0xee4008859d03c6 0x4007800b0916 0x4600685b700ce 0xf4c0b383b30071) (w 0x4c2c88545003a 0x107c19e81e30306 0x1672009c0670002 0x16840048013000e)) (q (w 0x2c00685b70022 0xa2003c001001e 0xe8c183838b09fe 0xc06880cd0c62) (w 0x400280070b36 0x443980048003 0x600284710b82 0x4002802b0929))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h59 h92 h95 h107 h111 h117 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u39 := (R (R (R Z4109 u53 53) u103 103) u117 117)
  have u45 := (R (R (R Z4128 u53 53) u109 109) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have good : Claims4 f s1968016 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1222,Z2690,(R u1 Z8 1)⟩,⟨Z388,Z1479,Z3111,Z388⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 Z1814 34),Z3602,(R u45 (R u15 Z634 15) 45)⟩,⟨(R Z966 u81 81),(R u111 (R u107 Z2203 107) 111),Z3901,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1273,(R (R Z2880 u55 55) u64 64),(R u65 Z128 65)⟩,⟨(R u65 Z440 65),Z1514,Z3317,(R u65 Z440 65)⟩,⟨Z720,(R u34 Z1918 34),Z3644,Z720⟩,⟨Z1052,(R u107 Z2258 107),Z3939,Z1052⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1323 82),Z2948,(R u65 Z233 65)⟩,⟨(R u15 Z518 15),Z1541,Z3399,(R u15 Z518 15)⟩,⟨(R u48 (R u15 Z786 15) 48),(R u39 Z2021 39),Z3762,(R u48 (R u15 Z786 15) 48)⟩,⟨(R u82 Z1120 82),Z2374,(R (R Z4045 u53 53) u117 117),(R u82 Z1120 82)⟩⟩,⟨⟨(R u39 Z310 39),(R (R (R Z1392 u92 92) u95 95) u123 123),Z3004,(R u39 Z310 39)⟩,⟨Z575,(R (R Z1656 u95 95) u128 128),Z3495,Z575⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),Z3847,(R u82 Z906 82)⟩,⟨Z1190,Z2623,Z4078,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1226,(R Z2699 u114 114),(R u65 Z28 65)⟩,⟨Z399,(R (R Z1496 u95 95) u125 125),(R (R (R Z3122 u92 92) u123 123) u128 128),Z399⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1836 98),Z3615,(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z981 18),(R u111 (R u107 Z2214 107) 111),(R (R Z3913 u53 53) u117 117),(R u18 Z981 18)⟩⟩,⟨⟨Z172,(R Z1282 u81 81),Z2898,Z172⟩,⟨(R u65 Z449 65),Z1527,Z3327,(R u65 Z449 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1943 98),Z3688,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R (R Z1074 u81 81) u117 117),(R Z2275 u112 112),Z3955,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨(R Z272 u2 2),(R Z1337 u92 92),(R (R Z2961 u123 123) u125 125),(R Z272 u2 2)⟩,⟨Z541,Z1548,Z3456,Z541⟩,⟨(R u48 Z796 48),(R (R Z2058 u103 103) u112 112),Z3794,(R u48 Z796 48)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2378 u109 109) u112 112),Z4049,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z329,Z1404,(R u63 (R u59 Z3019 59) 63),Z329⟩,⟨(R Z612 u92 92),(R u98 Z1736 98),Z3538,(R Z612 u92 92)⟩,⟨Z917,(R u98 Z2145 98),Z3861,Z917⟩,⟨Z1197,(R (R Z2641 u119 119) u123 123),Z4156,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1234,Z2793,(R u1 Z99 1)⟩,⟨Z403,Z1501,(R (R Z3201 u61 61) u64 64),Z403⟩,⟨Z694,(R u98 Z1840 98),Z3620,Z694⟩,⟨(R u82 Z1008 82),(R u48 Z2236 48),Z3918,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1290 18),(R (R Z2910 u119 119) u128 128),(R Z190 u66 66)⟩,⟨Z486,Z1532,Z3337,Z486⟩,⟨Z777,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3729,Z777⟩,⟨(R u82 Z1103 82),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3959,(R u82 Z1103 82)⟩⟩,⟨⟨Z283,(R u59 Z1350 59),(R Z2989 u50 50),Z283⟩,⟨(R u107 Z548 107),Z1552,Z3463,(R u107 Z548 107)⟩,⟨Z817,Z2064,Z3823,Z817⟩,⟨Z1161,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z4062,Z1161⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1412,(R u63 (R u59 Z3031 59) 63),(R (R Z350 u79 79) u103 103)⟩,⟨(R Z616 u92 92),(R (R Z1770 u33 33) u43 43),Z3553,(R Z616 u92 92)⟩,⟨Z951,(R u98 Z2157 98),Z3874,Z951⟩,⟨Z1211,(R (R Z2646 u119 119) u123 123),(R (R Z4160 u53 53) u117 117),Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1262,(R (R Z2801 u114 114) u117 117),(R u65 Z118 65)⟩,⟨(R u1 Z421 1),Z1509,(R (R Z3224 u125 125) u128 128),(R u1 Z421 1)⟩,⟨Z709,(R u45 (R u39 Z1867 39) 45),Z3637,Z709⟩,⟨Z1025,(R Z2247 u43 43),Z3934,Z1025⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1303 18),(R u59 Z2928 59),(R u65 Z225 65)⟩,⟨(R Z510 u66 66),Z1536,Z3355,(R Z510 u66 66)⟩,⟨(R u15 Z782 15),(R u48 (R u39 Z2013 39) 48),Z3756,(R u15 Z782 15)⟩,⟨(R u82 Z1113 82),(R u48 (R u45 Z2332 45) 48),Z4030,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1381,Z2995,(R Z296 u66 66)⟩,⟨Z565,(R (R Z1631 u31 31) u64 64),Z3488,Z565⟩,⟨(R (R Z827 u79 79) u112 112),(R u107 Z2093 107),Z3830,(R (R Z827 u79 79) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R (R Z4074 u53 53) u117 117),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z375,(R (R Z1469 u31 31) u61 61),(R u59 Z3075 59),Z375⟩,⟨(R u45 (R u15 Z622 15) 45),Z1799,Z3589,(R u45 (R u15 Z622 15) 45)⟩,⟨Z961,Z2166,Z3881,Z961⟩,⟨Z1215,Z2679,Z4164,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1223,Z2691,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z394,Z1490,(R (R Z3118 u123 123) u128 128),Z394⟩,⟨Z650,(R u98 Z1826 98),Z3604,Z650⟩,⟨Z970,(R u107 Z2205 107),Z3902,Z970⟩⟩,⟨⟨(R u65 Z130 65),Z1274,(R (R Z2883 u55 55) u64 64),(R u65 Z130 65)⟩,⟨(R u65 Z443 65),Z1515,Z3318,(R u65 Z443 65)⟩,⟨Z721,(R u34 Z1922 34),Z3651,Z721⟩,⟨Z1057,(R u107 Z2259 107),Z3944,Z1057⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),Z2958,(R u65 Z237 65)⟩,⟨(R u15 Z524 15),Z1542,Z3405,(R u15 Z524 15)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u48 Z2031 48),Z3763,(R u48 (R u15 Z787 15) 48)⟩,⟨(R u82 Z1121 82),Z2375,Z4046,(R u82 Z1121 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1393 u95 95) u123 123),Z3010,(R u39 (R u15 Z315 15) 39)⟩,⟨Z581,(R (R (R Z1657 u92 92) u95 95) u128 128),Z3496,Z581⟩,⟨(R u82 Z907 82),(R u34 Z2128 34),Z3848,(R u82 Z907 82)⟩,⟨Z1191,Z2624,(R (R Z4153 u53 53) u117 117),Z1191⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1227,Z2753,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z400,(R (R Z1497 u95 95) u125 125),Z3177,Z400⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1837 98),Z3617,(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z985 18),(R (R u107 Z2220 107) u123 123),Z3914,(R u18 Z985 18)⟩⟩,⟨⟨Z175,(R Z1285 u81 81),(R (R Z2906 u119 119) u128 128),Z175⟩,⟨(R u65 Z450 65),Z1528,Z3328,(R u65 Z450 65)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1948 98),Z3697,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),(R u45 Z2281 45),(R (R Z3956 u53 53) u117 117),(R u18 Z1077 18)⟩⟩,⟨⟨Z275,Z1341,(R (R Z2964 u123 123) u125 125),Z275⟩,⟨(R u107 Z542 107),Z1549,Z3458,(R u107 Z542 107)⟩,⟨(R u48 Z797 48),(R (R Z2059 u103 103) u112 112),Z3800,(R u48 Z797 48)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2379 u109 109) u112 112),Z4059,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z332,Z1406,(R u63 (R u59 Z3023 59) 63),Z332⟩,⟨Z613,(R u98 Z1739 98),Z3540,Z613⟩,⟨Z936,(R u98 Z2148 98),Z3866,Z936⟩,⟨Z1200,(R (R Z2642 u119 119) u123 123),Z4157,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,Z2794,(R u1 Z102 1)⟩,⟨Z404,Z1502,Z3220,Z404⟩,⟨Z695,(R u98 Z1841 98),Z3632,Z695⟩,⟨(R u82 Z1009 82),(R u48 Z2240 48),Z3923,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1296 18),Z2912,(R Z191 u66 66)⟩,⟨Z497,Z1533,Z3339,Z497⟩,⟨(R u15 Z778 15),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3733,(R u15 Z778 15)⟩,⟨(R u82 Z1107 82),Z2329,Z3960,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,(R u59 Z1351 59),(R Z2991 u50 50),Z287⟩,⟨(R u107 Z554 107),Z1606,Z3464,(R u107 Z554 107)⟩,⟨Z820,(R u45 Z2070 45),Z3826,Z820⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4063,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1413,(R u63 (R u59 Z3036 59) 63),(R (R Z351 u79 79) u103 103)⟩,⟨(R Z617 u92 92),(R u107 Z1780 107),Z3561,(R Z617 u92 92)⟩,⟨Z952,(R u98 Z2160 98),Z3875,Z952⟩,⟨Z1212,Z2647,(R (R Z4161 u53 53) u117 117),Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1265,(R (R Z2802 u114 114) u117 117),(R u65 Z125 65)⟩,⟨(R u1 Z426 1),Z1510,(R (R Z3225 u125 125) u128 128),(R u1 Z426 1)⟩,⟨Z711,(R (R (R (R Z1904 u97 97) u103 103) u109 109) u117 117),Z3639,Z711⟩,⟨Z1037,(R u107 Z2252 107),(R (R Z3935 u53 53) u117 117),Z1037⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1306 18),(R Z2937 u61 61),(R u65 Z226 65)⟩,⟨Z512,Z1538,Z3375,Z512⟩,⟨(R u15 Z783 15),(R u48 (R u39 Z2016 39) 48),Z3758,(R u15 Z783 15)⟩,⟨(R u82 Z1114 82),(R u48 (R u45 Z2333 45) 48),Z4034,(R u82 Z1114 82)⟩⟩,⟨⟨Z300,(R (R Z1388 u92 92) u95 95),Z2997,Z300⟩,⟨Z568,Z1646,Z3489,Z568⟩,⟨(R (R Z828 u79 79) u112 112),(R u107 Z2106 107),Z3831,(R (R Z828 u79 79) u112 112)⟩,⟨Z1182,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4075,Z1182⟩⟩,⟨⟨Z377,(R (R Z1470 u31 31) u61 61),(R u59 Z3079 59),Z377⟩,⟨(R u45 Z628 45),(R u34 Z1801 34),Z3591,(R u45 Z628 45)⟩,⟨Z962,(R u111 (R u107 Z2197 107) 111),Z3895,Z962⟩,⟨Z1216,Z2680,Z4165,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1224,(R Z2696 u114 114),(R u65 Z24 65)⟩,⟨Z396,(R Z1494 u95 95),(R (R (R Z3119 u92 92) u123 123) u128 128),Z396⟩,⟨Z652,(R u98 Z1827 98),Z3613,Z652⟩,⟨(R u18 Z972 18),(R u111 (R u107 Z2207 107) 111),Z3903,(R u18 Z972 18)⟩⟩,⟨⟨Z146,Z1277,(R (R Z2884 u55 55) u64 64),Z146⟩,⟨(R u65 Z446 65),Z1516,Z3319,(R u65 Z446 65)⟩,⟨Z722,(R u34 Z1923 34),Z3680,Z722⟩,⟨Z1063,Z2265,Z3945,Z1063⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R (R Z2959 u123 123) u125 125),(R u65 Z238 65)⟩,⟨(R u15 Z529 15),Z1545,Z3424,(R u15 Z529 15)⟩,⟨(R u48 Z790 48),Z2053,Z3764,(R u48 Z790 48)⟩,⟨Z1126,(R (R Z2376 u109 109) u112 112),Z4047,Z1126⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1400,(R Z3016 u114 114),(R u39 (R u15 Z318 15) 39)⟩,⟨Z596,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3517,Z596⟩,⟨(R u82 Z910 82),(R u34 Z2131 34),Z3849,(R u82 Z910 82)⟩,⟨Z1192,Z2630,Z4154,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1228,(R (R Z2776 u50 50) u53 53),(R u1 Z91 1)⟩,⟨Z401,(R (R Z1499 u95 95) u125 125),(R (R Z3198 u61 61) u64 64),Z401⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1838 98),Z3618,(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z997 82),Z2223,Z3916,(R u82 Z997 82)⟩⟩,⟨⟨Z184,(R Z1286 u81 81),(R (R Z2907 u119 119) u128 128),Z184⟩,⟨(R u65 Z452 65),Z1529,Z3333,(R u65 Z452 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1949 98),Z3703,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),(R u45 Z2285 45),Z3957,(R u18 Z1081 18)⟩⟩,⟨⟨Z276,(R u59 Z1345 59),Z2965,Z276⟩,⟨Z546,Z1550,Z3460,Z546⟩,⟨Z814,(R (R Z2061 u103 103) u112 112),Z3813,Z814⟩,⟨(R (R Z1155 u31 31) u55 55),(R u48 Z2446 48),(R (R Z4060 u53 53) u117 117),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z347 u79 79),Z1407,(R u63 (R u59 Z3025 59) 63),(R Z347 u79 79)⟩,⟨(R Z614 u92 92),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3542,(R Z614 u92 92)⟩,⟨Z948,(R u98 Z2151 98),Z3868,Z948⟩,⟨Z1202,(R Z2644 u123 123),(R (R Z4158 u53 53) u117 117),Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1236,Z2795,(R u1 Z104 1)⟩,⟨(R u1 Z408 1),Z1503,Z3221,(R u1 Z408 1)⟩,⟨Z698,Z1852,Z3633,Z698⟩,⟨(R u82 Z1012 82),(R u48 Z2241 48),Z3924,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1297 18),(R u59 Z2915 59),(R u1 Z195 1)⟩,⟨Z498,Z1534,Z3341,Z498⟩,⟨(R u15 Z780 15),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3735,(R u15 Z780 15)⟩,⟨(R u82 Z1108 82),(R u48 (R u45 Z2330 45) 48),Z4019,(R u82 Z1108 82)⟩⟩,⟨⟨Z289,(R u59 Z1361 59),Z2992,Z289⟩,⟨(R u107 Z558 107),(R (R Z1629 u31 31) u64 64),Z3465,(R u107 Z558 107)⟩,⟨(R (R Z825 u79 79) u112 112),(R u45 Z2083 45),Z3827,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z4064,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1418,Z3071,(R (R Z352 u79 79) u103 103)⟩,⟨Z618,(R u107 Z1792 107),Z3575,Z618⟩,⟨Z953,(R u98 Z2161 98),Z3878,Z953⟩,⟨Z1213,(R Z2671 u50 50),Z4162,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1268,(R (R Z2804 u114 114) u117 117),(R u65 Z126 65)⟩,⟨Z429,Z1512,(R (R Z3226 u125 125) u128 128),Z429⟩,⟨Z718,(R u34 Z1906 34),Z3641,Z718⟩,⟨(R (R Z1048 u17 17) u53 53),(R u107 Z2253 107),Z3936,(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1319 82),Z2946,(R u65 Z231 65)⟩,⟨(R u15 Z513 15),Z1539,Z3380,(R u15 Z513 15)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u48 (R u39 Z2019 39) 48),Z3759,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1115 82),(R u45 Z2339 45),Z4035,(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2998,(R u15 Z308 15)⟩,⟨Z573,(R (R (R Z1654 u92 92) u95 95) u128 128),Z3491,Z573⟩,⟨(R u18 Z890 18),(R (R Z2115 u97 97) u109 109),Z3832,(R u18 Z890 18)⟩,⟨Z1184,(R u59 Z2602 59),Z4076,Z1184⟩⟩,⟨⟨Z378,(R (R Z1471 u31 31) u61 61),(R u59 Z3080 59),Z378⟩,⟨(R u45 (R u15 Z631 15) 45),(R u34 Z1810 34),Z3595,(R u45 (R u15 Z631 15) 45)⟩,⟨Z963,(R u107 Z2200 107),Z3896,Z963⟩,⟨Z1217,Z2681,Z4166,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1225,(R Z2697 u114 114),(R u65 Z25 65)⟩,⟨Z397,(R (R Z1495 u95 95) u125 125),(R (R (R Z3120 u92 92) u123 123) u128 128),Z397⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1828 98),Z3614,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z973 18),(R u111 (R u107 Z2209 107) 111),Z3912,(R u18 Z973 18)⟩⟩,⟨⟨(R Z165 u2 2),Z1280,Z2897,(R Z165 u2 2)⟩,⟨(R u65 Z447 65),Z1525,Z3324,(R u65 Z447 65)⟩,⟨Z723,(R u98 Z1942 98),Z3684,Z723⟩,⟨(R (R Z1072 u81 81) u117 117),Z2269,Z3946,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z244,(R u82 Z1334 82),(R (R Z2960 u123 123) u125 125),Z244⟩,⟨(R Z536 u43 43),Z1546,Z3452,(R Z536 u43 43)⟩,⟨(R u48 Z793 48),Z2056,Z3765,(R u48 Z793 48)⟩,⟨Z1129,(R (R Z2377 u109 109) u112 112),Z4048,Z1129⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1401,(R Z3017 u114 114),(R u39 (R u15 Z320 15) 39)⟩,⟨Z604,(R u98 Z1735 98),Z3536,Z604⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2137 34),Z3854,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1196,Z2636,Z4155,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1231,(R (R Z2778 u50 50) u53 53),(R u1 Z92 1)⟩,⟨Z402,Z1500,(R (R Z3200 u61 61) u64 64),Z402⟩,⟨Z671,(R u98 Z1839 98),Z3619,Z671⟩,⟨(R u82 Z1000 82),(R u48 Z2235 48),Z3917,(R u82 Z1000 82)⟩⟩,⟨⟨Z185,Z1288,(R (R Z2909 u119 119) u128 128),Z185⟩,⟨Z459,Z1530,Z3335,Z459⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1955,Z3726,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3958,(R u18 Z1094 18)⟩⟩,⟨⟨Z281,Z1349,Z2966,Z281⟩,⟨(R u107 Z547 107),Z1551,Z3462,(R u107 Z547 107)⟩,⟨Z815,(R (R Z2062 u103 103) u112 112),Z3816,Z815⟩,⟨Z1156,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z4061,Z1156⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1411,(R u63 (R u59 Z3029 59) 63),(R (R Z348 u79 79) u103 103)⟩,⟨(R Z615 u92 92),Z1746,Z3543,(R Z615 u92 92)⟩,⟨Z950,(R u98 Z2154 98),Z3873,Z950⟩,⟨Z1210,(R (R Z2645 u119 119) u123 123),(R (R Z4159 u53 53) u117 117),Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1259 u17 17),Z2799,(R u65 Z117 65)⟩,⟨(R u1 Z417 1),Z1504,Z3222,(R u1 Z417 1)⟩,⟨Z701,(R u45 (R u39 Z1854 39) 45),Z3635,Z701⟩,⟨Z1023,(R u48 Z2242 48),Z3925,Z1023⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),Z2922,(R u1 Z211 1)⟩,⟨(R Z509 u66 66),Z1535,Z3353,(R Z509 u66 66)⟩,⟨(R u48 (R u15 Z781 15) 48),Z2011,Z3741,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u82 Z1109 82),(R u48 (R u45 Z2331 45) 48),(R (R Z4029 u53 53) u117 117),(R u82 Z1109 82)⟩⟩,⟨⟨Z293,(R Z1362 u31 31),Z2994,Z293⟩,⟨(R Z559 u79 79),(R (R Z1630 u31 31) u64 64),Z3467,(R Z559 u79 79)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z2088 u33 33) u43 43),Z3829,(R (R Z826 u79 79) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4073,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z353,Z1447,(R u59 Z3074 59),Z353⟩,⟨(R u15 Z621 15),(R (R Z1795 u97 97) u103 103),Z3582,(R u15 Z621 15)⟩,⟨Z960,(R u98 Z2163 98),Z3879,Z960⟩,⟨Z1214,Z2678,Z4163,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1271,Z2859,(R u65 Z127 65)⟩,⟨(R u65 Z437 65),Z1513,(R (R Z3227 u125 125) u128 128),(R u65 Z437 65)⟩,⟨Z719,(R u34 Z1910 34),Z3642,Z719⟩,⟨Z1051,(R u107 Z2257 107),Z3938,Z1051⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1322 82),Z2947,(R u65 Z232 65)⟩,⟨(R u15 Z517 15),Z1540,Z3395,(R u15 Z517 15)⟩,⟨(R u15 Z785 15),(R u48 (R u39 Z2020 39) 48),Z3761,(R u15 Z785 15)⟩,⟨(R u82 Z1119 82),(R u48 Z2345 48),Z4044,(R u82 Z1119 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R Z1390 u92 92) u95 95) u123 123),Z3003,(R u39 (R u15 Z309 15) 39)⟩,⟨Z574,(R (R (R Z1655 u92 92) u95 95) u128 128),Z3493,Z574⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2119 34),Z3835,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1187,(R u59 Z2614 59),Z4077,Z1187⟩⟩,⟨⟨Z384,Z1478,(R u59 Z3081 59),Z384⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 Z1813 34),Z3596,(R u45 (R u15 Z633 15) 45)⟩,⟨(R Z964 u81 81),(R u111 (R u107 Z2201 107) 111),Z3900,(R Z964 u81 81)⟩,⟨Z1218,Z2682,Z4167,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
