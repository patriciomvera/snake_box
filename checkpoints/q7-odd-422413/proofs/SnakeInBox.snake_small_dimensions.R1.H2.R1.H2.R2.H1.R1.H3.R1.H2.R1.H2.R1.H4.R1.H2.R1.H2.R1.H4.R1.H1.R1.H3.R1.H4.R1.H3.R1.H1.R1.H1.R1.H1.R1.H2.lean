import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1951300 : Store4 := (node (node (node (node (node (lf 155655) (lf 132503030849681) (lf 138553499295900) (lf 3539279)) (node (lf 30238650327059) (lf 106115288719541) (lf 13429788191944845393964) (lf 126453501706256)) (node (lf 88521357615255) (lf 696397) (lf 16577880279) (lf 119858981978166)) (node (lf 3825541159) (lf 7852433429) (lf 3211529) (lf 138553095848026))) (node (node (lf 24740957921293) (lf 102266796671155) (lf 1585320401323098144) (lf 3473761)) (node (lf 84628054144109948558278664) (lf 9150449853405433594024) (lf 16040911023) (lf 126454038577176)) (node (lf 53330676293663) (lf 12175328519691929477130) (lf 136905641238713) (lf 131953878499386)) (node (lf 15772016813) (lf 66526426882133) (lf 3473695) (lf 133057014022256))) (node (node (lf 113811198828687) (lf 12685090997) (lf 1612345848116297766) (lf 3375473)) (node (lf 32437673631771) (lf 106115557187757) (lf 1085498367919390896) (lf 126454307012636)) (node (lf 88521223381137) (lf 130855844044942) (lf 745531) (lf 1753174)) (node (lf 1941677) (lf 136354476007576) (lf 3309875) (lf 1941677))) (node (node (lf 5570224147) (lf 1107986675685277862) (lf 132506789404841) (lf 3219847)) (node (lf 51131384569869) (lf 9298023808193998979228) (lf 68727597867093) (lf 131951999451166)) (node (lf 12081004712) (lf 132506252353743) (lf 2023647) (lf 136353267253326)) (node (lf 1450033) (lf 68725987057755) (lf 3522881) (lf 1450033)))) (node (node (node (lf 2617368583) (lf 106114751733905) (lf 15101321375) (lf 3342675)) (node (lf 47830836371463) (lf 106115288719513) (lf 139104396091565) (lf 136349106503696)) (node (lf 122606218043535) (lf 56630151012359) (lf 16577650871) (lf 131953610063926)) (node (lf 7046897705) (lf 1540279456911474758) (lf 3522833) (lf 133055940280416))) (node (node (lf 43431850270727) (lf 3825639475) (lf 123710025212113) (lf 3162467)) (node (lf 101715631349911) (lf 12685107379) (lf 62129722499121) (lf 136349643374616)) (node (lf 53330676293661) (lf 7315529805) (lf 1121531563521802424) (lf 1572928)) (node (lf 128655344124076) (lf 66526426882121) (lf 3195173) (lf 138554706460786))) (node (node (lf 1187857) (lf 9002857885867424759956) (lf 135255904026855) (lf 3506545)) (node (lf 50029859659787) (lf 139100906021045) (lf 7852679251) (lf 136349911810076)) (node (lf 123708011454621) (lf 1712209) (lf 8389369917) (lf 1917034)) (node (lf 15906349229) (lf 6241869899) (lf 3506487) (lf 15906349229))) (node (node (lf 15944596496403) (lf 1515577) (lf 131957033582760) (lf 83572547584016)) (node (lf 103914654638235) (lf 1441187618913452064) (lf 139104933028083) (lf 100067235512366)) (node (lf 10847144907794660253702) (lf 131956429430928) (lf 3187075) (lf 126458199326806)) (node (lf 62126769446959) (lf 53332555767837) (lf 3227973) (lf 62126769446959)))) (node (node (node (lf 9740205152083120300038) (lf 7084346957107568115856) (lf 14967038159) (lf 3490135)) (node (lf 118209782161559) (lf 136901614297241) (lf 16175194347) (lf 100065759117336)) (node (lf 1318945) (lf 5973286983) (lf 1693419988130267224) (lf 105565599039546)) (node (lf 15637749927) (lf 122610110881943) (lf 3522841) (lf 131956831289446))) (node (node (lf 25840603750411) (lf 4094107701) (lf 123709890896033) (lf 3424615)) (node (lf 119309428072601) (lf 1548349) (lf 1657386792527724592) (lf 100066027552796)) (node (lf 88521357631641) (lf 1695823) (lf 1024107) (lf 123158187999296)) (node (lf 1417261) (lf 66526963769369) (lf 3309863) (lf 1417261))) (node (node (lf 97317584773263) (lf 1396146674501828646) (lf 1108016365787996326) (lf 3342709)) (node (lf 120407194837147) (lf 106115557138589) (lf 135806129692851) (lf 105563719991326)) (node (lf 8264866511433774596240) (lf 53331750412305) (lf 139104664527037) (lf 2064508)) (node (lf 166029477404686) (lf 6107521051) (lf 3309881) (lf 166029477404686))) (node (node (lf 10470228117) (lf 66524816023607) (lf 7315742795) (lf 100065222246416)) (node (lf 8117414157133615939724) (lf 106115557105825) (lf 136355885498548) (lf 123156980039726)) (node (lf 127005875314855) (lf 50033618214931) (lf 3293443) (lf 136353804124246)) (node (lf 62125695639569) (lf 105181121517887267174711324) (lf 3162439) (lf 62125695639569)))) (node (node (node (lf 1006739467) (lf 102816619602099) (lf 1843297) (lf 3244381)) (node (lf 117659959279767) (lf 106115288604825) (lf 16040943847) (lf 113259898847256)) (node (lf 53328528793629) (lf 7047159881) (lf 1693419987324829752) (lf 119859250413626)) (node (lf 15637881001) (lf 1108007568621101206) (lf 3522845) (lf 131957099724906))) (node (node (lf 43433863536647) (lf 12416622771) (lf 194621209395299) (lf 3342697)) (node (lf 7969822190145161576584) (lf 68723839311917) (lf 132507057856689) (lf 113260167282716)) (node (lf 106113677910169) (lf 1504246261309030414) (lf 942171) (lf 133053792796736)) (node (lf 4094009357) (lf 136903762043033) (lf 3457327) (lf 4094009357))) (node (node (lf 7674638256168252850316) (lf 101717107957927) (lf 66527500755017) (lf 3449251)) (node (lf 119857371906203) (lf 139101174472861) (lf 16376553650) (lf 119857371365406)) (node (lf 160532187676712) (lf 62128917192777) (lf 139104597409980) (lf 126457662455886)) (node (lf 16040468655) (lf 122060556427418) (lf 3375425) (lf 16040468655))) (node (node (lf 17044108140551) (lf 66524816023593) (lf 68727060930667) (lf 113259361976336)) (node (lf 1288047087694594070) (lf 106115490054304) (lf 16712130791) (lf 105565330604086)) (node (lf 126456052383911) (lf 5704933397) (lf 3482023) (lf 128657491050586)) (node (lf 106114751783081) (lf 139103322218653) (lf 3359055) (lf 106114751783081))))) (node (node (node (node (lf 141838208024582) (lf 106114751766673) (lf 15101321435) (lf 3162451)) (node (lf 47830836371475) (lf 101717107974297) (lf 139104396091627) (lf 128652524994576)) (node (lf 88521357615247) (lf 178126521466952) (lf 16577880247) (lf 123157516910646)) (node (lf 3825606697) (lf 1761367) (lf 3260681) (lf 126458870415456))) (node (node (lf 95118293082253) (lf 133053122248883) (lf 1585320401323032608) (lf 3490145)) (node (lf 84628054252200188107210772) (lf 9150418326558640242840) (lf 16040714415) (lf 128653061865496)) (node (lf 18143888220177) (lf 5436448843) (lf 136905641107641) (lf 133053390143546)) (node (lf 15772115117) (lf 53332287348809) (lf 3490079) (lf 136355548954736))) (node (node (lf 95668115996815) (lf 16443187381) (lf 1612345848116068390) (lf 3441009)) (node (lf 50029859676187) (lf 106115557187741) (lf 1085498367650955440) (lf 128653330300956)) (node (lf 106113677893785) (lf 1071978771065200782) (lf 2072701) (lf 1785946)) (node (lf 12685025453) (lf 1794139) (lf 3326259) (lf 12685025453))) (node (node (lf 3422773267) (lf 1107986675685277846) (lf 136904835915945) (lf 3391869)) (node (lf 85837127663781805736280084) (lf 1581121) (lf 68727597867061) (lf 133051511095326)) (node (lf 1368103) (lf 132505178595473) (lf 1958111) (lf 138552290541646)) (node (lf 35737416622125) (lf 53332555816989) (lf 3547567) (lf 35737416622125)))) (node (node (node (lf 4764852231) (lf 132504104607913) (lf 14967070935) (lf 3359063)) (node (lf 47832447049751) (lf 136902151184567) (lf 131957302050988) (lf 138548129792016)) (node (lf 999887088878043286) (lf 12027736546106405347334) (lf 9150697582724241866934) (lf 133053121708086)) (node (lf 11879653543) (lf 1540279456911474710) (lf 3178773) (lf 136354475212896))) (node (node (lf 25840603766799) (lf 4094074931) (lf 123710025212065) (lf 3309923)) (node (lf 119307817394327) (lf 12685107355) (lf 62129454063665) (lf 138548666662936)) (node (lf 53328528744465) (lf 5436448781) (lf 1121531562716496056) (lf 113262583201856)) (node (lf 15704899756) (lf 66526426882073) (lf 3260709) (lf 138555109113976))) (node (node (lf 82209907429036952849072140) (lf 1499191) (lf 1108016365787996326) (lf 3539313)) (node (lf 50031738740763) (lf 103916399599773) (lf 64329148424243) (lf 138548935098396)) (node (lf 106113677861009) (lf 53331750412365) (lf 68727329235005) (lf 1966192)) (node (lf 1433647) (lf 6241869851) (lf 3522871) (lf 1433647))) (node (node (lf 29139004497941) (lf 35737953558581) (lf 136355080093864) (lf 85771570872336)) (node (lf 121506840682651) (lf 1441187618913386528) (lf 136905641320629) (lf 105564793733166)) (node (lf 10847144912192706764806) (lf 50033618231379) (lf 3195139) (lf 128657222615126)) (node (lf 62125695688721) (lf 68725987057741) (lf 3260741) (lf 62125695688721)))) (node (node (node (lf 9740205152083657170950) (lf 8855234388183685070992) (lf 14967038111) (lf 3539287)) (node (lf 118209782210711) (lf 106115288703129) (lf 16175194343) (lf 102264782405656)) (node (lf 18144022470681) (lf 7047028807) (lf 1693419988130267192) (lf 1523770)) (node (lf 12416589993) (lf 135254830153943) (lf 3244315) (lf 133056342933606))) (node (node (lf 43432789794827) (lf 3825639445) (lf 1013431976446263456) (lf 3539303)) (node (lf 6789122479188201341064) (lf 35738221977629) (lf 1657386792259289136) (lf 102265050841116)) (node (lf 106113677910173) (lf 44535523106831) (lf 1024091) (lf 126456722931776)) (node (lf 4094042157) (lf 103972048106303450790821912) (lf 3326247) (lf 4094042157))) (node (node (lf 114909770817673) (lf 1396146674501828630) (lf 135255904018598) (lf 3252619)) (node (lf 120409073885339) (lf 139101174472885) (lf 16510779635) (lf 1294366)) (node (lf 8265006124671624773776) (lf 62127843434513) (lf 139104664395965) (lf 117661569302606)) (node (lf 1360113478899384334) (lf 122610379350171) (lf 3277117) (lf 1360113478899384334))) (node (node (lf 12080873621) (lf 66524279136297) (lf 16040960235) (lf 102264245534736)) (node (lf 8117414155484147122316) (lf 106115288670369) (lf 138554908754100) (lf 131953073193006)) (node (lf 127005875364007) (lf 12470512453668838203410) (lf 3326211) (lf 138552827412566)) (node (lf 62126769446929) (lf 139103322218715) (lf 3211591) (lf 62126769446929)))) (node (node (node (lf 1812062219) (lf 133602945179827) (lf 53332555800657) (lf 3318163)) (node (lf 1253401) (lf 136902151184553) (lf 16040943823) (lf 117657945423896)) (node (lf 18144022437905) (lf 5973286921) (lf 136905775554745) (lf 123157785346106)) (node (lf 15637749897) (lf 135254830145686) (lf 3359007) (lf 133056611369066))) (node (node (lf 43433863667727) (lf 12685058227) (lf 1892455) (lf 3244397)) (node (lf 1269787) (lf 68723839311901) (lf 132507057660081) (lf 117658213859356)) (node (lf 106113677910161) (lf 1504245711217672206) (lf 942139) (lf 136352327729216)) (node (lf 1450157) (lf 136904298930329) (lf 3506479) (lf 1450157))) (node (node (lf 7674638256168252833928) (lf 101717107957911) (lf 13282160193960348811304) (lf 3473785)) (node (lf 119859250954395) (lf 139100905971869) (lf 16510771378) (lf 123155906297886)) (node (lf 1417385) (lf 53331750363153) (lf 139104597278908) (lf 128656685744206)) (node (lf 131403519221927) (lf 14765744282) (lf 3440961) (lf 131403519221927))) (node (node (lf 30238650343447) (lf 66524816023577) (lf 68727060930637) (lf 117657408552976)) (node (lf 1288047087694594062) (lf 106115489988768) (lf 16712130775) (lf 1490998)) (node (lf 126456052433063) (lf 6241853525) (lf 3514795) (lf 131956025983066)) (node (lf 132503030849705) (lf 138553499295962) (lf 3440975) (lf 132503030849705))))) (node (node (node (node (lf 4764803079) (lf 132504104607917) (lf 15101321431) (lf 3277139)) (node (lf 47832446984211) (lf 136901614297269) (lf 132507057873069) (lf 131951059927056)) (node (lf 122606352326811) (lf 47834058006599) (lf 16577781975) (lf 126456051843126)) (node (lf 7046832169) (lf 48934106488855) (lf 3457297) (lf 128657893703776))) (node (node (lf 11544002701) (lf 133053390684339) (lf 1585320401054597152) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 8855513644349823500462) (lf 131951596797976)) (node (lf 53328528777241) (lf 6241755211) (lf 1121531563521933528) (lf 136351925076026)) (node (lf 15772115119) (lf 66526963769431) (lf 3522847) (lf 138554572243056))) (node (node (lf 113260302041231) (lf 12685058197) (lf 1612345298024710182) (lf 3457393)) (node (lf 50031738724379) (lf 139101174472891) (lf 1085497268139327664) (lf 131951865233436)) (node (lf 123705863938201) (lf 1071978771065200782) (lf 8389566557) (lf 1835104)) (node (lf 11879686285) (lf 6241869907) (lf 3359031) (lf 11879686285))) (node (node (lf 5570256915) (lf 1107986675685179542) (lf 136905372803241) (lf 3416479)) (node (lf 85837127663781805736280076) (lf 35738222010417) (lf 13724918087124272185396) (lf 136350046027806)) (node (lf 30239724199943) (lf 132506252353681) (lf 16510730462) (lf 119861129461846)) (node (lf 35737416622121) (lf 68725718605853) (lf 3178821) (lf 35737416622121)))) (node (node (node (lf 2617434119) (lf 132503030800529) (lf 14967070927) (lf 3424599)) (node (lf 84023517546404981246148614) (lf 101717107875993) (lf 138554371817644) (lf 85772107743256)) (node (lf 999887088878043278) (lf 12027736550504451858438) (lf 2039929) (lf 136351656640566)) (node (lf 12416524455) (lf 1540279456911376406) (lf 3211543) (lf 138553498501216))) (node (node (lf 43432789811215) (lf 3557187605) (lf 123710025113761) (lf 3342691)) (node (lf 119309428007063) (lf 12550824091) (lf 1657386792527921232) (lf 86871887822876)) (node (lf 53330676293657) (lf 7315628109) (lf 1121530463204868280) (lf 117660629778496)) (node (lf 15704998060) (lf 66526963769429) (lf 3309861) (lf 15704998060))) (node (node (lf 82209907429036952849072136) (lf 31339772796967) (lf 130857454854310) (lf 3277173)) (node (lf 85232590957988797898440714) (lf 139100906021037) (lf 7718330451) (lf 100066161770526)) (node (lf 123708011454617) (lf 53331750412361) (lf 14020088509751603462204) (lf 1982578)) (node (lf 26941189316623) (lf 6107586635) (lf 3211577) (lf 26941189316623))) (node (node (lf 10182981059645553156114) (lf 66524279136309) (lf 136355549880488) (lf 86871082516496)) (node (lf 121508719763613) (lf 1441187618644951072) (lf 139104664576181) (lf 1425454)) (node (lf 100617059377319) (lf 47834460741651) (lf 3227907) (lf 131955757547606)) (node (lf 35737416605713) (lf 53332555702301) (lf 3293509) (lf 35737416605713)))) (node (node (node (lf 92919001391241) (lf 1466419) (lf 14966972575) (lf 3211609)) (node (lf 100066162573463) (lf 136902151184565) (lf 16175194319) (lf 105563317338136)) (node (lf 18144022470673) (lf 4899528713) (lf 1693419988130136120) (lf 113262180548666)) (node (lf 11879653513) (lf 1108007568621101206) (lf 3326235) (lf 136354877866086))) (node (node (lf 43433863536651) (lf 7852204085) (lf 1013430876934635680) (lf 3211625)) (node (lf 7969822190145161576596) (lf 68723839311925) (lf 132507192074417) (lf 105563585773596)) (node (lf 123705863954589) (lf 1504246261309063238) (lf 1024059) (lf 128655746220096)) (node (lf 3288702989) (lf 136904298930391) (lf 3359023) (lf 3288702989))) (node (node (lf 114910844690577) (lf 1396146674501730326) (lf 1908841) (lf 3375481)) (node (lf 120409073901723) (lf 106115557073053) (lf 135256306770098) (lf 113260301500446)) (node (lf 368681) (lf 62128917192781) (lf 139104127525053) (lf 119860592590926)) (node (lf 166029410222094) (lf 14899970267) (lf 3309885) (lf 166029410222094))) (node (node (lf 1237015) (lf 66524279136281) (lf 15973843179) (lf 105562780467216)) (node (lf 1302559) (lf 869298094524989600) (lf 138555110105268) (lf 138550143057966)) (node (lf 100067236446375) (lf 5973385299) (lf 3350935) (lf 123159932829786)) (node (lf 106114751783085) (lf 123709890977949) (lf 3342663) (lf 106114751783085)))) (node (node (node (lf 5033287691) (lf 133603213615283) (lf 53332287299617) (lf 3375457)) (node (lf 31337759301641) (lf 136902151184537) (lf 16040943791) (lf 119856968712216)) (node (lf 53328528793625) (lf 58829979639883) (lf 136905775456441) (lf 126456320278586)) (node (lf 8560118009301034123400) (lf 1777753) (lf 3408159) (lf 136355146301546))) (node (node (lf 96217938927759) (lf 12148170901) (lf 57731273252903) (lf 3309933)) (node (lf 17044376608787) (lf 95509714816837451367415836) (lf 1085498367919587536) (lf 119857237147676)) (node (lf 123705863954577) (lf 130856783577295) (lf 876635) (lf 138551351017536)) (node (lf 1548461) (lf 136354476007638) (lf 3522863) (lf 1548461))) (node (node (lf 3422724115) (lf 100617327796375) (lf 13282196226605859799080) (lf 3539321)) (node (lf 1286173) (lf 139100905906333) (lf 2007157) (lf 126454441230366)) (node (lf 1482921) (lf 62127843385361) (lf 139104060407996) (lf 131955220676686)) (node (lf 16040452263) (lf 14899962010) (lf 3473729) (lf 16040452263))) (node (node (lf 47830836387863) (lf 66524279021593) (lf 68727060930605) (lf 119856431841296)) (node (lf 1288047087694561294) (lf 106115221553312) (lf 16712130743) (lf 113261912113206)) (node (lf 1384489) (lf 5973385237) (lf 3547567) (lf 133055537627226)) (node (lf 106114751783057) (lf 123160135155868) (lf 3457359) (lf 106114751783057))))) (node (node (node (node (lf 1543626759) (lf 132503030833297) (lf 15101321423) (lf 3293523)) (node (lf 30238650327047) (lf 106115288719529) (lf 139104127639725) (lf 133050571571216)) (node (lf 122606352326807) (lf 56630687948871) (lf 16577781943) (lf 128655075131446)) (node (lf 3825541129) (lf 47834326425623) (lf 3490065) (lf 131956428636256))) (node (node (lf 1171471) (lf 1482805) (lf 123710025212121) (lf 3539297)) (node (lf 88520954929289) (lf 3959840795) (lf 1974385) (lf 133051108442136)) (node (lf 53328528777233) (lf 6241787981) (lf 1121531563521933496) (lf 138550948364346)) (node (lf 12483674284) (lf 53332287348761) (lf 3178789) (lf 136355683172466))) (node (node (lf 113261375897743) (lf 16443220149) (lf 131407277777063) (lf 3482023)) (node (lf 50029859659795) (lf 103916399665309) (lf 1990771) (lf 133051376877596)) (node (lf 106113677893777) (lf 130856783569038) (lf 8389500989) (lf 1884262)) (node (lf 15906250925) (lf 51133398278171) (lf 3424567) (lf 15906250925))) (node (node (lf 5570453523) (lf 1107986125593821334) (lf 136355549880550) (lf 3383707)) (node (lf 88521223397525) (lf 1441187618913452080) (lf 13724936101522781667380) (lf 138549069316126)) (node (lf 56628540203047) (lf 123159329751184) (lf 3162371) (lf 123159664394326)) (node (lf 35737416622097) (lf 68725987057749) (lf 3195205) (lf 35737416622097)))) (node (node (node (lf 40133852274697) (lf 132504104607889) (lf 14967070879) (lf 3473751)) (node (lf 100615985504407) (lf 136901614297257) (lf 138554573168812) (lf 86871619387416)) (node (lf 999887088878010510) (lf 5436416071) (lf 66527500640313) (lf 138550679928886)) (node (lf 11342766217) (lf 1540278906820018198) (lf 3424537) (lf 128658296356966))) (node (node (lf 43433863553039) (lf 7852171315) (lf 123709890961569) (lf 3359079)) (node (lf 101715631349909) (lf 103366643826842) (lf 1657386792527921200) (lf 95667980976156)) (node (lf 53330676293649) (lf 6241755149) (lf 1024115) (lf 119859653066816)) (node (lf 15704998062) (lf 66526963769417) (lf 3326245) (lf 15704998062))) (node (node (lf 97316511015049) (lf 31339772698647) (lf 135255501365414) (lf 3309941)) (node (lf 102815008792731) (lf 139100906021021) (lf 7718199347) (lf 102265185058846)) (node (lf 123708011454609) (lf 62128917192783) (lf 139104664527069) (lf 2031736)) (node (lf 166029477404710) (lf 6107586587) (lf 3277113) (lf 166029477404710))) (node (node (lf 99516339658901) (lf 35737953558569) (lf 1925227) (lf 95667175669776)) (node (lf 8117414157133615939732) (lf 106115557171377) (lf 139104933028021) (lf 117659421818926)) (node (lf 127005338443943) (lf 63228026216531) (lf 3260675) (lf 133055269191766)) (node (lf 35737416572945) (lf 68725987057693) (lf 3342661) (lf 35737416572945)))) (node (node (node (lf 11275468937) (lf 11289920815357093109778) (lf 8265145767599913156766) (lf 3277145)) (node (lf 117658348617879) (lf 136901614280857) (lf 16175194287) (lf 1245208)) (node (lf 35736342749213) (lf 7047094345) (lf 13872496542763149099064) (lf 117660227125306)) (node (lf 15637815465) (lf 135254427492502) (lf 3391773) (lf 138553901154406))) (node (node (lf 25840603750407) (lf 7852236853) (lf 63229100089443) (lf 3309929)) (node (lf 7969822186296669536392) (lf 35738221912093) (lf 132507191877809) (lf 1277980)) (node (lf 88521357598865) (lf 1504246261309063182) (lf 942187) (lf 131954281152576)) (node (lf 7315267629) (lf 123709622509721) (lf 3440943) (lf 7315267629))) (node (node (lf 6493974569610265067656) (lf 1396146124410372118) (lf 66528037642343) (lf 3424633)) (node (lf 102265185861787) (lf 139101174472877) (lf 135256306770098) (lf 117658348077086)) (node (lf 434217) (lf 53331750395921) (lf 139104597410012) (lf 123159127523406)) (node (lf 11879702695) (lf 122060556427418) (lf 3350935) (lf 11879702695))) (node (node (lf 17044108140563) (lf 66524816023605) (lf 1941613) (lf 1179664)) (node (lf 10551681742394114621454) (lf 106115490054320) (lf 16712130803) (lf 102266795671606)) (node (lf 126455515512999) (lf 6241820755) (lf 3449251) (lf 126458467762266)) (node (lf 132503030849709) (lf 139103053766813) (lf 3342667) (lf 132503030849709)))) (node (node (node (lf 15944059559947) (lf 133603213631667) (lf 1585320401323098192) (lf 3440993)) (node (lf 48929945346057) (lf 136901614182553) (lf 16040911055) (lf 123155503644696)) (node (lf 53328528793617) (lf 58829174300683) (lf 136905641238745) (lf 128655343566906)) (node (lf 12550791341) (lf 53332287348821) (lf 3440927) (lf 138554169589866))) (node (node (lf 113811198713999) (lf 16443154611) (lf 1612345848116297798) (lf 3285391)) (node (lf 17044376608779) (lf 106115557187765) (lf 1085498367919587504) (lf 123155772080156)) (node (lf 123708011454623) (lf 122059751022734) (lf 876603) (lf 1687630)) (node (lf 1417357) (lf 123159866687640) (lf 3277107) (lf 1417357))) (node (node (lf 1812127763) (lf 828762948696850582) (lf 136905372803303) (lf 3187075)) (node (lf 51131384569883) (lf 9298010295745849426076) (lf 68727597867123) (lf 128653464518686)) (node (lf 1482925) (lf 62128917192721) (lf 2023663) (lf 133054732320846)) (node (lf 1071953480082833550) (lf 1810525) (lf 3506497) (lf 1071953480082833550))) (node (node (lf 47832447000599) (lf 94300641405253634983526424) (lf 13429734148749316948012) (lf 123154966773776)) (node (lf 1288046537603203086) (lf 696393) (lf 16577880295) (lf 117659958689846)) (node (lf 3288670247) (lf 7852499029) (lf 3383707) (lf 136354072559706)) (node (lf 132504104607919) (lf 1135030266232520860) (lf 3490127) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc633f81eb0de1 0x1bae0f581f30dd5 0x1bac33781e90ce9 0x1bae1a783348cdf) (w 0x18ba3d6c02b03a1 0x199c2cd462f8cce 0x16da3d7c5d90b37 0x1ece31887b18cb2)) (q (w 0x1ed63c184570f15 0x1a923dbc6670bb1 0x1ee63d187870762 0x177a2f0c57d0bc1) (w 0x1eee2d182ed0af6 0x195a3dec0bb055d 0x1f062ed87bf8cb2 0x169428a857d0cb9))) (q (q (w 0x1f1633385b48f87 0x187a3e3c59b0ca9 0x195e32b87c98cb2 0x1f3628a87cb884a) (w 0x14423e7c1210849 0x166c30e47d188ae 0x19523eac0fd0fa7 0x199c30e47d78cce)) (q (w 0x1ede3db85b48fb3 0x11b23ebc7d70b89 0x199c32047db8322 0x1f7e32b85148fbb) (w 0x18ea3f0c57d0b49 0xc0c24085e90ca6 0x161e31285868903 0x74231dc167039d)))) (q (q (q (w 0x19023f1c57f0b6a 0x7a417647e58f8a 0x1dec1f186c48fcf 0x16e432385a08fd3) (w 0xd7c09584248fd7 0x14f429f87188fdb 0x1fc606580fa8fdf 0x1fce3c881710e11)) (q (w 0x1a6c1f181310d75 0x108c1d283b10eca 0x12ca3fac111084a 0x190417684250a1e) (w 0x942287c5d90c3a 0x90c27a47f784e2 0x3ec15887bc8ff3 0x15e42ec85a105d2))) (q (q (w 0x15fe2da85b90afe 0x4742dac07b01f9 0x1fee0e085588f7b 0x51439847fd837a) (w 0x120c25e41458286 0x20061dc852a8fff 0x11d2401c4e909ad 0x1ebc07e48058906)) (q (w 0xb0c393480785d6 0xa4c0b048098e7a 0xb6416787109017 0x14142b248099012) (w 0x203e3128622901b 0x204e21188118bbe 0xbf240ac6470bf9 0x18942ff48178416))))) (q (q (q (q (w 0x58240cc5bb0bff 0x70c105881b85a6 0x171a40ec2fd05f2 0x1f4c211481f8aee) (w 0x1c9a411c0f71043 0x1d0a412c7190a66 0xbaa413c71301a6 0x70c16f48299026)) (q (w 0x20b617c82fd1057 0x16bc18185750bdd 0x15740e382fa905f 0xa64405483185ae) (w 0x20d628083929067 0x17122dcc5790b71 0x1f0428a48378cce 0x20ee41b85d89073))) (q (q (w 0x172241ec50904c5 0x20fe2d182550af6 0x167c420c6590c19 0x182a422c38d1087) (w 0x207c2cf460b8cce 0x15f62be85bc908f 0x16f61c688410bf5 0x7d417d48498672)) (q (w 0x1bfc13887709097 0xe94386484d8e5a 0x1872427c7030dfe 0x199433148518c16) (w 0x168e2bd85a28cc7 0x1e2a429c19102c1 0x2156381873104e2 0x5642e686610b51)))) (q (q (q (w 0x15ec31184228b9b 0x215e16088328af7 0x3da42cc1f502c1 0x1794181485b908a) (w 0x217e16b82fa90bb 0x15d60ac85750b5d 0x14a22d7c5030ac9 0x7e442c486189d2)) (q (w 0xb040dd82f690b3 0x14ac275885290c7 0xb1415748658a52 0x21a640882ea90cf) (w 0xbda435c0d50e85 0x12cc352486d83fe 0x21c6203856490df 0x1874333c6670bf1))) (q (q (w 0x1e9243ac33910e7 0x168243bc79708be 0x21ee19c8879902a 0x217a43ec46108a1) (w 0x171a42fc16110b2 0x65c0b045c78f62 0x70c294852b048e 0xb5c10282fa8f63)) (q (w 0xeec27e87b090ff 0xa240a682f905fa 0x220611d82608f63 0x1de2441c84501f9) (w 0x1fbe3f7871f0a82 0x212636b88490da9 0x22060b9888110b1 0x14d4371821f0d9d)))))) (q (q (q (q (q (w 0x110a442c6e70a5e 0x1eec07e488788ae 0xe3419c87528f77 0x15dc2bc860d0bfa) (w 0x212407e859f0b42 0x17362e6827e8aef 0x1ca2fec5090735 0x30c3ba4849847a)) (q (w 0x1fac07e48898d7e 0x11ac25f488b83a6 0x5b40fc81de911b 0x1b7406086c0911f) (w 0x15e432248918e3a 0x1e341f287748af3 0x57c15143e58d7e 0x79c176464582b6))) (q (q (w 0x22563f284ae9127 0xbea44bc48d097d 0x57c15048998376 0x59c3bb489b82b6) (w 0x90416f489d8e02 0x8e412082ae913f 0x7542e382509143 0x228e2e381d484a3)) (q (w 0x169c452c65f0acd 0x144a453c1590006 0x10436948a988aa 0x22b626f87509157) (w 0x1dba457c5010e99 0x1c2a458c6ff0a06 0x22c645885090a02 0x22ce0e887b705d5)))) (q (q (q (w 0x159e2b485670005 0x73a2b4c8630355 0x1f5c28c48b58b72 0xac417448b784aa) (w 0xf7245cc2af0bb2 0x59c0ea48bb8ac2 0x22fe13a8514917b 0x23060d381c108e9)) (q (w 0x1302461c1670889 0x9c417648c586ce 0x232622b8518918f 0x12ca2fcc7dd0bf1) (w 0x120c2ab47dd86be 0x2336138874e9197 0x22540e848cf8e52 0xba441d8252912b))) (q (q (w 0xf7c26e855a91a3 0x235614382f691a7 0x157225dc4bb0915 0x236615888d788ee) (w 0x11323f2c7e503a1 0x197c30148db82c6 0x1a7a46ec5e50c07 0xb142ad48df80fe)) (q (w 0x1bcc0f3868491c3 0x238e0e581e90de7 0x18c2379c66f0de5 0x65c23546318cb2) (w 0x73a472c4bd0982 0x90c27948e78b8e 0x1452474c5250a56 0x20dc32048eb8756))))) (q (q (q (q (w 0x14a40cc846891db 0x65c29548ef8a4a 0x23ce3f284b091e3 0x23d623a81c1091d) (w 0xd1a47bc5b903a1 0xcf2020c4a30082 0x5d247cc49506c2 0x23ee22984490322)) (q (w 0x23f6131818d02ed 0x23fe17e824105f5 0xc0c00188a50bc9 0x240626b875e914b) (w 0x240e2a9824709e9 0xa8a482c19302c1 0x241e17d82f90326 0x99a484c3b50725))) (q (q (w 0x5dc130490b843e 0x157c0ae8281121b 0x20be4178158921f 0x244617e81c305f1) (w 0xf52489c2b10ab9 0x31435d491587e6 0x239c12b40c58eca 0x21a6434842091cf)) (q (w 0x192248bc35f0849 0x13dc43049198c4a 0x246e24d833c90c3 0x156a48ec3a70841) (w 0x664294491f87e6 0xac33845258a4a 0x210c1c546e98dd2 0x1f4c210492181f2)))) (q (q (q (w 0x3e2492c0f91247 0x87c26d492780fa 0x24ae0b984529253 0x24b6129884701f9) (w 0xba2497c2bb05d1 0x35415748399072 0x115426e85109263 0x23e620388f89267)) (q (w 0x24d61c688510849 0x149a49bc14305f1 0x1f4c212493989f2 0xd4449ec0fb1277) (w 0x30407c493f805a 0xec43e585189283 0xe9c42247cb88ae 0x1a324a1c92700fa))) (q (q (w 0x188a4a2c669022a 0x87c26a46239232 0x251e42382529233 0x183630687c90841) (w 0x1f261c5884301f9 0x12b24a4c93b01f1 0x211407c494b869e 0x10924a6c08b108b)) (q (w 0xec4210494f869a 0x254e10482fc92a3 0xbe24aac18b02ed 0xb0c49b495785b2) (w 0x17be2f7830292b3 0x17124adc2d9126d 0x94c2e2c4210fb2 0x184631286108fb3))))))) (q (q (q (q (q (q (w 0x24ba312c7d301f1 0x172a4aec6270bc2 0x188c20f45cb8bc6 0x172c12b495f895a) (w 0x258e1a784b092c3 0x2596130815d02ed 0x17924b3c08b01f1 0x179618186290cbe)) (q (w 0x13524b4c28704c1 0xc0a4b5c4eb0436 0x1f6c22945e98bd2 0x64423447db8892) (w 0xe34428841e92db 0x17b62f6830290a3 0x134c26d823f09e9 0x12060db848092df))) (q (q (w 0x178c03a85a501f9 0x25c61e483368b4b 0x23761b988dd0605 0x10824b9c08b04a5) (w 0x115425f495d92ba 0xd24212497583c2 0x25e622f84bc92ef 0x3ea4bdc49908e9)) (q (w 0x21ec07d497d805a 0xa2c294487b805a 0x260620583dc92ff 0x102379c2e30de5) (w 0x140c4944041882a 0x242e281890a9307 0x21924c2c40d07a9 0xbbc440486589ee)))) (q (q (q (w 0x15c62b880029103 0xa2b9c5730005 0x15b4001456b8ad6 0xe2b780028adb) (w 0x5622b7c5a702b1 0x16ac0ac45a78b52 0x5662d681588b53 0xc0a2d5c5e70605)) (q (w 0x19942cb43038bd6 0x163e32c858e8b2f 0x16222c2c6470b09 0x178c2c845898bc6) (w 0x16662f185988b23 0x17c22d6c65f0c51 0x19842b545e38cbe 0x169e33085a68ad7))) (q (q (w 0x15b22d5c6610b55 0x194c2f4456d8ca6 0x160e31f85828bcf 0x16a2001c63f0005) (w 0x18fc18145a98c7e 0x17a630d86068607 0x17b22b8c61b0ae1 0x175c2ca45eb8c36)) (q (w 0x16ce2eb85b28b2b 0x15ca2e1c5d70b85 0x141c44045738bae 0x17b608f893e8baf) (w 0x17aa2f8c11d1285 0x10e21d0c3a90742 0x11ac26143a98c56 0x239424681c702b6))))) (q (q (q (q (w 0x123606c82ae88d7 0x1702303c2df05f1 0x1efc28c45c18ae2 0x30c4b3461b8b3e) (w 0x18fe43c80fa8c53 0x15ca323c4930ac9 0x194e07e80890106 0xbea32cc2b90ae9)) (q (w 0x15e4258465f85aa 0x199627a84d68cc3 0x21e617687c10a31 0x130425e81e108aa) (w 0xd4c31f83369103 0x30c493463f805a 0x24fe162855c91cb 0xe524a1c08b0f75))) (q (q (w 0x62c13049878122 0x262e26e84d29313 0xce24c6c07d1241 0x1302014c0290612) (w 0x210c07b4309890a 0x264603a8398931f 0xeac03e811b0f91 0x124c28385648f93)) (q (w 0x11fc2f5863c9327 0x169c31a845a88ff 0xc1c016885a8b4f 0x216e24d83468c7b) (w 0x11ee23e847b105d 0xbf417c81c30425 0x81416082fa88fb 0x265e24d8564932b)))) (q (q (q (w 0x2ec4b34999880e 0x2676123855c9337 0x267e05d8215055d 0x116a4d0c289126d) (w 0x8fc15749a38312 0x269e10782fa934b 0x130a4d4c4990891 0x8d427349ab841e)) (q (w 0x135211ac5110a32 0x5c413249ad89da 0x740038572935f 0xdcc3048339066a) (w 0x1861c4838d00c2 0xcd628889a30a29 0xfc24d1c4ff1351 0x1ffa1f8c5e70c32))) (q (q (w 0xcb424045e78922 0xcb622b84ad0966 0xba4240c8110841 0x1ffe26487d08c33) (w 0x155a4d4c2cd0355 0xaba2abc4dd08ee 0x208407c49b181a6 0x26d610e84d49367)) (q (w 0x6aa323c4ff0c8d 0x68c24749b78376 0x87c130448f88ea 0x83c17e49b98a06) (w 0x26f614582f69377 0x8924dfc20f0981 0x270613382650472 0x13e44e1c4990ac9)))))) (q (q (q (q (q (w 0x271e2488564938b 0x15724e4c29d05f9 0xa7429549cb837a 0x13404f80fc939b) (w 0x13bc1428526813f 0x121c166855c939f 0x13bc164855a93a3 0x17de2b985f693a7)) (q (w 0x27561638219055d 0x15724ebc24709e5 0x14aa16ec48705ba 0x124423284bf0326) (w 0x57427949d98906 0xd242bd49db88d2 0x27761a484c28af7 0xaba4efc8110849))) (q (q (w 0x13ac4da49e1843e 0x17962f28438936b 0xc041b685f70641 0x1841c4801d000e) (w 0x199c30586eb0672 0xd3c20f88510c3a 0x762448558800f 0x2432180c2c105ed)) (q (w 0x65c2344321843e 0x17de243855886db 0x1bae24282070981 0x194e07d80bf0ca5) (w 0x278e11f8247055d 0x229a4f2c6230961 0x108200cc1b50032 0x16ac2f941b58cae)))) (q (q (q (w 0x195e26582528be7 0xbe24f3c08b01f9 0xa2c17c49e9828e 0x17ac32784e493d7) (w 0xe2c1e780f893db 0x27c622a845093df 0x11224f9c47708e9 0x158c2b089f588be)) (q (w 0x193e2f5864e93ef 0x12b44fcc6230849 0x27f61d2842493f7 0x14aa4ffc4f913e9) (w 0x280627c8463053e 0x245c501c6230965 0xdbc1c54a0586be 0x281e26f883886df))) (q (q (w 0x14a2504c07d01f9 0xc1c43d4a0b89de 0x283e03d892c941b 0x84a508c29b0a55) (w 0x13cc2934a138376 0x245a50bc4fd142b 0x9824f2c35f13ca 0x126c23a4a19844a)) (q (w 0x287612384d49437 0x13fc2b24a1f8476 0xf5a511c4991443 0x13c23e4a2581a6) (w 0x13e05c810f032a 0x14aa087c4550965 0xb3c3584a2789fa 0x28a61f083e30e1e))))) (q (q (q (q (w 0x2572515c53d0e0d 0xfbc4344a2d87de 0x189c2114a2f8576 0x7ce0f987089463) (w 0x20ba3dbc7b703a1 0x7942b74a33875a 0x3242b84a3583c6 0x7940ac4a37818e)) (q (w 0x3541ee4a3983c6 0x28f611d855a9477 0x432441c07d1105 0x43620480cf026a) (w 0x8d209ac873066d 0x158451242358c9e 0xa6417e464f87ee 0xbe2520c209147f))) (q (q (w 0x29161688a438526 0xbe232fc2030cbd 0xfc0ef4a4785a2 0x115c43c403f8abe) (w 0x1efc3e8487983d2 0x292e09d82fc9493 0x742526c61d0841 0x30c07d4a4f83d6)) (q (w 0x1c6c10f878894a3 0x1ab2529c5350a5e 0x10c1a14a55824e 0x29660b181d294af) (w 0x23a647489db11dd 0x12c2477c23f0445 0x7dc44649db88ee 0x15f40e84a5b82b6)))) (q (q (q (w 0x297e1b384c294bb 0x882530c15b0359 0x88626d84d3047e 0x1dfa531c23f09b5) (w 0x1edc1764a6588ae 0x29a60b381d294cf 0x59c45e85c704ad 0x29b6110874c94d7)) (q (w 0x3c2537c4690a4d 0x89413140f187ee 0x27040bb815d031a 0x29c61fe855a9383) (w 0x73a539c1eb0ce5 0x29de3138a758afa 0x230253cc2050601 0x154c4eb4a7b8922))) (q (q (w 0x29f652e862693af 0xaba53fc4e909a5 0x71c24549a99352 0x12542b24a818ab2) (w 0x2a160b387829507 0x7e00f8021114d 0x29fa010c4fd0ac9 0xd4c43d48a789ee)) (q (w 0x22560f48894950f 0x2a26017803b0cd9 0x2a2436a802b0cf1 0x2a2e1a984b29513) (w 0x1c0a4fdc34f13f5 0x4d42124a85950a 0x22c1c54135869e 0x1b5406086b8951b)))))))) (q (q (q (q (q (q (q (w 0x3043624a8f8e2a 0x24b2548c7210dc2 0xec3684a938116 0x133421f4a958e56) (w 0xc1c305862f0712 0x11dc1ef893e887f 0x2a5e0de81ac899b 0x58254cc1bd05f5)) (q (w 0x13c42ac4a9b833e 0x13563fc84d4953b 0xa820dac1b50a29 0x1fe60c6823904b2) (w 0x2a7e16684871539 0x122a439c8730849 0x1ff42ac81ab092e 0x122424b8a5a9543))) (q (q (w 0xd441af875c94b7 0xf841f186ca9547 0x2a9e0cf86ec954b 0x2aa636483b10d19) (w 0x2aae3bf83b10d39 0x104c556c0930bf9 0x1c6c1f186b2955f 0x2ace24184be9563)) (q (w 0xcda55ac18d02f1 0x14042b24ab7863a 0xf601e86769573 0xe6a55dc3510849) (w 0x12642284abd8126 0x228411182ae957f 0x1af41f787809583 0x137c3434ac3954a)))) (q (q (q (w 0x13a42ac4ac58d16 0x2b260dd8160958f 0xbec4508acb8326 0x2b3e18386fc959b) (w 0x15a306c60d06dd 0xafc17c4057804a 0x15640d2848a95a3 0x2b560d2870695a7)) (q (w 0x1d2256bc2bf02c1 0x2b0c1f24ad9834a 0x2b6e14d82fc87cb 0x225a56ec48b0ab1) (w 0xbea44bc497034a 0x4ac4f24adf858a 0x2541ca4ae18762 0x1b7c0d186ce95c7))) (q (q (w 0x149a572c5310a6a 0x2ba62798ae792da 0x12ba575c34f0845 0x2bbe0f48aed88ae) (w 0x12c2578c2c505ed 0x17842bc82eb11b2 0x236621286270c42 0xce418d80050025)) (q (w 0x4e1a8804d084a 0x2676241899d1195 0x2bce22f8493097d 0x2bd627782c90ab1) (w 0x289a57bc29b15e1 0x120c2ac4af9851e 0xb6e16d855a95f7 0x108457ec3e10db1))))) (q (q (q (q (w 0x2c061ef855c95ff 0x1b9a581c49f0ac9 0xd02582c6cf0a6a 0x130a19fc33f0ac6) (w 0xa2c1804341892a 0x1c941d58692960f 0x1a5c1d5874e9613 0x1c341d586909617)) (q (w 0x2c3e1458a26961b 0x1a7a588c1c302c1 0x1e2a589c3a50756 0x2c4e58986a9074e) (w 0x2c563b383b10d35 0x7e458bc28705f9 0x2c6e2bc8a8a9633 0x2c565898b150ee1))) (q (q (w 0x2c7634c83a70ea5 0x1b4a58fc5fd0e81 0x25c1324b21827e 0x2c960de81609647) (w 0x2c9e0fa82d705ed 0x72626081c902c1 0x2a22594c49d0ac9 0x136a595c36106ca)) (q (w 0x75c17b4b2d8a02 0xe742958b14965f 0x2cce10c81609663 0x2cd614e82c305f1) (w 0xf7c59bc8d70961 0x2cee1a7893c9673 0x3440784b3d8076 0x12ee0e384ba81e3)))) (q (q (q (w 0x273a41ac40b1069 0x124c4bc49cf89fa 0x29160a18a4492f3 0x200a59fc14b1481) (w 0x50c59a4b4189ee 0x25ae27e896a966b 0x25fa5a1c40d132d 0x1244559497f89fa)) (q (w 0xc8628183209567 0x2a7a472c11311c9 0x27dc4e24a9f82be 0x2d1624b86ec93ef) (w 0x28ba4ffc49313fd 0x126c47a4a2f8252 0x246e206891a91eb 0xce25a3c1c10915))) (q (q (w 0x2d261838351005e 0x2d2e3c681190d95 0xbda5a6c4830e11 0xb4c17b46458c8a) (w 0xd443454b4f8502 0xd4435c4b518ec6 0xa0417b4b538cd6 0x5825abc16116ab)) (q (w 0x2d6e1438b598502 0x6b25aec16d02c1 0xc1c2214b5f8912 0x9c0b181de96c3) (w 0x1d8c183879696c7 0x2d9e16b816096cb 0x26f25b4c40107a9 0x11b42254a97952e)))))) (q (q (q (q (q (w 0x2db6250845296d7 0xd4c36d814f0cd9 0x115c3d54b6f869e 0xb540b04b718f2e) (w 0xbea5bac2d116e7 0xf8c33e4b77964a 0x2dee206834496f3 0x255a5bec08f0215)) (q (w 0xbbc2ac49578266 0x2dfe0998a4685df 0x2e0633f83530ead 0x13f4293823f04c5) (w 0x2e16250892a9707 0x86c1304b878a0e 0x2e2e0eb82609713 0x2e363c984570f4d))) (q (q (w 0x1d325c7c28b0e9d 0x67c5ad48ad915a 0x2e4e26e87cc9723 0x5425cac1bd10d9) (w 0x2b5a5cbc36306c2 0x8145834b998582 0x2e761c883be9737 0x24fa5cfc15f0355)) (q (w 0x120c49f4ba187e6 0x235610588d49747 0x20f25d2c5030cc9 0x124423a4ba78122) (w 0x2eae10f84d49753 0x135e10f850309ad 0xf525d6c4890ab9 0x124c43e4baf8806)))) (q (q (q (w 0x2ec6205856490fb 0x13525d9c4f10039 0x19925dac21f0a06 0x26e450a4bb7973e) (w 0x2ee60ae818b032e 0x26e21aec35d08f5 0x1d3a23dc3210316 0x7d418048ad915a)) (q (w 0x2cbe15f8b2e9777 0x174a5dec2a905ed 0x34c1ed45d38b52 0x2f060fc82f6977f) (w 0xf72438c4a310e1 0x1ac00f4bc3881a 0x7e07280e300d2 0x15ca034c50109a5))) (q (q (w 0x2cca035c0bf017a 0x8245994bc58346 0x2eac3714bc78406 0x2f2e1f980d89793) (w 0xdba5e6c1c1127d 0x13c456e4bcf8756 0x2f4e245893e97a3 0x2f561da83bb012d)) (q (w 0x2f5e10f821909e5 0x2f665e881c71539 0x136a5edc1eb0cd9 0x5c45994bdd8a06) (w 0x2f7e283826304ca 0x28525f0c17108a5 0xc1c36a4be388ca 0x2f9e2808bb097cb))))) (q (q (q (q (w 0x2f0a030c30700c1 0x1fc45b4be98556 0xaba45bc2750756 0xe7c4174beb8592) (w 0xcbc0dc81870636 0xbac17687cf0846 0x176430e804b009a 0x61e2d0859b0b0a)) (q (w 0x1584146816d04c9 0xc6e0c681608373 0x1d52197c28b0cc9 0x1bf22c2c40b0822) (w 0x12fa417c75902ce 0xbda5f6c5270aa2 0x12240b04bef8416 0x2fce46081ae97e3))) (q (q (w 0x11145fac7b303a5 0x1cfc21b8307005e 0xcf43a6874102ce 0x158427b84fb0e8e) (w 0x273c29389390df6 0x120c25d84b90e92 0x19dc2ac86ed03c2 0x30435e443782c2)) (q (w 0x2fde07d87f10977 0x83c5f7886d086d 0x58221bc2f7040a 0x2fbc21b8bf989de) (w 0x149a21bc2f7040a 0x10dc2af84b517f2 0x10de5f782f7040a 0x10dc25ac2d316cd)))) (q (q (q (w 0x13dc274852697df 0x2fee18385f097f3 0x1c4a25dc0cb0975 0x2ffe3a68bfd8a76) (w 0x11945fc8437058a 0xa545f8443797de 0x12fa5f7c4370536 0x147428d8bef05de)) (q (w 0x2d9a177c4370abe 0x146e21b829b052a 0x159228ec5210ab1 0x10ca600c4bd0852) (w 0x12de2b182f3096e 0x12dc17d84310989 0x1564291855d1802 0xbbc21b851b0a3a))) (q (q (w 0x10dc14d829517e2 0x146e2498448896f 0x10dc14a829b02c1 0x300616285588a3b) (w 0x10dc25f85210039 0x2fbc28e82d7040a 0x51c1b3401d968a 0x12544ca84b707fa)) (q (w 0x156429084c5097e 0x1474102843705ae 0x2fec3a044c597de 0x1cfc3a38ae30176) (w 0x1b4c34b83dd0e8a 0x12dc177829d0516 0x125424985630a46 0xb5c2ac8521097e))))))) (q (q (q (q (q (q (w 0x14741028bef086e 0x35456042ef898a 0x10dc14584c505de 0x2fbc28e82d7158e) (w 0x14ec29b871e85df 0x22c03d869a896f 0x148455981ae898b 0xb5c10284370ab2)) (q (w 0x740e58bef0a3a 0x147416b855d05de 0xf8c3a1401d97de 0x19a2177c6b70e8a) (w 0x752093c127024a 0x1c5a28ec5a10b72 0x148634986cf00fa 0x1314348807d0dfd))) (q (q (w 0x1c1c55b86fc898b 0x2ade16982f88a47 0x2432560c8f70b41 0x59c3ca4ae38892) (w 0xac3694b458e1a 0x2fee1b1834097df 0x300e575803b0fa9 0x25a2602c08b04a9)) (q (w 0x4ec17d49698a06 0x302610e89ac980f 0xbaa197c281065d 0xa2c1304c0b83d2) (w 0x28462318a10981b 0x3f2607c03b1115 0x2b044b34c119582 0x79c01587ba9827)))) (q (q (q (w 0x170e2e18650982b 0x19be471866f0e6d 0x53c471c1fd05f5 0x306610182fa982f) (w 0x14f439281a50f39 0xc1c19c4c1b8a82 0x124424189be983b 0x2dee24d8b7a937f)) (q (w 0x3ea60fc59b01f1 0x25943324c218056 0x308e2e587f692cb 0x1962612c3e70bd5) (w 0x1f041734659856a 0xd542f247c18a32 0xfac1f385ee8bcb 0x253e1d7894e984f))) (q (q (w 0x1da2612c3eb1849 0x59c2204c29887a 0x30b62b98c269857 0x3ea617c3ef0d75) (w 0x21f43b44c318076 0x14a243ec16302ce 0x30435d43bb8776 0x166c30e8aea9867)) (q (w 0x227e0de889e986b 0x114a2b3c0870acd 0x11dc580416f82de 0x15e440784b10846) (w 0x22a261bc5dd0bbe 0xeb42f748a989ba 0x91400b80b29873 0x7042ae42458482))))) (q (q (q (q (w 0x30f61af84b09877 0x156a61fc53f0ed5 0xa7c0b04c4189d2 0x28fe09c8a3e9887) (w 0x1dba3e5c34f0f95 0xefc4304c458a76 0x1114189845c988f 0x11545fd44458882)) (q (w 0x312612780fc88bb 0x159a5fdc20f17f5 0x10e422045678102 0x18e421c84449897) (w 0x2b22626c5750c5a 0xbec17c82950536 0x2bbc47687f6989f 0x7840e948ed82ce))) (q (q (w 0xdc018857095df 0x120c24884c098a3 0x315626286d698a7 0x135628184d504c5) (w 0x18562d586150765 0x1f1452cca5904c9 0xbac40385d900ea 0x3166103816098af)) (q (w 0x8c02c4c5b841a 0x2b9c11f8ae88047 0x90c120855898bb 0x318610d89ac98bf) (w 0x273a631c36d17f1 0x115451349cf88d2 0x140c6304c65873a 0x31a6276816098cf)))) (q (q (q (w 0x982635c207041a 0x1fc2120c23b0482 0x5b450c4c6d8076 0x58c03a826498df) (w 0x912638c1d501fa 0x7fc486424582ba 0x31ce27e828b08be 0x137e36384df0d95)) (q (w 0xba263ac02f03a1 0x31de39e870f04e2 0x1de263cc2710e11 0x1cba63dc5310a66) (w 0x31fe39e8c7d8a66 0x2a6a640c2710d61 0x320e13182190372 0x14cc642c52f0ef9))) (q (q (w 0x1e0429c87a8990f 0x322610f8c87990e 0x279a2e0c5c1042d 0x151441c4c8b805a) (w 0x323e1d2874e991b 0x324637d89e70da5 0x2a4c2cd82151171 0x10343b048b993ce)) (q (w 0xf841a88c938efe 0x166c30e8421084a 0x1eac38686e513ce 0x279c1f08922992b) (w 0x9bc0f68158992f 0x326617482eb04d6 0xad42ba81ef030d 0x309c6128c990572)))))) (q (q (q (q (q (w 0x166c30e85d90846 0x279c57f41ef93ce 0x17642ef859b101e 0x231e0f388c695ff) (w 0x231c3688c970e5d 0x325e37d8aff95fe 0x325a64dc96f0e15 0x109264bc6cd0056)) (q (w 0x1bf41a88c9d94fa 0x79c0158c97081a 0x231a64bc6f90d9a 0x1b6436883e10902) (w 0x1b5257fcaff0056 0x203c4f3842506a2 0x327e2ec85df0b36 0x1cac4f383511275))) (q (q (w 0x2a2464f88c70da2 0x2bfe64b8aff081a 0x79c138802b1285 0x2bfc39e870f0dce) (w 0x1b940158c949287 0x1f5421249439286 0x10341e3878095ff 0x1d8c4b38a8d0842)) (q (w 0xb42cd860b101e 0xbb43dd85d90bbe 0x1c3c37382710116 0x1d464143c78e7a) (w 0x1d0a641c56101fa 0x1d452c4c9587c2 0x15842be87e101fa 0x11542a28510992f)))) (q (q (q (w 0x14cc3a14c9f8986 0x10941a8873e9943 0x1034641859b0c3a 0xd2464f8aa29947) (w 0x189c32e8421084a 0x328c37681e7192e 0x1b4a64fc6d3081a 0x103464f873f005a)) (q (w 0x325a64fc7291942 0x327c3a74ca383ce 0x2ccc5c54c9f8ea2 0x1dec0fb81fb194b) (w 0x1584210891707c2 0x7ee10f874c83ef 0xd44653c40d0e7d 0x1d0a0fbc42503ee))) (q (q (w 0x320c299802d194e 0x7dc31387e10da6 0x6ec10841f78ea2 0x26e4297875e9907) (w 0x32542068c830316 0x189c210842506a2 0x1bb40f0802b192e 0x1d4464f81f70da6)) (q (w 0x108264acc8f03ef 0x152e28a82e90a96 0x166c3df85d90c3a 0x19542a54c9f8b3e) (w 0x172441b880f0bb2 0x279c5b18c048a97 0x19ac1f2895c96c7 0x1a2c0888131081e))))) (q (q (q (q (w 0x20e4271821692bb 0xc15885bf140e 0x2410a8063055e 0x301412980bb0036) (w 0x19b404589e712ce 0x9c464f854b12ba 0x1a2c08882a50ce2 0x3012001c3a50cea)) (q (w 0x266a2dfc967108e 0xa842ec88a10b36 0x9a40f0819305da 0xe0018688908f) (w 0x203c28a85450841 0xbb42ed85df0f7e 0x44454d86ed03ce 0x320c261495d84d2))) (q (q (w 0x109422a87a50692 0x1efc4078519122e 0x79c17685db0bbe 0xe944ae8a9b0dda) (w 0x3ca4aec2690222 0xd443b04ca7837e 0x32a62108423074a 0x259c21080df05d1)) (q (w 0x20dc2d1880f0bb2 0x267c1294cab8b92 0x9c464f854b12ce 0xb8436986fb0116) (w 0x103437e499f874a 0x158450e82ae995b 0x20c00c4a1d843a 0x3ec07c80e50112)))) (q (q (q (w 0x14bc3858a1d0176 0x108431387e10b32 0x1b341f782bb145e 0xe9413882790d62) (w 0x281c3854019844e 0x281e35882bb143a 0x69450ec5310d85 0x281c5b181e1145e)) (q (w 0x266c1d2854b193e 0x327c51686ad0d62 0xe940cf899f0032 0xabc0de82e08033) (w 0x78426187a485c3 0x146417684550956 0x166c1a487bf0bb2 0x12ae07c89490b3e))) (q (q (w 0x279c1c683330849 0x177c2cd860b101e 0x103463b87630bb2 0x30c15787810562) (w 0x94c10a84ab0176 0x1b9c138808b1956 0xe9400c870f0d96 0x14bc4b787388033)) (q (w 0x1c02199c5610e7a 0x267e206899b8a66 0x22404180bf0ae1 0x1bf401d80fd01f6) (w 0x189c0ac87e1133e 0x10840f281e304ee 0x1ac41f78a2f145a 0x164c066499f874a))))))))) (q (q (q (q (q (q (q (q (w 0x18c299856d8ada 0x3f407c81650062 0x152c5168c0504a6 0x267c138808b193e) (w 0x9c45164593874a 0xe942c986cd0d5a 0x28e401d87ba933f 0xb8420682270ec6)) (q (w 0x59410a85710f02 0x2ec05f80bd0186 0x32ac2558c0504a6 0x1b2c37382710116) (w 0xa941d2899f0e1e 0x18a401d8c92940f 0x14bc2724a2f93ce 0x17ac32883290a9a))) (q (q (w 0x9bc1358a390aea 0x7ec17044e583c6 0x91c48c874c83f7 0x15840fd8219055e) (w 0x1d4156826283f7 0x1b4c05d856101f2 0x189c3f0852f03f6 0x1d4435b83ef0842)) (q (w 0x3f20fdc74f074a 0x58c03a86518a3a 0x24662b0826104c6 0xc144a7834d10e9) (w 0x50409b81fa90eb 0x211c5b14c938222 0xa944cf86b10d5e 0x28b43568c9f0a96)))) (q (q (q (w 0x1b1a2a5c269074a 0x28b4170821f0a5e 0x14545d584de8d5f 0x9a42b0861f0f7e) (w 0xcc1a68c2c89bf 0x10941f2840d0d72 0x22404184df0842 0x1abc05d80f901f6)) (q (w 0x327c356854b0506 0xccc1d28269145a 0x152e45082e089bf 0x12ac12980bb042a) (w 0xe94134808b1956 0x1e7a357c6cb0e7a 0x1ea40d188478a6e 0x1bd24cfc2e1043e))) (q (q (w 0x6140ac8c51033e 0xbb407d85190566 0x17843f087bf05d2 0x1bd60d886270c3e) (w 0xcc22a861b01f5 0x1e942b982070986 0x1d8c1a6834f0bde 0xfa41f68349081a)) (q (w 0x1bd4210842507ca 0x2ec25580890106 0xa341418161133e 0x1b2c37386af0e1e) (w 0x9a41d284df0e7a 0x3ea255c74f0067 0x165430444df8f5e 0x3360328373019a))))) (q (q (q (q (w 0x19c438083511959 0x186e0d286ec8b2b 0x6c032800b0ad9 0x77c37646af871a) (w 0x7840138163039a 0x170603185c08deb 0x22ca3d7cad90dd9 0x69437686e903ce)) (q (w 0x19f24cfc6710e0e 0x2d8e0158a89081a 0x30b64f387af8f5e 0x327e298899f0a66) (w 0x28e4656c61b0d05 0x10941878c251932 0x9ac0458421071a 0x11fa64cc2eb05d2))) (q (q (w 0x108c0db84a90652 0x7b465643298a9a 0xca4613857503c6 0xe8c1cf852909ba) (w 0x60c1358c99073a 0x176430e82eb05d2 0x167c2cd86631082 0x14c44cf8c9f0b3a)) (q (w 0x60e2b082af0562 0x32620f6c4650985 0xd7c0f7447f8a62 0x1bcc0d286830f32) (w 0xe741d1852b08ca 0x95c17586f508fe 0x207c42085d90c3a 0x14c42b0859f0b36)))) (q (q (q (w 0x8540b08c9f0116 0x2d8c0f3880688ff 0x67c0d186ed0d06 0x14cc298808b08fe) (w 0x60e2988183133e 0x1a143bd840d1545 0x14ac22a8465095e 0x108c21082e5073a)) (q (w 0x207c2bc861d04a6 0x15842cf85a10b36 0x224a23fc08b13ce 0x189c376827f0bc2) (w 0x16a421181a50b9e 0x11fc33885950e0e 0x279a23fc50d02fa 0x15360f384a99582))) (q (q (w 0x166c2d4c39d1499 0x29362b084da933f 0xe8c1cf83570bdd 0x326626d874c984f) (w 0x251e045894712cd 0xc2a2e9c5d30579 0xf1449045f38be6 0x32b601584a8993f)) (q (w 0xac4034caf83ce 0x14c4297879a9963 0x230e18388c29967 0x293465ac52f0e99) (w 0x13961cf84e4949b 0x1d44526c2ad1499 0x176449786b6996f 0x2ec37d89670b36)))))) (q (q (q (q (q (w 0x26d62b089b49973 0x21a431386f512c1 0x8fc294839d0842 0x2a9a4b0c561042a) (w 0xb9447b4aa78076 0x3f449688f78b42 0x32ee0d286ed0076 0xe7c4f6c9ed0651)) (q (w 0x10841a6834b197b 0x176430e82eb0846 0x32fe2ce859b0cc6 0x32fc4f3803b0c35) (w 0x1b0c65d88d104d6 0xb8410a808b0d72 0xe8c65e461b8a62 0x39417584210656))) (q (q (w 0x165c33185d90c3a 0x259c4d9859d0b36 0xca2468c2bb0116 0xe8c1cf852909ba) (w 0x18741758421073a 0x16742cd86630bb2 0xf6c65043298ac2 0xca407e4cb7996e)) (q (w 0x5840d18a1c9977 0x94c41b85d9125e 0x1af250ec2150116 0xfbc65ec6ad081e) (w 0x10343c04cc1954a 0x251c55380c30ec6 0x23dc4f34aa79526 0x23de045803b125a)))) (q (q (q (w 0x2584294899f13cd 0x25860458561047e 0x24d24cfc92313cd 0xc1618283a3069a) (w 0x14a265bccb70ea1 0x2ac2944cc397ae 0xb841578263048e 0x752662c2910ac2)) (q (w 0x1f4c4f34cc782c6 0x33261a8802d0846 0x1e92658c1e71961 0x267a665c79713ea) (w 0x267e3bf8b63074a 0x33361d289230c51 0x19aa667c7a30d8a 0x334631489e70056))) (q (q (w 0x1c0421087d314a1 0x334e42786b10dd2 0x108466ac3a50d11 0x2d4c4fe4cd79952) (w 0x2d444fe4cd98d92 0x335c66c83ef0f56 0x1c3c666878093fb 0x1a12666c7ab0d96)) (q (w 0x2a8e5518679069e 0x117c3ac83510d01 0x10841ce89cd1546 0x118c0b0445f8846) (w 0x3376232816099b7 0x11543bb84391855 0x17ac4e689f70c56 0xd6c1ce839f0ef6))))) (q (q (q (q (w 0x108c210835f06ae 0x167c2cd86310c3a 0x15843768b6313ce 0x1c040d2867d0ef2) (w 0x14c4299852f0ef2 0x30ae09c814b0222 0x1e940f6c20b03d9 0x26d41a4835f02c2)) (q (w 0x14e406187a91366 0x1c3c34587810116 0x218c1f28c2b0d96 0xa7408881430296) (w 0x187445e845e9857 0x279c2d0859b0b72 0x117e5b186fb0ac2 0x273415f84650391))) (q (q (w 0x2a8c1ce81ff10da 0x158421184210692 0x30b456a41c9853a 0x1bb40e486270fc2) (w 0x1d8a0e4c53108be 0x724387868b1992 0xe7443284528393 0x187460e84250d82)) (q (w 0xb42d0859b102a 0x2d4c35c86c7185a 0x14bc1f786b10cd6 0x15d222fc5610a62) (w 0x12cc11381b703e2 0x115443b81611296 0x1e5c1ce89cd1422 0x205430e8c1d084a)))) (q (q (q (w 0x17bc2d0859b0af2 0x22c016830513ce 0x1d8c5a883e907da 0x117c365870f0d16) (w 0x30ac1e1840d0392 0x50c2b0811110c6 0x1b4c14e81390296 0xe9449141b78272)) (q (w 0x1dfc3808c2d0393 0xf9466685310a66 0x44461641f18222 0x268c0c88452844f) (w 0x30740d1870502c2 0x1c1c385802d043a 0x89c33885950dfa 0x117e2b085310a5e))) (q (q (w 0x1c3c3458c8b0ec5 0xabc15f866495ab 0x1bf438585ed0176 0x117c113884f0ce2) (w 0x199c56a85310a5e 0x27f4313861d0fc2 0xe0c0f883c3081a 0x6dc36985610222)) (q (w 0x6de09c814b0286 0x7c65cd84651665 0x1e4a22fc8631665 0x3074431807517be) (w 0x18743f0866701fa 0x32d43a84ad58c4e 0x2eec44781609857 0x30b6013802b0dda))))))) (q (q (q (q (q (q (w 0x27f41a8802d15a9 0x14bc206875f0d0e 0x2d9256ac21f190e 0xce4431807517be) (w 0x18743f0866701fa 0x27f43b18b510c4e 0x1a2c6168c87081a 0x2b5610f821915aa)) (q (w 0x582312c0bb0c49 0x1bb44478c2d965e 0x1f8407e80271512 0x218c13089fd0c4e) (w 0x322e2b0826300ea 0x1e8a492c0c31249 0x5b46164cdf874a 0x279c3834c2d84c2))) (q (q (w 0x7442dd85310b46 0x68c376802b03ce 0x151c23f4ce1833e 0x5840c182b9056a) (w 0x14cc3d782150136 0x33243af41838a62 0x874643870b081a 0xf7c670852f0306)) (q (w 0x44439487510cee 0x60e65b815301d6 0x229215ac6f513cd 0x9c43ec447f86ae) (w 0x1c3c3d5808b074a 0x10343bf473d8e7a 0x108465483a50fb3 0x6944a186ec9953)))) (q (q (q (w 0x1f844f3884f0e0e 0x14cc3d78ca90c4e 0x60c39e83830a62 0x44465b83df042a) (w 0x2b62001c1830006 0xec39f41838a62 0x87430d82bb1976 0x14341e9840d07be)) (q (w 0x186e045852f0a62 0x1d7c15d803b1975 0x60c376861b0d8e 0x14bc298840d07be) (w 0x60e1ff87290116 0xc0a081110df6 0x1bb230dc751196e 0xccc15285930032))) (q (q (w 0x50430d873d0e9e 0x32dc1ef81110006 0xffa001c6d3042a 0xaba00cc131081e) (w 0x1004199c0ed01d6 0xe65b80190006 0x67c0e084c10de5 0xbb41a481e102c2)) (q (w 0x20dc40785d90846 0x85404582530b92 0xf7c08887290df6 0xa7c14b8269196e) (w 0x287439445938006 0x2a9c0b0461b8df6 0x50430d86cb0e1e 0x9a408882150b26))))) (q (q (q (q (w 0x164e001829f052e 0xccc17083d307fd 0xc65b82970b26 0x10840158cd48b27) (w 0x17240ef880f0dda 0x22c5498253004e 0x225c0f982ec8e7b 0x250c31386ed0bc2)) (q (w 0x1be4338884f0842 0x4441c181410e7a 0x9a465b801907be 0x64c3fc82151136) (w 0x164c11c82a10332 0x12ac0a941f38006 0x32dc00c811103e6 0x152a0f9c5930006))) (q (q (w 0xa8619983ff07a6 0xc15081f30da5 0x1cd2001ccb70032 0x19dc298802b1946) (w 0x1ea20f9c4210c4e 0x1bb40f984ab908e 0x644599819f0346 0x149c1ce80ab04ca)) (q (w 0x158408882910a52 0xc5eb821f07be 0x19da0f9ccb70282 0x32dc00c811103ee) (w 0x7de64781410006 0x25742108ac50fbd 0xf7c088874f074a 0x9a465b81410432)))) (q (q (q (w 0x7cc10f81f7051a 0x32dc20087290006 0xf4c6628c9283e7 0xccc15083ff02a6) (w 0xc65b801903e6 0x32dc00c86d28007 0x2f7c4b640038006 0x149c05581f104ca)) (q (w 0x7c614485610a52 0x2f5c0f88ad50da5 0x218c0a580190222 0x6dc1448cb70286) (w 0x275c29441f18006 0x1b4c645856110ca 0x98c13082af0156 0x10341e9886303e2))) (q (q (w 0x52c0db83ff0512 0x158408880030286 0xe3a28cb70032 0x1dda00cc3bf0a51) (w 0x83426141b79692 0x1a5a0f8c36308ca 0x14c43a841f3874e 0xec54941f78e92)) (q (w 0xffe40887f48543 0xe0c262807f0d1d 0x196032856c8a97 0x249c07e86af0715) (w 0x189c30e87e10c16 0xec07e456d80fa 0x88a357c07d0b27 0x2d8c2a6473d9882)))))) (q (q (q (q (q (w 0x1bb436c87010cfa 0x68c274879a8a9b 0xac44547af8ffa 0x1a1c0b386f30fbf) (w 0x21843c984650e16 0x58414f8a010a56 0x158429c853d0f5e 0xa5c29447f58dda)) (q (w 0x1bea3fcc56109de 0x1fe43fa88978116 0x5042a686d30feb 0x88a2a6c39d0222) (w 0x226e3fc829f10c2 0x1ebe29c853d0f5d 0x7044a1c3fd0ab9 0x275e206816112bb))) (q (q (w 0x1054206854d0e51 0x58416689d68a9b 0xc3fc854d1136 0x1c2a2a6c39d0ac6) (w 0xddc1f849d7914e 0xd6c1ab8a8d0842 0x166c0c388410c3a 0x279c54982310b3e)) (q (w 0x2d8c04581e71962 0x88a553c7010cfa 0x11a2562c56114fe 0x149c47d81ab0906) (w 0x5740af8af509de 0x2a9c3fa80b1158a 0x158c2b080dd0282 0x1bb420a840d0222)))) (q (q (q (w 0x5823fac2150a86 0x310244dc7f91136 0xff44e94aa787fa 0x2f5e2068aa70446) (w 0xd644b3806b0bdd 0xdc2ec88d90b36 0xbac1ef83e907da 0x1dec0f48869100e)) (q (w 0xb24645c16103e2 0x22c5eb82b1059a 0x10342b187010d7a 0x2f5c0014c938dda) (w 0x7a43d04bd78ac6 0x1fd41548bd69947 0x1fd62a685630006 0x1b4a5ebc4150da5))) (q (q (w 0x31023fac4150fea 0xdbc210873907be 0x167c2cd88410c3a 0x50433a802b13ce) (w 0x32de0458111059e 0x248e31483e31245 0x1be43978cb70d6a 0x1fd465bc1110da2)) (q (w 0x1054376840d0a9a 0x15363a285630006 0x120c1b48043067d 0xccc2ae81c10356) (w 0xcfe20a82cf0282 0x1fd600a829f016d 0x32ee20a840d0919 0x331629c853d0f35))))) (q (q (q (q (w 0x14942a884750355 0x158465d82cd02c2 0x14961ce87f90ac6 0x322a664c5390dc5) (w 0x158c38086bd0116 0xbaa645c6ed081a 0x21042ec836f1946 0x22c4b3859f0b36)) (q (w 0x328e29c86c686df 0x21a41b781e90e11 0x2d0465183e30186 0x158c645816103e2) (w 0xb2416682b10dda 0x10340888cb70da6 0x32ec3a284150dda 0xcfc20a81530a4a))) (q (q (w 0xcfe2b180030a9a 0x11dc24484af0ef5 0x13043bd436f8aba 0x108c641834906be) (w 0x56c1b783df0a9e 0x19f416781110ac6 0x11943ee877a86df 0x189c325836f1666)) (q (w 0x19f45b181e7192e 0x1bb420681110e5e 0x11542b08529082a 0x14e43d0436f944e) (w 0x1f7629c87388a9b 0xdbc641c5390e99 0xdbe148821f0282 0xe741b78cc90db1)))) (q (q (q (w 0x322e2068415043e 0x1dd465bc5390f11 0xc2068c8b1977 0x322e19f821f0ac6) (w 0x147c599818b0681 0x1dec2ae855b0912 0x109448b83df0692 0x79c64b86270842)) (q (w 0x1034397867d16c6 0x2ac1328c83082a 0xa44376811106de 0x87c0a082cf0ac2) (w 0xdbe10f8cba8683 0xc645840d0682 0x1054369833f0ac6 0x289c0e088528683))) (q (q (w 0xccc05589d30aba 0xb3c1a0826304c2 0x158414885630006 0x12242604341867e) (w 0x335620687429917 0x338610f81a31989 0x338e10f8c8319a9 0xcfa672c21f1905)) (q (w 0x68c0b04ce799c6 0x64406c89a919d3 0x98405587f9144e 0xa441a08ce704c6) (w 0x10542068561067e 0x1d0219fc5630006 0xb340b043418822 0x2342b5858c9353)))))))) (q (q (q (q (q (q (q (w 0xcfe19f8340811b 0x2d8c65581410d79 0x9c40458a9304a6 0x1dfc380872f074a) (w 0x2c022c6c1110db2 0xf2c2e24ce78906 0xe94138894704a6 0x32bc34445c58116)) (q (w 0x44437d8caf8b8a 0x17ca675c2150dda 0x59c1b5835706b6 0xe2c1c6842502ca) (w 0x207c420861d04ae 0x22c4f3859f0b36 0x19d437c83a50056 0xcc40888ceb0e76))) (q (q (w 0x10820b2c2150dda 0x1efc407851511a6 0x231c1b5c5db0bbe 0x1b9433683a504e2) (w 0xb3c0b286d10d9a 0x158c00181110282 0x1bb419f82150b1a 0x1d3a0b2c40d082a)) (q (w 0x5622f9c2150b8a 0xbac13c8277056e 0x234e0f487e704ef 0x1c241b18c5b18a5) (w 0x1c2c383821d11a6 0x20c62885390a7a 0x17843f08a5101f2 0xf8c06184210c4e)))) (q (q (q (w 0x17cc427870d0d62 0xe9449145f38822 0x1cec35a86f919d7 0x1b822f9c5f319db) (w 0x1f9c28c81e108ba 0x187c2f087bf05da 0x9c41f184210c4e 0x1b3437286ad074a)) (q (w 0x5940a985f30da2 0x1bb420681110b1a 0x158c001833f082a 0x9a44494165842a) (w 0x16360f385e1192e 0x120c2f9c5370ef1 0xe940f389e50ef6 0x1bb43bf877d0cfa))) (q (q (w 0x120c3ce4cef88ee 0x14e43d34cf18f46 0x1a14241868299e7 0x1f763ee872e99eb) (w 0x59267bc5390f35 0xe944f2416599c6 0x11dc3bf867d0ef6 0x1a1c4f287a099c7)) (q (w 0x11dc67983a50a72 0x19bc26d8ce319f3 0x15740e081ab0906 0x15840a08333059e) (w 0x33ee376840d0222 0x333a440c3631101 0x333e362870907c6 0x1b82440c5631101))))) (q (q (q (q (w 0x8bc2e04cfd999e 0x1efc4b3851519ff 0x17642ed80310b36 0x22c0f487e70f76) (w 0xad41764d0184e2 0xad62b185e10fc2 0xad432e89f10a31 0x30140b181670eee)) (q (w 0x1af41d282711956 0x1b643bf87010e5e 0x15d24f8c5630ac2 0x9bc13585ef056e) (w 0x7a43f3835505d6 0x171401b8d009a07 0x9c41d281e90f76 0x120c67e45c58116))) (q (q (w 0x14e429e85c50d86 0x234a680c3a51246 0x3e4384808318a2 0x17843f0848314a2) (w 0x108429e86270e0e 0x340435883e30186 0x17143624d01874a 0x9c449188810a72)) (q (w 0x78413b4d05874a 0x33f41b18c531102 0x3e40418c5111a6 0x1c1c2f087e114a2) (w 0x30c210853d0c4e 0x340468286b107c6 0x33f2041c3a5082a 0x1f9c28c81e108ba)))) (q (q (q (w 0x187c2f087bf05da 0x9c41f184210c4e 0xe9404186cd0d5a 0x1bb420a82a50e9e) (w 0x20c67686d08107 0x44467d815313e2 0xcfc20a86ed081a 0x11760b285630006)) (q (w 0x3146146828302c1 0x120c33784db19f1 0xb3c2ae81c10356 0x4442b081410666) (w 0x314413143338dda 0xf8c4924c518ac2 0x249403a8c50924b 0x6d2676c1a30d6e))) (q (q (w 0x157467cc4dd07be 0x14f43a44cfb8ab2 0x1b4c1d28ced19fb 0xccc20a81110e9e) (w 0xcfc0b2845d19aa 0x1e120b2c5630006 0x5943a243338a7a 0xeb41d7847e82cb)) (q (w 0x3ec21084230192 0x21c040859b101e 0x231c60a85d90bbe 0xd54452433f8056) (w 0xc404083ad075e 0x294407c84210846 0x17642ef859b101e 0x20606183e30fce)))))) (q (q (q (q (q (w 0x2042ec8087183d 0xd02040c0c30fce 0xb344ae416582ca 0x11fe39e82ae88bb) (w 0xfdc16780d313a6 0x1194245473d82a6 0x226c0b080b10a4e 0x1584274821d0382)) (q (w 0x33b629b874c983f 0xc60f8d018e92 0xc1c2bb4c1f8ac6 0xec1a787470116) (w 0x1cfc47d86fb0e96 0x121c241889b073a 0xe0c0888561183e 0x15de2b180030dda))) (q (q (w 0x1d7a60fc56114fd 0x2b12682c75b0a6e 0x158c001857715ea 0xd3c39f457782ca) (w 0xbac2ee85790962 0x7040d54ac583d2 0x26604c87f49a0f 0x1bec3a383071299)) (q (w 0xe7428f873f0892 0x156c0b080730132 0xabc05d83d313a6 0xe0c20b85630ac2) (w 0x336c49c40738382 0x22f4174879104d2 0x16842cd85b90bb2 0x1d74384803b13ce)))) (q (q (q (w 0xac41648551158a 0x704683848300e6 0x1cf40a0811108ee 0xc3768383082e) (w 0x2662bb81650ac6 0x1fd62ae83d3055d 0x12fa401c5611005 0x24e62b18465041a)) (q (w 0x3f419c83850849 0x203c39f803b069e 0x17642ef859b0cce 0x95a1c2c1e905d6) (w 0x6745468163099e 0x545008463073a 0xba43c8826902c2 0x21042dc85d9117a))) (q (q (w 0x16842cd81e1103e 0x22c4f388070b3e 0x2b1601d87090f42 0x2b1449cc93902c1) (w 0xb3440183850e7e 0x26457a87f50562 0x105c39e81110aee 0x158c00186ed0706)) (q (w 0x1b4c3a2872902ca 0xe1629c875e8133 0xbc47945778eaa 0x1a1a39ec67d0ef6) (w 0x15f40e88539005e 0x12c42a648038c96 0x19bc2bb873d1006 0x11dc68384831546))))) (q (q (q (q (w 0x1d6a39ecc1f0dda 0x2b1a562c7550a7a 0x29f42114cdb8552 0x342e2ae83df1a13) (w 0x1cf457a8cdb0445 0x79c01788b28e7b 0x34363aa867d19b7 0x336c687c5390d0d)) (q (w 0x1f743768d0d070a 0x1cf415782b11682 0x158c00181650222 0x26409b8105081e) (w 0x1dd460f8cb68e7b 0xc04c840f0e7a 0xb345d640998ac6 0x335c1f18cd88e7b))) (q (q (w 0xd444ef88c6975b 0x1dfc380867d074a 0x33d4463870693bf 0x189c2f0853d19e2) (w 0x120c56289df175a 0x31e46784cb7894e 0x15e4176853d0962 0x2eb431386210bc2)) (q (w 0x32dc551866f19c6 0x19c263cc6ed08ee 0x231a65bc68904e2 0x1d5433c8bad1022) (w 0x32da66bc6fd0ec2 0xac417582e903ce 0x2eb431385e11286 0x1bb463c8cd713be)))) (q (q (q (w 0x1124604885298f3 0x2d2439c873308a6 0x2eb430e86670a72 0x31e4395872f0cea) (w 0x1bb42b1856108ba 0x79c01787b688bb 0x1d5c42a867f1126 0x4c409b845d0e62)) (q (w 0xe0c0b28111082e 0x26437685630006 0x1cce1fb8bbe88bb 0x145426784dd1201) (w 0x854309865d151a 0x32ac12a8253056a 0x1ae40458271074a 0x158436a86fd0ec2))) (q (q (w 0x1b9451786c88f6f 0x19842d049018e1a 0x24040f4834f0cc3 0xd3c46c49018f46) (w 0x9c43e14a2f83d2 0x28bc370870912ce 0x28bc37047c3874a 0xba42ec859b12ce)) (q (w 0x1c225d6c3a504e2 0xac45d68bbf945e 0xf4c3e184dd0ab6 0x1f0e1d2840f0176) (w 0x7a41a78c370fcd 0x2eb415086e0975b 0x1f8c28742a184e2 0x1c2401d81e9069e))))))) (q (q (q (q (q (q (w 0xabc10a82a10d9a 0x1f8e01d89e68543 0x17642cd8a2f0dc2 0x31e61d2827105d2) (w 0xa841588555177e 0x103c48083a50f86 0x11544ee455588ee 0x277610684251203)) (q (w 0x17642cd87e30da5 0x134a3f1c27105d2 0x120c0d54bbf8ac2 0x155465bc4891957) (w 0x1ccc20786ed0f6e 0x201c1ef89128aab 0xec04581e91806 0x244e38686e50f46))) (q (q (w 0x31e417483df0901 0x2362240c3a504e2 0x7a41a7886907be 0xa8415884810e12) (w 0x1edc48983a50f86 0xac43f142a1881e 0x12061d2827119f6 0x1efc0e889750a21)) (q (w 0x1084313861f0afa 0x15742ac83df09ba 0x199c60e47c38ac6 0x1f3c382861d11b3) (w 0x1bea489c34908c2 0x15543db874f0902 0x1ccc20786ed0222 0x8d40ab845a8f6f)))) (q (q (q (w 0x18d419a84c909ce 0xd2c18185ab0c9a 0x10841bb8307069e 0x1874546838d084a) (w 0x167c2cd87bf1082 0x22c4f38875074a 0x1cac54a873b0df2 0x150c08887b70da2)) (q (w 0x1fd20abc40f0dda 0x176417482b1196e 0x8540f4859b0f0e 0x22c49687bb13ce) (w 0x1d5c38188550076 0x103c0ab86db0e62 0x594088809908ba 0x26637685630006))) (q (q (w 0x1d2c0abc1e912c5 0x55c64b864a866b 0x1d2c22ec03b03d2 0x1b4c23b82910b57) (w 0x44439f8635996e 0x14dc3a4464d8dda 0x2b1c23a8d008df3 0x3194212473b8ac6)) (q (w 0x177c2bc880f0966 0x7a41a782eb0bba 0xec15489188f6f 0x1edc49c82910dc2) (w 0x1cec15882cd0e7e 0xa44088864d15ea 0x54c3a287290dda 0xe0c20b80990e66))))) (q (q (q (q (w 0x19360b285630006 0x2a8c3378a770849 0x644513839d14be 0xa4437685630316) (w 0x257459947b782c6 0xbc33a47b78f6e 0x15f417581d30e56 0x19bc21286270bc2)) (q (w 0x289c1ce8a5f1546 0xb340b0818b0322 0x1bb42b187b70562 0x32ec0b182190522) (w 0x4dc1318265043e 0x1934098840f020e 0x59408885610522 0x193604c85630006))) (q (q (w 0x19bc67188030669 0x297c54e84770dda 0x15dc0b0818b0322 0x87c2b18a9d0382) (w 0x158413282630432 0xcd62b082630552 0x58410f81c11539 0x87c3ee4577855e)) (q (w 0xcd62b08263066a 0x5843dbc2cd0aed 0xdba401c28d0506 0x4dc4018263066a) (w 0x158420b8105020e 0xc1c181650222 0xcd632680990ac6 0x1be21b7c21909e1)))) (q (q (q (w 0x260c3a5874d0906 0x11dc369873f08ba 0x21d620783d30aba 0x2a7423b85ab0da5) (w 0x70439f85ab9956 0xabc10f8219153a 0x21d620786ed10ea 0x1b4c48cc03b1231)) (q (w 0x13243c949398e7e 0x14441c6838b060e 0xaa449c495d874a 0x103c376811110ea) (w 0x59439485630006 0x1d1404c83350c9a 0x1e8429b87989273 0x5841e98c3a92c7))) (q (q (w 0xa0c4d489758aee 0x193419a8939051a 0x2662b180030132 0x297a19ac15b0f6d) (w 0x5c05b464d8ac6 0x1ede20b83b902b6 0x1cfc1f083511045 0x209c3a286d30cee)) (q (w 0x39c3db80750ea2 0x4440a98a8901a6 0x39e08280bb054a 0x1ede0a0810501b1) (w 0x24e60ab862315d5 0x188e57586231295 0x280e1a78a0315d5 0x1d8a53bc2bb100d)))))) (q (q (q (q (q (w 0x39a632c5850a66 0x1ede0b286ed0f6e 0x8cc195834d13d9 0xba4211842106fa) (w 0x14c407180e505d6 0x198c2ec861d0a5e 0x3ec2ce859b0b2e 0x1aec15d83ef0076)) (q (w 0x1cb43a987730dae 0x5043db840b0ece 0x44405d810501ce 0x1434376809902ca) (w 0x1e941f0877a81c7 0x190421184b301cb 0x7442dd87c5101e 0x39e3768aa30cde))) (q (q (w 0x8ce34583e10cf9 0x2a242b188c501cd 0x1dd2195c4550dda 0x165e3c6837d8a66) (w 0x158420b88010656 0x1ede20587408657 0x4c40dd81c10656 0xcae04c81650222)) (q (w 0xaec1a881e71051 0x1dcc33d86bb07ca 0x103c3b3872d0ea6 0xcac414c1530826) (w 0x1bb404c81650222 0x27b60f48a028657 0x280e3bd85330f49 0x16943134c7993da)))) (q (q (q (w 0x14c21180b70b4b 0x2942029c1110692 0x2a5435a8737186a 0x2de63c86d10e5e) (w 0x1304369803b00a5 0x158c63280b7040e 0x115409b86ed0222 0x15841dc88491002)) (q (w 0x105c1f285970282 0x1302029c1370282 0x1edc0294c3598b6 0xcac0a082e10382) (w 0x57c04c816501c6 0xd44409889280a7 0x2a8c3378d0881c7 0x6ec462832b8dda))) (q (q (w 0x1bb454485630382 0x2bf657e86e698f3 0xcdc30b83250605 0xc441bd88150766) (w 0x3ec43d85ed0b42 0x2ec65343b386a2 0xf7c1198afd0766 0x143420b8c6518f2)) (q (w 0xece3768a890596 0x31e40df83df01e5 0x3ce16583b301a6 0x1d9c3c6840b06f9) (w 0x26c09880f3037f 0x2bc04c81650222 0xd4440940af80a6 0x19ec1f280e281e7))))) (q (q (q (w 0x103c3b3872d0ea6 0x44405781530826 0x9a4376809902ca 0x70461a40af80a6) (w 0x108c57583490eda 0xfbc49785df101e 0x1cb43a987730d76 0x1e92071c15f0ac6)) (q (w 0x1dea165c6c50576 0x1f9a1bec6c50186 0xe5a1d9caeb1022 0x38e08880e30ac2) (w 0x222401d84df125d 0x1cc43ab86bf0816 0x38c3b3878d0db6 0x2a40578141026e))) (q (w 0x44402982690162 0x14e376809902ca 0xd44054c5330cf9 0x18742118b51015f) (w 0xb1c4d240b18b36 0x27b466e8a0281c7 0x2ec07186ed08aa 0x58c0b101f6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,623993719151244479538979348567),(3,18943791114692872001869711597862772806),(9,3925385817382702699704222881551757502893400078),(12,75264709168096399968370840),(14,139104932995265),(15,47189459980612944594928172468646584326),(16,136905171386551),(17,62870636653085369849487502),(20,12322888955985366491143),(25,12656157512229294409952039167337458671168623726349814160089120),(30,96217938911248),(31,9113623914304152846481),(32,13892968607),(39,326707962702462331201356305528479584297110),(41,41875732741880701561091357099607466137),(43,53199082463666751791022216),(48,56831271426894235342291427456484769871),(50,27203893362069565578756102),(52,16376553687),(53,1841989291971141638),(57,104090668690196582247004508985201772490181335398561528125539483679),(64,164715442902793734541450898402417024688157),(65,189339731855489343918035923805184062609836566576111648),(70,25993897478173524536410118),(76,554664542298685871834401022039),(79,47525417885100442990887960881211252750),(84,119856432128016),(87,8043429003209692815439),(88,849340764978486248955902098870106475076035362695187505016700578029582),(91,23021327174146000107048702230743332277622216712224),(98,8043744272225300602907),(102,282277532887434866873424109578),(113,1103484725190959258),(114,9298239996914467348573),(115,343044507118254901574377904612168752693262),(120,76472638611294281631244428),(121,11843246595068223815697),(134,1013412731167154318),(135,1657452763560935472),(147,684626314707345437),(154,34155733468823776722681870),(162,725165861937872960),(171,111225344855148633803726895),(172,222104838832168),(178,554664542852110719191522484377),(183,1108016365720428713),(193,12656163631735322770966482103058313103534243557763482571243551),(195,390660275879453973731857242031436790374414),(218,36574286124867380446691360),(219,6774894325927765439244225722310673),(220,8228072111824878903446),(223,1135030266365739094),(228,10588976087196683132960),(246,9187564047073396924585),(247,170157302114685851523690327612365885022222),(248,9187564047073329619089),(249,83569393999959),(251,2064618),(253,2810231492178969154982879280533766782927429664),(272,135256239194294),(275,389320083781145367065453020752526772199455),(281,9298140877039728304144),(282,7626493056676983223126425174900808),(288,1107989424464371878),(290,6973684499365963677840),(296,2066283061725920280590),(315,1000352270272561263605262319645),(336,1551071084913337604852822497648550002243630241817335029792),(346,8782835505935229478751349927837727),(357,9298239962829606625341),(365,1139544860908757149),(366,1139539913106366621),(368,76169411027718040785748122),(375,123159933321309),(384,869297544769175725),(385,220457719136328),(386,3579060206902842753046),(388,8892402629445894406317),(397,101716906573991),(400,73450729886136926427529384),(404,3200495894282560330908636892433255713198276640),(405,4868288394207445935432128887259150),(406,61147003124512628533347499552801423432),(407,76171403528286727845634226),(409,128657893621851),(410,76473708517959602951004314),(415,164712784345390116691446738668560207568913),(416,14966972502),(430,309519165997517736970058792977),(437,794833976715825522382461141024),(438,131957033582769),(439,9150688575522101190835),(446,8855419025868774957083),(450,133054732132430),(464,1824024375511933004),(468,222109000089699),(473,279803768724178326555694850080),(477,9187586568371209437337),(483,23021137582418458063300927204140927319380278378513),(498,1135030266030686301),(504,37480131907821365445066780),(511,794823399574314764282249355344),(539,1139547611097211064),(543,124825834094778407486939215),(546,891425031574052344718489354278),(558,303562447249340927036117274681393094590495),(559,7121285486749557350568),(565,76171477306280565729444048),(573,73450729886136926427553966),(574,72542670448848202592682128),(575,626472923628087601743783166106),(576,344404970754785708229317968983110321561632),(582,8043627195683594027164),(583,1135039063466533051),(596,26296165934664915385311246),(597,138554707361916),(602,139101174472872),(603,15704998003),(605,981870484633411611),(610,963870386016215063),(614,1139516821147066461),(618,9298276039460147052694),(619,134156727574711),(626,2329486769183284233854053591976429839652656454960001982511),(647,1020099166546597742856454406176),(653,135256105353447),(654,157783073013774),(656,7896044219949998620695),(657,827014676003959742973000204302),(658,42041886238873100078847140780762669145),(677,6715326495140123959319),(678,133057014005851),(682,23112760255324260705155275759527220136375734509600),(683,139102985822317),(691,1751930493697449994),(692,1053948428227641518),(693,216055242899462),(694,7159913445895689054319901505978393),(695,213308745809960),(696,222652312666118),(697,224851335921670),(698,224853617901608),(699,626472620216036571570293244058),(700,3481969),(701,1932159145617358880),(702,3547439),(703,750248187656341085507639566350),(705,3285257),(706,122609975640142),(707,3514641),(708,3547409),(710,8782835534949449108957408553738254),(711,3449113),(712,3547417),(713,10551893420373096783894),(714,67404329706930085462417462),(715,138553499271264),(716,3547421),(717,3383583),(721,3514655),(722,1589853683737419790),(723,33853797224871843798024232),(724,1855602349998571552),(725,104090618504042337725573537803907590182202558713251626590717468704),(726,3187043),(727,133606636503223),(729,3350823),(730,10551785325735635525646),(732,3481903),(734,1508754259519782934),(735,26296202859673312393682970),(736,34456525915544701768908806),(737,3055923),(738,1349350272047731707527124855967409183794659359),(739,2548015),(741,3547447),(742,36269877760486248263516184),(745,37478951172067865624117276),(747,8523265060698026549423),(752,3547457),(753,3187015),(754,282284485022626469272672149576),(755,1139543212648366288),(756,3318099),(757,222656742391880),(758,3579064710499651502097),(759,224306009833544),(760,3579060201952221806617),(761,128657491124314),(763,1139544861915447469),(764,3023183),(766,122060220588182),(767,3514703),(769,3187027),(771,623980117333645621125818089628),(773,3383639),(774,284755528881373903497283764246),(776,3514711),(778,36271058496239748084465688),(780,29319845722916825407619104),(781,2141126100512984864626907672155624416345325599),(785,34156139369260889183739936),(786,1589855882760675350),(788,86441553801710807428620317),(791,3383655),(792,3449191),(794,23112771405696859240220863867629506711456837918752),(797,1360143716006101039),(798,2089306092920087586909012038434833),(799,34155069322960886986653713),(802,74960522106096258035064984),(803,133606837903582),(806,72846340929960534911352976),(807,1139546510109139101),(808,1734165097308804530190),(809,123623216985036756825120782),(811,93696068076206599713513494),(812,1842040971433844776),(815,869289846577012881),(816,1292595222710714416),(817,3416445),(818,9298276041113441042610),(819,3383631),(823,8855301942176215605295),(855,86441406191725022686732313),(884,6715398548333900587023),(885,8892402629445894381713),(888,8264925050529462878257),(889,1080959577744744497),(890,130845172359183),(892,1917043),(921,139102919286941),(925,1139547610761912508),(926,1139543211641364653),(982,1360113478899326993),(983,1139547607473168475),(984,1121520015226888345),(985,2941231),(986,9150621011627119288416),(987,14967070806),(988,9150666047626010296409),(989,19647110820264355939139598),(990,10551974489564368805902),(991,3449209),(992,36573843362462369485094960),(993,344405803104563590158899900413751131897870),(994,3383599),(995,3088671),(996,36573216146123571549315086),(997,299615645461932311582263738393),(998,36574286124865180886564896),(999,12986944725439260139551),(1000,13872496542763753201752),(1001,2892063),(1002,1589788262728384526),(1003,3088695),(1004,1117015317026898010),(1005,1117027963626176743),(1006,133055538266176),(1007,14508844000472858901004305),(1008,3547423),(1009,3204920325163522443958986769555488),(1010,202863116935182),(1011,11806425149669892284448),(1012,8855419025868775497821),(1013,2482463),(1014,12987016787981636935697),(1015,15705260218),(1016,10551947470165694996494),(1017,8855198355534348337206),(1018,76473265958251212253388978),(1019,11437526296992653131814),(1020,9335174020214291865753),(1021,139104597016749),(1022,16980541613),(1023,113643491673817066601381971),(1024,9187586561773468582041),(1025,76473708517960702663803033),(1026,139104396099819),(1027,19647258394216945615552526),(1028,851266649557827642),(1029,869296444452176025),(1030,130857387671767),(1031,3514721),(1032,2892097),(1034,3481935),(1035,1085473625417785504),(1036,2744623),(1037,1139516821281800360),(1038,1139543209829400736),(1039,3449143),(1040,1292586425543950368),(1041,240188175866838093827227697166),(1042,138553096355898),(1043,86322065391674),(1044,343041848763675379760410887837053023019040),(1045,9298010295745849467036),(1046,76169447916704787734986908),(1047,8486430115490425069607),(1048,1139531664957218976),(1049,106115288629401),(1050,133605361385687),(1051,3383607),(1052,36574286084320138514333728),(1053,2629943),(1054,968375087236792470),(1055,1292563883072208918),(1056,3449175),(1057,2810143),(1058,26599578080260235488083990),(1059,138554169589875),(1060,12013764757),(1061,869298093920985248),(1062,9150548936445525671993),(1063,9150593984536427307062),(1064,29319845722928921377816598),(1065,128105185640615),(1066,9150593972441799458873),(1067,869298644482203801),(1068,106114953126063),(1069,129207516127374),(1070,213310893555784),(1071,9334921794992907550880),(1072,1139547611231617208),(1073,106115422945453),(1074,9187573042176412975271),(1075,1139516821147631770),(1076,29319845722916825407553568),(1077,102815008776282),(1078,1085473625686343855),(1079,111230030526305587991805976),(1080,135255031406767),(1081,1508759207389298720),(1082,23112760236267783279868938658829628566479292604448),(1083,9298280537558256320614),(1084,299615645461891771489036132384),(1085,24181431293125797785845777),(1086,609139345005006495825550237735),(1087,1139543209829310624),(1088,40047780573870877247992664220605284384),(1089,26599578080260235488075790),(1090,1135007723425087518),(1091,13208413754460270542886),(1092,8265123215508995563547),(1093,14508844000472858901004302),(1094,74962293218737005958398120),(1095,8781519474430888452238),(1096,8486340030308973068315),(1097,11806208971939372072977),(1098,4169450606597081784334),(1099,100061396852759),(1100,106115489964192),(1101,626472923738894164226626388121),(1102,8486484158686758821927),(1103,1135011022429954204),(1104,102816753819802),(1105,170977212547086),(1106,3099395317538511470598),(1107,16980582643),(1108,1693488165703065656),(1109,113811198697502),(1110,138555110080629),(1111,16577650802),(1112,135797337145398),(1113,2398346971951317385230),(1114,233649442512934),(1115,4464580488031405129753),(1116,3793191907711497171982389562564622),(1117,16577683610),(1118,1360143716006092814),(1119,13872496542762075086873),(1120,130857655812270),(1121,108202661326189092844003375),(1122,72846562344933164710232208),(1123,96718529974000387191210001),(1124,13872496541113814548536),(1125,1139544862318485724),(1126,136343804387383),(1127,136352327213111),(1128,93547067322744540695497999902986719993756970301759514),(1129,1000352270272777440785355505693),(1130,1085473625686335657),(1131,139102986403949),(1132,15237474523479833960462),(1133,130857454854183),(1134,34457706651298202730954770),(1135,8264825944947636494359),(1136,1139544860908855483),(1137,869298093920878737),(1138,10551947485558790660121),(1139,2029367054480852697110),(1140,76171514222288910711308504),(1141,13872496542762007986201),(1142,299615645646426766220475121711),(1143,134706416238771),(1144,9187586552975295127721),(1145,4169450593401801400334),(1146,138554573152463),(1147,1764765249691197736207032028233759),(1148,16175079631),(1149,1108016365720486062),(1150,74357424232830200660156566),(1151,106115020226720),(1152,1085498363892015185),(1153,136355885326525),(1154,101716906614956),(1155,74960522106096258303393944),(1156,1121531562246783191),(1157,1094477526070509718),(1158,74357424237336549335089320),(1159,72241804093543345127047342),(1160,106115221528736),(1161,22016466733618656133815063979789296172454050521102),(1162,139103322226907),(1163,12987016787981636993041),(1164,552176874861291890692277403679),(1165,129207314809039),(1166,12986944727638752886809),(1167,1139544861244612796),(1168,26599578134303431016529942),(1169,240187873930778806523334483997),(1170,29319808829410534100279318),(1171,10551929440923711389721),(1172,135256239202487),(1173,1108016365720494255),(1174,16926990841650492131688462),(1175,11806479192865420607517),(1176,986391685037965471),(1177,1693488165703065688),(1178,29319698144468883111936022),(1179,869298094524833945),(1180,279807093454708262015361998880),(1181,1292586425275514912),(1182,29319698112917294823981070),(1183,1139540462862344379),(1184,10551803340134145040406),(1185,9335115473969026138268),(1186,5756068777307792465944),(1187,26296202859679909463449626),(1188,29319698112917294823981078),(1189,13577312604388730871887),(1190,26599578080272879938953242),(1191,12987052816778052313120),(1192,12987052816778924392473),(1193,869295894494970001),(1194,126455716888743),(1195,1139516820946149533),(1196,869297544769020057),(1197,1139516820946133145),(1198,62480652985207991611096309552948830230),(1199,34156139369260889183813712),(1200,186345663063681015952492138896513174126841887908429855),(1201,133057015005296),(1202,5111781312737610555299656023556270),(1203,10551929453568162258970),(1204,8965986915168185295014),(1205,136905506611381),(1206,131957033582759),(1207,138555110113523),(1208,12322843926036474355726),(1209,11437373169657520209951),(1210,5132063715389053130074412379701416),(1211,1585381974309797920),(1212,1121528814205984976),(1213,15839617255),(1214,10551893412126692425745),(1215,1121530462130938039),(1216,14698602650),(1217,16308986039),(1218,14765744335),(1219,9076798002144061350041),(1220,9076626847213796335785),(1221,16510771317),(1222,26599578134303431016529945),(1223,12654610566797003505678),(1224,1108007568621101079),(1225,132506655113399),(1226,1085473625619144864),(1227,135255702618319),(1228,135255702642895),(1229,119858982264886),(1230,1139543212648267957),(1231,22655762208471110525519659470318856701797946621983),(1232,869298094457725081),(1233,133606435258599),(1235,1085473625686147217),(1236,1139514622124392616),(1237,8892402627796627103889),(1238,1139545961963888818),(1239,9076838516946374041750),(1240,986391685037965469),(1241,29319845686869884500394006),(1242,1121529912844837045),(1243,15704924334),(1244,1094477526137757862),(1245,1085473625417711761),(1246,1121502422705299632),(1247,9335137998013805895825),(1248,74357867166361550826356886),(1249,135255702692062),(1250,136904970133726),(1251,135256105378014),(1252,1121502421899804825),(1253,139104060407981),(1254,9187586561773535764633),(1255,76473745650164369345388712),(1256,1139539913106481325),(1257,1139547609687875765),(1258,842273747780214938),(1259,1139547607137140790),(1260,76473745677192017913512105),(1261,1657454962584191024),(1262,7140004939521645462168960393478176),(1263,337596333140211198628894377436905245892640),(1264,1094478076094898330),(1265,134702725243034),(1266,34156139337730741036646417),(1267,10551929453568162258958),(1268,869298094524833937),(1269,1121502422705299616),(1270,279805884528888647386187292704),(1271,846837428425006340030243004438),(1272,2765595972714448305100629678882613789651755040),(1273,15973834861),(1274,1121531563320656103),(1275,136905372819687),(1276,1661881594719895584),(1277,34156139369260888915304480),(1278,7140032177226189398194071995605024),(1279,16712081639),(1280,1121523315305160857),(1281,138554573013104),(1282,34155991763778151360233489),(1283,188590529578632172867576463945922932974553002733330464),(1284,10551929440923711381518),(1285,9335174032858675609781),(1286,255041945181199808572126609425),(1287,16926990841650492131713038),(1288,9187586561223779950761),(1289,1080961229026295952),(1290,76171514222288910174060724),(1291,76171514204269010885206196),(1292,74357866968202067710476454),(1293,15839617231),(1294,2085364709111680576203263823991715307404394527),(1295,135256239218869),(1296,133606636576990),(1297,133606435250398),(1298,999920078253678749),(1299,1121523865061097655),(1300,57128644878783260614418486),(1301,128655075008566),(1302,37782510927659966457446429),(1303,5131994357496891653403386308845600),(1304,1945608371512672288),(1305,299610809242050439560963653672),(1306,1747432393037717551),(1307,1824007878944710662),(1308,1819489987075645487),(1309,122060489056415),(1310,1139544860908757171),(1311,869291496448450713),(1312,869287647553724561),(1313,869298094323531929),(1314,106115020071065),(1315,869295895300276381),(1316,15532703509397612847192),(1317,869295894964723857),(1318,122608097124477),(1319,1360149213027115022),(1320,10551947455322220896270),(1321,1008906933858443360),(1322,5829873742162616893457),(1323,71939277558301696560709776),(1324,747790139455502046056832950286),(1325,9335169526511208620205),(1326,238047489024014),(1327,72846562326918766200750224),(1328,15704998057),(1329,135256373878965),(1330,9150566907408158613594),(1331,2398328957552807903246),(1332,11142297321521979711502),(1333,3800277004654618001422),(1334,135252413956210),(1335,75264709168105197135134888),(1336,9335151502766045102236),(1337,6862837375892594237487),(1338,238047489024038),(1339,309504656636945369757439410190),(1340,1085473625619234989),(1341,132506923253934),(1342,194067023912974),(1343,139104933036275),(1344,9335151511563211866289),(1345,135256105271503),(1346,8486511180284925698087),(1347,34155069304946488477171729),(1348,927828394320977935),(1349,13577312602188029493265),(1350,12617969311018801094687),(1351,7600896314770914394139),(1352,8855274911783164182555),(1353,26296202859679909463449614),(1354,7600923336362504347663),(1355,9187532497135517229232),(1356,106114684657824),(1357,102816418226344),(1358,9335169527061367193780),(1359,9335169527061300076717),(1360,1139544862184259772),(1361,1080977169931051089),(1362,1134992874514653275),(1363,76473745663671872041484444),(1364,9150287705671201398812),(1365,9150566928848098377817),(1366,122060220588191),(1367,14429905055),(1368,8264979100320718872634),(1369,1139543212648366256),(1370,126456253825191),(1371,1139516820946329760),(1372,133606636503255),(1373,12986944725439192760337),(1374,1108007568553730207),(1375,1108014716520554662),(1376,157783140196366),(1377,1135026963334570077),(1378,128657491869774),(1379,1139547611231781052),(1380,12081045672),(1381,12416614577),(1382,7121289991998586224794),(1383,7600878270131204579382),(1384,869297544769216672),(1385,76473561182700542774075564),(1386,1544941102567041349070034406995397192809094168139431936031),(1387,869298644482097320),(1388,12550791274),(1389,1121502421899878560),(1390,9335151511563211866284),(1391,1139516821147615392),(1392,36574175493945280184918033),(1393,609138438974792178836193001640),(1394,95118360027166),(1395,75264709168105197135134887),(1396,5111783788617652277633343510970535),(1397,12987016787981905813536),(1398,13577348635934797389872),(1399,1360184397399375886),(1400,1139516821147680944),(1401,1121528814205984944),(1402,1139547610761617589),(1403,9335174003719671251113),(1404,1121523865061089449),(1405,1139544862318485692),(1406,9298140884736309698590),(1407,29319698112917294823948302),(1408,139104060145757),(1409,135255434182863),(1410,138550948642846),(1411,9187347846252058771629),(1412,9150422813659485626426),(1413,136349643120727),(1414,9150404799260976144438),(1415,1121523865061171383),(1416,103915929870504),(1417,1117015863091470423),(1418,1117015867252736089),(1419,869295345208991904),(1420,869295345141883040),(1421,15680241426590918377489),(1422,7896134288640320413774),(1423,122058072834134),(1424,123708011454494),(1425,74356833941526189824000152),(1426,12685050024),(1427,1139516820946280621),(1428,135255702618287),(1429,8892344068353730928655),(1430,16309215410),(1431,7121285486749423100071),(1432,74357498204473872100819033),(1433,842273747646120104),(1434,1121502422637977753),(1435,111230510447942460804562992),(1436,111230510303786039700488240),(1437,279803768576604355822398685198),(1438,279803768576604364068803043354),(1439,106114214731921),(1440,139104933011634),(1441,135255702593743),(1442,9150620988537844391975),(1443,16108069098),(1444,100949106403997718168330257),(1445,9298167905236373741599),(1446,9335119983613550919734),(1447,1139516820879220912),(1448,9298086833846011830353),(1449,7600761199081552486428),(1450,869298094457921712),(1451,7121289989798959087784),(1452,869296445190406312),(1453,106115288719532),(1454,824257699600760999),(1455,1139543212782600378),(1456,13208337187767973437478),(1457,67403444263210696227151887),(1458,9298194954321929101383),(1459,1139516821281865896),(1460,1135030266299637916),(1461,74962477695186041887326374),(1462,135255433797798),(1463,58336611359628461123166238),(1464,9298276032309361516649),(1465,869298644012302493),(1466,106115557032093),(1467,869293695941542048),(1468,8043428987816261165072),(1469,1058466322915647630),(1470,8191178615430451511449),(1471,869295895300268189),(1472,8265069165717538734161),(1473,9187523484988258820246),(1474,135255433863343),(1475,15503646895),(1476,9076892560141902586022),(1477,9076626847213796335791),(1478,9150675058121249792105),(1479,106115288719480),(1480,869297544836341935),(1481,74051171000359422397972512),(1482,1085473625417834669),(1483,72845492303137862524829848),(1484,106115557187752),(1485,9187564022332975931565),(1486,1008928926641356951),(1487,15704957102),(1488,9335115474518849102011),(1489,9335137998014611202235),(1490,9298276039460147069106),(1491,968375087236792473),(1492,16175169771),(1493,76171477328801309490880695),(1494,5131915129334377348525698933186592),(1495,15101296859),(1496,135255903920343),(1497,76473708765689468830515373),(1498,9298276039460415545527),(1499,76171477328801312644939950),(1500,623997044508743027778053873833),(1501,869297544769167533),(1502,869297544769200304),(1503,16376553695),(1504,869298094524981417),(1505,14698537114),(1506,1058448729051652264),(1507,7121285486199533084817),(1508,5111781312735544317300865888043038),(1509,9335065932719830827163),(1510,1139531664957333677),(1511,103367622207080622914215958),(1512,626472622208523650349258932396),(1513,76473413581743947922235564),(1514,1121520016837296279),(1515,14966972446),(1516,626472622208523650349258932401),(1517,5829819707764255350814),(1518,16308953266),(1519,8523238036351483216022),(1520,1108016365720494249),(1521,623997044508990757093707776169),(1522,7600770183740147687454),(1523,133606636478679),(1524,120410416324795),(1525,1139513522210095258),(1526,5132066198221267045563043935617200),(1527,86864572850191),(1528,1139543212782157992),(1529,15973433518),(1530,1616818657659502606),(1531,86446239585456102966550542),(1532,1139547611231748280),(1533,1085495067438227601),(1534,1523827),(1535,1982650),(1536,1139544861982597307),(1537,279803768724178316658479456278),(1538,11437373169657520111647),(1539,869298093987979409),(1540,1139545961963937973),(1541,11806425149670160719904),(1542,9187586540330844307622),(1543,23878056036510077672480790),(1544,1771099117852869967886),(1545,215418191336774986836469825550),(1546,19647110815760756311769105),(1547,1013416031648342161),(1548,869298093786661009),(1549,136351186878555),(1550,12322888959833724805134),(1551,139104933011679),(1552,10551749296938616569873),(1553,15975425339125202829350),(1554,1824026575072108616),(1555,15052980062244955627537),(1556,8486466101956783431719),(1557,2064626),(1558,609124836899114547624117919916),(1559,7895909093815544946774),(1560,10551893420373096783898),(1561,7895909072372517560347),(1563,794833976715789493584905240608),(1564,15053088153034193207368),(1565,139102986404013),(1566,13577312604388260708369),(1567,128657222451259),(1568,1139547611231649980),(1569,1121498024121827481),(1570,133055268962363),(1571,76473745663671871773016216),(1572,86440299278989811010232334),(1573,108211921663782136115421222),(1574,59485386982811606304085794889891381286),(1575,136902151209120),(1576,8228072113474347671702),(1577,1139543212648169648),(1578,7896026205551489368087),(1579,40877493286858936635993479202956632078),(1580,1085466478122434705),(1581,132503232192657),(1582,5111783788617652277633343510962343),(1583,139104060121269),(1584,1139545961963905205),(1585,76473745663680668939780273),(1586,1135029716073955406),(1587,139104529866933),(1588,1139545412208001192),(1589,9335156016812576350353),(1590,86441553765684210439553055),(1591,609139646203511338684223185065),(1592,6125995876361002837852704026648590),(1593,616566985941803192001534238888),(1594,1360130521396797457),(1595,792357794553648545187936829472),(1597,15705260157),(1598,119859653353536),(1599,138553096405056),(1600,6715317470896962609180),(1601,1982555),(1602,133055537717338),(1603,16913416410),(1604,1135026965415649459),(1605,9335137999663073198253),(1606,309521583258879161472656015392),(1607,136345952133207),(1608,10552357352161302282254),(1609,852710757257265679330725661490204272690326109813801249938237752082463),(1610,1544941102567041347708904939311636991984362297166934573073),(1611,8782835535256033999974307333398542),(1612,16510238834),(1613,9298276041109346861110),(1614,29319698112926091990794254),(1615,230284353616495751679690620950),(1616,1785981),(1617,133051376689180),(1618,609123023399700154339734945960),(1620,7140022266146067064092308141244433),(1621,1139543212782108844),(1622,26296165934664915385311249),(1623,337584036057114147179276750505551369338911),(1624,19647258389713345988182033),(1625,16242262141),(1626,1982589),(1628,3691784832007348643738381636075551),(1629,133055941132384),(1630,1004388484850630684),(1631,26217079579552459030390946346051427142674413944864),(1632,76170554586208780323364894),(1633,623997044508873633816582217907),(1634,16242262107),(1635,166037463359502),(1636,133051510906910),(1637,76171514222286703902457958),(1638,343045836346191254486187847551220120289311),(1639,41210936098294595000270728518506381343),(1640,5801155427461321985286155127750687),(1641,22655773358853015157723951698907151598095811477535),(1642,14966972506),(1645,2914878330610391449617),(1647,9150665986049667965015),(1648,842273747646128219),(1649,41210936234486738852458205677273612320),(1650,102816619585627),(1651,1139543212648005725),(1652,129205167095976),(1653,299610809315886946104511815709),(1654,1982571),(1655,2821381867936063741724245345009457217793433632),(1656,9335169524304802873450),(1657,136355683172443),(1658,9335119933581074186256),(1659,133056611303515),(1660,74054860457265503704383520),(1661,626468993438280442822187745312),(1662,1917019),(1663,35365286342613526883942406),(1664,1982698),(1665,435580206971843425134040709903526664601629),(1666,133056612122702),(1667,15906717870),(1668,29319845686878681667207182),(1669,5132033994245507867300639449284622),(1671,133050571382800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1951300,get4 s1951300 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1951300 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137e37385330db1 0x1bb46328a890162 0x3ec05d80e28163 0x16ec23285a302c2) (w 0x2bf40f381d101ce 0x14a454480b10466 0x158440084550772 0x1ca437681110262)) (q (w 0x38e14b8c428163 0x14c0b284170162 0x31240e940b18262 0x17842be87e11126) (w 0xc4430a40e783ce 0x109419283e70c2b 0x189c19b83390846 0x19ec1a880e70c02))) (q (q (w 0x1d4c37f87730dae 0x26c058840b0e5a 0x2a2428680990222 0x1d1437681650262) (w 0x2640b281111052 0x278c0b040b18dda 0x115405b846501b2 0xee42b088010a52)) (q (w 0x105c1f2873f01c6 0x50409b87450f6e 0x59408880530162 0x1d92029c6ed0132) (w 0xcfa058c7730a66 0x19e41f080b784e2 0x1b5437e872b0ec2 0x38e20985850ec6)))) (q (q (q (w 0x2a2098c5eb1471 0x2bc211862701ce 0xd440f38d088153 0x2a419fc671015f) (w 0x1c3c05b868a8153 0x137c05487ab0f02 0x152466d40a99512 0x1ede30089708c2f)) (q (w 0x185c3c0870f01ce 0x2a41198afd06a2 0x104c54480e318fe 0x2a608880b10b2e) (w 0xd4431386170845 0x1b5c33d8a8901ce 0x1cb43a986ff0ee6 0x2a4205840f0ece))) (q (q (w 0xd2c45240a98222 0x108c05e80bf010e 0x166c40780fb01fa 0x17642ef83ad075e) (w 0x24bc1f78a2d01c7 0x1dc442686bb0076 0x1d4c37f87730dae 0x38c49746178e5a)) (q (w 0x1dfc35e8271145a 0x38e4cd803b0a66 0x204e159834b1465 0x108c21081e303ca) (w 0x18741768c77129e 0x9c4528859b0bb2 0x1eac3c0870f0d96 0x31fc26f803b01c6))))) (q (q (q (q (w 0x185c20583e518ca 0x2a40a08137037e 0x2640b2811100a6 0x2643a040538dda) (w 0x38e2418ac68153 0x185e29c8ac50ebe 0x2a8c3ae8b390655 0x79c073864b0c2e)) (q (w 0x1b5437e872b0cf2 0x2a2420581110b0a 0x185e16786ed0826 0x20a61a880e71461) (w 0x14f43438cf5158d 0x129c414867d0a72 0x19b24b8c6ed0656 0x2a2419f8971015e))) (q (q (w 0x11fa057c7290dda 0x3ec369447f859e 0x7442dd85a312e3 0x7040d584830cde) (w 0xf7c2ae847f0176 0x2a241678617015e 0x104c20587f902a6 0x59408880a90772)) (q (w 0x3ea057c0530dda 0x17642cd847f8796 0x1d8433c80b7118e 0x161436a86fd0e56) (w 0x22a42ac46179512 0xd243418cf50bce 0x189c32e84230a7a 0x114c34048a9894e)))) (q (q (q (w 0x8ac3fb816302ce 0xba40f181e50ba6 0x22a42f085cb05da 0x20a4344867d04e2) (w 0xa942b18561067e 0xcfe16780dd0a86 0x199c07d83d1066d 0x108c313861d0fc2)) (q (w 0xcfc397867506a2 0xcfe37687330656 0x1b9433680f3118d 0x2a2419f86d10d9a) (w 0x1bb439984170c2e 0xc441e483f081e7 0xce4212832506f6 0x39c3008627066e))) (q (q (w 0x33d2188c54306a2 0x19f41388bad0a7a 0xf7c2ae83110d12 0x148c0ab8b4c8623) (w 0x297423b86010c96 0x19c4380835103ce 0xc461ef855d0622 0xc963db87e108fd)) (q (w 0xc44397867506a2 0xd442f087b68623 0x1b9436c866d118e 0x3cc18886d10d9a) (w 0xb3c39984170c2e 0x4440a98a8901ba 0xffc46340f38dda 0x1bfc33d877106a2)))))) (q (q (q (q (q (w 0x104c207872d0ea6 0x59408880af01e6 0x1d1402986ed0132 0x189c1278a74815f) (w 0x3ce1a784231806 0x157407d84770cc1 0xbac07983df01be 0xd3c01d8bad186e)) (q (w 0x226c24640df83d2 0x30ea079c3b90816 0x200422a89ed07be 0x93e2b08bad04d2) (w 0xc463bd853d0f31 0x1cd219fc3fd0e79 0xc44127872f0a7a 0x102c07981a3067e))) (q (q (w 0x203c177842281e7 0xd3c0f482eb0bbe 0xdee2a6877a849f 0x11941bd824f0fb9) (w 0x2d040b0829f1002 0x3cc15882cd1136 0x102c1dc87f90e7e 0x50408885610e82)) (q (w 0x30e2079c745026e 0x108403583c98696 0x203c07d894f0846 0xfc62ec85df0b36) (w 0xffe1f683e90bdd 0xf2621183c90841 0x1b2223fc4831285 0x37e5d6827101be)))) (q (q (q (w 0x1c34528859b0a1d 0x7a406f87010d62 0x108206fc03b069e 0xba44a784231026) (w 0x176430e81e303ca 0xf8c138859b14ce 0xdf43bd87a301f6 0x143e01d86c50e12)) (q (w 0x6aa291c39d072d 0x1536205833f08fe 0x171e0ea85c70fed 0x102c06f854d0a1d) (w 0x11fc36f40df8dda 0x2eb437086d90a7a 0x37c36686e504e2 0x1cda06fc6ed0816))) (q (q (w 0x187439a8aeb08fe 0xf8c528859b0a7a 0x1ad43688a950e5e 0x37e376840b01be) (w 0x143e01d81e91165 0x10841a583ad10b9 0x3241e585670846 0xfc21a5c94f0d7a)) (q (w 0xd2c05f857307fe 0x3f44a7805f010e 0x177c2cd880f01f6 0x1bec13882e90bb2) (w 0x1ca4369803b0e9e 0x1bb420580df0562 0x1e1c23f878480bf 0xba43f3853d0562))))) (q (q (q (q (w 0xec07d859b0bb2 0x1b6c42a87750186 0x1cfc02f87310d7e 0x4dc07987410816) (w 0x1bb402980af0282 0x14e04c81650222 0xe5a04cc3df0845 0x37e1dc80af8122)) (q (w 0x2a2079c4771a15 0x37e029856101be 0x15d4313894f0791 0x299c1348279192e) (w 0xd2e01d82b3056e 0xfc43e2800d03a5 0xd2c17588070bb2 0x87c26a434b8076))) (q (q (w 0x9a46448ba68793 0x104c5448a670816 0x242c2bf8cc687e3 0x14cc34544d5843e) (w 0xfc40f3854d8cfa 0x22ca1f8c6ed0816 0x14f433e457f8562 0x2a741a88cf50bdf)) (q (w 0x189c10f82190846 0x299c1348c97174e 0x9a45d346178816 0x1356048821f09aa) (w 0x79c330cd0f0cf9 0x102c19584a70c2e 0x104c544873f09aa 0xdbc5d3432b8dda)))) (q (q (q (w 0x58424486f286df 0x9a4146828314ce 0xf7c2ae855b06de 0x104c54484d50656) (w 0x2972195c6ed059e 0xcac369436f83ce 0x4441f887450826 0x104c0a980df00a6)) (q (w 0x31f2195c1650152 0x2ec4f043f18816 0x14e407d87390c2f 0x1092396c6270fc2) (w 0xfc4404872d0a46 0x19d4368872f06a2 0x2a2419587310e56 0xa94088856102a6))) (q (q (w 0x102c20986ed02ca 0x54e02980a90122 0xcae3c4852f0f19 0x102c01d84d5190d) (w 0x102c2098c6509be 0x1df423f85f287e3 0x64455985f289bf 0x3144599828d04ca)) (q (w 0x7a43bd84df059a 0x1af43be834b03c2 0x11fc3cd434b8ac2 0x14e429e8aeb0f42) (w 0x328c528859b0c3a 0x2acc3cd447f8076 0x62c29c853d0f42 0x2ccc14682650322))))))) (q (q (q (q (q (q (w 0xac4166850f18a2 0xbbc2b0834b08fe 0x102c048803b09aa 0x1d3c26a8cbb0697) (w 0x11fe376840b0076 0x68c5d6833f0621 0x2e9c6288269059a 0x137e2058091043e)) (q (w 0x3322291cb3318a1 0x11fc36d86d909be 0x59408883f10e7e 0x102c20980df0dda) (w 0x54c0a080530152 0x1cdc0f0830881bf 0x2bac0e987350692 0x31440b1853d0846))) (q (q (w 0x87c48585b90c3a 0xf8c39c85a10b36 0x2a54397853914a2 0x1cc439586b50da2) (w 0x2440a9814101be 0x1bb405484130816 0x4442b1816500a6 0xd8c241897880a7)) (q (w 0x14e445387228153 0xc140f740df8e32 0x54e20786d28283 0x30520b2c8a70d8d) (w 0x7be3bf867d04e2 0xc263928ceb0d65 0x11fe1d282710c31 0x75226fc6671691)))) (q (q (q (w 0xd341ff45f38afa 0x203c32987cf0842 0x6042e6434d8b46 0xbb40e982b3056e) (w 0x6062dd85df05d6 0x2fca2e6c5410cf9 0x14e02986198ac6 0x1e0233ac0a90d85)) (q (w 0x2812395c5410a6a 0x21845fc839d08aa 0x8460cb82108e5b 0x286239ac56308e9) (w 0x1f54210473982e2 0x15d413283ff00ea 0xadc134827902c6 0xbac17681d30566))) (q (q (w 0x14d43b142798ac2 0x1b1462986c28fab 0x202662987068fbb 0x24a2409c4130da5) (w 0x79c56048558ac2 0x22c38048a98056 0x14cc15e48c78eca 0x299c118827f02aa)) (q (w 0x55645982a50242 0x14e43b98c1f0edd 0x143406e8154857b 0x28dc2ea85d103ce) (w 0x22c07d88c70112 0x48404d88a901fa 0xae415e40898056 0x9bc13588b30ade))))) (q (q (q (q (w 0x1bfc2b3812114ce 0x231c06481e70112 0xac45480fb01fa 0x9a453340898242) (w 0x1a2c60f868682ab 0x22433e85330a72 0x158462b40898dda 0x320c3a142b98242)) (q (w 0x22922b7c855057b 0x15bc04445d1818e 0x231c0f74089881a 0xf1a0f7c1210e02) (w 0x10821e3c7ab074a 0x213c384870719ce 0x222c1268cae8bab 0xac0f381210116))) (q (q (w 0x245c29e85d4849b 0x934427836f0c4e 0x3d41e382cf14ce 0x14cc01581e70242) (w 0x9344268a66849b 0x93609081e70056 0x14f429c85c519e9 0x14cc34582cf19f6)) (q (w 0x19c434483a504e2 0x4840f7824d0cf6 0x158c64a424d854a 0x4840aa812101ea) (w 0x2c020aac02b03ce 0x16343138ca919de 0x320c09086ed0056 0x9340aa82cf10aa)))) (q (q (q (w 0x21543b741558dda 0x5541b7c7650a72 0x22433b86ed049a 0x2942044c73f081a) (w 0x22c2ec86b10b36 0xac0908c151126 0x231c53b878082ab 0x1082126c1210d7a)) (q (w 0xd6c1ff85eb073e 0x61c2ba815906ae 0x189c15982b704de 0x5660738cb1182a) (w 0x1af438088c713ce 0xace01581e70242 0xac0f381210951 0x6042d18a50878f))) (q (q (w 0x175609086b10b8b 0x79c01582b3078e 0x143404486ed0136 0x27640b042b3881a) (w 0x1a2c34187f90346 0x340c34285330a7a 0xe741d1839f0bb2 0xf8c491859b1366)) (q (w 0x19ac0458cd10186 0x1584159867d0ce2 0x103404481210dda 0x22c0ac42b38682) (w 0x1ae437e89e703ce 0x3d43a98a890cf2 0xf8c66941598242 0x15d461343418d62)))))) (q (q (q (q (q (w 0x1b2415b81871246 0x9c4137826b1962 0x4840aa808b19a2 0x2da0aac02b03ce) (w 0x5543b886bb07c6 0x33ac33540b78242 0xd0405b867b0d12 0x56420682b303de)) (q (w 0x2de04481210dda 0x215429c85c50d8d 0x79c125809b19aa 0x143409086ed0056) (w 0x16e42ec827882ab 0xffc32985a10b36 0x32a41d287cf06b6 0x79c09086bd0efe))) (q (q (w 0x6020acc6ed0056 0x294421085a3074a 0x26c0ac86b707c6 0x189c0f3840d0496) (w 0x484376802b0b1a 0x17ac13b889282b3 0xebc1d683570bb2 0x294421084230b36)) (q (w 0x1d943b886bb07c6 0x1634313815502b2 0x48437681e70056 0x13a426b4155881a) (w 0x14e429986870d16 0x31420acc40d0cfa 0x87c34181ef8346 0x1d429c86870a7a)))) (q (q (q (w 0x56434483a5124a 0x55433d867d0cd6 0x2dc39f8121081a 0x7040b040898112) (w 0x158c2b08cca816f 0x1f9c41d8c0482ab 0x19454641598242 0x18743f0860b12ce)) (q (w 0x123a032c4210c4e 0x316462942778ac6 0xace0f481d084f3 0x14aa15bc1e914e9) (w 0x15841ce841b021e 0xf1e05b855c821f 0x18cc21185e50881 0x59c09082b70c4e))) (q (q (w 0xe8c1cf852b08aa 0xadc3138421073a 0x564134853d0a72 0xe7e090856102ce) (w 0x14e43878c1f0e15 0xe7e1cf841b8a66 0xadc220c64b021d 0x9a41e283cb1242)) (q (w 0x7a4090816702b2 0x310429c870a856f 0xf8415b8a290e1e 0x106a15bc39f07be) (w 0x2b0407d439f8116 0xade1cf82b68837 0xe7e15782c702c1 0x582011c2070045))))) (q (q (q (q (w 0xd8c0f88023136a 0x10342b187a5190e 0x1e6c40287a0840f 0x58226bc563183e) (w 0x163614f85758f5e 0x135e29c853d09ad 0x182c4b383cf1519 0x1084313861d0fc2)) (q (w 0x14cc26b82068b8b 0x3132103c2b7004e 0x30140f181e50452 0x14340b3888b04ae) (w 0x3f42cf8631103e 0x1c2c16780e28453 0x8a4384870f0e0e 0x81c299853d0a72))) (q (q (w 0x38e44b82b70242 0x33a2103c2770f3d 0x1e6c114ca010ff2 0x135e60f82b78f26) (w 0x17142f2c3cb193d 0x135e26b839d0ca7 0x14cc29e8539040e 0x129c37680e30242)) (q (w 0x14e44eb870e840f 0x81e10387af8a66 0x14f429c84d702a9 0x1bb407181210a66) (w 0x1c244fa870489af 0x158c2b0820709ae 0x38e3768cd501c6 0x81e2d085b90565)))) (q (q (q (w 0x3354071808b0f5d 0x22d42d040e38e82 0xe7444d852489af 0x324c5f581608f5f) (w 0x1034090833f0f5e 0x171241dc56303e2 0x1b2c1e581a30f5e 0x14f431489670d86)) (q (w 0x48437684d70a66 0x1b1c1ce892289af 0xac43a88aa7056e 0x14f429c85d905d6) (w 0x4844b3859b0a66 0x59436542b783d2 0xadc06185330a72 0x1bb40f484d702ce))) (q (q (w 0x327c2e242b7881a 0x95c10a87510a4a 0x259c2cf8533103e 0x1b2a292c08b0242) (w 0xd8c299853d0fba 0x78429280c306fa 0x135e15b840d09ae 0xdec67b80a90f25)) (q (w 0x55417582b1154e 0x14cc29e85390bb2 0x103409089670b36 0xdf44fa86c08153) (w 0x1bd40b380a90186 0x158466a82b709ae 0x2a620686ed0ac6 0x7a443482b1154d)))))))) (q (q (q (q (q (q (q (w 0x120c57a827882ab 0x554384836303e2 0x1c3c38381a30f5e 0x14e438585330a7a) (w 0x2a438086b107c6 0x103409086ed0ac6 0x24bc1d184e48153 0x1e0421084230576)) (q (w 0x16743318ac3049a 0x279c2cd861d0bb2 0x20ea0aac6bd0242 0xacc3bd815501b2) (w 0x16e428686ed01ea 0x48420689e70b42 0x1b1433a86c082ab 0x48410389e683e3))) (q (q (w 0x16e40ea86ec840f 0x93609089e70b42 0x248c3d781a30e91 0x1d44126816703e2) (w 0x554299853d040e 0x38c09080a90dda 0x1c3a0aac08900a6 0x14cc29e87091012)) (q (w 0xd242ea81e103d2 0x29442cd861d0846 0x55438086b107c6 0x484376809b0152) (w 0x224071850d081a 0x332054c74100a6 0x259c12983770996 0x166c41b8a8d0a2a)))) (q (q (q (w 0xad42ec86130cba 0x22c09081590fce 0x3232066c271074a 0x32ac3c040e38a92) (w 0xd8c440802301c6 0x9c403280cd0ef6 0x484376877f074a 0x8e06e840d054a)) (q (w 0xc40118c8f0ca5 0x4843768027006e 0x8bc09840238116 0x145418b8377064e) (w 0x10843e7892d0f76 0xe941388519151a 0x21043df808b0efe 0x279c2cd861d0b3e))) (q (q (w 0xf1421040658242 0x1943a783a5151a 0x167c2cd88410c3a 0x484376802313ce) (w 0x182c4f74023881a 0x196313861d0fc2 0x19603285e50841 0x22402980230df5)) (q (w 0x174407c40238152 0x176461b859b06aa 0x33609081e90fce 0x120c6298c6b0ab1) (w 0x334071c76d06c6 0x14f429c876b0ede 0xeb41d7840d0eca 0x1f9c1aa8c36819b))))) (q (q (q (q (w 0x1dac3b780e303d2 0x159c42e853d0a72 0x4841d783ad019a 0x14cc3b98031006e) (w 0x1d02018c40d0eca 0x20c4f840238046 0x48407a86ed081a 0x281c29987aa8107)) (q (w 0x10344f885630106 0x20e09080f50dda 0x2204164803114cd 0x314c24181e118b6) (w 0x14cc29e87730ed6 0x1aec040876d06c6 0x1d9437f8771109a 0x103405480230106))) (q (q (w 0x8e04481210dda 0x2ec1ed818305c1 0x9a413589b511a2 0x14bc1f7850d0242) (w 0x8c39f40318a62 0x206599839e8047 0x33143bc85370ef9 0x2260e080248107)) (q (w 0x33ea054cb331219 0x103464340cd816e 0x55605b8a9c81c7 0x1dba0acc21f0cc9) (w 0x7c63b281838a72 0x15ba059c8490165 0x8e39f8023081a 0x1d441a8808b0281)))) (q (q (q (w 0x48433b86fb0e82 0xce430a87ce8283 0x1bb401d8140840f 0xcc420b87330046) (w 0x1d220a0c0f50046 0x68c0fb424d8a62 0x23dc4b0427982c2 0x3bc10a83df0df6)) (q (w 0x158c163806f055e 0x11943c8406f8242 0x58c0b3819d08c6 0x7440f081e903aa) (w 0x4844f385a10b72 0xace09088b281df 0x3be00a80ef0df5 0x34c01d806f04f2))) (q (q (w 0x1bea037c6ed0e82 0x1d0401d81211172 0x34c376806f04d2 0x309465f406f8e66) (w 0x1eac51c852f0a62 0x1764174827104d6 0x279c18288070b36 0x9e601d81210116)) (q (w 0x74410a82e51525 0x168415885b9055e 0xec09089e704f2 0x1c3c2978c9a856b) (w 0x34c3768561056a 0xcc420b806f0e66 0x14c0a0874101ea 0x87c615406f8046)))))) (q (q (q (q (q (w 0x160c00986768283 0x9fc2dd85cf0b0e 0x74430086270462 0x48464b8a671166) (w 0x19da009c24b0076 0x5f4009827f83ce 0x5060a089188027 0x1ccc09086ed0522)) (q (w 0xade01d82b8856b 0x932040c0d30101 0x48448c8b330346 0x114c44642b98ea2) (w 0x32d40b087a50382 0x87c12c81e103d2 0x158c2b082af14ce 0x9a44ea803b0242))) (q (q (w 0x1bb406987330572 0x2eac4568838858f 0xb1c158874f074a 0x1bb42b082b904d2) (w 0x50215cc7330242 0x1bb415c828d0242 0x1bc15a87410e66 0x3d40118331082e)) (q (w 0x50601d81d080df 0x19ac1f782bb0651 0x79c0a042b58242 0x16842dc8531056a) (w 0x61c11882ea8283 0x1a2c5a881e71126 0x176401d83310242 0x274c1e341878b36)))) (q (q (q (w 0xac413f82ea856b 0x17640a08187056a 0x2ec1e980fb0b36 0x60215cc1210076) (w 0xfbc0f38423101e 0x279c35886710b2a 0x143401d81210282 0x12c07084228283)) (q (w 0x203c35886710b2a 0x22cc2dd88f70b0e 0x12e01d812103a2 0x25841b38c8b02c1) (w 0x1a2c47b82b507be 0x7840f386f30ce2 0x158c15782150096 0xf0c37683310242))) (q (q (w 0xace15882b281c3 0xec15c80e104fe 0x38637683c30282 0x341c241866f03a1) (w 0x16e415586ed0aba 0xf4c07d85a1030e 0x1bb401d81210176 0x1bcc2328a5e84ff)) (q (w 0x12a15cc56303c2 0xae42bf82af042a 0x26c0a080e104fe 0xf0c376803b0662) (w 0xaec0c3404b8242 0x224c158866b056a 0x3ec2cd85d905d2 0xec09080bb07a6))))) (q (q (q (q (w 0x79c549867081c3 0x4841578a67042a 0x19c42cd89e68283 0xacc17481e70bb2) (w 0xa7c07081410562 0xec090804b04d2 0xfa4103404b8dda 0x20a4300862707da)) (q (w 0x1bfc35d835101ce 0x48404d804b0cf6 0xcc420b86ed0076 0x143403780f50046) (w 0xf4c15a87508097 0x88c03940e18556 0x3d43a88c410aba 0x3840ae83d30662))) (q (q (w 0x105c1558121149a 0x1bc07a80230662 0xc436140738096 0x150c0908a1d0a62) (w 0x5840d186fb1966 0xfbc3634031855e 0x158c47b89610a5e 0x87437d82150242)) (q (w 0xec07782af0062 0xf9c13581308063 0x176419482e907d6 0xc14403859b0a62) (w 0xec090808b13ce 0xc601882b10df6 0x5840e08ac70445 0xad41ef8961055e)))) (q (q (q (w 0x4842b188f70ea2 0x38637d82af042a 0x386070803b01dd 0x3bc073c2c91351) (w 0x1cc01880e10ea2 0xcc420b86ed0076 0x12c03780f50046 0x1e5c0e08af28063)) (q (w 0x1c3c0b08c0502ce 0x78415a8cb90596 0xba417687e70562 0x167c2cd881f0bb2) (w 0x48405d83d301f6 0x150c30d82e08097 0x2a4c37d40738242 0x38601d82af042a))) (q (q (w 0x166c4f380e70e1d 0x48415882e90bb2 0xa7c025807301c2 0x4840188269052e) (w 0xcc420b86ed0076 0x1d0403780f50046 0x12e11f81608063 0x1eaa039c15b0355)) (q (w 0x281c13c86c90576 0x38609080f50ac6 0x3842aa84810e9d 0xcc409086ed01ea) (w 0x12fc48984c081c3 0xa843e181e101ce 0x281c2dd855503a2 0x1ac4427870d069a))))))) (q (q (q (q (q (q (w 0xec090856301c2 0x8c19884170dda 0x1d04018806f01ea 0x3860d18d008063) (w 0x1434376809b0025 0x87c0708b330522 0xa4409086ed1232 0x1d22009c0310046)) (q (w 0x14bc29b8751100a 0x260c0f4874d0e96 0x3ec35b85a30302 0x48404d85630176) (w 0x10041ed40ef8496 0x105c28680ef0263 0x3be01d80f50662 0x1bb407a86350e75))) (q (q (w 0x11c02b41418242 0x39c15b801503c2 0x3bc0a082b1059a 0x1bb402982910026) (w 0x1bc07a80230662 0x3d40fd40138062 0x24bc3d540578242 0x15c13480330d92)) (q (w 0x176407a856313fa 0x2ec07d859b0c3a 0xaac43a40338242 0x25d202bc3310242) (w 0xa3414182e90562 0x1764019805704d2 0x48405d80fb0b36 0xce376803b0662)))) (q (q (q (w 0x1bc01880130262 0x3d40118331082e 0x1a2c297868680af 0x3d42d58a9c81df) (w 0x246410c8335043e 0x246415481210dda 0x15c40181210dda 0xcc420b80130066)) (q (w 0xc403780f50046 0x27d43a340138e82 0x1d1a011c5630ac2 0x1504389403188a6) (w 0x157202bc7430067 0x1194295406f8916 0x23041108d008283 0x12f20c0c5630ac2))) (q (q (w 0x61e2b184c10422 0x289c43081911431 0x10343f741fb8ac2 0x8462a08742840f) (w 0x1c4c13cc5350ea1 0xa5e0c7826484ff 0xa86389853f0e91 0x2092009c0130c31)) (q (w 0xace20682ab8e56 0xad604583a500c9 0xbb205ac3bd0169 0x12c2ad42b786d6) (w 0x15f43f08c708573 0xb1e4d187588577 0x1cfa0c3c20d030d 0xb8600982cb8822))))) (q (q (q (q (w 0x10e40b38bf50889 0x27dc31686390eee 0x24e4137877b0cb2 0x4842a3854914ce) (w 0x1de429786ed0076 0x1dda182c5330a62 0x17644fb87c514d2 0xc1428782eb0ef6)) (q (w 0x14cc29887010ef2 0xc16376803b0242 0x1d405c819b19d1 0x8a43bb8167181e) (w 0x9a440088610106 0x1c0401d856114ce 0x1e041dc87f90816 0x27b20cdc40b0242))) (q (q (w 0xec090834f064a 0x168c52885d28453 0x74c0b085bb0362 0x321c0b3846509d6) (w 0x15d20d8c8770f4a 0x1fe443087a108ca 0x9bc0d843178a72 0x115411483170e1e)) (q (w 0x9a411888010a52 0x102c090856114ce 0x22cc01d83b9054a 0x102c09083050336) (w 0x1e420cdc6ed0076 0x158c2b081b188a6 0x59c04640238046 0x7540b1800d0046)))) (q (q (q (w 0x32406383830136 0x16b4625400d81f6 0x9ac4008a3508aa 0x18c42ec82e904d2) (w 0x59c2b0859f0b36 0x4c20587428047 0x21844028082811b 0x8c61dc840b0ac6)) (q (w 0x1e94135c8a70f41 0x174c115825084df 0x1e5c0b3851d14a2 0x1bb4387879f13ee) (w 0x94629e8533054a 0x9443fc858d0461 0xec1dc812105ca 0x8c637681e503c6))) (q (q (w 0x10e422287b303a9 0x21c51b862b0c6e 0x59c01180fd01f6 0x1c3c3cf89f70f2e) (w 0x14cc37681e503d2 0x2002011c5390a7a 0x9461dc8561062e 0x166c3e2800d01f9)) (q (w 0x94413482e90bb2 0x14e413782310046 0x66c0f4808d0a66 0xec009812100a6) (w 0xee405786ed05c2 0x363a780130ac2 0x8e26081c11665 0x108a057c21f03dd)))))) (q (q (q (q (q (w 0x1bea0cdc6270f6e 0xec0908a6704e2 0x240428941ef8dda 0x167c3f087bf0336) (w 0x25bc64342318ac6 0x1434205856104a3 0x174c06e805e85c3 0x17e1528411046e)) (q (w 0xc62b185610061 0x8de04184831539 0x171c0b181670061 0x3ec05d82af042a) (w 0x3d4170805f0462 0xac401d850d0242 0x79417285330e96 0x7bc0f081e903c6))) (q (q (w 0x1bb400982cb011a 0x20143834031801a 0x1c24299853d0e1e 0x7bc0f4803100bf) (w 0x4c00682cb0ac6 0xc32018c08d0dda 0x3242b985f5117a 0xf44043833b018e)) (q (w 0x203c07d80fd129e 0x177c2cd87c50cce 0x48413882e90bb2 0xc4287805f0076) (w 0xe0c0908563011a 0x1bb4009800d0596 0x1dec23b845c8063 0x8641468237153a)))) (q (q (q (w 0x20c54f8c510a46 0xac42868121190e 0x1e845c6822880bf 0x864146823717be) (w 0x20c54f8c510a46 0x135402f8539190e 0x143420581210562 0x17e04886ed0076)) (q (w 0xfc2043c2cf0695 0x148a043c0870822 0x1e8454f823702ba 0x102c26a8c870106) (w 0x23429c80870122 0xec018805f0a1e 0x1bb4006850d0596 0x102c02b80130242))) (q (q (w 0xa344d7400d8026 0xc62b186ea8027 0x2f8202fc8a304ad 0x112a043c5630ac2) (w 0x158c2b08199031a 0x360068744811b 0x31e20684150db1 0x31c36a840f0ea9)) (q (w 0x54e0a987428193 0x3436941e5801a 0x8a6299875083df 0x103c3a1423183ca) (w 0x1b342078700846f 0x79460f8c828597 0x120c476874a85c3 0x23ec23a874708ee))))) (q (q (q (q (w 0x33c157874f042a 0xada182c5630ac2 0x1d3c4678129074a 0x33f418286b70e82) (w 0x1bb40f286d305c2 0x2d243ca41e5801a 0x2a7411f8558856f 0x6040f286fa85c3)) (q (w 0xf2464341e58462 0xc16369840f011e 0xc3620788550105 0xaf218bc00d0da6) (w 0x103c0478317015e 0x794389800d0da6 0x5020f2c00d1026 0x1820a0c561053e))) (q (q (w 0x1452030c6670c16 0x59c5b043178a8a 0x1e0429e879e864b 0xe9428c432998f6) (w 0x33f43a1434b84e2 0x1d9429e876a869b 0x7bc207834c86cf 0x540bd819c86d7)) (q (w 0x68c0b0829f08ca 0x8dc299868b13ee 0x78464389b51406 0x94420781e703d2) (w 0x103c37681e50ac2 0x1d2a0bdc36b03de 0x5ec402823783d2 0xdac0f286ed0ac6)))) (q (q (q (w 0xc34389417b8e26 0x946006817b0da6 0x103c04780af190d 0x3436982510e26) (w 0x201412840af82f6 0x1bb42b180af046e 0x17840cd40af83ca 0x4be097802f05d6)) (q (w 0x1dfa0bdcc810d91 0x1bea0f2c2cb04e2 0xa7c4304237919a 0xe741d286e30dca) (w 0x4a41f188690a72 0x31c36b81610d5a 0x4a41274251882a 0xc36064877b197a))) (q (q (w 0x4a4363889b1681 0x14e42a1826f049e 0x21a40948164849f 0x14e439f824f073a) (w 0x93c1f18164849f 0x1b4c207830d0a72 0xac416482cd04a2 0xf7c5174165859e)) (q (w 0x79409483a50766 0x1d943bd8cbd0efe 0xe94434424f8192 0x9be35c87610252) (w 0xe941738811083d 0x1b14364817b069e 0x203c57587a2861b 0xbac43485df074a))))))))) (q (q (q (q (q (q (q (q (w 0x9be137830d0252 0x15e428a855702ad 0xb9c2ed85dd0f7e 0x1b2435c817b074a) (w 0x9bc1ef87e907c6 0x4a41f183b284df 0x1d4c3b686bb109a 0x103c0b2824f04de)) (q (w 0xb2415882510da6 0x328a0b2c2cd059e 0x584232829f17f2 0x93e16682cf0592) (w 0x21a41ce814102c1 0xac4127812907c6 0x54e0a982cd0592 0x1b5437281290fc5))) (q (q (w 0x93e36b86cd0d5a 0x8341a4812f0cd5 0x1b0c55981610bce 0xe943e084550a7a) (w 0x32f436486b902f6 0xe944ee834a825f 0xb2c3bf80e713be 0x39e20785630192)) (q (w 0x39c1f18c8f10d1 0x176c2ef87bf101e 0xac4097812905d6 0x4be16682cf0592) (w 0x120c1a481870981 0x14f4407876b0846 0xf8c09482e70bbe 0x1d9435d884d02c2)))) (q (q (q (w 0x54c127840f025e 0x1bb42b1816517ae 0xb3c16482b1001a 0x14e4135412f859a) (w 0x11fc3d141538ef6 0x103c09487e902a6 0x1b84384876d0d8a 0xa7c5f6415383d2)) (q (w 0x5842b1856108ca 0x14f436f416583c2 0x1efc40780e682f7 0x4a417485db0bbe) (w 0xb3c1588cbd03ca 0x9402d40e7881e 0x178411b82e8804b 0xf8c64784210c4e))) (q (q (w 0x1b4c07386b70252 0x9202dc2b1059e 0xba400a85df0af6 0x58433d812907c6) (w 0x16c3b286bb109a 0x54c0b286d3081e 0xb3409781e103ce 0x3437682c9059e)) (q (w 0x2bc38982b100a6 0x3440940158462 0xaa41314015802a 0x158414881ef011e) (w 0x341828015015e 0x63c0594025802a 0x584628828d04ca 0xb3c16686d3011e))))) (q (q (q (q (w 0x342b080250592 0x1c4c00a80af00a6 0x5629986e6801b 0xe22012c3f70ab9) (w 0x1904305806106ee 0xd3c22b80070966 0x842003c307074a 0x3600681ef081e)) (q (w 0x2efa029c4830e69 0x343a2405b8aa2 0x18614b80b8801b 0x1ca2057c4eb0a4d) (w 0x46435a400d801a 0x4e2b080128167 0x1b72073c1c112f5 0x1e6a097c6d5183a))) (q (q (w 0x54e25b87230a7e 0x340a989b715e1 0x61e1a8866c82cb 0x63e1ef8a7d0841) (w 0xb145e8820b02c1 0x1dbc29b876a83cb 0x7be0e381aa83cf 0x8363c285370f11)) (q (w 0x552118c2050355 0xb5c5d94237858a 0xa4c11b8152849f 0x340b2829d0532) (w 0x8de5cf84f282cb 0xbea128c52f108d 0x594128426b936e 0x9be160816084a3)))) (q (q (q (w 0x9443cd85310f51 0xec369416582ca 0xa3606080fa84a3 0xa4c56442918232) (w 0xa5e17d82f90532 0xbf214fc2c30286 0x30c31f42cb90ae 0xbae102816085cf)) (q (w 0xc160b285610441 0x1b7c361803b0521 0x2fda148c71f0eb6 0x1b6435e803b0232) (w 0x1a0a186c7190eaa 0x19ca1a5c78f1692 0x14fc1b5c71d1692 0x14fc3ad434b8696))) (q (q (w 0x12244a1439f8e2a 0xece128873e8747 0x29421e4c46d0891 0x1e721f3c3e31042) (w 0x21821f5c7250a7e 0xe741d283eb053a 0x1b7c29f86ce87e3 0x46408f866a8873)) (q (w 0x57c1698adc888b 0x1e7429e877e88bb 0xa5e162829688ff 0x2bc441984891189) (w 0x1dda240c5630462 0x12cc22b878f0a7a 0x12de188847f0fca 0x12f618285690019)))))) (q (q (q (q (q (w 0xc440f585ef0d05 0x12de5518a89096e 0x30a225fc0b70fe9 0x144c3e68339074a) (w 0x1efc0ea8b45105e 0x187430f857d0cce 0x102c1ef84230c4e 0x3ec09786d68673)) (q (w 0x189c30e87e10cce 0x13565ed86e08997 0x2efc26e83391799 0xf245518a89096e) (w 0x9a414e82991066 0x52c09c8481097a 0x158c2b082970222 0x3418281650dda))) (q (q (w 0xa5e2b08a1e82cb 0x1fba182c5350e3d 0x294418643398816 0x14fc29887268793) (w 0x12de5a586e68903 0x12f637b853f0e0d 0xafc149823105ed 0x1dcc298876a89af)) (q (w 0x13ae15f8a4289cb 0x344db82cb05f5 0x102c19442cb8542 0xa84165800309ca) (w 0x290a0b2c56302ca 0x5943a242cb85a6 0x1396144881c82cb 0x582287c08f04c9)))) (q (q (q (w 0xa2417c82d70596 0xe9406085ec8a47 0x1b7c341876b0d86 0x149638f875b0f3a) (w 0x1c5c53e83f1122d 0x14fc22287210ce6 0x2fe454485250872 0x99450c8091011e)) (q (w 0x148c52081970316 0xbf416581e109ca 0xb2e144895b0ac2 0xf9c292840b0ef1) (w 0x1b7c34186c306a2 0x29c0ce44e58eb6 0x4e0b8801308c2 0x24413281910c99))) (q (q (w 0x21cc1a545238ac2 0x19cc38b835107e2 0x54c29f85230e2a 0xb5c16981610026) (w 0x2a2400e84e505ee 0xb2c088814b0272 0x594144895b0dda 0x8140d44013801a)) (q (w 0x2baa009c00d0026 0x17b42bc861d021e 0x7ac06085a10b36 0x1a0c361829109ca) (w 0x1c7c3ad87990dbe 0xfc464e41a99512 0x1c84339871703d6 0x4440d481530a7e))))) (q (q (q (q (w 0x52c54480131546 0x256c37682cb0272 0xce40b2800d0512 0x5740af82128027) (w 0xb2e04c855c8353 0x1e7a19cc14b1375 0xd2e240871f0a6a 0x295433640138026)) (q (w 0xec36743f1888a 0x62c13244458e2a 0x23c17e847d09cb 0x148e14485610272) (w 0x5822a3ca730e41 0x260c6764549973e 0x4e00981650e92 0x1aec3a983ef1805))) (q (q (w 0x1d4048876d0ee6 0x1d740f5867882cb 0x2440b286d68aab 0x155e431821282cb) (w 0x1d122b3c2650316 0x62c0b040138026 0xbe40e1881a8aeb 0x14d4345457b85fa)) (q (w 0x161e2e686728b07 0x163638a85410191 0x2d122cac53b0dc5 0xe741d28abf139a) (w 0x16e430e81d3084a 0x1b622cec5a10b36 0x103c15545ab8a82 0x171629a87a48b5b)))) (q (q (q (w 0x25022e3c34f07cd 0x14d43c645cd8232 0x29ec00945cf8e36 0x15445df874c8ba3) (w 0x7ac54545d58e6a 0x2fdc1e486b28bb7 0x16ae2d586ce8793 0x108c1ef8b370fd1)) (q (w 0x16842cd85790c3a 0x84c0cb859c8bbb 0x58c1ef855d090e 0x16e430e81d30846) (w 0x4442b085a10b36 0x2a8c37681391512 0x167617881e10296 0x177e29d85350f51))) (q (q (w 0x177c393852f0e45 0x179610181608bbf 0x17b6275899502c1 0x2dda2f7c14b1482) (w 0x17d609c8a3f09d6 0x1856161814305f5 0x2bc430cc1a31065 0x5041dc87408c37)) (q (w 0x158430d896e8283 0xafc0b08141190e 0xc0417e800305ee 0x189a1dcc61b0ac6) (w 0x108c43e85f38be6 0x1d4c33d83ef06a2 0x102c35d87730dfe 0x17bc54485610772))))))) (q (q (q (q (q (q (w 0xbdc15f81610222 0xbf400185f50c2a 0x6fc30d85630602 0x186c2b182fd0006) (w 0x13ac0b041bf8c32 0x1fd41fe43b98272 0x15742ac8161047e 0x82c10282c50906)) (q (w 0x1bb40c08959037e 0x27f22fac00d0026 0x3ec0c346158fa6 0x16ec31385a30846) (w 0xabc05d81d114ba 0x2a246438c65043a 0x61e20b83e50b2e 0x1d9c1f783511a11))) (q (q (w 0x1dcc35d87530cf6 0x58454481870816 0x2b5c17c81110006 0x7842b189590bea) (w 0x6fc10582050772 0x1bb400981810bde 0x82c102880b001a 0x343768013037e)) (q (w 0xb0417c41878302 0x84a0dfc1390772 0xbe417b814b0346 0x3400983b99732) (w 0x60430c81870302 0x123a2fac00d0026 0x158c09c82f9058a 0x17d414c81870026)))) (q (q (q (w 0x327230cc00d0302 0x18a64e6861b873a 0x2e2315c3ef15d5 0x78407e80750c36) (w 0xb1413b461b85fa 0x340c081870026 0x18c623b88f28c5b 0x177407d837d1a16)) (q (w 0x18d41f28d088c6b 0x18e65448aa30da6 0x15e422887b51515 0x19fc3ba8a510b42) (w 0x1d5c36d87870d7e 0x158420b88010c72 0x44454489590ac6 0x18e617b81e105f2))) (q (q (w 0xbe408885610c51 0x235a314c2f703c2 0x1b5c1d289e5031e 0x102c37086e50cda) (w 0x1db42ce8226831f 0x12c22cec46f0e12 0x18a40c7859d01e6 0x102c1e182f90222)) (q (w 0x7443e286411546 0xbdc0f086ed1512 0x62c31c8563091e 0x2cfc31682f7032e) (w 0x61c2fa82990c32 0x3400986ed0302 0x1d9c560822681e7 0x102c07987030db6))))) (q (q (q (q (w 0x65c0c586390786 0x18b417c82f703c2 0xa6430c8b3f1512 0x1bb40c081870bea) (w 0x3ce009846f001a 0x98c0e1823b02c1 0x4e404782fd05f2 0x3f20c0c2890ac2)) (q (w 0x222c36941878c2a 0x167608a86be844f 0x4642fac5350d65 0x1f5225bc4b70da6) (w 0x89c22286d3181e 0x1d40f086ed096e 0x74c3f580fe896f 0x1b6c35f803b0182))) (q (q (w 0x1d425b87570e36 0x90411d816304c6 0x158440d8161148a 0x3407981810512) (w 0x12de0e181e10dda 0x89c4bf818709a9 0x98c03a80ab02ca 0x904123823b02c6)) (q (w 0x50c08882890ac2 0x1bb40c0814b1512 0x19cc060866a8303 0x89e54881eb030f) (w 0xbf42e881811649 0x3cc14484b5096e 0x3425a85cf001a 0x12de61987168303)))) (q (q (q (w 0xbdc0a585d11425 0x3cc144818105f2 0x303c3694181801a 0x1d40b1873f0dda) (w 0x17462b0826304c2 0xbdc08881e1178a 0x6040df8b9905f2 0x3407982890026)) (q (w 0x28fc10585228303 0xf9c33e41bf967e 0xf9c3bd45238cd6 0x2ac421146158d8a) (w 0x168c407830d17ee 0x18540f581d30b76 0x2a2455185ab0a46 0x1c6c2a087748a47))) (q (q (w 0xb7c55985230c2b 0x64417e81110286 0x24413281630316 0xa240098561082e) (w 0x6fc59f815b02ba 0x3407986ed0302 0x47c2c186728a47 0x173c4428c11110a)) (q (w 0x62c132826100ea 0x50c16c82fd03c2 0x2cfc54485610512 0x7ec233819c8b07) (w 0x99405580a7010e 0x4ba053c56102ba 0x135436b81d31032 0x147407d412f9512)))))) (q (q (q (q (q (w 0x2a8c0978a89044e 0x12dc60e8890833b 0x168c2ff80fb151e 0x4bc0ce81d30b76) (w 0x2a8c053816302e2 0x56c16f840b1512 0x1e0a053c11102ba 0x30443d8307010e)) (q (w 0x19fc3b386bf1702 0x1d5c38d86db0f0e 0xbf40298111014e 0xb7c2058b3f0512) (w 0x6fc37685230b06 0x56c006801301e6 0x1b92053c18102ba 0x1b8436b86dd000e))) (q (q (w 0x11bc1f88c110daa 0x454506412f9512 0x1afc3c18b810182 0x1b6c3c3867f0ece) (w 0x2fe409787570e36 0x286403a84c7010e 0x82c0cb818b04ca 0x160c16f80a703c2)) (q (w 0x4c29183c30816 0x15840ad815d0512 0x1bb40c081bf167e 0x2832053c00d01e6) (w 0x1afc3c18b810182 0x1b6c3c3867f0ece 0xf0c09787570e36 0x131c0438417139a)))) (q (q (q (w 0x286403a80910156 0x82c0cb818b04ca 0x24dc17b811103c2 0x4c37680a705f2) (w 0x2cfc2b0815d0512 0x340798181037e 0x9940c58bbc814f 0x15840488ba7025f)) (q (w 0xc3a0419d8512 0x158c10582fd08cf 0x123c162819d0512 0x1db228ec563058a) (w 0x1874258842519be 0x3f42d0859b0af2 0x1bb45518a89031e 0xb8423b8745082e))) (q (q (w 0x1bb40b28766831f 0x2ac4e6818f0006 0x17444dc826500ea 0x78410581970316) (w 0x147417c82f70222 0x6fc0538959033a 0x3cc1448181167e 0x342b185610026)) (q (w 0x248a053c2070027 0x29ec05340f38232 0x29c5fe85d48303 0x19f408f899e831f) (w 0x67620a840d0e02 0x50c0dfcac905f5 0x81e0c7800d148a 0xbe417b814b1425))))) (q (q (q (q (w 0x334c2a0830885c3 0x121c2ae83df033a 0x105420685ab02c2 0x52c08884110e82) (w 0x1bb4149829d037e 0x6040c7820705c2 0x18540068013014e 0x10341558013081a)) (q (w 0x265441940a78026 0x33ea0c7c14312b2 0xbec24482690222 0x135c118816115e2) (w 0x74162847f074a 0x13b415a8cf2840f 0x15640b0819d19a6 0x120c0d183f107be))) (q (q (w 0x2f5c10385ef1746 0xb143768415081a 0x63c0098411003a 0x15620c7c00d014e) (w 0x1dac24181a318d2 0x63c3b281f10a7a 0x4c20882c5081a 0x63e3a2800d014e)) (q (w 0x81e162829d05c1 0x8c60af84ed15b9 0x5ee20a817b018d 0x14f438380f30d85) (w 0x19f40f58ce281e7 0xbec134814b19f6 0xa4e1d282c515e2 0x80c49f83df0339)))) (q (q (q (w 0x1af408c8293038e 0xc4437683a501e6 0xd9c0bd840d08fe 0x81c041823102c2) (w 0x4c2068411053e 0x63c053800d058a 0x68c41982e08107 0x20c3a240f3858a)) (q (w 0x29c006818f01e6 0x4c20683288107 0x14cc0ce40f38106 0x10341f28bd7199a) (w 0x17b20bdc41507e2 0x1044041856308ce 0x63e009800d014e 0x29c5228ce901e5))) (q (q (w 0x2c4417c40f3801a 0x67614e84eb1392 0x81e1af802b07cd 0x1aec36b87650eda) (w 0x52c00182318cf6 0x3062149c5630222 0x13ac0bd81610582 0x20c0c78293033a)) (q (w 0x29c07984110dda 0x34009840d082a 0x4c20684110162 0x1cb2041c7450106) (w 0x19f43be80a783d6 0x37c2a0853b0ef6 0x256c1f886ed081a 0x7420a8b3f0532)))))))) (q (q (q (q (q (w 0x37e009800d0106 0x1d042a083090681 0xe941af894881e7 0x231c3bf867d0182) (w 0x3cc38c86bd0ef6 0x1d0406f81810b56 0x256c1f8840d0822 0x340418b3f0532)) (q (w 0x31a06fc013082a 0x1c2a079c4151992 0x63e29c80650116 0x19f45b1835f0c69) (w 0xdec079818f033b 0xb1420a83f1081a 0x2a9c4e6839d03e2 0x256c20684110ac2))) (q (q (w 0x63e57881e1058a 0x17741d2835f0d11 0x333c0458cd100ca 0x10541f8840d0682) (w 0xa7e3768bd70822 0xb141f8819d0ef5 0x1db4103867a833b 0x2f5c0ce829f0d76)) (q (w 0x7841058197031e 0x104406f82c515e2 0x256c1f886ed081a 0x340418b3f0532) (w 0x29ea06fc013082a 0x63e14c820b15e2 0x1c6a0cec20b15e1 0xad63c2829f8a7e)))) (q (q (q (w 0xa64105818f15e2 0x105460986da831f 0x1e1c37884110ece 0x1afc08a802b031e) (w 0x1c0c36d867f1112 0x1054206895b01be 0x2cfc14c86ed0026 0x2c206fc00d0106)) (q (w 0xbdc0a182df0006 0x5742b1820b05fa 0xaaa0c7c29902b6 0x31a170c40d166a) (w 0x186a00ac415002a 0x189c015835f0fc2 0xe7450184210a9a 0x2b6c0ca8197139a))) (q (q (w 0x158c2b082b30006 0xf941f880150532 0x103420a818f05c2 0x10340588b3f0822) (w 0x256415540158822 0x31c0bd80b0818f 0x4c2068411002a 0x20c59f82990dda)) (q (w 0xb7a00ac0df001a 0xbf417b81430006 0x542cb40838ac6 0x56009840d01be) (w 0x10342d5885501e5 0x15bc0c040b1882a 0x37e00a8013081a 0xbda079c56118c1))))) (q (q (q (q (w 0xbe40a580df1426 0x3400a8289096a 0x5ee11886ee81bf 0x314c015834907cd) (w 0x15043f786730d66 0x18744bb8c528303 0xe945fb859b0fde 0x60438c877f16c6)) (q (w 0x10344ad83f10162 0xa24578801d082a 0x1d942a087168163 0x1bb457880b10303) (w 0x4c20684110416 0x37c59f80150512 0x29c39040b1801a 0x14e42a087230ce6))) (q (q (w 0x245c3e98bf6814f 0x1dec33e8b63031f 0x7ec1ce80a70e32 0x992053c3f102ba) (w 0x65c0c58b0f0156 0x29c1628af105f2 0x2cfc144895b0ac2 0x1acc1038720814f)) (q (w 0x63a0cac5410ce6 0x1dfc33e8b63074a 0x10340ca87190ef6 0x29c2b7841507e2) (w 0x256c59f840d17ae 0x5406f84150512 0x1bb400980b1001a 0x2cfc1f880b102f6)))) (q (q (w 0x1054206841101be 0x54144895b0026 0x17b2053c745001a 0x24da001c5630006) (w 0xa24058ca4516e6 0xaac001836e81bf 0x29c0068411002a 0xaaa001c013081a)) (w 0x5ee009840d014e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8892339572451759685785),(3,20106885910748158081280319405603545136),(6,1008928924963815577),(9,1008928925903339673),(10,1008928924292726937),(12,75264709168096399968370840),(14,139104932995265),(15,47189459980612944594928172468646584326),(16,136905171386551),(17,596759037696508171348092518568),(18,1139540462795194525),(20,12322888955985366491143),(24,8892389112049942503569),(25,1523803),(30,96217938911248),(31,9113623914304152846481),(32,13892968607),(37,134702188298408),(39,326707962702462331201356305528479584297110),(41,139104396075231),(43,1786042),(45,1139544312294138045),(47,2029367053930492772366),(48,609131788111892356002198266006),(50,29319808829440770737168406),(52,16376553687),(53,1841989291971141638),(55,9335133493865227976876),(57,15704899753),(64,8080516178031959933085),(65,41875225679155662951933458872416804951),(67,127008559784105),(68,15906078861),(70,127008559800489),(76,1585388571379499040),(79,47525417885100442990887960881211252750),(83,1139533865993748633),(84,609136019462945982943715492008),(87,9187586567821923385525),(88,869295894427836569),(89,7084252339176946802719),(90,614085967227482249434072531092),(91,15906275496),(98,8043744272225300602907),(99,9298140903983602180249),(100,122601586933790),(102,5131915149586504453897983049007136),(111,869295344672022681),(112,16241877165),(113,138554707271887),(114,9298239996914467348573),(115,15772475565),(119,138554706624528),(120,76472638611294281631244428),(121,1139544311354286261),(134,1013412731167154318),(135,7464543295687782189684280290648112),(147,684626314707345437),(151,609124836899114547624184979606),(152,1135030266097795226),(154,34155733468823776722681870),(160,9187564038824442142806),(162,725165861937872960),(169,16242262202),(170,9335169527058145902760),(171,111225344855148633803726895),(172,76171477328801309490864308),(178,2810220600318435580413683491466363033318973472),(183,1108016365720428713),(189,1008928924561162393),(192,119861130248278),(193,133055269003350),(195,6862891436128740794384),(205,130567567596601802378969102),(206,9335137974922652352681),(212,1080963428250927248),(216,9076879079028693008486),(218,36574286124867380446691360),(219,6774894325927765439244225722310673),(220,8228072111824878903446),(223,869298094256488608),(228,10588976087196683132960),(242,5132063721132004198084110181605548),(243,133056612188246),(246,9187564047073396924585),(247,130307832815790),(248,133055538446422),(249,83569393999959),(251,2064618),(253,5132066191269021011361671398457513),(262,133056612270176),(264,1785915),(272,135256239194294),(275,4868238866329340970683740094455835),(276,2064475),(281,9298140877039728304144),(282,7626493056676983223126425174900808),(283,1135041812514029742),(288,1107989424464371878),(290,6973684499365963677840),(294,1917053),(295,76473708765689469166059693),(296,86866720579599),(309,1053948428294668448),(311,869298644482162856),(315,1135039063265108155),(316,2064443),(319,2064570),(326,10551803340134145040398),(328,5801348564849305909820899254345775),(329,188590712277529411994612354785803602146310882497142831),(331,133605629599925),(335,123157785436256),(336,1917114),(341,16913219770),(345,138553432072378),(346,128657894359136),(347,6774938895396805753530597645869073),(348,9335043396581161533608),(349,1072130429748271621454480793614),(350,1982682),(355,8966176093292448235598),(357,106394807241541537069924384),(365,1139544860908757149),(366,1139539913106366621),(371,279801954855811022553727868945),(373,1085473625149415592),(375,123159933321309),(384,869297544769175725),(385,220457719136328),(386,128655343722602),(390,5801308950768048777652101878333487),(392,131957100593264),(395,13872514559909699452984),(397,101716906573991),(400,73450729886136926427529384),(402,108202698242195238399959087),(404,16913350874),(405,138554707279968),(406,61147003124512628533347499552801423432),(407,76171403528286727845634226),(409,128657893621851),(410,76473708517959602951004314),(412,1085473625417654417),(415,76473450430194999153238172),(421,16913350842),(422,1917146),(430,309519165997517736970058792977),(435,128657491935318),(437,6774894316258092907795318414196783),(438,131957033582769),(439,8228229759253521817686),(446,8855419025868774957083),(450,133054732132430),(463,128656686399566),(464,1824024375511933004),(465,76473450430194999220347036),(468,222109000089699),(473,113260301246479),(476,594282250370170378164546896025),(477,9187586568371209437337),(483,1139531664621732008),(484,389319253399075680964821144243586019352590),(498,1135030266030686301),(499,29319808793381737081315342),(501,136355146842232),(504,711654512695975969),(511,1837521980522823709),(525,1771099117852870000654),(539,1139547611097211064),(540,128655343992862),(543,124825834094778407486939215),(544,8762617510321489096816904372953136),(546,7600896314764337471503),(558,9335151511563211907253),(559,7121285486749557350568),(565,76171477306280565729444048),(573,73450729886136926427553966),(574,72542670448848202592682128),(575,136355147104376),(576,16912957547),(582,8043627195683594027164),(583,1135039063466533051),(596,26296165934664915385311246),(597,138554707361916),(602,139101174472872),(603,7896044218846057586715),(605,981870484633411611),(606,128655344189494),(607,626465065573366618506594238632),(610,963870386016215063),(613,7160260107192243054133586220498958),(614,1139516821147066461),(618,8855148803289835233310),(623,124825391341386644368777233),(626,9076626847213729161366),(629,869297544567718041),(647,9076626847212990881945),(653,135256105353447),(656,7896044219949998620695),(658,41210814483080249907650583517463396449),(675,8855274904080005603375),(676,128654538801320),(677,6715326495140123959319),(682,8855364976073895190575),(683,594269556427689981026525053072),(691,40878629126592418728143659644289728656),(692,1053948428227641518),(693,216055242899462),(694,7159913445895689054319901505978393),(696,222652312666118),(697,224851335921670),(698,98967926177959),(699,626472620216036571570293244058),(700,3481969),(701,1139516820946223264),(702,3547439),(703,6973162020229423038478),(706,122609975640142),(707,119859250855952),(708,3547409),(710,1004415979084169246),(711,3449113),(712,3547417),(713,10551893420373096783894),(714,133051510644766),(716,3547421),(717,3383583),(718,8264843959342521901073),(721,3514655),(722,1589853683737419790),(723,33853797224871843798024232),(724,1855602349998571552),(726,138553431900319),(727,133606636503223),(729,3350823),(730,10551785325735635525646),(732,3481903),(734,1508754259519782934),(735,26296202859673312393682970),(736,34456525915544701768908806),(737,3055923),(738,138554572144699),(739,279803768687284820264656019470),(741,3547447),(742,10551974491763392094230),(744,4523487428527848093553816995495968),(745,37478951172067865624117276),(747,8523265060698026549423),(749,13577312602188029485073),(750,47691186392690693063871252772078092320),(751,16913416378),(752,3547457),(753,3187015),(754,869293696008650897),(755,1139543212648366288),(756,3318099),(757,222656742391880),(760,3579060201952221806617),(761,194066956730382),(762,102265051389980),(763,1139544861915447469),(764,3023183),(766,122060220588182),(767,3514703),(769,3187027),(771,623980117333645621125818089628),(773,3383639),(774,284755528881373903497283764246),(776,3514711),(778,123159933567072),(779,1094478076094898203),(785,34156139369260889183739936),(786,1589855882760675350),(789,106390084321065884270723101),(791,3383655),(792,8744265641679907053582),(797,1360143716006101039),(798,2089306092920087586909012038434833),(802,74960522106096258035064984),(803,133606837903582),(807,1139546510109139101),(808,1734165097308804530190),(811,93696068076206599713513494),(815,869289846577012881),(816,133055537872912),(818,9298276041113441042610),(819,3383631),(855,86441406191725022686732313),(884,6715398548333900587023),(888,8264925050529462878257),(892,1917043),(921,139102919286941),(922,15839617247),(924,609139647863727313067294752937),(926,1139543211641364653),(982,1360113478899326993),(984,1121520015226888345),(986,9150621011627119288416),(988,9150666047626010296409),(989,19647110820264355939139598),(990,10551974489564368805902),(991,3449209),(994,3383599),(995,3088671),(996,36573216146123571549315086),(997,299615645461932311582263738393),(998,36574286124865180886564896),(1000,13872496542763753201752),(1001,2892063),(1003,3088695),(1004,1117015317026898010),(1005,1117027963626176743),(1007,14508844000472858901004305),(1008,3547423),(1010,202863116935182),(1011,11806425149669892284448),(1012,8855419025868775497821),(1014,12987016787981636935697),(1015,15705260218),(1016,10551947470165694996494),(1017,8855198355534348337206),(1019,11437526296992653131814),(1021,139104597016749),(1022,16980541613),(1023,113643491673817066601381971),(1026,139104396099819),(1030,130857387671767),(1031,3514721),(1034,3481935),(1035,1085473625417785504),(1039,3449143),(1041,240188175866838093827227697166),(1043,86322065391674),(1045,9298010295745849467036),(1046,76169447916704787734986908),(1047,8486430115490425069607),(1048,1139531664957218976),(1049,106115288629401),(1050,133605361385687),(1051,3383607),(1054,968375087236792470),(1055,1292563883072208918),(1056,3449175),(1057,2810143),(1058,26599578080260235488083990),(1061,869298093920985248),(1064,29319845722928921377816598),(1065,128105185640615),(1066,133605629583543),(1068,106114953126063),(1069,129207516127374),(1070,213310893555784),(1071,9334921794992907550880),(1072,1139547611231617208),(1073,106115422945453),(1074,9187573042176412975271),(1075,1139516821147631770),(1077,102815008776282),(1078,1085473625686343855),(1079,111230030526305587991805976),(1080,135255031406767),(1084,299615645461891771489036132384),(1085,24181431293125797785845777),(1087,1139543209829310624),(1089,26599578080260235488075790),(1090,1135007723425087518),(1091,13208413754460270542886),(1093,14508844000472858901004302),(1095,8781519474430888452238),(1098,4169450606597081784334),(1100,106115489964192),(1102,8486484158686758821927),(1103,1135011022429954204),(1104,102816753819802),(1107,16980582643),(1109,113811198697502),(1111,16577650802),(1112,135797337145398),(1115,4464580488031405129753),(1117,16577683610),(1119,13872496542762075086873),(1120,130857655812270),(1121,108202661326189092844003375),(1122,72846562344933164710232208),(1123,8043744286519219970071),(1124,13872496541113814548536),(1125,1139544862318485724),(1127,136352327213111),(1129,1000352270272777440785355505693),(1130,1085473625686335657),(1132,15237474523479833960462),(1133,130857454854183),(1134,34457706651298202730954770),(1135,8264825944947636494359),(1136,1139544860908855483),(1137,869298093920878737),(1138,10551947485558790660121),(1139,2029367054480852697110),(1140,76171514222288910711308504),(1141,13872496542762007986201),(1143,134706416238771),(1144,9187586552975295127721),(1146,138554573152463),(1148,16175079631),(1149,1108016365720486062),(1150,74357424232830200660156566),(1151,106115020226720),(1153,136355885326525),(1154,101716906614956),(1155,74960522106096258303393944),(1156,1121531562246783191),(1157,1094477526070509718),(1158,74357424237336549335089320),(1159,72241804093543345127047342),(1160,106115221528736),(1162,139103322226907),(1163,12987016787981636993041),(1164,552176874861291890692277403679),(1165,129207314809039),(1166,12986944727638752886809),(1167,1139544861244612796),(1168,26599578134303431016529942),(1170,29319808829410534100279318),(1171,10551929440923711389721),(1172,135256239202487),(1173,1108016365720494255),(1174,16926990841650492131688462),(1176,986391685037965471),(1177,1693488165703065688),(1178,29319698144468883111936022),(1179,869298094524833945),(1181,1292586425275514912),(1182,29319698112917294823981070),(1183,1139540462862344379),(1184,10551803340134145040406),(1186,5756068777307792465944),(1187,26296202859679909463449626),(1188,29319698112917294823981078),(1189,13577312604388730871887),(1190,26599578080272879938953242),(1192,12987052816778924392473),(1193,869295894494970001),(1194,126455716888743),(1195,1139516820946149533),(1196,869297544769020057),(1198,62480652985207991611096309552948830230),(1199,34156139369260889183813712),(1201,133057015005296),(1202,5111781312737610555299656023556270),(1203,10551929453568162258970),(1204,8965986915168185295014),(1205,136905506611381),(1206,131957033582759),(1207,138555110113523),(1208,1288116356994252814),(1209,11437373169657520209951),(1213,15839617255),(1214,10551893412126692425745),(1215,1121530462130938039),(1216,14698602650),(1217,16308986039),(1218,14765744335),(1219,9076798002144061350041),(1220,9076626847213796335785),(1221,16510771317),(1222,26599578134303431016529945),(1223,12654610566797003505678),(1224,1108007568621101079),(1225,132506655113399),(1226,1085473625619144864),(1227,135255702618319),(1228,135255702642895),(1230,1139543212648267957),(1232,869298094457725081),(1233,133606435258599),(1235,1085473625686147217),(1237,8892402627796627103889),(1238,1139545961963888818),(1239,9076838516946374041750),(1240,986391685037965469),(1243,15704924334),(1244,1094477526137757862),(1246,1121502422705299632),(1247,9335137998013805895825),(1248,74357867166361550826356886),(1249,135255702692062),(1250,136904970133726),(1251,135256105378014),(1252,1121502421899804825),(1253,139104060407981),(1255,76473745650164369345388712),(1256,1139539913106481325),(1257,1139547609687875765),(1261,1657454962584191024),(1264,1094478076094898330),(1266,34156139337730741036646417),(1267,10551929453568162258958),(1268,869298094524833937),(1269,1121502422705299616),(1273,15973834861),(1276,1661881594719895584),(1277,34156139369260888915304480),(1278,7140032177226189398194071995605024),(1279,16712081639),(1282,34155991763778151360233489),(1284,10551929440923711381518),(1285,9335174032858675609781),(1287,16926990841650492131713038),(1288,9187586561223779950761),(1289,1080961229026295952),(1290,76171514222288910174060724),(1291,76171514204269010885206196),(1292,74357866968202067710476454),(1293,15839617231),(1296,133606636576990),(1297,133606435250398),(1298,999920078253678749),(1299,1121523865061097655),(1301,128655075008566),(1309,122060489056415),(1310,1139544860908757171),(1314,106115020071065),(1315,869295895300276381),(1316,15532703509397612847192),(1317,869295894964723857),(1319,1360149213027115022),(1320,10551947455322220896270),(1321,1008906933858443360),(1323,71939277558301696560709776),(1324,747790139455502046056832950286),(1325,9335169526511208620205),(1328,15704998057),(1329,135256373878965),(1330,9150566907408158613594),(1333,3800277004654618001422),(1334,135252413956210),(1335,75264709168105197135134888),(1336,9335151502766045102236),(1340,1085473625619234989),(1341,132506923253934),(1342,194067023912974),(1343,139104933036275),(1344,9335151511563211866289),(1345,135256105271503),(1346,8486511180284925698087),(1347,34155069304946488477171729),(1348,927828394320977935),(1349,13577312602188029493265),(1350,12617969311018801094687),(1351,7600896314770914394139),(1352,8855274911783164182555),(1353,26296202859679909463449614),(1355,9187532497135517229232),(1356,106114684657824),(1357,102816418226344),(1358,9335169527061367193780),(1359,9335169527061300076717),(1360,1139544862184259772),(1361,1080977169931051089),(1362,1134992874514653275),(1364,9150287705671201398812),(1365,9150566928848098377817),(1366,122060220588191),(1367,14429905055),(1370,126456253825191),(1371,1139516820946329760),(1372,133606636503255),(1373,12986944725439192760337),(1374,1108007568553730207),(1375,1108014716520554662),(1379,1139547611231781052),(1380,12081045672),(1381,12416614577),(1382,7121289991998586224794),(1383,7600878270131204579382),(1384,869297544769216672),(1385,76473561182700542774075564),(1386,1544941102567041349070034406995397192809094168139431936031),(1387,869298644482097320),(1388,12550791274),(1389,1121502421899878560),(1390,9335151511563211866284),(1391,1139516821147615392),(1392,36574175493945280184918033),(1393,609138438974792178836193001640),(1394,95118360027166),(1395,75264709168105197135134887),(1396,5111783788617652277633343510970535),(1397,12987016787981905813536),(1398,13577348635934797389872),(1399,1360184397399375886),(1400,1139516821147680944),(1403,9335174003719671251113),(1404,1121523865061089449),(1405,1139544862318485692),(1406,9298140884736309698590),(1407,29319698112917294823948302),(1409,135255434182863),(1410,138550948642846),(1411,9187347846252058771629),(1412,9150422813659485626426),(1413,136349643120727),(1414,9150404799260976144438),(1415,1121523865061171383),(1416,103915929870504),(1417,1117015863091470423),(1418,1117015867252736089),(1419,869295345208991904),(1420,869295345141883040),(1421,15680241426590918377489),(1422,7896134288640320413774),(1423,122058072834134),(1424,123708011454494),(1425,74356833941526189824000152),(1427,1139516820946280621),(1428,135255702618287),(1429,8892344068353730928655),(1430,16309215410),(1431,7121285486749423100071),(1432,74357498204473872100819033),(1433,842273747646120104),(1437,279803768576604355822398685198),(1438,279803768576604364068803043354),(1439,106114214731921),(1440,139104933011634),(1441,135255702593743),(1442,9150620988537844391975),(1443,16108069098),(1444,100949106403997718168330257),(1447,1139516820879220912),(1448,9298086833846011830353),(1449,7600761199081552486428),(1450,869298094457921712),(1451,7121289989798959087784),(1452,869296445190406312),(1453,106115288719532),(1454,824257699600760999),(1455,1139543212782600378),(1457,67403444263210696227151887),(1458,9298194954321929101383),(1459,1139516821281865896),(1460,1135030266299637916),(1461,74962477695186041887326374),(1462,135255433797798),(1463,58336611359628461123166238),(1464,9298276032309361516649),(1466,106115557032093),(1468,8043428987816261165072),(1469,1058466322915647630),(1470,8191178615430451511449),(1471,869295895300268189),(1472,8265069165717538734161),(1473,9187523484988258820246),(1474,135255433863343),(1475,15503646895),(1476,9076892560141902586022),(1477,9076626847213796335791),(1478,9150675058121249792105),(1479,106115288719480),(1480,869297544836341935),(1481,74051171000359422397972512),(1482,1085473625417834669),(1483,72845492303137862524829848),(1484,106115557187752),(1485,9187564022332975931565),(1486,1008928926641356951),(1487,15704957102),(1488,9335115474518849102011),(1489,9335137998014611202235),(1490,9298276039460147069106),(1492,16175169771),(1493,76171477328801309490880695),(1495,15101296859),(1496,135255903920343),(1497,76473708765689468830515373),(1498,9298276039460415545527),(1499,76171477328801312644939950),(1500,623997044508743027778053873833),(1501,869297544769167533),(1503,16376553695),(1504,869298094524981417),(1505,14698537114),(1506,1058448729051652264),(1507,7121285486199533084817),(1508,5111781312735544317300865888043038),(1509,9335065932719830827163),(1511,103367622207080622914215958),(1512,626472622208523650349258932396),(1513,76473413581743947922235564),(1514,1121520016837296279),(1515,14966972446),(1516,626472622208523650349258932401),(1518,16308953266),(1519,8523238036351483216022),(1520,1108016365720494249),(1521,623997044508990757093707776169),(1522,7600770183740147687454),(1523,133606636478679),(1524,120410416324795),(1525,1139513522210095258),(1527,86864572850191),(1528,1139543212782157992),(1529,15973433518),(1532,1139547611231748280),(1533,1085495067438227601),(1534,1523827),(1535,1982650),(1536,1139544861982597307),(1537,279803768724178316658479456278),(1538,11437373169657520111647),(1539,869298093987979409),(1540,1139545961963937973),(1541,11806425149670160719904),(1542,9187586540330844307622),(1543,23878056036510077672480790),(1544,1771099117852869967886),(1547,1013416031648342161),(1548,869298093786661009),(1549,136351186878555),(1550,12322888959833724805134),(1552,10551749296938616569873),(1553,15975425339125202829350),(1557,2064626),(1558,609124836899114547624117919916),(1559,7895909093815544946774),(1560,10551893420373096783898),(1565,139102986404013),(1566,13577312604388260708369),(1567,128657222451259),(1568,1139547611231649980),(1570,133055268962363),(1571,76473745663671871773016216),(1575,136902151209120),(1577,1139543212648169648),(1578,7896026205551489368087),(1582,5111783788617652277633343510962343),(1583,139104060121269),(1585,76473745663680668939780273),(1587,139104529866933),(1590,86441553765684210439553055),(1591,609139646203511338684223185065),(1593,616566985941803192001534238888),(1594,1360130521396797457),(1601,1982555),(1602,133055537717338),(1603,16913416410),(1608,10552357352161302282254),(1611,8782835535256033999974307333398542),(1612,16510238834),(1614,29319698112926091990794254),(1616,1785981),(1617,133051376689180),(1618,609123023399700154339734945960),(1621,1139543212782108844),(1622,26296165934664915385311249),(1625,16242262141),(1632,76170554586208780323364894),(1633,623997044508873633816582217907),(1642,14966972506),(1648,842273747646128219),(1650,102816619585627),(1652,129205167095976),(1656,9335169524304802873450),(1660,74054860457265503704383520),(1663,35365286342613526883942406),(1664,1982698),(1666,133056612122702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1951300 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63e3b985350e2d 0xbf427585e508f9 0x37c001817b0526 0x54144840d0822) (w 0x4c20a80a7001a 0xa2420680c68007 0x2ac4dc8606818f 0x2c3c293826509e6)) (q (w 0xa242b081970316 0xa4a06fc15b02ba 0xbf404182df0282 0x57414480df137a) (w 0x2b5415540df82b6 0x1584041818b04c2 0x56c0ae82890ac6 0x37c5eb8b3f07e2))) (q (q (w 0x20e208840d082a 0x31c041836f0555 0x5420684110006 0x1d1400980a7001a) (w 0x13bc00c40038dda 0x14e42a08722801b 0x48408e86948027 0x1a742a08692802b)) (q (w 0x1c6429d877c8107 0x1cf415c40138026 0x484096868e814f 0x15842748018818f) (w 0x1a7429c86a681bf 0x1f41d380648283 0x3f43e987ec82f7 0x5ec5b1867d0ef6)))) (q (q (q (w 0x104420681f1074e 0x65403e81f0832b 0xc20880df081a 0x51c0a084190396) (w 0xa2c21b82f901be 0x103420c81cb0006 0x2d6206fc2d90822 0xbec17c82030412)) (q (w 0x13b446a8160832b 0x1db42ae855b0912 0x81e21087ed07be 0x1fc407d86170e2d) (w 0xac10386270fc2 0x51c0ca42078cf6 0x8c60bd8742832b 0x1d9416c8195040d))) (q (q (w 0x2c5411887650306 0x60e20c81cb0006 0x99c13184ed0635 0x1d410f81a3177e) (w 0x14f403280830d46 0x1a6c34e8b150ac2 0x50420c81cb0006 0x72c00180df0306)) (q (w 0x1b4c208840d0832 0x37e08e869680cb 0xc03281838da6 0x1dda032c4190396) (w 0x28620cac71d0a82 0x15840b8846317f2 0xb4c1df81fa840f 0xa2c20c84b5058a))))) (q (q (q (q (w 0x80c00681608527 0x26f417c81510412 0x10641458293001b 0x249436442938ac2) (w 0x26bc25a42b98efe 0x115c0ca42e18ac2 0x11542f389a30ef6 0x10841bb83ed046a)) (q (w 0xd2400987ef0a76 0x26343df861d061e 0x167c2cd85f11292 0x1af438c85cd0182) (w 0x150c04182b902f6 0xc2403e80828613 0xc2620c8b150302 0xbe40a88bc70919))) (q (q (w 0x33415c430f85ee 0x1a7429e86a2819b 0xae403e83668573 0xa1c0b081a3019a) (w 0xb1418782690502 0x33620c8b150612 0x10342b08a7f0025 0x104403280cd058a)) (q (w 0x10640e58003081a 0x1584066828b001a 0x19420881cb0006 0x363698419081a) (w 0x33608e81190d19 0x33434781250d59 0xc032800d019b 0x582006c4190396)))) (q (q (q (w 0x83c0a84065850e 0x1ca2184c2f905ee 0x14fc38a400d801a 0xd061a7893a8637) (w 0xdbe18d83678d5e 0x1c821bdc53f0d25 0x2c541bd836f0a7e 0xdbe20c81cb0006)) (q (w 0x8d422a8457058d 0x18743af891d07d2 0xd641aa853b0f7e 0x17344a4859f0b36) (w 0x1ae43b08a8f0eb6 0x8d603e83670e2a 0x17c418387f30361 0x158411a875d1522))) (q (q (w 0x30449e41b18ac6 0x1a64349803b069e 0x6c2163c68d0d4a 0x2c54163824b06de) (w 0x6c620c81cb0006 0x1d4c3b684b71679 0x72c0018b150362 0x118426141b18832)) (q (w 0x109418383490e3a 0x14fc420861d071a 0xc6c357859f0b36 0x2c542b1837b00fa) (w 0x82c20c81cb0006 0x6445df8a1886df 0x158426084c30aa2 0x82c16982c50ac6)))))) (q (q (q (q (q (w 0x135e25b8c3088cf 0x29ec148836f0ea6 0xd2421286270fc2 0x2c542a181b108ce) (w 0xb1420c81cb0006 0x11bc2a441b1896a 0x14ec3d0436f8396 0x119e16382350e42)) (q (w 0xbdc0f08bc70ba1 0x1476622871689d7 0x58407984eb08ce 0x544101820906de) (w 0x6c418482f905ee 0x150c0e58003162a 0xc1c3c841b18832 0xec1b3888306df))) (q (q (w 0xd3c265842488cf 0xa4c0d845238076 0x6c620c81cb0006 0x8d2029c0530541) (w 0x1e8211ac75d0636 0x1efc29d88eb1316 0x1abc3d187210b3e 0x1584163823506ce)) (q (w 0x150c20c81cb0006 0x115c350405380a6 0x34141b389fb0d52 0x274423b896316d6) (w 0x2ccc10f855d014e 0x15dc25f83d304b2 0x105c2b1856100a6 0x72c0018b1504d2)))) (q (q (q (w 0xa2c14384b50832 0x79a029c1b10502 0x58425f81a3043e 0x1574244876c814f) (w 0x108421283df069e 0x12dc07d859b0c3a 0x1d4c0b0803b014e 0xa1c58a84b500a6)) (q (w 0x105c0d882810516 0x14e20c81cb0006 0x161429c89290ebd 0x2cec18840a78ac2) (w 0x29e20580a70076 0x6c634c83b10ec1 0xec1a783e71555 0x8d655487b90362))) (q (q (w 0x68c05d833f014e 0x72c001857702c2 0xa0420c80530816 0xbbc21040a7850e) (w 0xec1e4859b0c3a 0x96620c840b0e7e 0xec435189bf0cd1 0xd241a887b90e9e)) (q (w 0xf8c29e83e715d6 0xf242cd861d1556 0x96455481b10076 0x10640e58003014e) (w 0xa1c5b380530816 0x86c41e40a78502 0x14e4492875f00ea 0x108212cc6b90b0a))))) (q (q (q (q (w 0x177430e834f0fd2 0x96401d83c90b36 0xec2e342598816 0x58411a82588527) (w 0x5440f082030412 0xc2417c82f7061e 0x14c20581cb0006 0x161211ac0a70832)) (q (w 0x96616287150a82 0x15440c884d31431 0x1fa410584c10986 0x10842128349069e) (w 0xec1e4859b0c3a 0xb142b1856104b2 0x29c11a84b505a6 0x1a8a053c0530816))) (q (q (w 0x13046298cf10762 0xd241a787b90416 0x2aac01d853d07ce 0x12d40538aa90362) (w 0x72c0018563046a 0x29e20c80530816 0x8240b084ef14e1 0xbe417b81510406)) (q (w 0x4a11ac28b0816 0xe44132819117f2 0xb1416984b503f6 0x102c053828b046a) (w 0x72c001856100a6 0x73422140538832 0x33402986d2814f 0x14e20c81cb0006)))) (q (q (q (w 0x1d0434b83670e95 0x10640e58003162a 0xfdc2ae8bf10e7e 0x73616c8419082e) (w 0x108411ac3df078d 0xec07d859b0c3a 0xb642bb80bb0e7e 0x8d611a8aea84b3)) (q (w 0x58439e80eb1329 0x166c30e82350f72 0x9640d8803b01f6 0x72c00185770176) (w 0xa2c14082d90832 0x51c60c4235850e 0x1f84636874284b3 0x1d2c1a784250c4e))) (q (q (w 0x73439f840b0e26 0x122410288c4839b 0xc4616c856304b2 0x73620c81cd02c2) (w 0x1d3a18dc3b10e49 0x73419fc6970762 0xa041458287046a 0x14c20c81cb0006)) (q (w 0x71c55182ca839b 0xb6420c8311046b 0x12e411f8ae28597 0x158c2b0855d0ab6) (w 0x1a241d886688793 0x108421181b106a2 0xf9c1ef83c887cf 0xc109801d02c2))))))) (q (q (q (q (q (q (w 0x189c16584190396 0xb6417b82f9028e 0x15744ed87b88793 0x108c1ce83df144e) (w 0x82c0cb8aa3084a 0x325c313864b0792 0xbdc0a381e11512 0x72c00181cd05f2)) (q (w 0x37c02982d90832 0x1b4c20c81cb0006 0x37e22b8a0480a7 0x114437286dd0762) (w 0x9942b18391144e 0x162404f41cd8ac2 0x14c394409f8fc2 0xa14505400d801a))) (q (q (w 0xa160f08a7c80a7 0x1a245518b930ab1 0x106412c8311038e 0xa14017816105b2) (w 0xbec134828b162a 0xc16c813312ae 0x105420984190396 0xc460dd8c06850b)) (q (w 0x41442a8bd905f5 0xb5c01985770346 0xe8e16b83a28793 0x1dfc28a84dd0ff5) (w 0xb5c30f87bf0792 0xa1414583a304d2 0x2962142c419081e 0xbe417b810703c2)))) (q (q (q (w 0x2c5414243c98ac2 0xc16b83c90516 0x15f420984190396 0x68c34142858c4e) (w 0x19f42a0853d0ce6 0xb5c1428311005e 0xbea142c40f02c2 0xc4420a81330596)) (q (w 0x2a8c21242cb85ae 0xe8e20c8b150746 0xa2c21b82351379 0xb5c18882cb0746) (w 0x58420a8413081e 0x10640e58003050a 0x4a11ac4150e7e 0xbe408382630432))) (q (q (w 0x8d414082d301e6 0x1392079c40f0ac2 0x158417c82f7020e 0x6dc33e4235850e) (w 0x6041b58541036f 0xa1633382c505c2 0x1dda165c08706d5 0x19f45a487ef157e)) (q (w 0x65c0c082cb0a82 0xa1408382fd0316 0xb14143840f0ac2 0x199c20980f3046a) (w 0x4ec4a941078c3a 0x3cc14381070303 0x105407a858c820f 0xd445bc8b52850b))))) (q (q (q (q (w 0xa1408383e7084a 0x8d41628957081e 0x105407982870302 0x41e20c81cb0006) (w 0x1da41f18029003d 0x1aec38b80c50cf6 0x15041b5401f8d36 0x10640e58003003e)) (q (w 0x6dc3b2401f8cce 0x16642c68667003e 0x2a8c21286270c3a 0x103c0838437040e) (w 0xac44ab817d02ba 0xa1c0c08235058a 0x3d4209841501e6 0xe740fd8b14803f))) (q (q (w 0xa1c11a82c5003e 0xc20980f302ba 0x19da00fc4190396 0x72c00186970256) (w 0xbec14085e50832 0xa600f811105b2 0x49c346812b0cd5 0x1a5c09286b6818b)) (q (w 0x3d616b831081e7 0x72c001802901e5 0x4442bd801f0832 0x6040624029803e) (w 0x7c014828712ae 0x1ca420c81cb0006 0x9640b0400d801a 0x10841a88233003f)))) (q (q (q (w 0x1eaa014c3c3084a 0x1a5a079c6ab0762 0xa2c19f41078762 0x49e18d8692824b) (w 0x1d4a0c0c3c30555 0x96433d41b78b0a 0x7ee3a1840b02c2 0x81e155840b031d)) (q (w 0xa1635586af0dcd 0x14d4367856d0d25 0x1cfc31387e1050a 0xc5c5a842cb81ba) (w 0x167c0b087bf04b2 0x1b4c3a786970d5e 0xb2c210842504d2 0xa041458181040e))) (q (q (w 0x1cfc20c81cb0006 0x2aaa103c18119aa 0x96620c8b150816 0xc3420584d70dad) (w 0x30bc3b942cb836e 0xb8620c83e50816 0xb2c20684110ec9 0x108431387e10597)) (q (w 0x1abc349430d85c2 0x1f8414285350d9e 0x2a3c49343118c4e 0x1f42e643178d32) (w 0x103434e87190d7a 0x1f8418880c9062e 0xc12c830d0c4e 0x1a32064c4190396)))))) (q (q (q (q (q (w 0xa141f78cc10d5e 0xc4620c81cb0006 0x1e9218dc3ef0d91 0x17d2018c79f0062) (w 0x12040b0803107de 0x1d8a018c349069e 0xc419fc6b907de 0xf9420689fd0063)) (q (w 0xc3406484250842 0xc0c08259040e 0xa2c14084190396 0x10640e580030306) (w 0x2a2464b86d2840f 0x2d421e4c1e10747 0x10de212842107c2 0x2c3c102804b18e5))) (q (q (w 0x325c220404b92fe 0x108c1f08afd0f4a 0x10dc1ce804b1546 0x11061e181e11512) (w 0x325c36b840b0db1 0x1d945b18a088887 0x10342088bd70d3a 0xc31387e10792)) (q (w 0x19ea228c4190396 0x6dc1a8867d0816 0xd4429a86728973 0x60008372897f) (w 0x51c25f85350e29 0x9642128b5105f2 0x44420c81cb0006 0x1dea261c2f9028e)))) (q (q (q (w 0xe74025876d0816 0x192c2128423021e 0x2a240f084430972 0x1d7c0b18b88821f) (w 0x1f42b0853b1116 0x58425f86990e2a 0x10945518b51040a 0x10640e5800303c2)) (q (w 0x1154551886e8887 0xe741d38b310096 0x158464b864b0886 0x78420c81cb0006) (w 0xe9c55d44438706 0x110c347866d0daa 0xc54484c3021e 0x60422884190396))) (q (q (w 0xbdc17c8111028e 0x1b12087c2b3040e 0xd9c221c7a507de 0xb1e21082c7067e) (w 0x1b543708cc115d5 0x7cc16344518dce 0x7ce20c81cb0006 0xb840db8aeb0e95)) (q (w 0x1d920f9c45103e6 0x104434e83e5123a 0x72c00181f3081a 0xec18b41f38832) (w 0x1b3a163c7e1192e 0xb1c58243178a6a 0x78420c81cb0006 0x189c3f082cb0566))))) (q (q (q (q (w 0x43c184818103e6 0x81c17c82f70222 0x43e20c81cb0006 0xe74587818104b1) (w 0x7ce20c81cb0006 0x1034119891701c9 0x39621284211546 0x189c1d18411012d)) (q (w 0x65c13281f301ca 0x784104820b0316 0xa1c17c82f70222 0x72c0018561021e) (w 0x20420b410f8832 0x20620c84b90706 0x10941ce804b04b1 0x5442ab82050102))) (q (q (w 0x13ac20c81cb0006 0xbdc17c810f0396 0xf9c1f080f28103 0xc21b844103e7) (w 0xc3a103c4190396 0xf0c1038233828e 0x10640e580030102 0x20617b82f9021e)) (q (w 0x10841ce804b1629 0xbdc20c875107c2 0x1aac1d387728097 0xbdc0258556840f) (w 0x20420684110e86 0x10640e58003021e 0xbe4040840d0466 0x43c20c81cb0006)))) (q (q (q (w 0xbac2b180228097 0x27f420b80d3055e 0x106407284b90706 0x10941a4828b0502) (w 0x206107874a8047 0x7ec17d873f06ce 0xc0a386970da6 0x7ee02484190396)) (q (w 0x1e92163c31b0f55 0x145422a85451356 0x167c3df82c70a32 0xb8419f834f0622) (w 0x10841a4802303f6 0xc2b18259084a 0x9a408784190396 0x8e025828b0502))) (q (q (w 0x1d8a0f9c1f3086d 0x108455283e10052 0x72c0018023024a 0x8e02582810832) (w 0xf84355817b0ee5 0x2f5c58a84210e86 0xa2c011840d0822 0x10640e580030096)) (q (w 0xf240e584ea8047 0x25c131402985ee 0x4962b082190097 0x7ee33d8c210dad) (w 0xc09282eb0aad 0x104411984190396 0xbe417b8029081a 0xa620c81cb0006)))))))) (q (q (q (q (q (q (q (w 0x2ec06980fb0db1 0xa1429886a2824b 0x79c4428d050d5e 0x102c64287808467) (w 0xabc0d1821f0466 0xc0b081250467 0xa043f084190396 0x43c01186270052)) (q (w 0xb2e67082ae824b 0x58416580bb12e1 0xa414087e1024a 0x2a2408780230c4e) (w 0x4940a881be824b 0xa0420c81cb0006 0x43c01186270052 0xa4140801e824b))) (q (q (w 0x49408780230c4e 0x1a6403e81b6803f 0x49607d80f90076 0x2ec0928ae50dcd) (w 0x72c00181610466 0xa414087e10832 0x6de08780230c4e 0x2ec157821f1945)) (q (w 0xe12119c0fb14a2 0x8ce119803b176a 0x6dc11985391791 0xa2c3f08561003e) (w 0x43c01186270052 0x321c1458baa803f 0x189c014801f081a 0x7e08785610046)))) (q (q (q (w 0x72c00182591939 0x73437040238832 0x189c64b868f0cda 0x8c1e181f3082e) (w 0x72c0018a891546 0x26e450a80e30832 0x824105818b032e 0x57414382f703c2)) (q (w 0x60c0878561003e 0x7e20c81cb0006 0x91c1318b9d12fd 0x1082011c5610476) (w 0x1a92014cb1d067e 0x2baa071c68d0c56 0x38c1d3876d05c2 0x6f400f40e3840e))) (q (q (w 0x72c001802302c2 0x25a011c01f0832 0xc12c830d0706 0x98c0c084190396) (w 0x7c2b082d10476 0x10940188420821f 0x72c00180c904b2 0xbf40a881810832)) (q (w 0x43c0b082d50386 0x10640e580030046 0x7c5cc82b3003e 0x9bc5ba889e8047) (w 0x60c00f80230502 0x8e20c81cb0006 0x2b6a018c56303d9 0x7b2064c209028e))))) (q (q (q (q (w 0x158c21280e50692 0x3b41ed8742821f 0x1d4132818b15b6 0x158409280fd0176) (w 0xa1c20c81cb0006 0x1f8436980c91512 0x32400f810f0c4e 0x176c3bd410f8046)) (q (w 0x15e41ed87550cfa 0xe9c20586d68307 0x168407e868f0db2 0x3b407480750306) (w 0x6442328adb04ca 0xe745878455032e 0x72c0018561021e 0x2a2400f82870832))) (q (q (w 0xb0c0c080230192 0x3a41ed40ed803e 0x8c143820b05fa 0x96421083df003e) (w 0x10640e5800301da 0x8240a382fc81d3 0x43c07480e4821f 0x3b412c8023050e)) (q (w 0x39620c81cb0006 0x158407282bb0c4d 0x8c143810f1512 0xaac00f82c3160a) (w 0xb0c0c0801f0586 0x7c16182b3003e 0x3a61438bb881cb 0xd3c1a480310885)))) (q (q (q (w 0xc60148421084a 0x3b61708311067d 0x60e3b982850ec5 0x1f8409280bb0261) (w 0x72c00180310c4e 0x106401180e50da6 0x169413240318816 0x64423280e30076)) (q (w 0x102c0188b31163a 0xa1c0e580030ac2 0x106401180e50da6 0xaa413040318e86) (w 0xe74587819101c7 0xb7c14385610842 0x2a9400f815b02ba 0x496011803101ca))) (q (q (w 0x1b2c3b1803b14a1 0x189c3f081318a66 0x3943698031024a 0xde400880a08063) (w 0x18242c0837305fe 0x14bc2b9856b0716 0x3f405f80bd006e 0x1f842c8860b124e)) (q (w 0xe9c21086270c3a 0x1e0434e876500fa 0x5f40e580030d7a 0x81a008c41907ca) (w 0x239436540a18a66 0x1f8429986ab0ee6 0x4405084210c4e 0xc4206841107ca)))))) (q (q (q (q (q (w 0x3a456d81510092 0x1b4c0e580030ac2 0x56c0ae80e505be 0x4600f84190046) (w 0x9944dc807512b9 0x26ac22a819108c2 0x110c14385630ac2 0x27f42cf87bf1082)) (q (w 0xb8416380ed0692 0xa42108425069e 0x56c0ae80e505be 0x964205801f0046) (w 0x72c00180110786 0x5643af40298832 0x1abc353403182ba 0xc448c821f0ede))) (q (q (w 0x4414385610a5e 0x189c3f0840b0306 0x39416f86d30052 0x7c011815b02ba) (w 0xa620c81cb0006 0x108412c853301e5 0x2462018c59b0c3a 0x1e04297877d043e)) (q (w 0x1b4c14381310eaa 0xc40ad815d05be 0x39401483e50046 0x72c001801f0022) (w 0xd3c3dc40118832 0x106421084230362 0xc60c88b228053 0x321c050c21f0095)))) (q (q (q (w 0xb7c008840d0822 0x72c001856101ca 0x56c0ae801f0832 0x1a3a008c023050e) (w 0x19a200fc11f0256 0x43c00f866d023a 0x8c1438011019a 0x4620c81cb0006)) (q (w 0x4200fc287102d 0x86c0b040238b5a 0x321c42a802281cb 0x19f2008c011081e) (w 0x2862011c755005e 0xadc3b840ed8482 0x62c071410f8d12 0x34008872881c7))) (q (q (w 0x461df8a26801b 0x1b4a08fc17f02d5 0x189c3f0873f0d5e 0x4ae1df8b0e824b) (w 0x4c60a3820305e9 0xf620acc4810609 0xf0c29a816b904e 0x5f61f785f507be)) (q (w 0x10820c1c11d0da5 0x562092c17d024a 0x1f407e802710b6 0x5f421086270fc2) (w 0x4960c18317024a 0x220c3d2899316c9 0x4743b1803b06ce 0x496092875082b3))))) (q (q (q (q (w 0x5f65448aa315fd 0x1e820c1c2d913d1 0xe9c08e875f06ce 0x73614580a0836f) (w 0xb8c00681250555 0x2d0c0a94125874e 0x7ce4e382a083db 0xa82119c3071105)) (q (w 0x9be171800d1446 0xa161d3811d08cd 0x140c13781f30e7e 0x542137c2e3001a) (w 0xbdc10181c7004a 0x265c150402585f2 0xb8c006850304de 0x93e0af824e84df))) (q (q (w 0x6da159c4911009 0x9bc0a982b317fa 0x23040a94125824a 0x4c0e581ed0abe) (w 0x260c092c26f024a 0x9be0dd8b0683db 0x8ca15bc52f036d 0x1d7c3c982bb8076)) (q (w 0x56415b89930a5e 0xe9c08e82e3001a 0xafc4d8830882b3 0x121459981610502) (w 0x12aa15bc49508ea 0x106415b82cb9966 0x7b409281590136 0xb4647a82ca856f)))) (q (q (q (w 0x321c0f68159056e 0xa0418442b783da 0x2ccc157816101a6 0xb86162801d049e) (w 0x292217fc5071385 0x249c4c6859f0992 0x1d8459982af0176 0x2432182c2c5153e)) (q (w 0xa2c4de830d978e 0x1d643ae830509fa 0x4740e582ff050a 0x260c0db82c5074e) (w 0x1e62142c2e3001a 0x14dc1428d0506ce 0xe9c08e81b702fa 0xadc4c182e100fa))) (q (q (w 0x6de20c809b024a 0x84c028805516f5 0x5841408b5505f2 0xb145a184fd153e) (w 0xc162838b02850b 0x944868bc70425 0xc3e162828b137a 0xc4616280250151)) (q (w 0xa0418bcb471539 0xa14162830f0622 0xc1420c809b05c2 0xb145cf8bd0861f) (w 0xc440af83168623 0x6dc142830f09fa 0x26c20c81cb05c2 0x49415b8983058a))))))) (q (q (q (q (q (q (w 0xc220dbc2e3001a 0x2e7c4ce82f901d6 0x2ccc15781610502 0x93e162801d049e) (w 0x6de08e81b70461 0x8240a883f700dd 0x1be0ad82f905ee 0xb0c5cb891b08d5)) (q (w 0x264c17e82f709fa 0xa1c10584951506 0x564643809b05a2 0x6dc171800d03da) (w 0xfdc5124159824a 0x1dec2b6891683db 0x3740bd81ed0cfa 0xbe4104820b02a2))) (q (q (w 0xa940ac82c515e2 0xe9c0db8287024a 0x26c171800d0832 0x1f4c0144125823a) (w 0xf5405d83df01f2 0xec547402987ba 0x25ba0acc0fd01f2 0x1d020dbc5030516)) (q (w 0x16a441a4231824a 0x2ec1ef80f90b36 0xe6c03a898107aa 0x8c4171800d0a06) (w 0x4c2118c2ab023a 0x51c32f413185aa 0xb460ae8ba4856f 0x8c2170c503065d)))) (q (q (q (w 0x2ec4a442319306 0xc3e24f87da8613 0xc461458b831429 0xb8c006839b0e81) (w 0xb8c0068b1e8637 0x1e9429787a0865f 0x10941a7833e86cf 0xe0e1b3833f8842)) (q (w 0x1d8a09ac03b0269 0x1ce21c2c75f0a5e 0x1dc21d1c15d0a0e 0x2a21e4c50909fa) (w 0x1e9a054c28b1736 0xb2a1ecc7ab0a5e 0xb8c00683e5938e 0x2bfa20bc23107cf))) (q (q (w 0x1d4c21bc03b069e 0x2f1c58344418eda 0x111c50a44439666 0xbfc1458565173e) (w 0x5f42218c0d08a3 0xb8c00681cb00ea 0xa2c22882648887 0x1144182844288a3)) (q (w 0x110e171800d0396 0xc065998bc70601 0x2e7c228c86302c1 0x18941c144618396) (w 0x58416082b7055e 0x5f4230828104b6 0xbfc20b811d00ea 0x8c4171800d04fe))))) (q (q (q (q (w 0x15f457782f6856f 0x10940a886270586 0x72c5448aa308fa 0xadc19743838832) (w 0x474221830f024a 0xade20b827f0462 0xc060e583011219 0xb041a78309055d)) (q (w 0x96c1c2816106ce 0x1d408e83010502 0x9fc08e807502fa 0xc6c20b82b70462) (w 0x11a450a42b7824a 0xc06145890d0432 0xb8c00689970595 0xade11882b70613))) (q (q (w 0xc3e143815d17c5 0x3418dc2ff0595 0xaa4606432f85c6 0x5740748ae9137a) (w 0xcbe1f3832f050e 0x3403a8029190d 0x2c7c19783e705c6 0x9fc15b82e3001a)) (q (w 0x8c404d811d024a 0xbd2014c2310612 0xe1215bc2c3028e 0x189c3f080fd0076) (w 0x82415b8367067e 0x14bc3b942b782fa 0xa428482f59162 0xf92014c1250496)))) (q (q (q (w 0x49401483b10792 0xc26171800d0462 0xa2c29481cb046d 0xe74171800d05fe) (w 0xb1c0b58aaa846f 0xa9460183df07c2 0x1e8c0d8899101e6 0x3420c8237162a)) (q (w 0x8c408e809b05c6 0xec41e4839d04fe 0x3ce18481250052 0x3cc171800d0609) (w 0x3cc180874e81e7 0x9fc11881cb0612 0x49401483b10792 0xe74279852881e7))) (q (q (w 0x3cc3a7828702ba 0x8c401483b10792 0x96c26d4029824a 0x5ae61f871681e7) (w 0x7ce171800d03e5 0x7ca118c39b02d5 0xa1c0ce42379306 0x8dc0f9819d849e)) (q (w 0xa404d84190396 0x8de159815283e7 0x72c0f98503033a 0x7ce014809b0832) (w 0x1ae2127c50314fd 0x1fa41a78755124a 0x108421283df07aa 0x60c0ac859b0c3a)))))) (q (q (q (q (q (w 0xc1403a818382fa 0x58212dc2e3001a 0x98c10d84b5004a 0xb1e281826502e2) (w 0x1d4c3b2831d0269 0xe6c184c76d0ed6 0x140c20c825b058e 0xb8c00683051446)) (q (w 0x96c28180f284b7 0x75408f81d084b7 0x189c2b8857d0b62 0xd3c09a8425063e) (w 0x1d4c03b80790076 0x4743b684410ed6 0x288c182825b0736 0x47404d824b0876))) (q (q (w 0x3428181f3024a 0x60a03bc02905c6 0x1e603a82e3001a 0xf52012c2d70049) (w 0x940b0806f1206 0x1fbc4cb806909d2 0x1e44cb8c670e82 0xb8c00685030832)) (q (w 0x49408e809b01e6 0x1be014850303e6 0xbdc26582d9096d 0xec1a7818b084a) (w 0xe6c3b6875302c2 0xb8c0068419004a 0x140c131821b04ca 0x1d94065852281e7)))) (q (q (q (w 0x32e3b687170ea6 0x1b2208fc2d70bed 0x1d843d1877f0526 0x3cc1cd80ca826b) (w 0x7cc092811d0136 0x1dc01482e3001a 0x8c2065c06f0a06 0x13a457340f38a06)) (q (w 0x32c4cb80f28307 0xb8c0068503024a 0x1f2c3b840cb80de 0xe6c3b4876d0ea6) (w 0x140c0f98125023a 0x1bc03b82e3001a 0x1de065828b04d2 0x1bc03b89970461))) (q (q (w 0xb8c0068503024a 0xf540cd8aaa80df 0x300c07e83df0fc2 0x1ee40d8803b069e) (w 0xb8c006841910c2 0x1de5c78075073a 0x984486818b05ed 0xe7443083ea8197)) (q (w 0x1dc5c78503132e 0x2c5203bc2e3001a 0x140c20c88610736 0xe6458a40f3873a) (w 0x140c20c80f30516 0x1bc1d88077073a 0x47404d82e3001a 0x54a037c1f30052))))) (q (q (q (q (w 0xe6a03bc5071386 0x1424171800d00f2 0x3ce278811e80f3 0x13bc50c819102ed) (w 0x2ffa0cdcb0f0a52 0x6c64c1806f80de 0xc2403a802517bd 0x3417f84190882)) (q (w 0x824228402585c6 0xbfc5cf807502fa 0xe6c0e582e3001a 0xb1414589bd004a) (w 0xc5c171800d0a0e 0x3417f8b9f058a 0x2cca012c1cb05c6 0x111c60682318376))) (q (q (w 0xb144de8a11161e 0x941ce83170a0e 0x141c17f8565173e 0xb14171800d0396) (w 0x58c0c58382804b 0x96e1318265178e 0x8245e3890f08a1 0x159412d807502fa)) (q (w 0x72c27e828b137a 0xa4e16282e3001a 0x5f4163c2090619 0x72c578825b00ea) (w 0x15942528a9f16b6 0x96e171800d0396 0x79c22b89f313f5 0xf243b4876d0ea6)))) (q (q (q (w 0xa4c12d855f0a12 0x2f14486425b804a 0xa2c4de8b0f032e 0x62c5994293858a) (w 0xc26578826304ca 0x159425282930e9d 0x96c1ce83b10792 0xb8c00681cb004a)) (q (w 0x7cc092811d0136 0x960d8802900de 0x26f414582311219 0x265c1828073058a) (w 0xb144cb8b9f062e 0x82414281f080e7 0x2bc40f08a050cf6 0x2a7c5ad876d0396))) (q (q (w 0x1da43b6845703ce 0x1cc28484fd0792 0x72c171800d060a 0x26f41b68b0e80e7) (w 0x1cc1ce8305058a 0x49408e81f30362 0x94171800d00de 0x265c5cf83170052)) (q (w 0x9403983b10792 0x7cc03782c50362 0x72c08e81250052 0x2a2012c2e3001a) (w 0x10fc30e4029861e 0x1b4a037c34f084a 0x1ce34b8025804a 0x141c0b88463089d))))))))) (q (q (q (q (q (q (q (q (w 0x34511834a8137 0x71c10940a985c6 0x6c625b81fa824b 0xe6a0e3c0c30e31) (w 0x46435b41e78122 0x6a412389bc83e7 0x8c6104816083f7 0x50c05881971391)) (q (w 0x96e27e8a45142a 0xa1627e8ae91431 0x115c1af81eb0965 0xc36112890c8527) (w 0xc5e17e8203034d 0x1a5a18ec2890d2d 0x9413f82d91342 0xcbe24d88c0863f))) (q (q (w 0xcfe00e89c707d5 0x10943b8839d1069 0x166c40a861d183a 0xec1a780fb0b42) (w 0x265c3ca8761026a 0x1b2408c87a31386 0x1c9436480c107d6 0x140c18f833f049e)) (q (w 0x4d613f82e3001a 0x140c29f81e70a49 0x271c24a87130a1a 0xc7c09a83390a06) (w 0xa24171800d0b5e 0x140c0f3433f80e6 0x1d6c1d2834086db 0x14fc0b587990522)))) (q (q (q (w 0xbf40a5867282d7 0x109453e81e103d6 0x111438b834f074a 0xdb40b587210e2a) (w 0xa2418f89c3060a 0xb8c006850300e6 0x2020b5c33f026a 0x187417e8425069e)) (q (w 0x5640be859b0296 0x5f62f984248103 0x52c17e89110461 0x86c0b1817d1546) (w 0x20403a826304ca 0xa2418f873f0076 0x20619f850300e6 0x2bac2d085790659))) (q (q (w 0xd3c01d84cb01f6 0x12dc3b687530ed2 0x2041d683af074a 0xcfc09a831f0a86) (w 0x140c4cb846f02d6 0xdb4171800d04fe 0xa8403982e3001a 0x1da040c31f03e6)) (q (w 0x1de04082e3001a 0xbf448882d30ae9 0xd3c60e413585f2 0x1e4c3af803b02d7) (w 0x11140b5417d8f42 0x14ec390871d0e2a 0x89c0e9416b82fa 0x4d40a58a8901f6))))) (q (q (q (q (w 0x56403a826502c6 0x4d6144857d0fc2 0x4d4300816b0a39 0x1cc040823700ee) (w 0x1e203bc27f063e 0x265c03b8987073a 0x8dc14482e3001a 0x1de13f80730102)) (q (w 0x230203cc0bb07b9 0x54c03b855f0396 0x1b4c18f81f30102 0x1dc4c1831a80ef) (w 0xb42040c2e3001a 0x64417e80ab161e 0x26e4190847b04c6 0x2040e58503043e))) (q (q (w 0x4d603b80730512 0x303413280ab1985 0x5740748ae905fa 0x72c27e80290602) (w 0x4d43a780770512 0x2eda0b5c08100e6 0xbfc283817d843e 0x72c22f890c844f)) (q (w 0x20403b80730512 0x3409a83e4846f 0x4bc131429185c6 0x5941d282b6825f) (w 0x344cb812f00ea 0x4d44ac816b05c6 0x1cc11b80770512 0x4be09a82cb0522)))) (q (q (q (w 0x2ec20d802b01dd 0xafc5aa82af03c2 0x29e409a81610432 0x1cc144833900ee) (w 0x5941dc82ca82cb 0x1cc14480770396 0x2f0c3af4165826a 0x199c07d8b490176)) (q (w 0x1084313861d0fc2 0x1e4c34383ef0056 0x8de643852f0d8e 0x27f43b184df0c39) (w 0xe9411b87970d16 0x2fa411bc2f50a1a 0x92c10582f7190e 0x1dc144895902d6))) (q (q (w 0x2cfc2848081026a 0xa46039812f02ca 0xa4416588f5046d 0x4bc2848165167e) (w 0x1dc1258959026a 0x204039828902d6 0x4be281896e8103 0x46435b828912b1)) (q (w 0x1ce03b80730102 0x140c10f89ad08a1 0x2040ce8a128103 0x7b40a0408195e2) (w 0x1dc03982e3001a 0x2040c589b9004a 0x2bc420c81cb02a2 0x1dc03982c505f2)))))) (q (q (q (q (q (w 0x72c4c98a128103 0x1cc57882e3001a 0x20145cf413580ee 0x2ccc48681610abe) (w 0x4d42ab816594f2 0x1dc0398af10396 0x2a742398bd8826b 0x159418480ab161e)) (q (w 0x56c0ae82c505f2 0x2040c589b9032e 0x4d410582e3001a 0x206039807715e2) (w 0x5ae3448c3d0f45 0x1a240b5802b0fc9 0x1db20b5caf103c2 0x190421284b1074a))) (q (q (w 0x7442dd87c5101e 0x19ea0cecaa31512 0x744212802b074a 0x192c324857d101e) (w 0xd2452b42378962 0x5ac0ce874b046e 0x142427e8a9d08ee 0x82c4dc80810abe)) (q (w 0x72c09a815d0316 0x2bc40f082e3001a 0x1cc16282f90222 0x52c34b408180ee) (w 0xb1401282f90102 0x106a039c07300ee 0xc74039407783d6 0x592012c6d3004a)))) (q (q (q (w 0x1ce57889930416 0x26f2040c5031579 0x271c1a54135837a 0x177c28182e3001a) (w 0x5ae0178a4e82cb 0x140c13280930255 0x65c20c818b12de 0x94099847d05fa)) (q (w 0x4ae28181cb02ca 0x67638b836b0e29 0x1dcc3cb8b490ec5 0x2a40ce85350d16) (w 0x2a8c212861d0cce 0x140c171800d132e 0x2a609580c502ca 0x14d434983a70e2d))) (q (q (w 0x9404080a9040e 0x2061a582e3001a 0x2a650a81fb0a4d 0x8c2040c0810bbd) (w 0x4ec09882fd16fe 0x4ec0e583168257 0x1d42040c0250102 0x62c4e441318a5e)) (q (w 0x18400b40b18162 0x2c441540178172 0x5c1de89eb1392 0x98c132821b0bfa) (w 0x5e09c808f0a06 0x2af4112823d0169 0x97a030c08f04c6 0x291417e822512aa))))) (q (q (q (q (w 0x23c12d80610a0e 0x91441540618272 0x5c03082f905fa 0x36a00bc08f0272) (w 0x42c00b812b16d2 0x72c0408139011e 0x94171800d0832 0x1cfa00bcc2b036e)) (q (w 0x13f46064061880e 0x2c6125854a8103 0x3ca05ac40d068d 0x119463940b982be) (w 0x3ce0af833481b7 0x2eca085c01d061d 0x13dc0c1412b82be 0x60e1458a1482cb))) (q (q (w 0x134a04fc11b013d 0x126c05a41b789fe 0x42e27e810a816b 0x2492103c281165d) (w 0x13f407441198232 0x43e087876081d3 0x582112c351066d 0x321a074c2bf01d2)) (q (w 0x3401280171476 0x5e00b898305c6 0x19dc3a78ae10e95 0x82c118c4770d2e) (w 0x6ec10c8b33153a 0x4ec00b82c5055e 0x8de012813903c2 0xb145cf81ef1539)))) (q (q (q (w 0x8f6576877a83df 0x7840d482311539 0x68c184855f100a 0x72c11b810103de) (w 0x9409c813b058a 0x42118c01715e2 0x4e44318161032e 0x8c400e81a915e2)) (q (w 0x5c20c81cb15e2 0x552008c0250276 0x4414382810516 0x33a2008c017058a) (w 0x7bc118c2870502 0x4417c82fb13d6 0x4600b81cb058a 0x7be39089e50ce5))) (q (q (w 0x19cc11bc1eb01bd 0x916390871d0e4a 0x69a12dc01102a5 0x96c05c80110396) (w 0x23c0274291802e 0x13e17e839d162a 0xade16981a916a9 0x1a1c3c98b490ebd)) (q (w 0x199c0ce851d0a76 0x2a8c1ce84250c3a 0x96c4e289970336 0xb8c00681cb0276) (w 0xa2c27e8011004a 0x67600b8291003a 0x96e16b85751431 0x13f44f582fd05a6))))))) (q (q (q (q (q (q (w 0x4440ce42d18516 0x5c008829105a2 0x1e6411b878e8023 0x67629f83eb0d06) (w 0x19cc38a802f0449 0x6760ce8244844b 0xa4600889830541 0x19cc39081eb03dd)) (q (w 0xc1c053800683df 0x1a0433c8457183a 0x1e551867b0d0a 0x15f41498c750eb1) (w 0x109431085790c4e 0x1e445a4875c814f 0x187433380a705a3 0xa4c3b440a7884a))) (q (q (w 0x7ac053430f8eda 0x43c003830f05a2 0x1504333862f0af2 0x2a8c212861d0c42) (w 0x265c4e38007848a 0x2c54148846f1446 0x44428184c70832 0x344c181390276)) (q (w 0x29e012801105c6 0x4e4053828b188d 0x5c00880250832 0x916162826a814f) (w 0x72c00b80a7033a 0x7bc2388224833b 0x5ac3ad41ef8e3e 0x7bc29f86830f32)))) (q (q (q (w 0x189c30e857d0cce 0x6741828aa3084a 0x3400b80a7048a 0x13a0b5c1cb05c6) (w 0x2c5a027cb150512 0xa0455b419d8412 0x3140c5850e83df 0x8964ab82fd08fa)) (q (w 0x84c0e280f10fdd 0xa2406282d905f6 0x13c0b58225050e 0x29c12285030832) (w 0x3401280170022 0x582078c1cb05c6 0x3c40b5c87f003e 0x3c600b80a703de))) (q (q (w 0x3d607a819d02c1 0x29c0f7802501e2 0x145408740f1802e 0x187430f86670f7e) (w 0x47c1ef84dd083e 0xb6417d821305ba 0x9a41438289018a 0x131c5518007044a)) (q (w 0x288c4cb898308de 0x140c07889c7009e 0x9400b80a70022 0x72c20c82e3001a) (w 0x29c0f7802501ea 0x5c008824f002e 0xc22003c025155e 0x1c3a2400d90c6))))) (q (q (q (q (w 0xd72027c13f0023 0x12cc27184e104fa 0x29e2888519095e 0x3072078c28715e1) (w 0x2a2444140f58bf2 0x43e37386ab16ca 0xb2c297899905fe 0xbfc5c680a6838b)) (q (w 0x168465987bf0af2 0x7ac03e80fd0b3e 0x1a1c35387a10056 0x29e0e286e30f52) (w 0x7163b9852f0edd 0x23d408740a7814e 0x1d7a087c2cb0a5e 0x220c18382cb11ea))) (q (q (w 0x1a1c35387930056 0x141c17a810f0dc6 0x29e1ec824b014e 0xeac353852f0d55) (w 0xf6405381c5021f 0x8961b0891a814f 0x1aac015888316ca 0x14bc4c986e70d16)) (q (w 0x9160538c870596 0x1e4c18382250ebd 0x220c64382cb1326 0x1b8c34386a70056) (w 0x71408780a7048a 0x440a7814d07b2 0x282053c04f0222 0x294c38d80a185c2)))) (q (q (q (w 0x13c3c685030a6a 0x222a087c007014e 0x1d40b187870de2 0x1e141318261138e) (w 0x19fc015853114a6 0x1e3408782890296 0x44400381cb0db6 0x43e0538503009e)) (q (w 0xd2a0e2cbe50db9 0x2820bec50302fa 0x1c52050c503043e 0x14d4050871d060e) (w 0x167c420838d16ca 0x12644cc8a8901fa 0x140c2b281cb02fa 0x14d4050852082fb))) (q (q (w 0x1aaa112c07d0d56 0x2c2429a87ab0756 0x1b4c112817d0142 0x29c087814f029a) (w 0x1c5a0bec111009e 0x5f43b985350142 0x43c0a680a7009e 0x1ce11880728143)) (q (w 0x2a2a053c04f0da5 0x794078410f81ea 0xb1454e80b70382 0x72c0becb9f01e3) (w 0x2bc20f2c1530142 0x2dc0e8828703c2 0x1f407e85a10b72 0xb140e582b7153a)))))) (q (q (q (q (q (w 0x916278891e816f 0x50405b802b0cc1 0x1cc15b824503e2 0x29c08881cb058a) (w 0x5340a780a103ca 0x14ec33940738022 0x1ffc1c540b78d0e 0x2c2439287210e3a)) (q (w 0x26143af42458a76 0x1e845c681eb1516 0x1efc4208579048a 0x1f407e859f0b42) (w 0x14ec34942458026 0xac122424f8d4e 0x4c1f980b7049e 0x1cc15982ff0a3a))) (q (q (w 0x794008814f029a 0x1ce05380a10222 0x2de3c282ff0f05 0x1a7c28a87c7124d) (w 0x218c1348289162a 0x2a8405d81ab09ba 0x1e2c162821f055e 0x72c3c2829f0ece)) (q (w 0x1cc2d780a70222 0x1a7a0f2c0070142 0x9163b38b151106 0x2e0435f80c110f5) (w 0x9140a581450cfe 0x260c01d83070e36 0x265c05b87870eae 0x1d9c0f2846f138e)))) (q (q (q (w 0x29c088800705c6 0x24fa0a2c0730a06 0xabc0d581c11796 0x26320f2c2c5043e) (w 0x1a8a122c7c9030e 0xac0c3424f86f6 0x61e1d5898d048a 0x72c0f289150fdd)) (q (w 0x1c541e682e683cb 0x91635987190e42 0x1d540f58a651515 0x9142a0877b0eee) (w 0x1d82122c9150b0e 0x61c1c78795060e 0x16844208579048a 0x56603e81590b3e))) (q (q (w 0x1a640608307150d 0x19a435086930d4a 0x2c6a060c1590d1a 0x1d4c2d0845703d6) (w 0x19ec0d8876d0ed2 0x26644c180c10ee2 0x5340f289c71446 0x140c0a28149029e)) (q (w 0x13c08880a700e6 0xc4180404f8142 0x13f40e580290152 0x13c3d8814f0516) (w 0xc6c2ef8011027e 0x1b6423b8ba08053 0x1b8c29b86de8063 0x12c429c803080e7))))) (q (q (q (q (w 0x2dbc60e86670c82 0x1cc4cc86d51512 0x53c26a86e10dc6 0x14ec3674031827e) (w 0x1b5c37186dd0062 0x72c2b44031827e 0x50403e8c1080e7 0x7c41458af103c2)) (q (w 0x1cc4cc8a89122a 0x4fc3d8814f0222 0x44014801d0062 0xc602784fd0516) (w 0x66c21783d50025 0x13c14584fd0062 0x4e0e580290022 0x4c17f828b00e5))) (q (q (w 0x4c17f8153009e 0xa627e81cc8027 0xa2c44581631645 0x2a2408887b1044a) (w 0x53c02784fd132e 0x1e92018c011027e 0x151c29a868b03d6 0x1cc018818e80e7)) (q (w 0x13f41a589c7160a 0x4fc0098029029e 0x29fc02780110f62 0x4e02784fd0026) (w 0x19aa014c28115a1 0x251434740318236 0x1ce1fa8a24809f 0xc602781130061)))) (q (q (q (w 0x60a050c1c301d1 0x29e27e815d032e 0x8ec12380db0a4d 0x1c4a054c28b09fa) (w 0x30ac29d82f9058a 0x552060c74d0026 0x7bc06080e9850e 0xa1c25a8c2b0026)) (q (w 0x96a060cc2b0182 0xa2c4f582fd058a 0x30ac0f780c109fa 0xd4c60e40c18026) (w 0xbc1a9810e8237 0x19cc38e871508ae 0x43e38b87250e42 0xa820a0c12f0181))) (q (q (w 0x4c14382f9058a 0xb140df41458282 0xfcc3f7415583de 0x5543a281611062) (w 0x50400381ef028a 0xbc07a41458026 0x1d5c5c0867f1516 0x1d9c3c380b70f6a)) (q (w 0x3d648a8210816f 0xbf40f0810f016e 0x4c0038287033a 0x140c4cb898308de) (w 0x50406081451446 0xd4c46c8654816f 0x1ddc011875511d6 0x15043b2877f0ef6)))))))) (q (q (q (q (q (w 0xfcc26e85870106 0x72c1098831023e 0xa243a287130bca 0x1c17c82fb04d2) (w 0x265c4c1801303de 0x3040a28a230a06 0x2dc5b380b70282 0x5ac009814103de)) (q (w 0x4e009814103de 0x177a011c0c3131d 0xe9438d4083834a 0x20c16540b78e2e) (w 0x1592041c0130dda 0x2d6417c40c18942 0x19fc2ce86da821f 0x4c376411f87e2))) (q (q (w 0x51647f81608283 0x56600f86ed03fe 0x26e20b5c2051531 0x1bb45da8665040e) (w 0xd2a0c1c503043e 0x12742d741879652 0x1e341d28772831f 0x1bb428181868337)) (q (w 0x4e04180130306 0x2592041c2d51095 0x16bc10f8bb5092e 0x24c2b341838a06) (w 0x1462049c5090276 0x1efc07e804d013a 0x190c3f08589013e 0x1361a98a8b0c96)))) (q (q (q (w 0x1b8c3438b8d0ebe 0x1343b1409d8d4e 0x1aac5b886e70d16 0xd9c1ec809d0a5e) (w 0xcac026c14f1512 0xb2c4cb81110126 0x78400380130a12 0x276003832a8127)) (q (w 0x244415f80e302c1 0x4c284809305f2 0x444026809c8127 0xd9c0f580ee809b) (w 0x2ab4026832b029e 0xb2c4cb809305fa 0x8c400380130a12 0x1a02026c6ed0596))) (q (q (w 0x132049c79103d6 0x136009850912de 0x2e2a04ec21916b9 0x2eec0fc8b330a12) (w 0xaa45ae8260813f 0x142404f82f7057e 0x2e440268bbb0026 0x2eec04e404d809a)) (q (w 0x13428481e6813b 0x25f4342404d8026 0x177a04fc6e11522 0x53c04f404d809a) (w 0x13204fc111027e 0x136009850912de 0x132071c15d18dd 0xa1c1d140ef8636))))) (q (q (q (q (w 0x16bc2508226830f 0x1340778a230696 0x4c28483e4809b 0xa0452340ef809a) (w 0x271c0c1834a8363 0x134009850901de 0x38a009c04d1326 0x8f43bf404d850e)) (q (w 0x11cc54e40ef8eee 0xb1417982c7056e 0x504284856502fa 0x2d5403241418026) (w 0x5f405c814115e2 0xbe205cc013058a 0xb1405c802901d2 0x2e7a05cc9830026))) (q (q (w 0x235409581610566 0x4c05c8983058a 0x3a65aa80f08173 0x40412f40f1858a) (w 0x2f645998beb040e 0x3c417981f503f2 0xe9406f40f1858a 0x1d2c3a3874f0cee)) (q (w 0x78408887410e8a 0x1232080c0b903fa 0x2ccc0808149122a 0x3c416281f503f2) (w 0x27ea078c0130172 0x3c4074410188ae 0x3a2078c013058a 0xb14284856503b2)))) (q (q (q (w 0xa45ec40e9834a 0xb1407480f105f6 0x3a600980b9034a 0x23540ff8a5b16ad) (w 0x67c4b4816081e3 0x16bc10f89ad03ba 0x2e407880e90a06 0x2ffc05cc013058a)) (q (w 0x3c64c4890c81d3 0x1c38980f50e89 0x3d605c86ed0026 0x13c35681230cd9) (w 0x2e415040318062 0x13e07480f5031e 0x1e2205cc5950d9d 0x2f3a074c71b0a76))) (q (q (w 0x2dc39240238046 0x3d60fc82fc816f 0x582091c1ef02c1 0x14241ca412b9632) (w 0x5f659381608283 0x1bb204fc149013d 0xa1c0aa41838022 0x30620aac2c505f2)) (w 0x24541a641bf85ae 0x13c28389c30306 0x13c28380c10026 0x27)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12470512453668838203399),(1,123160269013145),(3,106115153797167),(6,76473634758007105168793750),(8,123158255820847),(9,136354341593271),(10,864774697848676383),(11,1135013221251162159),(12,75264709168096399968370840),(14,139104932995265),(15,1085473625350676640),(16,136905171386551),(17,20106906138682654987015912187284865038),(18,869295344000442415),(20,869297544702107808),(24,711654513233231905),(25,1523803),(30,96217938911248),(31,9113623914304152846481),(32,13892968607),(37,74356833941526190629306520),(38,74357866999728364613656745),(41,9335174032858675601589),(43,1786042),(45,1139544312294138045),(47,2029367053930492772366),(48,15101321294),(50,869296445190471852),(52,16376553687),(53,1841989291971141638),(55,2332756910304692370853152015638560),(57,1013431976647418013),(59,34153888542188435134357518),(60,14899961883),(64,1121502422369714342),(65,869290946961080477),(67,127008559784105),(68,15906078861),(70,127008559800489),(73,8855473062466562695215),(76,1585388571379499040),(77,136904701305001),(78,58337570707452373815910567),(79,708174246322318525155548987471),(80,76171513983568989845381297),(83,76171514204247570341306537),(84,75264524470952838343073969),(87,9187586567821923385525),(88,711652309847171095),(89,7084252339176946802719),(90,129207314800782),(91,9150593984536695742522),(92,133053390503966),(98,702645114417979425),(99,711652310518341665),(100,1121502421430018193),(101,609136019684324926777099436206),(102,711654513232846881),(109,75264524651099022461124785),(111,299615645461932316529529192465),(112,16241877165),(113,74357866968202067710435497),(114,1094475326778867880),(115,15772475565),(116,133055940870240),(118,74357866981713966171349158),(119,911198831170329092483483123760),(120,74357424237336549335113902),(121,9335169496821240537242),(122,869295894897696928),(128,299615645646426783814875996192),(131,83571004678233),(133,9187568552321285021865),(134,1013412731167154318),(135,7121289989798690619552),(140,3579078226246335963158),(141,100949475365900790123339790),(143,1008893188419747873),(145,9334921796641973665952),(146,8855504605810728960144),(147,9150422813660022513722),(149,7121267470151487684768),(151,138555110088887),(152,2064499),(154,1121502422369697965),(160,999917878961954966),(162,869291496649851040),(169,16242262202),(170,1139516821147672736),(171,111225344855148633803726895),(172,8892199938872944361518),(178,76473745663680668939780263),(181,132504104575136),(183,1108016365720428713),(189,3579078225696647274521),(190,9334921797192266408104),(192,16912957531),(193,123158255820974),(195,8929264569304701395113),(199,1094503916966961327),(202,126458468450406),(205,9298167937122211668057),(206,869295344739156113),(212,1080963428250927248),(216,869295345544462493),(218,36574286124867380446691360),(219,16376553703),(220,8228072111824878903446),(223,1139516820207960209),(226,8486430102296889712670),(227,8043618117555973234715),(228,10588976087196683132960),(246,1139532766213791901),(247,1139516820879220896),(249,85768416796703),(251,2064618),(253,616568195125877223662843969680),(262,133056612270176),(264,1785915),(272,135256239194294),(276,2064475),(281,255042247670909129261354000398),(282,8228117154968917844127),(283,299615645461932316529462083601),(288,1107989424464371878),(294,1917053),(295,128655343943704),(296,86866720579599),(300,9150589446846235230297),(309,1053948428294668448),(311,1121502422638190765),(315,1135039063265108155),(316,2064443),(319,2064570),(322,5111783787408652625982233968566452),(326,10551803340134145040398),(329,111225640025575111036100625),(331,133605629599925),(336,1917114),(341,16913219770),(345,16980517099),(346,128657894359136),(347,76473413397076021429518480),(348,128657491427352),(349,255042247670909137507758366745),(350,1982682),(365,1139544860908757149),(373,1085473625149415592),(375,123159933321309),(383,129208120230071),(385,220457719136328),(386,127008492871863),(390,4990071994997422693743621322424488),(392,623997044508990752146509455510),(402,108202698242195238399959087),(404,16913350874),(407,129206509322414),(409,128657893621851),(421,16913350842),(422,1917146),(439,8855473044873370263623),(446,8855419025868774957083),(463,128656686399566),(464,1824024375511933004),(468,222109000089699),(473,113260301246479),(477,9187586568371209437337),(483,1139531664621732008),(501,136355146842232),(504,711654512695975969),(511,1837521980522823709),(525,1771099117852870000654),(539,279803768576604364068803043350),(540,128655343992862),(552,869297544769208488),(558,9335151511563211907253),(573,73450729886136926427553966),(574,72542670448848202592682128),(575,136355147104376),(582,8043627195683594027164),(583,1135039063466533051),(596,26296165934664915385311246),(605,981870484633411611),(606,128655344189494),(610,963870386016215063),(614,1139516821147066461),(653,135256105353447),(656,7896044219949998620695),(675,8855274904080005603375),(682,8855364976073895190575),(696,222652312666118),(700,3481969),(702,3547439),(703,6973162020229423038478),(707,119859250855952),(711,3449113),(712,3547417),(713,10551893420373096783894),(717,3383583),(721,3514655),(723,33853797224871843798024232),(729,3350823),(730,10551785325735635525646),(732,3481903),(734,1508754259519782934),(735,26296202859673312393682970),(736,34456525915544701768908806),(737,3055923),(738,138554572144699),(741,3547447),(745,37478951172067865624117276),(747,8523265060698026549423),(751,16913416378),(752,3547457),(753,3187015),(755,1139543212648366288),(756,3318099),(757,222656742391880),(767,3514703),(769,3187027),(773,3383639),(774,284755528881373903497283764246),(776,3514711),(778,123159933567072),(785,34156139369260889183739936),(791,3383655),(792,8744265641679907053582),(797,1360143716006101039),(798,2089306092920087586909012038434833),(802,74960522106096258035064984),(803,133606837903582),(807,1139546510109139101),(808,1734165097308804530190),(811,93696068076206599713513494),(819,3383631),(884,6715398548333900587023),(892,1917043),(921,139102919286941),(922,15839617247),(926,1139543211641364653),(982,1360113478899326993),(984,1121520015226888345),(989,19647110820264355939139598),(990,10551974489564368805902),(991,3449209),(994,3383599),(996,36573216146123571549315086),(998,36574286124865180886564896),(1000,13872496542763753201752),(1003,3088695),(1004,1117015317026898010),(1005,1117027963626176743),(1007,14508844000472858901004305),(1008,3547423),(1011,11806425149669892284448),(1015,15705260218),(1019,11437526296992653131814),(1022,16980541613),(1026,139104396099819),(1030,130857387671767),(1031,3514721),(1034,3481935),(1039,3449143),(1041,240188175866838093827227697166),(1043,86322065391674),(1046,76169447916704787734986908),(1047,8486430115490425069607),(1048,1139531664957218976),(1049,106115288629401),(1051,3383607),(1055,1292563883072208918),(1056,3449175),(1057,2810143),(1058,26599578080260235488083990),(1064,29319845722928921377816598),(1065,128105185640615),(1068,106114953126063),(1069,129207516127374),(1070,213310893555784),(1071,9334921794992907550880),(1073,106115422945453),(1074,9187573042176412975271),(1075,1139516821147631770),(1077,102815008776282),(1078,1085473625686343855),(1080,135255031406767),(1084,299615645461891771489036132384),(1089,26599578080260235488075790),(1091,13208413754460270542886),(1093,14508844000472858901004302),(1095,8781519474430888452238),(1098,4169450606597081784334),(1100,106115489964192),(1102,8486484158686758821927),(1103,1135011022429954204),(1104,102816753819802),(1107,16980582643),(1109,113811198697502),(1111,16577650802),(1112,135797337145398),(1115,4464580488031405129753),(1117,16577683610),(1119,13872496542762075086873),(1120,130857655812270),(1121,108202661326189092844003375),(1123,8043744286519219970071),(1124,13872496541113814548536),(1125,1139544862318485724),(1127,136352327213111),(1129,1000352270272777440785355505693),(1133,130857454854183),(1134,34457706651298202730954770),(1135,8264825944947636494359),(1136,1139544860908855483),(1137,869298093920878737),(1139,2029367054480852697110),(1140,76171514222288910711308504),(1141,13872496542762007986201),(1143,134706416238771),(1144,9187586552975295127721),(1148,16175079631),(1149,1108016365720486062),(1150,74357424232830200660156566),(1154,101716906614956),(1155,74960522106096258303393944),(1156,1121531562246783191),(1157,1094477526070509718),(1158,74357424237336549335089320),(1162,139103322226907),(1168,26599578134303431016529942),(1172,135256239202487),(1173,1108016365720494255),(1174,16926990841650492131688462),(1176,986391685037965471),(1177,1693488165703065688),(1178,29319698144468883111936022),(1179,869298094524833945),(1183,1139540462862344379),(1184,10551803340134145040406),(1187,26296202859679909463449626),(1188,29319698112917294823981078),(1189,13577312604388730871887),(1190,26599578080272879938953242),(1192,12987052816778924392473),(1194,126455716888743),(1195,1139516820946149533),(1196,869297544769020057),(1199,34156139369260889183813712),(1203,10551929453568162258970),(1205,136905506611381),(1206,131957033582759),(1207,138555110113523),(1209,11437373169657520209951),(1213,15839617255),(1216,14698602650),(1217,16308986039),(1218,14765744335),(1222,26599578134303431016529945),(1227,135255702618319),(1228,135255702642895),(1230,1139543212648267957),(1233,133606435258599),(1235,1085473625686147217),(1240,986391685037965469),(1243,15704924334),(1244,1094477526137757862),(1246,1121502422705299632),(1248,74357867166361550826356886),(1250,136904970133726),(1251,135256105378014),(1253,139104060407981),(1255,76473745650164369345388712),(1257,1139547609687875765),(1264,1094478076094898330),(1266,34156139337730741036646417),(1267,10551929453568162258958),(1269,1121502422705299616),(1276,1661881594719895584),(1277,34156139369260888915304480),(1279,16712081639),(1284,10551929440923711381518),(1287,16926990841650492131713038),(1291,76171514204269010885206196),(1292,74357866968202067710476454),(1293,15839617231),(1296,133606636576990),(1297,133606435250398),(1299,1121523865061097655),(1301,128655075008566),(1309,122060489056415),(1310,1139544860908757171),(1314,106115020071065),(1317,869295894964723857),(1320,10551947455322220896270),(1328,15704998057),(1329,135256373878965),(1333,3800277004654618001422),(1334,135252413956210),(1335,75264709168105197135134888),(1336,9335151502766045102236),(1341,132506923253934),(1343,139104933036275),(1344,9335151511563211866289),(1345,135256105271503),(1346,8486511180284925698087),(1348,927828394320977935),(1349,13577312602188029493265),(1350,12617969311018801094687),(1353,26296202859679909463449614),(1355,9187532497135517229232),(1356,106114684657824),(1357,102816418226344),(1359,9335169527061300076717),(1360,1139544862184259772),(1361,1080977169931051089),(1370,126456253825191),(1372,133606636503255),(1379,1139547611231781052),(1380,12081045672),(1381,12416614577),(1382,7121289991998586224794),(1383,7600878270131204579382),(1385,76473561182700542774075564),(1387,869298644482097320),(1388,12550791274),(1389,1121502421899878560),(1390,9335151511563211866284),(1391,1139516821147615392),(1395,75264709168105197135134887),(1396,5111783788617652277633343510970535),(1398,13577348635934797389872),(1400,1139516821147680944),(1403,9335174003719671251113),(1404,1121523865061089449),(1405,1139544862318485692),(1411,9187347846252058771629),(1413,136349643120727),(1414,9150404799260976144438),(1415,1121523865061171383),(1416,103915929870504),(1417,1117015863091470423),(1418,1117015867252736089),(1420,869295345141883040),(1423,122058072834134),(1424,123708011454494),(1427,1139516820946280621),(1428,135255702618287),(1429,8892344068353730928655),(1430,16309215410),(1433,842273747646120104),(1440,139104933011634),(1442,9150620988537844391975),(1444,100949106403997718168330257),(1447,1139516820879220912),(1450,869298094457921712),(1453,106115288719532),(1454,824257699600760999),(1455,1139543212782600378),(1459,1139516821281865896),(1462,135255433797798),(1469,1058466322915647630),(1470,8191178615430451511449),(1472,8265069165717538734161),(1474,135255433863343),(1475,15503646895),(1477,9076626847213796335791),(1480,869297544836341935),(1482,1085473625417834669),(1485,9187564022332975931565),(1487,15704957102),(1489,9335137998014611202235),(1492,16175169771),(1495,15101296859),(1496,135255903920343),(1501,869297544769167533),(1504,869298094524981417),(1505,14698537114),(1507,7121285486199533084817),(1513,76473413581743947922235564),(1514,1121520016837296279),(1518,16308953266),(1519,8523238036351483216022),(1520,1108016365720494249),(1523,133606636478679),(1525,1139513522210095258),(1527,86864572850191),(1529,15973433518),(1532,1139547611231748280),(1533,1085495067438227601),(1534,1523827),(1535,1982650),(1536,1139544861982597307),(1537,279803768724178316658479456278),(1538,11437373169657520111647),(1539,869298093987979409),(1540,1139545961963937973),(1541,11806425149670160719904),(1543,23878056036510077672480790),(1544,1771099117852869967886),(1547,1013416031648342161),(1549,136351186878555),(1550,12322888959833724805134),(1553,15975425339125202829350),(1557,2064626),(1558,609124836899114547624117919916),(1565,139102986404013),(1568,1139547611231649980),(1575,136902151209120),(1577,1139543212648169648),(1578,7896026205551489368087),(1582,5111783788617652277633343510962343),(1583,139104060121269),(1585,76473745663680668939780273),(1601,1982555),(1608,10552357352161302282254),(1612,16510238834),(1616,1785981),(1618,609123023399700154339734945960),(1621,1139543212782108844),(1622,26296165934664915385311249),(1650,102816619585627),(1660,74054860457265503704383520),(1663,35365286342613526883942406),(1664,1982698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1951300 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c34b827b10f1 0x1b42027c7470e52 0x1bb200ac015018e 0x4b434b404f809e) (w 0x140c47e890a8183 0x4bc61540c7843e 0x13e009804e825b 0x4be3a08091163d)) (q (w 0x73639481210da5 0x18320ecc0130e51 0x41c02741dd87c6 0xaba027c1d90182) (w 0x8dc33b40c18afe 0x1bb45be81370e8e 0xb3c67282ae820f 0x1d0a08cc1190d6e))) (q (q (w 0x1d4369811907ba 0x4de29c87428233 0xf7408c80c70579 0x41e027812d020e) (w 0x4663a189831905 0x234c210837f0bd5 0x1efc2ec861d0fa2 0x167c2cd835506b2)) (q (w 0x2252096c0f91292 0x11d41a38477004e 0x1bc39f86f90936 0x1d40638b1f0e9a) (w 0x1b4c35b8457025a 0x46406a80d30e8e 0x1bb40ec81070176 0x31e048874080df)))) (q (q (q (w 0x1bc1d2812f009d 0x13c5be86d280df 0x76403781210222 0x1b4c06786b6809f) (w 0x1bc0948121009e 0x12ca027c74b03b2 0xf7402b406f93f2 0x2cc3684107809e)) (q (w 0xe940a087408167 0xcbc3a44119873a 0xd3c389873f0a7e 0x1d1c0f4845700de) (w 0x31c34b406f8dda 0x1bc1d283b10232 0x1be009804f0e52 0x1b4c02b80d10d6d))) (q (q (w 0x1ca403781290242 0x1d2c0278013020e 0x1c442a0872e809f 0x31e29b8ad880df) (w 0x4664c181078e9a 0x14ec3a4818f0e99 0x13c08c87130a7e 0x4a409086ac809f)) (q (w 0x13c3a740b38166 0x46619e873e809f 0x3402094c23f1479 0x4b60278c2b0566) (w 0x271a097c2a11306 0x4b4097804f0a06 0x2c60588c54825b 0x2b6a097c20b15b5))))) (q (q (q (q (w 0x19da0a0c29b11e2 0xa6407a41d9805e 0x1afc08b86da81eb 0x3e2059c0b30e62) (w 0xd3c37041e5907e 0x101448441e78daa 0x14044b783fb03e3 0x1a040b38670840f)) (q (w 0xabc10e8a9a844b 0x1e440b38708844f 0x8de51587008463 0x318a11ec20b05d5) (w 0xf041cb42458326 0xe743eb87d084b7 0x59c1c9874b0fee 0x1d1c37685630922))) (q (q (w 0x1d244bd81a508ea 0x260c37d87290a7a 0x134c26e84db042a 0x241a12fc74f0a02) (w 0x256213ec3b7085e 0x9f41fe83c1015a 0x1d22056c3930736 0x2b42b1853d08ea)) (q (w 0x153c2a984e904be 0x81c604898309a6 0x140410887430e26 0x131405886cc815b) (w 0x81e421838e8163 0x8463478a930d21 0xfd406bc0d707b9 0x194212fc40307aa)))) (q (q (q (w 0xb407e427d82ce 0xa6e0158c108523 0x85a14fcb0f0025 0x1eb210bc4e70b86) (w 0x141c22942c783d6 0x1954305838c8597 0xb5627f8b6c85a3 0xa0e2b0828304c5)) (q (w 0x1d0a16ec20701fd 0xfcc5d742e18806 0xb9e5d4874885c7 0x1b4c175c02d0ced) (w 0x14e27e805285e7 0x29ba17ac14f15bd 0x21640ef4301847e 0xe1c19d43098ac6))) (q (q (w 0x20c2187c5ff01fe 0x30ea18bc3f90292 0xa1c5e042cd859a 0xc6c65282f68637) (w 0x223a18ecbbb0ac2 0xafc18e431f808a 0xcae0a481b08643 0x19ac346807d0521)) (q (w 0xcb6088814f029a 0x2ba14cc29912b1 0x53400140af852a 0xcd61af8422865f) (w 0xd7c19a84cd0961 0xcde23b8c00866b 0xce60af84ef15b9 0x317a0c2c1850b4d)))))) (q (q (q (q (q (w 0x12440d5433f9956 0xb9e24182e68683 0xd4e38688c90e09 0xbe21aac4051571) (w 0x21721acc2fb1596 0x73a1abc35706b6 0x11cc55041cf83d2 0x19a413a868886b7)) (q (w 0x27ac05082fc86bb 0xa0419040a18516 0xd8627f844a8643 0xe341c7837506e5) (w 0x314c0cb85e686cf 0x4cc566895686d7 0x24da067c0cf059e 0x2ec20d41339066))) (q (q (w 0x6d2060c1e90182 0x33e457d436d89ba 0x101c00143759746 0xdfe450816086f7) (w 0x81e045820713cd 0xe0e1da83bb012d 0x86410f8469142d 0xe1e20182bc870b)) (q (w 0xc04b840b0579 0x1d34063821f070e 0x242404b4395843e 0xe6600884fd0f62) (w 0x1cfc00381cd1805 0x265c3a286ed0e96 0xf7c1f981a5138e 0x14dc1ea87510e92)))) (q (q (q (w 0x1d3427e82bd0a5e 0x87c03a83950da6 0xe8e51d82bc872b 0x87c1d1840f0579) (w 0x8cc34f4395872a 0x8ce3c186db0ece 0x1b743c1811d0d41 0x1e0c0bd86a0875b)) (q (w 0xebe3bb86dd0ed2 0x14a21d8c56308a5 0x2e043c343838706 0x119450b43b99546) (w 0x2f7c62e43bb851e 0x58414783bb04ca 0xe5410c821f09fa 0x5e00b8744851f))) (q (q (w 0x9410643bb8dda 0x67c1458a9f0dda 0xeea012c863043e 0x4140aa43bd833e) (w 0xef4012826f01e6 0x54439982bc804b 0xc17c82f7178e 0x58418d8235050e)) (q (w 0x9410c821f058a 0xc743764017802e 0x86403282a9002e 0xc845ae4017804a) (w 0x2e7c4ff848e804b 0x942b1816102ee 0x218c012818280cb 0x5e00b856104c2))))) (q (q (q (q (w 0x5e00b8b910305 0x317c5a7823f1715 0x2b2012c5590ac2 0xdb2079c56317ce) (w 0x217a082c17d04d2 0x3cc58a81050222 0x94278817d0512 0xc6c2ac855d07be)) (q (w 0x158c23a81ac804b 0x5c01282d7020b 0xa1c26980e2804b 0xb5c2a882d302c2) (w 0x86c5ff41558ac2 0x5c140856104c2 0xc6c0b08b4f03ae 0x70400b802502aa))) (q (q (w 0xfc2012c74f004a 0x7f411d8283011e 0xa2417c82fd105a 0x227c525408f8222) (w 0x31406681fd11c6 0x38a047c111011e 0x5842b0828712de 0x1bb40128180818b)) (q (w 0x7d454c40cd802e 0x940d0834a82ef 0x5f60fa8135002e 0x1d120c0c1f50269) (w 0x75c5aa417d82fa 0x158413282630476 0x14d43cb41a18502 0x37c34541d78e3a)))) (q (q (q (w 0x37a0cdc19b0f4a 0x14d43908673016e 0xaac20581d70336 0x1d1400b80250e9e) (w 0x2de0fe81ff03c2 0x5c06fc96b0bbd 0xe4405580188337 0x66c2b0805309de)) (q (w 0x4440d08281016e 0x5c14b85de80a7 0xa040298b4f05ee 0x14e2b185611256) (w 0x91c2eb8ae7016d 0xbf417c808f0482 0x14c0f781b102b2 0x72c00b85610502))) (q (q (w 0x582029c74502fa 0x4aa047c05302fa 0xc7a055c17d00a6 0x4140aa82df0192) (w 0x104c2b181610636 0x3343a140b78822 0x72c00b840b016e 0x2de029874502fa)) (q (w 0x5f400b80250189 0x25a012c0530e8a 0xb7c13281090286 0x5b4447810502aa) (w 0x94145808f0636 0x5f402980ab016e 0x9600b85630ac2 0x14e0c582451431))))))) (q (q (q (q (q (q (w 0x222a047c0250305 0x6341bf40979512 0x53c0fe82fc8157 0xe9c03f838c816f) (w 0x27ac16280a0818b 0x21c401285648143 0x158427e80128193 0x32625180c8819b)) (q (w 0x276132809d04c5 0x32639f80cd0191 0xad4082c13f17a9 0x243417e8191053e) (w 0x33424d849f12aa 0x1bb400380130516 0x2c4417e410984ba 0x4242b2412b833a))) (q (q (w 0x3940764109819a 0x4ec104820313d6 0xe64040828b1496 0x2a020aac013019a) (w 0x28644cb834b09d2 0xa2c06689bd0352 0x1bb408481550026 0x4c453834a82ab)) (q (w 0x55407680cd132e 0x424009828b019a 0x1b3c29087de81db 0xac50441098ce6) (w 0x1ab4335868d0d76 0x54c182816482ab 0xb644f541538516 0x54c13241598292)))) (q (q (q (w 0xd2c066828b01da 0x6fc09140ed8026 0x11f20a9c14f033a 0x4220bec2fd0316) (w 0x265c07641098a8e 0x25c36a40ed819a 0x3b439f4097827e 0x4ac4f540ed8192)) (q (w 0x26f2095c28b03de 0x25a0cdc2d70406 0x25e08887570aaa 0x2020d0ca7f1431) (w 0x13f410d80af12da 0x3b654180ec815f 0x16ec2d1828d02a9 0x334076415583a6))) (q (q (w 0x10ac4ce40ed8e7e 0x23a0d8c08f03de 0x3c2076c0ed00c2 0x5c5cf82ff019a) (w 0x72e5a782190502 0xc1424d847b0419 0x1c14589bd0eae 0x3342b282c50026)) (q (w 0x32437680ed002e 0x11ec053838483af 0x29e14589bd0196 0x30b2101c1d70775) (w 0xa2c1018bbb051e 0x5c06681d70026 0xe5461641d781da 0x13f41458bbb013a))))) (q (q (q (q (w 0x75c0308012813b 0x75c03080210407 0x8661ca8264841b 0x86e14584fd0102) (w 0x13f462e84470621 0xe5400682358516 0x86c106828b09fa 0x6aa006c0ed0406)) (q (w 0x98c03a8097132e 0x18420c800d10c6 0xa2c27e80c90dda 0x58c0eb80a1029e) (w 0x3607682030436 0x218c131810510c9 0x28410d800d043e 0x75c10184fd0516))) (q (q (w 0x260c076400d81da 0x271c4368b9e812f 0x42c0b08065057e 0x7410d8b9b012e) (w 0x3407684fd0516 0x18400b400d8026 0x2aa006c0ed001a 0x98c13389e1037a)) (q (w 0x1f42032c21f0a06 0x8641304097874a 0x1efc47540c989fa 0x2d0468040ed8b3e) (w 0x75e5ee8d008217 0x80e339853f0d05 0x836359853f0d85 0x2ca10cc2cf1361)))) (q (q (q (w 0x9aa120c2c51476 0x35408f80b311c6 0xb1406ac111055e 0x103c20182190166) (w 0x7b448a82408167 0x245406a411f8166 0xa8405981ed023e 0x35619987748167)) (q (w 0x9343a880b30699 0x47e20583d48167 0x28ea10cc49906c1 0xb0c0994241881e) (w 0x9160af833e8267 0x8a0bdc11d02f5 0xeb41d7402380fa 0x5560188154849b))) (q (q (w 0x8a096c50d0259 0x10dc18540238226 0x95c21e816908b6 0x18142f1837300ce) (w 0xc0c42e85b30c6e 0xfb41bb83ff0bd6 0x33fa089c3130842 0x30144b985150012)) (q (w 0x17410b40098036 0x28c129822f0702 0xeac03f8275117e 0x195430985cb0b22) (w 0x9041a6401b8c16 0x42e08581f6842f 0x31418a805d11b9 0x182c05280a304a6)))))) (q (q (q (q (q (w 0x197432a85910b96 0x6d428a832706ee 0x136413a84dd0f9a 0x2cc68084c707d6) (w 0x12f403f87ef0786 0xa8202ec3a703ae 0x136c68040c5842e 0x94e22b88b6845f)) (q (w 0x172c4b9426182ce 0x2634309801b054e 0x3404263805d151a 0x12f40fb85430166) (w 0x1434062843903ae 0x7fc22e401b84ea 0x6ec1ac81ab09da 0x340415082c505f6))) (q (q (w 0xe940da426783ee 0x15841ea834c84d7 0x10c419e426f845e 0x157c2b0803f02a2) (w 0x1d3c0da8744807f 0xfc022814f1626 0x9a4419818d03be 0x6ac0b081f915e2)) (q (w 0x13b426e80c50166 0x157c68084d909d2 0x99c07583df045e 0x7dc16282af04de) (w 0x1c345a285be807f 0x5343a2826b0dca 0x67c15182690dda 0xf7c01f815b10c6)))) (q (q (q (w 0x13a411784ff04de 0x2ec26c84dd09da 0x75c68082c5055e 0x99c0fb80c50166) (w 0x10f40158168807f 0x16c412b85110406 0x15c42e084dd0296 0x9b413984d9049e)) (q (w 0x2f4004805d0016 0x2504546838d017e 0x182c3df896713ce 0x187430f87e10b96) (w 0xfac1d284210c4e 0xfdc15a820d0216 0x340426383df07e6 0x1fbc13381f70166))) (q (q (w 0x12f406284390116 0xf5a004c1d7007e 0xa4405d839f081a 0x2e04587ef12ce) (w 0x14540c480010225 0x10941f483570c06 0x1444546838d0842 0x1efc40f88410c3a)) (q (w 0x834005859f0b36 0x131c0a581430406 0x22c3f783c31a02 0x6c25e4001874a) (w 0x42c1f583a503ae 0x1374000401b807e 0x340400d824f09b2 0x75c25e82670166))))) (q (q (q (q (w 0x42c1f580c50872 0x3b2000c03f0012 0x340426c800b09ba 0x80c06284390166) (w 0x5341278275029e 0xfac1338001056a 0xfc25e80090216 0x2d043a7400183ae)) (q (w 0x1d12004c1f71a02 0xf7c1f9800b84d6 0x14341ea86fb119e 0x405981d70ac2) (w 0x2426c81f709ba 0x8ac0c240019a02 0x144c28a82e90632 0x78c0f487bf0bb2))) (q (q (w 0x1eec549859f0b36 0x26045803b0b26 0x6680800109b5 0x8ac0d9817f0ba5) (w 0x166c2ec82e905da 0x22c4a381e512ce 0x6000834c8037 0x34040008b2d0e81)) (q (w 0xfe26e88e08003 0x4a022c08f0025 0x11202ec0450806 0xcb435d40b39642) (w 0x44452884050292 0x87c5ad804a817b 0xaf419482ab0346 0x33409f814d00ba)))) (q (q (q (w 0x12e0228013080a 0x6c42ae836b16cd 0x120c4e3842b085a 0x2fe125876d1162) (w 0x3160d8823d18a5 0x4a076c3550e99 0x46c38b410b8e6a 0x32a089c587032a)) (q (w 0x44c162821f063a 0x3340a7805d0a82 0x168440a804b080a 0x1140598013017a) (w 0x5841438087001a 0x12c08584870026 0x1743a1805d057a 0x2d3c0948b8a810f))) (q (q (w 0x129c0438281056e 0x10ac066804b029e 0x1e82043c0450026 0x1a94362876d0046) (w 0x13c446540238ef6 0x53402e80230362 0x101402580b30292 0x1d3c02280130856)) (q (w 0x24cc4d14023810e 0x18f43df8791036e 0x2f41d5807d0b3e 0x1dec1be86a50d0a) (w 0x53c0a4814d0222 0x8c26380bf018a 0x174006874f010e 0x11421684050166)))))))) (q (q (q (q (q (q (q (w 0x1fba011c0130096 0x17401181d7043e 0x3417580231a02 0x8e022814f0166) (w 0x4c006840905e5 0x5dc0a2404b808a 0x8c025819d03fa 0x12c12886ec8097)) (q (w 0x1140098409001a 0x1f6011816a8097 0x43a043c05d0555 0x2b5c03e8023003e) (w 0x1f4011801f010e 0x8c03e801f0246 0xa41608358803f 0x26e415e407d8046))) (q (q (w 0xa1c0ce8b1902fa 0x174014807d02c2 0x582014c01f0046 0x1f6011819d037e) (w 0x1c82043c4bb038d 0x21c03b877b0a82 0xa400f804b022a 0x1504359401f80ba)) (q (w 0xa402e801f0d7a 0x161c02284090da6 0x1f200fc02900ba 0x17400f82ab03de) (w 0xaaa00fc0290046 0xa4011805d03de 0x12c42f82aa8097 0x17400f86ed1632)))) (q (q (q (w 0xbe200fc0290046 0xb6418b82fb120a 0xa4011805d0556 0x4c022801f0656) (w 0xa2c27e80528027 0x61a00fc15d0026 0x4c145846317f2 0x7c200fc01f0047)) (q (w 0x682014c01309fa 0x2d3c022c4fd0516 0x8d42b2404b8026 0xdf413180650806) (w 0x3ec06480750176 0xa2c27e809f01fa 0x1a1401681110026 0x4fc370800d029e))) (q (q (w 0xbdc0928ac680a7 0xb5c593819b1432 0xa2c27e815f02b6 0x11202ec0130436) (w 0x273a022c0130436 0x4c27e815d16da 0x1f62de811a80cb 0x27ac0e180df02c1)) (q (w 0x4c050828b05fa 0x27e2e28720810f 0x1c5c017830700f9 0x27c13c86730e3a) (w 0xed413280750136 0x5040c586ed073a 0xbf4043819d1632 0xa2c27e800d0142))))) (q (q (q (q (w 0x414131402f8026 0xbc0a7867680fb 0x149c0fd8450810f 0x3240b9817109fa) (w 0x14a04dc0130516 0x1f142d186411516 0x58c0a481d30b76 0x2a2404d8455010e)) (q (w 0x9fc06481730dda 0x4fc0a780130516 0x14e0068331005e 0x4c5838ad71379) (w 0x21c0f08052810f 0xa2c13f80c902e2 0x27405340538026 0x14c13f801309fa))) (q (q (w 0x64403e8af880a7 0xbc41608087051e 0xbc13f80c900a6 0xbe00984fd0516) (w 0x5840c8810515f1 0x12c5a789bd05ae 0xa2c0178af105fa 0x5940b689c10026)) (q (w 0x2bc416b804b02c2 0x13f414589bd169e 0xc32025c013005e 0x7c4e78161164e) (w 0x4c1458c6309fa 0x62c2778ac880a7 0x12c02980c915ce 0x4c01784fd0516)))) (q (q (q (w 0x15942238a268097 0x4942ae842b085e 0xb140c58173029e 0xa2c27e80c90142) (w 0x1f6025802f0026 0x5540928ac70171 0x53c17881091512 0x1ec41988111027e)) (q (w 0x7c0f0801302b2 0x1f4376802f0052 0x4ac23e400d801a 0x4c1458163001a) (w 0x36017807d003e 0x3402e81530425 0x36017807d003e 0x2c9c0b9806502c1))) (q (q (w 0x1f400f800d0053 0x12c01780130516 0xb5c0118160801b 0x344de8b4f15e2) (w 0x4c145802f0096 0x1c0b280e8801b 0x8c00686ed008a 0x2d3c4de82d702c2)) (q (w 0x1e009828b15e2 0x5840038a7f01c5 0x26f45a78af105ae 0x1e009828b09fa) (w 0x7c009828b0051 0x340c1800700a6 0x76c0e58ac8803f 0x32400b818b0aca)))))) (q (q (q (q (q (w 0x13f41458007003e 0x60a003c00d0026 0x13f45c24017801a 0x134180401f8026) (w 0x1c14584fd050a 0x86c0408017003e 0x86c54b40238026 0x2bc0c788590026)) (q (w 0x9400f80130046 0x582011c017001a 0x5b400980af0302 0xa600b801f0046) (w 0x11e44f2839d11d1 0x1d443a587490cee 0x4440f081fd0e8a 0x2ba412389eb05ee))) (q (q (w 0x13f457380070052 0x4c006801f0516 0x9459480170046 0x3400984fd002e) (w 0x60c04e8012800f 0x3c406d851a801b 0x1c009828b09fa 0x81410580e4802f)) (q (w 0x2e54376401f800e 0x1c009828b0022 0x8c59481ac8047 0x44376808f09fa) (w 0x582006c013001a 0x4bc17e81c30152 0x1c009828b13d6 0x1c0ff80168023)))) (q (q (q (w 0x7c14785de802f 0x4c00e8205002e 0x4c09a8017800e 0x52400e82df003f) (w 0x8ec003800d0022 0x8e0098017137a 0x1c00e8b9b051d 0x2c3a011c0230026)) (q (w 0x98c0068011020a 0x4c14584fd0046 0x5841238382804b 0x4fc003802508ca) (w 0x5c4de800d0022 0xa2c27e802304c6 0x1b92003c01f0026 0x1c92006c6db12a2))) (q (q (w 0x20a008c69304f6 0x140412d40138286 0x104c10f8095080a 0x134c28f8396802f) (w 0x158c280801f8892 0x87c2098095002e 0x102c4538328802f 0x101400b8003034a)) (q (w 0x25bc39e87da8047 0x3cc2b1850102c2 0x5c001816f0046 0x136c20285630a02) (w 0x12243ed40178a02 0x13a44e585630a02 0x97400f402381e6 0x7e28085630762))))) (q (q (q (q (w 0x13d40118be102c1 0x134c5968563003e 0x140400b82210a02 0x9dc2b188c0802f) (w 0x102c0d282aa803f 0x1ec328401f803e 0x1a5c0b3803b023a 0x1d143a3873f0da6)) (q (w 0x69c4c180238df6 0x158c23a8485002e 0x1bb420280030822 0x88200fc413003e) (w 0x69413f40258a02 0x7e2058329003e 0x16d2014c0c30d61 0x2440dc402f8076))) (q (q (w 0xf1a022c4050006 0x29840798161037a 0x9c43d1404b803e 0x1dfa026c7090e6e) (w 0x11dc4a584571836 0x1f9c15886ed0aba 0x15e40ca806f05d2 0x14e32e865b0bc2)) (q (w 0x1d543bd82590201 0x115c029851880bb 0x1c843888011024e 0x1c02e85410e2a) (w 0x1c30a8015032a 0x121c0b080450e9e 0x102c159847508ee 0x104c20285630822)))) (q (q (q (w 0x12c00b80f3004a 0x4600f88a7003e 0xd3200ac8a7003d 0xc00bc1a50816) (w 0x104c04a8011080a 0x14041cb80111306 0x4600b8010803f 0x5e0ad88331781)) (q (w 0x7c00880030781 0x1a2008c015080a 0x46008850114c6 0xe2200ac4ed05b5) (w 0x1cd4219401f860e 0x1161b7875c804b 0x12e382808b0db9 0x14e13f88a717fd))) (q (q (w 0x12a02ec11d0575 0xe2c1c48a8d159e 0x1d82032c389038a 0x12c41a7875915da) (w 0x1f627b856480df 0x206122819902c1 0xe1a019c03305c1 0x1232041c56109a6)) (q (w 0x100c1a64087843e 0x20c2a78024811f 0x10a404784270856 0x1ca408b86b6804b) (w 0x23e2d1830e8107 0x241a048c0070df5 0x310404dc00705b2 0x9400a82d90292))))))) (q (q (q (q (q (q (w 0xd24256874a802b 0x229c15e409d88ee 0x3ea050c403013f 0x164c04588c70052) (w 0x132014c03b0e82 0x23a053c2e91816 0x1b4a047c3cd079e 0x29c2ec859b0052)) (q (w 0x16e02d8386814f 0xd32054c0830da5 0x100c2b1805b08ea 0xe3c1e780fe80b7) (w 0x18042fd87e11082 0xc240c682f6815f 0x9c01d86ed03f2 0x24b410a848c8167))) (q (q (w 0x5401882f704d2 0x58460b801703f2 0xe1c02d855b09da 0x102420180250066) (w 0x5620287410116 0x5e019820905e9 0x58405980150355 0xe1c02d855b09da)) (q (w 0x18420486d3004a 0xa640a4809a802b 0x156c27681610142 0x94019838700b6) (w 0x1c00a86fa8063 0x30c08a8076802b 0x1c0433886b10e12 0xbdc046809280ef)))) (q (q (q (w 0x304432881e102ce 0x1b4c00380770116 0x1bb454483590222 0xc400a8ba3034a) (w 0x10142038741002e 0x16c2ad84ed02c2 0x100c0128033070e 0x59c00440158812)) (q (w 0xb940f487a30e12 0x16842dc81d103aa 0x21c3a080a70052 0x101405486d30076) (w 0x5e03084090806 0x1c2400d83cf040d 0xc1c01d877b009a 0x115c045870c8037))) (q (q (w 0x6c0f488951822 0x1124025401b8076 0x7a444a8c1108aa 0x1c22014c5630ac2) (w 0xa43d1804d0012 0xec06e82a50036 0x19404780ee8013 0xd2421a839d0892)) (q (w 0x1f1442086410962 0x74422a85b70b76 0x4443a581e9112a 0x158c2b0803b0012) (w 0x1842048403080e 0x150c36984050e82 0x120c0d286ed002e 0x137420480150e52))))) (q (q (q (q (w 0x16c2ae84770ab6 0x9401980a1070e 0xcc1c385611252 0xcc1668403069a) (w 0x178c2c54009804a 0x8b4007806d0616 0x163c05180a506f2 0x3f43e4859f00ce)) (q (w 0x163c052400f8756 0x3f4007859f000a 0x9d41d5807b141e 0x3e4c080ac800b) (w 0x182c41b86570715 0x340410e8000802b 0x102c00882bc802f 0x9631884748037))) (q (q (w 0xa6342802b0dc1 0x19b4334817b0cfd 0x1b92018c67b0cfa 0x1e2c354877f02f6) (w 0x2f0c15e40338ee2 0x1d2a026c9830097 0x1d4440280270182 0x1adc2978347022e)) (q (w 0xab43a687290da6 0x1bb4026886b104e 0x126c1e1840d034a 0xa944c18d01057a) (w 0x16e5ff804d800e 0x14fc2a78a1b0e91 0x10344b784d307aa 0x16c28180570e26)))) (q (q (q (w 0x221a026c04d00a6 0x22dc3c5405b860e 0xa6a030c7030d3e 0x2641ea406583d6) (w 0x2ec07d859b0c3a 0x50c07a406787ba 0x1de20e838c80db 0x1ee320861d0669)) (q (w 0xab40b084ed09b1 0x145a043c0ab031a 0x7942cf843d0f7e 0x137436980f7129a) (w 0x136401381030e8e 0x21c15681df05aa 0x1d3c17d811104d2 0x1a5c03f88a71616))) (q (q (w 0x1d0416282f71066 0x23e05d80070df6 0xbbc183835110a1 0xf4120873f0e8a) (w 0x1b4c455813f019e 0x9c3a38215141e 0x23c0ef82d510ce 0x1a5c585807f010e)) (q (w 0x44417b82691066 0x1d0437d82c505f6 0x1f4201ec8a7000e 0x1d2c26e830705a2) (w 0x1fc26987470e7e 0x157c25084a3092e 0x20cc01e86971616 0x1bec453874f033e)))))) (q (q (q (q (q (w 0xb14003874105ee 0x5842768ad2807b 0xf40ff81f903ea 0x19f201ec107058a) (w 0x19636c877b00ca 0x1ff40dd84e90c89 0x2262043c2c5000e 0x21c070408f858a)) (q (w 0xb140a683588133 0xd6204cc09902be 0x26e0af82c50272 0x70449f83df0015) (w 0x23c08880990e82 0x13743fe400b84d2 0x191c3d1400b8016 0x16e46028b45058e))) (q (q (w 0x3f42cf85a1103e 0x1b94344808b0056 0x9a414e800b0e1a 0x26400180e10e82) (w 0x26c01e80070dda 0x218c047814b0222 0xae413a82368017 0x23e23f80d504d6)) (q (w 0x2e070800b010d 0x64c295842f077d 0x2c0b08af7032e 0x21e27782c506b2) (w 0x153c043855f08e9 0x21e005803d0356 0x26600388a70445 0x157c27c83430045)))) (q (q (q (w 0x15402880190ac2 0x2bc417c8125029e 0x1bb404c815d0472 0x21c600803d000e) (w 0x92200cc01d058a 0x10bc0a84023852a 0x64c0cb82090a5a 0x1c4011816115ee)) (q (w 0x641578c4f01d6 0x6600582c5010e 0x24c4627813f14e1 0x29c2011c2c5019e) (w 0x33c1ac813f0482 0x4ec0924071858a 0x57411c8af105f2 0xb14600802300e2))) (q (q (w 0x24c41fe4023803a 0x13bc1ac813f11de 0x1c00c80cf0046 0x66453803d058a) (w 0xb1445389310579 0x19fc14d86da8047 0x1b841d389e480e3 0x19b2043c29b0d1e)) (q (w 0x194043866902f6 0x1c40a480d8810f 0x44449f8477010e 0x1bb416289d306b2) (w 0x240a8401d803a 0x2c400e83d501a6 0xf43a082af0046 0x784162800706b2))))) (q (q (q (q (w 0x274c0b08af70412 0x2384477800b0032 0x6600388a70032 0x1c17d81a9120d) (w 0x8941298680803b 0xa401586690d12 0x1b72038cc110047 0x1b3437086e504c2)) (q (w 0x9a460240878d1e 0x167c17b8167103e 0x1c407e81e10126 0x8e00380870046) (w 0x12bc038c4dd066d 0x16843df85790a22 0x3f422b81eb0b3e 0x1c3433887090e0a))) (q (q (w 0x21c0118b0d0dd2 0x44409f86ed0162 0xf41628741003a 0x1bf200ec0070032) (w 0x1c14441830711f2 0x1d0458686e90d22 0xf4088801d0032 0x12541a24099800e)) (q (w 0x9f40138b2b1512 0x7400480990e8e 0x2c401e86ed0222 0x4fc3698007027e) (w 0xbe412289068133 0xb14003801d0132 0x159200ec019007a 0x2b7423984d90a16)))) (q (q (q (w 0x241c1218c5f0472 0x740a789a705f2 0x2c16280070012 0xf4c15e401d8032) (w 0x11cc26c850b0aca 0x8e445088e115ba 0x91404cc24318be 0xb1400382f9120e)) (q (w 0x26e00c800b007a 0x1c00582c50131 0x20bc12940998032 0x1bf43ac87610d32) (w 0xec60840a18eba 0x21c15e840d0142 0x87426c40a3800e 0xec05040a589da))) (q (q (w 0x6ac05d849b0836 0x8c2053c6ed055e 0xec60782331806 0xf7c56e849b0142) (w 0x15940538129047e 0x21c052850b0146 0x6a409d80b10dda 0x1d0404c8af103c2)) (q (w 0x2c54003800b058a 0x7400c809b0222 0x4446084099807a 0x1bb404380b10136) (w 0x1c3a08019007a 0x1e1c22b80608147 0x1863c58a850f06 0xec050802710b5))))))))) (q (q (q (q (q (q (q (q (w 0xf437680870146 0x28e00387410032 0x189c3f0807901f1 0x1e60038421011e) (w 0x137403c83df17a5 0xb14051807995ba 0x2c04d8111162a 0x21c058801d00c2)) (q (w 0x1d0400c803d0dda 0x2c5403c40a3800e 0x74030809b0222 0xf437680870162) (w 0xb1400387410032 0x5ec38040798016 0x142a053c211125a 0xec05340a989a2))) (q (q (w 0x2a44cb80a107aa 0x18404d811111c2 0x1bb404380b1003a 0x1c3a08019007a) (w 0x78417b8269042a 0x1e603c82c50146 0x1efc4b983530e11 0x1084313861f0b96)) (q (w 0xbdc134807907be 0x2c5416280a303c2 0x74030809b0222 0x6401e86ed010e) (w 0x1e610a80070e82 0x103444e82570e01 0x164c1c580a1079e 0x1f842e5860b01f2)))) (q (q (q (w 0x18421086270c3a 0x14543ec40a3810e 0xec1e586550142 0x25cc4968947106e) (w 0x8c10482f704d2 0x1c02011c007010e 0x10dc0bd80a1081a 0x137401187090d22)) (q (w 0x1e405183df11c2 0x44458a82c5042a 0x2c04c81610136 0x21c058801d00c2) (w 0x1d0400c803d0dda 0x10dc0224023800e 0x25c3bd40798142 0x1e44c2824d0066))) (q (q (w 0xf7c1e288e109ba 0x166c3df861d0842 0x3e442289210b3e 0x21c01182af0176) (w 0x44458a82c50162 0xf437680610136 0x1c3a08019003a 0x6ac081885a8047)) (q (w 0xce20a82c5055e 0x24fc05489970915 0x1054005800711c2 0x2b7426e808e80f3) (w 0x265c2688a70810f 0x1e41ef82bd010e 0xf4088800b0066 0x1c3a08019003a))))) (q (q (q (q (w 0x105404d82c5019e 0x8c20a8a3b0046 0x1e620a8a3a8067 0x21e352807f0e11) (w 0x1aa433482930d41 0x1c141498670811f 0x21c047807f0e1a 0x22fc038806e810f)) (q (w 0x23c38287950126 0x21c49a8045060e 0x188430f85790f7e 0xcc05083b9084a) (w 0x1bb403080230276 0x44458a80070e82 0xf400e80190136 0x1e440282b88047))) (q (q (w 0x199c5a48699092a 0x19a408884250c3a 0x1bb435080b10276 0x6458a809b0046) (w 0xf40038741003a 0x5841b582b88067 0x1e42b2850b014a 0xd4434c8495082a)) (q (w 0x2c33480330692 0x2c409d80190046 0x8da019c09b000e 0x142c052816106d6) (w 0x125420a80790aca 0x2c1a483510dfa 0x201411b4045800e 0x2d2437e849500f2)))) (q (q (q (w 0x114212861d0cce 0xcc03f87050ce2 0x2c5401186ed0222 0xf43a0801d0032) (w 0x26c00380b10276 0xcc46f87028067 0xce00e80070e82 0x2c01e88050355)) (q (w 0x1d5c030c495008b 0x1724308838d060e 0x1c0c34f827504aa 0x1bb43c58a850f06) (w 0x7400c8b150046 0xcc01e80070e82 0x1034327856480df 0x11545fd81510062))) (q (q (w 0x1bb40b38495116e 0x1d0400e809b0046 0x20417b4031807a 0x1c6162820f17f6) (w 0x1c434480310d01 0x8c00c800b007a 0x203c1ff84208063 0x9540f285c900d6)) (q (w 0x9d401b86b908b2 0x1d8413e8147116e 0x1b5441786790eb2 0x26c37681110062) (w 0x1d0400e8019162a 0x1bc019803d000e 0x2fbc13e86d28063 0xac0028882806f)))))) (q (q (q (q (q (w 0x37401b86dd0f2a 0x444018804902a2 0x6458a809b0dda 0xcc01e8741003a) (w 0x9d41ba81aa800b 0xde16280318f2a 0x184c3f0802f0da5 0x1401b8307071a)) (q (w 0x8c37681110016 0x7400c8b150136 0x1bc019803d0e82 0x9545a4835c800b) (w 0x184c30785cb102a 0xbe0b38307071a 0x58454180a50a15 0x2bc43b0820b082a))) (q (q (w 0x2c003826904ea 0x14541ef803e806f 0x195403087610842 0x9542e48837101e) (w 0x4440b3802f006e 0x6458a80230dda 0xcc01e8741003a 0x26c002813b00de)) (q (w 0x44400582c50062 0x6458a809b0046 0x16037803d003a 0x4ec01780610d31) (w 0x14350806f0066 0x2c5404d80230dda 0xf43a0801d0032 0x1a640388668805f)))) (q (q (q (w 0x1a3c13e803b0056 0x2c00286a1005e 0x26c01186ed0222 0x542002c033007a) (w 0x2c038840d03da 0x1a44366817b0e02 0x1d0400e809b0046 0x14003806f007a)) (q (w 0xbc02e86fc805f 0x1d0458a86ed0d9a 0x6400e806f007a 0x1c00287050d22) (w 0xc1c1a88934805f 0xc403086fc8063 0x1c14017813b0ce2 0x8c019806f000a))) (q (q (w 0x7458a809b0222 0x1600380190e82 0x6640d584990899 0xb1410482f7031a) (w 0x1a3c407800c803b 0x3612a81e50b92 0x340b1846d0899 0x90c05d88e107be)) (q (w 0x4ec08882691142 0x3624c814f02c2 0x2c00c801d08d9 0x1122011c005007a) (w 0x95a017c4991176 0x248440f84cf11b6 0xbc05d80f90b3e 0x2c540488741057a))))) (q (q (q (q (w 0x2940d584990e9a 0xf4005801902c2 0x2c400e8023000a 0x1c01e80050222) (w 0x8e0a7813b0016 0x1f3421280150c39 0x77436c8b7b03ce 0x1b9436d86ad04ea)) (q (w 0x14402a80230d1e 0x51c0d5800d15e2 0x740b080a50e9a 0x53c09d8b150162) (w 0x6400280910222 0x2c0038741007a 0x83c12282f6801b 0xb1400e8161001a))) (q (q (w 0x36002800b007a 0x6ac51182e30579 0x14005803d0012 0x1ccc12081508013) (w 0x26004800d057a 0x2bc40c581970431 0x5840d58a23011a 0x2c01e8009014a)) (q (w 0x5d42264009800a 0x317c1ad800d88da 0x241c0c982450486 0x1400482f905f6) (w 0xf416280070032 0x106c01286e0800b 0xda41a283b91512 0x6ac05d86ed0086)))) (q (q (q (w 0x5340888af103c2 0xbe419781390296 0xf4162800b1066 0x208a004c045000a) (w 0x22c015835f07be 0x1b4c33b80d907aa 0xd0437d874b0e8a 0x4cc3a080bb0012)) (q (w 0x53408880070dda 0xbe419781390296 0xf4162800b1066 0x1f1403d4009800a) (w 0x8944734015858e 0x3044544849f0033 0x1c0a00ec6710116 0xa6c0458709002a))) (q (q (w 0x1b7200ec007003a 0x74431d8a89093e 0x1b8436d807b0f8a 0x1c00e86cd0cda) (w 0x1b74510804a803b 0x1f140e8863b1512 0x19b437086db00f6 0x192011c0070d9a)) (q (w 0x28843a68bc30a72 0x22c6088a890032 0x1bb400380150ce2 0x12a200ac867042a) (w 0x1c00a87090052 0x32b433f40158dda 0x7401180150e06 0x8540f086ed000e))))))) (q (q (q (q (q (q (w 0x2bec4db401590ce 0x219c00a823d047e 0x52c09c832f0012 0x2bc417c8111029a) (w 0xf400580051066 0x88a002c741058a 0xb9c3a54009898e 0x56453874c8017)) (q (w 0x200cc07d0e99 0x7da00ec2bd1446 0x76439f4023914e 0xa6269874c804b) (w 0x1d32015c4ff0e99 0x1a43a6402f9306 0xce056874c8063 0xe8a01bc2270e99))) (q (q (w 0x3c3a6403d898e 0x46008874c801f 0x1d3201fc4c70095 0xf741a640238046) (w 0x4843a24045834a 0x1d12024c6d30e52 0x146369804b83e6 0x15602883f3026d)) (q (w 0x1ca009c01302c1 0x13ec5d8405d8806 0x196406800480c3 0x4e0368a450025) (w 0x2a034c49911f5 0x2d439f8067069e 0xf4416e400b8da6 0xec057833b079a)))) (q (q (q (w 0x8e37c802280d7 0x29b2034c1a500d1 0x39c0d3406d8056 0x2ff40368b87035e) (w 0xbc0d186f880db 0xf4c4e2406f80da 0x123c3ed8beb13a6 0x201409840718932)) (q (w 0x14e43a1807100e7 0x1b45998507005e 0x1264165817102c2 0x1be0378b870356) (w 0x27fc27c80690671 0x201400640718592 0x259a006c1a50932 0x5a03cc3df0392))) (q (q (w 0x1bc0ae8071001a 0x11b4227400d80da 0x124c0d5815b02ea 0x64401b40718942) (w 0x1c447d844908a6 0xab4154802b00d2 0x26037806d0012 0x1124229819f10a5)) (q (w 0x158400e403791f6 0x24037806d006e 0x12640384009801a 0x27c03780090abe) (w 0xec1a780668013 0x1cfc376874b0096 0x127c250849303da 0x1d1412086d30ac6))))) (q (q (q (q (w 0x2ec0e68078803b 0xf5403287410e9e 0x158428284f91176 0x1b4c3a2801d006e) (w 0x34004824105c6 0x2603786fb00da 0x1d442b2852f0055 0x5c01b400d8012)) (q (w 0x1b4006856100d2 0xedc04a400d80de 0x7da00bc39b0726 0x26004800d0932) (w 0x362b183dd1941 0x11200ec1a50699 0x157c64c82ad0ac6 0x1ca461186328057))) (q (q (w 0xcc3a08005064a 0x1cfc3a5855d08ae 0xd344cb89c708e6 0x1d3c01586ed02ce) (w 0xf740068751002a 0x1bec10a82ad0552 0x243a3802f1932 0x1d12006c55f0ac6)) (q (w 0xecc02a83f30016 0xf540698751008e 0x14bc01e899707ba 0x158c29b86f9026e) (w 0x301a005c6ed0abe 0x32015c729058a 0x2e00680c70016 0x36005849d0541)))) (q (q (q (w 0x13c3a282e300ad 0x29b429a8751002a 0x6bc53d8bfd0e26 0x158c2af800b001a) (w 0x5ec3a0400b8012 0x1d0c3a286970da6 0x26641bd84150822 0x4da006c561016a)) (q (w 0xde1d980338482 0x3601386ed001a 0x1bb4006803d0765 0x14030874e8077) (w 0x55c4a5872908ae 0x1f1417186410e8a 0x1cfc01d81d5026e 0x11d423b86ed02ce))) (q (q (w 0xee039848f0e96 0x168c369805501f5 0x9044c280bb104e 0x4dc29c803f0b76) (w 0xf60b382a503aa 0xf4013800d068d 0x1be4039848f0076 0x1bb400487470df6)) (q (w 0x220a006c00b17e6 0x1d0201dc307074e 0x12434b803b0036 0x6e36987450006) (w 0xcc00d8403026d 0x34026873f000e 0x2c004874717e6 0x4dc17181308037)))))) (q (q (q (q (q (w 0x4b4010874e8067 0x3400d80330e8a 0x13401b800b0012 0x1bb40058bf3001a) (w 0x260400180b0801b 0x904171805f07ba 0x7dc1a68215055a 0xbc37d81670002)) (q (w 0x1d1c006800b17e6 0xeca00dc6ed0012 0x2fcc376801b042e 0xe3a010c3310016) (w 0x15c43a1808506e2 0xecc01a80390482 0xe8400f40338662 0x643a1874f079a))) (q (q (w 0xd9a00fc2410812 0x1ac53580ff00c6 0xc8c00f86d30116 0x17a40198c1d0676) (w 0xc1c30885ff0b46 0x27422b874a803f 0x1643a783650067 0x102409e80890032)) (q (w 0x9c1d98025021a 0x190431d81d503c2 0x59c319862f0afa 0x1d2c02d8740806b) (w 0x14cc3a8880501da 0x102400c87430e9e 0x4400b40198482 0x7c1d44017915e)))) (q (q (q (w 0x6400b87411186 0x11d401a846f02ce 0xbc37d83310042 0x2c376800d17e6) (w 0xeca00bc0090e8e 0x5c2dd81d50032 0xbc37d8167006a 0xcc437680090e8e)) (q (w 0x345f9802108ea 0x22c03b40178016 0x661838c1d1922 0x326403a821514d5) (w 0x643a088af0736 0x17fc3de86970006 0x16dc2dd88410b46 0x59c36983b303aa))) (q (q (w 0x1d1419886ed0df6 0x1d2c22b894a8007 0x190400a88050e9e 0x6629987c50ea2) (w 0xaa00fc16703aa 0x8a4402874b039e 0x9400c863b03c2 0xc1208743003e)) (q (w 0x11d423b80170e8a 0x1bec0b383310042 0x340058bf3005e 0xe37680090e8e) (w 0x1a5c3a1817b0da5 0xdec20684150e82 0xcc3a740118022 0x10a00bc015100a))))) (q (q (q (q (w 0x14cc1b187430482 0x190400b8751091e 0x75400d87c508ea 0x59c08c8347004e) (w 0x2c5f9802f0df6 0x1bb40048747001a 0x1d1200bc0030e7e 0x1cfc00b84070022)) (q (w 0x15a001c00d0006 0xc206800d803a 0x35c1fb827e8023 0x1042a0874307aa) (w 0x4638980030022 0x41a682ad1785 0xc39f8011034a 0x5e00680028023))) (q (q (w 0x12408e80130d2d 0x4e369874500a2 0x7f405b8ab503bd 0xb8c13f4019800e) (w 0x20a00ec0130037 0x74009805d0032 0x7da009c6d3004e 0x251c3a0401985c6)) (q (w 0xab437d8981119e 0x40178015042a 0x6943a4853703ee 0xb433b80130006) (w 0x5c369800b0006 0x9aa00ec0090022 0x1bec26e801f919e 0x8c01780290e9e)))) (q (q (q (w 0x102c1ef87410a6e 0x2ec45d83dd07b6 0x4c00c8745003a 0x44369802d0cee) (w 0xc00b81a50e92 0x7da00cc0090016 0x77c0bc818d15e2 0x69400c800703fa)) (q (w 0x1b4c0168677004e 0x2400580030022 0xe9408f8740800f 0x115c31189fb07be) (w 0x1d3c3a284770e96 0x14c12f8475100a 0x4c00382a104fe 0x2c369802d0cee))) (q (q (w 0x243a380110006 0xe944af4007802e 0xc41a784570e82 0x1d3c23b854f0e96) (w 0xa840298475100a 0x34420083df17fa 0x44009c3dd07aa 0x1c120840f0e8e)) (q (w 0x1064004800b002e 0x6400d87448033 0x1e00b80070482 0x1d1200bc2410035) (w 0x90420780170026 0x243a380110016 0xf541fb80d68027 0x8045af84c0802f)))))))) (q (q (q (w 0xd443a58677100a 0x1d0460e8349069e 0x243a380170816 0x1c00880030016) (w 0x1e009825f0e8a 0xd3c22b86410959 0x1d3c23b874b0cce 0x14c23a8805000e)) (q (w 0x97c3a282a104fe 0x243a380110016 0x14400f40078026 0xfdc3a0800509ba) (w 0xf6c007802907be 0x1bec3a787451176 0xbc00a82e3055a 0x1d2429b81f70002))) (w 0xc0098007034a 0x3001a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h55 h61 h67 h69 h73 h85 h95 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s1951300 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1218,(R (R Z2381 u102 102) u106 106),Z3688⟩,⟨Z524,Z1421,(R Z2778 u50 50),Z3912⟩,⟨Z751,(R u34 Z1723 34),(R u127 Z3056 127),Z4040⟩,⟨(R u18 Z972 18),(R u34 Z2137 34),Z3352,Z4132⟩⟩,⟨⟨Z261,(R (R Z1282 u73 73) u81 81),(R (R Z2458 u47 47) u64 64),Z3761⟩,⟨Z587,Z1442,(R u127 Z2850 127),Z3934⟩,⟨Z787,(R Z1877 u33 33),Z3112,Z4061⟩,⟨(R u85 Z1053 85),Z2226,Z3464,Z4162⟩⟩,⟨⟨Z346,(R u82 Z1325 82),(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨Z621,Z1528,(R Z2909 u128 128),Z3955⟩,⟨Z814,(R (R Z2007 u99 99) u101 101),(R u63 (R u61 Z3140 61) 63),(R u97 Z4082 97)⟩,⟨(R u85 (R u82 Z1109 82) 85),(R (R Z2275 u100 100) u106 106),Z3560,(R u85 (R u82 Z1109 82) 85)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1389 u95 95),Z2680,Z3868⟩,⟨Z691,Z1552,Z2977,Z3977⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2045,(R u127 Z3258 127),Z4112⟩,⟨Z1182,Z2332,Z3619,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1225,(R u127 Z2418 127),Z3706⟩,⟨Z530,Z1426,Z2794,Z3916⟩,⟨Z768,Z1765,(R u127 Z3063 127),Z4046⟩,⟨(R u18 Z985 18),(R (R Z2191 u47 47) u59 59),Z3399,Z4138⟩⟩,⟨⟨Z307,(R u18 Z1290 18),Z2463,Z3765⟩,⟨Z597,(R u85 Z1478 85),Z2875,Z3938⟩,⟨Z793,(R u34 Z1917 34),(R Z3120 u128 128),(R u97 Z4066 97)⟩,⟨(R u85 (R Z1071 u81 81) 85),Z2231,Z3489,Z4166⟩⟩,⟨⟨Z353,Z1337,(R (R Z2641 u99 99) u113 113),Z3831⟩,⟨Z633,Z1533,(R u61 Z2918 61),Z3959⟩,⟨Z819,Z2011,(R u61 Z3187 61),(R u97 Z4094 97)⟩,⟨(R u82 Z1120 82),(R u61 Z2284 61),Z3578,(R u82 Z1120 82)⟩⟩,⟨⟨Z460,Z1394,(R (R Z2696 u100 100) u114 114),Z3895⟩,⟨Z700,(R (R Z1629 u31 31) u64 64),Z2992,Z4017⟩,⟨(R Z940 u17 17),(R (R Z2063 u100 100) u102 102),Z3318,Z4118⟩,⟨Z1191,Z2342,Z3635,Z1191⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z1229,(R u127 Z2425 127),Z3722⟩,⟨Z548,Z1430,(R u127 Z2834 127),Z3923⟩,⟨Z777,(R u34 Z1801 34),(R (R Z3092 u59 59) u64 64),Z4050⟩,⟨(R u82 Z1000 82),Z2203,Z3439,Z4154⟩⟩,⟨⟨Z314,(R u18 Z1299 18),Z2476,Z3787⟩,⟨Z610,Z1500,(R (R Z2883 u55 55) u64 64),Z3944⟩,⟨Z804,Z1958,(R u63 (R u61 Z3126 61) 63),Z4070⟩,⟨Z1076,Z2242,Z3505,Z1076⟩⟩,⟨⟨Z387,(R (R Z1363 u31 31) u59 59),(R Z2645 u99 99),Z3849⟩,⟨Z648,Z1538,Z2942,Z3966⟩,⟨Z825,Z2020,Z3221,(R u97 Z4102 97)⟩,⟨(R (R (R Z1153 u21 21) u31 31) u55 55),(R u61 Z2296 61),Z3586,(R (R (R Z1153 u21 21) u31 31) u55 55)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z1401,(R u61 Z2708 61),Z3901⟩,⟨Z721,Z1646,(R (R Z3015 u106 106) u114 114),Z4025⟩,⟨Z952,Z2077,Z3325,Z4122⟩,⟨Z1201,Z2354,Z3642,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1262,Z2435,Z3745⟩,⟨(R (R Z564 u67 67) u73 73),Z1437,(R u127 Z2843 127),Z3928⟩,⟨Z781,(R u34 Z1813 34),(R (R Z3096 u59 59) u64 64),Z4055⟩,⟨(R u82 Z1011 82),(R Z2221 u99 99),Z3458,Z4158⟩⟩,⟨⟨Z319,(R u82 Z1316 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3800⟩,⟨Z616,Z1515,Z2898,Z3949⟩,⟨Z809,(R (R Z1983 u47 47) u55 55),(R u63 (R u61 Z3136 61) 63),Z4076⟩,⟨(R u18 Z1093 18),Z2259,Z3540,(R u18 Z1093 18)⟩⟩,⟨⟨Z403,Z1369,Z2655,Z3861⟩,⟨(R (R Z666 u69 69) u73 73),Z1542,(R (R (R Z2963 u105 105) u113 113) u125 125),Z3971⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2028,(R (R Z3225 u125 125) u128 128),Z4108⟩,⟨(R u85 Z1159 85),(R (R Z2326 u101 101) u125 125),Z3614,(R u85 Z1159 85)⟩⟩,⟨⟨Z517,Z1412,Z2755,Z3906⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1655 u95 95) u128 128),(R u127 Z3049 127),Z4035⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2126 34),Z3335,Z4128⟩,⟨Z1213,Z2371,Z3680,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1222,(R u127 Z2411 127),Z3697⟩,⟨Z525,Z1423,Z2781,Z3913⟩,⟨Z752,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z3057 127),Z4041⟩,⟨(R u18 Z981 18),Z2170,Z3355,Z4135⟩⟩,⟨⟨Z287,(R (R Z1285 u73 73) u81 81),(R (R Z2459 u47 47) u64 64),Z3762⟩,⟨Z588,Z1444,(R u127 Z2852 127),Z3935⟩,⟨Z788,(R u34 Z1906 34),Z3113,Z4062⟩,⟨(R u85 Z1058 85),Z2228,Z3465,Z4163⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u82 Z1329 82),(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨Z622,Z1529,(R Z2910 u128 128),Z3956⟩,⟨Z815,(R Z2008 u101 101),Z3177,(R u97 Z4084 97)⟩,⟨(R u82 Z1113 82),Z2276,Z3561,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1390 u95 95),Z2682,Z3874⟩,⟨Z694,Z1606,Z2978,Z3978⟩,⟨Z917,Z2047,(R u127 Z3260 127),Z4113⟩,⟨Z1184,Z2333,Z3620,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1226,(R u127 Z2420 127),Z3716⟩,⟨Z531,Z1427,(R (R Z2802 u102 102) u114 114),Z3917⟩,⟨(R Z773 u95 95),(R Z1769 u33 33),Z3068,Z4047⟩,⟨(R u82 Z997 82),(R (R Z2193 u47 47) u59 59),Z3412,Z4139⟩⟩,⟨⟨Z308,(R u18 Z1293 18),Z2465,Z3773⟩,⟨Z598,(R u85 Z1481 85),Z2878,Z3939⟩,⟨Z795,(R u34 Z1918 34),(R Z3122 u128 128),Z4067⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),Z2233,Z3493,Z4167⟩⟩,⟨⟨Z377,Z1341,(R Z2642 u113 113),Z3832⟩,⟨Z634,Z1534,Z2922,Z3960⟩,⟨Z820,Z2013,Z3196,(R u97 Z4096 97)⟩,⟨Z1129,(R u61 Z2286 61),Z3579,Z1129⟩⟩,⟨⟨Z471,Z1395,(R (R Z2697 u100 100) u114 114),Z3896⟩,⟨Z701,(R (R Z1630 u31 31) u64 64),Z2995,Z4019⟩,⟨(R Z941 u17 17),Z2065,Z3319,Z4119⟩,⟨Z1192,Z2343,Z3637,Z1192⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1231,(R u127 Z2427 127),Z3724⟩,⟨Z557,Z1432,(R u127 Z2837 127),Z3924⟩,⟨Z778,(R u34 Z1802 34),(R (R Z3093 u59 59) u64 64),(R u97 Z4052 97)⟩,⟨(R u82 Z1007 82),(R (R Z2217 u99 99) u105 105),Z3445,Z4155⟩⟩,⟨⟨Z315,(R u18 Z1302 18),(R Z2486 u128 128),Z3792⟩,⟨Z612,Z1512,(R (R Z2884 u55 55) u64 64),Z3945⟩,⟨Z806,Z1965,(R u63 (R u61 Z3127 61) 63),Z4073⟩,⟨(R u18 Z1087 18),Z2247,Z3506,(R u18 Z1087 18)⟩⟩,⟨⟨Z397,(R (R Z1364 u31 31) u59 59),(R (R Z2646 u99 99) u113 113),Z3854⟩,⟨Z654,Z1539,(R (R (R Z2959 u105 105) u113 113) u125 125),(R u97 Z3968 97)⟩,⟨Z827,Z2021,Z3222,Z4103⟩,⟨(R (R Z1154 u31 31) u55 55),Z2306,Z3602,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1403,(R u85 Z2730 85),Z3902⟩,⟨Z722,Z1649,(R (R Z3016 u106 106) u114 114),Z4030⟩,⟨Z961,(R Z2089 u33 33),Z3327,Z4123⟩,⟨Z1202,Z2358,Z3644,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1265,Z2446,Z3756⟩,⟨Z565,Z1438,(R u127 Z2846 127),Z3929⟩,⟨Z782,(R u34 Z1814 34),Z3101,Z4056⟩,⟨(R u82 Z1012 82),(R (R Z2222 u99 99) u105 105),Z3460,Z4159⟩⟩,⟨⟨Z320,(R u82 Z1319 82),Z2594,Z3813⟩,⟨Z618,Z1516,Z2901,Z3950⟩,⟨Z811,(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),Z4077⟩,⟨(R u85 (R u82 Z1103 82) 85),Z2268,Z3542,(R u85 (R u82 Z1103 82) 85)⟩⟩,⟨⟨Z405,Z1370,(R Z2670 u50 50),Z3862⟩,⟨(R (R Z669 u69 69) u73 73),Z1545,(R (R (R Z2964 u105 105) u113 113) u125 125),Z3972⟩,⟨(R u82 Z906 82),Z2029,(R (R Z3226 u125 125) u128 128),Z4109⟩,⟨Z1162,(R (R (R Z2327 u101 101) u105 105) u125 125),Z3616,Z1162⟩⟩,⟨⟨Z518,Z1413,Z2767,Z3907⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1656 u95 95) u128 128),(R u127 Z3050 127),(R u97 Z4037 97)⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z2128 34),Z3337,Z4129⟩,⟨Z1215,(R (R Z2376 u102 102) u106 106),Z3683,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z1223,(R u127 Z2414 127),Z3703⟩,⟨Z528,Z1424,Z2783,Z3914⟩,⟨Z754,Z1751,(R u127 Z3061 127),Z4044⟩,⟨(R u18 Z983 18),Z2179,Z3395,Z4136⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R (R Z1286 u73 73) u81 81),(R (R Z2460 u47 47) u64 64),Z3763⟩,⟨Z590,Z1447,Z2855,Z3936⟩,⟨Z790,(R u34 Z1910 34),(R Z3118 u128 128),Z4063⟩,⟨(R u85 Z1064 85),Z2229,Z3467,Z4164⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u82 Z1331 82),(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨Z628,Z1530,(R Z2911 u128 128),Z3957⟩,⟨Z816,(R Z2009 u99 99),(R u61 Z3183 61),(R u97 Z4086 97)⟩,⟨(R u82 Z1114 82),(R u61 Z2282 61),Z3572,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1392 u95 95),Z2691,Z3875⟩,⟨Z695,Z1617,(R Z2989 u50 50),Z3979⟩,⟨Z934,Z2057,(R (R u127 (R (R Z3263 u95 95) u125 125) 127) u128 128),Z4114⟩,⟨Z1187,Z2339,Z3632,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1227,(R u127 Z2422 127),Z3719⟩,⟨Z536,Z1428,(R (R Z2804 u102 102) u114 114),Z3918⟩,⟨(R Z774 u95 95),(R Z1770 u33 33),Z3071,Z4048⟩,⟨(R u82 Z998 82),(R (R Z2195 u47 47) u59 59),Z3424,Z4140⟩⟩,⟨⟨Z309,(R u18 Z1296 18),Z2470,Z3774⟩,⟨Z601,(R u85 Z1490 85),(R (R Z2880 u55 55) u64 64),Z3940⟩,⟨Z796,(R u34 Z1922 34),(R Z3123 u128 128),Z4068⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z2235,Z3495,(R u85 (R (R Z1074 u69 69) u81 81) 85)⟩⟩,⟨⟨Z378,Z1343,(R (R Z2643 u99 99) u113 113),Z3847⟩,⟨Z643,Z1535,(R u61 Z2929 61),Z3964⟩,⟨Z822,Z2016,(R Z3203 u64 64),(R u97 Z4098 97)⟩,⟨Z1135,(R u61 Z2293 61),Z3582,Z1135⟩⟩,⟨⟨(R Z484 u2 2),Z1398,(R (R Z2699 u100 100) u114 114),Z3897⟩,⟨Z713,(R (R Z1631 u31 31) u64 64),Z2998,(R u97 Z4021 97)⟩,⟨Z948,Z2068,Z3321,Z4120⟩,⟨Z1196,Z2344,Z3639,Z1196⟩⟩⟩,⟨⟨⟨Z184,Z1235,(R u127 Z2428 127),Z3726⟩,⟨(R (R Z559 u67 67) u73 73),Z1433,(R u127 Z2840 127),Z3925⟩,⟨Z779,(R u34 Z1803 34),(R (R Z3094 u59 59) u64 64),Z4053⟩,⟨(R u82 Z1008 82),(R Z2219 u105 105),Z3449,Z4156⟩⟩,⟨⟨Z316,(R u18 Z1303 18),(R Z2487 u128 128),Z3794⟩,⟨Z614,Z1513,Z2892,Z3946⟩,⟨Z807,(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3128 61) 63),Z4074⟩,⟨(R u18 Z1088 18),Z2255,Z3536,(R u18 Z1088 18)⟩⟩,⟨⟨Z399,(R (R Z1366 u31 31) u59 59),Z2647,Z3858⟩,⟨Z660,Z1540,(R (R Z2960 u113 113) u125 125),Z3969⟩,⟨(R u18 Z890 18),Z2025,Z3223,Z4104⟩,⟨(R (R (R Z1155 u21 21) u31 31) u55 55),(R (R (R Z2323 u101 101) u105 105) u125 125),Z3603,(R (R (R Z1155 u21 21) u31 31) u55 55)⟩⟩,⟨⟨Z512,Z1404,(R (R (R Z2747 u101 101) u113 113) u125 125),Z3903⟩,⟨Z724,(R Z1653 u95 95),(R (R Z3017 u106 106) u114 114),Z4033⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z2119 34),Z3328,Z4124⟩,⟨Z1210,Z2359,Z3651,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1268,Z2453,Z3758⟩,⟨Z573,Z1439,(R u127 Z2847 127),Z3930⟩,⟨Z784,Z1866,Z3106,Z4059⟩,⟨Z1021,Z2223,Z3462,Z4160⟩⟩,⟨⟨Z334,(R u82 Z1322 82),Z2604,Z3816⟩,⟨Z619,Z1525,(R Z2906 u128 128),Z3951⟩,⟨Z812,(R (R Z2005 u99 99) u101 101),(R u63 (R u61 Z3138 61) 63),Z4078⟩,⟨(R u85 (R u82 Z1107 82) 85),(R (R Z2270 u100 100) u106 106),Z3543,(R u85 (R u82 Z1107 82) 85)⟩⟩,⟨⟨(R u1 Z414 1),Z1381,(R Z2673 u50 50),Z3864⟩,⟨Z671,Z1546,Z2965,Z3975⟩,⟨(R u82 Z907 82),Z2030,(R (R Z3227 u125 125) u128 128),Z4110⟩,⟨(R u85 Z1168 85),(R (R (R Z2328 u101 101) u105 105) u125 125),Z3617,(R u85 Z1168 85)⟩⟩,⟨⟨Z519,Z1414,Z2768,Z3908⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1657 u95 95) u128 128),(R u127 Z3051 127),Z4038⟩,⟨Z970,(R u34 Z2132 34),Z3339,Z4130⟩,⟨Z1216,(R (R Z2377 u102 102) u106 106),Z3684,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1224,(R u127 Z2416 127),Z3704⟩,⟨Z529,Z1425,Z2788,Z3915⟩,⟨Z757,Z1763,(R u127 Z3062 127),Z4045⟩,⟨(R u18 Z984 18),Z2185,Z3397,Z4137⟩⟩,⟨⟨Z300,Z1288,Z2462,Z3764⟩,⟨Z596,(R u61 Z1466 61),Z2859,Z3937⟩,⟨Z792,(R u34 Z1916 34),(R Z3119 u128 128),Z4064⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),Z2230,Z3488,Z4165⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u82 Z1332 82),Z2627,Z3830⟩,⟨Z631,Z1532,Z2912,Z3958⟩,⟨Z817,(R (R Z2010 u99 99) u101 101),(R u61 Z3186 61),(R u97 Z4092 97)⟩,⟨(R u82 Z1115 82),Z2283,Z3575,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1393 u95 95),(R (R Z2694 u100 100) u114 114),Z3881⟩,⟨Z698,(R (R Z1628 u31 31) u64 64),(R Z2990 u50 50),Z3980⟩,⟨Z935,(R (R Z2059 u100 100) u102 102),Z3317,Z4115⟩,⟨Z1190,Z2341,Z3633,Z1190⟩⟩⟩,⟨⟨⟨Z159,Z1228,(R u127 Z2424 127),Z3721⟩,⟨Z544,Z1429,(R (R Z2805 u102 102) u114 114),Z3919⟩,⟨(R Z775 u95 95),(R u34 Z1800 34),Z3091,Z4049⟩,⟨(R u82 Z999 82),(R (R Z2196 u47 47) u59 59),Z3434,Z4153⟩⟩,⟨⟨Z310,(R u18 Z1297 18),Z2474,Z3784⟩,⟨Z603,(R (R Z1496 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),Z3943⟩,⟨Z797,(R u34 Z1923 34),(R u63 (R u61 Z3125 61) 63),Z4069⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2240,Z3496,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z385,Z1349,(R (R Z2644 u99 99) u113 113),Z3848⟩,⟨Z647,Z1536,(R u61 Z2931 61),Z3965⟩,⟨Z823,Z2019,Z3220,(R u97 Z4100 97)⟩,⟨(R (R (R Z1151 u21 21) u31 31) u55 55),(R u61 Z2295 61),Z3585,(R (R (R Z1151 u21 21) u31 31) u55 55)⟩⟩,⟨⟨Z497,Z1399,Z2700,Z3900⟩,⟨Z720,Z1643,Z3004,Z4023⟩,⟨Z950,Z2076,Z3323,Z4121⟩,⟨Z1199,Z2345,Z3641,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z1260 u17 17),Z2430,Z3729⟩,⟨(R (R Z560 u67 67) u73 73),Z1436,(R u127 Z2841 127),(R u97 Z3927 97)⟩,⟨Z780,(R u34 Z1811 34),(R Z3095 u59 59),Z4054⟩,⟨(R u82 Z1009 82),(R (R Z2220 u99 99) u105 105),Z3452,Z4157⟩⟩,⟨⟨Z317,(R u18 Z1306 18),Z2499,Z3799⟩,⟨Z615,Z1514,Z2895,(R u97 Z3948 97)⟩,⟨Z808,(R (R Z1982 u47 47) u55 55),(R u63 (R u61 Z3135 61) 63),Z4075⟩,⟨(R u18 Z1089 18),Z2256,Z3539,(R u18 Z1089 18)⟩⟩,⟨⟨Z400,(R (R Z1367 u31 31) u59 59),Z2652,Z3860⟩,⟨(R (R Z665 u69 69) u73 73),Z1541,(R (R Z2961 u105 105) u125 125),Z3970⟩,⟨(R u18 Z891 18),Z2026,(R (R Z3224 u125 125) u128 128),Z4105⟩,⟨(R u85 Z1156 85),(R (R Z2325 u105 105) u125 125),Z3613,(R u85 Z1156 85)⟩⟩,⟨⟨Z513,Z1407,Z2753,(R u97 Z3905 97)⟩,⟨(R Z746 u47 47),(R (R Z1654 u95 95) u128 128),(R u127 Z3045 127),Z4034⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2122 34),Z3333,Z4127⟩,⟨Z1212,Z2365,Z3670,Z1212⟩⟩⟩,⟨⟨⟨Z249,Z1274,(R (R Z2456 u47 47) u64 64),Z3760⟩,⟨Z574,Z1440,(R u127 Z2849 127),Z3931⟩,⟨Z786,Z1868,Z3111,Z4060⟩,⟨(R u85 Z1051 85),Z2224,Z3463,Z4161⟩⟩,⟨⟨Z336,(R u82 Z1323 82),(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨Z620,Z1527,(R Z2907 u128 128),Z3952⟩,⟨Z813,(R (R Z2006 u99 99) u101 101),(R u63 (R u61 Z3139 61) 63),(R u97 Z4080 97)⟩,⟨(R u85 (R u82 Z1108 82) 85),(R (R Z2271 u100 100) u106 106),Z3559,(R u85 (R u82 Z1108 82) 85)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1388 u95 95),Z2678,Z3866⟩,⟨Z681,Z1551,Z2966,Z3976⟩,⟨(R u82 Z910 82),Z2031,(R u127 Z3257 127),Z4111⟩,⟨(R Z1180 u95 95),Z2329,Z3618,(R Z1180 u95 95)⟩⟩,⟨⟨Z522,Z1418,(R Z2776 u50 50),Z3909⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1720 34),(R u127 Z3055 127),Z4039⟩,⟨(R u18 Z971 18),(R u34 Z2134 34),Z3341,Z4131⟩,⟨Z1217,(R Z2378 u106 106),Z3686,Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
