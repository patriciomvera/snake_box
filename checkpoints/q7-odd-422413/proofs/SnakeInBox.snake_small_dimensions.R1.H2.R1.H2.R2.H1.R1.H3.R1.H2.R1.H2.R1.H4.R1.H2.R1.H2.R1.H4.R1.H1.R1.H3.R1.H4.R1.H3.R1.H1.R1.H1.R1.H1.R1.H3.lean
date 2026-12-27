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
private def s1951303 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133056342933606) (lf 155655) (lf 155655)) (lf 3288719399) (lf 66526963769431) (lf 3326235)) (node (lf 15944596496403) (lf 12685058197) (lf 123710025212121) (lf 3539291)) (node (lf 121506572230805) (lf 68723839311931) (lf 843855) (lf 117657945423896)) (node (lf 123708011454621) (lf 1695823) (lf 136905641238745) (lf 138550679928886))) (node (node (lf 11275534473) (lf 35737416572945) (lf 1794139) (lf 3457327)) (node (lf 47832446984199) (lf 828762948696850582) (lf 1892455) (lf 3359091)) (node (lf 1288046537603203086) (lf 103916399599773) (lf 1085497268139327664) (lf 117658213859356)) (node (lf 10847144912192706764806) (lf 1712209) (lf 16846250203) (lf 126456722931776))) (node (node (lf 43432789794823) (lf 132503030800529) (lf 68725718605853) (lf 3350935)) (node (lf 119307817394327) (lf 66524279021593) (lf 136905372803303) (lf 3375485)) (node (lf 18144022470673) (lf 1441187618913452064) (lf 68727597867093) (lf 119857371365406)) (node (lf 11342766217) (lf 123159329751184) (lf 139104664395965) (lf 117661569302606))) (node (node (lf 97317584773263) (lf 133053122248883) (lf 15101321423) (lf 3162443)) (node (lf 50031738724379) (lf 136901614182553) (lf 68727060930605) (lf 119856431841296)) (node (lf 53330676293657) (lf 47834057990151) (lf 16577880295) (lf 131953073193006)) (node (lf 1417261) (lf 1761367) (lf 3293443) (lf 138552827412566)))) (node (node (node (node (lf 1543626759) (lf 133056611369066) (lf 1543626759) (lf 1543626759)) (lf 11879702695) (lf 66526963769429) (lf 3359007)) (node (lf 12080840853) (lf 1499191) (lf 123710025179297) (lf 3440993)) (node (lf 121508719730837) (lf 35738221912093) (lf 7584194665) (lf 128653061865496)) (node (lf 8264866511433774596240) (lf 5436465167) (lf 1121531563521933528) (lf 119859250413626))) (node (node (lf 95118293082253) (lf 132503030849709) (lf 1558296054712582170) (lf 3326259)) (node (lf 118209782210711) (lf 1107986125593821334) (lf 6912794663) (lf 3539315)) (node (lf 88521357582479) (lf 139101174472885) (lf 1666395641519816754) (lf 128653330300956)) (node (lf 127005875364007) (lf 53331750412305) (lf 2072701) (lf 136352327729216))) (node (node (lf 113810124972175) (lf 8855301943827497320592) (lf 53332555702301) (lf 3506497)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 131957033582760) (lf 3539325)) (node (lf 35736342749209) (lf 106115557171361) (lf 139104933028083) (lf 131951999451166)) (node (lf 15637881001) (lf 63228026216531) (lf 1139548161054572732) (lf 128656685744206))) (node (node (lf 7674638247921714299016) (lf 3825639475) (lf 14967070879) (lf 3162451)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 139104127639725) (lf 131951059927056)) (node (lf 106113677910173) (lf 5973352521) (lf 16577781943) (lf 102266795671606)) (node (lf 7315365933) (lf 1540279456911376406) (lf 3482023) (lf 131956025983066)))) (node (node (node (node (lf 4765048839) (lf 136355548954736) (lf 4765048839) (lf 4765048839)) (lf 96768768655502) (lf 66526963769369) (lf 3490079)) (node (lf 47830836387863) (lf 1396146674501730326) (lf 123709890896033) (lf 3342691)) (node (lf 8117414157133615939724) (lf 68723570745373) (lf 132507057856721) (lf 138548666662936)) (node (lf 1417385) (lf 5302181903) (lf 1121530463204868280) (lf 131953878499386))) (node (node (lf 17043571204107) (lf 106114751783057) (lf 1126021967399051418) (lf 3506487)) (node (lf 1253401) (lf 35737953558569) (lf 135255501365414) (lf 3375481)) (node (lf 122606218043535) (lf 139100905971869) (lf 137455464251635) (lf 138548935098396)) (node (lf 1384489) (lf 53331750363153) (lf 1711436585662906428) (lf 1785946))) (node (node (lf 113260302041231) (lf 11289668611578937106450) (lf 139103322218653) (lf 3195205)) (node (lf 7969822190145161560200) (lf 136901614297257) (lf 7315742819) (lf 86871082516496)) (node (lf 53330676293663) (lf 106115490054320) (lf 138555110105330) (lf 100067235512366)) (node (lf 15772016813) (lf 12470512453668838203410) (lf 2056415) (lf 138552290541646))) (node (node (lf 1543675923) (lf 7852204085) (lf 8265145767599913156766) (lf 3408215)) (node (lf 119857371906203) (lf 172627285393434) (lf 138554573168812) (lf 85772107743256)) (node (lf 123705863954585) (lf 50033081278475) (lf 66528305946681) (lf 117659958689846)) (node (lf 1941677) (lf 122060287959190) (lf 3178761) (lf 126458870415456)))) (node (node (node (node (lf 9740205152083657170950) (lf 138555109113976) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35737416622097) (lf 136904298930329) (lf 3260709)) (node (lf 47832446984211) (lf 101717107859607) (lf 1013431976446263456) (lf 3244397)) (node (lf 10551681742394114621454) (lf 106115557187741) (lf 132506990739664) (lf 102265050841116)) (node (lf 1368103) (lf 13960339598) (lf 16980598971) (lf 1572928))) (node (node (lf 43433863553039) (lf 132504104607917) (lf 53332555817045) (lf 3440955)) (node (lf 84628054252200188107210760) (lf 66524279136281) (lf 66528037642343) (lf 3506553)) (node (lf 999887088878010510) (lf 9298010295745849426076) (lf 137455330025650) (lf 105563719991326)) (node (lf 3825541129) (lf 123709085573265) (lf 139105067180253) (lf 1966192))) (node (node (lf 82208726765350394861289480) (lf 133602945179827) (lf 138553297944732) (lf 3342661)) (node (lf 32437673631771) (lf 136901614280857) (lf 16779149547) (lf 105562780467216)) (node (lf 53328528777233) (lf 630857) (lf 16712130803) (lf 119858445107246)) (node (lf 128655344124076) (lf 5704933397) (lf 3187075) (lf 128657222615126))) (node (node (lf 3422773267) (lf 12148170901) (lf 1585320401323098144) (lf 3359067)) (node (lf 85837127663781805736280084) (lf 12550824091) (lf 925743) (lf 102264782405656)) (node (lf 88521223381137) (lf 6241787981) (lf 13872496542763149099064) (lf 128655075131446)) (node (lf 15906349229) (lf 135254830145686) (lf 3326229) (lf 136354475212896))))) (node (node (node (node (node (lf 155659) (lf 136354877866086) (lf 155659) (lf 155659)) (lf 3288719375) (lf 53332287348761) (lf 3391773)) (node (lf 10182981059645553156114) (lf 16443220149) (lf 123710025212113) (lf 3318163)) (node (lf 103914386186381) (lf 68723570860061) (lf 843823) (lf 119856968712216)) (node (lf 106113677861009) (lf 5436465227) (lf 136905641238713) (lf 1523770))) (node (node (lf 1006739467) (lf 62126769446929) (lf 51133398278171) (lf 3522863)) (node (lf 100615985504407) (lf 1107986675685277862) (lf 7047274595) (lf 3391859)) (node (lf 88521357615255) (lf 139100906021037) (lf 1990771) (lf 119857237147676)) (node (lf 100617059377319) (lf 53331750412365) (lf 16846250171) (lf 128655746220096))) (node (node (lf 43433863667727) (lf 132504104607889) (lf 68725987057749) (lf 3375425)) (node (lf 101715631349909) (lf 106115288719541) (lf 132506789404841) (lf 3391869)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 68727597867061) (lf 123155906297886)) (node (lf 15637749927) (lf 131955422773392) (lf 139104127525053) (lf 119860592590926))) (node (node (lf 114910844559503) (lf 133053390684339) (lf 15101321375) (lf 3342667)) (node (lf 50029859659795) (lf 7084382990303170461848) (lf 13429734148749316948012) (lf 123154966773776)) (node (lf 53330676293649) (lf 12027736546106405347334) (lf 16577880279) (lf 133052584837166)) (node (lf 3288702989) (lf 48934106587159) (lf 3326211) (lf 123159932829786)))) (node (node (node (node (lf 2617368583) (lf 136355146301546) (lf 2617368583) (lf 2617368583)) (lf 11879702671) (lf 53332287332377) (lf 3408159)) (node (lf 12080873621) (lf 31339772796967) (lf 123710025113761) (lf 3490145)) (node (lf 6936696433977169445004) (lf 68723839311917) (lf 7584194641) (lf 131951596797976)) (node (lf 8265006124671624773776) (lf 5302214727) (lf 1121531563521933496) (lf 123157785346106))) (node (node (lf 11543904397) (lf 106114751783081) (lf 1558295504352788506) (lf 3359031)) (node (lf 117658348617879) (lf 1515577) (lf 16510681319) (lf 3309941)) (node (lf 122606352326807) (lf 106115557073053) (lf 1666395641519685682) (lf 131951865233436)) (node (lf 100067236446375) (lf 62127843434513) (lf 68727329235005) (lf 138551351017536))) (node (node (lf 113811198713999) (lf 8855301943827497287824) (lf 68725987057693) (lf 3522881)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 136355080093864) (lf 3383707)) (node (lf 53328528793625) (lf 106115557105825) (lf 136905641320629) (lf 133051511095326)) (node (lf 15637749897) (lf 50033618214931) (lf 1139548160517701820) (lf 131955220676686))) (node (node (lf 7674638256168252850316) (lf 3557187605) (lf 14967038159) (lf 3277139)) (node (lf 102815008792731) (lf 172627352576050) (lf 139104396091565) (lf 133050571571216)) (node (lf 123705863954589) (lf 5973286921) (lf 16577650871) (lf 105565330604086)) (node (lf 1450157) (lf 1540278906820018198) (lf 3514795) (lf 133055537627226)))) (node (node (node (node (lf 13745036271623) (lf 138554572243056) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 136904298930391) (lf 3522847)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 123709622460577) (lf 3178857)) (node (lf 8117414155484147122316) (lf 95509714816837451367415836) (lf 132507057856689) (lf 86871887822876)) (node (lf 1482921) (lf 122609573945487) (lf 16980599027) (lf 133053390143546))) (node (node (lf 17043571204103) (lf 132504104607919) (lf 137453719216282) (lf 3522871)) (node (lf 48932092911641) (lf 35737953558553) (lf 135255501365414) (lf 3408249)) (node (lf 720663361889681550) (lf 139100905906333) (lf 1126035163149394098) (lf 95668115193886)) (node (lf 3288670247) (lf 62128917192721) (lf 1711436585126035516) (lf 1835104))) (node (node (lf 113261375783055) (lf 11289920813158069854226) (lf 138553499295962) (lf 3227973)) (node (lf 1269787) (lf 136901614297241) (lf 7315742795) (lf 95667175669776)) (node (lf 18143888220177) (lf 106115490054304) (lf 136355885498548) (lf 105564793733166)) (node (lf 15772115117) (lf 5973385299) (lf 2023647) (lf 119861129461846))) (node (node (lf 3422724115) (lf 7852236853) (lf 1843297) (lf 3424599)) (node (lf 119859250970779) (lf 12685107379) (lf 925803) (lf 86871619387416)) (node (lf 106113677910161) (lf 12175328513094859710474) (lf 1693419988130267224) (lf 119858981978166)) (node (lf 12685025453) (lf 1108007568621101206) (lf 3244303) (lf 128657893703776)))) (node (node (node (lf 92919001391241) (lf 62126769446959) (lf 136354476007638) (lf 3309861)) (node (lf 30238650327047) (lf 100617327796375) (lf 1013430876934635680) (lf 3309933)) (node (lf 1288047087694594070) (lf 139101174472891) (lf 132506990739632) (lf 105563585773596)) (node (lf 30239724199943) (lf 122059751022734) (lf 16846315755) (lf 113262583201856))) (node (node (lf 25840603750411) (lf 132503030833297) (lf 53332555817037) (lf 3506491)) (node (lf 119307280507029) (lf 66524816023605) (lf 66528037642313) (lf 3539321)) (node (lf 999886538786652302) (lf 9298023808193998979228) (lf 137455464243378) (lf 1294366)) (node (lf 7046897705) (lf 132505178595473) (lf 139105067180221) (lf 1982578))) (node (node (lf 82209907429036952849072140) (lf 133603213615283) (lf 138553499295900) (lf 3162439)) (node (lf 50029859676187) (lf 106115288604825) (lf 1941613) (lf 1179664)) (node (lf 53330676293661) (lf 178126521466952) (lf 16712130791) (lf 123156980039726)) (node (lf 15704899756) (lf 7852466261) (lf 3227907) (lf 131955757547606))) (node (node (lf 5570256915) (lf 16443154611) (lf 1585320401323032608) (lf 3391835)) (node (lf 85837127663781805736280076) (lf 1126003273486450842) (lf 876647) (lf 105563317338136)) (node (lf 106113677893785) (lf 7315529805) (lf 1693419987324829752) (lf 131953610063926)) (node (lf 15906218125) (lf 1777753) (lf 3424537) (lf 138553498501216))))) (node (node (node (node (node (lf 141838208024582) (lf 138553901154406) (lf 141838208024582) (lf 141838208024582)) (lf 3154436111) (lf 66526426882121) (lf 3490077)) (node (lf 99516339658901) (lf 16443154581) (lf 123710025212065) (lf 3375457)) (node (lf 121508719763613) (lf 35738221977629) (lf 647215) (lf 123155503644696)) (node (lf 123708011454617) (lf 5436465223) (lf 136905641107641) (lf 113262180548666))) (node (node (lf 1812062219) (lf 106114751783085) (lf 1558296054712647754) (lf 3277107)) (node (lf 118208171548823) (lf 1107986675685277846) (lf 57731273252903) (lf 3424627)) (node (lf 88521357615247) (lf 139100906021021) (lf 64329148424243) (lf 123155772080156)) (node (lf 127005338443943) (lf 53331750412361) (lf 16846119099) (lf 131954281152576))) (node (node (lf 81605370723237347941498886) (lf 7084346957107568115856) (lf 53332555767837) (lf 3408193)) (node (lf 119307817394325) (lf 101717107974297) (lf 136904835915945) (lf 3416479)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 13724918087124272185396) (lf 126454441230366)) (node (lf 12416589993) (lf 131956429430928) (lf 1139548161054703836) (lf 123159127523406))) (node (node (lf 114910844690577) (lf 133053390700723) (lf 14967070935) (lf 3244369)) (node (lf 50029859659787) (lf 9150449853405433594024) (lf 139104396091627) (lf 126453501706256)) (node (lf 88521357631641) (lf 5436416071) (lf 16577880247) (lf 136351119769646)) (node (lf 7315267629) (lf 1540279456911474758) (lf 3350935) (lf 126458467762266)))) (node (node (node (node (lf 4764852231) (lf 138554169589866) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 66526963769417) (lf 3440927)) (node (lf 1237015) (lf 1396146674501828646) (lf 123709890961617) (lf 3514795)) (node (lf 8117288054694580748428) (lf 68723839311901) (lf 7583965233) (lf 133051108442136)) (node (lf 8265006124671490523280) (lf 43435743043599) (lf 1121531563521802424) (lf 126456320278586))) (node (node (lf 11544002701) (lf 97318524493969) (lf 122610379350171) (lf 3408183)) (node (lf 117659959230615) (lf 35737953558581) (lf 135255501365414) (lf 3342709)) (node (lf 122606352326799) (lf 139101174472877) (lf 1666395090623021106) (lf 133051376877596)) (node (lf 126455515512999) (lf 62128917192781) (lf 1711436585663037532) (lf 1687630))) (node (node (lf 113811198828687) (lf 1466419) (lf 139103322218715) (lf 3547567)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 136355549880488) (lf 83572547584016)) (node (lf 35736342749201) (lf 106115288670369) (lf 139104664576181) (lf 136350046027806)) (node (lf 8560118009301034123400) (lf 63227757748243) (lf 1139544861982818492) (lf 133054732320846))) (node (node (lf 7674638256168252850312) (lf 7852171315) (lf 14967038111) (lf 3342675)) (node (lf 120409073885339) (lf 1414163272303001626) (lf 131957302050988) (lf 136349106503696)) (node (lf 88521357598865) (lf 50033081294923) (lf 9150697582724241866934) (lf 1490998)) (node (lf 1548461) (lf 122610110881943) (lf 3547567) (lf 136354072559706)))) (node (node (node (node (lf 22541666230281) (lf 136355683172466) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622125) (lf 123709622509721) (lf 3178789)) (node (lf 30238650327059) (lf 101717107957927) (lf 1013431976714764448) (lf 3211625)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 132507057660081) (lf 95667980976156)) (node (lf 1482925) (lf 14899871951) (lf 16980599019) (lf 136351925076026))) (node (node (lf 25840603766799) (lf 132503030849681) (lf 137453853434010) (lf 3359035)) (node (lf 84628054144109948558278664) (lf 66524816023607) (lf 16510673062) (lf 3424633)) (node (lf 999887088878043286) (lf 7084401006900703232156) (lf 1126035163149394098) (lf 100066161770526)) (node (lf 3825541159) (lf 101553901283135817486237712) (lf 139105067245789) (lf 1884262))) (node (node (lf 1187857) (lf 11289920815357093109778) (lf 123160135155868) (lf 3260741)) (node (lf 17044376608787) (lf 106115288703129) (lf 59930565173323) (lf 100065222246416)) (node (lf 35736342732825) (lf 106115489988768) (lf 138554908754100) (lf 1425454)) (node (lf 15772115119) (lf 6241820755) (lf 16779231454) (lf 123159664394326))) (node (node (lf 1812127763) (lf 12416622771) (lf 53332555800657) (lf 3490135)) (node (lf 1286173) (lf 138001394393267) (lf 925799) (lf 95667712540696)) (node (lf 123705863954577) (lf 5436448843) (lf 1693419988130267192) (lf 123157516910646)) (node (lf 15906250925) (lf 135254427492502) (lf 3457297) (lf 131956428636256)))) (node (node (node (lf 10201727113) (lf 62125695688721) (lf 123159866687640) (lf 3326245)) (node (lf 47830836371463) (lf 135801968418967) (lf 63229100089443) (lf 3285391)) (node (lf 1288047087694594062) (lf 103916399665309) (lf 132506990543024) (lf 1277980)) (node (lf 56628540203047) (lf 122059751022734) (lf 16846315739) (lf 119859653066816))) (node (node (lf 43432789794827) (lf 106114751733905) (lf 68725987057755) (lf 3522875)) (node (lf 88520954929289) (lf 66524816023593) (lf 66528037642281) (lf 3187075)) (node (lf 1318945) (lf 1581121) (lf 2007157) (lf 113260301500446)) (node (lf 11879653543) (lf 132506252353681) (lf 139104664527069) (lf 2031736))) (node (node (lf 82209907429036952849072136) (lf 133603213631667) (lf 15101321435) (lf 3211591)) (node (lf 50029725442067) (lf 136902151184553) (lf 68727060930667) (lf 113259361976336)) (node (lf 35736342700049) (lf 47834058006599) (lf 16712130775) (lf 126455514972206)) (node (lf 15704998060) (lf 7852499029) (lf 3260675) (lf 133055269191766))) (node (node (lf 5570453523) (lf 12685090997) (lf 1585320401054597152) (lf 3440987)) (node (lf 103914654638235) (lf 1548349) (lf 876623) (lf 1245208)) (node (lf 123705863938201) (lf 5436448781) (lf 136905775554745) (lf 133053121708086)) (node (lf 1433647) (lf 53332287348821) (lf 3522841) (lf 128658296356966))))) (node (node (node (node (node (lf 4764803079) (lf 131957099724906) (lf 4764803079) (lf 4764803079)) (lf 1360113478899384334) (lf 66526426882073) (lf 3522845)) (node (lf 10470228117) (lf 9002857885867424759956) (lf 123710025179345) (lf 3408225)) (node (lf 121506572181645) (lf 68723839311925) (lf 1974385) (lf 126454038577176)) (node (lf 123708011454609) (lf 44535523106831) (lf 136904835801273) (lf 117660227125306))) (node (node (lf 5033385995) (lf 97318524526737) (lf 1558296054712647706) (lf 3309875)) (node (lf 118209782161559) (lf 1107986675685179542) (lf 6913024071) (lf 3506547)) (node (lf 122606352326811) (lf 106115557138589) (lf 1666395641519816786) (lf 126454307012636)) (node (lf 127005875314855) (lf 62128917192783) (lf 9298289549712696230074) (lf 133053792796736))) (node (node (lf 96217938927759) (lf 8855234388183685070992) (lf 68725987057741) (lf 3440961)) (node (lf 119309428072601) (lf 136901614297269) (lf 136905372803241) (lf 3506557)) (node (lf 18144022437905) (lf 106115557171377) (lf 13724936101522781667380) (lf 128653464518686)) (node (lf 15637815465) (lf 50033618231379) (lf 1139548161054703804) (lf 126457662455886))) (node (node (lf 6493974569610265067656) (lf 1482805) (lf 14967070927) (lf 3293521)) (node (lf 50031738740763) (lf 9150418326558640242840) (lf 132507057873069) (lf 128652524994576)) (node (lf 88521357631633) (lf 7047028807) (lf 16577781975) (lf 138550143057966)) (node (lf 4094009357) (lf 1540279456911474710) (lf 3449251) (lf 128657491050586)))) (node (node (node (node (lf 4764917767) (lf 133057014022256) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 53332287234073) (lf 3473695)) (node (lf 30238650343447) (lf 1396146674501828630) (lf 123709890961569) (lf 3539297)) (node (lf 8117414157133615939732) (lf 68723570810909) (lf 62129454063665) (lf 136349643374616)) (node (lf 160532187676712) (lf 5302214671) (lf 1121531562716496056) (lf 128655343566906))) (node (node (lf 1171471) (lf 132503030849705) (lf 137453853442267) (lf 3424567)) (node (lf 117659959279767) (lf 66524279136309) (lf 15571148966) (lf 3252619)) (node (lf 122606218076311) (lf 139101174472861) (lf 138005152948403) (lf 136349911810076)) (node (lf 126456052383911) (lf 53331750395921) (lf 1711436585663037500) (lf 1753174))) (node (node (lf 95668115996815) (lf 63225878470707) (lf 139103053766813) (lf 3178821)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 1925227) (lf 85771570872336)) (node (lf 53328528793617) (lf 869298094524989600) (lf 139104933028021) (lf 138549069316126)) (node (lf 12550791341) (lf 12470512451469814947858) (lf 2056439) (lf 136353267253326))) (node (node (lf 7674638256168252833928) (lf 4094107701) (lf 14966972575) (lf 3359063)) (node (lf 120409073901723) (lf 172627352576026) (lf 138554371817644) (lf 138548129792016)) (node (lf 106113677910169) (lf 58829979639883) (lf 2039929) (lf 113261912113206)) (node (lf 1417357) (lf 135254830153943) (lf 3383707) (lf 138553095848026)))) (node (node (node (node (lf 40133852274697) (lf 138554706460786) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622121) (lf 136903762043033) (lf 3227941)) (node (lf 47830836371475) (lf 101717107957911) (lf 1013431976714698912) (lf 3309929)) (node (lf 1302559) (lf 106115557187757) (lf 132506789224625) (lf 100066027552796)) (node (lf 12081004712) (lf 122059751022734) (lf 16980599003) (lf 138550948364346))) (node (node (lf 43432789811215) (lf 106114751766673) (lf 1810525) (lf 3391803)) (node (lf 84628054252200188107210772) (lf 66524279136297) (lf 1908841) (lf 3449251)) (node (lf 999887088878043278) (lf 9298023808194401697964) (lf 135256306770098) (lf 102265185058846)) (node (lf 3825606697) (lf 132506252353743) (lf 139105067245757) (lf 1917034))) (node (node (lf 44533509398543) (lf 102816619602099) (lf 1135030266232520860) (lf 3293509)) (node (lf 17044376608779) (lf 136902151184565) (lf 16846266603) (lf 102264245534736)) (node (lf 53328528777241) (lf 106115221553312) (lf 138555110105268) (lf 117659421818926)) (node (lf 12483674284) (lf 7852433491) (lf 3162371) (lf 126458199326806))) (node (node (lf 5570224147) (lf 12685058227) (lf 1585320401323098192) (lf 3539287)) (node (lf 51131384569883) (lf 12685107355) (lf 925775) (lf 100065759117336)) (node (lf 123708011454623) (lf 7315497035) (lf 1693419988130136120) (lf 126456051843126)) (node (lf 12684992653) (lf 1108007568621101206) (lf 3178773) (lf 133055940280416)))) (node (node (node (lf 11275468937) (lf 35737416605713) (lf 1117015867454570648) (lf 3309863)) (node (lf 47832447049751) (lf 135801968320663) (lf 194620672491619) (lf 3482023)) (node (lf 1288047087694561294) (lf 139100906021045) (lf 132506722107568) (lf 113260167282716)) (node (lf 10847144907794660253702) (lf 14899863694) (lf 16846315707) (lf 123158187999296))) (node (node (lf 25840603750407) (lf 132504104607913) (lf 53332555816989) (lf 3309885)) (node (lf 101715631349911) (lf 66524816023577) (lf 13282160193960348811304) (lf 3219847)) (node (lf 18144022470681) (lf 35738222010417) (lf 68727597867123) (lf 117658348077086)) (node (lf 12416524455) (lf 131956429430990) (lf 139104664527037) (lf 2064508))) (node (node (lf 114908697059465) (lf 102266796671155) (lf 15101321431) (lf 3342663)) (node (lf 50029725442059) (lf 136902151184537) (lf 68727060930637) (lf 117657408552976)) (node (lf 53328528744465) (lf 56630687948871) (lf 16712130743) (lf 128654538260526)) (node (lf 15704998062) (lf 7852433429) (lf 3285391) (lf 136353804124246))) (node (node (lf 1220629) (lf 16443187381) (lf 12986944727638820388896) (lf 3490139)) (node (lf 121506840682651) (lf 35738222026781) (lf 876591) (lf 113259898847256)) (node (lf 106113677893777) (lf 6241755149) (lf 136905775456441) (lf 136351656640566)) (node (lf 26941189316623) (lf 53332287348809) (lf 3244315) (lf 131956831289446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87610e82230ea5 0x874369821b0db1 0x13d427b87c6843b 0x1ffc27c875c8da7) (w 0x13d428187609037 0x1b2c304481b9036 0x46c40fc643103b 0x208e36586429043)) (q (w 0x20443fa84110e15 0x192e2f6864a904b 0x18441a285eb0c91 0x20a635b86b4904f) (w 0x1adc344482b8c8e 0x11f435ac6b5105b 0x54423e482f8aee 0x12e625c85729063))) (q (q (w 0x47c419c81d0d09 0x20de36586b0906b 0x18d241cc6cb0d09 0xbbc34286358d96) (w 0x1ffc1d986e49077 0x20de41b862a907b 0x133241fc2ab0549 0x1ad42bb48418386)) (q (w 0x21162f686129087 0xd12423c25d0549 0x10fc39548498436 0xbfc391484b8fd2) (w 0x234152484d8682 0xecc0af847c909f 0x13cc27d87fe90a3 0x2156073811c90a7)))) (q (q (q (w 0x534371485782a2 0xad4146485982a2 0x217613f855690b7 0x217e0f681f10b8d) (w 0x4e2430c6350c85 0x1462431c46302ee 0x6a4256486589ca 0x21a62a4853490cf)) (q (w 0x47a435c4e509b1 0x65a436c343103e 0x1b14343486f85aa 0x17bc36048718d86) (w 0x1a2e346868a90e7 0x8fc1ab48758c92 0x21e6194819690ef 0x18222f3c5e70c5d))) (q (q (w 0x20cc23d460990e6 0x1b0c36286448c5f 0x19e636586788c8b 0x3b43d8487b8d0a) (w 0x21fe2f5863a90fb 0x182c31bc6c50c6d 0x21fe43f867e9103 0x1b02441c87d0f05)) (q (w 0x7cc19c48858cf2 0x22261a98357110f 0x18741ad85e50cb1 0x172c0fa83549117) (w 0xb6c437488d865a 0x22462b183ee911f 0x18aa2f4c5e90c41 0x20dc14846218d96))))) (q (q (q (q (w 0x225641585769127 0xa9244bc6210c85 0x93417648998ad6 0x22762f586309137) (w 0x19ca44fc6110522 0x228e30688a18d6e 0x1b2c33748a587d2 0x1832454c6b1114f)) (q (w 0x227414948ab8bce 0x188a456c24f0c22 0x8941aa46238bda 0x1dfa458c32d115f) (w 0x22ce3ba87710802 0x1b0a45ac8a70d09 0x17ac30846c38d8a 0x184620b858c8bd7))) (q (q (w 0x19ba45bc1c3032d 0xad43fc466f9046 0x223a411c7750f3e 0x8940cb48b9862e) (w 0x22f645281189177 0x186412a85df0c49 0x22fe327835a8bbf 0x1cf2460c32d06a9)) (q (w 0x12fa461c74909ee 0x1872462c4f90a06 0x17522f2c18f0bca 0x15242c6461d8aca) (w 0x22ee11588ba918f 0x232618b81eb06a1 0x16342c7854b116d 0x233618d82fa9197)))) (q (q (q (w 0x1ec2467c8750685 0x8cc1a848d181de 0x235623085d491a7 0x19c446bc6c50cf5) (w 0x2014260881291b3 0x23761e4842691b7 0x237e3b382331025 0x23863ed84c10fad)) (q (w 0x694471c4c30965 0x65c45d88c091cb 0x1d7426087609183 0x23a60e3819691cf) (w 0x7cc2c6858f0506 0x23b611c835491d7 0x157c47548ef865a 0x6141a983570832))) (q (q (w 0x42404548eb8596 0x9dc15141098502 0x23ce452811e91e3 0x23d63da84f50f71) (w 0x23c60d488f11175 0x23de3a484f30e8d 0x23e63a285010e79 0x23ee40083c90fc9)) (q (w 0x23f639e84fd0e8d 0x23fe39682ff0f25 0x24063a985050f35 0x47a481c1f10a39) (w 0x13044614827904e 0x15ac1fc490591f2 0x1f0428087d6920f 0x242e13c808a9213)))))) (q (q (q (q (q (w 0x243639280db0fc5 0x146a487c1c30a3d 0x13d440349118996 0x14bc131491389f6) (w 0x8ac108491584f6 0x36439349178346 0x1d8248cc78d0e8a 0x1d7a48dc80709fe)) (q (w 0x246e48d84f909e6 0x24763ab84010ec9 0x1d6c48fc4ff0fe5 0x1fec22087e29243) (w 0xc0c17749238e4a 0x6440ca82e6924b 0x24a610c8344924f 0x13ba495c5d307e1))) (q (q (w 0x1a92496c51b039e 0x13bc28d46a58d6e 0x24c60f58354925f 0x2442365c6cb0d41) (w 0x65417244ef89de 0x71412249338322 0x24de3228340926b 0x1a8249cc6c50c59)) (q (w 0x1ad423f46a190e6 0x21ce13e833888ff 0x24ee13a827d05f5 0x175a49ec6c30d65) (w 0x1430a893f8d7a 0x10442bb4941831e 0x251617e82fa9287 0x1cea351c6c50d45)))) (q (q (q (w 0xad43d14947809a 0x14fc3df49499016 0x25362b187ba9297 0x253e3b885650fb9) (w 0x253c2b585630ef9 0x17642eb8004929f 0x17bc315828e8baf 0x17be29f852a8bb3)) (q (w 0x254614888370af5 0x254e10881eb03b9 0xbec32182fd0681 0xacc15a870e92ab) (w 0x218643082ee92af 0x256611f833906a1 0x10d24adc1910326 0x18f24aec5d30b9e))) (q (q (w 0x136c2d945ed8bda 0x75c0f884d88c7b 0x250e15c894292bf 0x1b0223fc41108fe) (w 0x112c2d649618c6a 0xae40b7870492c7 0x208e3fc82891046 0xd124b2c3c10a39)) (q (w 0x1ad42bd4967856a 0x14f417e85c892d3 0x25b627285c492d7 0x1ef24b7c2b50e71) (w 0x217a4b8c799056a 0x76c2e781950aa6 0x10dc29e85c892e7 0x172c14185c492eb))))) (q (q (q (q (w 0x1714141855292ef 0x93c17649798b96 0x25f6164835092f7 0x12ba4bfc5ed05d5) (w 0x1af433449818332 0x19824c1c64f0cd3 0x14fc3e846618d7a 0x261e25b857a930b)) (q (w 0x17224c0c4b71301 0x86437449898636 0x7f410d898b8ec2 0x262e10e898a931b) (w 0x1ea24c7c4dd0b65 0x167421a49918572 0x224e44985749327 0x19ea4cac1f30669))) (q (q (w 0x9fc2aa49399272 0x15da4cbc5890b1e 0x6441244999880e 0x72426442498496) (w 0x163a125c5890b1a 0x7c4278499b838e 0x1241cb499d89b2 0x1341cf43978772)) (q (w 0x267e1db8394809b 0x6aa4d0c5a309b1 0x268e25a84ab0386 0xd524d2c1bf0359) (w 0x193a4d3c35704fa 0x193e1ad8005127e 0x24fe18d831908b1 0xb9a1fbc41307ed)))) (q (q (q (w 0x26a61aa8353038a 0xa8a4d5c41307dd 0x222c0c749ad835a 0x26be17e85ca9117) (w 0x26c63e980e10e41 0x11f2467c8cf08f1 0x156446349b38766 0x16240e4858c918f)) (q (w 0x1d4401a86d4936b 0x177e2ef818e936f 0x46c4dcc83308f1 0x26f6048811a9377) (w 0x167c4dfc25d0a75 0x270e362860a9383 0x2e24e2c1a90969 0xa3a00ac0150582))) (q (q (w 0xf2412784271272 0x24e644082ee8583 0x47a4e3c0d9137a 0xd024e4c28f1156) (w 0x22541a049cb861a 0x273607782fa912b 0x12dc4e7c53d0ae5 0x1dcc1e4877093a3)) (q (w 0x146a4e9c46908da 0x11844cf49d5847e 0x2766260851e93af 0xd4a4edc0e70235) (w 0x270c33d49dd82f6 0x39c21489db0cf7 0xf2c1e3864e9387 0x27862ad858a93bf))))))) (q (q (q (q (q (q (w 0x278e1b780db0851 0x4744f2c83308f9 0x46a4f3c0370752 0x100c45249e981b2) (w 0x17524f5c9bd0122 0x50437849ed8b3e 0x164c2e249ef8d9a 0x27ce010806e93e3)) (q (w 0x10a24fac46b07f1 0x21ec23c49f7887a 0x190433149f9884e 0x198e00283730bc6) (w 0x14ca4fdc16d0271 0x227433a49fd84ba 0xa3a4ffc28f113b 0x20b423c4a019156))) (q (q (w 0x228c08f46738ce6 0x46a501c3e7105b 0x229408d4a0593ca 0x69c47148a5813e) (w 0x281e208847891c7 0xd4a504c1bd0359 0x12a41494a0b865e 0x283e18c89dc941b)) (q (w 0x277232cc65906b5 0x20e43154a11865e 0x20e614784790c57 0x19d2322c6450b65) (w 0x740e646758d1a 0x1a3c32589ca9427 0x18ce3268632942b 0xbb250bc3a10729)))) (q (q (q (w 0x6141a94a198606 0x287631982929437 0x47250fc3fb07dd 0x11e2510c47b1066) (w 0x27c08d4a2387f6 0x12b40df858e944b 0x69c2564a27898a 0x9642994a29898a)) (q (w 0x194c1ad4a2b8a96 0x12ac42084b48ca7 0x28b626085889083 0xbc2517c54913e1) (w 0x1a1423d4a3181ce 0x28d60e184c89467 0x11da51bc53d0b59 0xd6a51cc3e9116a))) (q (q (w 0x9ec2ab46578cae 0x15ca51dc5310a76 0x184c08f4a3d8d6a 0xd6a309c64d011a) (w 0x1a3433f49839306 0x285650a84788cff 0xbea51fc2fd06a1 0x12dc28d4a418632)) (q (w 0x291626085189487 0x472523c2bf1129 0xb342c64a49806e 0x264e23289929497) (w 0x262a526c46b0729 0x11bc026498b867a 0x27062b289c0809b 0x27d2516c55b1459))))) (q (q (q (q (w 0x11841cb49f58ace 0x28a62af8a28872f 0x10ba4f6c56513d9 0x15644654a4f88ce) (w 0x289e2ad8a269197 0xe52478c34711e1 0x17840024a5188c2 0x178e2f180048bc3)) (q (w 0x122edc5db0009 0x18540c740058bba 0x185630b818e8bbb 0x63a30bc619031d) (w 0x19441ad418f8c36 0xd6e32a835a8c33 0x17ea301c6c50c05 0x1a7c2fa45fb8d6e))) (q (q (w 0x181634686048beb 0x181a2fec64d0bf9 0x1af432d46078c9a 0x186635f86188c37) (w 0x18522edc6af0bb5 0x1abc32946158d5e 0x1634e80048c9b 0xd6a30bc69d0c2d)) (q (w 0x1a0c333435b8d3a 0x178634185e08ca3 0x17e2329c6830cad 0x190430045f98c82) (w 0x18a632086288c03 0x293a2f1c6410bc5 0x15a447846418b42 0x195e09f89c68cab)))) (q (q (q (w 0x27aa32dc14f13cd 0x132c28f46678296 0x1a0e0708a188997 0xd02346c0e71379) (w 0x3c417d469d85fe 0x1abe19c83528d3f 0xf9a313c5e10c4d 0x15ea35bc5771152)) (q (w 0x289235ec60d1052 0x7e427646bf81b6 0x25c2f146c58b92 0x271e08f809d11e3) (w 0xd524f3c30b0bc9 0x11044f149eb8656 0x191632283429433 0x14d249ac1f51269))) (q (q (w 0x178c34845578aae 0xd14415857a8d23 0x147428c8213096e 0x294e06d89bc949f) (w 0x191241fc24d107d 0x146428f84db0426 0xc6c2e546458982 0x28fe1558a3e94ab)) (q (w 0xfca52bc09f104d 0x6f415143f3814e 0x296e442842694b3 0x24421388d907cd) (w 0x1ada52ec3c9080e 0x19ec21346b78126 0x16cc26d851c94bf 0x38452d85b094c3)))))) (q (q (q (q (q (w 0x13542d64a5b8606 0x135636184250a4e 0x16c43418525084d 0x298e273851c8a4f) (w 0x462532c5250b61 0x24c1f34a679146 0x1ade15c86b694d3 0x280a535c6530d2d)) (q (w 0x29b62038091028e 0x1ac41a0896b0aed 0x29be33b88a70c96 0x1a6a538c5690ba9) (w 0x7a4539c4e30ca6 0x127e348849e94eb 0x1a461af80371179 0x26f245ec02f073d))) (q (q (w 0x110452d4a77828e 0x138426f888a94b7 0xd4c0f9824689bf 0xc5c1aa44e186ae) (w 0x24d428c4a798472 0x171636285c4926b 0x146a362c0d31449 0x3842934a7b89ce)) (q (w 0x110421345278882 0xa0c2e54a7d81b6 0x2a0612682fa94ff 0xb2c4ee4a8381a6) (w 0x4560448114950b 0x12fa4c1c983079d 0x1ec2f14a878376 0x1a6634c84e29513)))) (q (q (q (w 0x28ea545c24306a9 0x151a546c59b0ac2 0x151e2b9857b04e2 0xa9a547c54d0a65) (w 0x1dc1e84a91834e 0x15da03bc3e507d2 0x12aa543c573150e 0x7941a14a938ac2)) (q (w 0x11e254ac30b0b5e 0x2a662d88a9790e2 0x67a54dc87508f1 0x14f42994a9d8c3e) (w 0x2a8619181da953f 0xbea54ec5e11539 0xe8428c4aa381da 0x2a9e317811a954b))) (q (q (w 0x1752554c25b0a65 0x74c2784aab8ac2 0x9741514aad9342 0xaac4234aaf8aca) (w 0x2ac604580d0908f 0x2782559c24306ad 0xd042d882ab0a7a 0x1a3c343864b0d86)) (q (w 0x130432283a108f6 0x2ad616683508c8b 0x147255bc8710b65 0x9d41314ab98486) (w 0x1632154c2a9054e 0x156c2ea4abb87f6 0x2afe13d8554957b 0x265a560c2df06ad))))) (q (q (q (q (w 0x172a561c4c10ab6 0x2b1e2748ac583da 0xd02564c2df0b1d 0xc041a14acb8602) (w 0x153c163858a959b 0x13a419185ca959f 0x153c18f85c895a3 0xc7412b82fa95a7)) (q (w 0x2b5e141855495ab 0x13a456cc3330b95 0xb442c74adb8b2a 0x163a56ec55b098a) (w 0x13dc4734adf838a 0x64c2aa48e78a02 0x20c05a4ae18992 0x2b8e2d185d4816b))) (q (q (w 0x147a572c301119d 0xe8428e4ae78742 0x24de49b85b095d3 0x46a43ac87508f9) (w 0x152c5544aeb811e 0x2bb627585c69553 0x26b2577c31706a1 0xc0c2934af184ba)) (q (w 0x1240b381368a4f 0x2bd60e384c895e7 0x198c32f835906c5 0x3c01380750bc6) (w 0xf9c1f28425084e 0x22fc3308372804f 0x131c26081ac80eb 0xdce27485c686b3)))) (q (q (q (w 0x271a330c40314d1 0xbea331c11d01ae 0xf2401349c78506 0x78c0118940804f) (w 0x29a629f85b083c7 0x197235ac6b508f1 0x14941474af78c32 0x2bee04f811e95f3)) (q (w 0xd4a57ec17f06a5 0x1aac2a24aff859a 0x9cc1ed8b018ca6 0x2af2139c5b30b5a) (w 0x71428f43db8b36 0x2c1613b825e9607 0x2752583c16906a9 0x19e40134b098986))) (q (q (w 0x9e23c8685114e 0x12aa585c4db1341 0x2c3e2e98b0d8982 0x11f2355c6530d55) (w 0x156c5864b118802 0x28f651e847c9627 0x14aa58ac6750d4d 0xb842c74b178a7a)) (q (w 0x6aa58cc55b098a 0xf241f34b1b837a 0xf961e483e4963b 0x280a58fc53f1129) (w 0xfaa501c0910792 0xbba590c42511b2 0x16844ce4b2390fe 0x2c96048811e933b)))))))) (q (q (q (q (q (q (q (w 0x2722593c54f0b19 0x15342e44b29811e 0xb0604982c09657 0x2892596c2dd0b1d) (w 0x2adc23c4b2f94be 0x2cc60f58246956f 0x157c599c5550b15 0x2cde2cd85d4966b)) (q (w 0x2a6259cc2630545 0x2aa59dc44b02b2 0x28c09c4b3d87da 0x2d061418532967f) (w 0x166c5554b4384ee 0x2d1e0708426968b 0x2b925a4c55f0b1d 0x112c50a4ae5887a))) (q (q (w 0x2d3629a877c9697 0x2d3e186844b119d 0x1dea5a8c2bf0efd 0x8c41084b538446) (w 0x2d5e18185b296ab 0x12ee25d84bd09bd 0x12f629e853f1699 0xc1c1a082710b61)) (q (w 0xc044308acc84e3 0x38c07285e090c3 0x85410b818e959b 0x3be0778434969b) (w 0x27e2106c20d1635 0x9dc2e44b59887e 0x2d7621e847696b7 0x25b2479c09111e5)))) (q (q (q (w 0x135c2ea4b5f8b2a 0x2d8e21b847896c3 0x2d9623c887b0849 0xd5a2a3c6ab0a8d) (w 0x2d9e11e86ab85b6 0xc9c5b4c2d506a5 0x27ae11b89ea96d7 0x27ca5b6c32706a5)) (q (w 0x6ba5b7c06f0396 0x5cc1ab41af8386 0x2dce342847896e3 0x43408781f70055) (w 0x2dd60708924821b 0x1c4a5bbc0db0239 0x25844c74b7982b2 0x12d24c7c303124a))) (q (q (w 0x2b841254b7b8332 0x9ec130424b932e 0x12dc0cc895095c3 0x24425bec4ab096a) (w 0x7725bfc1910452 0x16842ea4b818322 0x14c413d825e9707 0x20a42ba425f8a76)) (q (w 0x2e1e0d482a6970b 0x1eea0c6c2330319 0x13242c54b8984be 0x2e362ce825e9717) (w 0x64c0df82630549 0x17525c7c2a9035a 0x11542e44b918b2a 0x2e56127852a9727))))) (q (q (q (q (w 0x2bba146c24f0519 0x170456b4b978472 0x2e6629f857495af 0xbea5cdc5490a61) (w 0x24f42d74aa19542 0x2e7e185888a973b 0x3e249ac9350a3d 0x2352040c0dd0102)) (q (w 0x15645cd40dd8b2a 0x2e8e25a84c89743 0xe601c80430da1 0xe439e80350db9) (w 0x2e9604f83e68073 0x1e7c39c814f0db1 0x2ea60758134974f 0x1e1439e80d90e3d))) (q (q (w 0x1d2406c872a9757 0x112c23c4bad8f22 0x2ec604f89c8975f 0x29525d9c5590a61) (w 0x7b40ee4a558b32 0x2ede0f68354976b 0x65a5dcc3c913f1 0x2ef63aa8bbb839e)) (q (w 0x15d25dfc5530b8d 0x21742994bc1973a 0x2f1629f8a5a9787 0x1ad42bb4bc78792) (w 0x9d414a82e48d6b 0xf2452d4295837e 0x13a42ca8bbe94b7 0x13ac5bf4bbf8646)))) (q (q (q (w 0x2f2e2d284309793 0x2f361d483b30f95 0x2f3e21e843f0e61 0x2f4623181710271) (w 0xfe25e9c1cf0ea9 0x10443784bd588da 0x10443814bd78e5e 0x2a44834bd98fda)) (q (w 0x146a5eec46d17b7 0x11c36d4bdf89ca 0xea4225847e97c3 0x2f8e1d4847c88ff) (w 0xbea5f2c0a907f1 0x1fba5f3c93b04c2 0x2fa65e787230896 0x1baa4c2c9850f99))) (q (q (w 0x12525f5c6ef0a7e 0x15242e34bed88b2 0x2fc60f5819697df 0xd5449d8bf3838a) (w 0x19ce3398b1c97eb 0x277a5fbc31506a5 0x13b21b6c37106da 0x65a5fcc5c703aa)) (q (w 0x2ab43db4bfb862a 0x2ffe0ea87b697fb 0xd5a491cbe91245 0x13b42e34c0185ba) (w 0x30160ea892e9807 0x1554603ca350b15 0x302e1d3847a9813 0x25b2606c31b06a1)))))) (q (q (q (q (q (w 0x146a4b6c4e514fe 0xc7c2e34a7f8982 0x3032607c5990a9e 0xb445a44c1185ba) (w 0x305627285c69827 0x1d1260bc36f0851 0x3b45e54c198982 0x306e19885c89797)) (q (w 0x1d0260ec1c90999 0x308623c8c1f887a 0x1ada611c4c50959 0x10dc2e546b7880e) (w 0x309e1668aee984b 0x2c82434c59310d1 0x24743ad4b218792 0x1e5420386f8923b))) (q (q (w 0x1d9420387569853 0x1d4437a855f0ad6 0x1bf420387bc9857 0x1dfc20386f6985b) (w 0x30c61668b48985f 0x65a619c4630e75 0x101c3824c3583e6 0x100c3fc4c378802)) (q (w 0x1c0261ccc370e1e 0xd5a61dc7d50822 0x30fe1158c3d8592 0x310661c8c3b0fbd) (w 0x310e37f84030f81 0x1eba622c27b0545 0x5dc39d4c47920e 0x312e05582a69893)))) (q (q (q (w 0x65a626c1ed0671 0xcb41a84c4f83da 0x141439e4c51844a 0xe262ac73318a7) (w 0x2eca62bc3b7077a 0xbd41514bb38b36 0x14b262cc5cf1672 0x2c561e48b1d162a)) (q (w 0x316e0e381c30421 0x2baa62ec4c7125d 0x164c5f74aeb827e 0x317e104835097df) (w 0x31861fd858f1881 0x11e2631c257032d 0x1343d64c659166 0xb7c18c835298cf))) (q (q (w 0x1b440b1874298d3 0xadc2bd485990b2 0x31ae04280d0856f 0x1fc126853d050d) (w 0x1b0c07c82ed0b62 0x1fe18186030c6e 0x2242636c59b09b1 0x159c255489188ca)) (q (w 0x239e28288e698df 0x2b4a567c55f159d 0x2a43d74ad38b32 0x31ce235839e98e3) (w 0x2daa42cc859174d 0x60c5b34b6b82f6 0x30de61b8c3a974f 0x31a2434c55910d1))))) (q (q (q (q (w 0x157c5154c3b82f6 0x31a62cc85d49457 0x2bca568c59515a1 0x164c5d04af388de) (w 0x31d62338b829743 0x25b2525c55f1495 0x1594578496d8b2a 0x2b1e2ca8ac695e3)) (q (w 0x2e32529c13f14a5 0x6545df4b8d8ac6 0xf6e58783da977f 0x31720adc15b169d) (w 0x54c23f4b0f8322 0x2d3e233839488ff 0x268a62ec5670969 0x316c0cb4c778ace))) (q (q (w 0x31ee493835098f3 0x31f6161832906a1 0x31fe27584e503b9 0x32063e883a90ddd) (w 0x320e36783a90e3d 0xd42642c1f103b9 0x32260cb8c878586 0xb24645c2c3032d)) (q (w 0x323e0d18196991b 0x842648cc850a39 0x98a649c02f0332 0xd7c4024c9584ee) (w 0x15a41524c978fa2 0x32660c98277035a 0x244264dcc851221 0x301a64ec1a90346)))) (q (q (q (w 0x65a64fc55f0352 0x2a420e4ca1865a 0x3296026879a9947 0x12b2653c1570e35) (w 0x7b46464ca9899a 0x12c1cd4cab86aa 0x32be1958196995b 0x313c1aa4cb1864e)) (q (w 0x32d602686dc9967 0xc0c65bc53f1675 0x32ee2ce85d49973 0x282a09ac0a30269) (w 0xd1c2e34a0b82d2 0x32fe0b48b6c997b 0x162a660c4c10b15 0xeac3e24cc38506))) (q (q (w 0x9ec15243ab8dc6 0x2e1a662c55f0b16 0x15a44e24b878ad2 0x33261818a68998f) (w 0x2f52665c2090545 0x1f525eac7af18e2 0x1fdc666c7e3163a 0x33461b7842a999f)) (q (w 0x334e3ee853f0fc1 0x2a3a4a5c94b0f75 0x73c6464cd58b26 0x336617982a099af) (w 0x16c266dc1ed11a5 0x622442ca7d110a 0x1a266ec3bb076e 0xc5c5fd4cdf8096))))))) (q (q (q (q (q (q (w 0x338e11c8c2699c3 0x1552672c3ed0839 0x76a673c58b1382 0x139452a4ce9832a) (w 0x25f611f897c99d7 0x2262676c5650aad 0x9745e14cef814e 0x9742b285349787)) (q (w 0x33ce27585ca99e3 0x2b8a67ac45d085d 0x2bb267bc56b08ca 0x33a42ab4cf98aa6) (w 0x71c5578b3299f7 0x297267ec193037a 0x33fe06d8a5d8882 0x340657881bd155d))) (q (q (w 0x1ef2681c53f0f75 0x6a4654494b9296 0x8945774d058ad2 0x317e18a8c5e9a0f) (w 0x1dfa684c0ed0865 0xd42685c77d0a7e 0x119c21a4d0d8456 0x34462b185309a1f)) (q (w 0x344e06b80d50bc5 0x345611b823d18c5 0x14f468bc5990b8d 0x346e2a98d169a33) (w 0x345a68ec4071639 0x347e2a984ed89da 0x7542764d2184fe 0x104c20c80aa9a47)))) (q (q (q (w 0x97412b85549a4b 0x347c0fa8d1a9a4f 0x34ae0d482a29a53 0x318a696c5650a75) (w 0x15a415282a7034e 0x34c60d384b49a5f 0x30c415380c11679 0xd4c63181c7037a)) (q (w 0x2cf62af82fb156a 0x16c2350c6a114d1 0x131c5994a9f953e 0x158c23285d49a67) (w 0x158c23585d49a6b 0x13142aa89e09a6f 0x10142b94d3985ba 0xd5a202c4df0976))) (q (q (w 0x137e16d84bb830a 0xae4203809312a1 0x34ee16e89e092a3 0xa3a69ec5cf1619) (w 0x15a46984d3f849e 0x166418f82fa9a63 0x350e2cd861c9a83 0x6e41b583fd1115)) (q (w 0x20c423d837f03ce 0x16c02e8343068a 0x20742fa86430d0a 0x68c153405b8c1e) (w 0x1f0a02ec5d3059e 0xd420dcc46508d6 0x13ac0cb436b847e 0x35164af81de86ff))))) (q (q (q (q (w 0x13946a3c4ff0f6d 0x16546a34d498eaa 0x35263aa8d490b8e 0x352e28184ff0ff9) (w 0x21546a6c0d90e45 0x234c6a44d4f823a 0x35462a781969a93 0xd4411c836b1a92)) (q (w 0x35261948ca086d7 0x15242c54d5386d6 0x93c58a4d558ab2 0x1ed43d8849d013e) (w 0x1e0c3d7876d0f76 0x157c1fd842f0f6e 0x34ec2c885d30aba 0x16fc2e185bb0b16))) (q (q (w 0x2f7c18d873b0a36 0x131c6aa823f06d6 0x157420e45c39aa6 0x146c2df858b0b22) (w 0x131c60085c302de 0x170e6a9823f06d6 0x34ee3e2836f0fc5 0x16426a6c0e71a99)) (q (w 0x146c28f85bf0926 0x8fc2638c010b86 0xdfa1b5c36b1aa6 0x170e1b582dd05ae) (w 0x15f42e18cbd0a35 0x15f61b585cf0afe 0xdac16e82d71941 0x32f627d87b48aff)))) (q (q (q (w 0x171c2ca8d538f6e 0x14626abc5830982 0x12362c485cd091a 0x16d428d834d0929) (w 0x120c2ea434d8ba2 0x16141a685cb0a32 0xdac2bf8d57091a 0xb7416b837f0afa)) (q (w 0xb740cb434d86d6 0xdac246c2d706ff 0x161618d8d168aff 0x2c522dac2d7032d) (w 0x12743d784030126 0x1ecc3b683ef049e 0x1edc37e87b10f76 0x16542cb87830f6a))) (q (q (w 0x161c57685850ba2 0xb3428d85830982 0xd342be836b05be 0x15fc1968bef0472) (w 0x23c380434d8b86 0x9fc2a9449d813e 0x15f62c9834d0b9a 0x1c743d9843f0f61)) (q (w 0x1c740ac86da8aff 0x5640ab86cc8b0f 0x38407387128b87 0x2c5606d87188e03) (w 0x1be439b80910f0d 0x1bdc04887709aaf 0x32142be449d893a 0x146a2bec5990b2a)))))) (q (q (q (q (q (w 0xd1e1a385bb8b76 0x12ac642cd4b0ea9 0x16e428d82331ab3 0x16542e783470afa) (w 0xd1c2dd8350868f 0x15f61948352868f 0x8cc2ca85cf1ab1 0xe6c01c4347868e)) (q (w 0x200a1cdc02f18ae 0x202a2dcc77f033a 0xeec28f45bb89fe 0x302c021883498af) (w 0x356e04f82909ab3 0xfe26aec17306a9 0x5241a04d5f811a 0xb341514d618566))) (q (q (w 0x35962628b2c9ac7 0x43a695c5d31a55 0xd44134d6788a6 0xf245ca4d698432) (w 0x151431486ac972b 0x2aea129c26d04a6 0x9b62d884790a7a 0x1e9202fc05f003d)) (q (w 0x1f2210ec98d043a 0xd522a2c50509fe 0x110444246298462 0x8dc1aa46ad861a) (w 0x26365918428910b 0x39c55dc0350239 0x35b622186529ad7 0x19624f3c30713cd)))) (q (q (q (w 0x35b26b7c4470886 0x7440cb4d6d888e 0x4de02381369ae3 0x35ba6b9c43d08f5) (w 0x112c3904d758bc6 0x35e6021811c9aef 0x16324f0c4c113c1 0x6946114d7b8832)) (q (w 0x185630a86989847 0x2a7a34cc0d90e41 0x35b40c74a9f8d86 0x35fe14183389afb) (w 0x4826c0c1ed10e5 0x36161778d839102 0x193a6b9c3b31ae5 0xf7c038800906d2))) (q (q (w 0x11ec2d8837d0046 0x3e408e811b08f2 0x17ac34586c101f6 0xbb431d86350c0a) (w 0x8e18180d90896 0x1c6073843d154d 0xda613b827511a5 0x3221bec4c317bd)) (q (w 0x32613e8281003e 0x2d1a1efc4f50fad 0x2141434605887e 0x36260f885ca9b0f) (w 0x2d7a6c5c1ed0669 0x15242e44d8d8a7a 0x18d44bd4d8f8b26 0xb5450d4d918c86))))) (q (q (q (q (w 0x1aae0b786aa9437 0x1f026c9c41d118d 0x17446c44d9588de 0x36662c98b9a9b2f) (w 0x14826cdc4b718ad 0x39c176452196de 0x36761218c5696df 0xd4a531c23914c5)) (q (w 0x16c26cfc19705ae 0xb745f84da1887a 0x368e1aa835305ae 0x369601f803b0bc1) (w 0xef46d3c4e50a39 0x5d41de84969b53 0x36ae24e873e82eb 0x2a7a6d6c23f0a3d))) (q (q (w 0x39c44d8daf887a 0x90411d81969137 0x36ce04689da9b63 0x3022433c4b710cd) (w 0x8426dacc0704f6 0x9f42e34db78726 0x9645474db984fe 0x2bd657a8d54951f)) (q (w 0x1f026ddc4c9159d 0x15a44714dbd8a0a 0x2d8e5b185ca91c7 0x36fe13b827d0545) (w 0x215265dc5651975 0x164c30e4dc18086 0x370e0d18b388c3b 0x35aa064c1930191)))) (q (q (q (w 0x20ea6e2c43d1372 0x26b241dc0d90606 0x157c16684c10466 0x372642d876c9b8f) (w 0x14fc3984dcb8f32 0x216c3be4dcd8e5a 0x6646e54dcf8f4e 0x93434786330422)) (q (w 0x1f426e5c5d105f6 0x141410c871f02b6 0x1f3a6e8c7551202 0x1ff26e9c80b09fa) (w 0x374a429c8531226 0x11bc6e881d51b96 0xad41a0491388f2 0x1f326e5c7ab0f02))) (q (q (w 0x1dea6eac80909fa 0x233c1a08223056a 0x375e23c868f0c96 0x174c2e885331ba9) (w 0x1a3c3258dcb14d2 0x374c23c86870d86 0xcec141846f03aa 0x14ce17e81cf05e6)) (q (w 0x37426ecc219119d 0x14ce23789130a66 0x244e3cd84fd0f45 0x56c1a282b50e2d) (w 0x11e4347864b1226 0x1eac4b387809bb7 0x192c0ea8dd31bb6 0x84c6e884790d1e))))))))) (q (q (q (q (q (q (q (q (w 0x2472299c46f0a66 0x1f3c2828dd303aa 0x11bc1f085330802 0x2eea299c4691246) (w 0x376e152825700ba 0x14143e84ddd8ba6 0x247428287ce9bbf 0x37741f08dd10802)) (q (w 0x11bc093812b0a66 0x247609e818b025a 0xc746eb8c79125d 0x37460e781d505fa) (w 0x374417d824d1b91 0x18cc10881990ba2 0x9526e4c4790d1e 0x38c01986278c4e))) (q (q (w 0x375e1498b1d004a 0x27c5128afb055e 0x1ce43ce876b1ab6 0x229c3478633108a) (w 0xba46e482af8d0a 0x372623c82110332 0x289457d82711bad 0x1fb43bf874d013e)) (q (w 0x1b0c6e487a91032 0x192c4228633114e 0x11e434786850d0e 0x3726108819905d2) (w 0x2bec23e80570689 0x18842f5868b0c86 0x1d0415a8d5b0c62 0x2e926ebc79d0ee6)))) (q (q (q (w 0x17ac33a8a250846 0x1d3c15a8d5b0c62 0x375c21e87ab0f02 0x206421e87ec9bbb) (w 0x8440cc8dc91bba 0x1dbc27e87789b93 0x3744540885a9bc3 0x18cc10881990ba2)) (q (w 0x2bea540c4790d1e 0x2a0439c879b006e 0x2a0623c868f108a 0xc7458f85571ba9) (w 0x174c2e882fb05fa 0x16ac2bb4dd183aa 0x190c6f1c6b10682 0x3744126885b0c42))) (q (q (w 0x244c1088199056a 0x18ac6ad485b83aa 0x32043a782b508fa 0x664540885b0f56) (w 0x37242338de10422 0x37242338dd303aa 0x289439d485b83aa 0x11e434788450eda)) (q (w 0x3b43de81991bba 0x59409e885b01a6 0x10043de4a818422 0x2a0648e8a811b93) (w 0xbc3b68afb0e75 0x374623c868f108a 0x2ec440e824d12a9 0x1d044aac2b515f6))))) (q (q (q (q (w 0x374421e879d0ee6 0x37826e8c02f0ba2 0x7544964de183aa 0x15ec11184b70e92) (w 0x2bec39c82b5068a 0x192c42288291bc2 0x1af2111c68f0d12 0x147c15a8afb096e)) (q (w 0x2f343cd876f0e7a 0x88c23e83a10752 0x88e0178dd108ce 0x1eac3c089550e9d) (w 0x88e01785d10446 0x1af63f684670f9d 0x11f421e89558752 0x2bec40e868508f2))) (q (q (w 0x374640c877f0e9a 0x379657d843d1371 0x1cec3df88830eda 0xbc1748dd10446) (w 0xac410f818e8447 0x379e1a08343055a 0xc1c2f2822100b5 0x35bc6b68de70616)) (q (w 0x2074342864308f6 0x37241114de795f6 0x24740b2813d1502 0x1a2c57d8c209bd3) (w 0x30863218649103a 0x1e724b3c21912cd 0x30844b387391bca 0x1cd401a876d1bcb)))) (q (q (q (w 0x37b6282876e9bd7 0x37ae6f58def88ce 0x1ce421e8a9b12cd 0x2a6e6f280350e82) (w 0x2bec23e83a90e79 0x190c324881d0d16 0x2bec1d489e49bcb 0x37944b387390f36)) (q (w 0x2a6e54d84670072 0xd452b4deb9bd6 0x1e043a78219056a 0x374252bcdeb0f56) (w 0x295e52b874d006a 0xebc15682b1173d 0x27c6f3882710da 0x1d3410c8035173f))) (q (q (w 0xff445987a91032 0x1d5452b840107fe 0x59409e83e11bd2 0xf242954de9923a) (w 0x180403d80e89bd7 0x19640188a25174a 0x111c21e83b10e82 0x15dc23c847d07ba)) (q (w 0x207445388290d16 0x190c32386491842 0xada610c2b5068a 0x187c259819f096e) (w 0x38c25485e10f42 0x28941f480310066 0x229c414819915f6 0x1a1434482af108a)))))) (q (q (q (q (q (w 0x27c21e84790d1e 0x67e61087390f3a 0xcc5128a891749 0xec439e86590062) (w 0x11f41ee84470752 0x20a4345857708f2 0x19246f2881d114e 0xad41a286430c8e)) (q (w 0xf7641a847c856f 0x1e6c04f83a9006e 0x67c23382b70e72 0x3d42e982e90eda) (w 0x1fba0cfc1fd0426 0x2e9423c84670846 0x229c34587d1144a 0x190c3248037103a))) (q (q (w 0xad404f8345104e 0xade3d587810e9e 0x394071809d1281 0xd1408e811f057a) (w 0xc2c183864b108a 0x10f423c8dd90d1e 0x37bc3b94941806a 0x2a6c3b587351282)) (q (w 0x84c15b819f0eaa 0x2a26566818e833f 0xd14610ca250562 0xc2c183864b108a) (w 0x10f423c88cf0d1e 0xcc3e784670fda 0x1dfc3a68dd1006e 0x84c0cf87a91032)))) (q (q (q (w 0xac41858a88833f 0xd141a18a2504e2 0x1a1c32588450d86 0x38c5974a898d1e) (w 0xebc32c89df0bc6 0x1fb421e8a8908f6 0xc401987cf08ce 0x20643a68b9f006e)) (q (w 0xffc1fe88b30f52 0x37a4109819f0802 0x24740b2813d07c2 0x47c0468dda965f) (w 0x10f43d84dd98ba6 0x207434284791bb7 0x6641034de59bb2 0x211408f808d054e))) (q (q (w 0xd8a6f4c5d30c46 0x1dc436800f0a06 0x19742b9853f0b56 0xd6c30c84b70cd6) (w 0xe841d8800f8a3e 0x111c221843d0fd2 0x1aec23c89b308fa 0x8646f486770d1e)) (q (w 0x1de1c08de50eaa 0x8440d481d51aa5 0x1dc01780350eaa 0x1de1f084710e76) (w 0x1a1423e83a90f59 0x37962338dd9103a 0xea41d8800f1799 0x11f422384430742))))) (q (q (q (q (w 0x19dc34786bb08f2 0x37943aa82191bd2 0x3e39d84670842 0x3c3d680370e75) (w 0x3e3cc807708ce 0x1ef203bc2191bd1 0x332a007c7bf001e 0x8a41178de598c6)) (q (w 0x11e44d9843d0fd2 0x2c743dd4def8ba6 0x97410482a7011a 0x37c62e985d105f6) (w 0xa946f9c25d0f75 0x46c213808d0792 0x174c21e8df101a6 0x37d623387ac9be3))) (q (q (w 0x37be23e8def0752 0x37c401b8df50f61 0x1e626ecc73b1bb2 0x19e46ec82fd0686) (w 0x1a143258845114e 0x1efc1098def0d1e 0x9160f582449bb3 0xfa454384a70a51)) (q (w 0x1f34126808d0a7e 0x6f455782a3054e 0x1f3c6b68697048a 0xea41d88ddb08ce) (w 0x1aa435d847908fa 0xd46f486770d1e 0x141c3aa82130ba6 0x3c6ec873b0492)))) (q (q (q (w 0x2cbc6e4800f8f7e 0x129e09e891d02ca 0x15dc1a085ab08f1 0x20a432186850b57) (w 0x16aa48ec60d103a 0x188434586430d62 0x324c6ad45ab8c62 0x248c50a4b2f95f6)) (q (w 0x4f40b284690d9e 0x150c12a4a158dde 0xbf43128b1f112a 0x93403c82fb000a) (w 0xa3c06980250016 0x27c57d8a251ab6 0x24742d58a150da2 0x4f417486d5056a))) (q (q (w 0x100436c86ef0ba2 0x9c4df86ea800b 0xe0421e84ff0a06 0x17441f084710dc2) (w 0x129c36d42558ba6 0x1d2c512877c894f 0x37744fc83c90a6a 0x174c2e8891d1bae)) (q (w 0x28944558d5a8a87 0x9fc2a1877f0e9a 0xbe40cc81bf05ca 0x216c10880d301da) (w 0x67c52b87550446 0x9c40c745438556 0x88436186430ca6 0x182c40e83af043e))))))) (q (q (q (q (q (q (w 0x10f457d8de7173e 0x18c42f58a24843f 0x255244acd5b01a6 0x1b12455cde7043e) (w 0xb94321893b103a 0x174410981c5068a 0x37242a149558556 0x216c0cc88948a87)) (q (w 0x295c3b382230422 0x1e043a7840112aa 0x150e15585431032 0x3b41578ddd08f1) (w 0x88c108885b0332 0x100454d819f0ea6 0x150c3d587a90ed6 0x129c09e82e90316))) (q (q (w 0x59409385328447 0x88e09e8223025a 0x88c002c0050dd9 0x1f2c63a87e88447) (w 0x24d4157c5d31236 0x12dc21e83a10752 0x15ec23c89b308fa 0x191c32488290d16)) (q (w 0x2eec3aa8219068a 0x147a299c2ab027a 0x12dc40983a1048a 0x1a2c2bd89b308fa) (w 0xd1432386491052 0x14cc5dd87550432 0x14ce155813d0802 0x1ef22a1c1ef0225)))) (q (q (q (w 0xc842a147538a66 0x1d4e3a987988a87 0x11ec20083a90f9d 0xb3c3a9485b88f2) (w 0x1b6c2538223058a 0x129e2618c568447 0x289423c80f70681 0x18842f5868b0c86)) (q (w 0x2a0c14740f78c62 0xad448e85ab144a 0xcec39d876d013e 0x1dba3a9c4010ba2) (w 0x2d0417d489588ce 0x24d612d85d30ba2 0x3ec04e809703c5 0x24d4069811d0236))) (q (q (w 0x181c3618a690efa 0x11e43478687108a 0x1cd4225830d02b6 0x100415a82bd0e2e) (w 0x2c7c3be40fb84ce 0x78e38b830d126a 0x75439484f30e55 0x2cbc109823502b6)) (q (w 0x10042d5891d03c6 0x2d2c38987170d8a 0x73c3a980fb123a 0x7b419d40fb8802) (w 0x204a0f1c5d105f6 0x12dc28782130a3e 0x20a4321857b068a 0x2814306881d0742))))) (q (q (q (q (w 0xe1c23e433b8236 0x229c3458afb07d2 0x1f443218649103a 0x1fbc17e84671b96) (w 0xcec06980db05f6 0x27c07b828f049a 0x1e04398874f056a 0x3ee2e8840101f6)) (q (w 0x88c0b681790f7a 0xe443cd4387827a 0x1afc1f4879d08ce 0x1a1442288a715f6) (w 0x112c04f84790d1e 0x1ea438d876b0802 0x2982287c7390f56 0x35c2f046c58776))) (q (q (w 0x47c08e809d012e 0x1b0c362876f0086 0x1a1c3bd818f108a 0x85c10a82bb0d1e) (w 0x2d2c23c82130436 0x1c5c225830d02b6 0x17fc07446c58802 0x81408f47538bb6)) (q (w 0x27c48e85ab1ab6 0x1b1620086c5056a 0x1cd438982b51695 0x209a49ac4010d8a) (w 0x99c3e88b4d0086 0x17843f781e308ce 0x35406d819b049a 0x356c14780d301ae)))) (q (q (q (w 0xad404f80f70676 0x24d43c087310e9e 0x3546d245e18802 0x2d344228afb144a) (w 0x2d2c23c82ad0d1e 0x1af20adc44b02b6 0x1af657d86bf0086 0x2d34329837b0b65)) (q (w 0xd0c23d89cb055a 0x207436186430d0a 0xffc1fe86bd0c16 0x1d34225830d02b6) (w 0x178440c872f0efe 0x4f428783870eaa 0xe1e111816d02f2 0x1eea2f0cdf303c5))) (q (q (w 0x95c17d828313fa 0x17862e985d10bc2 0x46c04682f90549 0x285606985d313fb) (w 0x1b0c53485e10e76 0x11e43478687108a 0x1efc38e844b061a 0x28ea2f0c7bd0802)) (q (w 0x2a6e2e98a838ba2 0x4f40bc816d0bc1 0x88c1c385e18f32 0x1c544aa8b2e870f) (w 0x24742d589350e2e 0xaac2008b4b0e26 0x74c527891a8b57 0x20bc1d081f1039e)))))) (q (q (q (q (q (w 0x2d2c0f1825d1b9a 0x15dc5e18dcc8e2b 0x174c2e886891052 0xe946ba482f8556) (w 0x248c233871f007a 0x25c417847908fa 0x34c08d811d013a 0xb3c16281970e2a)) (q (w 0x2d2c48e87130b56 0x1e9a04bc4010556 0x15dc29e853f19e2 0x112c23c86891052) (w 0x174404b871b0a1e 0x78a04bc4010556 0x34c12683a59276 0x27c07b833b051e))) (q (q (w 0x1eac20082ab0ba2 0x13fc406433b8e62 0x65c0e781d30eaa 0x1e0416782c50b57) (w 0x1ef404b874f0676 0x5e40b68387012f 0x1aa2111c13d0446 0x1eca19dc52b1bd2)) (q (w 0x31e43aa42238446 0x2bec1c3c203005e 0xfec3b688cf0e2b 0x20be2e9858d0b16) (w 0xfec2c787150ed9 0x192c345834308f2 0x14f42d886c90d8e 0x19b238ac5d3105e)))) (q (q (q (w 0x1ec1e880e90c02 0xd8c03c8a0c905f 0x22fc300861b01d2 0xffc1c8800d0cb2) (w 0x944178ba507d6 0x1db404f8afb144a 0x1c542238443087a 0x2252300c621114e)) (q (w 0x225636a87730752 0x1b8423383890db9 0x11f444a8afb00ae 0x1db41568d7c80af) (w 0x14f42d7889583ca 0x15c1fd83ff0b1a 0xd0c0db8715087a 0x180432186850d82))) (q (q (w 0x174c13646018ba6 0x2074342860b0d86 0x16bc0f28d7c84db 0xfa41b28b0103cb) (w 0x27c221844708fa 0x163429e81e4923b 0x247449ac3fb07fe 0x6dc136876d055a)) (q (w 0x228432186850686 0x182c306881d0d86 0x18062b785d30c02 0x9400683cd0ea5) (w 0x2bec5128ba507d2 0x36453876d013e 0x190c34280570685 0x1e4295400d801a))))) (q (q (q (q (w 0x19342ff80e9079a 0x1db457d8a25004a 0x6dc44a40578d96 0x190c36083430b5e) (w 0xffc2c6853d00ae 0x110c21e800d07f6 0x18042e98715088e 0x442548362801b)) (q (w 0x149445f82930c36 0xfa41c2836503ca 0x110c223847d174a 0x6dc1568935013e) (w 0x190c34283430eda 0x9b436185e71142 0x34305860d103a 0x1d4a006c5d30c02))) (q (q (w 0xa3c012800b00f2 0x27c57d8a251ab6 0x188438a843d0eda 0x341a08643103a) (w 0x460ea8754801b 0x6640ff82110ea9 0x189a02bc213005e 0x2ffc3aa40e980f2)) (q (w 0xe423386e083cb 0xf360f281ff806a 0x352a223c4c70a3d 0x1d542ffc91b161a) (w 0x34300c1cf03a6 0x5e407a85d305d2 0xac089400d827a 0xc7444ac0850c4f)))) (q (q (q (w 0x88c0bc800d032a 0x108c221882e801b 0x941f384790a46 0x163c51283fb0aaa) (w 0x17ac33a868b0b16 0xa3c5d88631070e 0xe1e04f85d3067e 0x131c42981d51035)) (q (w 0x108e2e9858f1632 0x2dca313c0c50c4d 0x108c40e882f87f6 0x189c211491d95f6) (w 0x22541118179032e 0x174c30082fd02f2 0x2c3a006c00d0446 0x174429d460183aa))) (q (q (w 0xebc32c46278ba6 0x11ec44ac3ff07fa 0x11f41d88d6e926b 0x14ec3dd495588f2) (w 0x10f421383c9141b 0x34c2e985d110fa 0x34c512860b11ae 0x11ec1bd85ac90fb)) (q (w 0xffc1fe8d6f0cb2 0x21f617c887c9633 0x88615882210689 0x8842f28b1912a9) (w 0x142c5394b1f8dc2 0xffc1fe850b89a6 0x11e423d85ad06ea 0x2a5458f843d13ee)))))))) (q (q (q (q (q (q (q (w 0x2c7e12d8626952b 0x29ca43ec13d10f9 0x16b41e38b2f89a6 0x235c36189f7084e) (w 0x182c1d783b10766 0x2d0621e811b154e 0x46c5a0830b04d9 0x21f43b64b41887a)) (q (w 0x13fc3aa400d801a 0x594006873a90fb 0x27c5008a24801b 0xf245808a949403) (w 0x190c342842704e2 0x20741d788d70d86 0x27c5128aa70c16 0x9c621e83fd07fe))) (q (q (w 0x356c1a282011779 0x183440e85e70c86 0x34c54ac76d144a 0x27c2ec4b4d827a) (w 0xbf41a0876d0c86 0x44c0f781968bb3 0x11e2089c24d0bb2 0x17cc21e8045126a)) (q (w 0x8142f185db0ea6 0xba454a8079004a 0x2c1a086490d16 0x1d4c21084710702) (w 0x2c512802500f2 0x20743108afb1ab6 0x17641a0876d0c86 0x2d3408982fb05fa)))) (q (q (q (w 0x174409e82e907c2 0xb84061873b01ea 0x88c00682ab05b2 0x2bdc1b1400b82ca) (w 0x2e00587be801b 0xffc1d78b011681 0x11ec1e383c907c6 0x1a14183842708f2)) (q (w 0x182c40e826d11ae 0x2d02012c43d0ade 0x163436d88830a7a 0xbe4152808d0182) (w 0x5e409e82e901a6 0x318a022c5d305a6 0x31415381c30a86 0xb4c2c6858b0182))) (q (q (w 0x2d2203ccd270ba6 0xc7419080c1116e 0x1e417d82a50546 0x88c16985d1008a) (w 0x59439d800b0ba6 0x11601a886c8017 0x1c52005c00b0f7d 0xc3438e407984da)) (q (w 0x316225871c8187 0xe8c2c68a73146d 0xffc1fe84f709fa 0xc2c23c871f07f6) (w 0x9b43618685061a 0x2894553860b103a 0x1db4089c5d3013e 0x4f40788467018a))))) (q (q (q (q (w 0x49c00580d30446 0x1d9c0ea880c8747 0x176646d858e8a87 0x150e27e85050a85) (w 0x29f21d1c3a30f7d 0x207433c811b07c6 0x1dcc5a589cb0c86 0x134c30a43e38e2e)) (q (w 0x356c13981b30a1a 0xc1c1ff89f706ea 0xd0423c87230616 0x190c34289cb068a) (w 0x207446b86c30bce 0x2894553860b0c1a 0x6ce49183e3013e 0x190c4e588dd0e45))) (q (q (w 0x2894305881d11ae 0x6ce49183e30366 0x207432189cb0e39 0x1436069876d144a) (w 0x6744098a7f1009 0x73c0f887550436 0x190c6ad83450426 0x2894306881d0bce)) (q (w 0xb842868781032e 0x4f41d182ab05b2 0x1cec00580d30446 0x179458c43a3824e) (w 0x182c361826d0616 0x11e41fd858d0a7a 0x14362e9881d0d0a 0x28940d982b1055a)))) (q (q (q (w 0xa3a0d9c9230ade 0x183428685e70562 0x73c43e87288bb7 0x174455445f383a6) (w 0xab42ee47158ba6 0x163429e89370562 0x56c01f83fb0bae 0x56e0f081cf0eaa)) (q (w 0x354136807915f6 0x174c38e830d01ae 0x6cc491871503c3 0x2c6415889e68bbb) (w 0x1a2c360828f0b62 0x1aa435386cb0c66 0x271c0f147158a56 0x163429e8715049a))) (q (q (w 0x1c8c1e4867307f6 0x1c562e985d10e5a 0x9b457d85d302b5 0x15c50e415b861a) (w 0xfec23c88cf0d1e 0x174c126827b0b1a 0xa4c5328ba4938f 0x15c31988a70d86)) (q (w 0x233c34786850d0e 0xa0c2c683fb08f2 0x56c03c89c705f6 0x36c13687eb15f6) (w 0x1c5418680d701aa 0x177404f85d30ba2 0x2f4a0d9c9230366 0x78408945dd8086)))))) (q (q (q (q (q (w 0x1c562e8843283c3 0xf601e80410ea5 0x2e92020c26103c5 0x11e403d8685114e) (w 0x163457d83fb007a 0x174c126827b0bb6 0x28e201ec267013e 0x2bec1c4839107f6)) (q (w 0xbf4141826d0b1a 0x1c7c020803d05f6 0x27c2e985d105d2 0x14946ea403d8226) (w 0xa4c1f385b103aa 0x18cc45386c30eaa 0x1a14343820300ae 0xfec23c88cf0d1e))) (q (q (w 0x271c17d82830b1a 0x9b457d815b00f2 0xf418680d701aa 0x27c2e985d10226) (w 0x14140088728807b 0x1c540d9404189fa 0x88c00583a3027a 0x17cc0cb40578eda)) (q (w 0xa3c31086431396 0x1db403cc24d013e 0xaac16c82e103c6 0x2c111813d00ae) (w 0x6940cb40578746 0x106020871e81af 0x2cea089c71308de 0x162c2c7853d07f6)))) (q (q (q (w 0x19143e5415b8ba6 0x176e28184f90f8e 0x316c0ea815b0dcd 0x14143aa81cf032e) (w 0x4b423787ad09fa 0x1d222f9c30d0316 0x140c27c87450c8a 0x272e0b6873a938f)) (q (w 0x176a2f9c1130be6 0x13043e345db8a0a 0x1f2427984fb0f96 0x1d5436e815b03aa) (w 0x1ff20adc30d0bb6 0x162c0ea88070982 0x1ff251bc5d304f6 0x75414188071982))) (q (q (w 0x13dc27e8a3705f6 0x176c3aa815b0a02 0x174409e818b08de 0x17cc4e5830d0ba6) (w 0x11a439141138226 0x44c111415b8e26 0x44e02b83a30016 0x1c7c0cb850517a5)) (q (w 0xc342ed8bbc8747 0x4f40c5846f0746 0x44c16c82e11396 0x44e02b800b0446) (w 0x56e5e7844b02b5 0x15e00580570226 0x44e0fc81f314fd 0xe8e3e884670fdd))))) (q (q (q (q (w 0x2ec450085dd01b6 0x17ce4dc8afa8bbb 0x2c5a02bc0570f7d 0xfec33e858d0d4a) (w 0x272e1e489f9084e 0x174c169826d13f9 0x1c74186844b01a6 0x27f609e81270e76)) (q (w 0x318c02e80c10845 0x1761698755039e 0xb4c51bcd270b19 0x2ddc3d84a658ba6) (w 0x29941fd88cf0406 0x248c136805d027a 0x29ce09e82d308ce 0xa9414180c10b19))) (q (q (w 0x174c2e881e305f6 0x29cc4e34a9585a6 0x248c54a813d00ba 0x30c38e846f08ce) (w 0x2e1c3da405d93fa 0x1eb453285010182 0xb4c09e85db0eaa 0x2a5402e80c3018a)) (q (w 0x272a02ec7bf13fa 0x15a061c5d301b6 0x2e111800b00ba 0x15e0ea85030ea9) (w 0x2bea02ecabf0b19 0xea401b847b1066 0x24040ea87a2818b 0x222a111c79b09fa)))) (q (q (q (w 0xf1c1ba81b507fe 0xa4c23c8311061e 0x1a141368a7d0852 0x207415588d70bce) (w 0x2a9c500860b0c1a 0x27c22580db0d7e 0x1e742338222836b 0x4f412681b50447)) (q (w 0x142a0dac7ab0e36 0x1e9c1398a9f03d2 0xf1c1e4837507fe 0x1a1453e842908f2) (w 0x182c40e88d70d86 0x174406d86bf154e 0x88c04f844b0ba6 0x1c6c2b7813d036a))) (q (q (w 0x6d60b687390f56 0x112005c00b0f31 0x2c3d940458432 0x1fc44f087f48017) (w 0x14ac28184f90a7a 0x93412e87f70792 0x14143e242238d52 0x88c3f18467061f)) (q (w 0x88e10c80351bd2 0x1db437480351239 0xd440f58197047e 0xc4627c82df05e6) (w 0x19cc400450b84b6 0x16344f083fb0fca 0x64c0ca827b048e 0x174c179831106a2))))))) (q (q (q (q (q (q (w 0xc463aa850305be 0x1c5c3b980c30ef9 0x9342858311013e 0x204a188c75505be) (w 0xc42285c805161a 0x20bc56443119246 0x112c57d84c1103a 0x1c7c3b787c70f96)) (q (w 0x174c282850309f2 0x108423381ff1bbe 0xc463aa83110bb7 0x234c42982090969) (w 0x174c17981d506a2 0x5bc18882df1117 0xc4609e817b0306 0x1c7c27e81d50e51))) (q (q (w 0x5bc188873a938f 0x7fc20085f28623 0x26e435f49cb8fda 0x204439589fd8802) (w 0x29ce6e4847894cb 0x1b3a554c81d0d0a 0x2afe35f8afb006a 0x2aa649189cb1552)) (q (w 0x1dcc23c883316ed 0x2bde4598717136e 0x248c1f087551552 0x18c43458a729553) (w 0x27c44582ab051e 0x5ec491824d027a 0x5ec09e8aa90eda 0x222e188816f0306)))) (q (q (q (w 0x1b74342844b10b5 0x141440e871f0fa2 0x2aa601c8ded15f6 0x11e4580c4010dd9) (w 0x13cc3e54b1790b6 0x8cc1e68b1989fa 0xa4c01781990422 0x1a3c422863315f6)) (q (w 0x2c425a0c09f027a 0x2c425a5c72f1906 0x2d2c22588191902 0x2d046f04b11962e) (w 0x119c55487551622 0x5ec09e888b0842 0xc44126816f0306 0x2b22188c16f0e76))) (q (q (w 0x1fa423c84c107f6 0x140c27c86850fca 0x174c0ff8afb103a 0x9b417e869e9117) (w 0x236c58bc5d105be 0x140c27c83fb1592 0x2afc40e868508f2 0x222e3aa85d31116)) (q (w 0x26dc3b98b1716ed 0x248c44587170f02 0x214a2edc7550bb6 0x33841088b0f034a) (w 0x34c17d81d50696 0x2c5c57d8a25005e 0x5bc0bd85d1027a 0x147c2638ce09117))))) (q (q (q (q (w 0xecc40988df11a6 0x1fbc06d8aa70742 0x27c44587310dde 0xb7c0c1817b027a) (w 0x176c491876d03fa 0x5ec0c1816f0622 0x2f34373488b827a 0x11ec46981d51632)) (q (w 0x2074136868505fa 0x33845878b18936f 0xbec0ea83cd0696 0x4f457d8a2501a6) (w 0x2c5e0b781830ba2 0x26dc3428c8108f5 0x13043bd49b7903a 0x2c5c3b64b418eee))) (q (q (w 0xb7c0c1813d136e 0x150e2a187d0936f 0x119c4db89c70896 0x4f42ed888b0842) (w 0xc440b7818302f6 0x20522edc16f0e76 0x1cbc53e83c90a76 0x1a1423c84011032)) (q (w 0x2afc305881d11ae 0xf844918af71396 0x222e3aa85d30ba2 0x1d5444584671551) (w 0x16c42a083d09117 0xbec33682fd14d2 0xcc06980d51a26 0x1b0c57d8a2507ce)))) (q (q (q (w 0x1a143438845114e 0x1b8420084790d1e 0x27c2e887ed0e46 0x2a7c0f48b2e81ab) (w 0x27dc1e4881504e6 0x36c53e8d73075e 0xffc1fe872f0dda 0x1a1423d84790802)) (q (w 0x182c40e88d70d86 0x1cb2139c5d30ba2 0xbec33983150aae 0x289439780d30802) (w 0x27c06a82730d7e 0x3562e985d1027a 0x7a426983770c29 0x16c413781bb080a))) (q (q (w 0x12f42bb85730b5a 0x1b0c41483c713ee 0x1a1c34489f90cf2 0x1dcc23c80db0d0a) (w 0x35445987170efe 0x174c2e8813d07c2 0x27f43f740d59246 0x35440c87310f02)) (q (w 0x1eb206ac13d1246 0x2bec1e681bb89fa 0x1a3c4228de1027a 0x35421084671622) (w 0x176c39d813d1116 0x5bc0c1817b0622 0x1b741d386e881ab 0x8fc2234311979a)))))) (q (q (q (q (q (w 0x338c2638c6286ef 0x203a202cac9079b 0x292a061c72b0186 0x232463144bd9a4e) (w 0x1554153858b0386 0x97412b84bd0182 0xbea25ec5d30596 0x2b240e180f117f6)) (q (w 0xa9415188c90182 0xb2c0b7817b0ba2 0x35425e85418ba6 0xc441fd8404897b) (w 0xa9a202c47b08f2 0x162c06085db8386 0xbf42d8853d1496 0x17444648c63167a))) (q (q (w 0x28542e982cb02de 0x1a3c34388450d86 0xb2c0c1813d080a 0x1caa202c4670ba6) (w 0x14143aa461589ee 0x101422580408cdb 0x119c2a1846702f6 0x65c62f87548083)) (q (w 0x2b240e187ad0a0a 0xa9415188c90182 0xb2c25e84670082 0x10600585d301aa) (w 0x46c004803111e1 0x29f43408845023a 0x1fb432c80db0792 0x10041fe872f102a)))) (q (q (q (w 0x11ec23c83af0762 0x341c48b81968013 0x101601780350eaa 0x206c17e863d13a9) (w 0x6f40e181a306a2 0xa9c4648c631a5e 0x1b0c202811f011a 0x243478687108a)) (q (w 0x2612e82570ba6 0x100425ec0db1771 0x1bb436786e10dd6 0x97449180090c7b) (w 0x141428187c68013 0x34bc0d187551117 0x23415388c918c6 0x95c2e98405023e))) (q (q (w 0x1b94433875491e3 0x100428085050ae6 0x23c437686dd17d6 0x1a3c34488451052) (w 0x174c00484671622 0x12f43f7400984ba 0x12f640b87311246 0x100425e84670a85)) (q (w 0x2612e80091032 0x1fb406d82730235 0x18f2139c4010e5e 0xbec18a8a9b080a) (w 0x211408f811b01a6 0x174413984790d1e 0x248c2e982a5011a 0x317c0cb42738012))))) (q (q (q (q (w 0xe43aa8917080b 0x1a3c422811f005e 0x23446482a31622 0x26ea25ec5d3054a) (w 0x1fbc200854381b6 0x248c13987311032 0xa9404684bd08ce 0x5ec09e80410012)) (q (w 0x174c165816f0306 0x5bc39d800b01aa 0x1004408400b8016 0x10623d84790766) (w 0x9ce15181a30809 0x1eca202c5d30969 0x174c2ff400b8016 0x73c433c1d30eaa))) (q (q (w 0x247648e876c91e3 0x2a243a949b7806a 0x28945d2838700f6 0x229c34788450eda) (w 0x16c41fd84790d0a 0x14f423c86870d86 0x316c2c7858b07f6 0x174c01780330062)) (q (w 0x65c4db8755123a 0x23c412682e904b6 0xfec2f9876c870f 0x65c13d858d0be7) (w 0x1d4e2e98035136e 0xc403d84a91539 0xa4c5d283e90066 0x229c1108afb144a)))) (q (q (w 0x1a1432588450c66 0x1db423c809f0d1e 0xe1c3a9805d07f6 0x10dc478824d0ba6) (w 0x1e643df86db01ea 0x176005818b027a 0xebc327407b9536 0x9c423d80e3070f)) (q (w 0x1f3c23387ed1512 0x67c20083ff07fa 0xcc0188a810426 0x10dc062818b005e) (w 0x18c13d0016 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,23021416385296395645206642825366894645038090477584),(4,1544941101288227416405494353567172964182346525940490960927),(5,623989487873968829390566662231),(6,30830707804499984368852998),(7,12656157501753158984043437145156917357425579253498357001486353),(8,15772114990),(10,693282995252667918627511648273),(17,37782510797047329315872797),(18,26218462365962734230781268688532797997555550208017),(19,19109802627395240610011181250073182240),(24,466929796782799539211298905043661954013561575537836951219111597691988440579710991),(28,927828394320977935),(30,56998293876483102242789396665786717942202779486193072693037301929613828816927),(32,871584749912597875665628561425),(34,19647258389713345988182033),(38,13892968607),(43,15772115047),(45,390660275879453973731857242031436790374414),(46,12656163631735322447598870578524795544958680444298132594548767),(47,114910240563337),(56,309514329630138465305336471574),(58,32039633624114613744893962),(59,71948988704817431154978824181325635598),(60,2085364709111680576203263823991715307404394527),(61,12656126851842341666266269978196143937538273594559200188096543),(63,69289822828910869351608530264234631194),(64,703177750965524787600633831443),(75,188591443028348073125532825452139253000745942560464928),(90,381162111102365693441758055586132855504904),(97,186346028628699767412965693059247229293519795279626271),(98,240188176125304193236190093329),(100,6973684499365963677840),(106,41875225679155663062622922266316120151),(107,1040430481714544807),(110,1139545961427378383),(116,34456525915544701768908806),(119,1126021967331680415),(123,51675705947773902220299130318660821021),(125,188589159075178818090618096295522264034984221305479200),(132,14832607381),(134,8117288054694580748432),(137,1121528813870096557),(138,66497856865312223794495628),(154,8191178615430451511449),(155,8191142586633432547473),(173,76170554586208780323364894),(186,8892344075504718176401),(198,596754805312387332284288794768),(199,222104838832168),(215,128108541165735),(217,849340763923871857588026281072307934234207795537195685149243185823775),(218,23021427534302714582874364431750826938196971487287),(220,122609975640142),(221,1687659),(240,12505353797077304499290159431943484615195739950748253949263903),(241,623989184498667170528427737242),(242,12550225966),(255,67403444263210696227151887),(262,100067437764751),(270,8855301942176215605295),(271,1393928619588262500154431594017289505951850510),(272,11806208971389213605905),(273,186344384249752435299383593014979535517084871058251793),(290,864788446912512144),(292,1080969475564880016),(293,76171514222288910711308504),(297,36272091640008663909163026),(298,167637071892312681601956835211826327796677813867905040),(303,1126035163081818294),(310,5821668117791996939387748397580320),(312,163140121661021964807507684806060692587175391348867089),(313,609124836899114547624117919916),(326,11437499272096421175334),(330,1116998273120755879),(340,9076888057641786720406),(343,8855441553762516942926),(347,23021137582418458063300927204140927319380278378513),(352,2332704912893443004169322554933273),(391,123159127523375),(392,1080977169931051089),(413,2486783567866661738835309677385295593002491918),(419,1139548710609158337),(422,139104932995265),(428,1121528814004191399),(429,220457719136328),(436,1085473625216540847),(437,1139547611097211064),(438,27506272503543844001349638),(441,9335178535360066453677),(443,1121528812326625449),(446,9335137998015349260457),(447,1121502422503948460),(451,240185758052272489553962549254),(459,123708950962321),(461,72846082666500565433180175),(465,1135029709966098510),(466,5111786257544562472486884934385818),(469,8265069165717538734161),(486,75264524651099022729601203),(493,1121529914053189863),(494,29319698112917294823948302),(495,126458199416918),(497,2431028978125437824821774765129465178603380762),(498,12618090910408166268998),(505,9076798002144061350041),(507,9187586557925647900822),(514,15503974566),(529,75263860491747876784119961),(547,1121528812326486185),(575,2535600817008393658009086796701713),(582,136902151184556),(590,963870386016215063),(591,3911169165215450349574),(595,8892371088853192482961),(604,13872496542763753201752),(605,1013416031379914905),(606,12656157501003317311390723365951400397821112056311497615474719),(613,9150670554527931170984),(618,69293514628534381390676508779802746962),(623,1013416030842986649),(624,72542670448848202592682128),(630,76473561182725831608721580),(631,623996742093032377854448730280),(645,9298280544705081901158),(646,3200495894282560330905916624849151966822334496),(647,343045836447628069164504379083683038494752),(656,596758433233548811791408177292),(659,940939013525403965817992208413),(665,188589159075178818589180031523195880814667242198802449),(672,5050872178460365669648960066953369),(673,240188176272918665578061996054),(674,15705161775),(675,7626493056676983223126425174900808),(683,76171551124786456609325234),(702,1139516820946329760),(703,123159933321309),(706,1139544861982597307),(707,85771571437601),(725,1135009922515533948),(730,1121502422503882920),(732,9150620988537844391975),(733,136355146301487),(737,684626314707345437),(738,9335178535360402374876),(747,213856219643910),(748,623997044508873632163287662694),(749,9076847524145628782742),(750,2810197457960365558312176046247343679969943581),(751,34456525915544702910005266),(752,2810231492178969154982879280547275935763406935),(753,224851335921670),(754,224853617901608),(755,3449143),(756,3481903),(757,3514655),(758,3547451),(759,13651153631026661179442),(761,537320986753730234229943689230),(762,3481873),(764,3350805),(765,3449113),(766,3547417),(767,1121531562850369583),(768,76171514199740671709274281),(769,3416349),(770,12765583798204147130397),(771,3547421),(772,3121439),(776,9187586568370538348697),(777,1950141653927059470),(778,131951864963100),(779,220455571390504),(780,216059672625224),(781,3187015),(782,139104530186423),(784,3383607),(785,3547439),(787,16309280946),(788,869298093920878737),(789,2892087),(791,1292586425543950368),(793,3547447),(794,3383611),(795,3416379),(798,337600321554395023874052730658103417364496),(800,129207382008015),(802,5050916748228279694518374927663136),(805,3547457),(806,218258695880776),(808,3318097),(809,222656742391880),(810,8523265060698026549423),(811,3210003717240777842713),(812,224306009833544),(813,3579064710499651502097),(816,12618009843415447429145),(817,123623216985036756825120782),(819,3579060201952221806617),(820,3187027),(822,1425487),(823,2810177),(825,284755528881373903497283764246),(826,3514711),(828,3383643),(829,2842911),(831,3514715),(833,11585118278274758623261),(837,3514721),(838,86441553801713006451875865),(840,2089306092920087586909012038434833),(844,7895909072372517560347),(846,11806208973589243494429),(847,75565907353110007013163164),(848,13688047119174080364604),(849,3416435),(850,3449203),(853,869291496448450713),(854,37783211917454912755327005),(855,623980117333645621125818089628),(858,36574286124867380446691360),(859,4464634531228745654297),(862,47524931439049976576425475449230188573),(863,86441553801710807428620317),(865,3416445),(866,247751486005619921373756998530815993577503),(869,3383667),(873,15436726385),(896,711654509138894875),(906,122610312241306),(1037,16108011694),(1038,3383583),(1039,2629919),(1040,1445673074652561430),(1041,74961665682618988334882871),(1042,9150666047626010296409),(1043,19647110820264355939139598),(1044,3449209),(1045,3088705),(1046,1544752266454679566),(1047,1855602349998571552),(1048,12986944725439260139551),(1049,2892063),(1050,1589788262728384526),(1051,3088695),(1052,240188176162094098593387642902),(1053,1589839391898198045),(1054,8855473062466563088465),(1055,1107986123713880115),(1056,136355952591079),(1057,1589837196700614712),(1058,3547423),(1059,9076892561791169773625),(1060,11806425149669892284448),(1061,8855419025868775497821),(1062,792347517355601883927392223264),(1063,1107986675685277719),(1064,12987016787981636935697),(1065,16108044518),(1066,10551947470165694996494),(1067,86441775180659589822799886),(1068,1008911880251637793),(1069,871584748658219278653379051537),(1070,138555110105273),(1071,139105000128685),(1072,4611978784841981493274),(1073,1013416029701980302),(1074,1139543212648366288),(1075,1121518915312533677),(1076,139104933011634),(1077,139105000104171),(1078,19647258394216945615552526),(1079,869296444452176025),(1080,3121505),(1081,9298010295746184970396),(1082,1445708812606111776),(1083,1085473625417785504),(1084,1139516821281800360),(1085,2892123),(1086,1425515),(1087,2842939),(1088,2580767),(1089,86322065391674),(1090,869298093786661009),(1091,9298010295745849467036),(1092,76169447916704787734986908),(1093,15436726319),(1094,9335178522163108225184),(1095,106115288629401),(1096,133605361385687),(1097,36574286156372784414244886),(1098,15052980062244955627537),(1099,2629943),(1100,968375087236792470),(1101,567643165294171455864021997211713983176735),(1102,2810167),(1103,1292563883072208918),(1104,3449175),(1105,2810143),(1106,26599578080272879938953242),(1107,3383639),(1108,3088727),(1109,185596002974758954964193772508095865057446668974301198),(1110,10588949044705714552854),(1111,869298093920985248),(1112,1139516820342284448),(1113,9150593984536427307062),(1114,2892119),(1115,128105185640615),(1116,869298644482203801),(1117,106114953126063),(1118,14899863567),(1119,213310893555784),(1120,9334921794992907550880),(1121,131955221053470),(1122,1621353595046060072),(1123,1139547611231617208),(1124,106115422945453),(1125,9187573042176412975271),(1126,9335178507319298637978),(1127,29319845722916825407553568),(1128,102815008776282),(1129,1085473625686343855),(1130,137455464095951),(1131,3416411),(1132,2842967),(1133,9298280537558256320614),(1134,12765664863547799822362),(1135,9298028305192797995054),(1136,9187528005075795230806),(1137,132506654793897),(1138,1108018014987870377),(1139,136904835448911),(1140,128105185681580),(1141,1121520015226888345),(1142,1085473625686253728),(1143,1139543209829310624),(1145,26599578080260235488075790),(1146,1966310),(1147,131957100101662),(1148,126457662914590),(1149,8929260079443331440723),(1150,128656686170142),(1151,8929061886975671803965),(1152,113262583988288),(1153,132505111232685),(1154,1121524414145609758),(1155,122060220588182),(1156,126458200178774),(1157,12013764757),(1158,8265123215508995563547),(1159,1085481871218122919),(1160,9150670557827942449320),(1161,128656686448704),(1162,138005152481459),(1163,869295345141883022),(1164,8486340030308973068315),(1165,16108044462),(1167,128657893621807),(1168,128657894260832),(1169,1135030266030686301),(1170,1414199006430732314),(1171,1116994424628682904),(1172,11806208971939372072977),(1173,135804183306390),(1174,76171219020335034714685615),(1175,9298244509318241452204),(1176,106115489964192),(1177,1116998273120780461),(1178,1010265461108079122084536778769),(1179,37783211921949166198521888),(1180,157783945601050),(1181,1126002723596443802),(1182,3121529),(1183,995415377369866427),(1184,1393961287692489046632079375414234147526533137),(1185,13872496542762679066649),(1186,1126002723126460477),(1187,113811198697502),(1188,9150639008432972570679),(1189,138555110080629),(1190,16577650802),(1191,135797337145398),(1192,4464580488031405129753),(1193,1053944579131490446),(1194,123323420671523352985468945),(1195,1116976274834137143),(1196,5111763965556690314089785361506460),(1197,76171218835662161023672476),(1198,16577683610),(1199,137454725578926),(1200,3121467),(1201,14020088509751603503133),(1202,8892393616199191494800),(1203,96718529974000387191210001),(1204,1589837195895308344),(1205,1139548159443116093),(1206,1139543212648267957),(1207,7084261359569871495198),(1208,136352327213111),(1209,9335169529810549293230),(1210,1139548157295632477),(1211,1139548160517701813),(1212,9335178537559559864540),(1213,11585073225236054728730),(1214,1085473625686335657),(1215,238048294428722),(1216,15503007783),(1217,34457559077345613054541842),(1218,9298248997517256466510),(1219,1693481561116835896),(1220,9335178535359059861691),(1221,1080959577744744497),(1222,3394610777814605455386),(1223,37783101309053561691414554),(1224,9150449786876590481433),(1225,133605361377434),(1226,7084401006900703273116),(1227,9298280544713001730264),(1228,13872496542762007986201),(1229,9187586552975295127721),(1230,138554573152475),(1231,132506252460239),(1232,15839617211),(1233,135255433855150),(1234,126456253759655),(1235,106115020226720),(1236,74960522106096258303393944),(1237,1121531562246783191),(1238,74357424237336549335089320),(1239,1139548160517701693),(1240,8043744272225300602907),(1241,12987016787981636993041),(1242,1121531563521802409),(1244,1292586425544015904),(1246,10551929440923711389721),(1247,1126035163081826487),(1248,16308986039),(1249,27808651491856696322809878),(1250,135255433863343),(1252,16926990841650492131688462),(1254,9224358428539813773471),(1255,1693488158186733656),(1256,1693488165703065688),(1257,8228067599425534058550),(1258,1085497268139204777),(1259,16175079631),(1260,1121528813870252208),(1261,10551947470165694996502),(1262,869298094524833945),(1263,27506272503542194532073478),(1264,1121530463808970936),(1265,104576031414278396255133725),(1266,1292586425275514912),(1267,1842040971433844776),(1268,10551803340134145040406),(1269,869289846577012881),(1270,133605562474679),(1271,5756068777307792465944),(1272,1139544862452711644),(1273,62870636630567371377090700),(1274,127008023109782),(1275,12765709902292852490266),(1276,29319845736440270149648410),(1277,8191070525190499868814),(1279,1544765462205054998),(1280,26296202859679909463449626),(1281,284753715345052483775252078606),(1282,29319698112917294823981078),(1283,12987052816778924392473),(1284,126455716888743),(1285,1139516820946149533),(1286,137455463710834),(1287,869297544769020057),(1288,1139516820946133145),(1289,70124486732194071539024016),(1291,14899863633),(1292,104576695564619044209549341),(1293,1013416031648391321),(1294,1950088878576943126),(1295,135254830145625),(1296,29319845686869884500393998),(1297,1585386372356341792),(1298,10551929453568162258970),(1299,136904701575337),(1300,136904701305001),(1301,1126036812349235381),(1302,1121530463808970968),(1303,1139547611231781084),(1304,1414180314733232159),(1305,1855536378965262368),(1306,131957033582759),(1307,623997044508873633816582217907),(1308,29319845722928921377816598),(1309,1135044561695850739),(1310,36574286156395326617550880),(1311,106114683740217),(1312,9224241334399142174874),(1313,132506990280809),(1314,1121528814205984976),(1315,36574286084320138514137113),(1316,10551893412126692425745),(1317,1121530462130938039),(1318,14430109903),(1319,596758433233301074223644999712),(1320,15101198543),(1321,10551947485558790660121),(1322,1139540462862344379),(1323,23021416383930115216143314376553875321808570548241),(1324,9076626847213796335785),(1325,37783212025546253091168285),(1326,2535600816705940878192147867844633),(1327,1292583676697788442),(1328,114856845130878787506634812),(1329,1085496716772778157),(1330,337599987989777729290160972541189662441503),(1331,12654610566797003505678),(1332,14020088512500852293692),(1333,198467486580808),(1334,36573216146123571549315086),(1335,6957492967278382196123699555794976),(1336,137454457438391),(1337,12987624773931600896032),(1338,33853944816845430664527933),(1339,10551929440373620023313),(1340,1085473625619144864),(1341,1085496718383251629),(1342,12765709898993713274909),(1343,1121528814205984944),(1345,1135043462049980639),(1346,869298094457725081),(1347,931039717331005828323848421448),(1349,1085473625686147217),(1350,1135043461848588519),(1351,9335178536460114911413),(1352,9076838516946374041750),(1353,16309354727),(1354,343046002601127543791068202895918324990105),(1355,1715924790516842528),(1356,37783211944482009621430304),(1359,1032517559704625620428763398204),(1360,76473782516607279164670106),(1361,9224358428539813773469),(1362,132506990739537),(1363,29319845686869884500394006),(1365,137455262818526),(1366,138554573152443),(1367,1094477526137757862),(1368,65288783471745004876275848),(1369,1085473625417711761),(1370,1121502422705299632),(1371,37782916796576830268604448),(1372,1085497266528592017),(1373,10551749296938616569873),(1374,137455665471710),(1375,5801155427461321985286155127750687),(1376,1121502421899804825),(1377,9298280542513911357656),(1378,1139548160517701805),(1379,139103993299117),(1380,9187586561773535764633),(1381,11806479192865622130720),(1382,1824007878944710662),(1383,1139547610493149365),(1384,1139539913106481325),(1385,1139547609687875765),(1386,9224214310602556022938),(1387,134706416558269),(1388,9335178530961013186717),(1389,1139539913106366621),(1390,1121523315305275561),(1391,9187586561773535633577),(1392,134706416238771),(1393,135255702618299),(1394,309514329630174497402702397472),(1395,132506721845329),(1396,132506990280785),(1397,10551785325185745502233),(1398,9335178535360469106861),(1399,869297544769175725),(1400,73450729886136926427529384),(1401,932332544577454225),(1402,76473745663680668939780273),(1403,22655773358853015157723951698907151598095811477535),(1404,93696068076206599713513494),(1405,10551929453568162258958),(1406,869298094524833937),(1407,1121502422705299616),(1408,9150233632238566301712),(1409,1085495067505270953),(1410,103916332564659),(1411,869298093987979421),(1412,1085497268072095913),(1413,15772115053),(1414,136905708413159),(1415,9298280541963685331113),(1416,7140032177226189398194071995605024),(1417,16712081639),(1418,6862891406993494630427),(1420,16107815019),(1421,100067437822119),(1422,12618090910408166268950),(1423,133605629583541),(1424,34760011924705551143452694),(1425,190769294434330),(1426,10551929440923711381518),(1427,9335174032858675609781),(1428,16926990841650492131713038),(1429,9335178534809304006837),(1430,9187586561773535764649),(1432,1080961229026295952),(1433,76171514222288910174060724),(1434,76171514204269010885206196),(1435,135256239595742),(1436,74357866968202067710476454),(1437,37783211944479808718872593),(1439,8191178615430451503246),(1440,9187527987483609186358),(1441,1126035163081842869),(1442,133606435250398),(1443,12765561280206010277917),(1444,1121523865061097655),(1447,14698545359),(1448,9150404751430072582169),(1449,8855256846250518388753),(1450,869290946491195534),(1451,14020088505352482938909),(1452,29319808829438021958082586),(1453,9335178535359059763379),(1454,12987070831177367224400),(1455,1139544862318485724),(1456,135255836942558),(1457,871586261439433328551722156064),(1458,29319845736440270149992480),(1459,869287647553724561),(1460,869298094323531929),(1461,106115020071065),(1462,869295895300276381),(1463,11584965138844997795871),(1464,869295894964723857),(1466,1414199008578461725),(1467,10551947455322220896270),(1468,5829873742162616893457),(1469,16510672935),(1470,74357460847045685239275542),(1471,9150670557827942441133),(1472,15704998057),(1473,135255702618331),(1474,1896081971361939512),(1475,1040432681274695830),(1476,1126035159256580210),(1477,75264709168105197135134888),(1478,1094495120404201654),(1479,74357867166361550826356886),(1480,139104731619550),(1481,76473782561663619087958172),(1482,111829918476942290041921591),(1483,1085473625619234989),(1484,13872514559911175979064),(1485,1139548161390330099),(1486,1697925786780926012),(1488,16980582643),(1489,1108017465366216870),(1490,12617969311018801094687),(1491,106114214731921),(1492,8191196629828961018006),(1493,7600896314770914394139),(1494,8855274911783164182555),(1495,12987070831177165439005),(1496,26296202859679909463449614),(1497,136905574211819),(1498,15705022650),(1499,106114684657824),(1500,284755528881373903497283764250),(1501,102816418226344),(1503,9335169527061300076717),(1504,37783396497499936803749944),(1505,623997346814250652544062136503),(1506,37783396492986989851140125),(1507,37783396492986990186684445),(1508,9335169526511208620205),(1509,999920078253678749),(1511,1134992874514653275),(1512,1013397337601654926),(1514,135252212441174),(1515,9150287705671201398812),(1516,9150566928848098377817),(1517,122060220588191),(1518,14429905055),(1519,1139543212648366256),(1520,96217938911248),(1521,12986944725439192760337),(1522,1108007568553730207),(1523,75566792796825545541599386),(1524,1135026963334570077),(1525,9298248963432396005392),(1526,76170628670473785845219484),(1527,1139547611231781052),(1528,12081045672),(1529,12416614577),(1530,75564985015906322005360794),(1531,869297544769216672),(1532,626473226745220408669849903276),(1533,869298644482097320),(1534,138554572759146),(1536,1121502421899878560),(1537,76473782561672416254722220),(1538,76171219011303095710113964),(1539,75264709168105197135134887),(1540,5111783788617652277633343510970535),(1541,12987016787981905813536),(1542,1139516821147680944),(1543,1139547610761617589),(1544,9335174003719671251113),(1545,1121523865061089449),(1546,9335178535360469491900),(1547,12765628834750780792858),(1548,9187564044321261666334),(1549,9335178535359059763357),(1550,136355549880505),(1551,8043492053604476100638),(1552,389298149490736240572179563594347087912966),(1553,1121531562649051305),(1554,1139548160517439581),(1555,9187347846252058771629),(1556,9150422813659485626426),(1557,9113475282316537806894),(1558,136349643120727),(1559,9150404799260976144438),(1560,1121523865061171383),(1561,15101321246),(1562,103915929870504),(1563,1008923974476701785),(1564,1117015863091470423),(1565,1121502422637977753),(1566,869295345208991904),(1567,869295345141883040),(1568,1117015867252736089),(1569,7896134288640320413774),(1570,9076901567341157327014),(1571,122058072834134),(1572,123708011454494),(1573,74356833941526189824000152),(1574,1135011022429913244),(1575,12685050024),(1576,1139516820946280621),(1577,113260301246494),(1578,113261375897630),(1579,1085495067438088337),(1580,75869024256231153060970662),(1581,128104850071694),(1582,15503909030),(1584,74357498204473872100819033),(1585,842273747646120104),(1586,7140022266452615462437028559765536),(1587,11745353806),(1588,139104731513019),(1589,65288783476248604570755208),(1590,16309387499),(1591,15571149015),(1592,100615985487958),(1593,14430101646),(1594,135255702593743),(1595,127008022905006),(1597,74960522106096258035064984),(1598,1139516820879220912),(1599,139104396091578),(1600,9298086833846011830353),(1601,7600761199081552486428),(1602,15705358510),(1603,869298094457921712),(1604,7121289989798959087784),(1605,869296445190406312),(1606,106115288719532),(1607,824257699600760999),(1608,1085496167016906928),(1610,133053592060083),(1611,9298194954321929101383),(1612,57128534202868602909286550),(1613,74962293200719305961242792),(1614,74962293209700666021634215),(1615,75264635363083714307678375),(1616,1139516821281865896),(1617,8265118726757004017815),(1618,864787346393514048),(1619,7084252339176946802713),(1620,9150693078025169600678),(1621,869296445190439072),(1622,999913480378507409),(1623,869298644012302493),(1624,106115557032093),(1625,869293695941542048),(1626,788217355628560400),(1627,309521584070576445756906119185),(1628,309521584070576445756839010321),(1629,133605562736823),(1630,1884267),(1631,869295895300268189),(1633,9187586561771723751605),(1634,9187523484988258820246),(1635,15503646895),(1636,114852565094406981989916701),(1637,9076626847213796335791),(1638,846818694760842776950768074774),(1639,846824135148410040490903928854),(1640,12765628834200420999194),(1641,9298249001915302977622),(1642,1139545961963888818),(1643,869297544836341935),(1644,6973711534159880831126),(1645,1085473625417834669),(1646,72845492303137862524829848),(1647,62871780364736984255660168),(1648,106115557187752),(1649,9187564022332975931565),(1650,1008928926641356951),(1651,623997044508945691410620145844),(1652,15704957102),(1653,9335137998014611202235),(1654,76171551124784803315351730),(1655,968375087236792473),(1657,9335178533709792379053),(1658,137454054768859),(1659,1058466323385245879),(1660,626473226892803397595906343085),(1661,623997346814250652547216195758),(1662,623997044508743027778053873833),(1663,309521584070549423607439925273),(1664,73450729886136926427553966),(1665,133049296560245),(1666,9150666051476381884584),(1667,869297544769167533),(1668,1126020867820052637),(1669,9150675031733708955702),(1670,869298094524981417),(1671,137453652009114),(1672,137455330025687),(1674,7121285486199533084817),(1675,1139544861982556347),(1676,1139540460714811509),(1677,76473708765686720051503284),(1678,103367622207080622914215958),(1679,5132063721132225743661129644015788),(1680,42041866010943438212262158025358778540),(1681,76473561182700542774075564),(1682,1121520016837296279),(1683,1135041808822624435),(1684,5132063721132225743661129644015793),(1685,8523400165938068603055),(1686,137455262425266),(1687,8523238036351483216022),(1688,15503646889),(1689,623997044508990757093707776169),(1690,137455262720215),(1691,137455262687439),(1692,76171514204268461733347497),(1693,8265123242997524987979),(1694,138005421367527),(1695,11437499272096421175318),(1696,1139513522210095258),(1697,133606435176631),(1698,16778739886),(1699,1916975),(1700,139101174472872),(1701,15705358383),(1702,981870484633411611),(1703,86446239585456102966550542),(1704,1139547611365474472),(1705,1917158),(1706,1139547611231748280),(1707,7896044219949998620695),(1708,279803768724178316658479456278),(1709,11437373169657520111647),(1710,869298093987979409),(1711,135254830145559),(1712,11806208974138932191257),(1713,9187586540330844307622),(1714,9187586561223779950761),(1715,623989487689357258621719888020),(1716,19647110815760756311769105),(1717,86441553675605619815735313),(1718,1824026575072108616),(1720,129204697292968),(1721,106390084321065885076029457),(1723,7895909093815544946774),(1724,10551893420373096783898),(1725,9187586568371209437337),(1727,9298262498974652268700),(1728,1135011022429954204),(1729,1418650926796947470),(1730,2213875018267336294414),(1731,73751411801025943633633433),(1732,1139548159443697837),(1733,864795044787683484),(1734,1139543212648267893),(1735,1139547611231649980),(1736,11843327642267988451354),(1737,76473745663671871773016216),(1738,1004420375318806606),(1739,1139533316036722861),(1740,139104933036275),(1741,1085481321462112361),(1742,1085495067438227601),(1743,9187347846801076322464),(1744,14020088509750865256508),(1745,136902151209120),(1746,1823983689688825871),(1747,1139543212648169648),(1748,9335137998014946607249),(1749,7896026205551489368087),(1750,1085495067505336489),(1751,8458383849100293082552430093885500),(1752,132503232192657),(1753,10552217703737335218207),(1754,5111783788617652277633343510962343),(1755,8228189223007846523046),(1756,1139548160517415093),(1757,76473745650164369345388712),(1758,117661569302575),(1759,1107989424464371878),(1760,86441553765684210439553055),(1761,609139646203511338684223185065),(1762,2535541388330389455694742132350993),(1763,616566985941803192001534238888),(1764,136345952133207),(1766,9298248970029465772060),(1767,767595971453391901467280293926),(1768,2810231492178766259066974499008366709997445134),(1769,136355147006072),(1770,133056612122738),(1773,119855156830301),(1775,138552290541615),(1777,8357145076113027251948350610014240),(1778,609123023399700154339734945960),(1780,8782835535256033999974307333398542),(1781,13651113095329869389874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1951303,get4 s1951303 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1951303 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37441ff83fd1155 0x4f40188bb1056a 0x119c339879c8063 0x1ea43cd87a70802) (w 0x37444f389348067 0x207415a82b10d0a 0xd40228afb1762 0x31401980310eaa)) (q (w 0x2c21b813d013e 0x16b426887788063 0x1b2c36181d50a52 0x295c34286870eaa) (w 0x1df44598d0b08f2 0x4f41f0807b0062 0x174005824d086e 0x100415a88388063))) (q (q (w 0x1eac3c08819013e 0x100423387ec80f7 0x1ea062c47910b6 0x10dc126805d0062) (w 0x174002813d0016 0xf412d81e0800b 0x1db40bc813d036a 0x10b42338421086e)) (q (w 0x2c002817908ae 0x3ec3aa40318f7e 0x1ec3de850f0d8a 0x4f400281790062) (w 0x1cec126800b086e 0x5942348456800b 0x41407f82fa8063 0x1422d803d8ba2)))) (q (q (q (w 0x262a002c00b0062 0x65c0e781f10a3a 0x11ec1a283a10426 0x18c4310868b0c86) (w 0x1db4126809f051e 0x2c21b813d0f32 0x1417082d90556 0x1db403c879880bb)) (q (w 0x1e042ee819680f3 0x1740bc80790e62 0xb64155813d049a 0x115a02ec00505c2) (w 0x17401e81e3085a 0x176002800b05b2 0x1d5423c80351601 0xbc31882110d16))) (q (q (w 0x1e604f8bb1051e 0x192c6028b530689 0x11e452b868f0eaa 0x1e43b586d51166) (w 0x10dc09e83e102f2 0x24cc155800b0062 0x7240e28295049a 0x1402e827505ca)) (q (w 0x1e404b818a80f3 0x140058031027a 0x10b41d2405d80ba 0x1e62e8803d08ae) (w 0x1403c805d0e75 0x1e8a002c00b0062 0x1b6c27f803500ee 0x74c3aa84790d1e))))) (q (q (q (q (w 0xa9c0e18c63039e 0x16342c583fb0182 0x10dc2e9813d05a6 0x2c0bc80051a4e) (w 0x1de200800e80bb 0xc409e800f0db5 0x37240bc80050016 0x1bbc03b881880f7)) (q (w 0x11e45f5884280ef 0x4f43de84010a66 0x2c0bc8257086e 0x97403d82cf0556) (w 0x116c3cc800500ba 0x2a542f0405d8016 0x1e422b818b085a 0x2c018805d007a))) (q (q (w 0xc439d4005800a 0x28d2002c0050016 0x3041e682a71a5e 0xb2c2e9858d0b16) (w 0x174004873a80bb 0x60c018813d1a4e 0xb2c005817b1192 0x163202ec00501aa)) (q (w 0x12f42e988cb15ae 0xa8c17d80c10e76 0x10b4464805d054a 0x35422b82cb08ce) (w 0x4f4002817b0306 0x2c01885d30ba2 0x10742c740058f66 0xc620e858c8017)))) (q (q (q (w 0x11f421e83a90f85 0x131440d405d88f2 0x10f43394079898e 0x131c120851e80f7) (w 0x13e415740978776 0x2d4437b40fb8a0a 0x264437d419f92ae 0x24c37941b592ae)) (q (w 0x47a0f0c3e1093a 0x192c42283450406 0x9a0f1c4790d1e 0x10f414ac4ff0a06) (w 0x47a157c7c30f9a 0x1f421d2c0910086 0x1d5428283cd855e 0x8b40d1821088af))) (q (q (w 0x12f607d87548953 0x13462e981d30bfd 0x219c0cb82e10845 0x153c16c858c8847) (w 0x108e211850f8ba6 0x231c130453387f6 0x172a2eec50f05c2 0x65c0f885e188aa)) (q (w 0x193e42f81968bff 0x174c2e88b9b04c1 0x76c27284c88d8b 0x303c2a7858b1346) (w 0x31c3628193032a 0x65a211c5d30846 0x12f22eec50f0bba 0x30a25ec197012e)))))) (q (q (q (q (q (w 0x86c40740c389f2 0x108e21180048d8b 0x363a3a9c46f0e75 0x2c7423c87a7086e) (w 0x183440e88a10d0a 0x5e436c803515f6 0x1eae04f813d064a 0x20e635f843f1371)) (q (w 0x1dac3ce87ab0e36 0xe623d5c13d0e72 0x76c27283c5009e 0x5e401e85cb03e2) (w 0x210e23785d1064a 0x119c42dc5d10d3d 0x26840ed486788de 0xc8c0cb89b50b7e))) (q (q (w 0xfec28785d310ce 0x2c7436283429157 0x183440e88a10c86 0x1caa362c09f144a) (w 0x86c3bd48c789f2 0x10fc06d88cf0d8a 0x65c04b8869118e 0xc8c17e8755097a)) (q (w 0x4f43d5873b063e 0x1ecc237875508ce 0x11bc0c588ab10ce 0x108e00284231086) (w 0x172c56884eb1235 0x14743f444bd8ba2 0x11ec12283a10766 0x64425e84370b7a)))) (q (q (q (w 0x12f63708325027a 0x12f4362c07918c5 0x7fc10c8de90d1e 0x119c09e879d0dc2) (w 0x174c2c6846f0eaa 0xf2419d44bd9692 0x13e4374880f006a 0x9343aa813d043a)) (q (w 0x174c2c6853d04ba 0x13044d08d4a8677 0xcec3d5c75509d6 0x5e436284bd1692) (w 0x1d2219dc2d31692 0x12f627c85031832 0xb4c1fd8b490676 0x1b8a362c46f0eaa))) (q (q (w 0x1b14111c79f0446 0x11bc3aa813d097a 0xfec5a48179000a 0x2b6a362c42305a6) (w 0x1a3c23c891b086e 0x37a401a86e89087 0x874421813d09f2 0x146a10ec755027a)) (q (w 0x8743d584eb048a 0x2f7c6a5421d8322 0x34bc0e181bd1036 0x304153821d18c6) (w 0x174c16987550676 0x1d5409e822302f2 0x14362817905a6 0x12f45a4421d8846))))) (q (q (q (q (w 0x11bc10e873a8447 0x2d240f888b6843b 0xf40608ad30b96 0xc9410e82a50546) (w 0x174c16980050ba2 0x13ac28e421d8846 0x1ec2122c3bb0476 0x91448d433b88ce)) (q (w 0x15fc061424583a6 0x1d542338c63012e 0x914169825d049a 0xcec3d98005027a) (w 0x108c237821d0316 0x88c1fd82948187 0x1d04389874b087e 0x4f412e80c30e86))) (q (q (w 0x11bc3aa84670702 0x30e10e842305a6 0x2a84111c1d3032d 0x143c5a481c301e2) (w 0x30c15282a30182 0x174421182d3043a 0x1423784670ba6 0x87623587ae8187)) (q (w 0x5e439140c38186 0x2ec414781ff01ee 0x1e7420082b5013e 0x4f43a087ed0ee6) (w 0x9162728c6c81ef 0x209a14ac6e90dce 0xa5410c803512e2 0xa5604f84f909fe)))) (q (q (q (w 0x19cc211c4e51849 0x1bac37486e70802 0x14aa25ec5d10dda 0x1a8c27283c91a32) (w 0x182c408880b102a 0xd4413811f056a 0x13fc14a84bd0432 0xa56192809f09f2)) (q (w 0x9343aa813d0eda 0xebc1d8800c897b 0x11f40cd819d078e 0x1a1414983e707d2) (w 0x183440e85e71142 0x100401a809f15f6 0x12f43d486d90ed6 0x9343aa8381027a))) (q (q (w 0x15dc4ba8478801b 0x191c32488290d16 0x1b4420082b512ce 0x3439c87350e9a) (w 0x4f42e88179064a 0x30c12680f7000a 0x36233846f0eaa 0x1afc1a282b50e5d)) (q (w 0x18c431085eb0c86 0x27c10182050526 0xf246368814833b 0x10fc06d84bd884e) (w 0x1cbc40888d709ca 0x2bec15a860b1016 0x13e427f819d1762 0x9146e7419d849a))))))) (q (q (q (q (q (q (w 0x8141e4877b0ef2 0x18cc21384f909fe 0x11e434286790d1e 0xaec184818e848b) (w 0x369a15dc343057a 0x9145bb46479b62 0x36c23c868f108a 0x22cc3bf8717087e)) (q (w 0x676126846b033a 0x1dac122c4011071 0x6760ce87a90e36 0x15ec1098d9b0e91) (w 0x192c41483451092 0x10fc23c868f0d12 0x1d343898401056a 0x62c0ce87390e6a))) (q (q (w 0x119c09e80f7001a 0x14061846f0eaa 0x13943f3400d849a 0x24a207bc4ff01f6) (w 0x8643258de90556 0x1b1607b8754833b 0x1ea640884e51015 0x1b9a3d5c4f909fe)) (q (w 0x2a1a421c6e909ca 0xec42e4853d14d6 0x20c421b843b0872 0x67434786bb08f2) (w 0x140c27f8843006a 0x219e20085d109f2 0x346c3aa86c50f56 0x13943d146c5864a)))) (q (q (q (w 0x21a627c84ff0f4a 0x13fc3a484e50e8d 0x21a436288cf89f2 0x4f40bc83251a36) (w 0xbcc68d46c58eaa 0x247621f802691e3 0x203a499c8090e52 0x24cc272872b123a)) (q (w 0x13fc47887a90802 0x9741c084f90a06 0x1d5409e833b04ae 0x97412b86c5000a) (w 0x119c0618005001a 0x13e43dc400d88de 0x7c40ed84e50d8b 0x174401e83250b96))) (q (q (w 0xeec52748f18eaa 0x3dc3f48401056a 0x119c3f687730f3a 0x235c25e493589f2) (w 0x1af421f80db0c16 0x1d3439787a91016 0x10fc0f144bd8efe 0x1de4394809f056a)) (q (w 0x10fc53246bd8802 0x13943d4c72b0ef6 0x13fc27c88cf0d7a 0x1af635e874692af) (w 0x24763be891d0e2d 0x24724bac7a90e91 0x1af452782b518da 0x12f4200838112ae))))) (q (q (q (q (w 0x25d41dd850309fe 0x12f6237875509f2 0x27c21f8c6d0065 0x1c6c3b588690f46) (w 0x13fc49a84bd0e72 0xce23787550702 0xab432c83090bc9 0x21241d683430562)) (q (w 0xcc0c543ad8436 0x30c237813d11e2 0x65a019c00d000a 0x233a0c5c2cf058a) (w 0x21a43d584bd90ce 0x5e401e83250b96 0xf63aa813d0ba2 0x5e62e9818b0549))) (q (q (w 0x1d520c5c43f0a85 0x2340bc45439a8e 0x150c0e9871d0316 0x14f421b86b48d7b) (w 0x1eae2e88d170b96 0x1ef439d84010d79 0xcec01e846f027a 0x30c237800d0066)) (q (w 0xe1a006c7b3000a 0x11ec0728409081a 0x2074345811d08f2 0x190c324809b012a) (w 0xce01a89671ad2 0x2e6a006c00d0439 0xbea01ec5d30ba2 0x2562e885cb085a)))) (q (q (q (w 0x151427c84e50f95 0x30e3aa809b8a0a 0x369a1c3c5050f59 0x341c346bd8742) (w 0xc8c679400d8eaa 0x141427c87ca9093 0x17442278d0890cf 0x233e2e8853090d3)) (q (w 0x13940ed48f18ba6 0x24d61c38754923b 0x9744abc1f11a35 0x259e2e882fb032e) (w 0x262e409843d0fd1 0x2646377843d0dc1 0x9b24dbc5450ea9 0x184c34749bb861a))) (q (q (w 0x271e60f874e8c27 0x272e39580db0fd1 0xca4f3c4651b79 0x27f621e8033856a) (w 0x111622484450cb1 0x1126364884516ed 0x163a0bccc6302f1 0x28562e982e100f2)) (q (w 0xab443283a100b5 0x202410c89290982 0x190c375877d1002 0xc343224a35903a) (w 0x19162728a44861b 0xeec5224a578776 0x119c07b80fb0fca 0xbf40224a458a06)))))) (q (q (q (q (q (w 0x3646c24a65813e 0x1b8415a8d6894d7 0x14143c24a818fda 0x3ec26087e49513) (w 0x210c26c4a958a06 0x1eda54dc5d10dce 0x17446a24a9d89ca 0x1ca2006c00d1543)) (q (w 0x213c4f44a5794ae 0x1c7a427c26d049a 0x2502554c7c301c2 0x13624a0c4010432) (w 0x69c59c4ad18ba2 0x2154101886095af 0x218618080e71272 0x2c063958da70e51))) (q (q (w 0x65a58bc1bd0a35 0x9344a24b2f8986 0x179c32182930686 0x25162e8860d103a) (w 0x2cf63aa80350db5 0x109a286c43d0a19 0x203c1e48b1d08ea 0x16c28688131742)) (q (w 0x235c27c87db013e 0x86430688a10c16 0x8843aa89290556 0x54408e881d0c86) (w 0x17cc13885d888eb 0x1a142b785d308f2 0x9c60a8811d103a 0xfec58e8a93102d)))) (q (q (q (w 0x10f440288db0b1e 0x22842e9809f04e2 0x17660a8811d0c1a 0x1f842c7843d1445) (w 0x1a142e985d911c2 0x17660a8811d103a 0x288e21b8a9d0b95 0xf451a83c9084e)) (q (w 0x174423a85d90f5e 0x235c27f850309f2 0x190c49482ab0c16 0x5443aa811d103a) (w 0x1766260858e88eb 0x24a413784750ed9 0x47440e86430eaa 0x119c36d82fd02a2))) (q (q (w 0x1bba23acb3d0676 0x1b5454d82ad0a1a 0x86410b82ab0dbe 0x190c23a83430682) (w 0x13e40a8811d103a 0x2cf419d875509fe 0x1641d88018842f 0x17c418981e700b6)) (q (w 0x2b342eb850d0c7e 0x183c4a285f50336 0x34c174809f15f6 0x88410c80e301ca) (w 0x544494826f0556 0x1eba00cc7550f5e 0x64321881d15f6 0x1eba00cc1510162))))) (q (q (q (q (w 0x54400c886d013e 0x1dea00cc7550432 0x140c27c87771626 0x6436d40598eaa) (w 0x3d459e821700b2 0xfec12a40198676 0x2a6c26086ef0b1e 0x174c36f86e90dca)) (q (w 0x17444df405988ce 0x309421340e58ba6 0x79e3fe88fb09ca 0x20c41d088650f6d) (w 0x79c260858f07f6 0x119c2e880250f7e 0x1a042e984ff0a06 0xbf43dc819d0d1e))) (q (q (w 0x47440e86430686 0xb4c10c8151006a 0x3943d7875509f2 0x34bc3da40258676) (w 0xbf4190886d011a 0x37ac3d741e782a2 0x1ed44f0853d0f76 0x3943dc82fb049a)) (q (w 0x1aa401280d303ce 0x16410c8035033a 0x13fc19d801905a6 0x45c2e884f90a06) (w 0x1dca00cc1510eaa 0x1dcc54087d3013e 0x100415b402582a2 0xff410f41e79032)))) (q (q (q (w 0x1a1423c88b307fe 0x10f401a8151103a 0x2bec4a0877e842f 0xd40128151042e) (w 0x1de42118478842f 0x81a10fc8b30ef6 0x24a410f82950516 0x20742f486430d0a)) (q (w 0x13fc27c85d10c1e 0x85c0f38035004a 0x45c0a8821908ce 0xaf40d082068443) (w 0x2b343d586230c3e 0x87c04e84e50d1e 0x22cc3bf877b0ef2 0x88457d811d023e))) (q (q (w 0x45c2e8821703ce 0x13fc28184f902a2 0xd410c8467004a 0x68627285ca813b) (w 0xcc21b843d0fc2 0x1dc43ef87db0fb2 0x13e40a885d1013a 0x276233802509fe)) (q (w 0x79c04f843d18c9 0x27f43f041e7822e 0x1a2c0f387710fbe 0xc9402283430c92) (w 0x54410c809d05fa 0x172a04ec467004a 0x10dc4c883251086 0x27c20082b503c6)))))))) (q (q (q (q (q (q (q (w 0x27436f86d50dda 0x13e423381510ba2 0x2340bc409d89fe 0xb3c5278d6909ce) (w 0x20c400783a10556 0x1fb407d87e70802 0x67434784ff022e 0x3e0a88755006a)) (q (w 0x674347843d14e5 0x5e60a88755006a 0x20c425b84e71549 0xb14200857b032e) (w 0x204c40682ab059e 0x3c0bc80771032 0x1a3c27f84f9022e 0x1d5401a819d0d76))) (q (q (w 0x3dc612400f82a2 0x2d8a03bc5d1018a 0x1dc3de8401097a 0x45c2e8800f064a) (w 0xd40ce868f08ce 0x2743d781510eaa 0x1bba007c7550032 0x3de376840104aa)) (q (w 0x10dc01380e50dd5 0x3dc19288430b96 0x1b7c37086ed0802 0x140c27f809d001e) (w 0x1d5408b85d109f2 0x1eb400c846702a2 0x9c406981b2801f 0x174c2c788db0eda)))) (q (q (q (w 0x660a88be90be6 0x1c5c3c080db07c5 0x641558d69013e 0x140c27c803502a2) (w 0x143c00f8ab08033 0x684394409d942a 0x17cc41c84370e56 0x3de2e883fb0eda)) (q (w 0x190c38b881d16ed 0x5446b48929013e 0x299407b4179806a 0x5e4155809d0eda) (w 0x13e427f833b0032 0xd42338151001a 0xff423c40198eaa 0xebc1d884450ca6))) (q (q (w 0xac402d85e5031e 0x6207bc3050612 0xf6c3754019801e 0x109c37286e70792) (w 0xeb4374850309fe 0xffc1fe88d70c86 0x20e4305881d154e 0x27c55f80db087e)) (q (w 0x6437086d50d9e 0x119c00781510eaa 0x1a1407b4019843a 0x27c40e80451ad2) (w 0x1c7c3b78afb0432 0x45c3e080390dba 0x10fc57b40f782a2 0x179444a41a18e2e))))) (q (q (q (q (w 0x1cbc184805b1072 0xad415882ad008a 0x5440bc809f157e 0xca02dc0350432) (w 0x16c3ef8721087e 0x914367403382a2 0x68401986df0dda 0x3dc2338019004a)) (q (w 0x6600781510eaa 0x14f42d68a750b61 0xebc5a4858d11b6 0x11ec1fd83ff07fa) (w 0x962e98be908f2 0x1cac39386450e51 0x11e4418843f0742 0x13fc012809d07f6))) (q (q (w 0x5443aa84f90a06 0x1a3c233833b05a6 0x1d5401a819d0d92 0x2743f0402582a2) (w 0x2ddc23c89bb07f6 0x943e98721087e 0x674347846705a6 0x960a88755006a)) (q (w 0x190c1a182fd00ed 0xec42228663103a 0x31420089231062 0x8640a887230fda) (w 0x2192019c755006a 0x74c4b68b0111d2 0x20c439884370742 0x1ca4200894108f2)))) (q (q (q (w 0x13e40a8872f0e56 0x270440a405b89fe 0x109c23c83c90802 0x1a0402d80db087e) (w 0x54401a819d0d1e 0x67434784670066 0xce0a88755006a 0x190c32982bb1251)) (q (w 0x20742068409075e 0x10fc5bb847908f6 0xcc3e987df0e42 0xd40ce868f004a) (w 0x119c0a887550432 0x140c27f8058804b 0xce08b82d309f2 0x80c31e88470689))) (q (q (w 0x1b3c21f81510ba6 0x192c4228b770dc2 0x11e40c5868f011a 0x10fc01986ed0802) (w 0x9436f86e10d9e 0x1eb40a8875508ce 0x36006800f0032 0x174c54a84ab0fc9)) (q (w 0x1a6a007c50308ce 0xdec27183b50ca2 0x9b4361830b0b5a 0xdec53a40198c16) (w 0x3a2012c5ad0b62 0xd0c1498b21060e 0x192c319836306ea 0x178c364865f0cb2)))))) (q (q (q (q (q (w 0x27c51280e3004a 0x236c29e80191682 0x11ec2e9858f0b1a 0x11e41fe83ff07f6) (w 0x356c3b6403382a2 0xaac1a286430c42 0x13e402a81510066 0xec01f84ff0a06)) (q (w 0xce3aa82050406 0x236c5a0830b1841 0xaac0a885d30b1e 0xf24074405984de) (w 0x2e9404f8a250526 0x16402dc3fb0eda 0x229c1a1834504de 0x1a1432588450c66))) (q (q (w 0x13e40a880330d1e 0x80c01d803f0a06 0x277a019c755040a 0x34c213842906ea) (w 0x166305894511ae 0x11e203bc4d1032d 0x1da04ec1510a66 0x16c50a80778a1e)) (q (w 0x229c1a1834504de 0x1a1432588450c66 0x544019809d0d1e 0x80c01d803f05d2) (w 0x65a02dc755040a 0x174c285409d83e2 0x1e4255881a81c7 0x2b4c2e5809d012e)))) (q (q (q (w 0x10dc21e80e3064a 0x28ca04bc5d30ba2 0x14f457d881d0032 0x174c2c7858d1682) (w 0x179c6ad401982a2 0x2bec413860d0402 0x1db4074c151013e 0x1dc07140f78556)) (q (w 0x1a1423c83ff0032 0x163c5a08afb103a 0x16c2f98a1501ee 0x140c27f800f012e) (w 0x5443aa85d309f2 0x225c6ad400f80aa 0x1de50e867680b7 0x1eba04bc4e51341))) (q (q (w 0xc343f7400f801e 0x1c8c07d87e517d2 0x1d542818467148a 0x2a9c1ff805882f3) (w 0x16621f86bf1072 0x27c0a8872701b6 0x1cac4e58058833b 0x674586809f02a2)) (q (w 0x140c101820502f2 0x119c0a885d309f2 0xee3aa803b007e 0xfe1fd85dd1155) (w 0x2d043bc83bb10c9 0x140c27f80330ef6 0x119c3b9875509f2 0xec3b98717087e))))) (q (q (q (q (w 0x5e2019c46705d2 0xffc00c403b82a2 0x2fa407185f308f2 0x13e4233805502a2) (w 0x663aa84ff0a06 0x1663958a570e4d 0x16441c84d1007d 0x13fc07482ab0032)) (q (w 0x1a143aa84f90a06 0xec0a88afb103a 0x66006800f0066 0x140c5a080f70b1d) (w 0xfec3aa85d309f2 0x2ddc40e868508f2 0x643b98717087e 0x3c23381510066))) (q (q (w 0xd12006c7af001a 0x8144b8815100b6 0x3a2007c7550406 0x1db43aa800f12e2) (w 0x363d687af001a 0x174c3da8b0d0f71 0x3e3aa84f90a06 0x1d5200cc43d0f7d)) (q (w 0x7c401640338d8a 0x1eec20080268077 0x6600c803f8f7a 0x2b5202ccc631359) (w 0x6419d405b8ba2 0x1ebc07284ff0a06 0x220c511803e8033 0xc9417485d10f72)))) (q (q (q (w 0x13fc28184f901ca 0x1ee447187b481c7 0x874071805b12ce 0x13e42818019064a) (w 0x16e04e8d1a8033 0x660a880190ea9 0x3942bf803f0f61 0x1f9c2008932807f)) (q (w 0xfc10e40e39016 0x1d54233850309fe 0x34007801902a2 0x130c0d381cc801b) (w 0x140c43387c70482 0x19b400687ac801f 0x6613d8196801b 0x163a01fc45b0865))) (q (q (w 0xcc408740e9898e 0x3455040f7810a 0x43e0e082a6801b 0xed20bcc41b0195) (w 0xd9421d864d0cca 0xf9c1f4847907aa 0x183440e88a10d0a 0x39c20089db140a)) (q (w 0x342358934833b 0x14740f88c62801b 0x6ce12084a68343 0x12b20e0c2cf1521) (w 0x174c0f1c1c9037e 0x3600687b283cf 0x806233846f0e81 0x80439e84690f85))))))) (q (q (q (q (q (q (w 0x81623787ac8407 0x1d54103c46f070d 0x86623487b0842f 0x87639a84690ee5) (w 0x343aa82070e75 0x81e28187b4801b 0x87e68d827b1a2d 0x3a62e982e101d1)) (q (w 0x80a110c1f115d1 0x219c3aa42418a0a 0x9be27c8748848b 0x9c612783c90a59) (w 0x24ba01ec03d0f75 0x1f9a145c51b03f2 0x2b4214ac80d087a 0x1842156c7b709ca))) (q (q (w 0x6b415342b18ba6 0x43e08780ce856f 0x146a006c00d0f31 0x174c0e042bb83f2) (w 0xaf60f88c6c8383 0xb3e39e83a90da1 0x76a182c23f032d 0x8e40ed430983ea)) (q (w 0xc361968cf88617 0x2fc2189c317032d 0xd541a982db05aa 0xcc618c832182f6) (w 0x202a1b2c8b906ad 0xdee4068807069a 0x65a1d6c1930991 0x174412f43b58472)))) (q (q (q (w 0x35ac36e43d58ba6 0x5146a743db8e7a 0x1f0c3a087230086 0x6ac65443e38f12) (w 0x18bc5bb43fd8ba6 0x53c36743ff887e 0x17445a14423828a 0x2dd43f6443b8ba6)) (q (w 0x11163ca88190e5e 0x1d3423ac0d91249 0x129e3ca88190e5e 0x1d3a25ecb7707c5) (w 0x2da2268c79710aa 0xd941aa44e3862a 0x142e1948b6886cb 0x732286c0a3054d))) (q (q (w 0x69c0e084c3017a 0x64c0ca8246817b 0x14ce0c18ab28a1f 0x108e2118b790da1) (w 0x1cda2ebcb6b032d 0xa9a2eec7850086 0x33a40cb45e3837a 0x17a646482468bcb)) (q (w 0x257a2f8c14513d1 0x183e4db85f58ba2 0x1fd225ec4bd0e31 0x65a308c7c509ee) (w 0x29e40cb461f846e 0x60c5b3862389c6 0x1aac2718cb28c7f 0x5ec1aa464582de))))) (q (q (q (q (w 0x74c447464d8632 0x1eba329cc0d0ca3 0x222a074c0e9082e 0x11242d944179612) (w 0x14143e8871f0372 0xffa20bc41709b6 0x105a224c4c315ce 0x279c01c84711246)) (q (w 0x1cec17e813d0c7e 0x19341a88315032e 0x2bbc1ab80050c8a 0x65a20bc6510ca6) (w 0x1a7a322c16f09c6 0x65c158831504f6 0xac650785d108e2 0x193611f823917f5))) (q (q (w 0x19341a980051b79 0x19141a682b108ca 0xac620b823f0472 0x65c13d809508a9) (w 0xc6c27285cb0b8e 0x105c11f82390ba2 0x26dc3aa860f141e 0x19a41e74095801a)) (q (w 0x9445f80030a7e 0x109c23c83d300ea 0x235c361868513ee 0xebc1d8860b103a) (w 0x6e41ff8b7701b6 0x1f3c3e8871f0dba 0xc3c01c8c530a0a 0x144f384711246)))) (q (q (q (w 0x2545fd8353027a 0x141c2678a0f0562 0x105c11f82390c8a 0x1d544db860f0c7e) (w 0x8fc11c886f001a 0x343aa89b7082e 0x112c60540038c1e 0x1d54001886680eb)) (q (w 0x2560a087248007 0x174427280190b8d 0xebe34c87868563 0xf3e1ab823f10cd) (w 0x32ba20bc0050f5d 0x20e4394460f96d6 0x13fc3f387470ef2 0x4f40bd87bd0802))) (q (q (w 0xd34237846706aa 0x19161da83548c7f 0x2cc2326c1451071 0x19461a983510306) (w 0x5ec5078a79111d 0xc185863e8ca7 0x2a84006831b0eaa 0x13fc001846b0fb2)) (q (w 0x1154675430b8eaa 0x1fca31fc65308ce 0xc27f863f0616 0xc2e550800d0eaa) (w 0x223c328463f9236 0xc2c31f831b03a6 0x1932185caa1001a 0x105c311463f8802)))))) (q (q (q (q (q (w 0x34550846b0616 0x30d41a944178006 0x194616f84e31582 0x1f6c1d9803507fd) (w 0x1b7c390873f0fa6 0x4f40c180050ca7 0xff661d83fc8cb3 0x1cac32881450f51)) (q (w 0x1d243ed80d507fa 0x105c27c881b01f6 0x1d54001846f08d6 0x1ecc1858aa1001a) (w 0x212c01a85f281ab 0x1cec3d78a151536 0x108c233846b069a 0x11bc5d382db1422))) (q (q (w 0xc2e3aa84ff09f2 0x1ca43f3863f0ef1 0x17d21fec37b0e8e 0x105e16d823f181a) (w 0xff420b897501f5 0x284421185a908ce 0x13e42378ba705b6 0x354185875509fe)) (q (w 0x3032185c00d0006 0xc2c3d743fd847e 0xbba185c00308d6 0x30341a8878b05fa) (w 0x28943058637047e 0x5043ba8467121a 0x28443928ba70dc6 0x1f54237874305b6)))) (q (q (q (w 0x13e43fa441788d6 0xc18584170c7f 0xc2e00680d50eaa 0x1b7c3eb80350891) (w 0x1439d87210fa6 0xd4409e817b0672 0x6440c9823f06ae 0x10220bcba705b6)) (q (w 0x17cc40e8a150d0a 0x10f40a7803515f6 0x1dec3a487db0dd2 0x140c20b80fb1026) (w 0x11bc233846b09f2 0x3545d387550006 0xce220bc30b001a 0xd5c1a8817b000a))) (q (q (w 0x112411f863e8893 0xb6c18584170faa 0x1d5406a81930322 0x356001846b001a) (w 0xc2e2e985d1151d 0x17442fa82b10d3d 0x35241a8823908de 0xac616584671422)) (q (w 0xac420bc0e30fb1 0x65c185850309fe 0x14cc3aa84230472 0x11bc2358381069a) (w 0x119c5088d4906a2 0x3406a82cb0006 0xac459883508563 0xb2c6a483530306))))) (q (q (q (q (w 0x1d5a158c00d01aa 0xe841ff430b8ca6 0x1b943938da7006a 0x140c6a587450fca) (w 0x119c1658a110846 0x140c3eb45f388de 0xd5c05e85f28beb 0xb2c001823f0eaa)) (q (w 0x341588ba701aa 0x17ce4198d4e817b 0xfec2008a151021 0x1cac0e0808d0316) (w 0x13e440d80fb0e92 0x28441588ba70846 0x2f400680d50596 0xc2c3aa800308de))) (q (q (w 0xac45d38423017a 0xc237846708d6 0x3406a82cb1422 0x1431140bd8f66) (w 0x7063a98002800b 0xac65b58caf13b9 0xc0c136430b8596 0x1f8436f87871ad6)) (q (w 0x257c37346538e42 0x257c394465f8ba2 0x14f401246638ba2 0xfec564858d11b6) (w 0x1a142138479078e 0x182c40e88d70d86 0x36c1ff8b770762 0x13fc32f80350cc6)))) (q (q (q (w 0x141c23586530a06 0xb2c23785330846 0x9b46a743c78ba6 0x1c8c3f781ff0606) (w 0x108c23383c70f12 0xf1e23782cb0a66 0x188c6718c630a81 0xf1e233830b078e)) (q (w 0x1b5c011824d0c4d 0x150636786ef0c7a 0x1c6439784011b89 0xc0c44d46238e62) (w 0x100440a88190f2a 0x1a1421384790792 0x182c40e863711ae 0xd431180db16ee))) (q (q (w 0x15062e985d10a82 0x36bc3618cd30049 0x9343058409081a 0xc0c6b58dc507fe) (w 0x1e1c3ef80350046 0x150439087e10dbe 0x188e2e985d109fe 0x1b840ff85f30189)) (q (w 0x108c31187890fa6 0x334c27f8024818b 0x109c23c83d301ca 0xec446b86c30d0a) (w 0x4741ff860b103a 0x1f7c3f0872101b6 0x1b7c1e9c7d3006a 0x108c1e380c5000a))))))))) (q (q (q (q (q (q (q (q (w 0x70416585070a66 0x354237830b1246 0x119c05e800d08d6 0x51446340058006) (w 0x1418581c1078f 0x213a2f9c00d01aa 0x1e44311c0230606 0x189e2e988130e56)) (q (w 0x1e2439186230fdd 0x13e431346238ba6 0x248c0e082cb0be6 0x2f400680d50616) (w 0x17ce002800308ce 0xc2c2f986590ca1 0x119c06a80bd08de 0x14006800308d6))) (q (q (w 0x23464c8dbe8be7 0x204411b819d032e 0x13e41ab83530f22 0x174c2a080550306) (w 0x150607d830b0596 0x1504328c4f90fb5 0x248c0e08381078e 0x3423580d50616)) (q (w 0x140018467017a 0x187c27041c18be6 0x70432c835709c6 0x119c235830b000a) (w 0x2f400680d50596 0x3712002c00308de 0x28a440d41c1829e 0xf1e27c86e88617)))) (q (q (q (w 0x10421e8b6f0f2d 0x182c40e86370d0a 0xf1c0a78035023e 0x53c038404181f6) (w 0x1f6c3c386df0766 0x1cec02087e10fa6 0xa8c046824d0616 0xbf411f81bd054e)) (q (w 0x5ec50789dd06ae 0xb2c233846b0ba6 0x1aba020cba708de 0xa9c2aa80c1155e) (w 0x71c0de8c310b16 0x6440c982cb0ba6 0xce407486588617 0xc2c55a83570892))) (q (q (w 0x3a60c881930596 0xa8c00484f90189 0xb2c2e98449037a 0x108c49181910326) (w 0x11bc0748753174e 0x312004c46b08ce 0xd41ff83b307a6 0x2439087d30dbe)) (q (w 0x248c211875301d2 0x11ac0028ba70082 0x2f400680d508ce 0xd42001c00308de) (w 0xf6412940058472 0x29f429385b100e6 0x235c36180f90d06 0x2ddc30586030c6e))))) (q (q (q (q (w 0x2618180350282 0xe3aa80030f65 0x1bea006c54f0061 0x1bca020c1510296) (w 0x1bca039c15102c2 0x1bfc38186f91b82 0x1cec0a586fc817b 0x1fb40c5872e818b)) (q (w 0x62468a869e81ab 0x3a62e8835106a6 0x3e60a581450de1 0x3e437981570e25) (w 0xc2e2728b0881f3 0x62a1e3c2c9032d 0x1c2c3ed872b0122 0x11cc0fe800301f6))) (q (q (w 0x90c0c443d389f2 0x206a1ffc35306a2 0x8fc0de81c70966 0x13fc15686c48893) (w 0xe941d389e4855b 0x15061d78d788967 0x17ce37f84110f9d 0x1e52301c17f1109)) (q (w 0x2f46e0861f8822 0x1ef205ecbd90be6 0x1b32329c6fd0822 0x17cc1d486ed0822) (w 0x2c9a32cc47908f6 0x7ac6ae465f858e 0xd4409585e28cc7 0x178e16485d306a6)))) (q (q (q (w 0x19963c389b105d9 0x1b3a334c15f0db5 0x170e2e186f102be 0x1bf434cc1570e39) (w 0x264430181968d37 0x108423e84790752 0x1aa66b586de8d3f 0x1aae1ed846b0ea6)) (q (w 0x1f82357c46b0f09 0x11e421e87d108d6 0x1d5e355881d0d0a 0x1d5c357c6af0f0d) (w 0x1d5e28281970c06 0x1dc607389bd0df9 0xa544098a63032d 0x13fc27c83a1087a))) (q (q (w 0x2074342847d08f2 0xd436b47778842 0x1dc43c147a9823e 0xf8423887530eee) (w 0x11cc0fe80030eae 0x104440c47578842 0x104437e47718e22 0x194e16686528f57)) (q (w 0x11cc0fe80030eae 0x370439d47578586 0x12f2413c68f108a 0x1eb225ec7370bba) (w 0x211421084bd104e 0x1c822eec4790d1e 0x1d4c35787e11076 0x1f42418c38108d6)))))) (q (q (q (q (q (w 0x20c42ee48399076 0x1084239892308f2 0x209c42284bc8bbb 0x1cea413c4210d1e) (w 0x16cc3648845017a 0x2f65eb84210606 0x209230fc61f0df1 0x302c26d83a11572)) (q (w 0x209c05e865908f6 0x187c620846b0be6 0x1dc423981fd0006 0x11cc49181fd0006) (w 0x249438840bd8842 0x187e38089bd0de2 0x187c37c8a530e31 0x21142f684710ea6))) (q (q (w 0x11e42ee868f07c2 0x10843ab8923017a 0xb3423981fd0006 0x6e60dc87c08c3f) (w 0x11940cb86030dbd 0x14140dc47578f62 0x1c441d2874e9063 0x187c19d8386908f)) (q (w 0x31042328bd88c3f 0x150439f484f88e6 0xf8e0dc83e308ca 0x248c2328d770fc1) (w 0x11ac3e9454188e6 0x1a3c42283e308ce 0x26f21f1c54108f2 0x17c2436c6ff1756)))) (q (q (q (w 0x1c0c3c487230122 0x1414101886d08ce 0x213c1f1868f108a 0x17c623981fd0006) (w 0x112c0ad83a50de1 0x11cc0fe8003108e 0x2256225872e82b7 0x225e38f844b0fa1)) (q (w 0x31430f48ab8a0a 0x187e23981fd0006 0x211428286ab0d5d 0x11ac64046ab8d1e) (w 0x11f423c843d0fc2 0x26f436648b38d56 0x1ea245cc0e71ad6 0x1ea61f088b91aae))) (q (q (w 0x151c00a86951189 0xec404886191a3a 0x10f44c887111032 0x11f423c83790872) (w 0x20a42fd88a10d0a 0x1d4c3d4860d103a 0xc45983e108e2 0x10e6210847303fa)) (q (w 0x11ac355843d0cb1 0x10e46208c390ee2 0x10e623981fd0006 0x1cec42288551511) (w 0x1cfa2a3c68f0072 0x1cea34ac6af0d52 0x11ac34ac6950f52 0x1a3c42285470702))))) (q (q (q (q (w 0x151e23981fd0006 0x11f423c843d1901 0x8e400c8dc68d53 0x219c355ca4b1862) (w 0x1f6a459c6a907f6 0x7046b983fb0d56 0x1abc39f87e10dbe 0x8e451581968d5f)) (q (w 0x26cc5018813102e 0x271c4c88711006a 0x22e62108479087a 0x1c2c3888d730d99) (w 0x22e41fd84030d56 0x22cc1c0846b0d5e 0xc2e884390a8e 0x2c922a3c47303fa))) (q (q (w 0x1d4c38187d303fe 0x1bfa357c46708d6 0x47c04888b38a0a 0x20c462a88b9908a) (w 0x11cc0fe80030072 0xc34788450d5e 0x1b7a357c47303fa 0x6e41d486e108ca)) (q (w 0x14fc00083d09063 0x19ac2818a8706c6 0xd6c1f486970cba 0xec46b686190122) (w 0x1b743e786ff14da 0x22e433b86bb0a0a 0x7f4001884f027a 0xc44283837908e6)))) (q (q (q (w 0xd4c0bf88310886 0x196423e8c81059e 0x11cc0fe8003109e 0xd4c0bf8039027a) (w 0x1f6c23287e8859f 0x11f427c83fb0d56 0x4c05a435b9062 0x140c1f483630002)) (q (w 0x47c30685fb0003 0x22fc04885f90c36 0x1b7437f89550762 0x110c0cb82670a0a) (w 0xde41888c810472 0x22e433b847d08f2 0x4e23981fd0006 0x4c05ac5051885))) (q (q (w 0xf8423981fd0006 0x1cf42018be28027 0xd6c00986f30da2 0x7f40018039059e) (w 0x151c35780f508e6 0xd441a9813d02fe 0x99c00040138c3e 0x17ec45081970c36)) (q (w 0x110c3068239117e 0x1fa42fc83790762 0x255423e8479023e 0x7fc20180911366) (w 0x1fbc38186e10fa6 0xe04233846b0402 0x5fc2a386af0026 0x11cc0fe800301ea))))))) (q (q (q (q (q (q (w 0x187c1a88353027a 0x204c225872a8003 0x7fe49186228027 0x1c7a133c39910cd) (w 0x1a3c4228dc11072 0xf4c3138824859f 0x11cc0fe800309f2 0x184032826686b7)) (q (w 0xd4400083ff0312 0x7f4001861f06a6 0x26cc4c5400188e6 0x11e418884671322) (w 0x11ac055437988fa 0x8fc0de82a710ce 0x174c00082c906a2 0x623981fd0006))) (q (q (w 0xec632c843d0ee1 0x3102074c17f01d1 0x10f423c83fb0d56 0xf461a884730f7e) (w 0x110e38884030fc1 0x1ec41a883d10bd1 0x41c3846708d6 0x3a423981fd0006)) (q (w 0xc1a9838708ce 0xf46000847303fa 0x3b417d83b50341 0x20c41f08b1108e2) (w 0xb0c2e8847306f2 0x68623e83a1059a 0x1eb425982430f71 0x1bf439d875706aa)))) (q (q (q (w 0x11cc0fe800302fe 0x225440c405580aa 0x68402a88aa8967 0x7f4001884f08f2) (w 0xb34161800108e6 0xec4354405587a2 0x10f434f87d08343 0x1543298479179e)) (q (w 0xb0c23981fd0006 0x10f42d5405587a2 0x11ac62084790f62 0xb0c166805508ce) (w 0x11cc0fe800307a2 0x2ac15240558002 0xf462e982570763 0x151e36f8abb0e7d))) (q (q (w 0xc1e883b50bd1 0x11ac074847303fa 0xd4c1a8838708ce 0x3a623981fd0006) (w 0xb0c0cb81d30a89 0x6e21e8c00101d2 0x46c02186ff0122 0x24438441b9823a)) (q (w 0x47c0e984ff0fb2 0x1bbc12a86de8b57 0x105a12ac4731882 0xb345e1441789fe) (w 0x14740fd80688bf3 0x8dc1e983bb0042 0xbc01a82550c06 0x1d4c62081970b56))))) (q (q (q (q (w 0xb341e8846708d6 0x1a3c42280e90586 0x11cc0fe800300aa 0x11241a840018002) (w 0x7f42e980010592 0x11cc0fe8003018a 0xa946728a4a8003 0x1562e982770506)) (q (w 0x1a6621889708f1 0x1d637880750e15 0x100c3ed85411815 0x7fa03ac44300ea) (w 0x7b400040e988e6 0x7f40018055032e 0x2aa02ac00108e6 0xc42783e307c2))) (q (q (w 0x11e20ffc47303fa 0x7fe0ff8bcf017a 0x12f44ed88270e79 0x1a3c2f888450842) (w 0x9dc152808d03fe 0x7fe00085d3064e 0x17c442788ab08f1 0x95623981fd0006)) (q (w 0x2f423883e10bb9 0x65c19582550842 0x4239805503fe 0x119c074820080ab) (w 0x174c13b83b0817b 0x423981fd0006 0x1cfa074c05508d6 0x14741ad86f30806)))) (q (q (q (w 0xc23c847b0742 0x14720ffc47303fa 0xf5c129420199ba 0x149c5a386830102) (w 0x1bcc39b87130b62 0x1b0c100835b0e9e 0x1a1c30385ed0cf2 0xd5c0ff868f0d0a)) (q (w 0x7cc0fc8923017a 0xa242b781970656 0xbf423981fd0006 0x154233846b0002) (w 0x8041e9408181d2 0xce40f981f906ae 0x2043a98c411962 0xc02a846b01d2))) (q (q (w 0x3384000847303fa 0x32c46c040558002 0x402a82c30626 0x11cc0fe8003018a) (w 0x8f40bf8c0080ab 0xde41d083768103 0x1c543d840bd88fa 0xa9c0de8c01020a)) (q (w 0x6e408f80d3011a 0x11cc0fe80030ba6 0x1cec04080390592 0x405e868f108a) (w 0x1fa2062c0550102 0x3f438a87c309ee 0x71c2638c01020a 0x406283fb1862)))))) (q (q (q (q (q (w 0xfb42ed40c580aa 0xb242e98a4b0b16 0x1b0c6d084d081d3 0x7fe3478687108a) (w 0x1aa41fd80791861 0x11c4074853d03fe 0x20401c80c50842 0x15417e847303fa)) (q (w 0x10ca062c0010632 0x174411f835701fa 0x10dc00080550592 0xc062884f08f2) (w 0xd5a07ec47303fa 0x94e11e81ff82fe 0xb2412980fd06f1 0xc062884f00aa))) (q (q (w 0xbaa07ec47303fa 0x2346ab82a5049a 0x1a3c42285ed023e 0x7f400185d301fa) (w 0x418c82fd08e6 0x15416482530072 0x1f0a07ecc5308ca 0x10e407e82558a0a)) (q (w 0x94c0008319018a 0x9b2062c0550592 0x1a1405e8443087a 0xc19d8695103a) (w 0x11ac1c0847303fa 0x130c5498b38817b 0x140c07d87e5034e 0x10e40fe81930ba6)))) (q (q (q (w 0x94c0628467017a 0xb2400082fd0632 0xb2467e40bd80aa 0xe841bb8012818b) (w 0x1a423c847d074e 0x15040ad88968027 0x1f8442387d081f7 0x6e4069803e81fb)) (q (w 0xc009868f108a 0x15405e873b03fa 0x4e23284730ba2 0x1d40218613054d) (w 0x318462181c3098e 0xc2e984650026 0x2f439d82c903fa 0x4e3d8847300aa))) (q (q (w 0x70c01fc2f30545 0x174c23c83fb1862 0x6440c983390592 0x4c05e8bcf0002) (w 0x131c673407580aa 0x56e16481930ba6 0x1f440dcc04316ed 0x1b0c2d883138e62)) (q (w 0x1d43478687108a 0x2f3c23880e90a7a 0x1cec17e80130842 0x42398055017a) (w 0x11cc03c8c608027 0x4c23583d30592 0x7f400185d302b6 0x64c05e83390e76))))) (q (q (q (q (w 0x423980550322 0x2f428280688027 0x11cc0fe800308ca 0x72c282800e80d3) (w 0xb242d984db13aa 0xbf411f83570312 0x3ec34386c30592 0x1a3c422846501fa)) (q (w 0x402a80bd00d2 0x219c23981fd0006 0x1dc41d08a60801f 0x1b0c342847908f6) (w 0x3732034c60b103a 0x2abc04680d50316 0x136c4ea81c3054e 0x1b0c16485b10b66))) (q (q (w 0x11cc49184790d0e 0x1cec2e982550626 0x1a40c881930672 0x3c4918055047e) (w 0x417e8013017a 0x1d623981fd0006 0x213c2f981b917ad 0xc11f806900ea)) (q (w 0x15439d82fd03fa 0x3c49180130002 0x643380bd08e6 0x6246ce81c31895) (w 0x3e164823f06ae 0xf4a034c25d0761 0x42358c41001e 0x174c05e873b0026)))) (q (q (q (w 0x15423981fd0006 0x53c0af86f28003 0x1b440a586cc801f 0x407c8253001e) (w 0x7f400180550592 0x32fc657400188e6 0x1912007c16906a6 0xb0c0b480139962)) (q (w 0x21da02ac001001e 0x5a402a80758592 0x423788670002 0x278422b890880ab) (w 0xa940cb827b04b2 0xd4c55a812b0472 0xb34237846d08d2 0x107452540798ba6))) (q (q (w 0x2f617e85b10a7a 0x1e5c39880e105dd 0x95403c82fd017a 0x1a3c34385ed0d86) (w 0x11b40fe800308f2 0x11cc02a892308de 0xc05a800108d2 0x11cc237846d03fa)) (q (w 0x4ac1a940798002 0x318c0cb82a5062a 0x174c166807919c6 0x115c6de40798002) (w 0x9640cb40b583fa 0x4ac11c82a5017b 0x3562e9835306a2 0x2d406a843b1899)))))))) (q (q (q (q (q (w 0xc03c8c4108de 0x11cc02a846d03fa 0x2d4072800108d2 0x1e40fe80031882) (w 0x11a4236846f08e6 0xaf42a240d58002 0x7f40018c41016a 0x11a4236846f08e6)) (q (w 0x35416181970002 0x4237886700f2 0x4ac4648d2e80f3 0xa9412e8c0881ab) (w 0x300409580d5054e 0x64c2e9815b018a 0x39405a40d58592 0x178c19c80d51882))) (q (q (w 0x15403c81930322 0x11a423981fd0006 0x156000846f08da 0x1c7a03cccbf032d) (w 0x219a05ac6ff02ae 0x7cc03c85c30486 0x4f4237835306ae 0x11cc0fe800300aa)) (q (w 0xed443340798002 0x313c09e846f06aa 0x1c2c0ab872a81ab 0x1e416180d481cb) (w 0xf3a03cc0550002 0x15409e80790592 0x2ce2000c00108de 0x334c2d840559b7e)))) (q (q (q (w 0x1e6203cc7e10fbe 0x2d22000c2ad0002 0x3a626080d5883a 0x276a07dc0890215) (w 0x29c207ec43d1372 0x5fc1aa410b8b42 0xe9439d415b8656 0x6e634788450f5a)) (q (w 0x94e0bf8237069d 0xe1a12ac17f1565 0x15a463a42ad942e 0xcee40d891b0627) (w 0x1b9a1adc99d1235 0xe7427f891b0776 0x47c01780350c82 0x1a3c42281fd0122))) (q (q (w 0xc4c3a3437788fa 0xddc28184ff0e8a 0xab61c38437055a 0x1cea189ca1706ed) (w 0xab615683778296 0x6e615681b908f1 0x2441bcc8bd023d 0xab423c868f108a)) (q (w 0x29c43a241b98372 0x13fc3a385030b42 0x20320dcc3770372 0x140c27f88050216) (w 0x1e1407e87c28217 0xdde0bf8a8a855b 0xf721d2c1b91bb5 0x2bf21e7c0390622))))) (q (q (q (q (w 0x141415643d1865e 0x40dc83d39bbe 0x244201814b067a 0xf5c1b5886687af) (w 0x3a448d43dd859a 0xf8e1f0847303fa 0xcf40008b371a96 0x10e6166855f0162)) (q (w 0x1304599827b0761 0xec62af82cd13c2 0x203c3f483a5004d 0x13e41d884499026) (w 0x2c425083e3099e 0xe0416683e10296 0x100c0dc843907ba 0x19ca1d8c33d0002))) (q (q (w 0x20143f28801074a 0x100c0dc80910296 0xec4281833d0002 0x165448d43b18872) (w 0xb341d8836b0baa 0xcf400081fd0abe 0x1e3c0e0819c86d7 0x13e440687e71016)) (q (w 0xf5c1c08b3709fe 0x52c19e80010372 0x15941b580910806 0xcf4000861d033b) (w 0xeec3d486e086d7 0x47c0178035073a 0x280a1d8c68f108a 0x1fbc37783dd806a)))) (q (q (q (w 0x248c1d28255102e 0x2c423983b108f2 0x6e41b580910296 0xf5c19e80010806) (w 0xdac0a5844887c7 0xcf400084030372 0x13fc28183d70702 0x1ddc4ed443989f2)) (q (w 0xb0c1d287970fde 0x10e41d883e308f2 0xcf400081b907ae 0x244201814b0162) (w 0xc360ca830c8373 0x165c2a2886b10cd 0x228c4ed43a58372 0x1e143e187cd163a))) (w 0x100c0a583a50a0a 0x352a1b5c36b0122 0xcf40008a7110d6 0xcee0fe833b0b2e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1004403328727646255),(1,123160269013145),(2,1085473625686343853),(4,170161123746613011926532778396934891323409),(5,75264709114053204439924888),(6,626472924587480438006806388888),(7,869295894427852957),(8,15772114990),(9,8892199937223408484509),(10,693282995252667918627511648273),(12,134702188298408),(17,37782510797047329315872797),(18,7707625169460437423097580949741640),(19,19109802627395240610011181250073182240),(24,75264709168096399968370840),(25,1966254),(28,927828394320977935),(29,15906078861),(30,139104932847730),(31,9076649367411359146150),(32,864774697848676383),(34,19647258389713345988182033),(38,13892968607),(42,74357866981713966171349158),(43,15772115047),(44,609136019462945982943715492008),(45,76473708765660331705270440),(46,871575681714698272472981307409),(47,114910240563337),(52,609139949467997421818090864792),(56,309514329630138465305336471574),(57,711652310518341665),(58,1085473625350676640),(59,1544764912113598486),(60,940910601334199779885021052988),(61,309519770017737215563647942678),(63,69289822828910869351608530264234631194),(64,1121502421430018193),(74,8264843959342521901073),(75,139104396075195),(77,139104127402031),(78,15906275496),(90,7600761203479598972961),(94,1094475326778867880),(97,139104127402158),(98,623997044508770051025085538473),(100,6973684499365963677840),(106,75264192569184843982102680),(107,1040430481714544807),(110,1139545961427378383),(113,337600321879067085724460389874058748608544),(114,8855139800492855271457),(116,616566985868155844337977450648),(119,1126021967331680415),(123,76472675473257231524511897),(124,711654513232846881),(125,56826155070416369027842188),(126,309514329630174494102355435542),(132,14832607381),(133,9298158932675695444015),(134,8117288054694580748432),(135,609131788111892356002198266006),(137,1121528813870096557),(138,66497856865312223794495628),(154,8191178615430451511449),(155,8191142586633432547473),(173,869291496716869777),(186,8892344075504718176401),(188,614085967227482249434072531092),(197,29319808829410534100279318),(198,596754805312387332284288794768),(199,222104838832168),(206,343045005071643560504293466108333071261721),(207,1116992773347090489),(208,7140032177226189380179673486155808),(215,128108541165735),(217,1085494517682217105),(218,1116998270905163831),(220,343036697254685605380818588510066760212505),(221,1687659),(224,309514329630174494103362068497),(240,6715326495140123959319),(241,135255433879721),(242,12550225966),(243,127008559800489),(255,869295894964707473),(256,596758433196655324194147631256),(257,122601586933790),(258,14966579278),(259,1884207),(262,100067437764751),(267,14966702239),(268,14966579290),(270,1004402778501988382),(271,76473708765686720051503283),(272,132502963724369),(273,129205167095976),(288,122601586679838),(290,16107815086),(292,1080969475564880016),(293,76171514222288910711308504),(297,7121289990348513452177),(298,1085473625417687185),(303,1126035163081818294),(307,131955355140143),(310,5821668117791996939387748397580320),(311,131951998918686),(312,111829881506892948957519927),(313,609124836899114547624117919916),(325,9298244509318241558704),(326,11437499272096421175334),(330,9298212975316300472413),(340,9076888057641786720406),(342,36225641522068786905825204900550926358),(343,40213568947856379915996929395261825056),(344,869295894427836569),(347,74357424237336549066604694),(349,1085495066230128813),(350,16309379245),(352,2332704912893443004169322554933273),(359,7160314574134274995476333578158111),(386,1085473625149415596),(388,130307832815790),(389,9335137998015349399721),(390,76473782579687914745634989),(391,123159127523375),(392,1080977169931051089),(393,302207300038037680437659620822562770247705),(400,106115489833113),(408,106115422724249),(413,76472638696880818103263279),(419,1139548710609158337),(422,139104932995265),(428,1121528814004191399),(429,138554573021358),(434,869297544232173721),(436,1085473625216540847),(437,280424741741232928103557660742621409304601),(438,27506272503543844001349638),(441,9335178535360066453677),(443,1085473625686122641),(444,10552537523080740986902),(445,8633945489401927565418),(446,9335137998015349260457),(447,1121502422503948460),(451,1687599),(459,123708950962321),(461,72846082666500565433180175),(465,1135029709966098510),(469,8265069165717538734161),(470,131957033582773),(471,7896044218846057586715),(472,32247067415616436060555195597556144425135140757526),(474,1085473625149415592),(483,869296445190471852),(486,41875590750153054087913185793009901600),(487,39881018441158405753972531368120541206),(488,1139516820946133137),(489,41875103942605960875875789322206830614),(490,133605629575350),(493,5801279225698446264863704062746656),(494,2332702436106670014641409597054993),(495,126458199416918),(498,12618090910408166268998),(505,9076798002144061350041),(507,9187586557925647900822),(510,9335137974922652352681),(511,596754805902741702082668232856),(514,15503974566),(523,337600321879067103255729448693552132775968),(529,711654512695975969),(541,133605629599925),(545,9298122867041077305433),(546,94909975115774106667286648),(547,1121528812326486185),(570,1414199006430748701),(575,2535600817008393658009086796701713),(582,136902151184556),(590,963870386016215063),(591,3911169165215450349574),(595,94909975115756512602194040),(596,824254950418817166),(601,9298275991627162722397),(604,13872496542763753201752),(605,1013416031379914905),(613,9150670554527931170984),(616,708177871660773671217211375630),(618,69293514628534381390676508779802746962),(623,1013416030842986649),(624,72542670448848202592682128),(625,869297544567718041),(630,76473561182725831608721580),(631,623996742093032377854448730280),(645,1139516820744831129),(646,9076626847212990881945),(647,1080963428250927248),(656,596758433233548811791408177292),(659,940939013525403965817992208413),(665,1085473625417654417),(672,9298163401634934923350),(673,1917102),(674,15705161775),(675,708166385832406592823859871770),(683,76171551124786456609325234),(702,1139516820946329760),(703,123159933321309),(706,1139544861982597307),(707,85771571437601),(730,1121502422503882920),(732,9150620988537844391975),(733,136355146301487),(737,702645114417979425),(738,9335178535360402374876),(747,869289297358069913),(748,9187586566722344911032),(751,34456525915544702910005266),(752,76473782525634822068994204),(754,128654538801320),(755,3449143),(756,594269556427689981026525053072),(757,3514655),(758,3547451),(759,13651153631026661179442),(761,9150512885652569923662),(762,126458199195695),(764,623997346740450137962551124151),(765,3449113),(766,3547417),(767,626473226007251566529195868316),(768,76171514199740671709274281),(770,12765583798204147130397),(772,3121439),(775,869298643206906009),(776,131956429406304),(778,131951864963100),(779,220455571390504),(781,3187015),(782,139104530186423),(784,3383607),(788,869298093920878737),(789,2892087),(791,1292586425543950368),(793,3547447),(794,3383611),(795,3416379),(798,337600321554395023874052730658103417364496),(799,131956428505135),(803,9335137998013805789329),(805,3547457),(806,29319808829440772280672285),(807,1139548161054245032),(808,131955757334575),(810,8523265060698026549423),(811,3210003717240777842713),(812,871584748658467005220858331168),(813,3579064710499651502097),(815,9335174032858675601589),(816,12618009843415447429145),(817,869298093786652817),(818,777492239024432028772729323570),(819,3579060201952221806617),(820,79171347030041),(822,1425487),(823,2810177),(825,284755528881373903497283764246),(826,3514711),(828,3383643),(829,2842911),(831,3514715),(833,11585118278274758623261),(837,3514721),(838,86441553801713006451875865),(840,2089306092920087586909012038434833),(844,85768416796697),(845,85772108308513),(846,11806208973589243494429),(848,13688047119174080364604),(849,3416435),(850,3449203),(852,871585957584250565214088134688),(854,37783211917454912755327005),(858,36574286124867380446691360),(859,4464634531228745654297),(862,1139543212647907409),(863,86441553801710807428620317),(865,3416445),(866,1966127),(869,3383667),(873,15436726385),(896,711654509138894875),(952,9298275989428407902297),(981,83571004678233),(1037,16108011694),(1038,3383583),(1039,2629919),(1040,1445673074652561430),(1041,74961665682618988334882871),(1044,3449209),(1045,3088705),(1046,1544752266454679566),(1047,1855602349998571552),(1049,2892063),(1050,1589788262728384526),(1051,3088695),(1053,1589839391898198045),(1054,8855473062466563088465),(1055,1107986123713880115),(1056,136355952591079),(1057,9335119933581074186256),(1058,3547423),(1060,9335178533709792370861),(1061,8855419025868775497821),(1062,792347517355601883927392223264),(1063,9150589446846235230297),(1064,12987016787981636935697),(1065,16108044518),(1066,10551947470165694996494),(1067,86441775180659589822799886),(1068,1008911880251637793),(1069,67405658070711260083896476),(1070,138555110105273),(1071,139105000128685),(1072,37782289463144991374442527),(1073,1013416029701980302),(1074,1139543212648366288),(1075,16107814959),(1076,1139533315969605789),(1077,139105000104171),(1078,47524079486250547640523421628393324575),(1079,869296444452176025),(1080,3121505),(1081,9298010295746184970396),(1082,1445708812606111776),(1084,1139516821281800360),(1085,2892123),(1086,1425515),(1087,2842939),(1088,2580767),(1089,86322065391674),(1090,869298093786661009),(1091,9298010295745849467036),(1092,76169447916704787734986908),(1093,15436726319),(1094,9335178522163108225184),(1095,106115288629401),(1096,133605361385687),(1097,36574286156372784414244886),(1099,9298086840441269624910),(1100,968375087236792470),(1101,567643165294171455864021997211713983176735),(1102,2810167),(1103,1292563883072208918),(1104,3449175),(1105,2810143),(1106,26599578080272879938953242),(1107,3383639),(1108,3088727),(1110,10588949044705714552854),(1111,869298093920985248),(1112,1139516820342284448),(1113,113259898593304),(1114,2892119),(1115,128105185640615),(1117,106114953126063),(1118,14899863567),(1120,9334921794992907550880),(1121,131955221053470),(1123,131951864700956),(1124,106115422945453),(1125,9187573042176412975271),(1126,9335178507319298637978),(1127,135256306770143),(1128,102815008776282),(1129,1085473625686343855),(1130,137455464095951),(1131,3416411),(1132,2842967),(1134,12765664863547799822362),(1135,9298028305192797995054),(1136,9187528005075795230806),(1137,132506654793897),(1138,1108018014987870377),(1139,136904835448911),(1141,1121520015226888345),(1142,1085473625686253728),(1143,1139543209829310624),(1144,16376553695),(1145,26599578080260235488075790),(1146,1966310),(1147,131957100101662),(1148,126457662914590),(1150,128656686170142),(1151,8929061886975671803965),(1152,113262583988288),(1153,132505111232685),(1154,1121524414145609758),(1155,122060220588182),(1156,126458200178774),(1157,12013764757),(1158,8265123215508995563547),(1159,1085481871218122919),(1160,9150670557827942449320),(1161,128656686448704),(1162,138005152481459),(1163,869295345141883022),(1164,8486340030308973068315),(1165,16108044462),(1166,1139543212782108844),(1167,128657893621807),(1168,128657894260832),(1169,1135030266030686301),(1170,1414199006430732314),(1171,1116994424628682904),(1172,11806208971939372072977),(1173,135804183306390),(1174,76171219020335034714685615),(1175,9298244509318241452204),(1176,106115489964192),(1178,1687726),(1179,37783211921949166198521888),(1180,157783945601050),(1181,1126002723596443802),(1182,3121529),(1183,995415377369866427),(1185,13872496542762679066649),(1187,113811198697502),(1188,9150639008432972570679),(1189,138555110080629),(1190,16577650802),(1191,135797337145398),(1192,4464580488031405129753),(1193,1053944579131490446),(1195,76473708765660331705270445),(1196,5111763965556690314089785361506460),(1197,76171218835662161023672476),(1198,16577683610),(1199,137454725578926),(1200,3121467),(1201,14020088509751603503133),(1202,8892393616199191494800),(1204,1589837195895308344),(1205,1139548159443116093),(1206,1139543212648267957),(1207,7084261359569871495198),(1208,136352327213111),(1209,9335169529810549293230),(1211,1139548160517701813),(1212,9335178537559559864540),(1213,11585073225236054728730),(1214,1085473625686335657),(1215,238048294428722),(1216,15503007783),(1217,34457559077345613054541842),(1218,9298248997517256466510),(1219,1693481561116835896),(1220,9335178535359059861691),(1222,3394610777814605455386),(1223,37783101309053561691414554),(1224,9298140877039728304144),(1225,133605361377434),(1226,7084401006900703273116),(1227,9298280544713001730264),(1228,13872496542762007986201),(1229,9187586552975295127721),(1230,138554573152475),(1231,132506252460239),(1232,15839617211),(1233,135255433855150),(1234,126456253759655),(1235,106115020226720),(1236,74960522106096258303393944),(1237,1121531562246783191),(1238,74357424237336549335089320),(1239,1139548160517701693),(1240,8043744272225300602907),(1241,12987016787981636993041),(1242,1121531563521802409),(1243,15705161902),(1244,1292586425544015904),(1246,10551929440923711389721),(1248,16308986039),(1249,27808651491856696322809878),(1250,135255433863343),(1252,16926990841650492131688462),(1253,8855419025868774957083),(1254,9224358428539813773471),(1255,1693488158186733656),(1256,1693488165703065688),(1257,8228067599425534058550),(1259,16175079631),(1260,1121528813870252208),(1261,10551947470165694996502),(1262,869298094524833945),(1264,1121530463808970936),(1265,104576031414278396255133725),(1266,1292586425275514912),(1268,10551803340134145040406),(1269,869289846577012881),(1270,133605562474679),(1271,5756068777307792465944),(1272,1139544862452711644),(1273,62870636630567371377090700),(1274,127008023109782),(1276,29319845736440270149648410),(1277,8191070525190499868814),(1279,1544765462205054998),(1280,26296202859679909463449626),(1281,284753715345052483775252078606),(1282,29319698112917294823981078),(1283,12987052816778924392473),(1284,126455716888743),(1285,1139516820946149533),(1286,137455463710834),(1287,869297544769020057),(1289,70124486732194071539024016),(1291,14899863633),(1292,104576695564619044209549341),(1293,1013416031648391321),(1295,135254830145625),(1296,29319845686869884500393998),(1298,10551929453568162258970),(1299,136904701575337),(1300,136904701305001),(1301,1126036812349235381),(1302,1121530463808970968),(1303,1139547611231781084),(1304,1414180314733232159),(1307,623997044508873633816582217907),(1308,29319845722928921377816598),(1309,1135044561695850739),(1310,36574286156395326617550880),(1311,106114683740217),(1312,9224241334399142174874),(1313,132506990280809),(1315,36574286084320138514137113),(1316,10551893412126692425745),(1317,1121530462130938039),(1318,14430109903),(1320,15101198543),(1321,10551947485558790660121),(1322,1139540462862344379),(1324,9076626847213796335785),(1325,37783212025546253091168285),(1326,2535600816705940878192147867844633),(1327,1292583676697788442),(1331,12654610566797003505678),(1332,14020088512500852293692),(1333,2213875018267537621006),(1334,36573216146123571549315086),(1335,6957492967278382196123699555794976),(1336,137454457438391),(1339,10551929440373620023313),(1340,1085473625619144864),(1341,1085496718383251629),(1342,12765709898993713274909),(1343,1121528814205984944),(1345,1135043462049980639),(1346,869298094457725081),(1349,1085473625686147217),(1350,1135043461848588519),(1353,16309354727),(1355,1715924790516842528),(1356,37783211944482009621430304),(1358,139104396091498),(1359,1032517559704625620428763398204),(1361,9224358428539813773469),(1364,8043708243427744768027),(1365,137455262818526),(1366,138554573152443),(1367,1094477526137757862),(1368,65288783471745004876275848),(1370,1121502422705299632),(1371,37782916796576830268604448),(1374,137455665471710),(1376,1121502421899804825),(1377,9298280542513911357656),(1378,1139548160517701805),(1379,139103993299117),(1381,11806479192865622130720),(1383,1139547610493149365),(1385,1139547609687875765),(1387,609139647863727313067294752937),(1388,9335178530961013186717),(1389,1139539913106366621),(1390,1121523315305275561),(1391,9187586561773535633577),(1392,134706416238771),(1393,135255702618299),(1394,309514329630174497402702397472),(1397,10551785325185745502233),(1398,9335178535360469106861),(1400,73450729886136926427529384),(1401,932332544577454225),(1402,76473745663680668939780273),(1404,93696068076206599713513494),(1405,10551929453568162258958),(1407,1121502422705299616),(1409,1085495067505270953),(1410,103916332564659),(1411,869298093987979421),(1412,1085497268072095913),(1413,15772115053),(1414,136905708413159),(1415,9298280541963685331113),(1416,7140032177226189398194071995605024),(1417,16712081639),(1418,6862891406993494630427),(1419,1085497268139008167),(1420,16107815019),(1421,100067437822119),(1422,12618090910408166268950),(1423,133605629583541),(1425,190769294434330),(1427,9335174032858675609781),(1428,16926990841650492131713038),(1429,9335178534809304006837),(1430,9187586561773535764649),(1431,1085495618804547756),(1432,1080961229026295952),(1433,76171514222288910174060724),(1434,76171514204269010885206196),(1435,135256239595742),(1436,74357866968202067710476454),(1437,37783211944479808718872593),(1439,8191178615430451503246),(1442,133606435250398),(1443,12765561280206010277917),(1447,14698545359),(1450,869290946491195534),(1451,14020088505352482938909),(1452,29319808829438021958082586),(1453,9335178535359059763379),(1454,12987070831177367224400),(1455,1139544862318485724),(1456,135255836942558),(1458,29319845736440270149992480),(1461,106115020071065),(1462,869295895300276381),(1464,869295894964723857),(1466,1414199008578461725),(1467,10551947455322220896270),(1469,16510672935),(1470,74357460847045685239275542),(1471,9150670557827942441133),(1472,15704998057),(1473,135255702618331),(1474,1896081971361939512),(1475,1040432681274695830),(1476,1126035159256580210),(1477,75264709168105197135134888),(1478,1094495120404201654),(1479,74357867166361550826356886),(1480,139104731619550),(1481,76473782561663619087958172),(1482,111829918476942290041921591),(1483,1085473625619234989),(1484,13872514559911175979064),(1486,1697925786780926012),(1488,16980582643),(1489,1108017465366216870),(1490,12617969311018801094687),(1491,106114214731921),(1492,8191196629828961018006),(1493,7600896314770914394139),(1494,8855274911783164182555),(1495,12987070831177165439005),(1496,26296202859679909463449614),(1497,136905574211819),(1498,15705022650),(1499,106114684657824),(1500,284755528881373903497283764250),(1501,102816418226344),(1503,9335169527061300076717),(1504,37783396497499936803749944),(1506,37783396492986989851140125),(1507,37783396492986990186684445),(1508,9335169526511208620205),(1509,999920078253678749),(1512,1013397337601654926),(1514,135252212441174),(1516,9150566928848098377817),(1517,122060220588191),(1518,14429905055),(1520,96217938911248),(1522,1108007568553730207),(1523,75566792796825545541599386),(1525,9298248963432396005392),(1526,76170628670473785845219484),(1527,1139547611231781052),(1528,12081045672),(1529,12416614577),(1530,75564985015906322005360794),(1531,869297544769216672),(1532,626473226745220408669849903276),(1533,869298644482097320),(1534,138554572759146),(1536,1121502421899878560),(1537,76473782561672416254722220),(1539,75264709168105197135134887),(1540,5111783788617652277633343510970535),(1542,1139516821147680944),(1544,9335174003719671251113),(1545,1121523865061089449),(1546,9335178535360469491900),(1547,12765628834750780792858),(1549,9335178535359059763357),(1550,136355549880505),(1553,1121531562649051305),(1555,9187347846252058771629),(1556,9150422813659485626426),(1557,9113475282316537806894),(1558,136349643120727),(1559,9150404799260976144438),(1560,1121523865061171383),(1561,15101321246),(1562,103915929870504),(1563,1008923974476701785),(1564,1117015863091470423),(1566,869295345208991904),(1567,869295345141883040),(1568,1117015867252736089),(1569,7896134288640320413774),(1570,9076901567341157327014),(1571,122058072834134),(1572,123708011454494),(1575,12685050024),(1576,1139516820946280621),(1579,1085495067438088337),(1580,75869024256231153060970662),(1581,128104850071694),(1582,15503909030),(1585,842273747646120104),(1587,11745353806),(1588,139104731513019),(1589,65288783476248604570755208),(1591,15571149015),(1592,100615985487958),(1593,14430101646),(1594,135255702593743),(1595,127008022905006),(1597,74960522106096258035064984),(1598,1139516820879220912),(1599,139104396091578),(1600,9298086833846011830353),(1601,7600761199081552486428),(1602,15705358510),(1603,869298094457921712),(1604,7121289989798959087784),(1605,869296445190406312),(1606,106115288719532),(1607,824257699600760999),(1608,1085496167016906928),(1610,133053592060083),(1611,9298194954321929101383),(1613,74962293200719305961242792),(1614,74962293209700666021634215),(1615,75264635363083714307678375),(1616,1139516821281865896),(1617,8265118726757004017815),(1618,864787346393514048),(1619,7084252339176946802713),(1620,9150693078025169600678),(1621,869296445190439072),(1622,999913480378507409),(1623,869298644012302493),(1624,106115557032093),(1626,788217355628560400),(1627,309521584070576445756906119185),(1628,309521584070576445756839010321),(1629,133605562736823),(1630,1884267),(1631,869295895300268189),(1633,9187586561771723751605),(1634,9187523484988258820246),(1635,15503646895),(1636,114852565094406981989916701),(1637,9076626847213796335791),(1638,846818694760842776950768074774),(1639,846824135148410040490903928854),(1640,12765628834200420999194),(1641,9298249001915302977622),(1642,1139545961963888818),(1643,869297544836341935),(1644,6973711534159880831126),(1645,1085473625417834669),(1646,72845492303137862524829848),(1647,62871780364736984255660168),(1648,106115557187752),(1649,9187564022332975931565),(1652,15704957102),(1654,76171551124784803315351730),(1655,968375087236792473),(1658,137454054768859),(1659,1058466323385245879),(1660,626473226892803397595906343085),(1661,623997346814250652547216195758),(1663,309521584070549423607439925273),(1664,73450729886136926427553966),(1665,133049296560245),(1666,9150666051476381884584),(1667,869297544769167533),(1670,869298094524981417),(1671,137453652009114),(1672,137455330025687),(1677,76473708765686720051503284),(1678,103367622207080622914215958),(1679,5132063721132225743661129644015788),(1680,42041866010943438212262158025358778540),(1681,76473561182700542774075564),(1682,1121520016837296279),(1684,5132063721132225743661129644015793),(1685,8523400165938068603055),(1686,137455262425266),(1687,8523238036351483216022),(1688,15503646889),(1689,623997044508990757093707776169),(1690,137455262720215),(1691,137455262687439),(1692,76171514204268461733347497),(1693,8265123242997524987979),(1694,138005421367527),(1695,11437499272096421175318),(1696,1139513522210095258),(1697,133606435176631),(1699,1916975),(1701,15705358383),(1702,981870484633411611),(1703,86446239585456102966550542),(1704,1139547611365474472),(1705,1917158),(1706,1139547611231748280),(1707,7896044219949998620695),(1708,279803768724178316658479456278),(1709,11437373169657520111647),(1711,135254830145559),(1712,11806208974138932191257),(1713,9187586540330844307622),(1714,9187586561223779950761),(1715,623989487689357258621719888020),(1717,86441553675605619815735313),(1720,129204697292968),(1721,106390084321065885076029457),(1725,9187586568371209437337),(1727,9298262498974652268700),(1728,1135011022429954204),(1729,1418650926796947470),(1731,73751411801025943633633433),(1732,1139548159443697837),(1733,864795044787683484),(1734,1139543212648267893),(1736,11843327642267988451354),(1737,76473745663671871773016216),(1738,1004420375318806606),(1739,1139533316036722861),(1740,139104933036275),(1743,9187347846801076322464),(1744,14020088509750865256508),(1745,136902151209120),(1746,1823983689688825871),(1747,1139543212648169648),(1748,9335137998014946607249),(1749,7896026205551489368087),(1750,1085495067505336489),(1753,10552217703737335218207),(1754,5111783788617652277633343510962343),(1755,8228189223007846523046),(1756,1139548160517415093),(1757,76473745650164369345388712),(1759,1107989424464371878),(1760,86441553765684210439553055),(1761,609139646203511338684223185065),(1763,616566985941803192001534238888),(1764,136345952133207),(1766,9298248970029465772060),(1769,136355147006072),(1770,133056612122738),(1777,8357145076113027251948350610014240),(1778,609123023399700154339734945960),(1781,13651113095329869389874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1951303 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f21d2c59510d5 0xcf400083b1142e 0x244201814b0162 0x15a440d433b8676) (w 0x246c2ca83b18baa 0x6e41b5833b07af 0x6e619e800103fa 0x100c1e6436b9382)) (q (w 0x222a1e6c14b0a0a 0xf8e19e800114e2 0xb0c18a8aa307fd 0x26842738c63032e) (w 0x11cc5388d4b0b4a 0x1694058833d0002 0x10e60fe835b0372 0x2014400843d004d))) (q (q (w 0xa5433944498fca 0x15a457187e71012 0x428184ff0892 0x203a14ac505067a) (w 0x115e40987e900f6 0x10e414a44bd89f2 0x244201814b06d6 0x15a4571436b8372)) (q (w 0xd4c07f83fe8873 0x65c1618ce912da 0xd341868c6305f6 0xec42d5c31b0b32) (w 0x6e41b585991382 0xcf4000847303fa 0x16842a241b98162 0x414189436b87c6)))) (q (q (q (w 0x8fc1ab83510672 0x100c0a5833d0002 0xdac16481910326 0x4160fe835b0372) (w 0x238c28184ff0891 0x67408284bd0a0a 0x6e404884030296 0xcf4000861c820b)) (q (w 0x219c1d28544833b 0x4141eb81050676 0x41619e800103fa 0xf84058856500d1) (w 0x1a608281b90592 0xc4e1e685a507c5 0xd4418c8cdd169d 0xd6c164823f06ae))) (q (q (w 0x1a418982950162 0x244201814b03fa 0x2f2a034c1050372 0x8fc1d84295889e) (w 0x4140348599181a 0x40fe81b90592 0xcac3904069867a 0x1e1c11c802306a2)) (q (w 0x2eaa082c1970fc2 0x6e608f811b0086 0x2242189c0690f5d 0x10dc08d881d105e) (w 0x2344c9842f01a6 0x42ce856507f2 0xc4e0a58313067a 0xd4c1a8823d0311))))) (q (q (q (q (w 0xcee0c881930672 0x235c60b8b370fb1 0x39c21e8dc10c16 0x1f4c3f087870f82) (w 0xdae1668b8a86b7 0x17521d8c43d1ab1 0x15941e6c33d0002 0x320402e86e087af)) (q (w 0x2074342847d0d52 0x1fbc5ec805c87c7 0x17632c81a11322 0x18dc3428a070889) (w 0x11cc491860b103a 0x134626887ee888b 0x17601c883500b9 0xab63e885f30559))) (q (q (w 0xab22edc327032d 0x226404685dd8a0a 0x94e19582528bc7 0x14dc1f785810955) (w 0xa6c25a45818aca 0x16062b2858107f2 0x178e0a580b10bc5 0x9540218445023d)) (q (w 0xa6c02e82ad1952 0x17c60a580b1011a 0xaee11c82bb06a1 0x16042f185f107f1) (w 0x1a42b2831306b6 0x178e19e80010296 0x10c08f815b0889 0x1741568197046e)))) (q (q (q (w 0xd6a0adc14b0162 0x52c034856507f2 0x56c046833d0002 0xc4c2f182c3059a) (w 0x1ec41678782855b 0xd44195892308f2 0x292c1b5823907f6 0x26b412c852f032e)) (q (w 0xc4c23981fd059a 0xab41eb814b0aca 0x56e6af815a859f 0xd6c0fe89ad04b2) (w 0x52c03485650626 0xb3c156833d0002 0xab4161815a855b 0x1594189835b059e))) (q (q (w 0xcf4000814b00d2 0x8fc26381cc82b7 0x741f783fb079e 0x40468d2d0536) (w 0x761648565067a 0xfec1e7823f161d 0x23400e859b07de 0x11cc19d808107f2)) (q (w 0xb242b2833d0002 0x8f40ff833a803b 0x7346af805c839b 0xd6c0ad82c9003a) (w 0x2c419e800108e6 0xc4c2b280690296 0x102c2078982803b 0x28c4213847900fa)))))) (q (q (q (q (q (w 0xdd431b88d70d0a 0x270c038860b103a 0x39c21e814b13b6 0x1a2c6b986de80bb) (w 0x1c8431d87db04a6 0x65c0118a31020a 0x234152824d04b2 0x1f4c3f0878700ba)) (q (w 0x1762b285230296 0xd5c19581f90401 0x14bc1b58239156a 0x16044d68259032e) (w 0xcf400081fd07ae 0x145c63741058aca 0x736193835102b7 0x7340ad8caf06a1))) (q (q (w 0x52c222837882b7 0x56c2668c6e839b 0x7f44d68395039a 0x4034831300ba) (w 0x56e00e8565067a 0x56c14d8c5d1a95 0x159419e8001166e 0x74034805d020a)) (q (w 0x7604680b10626 0xd4a082c3bb1499 0x56e129817f0bb6 0x402e801d07f1) (w 0xc4c2b28069067a 0x17642e8536803b 0x1720e6c17f13d5 0x159400e82cd052e)))) (q (q (q (w 0x20ec0e6872080bb 0x10f40e084790dbe 0x1f843c381971882 0x52c05884730fa6) (w 0xcf400083f883ff 0xb340ff805d0aca 0x1a4189801d0586 0x1b8407386d6803b)) (q (w 0x17608f811b006a 0x40fe8b3703b1 0x740c88565067a 0x7fe0c98cec803b) (w 0x167c2b285f90549 0x270400e425384ba 0xe9c1ca87c0803b 0x1c41d080e90fb6))) (q (q (w 0x11cc3f087870fa6 0x30c41fd83d281d3 0xec43dc42978982 0xab63df87b10f5a) (w 0x624167c327190d 0xc4e0ca84e1048e 0xa5e0a582970559 0x1ec403883a11499)) (q (w 0xa5c156c7830f7e 0x455e85a101d2 0x1a40a580b1067a 0x3a616681fd135a) (w 0x263a14bc3c50729 0x1edc38e844b01b2 0xcee3c187bf0f72 0x151469e829702b6))))) (q (q (q (q (w 0x7f44d680e9079a 0x23419e800108e6 0xf8c08f40e9859a 0x90c28b83950072) (w 0x17542d084b506d6 0x162c046833d0002 0xe652583fb059a 0x2784189817f0675)) (q (w 0x2bfc166847303fa 0x9ec55a80391a96 0x3a414d826304ee 0xe600e814b0162) (w 0x1f0463a80fd0fa5 0x1f843c38c410a0a 0xab42ee40e988e6 0xcf400085d50b42))) (q (q (w 0x1a4046803901d2 0x1f6201cc0b10296 0x32c410040e989fe 0x145c288835106ae) (w 0x40748c6f072a 0x3f603480b1067a 0x7f448d415b8a8a 0xa5e31b84a68403)) (q (w 0x7f44d6815b0401 0x3174074415b8072 0xa6401c80691a96 0xe40ec415b82b6) (w 0x7f40ad8263032a 0x33145994039803a 0xfe43d7415b859a 0x1f0a0ecc33d0002)))) (q (q (q (w 0x762156c78507b6 0x1f6a01cc03900d2 0x15a42fa41d987be 0x1a401c83138ad6) (w 0x64c2b48ad68073 0x15ac2af87de8677 0xe40c881d686b7 0xa6425a403983fa)) (q (w 0x3f614c80fc86d7 0x95c17a8005032d 0xfe214cca71054a 0x15143ec8c5d01fa) (w 0xcf4000843909fe 0x16207ec03900d2 0x151202cc2cd19c6 0xdd619e800115c6))) (q (q (w 0x407e8ae31a95 0x246a07ec039067a 0xcf400081fd0872 0xe9e464819686f3) (w 0xec607e83790071 0xec41e7c1fd1035 0x132459940fd81fa 0xec616689ad04ae)) (q (w 0x20f43748beb0971 0x316453843d38dda 0x8fc1a88193034e 0x64c69943d78592) (w 0x70c62c43df8592 0x6241ba85d518ae 0x8fc1a883570632 0x64c19e800108e6))))))) (q (q (q (q (q (q (w 0xde440d43758592 0xe407e81fd06ea 0x318a00ec01d0162 0xe61a882fb047e) (w 0x7603483130039 0x1732002c32d0009 0x1a1423c8437139e 0x174306881d1052)) (q (w 0xffc1a883d10a26 0xd1c25b859708e6 0xd3400287bd10f2 0xcf40008a7107ae) (w 0x311c0ce808d06d6 0x2e446a5833d0002 0x1a400e833d0002 0xff207ec0b10296))) (q (q (w 0x3f41a3c5ab0592 0x2c423981fd033a 0x3f60348313003a 0xd6c2398a1f1881) (w 0x10441a6833d0002 0x7403480b101fa 0x3f6196837280d3 0xd42189c549180d)) (q (w 0xd6e15189ad037a 0x8021b5c5951579 0xcf40008a710b2a 0x76034801d06e7) (w 0x3f62ca855301f9 0x1a40fe801d1035 0x8fc261892e803b 0xf7c02c40698322)))) (q (q (q (w 0x7600e873a80b3 0x70438143758dfa 0xf460a786da86f3 0x1f9c0e085330dcd) (w 0x32ec384878f101a 0x7f45a284ff1236 0xf8e00e833d0002 0x1caa0fac1f5048d)) (q (w 0x8e40987910046 0x1b3437c83790e21 0x2ad457f82430182 0x30c4599815b0506) (w 0xde62b484c113c2 0x8a1d7c3af0a8d 0x234152824d09f2 0x11e4347884500ba))) (q (q (w 0x7f4270817b1246 0x22f40dc402388e6 0xa94422808d023e 0xce423c82770d1e) (w 0xd5c30781f31246 0x11cc011818315fe 0x168400e837906ea 0xcec19e80010baa)) (q (w 0x2c720dcc56907c6 0x183c38e43798cea 0x6e409e814515fe 0x6e61f1833b06ea) (w 0x353c38c80db0f11 0xebc31e8035023a 0x211402e808d07f2 0xac449184790d1e))))) (q (q (q (q (w 0x1bf40dc833b08e6 0xcf400085d50b42 0xf4400e83e30ad2 0x17600e86fd0a66) (w 0x1e21d7c4f90e15 0x33bc361808d097a 0x11e413b8687054a 0x7cc15889230672)) (q (w 0x60c1a9835705fa 0x741d784730046 0x7cc2eb88c68047 0x4f40a2835306ae) (w 0x6e402e83af0046 0xcf400085d50b42 0xf8c19d8569003a 0xa0c0608afe8047))) (q (q (w 0x27846188b3302b6 0x1ca202ec5690982 0x202440586e71972 0x1e627f810b0f1e) (w 0xfe2011c0231a8d 0x13c426c410b814e 0xf8e0a2871c8373 0x16ea1fec4c11861)) (q (w 0x1bf41f980e90802 0x42b4801d166e 0x8c1fd83fd067a 0x1a14012847a81d3) (w 0x35ac305881d0d86 0x22012c43d029e 0x1bb439787ed01b2 0x92004c8190f2a)))) (q (q (q (w 0x1f843e9878719a6 0x1034200810b0dbe 0x248c00480258812 0x168437e85330562) (w 0x742398289099e 0x453885070ad2 0x8c1fd83fd067a 0x2492074c0e90676)) (q (w 0x351a0a7c60b0c6e 0xcec15840e981d2 0xffe19e8001168a 0x102619e80011689) (w 0x155428782831569 0xfec2c6840903fa 0x102601180e90ad2 0x2b0457f81f31afd))) (q (q (w 0x15a42c684090306 0x8c1ba83ff07f6 0x100427c881087ff 0xdd41ff83f30f5e) (w 0xfec2b4833d0002 0x802011c0e90046 0x1c1a011c02301d2 0x2e3a074c01d0a06)) (q (w 0x65c13d8a4b0182 0x325455a8aff0472 0x157c59b83df135a 0x7f4011881a87ff) (w 0xac40e38ac08813 0xffc204440b82f6 0x3a40fe833d0002 0x102c59943ff8046)))))) (q (q (q (q (q (w 0x2ce2204c55f16d6 0xac2205c55f1812 0x10360bd8357047e 0x201437281c10fc9) (w 0x2401285030f1a 0x2cdc2d0840d1246 0x11cc14485070baa 0x3a4267833d0002)) (q (w 0x7f440d802307fe 0x7f44af40098046 0xcac0eb40258b9e 0x26012800881d3) (w 0x75a0e0c2631359 0x60c1ffc357046e 0x740fe80090dfa 0x10365d381968013))) (q (q (w 0x1cec01180091a95 0x8e16586fc8013 0x1bf2004c01d0012 0x74004832f150a) (w 0xa9412682f0881f 0x129e0ce8008888b 0xdea25ec40103b1 0x16a428383a509fe)) (q (w 0x27a44ed872286f7 0x241bd83728a5f 0x1116046844486e7 0x7f41bd83731035) (w 0x42c3ec43738012 0x165c28284ff01c6 0x15bc1ba840f14e2 0x15a45c884a106e6)))) (q (q (q (w 0x129c19e80010012 0x7f42ca895e8217 0xf8c0858d4b0012 0x16ea004c73b081e) (w 0xb2c4e0843900ba 0x241ba84391236 0x1760fe833d0002 0xd5c0608c3103fd)) (q (w 0x2bc468082a50386 0x15942cf825d155e 0xdd4165805d03fa 0x30451b410b8012) (w 0x30241ab8d63054e 0x1641d88193018a 0x2416581fd0abe 0x1741ba810b0f7a))) (q (q (w 0x9740ff8af080bb 0x167c12e8cfa8217 0x29c20ffc4390ad2 0xa621b9c33d0002) (w 0x38c3ec83d7014e 0x169428284ff1236 0x283c21c81ff06e6 0x2419e800103fa)) (q (w 0xdd4165805d0ade 0x12b2071c5690942 0x7fe2b481a7038e 0x15bc0fe859f0215) (w 0xdd416580e300ba 0x168c6a5410b8012 0x38c00483cd0533 0x1b0c585896286f7))))) (q (q (q (q (w 0x14fc20084790d0e 0x200439387d70896 0x283c02e8503100a 0x42c00483750596) (w 0x17941bd856b01c6 0xdd416581fd172e 0x7f4071881b0012 0x14fc2008b3a8763)) (q (w 0x200439386e50fae 0x283c281840f900a 0x174071810b0012 0xbf41bd8ba70ad6) (w 0xb2c1d8823f06a2 0x38c0fe881b06ea 0x1c741658a0e80bb 0x241ba805d028a))) (q (q (w 0x97466a83a680bb 0xd1c59840e38aca 0xeba071cc0d01c6 0x11cc0fe80e3047e) (w 0x2402e8c0d003a 0x65c04b8ce881c7 0x30340fe85e9172e 0x3592085c00900ba)) (q (w 0x2e446978d290182 0x64c18d83530ad2 0x6f4557823f0322 0x42c11f881b181a) (w 0xcf400081fd01c6 0x38e004805d181a 0xd4c07181830df9 0x174004831b003a)))) (q (q (q (w 0x2639d801d0046 0x159459b8069001e 0x107200ec33d0002 0x2f92011c3fd0b02) (w 0x17b45ba405d8aca 0x1e3c40687290fce 0x248c23c84ff0d1e 0x29c42ce801d0b86)) (q (w 0x159459b805d1882 0xcf400080230012 0x7b455a401d88e6 0x2cdc00e8d4a8047) (w 0x762b2833d0002 0x56a02ec19112b1 0x15a41fe84c11946 0x1f8429387d281c7))) (q (q (w 0x42e3c387dd0e42 0x133c3d880270f75 0x19e4361810b0b42 0x1a3c34286870bda) (w 0x128462084790a0a 0x29c407185a11246 0x11cc004833d0002 0xf5c00785c317ca)) (q (w 0x7419e80010ad2 0x310403c40e38012 0x241eb85a7001e 0x453880e31a7a) (w 0x2f94239801d067a 0xcf400080090ad2 0x140c2828448801f 0x19e434785ed0216)))))))) (q (q (q (q (q (q (q (w 0x11e434386c30d0a 0x2f94071c4731246 0x24542e18a4b07f6 0xf7c0e089ad197e) (w 0x3c00e800903fa 0x42ea85a1099e 0x8fc0e04347867a 0xdd60b48cbf06ae)) (q (w 0x38e2398c4101c5 0x256c07180a9056d 0x16841a383750b86 0xcf400081fd0baa) (w 0x133c007801d0012 0x112c641401d804a 0x746a540e39902 0x100c3ed400f801e))) (q (q (w 0xe74188401d8e16 0x2d1448d42b78742 0x7f4007833d0002 0xd1e0fe800f1036) (w 0xdd637c84030f0d 0xdee37884030e41 0x7f40b480e906a5 0x15a45f240e98012)) (q (w 0x203c01387e8874f 0x42c1d7c50509f2 0x1a1c2f686790d86 0x248c23c868f0d0a) (w 0x100c381410b88e6 0xa9412686830cca 0x1a2c23d82b70252 0x16c436486c70bda)))) (q (q (q (w 0xdec1ba85c30606 0xfec221858d0a7a 0xcf400083a70216 0x15a425085c30012) (w 0x3c1a3833b09c2 0x3a4239892303fa 0xade1d786508217 0xcf40008be50011)) (q (w 0x310415b43758ad2 0x1684491810b06ea 0x11cc25085690baa 0xd1c007833d0002) (w 0x206c26780e90b86 0x3c48d800f03fa 0x7f41ff400f83fa 0x3e004800f02e6))) (q (q (w 0x3a615881bd1581 0x33e067810f003d 0x2bfc56080e9110d 0x96448380cf0836) (w 0x28c2b282a5054e 0x9e40bc40cf82de 0x28c1528be504c6 0x98c50482a081d3)) (q (w 0x3a42b48b6b06ae 0x3a60b780a30812 0xd4c1ab80c9110d 0x28c0b780cf01d2) (w 0x32402483868193 0x3c0b780a30272 0xcf4000847303fa 0x2cdc3db400f8012))))) (q (q (q (q (w 0xcf4000856509fe 0x19e01080668193 0x1fb203cc5a100f1 0x206439788150a4e) (w 0x252c2bb40cf8f2a 0x19e43618829019e 0x1a1434386890bda 0x1e449184790d1e)) (q (w 0xcf400084731882 0x4f4004816900f3 0xaac16582cd0192 0x29c45f280cf801e) (w 0x242b4833d0002 0x17540128d4a81d3 0x3a419e8001019e 0x7f44d282a8804b))) (q (q (w 0x3a4012856b0152 0x9600780c90012 0x4a067c32b11d9 0x1e2074c2c90586) (w 0xb2c16680c90b86 0x29c4074800f0556 0x240128bdb001e 0x81c362833d0002)) (q (w 0x1f442d082ae804b 0x14142a280b50f82 0x1245ee84731882 0x3a443981f700ce) (w 0xb2416682cb14e2 0xcf400080c9001e 0x90c00481731516 0x3e3628207004a)))) (q (q (q (w 0x338c6b1841d1195 0x155c05480a3059a 0x97459b8ce904a6 0x29c2012c5650b3e) (w 0x1662af80591a7a 0x1eec63886730f61 0x141420b4067811a 0x10e42508059027a)) (q (w 0x29c42d281fd004a 0x11cc007833d0002 0x2203cc00902d2 0x2f7403c40c997ba) (w 0x11843d640798012 0x42e2af8d6281d3 0x1bf2087c55b1ac9 0xa240f040a5814a))) (q (q (w 0x786233839e82f3 0x5d2129c59d1a69 0x156c611417588c6 0xabe1a6830c8553) (w 0x34e207ec19501f9 0x2a439d42b18326 0xc362638dc6856f 0x33e21a3c34d07bd)) (q (w 0x5340224375832a 0xc4e2ac8312808b 0xfca1d7c2cd1665 0x166c29843b18ad6) (w 0x157c1a343df8ac2 0x5160a2818a868f 0x2102062c55f0189 0xf5c645418b8ace)))))) (q (q (q (q (q (w 0x11cc0fe802514f2 0xff65fd835287e7 0x2401283d707e6 0xcf400081fd08e6) (w 0x1e6007807914f2 0x1b6c3de8cb70f7d 0xbf41f9c7bb0e3a 0xf3414e82fb07ff)) (q (w 0x164620817302d2 0x7f419e8001004a 0x24091816f08e6 0x248c0334123801e) (w 0x5a409e81230b4a 0x3c01280591882 0x11cc0fe833d0002 0xe2033c00902de))) (q (q (w 0x38c23c4039972e 0xffc01c40e388fa 0x164620816902e6 0xcf4000800f004a) (w 0x240b7847303fa 0xbe40d682a08073 0x19c03c8351047e 0xffc007803903fa)) (q (w 0x164620817302d2 0x7f419e8001004a 0x3c004816f08e6 0xb0c1118d4a804b) (w 0x3c03c80250592 0x32400780790532 0xd5c18a8304804b 0x29e46468a7906a6)))) (q (q (q (w 0xf4a012c00f004a 0x941e740398766 0x94100405986e6 0x3e00780590b46) (w 0x9618a80c5032d 0xc6c67483091a35 0x1b8421f86ce80b3 0x10e404b881a80cf)) (q (w 0xcf400081fd00b2 0x35203cc00f181a 0x5bc4648197038e 0x1e41a6850f181a) (w 0x3c23981fd181a 0x16a03cc00902e6 0x1e416482c3059a 0x88a02dc00f0636))) (q (q (w 0x2bfc02c82c90586 0xc6c02d835306aa 0x2d6202cc00f03fa 0x7f40eb405b81c2) (w 0x3c10080fd00b2 0x1b5c0af86f880b3 0x1641d28d4680f3 0xd3448d4059801e)) (q (w 0x25e0fe800f00b2 0x7f404b836b1035 0x1641a6833d0002 0x6007819d001e) (w 0x15f202cc23d1879 0x2f7400040978586 0x263d980018012 0x31646b86a309a9))))) (q (q (q (q (w 0x1c1a064c99f0a89 0x1f94402872714ba 0x2cdc49040d59232 0x2dd43a040fd83fa) (w 0x48e2cf859d0e6e 0x198a0cec5270fd1 0x322c1fe4201862e 0x267c1c3422394f2)) (q (w 0x1b3a14cc0090d8a 0x27bc379429d828e 0x1d2409f872a8613 0xdce09f89e8867b) (w 0xa76184813f0539 0x1ecc1e6c9d70f59 0x960f98024879f 0x157c0c981c7075d))) (q (q (w 0xa0c186858a875f 0xc36166855f04ee 0x1d521e9c4510e39 0xfc59c43fd8456) (w 0xd440c987550346 0xfe164829907fa 0xfca1ffc1290155 0x1ecc3d787bd0802)) (q (w 0xa841ff84098306 0x245c0ee82f30632 0xbf40c887550346 0xb2414c83fd06a2) (w 0x13745ce84b887ff 0x1d9c3ae8c2b0a7e 0x1d8c3b087650ebe 0x129e06d8a66882f)))) (q (q (q (w 0x68c17980ab0541 0x5dc19c841709ab 0xbf41ff84df0302 0xfc2b483fd06a2) (w 0x6440c982990512 0xa641fe403f8592 0x1d0c03d874e87fb 0xe422b43ff8e82)) (q (w 0x22843428ccf08fa 0xe6306881d1052 0xe408f83ff0e95 0x37ac25187e48073) (w 0xffe29f85730a52 0x203c3758d730fd5 0x1a9426883ff0fee 0x18e42f5868b1052))) (q (q (w 0xa8412682eb0c76 0x76401c808d1aae 0x200a01ccc4105fa 0xe41ffc81109ea) (w 0x5ec0bf8169133a 0x84401781d50672 0x64c09e87550346 0xe616483510322)) (q (w 0xe40c080110671 0xfc0c881930532 0xe616483fd06a2 0xfc01c84390675) (w 0x13d43f840398592 0x3414429403f8fea 0xff614c87550072 0x105e27b84f50891))))))) (q (q (q (q (q (q (w 0x204c3958cc90f21 0x1a1c3618417101e 0x115a21cc92308f2 0x105c3a4870b0122) (w 0x310409e843902d2 0x112601f841783b2 0x115e3c384010f15 0x76625e843903b1)) (q (w 0x1f8c3c58bc70e49 0x7643fd87d50fee 0x4f422489dd03b3 0x1ffc28087ca8873) (w 0x267421c44498da6 0x10e60ea83ff099e 0xfc267899d082d 0x10e40ea82cb082f))) (q (q (w 0x1ef414c875507fa 0xe414c87551a0a 0x2eb44de874887fb 0x1e2221cc7db0e16) (w 0x1ac44538b1d133a 0x355c203853f0972 0x1e5c3c987910f1a 0x128e3ca86f90f0e)) (q (w 0x1d143eb899d01a9 0x67206ac4f51002 0x18dc46b86c3133a 0x1d243958a770c16) (w 0x1f6c374870b175a 0x128c06a880f1026 0x356429801107fe 0x5dc0c281810532)))) (q (q (q (w 0x1d521fec3fd030e 0xe414c83fd1a0a 0x4f44ce81d88073 0x5ec20b41d9899e) (w 0x214c0ea87bd03b2 0x17546df8c5883b3 0x7641fec5690352 0xe41a482990eaa)) (q (w 0x7664e287548073 0x61c06a83ff8ad2 0xe40c0818502ee 0x27448840398532) (w 0x234c11982c301ab 0xa6401c875512fa 0x336220bc29907fe 0x33840d189170252))) (q (q (w 0x135467044a38692 0xd2414c87550946 0xbf420444a3882e 0x102620b84a30632) (w 0x1c7c44b86c316ad 0x38c28086870f0a 0x14043e240e3881e 0x14043e844a38fe2)) (q (w 0x134251840f01c6 0x38e26d82990eaa 0x1fe440c84b3156d 0x103c0b980e2881f) (w 0x3732071c13d09b6 0x128e2d985af0896 0xe1428088f30e0d 0x1a2c436847d0712))))) (q (q (q (q (w 0x128c36486c7108a 0x1e2a251c8f91212 0x1c143a187250cae 0xe7c251c4a30faa) (w 0x12c25144b389b6 0x62426d813d0966 0xe845a78c968947 0x51450286670fde)) (q (w 0x1c443cb809101b2 0x1fec3f087310e9e 0x136c20780e30946 0xd2c17e813d1222) (w 0x256c62082990eaa 0xe420b83490812 0xe542888a1281c7 0x316402881dd09b2))) (q (q (w 0xcac0cb81a3122e 0x38c0bf8169064e 0x10243aa83fd0696 0xe420b83490532) (w 0xbf41f987b281c7 0x1e0c535871c87e7 0xa84017808d0e76 0x2d82150c2fd0422)) (q (w 0xa8400f80cd053e 0xda414083f307f6 0x24440fc833909de 0x60c0b7817b12b6) (w 0x10243aa83fd01c6 0xa6420b83490696 0x321c5dd40e38072 0x142140c23312fa)))) (q (q (q (w 0xa04670891713ae 0x132a140c18702ee 0x1404372429f99ba 0x340c2d742a1806e) (w 0xa8448c811c87e7 0x242447c886d0a02 0xa861f986c9108a 0x1f4464b803711e5)) (q (w 0x1f843a786ef0e22 0x1d3432b879487e7 0x10263ef872f0e1e 0x1f84388840707e5) (w 0xa7c26d84090542 0xd241fe895b1222 0x8cc140841705fa 0x6140bb81870eaa))) (q (q (w 0x4f401c80e30302 0x8ac68240398532 0x1b8c04a874281c7 0x38c47a40958846) (w 0xa0614c875481c7 0x38e14c80e30ea9 0xe40718cab06ad 0xa7e4d3819681c7)) (q (w 0xa8603a87550466 0xa841f9c239176d 0xe614c803901c6 0x1f82071cd4310a5) (w 0xe21fec7fb0802 0x1d542b289c501c6 0x22ba071c0390532 0x103e0cb84098656)))))) (q (q (q (q (q (w 0x105e39384fb0e51 0x128e3f284fb0fcd 0x12ce0ee81f116fd 0x2cdc14c89ed0eaa) (w 0x76401c856501c6 0xe601c85650532 0x1c92071c33d0e15 0x95c6474299827e)) (q (w 0xecc4c8433d9a0e 0x2eb452486e88973 0x4f40bb81870e92 0x132e0c98dc2897b) (w 0xcae195822506a1 0x135640984f51009 0x1cb219dc2c90675 0xe226ec70d027e))) (q (q (w 0x1f120c5c8f50316 0xec2293c7f309fa 0x43fd43b1882a 0x2b8c64244158ece) (w 0x1fc2294c0390ad6 0x40bb85478a06 0x35ac37145578eaa 0x35ac3048a688acb)) (q (w 0x1f943c683030882 0x200437287270e8a 0x61c0c0813d0a06 0x32142ea85a10a8e) (w 0x401c856b0aae 0x20122abc5290eaa 0x155e3aa85570a06 0x1e4a2b7c2c316d9)))) (q (q (q (w 0x125a23ac72d08ea 0x1f1c2d083b708b2 0x352c28185050baa 0xe4004818b0ad6) (w 0x70222cc7550aae 0x14a46458353064e 0x116406780390ad6 0x1ef40c5855700ea)) (q (w 0x15144cf892080eb 0xe42b58ae30002 0x1d222cc7550316 0x36ca1d3c039074e) (w 0x29a436489f5108a 0x1f142d087e31246 0x1c9418185051242 0x1e2c20a87430fee))) (q (q (w 0x11d2294c7550002 0x36408e860b0c6e 0x205c39687930e96 0x155e2208cc888eb) (w 0x1c7c30586c30fa2 0x275c15687c30f0a 0x11d428280c90b42 0xe9c29481870736)) (q (w 0x62c03a8a710072 0xab622c8755027a 0x415681810f65 0x275c3e742ad8eaa) (w 0x2ddc30588d71432 0x2b8c2d2880b0fda 0x182a1d3c72f0ad6 0x1e5406c811d052e))))) (q (q (q (q (w 0x1cbc3a6839b074e 0x1fe40c08177030e 0xab440c87650002 0x1d45388039027a) (w 0xf5c11142978316 0x1c1416583568447 0x14a404a813f0486 0x21ca156c7430e4a)) (q (w 0xd5c4f9851d03f6 0x7ee5458243077a 0xa7408e86090aad 0x1cf45d587850e3e) (w 0x275c3e187d10f9a 0xe6c28280c90b42 0x88c15683b103f6 0xa5c5ed83d714e2))) (q (q (w 0x40c5803900ea 0x33c2b781968193 0xa5c1eb80c90447 0x1d543de818b00ea) (w 0x64c164805c80eb 0x1b5c01a8b7680bb 0x3212064c7890e32 0xe42b58075166e)) (q (w 0x26344fa8d3a852f 0x1f8c491830301c2 0x1e2c20a87250fe6 0x4054817702d2) (w 0x4142b240a98eaa 0x263431d8d3b0bd6 0x248c486830316ea 0x1d0c39287f30fc6)))) (q (q (q (w 0x1d54000878b082a 0xf6a156c0a9027a 0x26342f5836f13ae 0x48c38084410c76) (w 0x1d3c3a387410606 0x1e12091c7370e26 0x182c46b8a1913ae 0x1e2438c878f0192)) (q (w 0x249439440c98f2e 0x18dc6a684ff101a 0x3260648d4f0c16 0xab40c3839b0246) (w 0x2cdc054813d0eaa 0x60407e40a98ad6 0x1d54000856b0152 0x1b8c04a8d6a8153))) (q (q (w 0x18ec69d85eb020a 0x24341818b75131a 0x1c943f987e31246 0x43c584150e86) (w 0x54c09140958eaa 0x3f638986f30da2 0xe6c07e829d0191 0x1a404a83b103f6)) (q (w 0x2a43aa856b166e 0x2f6c1118a711976 0x27b40348cbb0152 0x1d459b829714e2) (w 0x1d60c580390ad6 0xa8a04ac4fd0f8d 0xd2467082f50346 0x25f464380d48153))))))))) (q (q (q (q (q (q (q (q (w 0x1d42ea82330152 0x2a601c856b0316 0x62c0548a790541 0x326a054c07503fa) (w 0x175426b823300ba 0x8cc02e89110ad6 0x62c01c80750152 0x32616484ca80bb)) (q (w 0x12cc27382cf032d 0x2a4064891100ba 0x1d411980390ad6 0x27b4259405d8316) (w 0x62c03a805d1a86 0xe42b58075138a 0xa040ea88528073 0x8cc5e48c8880bb))) (q (q (w 0xa0402e807592fa 0x26b202ec0390636 0x170429840a994b2 0x1c4c0a986d08193) (w 0x1e3206ac29d0612 0x347207ec79109ea 0x8ac1ab4105894e 0x62e61f81968247)) (q (w 0x1d020fdcc51032d 0x12f2111c7011a9a 0x243aa42978302 0x1d144f48726853b) (w 0x77462c886a855b 0x65c03a82c90346 0x8cc5e48c7d0c3a 0xe402e88f50502)))) (q (q (q (w 0x17619688848073 0xe42b489c50501 0x1e6415f86fc8073 0x104039873880eb) (w 0xa060af86d880e7 0xb3e3cc816317c1 0x1e6217ac1610df9 0x54439d430982c2)) (q (w 0x11c4fd439b8f32 0x10f454b8da0874f 0xf5e21f86728763 0x1eba084c1090199) (w 0x3ac38e43db814e 0x116615f870c882b 0x1eea140c2810df5 0x5443a244759a86))) (q (q (w 0x59409a44a78f42 0x20041af87cc826b 0x1eb2259cb1d07d2 0xafc4cc44bd872a) (w 0x139e2738b7e89af 0x1e12294c53f1531 0x2d6a2abc78d0a02 0x2543fe456584f6)) (q (w 0x13ec28087c8812b 0x1b3204ac0950ad7 0xbb22bec16302c2 0x192431d8341107e) (w 0x16760bc8daa8b03 0xd5c1aa892710e5 0x16ae0da876a8b4f 0x16c658c84f7100d))))) (q (q (q (q (w 0x19ec2ddc0e7084d 0x1c044c645c193b6 0x50c391436f86de 0x4fc39c45d78e82) (w 0x1bc22edc71b0df6 0xb5c65f45dd8292 0x179627e87b68bc7 0x17ae2cd85e98f5a)) (q (w 0x17c66b0808f1041 0x15f4382815d0dc5 0x15f611f8c0082bb 0x17ce3f384fd0f85) (w 0x17d60738b230b75 0x1f222fcc4c71825 0x226a301cb190b62 0x3002303c60b0c6e))) (q (q (w 0x1772304c2dd1336 0xb6c09145dd8286 0x184e11a82108c1f 0x1e7a30cc89f0235) (w 0xbc20aec15d0502 0x50436d42819102 0xbb638082ec8283 0x28ec229845f1355)) (q (w 0x17b417844538ac6 0x554389461d8d02 0x176e2ed85dd0de6 0x1bfa2eec2bf0e05) (w 0x2baa30fc71f027e 0x1cbc3a6877f01b6 0x96c5dd46238e1e 0x316c266462785f6)))) (q (q (q (w 0x19060bd82e68c7b 0x2bd2322c23f0769 0x13643db4651838a 0x14c42de865389fa) (w 0x158c2f587ad08a6 0x17ae4c287ce88a7 0x203232bc4fd1015 0x288232cc7d109fa)) (q (w 0x11ea32ec38f0706 0x2114342811d0712 0x197421486810cf2 0x19762638b2c8713) (w 0x64c26382dd1665 0x167439a4663869a 0x7e428e459d893a 0x8e41ab8ab50926))) (q (q (w 0x2f429b4665859a 0xb342c584c70cca 0x228c1f545378ab2 0x1bcc5d886f68ccb) (w 0x19ae28884d88ccf 0x1a5608d89db1629 0x1a5e0e7848d1819 0xb8a34fc037023d)) (q (w 0x207c56542e384fe 0x31142c646a990aa 0x21d449446ab858e 0x1b1e0b58ba88d5f) (w 0x2662364c5690969 0x1b4668e853f1152 0x2662369c5610969 0xb1415246df8a7e)))))) (q (q (q (q (q (w 0x199409046e58ba6 0x179c5bd82928ccb 0xc00546eb8ba6 0x131c28d822f038a) (w 0x364500400b8ba6 0xf242154715849e 0x1d1e13e85c88e37 0x174c2e8854f0b1a)) (q (w 0x1d5e22e87b08ea7 0x146428d848715bd 0x10aa3aec5d3098e 0x117c3d7475f8cf6) (w 0x1d8e48580ca8ec3 0x313a3b2c55f15c5 0x1d9e2c6827d136a 0x1d7e06d875f0d7d))) (q (q (w 0x1dde37d80930ed5 0x1eba0cfc19f0b55 0x113467a45ab87de 0x165426c47a98b2e) (w 0xdc36d47c18f6e 0x1f2e2758ad88f93 0x354a27dc4fb0f81 0x1ed427dc4fb09ca)) (q (w 0x14bc34a87888fab 0x1f5658987d48d2b 0x1d523efc43f0e81 0x157c32f4207840e) (w 0x17c60a485f08cbf 0x201e203809107cd 0x1012405c1d50c05 0x22ec10848198352)))) (q (q (q (w 0x20960a489bc9043 0x174422881811119 0x20be1918d96904f 0x20c63db89e30e39) (w 0xd4241ac2c91a19 0x341c2e988351bca 0x20ee02889169073 0x1a7a41fc3151071)) (q (w 0x61436786f10122 0x11e234fc13d030e 0x9f466146cf887a 0x2176001841c908f) (w 0xb8e2c482e30b1d 0xa435c1850005 0x153c601486d88c6 0x36e468d4873832a))) (q (q (w 0x69425748758b32 0x11bc1ce48778986 0x33846cf48798092 0x166448e8db8910b) (w 0xb5616a88d2910f 0x1dbc3bc83c919a1 0x2e52448c77d0ee6 0x27c5d28d3f0ae2)) (q (w 0x1a9445086810c66 0x1e722b8c3c90cfa 0x2fcc1a9484d909a 0x22d458e489586aa) (w 0x10c244dc40308fa 0x175c3ce4431889a 0x1e422ebc789109a 0x1e7a426c7e901ce))))) (q (q (q (q (w 0x156c2ec40418082 0x64427589108bb3 0x15dc29283e6913f 0x2bac30688291142) (w 0x1496203808f1402 0xd5a218c5a50861 0x961668aff004a 0x12b241fc2c3107d)) (q (w 0x227469f48a38ac2 0x2276203809307d2 0x173c20583ad0b15 0x22ae2b38b90875b) (w 0x21966d381c710c9 0xc940b48bf51415 0x24ec0cb432581d6 0x104c6bd80aa915f))) (q (q (w 0x9742648b348827 0x13ec47a44c984ae 0x15c6a944fb8f6a 0x12d43da40578942) (w 0x15e14d855f00ae 0x2aa45cc4030f65 0x242af88eb1356 0x23162e881b8917f)) (q (w 0x1d143f8814b0e0d 0x1d0c0a48040918f 0x1fd2020c0730e0a 0x104c2c64073803a) (w 0xc441d587f48827 0xb442638b348623 0xa9c6978db48757 0x157c0cb82d10756)))) (q (q (q (w 0xb4602b825704ba 0x1d54007c00f0f65 0xb345df891a8757 0x174412e82af039e) (w 0x73c1d5425d9192 0x7fc40d425d84ba 0x20d4164897d06a2 0x97412b831b032e)) (q (w 0x20e43aa400f801e 0x95c1e382f3001e 0x20fc647400f84ba 0x33a45898aac83ff) (w 0x6b60ff8197035a 0xa8c46481ff0539 0xa72007c00f0ba6 0x332a007c00f19ae))) (q (q (w 0x174c6dc8c7d04f6 0x114a0ffc5d10b8e 0x94e2e882531a6e 0x7ec155853d0d69) (w 0x97409e88c084bb 0x7ec16582531882 0x172c21b81ff0aa6 0x7ee2e888350b8e)) (q (w 0x7fe2e884d903b9 0x7ee00781fb065a 0x65c16485310995 0x174419685bf0652) (w 0x19cc3f442538ba6 0x174c25a84fa84bb 0x20d40cb8c7d0412 0x7c400781fb04a6))))))) (q (q (q (q (q (q (w 0x108a0fdc7bd03f6 0x8c413b86e50146 0xb2c1a983571112 0x36045b842f3827a) (w 0x170c07c82310c52 0x103a179c13d05e6 0x30fc17983c78ade 0xf1a179c755027a)) (q (w 0x132a1e3c755187e 0x174c2e882c91476 0x11b46ca440f832e 0xda45c384488847) (w 0xb0c677846b014e 0xd4c13b86e488a7 0x132e161816f0146 0x93412c86830e59))) (q (q (w 0x1d2c1818a9e8adf 0xa94046811b0e26 0xf2442285ed0ade 0x11e44fc868f0d0e) (w 0x174c2e887af0802 0x1b92341c7010586 0xf24046881704b2 0x1cc43f089f9028a)) (q (w 0x1c0434183fd0e9e 0x1ef45b584530996 0x96429d43fd83f6 0x174402d83c9102e) (w 0x1a343a744538ba6 0xb0c2298731197e 0x114e23c868f108a 0x1d3c3e880e70711)))) (q (q (q (w 0x114c3f0846d08d6 0x276a229c7110ee2 0xb0c2e980e7088a 0x11e434785ed108a) (w 0x23e41b48d2a888b 0x1cfc23582c31186 0xff43de87ab088a 0x1fc21d87dc8997)) (q (w 0x11e418186870a52 0x32fc61b89b10e42 0x10843de84cb08da 0x112203fc3fd0586) (w 0xa94695812b0542 0x37aa265c46f0ba6 0x132c126856f0a7e 0x1b2c39d82c3197e))) (q (q (w 0x111434786850bda 0x114c03f840108f2 0x1ef4179840f07fa 0x1fe007875503f6) (w 0x281423580910fc1 0x39c32d84b90fa2 0x1dc43a786ef11be 0x32fc0bf83510e22)) (q (w 0x248c1e3832716d6 0xb0c210807f087a 0x1d540fd82f3081e 0x1fe0078783001e) (w 0xd5a0bfc00f0f05 0x8945db43c782de 0x74464e885287fb 0x111641081a903e2))))) (q (q (q (q (w 0x8940ca83fd025a 0x8940ca844488a7 0x11ac61b89b8888b 0x23dc30182cb10aa) (w 0x8940f681d106a2 0xe4c48142cb805e 0x12e40e888fc8973 0x1a14110847a8973)) (q (w 0xbc25c8855103a 0x114c11287bd0596 0x28ec3dd4221888a 0xe844c3851e8597) (w 0x1a144d9847d1026 0xaac4c887711052 0x7340bd860d103a 0x10f449184d10656))) (q (q (w 0x1ef40fd800f0442 0xbc2108453044a 0x8940bf8bb7088a 0x1d540fd82f300fe) (w 0x74404a407f801e 0x139c3f4417f9032 0x119c3f284f50946 0x7f403f881902fe)) (q (w 0x5fe3d982250046 0xa9413b8209190d 0x73616185d3054e 0x112427a84670fd1) (w 0xbce23384488443 0x1fc110832b8fca 0x88611987b303fa 0xbca222c2090d55)))) (q (q (q (w 0x29f438c42f38466 0x1a1437c867916d6 0xf241d98d731136 0x1e2436b87370f0e) (w 0xece3c887930f2e 0x1f6c1e4843d0b81 0x237c3f48749101e 0x174451583b309ea)) (q (w 0x2343d981fd001e 0x73411882330256 0xfb422243b3827a 0x8842e982f30766) (w 0x30401842f3839a 0x174c32f854f07da 0x1d14038832a8767 0xbcc3c68805107a))) (q (q (w 0x8cc11882210766 0x23416187b3001e 0x1c609e81cd0256 0x1a143de8401175d) (w 0x1f5c225881d04da 0x1e344028727055a 0x2eaa136c7b3001e 0xab608d852f08ce)) (q (w 0x2ebc38f84670e45 0x80c156881d0d0a 0x2422156c4010a02 0xe8a179c7d308ce) (w 0xab617982ad0a02 0xab43c484670aad 0x3c3de807f027a 0xc9c13687b303fa)))))) (q (q (q (q (q (w 0x1c463e835105fa 0x4f40e6808d0256 0x30420e412b8586 0xa0c0e6812b1496) (w 0x4ae161807106a2 0x1fbc3f5884f0a51 0x10ec52587bd00fe 0x11941f680a70a82)) (q (w 0xc9c141812b07c2 0x1c463e835105fa 0x73416187b303fa 0x1c62e989c5027a) (w 0xa0c32a8c070441 0xa841ab83531b7e 0x7f42e982c300e2 0x5fc0cb407182fe))) (q (q (w 0x1c40c540a780e2 0x20441d412b82fe 0x20d40ff82530672 0x206235846d032e) (w 0x1194040807f0f61 0x1ecc0bf81fd001e 0x7ec207407f80e2 0x1c43d9817f001e)) (q (w 0x4c40bd80aa8103 0x7fc1298339054e 0x29c41a81a3122e 0x4ac03f8081059a) (w 0x3c2e9817f00e2 0x6f43288b3880e3 0x206000891e80ff 0x1eb2053c0710539)))) (q (q (q (w 0x6fc45740ab8772 0x5fe58987b88257 0x1db20c5c7550436 0xacc2ad818b138a) (w 0x39c5a787ec8317 0x14143e789390776 0x94408f86ed1022 0x18946d280450436)) (q (w 0x271430b818f0eaa 0x6dc0c5877f0ad2 0xacc15f809104d2 0x331c3b64045867e) (w 0xacc02282150eaa 0x100c04983e8808b 0x73c24683508317 0xc6c012418f99c2))) (q (q (w 0x1c42ea402595fe 0x157c01c407191aa 0xcf415241b78ba6 0xadc39f41cd854e) (w 0xd446a18bb483f7 0x102a0ffc039059a 0x15464f85b70506 0xb34663835103fe)) (q (w 0x7fe0db80710072 0x2ce413d84b50759 0xe416682090216 0x2b3a038c1b700e2) (w 0xb3459c82159746 0x22ea10dc1b70072 0x1c410d8c9f0a9e 0x1c61158039059a))))) (q (q (q (q (w 0x42c64f854b1175 0x8ac1128071017a 0xe416687ad03fe 0x168452d87e880e3) (w 0x203c3c8881311c2 0x7fe27c891b0e56 0x13a10dc1771a49 0xb340d384e10252)) (q (w 0x18457f404f9036 0x61c3d94221956a 0x18c1ca42518002 0x13c3aa8251134e) (w 0xd5a031c039073e 0x18c1288059186a 0xb341cf804f0442 0x152027c7550072))) (q (q (w 0x8f411b8aff017a 0x42c1668b7102e6 0x16601c81b7117e 0x246a031c9150825) (w 0x143c59c80bd966e 0xe416681b7156a 0x1663aa804f00b2 0xe416681b700c5)) (q (w 0x16405e805480c7 0x13c01c82cd036e 0xe40db83f6809f 0xd5c0de84e080b3) (w 0x292c29e81fe817b 0x2f41ca81810926 0x128446a80590eaa 0xa9459b8db502b6)))) (q (q (q (w 0x13c153891b01ba 0x13e0db8039059a 0x18fc02783b914a1 0x1c43d687550002) (w 0x1666cc8b38809f 0xd4a038c1290739 0x12f205ec2c31b7e 0xed41ab40dd876e)) (q (w 0x14dc0404129817a 0x24545258263166e 0x151a040c0390baa 0x2ad428b807100c6) (w 0x162c09480811b7e 0x42c153891513c2 0x175401c8001059a 0x27845c74001809e))) (q (q (w 0xb3414d825904f6 0x18c0bf80a880c7 0x26b2031c2cd0a0e 0x2ad413b828313c2) (w 0x65a031c2cd00c6 0xd6415d40718226 0xe403182cd032e 0x6dc02787550002)) (q (w 0x198c59b8b0e8003 0x411f81b70072 0xd3401c4001809e 0x63d6804f0002) (w 0xe2031c83b032d 0x32b40c44081859a 0x13452580c119ba 0xda41418327054a)))))))) (q (q (q (q (q (q (w 0x8cc040835711a6 0x234c6278039036e 0xd1c01c40818102 0x2040c881dd1a86) (w 0x13c00087ad01ba 0x25c242896c8003 0x3a4053404f814e 0x6dc2ea40018002)) (q (w 0x2060008599001e 0xd6c68083af0991 0xeaa04bc2cd156a 0xb4413940a98102) (w 0xe416680a91a0e 0x400781b70102 0x73402b82728103 0x2a62af82cd1a0e))) (q (q (w 0x20407480010072 0x204074803881bb 0x3743b2891a8227 0x404080e90226) (w 0x15e02b82a68103 0x376166855f0216 0x33a2085c9c10001 0x6b418a8ae311a6)) (q (w 0x338c0858347032e 0x157c166834d01ba 0x20601c80810002 0x404080e9001d) (w 0x3e20084788003 0x15e2af80570545 0x20611e82db069d 0x16c206ec27f1351)))) (q (q (q (w 0x16644c4410b8702 0x4a62d08d0e8227 0x2020adc5951829 0x16944e640818306) (w 0x7362cc8324835b 0x189a077c46901dd 0x117421841ff8b3e 0x8de18d82528443)) (q (w 0x10e20fdcc7103f5 0x168421a40e381c6 0x94e0ca888684a3 0x41212cc2b91139) (w 0x1d7400541058122 0x98e19189568017 0x257a134c5a501dd 0x4fc082426d8b42))) (q (q (w 0x98e0ca8262820b 0x1ad2139ca6f07cd 0xa8e3d9829b8802 0xd8a153c96f0e69) (w 0x38439242ad894a 0xaee0538038856f 0xbce15d845d0071 0x1c8218acc490575)) (q (w 0x2ddc22f81810d3e 0x6dc5414325827a 0x33fc400432b8072 0x1c9c3f288030e0e) (w 0xcac4e28909100a 0xc540c0818505e6 0x140422f8381036e 0xe400085050eaa))))) (q (q (q (q (w 0x2194650432b8576 0x1214245804f0b96 0x1f6c4a784e51722 0x369a19ec5950512) (w 0x15219fc04f0c8a 0x25f411f831b121e 0x202ac1970592 0x41440742c989ee)) (q (w 0x1fa4385872b0fb6 0x13c2a98b5e820b 0x6040c282f3020a 0x121422f832b062a) (w 0xb243de82bb0072 0xf7c4e88a92809f 0x183434888290ffe 0x1ba419284070122))) (q (q (w 0x4f43f489cb0e16 0xcfc0c38181030a 0xb240278523067a 0xc5417980010f7a) (w 0xcac15d848b08be 0x36b40cb404f8072 0x15cc15584b7000a 0x1c22082c4071332)) (q (w 0x1834414810509fa 0x24438141058002 0x61409e811f064a 0x172411b80c28593) (w 0xb24082853d13e2 0x61417980010702 0xaec242848b062a 0x13c01c85d10656)))) (q (q (q (w 0x30c27e87d88187 0xaec01c845f0002 0xca459540c3809e 0x1744195810b0186) (w 0xe40278657090a 0x19b2061c0010576 0x4161832911a6 0x30c08582af00aa)) (q (w 0x6dc2e8848b009e 0xcac15d80010072 0x61c18a80010f92 0xff414f40398576) (w 0xdbc3db404f8462 0x7e42904055874a 0xe41f940c383ee 0x41428282a0820b))) (q (q (w 0x2082c0010072 0x41468241b78a0a 0xe042248039187e 0x6dc3aa81050002) (w 0xb342af807e8073 0xcea03fc1930072 0xe416684c51aaa 0x16203fc07f020b)) (q (w 0xe463e855f059a 0x157c0c9821480b3 0x327c47341b78072 0x157c05e88470506) (w 0xd5c57f81f3032e 0x2f60008039059a 0x40fbc5010f69 0x2f601c80bd1452)))))) (q (q (q (q (q (w 0x53a0fcc21b0549 0x1e4414b8813175a 0x6040bb80010e56 0x664258414f817a) (w 0x427b814e842b 0x15c0d4866c829f 0x401c82cd029e 0x309c5fd8ab4846f)) (q (w 0x2a404b42978072 0x8dc0a780390abe 0x70c0fc8c12812f 0xd2c18b829705a2) (w 0x2f40a78057012e 0x25e01c855f059a 0x65c0e1821b1825 0x16463e8ab5065a))) (q (q (w 0xb3404b8c0d06ae 0xc4c0d18b8f0072 0x30341968059032e 0x157c1668ab518fa) (w 0x70202cc039012e 0x1fc6dd819718a2 0xe41668af50abe 0x6f42a78bf0817b)) (q (w 0x16405e8057180e 0xe404b855f059a 0x172c2428c6880b3 0x6f40d4818703ea) (w 0x15c012831b0b32 0x25c01c82cd0abe 0x19b4000402580b2 0x6a40db819680af)))) (q (q (q (w 0x9403f805718a2 0x16404b8039059a 0xcb40828196804b 0x9455a8c7d181a) (w 0xe4166809700b2 0x157c4e24025853a 0xe0401284490072 0x2a401c40258002)) (q (w 0x336c3aa4057853a 0x9401c82cd0012 0x1efc5d7871c80b3 0x7ec08f881d0d0a) (w 0x8cc1ab813d069a 0x1ecc01280090eaa 0x157c152808d005e 0x107203fc039059a))) (q (q (w 0xfec060807f07c2 0xda414182a51496 0x234c1a6855f0672 0x243aa823306ae) (w 0x9401c82cd00ae 0xc9c031407f80b2 0x41c0807f04aa 0x94004875511a6)) (q (w 0x18e02c8039059a 0x1a3c42286951209 0x7745c1892308f2 0xa94525808d07f6) (w 0xda419388470506 0x1640318917032e 0xd342af80010702 0xd5c09e88d3014e))))) (q (q (q (w 0x15c00487550466 0x1ecc01c82cd004a 0xa946518a4a80b3 0x7b40cb83690506) (w 0x256c0b788d30abe 0x8cc1ab805902d2 0xd3402b80090eaa 0x260128039059a)) (q (w 0xd5c0f9830d032d 0xe41668aff0afa 0x8cc3364057804a 0x8c000c0250002) (w 0xd3419c80238072 0x9400480570302 0xe40008ab504ee 0xd3467182d080b3))) (q (q (w 0x16602c8039004a 0x2402b821b1861 0xb342af8059054a 0xa0c20940638072) (w 0x9403184c7032e 0x2ad4004805702ee 0x157c02c82a50002 0x60118039059a)) (w 0x1c0a004c3c914bd 0x11ec2018443087a 0x11c3e108fa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,123160269013145),(2,1139543209829400749),(4,10588949062850072731674),(5,9187564045974892101801),(6,626472924587480438006806388888),(7,12987052816778924843040),(8,15772114990),(9,8892199937223408484509),(10,693282995252667918627511648273),(12,134702188298408),(14,8855401009271242760281),(17,871585958027008451779867836448),(19,19109802627395240610011181250073182240),(24,75264709168096399968370840),(25,1966254),(29,15906078861),(30,139104932847730),(31,131956832206944),(32,1008911880251703329),(34,38383223108874397707241845973464588306),(38,13892968607),(39,869290946625536145),(42,5132046364581133843861204533477435),(45,29319808829438023770046493),(46,1139516820207960209),(47,114910240563337),(51,8043483056850581823504),(52,9298244509318174482601),(56,9187564043223831052456),(57,8855446079355061403737),(58,105563317805113),(59,1544764912113598486),(60,6862873421734660751393),(61,309519770017737215563647942678),(64,869298093518168209),(74,15705358542),(77,139104127402031),(78,15906275496),(82,118208171532312),(85,123709085065294),(90,7600761203479598972961),(97,596749970051835241733584781457),(98,1032479775976032704315389599826),(100,9335178536460115222717),(103,1085473624679514269),(106,711654513233231905),(107,1040430481714544807),(110,614092313313290003285789638808),(113,708174245916458614943049252976),(114,8855139800492855271457),(116,15101321294),(119,137453651845279),(123,76472675473257231524511897),(124,711654513232846881),(125,56826155070416369027842188),(126,131956831895610),(132,66801121378429599340478600),(133,16108044367),(134,8117288054694580748432),(135,1121523315305357481),(137,1139544860908855483),(138,66497856865312223794495628),(145,869295894897696928),(148,129207314800794),(149,9224214311701463752858),(154,8191178614880561479833),(155,8191142586633432547473),(160,79167052046365),(162,3579078226246335963158),(173,1139544862318485692),(174,1008911879848984609),(186,1085491220019667089),(188,711652309847171095),(191,16711999600),(197,12618009843414642122777),(198,596754805312387332284288794768),(199,9187347846251589001384),(206,63145348291005255704636640819614801949),(207,1116998272919207993),(208,7140032177226189380179673486155808),(214,986391685037965471),(215,128108541165735),(217,1085494517682217105),(218,1116998270905163831),(220,1135044561158889644),(221,1687659),(230,1139516821147476125),(236,135255433863214),(240,14698537102),(241,135255433879721),(242,12550225966),(243,127008559800489),(250,8855504605810728960144),(251,1884239),(255,8965964399368870363290),(256,869297544030838929),(257,122601586933790),(258,14966579278),(259,1884334),(262,100067437764751),(266,135255501365287),(267,14966702239),(268,14966579290),(270,1004402778501988382),(271,76473708765686720051503283),(272,1139534415481233562),(273,981871590654828571),(288,122601586679838),(290,16107815086),(292,1080969475564880016),(293,76171514222288910711308504),(296,129207516225690),(297,9335137971623983227054),(298,1085473625417687185),(300,36574249186331140179812377),(302,39881261723601134788936035002602487830),(303,1126035163081818294),(305,1139547061408456877),(307,131955355140143),(308,14698373279),(310,129207314628782),(311,131951998918686),(312,111829881506892948957519927),(313,344407298161287724538416036308078697906198),(320,157783878418458),(325,9298244509318241558704),(326,11437499272096421175334),(330,1139532766213791901),(332,8264843959342521901081),(333,36574286124867380379582496),(337,67704310532953211643822112),(339,7084369466306188484638),(340,136904701239465),(342,98531328466168114862940166),(343,9335178534260957520045),(344,9298280542513239957673),(347,8264843959346414444571),(350,16309379245),(352,2332704912893443004169322554933273),(357,1135044561695850610),(359,7084337941660029427745),(362,8892199941622327533721),(369,616568497062287809880083726488),(374,94906506713487256108621874),(378,83569393803297),(386,1085473625149415596),(388,105559626096665),(389,9335137998015349399721),(391,123159127523375),(392,1080987069696835665),(400,106115489833113),(408,106115422724249),(422,139104932995265),(434,869297544232173721),(436,1085473625216540847),(437,1139547610694869214),(438,27506272503543844001349638),(441,10551803339584254976022),(442,76473782579687914745594029),(443,1085473625686122641),(444,15827824379233628250134),(445,7895909108658951888924),(446,9335137998015349260457),(447,1121502422503948460),(451,1687599),(452,29319845736435318991872026),(459,123708950962321),(461,105563720261665),(466,16980517099),(467,8191142586083274047633),(472,37783211944481459865616416),(483,869295894964723865),(486,16175079502),(487,16174022734),(488,79171347030047),(489,139103322218524),(490,133605629575350),(491,284755528844466903997535723542),(493,100615582834774),(494,2332702436106670014641409597054993),(497,85768416796703),(498,12618090910408166268998),(511,15503646766),(514,15503974566),(516,869290946961080477),(518,869293695672983697),(522,102815008776220),(523,128658296766492),(529,122606217510990),(541,133605629599925),(547,1121528812326486185),(548,16108011726),(555,8265105217604838694970),(556,8928908745346887721017),(570,129207515930738),(575,2535600817008393658009086796701713),(582,136902151184556),(590,963870386016215063),(591,3911169165215450349574),(595,8486367051903113371681),(596,824254950418817166),(601,846824135369716858559388114966),(605,1013416031379914905),(606,14899871822),(618,138554573111420),(619,13872496542762008059929),(622,8928926776787827171359),(623,1013416030842986649),(624,72542670448848202592682128),(625,869297544567718041),(630,76473561182725831608721580),(631,623996742093032377854448730280),(637,2072806),(645,1139516820744831129),(646,9076626847212990881945),(647,1080963428250927248),(658,20106906128769766346185588702034739225),(659,128657894522976),(665,1085473625417654417),(673,1917102),(674,15705161775),(683,126457663143994),(690,1139548159443640499),(693,15705161831),(696,859166961513258265664530341919),(702,1121528811319795872),(703,123159933321309),(704,8681480432176133911903036615426074),(706,1139544861982597307),(707,85771571437601),(718,963870386419859479),(723,5111781296717240300404234865836184),(725,135254830153814),(730,1121502422503882920),(732,9150620988537844391975),(733,12765561280206010277919),(736,27808651527885493341773846),(737,702645114417979425),(738,9335178535360402374876),(747,792347518684199853932508037176),(748,1121528813870317752),(749,864778000343957537),(750,8043465029807218630713),(751,34456525915544702910005266),(752,76473782525634822068994204),(753,1121502422235340957),(754,1917007),(755,3449143),(756,1917134),(757,9298276038911934242894),(758,3547451),(759,13651153631026661179442),(760,2398346975798534291481),(761,128657491869786),(762,3394610782212651966495),(764,1121528812863414441),(765,3449113),(766,3547417),(767,626473226007251566529195868316),(768,76171514199740671709274281),(769,16108044494),(770,12765583798204147130397),(771,47691125560324716042101666696160305183),(772,9187586552975899041952),(775,869290946692645017),(776,131956429406304),(777,1085463728604979342),(778,131951864963100),(780,16926990787607296603275286),(781,3187015),(782,190769227251738),(783,7600761203478323535903),(784,3383607),(785,708176662587380121594640662619),(788,869298093920878737),(789,2892087),(791,1292586425543950368),(793,3547447),(794,3383611),(795,3416379),(798,1117024664621015182),(800,614076596982460083579682824349),(803,9335137998013805789329),(805,3547457),(806,29319808829440772280672285),(807,1139548161054245032),(808,76473745663680668939722921),(809,16779149391),(812,138554170261628),(814,9187586566721338089641),(815,1139547609419407541),(816,12618009843415447429145),(818,26297162157915291007500302),(819,3691789782859409328379071029248014),(820,79171347030041),(821,1126032413766262993),(822,1425487),(823,2810177),(825,284755528881373903497283764246),(826,3514711),(828,3383643),(829,2842911),(831,3514715),(837,3514721),(842,86446239720617418101612566),(843,9335174003719671251119),(844,85768416796697),(845,85772108308513),(846,11806208973589243494429),(848,13688047119174080364604),(849,3416435),(850,3449203),(852,309512515282083774287235506190),(854,37783211917454912755327005),(855,240186966941167111731060932625),(858,36574286124867380446691360),(859,4464634531228745654297),(862,1139543212647907409),(863,86441553801710807428620317),(865,3416445),(866,1966127),(867,8302034735101583270038),(868,15503646886),(871,12987070831177367224352),(872,309521584070549423609117614102),(873,16309346470),(879,113643639274792352479641625),(885,15533198964176602939414),(896,711654509138894875),(906,284752505349182113926925770781),(909,12765664862997775466522),(931,9335178535359059796149),(937,9335174020214560587957),(939,15101321306),(943,225331384312115152915699851293),(944,15101321302),(945,65288783467241405248905366),(947,1121531563521802429),(955,7084369463005371957271),(980,16980386011),(992,16980476010),(997,9335178533709792256157),(1002,16980582641),(1007,8043492038211044360221),(1027,12618117929806504124441),(1029,131955221291183),(1036,127008559784111),(1037,16108011694),(1038,3383583),(1039,2629919),(1040,869293695874416782),(1041,74961665682618988334882871),(1042,10551929459065653248025),(1043,9335065933821691404445),(1044,3449209),(1045,3088705),(1046,1544752266454679566),(1047,1139533316036714669),(1048,104580717175504045194469407),(1049,2892063),(1051,3088695),(1056,136355952591079),(1057,9335119933581074186256),(1058,3547423),(1060,9335178533709792370861),(1061,8855419025868775497821),(1062,8855419042361449373723),(1064,12987016787981636935697),(1065,16108044518),(1066,10551947470165694996494),(1067,86441775180659589822799886),(1068,1008911880251637793),(1069,67405658070711260083896476),(1070,1008928926641864878),(1071,139105000128685),(1072,37782289463144991374442527),(1073,1013416029701980302),(1075,16107814959),(1076,1139533315969605789),(1077,1004408831453962393),(1078,122607224742041),(1079,869296444452176025),(1080,3121505),(1081,76473782584190414391574709),(1082,76473708765686720051503289),(1083,132506654728361),(1084,114363102126225),(1085,2892123),(1086,1425515),(1087,2842939),(1088,2580767),(1089,86322065391674),(1090,9187347846251320508576),(1093,15436726319),(1094,9335178522163108225184),(1095,106115288629401),(1096,7018312956572696246452328841265178),(1097,36574286156372784414244886),(1098,106115490021536),(1099,9298086840441269624910),(1100,968375087236792470),(1101,284755528844462396549617623062),(1103,9335169526511208628397),(1104,3449175),(1105,133606233923750),(1106,26599578080272879938953242),(1107,3383639),(1108,3088727),(1109,1139539913844965591),(1110,10588949044705714552854),(1112,1139516820342284448),(1113,113259898593304),(1114,2892119),(1115,128105185640615),(1116,123151275712537),(1117,106114953126063),(1118,14899863567),(1121,131955221053470),(1122,1135039063265108140),(1123,8486511167094544711713),(1124,106115422945453),(1125,9187573042176412975271),(1126,9335178507319298637978),(1127,135256306770143),(1128,102815008776282),(1129,1085473625686343855),(1131,3416411),(1132,2842967),(1134,12765664863547799822362),(1135,9298028305192797995054),(1138,1108018014987870377),(1143,1139543209829310624),(1144,16376553695),(1145,26599578080260235488075790),(1146,1966310),(1150,128656686170142),(1151,8929061886975671803965),(1152,113262583988288),(1160,9150670557827942449320),(1161,128656686448704),(1165,16108044462),(1168,128657894260832),(1169,1135030266030686301),(1170,1414199006430732314),(1171,1116994424628682904),(1172,11806208971939372072977),(1173,135804183306390),(1174,76171219020335034714685615),(1176,106115489964192),(1178,1687726),(1179,37783211921949166198521888),(1180,157783945601050),(1181,1126002723596443802),(1182,3121529),(1183,995415377369866427),(1185,13872496542762679066649),(1187,113811198697502),(1188,9150639008432972570679),(1190,16577650802),(1192,4464580488031405129753),(1193,1053944579131490446),(1198,16577683610),(1199,137454725578926),(1200,3121467),(1202,8892393616199191494800),(1204,1589837195895308344),(1205,1139548159443116093),(1206,1139543212648267957),(1208,136352327213111),(1209,9335169529810549293230),(1211,1139548160517701813),(1212,9335178537559559864540),(1213,11585073225236054728730),(1215,238048294428722),(1216,15503007783),(1226,7084401006900703273116),(1227,9298280544713001730264),(1231,132506252460239),(1232,15839617211),(1233,135255433855150),(1235,106115020226720),(1236,74960522106096258303393944),(1239,1139548160517701693),(1241,12987016787981636993041),(1242,1121531563521802409),(1243,15705161902),(1246,10551929440923711389721),(1248,16308986039),(1250,135255433863343),(1252,16926990841650492131688462),(1257,8228067599425534058550),(1259,16175079631),(1260,1121528813870252208),(1264,1121530463808970936),(1266,1292586425275514912),(1276,29319845736440270149648410),(1279,1544765462205054998),(1280,26296202859679909463449626),(1281,284753715345052483775252078606),(1283,12987052816778924392473),(1285,1139516820946149533),(1286,137455463710834),(1287,869297544769020057),(1293,1013416031648391321),(1296,29319845686869884500393998),(1298,10551929453568162258970),(1299,136904701575337),(1302,1121530463808970968),(1303,1139547611231781084),(1308,29319845722928921377816598),(1309,1135044561695850739),(1310,36574286156395326617550880),(1311,106114683740217),(1312,9224241334399142174874),(1313,132506990280809),(1315,36574286084320138514137113),(1321,10551947485558790660121),(1322,1139540462862344379),(1327,1292583676697788442),(1334,36573216146123571549315086),(1340,1085473625619144864),(1341,1085496718383251629),(1343,1121528814205984944),(1349,1085473625686147217),(1350,1135043461848588519),(1353,16309354727),(1358,139104396091498),(1364,8043708243427744768027),(1365,137455262818526),(1366,138554573152443),(1368,65288783471745004876275848),(1376,1121502421899804825),(1377,9298280542513911357656),(1378,1139548160517701805),(1379,139103993299117),(1385,1139547609687875765),(1389,1139539913106366621),(1390,1121523315305275561),(1392,134706416238771),(1394,309514329630174497402702397472),(1397,10551785325185745502233),(1398,9335178535360469106861),(1401,932332544577454225),(1404,93696068076206599713513494),(1405,10551929453568162258958),(1409,1085495067505270953),(1410,103916332564659),(1411,869298093987979421),(1412,1085497268072095913),(1413,15772115053),(1414,136905708413159),(1415,9298280541963685331113),(1416,7140032177226189398194071995605024),(1417,16712081639),(1419,1085497268139008167),(1420,16107815019),(1421,100067437822119),(1422,12618090910408166268950),(1423,133605629583541),(1427,9335174032858675609781),(1428,16926990841650492131713038),(1431,1085495618804547756),(1439,8191178615430451503246),(1442,133606435250398),(1443,12765561280206010277917),(1447,14698545359),(1450,869290946491195534),(1454,12987070831177367224400),(1458,29319845736440270149992480),(1461,106115020071065),(1464,869295894964723857),(1467,10551947455322220896270),(1470,74357460847045685239275542),(1472,15704998057),(1474,1896081971361939512),(1475,1040432681274695830),(1476,1126035159256580210),(1478,1094495120404201654),(1481,76473782561663619087958172),(1482,111829918476942290041921591),(1484,13872514559911175979064),(1488,16980582643),(1491,106114214731921),(1496,26296202859679909463449614),(1497,136905574211819),(1500,284755528881373903497283764250),(1501,102816418226344),(1504,37783396497499936803749944),(1506,37783396492986989851140125),(1508,9335169526511208620205),(1512,1013397337601654926),(1514,135252212441174),(1520,96217938911248),(1523,75566792796825545541599386),(1526,76170628670473785845219484),(1527,1139547611231781052),(1528,12081045672),(1531,869297544769216672),(1532,626473226745220408669849903276),(1534,138554572759146),(1536,1121502421899878560),(1542,1139516821147680944),(1544,9335174003719671251113),(1549,9335178535359059763357),(1550,136355549880505),(1556,9150422813659485626426),(1558,136349643120727),(1559,9150404799260976144438),(1561,15101321246),(1563,1008923974476701785),(1564,1117015863091470423),(1568,1117015867252736089),(1569,7896134288640320413774),(1571,122058072834134),(1581,128104850071694),(1582,15503909030),(1585,842273747646120104),(1587,11745353806),(1588,139104731513019),(1589,65288783476248604570755208),(1593,14430101646),(1595,127008022905006),(1597,74960522106096258035064984),(1599,139104396091578),(1600,9298086833846011830353),(1602,15705358510),(1608,1085496167016906928),(1614,74962293209700666021634215),(1616,1139516821281865896),(1618,864787346393514048),(1619,7084252339176946802713),(1620,9150693078025169600678),(1626,788217355628560400),(1630,1884267),(1631,869295895300268189),(1635,15503646895),(1638,846818694760842776950768074774),(1639,846824135148410040490903928854),(1640,12765628834200420999194),(1642,1139545961963888818),(1646,72845492303137862524829848),(1647,62871780364736984255660168),(1648,106115557187752),(1655,968375087236792473),(1659,1058466323385245879),(1671,137453652009114),(1672,137455330025687),(1677,76473708765686720051503284),(1678,103367622207080622914215958),(1679,5132063721132225743661129644015788),(1680,42041866010943438212262158025358778540),(1681,76473561182700542774075564),(1688,15503646889),(1691,137455262687439),(1695,11437499272096421175318),(1696,1139513522210095258),(1702,981870484633411611),(1704,1139547611365474472),(1705,1917158),(1706,1139547611231748280),(1707,7896044219949998620695),(1709,11437373169657520111647),(1711,135254830145559),(1715,623989487689357258621719888020),(1720,129204697292968),(1725,9187586568371209437337),(1729,1418650926796947470),(1731,73751411801025943633633433),(1732,1139548159443697837),(1733,864795044787683484),(1734,1139543212648267893),(1736,11843327642267988451354),(1737,76473745663671871773016216),(1745,136902151209120),(1748,9335137998014946607249),(1755,8228189223007846523046),(1756,1139548160517415093),(1759,1107989424464371878),(1764,136345952133207),(1769,136355147006072),(1770,133056612122738),(1777,8357145076113027251948350610014240),(1781,13651113095329869389874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1951303 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c12012c5dd0fd9 0x1d3201cc0f90532 0x344202bc743140e 0x7542ab40598ba2) (w 0x14143aa84f702fe 0x15940cb406388d6 0x129c30788c680ff 0x2a3204bc7f1027a)) (q (w 0x23940cb40a78a9a 0x13dc3dc40a983a2 0x7dc05380a9017b 0x14143aa856300b2) (w 0xe240738062814f 0x65c4028097087a 0x74402c854b0a92 0x29c0bf87e50fe2))) (q (q (w 0x11b439d845f08ca 0x14143aa850109ee 0x1b3a02cc4fd0f6e 0x19ec08e406392d2) (w 0x181c42b4097884e 0x1643d640a78602 0x5ec204405988d6 0x130c58b84ac8153)) (q (w 0x1f0c07387848183 0x39c66840f98e7a 0x17440c881b8820b 0x6de03a87bc829f) (w 0x20420e0c2a70e99 0x70e3bd87a5056a 0x7e628e81c70a31 0x306a0fdc43d0fa1)))) (q (q (q (w 0x7ec3e1421b8a9a 0x8de30d869283f7 0x10aa13bc09d09b1 0xa5e1e4824f0c3a) (w 0xa663d284f50f41 0x2eca14ec22f088d 0x14c214fc2770a96 0x21fc4bd42a18a9a)) (q (w 0xf2435b42a7968e 0x157c1698d7a8577 0xb2633d8a528587 0x275c166c3a50129) (w 0x50438e42d191ea 0x183c0cb41418e76 0x18a419488b105e7 0xca450d430d8dfa))) (q (q (w 0x1dcc38a87408627 0x17440c2888c862b 0x38417f82ee862f 0x18d438987370e72) (w 0xf241c787cc864b 0x50c213842916ee 0xcae33c881d01b6 0xf4a19dc4fd0e51)) (q (w 0xcae21b84610656 0x1c0438c893b17e1 0x7142e880d301b6 0xcfe0e48196867b) (w 0xc941a3c6430d39 0xc9638987390e6e 0xd2e06d87010e31 0xd1a1acc5d304bd))))) (q (q (q (q (w 0x9dc418432b8656 0x2f402a87ac868f 0x114421b84610f5a 0x1d5c1e982ff08c6) (w 0x79202ac7990f06 0x11843d684fd0a0a 0x12ac0fb405580aa 0x35341a5878883cb)) (q (w 0xb6c46b834686b7 0x36c51280cb0c16 0x1eb43b680af0116 0x118c2e887b10e3a) (w 0x114421b845d08c2 0x1ebc1898481090a 0x22e22f80550002 0x22c0a0805d0819))) (q (q (w 0xc4c242845108c6 0x156231873b00aa 0x1bd202ec32d1261 0x35430f8043061a) (w 0x228408d8121100e 0x109c340867d108a 0x42ce87af086e 0x114424280550e76)) (q (w 0x22e231846108be 0xd84214835d06d9 0x101c30588a511ae 0x1f343be870d144a) (w 0x10dc04583c909ba 0x15439d80010f5e 0x118c230845f08a2 0x205400486228117)))) (q (q (q (w 0x43d784370116 0xca41a9833d05ae 0x269c22f80550e76 0x262318451090a) (w 0x1c3c3ca813f0b81 0x14d400441418e5e 0x9fc13a85d30ba2 0x26242832906a6)) (q (w 0x1e2417d80d30a49 0x4fc29a87eb062a 0x1c8c3b987ed0e06 0xb5c13a827f0012) (w 0x174419483530556 0x1cec00087af0ba6 0x1174228848500aa 0x26a2004c46308be))) (q (q (w 0x40cb86090192 0x120402a805d0012 0x3262e885d3090a 0x22c40a83c90281) (w 0x18244d4893f0696 0x42ce87af086e 0x15439d80090f62 0x117422884850902)) (q (w 0x3242e9846308be 0x121402e8009032e 0xbb402283428013 0x1cb43c9869d11fe) (w 0xf2c1e487a70e1a 0x235c32182d1084e 0x1a54305881d0c6e 0x10dc22f87af0696)))))) (q (q (q (q (q (w 0x15423180090bb6 0x46a022c45d08a2 0x36c38e405d94be 0x1ebc3dd83c900ba) (w 0x242ed843708be 0x22e228805508c6 0x22c3b080910df9 0x1ec4231873b00aa)) (q (w 0x8a44db408b88ba 0x120c23084eb0a3a 0x3262308603032e 0x65c06484e909b1) (w 0x118430140c98ba2 0x7e42de85308283 0x22c24185d10282 0x22a064c0c90ba6))) (q (q (w 0x1362045c5d3119e 0x3242e8808b0b7a 0x3262a688f08117 0x7e607485050021) (w 0x1c7a12bc25710b5 0x17406d82db8676 0x17cc47e8dd50792 0x95c2ed87af0b3a)) (q (w 0x10dc22e845f08c2 0x114402a84630012 0xa840fc808b063e 0x7e604585d30ba2) (w 0x22a12bc3250e81 0x1c543c440c98192 0x11439187eb0ee6 0x2c9c2ce82ab04ae)))) (q (q (q (w 0x120422e85d30cbe 0x15423180090bb6 0x7e43d7808b08a2 0x1dca045c0c908be) (w 0x1c0c3f587ed0a4a 0x95c1ad80450e46 0x176c22e859d033e 0x114402a84630012)) (q (w 0x32422f81f90f5e 0x207c2eb42a18116 0x176c22e80450d2a 0x114402a84630012) (w 0x1bc2176c0c903f2 0x355c38186fb0656 0x176c22e82ed0122 0x114402a84630012))) (q (q (w 0x32422f81f90f5e 0xbfc33f858085db 0x1bec37883c9084e 0x2340488d570e06) (w 0xc361ad87af0bb6 0xc3402280250f39 0x117c23185d305da 0x2402a8451086e)) (q (w 0x22c22e80c903f2 0xafc12b40258542 0x176c37987390e9a 0x205422c87a6808b) (w 0x22c02282ed004a 0x15400481f90192 0x2622e846308a2 0x10ac1f5838b01d1))))) (q (q (q (q (w 0x235c04880258792 0x26f430688a10c16 0x1c2a022c45f0f5e 0x13f427b8709074a) (w 0x2a743dc40558dfe 0x242e584fd09ee 0x1e6a045c0e90ba2 0x1c72064c71f05fe)) (q (w 0xcd20fcc7990286 0xa864b6825783a2 0x25ec12786eb0c71 0x27143bc42ed813e) (w 0xb341508dd505da 0xbb617e87af0ba6 0x174c0d48dbf04ad 0x25ec44086be84af))) (q (q (w 0x203c0a182570ef6 0x180c224872b0fd2 0x13f427b875505da 0x2423080e90a0a) (w 0x11741ad845f0f5e 0x50e04582fd08c6 0x1d543c782a10f21 0x1e1428284fd09ee)) (q (w 0x22c00484610286 0x10ec6c5408b8f32 0x13a430141438116 0x240a185cb08c2) (w 0x34c447a42578ba2 0x174c12b819704be 0x240a185c90a9a 0x1d520a1c08b0ba2)))) (q (q (q (w 0x95e2a2809511ca 0xcd42e584e50bd1 0x2423081930322 0x3352150c1430ba2) (w 0x174c275819700fe 0x50c04585d10012 0x32743aa42ed8542 0x19ac25a825f0a8a)) (q (w 0x265428e851b1222 0xbb42e58a2f12ee 0x174c04581430542 0x1cec2e8800908c2) (w 0x41ac408b88c6 0x25ea0a1c5d10116 0x182c31b8d3f147e 0x1dfa12fc60d0bce))) (q (q (w 0x412f87731a3a 0x852150c60d1142 0xae42598d5b0986 0x1fac3be8815080e) (w 0x18342f388a10542 0x48210ac00106e6 0x15c412c842b071a 0x1cbc38b83c90542)) (q (w 0x410a87230e5a 0x1c246d480d4842b 0x97c2b881050d2a 0x1bdc387870d0792) (w 0x11842e982150e06 0x50c619835b0f5e 0x118c000859d08ba 0xd3426f80e908be))))))) (q (q (q (q (q (q (w 0xe343af41058116 0xf2409f8a03114a 0x1e4c38c8c290ed2 0xd3408286f90f12) (w 0xd6c000845f0f5e 0x11740a184631866 0x41604584df01d2 0x1e4c38c813f0089)) (q (w 0x30cc1ad86f90f12 0x137c231814308ba 0x43c22442158116 0x97e2308c010912) (w 0x97c15084f701c5 0x167422e835b0f5e 0x117c231800109be 0x97e27b880e81c7))) (q (q (w 0x38c150c4f70e15 0x3a4082821504be 0x50c619808b09be 0x3a4115866c81c7) (w 0x65a071c08b01c6 0x22c0048313062e 0x13f4074410581c6 0xfac1af87fc842b)) (q (w 0xf2430688a10dd6 0x1ca43f38aeb049e 0xd6c10a87091012 0x16743d7845d1866) (w 0x117c231808b0002 0x8560a1810501d2 0x1dcc38b82c91121 0x1ebc23082150dee)))) (q (q (q (w 0xd6c045800108be 0x50c231845d1866 0x1d4c0cb4215820a 0xf9c1fd8c2f158e) (w 0x294c1e4860d1142 0x1bdc3be87730e2e 0x25ec4b58b9484bf 0x1eec164c6a30c6e)) (q (w 0x1d52176c5d10c16 0x354017804316aa 0x10e1ad86950242 0x17243f684e91aa1) (w 0x34fc17e82b90b96 0xbb438187eb12f6 0x242e8821504be 0x38c0a1835b0f5e))) (q (q (w 0x18342f3860b0c6e 0x42ce80e90086 0x22c619810508be 0x10e3c1846308ba) (w 0x93c164862d0525 0x1cb4176837281ab 0x174400480d50e1a 0x50c22e8c3306b6)) (q (w 0x22c000859d0f5e 0x664082845f08c6 0xdca06ac7830086 0x1c8c38187eb115a) (w 0x50c619845d01aa 0x22c00081050b3a 0x10c0cc845f08c6 0x19ec44840438f06))))) (q (q (q (q (w 0x1bdc38b825f06e6 0x4142ce87830086 0x30cc1ad814301c6 0x1174230808b0002) (w 0x118c22f87af0012 0x375401285f28087 0x117c3d7845d08c2 0x1834450860b11ae)) (q (w 0x13dc1d2880e8117 0xe943f440d58f9a 0x35401287c309ee 0x117c3d7845d08c2) (w 0x1834450860b11ae 0x9fc0cb40258116 0x13dc1d2884c8117 0x9407c80e70be6))) (q (q (w 0x9622e846308c2 0x35622e80e70f61 0x1e64071c0010ed9 0x1ebc01280d5104a) (w 0x152012c6fd08be 0x1ebc23080250122 0x96231873b08be 0xe9402ac0bd01d1)) (q (w 0x35612b86028123 0x24623085d30122 0x65c3e58adb0c05 0x1184012821b0122) (w 0x9602185d10012 0x416012828907a9 0x1b644b683bd0c8d 0x5240a389130f4a)))) (q (q (q (w 0x18b2090c00908c2 0x1c340738d3f0592 0x9643f641438e06 0x280459480e70722) (w 0x26bc2f84147849e 0x375440780e709ca 0x4840a387eb0f4e 0x117423085d109ee)) (q (w 0x52402241218012 0x1f0c3cd80f90f9a 0x242e881430242 0x1ebc0bc8105036a) (w 0x118422e802508be 0x363415d404588c6 0x1d2c3a688c311fa 0x118402287410de6))) (q (q (w 0x1ebc012800908ba 0x116082846308be 0x6041a980dd0b91 0x242e88045065e) (w 0x11601282890086 0xd541a981c50b69 0x376413832f0302 0x242e584e500a9)) (q (w 0xacc3ce40f98ba2 0x2c4c04a41058e06 0x11423080f90c06 0x1c2c42685f081f3) (w 0x3a446184f70f4a 0x48622e846108c6 0x484283817f0599 0x9423080f905fa)))))) (q (q (q (q (q (w 0x1e0c021804501ba 0x17440048d88804b 0x1140488196808b 0x65c26184aa808b) (w 0xccc23085d3059a 0x11602a8043008a 0x117423180f301ed 0x10c012817d0012)) (q (w 0x219c0084025808a 0x95c117837c8087 0x65c4b687b6808b 0x11842e982cd008a) (w 0x14143aa84fd0012 0x14143aa880b01d2 0x116012846101d2 0x1e743f684d70e05))) (q (q (w 0x7e439d40918fa6 0x94417804481bb 0x186c2fb40098012 0x9ac00b808306c6) (w 0x17ec05b80b907b2 0x47c536860d00fa 0x17ec05c4017880e 0x47c00b860d000e)) (q (w 0xae4203808f1652 0x5e13f8746800f 0x23645a340258ba2 0x4d2022c3c9163a) (w 0x2be41f3407d90da 0x28ea041c8a70c42 0x55439240b79626 0x1dd450087428173)))) (q (q (q (w 0x1ba40a6874881ef 0x15c42dd40f98f4a 0x14fc5ca41218792 0x50e0008798826b) (w 0x51e37480350e91 0x378a0bccc37148d 0x60633b88a70c96 0x2920dac8d9084d)) (q (w 0x2c0c2c740a58cd2 0x100c5b24215898e 0x95e23687ae8437 0x96604680930276) (w 0x97e67082d5032d 0xe84269847b0fe5 0x136c06d851d0852 0x1b0c34285b3082e))) (q (q (w 0x248c305881d11ae 0x105a135c4210b52 0xbf439d826b16ee 0x72462d88d3005e) (w 0x5ec0e7825f00d2 0x24b41b2813d02de 0x31cc2f4425f8b52 0x47408d802f0b3a)) (q (w 0x281c3de411d81a6 0x207434287b30dfa 0x1eca08ec73b023a 0x290408e826b887a) (w 0x412f82e706d2 0x24b418c88d30392 0x1044031411d8b52 0xb263de86fd00c7))))) (q (q (q (q (w 0x1ebc449819918b9 0x1fdc04786d10a7e 0x23e3ba87050ff2 0x20a46e98b991ba9) (w 0x6862d481a10d12 0xb3662e820f073d 0x1bca047c2c9011d 0x23c3a1874d00c6)) (q (w 0x249c277811d0b3e 0xc6446982ab0392 0x24b425b80010312 0x23e2d4813d04be) (w 0x167c555812703fd 0x338446982ab0342 0x25409e85a900d2 0x12dc047804d0a4e))) (q (q (w 0x23e12f85a9125a 0x338446981cf0919 0x23e2d4808f161e 0xd5c4d38a79067d) (w 0x123416487b2823b 0x23c0c1813d096e 0x16a4496811d0556 0x12c04a41a1839e)) (q (w 0x234c670806918b6 0x24b408e808f0342 0x25443fc40698b52 0x2332047c7750e0a) (w 0x8dc25f41a18b32 0x18c0cd8367055a 0xae400a818b0522 0x18cc2fe84010126)))) (q (q (q (w 0x3c34288a70d1e 0x10443574015887a 0x6320c5c161057e 0x1a20c6c2110c26) (w 0x157c15240698466 0x28c5c3419b85a6 0x8de11983c683ff 0x1aa212fc17b0c1d)) (q (w 0xa8437f42a5806e 0xab6127897e8543 0x30e215fc3bb10f1 0x1eea164c3fb05c6) (w 0x13e437a42d38da6 0xbb654586290e16 0x98c17388771a3d 0xc3669084ec84c7))) (q (q (w 0x14e2010c02119bd 0x6fc17c81970a9a 0x15e2189c5990256 0x186430684a51052) (w 0x14f439d8119114a 0x14e401781250f6a 0xc4c17c82110da6 0xd5409e82ab0b32)) (q (w 0x24c5d08c2d0f7a 0xc6c1a8888f0dfa 0x34c000876d0f5e 0xd7c1d48a388233) (w 0x9a43d687b30afe 0x251c0bb81cd17c2 0x1ed41268b290e76 0x84436981a1005e)))))))) (q (q (q (q (q (q (q (w 0x30b404983130232 0xd44155888f0dfa 0x1db418d8355027a 0x73c5d080010f5e) (w 0x65c2a68bf88233 0x464119822b044a 0x348a08cc31b0b32 0x180a0d0c2330636)) (q (w 0x214a112c1d50466 0x8941cf85d31952 0x7542a7820b0412 0x8cc11581970342) (w 0x6fc6db851e8343 0x337401042258392 0x9407f803b0312 0x11bc11281971276))) (q (q (w 0xd4444783550b32 0x12c0c440218636 0x44c07f839f024a 0x15b4131893b04fe) (w 0x21d41aa80210baa 0x16640ea830d111e 0x6841a880010d2e 0x267a010c31b0232)) (q (w 0x75418680210012 0x4640d083510d2e 0x7542f440218636 0x860e780210077) (w 0x74c01082af1235 0x152463d41198b32 0x1664000885f03d6 0xc6c49841a18636)))) (q (q (q (w 0x8960d0811883d7 0x65418d81851129 0x5bc44a4225844a 0xa8a131c1950636) (w 0x1ebc0f88a55086e 0xaac0f5813d044a 0xc3629e885e8547 0x16e2151c5990546)) (q (w 0x18342f38d5b1556 0x1bb404f8035023e 0xb7c151877f0e9a 0x4642cc87af0556) (w 0x43aa82250006 0x60c09e82630042 0x4640d088c903d6 0x76c2de89a08233))) (q (q (w 0x98208fc1190042 0x206a0d0c0011742 0x61c01881eb8ab6 0x9d4606835303ea) (w 0x161401081a10326 0x6861a6831b023e 0x622112c2d7050d 0x71c11e8591091e)) (q (w 0x8940cb8c11038a 0xbec6d180ff010e 0xc6c2cc811f0342 0x5dc5c940878232) (w 0x7342cc81ad1b46 0x9a45c940ff8636 0xc6c0e6889502ee 0x5cc0fa411f8b32))))) (q (q (q (q (w 0x64c13a8c0d06a6 0xc6c2c280ff023e 0x6b422a40ff869a 0x153c44a817715c2) (w 0x404381cd01fe 0x21e5d080210636 0x206a07fc55b0959 0x71c01080ff069a)) (q (w 0x2b4c0cb8c11037a 0x26a2043c119010e 0x3fe00083550a1e 0x14e208fc021040d) (w 0x6862cc854d04b6 0x166417d8125073d 0x1dea092c46f0636 0x76a0d6c70b0126))) (q (q (w 0x89608c8021074a 0x1e01a800711e5 0xd440df81c9095d 0x15a11ec31b047a) (w 0x186431886f30d16 0x133425740578522 0x44c21b80570332 0xaac49d827f01a6)) (q (w 0x65c0b9813d0b32 0x99c3aa4057830e 0x303403280610042 0x38c2ce823d00ae) (w 0x4640008087023e 0x94c1a8405782e6 0x8f40cb80570486 0x47c08c80210636)))) (q (q (q (w 0x186434829480af 0x14f401a88430b09 0x19615d8a0309fe 0x1e03280070dc1) (w 0x1c37683dd0fd9 0x2c7401a882c800f 0x1a01ac7030d9a 0x101c3a640078a0a)) (q (w 0x76a032c6671392 0x12ba0c3c1190042 0x8f612381bd038e 0x19431883790e81) (w 0xd44155828f1392 0x1eec18d8001047a 0x19427c814680cb 0x61c5a282f90442))) (q (q (w 0x21c08c87af049a 0x89402b813d023e 0x843aa80e30012 0x19600081770b3a) (w 0xa440cc8c1d095d 0x21c11e83510556 0x5dc2ce822500ae 0x179c08f80210232)) (q (w 0xbec0698a250c1a 0x1ebc2cc831b00ca 0x9bc071813d0002 0x89401081770eaa) (w 0x1d2427c873280cb 0x26cc0338478828f 0x1c140498cce80cf 0x11e4033884a82ef)))))) (q (q (q (q (q (w 0x61e33a868b02ee 0x4963aa812510cd 0x1fd40d6884b04b9 0x8f627c87588443) (w 0x26437880df093d 0x19844fc852d0142 0x1ebc11e83c9163a 0x1fb206fc7bb1882)) (q (w 0x14ac1e487031286 0x37c21b81130a7a 0x12840338685114e 0x4640ed84cf023e) (w 0x61c35386b90042 0x1eec11080e300ae 0x89403280871882 0x19e00087af027a))) (q (q (w 0x88403384f90eb5 0x51c0e68125049a 0x4f400080210f5e 0x89404380651882) (w 0x3bc0c440678f76 0x15c2cc806700c2 0x71c451406780ca 0x2d140f38c0d037a)) (q (w 0x6840cb81db01bf 0x47c08c802100ce 0x68406f819680cf 0x13e400340df8232) (w 0x76c06f87bb006a 0x47c25081190f5e 0x12740438c41027a 0x8407187550002)))) (q (q (q (w 0x19c08b818901ea 0x624030805700ca 0x15c0328067022e 0x13340d584ae800f) (w 0x26a40e28253006b 0x47c003835306aa 0x8418d8001010e 0x30340008b1a800f)) (q (w 0x1c0108119111e 0x1754257856c80af 0x158440d40618b32 0x7ac2cc85d500c2) (w 0x91c0e385990baa 0x15c0c18c0d0002 0x464447835310d6 0x89400380210636))) (q (q (w 0x862cf87ba800f 0x98202bc52304c9 0x52c3d940618a46 0x1432088ee80cb) (w 0xd3400081950322 0x21e2b38c6880cf 0x1ed206fc5990f05 0x144c26c40e38956)) (q (w 0x38418182a681df 0x44e49583f481eb 0xa2a08cc9390235 0x180a08ec355023a) (w 0x174c2e88095016e 0x1eb205bc00908c2 0x1e1208fc46103ee 0x14143e887c310c2))))) (q (q (q (q (w 0x3744e081d9024b 0x118400487990ba6 0x51e08f873b08ba 0x60e58f81d3165d) (w 0x12aa021c4610085 0x174c1ea80430306 0x10e05b811f028e 0x1d5205bc4c50955)) (q (w 0x22ec1b2411f853a 0x60e0b18798828f 0x1b6a0c3c4f30f71 0xf4439d416382c6) (w 0x17440a7829e8313 0x65a0d0c3bd0012 0x1eb20d5c22d044e 0x174428a81bd8ca6))) (q (q (w 0x11841e141cd88c2 0x174428881bc83b3 0x7ae1e181bd88c2 0x121c23085d30b1e) (w 0x174c0f5899683ef 0x7ae243800908c2 0x1122112cb1303b1 0x9dc2b5422788c2)) (q (w 0x174411381bd01c6 0xb8411284610ba6 0x1520fbc1f705b2 0x7de0fb8225877a) (w 0x684113c5e501d1 0xf0c0e68a7a8343 0xac08a41cd88c2 0x120c17b810c8057)))) (q (q (q (w 0xac19b80890916 0x10c004848303ee 0x65c231848b0c12 0x160c0d081cd0ba6) (w 0x7ac113848711e2 0x65c0f68da28057 0xac1de81408087 0x2262e8819104ee)) (q (w 0xef404481b90c05 0x2423085d10056 0x13c426c81408057 0x242e883bd0113) (w 0x6f40ec802b032a 0x174c015827f0b12 0x6f42c7402b890e 0x1542e984870056))) (q (q (w 0x70c66384488057 0x1ba409282a50eaa 0x1e943f4879101f2 0x118427b87491026) (w 0x24015845d01d2 0x19ac0f2405588c6 0x17443d684fd0f6e 0x15602a84610ba6)) (q (w 0x27c38d838b0cc9 0xf2401b80e70ae2 0x1b6c3c187bd0eda 0x1ebc23087ad0f62) (w 0x117c02a800108ba 0xb2c231873b0056 0xac00485d30ba2 0x1d5427e87b703aa))))))) (q (q (q (q (q (q (w 0x89423087ad0a0a 0x4ec43686fe8057 0x1bfa01bc08d04b2 0x15643684230126) (w 0x1ad2074c2d717ed 0x1eea07cc5eb112e 0x96c3dd41258ab2 0x6862a587ba8283)) (q (w 0x1eea0dcc54d0f75 0x14e43dd41bd8a62 0x7362cd87ba8387 0x154a0ecc5230aa1) (w 0x148c2aa41e58a46 0x7de2c987ba83d7 0x1eea112c5490f75 0x232c3dd42278ac2))) (q (q (w 0x91e2918972847b 0x25e2129c9c10f75 0x2a4c3dd42598a46 0x9762918ac284b7) (w 0x1eea130cb450f75 0x148c1254263971a 0x9962918be68497 0x1eea133c52306e9)) (q (w 0x33543dd426f97de 0xa2e2918d1a84eb 0xac214ac5231a3d 0x35543dd429f8a46) (w 0x87e291821e8547 0xaba152c2bd0f75 0x364c3dd42a78a46 0xac629185ea855f)))) (q (q (q (w 0x1eea15ec6510f75 0x228c3dd42df963e 0xc4e55587ba8607 0x1eea18acd370f75) (w 0x29c3dd405980b2 0x5de2918176814f 0x47207cc52301f1 0x1a432c411d8466)) (q (w 0x13401d43178be6 0xc6602681ba8077 0x25630184c10129 0xc6e3c284fd0f1d) (w 0x3c192c8b507c9 0x442195c43f0802 0x13cc3bd40f381e6 0x19437e41118ef2))) (q (q (w 0xbd617a87b2866b 0x2f8410843378f32 0x1e4427b87848677 0x8b40238210867b) (w 0x2e9c027433f834a 0x7543a8404f8006 0x4463bd84f90222 0x244c34482b51709)) (q (w 0xb6a1a1c47b1ba6 0xc4a16dc5f3087e 0xc4e0fb87b30012 0x89c5c481cf1345) (w 0x3040fb8347832e 0x98a060c2270372 0xa2402c894d18d2 0x70c1918b048373))))) (q (q (q (q (w 0x89c27d41c395da 0x37414d42639712 0x98c003826912e2 0x6e43d781c30a7a) (w 0x113c22687bd0f66 0x3762cb8289086e 0x28f20dcc227113d 0x37456241c38802)) (q (w 0x6f206ec4eb0b2e 0x3740928225844a 0x7b413340dd8b2e 0x3741a5c7d504c7) (w 0x166442440dd8b2e 0x654191828a86b3 0xeec0b187b28517 0x13f43d683cd097a))) (q (q (w 0x4f447787c10f32 0x1744131416389d6 0xd1c44f416382c6 0x7dc0c881950476) (w 0x11bc5f889648477 0x24477823b10b2 0x13ac0c881950512 0x6545f8423b827a)) (q (w 0x6e42ea42638322 0x58c0fb823b04c6 0x1e640a887b282c7 0x6e45c441518e76) (w 0x1c740aa86fc8373 0x1f540b141558f32 0x106c6af8b7c8477 0x25c42e6845109f6)))) (q (q (q (w 0x6541fd81e50f7a 0x19c2e785d109d6 0x19e3ea833304ce 0x268c09083190e75) (w 0x1f043de87830b56 0xa2c06e82890f62 0x19c2e8843709d6 0x1f5419982670b9e)) (q (w 0x19c0f285cc80cf 0x1f5419984eb032a 0x4865e48c8480cf 0xccc133859500ce) (w 0x1f5409040678faa 0x171c14480c08243 0x13ac199806703ee 0x1152033c3a50242))) (q (q (w 0x13ac2e5851d0922 0x30619688ef0472 0x1d343ca87150e5d 0x10045dc87408243) (w 0x93c11180f71402 0x193439b42398512 0x1c643c4878b08ae 0x1f7c38942638f5e)) (q (w 0x88c11c80f71402 0x1ebc0908263049e 0x2fc1f880f78512 0xb9c0c280c702de) (w 0x16640fb80050556 0xd3447780c10ba2 0x3740c881950512 0x2892002c0670476)))))) (q (q (q (q (q (w 0x2fe111824f0502 0x3245548d910d39 0xbfc6c840c18e3e 0x1e8c3c780e10d3a) (w 0x302063c7e70e52 0x3743cc897109fa 0x7dc00280670476 0x8a443e40c181be)) (q (w 0x3dc05f81c08193 0xa2402682cd0f5e 0x3041db84ff0eaa 0x37c064889f0a3a) (w 0x19c11d80dd09d6 0x7dc2cc85d1000a 0x2fc4a480c6817f 0x14033823b01ba))) (q (q (w 0x1f542ca81f70b32 0x30615b87e2817f 0x31e2ba882b0681 0x31a064c0bf0695) (w 0x4945c440c7856a 0x2fc14481b881bf 0xa2406f80c905d2 0x3de17480c9017e)) (q (w 0x13ac07b81f30bc1 0x3de05f806701ba 0x1e540f98a43018d 0x8ec27583590b96) (w 0x37422a40c7817e 0x1e6407b80c700ce 0xc8c06f4005800a 0x13ac144800504de)))) (q (q (q (w 0x2fc18680c9017e 0x2e22063c2d1000b 0x32414480c7044e 0x354a063c0bf05d2) (w 0x31c3c1831303a6 0x16064800508e6 0x3243e083131979 0x172c22a847309d6)) (q (w 0x19c05f800505fa 0x1eca002c4eb01ba 0xd3a033c73b07c6 0x206121808110de) (w 0x20405fc3d10f65 0x58c033832f027a 0xcd4000876d069a 0x1bf2040c73b02a2))) (q (q (w 0x45c01c83d3027e 0xe422880648073 0x57c37340398dfa 0x9fc0ad887d1242) (w 0x2c1c4d48a8b0466 0x4f4040834d1416 0x114437e8001065e 0x2c7415589fe80cb)) (q (w 0x1fa40398a0b049e 0x31e00387490f22 0x333458e88510dc1 0x1e2a064c6750d16) (w 0x22e4064407980f2 0xaac03c8d3f0c62 0x13e43aa862906a6 0x1c197813d018e))))) (q (q (q (q (w 0x1ebc000876d0126 0x114422786fd00ca 0x19622883370072 0xcbc3148a8b0065) (w 0x140c1d287fc8067 0x82c3aa80ff09fe 0x29605287b280f3 0x376236813d0272)) (q (w 0xcbc2ae856700f1 0x1e405283f880f3 0x2c1c236845101ba 0x4f40328033065e) (w 0x114419b80390e76 0x1960b080b88067 0x1bf40328ca70f3d 0x1e6019815480cb))) (q (q (w 0x24c16080b30089 0x1c3c180a581c2 0x43b684370f5e 0x13f445587b68167) (w 0xe5c3d680b305a2 0x24019871d0dfa 0x1e622687b100f2 0x1e41e981530db5)) (q (w 0xe601c873b0dfa 0xe43d980330d31 0x54c39240338dfa 0xe62e186e30e0a) (w 0x2c7203cc3cd0f71 0x1eca059c3c9036a 0x4bc6b340b9859e 0x21459382830196)))) (q (q (q (w 0x174c2c6846308d2 0x6bc58983be81bb 0x6ac014821100d6 0x316c23780dd032e) (w 0xc2e9858f008e 0x17641df402988c6 0x66a06ec46308de 0x1aa051c0a30ec6)) (q (w 0x8440f781af01ba 0x163c62d81970356 0x118c00180470146 0x25206ec16d0ba6) (w 0x6bc2ec846f118a 0x92a06fc5d30b1e 0x2c9c06f8613096a 0x28c06e81950342))) (q (q (w 0x5b400180470b1a 0x180a051c5d308c6 0x6743c840dd88de 0x1b7206fc8df0e56) (w 0x1c7c3e1802702b2 0x19e436180df09ee 0x1a3c34286870bda 0xc4427081fd08ee)) (q (w 0x1ebc30889230942 0x11a4237846308da 0x37c118824481bf 0x1d9c1fd80dd099e) (w 0x178c194828313c2 0x368c16b80e9134e 0x10e237855b0086 0x88427b80270f85))))))))) (q (q (q (q (q (q (q (q (w 0x13dc62140dd9632 0x37e3d780dd003a 0x11b400084a10c22 0x5a4491816f027a) (w 0x2c4c231846f08d2 0x156c16b800d01d3 0x360b7846308da 0xd2416e809d0b8d)) (q (w 0xb742ff40318062 0x22ec0fa40f78692 0x172a07fc5bf06a2 0x11542e880ff1942) (w 0xd3401880f7016e 0x5cc2e985d1001a 0x5a4231846902de 0x2de0f2803188da))) (q (q (w 0x1d540cb809b1611 0x208207bc5d1054e 0x174415380f701ae 0x20840d2864e81af) (w 0x2dc06b82450ba2 0x11205bc12d08de 0x1e143b78037086e 0x14144b6871f0f86)) (q (w 0x11a43aa88670a8a 0xde23687af08de 0xb6c146862b001d 0x6646e9831b0a4e) (w 0x234c0c683a50556 0xf2402d4045827a 0x13dc38f87c30f8a 0x1db206bc221067a)))) (q (q (q (w 0x1ebc23780d7008a 0x11a4096813d0002 0x118c620800702d2 0xca401b816f08da) (w 0x1c0188c41016e 0x5a4236800108c6 0xc6093812d02de 0x1b5c37c853f08fd)) (q (w 0x1e5c38c87850f16 0x2c440bb40378f2a 0xbaa022c6750d16 0x18c431d828d147e) (w 0x1ebc01b824f008a 0x1dd402d8716806f 0xdc3b4821d13a6 0x35c119818d0332))) (q (q (w 0x118c2378469022e 0x4f423680010f5e 0x4b40b7817302d2 0x86c1c5832a806f) (w 0x1dd43bf87170dee 0x45c10e89d30ede 0x248c23687af08de 0xc5a05bc46908c6)) (q (w 0x248c00080dd03aa 0x1c1436f87f881ef 0x1ae407b87fb1046 0x128401b80b7008a) (w 0x1ebc231846f08d2 0x5a409e846d0002 0xde018816f02e6 0x7c40e88a7f0c05))))) (q (q (q (q (w 0x3414f88bb032e 0xde018846f006e 0x29fc022c0df0a4d 0x65c45d809d03a2) (w 0xfec620810f001a 0x423784a1006e 0x248c0b7813d08da 0x11a423181690062)) (q (w 0xde01880e8801b 0x1f4436e80150f9d 0x13e43e187c50dfe 0xdc05b80158a0a) (w 0x5bc018800d0eaa 0x128409e816902e6 0x1ebc231846f08d2 0x472006c46d0002))) (q (q (w 0x411985a703aa 0x37427b87c48063 0x543aa80310442 0x11bc2508c41016e) (w 0x3423680010f5e 0x5623484631246 0x3400a829f0085 0x221200ac4630072)) (q (w 0x1ada01bc00d053e 0xdc3fc80398a7e 0xf24052878b0402 0x1f8c39287fb0e0a) (w 0x118c491846d0f5e 0x43b6801508d2 0xa7c03840438d36 0x1f3a038c00d134e)))) (q (q (q (w 0x1d54155850501f2 0x1c40188b711882 0x128406f8a8b0486 0x34236800108de) (w 0x5423484631246 0x80401b40318086 0xdc07a878a806f 0x1c141e480390ff2)) (q (w 0x1f8c3ba87250ff6 0x43d780150062 0x11a4231892308da 0xc62718146802b) (w 0x1dbc3e880f50f09 0xde1e484fd0e3e 0x1ca43bc80f50f1d 0x17cc1e48037101a))) (q (q (w 0x248c00a80030062 0x43d7800d08c6 0xde234846f08da 0x1bbc640815908f5) (w 0x17b434289250ff6 0x2d1c07086810cf2 0x74443740438792 0x1c62318003046e)) (q (w 0x80a021c0430e39 0x10c052c7e909ee 0xdc0278071067a 0x54001860f0062) (w 0x118c23781171246 0x11a4006846d0f5e 0x2dac05482f2802b 0x11bc2f440318006)))))) (q (q (q (q (q (w 0xd5c0e484b0806f 0x342e981a50456 0x32458e87e88087 0x24c69f86310cea) (w 0xaac19e876d0542 0x75411882331882 0x65c4d385e3197e 0xc420480370086)) (q (w 0x43d7800d002a 0x11a4237846308da 0x1f3c15882ba8087 0x22cc3b685050f86) (w 0x4c433404f8f5e 0x13c14f85e30027 0x10c3aa84630062 0x34236846f002a))) (q (q (w 0x1c1200ac4690002 0xc21b803301be 0x42e888b1111a 0x10e05481968063) (w 0x1d52027cb6b0df9 0x4c038c1971162 0x282c58381c5009e 0xc2009c46f065e)) (q (w 0xa82018c5d1054e 0xc2c43387550c1e 0x31044fc404f81aa 0x10fc07085c30792) (w 0x1c0c37c82ed05ae 0x142c1a986f10e0a 0xc402781970652 0x11bc2e984a10026)))) (q (q (q (w 0x343d7846908c6 0x4e2368015000e 0x31c69f80c90c61 0xcf43b680d70126) (w 0x26c3aa82310466 0x946dc8c410066 0xca41a982ab05ae 0x43d785d1134e)) (q (w 0x1c2018c0b1000e 0xce1a682dd10ce 0x401981e305cd 0x11bc23180310ba6) (w 0x2c408b846908da 0xce00680150026 0x65c11f822b0489 0xcc1a98357065a))) (q (q (w 0x11bc23481170062 0x11b400a800d08c6 0xe1423b400d8026 0x19e4450868507ca) (w 0xc945ae40138cfa 0x4c21283830716 0x566e480138792 0x17ba018c4010025)) (q (w 0x1fe412783010d42 0xb6400a87750f3e 0xf240068463058a 0x118c40c80028067) (w 0x118c00a87b2809f 0x13f46b887b6802b 0xc019801505c2 0x9ac23687af08c6))))) (q (q (q (q (w 0x21dc0cb401588c6 0x543df403383a2 0x15dc15686ba802b 0xb643f684010a7e) (w 0x1fa40e88877032e 0x1fbc18084f70be6 0x543b987e30f3a 0xaac006846908de)) (q (w 0x118c001846d0f5e 0x1a8409a4015809e 0x11bc00a87ac809f 0x180a00ac7830dfa) (w 0xc237819703a2 0x2c3417082d908c6 0xb92038c5d30dfa 0xc006881903ce))) (q (q (w 0x133407140a988c6 0x64c25080b78ba6 0x17440548db918fe 0x5600a80710dfa) (w 0x9621b80251245 0x174413f827d1725 0x1efc01888d080e3 0x1c423187b30f7a)) (q (w 0x24ec3d780eb004a 0x11a423685d105b2 0xc0f38bbb08c6 0x5410286fd08c6) (w 0x4e21e8012802b 0x960b680290145 0x1eb2014c4010025 0x75401b4031817a)))) (q (q (q (w 0xde23186fd0006 0x1c636d81830f65 0x9c40508099093d 0xe2c33a86a507d6) (w 0xa5c31d863906e2 0x26612783c905e2 0x286099820f0809 0x1eb438e80e10131)) (q (w 0x5943b687830f62 0x118c00181ff099e 0xdc23687af002a 0x774250846908de) (w 0x28e0588195006e 0x30404cc4fd0131 0x2a63e2878b0eea 0xbbc12782ff0ed5))) (q (q (w 0x181434085ed05e2 0xcc39540bd81c2 0x1c7c27e84f70e52 0xcc05e87828067) (w 0x2a405187af0792 0x7fc234846f0942 0x3400a84630006 0x2c401b87af0432)) (q (w 0x11ea019c16508da 0x82420240a390f6 0x31e23180030183 0x27413b851d0c05) (w 0x174400f83c118d6 0xcc058801508de 0x31c0988211034a 0x1da00fc4630006))))))) (q (q (q (q (q (q (w 0xfec3b68b1d049e 0x2a405e871c80ef 0x10046e9409d8792 0x361c0cb40a98a4e) (w 0xbf429e80a903a2 0x1a8c58e82eb1bd6 0x18c431686750c6e 0x1db4001824f0526)) (q (w 0x1dc04e801f004a 0x1ebc00684690942 0xdc02b808d0432 0x664058801503fe) (w 0x11b423784b5034a 0x1e0c23180030ba6 0x1eb200fc0b1006e 0x34c012c7830132))) (q (q (w 0x15c01980a080af 0xdc3d7846f0942 0x1db400f821908da 0x54231800303fe) (w 0x16c30840158162 0x7c30a871e803f 0xce589841a803f 0x18441bd843f01bd)) (q (w 0x2943d783c9003e 0x289c164401f867a 0xde3d78c410982 0x1f1202bc89b0f61) (w 0x1cc27b805b9886 0x1de2e98c41161a 0x9c0c586bd03f5 0x1f0c37f86dd0f9e)))) (q (q (q (w 0x219c282887d0a8a 0x50c0ae84a103fa 0x174c4338b0d061e 0x11b412b83ff00ee) (w 0x3400a846908de 0x75404a407788c6 0x11bc20281a505c6 0x3403b80150ba6)) (q (w 0x6b427b86fe812b 0x1a2445386eb0cc2 0x1db423e824f0d0a 0xb8c2608311067a) (w 0x10140ae85d3034a 0x11f204cc7af0792 0x24c1d48d3f0c56 0x1c0c08287890dc2))) (q (q (w 0x25404c87730406 0x574234846f022e 0x11b43d78463002a 0x7204ac00d00ee) (w 0x7601b805b09ee 0x19843c083a50ef1 0x229c27e83c90026 0xde1d4847d0d0a)) (q (w 0x1dcc04880930105 0x20a4342819f0f5e 0xdc0d640838d12 0xea423e80831136) (w 0x9ca01bc7af09ee 0x24c3778673086e 0x1b5436c83c90026 0x1bf401b86e10dda))))) (q (q (q (q (w 0x8140cf87af0ba2 0x11bc2e9801d012a 0x118c00a815d08d2 0x1ecc006807708da) (w 0x19bc494403788c6 0x1b7402a82b3163a 0x1f0c3cd86ff0ede 0x1d54187801d0a0a)) (q (w 0x174c03b87af006e 0x574234846f08da 0x76231800d002a 0xde1d089d90621) (w 0x1bf402ac09300ad 0x11a43d7876d0f66 0x107c01b800d02ba 0x118c00a846d003a))) (q (q (w 0x331c122403788de 0x11b400e80370066 0x65a00ec46f08c6 0x26c3e582590016) (w 0x10fc0fd896d0e3e 0x14142a28027086e 0x7f42e884a110fa 0x9e3d9815d0482)) (q (w 0x95c013850500b5 0x11b408b81fd0492 0x3400a846908de 0x28b2013c01d08c6) (w 0x8bc11485d90116 0xdc27b8072806f 0x118c1fd8c4100b6 0x7400a846d08de)))) (q (q (q (w 0xd1201bc0270eaa 0x15e3258b870556 0x226c347808d035a 0x1fa438587a508fa) (w 0x15c3b7405b8fea 0x226c02a868f011a 0x1f143cd86ff08fa 0x95c02d84f70f86)) (q (w 0x57423784690622 0x84c231800d002a 0xdc0138755003a 0xe141f286e080ab) (w 0x229c345847d0752 0x15e1a286430c92 0x153c15980130e21 0x27843b68105032e))) (q (q (w 0x4e02b82ab033e 0x1b643bb83a91135 0x1ecc009879d0df6 0x11a4102881902ba) (w 0x84c231800d002a 0x154114822f006e 0x1ebc00e80270eaa 0x21cc05b401388da)) (q (w 0x7e032801e803b 0x72013c9230089 0x7540cb8027063e 0x45c032801f039e) (w 0x11bc23684690ba2 0x943d8401d88c6 0x4cc06980eb0eda 0x1ebc234846f02ce)))))) (q (q (q (q (q (w 0xf5a00fc04708da 0x1c743b687b10126 0x1bf425584b7011e 0x19400e8b131882) (w 0x3041088199003e 0x3423484630942 0x11b43d780150ba6 0x2b4009833f008e)) (q (w 0x85c006c01508da 0x1b1a009c2171032 0x22a42bd401d88c6 0x14242d6401f87ce) (w 0x19e441486c10aea 0x21c00340258cfa 0x97c5b58042800f 0xde0ea8b88804f))) (q (q (w 0x10e0e682271346 0x6a40e6825312bd 0x11c2021c2d30086 0x207c1a0404580b2) (w 0xb7409140558236 0x2174230886680af 0x15f430480570eaa 0x16e02c813d0ba6)) (q (w 0x1963cc81490e75 0x1bf2039c6fd08c6 0x16c039406580ca 0x1e84262825a80e7) (w 0x104237879b0a02 0x10602d807305ea 0x54202dc0590839 0x1ce00182110172)))) (q (q (q (w 0x1e64037814d0db5 0xac24d873b020e 0x344558807308c6 0x8f42c781cb038e) (w 0x6440c985d30c12 0x1be02082e1027a 0xa8c1df86011711 0x11c62d84a900da)) (q (w 0xb842e985d10036 0xc02b815108de 0x1040378419027a 0x4f4001805700e2) (w 0x6e020806f0832 0x15c00d822d00e1 0x10403784190006 0x174401b401b827a))) (q (q (w 0x143201bc0030ba6 0xc01b85d30346 0xde23785e905c2 0x8bc020c2a910a5) (w 0x15c587804080af 0x2e2202bc003007a 0x174410881d50346 0x1b600180570ba6)) (q (w 0xa6407e80a709a9 0xfc2e985d10e76 0x1be15487b103aa 0xd440bd81d50671) (w 0x6440c9806f1582 0xa74017805705c2 0xdc022806d0726 0x174c2e882250006))))) (q (q (q (q (w 0x3f457284d4806f 0xfec0ea803f0532 0x8ac0e382bd0b1e 0xaa401b8213045e) (w 0x1ec42e9800300ae 0x222001c2e10036 0x240158419042a 0x6442e985d10006)) (q (w 0x174c23080d48007 0x222c08f8448806f 0xac23080370086 0x174c20e865c8057) (w 0xc015814f006f 0xac16e82af00b2 0x46201fc0590006 0xdc020404381ce))) (q (q (w 0xc01580371236 0x16a01bc03f00b2 0x1efa01fc0030056 0x17e447a4041807a) (w 0x16b2022c03f15ba 0x10f4367805790e2 0x174c2e88b8880b7 0xa3c1e585de80db)) (q (w 0xc1c04982b30cc2 0x1bc513829880df 0x1a1431988a70222 0x1b3c1d881e90d1e) (w 0x14f40d8840300b6 0x1643d785d3136a 0x13e4008405b85d2 0x1c2c27987090e16)))) (q (q (q (w 0x136c02b401180b6 0x8541d0800b0046 0x26d429e843d0022 0x1b402c87af0ba6) (w 0xdc01e803f008a 0x1ec4020801b0006 0x1e92001c02b0f66 0x20cc007400b8462)) (q (w 0xc9c1bb87b8801f 0x1ffa008c79909ee 0x6e0df81a504aa 0x65c06781d10215) (w 0x4f400883090036 0x13dc280866902c2 0x2e11a800a8023 0x319c0ab80110e39))) (q (q (w 0x2c27b8ca48023 0x2e02382110462 0x44005815f1969 0x8cc19d401b82c2) (w 0x57400d84f70dd2 0x2c423980110016 0x52c39d816102be 0x16bc49e89428017)) (q (w 0x136c3e887cf0562 0x6fc58481b30606 0x405882e70392 0x269c17e832f06fe) (w 0x90c067837704aa 0x1d5427c85050f72 0xeec081806a8023 0x90c1bb804915e6)))))))) (q (q (q (q (q (w 0x1414008881b0f8e 0xb2008c7550a06 0x90c545806b0186 0x2d407280490776) (w 0x4f4000876d0022 0x1d5427c85050162 0x460a5800b0e76 0x4448082bf0f49)) (q (w 0x1cec3aa84f902c2 0x2e334814b0016 0x13c3de40118dfa 0xc141aa8ac105fa) (w 0xe943d887bf087a 0x33c198878304da 0x13e43dc826116d6 0x1ed40008c770f5e))) (q (q (w 0x4423787550a06 0x1edc09e80010eda 0x24d2008c04d10fa 0x2c00886fd004e) (w 0x11cc03885870312 0x12bc2ad863c8017 0x4dc3364011896a 0x268a00dc13d0026)) (q (w 0xe7c0dd402383aa 0x12d43db820f004f 0x2e242e881cd1346 0x5409d402b844e) (w 0x24c04f86fd0e76 0x100403d4015811a 0x1efc05f809f0f62 0xeec3d784670f66)))) (q (q (q (w 0x1cec4eb80050f7a 0x5fc1cc8c73073e 0x13cc3d68c670f72 0x77425a820f09fa) (w 0x1ec2016c1df0f6e 0x1ef43df813504a2 0x34c3db817f074a 0xbc427e84f70062)) (q (w 0x93c31686370d46 0x1a2c58840378f5a 0x1ecc3db817f074a 0xc431d813d02ca) (w 0x2f441d384fd09ee 0x1cec37e82f10272 0x5404f809301a6 0x66401b8293011a))) (q (q (w 0x561cf87ad049e 0x254c10885cf01dd 0x4600884b5095e 0x1efc3de853f0b59) (w 0xcc21b844f04ba 0x4a422e84330062 0x39c06c87b10e3a 0x18dc36182f101a6)) (q (w 0x27c26d82930c5a 0x34016873b09b2 0x66400a85d10ba6 0x1db4015824f0022) (w 0x142006c3e10f06 0x25c437e82370a66 0x463de82ab0572 0xc0437e82d50f31))))) (q (q (q (q (w 0x34fc5e0809305fa 0xe5429f80370022 0x130c28887bf04ee 0x136c3de84b7074a) (w 0x13dc3d6401189b2 0xbc200ac09f128e 0x1ea43d880e71b06 0x12c1ca8947078a)) (q (w 0x5426c84f10062 0x1ee426681911702 0x174c0178783049e 0x70a00ac55b0b9e) (w 0x251c4eb87b3017e 0x1efc29f81bb0096 0x1edc64880050742 0x1ef400a801103ba))) (q (q (w 0x174c2e7855b096e 0x83c10584b5095e 0x161448783001a 0x77c4af85cf1345) (w 0xa4c41b8572801b 0xfe41f7808d07f6 0x16b44b082f08023 0x1cec26d843d01ce)) (q (w 0x11b426c87b10f66 0x442e8846508be 0xe943de87bf0a7e 0x83c63980311626) (w 0x12d401684b70332 0x143d785670956 0x1e0c144824f001a 0xf6c0328042800b)))) (q (q (q (w 0x2f54623873b011a 0x10dc079400d8002 0x21842fa813d03f2 0x14a008c301022e) (w 0x13340ba8b3f13ae 0x1c743d981150586 0x5621b8441087a 0xb6177887f11b9)) (q (w 0x1c72018c07d01f5 0xb4069803101c2 0x43cc8301002a 0x5ac0bc86fc802b) (w 0x14fc5e2871d02ca 0x4f427c817f0f7a 0xf24008873b002a 0x7ac180800d07c2))) (q (w 0x16842ca87b10f7e 0x7bc0f684ab0ba2 0x75c4af81950322 0x331c3cc875503be) (w 0x143b680010ad2 0xa940eb40058f06 0x140158cc703be 0xb)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,1121518917392867442),(2,1892538),(3,1139537714217492667),(4,16980386015),(5,9664471073),(7,10588976087196683132960),(9,127008559587443),(11,1139548159443673269),(12,134702188298408),(13,69821332840994339402932257),(14,1013412731167154326),(15,36573843362474465589395478),(16,16845856882),(17,1108014716453085366),(18,104878927082586842463961144),(19,14899331179),(20,37783396492990288990232655),(25,1085494518823461078),(26,9150666051476314767528),(28,37783396492984790827851801),(29,12550791327),(38,13892968607),(42,19647258430245742634549270),(46,27808651527870649867649046),(47,114910240563337),(48,100067639189619),(49,309521583664748077784295014425),(50,105563720712225),(51,123155906789409),(52,596757829361011390874142089307),(58,105563317805113),(60,15100411982),(63,9335178522162168692904),(64,1139543211909562401),(75,27808651527870649867649038),(81,1562802403186180128),(83,41543364650560587125450560917668618254),(85,123709085065294),(89,34760011924706101771321366),(91,1117024663949869158),(98,1032479775976032704315389599826),(132,66801121378429599340478600),(134,8117288054694580748432),(137,14497276054),(146,16712130674),(149,9224214311701463752858),(160,102816485367922),(161,1499200),(162,3579078226246335963158),(168,123158188507169),(191,16711999600),(192,849264650346164774728439889952),(195,1966187),(199,9187347846251589001384),(219,136352327991353),(221,1687659),(222,137455464251506),(230,16846250098),(236,138555110105203),(240,14698537102),(242,136355884990579),(252,105563585519647),(259,1884334),(262,100067437764751),(271,76473708738638733941039219),(275,16577781874),(291,9335169529810011930739),(297,12550856818),(306,75564800543960885569470579),(308,14698373279),(314,1139545957803114610),(330,5132063720527541265758797457358963),(333,36574286124867380379582496),(334,1121528812326477993),(349,36574286205931623916429337),(357,1135044561695850610),(367,122608097337458),(394,137453383573618),(400,106115489833113),(408,106115422724249),(417,337598992083099446934965868778846706655264),(437,1139547610694869214),(451,1687599),(461,105563720261665),(466,16980517099),(486,16175079502),(487,16174022734),(522,102815008776220),(570,129207515930738),(605,1013416031379914905),(606,14899871822),(630,76473561182725831608721580),(637,2072806),(673,1917102),(738,9335178535360402374876),(756,1917134),(791,1292586425543950368),(825,284755528881373903497283764246),(854,37783211917454912755327005),(858,36574286124867380446691360),(865,3416445),(866,1966127),(868,15503646886),(980,16980386011),(1056,136355952591079),(1066,10551947470165694996494),(1071,139105000128685),(1073,1013416029701980302),(1081,76473782584190414391574709),(1089,86322065391674),(1097,36574286156372784414244886),(1098,106115490021536),(1100,968375087236792470),(1107,3383639),(1108,3088727),(1115,128105185640615),(1118,14899863567),(1134,12765664863547799822362),(1146,1966310),(1179,37783211921949166198521888),(1183,995415377369866427),(1198,16577683610),(1208,136352327213111),(1211,1139548160517701813),(1216,15503007783),(1232,15839617211),(1233,135255433855150),(1259,16175079631),(1266,1292586425275514912),(1280,26296202859679909463449626),(1286,137455463710834),(1287,869297544769020057),(1293,1013416031648391321),(1296,29319845686869884500393998),(1298,10551929453568162258970),(1366,138554573152443),(1385,1139547609687875765),(1405,10551929453568162258958),(1413,15772115053),(1417,16712081639),(1422,12618090910408166268950),(1447,14698545359),(1476,1126035159256580210),(1496,26296202859679909463449614),(1514,135252212441174),(1526,76170628670473785845219484),(1534,138554572759146),(1542,1139516821147680944),(1558,136349643120727),(1585,842273747646120104),(1588,139104731513019),(1593,14430101646),(1635,15503646895),(1655,968375087236792473),(1659,1058466323385245879),(1671,137453652009114),(1696,1139513522210095258),(1705,1917158),(1756,1139548160517415093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1951303 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x331c00281d30a85 0x2c4c0db8054801b 0x33bc17e8aad011a 0x4ac17d8d411132) (w 0x33dc3d880f101b6 0x1ebc5ea873b03f2 0x15a42d180010f32 0x69c0cb800518c6)) (q (w 0x3466381db0d92 0x1ab439d40118e3a 0x1efc2ea853f0026 0x1b1458983a50f7a) (w 0x10b41b540158792 0x2ab44208d4115a6 0x14445a783868057 0x4400a87b10056))) (q (q (w 0x43cc82530e3a 0x12ac4d085a30eaa 0x65c0028c630ad2 0x331c0ed86c9034e) (w 0xb141434011801a 0x18c1e74015810a 0x19437e80750a0a 0x1ef40ec87bf002a)) (q (w 0x1d540008b13074a 0x15a425584b7198e 0xb1c08082868003 0x2ab44208ad30a9e) (w 0xbec07588830002 0x318c0cb8011063a 0x76c2d186c9034e 0x15a41298cc7001a)))) (q (q (q (w 0x21ca000c00505d2 0x1664589855b0046 0xe9401a400d863e 0x61c3db401183aa) (w 0x11440a8805c802b 0x17c066402b886e 0xf3437e839f0066 0x13f415d87ad097a)) (q (w 0x172400b853d050a 0x2bc1e4809f0056 0x174c2b380070f5e 0x1edc18f81930b32) (w 0x1eb200bc76d0e76 0xae28884fd0732 0x25c4639829b0f5d 0x14f460683a10686))) (q (q (w 0x36e428e84370102 0x1ecc01589770b8e 0x2425b820f0412 0x5c2ea84ab096a) (w 0xc7c2cc876d002a 0x440ed87b70f7a 0x6540008193001a 0x89c13a4009800a)) (q (w 0xba40048882802b 0x5401d8d4101a6 0x64c006801103b6 0x260ca80050002) (w 0x5663484670375 0x3e21b800f1449 0x174c2b3842f0f5e 0x1ea43d98067002a))))) (q (q (q (q (w 0xec39d800901e2 0x16643b68d4101a6 0x6540ed87b70f7a 0x40c9800d0022) (w 0x257400a4009800a 0x83c015821e802b 0x5e25584b51082 0x1c7406d81f91401)) (q (w 0x2ec445e85e88057 0x25c401584510102 0x1c03f84ed0f5e 0x1ec400b85d30ace) (w 0x9ec01d873b002a 0x24126814105f2 0x3400887b703b6 0x1db40c98195063e))) (q (q (w 0x2600285990002 0x12ac25a81cf116d 0x424616400d9346 0x7c14a85c507f6) (w 0x130c0e481cb013e 0x12bc39d80af096e 0x1db40ea81a50076 0x7943d787bd0b32)) (q (w 0xe943624011832e 0x217c0088755048e 0x1ebc0f289710792 0x174c2b38227000e) (w 0x1ec40028599001a 0x4600480010eda 0x4008855b0019 0x3a008c009000a)))) (q (q (q (w 0x1ebc3de80d30736 0x156c4ae842f000e 0x1ecc00685d30ace 0x4413487a90e76) (w 0x1db400285990012 0x13f403c40078002 0x136c26c87b709e6 0x14fc30586c30b5a)) (q (w 0x89c3d787bd144a 0x1bf2004c5670ab6 0x7e409f88951436 0x1c742ea8009027a) (w 0xbdc076843708b6 0x1db421a842f01a6 0x169400387bf0002 0x2600282690e76))) (q (q (w 0x174c23380230bd1 0x2600080050012 0x3e034818f016d 0xfec3d7808d0225) (w 0x14fc35a829b1126 0x5fa008c7bd12e2 0x3c0a8801109e6 0x1ecc21e84a105be)) (q (w 0x2832007c1930f6e 0x9a008c0210282 0x6641078209001e 0x12ac25a87b7096e) (w 0x14011800d1346 0x1ec408b80010eda 0x3e00387bf0012 0x1bf438e833102a1)))))) (q (q (q (q (q (w 0x100401c81450ce6 0x1ebc3de83c9013e 0x3c2b3855b044e 0x1db400287b3087a) (w 0x1efc00487b10002 0x1c72007c117000e 0xc8200ac0db0662 0xfec24a8bed127e)) (q (w 0x140c280150166 0xe437e809f0ba6 0x156c3de87b10792 0x1c3df85670f5e) (w 0x1ee200ac0010eda 0x53401286db077a 0x14fc1e4805d11ba 0x2ac27e8bfc802f))) (q (q (w 0x9e4065401f877a 0xbf417d826500c2 0x7c36d814d126e 0x14fc24c801701a6) (w 0x2c744548576802f 0x1c740be801707f6 0x543cc89710d5a 0x27c29f80390dfa)) (q (w 0x1ebc05787bd0792 0x174c2e785670ab6 0x1ec400387bf000a 0x1db400781170012) (w 0x11841cf40158002 0x12d43db820f0376 0x5400bc0231346 0x560078001000a)))) (q (q (q (w 0x3611380110019 0x3c0028001002d 0xaac50789708023 0x2c7445386b10aee) (w 0x1bf40be849507f6 0xf2404f853f0072 0x159c2ad87af0f7a 0x110438e80110ba6)) (q (w 0x1efc0078015086e 0x3400487b1000e 0x3e000876d000a 0x4340c0801b0155) (w 0x2ec3cc8971163a 0x105400e8331011a 0x10dc22084970e3a 0xe437e81710026))) (q (q (w 0x1ebc1e4855b0f7a 0x461fd876d0ace 0x3142d68b0b0f6d 0x83425d40158d86) (w 0x25c404684af10c6 0x15dc58e84b70556 0x5435986710ae6 0x1bf429f83fb0022)) (q (w 0xf242ad87bd0072 0x463b685670f5e 0x25c42ba89810521 0xcc404686b30c5a) (w 0x2fb421b801d002a 0x4c0b88011092a 0x1ef401c86fd0a7e 0x1ebc3d883c90ab6))))) (q (q (q (q (w 0x463b687bf0ace 0x11dc01483a10979 0x10f420080150d0e 0xf2429f80110f66) (w 0x159c2ad87af0f7a 0x4600987bf0f62 0x1cec008803b1345 0x14004800d001e)) (q (w 0x81c000c0070002 0x2bec20089e4800b 0x1db409287af0f7a 0xe8423a85d5062a) (w 0x734026873b097a 0x1e3d689d70f66 0x6f4165829d0031 0x1c2e98393141a))) (q (q (w 0x73447a84fb0f5a 0x140008d5303a2 0x2e240538142800f 0xe7c0f085d30f62) (w 0x1e0c0e6804d0e76 0x12c00580068013 0x75427d87bf0012 0x275c3d980051aa6)) (q (w 0x1e3d6800111ea 0x6f416580030031 0xe7c0f085d3141a 0x7340e88007005e) (w 0x1400084fb1aa6 0x28c46e40038f5a 0x1ebc00580e7087a 0x11ac1d083bb0f62)))) (q (q (w 0x1ecc1cf839903c2 0xf2404b400793ae 0x1ec43d780e7087a 0x2152004c46708d6) (w 0x2882006c43d0c5e 0x343c21780d3086e 0xe8400687b10b42 0x12c0058009097a)) (q (w 0x1e0c3d98007005e 0x23d43df81d513ae 0x1cec00084fb1aa6 0xc00287ad009a) (w 0x87b50a02 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  intro h31 h55 h67 h69 h73 h85 h95 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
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
  have good : Claims4 f s1951303 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4155,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u55 Z1136 55),Z2229,Z3449⟩,⟨Z460,(R u82 Z1331 82),Z2462,Z3741⟩,⟨Z704,Z1504,(R u63 (R u55 Z2823 55) 63),Z3929⟩,⟨Z819,Z1958,Z3111,Z4049⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1199,Z2276,Z3540⟩,⟨Z532,(R Z1388 u95 95),Z2594,Z3833⟩,⟨(R (R Z750 u31 31) u47 47),Z1534,(R Z2911 u128 128),Z3950⟩,⟨(R Z941 u17 17),Z2011,(R u127 Z3164 127),Z4073⟩⟩,⟨⟨Z318,Z1227,Z2339,Z3613⟩,⟨Z598,Z1414,Z2678,Z3873⟩,⟨Z779,(R (R Z1629 u31 31) u64 64),Z2977,Z3971⟩,⟨(R u82 Z999 82),(R (R Z2059 u100 100) u102 102),Z3222,Z4103⟩⟩,⟨⟨Z387,(R (R Z1285 u73 73) u81 81),(R u127 Z2416 127),Z3661⟩,⟨Z628,Z1440,Z2768,Z3908⟩,⟨Z796,Z1764,(R u127 Z3055 127),Z4030⟩,⟨Z1076,Z2170,Z3325,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4159,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1156 85),Z2235,Z3460⟩,⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1341,Z2468,Z3760⟩,⟨Z716,Z1514,(R u55 Z2860 55),Z3935⟩,⟨Z825,(R u55 Z1968 55),(R Z3118 u128 128),Z4055⟩⟩,⟨⟨Z287,Z1212,(R (R Z2300 u47 47) u61 61),Z3561⟩,⟨Z557,(R Z1393 u95 95),(R u55 Z2613 55),Z3841⟩,⟨Z755,Z1539,(R (R Z2934 u59 59) u61 61),Z3956⟩,⟨Z961,Z2020,Z3177,Z4077⟩⟩,⟨⟨Z335,Z1232,Z2344,Z3618⟩,⟨Z612,Z1425,(R (R Z2696 u100 100) u114 114),Z3879⟩,⟨Z783,Z1644,Z2992,Z3977⟩,⟨(R u82 Z1011 82),Z2076,(R Z3226 u128 128),Z4109⟩⟩,⟨⟨Z402,(R u18 Z1290 18),(R u127 Z2424 127),Z3697⟩,⟨Z643,Z1447,Z2788,Z3914⟩,⟨Z806,(R u34 Z1810 34),(R u127 Z3062 127),Z4034⟩,⟨(R u18 Z1094 18),(R (R Z2195 u47 47) u59 59),Z3335,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1180 u95 95) u119 119),Z2242,Z3465⟩,⟨Z519,(R (R Z1366 u31 31) u59 59),Z2476,Z3774⟩,⟨Z721,Z1520,Z2897,Z3939⟩,⟨(R u82 Z906 82),(R u55 Z1977 55),(R Z3123 u128 128),Z4061⟩⟩,⟨⟨Z302,Z1216,(R Z2326 u101 101),Z3578⟩,⟨Z565,Z1399,(R (R Z2644 u99 99) u113 113),Z3858⟩,⟨Z768,Z1545,(R (R Z2959 u105 105) u113 113),Z3960⟩,⟨Z970,Z2029,(R (R Z3200 u61 61) u64 64),(R u97 Z4084 97)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1256 u17 17),Z2371,Z3633⟩,⟨Z617,Z1429,(R u55 Z2701 55),Z3897⟩,⟨Z787,(R (R Z1654 u95 95) u128 128),(R (R Z3012 u106 106) u114 114),Z4017⟩,⟨(R u85 Z1053 85),(R Z2089 u33 33),(R u127 Z3255 127),Z4113⟩⟩,⟨⟨(R u1 Z408 1),(R u18 Z1303 18),Z2430,Z3718⟩,⟨(R (R Z666 u69 69) u73 73),(R (R (R Z1473 u21 21) u31 31) u61 61),(R (R Z2805 u102 102) u114 114),Z3918⟩,⟨Z810,Z1867,Z3087,Z4039⟩,⟨(R u85 (R u82 Z1109 82) 85),(R (R Z2218 u99 99) u105 105),Z3351,Z4135⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4167,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1190,Z2268,Z3493⟩,⟨Z528,Z1375,(R Z2486 u128 128),Z3813⟩,⟨(R Z746 u47 47),Z1529,(R (R Z2906 u119 119) u128 128),Z3945⟩,⟨Z917,(R (R (R Z2007 u99 99) u101 101) u119 119),(R u127 Z3154 127),(R u97 Z4066 97)⟩⟩,⟨⟨Z310,Z1223,Z2330,Z3593⟩,⟨Z590,Z1404,Z2652,Z3863⟩,⟨(R Z775 u95 95),Z1551,(R (R Z2963 u105 105) u113 113),Z3966⟩,⟨(R u18 Z984 18),Z2046,Z3211,(R u97 Z4096 97)⟩⟩,⟨⟨Z374,Z1265,(R (R Z2380 u102 102) u106 106),Z3641⟩,⟨Z621,Z1436,(R (R (R Z2747 u101 101) u113 113) u119 119),Z3903⟩,⟨Z792,(R u34 Z1719 34),(R u127 Z3045 127),Z4024⟩,⟨(R u85 (R Z1071 u81 81) 85),(R u34 Z2126 34),Z3318,Z4119⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1322 82),(R (R Z2458 u47 47) u64 64),Z3733⟩,⟨Z694,(R u85 Z1490 85),(R u63 (R u55 Z2815 55) 63),Z3924⟩,⟨Z814,(R u34 Z1916 34),(R Z3095 u59 59),Z4045⟩,⟨(R u82 Z1120 82),(R (R Z2222 u99 99) u105 105),Z3420,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4156,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u55 Z1139 55),Z2230,Z3452⟩,⟨(R Z484 u2 2),(R u82 Z1332 82),Z2463,Z3756⟩,⟨Z705,Z1510,(R u63 (R u55 Z2824 55) 63),Z3930⟩,⟨Z820,(R u55 Z1961 55),Z3112,(R u97 Z4052 97)⟩⟩,⟨⟨(R u1 Z195 1),Z1202,Z2283,Z3543⟩,⟨Z544,(R Z1389 u95 95),(R u55 Z2595 55),Z3835⟩,⟨Z751,Z1535,Z2912,Z3951⟩,⟨Z948,Z2013,(R u127 Z3165 127),Z4074⟩⟩,⟨⟨Z320,Z1228,Z2341,Z3614⟩,⟨Z603,Z1421,Z2680,Z3874⟩,⟨Z780,(R (R Z1630 u31 31) u64 64),Z2978,Z3972⟩,⟨(R u82 Z1000 82),(R (R Z2060 u100 100) u102 102),Z3223,Z4104⟩⟩,⟨⟨Z389,(R (R Z1286 u73 73) u81 81),(R u127 Z2418 127),Z3670⟩,⟨Z631,Z1441,(R Z2776 u50 50),Z3909⟩,⟨Z797,(R Z1769 u33 33),(R u127 Z3056 127),Z4031⟩,⟨(R u18 Z1088 18),Z2174,Z3327,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4160,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1158 85),Z2236,Z3462⟩,⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1343,Z2470,Z3762⟩,⟨Z718,Z1515,(R u55 Z2862 55),Z3936⟩,⟨Z827,(R u55 Z1970 55),(R Z3119 u128 128),Z4056⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1213,(R (R Z2302 u47 47) u61 61),Z3572⟩,⟨(R (R Z560 u67 67) u73 73),Z1394,(R (R (R Z2641 u99 99) u113 113) u119 119),Z3848⟩,⟨Z757,Z1540,(R (R Z2935 u59 59) u61 61),Z3957⟩,⟨(R (R Z964 u67 67) u81 81),Z2021,Z3196,Z4078⟩⟩,⟨⟨Z336,Z1233,Z2345,Z3619⟩,⟨Z614,Z1426,(R (R Z2697 u100 100) u114 114),Z3881⟩,⟨Z784,Z1646,Z2995,Z3978⟩,⟨(R u82 Z1012 82),Z2077,(R Z3227 u128 128),Z4110⟩⟩,⟨⟨Z403,(R u18 Z1296 18),(R u127 Z2425 127),Z3703⟩,⟨Z647,(R (R (R Z1469 u21 21) u31 31) u61 61),Z2794,Z3915⟩,⟨Z807,(R u34 Z1814 34),(R u127 Z3063 127),Z4035⟩,⟨(R u85 (R u82 Z1103 82) 85),(R (R Z2196 u47 47) u59 59),Z3337,Z4130⟩⟩⟩,⟨⟨⟨⟨Z146,Z4164,Z146,Z146⟩,Z1182,Z2255,Z3467⟩,⟨Z522,(R (R Z1367 u31 31) u59 59),Z2479,Z3793⟩,⟨Z722,Z1525,Z2898,Z3940⟩,⟨(R u82 Z907 82),Z1993,(R u127 Z3151 127),Z4062⟩⟩,⟨⟨Z305,Z1217,(R (R Z2327 u101 101) u105 105),Z3579⟩,⟨Z584,Z1400,(R (R Z2645 u99 99) u119 119),Z3859⟩,⟨(R Z771 u95 95),Z1546,(R Z2960 u113 113),Z3963⟩,⟨(R u18 Z971 18),Z2031,(R (R Z3201 u61 61) u64 64),(R u97 Z4086 97)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z1259 u17 17),(R (R Z2376 u102 102) u106 106),Z3635⟩,⟨Z618,Z1430,(R u55 Z2703 55),Z3900⟩,⟨Z788,(R (R Z1655 u95 95) u128 128),(R (R Z3015 u106 106) u114 114),Z4019⟩,⟨(R u85 Z1058 85),(R u34 Z2119 34),(R u127 Z3258 127),Z4114⟩⟩,⟨⟨(R u1 Z414 1),(R u18 Z1306 18),Z2435,Z3719⟩,⟨(R (R Z670 u69 69) u73 73),(R u85 Z1478 85),(R u63 (R u55 Z2808 55) 63),Z3919⟩,⟨Z811,(R Z1875 u33 33),(R (R Z3092 u59 59) u64 64),Z4040⟩,⟨(R u82 Z1113 82),(R Z2219 u105 105),Z3385,Z4136⟩⟩⟩,⟨⟨⟨Z184,Z1191,(R (R Z2270 u100 100) u106 106),Z3495⟩,⟨Z529,Z1381,(R Z2487 u128 128),Z3816⟩,⟨(R (R Z747 u31 31) u47 47),Z1530,(R (R Z2907 u119 119) u128 128),Z3946⟩,⟨Z934,(R (R Z2008 u101 101) u119 119),(R u127 Z3161 127),Z4067⟩⟩,⟨⟨Z314,Z1224,Z2331,Z3595⟩,⟨Z595,Z1407,Z2664,Z3864⟩,⟨(R Z776 u95 95),Z1552,(R (R Z2964 u105 105) u113 113),(R u97 Z3968 97)⟩,⟨(R u18 Z985 18),Z2047,Z3212,(R u97 Z4098 97)⟩⟩,⟨⟨Z377,Z1268,(R (R Z2381 u102 102) u106 106),Z3642⟩,⟨Z622,Z1437,Z2753,(R u97 Z3905 97)⟩,⟨Z793,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z3049 127),Z4025⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),(R u34 Z2131 34),Z3321,Z4120⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1323 82),(R (R Z2459 u47 47) u64 64),Z3735⟩,⟨Z695,(R Z1496 u95 95),(R u63 (R u55 Z2817 55) 63),Z3925⟩,⟨Z815,(R u34 Z1917 34),(R (R Z3096 u59 59) u64 64),Z4046⟩,⟨(R u82 Z1121 82),Z2223,Z3434,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4157,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u55 Z1148 55),Z2231,Z3456⟩,⟨Z497,(R u82 Z1334 82),Z2465,Z3758⟩,⟨Z713,Z1512,(R u63 (R u55 Z2826 55) 63),Z3931⟩,⟨Z822,(R u55 Z1964 55),Z3113,Z4053⟩⟩,⟨⟨(R u1 Z205 1),Z1210,(R (R Z2297 u47 47) u61 61),Z3559⟩,⟨Z545,(R Z1390 u95 95),Z2604,Z3837⟩,⟨Z752,Z1536,Z2922,Z3952⟩,⟨Z950,Z2016,(R u127 Z3166 127),Z4075⟩⟩,⟨⟨Z323,Z1229,Z2342,Z3615⟩,⟨Z604,Z1423,Z2682,Z3875⟩,⟨Z781,(R (R Z1631 u31 31) u64 64),(R Z2989 u50 50),Z3975⟩,⟨(R u82 Z1007 82),(R (R Z2063 u100 100) u102 102),(R Z3224 u128 128),Z4105⟩⟩,⟨⟨Z399,(R (R Z1287 u73 73) u81 81),(R u127 Z2420 127),Z3691⟩,⟨Z633,Z1442,Z2781,Z3912⟩,⟨Z804,(R u34 Z1800 34),(R u127 Z3057 127),Z4032⟩,⟨(R u18 Z1089 18),(R (R Z2191 u47 47) u59 59),Z3328,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4161,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,Z2240,Z3463⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),Z2472,Z3763⟩,⟨Z719,Z1516,(R u55 Z2869 55),Z3937⟩,⟨Z829,Z1971,(R Z3120 u128 128),Z4059⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1214,Z2306,Z3574⟩,⟨(R (R Z562 u67 67) u73 73),Z1395,(R (R Z2642 u113 113) u119 119),Z3849⟩,⟨Z759,Z1541,(R (R Z2938 u59 59) u61 61),Z3958⟩,⟨(R (R Z966 u67 67) u81 81),Z2025,(R (R Z3198 u61 61) u64 64),(R u97 Z4080 97)⟩⟩,⟨⟨Z346,Z1235,Z2358,Z3620⟩,⟨Z615,Z1427,(R (R Z2699 u100 100) u114 114),Z3895⟩,⟨Z785,Z1649,Z2998,Z3979⟩,⟨Z1021,Z2080,(R Z3229 u128 128),Z4111⟩⟩,⟨⟨Z404,(R u18 Z1297 18),(R u127 Z2427 127),Z3706⟩,⟨Z654,(R (R Z1470 u31 31) u61 61),(R (R Z2802 u102 102) u114 114),Z3916⟩,⟨Z808,Z1854,Z3068,(R u97 Z4037 97)⟩,⟨(R u85 (R u82 Z1107 82) 85),Z2203,Z3339,Z4131⟩⟩⟩,⟨⟨⟨⟨Z158,Z4165,Z158,Z158⟩,Z1184,Z2256,Z3488⟩,⟨Z524,Z1369,(R Z2484 u128 128),Z3794⟩,⟨Z723,Z1527,Z2901,Z3943⟩,⟨(R u82 Z910 82),(R (R (R Z2005 u99 99) u101 101) u119 119),(R u127 Z3152 127),Z4063⟩⟩,⟨⟨Z308,Z1218,(R (R Z2328 u101 101) u105 105),Z3589⟩,⟨Z587,Z1401,(R (R (R Z2646 u99 99) u113 113) u119 119),Z3860⟩,⟨(R Z773 u95 95),Z1547,(R Z2961 u105 105),Z3964⟩,⟨(R u18 Z972 18),Z2034,Z3209,(R u97 Z4092 97)⟩⟩,⟨⟨Z353,(R Z1260 u17 17),(R (R Z2377 u102 102) u106 106),Z3637⟩,⟨Z619,Z1432,Z2706,Z3901⟩,⟨Z789,(R (R Z1656 u95 95) u128 128),(R (R Z3016 u106 106) u114 114),(R u97 Z4021 97)⟩,⟨(R u85 Z1064 85),(R u34 Z2122 34),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128),Z4115⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1316 82),Z2446,Z3722⟩,⟨Z671,Z1480,(R u63 (R u55 Z2811 55) 63),Z3922⟩,⟨Z812,(R u34 Z1906 34),(R (R Z3093 u59 59) u64 64),Z4041⟩,⟨(R u82 Z1115 82),(R (R Z2220 u99 99) u105 105),Z3395,Z4137⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1192,(R (R Z2271 u100 100) u106 106),Z3496⟩,⟨Z530,Z1383,Z2499,Z3823⟩,⟨(R (R Z748 u31 31) u47 47),Z1532,(R (R Z2909 u119 119) u128 128),(R u97 Z3948 97)⟩,⟨Z935,(R (R Z2009 u99 99) u119 119),(R u127 Z3162 127),Z4069⟩⟩,⟨⟨Z315,Z1225,Z2332,Z3596⟩,⟨Z596,Z1412,Z2665,Z3866⟩,⟨Z777,Z1606,Z2965,Z3969⟩,⟨(R u82 Z997 82),Z2057,Z3220,(R u97 Z4100 97)⟩⟩,⟨⟨Z378,Z1274,(R u127 Z2411 127),Z3644⟩,⟨Z625,Z1438,Z2755,Z3906⟩,⟨Z794,Z1751,(R u127 Z3050 127),Z4028⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),(R u34 Z2134 34),Z3323,Z4121⟩⟩,⟨⟨(R u1 Z426 1),(R u82 Z1325 82),(R (R Z2460 u47 47) u64 64),Z3737⟩,⟨Z700,Z1500,(R u63 (R u55 Z2820 55) 63),(R u97 Z3927 97)⟩,⟨Z816,(R u34 Z1918 34),Z3101,Z4047⟩,⟨Z1129,Z2224,Z3439,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),Z4158,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1150 u21 21) u31 31),Z2233,Z3458⟩,⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z1337,Z2466,Z3759⟩,⟨Z715,Z1513,Z2859,Z3934⟩,⟨Z823,Z1965,Z3117,Z4054⟩⟩,⟨⟨(R u1 Z212 1),Z1211,(R (R Z2299 u47 47) u61 61),Z3560⟩,⟨Z548,(R Z1392 u95 95),(R u55 Z2606 55),Z3840⟩,⟨Z754,Z1538,(R (R Z2933 u59 59) u61 61),Z3955⟩,⟨Z952,Z2019,Z3175,Z4076⟩⟩,⟨⟨Z334,Z1231,Z2343,Z3616⟩,⟨Z610,Z1424,Z2691,Z3878⟩,⟨Z782,Z1643,(R Z2990 u50 50),Z3976⟩,⟨(R u82 Z1009 82),Z2065,(R Z3225 u128 128),Z4108⟩⟩,⟨⟨Z400,Z1288,(R u127 Z2422 127),Z3694⟩,⟨Z634,Z1444,Z2783,Z3913⟩,⟨Z805,(R u34 Z1802 34),(R u127 Z3061 127),Z4033⟩,⟨(R u18 Z1093 18),(R (R Z2193 u47 47) u59 59),Z3333,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4162,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),Z2241,Z3464⟩,⟨Z518,(R (R Z1364 u31 31) u59 59),Z2474,Z3764⟩,⟨Z720,Z1519,Z2878,Z3938⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u55 Z1974 55),(R Z3122 u128 128),Z4060⟩⟩,⟨⟨Z300,Z1215,(R (R Z2323 u101 101) u105 105),Z3575⟩,⟨(R (R Z564 u67 67) u73 73),Z1398,(R (R (R Z2643 u99 99) u113 113) u119 119),Z3854⟩,⟨Z763,Z1542,Z2945,Z3959⟩,⟨(R (R Z967 u67 67) u81 81),Z2026,(R (R Z3199 u61 61) u64 64),(R u97 Z4082 97)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1248,Z2365,Z3632⟩,⟨Z616,Z1428,Z2700,Z3896⟩,⟨Z786,(R Z1653 u95 95),Z3004,Z3980⟩,⟨(R u85 Z1051 85),(R Z2088 u33 33),(R u127 Z3253 127),Z4112⟩⟩,⟨⟨Z405,(R u18 Z1299 18),(R u127 Z2428 127),Z3716⟩,⟨Z660,(R (R (R Z1471 u21 21) u31 31) u61 61),(R (R Z2804 u102 102) u114 114),Z3917⟩,⟨Z809,Z1866,Z3071,Z4038⟩,⟨(R u85 (R u82 Z1108 82) 85),(R (R Z2217 u99 99) u105 105),Z3341,Z4132⟩⟩⟩,⟨⟨⟨⟨Z159,Z4166,Z159,Z159⟩,Z1187,Z2259,Z3491⟩,⟨Z525,Z1370,(R Z2485 u128 128),Z3799⟩,⟨Z724,Z1528,Z2904,Z3944⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2006 u99 99) u101 101),(R u127 Z3153 127),Z4064⟩⟩,⟨⟨Z309,Z1222,Z2329,Z3591⟩,⟨Z588,Z1403,Z2647,Z3861⟩,⟨(R Z774 u95 95),Z1548,(R (R Z2962 u105 105) u113 113),Z3965⟩,⟨(R u18 Z981 18),Z2045,Z3210,(R u97 Z4094 97)⟩⟩,⟨⟨Z363,Z1262,(R Z2378 u106 106),Z3639⟩,⟨Z620,Z1433,(R u85 Z2735 85),Z3902⟩,⟨Z790,(R (R Z1657 u95 95) u128 128),(R (R Z3017 u106 106) u114 114),Z4023⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),(R u34 Z2125 34),Z3317,Z4118⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1319 82),(R (R Z2456 u47 47) u64 64),Z3724⟩,⟨Z681,(R u85 Z1481 85),(R u63 (R u55 Z2814 55) 63),Z3923⟩,⟨Z813,(R u34 Z1911 34),(R (R Z3094 u59 59) u64 64),Z4044⟩,⟨(R u82 Z1119 82),(R Z2221 u99 99),Z3412,Z4138⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1196,(R Z2272 u106 106),Z3505⟩,⟨Z531,Z1387,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3830⟩,⟨(R (R Z749 u31 31) u47 47),Z1533,(R (R Z2910 u119 119) u128 128),Z3949⟩,⟨(R Z940 u17 17),(R (R (R Z2010 u99 99) u101 101) u119 119),(R u127 Z3163 127),Z4070⟩⟩,⟨⟨Z317,Z1226,Z2333,Z3603⟩,⟨Z597,Z1413,(R Z2670 u50 50),Z3868⟩,⟨Z778,Z1617,Z2966,Z3970⟩,⟨(R u82 Z998 82),(R (R Z2058 u100 100) u102 102),Z3221,(R u97 Z4102 97)⟩⟩,⟨⟨Z386,(R (R Z1282 u73 73) u81 81),(R u127 Z2414 127),Z3651⟩,⟨Z627,Z1439,Z2767,Z3907⟩,⟨Z795,Z1763,(R u127 Z3051 127),Z4029⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u34 Z2137 34),Z3324,Z4122⟩⟩,⟨⟨Z459,(R u82 Z1329 82),(R Z2461 u64 64),Z3739⟩,⟨Z701,Z1503,(R u63 (R u55 Z2821 55) 63),Z3928⟩,⟨Z817,(R u34 Z1923 34),Z3106,Z4048⟩,⟨Z1135,Z2228,Z3445,Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
