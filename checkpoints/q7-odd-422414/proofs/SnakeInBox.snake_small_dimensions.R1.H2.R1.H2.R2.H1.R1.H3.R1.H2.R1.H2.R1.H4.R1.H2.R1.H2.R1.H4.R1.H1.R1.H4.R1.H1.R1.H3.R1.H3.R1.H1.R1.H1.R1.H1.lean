import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2404676 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3375481) (lf 141838208024582) (lf 141838208024582)) (lf 7315365933) (lf 100949364644899552838074382) (lf 64329148555347)) (node (node (lf 5570224147) (lf 133051376877596) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 1777753) (lf 2056411)) (node (node (lf 119857371906203) (lf 136353267253326) (lf 119857371906203) (lf 119857371906203)) (lf 136901614280857) (lf 138553297944732) (lf 3277077)) (node (lf 123705863954589) (lf 1581121) (lf 15571148966) (lf 3195211))) (node (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (lf 96768433111182) (lf 62127843418129) (lf 66528306159701)) (node (node (lf 30238247673863) (lf 102266795671606) (lf 30238247673863) (lf 30238247673863)) (lf 16443154581) (lf 103972048137830297449857048) (lf 139104664395965)) (node (node (lf 8117414157133615890572) (lf 131956428636256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399648923) (lf 15101321375) (lf 3178789)) (node (lf 123708011454609) (lf 106115489988768) (lf 136904835915945) (lf 3211609))) (node (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (lf 11879686289) (lf 63228026200147) (lf 16712130791)) (node (node (lf 117659959230615) (lf 119859250413626) (lf 117659959230615) (lf 117659959230615)) (lf 828762948696850582) (lf 12765570287955625000986) (lf 8658067577)) (node (lf 122606218076311) (lf 68723839311917) (lf 106390194929471083827036192) (lf 3309875)) (node (lf 15503646887) (lf 7047094345) (lf 1639378441399271468) (lf 3539297))) (node (node (node (lf 44532435656719) (lf 126454038577176) (lf 44532435656719) (lf 44532435656719)) (lf 63225610018867) (lf 1761367) (lf 13872528070710125068344)) (node (node (lf 32437673631771) (lf 138551351017536) (lf 32437673631771) (lf 32437673631771)) (lf 35737953443865) (lf 68725718605853) (lf 3326211)) (node (lf 35736342749201) (lf 106115557073053) (lf 1013430876934635680) (lf 3408193)) (node (lf 12416524425) (lf 7315628109) (lf 62129856716849) (lf 3309935)))) (node (node (node (node (lf 1543626759) (lf 3473785) (lf 1543626759) (lf 1543626759)) (lf 11611234445) (lf 122059751022734) (lf 1666395641519816754)) (node (node (lf 1220629) (lf 102265185058846) (lf 1220629) (lf 1220629)) (lf 4094107701) (lf 66526963769431) (lf 68727329366109)) (node (node (lf 51131384602653) (lf 126458199326806) (lf 51131384602653) (lf 51131384602653)) (lf 136901614182553) (lf 6510338135) (lf 3522841)) (node (lf 106113677910161) (lf 35737953509409) (lf 66528037642343) (lf 3457359))) (node (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (lf 11812520078) (lf 101553310987325458780586000) (lf 68727597867061)) (node (node (lf 47832446984211) (lf 117659958689846) (lf 47832446984211) (lf 47832446984211)) (lf 31339772796951) (lf 136904298930329) (lf 1139548160517701820)) (node (node (lf 18144022421519) (lf 131956831289446) (lf 18144022421519) (lf 18144022421519)) (lf 1126003273486450842) (lf 14967038159) (lf 3309861)) (node (lf 1417385) (lf 47834058006599) (lf 136355080093864) (lf 3490139))) (node (node (node (lf 43432789811215) (lf 136349106503696) (lf 43432789811215) (lf 43432789811215)) (lf 16174686377) (lf 63227757748243) (lf 16577880279)) (node (node (lf 48929945346057) (lf 133053390143546) (lf 48929945346057) (lf 48929945346057)) (lf 1107986125593821334) (lf 137453853442267) (lf 8658034801)) (node (lf 999887088878043286) (lf 95509714816837451367415836) (lf 123710025212065) (lf 3506487)) (node (lf 2751782921) (lf 7047028745) (lf 139104396091565) (lf 3342691))) (node (node (node (lf 97316511015049) (lf 138548666662936) (lf 97316511015049) (lf 97316511015049)) (lf 63225610002451) (lf 12617996333166656897094) (lf 1121531563521933528)) (node (node (lf 50029859659795) (lf 1835104) (lf 50029859659795) (lf 50029859659795)) (lf 94298575369917379513745432) (lf 53332555702301) (lf 3514795)) (node (lf 35736342732825) (lf 139100905906333) (lf 61029942616163) (lf 3522881)) (node (lf 1400875) (lf 61028331806795) (lf 111225898279995991999184976) (lf 3457393)))) (node (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 53331750412365) (lf 137455464251635)) (node (node (lf 12080840853) (lf 117658348077086) (lf 12080840853) (lf 12080840853)) (lf 12685058227) (lf 66526963769429) (lf 14020102025498824900668)) (node (node (lf 103914386186389) (lf 138552827412566) (lf 103914386186389) (lf 103914386186389)) (lf 1531963) (lf 6376087631) (lf 3490077)) (node (lf 106113677893785) (lf 96718788228421268019740704) (lf 66527500754985) (lf 3277139))) (node (node (node (lf 15944059559947) (lf 86871082516496) (lf 15944059559947) (lf 15944059559947)) (lf 62126769446957) (lf 132505178595473) (lf 139104933028083)) (node (node (lf 47832446984199) (lf 131953610063926) (lf 47832446984199) (lf 47832446984199)) (lf 11437260579666835947542) (lf 136354006220952) (lf 909407)) (node (node (lf 86441664369572614550798350) (lf 133057014022256) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738222026805) (lf 1843297) (lf 3309863)) (node (lf 1368103) (lf 47834057990151) (lf 16779149482) (lf 3342685))) (node (node (node (lf 10671497359) (lf 100065759117336) (lf 10671497359) (lf 10671497359)) (lf 106114751766673) (lf 5973385299) (lf 16577650871)) (node (node (lf 84628054252200188107210760) (lf 113262583201856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558569) (lf 137453853434010) (lf 8657969217)) (node (lf 1318945) (lf 139101174472891) (lf 123709890961617) (lf 3391803)) (node (lf 7046897705) (lf 1486237360156401674) (lf 7449927759) (lf 3211625))) (node (node (node (lf 7674638256168252850316) (lf 105563585773596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11289920815357093109778) (lf 122610110881943) (lf 1121530463204868280)) (node (node (lf 50031738707987) (lf 2031736) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719529) (lf 105181121517887267174711324) (lf 3178765)) (node (lf 53330676293661) (lf 9298010295745849426076) (lf 61029808365639) (lf 3227973)) (node (lf 12550774955) (lf 61028331806735) (lf 132507057856721) (lf 3391859)))) (node (node (node (node (lf 92919001391241) (lf 3441021) (lf 92919001391241) (lf 92919001391241)) (lf 11879669927) (lf 62128917192783) (lf 137455330025650)) (node (node (lf 30238247673875) (lf 131951999451166) (lf 30238247673875) (lf 30238247673875)) (lf 12416622741) (lf 53332287234073) (lf 139105067245757)) (node (node (lf 8117288054694580748428) (lf 133055537627226) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11584834534455804051482) (lf 6375989279) (lf 3440927)) (node (lf 123708011454621) (lf 106115288670369) (lf 13282196222757367775272) (lf 3424599))) (node (node (node (lf 9887797121271134789642) (lf 1179664) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62125695639569) (lf 131955422773392) (lf 136355885498548)) (node (node (lf 118209782161559) (lf 105565599039546) (lf 118209782161559) (lf 118209782161559)) (lf 135802102669491) (lf 51133398278171) (lf 2056439)) (node (node (lf 122606352326811) (lf 138554706460786) (lf 122606352326811) (lf 122606352326811)) (lf 33539064438813) (lf 53332287299617) (lf 3326251)) (node (lf 1324114368224616454) (lf 5436416071) (lf 1941613) (lf 3440993))) (node (node (node (lf 113260302041231) (lf 113259898847256) (lf 113260302041231) (lf 113260302041231)) (lf 132504104607913) (lf 7852466261) (lf 66528305946681)) (node (node (lf 7969822190145161576596) (lf 126456722931776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136281) (lf 68725987057755) (lf 3195139)) (node (lf 53328528793629) (lf 139100906021037) (lf 1013431976714764496) (lf 3522875)) (node (lf 15637749927) (lf 5167996941) (lf 62129856946257) (lf 3309933))) (node (node (node (lf 1812111379) (lf 119857237147676) (lf 1812111379) (lf 1812111379)) (lf 102266796671155) (lf 1108007568621101206) (lf 16980598971)) (node (node (lf 120407194837147) (lf 123159127523406) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297257) (lf 139103053766813) (lf 3457297)) (node (lf 53330676293649) (lf 4362592287) (lf 13208364209916567142438) (lf 3162439)) (node (lf 3020251149) (lf 61028197523471) (lf 132506990739632) (lf 3277173))))) (node (node (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (lf 7315234829) (lf 122609573945487) (lf 64329148424243)) (node (node (lf 3422773267) (lf 136349911810076) (lf 3422773267) (lf 3422773267)) (lf 3825639475) (lf 53332287348821) (lf 2056379)) (node (node (lf 119859250954395) (lf 138552290541646) (lf 119859250954395) (lf 119859250954395)) (lf 106115288604825) (lf 138553499295900) (lf 3211543)) (node (lf 88521357598865) (lf 35738222010417) (lf 135255501365414) (lf 3342667))) (node (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (lf 11812552870) (lf 62128917192777) (lf 66528306159669)) (node (node (lf 47832447000599) (lf 105565330604086) (lf 47832447000599) (lf 47832447000599)) (lf 9002857885867424759956) (lf 136904298930391) (lf 1139548161054703836)) (node (node (lf 1302559) (lf 133055940280416) (lf 1302559) (lf 1302559)) (lf 138001394393267) (lf 14967070935) (lf 3195173)) (node (lf 8264866511433774596240) (lf 106115221553312) (lf 136905372803241) (lf 3359067))) (node (node (node (lf 17043571204107) (lf 126453501706256) (lf 17043571204107) (lf 17043571204107)) (lf 16174686381) (lf 63227623530515) (lf 16712130775)) (node (node (lf 117659959279767) (lf 123157785346106) (lf 117659959279767) (lf 117659959279767)) (lf 1107986675685277862) (lf 12765570287955624935450) (lf 8658067569)) (node (lf 122606218076303) (lf 68723839311901) (lf 106390194929469984315408416) (lf 3359031)) (node (lf 126456052383911) (lf 5436416009) (lf 16980517101) (lf 3162467))) (node (node (node (lf 82209907356971112272592904) (lf 131951596797976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 63225878454323) (lf 48934106587207) (lf 13872528070709319761976)) (node (node (lf 50029859676187) (lf 1687630) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023593) (lf 68725987057749) (lf 3350935)) (node (lf 53328528793617) (lf 139101174472877) (lf 23757373539) (lf 3440961)) (node (lf 15637881001) (lf 6241755149) (lf 62129722695729) (lf 3375473)))) (node (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (lf 15906218155) (lf 122059751022734) (lf 1666395641519685682)) (node (node (lf 10182981059645284720658) (lf 105563719991326) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 7852204085) (lf 53332287348761) (lf 68727329366077)) (node (node (lf 85835946946058649289785356) (lf 131955757547606) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 7084382990303170461848) (lf 6510338127) (lf 3244315)) (node (lf 123705863954577) (lf 96718788228421268288241712) (lf 62129454243913) (lf 3490127))) (node (node (node (lf 2885902347) (lf 3539327) (lf 2885902347) (lf 2885902347)) (lf 11409866894) (lf 101553901283135817486237712) (lf 13724918087124272185396)) (node (node (lf 30238650327047) (lf 119858981978166) (lf 30238650327047) (lf 30238650327047)) (lf 31339772698647) (lf 136354476007638) (lf 1056879)) (node (node (lf 17044242358287) (lf 133056342933606) (lf 17044242358287) (lf 17044242358287)) (lf 1126003273486385306) (lf 14967038111) (lf 3326245)) (node (lf 1482921) (lf 56630151028807) (lf 136355549880488) (lf 3539291))) (node (node (node (lf 43432789794827) (lf 138548129792016) (lf 43432789794827) (lf 43432789794827)) (lf 12953460881) (lf 63228026183699) (lf 16577880247)) (node (node (lf 48932092846103) (lf 136351925076026) (lf 48932092846103) (lf 48932092846103)) (lf 1515577) (lf 122060556427418) (lf 8658034785)) (node (lf 999887088878043278) (lf 106115557187765) (lf 123710025179345) (lf 3522871)) (node (lf 7046766631) (lf 50033081294923) (lf 138554573168812) (lf 3359079))) (node (node (node (lf 114910844559497) (lf 86871887822876) (lf 114910844559497) (lf 114910844559497)) (lf 63225878437907) (lf 12617996333166656897046) (lf 1121531563521933496)) (node (node (lf 32437673615371) (lf 1884262) (lf 32437673615371) (lf 32437673615371)) (lf 106115288719541) (lf 68725987057693) (lf 3547567)) (node (lf 53328528777241) (lf 9298023808194401697964) (lf 57731273482279) (lf 3547567)) (node (lf 163830185680906) (lf 44535523139599) (lf 111225898279995991999184944) (lf 3482023)))) (node (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 62127843434573) (lf 1126035163149394098)) (node (node (lf 12080873621) (lf 119857371365406) (lf 12080873621) (lf 12080873621)) (lf 12148170901) (lf 53332287332377) (lf 14020102025498824769596)) (node (node (lf 121508719730843) (lf 123159932829786) (lf 121508719730843) (lf 121508719730843)) (lf 33539064487979) (lf 6376087583) (lf 3522845)) (node (lf 123705863938201) (lf 106115557171377) (lf 66528037642313) (lf 3342675))) (node (node (node (lf 24740957921293) (lf 100065222246416) (lf 24740957921293) (lf 24740957921293)) (lf 62125695672337) (lf 132506252353681) (lf 136905641320629)) (node (node (lf 84023517546404981246148614) (lf 133053121708086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 11437260579666835849238) (lf 136354476007576) (lf 909375)) (node (node (lf 86441664369572614550765582) (lf 136355548954736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738222026797) (lf 53332555800657) (lf 3326247)) (node (lf 56628540153895) (lf 12027664488512367419398) (lf 1933482) (lf 3318163))) (node (node (node (lf 113810124972175) (lf 102264782405656) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607917) (lf 6241820755) (lf 9150697582724241866934)) (node (node (lf 119307817394327) (lf 117660629778496) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558553) (lf 1810525) (lf 8657838145)) (node (lf 18144022470681) (lf 103916399665309) (lf 123709890961569) (lf 3440955)) (node (lf 11879653543) (lf 5436448843) (lf 1648379043718676558) (lf 3309929))) (node (node (node (lf 7674638256168252850312) (lf 1277980) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 102816619602099) (lf 135804250415255) (lf 16980599027)) (node (node (lf 50031738707979) (lf 2064508) (lf 50031738707979) (lf 50031738707979)) (lf 106115288719513) (lf 105181121531399715324264476) (lf 3244301)) (node (lf 35736342700049) (lf 9298023808193998979228) (lf 56631493189671) (lf 3260741)) (node (lf 1532075) (lf 61028197556295) (lf 132507057856689) (lf 3424627)))) (node (node (node (node (lf 10201727113) (lf 3506557) (lf 10201727113) (lf 10201727113)) (lf 11879669903) (lf 53331750412305) (lf 137455464243378)) (node (node (lf 17044108140551) (lf 133051511095326) (lf 17044108140551) (lf 17044108140551)) (lf 16443187381) (lf 66526963769369) (lf 139105067049149)) (node (node (lf 8117414157133615939732) (lf 136354072559706) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455803985946) (lf 15101321435) (lf 3473695)) (node (lf 106113677861009) (lf 869298094524989600) (lf 13282196226605859799080) (lf 3490135))) (node (node (node (lf 95118293082253) (lf 113259361976336) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 131956429430928) (lf 138554908754100)) (node (node (lf 118209782210711) (lf 1523770) (lf 118209782210711) (lf 118209782210711)) (lf 101717107859607) (lf 51133398212635) (lf 2056415)) (node (node (lf 88521357582479) (lf 138555109113976) (lf 88521357582479) (lf 88521357582479)) (lf 68723570860077) (lf 106390194929471084095537232) (lf 3211569)) (node (lf 12282306727) (lf 5973286983) (lf 68727060930637) (lf 3473761))) (node (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 132504104607889) (lf 7852499029) (lf 66527500640313)) (node (node (lf 7969822190145161576584) (lf 131954281152576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542169) (lf 53332555816989) (lf 3227907)) (node (lf 18144022437905) (lf 139100906021021) (lf 1013431976714764448) (lf 3277117)) (node (lf 12416589993) (lf 6241787981) (lf 62129856946225) (lf 3342701))) (node (node (node (lf 3422724115) (lf 123155772080156) (lf 3422724115) (lf 3422724115)) (lf 133053122248883) (lf 135254427492502) (lf 2056435)) (node (node (lf 120409073885339) (lf 126457662455886) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297241) (lf 139103322218653) (lf 3490065)) (node (lf 88521357631641) (lf 4228341815) (lf 13208364209366475784230) (lf 3211591)) (node (lf 7315234859) (lf 100949364644900102929465414) (lf 132506990543024) (lf 3309941))))) (node (node (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (lf 11879686315) (lf 14899871951) (lf 63228563054643)) (node (node (lf 5570256915) (lf 138548935098396) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 66526426882133) (lf 16846119099)) (node (node (lf 119859250970779) (lf 119861129461846) (lf 119859250970779) (lf 119859250970779)) (lf 136902151184553) (lf 1826911) (lf 3375385)) (node (lf 106113677910169) (lf 35738222010401) (lf 16510673062) (lf 3359055))) (node (node (node (lf 1812062219) (lf 3441023) (lf 1812062219) (lf 1812062219)) (lf 96768433111182) (lf 62127843385361) (lf 68727329415253)) (node (node (lf 30238650327059) (lf 1490998) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 123709622509721) (lf 1139548161054703804)) (node (node (lf 18144022454295) (lf 136354475212896) (lf 18144022454295) (lf 18144022454295)) (lf 102816351084699) (lf 14967070927) (lf 3227941)) (node (lf 8265006124671490523280) (lf 630857) (lf 136355549880550) (lf 3391835))) (node (node (node (lf 17043571204103) (lf 131951059927056) (lf 17043571204103) (lf 17043571204103)) (lf 12953460905) (lf 63228026216531) (lf 16712130743)) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (lf 1107986675685277846) (lf 12765570287405265141786) (lf 8658067553)) (node (lf 122606218043535) (lf 68723570810909) (lf 123710025212121) (lf 3408183)) (node (lf 3288670247) (lf 7047159881) (lf 16175177901) (lf 3260771))) (node (node (node (lf 82209907429036952849072140) (lf 133051108442136) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 32439284424723) (lf 48934106587159) (lf 136905641238745)) (node (node (lf 50031738724379) (lf 1753174) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023577) (lf 53332555767837) (lf 3449251)) (node (lf 53330676293663) (lf 139101174472861) (lf 23757471843) (lf 3473729)) (node (lf 15637749897) (lf 7315496973) (lf 62129722499121) (lf 3408241)))) (node (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (lf 12685025453) (lf 14899863694) (lf 1666395090623021106)) (node (node (lf 10182981059645553156114) (lf 1294366) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852236853) (lf 66526426882121) (lf 68727329235005)) (node (node (lf 85837127663781805736280084) (lf 133055269191766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9150449853405433594024) (lf 6510338079) (lf 3375389)) (node (lf 123708011454623) (lf 96718788228421268288241696) (lf 62129454243881) (lf 3211601))) (node (node (node (lf 5033385995) (lf 83572547584016) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 132506252353743) (lf 13724936101522781667380)) (node (node (lf 47830836371463) (lf 123157516910646) (lf 47830836371463) (lf 47830836371463)) (lf 30239992635415) (lf 123159866687640) (lf 1056863)) (node (node (lf 86441664234464075638292494) (lf 136354877866086) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1126002723126591642) (lf 14966972575) (lf 3162407)) (node (lf 1482925) (lf 56630687899719) (lf 16846266539) (lf 3178845))) (node (node (node (lf 43432789794823) (lf 85772107743256) (lf 43432789794823) (lf 43432789794823)) (lf 16174817457) (lf 12470404365078758055954) (lf 16577781975)) (node (node (lf 48932092911641) (lf 138550948364346) (lf 48932092911641) (lf 48932092911641)) (lf 35737953558581) (lf 1126021967399051418) (lf 8658034753)) (node (lf 999887088878010510) (lf 106115557187757) (lf 123710025179297) (lf 3211577)) (node (lf 3825606697) (lf 50033081278475) (lf 7584211047) (lf 3424615))) (node (node (node (lf 6493974569610265067656) (lf 100066027552796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11289668611578937106450) (lf 12617996333166656798742) (lf 1121531563521802424)) (node (node (lf 50029859659787) (lf 1966192) (lf 50029859659787) (lf 50029859659787)) (lf 101717107974297) (lf 68725718556701) (lf 3383707)) (node (lf 35736342732817) (lf 9298023808194401697948) (lf 61029942616135) (lf 3178821)) (node (lf 12550774955) (lf 61028331806791) (lf 111225898279995991998988336) (lf 3506545)))) (node (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 53331750412361) (lf 1126035163149394098)) (node (node (lf 1237015) (lf 123155906297886) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 66526426865689) (lf 14020102025498287898684)) (node (node (lf 121506572181645) (lf 126458467762266) (lf 121506572181645) (lf 121506572181645)) (lf 33539064487963) (lf 6376054863) (lf 3359007)) (node (lf 106113677893777) (lf 106115557171361) (lf 66528037642281) (lf 3359063))) (node (node (node (lf 42333143965709) (lf 102264245534736) (lf 42333143965709) (lf 42333143965709)) (lf 35737416572945) (lf 131956429430990) (lf 139104664576181)) (node (node (lf 100615985504407) (lf 136351656640566) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579116744491030) (lf 1794139) (lf 778303)) (node (node (lf 86441664369572064459407374) (lf 138554572243056) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 35738222026781) (lf 53332555800609) (lf 3244331)) (node (lf 56628540137479) (lf 12027736546106405347334) (lf 16779149482) (lf 3375457))) (node (node (node (lf 13892722831) (lf 105563317338136) (lf 13892722831) (lf 13892722831)) (lf 132503030833297) (lf 7852433491) (lf 2039929)) (node (node (lf 6789122479188201341064) (lf 119859653066816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023607) (lf 53332555817045) (lf 3162371)) (node (lf 18144022470673) (lf 139100906021045) (lf 123709890896033) (lf 3473723)) (node (lf 12416524455) (lf 6241755211) (lf 1974385) (lf 3342697))) (node (node (node (lf 7674638256168252833928) (lf 113260167282716) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602945179827) (lf 135254830153943) (lf 2072827)) (node (node (lf 85232590957988797898440714) (lf 117661569302606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136902151184567) (lf 139103322218715) (lf 3211535)) (node (lf 53328528744465) (lf 4362592315) (lf 13208364209916567371846) (lf 3293509)) (node (lf 3288703019) (lf 43435743043599) (lf 132507057660081) (lf 3506547)))) (node (node (node (node (lf 11275468937) (lf 3539325) (lf 11275468937) (lf 11275468937)) (lf 11879637135) (lf 62127843434513) (lf 2007157)) (node (node (lf 30238650343447) (lf 136350046027806) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 66526426767385) (lf 139104664527069)) (node (node (lf 8117414157133615939724) (lf 138553095848026) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11584834533905444192282) (lf 15101321431) (lf 3490079)) (node (lf 123705863905425) (lf 106115490054320) (lf 136905372803303) (lf 3539287))) (node (node (node (lf 11543904397) (lf 117657408552976) (lf 11543904397) (lf 11543904397)) (lf 11216124826914660876304) (lf 50033618231379) (lf 138555110105268)) (node (node (lf 100066162573463) (lf 113262180548666) (lf 100066162573463) (lf 100066162573463)) (lf 135802102669479) (lf 50033349713947) (lf 2023647)) (node (lf 122606352326807) (lf 68723570860061) (lf 106390194929471084095537184) (lf 3162419)) (node (lf 15503532199) (lf 4899528713) (lf 68727060930605) (lf 3490145))) (node (node (node (lf 26939175854093) (lf 119856968712216) (lf 26939175854093) (lf 26939175854093)) (lf 1466419) (lf 6241820693) (lf 13872528070710125199448)) (node (node (lf 7969822190145161560200) (lf 133053792796736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023605) (lf 68725718605909) (lf 3260675)) (node (lf 35736342749209) (lf 106115557138589) (lf 1013431976714698912) (lf 3350935)) (node (lf 11879653513) (lf 7315529805) (lf 62129856913489) (lf 3244399))) (node (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (lf 133053390684339) (lf 1108007568621101206) (lf 16846315739)) (node (node (lf 120409073901723) (lf 131955220676686) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703129) (lf 138553499295962) (lf 3178773)) (node (lf 88521357631633) (lf 4228341791) (lf 16510681319) (lf 3342663)) (node (lf 4094042157) (lf 100949364644900102929465358) (lf 132506722107568) (lf 3342709))))) (node (node (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (lf 12684992683) (lf 13960339598) (lf 1666395641519816786)) (node (node (lf 5570453523) (lf 100066161770526) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 53332287348809) (lf 2072701)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 6510338139) (lf 3490073)) (node (lf 123705863954585) (lf 35738221944865) (lf 1908841) (lf 3440975))) (node (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (lf 11812552846) (lf 62128917192721) (lf 68727597867093)) (node (node (lf 47830836371475) (lf 113261912113206) (lf 47830836371475) (lf 47830836371475)) (lf 34638441930803) (lf 136903762043033) (lf 1139548161054572732)) (node (node (lf 18144022454287) (lf 138553498501216) (lf 18144022454287) (lf 18144022454287)) (lf 1126003273486450858) (lf 14967070879) (lf 3260709)) (node (lf 160532187676712) (lf 178126521466952) (lf 131957033582760) (lf 3440987))) (node (node (node (lf 43431850270727) (lf 133050571571216) (lf 43431850270727) (lf 43431850270727)) (lf 11879653521) (lf 50033618214931) (lf 16577880295)) (node (node (lf 31337759301653) (lf 131953878499386) (lf 31337759301653) (lf 31337759301653)) (lf 1107986675685179542) (lf 138003542139035) (lf 8658067521)) (node (lf 720663361889681550) (lf 68723570745373) (lf 123710025212113) (lf 3424567)) (node (lf 3825541159) (lf 5973286921) (lf 16980484269) (lf 3309923))) (node (node (node (lf 82209907429036952849072136) (lf 136349643374616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 63225878470707) (lf 48934106488855) (lf 136905641238713)) (node (node (lf 32437673615379) (lf 1785946) (lf 32437673615379) (lf 32437673615379)) (lf 66524279021593) (lf 68725987057741) (lf 3482023)) (node (lf 18143888220177) (lf 139100905971869) (lf 1892455) (lf 3506497)) (node (lf 8560118009301034123400) (lf 1695823) (lf 62129454063665) (lf 3441009)))) (node (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 1712209) (lf 138005152948403)) (node (node (lf 99516339658901) (lf 113260301500446) (lf 99516339658901) (lf 99516339658901)) (lf 12416622771) (lf 66526426882073) (lf 14020102025498824900700)) (node (node (lf 85837127663781805736280076) (lf 136353804124246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9150418326558640242840) (lf 6376087639) (lf 3391773)) (node (lf 88521223381137) (lf 96718788228421268288176160) (lf 66527500755017) (lf 3244369))) (node (node (node (lf 5033517067) (lf 85771570872336) (lf 5033517067) (lf 5033517067)) (lf 35737416605713) (lf 123709085573265) (lf 13724936103172250435636)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947558) (lf 1117015867454570648) (lf 1056831)) (node (node (lf 86441664369572614550798358) (lf 138553901154406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 8265145767599913156766) (lf 3211559)) (node (lf 12081004712) (lf 56630687948871) (lf 2048236) (lf 3244381))) (node (node (node (lf 9961593089371192508422) (lf 86871619387416) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 16174686353) (lf 12470512453668838203410) (lf 16577781943)) (node (node (lf 84628054252200188107210772) (lf 1572928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136309) (lf 137453719216282) (lf 8657969249)) (node (lf 999886538786652302) (lf 106115557187741) (lf 123710025113761) (lf 3359035)) (node (lf 7046832169) (lf 1486230763086635018) (lf 7584211023) (lf 3457383))) (node (node (node (lf 7674566190327676371080) (lf 102265050841116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11289920813158069854226) (lf 12617996332616565440534) (lf 1121531562716496056)) (node (node (lf 50031738740763) (lf 1982578) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297269) (lf 105180088500219139439820828) (lf 3178761)) (node (lf 53328528777233) (lf 9298023808194401632412) (lf 61029942616103) (lf 3195205)) (node (lf 1417387) (lf 44535523106831) (lf 111225898279995991730552880) (lf 3359091)))) (node (node (node (node (lf 9740205152083657170950) (lf 3416479) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906218125) (lf 62127843434569) (lf 135256306770098)) (node (node (lf 17044108140563) (lf 126454441230366) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 66526963769417) (lf 114852675792886373586534460)) (node (node (lf 121508719730837) (lf 131956025983066) (lf 121508719730837) (lf 121508719730837)) (lf 11584834534455804051498) (lf 6376054815) (lf 3408159)) (node (lf 123705863938193) (lf 106115557105825) (lf 13282160193960348811304) (lf 3408215))) (node (node (node (lf 9887797121270329483274) (lf 105562780467216) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62126769446953) (lf 123159329751184) (lf 139104933028021)) (node (node (lf 118208171548823) (lf 138550679928886) (lf 118208171548823) (lf 118208171548823)) (lf 101717107957927) (lf 51133398278219) (lf 1720445433782452286)) (node (node (lf 88521357615255) (lf 136355683172466) (lf 88521357615255) (lf 88521357615255)) (lf 68723839311931) (lf 53332555735073) (lf 3309867)) (node (lf 1324087979945549830) (lf 12027736550504451858438) (lf 2048170) (lf 3408225))) (node (node (node (lf 13892837519) (lf 1245208) (lf 13892837519) (lf 13892837519)) (lf 106114751733905) (lf 6241853525) (lf 66528306077753)) (node (node (lf 7969714099905612644488) (lf 123158187999296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136297) (lf 53332555817037) (lf 3187075)) (node (lf 35736342749213) (lf 103916399599773) (lf 123709622460577) (lf 3506491)) (node (lf 11342766217) (lf 7315497035) (lf 62129856946281) (lf 3244397))) (node (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (lf 133603213631667) (lf 122060287959190) (lf 16980599003)) (node (node (lf 102815008792731) (lf 119860592590926) (lf 102815008792731) (lf 102815008792731)) (lf 101717107875993) (lf 123709890977949) (lf 3244303)) (node (lf 53330676293657) (lf 4362592311) (lf 13208364209916567371814) (lf 3342661)) (node (lf 4094009387) (lf 61028197556239) (lf 132506990739664) (lf 3539315)))) (node (node (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (lf 11476983951) (lf 62128917192781) (lf 68727597867123)) (node (node (lf 47830836387863) (lf 138549069316126) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 103972048106303450790821912) (lf 139104664527037)) (node (node (lf 8117414155484147122316) (lf 126458870415456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399648939) (lf 15101321423) (lf 3522847)) (node (lf 123708011454617) (lf 106115490054304) (lf 132506789404841) (lf 3178841))) (node (node (node (lf 11544002701) (lf 119856431841296) (lf 11544002701) (lf 11544002701)) (lf 12953460909) (lf 63227757764691) (lf 16712130803)) (node (node (lf 117658348617879) (lf 117660227125306) (lf 117658348617879) (lf 117658348617879)) (lf 100617327796375) (lf 12765570287955625001034) (lf 16779231454)) (node (lf 122606352326799) (lf 68723839311925) (lf 106390194929471084095471648) (lf 3277107)) (node (lf 127005875314855) (lf 5973352521) (lf 1639371844329504812) (lf 3514795))) (node (node (node (lf 26940249612303) (lf 123155503644696) (lf 26940249612303) (lf 26940249612303)) (lf 32439284441139) (lf 7852433429) (lf 13872528070710125199416)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 68725718605901) (lf 3293443)) (node (lf 53328528793625) (lf 139101174472885) (lf 1013431976446263456) (lf 3375425)) (node (lf 15637815465) (lf 5436448781) (lf 62129856913457) (lf 3285391))) (node (node (node (lf 3422740499) (lf 131951865233436) (lf 3422740499) (lf 3422740499)) (lf 133053390700723) (lf 135254830145686) (lf 16846315707)) (node (node (lf 102265185861787) (lf 133054732320846) (lf 102265185861787) (lf 102265185861787)) (lf 136902151184565) (lf 123160135155868) (lf 3227925)) (node (lf 106113677910173) (lf 4228309023) (lf 135255501365414) (lf 3162443)) (node (lf 7315267629) (lf 100949364644900102929432590) (lf 1990771) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10642e7850b07f5 0x17342e788fa927b 0x1f2e41087ca927f 0x1d7c38ac8210e29) (w 0x24924a1c12f1283 0x21824a2c91f0b12 0x20843af49478936 0x248424d88629293)) (q (w 0x3bc097494b9266 0x232c283816506f2 0x1da24a6c91b113a 0x251c48f47698dd6) (w 0x1ba43b34947925a 0x20124a7c71d0722 0x1d8e3b18951900e 0x254e40288070fcd))) (q (q (w 0x3bc46149558bde 0x256638a880092af 0x20144adc8070f71 0x19844afc54112bb) (w 0x594286854092c3 0x25962c4865c92c7 0x259e48a80ef1189 0x1ada4b4c7150f69)) (q (w 0x20024b5c6ed103e 0x2014330496d9042 0x20843da48058dca 0x25c6410881e92df) (w 0x15044b9c6b70f6a 0x1d3e410874e92eb 0x25de49484271085 0x25e644c84271061)))) (q (q (q (w 0x20023e7c6e70f9d 0x25ee35b897192e2 0xb124b6c96d0e85 0x7642d5497d8596) (w 0x2606375871e92ff 0x1c944c1c7ff0fad 0x260c3b849858b82 0x1bea2e0c3a70b82)) (q (w 0x7cc11546fb8f7e 0x25564aa89649307 0x261e48b84db10fd 0x20aa4c4c8290d6d) (w 0x1c7e38f86b70dd6 0xb124c5c33510fd 0x5d42a0498d812a 0xddc450498f884e))) (q (q (w 0x3bc098499186ea 0x21024cac1651327 0x17ba4cbc16502c2 0x1f8c1c885410cb6) (w 0x5324ccc75f0f6a 0x203c39e499b8316 0x69c13787210e7b 0x267e05d814e933b)) (q (w 0xe2a4d0c2d5055d 0xa6c31e49a3866e 0x57c04e8132934b 0xa3c13c49a786fe) (w 0x26ae3a7875e9353 0x59419b838d062e 0x6340a649ad8d8a 0x64c46b49af8a42))))) (q (q (q (q (w 0x170c2fb49b18322 0x1bcc3ff86fe8bef 0x26ce3ff87708dff 0x13be27783a70f5e) (w 0x23323d7c5c30b5d 0x6ba4dac8e1069e 0xd6c45c49b785fa 0x1eda4dac9b506ca)) (q (w 0x1afa4dcc815102e 0x2dc0a649bb8c9a 0x26fe02b814a937b 0xe3a376c6ed1025) (w 0x1efc3de49c186ea 0x14fc4e2c7671387 0x1e263f58788938f 0x1e2a4e4c2590745))) (q (q (w 0x1b943a3478b8f7e 0x1d1e4b4853e8dcb 0x272e40a88170ec1 0x1e8a4e6c37b1111) (w 0x273e3da87a39042 0x1d424e8c6e90ead 0x274e38b8751902e 0x204a4e8c9d10f51)) (q (w 0x8341b849d58f46 0x1dda4ebc39f0746 0x276639583a70dc6 0xe82412c8250d6d) (w 0xd8c35489db8422 0x277e18189b693bb 0x23e24f0c1c10445 0x20843a149e380ae)))) (q (q (q (w 0x279e3b1866093cb 0xb124f4c9e50ebd 0x97418c49eb8ca2 0x27be374874893db) (w 0x1c644f8c8070f31 0x1e524fac46d13e7 0x27de40087959042 0xad24fcc6e50e31)) (q (w 0x27ee133871d13de 0xd8c4fec23f0741 0x28060e082c893ff 0x22b445484891169) (w 0x28163ca87b49407 0x1c72503c8171029 0x129c336471d8dd2 0x282e0ec81ae9413))) (q (q (w 0x22b446b82d51249 0x1ba43de853e941b 0x283e12281ae8dd3 0x89a508c23f035d) (w 0x8fc4ef4a1380ae 0x285e4fa812c942b 0xe9a50cc2451421 0xc0c0d74a1b8eda)) (q (w 0x22642e7888e943b 0x236c2e788d0943f 0x69c371872a9443 0x1cae32586be8dc7) (w 0xc9a511c6310cd9 0x28961a6839d040a 0x19b433786331415 0x289e4e2838e9417)))))) (q (q (q (q (q (w 0x88a514c0fd11cd 0xddc4524a2b83e6 0x16d2517c8cf145b 0xe72518c68303e6) (w 0x26140d34a33849a 0x28d63a88744930b 0x1afa51bc6770d7d 0x20843c24a398a3e)) (q (w 0x1e923c2c3ff0f6a 0x28f63cb8a3b902e 0x1c6a51fc24d1269 0x290e1ff8a418f12) (w 0x291636286c11249 0x291e36486cf1249 0x29260de859f0b05 0x19bc14f81df035d))) (q (q (w 0xe82525c20d0cda 0x292a526c36304a6 0xe7c1d184a90c8a 0x24a525c2f3033e) (w 0xb0a08bc29d022e 0x27d40994a4f8522 0x23ac2e688ec94a3 0x7045278a1894a7)) (q (w 0x223428b88e4949f 0x295e0e0822a94ab 0x296644b85d1111d 0x296e49584451229) (w 0x297619b83351109 0x1adc1c78949103d 0x25262c48578903f 0x253e1bc894f0265)))) (q (q (q (w 0x297e52c859d143d 0x2422530c65108fd 0x24a531c8f50ba2 0x16a42fc4a658526) (w 0x6ec122822894cf 0x225c070887c94d3 0x1efc4144a6b918a 0x29b638f81329053)) (q (w 0x291c49086cb1265 0xd2c1398326948f 0x1b9e37387e894df 0x21ec49384e11225) (w 0x81c10a85b48fd3 0x254e4a986628b6b 0x29c60d481ad061d 0x1d4c3f9c8070fe5))) (q (q (w 0x208641087ee94e7 0x2dc53ac17b0291 0x29e64e5838c94ef 0x1fc453dc8170e89) (w 0x1bb637687ee94fb 0x140a2a1c95d0a85 0x1ae426484d101f2 0xa5c1b847ef8d7a)) (q (w 0x2a06400866294ff 0xca2541c40f0815 0x200a542c28f052e 0x26ac18c4a87940e) (w 0x203c36a4a89871a 0x69c00087211517 0x18863108660951b 0x2272547c49b0cc1))))) (q (q (q (q (w 0x205c3f84a918c3e 0x2a46548889e8fe3 0x2a4e454864b1219 0x2a4c32886491165) (w 0x1b5c36a80009527 0x1b5e40288188dab 0x182a3f2ca070fc9 0x28d415a48058c3e)) (q (w 0x198a54ac267062e 0x219a54bc2b312da 0xc6a54cc2d305aa 0xdc41ce4a9b9356) (w 0x6a40d58a9d84b2 0x1bae3758758953f 0x24023acc50d1119 0x2a3a550c8f50c86))) (q (q (w 0x126c2a18a8f85b2 0x2a8e3a788128a87 0x283416c818510bd 0x17ea552c925054a) (w 0x25743314aa7886e 0x2aae2c486629553 0x2ab60d881e90455 0x2abe30e832f0d4d)) (q (w 0xaba4a9c9530bdd 0x170c3514ab1946a 0x1d663ac88e89567 0x2ad645686451249) (w 0x23c255bc65111c9 0x2aee4678ab985aa 0x103255ec0570299 0x142c4714abf80ae)))) (q (q (q (w 0x27a41584ac191d2 0x89a562c38d1587 0x89a563c207041a 0x99c18c4ac983a6) (w 0x2b36178839c9597 0x1342567c6eb062d 0x1dfa568c6bd0d72 0x187c481477f901e)) (q (w 0x2b5616c88de95a7 0x21c23e6c8070f99 0x15c2044807867a 0x2b660c0855c95af) (w 0x18ea53dca7b0f49 0x2b6e334866f0536 0x88256ec48f0cc1 0x78c2d34221840e))) (q (q (w 0x19ba56fc6690cda 0x8544ed4ae183be 0x10b420249db8b96 0x2b962828abe95c7) (w 0x2b9e1d182970741 0xe9c0008a8b0ed9 0x2ba6148839e9517 0x99612f82651519)) (q (w 0x1402575c29f0c79 0x238a280c351069e 0xc3a576c8e70a22 0x2bbe1d0839f03b6) (w 0x2bc6471851511c9 0xe7a4ecc9d9034d 0x21da579c3a3041a 0x14f257ac90501ca))))))) (q (q (q (q (q (q (w 0x109c2a04a27944e 0x2be63df87ec95ef 0x19b2511c63f1445 0x14f257dc66903c6) (w 0x2bfe0978afd92d2 0x2c0628b809f025d 0x2c0e33f82770c35 0x4c2582c8170e2d)) (q (w 0xcdc0b0831913a6 0x7042c24b0786fa 0x1adc4b886609613 0x14f2585c61f12e3) (w 0x28ec411497392e6 0x136435b84bf161b 0xac2587c5070d8a 0x111413384c114f6))) (q (q (w 0xf345454a7b86f6 0x274c18d4b118796 0x4ca589c0e11602 0xe3258ac2b113f2) (w 0x19724f3c6cd13ce 0x22a258bc5870c3a 0x149c29588ab088a 0x2c6e12c85f89633)) (q (w 0x17f258ec51f15c5 0x28142a04b1f8b3a 0xdf40974b2188da 0x6441cf4b2381de) (w 0x1e9658287a4964b 0x10a41d389b30f1d 0x111c21e8a8a8853 0x2c16320866a9367)))) (q (q (q (w 0x2c9e14a829f064d 0x4c4594c9690a81 0x4ba595c0490836 0x198a596c37d01c2) (w 0x257e2c4849b12be 0x2c0404f848b13e9 0x20b40aa884c965f 0x2cce33986a29663)) (q (w 0x130a59ac52908fd 0x273c29e4b3789b2 0x1e0a59dc4c11673 0x41e786e10eba) (w 0x2cfe0c1814c967b 0x52a3decaf90f79 0x27bc3cd4af981f2 0xac25a0c2b113df))) (q (q (w 0x256c29e4b4393f2 0x27cc09947998f32 0x2ca4097495b88d6 0x2d1620c85e89653) (w 0xdfc05789f5025d 0x2d1e20a854093eb 0xe7a5a4c49b0a79 0x20a43cd4b4b86ca)) (q (w 0x2d3623688298d6e 0x25ca5a7c8230d6d 0x13644b94b5189d6 0x205440b882296a7) (w 0x208e34788158d6e 0x2c923bbc777074d 0x25bc3a14b5586ca 0x25be4e586948e87))))) (q (q (q (q (w 0x1e6a5abc20b0b6d 0xdfc5a6479b8f7e 0x6c0f34b4d815e 0x2d6e375882a96b3) (w 0x1d2a5aec6b7063a 0xac4415874b8ed6 0x28c16c8b5f8d6e 0x2d8e19e831896c3)) (q (w 0x9642fe81e30745 0x2d9e0cf839e96cb 0x4c25b4c74b0569 0x15625b5c53f12d2) (w 0x2bc0974b6d8946 0x1f0c407876c96df 0x16242ba476d874e 0x2dce0ed82c696e3))) (q (q (w 0x2dd63dc89f108d5 0x15fc5bbc1d50cdd 0x6fc2bf4b798b42 0x18cc13a861296f7) (w 0x1dc63b883a696fb 0x1f962f487e50d1d 0x25fe2be897f0b09 0x19a25bfc5870bd1)) (q (w 0x18c45994b818b3a 0x2e0e0ec85a69667 0x130a5c2c61d0d25 0x2e42594b8781de) (w 0xe9a259c47508fe 0xa5431e47758eea 0x17025c4c6110c36 0x257432e4b8b83fe)))) (q (q (q (w 0x15ec0e5859a971b 0x1e142a041cb8aea 0x1e163df87a88b37 0xac23d4cb5b0d6d) (w 0x14c21d4b5b815e 0x1ea63d48318971f 0x13025c8c32f0739 0x17e2586c6b7161a)) (q (w 0xebc49e4b938b0e 0x2e565518692927b 0x4c25cbc0490261 0x19b2521c0491486) (w 0x14b456b4b9985ea 0x2e6e294840495af 0x2c0a55fc52d157d 0x19ec2d84b038c96))) (q (q (w 0x2e063208b80973b 0x2db259ac64d1669 0x1b244b24b6d8a3a 0x258e369896292cb) (w 0x2a3a4d3c50d134d 0x144c5914a8f8d96 0x2cde2838b369647 0x263a5cfc5250991)) (q (w 0xdd44d1498f8d9e 0x26861bb89a09347 0x2bda505c63f1415 0x19045bc4af78d9e) (w 0x2dbe1bf8b6e96f3 0x293a4cac50d1329 0xde44d64a4f8726 0x150e3658542935b)))))) (q (q (q (q (q (w 0x2c8258ac37f1629 0xdf45894b218a12 0x289e3698a269627 0x2d4a595c5191655) (w 0x14345974b538a0e 0x2ca62868b28965f 0x290a59dc5071675 0x1b2c4af4a438a32)) (q (w 0x2666366899892bf 0x25d0c15b1645 0x1b8400046df8dbe 0x1b6636c80008dc3) (w 0x236dc6db0001 0x1c840d340018dba 0x1c8639181a68dbb 0x69a391c725034d))) (q (q (w 0x1ca40d347258e4e 0x1c9e3b783a6834f 0x174a1d3c773074d 0x1f842e947298fba) (w 0x1dbe41586b68ba7 0x1c3a35bc8270d6d 0x1fac37c470f902e 0x1c1e3df87068df3)) (q (w 0x1c22388c7bf0e21 0x1dac38947098ed6 0x1dae40787c28e27 0x1cb23b9c80f0ef1) (w 0x20443c0472d901e 0x1b6640886d88ef3 0x1c9a390c8110e41 0x1ffc36d47279022)))) (q (q (q (w 0x1c8e3ff87228db7 0x1f123b8c7ff0ee1 0x1f7c00047818fbe 0x1c963ef87248003) (w 0x1b7a1d3c7df074d 0x1ecc3ba46df8f66 0x1cce3ae87328eeb 0x1b8239cc75d0e71)) (q (w 0x1a045cf46e18eba 0x1ece36389a28ebb 0x26523dfc51716dd 0x193c52747c386fa) (w 0x1f7628e847e8f8b 0x2caa3efc1531625 0x1b145a947e182c6 0x1ffe0af8b2e8fd7))) (q (q (w 0x29ea407c5171699 0x12143ba48118a1e 0x4ac2004817891a 0x27c43c484c508de) (w 0x2d3c41286b71476 0x20ae2d485fc904f 0x197a4cac0e516c5 0x17ac34889a38706)) (q (w 0x25ac3738a071002 0x2c02527c6b7169e 0xcd41c64a7b81de 0x2cae1df89d89627) (w 0x1d02597c96b0ebd 0x27dc23547418dbe 0x38c3df49f78cc2 0x2b405386e0969b))))) (q (q (q (q (w 0x1b8a5b1c13316a7 0xea45454b6f8682 0xd841d04b9f8762 0x2e9651d8b4e9747) (w 0x15725d3c6e10f91 0x2cbc1c84ba9832e 0xe443b186629757 0x2ebe3708792975b)) (q (w 0x2c025d8c1b10b05 0x9744be4bb381c6 0x2e461658b9092fb 0x4ba5dac0df0999) (w 0xe825dbc9890e3a 0x5545214bb9865e 0x2ef62258b109777 0x13025dfc7690719))) (q (q (w 0x28f423549d593aa 0x123c04f8bc18982 0x204c3494bc3888a 0x27de05189f6978b) (w 0xe325e3c2cb073d 0x27543494bc9965e 0x13024eac33d01ca 0x2f2e34989950c06)) (q (w 0x2eda5e6c6030d25 0x277c1cf4bcf813e 0x4b64f9812c93bf 0x172a5e8c5b90b5d) (w 0x2f4e2d785b70416 0x11aa5eac09508f9 0x9744c64bd78146 0x27de16c89f6931b)))) (q (q (q (w 0x2f661d883a91621 0x20041c68aaf0cc1 0x2f6e3ce87950ed2 0x1f662df87750fb1) (w 0x1f442cb4bdd8402 0x2e9c2b147d18e42 0x2f7e2b88606974f 0x285e1d78049142d)) (q (w 0x15725f0c0410815 0x56c5804be3881e 0x275627089d497cb 0x2f9e2de85bb13b1) (w 0x195c1d1822d0bdd 0x1f8c40086630596 0xed25f4c8010cba 0x17e25f5c6e10efa))) (q (q (w 0x3945e54bed8b8a 0x13842604bcb89c2 0xa7c3544bef81c6 0x2fce14f863897e3) (w 0x1aa2090c0910241 0x11e25f9c6a317e6 0xe325fac52b016e 0x1f5c2df4bf782ee)) (q (w 0x2fe602686e08faf 0x2e225fdc25b0741 0x18b25fec67b0c8e 0x18b632e86630516) (w 0xb1a5bfc7e316fd 0xf541fd4bff837e 0x243704c0187b6 0x300e1ff83fb0052)))))))) (q (q (q (q (q (q (q (w 0x182430380870899 0xfec01483d0980b 0xf845c54c0787fe 0x2e2e2c485e90bde) (w 0x14f23eac6e30fa9 0x302e3498c099372 0x14f2606c7310371 0x1d1c0974b7596ea)) (q (w 0x30463af8390981f 0x1ece11b82e30f65 0x2cbe19b8b2f1381 0x11a2609c0ad1621) (w 0x191c35f4c15875e 0x306632c8692982f 0xe2a60dc6470af9 0x189c5f382e3046e))) (q (q (w 0x307634a86930c52 0x16dc51881f10b95 0xe7c08b80dc983f 0x30862dd85e8822f) (w 0x24c06e44138826 0x25c4557838c9847 0x309e12d83a2984b 0x30a6391873503d5)) (q (w 0x30ae603877f1435 0xe72374c6e91311 0x26e434a4c2d85ea 0x13ac19e853f185f) (w 0xb1c147827c9863 0x12043364c338592 0x1afa61bc2cb186b 0x29c2374c398c82)))) (q (q (q (w 0xc1c1d14c3b8892 0x16743208ada987b 0x171c2da86a8987f 0x310e183866e9883) (w 0x2702622c3370719 0xbbc3354c47866e 0x1cbc0dc4c498c6e 0x313613d83269897)) (q (w 0x134627c6e10f05 0x30ec1ff8c070096 0x181a628c5d1075e 0x18ea629c8250fe6) (w 0xda43544c55853e 0x19ba62bc6750b8e 0x316632085a105f2 0x316e2d381ab0c75))) (q (q (w 0x1afa5dec4411779 0xcdc5134c5d8d06 0x318619986dc98bf 0x3052631c0a91621) (w 0x20a62e88829088a 0x1a9a53cca790d25 0x16e43524c15842a 0x319e04e812e98cb)) (q (w 0x1a92627cc4f07a1 0xd341ce4c698b92 0x2f2e19e8bca98d7 0xed2636c1df0b4d) (w 0x1b8459e877d074a 0x1304008802d00fa 0x1f62358469097e 0x8f611e87210e75))))) (q (q (q (q (w 0xe9650d877f079d 0x181c30682870c5d 0x1dfe2e386a48e77 0x14fa5ebc48b17ad) (w 0xed2637c42702de 0x4623584690022 0x187c32e85d70d1d 0x1f6222807c876b)) (q (w 0x25ac50389510769 0x14ec3da87b70f72 0x198c2ef8390876b 0x31c612e89ea8bbf) (w 0x14f2639c61f0d25 0x1c9c3bd4c7592ba 0x8c411b86e28ef7 0x277e1a889de98ef))) (q (q (w 0x17743478a870cb9 0xed630f83b50bb2 0x4ca2ecc6030561 0xa0c4ce4c79815e) (w 0x31ee0ca839e8507 0x18aa63ec2f5073d 0x18ae22c87750ff6 0x2c8a63fc1db0bf9)) (q (w 0x7146254c81815e 0x269414f839e9897 0x8541d04c838c7a 0x321e0bf83a0990b) (w 0x1f258dc59f1635 0x14f43da87950f46 0x32263ba87fa80fb 0x322e2f487bd0a81)))) (q (q (q (w 0x72646c4890a81 0x2e342a0406980d2 0x1684184866e971b 0x179c1c84c8f8c82) (w 0x25443af85410cc6 0x2624412896b1386 0x2bdc3de85ee8bcf 0x111423547bd884e)) (q (w 0x324e22284689923 0x256a64ac61f13cd 0x2f4a4adc09f088a 0x18dc3364c978d02) (w 0x326e04e8b149933 0x204264ec6eb0635 0x16742be4c9f8146 0x328e182866e9943))) (q (q (w 0x31563368c55073d 0x13ac617cc2f0a79 0x329e31d866a994b 0x302a654c67b0d7d) (w 0x5bc6054cab89d6 0x2d40a64cad89d6 0x25562c48954995f 0x182422182a704d9)) (q (w 0x1f2439e85630c0e 0x9b65f386e30dba 0x1a4a153c67b182d 0x110e357861f0dae) (w 0x181e314862717cd 0xcf42ca859304d9 0x19744b28347068a 0x187c349868f0cc2)))))) (q (q (q (q (q (w 0x281c3da88210d5e 0x9b63dc89510f6e 0x17ba1a2c0e50981 0x19ba1a3c6e70b0e) (w 0x283432f46d78c8a 0x22dc1ad886c9963 0x317a1adc4d909b6 0xb9445a4c5f89b2)) (q (w 0x32d60f9832c9967 0x271e26c89c7188d 0x1a5265bc24b0451 0x7a41134cb9867a) (w 0x164c2ca8be69977 0x25be4b78c468b2b 0x32f607380eb0dc1 0x32fe16e833f0719))) (q (q (w 0xcfc1c6828b0d25 0xcdc54d8c469983 0x3a407686de9537 0xcc416d838c9987) (w 0x3f607e84d0998b 0x331e19582910659 0xcaa664c4db1675 0x90c1134ccb83e6)) (q (w 0x333e14886a6999b 0x1ac435584d90a75 0x334e0148b3c99a3 0x2aca528c09f14a1) (w 0x16b435f4cd58cea 0x254432e4cd78bf6 0x14f44e784be99b3 0x337635c85b699b7)))) (q (q (q (w 0xe8a644cc890c59 0x338612b8cdf8606 0xd74671c2fd073d 0x2e8e1288ba299cb) (w 0x8a2673c35d073d 0x7640e14ce980aa 0x33b60c483a299d7 0xf2677c1bd0445)) (q (w 0x46608c811b0426 0x84e07185130261 0x2b7a678c16f10d5 0x9ea56fcadb18b6) (w 0x6c454b4c5b852a 0x2a5e2be85850b0e 0x33ce0d4824314cd 0x2b1267ac1b10455))) (q (q (w 0x1ab635a86ad05a6 0x1ab2562c29106e5 0x1a0435f46ad866a 0x184414a827899ef) (w 0xa5430d4cf98c36 0x33f60e082c699f7 0x1d663ac8abf1581 0x27020d2c24d0349)) (q (w 0xc62560c33502da 0x19f467c4ab19562 0x340633986be99ff 0x182a681c6750d7d) (w 0x1dec1d94d0584ce 0x1dee3f8860a8767 0xda683c267055d 0x1a42379c6db0de6))))) (q (q (q (q (w 0x99c3564a87950e 0x342628788e68d5b 0xc601880331519 0x18fc685c6310c21) (w 0x290e20e8a429a1b 0x17ba687c4191075 0x10646454d11883a 0x2bc2354c8b8d9e)) (q (w 0x222c0b188369a27 0x38443a4d1591ae 0x322a68bc8bd111e 0x38443f4c8b8b9e) (w 0x14f268cc8c71132 0x17142d84d1b89d6 0x347e0578b149a3b 0x2d12690c63f0c21))) (q (q (w 0x2b3c3b74b458d9e 0xdfc4524acf866e 0x22ea692c2f31a47 0x22aa693c8a506f6) (w 0x221a694c8c106f6 0xbcc69349cd939a 0x34b617988a49a57 0x34be34181f30b6d)) (q (w 0x34944464d319176 0x6bc1a683a1030a 0x2282692c30305fa 0x34aa699c37f06fa) (w 0xdec4524d259a4a 0x285650a8d249a57 0x2732692c1ed035d 0x348c44649cd9a66)))) (q (q (q (w 0x2a1e543865e9a67 0x34d64468379119d 0x34de222861f13a9 0x234a63acc750cc1) (w 0x8541934d398912 0x7c434182b90b62 0x23641d788d29a77 0x275622289d49a7b)) (q (w 0x88a69fc297064d 0x31326a0c1db03aa 0x28544674d4386b2 0x35162e48cf2942b) (w 0x7bc6a3c5c70b61 0xcaa6a5c6751a93 0x28aa6a6c1ed158e 0x28526a7c1db03aa))) (q (q (w 0xa3c69f4a2d945a 0x106c21388fc9a7f 0x136426d88849aa3 0x14840c3814c9aa7) (w 0x355e1ba88ba9aab 0x22ec6acc6830b6d 0x17145334d5b86ea 0x356e6ad8a149abb)) (q (w 0x6bc0f68d571429 0x356c51682f705da 0x28b6295847e942b 0x1abc57b8d0f0a81) (w 0x5ac4374d0f8d6a 0x126c4264d5790a6 0x126c42e4d5b9106 0x106c2cd4d5f9236))))))) (q (q (q (q (q (q (w 0x166e35a86b30d5e 0x35860ba842712bd 0x14ac6b1c0bb14c1 0x22e41bd88a29acb) (w 0x359469349919322 0x230c26d886e9acf 0x35ae6b288a49ad3 0x70a6b6c5c30bf1)) (q (w 0x35c61118d6f83aa 0x20e2680c6491a01 0x13ac2a14d7380a2 0x7cc6b345438836) (w 0x2cea6accd671ab2 0x13ac48e4d6789b2 0x23fa6a9cd5310f2 0x187c4234ad395a6))) (q (q (w 0x187c48c4d759096 0x1ad43578c749aef 0x2f0635a8bc09af3 0x2dd23ccc7991921) (w 0xe7a5bac6b50d5e 0xf2c4d94d7b8696 0x7cc69f4d7d879a 0x36061a581ae9aff)) (q (w 0x22322cdc3af0b35 0x187430a4d8386fe 0x361e10d83a09b0b 0xe8a3f4cd530fd1) (w 0x12042ad4d89860a 0x34760f78d1c9b17 0x18ec6c6cb830cd5 0xa241ed8b2a9b1f)))) (q (q (q (w 0x1a3c2f481fd039a 0x2cae36185eb0d22 0x5e1e38005002d 0x17aa1e3c4190a7d) (w 0xd441ce4d918b12 0x170c5f88ab29b27 0x2fc62ce85f89567 0x1a926cac2f90dad)) (q (w 0x1a142664d978b86 0x1d6462f4d9981f6 0xd9c3534c5f8a62 0x367626c88929b37) (w 0x27da6cfc5a10afd 0x15420449f7891e 0x147c6d1c42f1b43 0xdb40d6836e9b4b))) (q (q (w 0xdbe17a8c6a86db 0x291449386cb1275 0x1b4c1698baa948b 0x6342af4da782ee) (w 0x232c24788529b53 0x215c24788f09b57 0x36be55b8d269b5b 0x36c645a848f10a1)) (q (w 0x36be1888dad1b5d 0xdec6d786451149 0x15c02884389b5f 0x36d66b288e49b67) (w 0x44c08184c70d7d 0x131e240855b0296 0xe8c6dbc2f51b59 0x15c0288439049a))))) (q (q (q (q (w 0x131e240855f098e 0x36d42638db7073d 0x22346958daf0622 0xbd436b44c786fa) (w 0x36e6290888c9b6f 0x6ba263c37d098e 0xe8c14f8dbb841a 0x36f617a866d073e)) (q (w 0x36fe244848f10bd 0x36fc433848b1249 0x22746b2890e9b83 0x241c24d885a9b87) (w 0x225424d884e9b8b 0x37046e18dc51aca 0xdf424084c71b7a 0xe8a263cd2b1b5e))) (q (q (w 0x370e1228dbd85e2 0xdd44678d2b098e 0x371e1ba88ce898f 0x37266e08dc5121d) (w 0x122c47a4dcb85ea 0xa541614dcd90b2 0x374653088e49b9f 0x122c44681370272)) (q (w 0x22326e9c85711d2 0xdf46e98dd5831a 0x374e6e384c71a56 0xb1a6ebc37d1119) (w 0x18ec5cc4dd9817e 0x372e6ac8dca9bb7 0x377605d852b08f1 0x1afc34c860f1bb5)))) (q (q (q (w 0xb1410e8295073a 0x376e5cc814f058e 0x8861cb822106e1 0x8846efca190739) (w 0xafc14a827d0c62 0x8fc563839c8443 0x2b1c0d74de19416 0x2e0a6f1cd8f1466)) (q (w 0x6ec6f1829f1466 0xb0c0e08de11b6e 0x4ec188817f0442 0x37746e48b991bb6) (w 0x131c0c68dcb1ba6 0x12046d78dc71a56 0x1a64508839c9bcb 0x6ec6f286370d7e))) (q (q (w 0x376c09d82210586 0x37245cc817f0622 0x36bc6e98dcb1bba 0x34ac6e384c7031a) (w 0xd8c1ce42218902 0x18c413e4a11847e 0x37846f14dd3852a 0xb140e082951ba6)) (q (w 0x4fc09e8a69058e 0x37746e48b990442 0xc44240818d1b96 0x371c2638d2b1b5e) (w 0x17ec10a81ae8443 0x36be13e82c2898f 0x299a110c2211bad 0x81c10a82230382)))))) (q (q (q (q (q (w 0x34e446f4dcb8352 0x37269cc6450ca2 0x7406d4dd3803a 0x91412588a5016a) (w 0x120446781850746 0x88450a837b06ea 0x3482110c37d111a 0xc8c1614d218cf6)) (q (w 0x8a2191c6b91b5e 0x186a6edc1df03b2 0x192430d4ddd8c7e 0x319e0a98c669bc3) (w 0x3722590c3af1641 0x6ba6f1c4810cde 0x379e1628de584e6 0x1fa26f4cabf11c5))) (q (q (w 0x1e0a6f5c4d3099a 0x5e444a4ded8e72 0x25ea4cbc9971062 0x229a6f7c9650b9a) (w 0x3726f8c8b10832 0x18741514df3811e 0xc64349808904ba 0x1c3c3a88a07021a)) (q (w 0x19146244089867a 0x37d605d88e49893 0x10324cfc52b133d 0x265c68a4df78a52) (w 0x33960c88ce4932f 0x3712670c19b19c1 0x72400b4d159b7e 0x72633e8de0802f)))) (q (q (q (w 0x11d25bec64516f9 0x1b1c6234dbf8a52 0x2e1e2898b86988f 0x2d1257cc52715f1) (w 0x19cc6864b458b9e 0x37162928cf69a1b 0x344a639c6c118e5 0x143c6484d138a2e)) (q (w 0x2e663228b989923 0x2fba559c6751565 0x14645cb4bef8a26 0x104e2e78412972f) (w 0x31024c9c5131325 0x145c61d4c418cea 0x2ece0a98bb29877 0x331265fc6c1197d))) (q (q (w 0x145c63c4cc586ea 0x33fe3248cfe98f3 0x2392645c50b1915 0x1b3c1e3499f933e) (w 0x34462e78d10878f 0x2f0a5fbc6d317ed 0x14444144bc38a1e 0x2a6e1ba8a9a9053)) (q (w 0x1ab260fc683183d 0x14b455e46ad82d2 0x35760d48d5c957b 0x2c2a6f7c6c91bdd) (w 0x19442594b0b8d82 0x1f9636187e48967 0x271a53cc6c714f1 0x1b1c66049c78a0e))))) (q (q (q (q (w 0x32b63628cac9983 0x2cba4adc51312b5 0xdd45674b2f86ea 0x294628b8a50959f) (w 0x2e322a1c1670a85 0xddc6d34b8d8d96 0x2d8e28b8b629b4f 0xed250bc515142d)) (q (w 0x146441343b58d62 0x209e3648be88d63 0x2f6a527c6c1149d 0x17345c54bdb8d9a) (w 0x2fa628c8c509717 0x36fa03ec50700f9 0x14942024c518c9a 0x104e36184129b7f))) (q (q (w 0x264a5ebc50917ad 0x143c649499386fa 0x31e61bf8c789927 0x2a6a1e3c50b078d) (w 0x1b146184a9b8d8e 0x271e36989c69863 0x2b3a597c6c7165d 0x1aac1da4acf8d8e)) (q (w 0x2e2e3648b8a876b 0x1bde36d86f7009d 0x16ba6fcc34314f1 0x134c2664dfb8d72) (w 0x37f614f81ae899b 0xe8457382f1098d 0x37fe2078d2b0746 0x329635a86af1949)))) (q (q (q (w 0x3806175835f0739 0x106c4254e03835e 0x106c43a4e059206 0xcf46524e07905e) (w 0x8847028e071c13 0x16e42e18ad711d2 0x6240c6817f0bf6 0x37fe6ff8151081e)) (q (w 0xe72704c2211c11 0x38360d78e0b85d6 0x37fe1be8dff1119 0x383e17882eb035d) (w 0x37fe1ba8dff119d 0x384602081b10451 0xb12709c7c90ac9 0x383c0d7839d0522))) (q (q (w 0x2b1c6168a669c2b 0x70453482270416 0x4f41d14e178452 0x386635e8e150576) (w 0x6344758b2111d1 0x52c4cf809502a2 0x70470b8e19029e 0x884357822914d2)) (q (w 0x267e6e38dff1a56 0x21d470485b9154d 0x6340bf890311f2 0xe741af81510312) (w 0x385c70781af0746 0x371c695899f14d2 0x1fbc1888102933f 0xaf41ce81af06be))))))))) (q (q (q (q (q (q (q (q (w 0x4dc70a8dc71a56 0x53209bcd2b1b8e 0x4da6ffc3a30576 0x38646ff817f031a) (w 0x34ac1148a691c2e 0x4de55f899f1b8e 0xb14160821f19b9 0x2b9c1ce813b0522)) (q (w 0x371c09b8d2b05d6 0xe8c0c68436933f 0x17e40e085a905ea 0x131c10382150446) (w 0x4dc02880571a56 0x131e6e3899f035e 0x33cc6ffc64f1611 0x240c1d7892e99e7))) (q (q (w 0xbd42e28cf29c13 0x267c0d784c7073a 0x2a9a263cdc71a56 0x5fc1b8899f8b86) (w 0xbc41d1839d031a 0x14426381ab0352 0x4dc695831100ae 0x299a09bcdd71b8e)) (q (w 0x16ca263c1c10376 0x2e0a679c215040e 0x385e33582c30382 0x32ae35a86af1955) (w 0x35cc4798cad11d1 0xbd41d1818d158e 0x1ad4083837106da 0x375c69582210622)))) (q (q (q (w 0xa7c318861d065e 0xe8c0bf887286db 0xdd41b688cf05ea 0x2c221b6cdd71a56) (w 0x7046c64e198c8a 0x4ec1634e1b8c8a 0x38763228e1b0452 0xdb46e382f50746)) (q (w 0xdb66eb8d2b026e 0x233a70fc1ef044d 0x34ac1ba836d185a 0xb1414a827c86db) (w 0x9f6148827c9c43 0x29a45638dfd1c39 0x375c17a83a3185a 0x37f66e38d2b026e))) (q (q (w 0x1afc14f86990c75 0x30b4322813f1c3a 0x37f444682f50746 0x4dc1be836d1b8e) (w 0x3544422436d9a56 0x1ad435785411a1e 0x191470d82c69a1f 0x387655f88d09bfb)) (q (w 0x15fa711c16b10e1 0x193c2c24e258b56 0x81c0d74e279a56 0x169400d839b03ce) (w 0x223402880b50276 0x8a416382c304ea 0x7bc707401b8446 0xdf400d8dc71a56))))) (q (q (q (q (w 0x389c111836d026e 0x238a00dcd2b1b8e 0x7bc11141e7875e 0x371c6958e0f0b4b) (w 0x223409d839a9c53 0xb1c1618daf0522 0xdf4188801b1c52 0x6e1148dc71a56)) (q (w 0x180623486010ae9 0x25444f887cd12ca 0x10741d783ff0f0e 0x278c4928923120e) (w 0x1ad435989451082 0x24823c3c0410442 0x23f448589290b36 0x9f416049e3908a))) (q (q (w 0x34ac32582290276 0x6c6e3839d0746 0x2f442f44e298622 0xdf4714888c9c57) (w 0x243c2cd88489c53 0x1ee44a88aab1202 0x5440c687871a1e 0xdb409b82210d5e)) (q (w 0x383a2cdc0411b8e 0x23aa3c3c3a1040e 0x5440c689e30b36 0x375c02880570f0e) (w 0x192c3288e290596 0x8a411180410036 0x371c09b8d2b0442 0x1abc590401b9c4e)))) (q (q (q (w 0x20c23c3c4190b37 0x106420e88950342 0x2aae2698be293c7 0x2c8649785891275) (w 0x2f8e26984c90fd1 0x343e1ae8361035d 0x2b1a713c3a31b8d 0x215c0d78d611ae6)) (q (w 0x1ad447688eb11e2 0x14844744e298742 0x38be258855e9c5b 0x53402888e90872) (w 0x356455e8e291c5a 0xb2c50a82eb0576 0x371c1b681371c4e 0x34ac00d81c10376))) (q (q (w 0x10646f44a159bae 0x107455f88f8957b 0x371c0c4818d1082 0x136c41f4d59942a) (w 0x38a655f883a9c4f 0x6246ac8419084e 0x35426acca151b8e 0x3564490884515ae)) (q (w 0x6240c68137081e 0x23b26acca151b8e 0x1acc4a44137826e 0x38c630f8cac9c5b) (w 0x38ce11086b5067a 0x38b26dacdb51a55 0x23ac3da87cb03ce 0x88435a86af0a82)))))) (q (q (q (q (q (w 0x79e69581c10362 0xdb46da88f111d2 0x4dc6ac801b02a2 0x28546e3818d157e) (w 0x32a200dc37d111a 0x149420541378c96 0x28560bf8b4a86db 0x339a2ccc7d50b31)) (q (w 0x10746f447d582fe 0x92c4674b4b9072 0x2d2e00d83751696 0x23e26acc29f0cd5) (w 0x20e26dac841083a 0x1444cd4e2d883a 0xdf45a5888c9337 0x19ac14a82c486fb))) (q (q (w 0x193c67e4b4b8c8a 0x38d619e8c7299fb 0x385a71bc6750d4d 0x1f9a70bc2750c66) (w 0x17bc30f8cd999b2 0x251455a8923124e 0xdec11086b30d5e 0x193c1be801b045a)) (q (w 0x38e669586450c96 0x210c4958e3310f9 0x34ac325864f0b12 0x38ee2ea843a9c67) (w 0xcf45f386251955 0x24dc441858d0b16 0x1a945908e33125a 0x1b9c2f785ed0b72)))) (q (q (q (w 0x1acc35785410f76 0x6c11682210d6a 0x192c32786b906fa 0x180271ecd2b0c8a) (w 0x197456b88f9075e 0x1f9c3ca87cb12a2 0x248c48385ef0fc6 0x38f44a28ab5123e)) (q (w 0x1abc0a883971c76 0xdec11086b50d66 0x193c6eb837d045a 0x34ac32886450c96) (w 0x16c21bdc01b0496 0x1af45f146018b96 0x162c5f347cb8d72 0x24b449b86250b1a))) (q (q (w 0x17b45908e330d26 0x1edc3738a070bde 0x38e43e5853b0f76 0xdec1cf832f06be) (w 0x88435a86b30d5e 0x192c327837d045a 0x92c1408d2b0c8a 0xdee6eb87d50036)) (q (w 0x162e4958589126d 0xe7c1af85cb1bf5 0x375c2ea837b031a 0x28641ba88cf035a) (w 0x286400d437b8036 0xdd41bd88ce8c4b 0x1acc357895486f7 0xdf400d822d0442))))) (q (q (q (q (w 0x1abc66c85ee8f77 0x6c11682210d66 0x1eec47547cb86fa 0x34ac327837b0c3a) (w 0xdee695864511e2 0x23ac478858912a5 0x8b411086b30d5e 0x1914327837d0036)) (q (w 0xdee695837b0596 0x88435986af12a5 0x1eee1be801b045a 0xdd446782f511e1) (w 0x19d42db43759a56 0x254e2938cf68fcf 0x28b24aac37b1bae 0x2d2a55ac8e51bea))) (q (q (w 0x15725f1ccfd0b4e 0x136c4748521031a 0x2f8c04a8bc109a6 0x21cc0728ab5088a) (w 0x10e470b87d511de 0x23c455f81af11ce 0x375c2ea8d2b0442 0x8fc125837506f6)) (q (w 0x255400d8dc7048a 0x244c648890686eb 0x79a5e0c92312ab 0x20e443988e902de) (w 0x87455f8ab5135e 0x189417587d5058e 0xdec6eb837d1a56 0x371c00d824b06ea)))) (q (q (q (w 0x375c1d78de883cf 0x2543f1879508da 0x23ac11086b503ce 0x23aa312cd2b0382) (w 0x18942f789af8b12 0xdf411686b30d5e 0x34ac00d81c106ea 0x34ac0f380bb11ca)) (q (w 0x187c48846259bae 0x187c4794be3921a 0xdd43e58cd991de 0x150451b8bc08f97) (w 0xe7c0a8818d027a 0x1ad413a82910f96 0x79c05d80950442 0x1f8c3ca8dc71bae))) (q (q (w 0x8b42f787ed1386 0x1abc359837d0036 0xdd43dd82cb0586 0x6bc1bd86251a56) (w 0x6c6e38245047e 0x18947128375135e 0xdd432a8dc7048a 0x79e00d85d506f6)) (q (w 0x23b2110cab311c1 0x79c00d8dc7049a 0x79e02c82288037 0xdd600d8d2f1111) (w 0x22ea1bdc1bb1455 0x383c15d822303da 0x22ea1bec24d0036 0xdf4519801b069a))))))) (q (q (q (q (q (q (w 0x1eee00d88ba8c4b 0x1eec1a5837b035d 0x9341be8a330c4a 0xdf61ba837f114a) (w 0x1896218842d0345 0xdbe322836f1c29 0x383a3e5c34d1b01 0x131c3e58a330b8a)) (q (w 0x93411181bb06de 0xb021b7cd3306fa 0x28cc18f87cb0376 0xdf41b781ed1c1e) (w 0x2b321b7c7bb1a66 0x2e44f5437d84b2 0x9dc32582c28fdb 0x17262e486a8959b))) (q (q (w 0x34ae24d84eb1af1 0x38c5e1c4e11785 0x2aae55585ee9af3 0x23ba212c42517cd) (w 0x33644784d818c3e 0x371e02c822699b3 0x375e32781c11c49 0x23fa635c23f18d5)) (q (w 0x24c26fdc847083a 0x246a707c9350c3e 0x1d6a70ac88309c2 0x2a4444d47258e4a) (w 0x385e122839c8eb7 0x190c35f4e33860a 0x38ee2c4865e9c73 0x1b8271ec52509a1)))) (q (q (q (w 0x109c29f4e3f8136 0x1ad43578c6e9c83 0x192c322875a98df 0x2e165c2866c9c87) (w 0x1dda722c24f044d 0x19e43524e4798ee 0x392e34185b09c93 0x88a726c48f1921)) (q (w 0x12a405f4e4f83be 0x8442d84e518946 0x7041614e538c02 0x395e3ca8e4c9cab) (w 0x31ca72cc1bf0b09 0x205463946ed8dda 0x361434948158d82 0x396e4b588131b0b))) (q (q (w 0x33ba72ec5a3194d 0xebc4474cef848a 0x192429186be9cbf 0x2f164b58bc49cc3) (w 0x398e32485290d7d 0xc142d0863b1609 0x156c0ee81169ccb 0x33ba08bc19f0746)) (q (w 0x123432e41dd83e6 0x399e3608be70b2a 0x39a6181819f0745 0xac2735c6b91941) (w 0x1e2c2004e6d84ce 0x272c6394e6f9312 0xbdc0dd82c69ce3 0x14a447b4e738d7a))))) (q (q (q (q (w 0x38443c4e758a46 0x39e609889931cef 0xd7c73dc363035d 0x19aa73fca331cfb) (w 0x39da740c63f0c62 0x9646b64e7781de 0x392273fce7f0b46 0xbfc0d74e4986a2)) (q (w 0x39fc742c3051d07 0x6c40f482229d0f 0x199c33a8c689d13 0xd8c1298e7f0bf2) (w 0x216a634c5c31d0e 0x1ba273fc0af013a 0x136c4734e878d96 0x20e2745c87311d2))) (q (q (w 0x20b2746c87302de 0x25d2747c16f02d6 0x6c6834e918d96 0x394077886a9a0f) (w 0x3a56071886e9d27 0x214c444809f117d 0x214404f88a89d2f 0x57c42048a99cfe)) (q (w 0xd7c1cf4e7f82b6 0x6c36186b69d33 0x3a7605782b29d37 0xe8274fc0e118cd) (w 0x6c3d44ea18312 0x3a8e0f88d468f53 0x3a96169815d0719 0x3a9e0e3828b034d)))) (q (q (q (w 0x328a754c2f50585 0x1af472a4eab8b42 0x3abe27e811a9d5b 0xdd2682c4451a09) (w 0x187461a4eb186f2 0x2eaa759c6930a7a 0x92c1d04bab85aa 0xc9c15b82229d6b)) (q (w 0x39160288e44856f 0xffa75bc2510741 0x52a75cc3af0ba2 0x197a75dc521031a) (w 0x10c46d0497b92f6 0x3afe27187749d7b 0x30825b7c33f16dd 0x138c3bb4c21883e))) (q (q (w 0x125c5a34ec189ce 0x3afe2738ebe968f 0x1b8a761c00f0371 0x15f2762c2d7059e) (w 0x195c3484ec78b0e 0x1a2c2f546578bd6 0x1041b6468b8cbe 0x3b2e028814a9d93)) (q (w 0xe6a2e0c3e10b81 0x136429f4ecd865e 0xede3be83b69d9f 0x32923bec4eb10ed) (w 0x3ac36a4ca582d6 0x2c162ce8b049da3 0x367a769c4a90cd9 0x1c8c3eb4d9f837a)))))) (q (q (q (q (q (w 0x3b5607088768faf 0x2f2264ecc9d0edd 0x18325e4c50d02ca 0x149435f444d889a) (w 0x3b6611d8d109daf 0x32ea6c2ca071b09 0x2b1c53f4cbb8082 0x1b0c2138ece9db7)) (q (w 0x109c27586e89d9f 0x3b763618759120e 0x2a2a76fc0ab0da9 0x117c03b8009077e) (w 0x14fc34983df003e 0x434098812f0a7a 0x1c744e18813021e 0xc643ab874f0e22))) (q (q (w 0x6c19e80e109d6 0x303a03bc6c50a1a 0x143400d80ef09b2 0xa3c51943df8d8a) (w 0x107c72347118522 0x3b8600e80d49c8f 0x2422771c297053a 0x136c1a24ee58b9a)) (q (w 0x115622a862e9dcf 0xa8a396c72d0db9 0x1f242b142a3811e 0x3bae04a81469dd3) (w 0x2b2a776c61d19a9 0x18c43534acb8036 0x298c4b54eef8ce6 0x1d7c3a78aca9de3)))) (q (q (q (w 0x3bd621d84089de7 0x35b277bc2fd16cd 0x1bac5654ef983c6 0x3bf60c28cde9df7) (w 0x2e5a77fc6c91c75 0x1ba2780c5cf0e3e 0x16da781c01b09b6 0x39c7684f058cf6)) (q (w 0x3b7a783c6dd1da3 0xbfc1cf4edf814a 0x2ac600d8ab09e13 0x1832785c76b0ac5) (w 0x1ff42b1860908aa 0x115636e86e30ed6 0x69c2b186230c11 0x170c2fd4f0d8f8e))) (q (q (w 0x2ea2788c4331e1f 0x22a44484ba98866 0x27b426c8d849e27 0xa0a4f6c01b01de) (w 0x6c18d83170106 0xeac20a83fa8507 0xeae3c1877707a2 0xf466c682951b1d)) (q (w 0x3a023c1c2491df1 0x169c6244c6d98da 0x193c0f18b7a9893 0xa4414b82c296f7) (w 0x1cae339872a9df3 0x364278ac0b51aa9 0x268e36685891346 0x3b8a78bc1bb1b5d))))) (q (q (q (q (w 0x80c3794ee38356 0x25c04d83e50042 0x2cb4087831b0d2a 0x260438986eb140e) (w 0xcf400d87c10f6e 0x187c442420381c2 0x8341b943e59102 0x1bce3a0827086e7)) (q (w 0x1d0649d84d91235 0x20041c6868d0cc1 0x3c6e222860a9e33 0x14fc244841b1201) (w 0x1c2c07a4f1d8a7a 0x82c19540f58db6 0x1af4759470b842a 0x1c543da8717140e))) (q (q (w 0x38461168e109d67 0x20fa379c0830de5 0x8d41c84f1f8a4a 0x1efa791c2d11e43) (w 0xd225a1c0af1686 0x136434943498e4a 0x3c9616686dc8e4b 0x3d6025804d01e9)) (q (w 0x3c9e435852710f1 0x2fc610a820d17e1 0x3ca648185251239 0x3c7429e84891091) (w 0x220c7038c8c9e3b 0x24ec7028c8c9e57 0x323678e8f2b09d6 0x354441d84191089)))) (q (q (q (w 0x3c762228bee9aa3 0x24ca57fc0e315fd 0x14fc29e84270912 0x13ac1368c6e9e57) (w 0x31be361892084db 0x8aa796c48b10a9 0x106c47b4ac99592 0x14f42a084d91e5f)) (q (w 0x3cce256866c9e63 0x2f1279ac4d90f31 0x9041134bc589b2 0x214279cc1ed1e6f) (w 0x2152659ca991966 0x213a54cca9915aa 0x2b5623088a90146 0x3cee12381bb0451))) (q (q (w 0x1af40dd8b730451 0x18dc180866c96e7 0x2d3426d8afc9e7b 0x1e1423284c095fb) (w 0x3a8e35d8ea29e7f 0x6ba7a0c5c31089 0x2eda7a1c2f705da 0x3cfe4b989891e7e)) (q (w 0x3d0e35e8f430589 0x11aa57fc4db15fd 0x25cc5db879b0972 0x27cc63c4f459312) (w 0x3d262078f0e9e8f 0x172635d83590b91 0x3d2e42482d51065 0x3d3642584d9107d)))))))) (q (q (q (q (q (q (q (w 0x227a385c6bb0e15 0x38c48b4d9d9b3a 0x13943bb4f4f90fe 0x37947a144e589d2) (w 0x3cfe0778f3e89d3 0x1ea27a1c0ef176d 0x6fc6d74f5184ba 0x3d562ce866e9ea7)) (q (w 0x3d5e48280af1155 0x2f727acc71d0425 0x2f76347869307ba 0x9567878255035d) (w 0x130a5b4cb690f39 0x2d3c3748a3b07a6 0x7c42d84f5b89ae 0x3b020f8c6bb0e16))) (q (q (w 0xd640d7470b96de 0xa540d7435586aa 0x3d7607788a086b3 0x36ba7afc5a30cdd) (w 0x1b5c5118f6183b2 0xd9c08d4f638d7a 0x136479f4f65811e 0x2ca7b3c91b1276)) (q (w 0xbdc5ff4f698e06 0x78c0ea857e85ef 0x1ea25ffc6bd0aff 0x14b44494f6b84ce) (w 0x149c47b4f6d8a4a 0x16127b6cf6d111e 0x1aec2db4f6f8d7a 0x221c29388aa9ee3)))) (q (q (q (w 0x3dd635d8c4c9ee7 0x1af47bbc6bb0c21 0x130c5de84c09ef3 0x1af41848f5e977b) (w 0xc04319866c9ebf 0x229c16a89009ef7 0x2ae655c88a49efb 0x3dfe13384450c19)) (q (w 0x19aa7c0c48101b1 0x6c42c24f838c66 0x3e1e21f8a8a9f0b 0x111464881250981) (w 0xbde35e82f69f13 0x21ba7c5c205035d 0x38ec4654f8d82b2 0x84a71dc8c5118e))) (q (q (w 0x20ba7c7c4db0e8e 0x184a7c8c15902c6 0x1af435d8291053e 0x1b3c36289348c27) (w 0x23344c9889e9f27 0x3e5e1a58ce29f2b 0xb1a671c35f19c5 0x66c6134f99816a)) (q (w 0x3e4467888309f37 0x3e460ac8b2c99e3 0x3e7644781631075 0x21ea7cfc1910741) (w 0x3b5445f4fa182aa 0x2bf60ac8afc9dab 0x3e8e0b2815f10a9 0x3e960b28177109d))))) (q (q (q (q (w 0x3d127d3c6bd0af9 0x25d27a2c48b013e 0x5644264fa9884e 0x5ac4354fab82be) (w 0x2c6a7d5cfab109e 0x126c4804b1b8b86 0x3bc4654fad90b2 0x126c4654faf9236)) (q (w 0x212424d882c9f63 0x14f429f8fad0836 0x3ed61778c989f67 0x20ba128c2511d41) (w 0x3a3e747884d02ea 0x215c750c16b10e5 0x22fc29488bc9f6f 0x21a424d893a9f73))) (q (q (w 0x3ec67d888529f77 0x357a73ace7511e9 0x3ef62988dc90a46 0x1fa4291877d1221) (w 0x345c580477d8a62 0x13ac4414fbf90b2 0x21d427589029f83 0x14f426c8e049f87)) (q (w 0x13ac43f4fc58a82 0x13647dd4fc7926a 0x122c4884fc99f66 0x3f0449d4fcb90d2) (w 0x3f167e48fc49f83 0x3f2612b81951b11 0x74c0ef8acd194d 0x2212566c2f10356)))) (q (q (q (w 0x3f3643489111766 0x3f3e0b18175109d 0x3f3c418815f1059 0x272617889c89f9f) (w 0x21a27e8c48b10c1 0x3d340ba885d09b2 0x3f5677c8dae9fa7 0x24444878be30d25)) (q (w 0x27c5da8bb69faf 0x2f865f08a6c976b 0x2f82613c195184d 0x2fea7ecc975081e) (w 0xd9463d4fdb832a 0x322622d8c8898f7 0x3f7664889f31645 0x24bc49584d900f9))) (q (q (w 0x3cd44984fdf922a 0x317279ac935122e 0x10644ba4fe18c9e 0x24746af8f309fc7) (w 0x3cc67d98fc51e9a 0x24727cacf951239 0x2e8a7e2c8cd01de 0xd747054ba3832a)) (q (w 0x24245f18dee9fcb 0x243c6e48fe79216 0x24d458589309fd3 0xf944b2887c9fd7) (w 0x6ac3278f529fdb 0x3fae7f589329ea7 0x25dc4228d7512c9 0x6ac72e4fef9092)))))) (q (q (q (q (q (w 0x25ac5404e5d85e2 0x3fc63398d0a9503 0x2a023bfc3630efd 0x358441a4ff38b12) (w 0x3fd646588c5118e 0x23d27fbc6751871 0x1dfa7fcc90b1fc6 0x23b23bfc6750c72)) (q (w 0x23027fdc8e31fc6 0x1a0461c4d699ad2 0x3ffe327897e9ffb 0x200420f84231911) (w 0x25ac74889731bde 0x58c41c4c898b12 0x400e07188c0a003 0x363c6d7500590de))) (q (q (w 0x2c8c43c4d8f8c8a 0x109c7e35007965a 0x20044b989751fde 0x3b74488500992d6) (w 0x122441e890b10ee 0x3b7632a85312012 0x242430f84891959 0x24bc495887d1086)) (q (w 0x40262138838995b 0x381a54ec1a91539 0x25d4805ce0509d6 0x13ac6ad500d92e6) (w 0x122c485500f9f76 0x109c43f501190c6 0x122c45f5013905e 0x3ea449a501590a6)))) (q (q (q (w 0x122c43b4fa99096 0x187c6f75017909a 0x3fd67fa8852a033 0x23b42c4801b1501) (w 0x406e47588f11176 0x232c437861f1a55 0x6c42988cd1192 0x24dc5e5891a9a57)) (q (w 0x4076465893b1106 0x34ae00d8d571a55 0x238a6abc217007d 0x85c2e5501f8a3e) (w 0x408602b888c842f 0x3aaa754c6451d51 0x2dc42b4eab8c82 0x409605a8856a047))) (q (q (w 0xc6256ac2a515a9 0x6c18d43198036 0xc7600d831c8637 0x265218bc01b062d) (w 0x149420649958036 0x40a628286bea04f 0x3ae2730c67d1cc1 0x1b4476c45158a2a)) (q (w 0x3b662838ee69d73 0x3e9a773c6411b3d 0x14347c84fa78b42 0x1dfe0d6877e9f23) (w 0x2d2a815c01b12d5 0xdfc6334b4b85de 0x39960d58e6498cf 0x3a7a08bc303022d))))) (q (q (q (q (w 0xddc7524e9f86fe 0x30863618c209d4b 0x22325a3c50b168d 0x1b246c8502d8176) (w 0x3b3e2838ece9b23 0x3972791c3771e45 0x6c62f4e5d98d2 0x39e600d8e7898bf)) (q (w 0x2d0a68fc5171a3d 0x145c4fa4b4386fe 0x27d617c8f628a2f 0x2d7257ec50715f9) (w 0x1acc1da4b5d8036 0x25863658960876b 0x1ef2286c50d181d 0x1b0454347bd8d9e))) (q (q (w 0x2eae1bb8baa950f 0x1da5e4c6d31791 0x17344d1407782b2 0x2f163628bc49347) (w 0x327257fc50715fd 0x14247954c0f8036 0x1e662838798993b 0x2f2a795c5071f1d)) (q (w 0x14447374bcb8036 0x3c0628c8f009cdf 0x3e22284c5091919 0x6c044450f8a1e) (w 0x32363628eb28113 0x30721d5c5d10755 0x19ec3084c1d8da2 0x14ac4de4eb38c8e)))) (q (q (q (w 0x266e290899a937b 0x3a725b8c5cd16e1 0x6c7364e9d86fe 0x2d1e3658b469cdb) (w 0x2d6a6c8c5cd1b21 0x1b14392437f86fe 0x2d6e3228e5c8e4b 0x2eaa4fac1ab13e9)) (q (w 0xde45e44bab8d9a 0x141e2838bc49793 0x3caa57fc15915fd 0x19145664bc582b2) (w 0x3976326897e959b 0x2ef2646c5051919 0x1b144f645118a22 0xeae28583aa93db))) (q (q (w 0x20e44788e3111e5 0x14f2285c8ef10e6 0x6ba5dec5412016 0x2b4c4b24a6f94de) (w 0x3fba718c8fd11f6 0x383c56e4f2b884e 0x3d8e43189331216 0x389a7c4c20b035d)) (q (w 0x25d44c39013084e 0x3946644e2792e6 0x3e3e2c487bc9993 0x340a7f7c7bb1ff5) (w 0x5d44294ffb8c9e 0x95c6de502f906a 0x3a661758e989b7b 0x16a40d582f11ec1))))))) (q (q (q (q (q (q (w 0x16543484f618ca2 0x254450384ed0cba 0x20945a7881505be 0x187c00d833d1616) (w 0x189c173842489db 0x198c2f585ef0c52 0x26c443d44258cba 0x165604f80e110be)) (q (w 0x24bc43e8bc310c1 0x21724d8ca6b122a 0x397c44b49d593aa 0x13d43ae888e9787) (w 0x32442368893075e 0x29b42ca81309cbf 0x16564c4871d02a2 0x2cb2818c4f50ab1))) (q (q (w 0xbac6bd5033813e 0x40de5e58912a06b 0xae635c82b9064d 0x204c4298e571181) (w 0x395e40a8c730036 0x110c81ccdab117d 0x2132221c8150036 0x187c2478dab13aa)) (q (w 0x40ee5e5891693ab 0x2e9281ec4e11029 0xd341284ba58036 0x40fe072888484a3) (w 0x410646084e110dd 0x232c2228ba50689 0x220c49d891b1c2a 0x25c400d9040974b)))) (q (q (q (w 0x110e30f89d50886 0x2c82820c4b10ab5 0x2472590ca811616 0x22027e6c89f1f9a) (w 0x2194486889b1766 0x41160ad882ea087 0x213a823c2f1035d 0x54c43f4b319662)) (q (w 0x54c59650499132 0x2cc40a99044a097 0xd2c56681aea08b 0xebc48a4acd841a) (w 0x1452826c46d1922 0x1c7473c504f881e 0x18e471b50519312 0x414e20e85149c6f))) (q (q (w 0x415643e80e51229 0x395a096c0e30259 0x230c74b88c109b2 0x1acc45f89b51192) (w 0x1e6272bc32f0036 0x224c44a889f09b2 0x15047958f34a0af 0x25444f887b51782)) (q (w 0x226a82cc7190e2a 0x415e82c813320ae 0x182478d85691229 0x24622b4c61f0cba) (w 0x248c49888471d9e 0x1fcc5a78f950ad2 0x1d4438e89c312a2 0x97418b87570ea6))))) (q (q (q (q (w 0x415c04a8e970582 0xcbc1c08e571fd2 0x6c7b345699b92 0x24b444e88cb0b9a) (w 0x15a4492890f1266 0x6440ca817f192e 0x1040f481f306e2 0x5440dd82290446)) (q (w 0xbc41ce81a90356 0x6641bd83708ad3 0xe740d481ab0ad2 0x3d4a2b4c2f1048a) (w 0x15a617885691fc2 0x29be34181f314dd 0x231441a8f8f1185 0x395e00d86b3118e))) (q (q (w 0x3d9e2e785cd1fbd 0x24d443f8e35118d 0x1edc5038f671262 0x3e3e3f48edd0a7a) (w 0x200426c8f2b122d 0x25ac4b98fa912ea 0x218c04f8f349e57 0x5fc7958f671132)) (q (w 0x3fa46e481511f1e 0x248480c891e9e57 0x3cac79ac9271246 0x3ea60a88dc91cae) (w 0x406645f84891185 0x3f9a82bc01b1cae 0x3b944854f8f9f1e 0x3b7676e8f8f0912)))) (q (q (q (w 0x244c4618d3710f5 0x3b7449389071246 0x415c7d48b251a6f 0x3b760a8839d045a) (w 0x24fc49485d111f9 0x3b7664b8edc927f 0x1ba46e08b251f81 0x6c2e6842712ea)) (q (w 0x243c499892d1092 0x29bc76e88cb124a 0x5441ce823f0496 0x6c60f8ff49dbb) (w 0x34ac69d8c5c9dcb 0x23a47728195035e 0x34ee17982eb0596 0x2c2a772cc971e55))) (q (q (w 0x248c490891f0b9a 0x25447b14f2b924e 0x14f44b987b91ece 0x325c7b3cdc90fd2) (w 0x3fa47958ee5032a 0x372416581511a76 0x15a476e8c1f05e6 0x34ee2b48dd711e2)) (q (w 0x3b76485848f10c5 0x162e5408b210b15 0x2c86484848f10c1 0x3f3430f90431231) (w 0x324464b88c09e57 0x187c4b288010f2a 0x231c4628e97091e 0x214c45f88cd1192)))))) (q (q (q (q (q (w 0x325c7954f8f9196 0x17346f789890e3a 0x242464b89b09f53 0x3ea44d8c92b112e) (w 0x281c64b903a9f53 0x2f9438b87511476 0x218c68c889910fe 0x24c449a890b108a)) (q (w 0x21a27d4c01b1f52 0x3f3642688651c6a 0x244443b833d1fad 0x15642698fcd091e) (w 0x1f8c40985ef081e 0x6c2e6858912d6 0x2c8476e8fe78902 0x26c27d4cf8f1f52))) (q (q (w 0x6c2c589b18b9a 0x25645f24ff59f1e 0x218c68c88991ec6 0x33da4acc90b108a) (w 0x197c1118f2b057a 0x411c400871d03de 0x17342c4896b1312 0xb2c4ac8ff51642)) (q (w 0x3ea41168e0b073a 0x2f3a15ecf8f0036 0x227444185cd01c2 0x243c499892d10ce) (w 0x3e3c00d82bd12b3 0x67c0cc8151183e 0x375c69d81a1031a 0x9b443742bd8ad2)))) (q (q (q (w 0x232446388c3106a 0x32aa136c01b119a 0x230c43784890c3e 0x1f2c45f88cd1192) (w 0x18025e7c32f0036 0x2f96341834d03e6 0x544655cc971a6d 0x248c276885e9a6f)) (q (w 0x40cc4344d3b96a2 0x1c747f68d3b113e 0x34ee4b589891002 0x173c64b8fdf123d) (w 0x14f269dcd3b0b9a 0x226443f84eb0406 0x34ec490893510c6 0x34dc02d81891f1e))) (q (q (w 0x80e0a88dc91fd2 0x2f3c101819b1955 0x6c772420382a2 0x6540bf8f8f11d2) (w 0x2e92101c2030322 0x2f3e4878937192e 0x80e5f2820311e1 0x70435f8ef90645)) (q (w 0x15a41018d378c9e 0x1d6a101c2bd072a 0x1c843a682e92066 0x2f8c6ba828b0466) (w 0x162c6f78fed039a 0x262438e896b1002 0x40cc43f42e98036 0x21822b4c8631132))))) (q (q (q (q (w 0xba4497892b09da 0x6c4b588011fda 0x21a464b89d485d3 0x2f9a390c48f10ca) (w 0x8e416f8495093a 0x20f442d86910cbe 0x16243908be31222 0x200440982e91642)) (q (w 0x26c47c7801b12d6 0x35e464b89168473 0x242c431889910fe 0x3ea411c8931126a) (w 0x2f947c7801b12b2 0x6846ff832f0702 0x80c0cc819f031a 0x80e0a882a5057a))) (q (q (w 0xbac53385c5035d 0x80c1be8a33049a 0x6c69588c28473 0x8e66ff8238857b) (w 0xe5c174c37b0f95 0x329442947218472 0x6c46688c310de 0x1d6e80688e88e9b)) (q (w 0x21d47e18a071971 0x2ef42e887b7117a 0x174447c4959995a 0x174448149b1923e) (w 0x26c46568959177b 0x1d6e2dc8abf0eb6 0x249449d8fc1185d 0x25640c4875a92b3)))) (q (q (q (w 0x29623adc1510b72 0x204c4c0896b0266 0xf943484be3903a 0x30be4b58b511026) (w 0x1a5434884eb07c9 0x17445288860994b 0x3efc2a083f107da 0x207440d89811386)) (q (w 0x30bc52c8a63194a 0x21ec3ef88c2985f 0x30bc483885f112a 0x1d3411381e9081a) (w 0x26c42ca4ca58b72 0x30bc48388951186 0x544652804100aa 0x30be0d185b90e9a))) (q (q (w 0x24742078dbf1c11 0x38457f8b290ffe 0x227c43488cd013e 0x30bc4938911110a) (w 0x16e43a689590eb6 0xcbc0a8838114ce 0x1c8454f8dc9072e 0x1c861018239072a)) (q (w 0x16bc20285f116b1 0x6ec534832300b2 0x5fc1ae8361035e 0x34dc1cb8721032a) (w 0x1c861018239072a 0x142e197850b11d1 0x23a43a6c48911e1 0x66c0c8850b11ca)))))))))) (q (q (q (q (q (q (w 0x3172285c2390e42 0x382c0d781ed0572 0xba4126837d1466 0x189441542b9849a) (w 0x1c74795869085d3 0x1c864b589891026 0x1a5434884e107c9 0x260473c8e968eb7)) (q (w 0x35da3ffc81d17c6 0x210a3adc6910eb6 0x298a4acc0490ba2 0x1ffc4c089591f7e) (w 0x1c8452c875b103a 0x240c414891c8e43 0x1c8449c8911125e 0x187c5da88648e43))) (q (q (w 0x1a5434884d31c86 0x1a423ffc96b1026 0x29ac0984b599b02 0x29647df85d112b2) (w 0x204c4c08ef10ffe 0x1c863908b59103a 0x240c704804914a1 0x244444f884b10d2)) (q (w 0x22743ef88ca8fff 0x1f7e487888310ce 0x296453185d11f7d 0x2074409898112d6) (w 0x1c863908b2116b2 0x21a43ffc48f0ffd 0x1afc3ef87211222 0x16e41b781e90b5a)))) (q (q (q (w 0x2a7c53382e91b8e 0x8e419783951a6e 0x6340d0824d0572 0x80c2858199033e) (w 0x914537420382a2 0x2f941d04239847e 0xbac50c42398472 0x8e610182388573)) (q (w 0x9b479a8e8f1955 0x24b42e68bce84db 0x92c136850b9266 0x9146eb47219b92) (w 0x21047d088948fbf 0x415c6554b5999e2 0x3b8c05a850b16b2 0x1c84179839f06e2))) (q (q (w 0x8b4125823f0fbe 0x1447d58f668a17 0x3fa46e4826d1e6a 0x17345d2426d857a) (w 0x9b449b8933125a 0x3fa42d88ac70d02 0x278415e8207042a 0xdc416582f3040e)) (q (w 0x142c57383a10746 0x6c2448dee84db 0x23a44788cd911d6 0x1f7c47288ed1176) (w 0xe8c1b09046857b 0x9b415e8ae70742 0x38ba11cc2030472 0x9b62c48827081e))))) (q (q (q (q (w 0x24c449a84d318e5 0xaf62408fe70ab6 0x281c3738aab18e5 0x16244b288031012) (w 0x231c4628dab0c3e 0x1acc45f88cd1192 0x25ac136450b8036 0x31cc269904084db)) (q (w 0x204c1368931126a 0x8b4197850b12d6 0x80c3ef82b9073e 0x2312136cc1f0472) (w 0x24a4430887d09da 0x294c136892f1256 0x3f5a136cc1f0fbe 0x156c26982bd1b56))) (q (q (w 0x275448542bd8902 0x173464b8931126a 0x2c8415e881312d6 0x8b411c850b04da) (w 0x1f7c15c839f065e 0x343c4788203183e 0x80c12282b9073e 0x103c2028e3084db)) (q (w 0x1f8c40088271a22 0x17346f7896b1aea 0x22ec00d88ed0b12 0xa746e9848111d6) (w 0x92c122822d06e2 0xae6179839f047e 0xae415ec35d1431 0xbcc1cf8c1f0fbe)))) (q (q (q (w 0x9b6478820304da 0x232422186810b61 0x6c35988bf119a 0x110e2c58fea8573) (w 0x226448b904912b5 0x242c431804100ae 0x17345638c971262 0x3f32221c443127e)) (q (w 0x13b67eb8dab091e 0x25ac4a885cd1ec5 0x134c27688131032 0xae422184810ab6) (w 0x110e1978215040e 0x24fc56380571fe9 0x24ac4948b211616 0x81c15c8443125e))) (q (q (w 0x23c41978371042a 0x307c11c904706c2 0xbcc16583a115ce 0x375c101826d0746) (w 0x80c13683a305e2 0x9b657381ae8473 0xe8215cc9c9049a 0x110e15c82531b96)) (q (w 0x3fca101c2030472 0x65443e42398b9a 0x13b64ba8b5112ee 0x218443e9033112d) (w 0x231a285c909118a 0x22722b4c90b0ad2 0x219c46588832066 0x2bdc41a458b921e)))))) (q (q (q (q (q (w 0x13b448f45b19186 0x2442276c151125e 0x247a390c9270912 0xd844fe47df8912) (w 0x80e09b82029007 0xeca404d04910c5 0x21ea1d9c5770026 0x25144bd457782a6)) (q (w 0x248449289270c3e 0x26bc32f48199246 0x3172413c8ed19b2 0x13b24bdc2030ca2) (w 0x109c7a644ed928e 0x2546388318935f 0x2aae26c891493ab 0x225c53589d52095))) (q (q (w 0x23140cf818d10c2 0x66c4a349d590fa 0x247c6188d1b12ee 0x544462887d13aa) (w 0x13b60cc84ec96b3 0x20fa5d2c97b1175 0x109c19e8d750a0e 0x21ea5dac01b2026)) (q (w 0x3f325e7c923206e 0x14f45da849b0336 0x1a043f48bcf0a7e 0x54410186510d7e) (w 0x204c3da876f0dd6 0x6c5a78a3b12d6 0x2f2c41f4bb5974a 0x2f2c4774bcf908e)))) (q (q (q (w 0x32c32f4be59476 0x217430f8b2d084a 0x2f3c5f289191126 0x109651d8e9b0dce) (w 0x21ac32f80cb1741 0xf944268879105e 0x8b421243e59fda 0x401c446442582a2)) (q (w 0xe7413e82c5012a 0x1afc34083e5084a 0x26040a886510b12 0x204c400876f0dd6) (w 0xf9600d8b4f12d6 0xf9443e833d13a9 0x2ed40cf818d0342 0x80c3b789810dd6))) (q (q (w 0xf965d2801b12f6 0x7a4212c5b90b65 0x270c18d8b5913ab 0x207440d89810dd6) (w 0x187c19e84e10d26 0x24ac43e891520aa 0xf9449f85cd1b8a 0x2e944bd82030ca2)) (q (w 0x206e4ed85b287cb 0xe7c1d18fd50432 0x276e4bd82030ca2 0x226468c8b971089) (w 0x37140c681a111fa 0x138427589171242 0x5443b788151302 0x37b41e74b5990fe))))) (q (q (q (w 0x8c0fc81eb07b2 0x1e8c087831b0986 0x207440987130dd6 0x245c27080e50d26) (w 0x2d6449f85d11b8a 0x383c494887f067a 0x276c0a883e51262 0x80c3288ba50036)) (q (w 0x3902011c13712f6 0x7aa1f2c9270fd2 0x9743d4831d0672 0x25c36f89eb0e6e) (w 0x412c0218045012a 0x67c44f8f9510d2 0x1bac4c083e5031a 0x3940a8801b0ede))) (q (q (w 0xce64668885123a 0x21a449387e91691 0xce4425819b0342 0x19440a886bf0d02) (w 0x24bc2e6896b0f6a 0xce6466801b126a 0xb1443480952095 0xe7c44f827d0fda)) (w 0x1dbc4c083391ac6 0x24bc2e688850ca2 0x4dc466801b126a 0x8e4bd82030046))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(8,6937391252185562137352696987500616),(11,1188999232510689289),(13,516155),(17,2810231495004349464249287144007297080337834078),(24,15717511525130361974661126),(52,97318054518921),(59,4612122900030191558685),(62,21269980662232161768513683248290316320),(68,567622228614437842636289078378078121730074),(122,222853085496267777941774155791),(126,1126021967331680415),(139,8302034751046783672473),(140,8117288054694580748432),(144,66497856865312223794495628),(150,849255280063983366013995630606),(155,16309272759),(210,72846045570352084856012944),(211,222104838832168),(228,133605361377458),(229,7302553858654636839461814853500998),(238,127006546550953),(243,927838291402932368),(248,122608097271962),(257,623996741391966010720442646622),(265,86441553689108172293513230),(267,138554573168781),(272,8892321541011289374784),(284,316949224232528776009641082936),(286,4132304886632550826000),(296,869297544030838929),(298,9335137983168519667857),(306,17833685210871661313736710),(310,869291496649851040),(321,6368958884011645846577117779017768),(337,73751411801025943633633433),(339,16309346526),(347,75564800543960885636759722),(348,1085473625350701216),(350,106115557105821),(372,41210956499561858589040780874089726104),(379,8523400165387373060246),(395,1414163272303001642),(396,1414163272303001626),(397,1414163272302936090),(398,1414162721943142426),(401,75869024256231153060970662),(418,104575551798932480008347677),(419,128456965093315580556607536),(420,37478951172067865624117276),(426,139100906021032),(428,134702188298408),(429,57128644878783260614418486),(438,120410483581070),(439,132504104452159),(441,9298023808193999020188),(442,10603716638),(445,102816619561129),(446,1085473625686335657),(447,11437373169657520209951),(466,3099404326940615180298),(467,220457719136328),(469,8276050093369543095791263295307786),(473,487302628425351566322527176500861863526471),(474,309521584070648515997811310680),(475,15053002578592818323462),(483,12987016787981905813536),(488,5111783788617652277633343510962343),(495,309514329630138465305336471574),(521,13577366650333038239821),(530,1392749),(532,29017319088589939268976656),(545,1117025211692540064),(550,7505328435577908255056601729613842),(554,7504798598752878630140239046606888),(601,1117015867790123191),(611,9150670557824788332711),(614,1126021967331410013),(626,1837521980522823709),(628,67404514350052444946505878),(630,23021416407075630222861045453901964408060337963070),(631,29017651170518961222123548),(640,995415377369866427),(643,37783212003031553757659196),(644,58491143595836943550005854831098126368),(645,47524566333414140035137220590084800544),(646,2596388617443280787467614304813078),(647,7018560508610361091499881717309471),(648,856689267197407851383156326406),(650,12322888959833724805134),(651,26599578080272879938953242),(673,2535600817008393658009086796701713),(692,47524769157510176551841460063268749344),(699,8264843959342521901081),(703,135255433879721),(709,47524931416787005765204851641815908384),(714,2497902625349606111550427019567039566196236302),(716,36271648864101102147436584),(717,2089328376143321542761969745133590),(722,11812577446),(728,7139962833843351622924513080459296),(730,16778764461),(736,4575283473772280610860),(740,9335137991417541386413),(745,1819515829558755406),(748,767558189680284468151704805398),(751,511837851565370890597002415801707560108064),(755,174244678729141401487026520546489647169568),(763,139104396050640),(768,1135044561158373546),(771,37783396502006285545832488),(777,133605629599925),(784,113643749955256794804297784),(786,72845492303137862524829848),(789,36272091640011414164799540),(790,7627107077052457967525339046019156),(811,517290344804090521445893640713561082110000),(837,511845826933355506030479646992453834571824),(854,284754923422195782868470538262),(856,21269879222946439962345228523874533407),(859,1909596618132013118),(874,213856219643910),(875,1121523865061097655),(876,216055242899462),(877,218254266155014),(878,213308745809960),(879,222652312666118),(880,224851335921670),(881,224853617901608),(882,3449143),(883,3481969),(884,316945899096188491924010156064),(885,3547451),(886,13688047119174080364604),(889,34456525915544701768908806),(891,2877773149089082458118),(892,3481873),(893,3514641),(895,2269453),(899,3514649),(900,3547417),(901,37782510950181813489213480),(903,3416349),(904,132504104640691),(906,3383583),(910,3514655),(911,1292603469182255166),(912,9298167937122211668057),(913,218256548134952),(914,14020088509750865256508),(915,216059672625224),(916,1783487032539791438),(917,139104530186423),(918,162181455118376),(921,3350823),(924,3350827),(925,921139219441970303187357958226),(926,3186995),(928,9298276025712023183453),(929,2892087),(931,86745150360733360006496288),(933,3547447),(934,136345952133207),(935,3383611),(936,3416379),(940,1835103),(941,63143441566232495411131400889119375420),(942,14765744335),(945,3088705),(948,3547457),(949,3187043),(950,195168951697480),(951,1945625415150977086),(952,218258695880776),(953,3187015),(954,222656742391880),(955,224306009833544),(956,3219787),(957,1878064824006098994),(958,9298163401634934923350),(959,1139547061408506029),(960,3285347),(961,139104395665577),(962,3514715),(963,2292167330180429690711001501270038),(964,3481935),(965,3514703),(970,3383639),(972,2596433184796295188168745448374294),(973,3514711),(977,3383643),(978,2842911),(980,38689684934735703973445658),(983,16980590833),(985,96718677800186443045756969),(989,1523775),(990,2292184663456931943283922103959569),(991,10551929453568162258970),(993,86441775180659589822799886),(994,1040437629479739569),(997,106115557187752),(998,3449191),(999,3481959),(1000,33853797224871843798024232),(1002,869295895300268189),(1003,4132561606655254822952),(1004,4132561611054912176172),(1006,135255031472278),(1007,8486511146750224048215),(1008,316941969755165780562046828561),(1010,309520072839573508968824930384),(1011,2072746),(1012,1135030266030686301),(1013,37782990583552575351013408),(1014,968375087236792473),(1015,1135042910817575071),(1016,3416435),(1017,3449203),(1023,23021215664975488893581193706070275342103057006617),(1025,106114483224733),(1026,13651153631026661179442),(1027,7084252354570109820987),(1028,8855148809893817745441),(1031,38689684907728950354436127),(1032,2332704912893443004169322554933270),(1034,309521584070634995852744572988),(1035,1824024375511933004),(1036,2810231495336859307107960366241454076511895608),(1037,1135039060446101664),(1039,316945898985377406598542393376),(1040,3383667),(1041,316950433269060387975448985662),(1042,1891582219622531134),(1043,7626810007715158032291762893955128),(1044,316947410474810426097557692478),(1045,9150670554527931170984),(1108,963870386016215063),(1182,100949475365906288218857546),(1183,131956832059503),(1184,2629919),(1185,97019765291200619829477398),(1186,9150621011627119288416),(1187,9150621011629736509529),(1188,108203325476542386792874022),(1189,9150666047626010296409),(1190,5801383230797183359292692140400662),(1191,2596381181641910286021285139103758),(1192,3449209),(1193,16510574751),(1194,846818694760842776950768074774),(1195,8264979067335235330075),(1196,8486150853280932290575),(1197,2332702436106670082195404007612430),(1198,3088737),(1199,2454451367624149564049094705676313),(1200,299616551934922587820161171488),(1201,12986944725439260139551),(1202,13872496542763753201752),(1203,8486484160886587252763),(1204,2892063),(1205,1860057022230937662),(1206,3088695),(1207,2596457946921626782605488307961888),(1208,316949224343240765649289986104),(1209,316945899096188491924547026976),(1210,316945899096188489724986900512),(1211,8855473062466563088465),(1212,8855148803293056737310),(1213,623996741391871431829732982878),(1214,1107986123713880115),(1215,136355952591079),(1216,3547423),(1217,12550717582),(1218,4575283464424284061736),(1219,8855419025868775497821),(1220,1927611016641495102),(1221,8855139778499468304443),(1222,1107986675684237335),(1223,106389641527148872540037137),(1224,105565600006207),(1225,10551947470165694996494),(1226,11585118278274758623261),(1227,1008911880251637793),(1228,560805447551327495981420038560181316354080),(1229,123705729663121),(1230,34456378341592113233592338),(1231,9335137991966357586064),(1232,11437526296992653131814),(1233,7627097171416228316220263823319101),(1234,138555110105273),(1235,10551974489564368805902),(1236,102266998014131),(1237,2629947),(1238,309514328670813196232205615135),(1239,76170370064718250629636177),(1240,1035951073422860384),(1241,27506272503542194532073478),(1242,851266649557827642),(1243,869296444452176025),(1244,3121505),(1245,137454457438423),(1246,968361891486441614),(1247,999912927468445850),(1248,96718788228420168709439520),(1249,3514721),(1250,2892097),(1251,309514329630138468605683433504),(1252,1085473625350676640),(1253,3121473),(1254,102266796490815),(1255,2892123),(1256,2842939),(1257,2580767),(1258,892971),(1259,76169447916704787734986908),(1260,3099395317540793450536),(1262,9335178522163108225184),(1263,9334921798840996855961),(1264,127005875372202),(1265,58336611359628461123166238),(1266,3383607),(1267,299616551602750575809202159648),(1268,2629943),(1269,968375087236792470),(1270,567643165294171455864021997211713983176735),(1271,2810167),(1272,3449175),(1273,2810143),(1274,76473745573595479300038825),(1275,316949224343168704206558650393),(1276,2547999),(1277,86744670587742212663328790),(1278,106115489964192),(1279,139101174341792),(1280,1108012514208530582),(1281,9150593984536427307062),(1282,2892119),(1283,3416445),(1284,9187586568370538348697),(1285,9187573042176412975271),(1286,9150593972441799458873),(1287,106114953126060),(1288,139101174431917),(1289,113811266027679),(1290,1139516820946149533),(1291,2089306092920087586909012038434833),(1292,12953485489),(1293,213310893555784),(1294,869296444989079705),(1295,1080977170870689822),(1296,1080977173152391232),(1297,1139547611231617208),(1298,9224241334399545000109),(1299,1967626492090138453476072975892512),(1300,102815008776282),(1301,12550799526),(1302,135254359924886),(1303,12886392895),(1304,1933499),(1305,132504104698040),(1306,2580791),(1307,139104731513051),(1308,137455464095951),(1309,3416411),(1310,2842967),(1311,1135013220848730224),(1312,2744607),(1313,2292184655900149302366533903925265),(1314,138555109933185),(1315,136355549806721),(1316,135256105345193),(1317,1121520015226888345),(1318,1139543209829310624),(1319,20771641892937597693625762141839040574),(1320,217903743633626957657296543758),(1321,16108011631),(1322,14362591327),(1323,127005875323022),(1324,1035941174596984862),(1325,8929260079443331440723),(1326,1134992872366907451),(1327,9187528000680835801118),(1328,122060220588182),(1329,1035945575864721494),(1330,12013764757),(1331,9150670557827942449320),(1332,106115154387086),(1333,8486340030308973068315),(1334,316945898985363879305039495182),(1335,869297544702034088),(1336,1116994424628682904),(1337,3039547),(1338,8191070527389791625366),(1339,8191322730068637335705),(1340,309520072064607570598071566368),(1341,708129208743646474496123330585),(1342,3039543),(1343,9298010295746184970396),(1344,316949224121852815167011143736),(1345,122059683381329),(1346,1126002723596443802),(1347,37783396497499936803749944),(1348,2596309380213084992759750101041178),(1349,3099395317538511470598),(1350,1918659564040838266886),(1351,13872496542762679066649),(1352,9298275992726473170974),(1353,135797337145398),(1354,284744949599716521441556217878),(1355,4990044729486551506062854341451798),(1356,1116998270905163831),(1357,37781330205425513064038426),(1358,623994624701744423106663227548),(1359,76171218835662161023672476),(1360,1112502365711941710),(1361,3121467),(1362,74961665682618988334882871),(1363,8892393616199191494800),(1364,13023977843318680387640),(1365,8486484127351483146333),(1366,9529810983),(1367,1139548159443116093),(1368,18136064262251954405949466),(1369,139104395952309),(1370,135252212441174),(1371,16577388630),(1372,136351656190009),(1373,136352327213111),(1374,87418758504529),(1375,1695903),(1376,96718788228419618215272465),(1377,11843088949288446083094),(1378,9298023808193931870364),(1379,12684992654),(1380,11409891470),(1381,11585073225236054728730),(1382,76171513983568989845381297),(1383,37782990570027480871485482),(1384,16577683610),(1385,9298248997517256466510),(1386,711652309847171095),(1387,13960339615),(1388,8302034753246813479069),(1389,9298280544713001730264),(1390,113643749955257344492765209),(1391,76171514222288910711308504),(1392,9187586552975295127721),(1393,132506252460239),(1394,13892837471),(1395,106115020226720),(1396,869295895300432032),(1397,138555110105277),(1398,14631419999),(1399,74960522106096258303393944),(1400,14362984543),(1401,106115221528736),(1402,8043744272225300602907),(1403,106389641527148872540094481),(1404,986376289995956366),(1405,1121531563521802409),(1406,316941969865886791146456473629),(1407,316941969865886777400950497302),(1408,86441406115155582617075737),(1409,16308986039),(1410,1121530463808970936),(1411,2535533952831065964220534805897230),(1412,16510673079),(1413,309521584070634995852476137528),(1414,316945898985499019732876509210),(1415,37782990583552574948458558),(1416,27506161805062804009533446),(1417,792320313167227029267520159773),(1418,232749654376493142173167042574),(1419,13873055053439984148568),(1420,8228067599425534058550),(1421,1139543212379611305),(1422,16175079631),(1423,1121528813870252208),(1424,8486466127797655748697),(1425,10551947470165694996502),(1426,869298094524833945),(1427,1126034609567867050),(1428,2596388616234354967852985130106902),(1429,517290344743221007296269163893674205675577),(1430,86441664356061815668711446),(1431,37782990570027480871469088),(1432,5829873772406635765784),(1433,1139547611231781084),(1434,127008023109782),(1435,12765709902292852490266),(1436,104879037654952797627154464),(1437,316941969902793790644325449754),(1438,2878034390303264292870),(1439,8191070525190499868814),(1440,12654745688531666354198),(1441,26296202859679909463449626),(1442,13577312604388730871887),(1443,12987052816778052313120),(1445,1121523862846480534),(1446,86441553801710807428620317),(1447,1873567821113049150),(1448,2596457947526274290473322548559901),(1449,1842020078430904330),(1450,1139516820946133145),(1451,16779157677),(1453,9187568552321285021865),(1454,38689684934735153613586458),(1455,316945898985363892500789870614),(1456,2596448044005849295427189585887257),(1457,1012721393541556220450100592650),(1458,1085481872358973600),(1459,1013416031648415897),(1460,12654745687981574897686),(1461,21269615559050743809752956564605714446),(1462,1121520017039089872),(1463,1842040971433844776),(1464,13208413754460270772294),(1465,1004403333560189070),(1466,240188176162233725026115518486),(1467,9187586561773535568039),(1468,136904701575337),(1469,127006009647273),(1470,1126036812349235381),(1471,124527956179568035739041872),(1472,1121530463808970968),(1473,131957033582759),(1474,7707932217884106608949100592988220),(1475,12765561280205473407007),(1476,1135044561695850739),(1477,7464233779847732961745848897241160),(1478,299616552193190518950048956448),(1479,8855446076609973706895),(1480,106114683740217),(1481,132506990280809),(1482,11622025295916583059516),(1483,86441110967250403264249873),(1484,1121530462130938039),(1485,14430109903),(1486,16309387434),(1487,26297235985448724523532298),(1489,106114483200145),(1490,623996741391871429627018461242),(1491,459421589025406982),(1492,8892344075504718160017),(1493,36574064750412851428327456),(1494,2596448042192239105997169574150176),(1495,186368428949510),(1496,135255501365287),(1497,86441553801714655652192281),(1499,316945898985363879305039527958),(1500,106114684551229),(1501,2231263150686837168277648312582161),(1502,1135020364117434471),(1503,130870942632534542473691168),(1504,846824135148410040490903928854),(1505,8486430102296889712670),(1506,316941969865850748603931533326),(1507,106115489857593),(1508,4058720581118111186975),(1509,63145348290971402350547985950191345693),(1510,940873120095320660024565923891),(1512,2048109),(1513,16913481968),(1514,1108007568621101079),(1515,12618009843415447429145),(1516,27506272508047443628711954),(1517,56995782387944506950645346761475293216),(1518,7707632599820903830486333428211784),(1519,111829918476953286232129607),(1520,36890296136774840969610997560957460502),(1521,63309148763544511809482625546113433614),(1523,37783101318056363772248104),(1524,56831271429370115420857680558029373471),(1525,30830486416546749686562822),(1526,132506721845421),(1527,12765709898993713274909),(1528,1121528813870096557),(1529,9335178537559559864540),(1530,1108004270018650265),(1531,96717644530288698296041497),(1532,15089792453708613804042),(1533,1085473625686147217),(1534,138555110088935),(1535,127008559800489),(1536,100949364644907249755070534),(1537,8296332505088704225037623687831570),(1538,916177787583101432530488442964),(1539,6775141881294514705235927282319430),(1540,115154907121677145612156960),(1541,2596457949339663019897467078934560),(1542,1819510327235371014),(1543,38689684934735703973380122),(1544,124524082079557739037982752),(1545,1845914700889494800027447644577810),(1546,9335178535360200933549),(1547,137455262818526),(1548,940873120095347681622732800057),(1549,16309354727),(1550,63144820480378256494233441151901745212),(1551,16913399995),(1552,111225787599531549473382477),(1553,65288783471745004876275848),(1554,29232854131204595775171693578415912469214028824608),(1555,1085473625417687185),(1556,234211372765085706),(1557,55497500121836570693486735591016562758),(1558,1121502422705299632),(1560,309517654397566396361548759069),(1561,9076888057641786720406),(1562,1121531563521540185),(1563,1121531563520761913),(1564,137455665471710),(1565,12618090908207934595091),(1566,1121502421899804825),(1567,9298280542513911357656),(1568,16980345005),(1569,9187586561773535764633),(1570,792320315380849830561017430048),(1571,11806479192865622065184),(1572,76473745650164369345388712),(1573,1765467132310904838),(1574,75566792796825545340256426),(1575,3320756248072293531654),(1576,127008090284239),(1577,316947713149072761414828572734),(1578,623997044508990743350416441504),(1579,139102986281117),(1580,1121523315305275561),(1581,134706416238771),(1582,16510599355),(1583,309514329630174497402702397472),(1584,14314966168713455632424),(1585,1845914700889494800027449255190534),(1586,1139548161054310509),(1587,86441664338046867269173273),(1588,139104932995265),(1589,106115422945453),(1590,76473745663680668939780273),(1591,1080987064529297504),(1593,14020088512500852293692),(1594,2596448045819348736855267885908000),(1595,1842034374364004401),(1596,10551929453568162258958),(1597,1139516820946133137),(1598,1121502422705299616),(1599,1085495067505270953),(1600,86441553801713007995387935),(1601,1135043461982462112),(1602,1067459226371465376),(1603,869298093987979421),(1604,1427416492866838577285530810354717527284105248),(1605,34156139369260888915304480),(1606,5821668117791996939387748397580320),(1607,1121523315305160857),(1608,12618090910408166268950),(1609,12618090910408166268998),(1610,2535600816705830098665558319235104),(1611,16913400027),(1612,9335174032858675609781),(1613,232749654376493142173167067150),(1614,7140022271285145518106149774426129),(1615,2332704912893443004169322554933273),(1616,136905708413159),(1617,9187586561773535764649),(1619,76171514222288910174060724),(1620,16510771422),(1623,8191178615430451503246),(1624,62478746394127924395127306217507848288),(1625,1116992773347090489),(1626,137451504287898),(1627,106114013339790),(1628,114852675792881974466011165),(1629,11811512335),(1630,1842004685268148230),(1631,96718677800160054565314592),(1632,940931148534558564588705980448),(1633,1824007878944710662),(1634,96718788228419618550841369),(1635,1126002723327918234),(1636,316941969865886788397945847837),(1637,137451571470490),(1638,132502762373262),(1639,9335178535359059763379),(1640,106390084312058685821747280),(1641,2878034390303264333830),(1642,139104597450972),(1643,9076883573835046453419),(1644,138555110080629),(1645,2596388618048186549767876863672352),(1646,2023594),(1647,869291496448458905),(1648,106114214731921),(1649,1139516820744831129),(1650,106115020071065),(1651,869295895300276381),(1652,113811265994897),(1653,128108541165735),(1654,869295894964723857),(1655,127006546411689),(1656,711654512695975969),(1657,1548461),(1658,11409670183),(1659,16510599387),(1660,1126035163081818294),(1661,1126035163216502965),(1662,127005942538390),(1663,1094495120404201654),(1664,139104530186455),(1665,16980558046),(1666,111829918476942290041921591),(1667,11437499272096421175334),(1668,14630510679),(1669,1139548161390330099),(1670,16980582643),(1672,111225898279992691517685777),(1673,12617969311018801094687),(1674,1008923974476701785),(1675,7600896314770914394139),(1676,8855274911783164182555),(1677,871548477895258300936769241117),(1678,16779190445),(1679,26296202859679909463449614),(1680,16712106227),(1681,12214329375),(1682,102816418193576),(1683,12483739711),(1684,981886985562701887),(1686,106115288473654),(1687,187),(1688,58),(1689,12215107647),(1690,12886196287),(1692,9113556364152797864000),(1694,8486466149785069477952),(1695,1126002723596443818),(1696,12416532649),(1697,626473226671194738295756398762),(1698,1139547061341700269),(1699,139104999547050),(1700,16980590765),(1701,2072749),(1702,1126002722790916238),(1703,12550873257),(1704,1080977169931051089),(1705,1135026963334570077),(1706,1013397337601654926),(1707,15906078861),(1708,9187586561771723751605),(1709,9150287705671201398812),(1710,1117025214175510701),(1711,9150566928848098377817),(1712,299615645461932319828600889361),(1714,14429905055),(1715,316950432567998533785643909146),(1716,8265123232005697019962),(1717,14429708342),(1718,139104396050608),(1719,126456253825191),(1720,1035929631336038570),(1721,10671480848),(1724,309521584070549423607439925273),(1725,869297544769216672),(1726,27506272503543844001349638),(1727,137451504345269),(1729,10603716663),(1730,8458383849100293082554081240383548),(1731,869298093652443279),(1732,1121502421899878560),(1733,1013431976714305625),(1734,75264709168105197135134887),(1735,5111783787408652625982233968566452),(1736,13577348635934797389872),(1737,1139516821147680944),(1738,1121523865061089449),(1739,1139548161054744764),(1740,999920078253678749),(1741,9335178535359059763357),(1742,9298140884736309698590),(1743,136905708331177),(1744,122059751022737),(1745,123709957988497),(1746,15101190289),(1747,33249039131126704749543449),(1748,8302034751047790502047),(1749,9150422813659485626426),(1750,136349643120727),(1751,74357866968202067710476454),(1752,9150404799260976144438),(1753,131955422388367),(1754,8265069165717538734161),(1755,1121523865061171383),(1756,15101321246),(1757,103915929870504),(1758,869295344739156113),(1759,14698545359),(1760,1117015863091470423),(1761,106115154387104),(1762,16510574799),(1763,927838291671367824),(1764,1117015867252736089),(1766,7896134288640320413774),(1767,9076901567341157327014),(1768,122058072834134),(1770,123708011454494),(1771,1117024664486863016),(1772,74356833941526189824000152),(1773,15637749902),(1774,137455665569970),(1775,106115490054324),(1776,137455262687410),(1777,74357498204473872100819033),(1778,842273747646120104),(1779,74355837817346209910947990),(1780,1302606),(1781,76171551016686865574215773),(1782,2711851),(1783,36574286196931022201487422),(1784,8855364996965891448886),(1785,65288783476248604570755208),(1786,100615985487958),(1787,14430101646),(1788,309520072064607570597802934301),(1789,8929151952371149840465),(1790,9187577558970179969174),(1791,1892535),(1792,1139516820879220912),(1793,9334921796642242134184),(1794,9298086833846011830353),(1795,7600761199081552486428),(1796,9298194954321929101383),(1797,869298094457921712),(1798,7121289989798959087784),(1799,9298249016208954138736),(1800,3288653839),(1801,27381350499),(1802,9150566931049000927325),(1803,106115490054313),(1804,16711999671),(1805,9187577558970179969191),(1806,105563787214912),(1807,11812577422),(1808,74357977900869188679295126),(1809,7084252339176946802713),(1810,9150693078025169600678),(1811,326707296871398527473035975797028770267168),(1812,87420838723600),(1813,111230399353105620941996112),(1814,79172421165135),(1817,136902151209129),(1818,114852565094406981989916701),(1819,9335169527060293451956),(1820,137455665397975),(1821,7626800101776549144912080545464376),(1822,137453652009114),(1823,15089576277628300705802),(1826,132502560956561),(1827,279803768429039432424491483185),(1828,1139544861982597307),(1829,15839223978),(1830,103367622207080622914215958),(1831,128104514527398),(1832,1121520016837296279),(1833,1135044561158414506),(1834,1108012514275680434),(1835,326709292092700049694567985593163018797088),(1836,135255433863337),(1837,340323245610875128658046317030121193062460),(1838,136355549864151),(1839,465548319347143900616834838006462205378582),(1840,16309248215),(1841,137455262687439),(1842,9298280542513239957673),(1843,62476251402708055010567876863376916520),(1844,1013416030842986649),(1845,138005421367527),(1846,11437499272096421175318),(1847,316945898874759999148809240590),(1848,11843372711803125203004),(1849,1004403333560213654),(1850,1004415972641783886),(1851,981870484633411611),(1852,708167594684214036332414230542),(1853,1139516821281865896),(1854,139101174472872),(1855,1008885483583037465),(1856,1139547611231748280),(1857,1121502422503882920),(1858,136902151184556),(1859,299614738546193168075422416928),(1860,11811512359),(1861,123159933321309),(1862,85771571437601),(1863,702645114417979425),(1864,299614738546193165876399161376),(1865,711654509138894875),(1866,6862891406993494630427),(1867,7896044219949998620695),(1868,1139516820879220896),(1869,15643401986588910796859),(1870,11437373169657520111647),(1871,86441664356074460052430873),(1872,85768416796697),(1873,139103187722413),(1874,96718788228420168440864793),(1875,1819518574713471015),(1876,1121502422369714342),(1877,1121523315305357481),(1878,1040454121818611890),(1879,623989487689357258621719888020),(1880,10603733055),(1881,16376553703),(1882,106115489857681),(1883,869298093786661009),(1884,13577312602188029632529),(1885,1013416029702013070),(1886,132506051010705),(1887,1824026575072108616),(1888,1837537373954220104),(1889,1324114368224616471),(1890,1842038771873669164),(1891,16510673001),(1892,120410483580943),(1893,999887088878043281),(1894,869295894964731965),(1895,106390084321065885076029457),(1896,1751932692720738310),(1897,9187586568371209437337),(1898,7896044218846057586715),(1899,137455464046799),(1900,12765583798204147130397),(1901,9298010295746184839310),(1902,8855401009271846862937),(1903,1751930493697449994),(1904,55616786528941771532173456),(1907,16711999657),(1908,27381252195),(1909,720663361889615895),(1910,139104395952245),(1911,1139547611231649980),(1913,11843327642267988451354),(1914,8855446083756799164558),(1915,1013416031648391321),(1916,1107989424464371878),(1917,15975398314778928013338),(1918,869291496448450713),(1919,13872496542763753201720),(1920,316946805126326268065634009105),(1921,2596420805395976121337891369779229),(1922,1990826),(1923,17833574498879822037737478),(1924,1121502422705283232),(1925,26106183779),(1926,1000367381845531651190460612648),(1927,139104395854000),(1928,1139543211976818833),(1929,7896026205551489368087),(1930,1013410532143865998),(1931,74357866968202067710476457),(1932,560838512401995935273230198756686181105696),(1933,13651113095329869389874),(1934,104576695600647841765384221),(1935,1004416526021509136),(1936,792320313167227027617246085137),(1937,96718788228417418722279441),(1938,14314966166514163875880),(1939,1004388484850630684),(1940,1135029709966098510),(1942,7084234324780115484736),(1943,8043708210992957235217),(1944,479159448337125967234458777065634606596128),(1945,75264709168096399968370840),(1946,41875590804629674057009224122425344062),(1947,95119165497486),(1948,102815948218510),(1949,100616656527502),(1950,9335174032858675585177),(1951,174242850716089027976749459371851147116575),(1952,1139541007517220880),(1953,2596420804489170945546541353656342),(1954,21269879237803836386031532947890495513),(1955,12654858277971051143182),(1956,139104395591761),(1957,9150404794861318774800),(1958,9298140877039728304144),(1959,8855419025868774957083),(1960,54104153289685165297590298),(1961,8929264565456276480169),(1962,9187586566722344911032),(1963,8043744286519219970071),(1964,129660651740331165289259022),(1965,2596420805395976121336242303664154),(1966,6863008500583537827867),(1967,9187564038827596390553),(1968,614091408094853985888435126455),(1970,76472675473257231524511897),(1972,118477903405421912725274630),(1973,316947410733078338533331492890),(1974,122601586933790),(1975,15503974566),(1976,1826986),(1977,1004402778501988382),(1978,73148240181321486027882666),(1979,135256306770143),(1980,16376553695),(1981,9187586567820849619097),(1982,9150512902143969075257),(1983,111829881506892948957519927),(1984,6789122479188201341017),(1985,9187586567821923385525),(1986,16510672935),(1987,284752506234715910802440798214),(1988,130304208887976),(1989,98967926169768),(1990,6862891410292029530143),(1992,10551974491763392094230),(1993,138554572284001),(1994,708177872841491411418101317646),(1995,869297544567718041),(1996,9076626847212990881945),(1997,1085473625417654417),(1998,7600770206280807202849),(1999,869298093987963033),(2001,864774697848676383),(2002,711652310518341665),(2003,136904701632681),(2005,711654513232846881),(2006,9150512885652569923662),(2007,9150566947541339070491),(2008,9150422813660022513722),(2009,58491062362195244701993486051009331232),(2010,9335174032858675601589),(2011,85772108308513),(2012,1004404977257005114),(2013,9298275989428407902297),(2014,9150589446846235230297),(2015,389317259151364486271167869979800128192543),(2017,9298086840441269624910),(2018,9298140900131283918875),(2019,9298239962829606887517),(2020,1121502421430018193),(2021,9298122867041077305433),(2023,711652313672720417),(2024,8486186877131357364311),(2025,76170370100764090078830625),(2026,74357866981713966171349158),(2028,302205138196605095649664145224289996759062),(2029,1085473625686122641),(2030,284753715345052498618726211606),(2032,127008492708023),(2033,2596428236965331441346726110674976),(2034,869295345544593565),(2039,4868288392392359952433016650530848),(2040,139104933036275),(2043,139104932913374),(2044,326706633271481495675780095796219136688160),(2045,139103724880055),(2046,136904701624539),(2047,136355549864119),(2048,79171347030047),(2049,8043618117555973234715),(2050,8043618171433854951451),(2051,708167594684214036332414230550),(2052,79172421296209),(2053,76169927396920719559073873),(2055,76171476923427309207920729),(2056,8855401009271242760281),(2057,8855139796093801996316),(2058,7896044216647773003834),(2059,7895909108658951888924),(2060,8265105217604838694970),(2061,5030631862444568640828699149271096),(2062,34714522342964818670343745994216316356666774503486),(2063,15101321294),(2064,13892706334),(2065,118208171532312),(2066,100615985487896),(2067,14698537102),(2068,16779231327),(2069,1860057022230937659),(2070,118209782145054),(2071,6862873421734660751393),(2072,9335065933273680773328),(2073,708130115437997659825648148505),(2074,869297544702107808),(2076,9150548933144977547322),(2078,2535600816706641886025133786103837),(2079,9297861642867312123931),(2082,5829873772406635765791),(2083,869296445190471852),(2085,86441664356061265778647062),(2086,6937153602757642903437406078885910),(2087,12323366350190788861966),(2088,36224627257983026182578772312353660942),(2089,100949475365900790123339790),(2090,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404676,get4 s2404676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c4b58801104d 0x8c13ec2cb174a 0x8542d9402394a6 0xf960208e1e8673) (w 0x2e32011c1370045 0x187c2c4849b084e 0x231442988c3106a 0x6ac78b47139192)) (q (w 0x215c24d8dee93b7 0x8fc1ce4b4999b2 0x2f9c5954b5986c2 0xb7c24e84951657) (w 0x217c79a861f05ce 0x204c5a488191246 0x13b44b586e70b12 0x644389801b1d36))) (q (q (w 0xb7e0a88199032a 0x245424ac4d90769 0x3714495891f128e 0x64416f893f0b9a) (w 0xaf41d142df8332 0x8c16f82bd873e 0xb7e101865112f6 0xb7a24ec49b10ad)) (q (w 0x1734475427d84fa 0x249a13ec8ed04fa 0x6c0cc81911692 0xaf449788cd126a) (w 0xaf41658826857b 0x23342e6902b1002 0x25ec13e8935125e 0x8e47881370046)))) (q (q (q (w 0xc6213ec2f11ea5 0xb7e19e82bd81c2 0x13b643281531101 0x226c435903d1125) (w 0x19445844713913e 0x11e2011c0230406 0xbac67348198902 0x248e2708e34904f)) (q (w 0x2a760d582f11539 0x10dc02b85ad044d 0x6340c48f610bfa 0x2d2632886bf049a) (w 0x23c4477892311e5 0x2f8c43988e71176 0x27ac0d1809500aa 0x1c4417580410fda))) (q (q (w 0x17142d681af044e 0x54432886bf0d02 0x2a745338b4906de 0x8c101897b049a) (w 0x227452c8712971b 0x2e865de892e8e27 0x1d4451d901d0eb6 0x1c4c0998a6d0e2e)) (q (w 0x27ac197809517c6 0xbac70582e90082 0x16b40d782270e22 0x2e340cf86811aba) (w 0x299c2dc8b4906de 0x8c35f824d153a 0x5444bd82030ca2 0x1c4e17889da85d3))))) (q (q (q (q (w 0xba42e28fe5035d 0x19444bd871314ce 0xba6011824d0406 0x299c1748c850571) (w 0x80c328897b0e26 0x2c2409b8023049a 0x322a011c2030ca2 0x9141bd42038b12)) (q (w 0xba6011877f14de 0xdf41268d451c19 0xba609b82e886f7 0x2cc443581671061) (w 0x15c77a437da08a 0x6240c28dc91fde 0x1d6e1748151031a 0x8b41cb8c651b21))) (q (q (w 0x6343ad88e8872f 0x231c2e688c48eb7 0x27ae664891492f7 0x29be49085cd123d) (w 0xe8a3adca530eb5 0x28443ad8e99141e 0x7a418b475b8046 0x1dfc0d74b31865e)) (q (w 0x1d6c17882eb0046 0x16c4463475b826e 0x20b404f8be08b63 0x103c6a8883d1062) (w 0x26244e1897515ee 0x27c7ec8d509693 0x248444c886312ea 0x10c3704b8d9216)))) (q (q (q (w 0x4c405680a709ca 0x121c0708f91193a 0x232c441889d1092 0x8e42854ba5921e) (w 0x223a5dac5690b16 0x29444f14bbd9f7e 0x5445de83af0a2a 0x29467fc890693c7)) (q (w 0x278c28a841910bd 0x1042858a51177a 0x29a438e878b19d2 0x5440d789890376) (w 0x278e0d1824b1b92 0x26244f1871d0ad1 0x68c125839d06be 0x1d6c3bf87bb02a2))) (q (q (w 0xe5a4f1c02305d2 0x247c4928def0c3a 0x1b9c6e481511692 0x37240a88b8d0d6e) (w 0x278c63d8365073a 0xba43ad87bb0cea 0x134c3ae49e38046 0x278e52989e294a3)) (q (w 0x23c4475801b0471 0x278c16588bb11da 0x25d24f1c2e91b92 0x29a40d74b49a012) (w 0x16541ce804106be 0x37bc30e8397120e 0x2d244928895123e 0xbcc33a875b0702)))))) (q (q (q (q (q (w 0x270c2d886b70dce 0x8c3bf87bb1312 0xba40a889e30336 0x103c7648d508b63) (w 0x22644ba8e270262 0x1c742d889211a32 0x1eec0c8875b1312 0xba40a889e30336)) (q (w 0x27ae52d89ea8b63 0x1044f5843b06d9 0x2bdc3e089810262 0x247c43e8a6b1086) (w 0x24fc2e68909112e 0x1d6c2d888ed12f6 0x278c0cd87bb0322 0x3a1a1b6c2e902a2))) (q (q (w 0x242441e84271716 0x2e9424884970912 0x1b9c4c489c30e3a 0x10842f745b18d6e) (w 0x1b544a48a1b1c22 0x240218467014e 0x12342428b2d0843 0x225442089450b2a)) (q (w 0x241c48f892510f6 0x1c740a885b11186 0x1b9c41287cd1312 0x122449045958d6e) (w 0x24b22d8c9331216 0x16542e689090fbe 0x6443dd836d0b62 0x1a1c1c089e30336)))) (q (q (q (w 0xdb6011875b05d2 0x29b2096c12d1c99 0x226a2cac8891d2e 0xb0404a8a6d1cbe) (w 0x7a42ca831704ba 0x6ec53482230082 0xe5c1ce832f1cfa 0x142c4b282cb0c3a)) (q (w 0x25443738bb50b16 0x1adc38e879b0dd6 0x5444c4876f104a 0xb060cf81990cea) (w 0x24542cac4f50eb9 0x27c4430809f1c9a 0x24ac44b850b0e32 0xb0449f85cd125a))) (q (q (w 0xb060cf819902a2 0xc41ce832f0215 0x26c04b80c7072e 0xb9c30e870d0fc6) (w 0x40ac5db82cb0516 0x3b5411c8def0b9a 0x22fc43b883d10b6 0xb0448789091122)) (q (w 0x67c0cc867502a2 0x165448b40c78342 0x27c44c48e4d127e 0x218c38c871d013e) (w 0x242c49885691132 0x6640a880c71266 0x1d6c17487bb033e 0x4c2063c36d0046))))) (q (q (q (q (w 0x1f343738bb70842 0x209435b80e10e3a 0x2134427882d1312 0x2c8424785cd0b12) (w 0x42e00d848d090a 0x24b42c585cd0e3d 0x29a41cb8e028517 0x4c432f80410c3a)) (q (w 0x1c744a886e70196 0x262441286b7176e 0x1624448885b1daa 0xa2c590810b0b9a) (w 0x32e81c801b02a2 0x31c0658edd1265 0xdb40cc819f0342 0xba4011877f0cea))) (q (q (w 0x406446540c78eb6 0x31e09b80c68197 0x6ba085c2450745 0x8c4ff828b9d32) (w 0x6ba063c0c71b86 0x92c72b42c19b86 0x39dc44942e7845a 0x194468142e99d26)) (q (w 0x21f2063c023018e 0x1eba1b6c897165a 0xdec17881bb0646 0x3514700872b035e) (w 0x31e01180c7049a 0x38da1bdc4f50991 0x3ada1cbc4fb06ca 0x3fec063442186c6)))) (q (q (q (w 0x58c57b40238046 0xb0c10c8326818f 0x86430043279bca 0x24cc2e6892c8a17) (w 0x16561ae81ae8b17 0x215a2d8c1bb035d 0x222a38fc8cf05ca 0x20da3adcfa31f4a)) (q (w 0x5e46b947df82ea 0x5dc42b4907919e 0x5324f5c8cf13c7 0x296e0a880b5120e) (w 0x1c92535c051167d 0x233a57bc4d91812 0x136c3cc4b3f8046 0x23ac55e895e9693))) (q (q (w 0x1ef255ec8570e3e 0x23ac41c85890476 0x1acc55e80b514d6 0x23923dec37906ea) (w 0x2e366b28abd8912 0x1ef44f5ca5b13d5 0x2cfc1bc8375171a 0x23da1bac8ed0046)) (q (w 0x21523dec8bd1e86 0x8046c847df8fbe 0x1ddc63b86e3103e 0x37bc17182dd08b6) (w 0x108c4b587e30472 0x296e7488973083e 0x2cfe24484b311c9 0x14c401188cf14b6))))))) (q (q (q (q (q (q (w 0x177a1bac37511d6 0x1f043dc876912a2 0x17842ee8bac8bbf 0xdd22efc5df0a82) (w 0x177c2f3437594a6 0x23440b2888e8bbf 0x23640b288968bcf 0x233c0b2888c94b7)) (q (w 0xdd44f5c9eb171b 0x2f525d2c8ed0046 0x19cc4d24bad8902 0x23c24d2c61b0c2e) (w 0xebc47f4ba5974a 0x9dc33f8cb4976b 0x11b45da892a84ef 0xb8c790467f9922))) (q (q (w 0x187c19b8af6976b 0x233c45d88ef11e6 0x8c69788e50912 0x2ef633a87ae95ef) (w 0x14c42598ba515ee 0x2f3e1728adc95ef 0x1cac325867b1711 0x88a57bcaf717c3)) (q (w 0x2f961248be38376 0x309257bcaf711cd 0x302a604c96b0ebe 0x174445e4c258c3e) (w 0x63c06c4c2f918a 0x31c634084d098cb 0xa546674af795ee 0x322e69e88d0990b)))) (q (q (q (w 0x23cc47284451acd 0x2af406f88e711de 0x2af657b85310966 0xd0c27584891849) (w 0x23bc47988cf11ca 0x2af407d88730966 0x3ee57b85310046 0x302c259c4d30991)) (q (w 0x23cc46783370c3e 0x2cfc34088bb11de 0x14c401180fb157a 0x2af6797883e81f7) (w 0x2f845d28bbd01f5 0x5e40bb882c81f7 0x2cfe0b8887295ef 0x3ee07d802313d5))) (q (q (w 0x34924f5c4491f0d 0x2f86114822b03b6 0x327626484f701fd 0x1466446851911c5) (w 0x239a652cd0911c9 0x11d2289c88d0a26 0x28e43ac4cab8946 0x144c3408a550ca2)) (q (w 0x32b65788a55957e 0x118455a8a550a31 0x22f252accad0ca2 0x32b6447887505be) (w 0x2b2a5bdcb7b1ea5 0x1a042644a7394e6 0x101266cc505199f 0x33642894ce78a0a))))) (q (q (q (q (w 0x343e321847499d3 0x146268ccad51e25 0x128c4784d2b99ce 0x34ee28284749a6f) (w 0x13d428c842d192d 0x14666958ce90eb2 0x39b2674c253035d 0x14642894d2b92da)) (q (w 0x146666c8aec8a27 0x279a66cca551149 0x21cc30f834302d2 0x120435a88ef11e6) (w 0x279e3ac84f709ea 0x20aa6a2c6812051 0x2f4c2db8b650436 0x11cc4f3814d119e))) (q (q (w 0x351435c86490c9a 0x141427a8d3705b2 0x129442b85530a26 0x146466c8aed0eb2) (w 0x1d642828da888e7 0xb54452482b8a26 0x1d64282855893cf 0x1ab48114b6588e6)) (q (w 0x22ec43988a5012a 0x11dc47784d11452 0x233c2898a550a0a 0x1ab634084b51056) (w 0x13dc35686491711 0x11cc340875916ca 0x1d6428290308d5b 0x29aa239c4730d5a)))) (q (q (q (w 0x11cc57646ad816e 0x20ae247885888e7 0x144a239c47315e1 0x339c2394a2995ca) (w 0x2b9633b84c888e7 0x2a325b2c20f007d 0x2db45784cd9836a 0x1d642a98d3a96db)) (q (w 0x190c5784d3b95e2 0x11cc5b684731a76 0x2bc25b6cce70eb2 0x14145b6855f0946) (w 0x3292673c75908e6 0x14145b6855f0946 0x339a239c75908e6 0x37e2239c4731b7e))) (q (q (w 0x6c468346b58d6a 0x32960c3855a96db 0x9e64d48ae904f1 0xe8c1d08a7114fd) (w 0x190c65587589353 0x33fc5784a718a0a 0x5a435a4a7f94aa 0x23cc47788730c3e)) (q (w 0x29546598a7f11e2 0x215c57684f709a6 0x9345e946b58eb2 0x13dc35a88cf1352) (w 0x155452a8aed0d02 0x2bc22aac75908e6 0x146628c855514e2 0x144c28280fd15d9)))))) (q (q (q (q (q (w 0x146651485190d06 0x11da2aacc971a11 0x1d6428284a5016e 0x24a289c5190a26) (w 0x35c06d82998532 0x1ad62898af08a33 0x10b42aa851311c9 0x11ce23987590d6a)) (q (w 0x1d64282837b15d9 0x11ce51484730cea 0x24d2282ca991145 0x2472289c6c90d82) (w 0x1b0c4994555a07e 0x55c41746b58d82 0x12441f475982c2 0x1ef42398f4314da))) (q (q (w 0x3bc26047bd88e6 0x1244254a2988e6 0x2c8c3d28a2894ab 0x217c73f889494e3) (w 0x179c47c4a7f9f9e 0x2ba60b288d48bcf 0x2bb641f817911a9 0x224a578c01b1889)) (q (w 0x1da46234ae995d2 0x21540a9888a988b 0x5744264ce790e2 0x34ee17f87d49a13) (w 0x233a6a2c2d9152d 0x3d4472d4d6382ba 0x250a6b3c4730036 0x250e2398ea5013a)))) (q (q (q (w 0x2bdc42f81731081 0x35d612c8d8895ef 0x25cc5e48a071831 0x244a60cc473169e) (w 0x1d1c5cb4ae995d2 0x2e123a3c4730836 0x174446c4b858596 0x174448a4d7791a2)) (q (w 0x274418d4d8191ee 0x36526d4c0ef1452 0x3946b34dbf8b46 0x1d444f64d67867a) (w 0x36226e5c71713db 0x24ea570c30515c2 0x55c68445138a26 0x374e1228d889a13))) (q (q (w 0x379647b8419122d 0x2e1a085c3030215 0x2ce623981651672 0x25ca6fcc5891d71) (w 0x383623989131abe 0x32ea713c64919f1 0x8a265dc31b045a 0x106444c4e2f849e)) (q (w 0x5c443c4e31911e 0x1f7c46b4e3591aa 0x1b2448b47df95ee 0x1b2c4784af79236) (w 0x55441c4e3791d2 0x1b2420e88489c83 0x54475a8a7e9c87 0x396e0ca8eb49caf))))) (q (q (q (q (w 0x36224c5c98b11b5 0x1474655425784ae 0x19245c484fd1957 0x39f634e85ae9cbf) (w 0x19ec32486111cbe 0x21cc0b488569cbf 0x213c0b4886a9cff 0x144a673cce71a12)) (q (w 0x38c63345138d6a 0x219c441889d116a 0x2fbc4474d0988e6 0x14ac3564e9190ea) (w 0x29de2958a768d5b 0x23a275bcddb0b55 0x5845cb4ec9971a 0x3e4c63789269dbb))) (q (q (w 0x3b8e05286e098df 0x3b96435816d1061 0x3bc649281651139 0x20ca586c4731619) (w 0x290e44388b11486 0x31b212cc25919d1 0x1d647724c6d83b6 0x2b4e56989008eb3)) (q (w 0x248e4918aa31329 0x3b9618c8aa318e5 0x11cc1fb83e916d5 0x4c41f8853e96d7) (w 0x1eac3d189810f6a 0x2dae2398b6b0986 0x31d277ac1b10449 0x9745444c7588e6)))) (q (q (q (w 0x70467e82c90596 0x4be239812e8593 0x11a2099c4730265 0x11cc2a0446988e6) (w 0x14f6239853c8a83 0x4d2098c4730261 0x11cc4c7413588e6 0x130e23984c2931f)) (q (w 0x12fa260c4730981 0x11cc29f44bf88e6 0x14ee239853a8a7f 0x11ba236c47308d9) (w 0x11cc235446f88e6 0x131623984c488d7 0xff24ccc4731331 0x11cc1ff43fd88e6))) (q (q (w 0xfee23983fa87ff 0x29b2200c4730801 0x11cc4a74a6d88e6 0x2a262398b14929f) (w 0x289a4b9c47312e5 0x11cc5834a2788e6 0x2c2e2398b0a960f 0x257a58ac4731659)) (q (w 0x11cc5af495f88e6 0x2d7e2398b60965b 0x25c24b5c47312d5 0x11cc527497188e6) (w 0x1dbe239876e949f 0x2d3a412c4731049 0x11cc4c44b4f88e6 0x1ade23986b69313)))))))) (q (q (q (q (q (q (q (w 0x27da5b0c473180d 0x11cc60149f788e6 0x2d762398b5c9807 0x2f2a5dbc473176d) (w 0x11cc6004bcb88e6 0x301e2398c309803 0x40aa615c4731855 0x11cc0084c3188e6)) (q (w 0x2cbe2398b2e8023 0x2b3a4bac47312e9 0x11cc1a24acf88e6 0x314e2398c52868b) (w 0x35824b0c47312c1 0x11cc6d34d6188e6 0x1ba623986e89b4f 0x319a6f7c4731bdd))) (q (q (w 0x11cc4114c6788e6 0x39e62398e789047 0x1ea240ac4731029 0x11cc74f47a988e6) (w 0x2eae2398baa9d3f 0x3a6a743c4731d0d 0x11cc40f4e9b88e6 0x3c0e2398f02903f)) (q (w 0x3d6a789c4731e7d 0x11cc6074f1788e6 0x3c862398fb2981f 0x326a795c4731e89) (w 0x11cc7b54c9b88e6 0x32262398c889e5f 0x414211cc4730471 0x11cc8264f3588e6)))) (q (q (q (w 0x3d16239901a9e7f 0x15a27a8c473200d 0x11cc825456988e6 0x3d6e23990329ea7) (w 0x3cc268dc4731a35 0x11cc5404f3188e6 0x2d462398b509503 0x3092011c4730045)) (q (w 0x11cc07d4c2588e6 0x302e2398c0a81f7 0x2e9233fc4730cfd 0x11cc1ba4ba588e6) (w 0x4b6239812c86eb 0x177a7b0c4731fc5 0x11cc7a145df88e6 0x31e23980c69e87))) (q (q (w 0x30221b6c47306d9 0x11cc66d4c0988e6 0xb9e23982e699b7 0x89a239cf591311) (w 0x168c6514f598082 0x168c1828ca69ec7 0x11b2653cc690356 0x34644434f678f36)) (q (w 0x9d40d748a99152 0x23cc36388ce9a33 0x17f42a586be9ed7 0x199433d8f6b04b2) (w 0x18fc6868d210c66 0x3e3e31981ae9f0f 0x18fc2d786110b8a 0x3d8e31f8f630cf6))))) (q (q (q (q (w 0x3e3e31f8f8f0c21 0x3daa7b1cf871ec5 0x1bca7b1cf631a1a 0x3d8c4774f87809a) (w 0x3e464f9846e9ec7 0x13427c9c67b11dd 0x132427b80ff81fe 0x29040994fa18a36)) (q (w 0x3ea612683a29f4b 0x32820f3c1c303cd 0x17c42d74ca18c82 0x1c5c51d84c09f67) (w 0x1af42a6866c9f7f 0x3f0457181e69f83 0x68454f8371053e 0x28cc1d1818d0332))) (q (q (w 0x79e0f98ca118d2 0x88c0e18d2f153d 0x3a141d181e70332 0x88a0f3cca118d2) (w 0x7bc2fc8ae399d6 0x79e65081e70b8a 0x240c47b84451d21 0x16456348f591ea)) (q (w 0x6840c681af1466 0xb12748c5ff194e 0x93438881e7017e 0x84a7e6c19f031a) (w 0x224445f899513a6 0x3f3e488890510ee 0x3a560978b231d29 0x38241d78bef10f9)))) (q (q (q (w 0x23d6222846111ea 0x3a427ebc64308f9 0xbd47b186451f9a 0x1914655824d03ce) (w 0x79e58e824d03ce 0x128c321851d08e9 0x1247d285149d23 0x24c447f892b1bf6)) (q (w 0x37ee44d8847121a 0x23ca7d2c0490265 0x18dc0d74fcd8d86 0x350e33c8d429fb3) (w 0x124e24984990eed 0x2be224cc29b0615 0x25045784fdf82fa 0x373c3364fe39326))) (q (q (w 0x25040984dcf85de 0x14fa560c0e11582 0x16927f2c41109ae 0x29041ff4fe7847e) (w 0x3fa607081309483 0x2a2a7f5c1db13b5 0x2a2a229c453010a 0x166203cc45d00f2)) (q (w 0x270c29d41d183a2 0x117636584891312 0x4d42ccc9810edd 0x1da44098c1c9fdb) (w 0x6c19b876f12d6 0x281c5a74c1d8d8e 0x3fce0f48c0e9fdf 0x2d9a7fac1850291)))))) (q (q (q (q (q (w 0x3cb446b4b6785e6 0x3fe664888d49e5b 0x161265ac6831969 0x28142364ffb8c8e) (w 0x2b7630f8adca00f 0xb12804c4451619 0x16ba806c6bd05da 0x3e4409a501b8d76)) (q (w 0x1b947c282b4a03b 0x1045f04f858d7a 0x99c0708b4297c3 0x1af42be8d3ca053) (w 0x40ae4f7846c9a7b 0x1a9a818c4450989 0x18dc3369033852e 0x2eea81bc6bd0d76))) (q (q (w 0x2eee35786ab083a 0x6ba81cc9811765 0x1b44476503b98ae 0x29cc68246d1919e) (w 0x40f628d88e694e7 0x239281fc7a50989 0x299406c50418a3a 0x1245208fa4a087)) (q (w 0x6ba520c6af0d56 0x1b42822c3090602 0x1b467b586750f5e 0x2d3269fcd3f1899) (w 0x11aa5a6c0e3207e 0x28c4514f6b93e6 0x2eac424504990aa 0x7ec18d504b906e)))) (q (q (q (w 0x32cc282504d8402 0x2ac61338ab08a0b 0x32ce27d81970ab5 0x1e242358d7d07f9) (w 0x1c6c1d883a913e2 0x1aac0998a410e32 0x2902828c0490d5e 0x6042ad5057813e)) (q (w 0x11d4472505989f6 0x343e68788e4a0b7 0x20e282ec0250da9 0x4186446905f8092) (w 0x36a82bc3af20ad 0x25ac60850638186 0x419622284c09823 0x2302833c44508dd))) (q (q (w 0x3ed2834cf511d2a 0x5744a14fb58c8a 0x41ae37386b69287 0x17ba836c1ef035d) (w 0x1af435b86e71d8e 0x41be7be88d09d8f 0x41c6247809f08d5 0x359a839c23b0bd9)) (q (w 0x7cc7824d6789c2 0x41de0e08f6ea0eb 0x37b61e78ded03d5 0x13140fb802f07aa) (w 0x1e1418e83191452 0x18343fb87f50dd6 0x169c335507981de 0x7bc79b507b852a))))) (q (q (q (q (w 0x41f60ae8b009e6f 0x277283fc79b08dd 0x420635d84fb0332 0x370a3bdc77b169d) (w 0x6bc1b890838332 0x16d635d85b4a10b 0x385a119c2330b81 0x34bc3dd4e1785e2)) (q (w 0x385c193839ca10f 0xc9e63586bd0d76 0xc9a844c05914d1 0x66441343278696) (w 0x213404f8fa4a117 0x5440d0819f105e 0x4d41fa846ea11b 0x3c02848c4c5211f))) (q (q (w 0xd3c72d509382aa 0x2efe5df876ea12b 0x14f23e5ccdf0f95 0x167c2fe4cdf89b2) (w 0x17140f68e4aa12f 0x356614b8d589c97 0x19ba7c1c2ff1f05 0x307a24cc6690932)) (q (w 0x70c1114ea39d46 0x426e213853ea133 0x130a84ec4190a81 0x1440a3509f89b6) (w 0x1f460e787d0a143 0x428e2cf81bd0b01 0x346a852c78b1311 0x6344544aa99552)))) (q (q (q (w 0x42a617e8a32a14f 0x42ae1ab8353035d 0x344c73686591a09 0x27c43d5874b015e) (w 0x42b622287a70fe6 0x1a52857cbbd116d 0xa45454fef9fde 0xd145c3808108a2)) (q (w 0x4c400487851e2e 0x3845db89890e3a 0x42c63748973077e 0x42ce24184870eed) (w 0x3e2a680c51d1a01 0xe841cf90b583b6 0x15045028c90a16f 0x13ac37450b98916))) (q (q (w 0x39484f50bb8d8a 0x8ac56481c2a13f 0xcd4368881e9593 0x262285ec38102da) (w 0x17441d78f679ece 0x3d862e78f60a17f 0x208a7f7c3371fdd 0x26cc23448238c3e)) (q (w 0x2bce57986d0a183 0x340a861c673182d 0x1ae423c50c58c9a 0x28063278a00a18f) (w 0x48c75881571625 0x432614f8e1a9d63 0x432e3688d35169d 0x433646582d51171))))))) (q (q (q (q (q (q (w 0x433e48b80ef118d 0x1f5a7d1cfa311ad 0x19047aa50d187c2 0x434e1338b5c9eab) (w 0x435641682d91091 0x27c4330860308d5 0x2d0c633871912a2 0xe8a633c48f013a)) (q (w 0x2b3617a8c7d159a 0xc9a86bc9d305bd 0xd3415b432785d6 0x1aec635823f03da) (w 0x11b44f78e6c856f 0x123c86cc0a318d7 0x39b44f48af0a1b7 0x232405190b8a1bb))) (q (q (w 0x437e46088c310a6 0x363c33581ab0b4d 0x114422750e18d72 0x2b02871c46d08de) (w 0xfe42364ac18036 0xccc7838130a1cb 0x260405582cd05a2 0x1dbc5368c11103e)) (q (w 0x1b72873c3810da2 0x4ac76f83190662 0x3c967688f24a1d3 0x9948748bb7165a) (w 0xe04368876f0dd6 0x43460ff90d0a1d3 0xb44025804d21d1 0xe3c1c890e70666)))) (q (q (q (w 0xe04368896b0ebe 0xabc189838ca1cf 0xe0436881c5039a 0x24c47b189368627) (w 0x3d0a7b1c6c30d82 0x17da875c01b013a 0x253a2fbcf0f03be 0x1572876c2d3013a)) (q (w 0x260a877c4fb0326 0x43c60f9822703a6 0x3dd63538b271ee9 0x43ce2518ed3017d) (w 0x225287acbbd14a5 0x16ba87bc8990d9e 0x43ee35d90f98b96 0x344644c8d111061))) (q (q (w 0x225c48f815f10c1 0x43fe0ae8fa2a1fb 0x44063ad885f112a 0x272e1c789cb0e49) (w 0x419a881c48b1059 0x3fe44695067875e 0x404449048d391ba 0x43ce879866c9ff3)) (q (w 0x24826cecd9d1129 0x28626dacd511b6a 0x2f8a882c39d04e6 0xc7c13981af048a) (w 0x9cc82382b7220a 0xc9c2d8431f856e 0x1af416186bb144a 0xadc0d7431f863e))))) (q (q (q (q (w 0xade18f82f105d6 0xb9c7d887ed0195 0xc7e00d82b71d5a 0x397a193ca11035d) (w 0x18444ed4a259cc2 0x1a7c1af81af05e2 0x2f8e35e86bb06c6 0x1f8a730c799122d)) (q (w 0x23b487a8d911862 0x1af445d858511d6 0xbac51985b90d96 0x8b415b901b17c6) (w 0x8647b850479c02 0x6bc7009047220b 0xadc80d8be31c2e 0x411e478901b0b8e))) (q (q (w 0xa4480680b519e1 0xe7c1d189d70496 0x33b2678c15105e6 0x92c0288eb51db6) (w 0x5446788e8f1f56 0x3b6e29688e299e3 0x209c883c803035d 0x5446e18cf12213)) (q (w 0x44266e19108a217 0x1aec1788b8913b5 0x3a1a886c1af0d7a 0xe7449f824b1aa2) (w 0x2e4388829119fa 0x3a1e17587ed0a52 0x2d41cf82912019 0x2202887c2eb030a)))) (q (q (q (w 0x444612e8275132a 0x21ac44d833d1b09 0x44441628095025e 0x1edc22289810dd6) (w 0x122429e8b3b0f82 0xbac35e86bb11ca 0x40326c2ce930036 0x111404a893904ea)) (q (w 0x22144888b3b15fe 0x3a4c6c28721113e 0x29146728e87221e 0x361600d904711e2) (w 0x111449c82750c35 0x3a1e35e86bb1992 0x22143ea8a7b113d 0x260400d82eb1d0e))) (q (q (w 0x262253dc53d0f82 0x227c48180ef16d6 0x29ec488852b0a52 0x21a47dd853d1386) (w 0x294c4b94a7b8036 0x2541628cfd0e22 0x6c17586bd1646 0x3a1e29e87c11302)) (q (w 0x287c52c87111d59 0x2244294897305d6 0x291424e801b1d0e 0x12766c2904711e2) (w 0x309404486131219 0x21dc29e833d0f6e 0x14ac3ea8d1515ea 0x12d44788a45093a)))))) (q (q (q (q (q (w 0x2266c282eb208e 0x3ab409e82b9127d 0x127629686bd058a 0x974888861f1e35) (w 0x223417587d5093a 0x1f043da86eb1042 0x122429e8e8712e6 0x44346c28a7b0112)) (q (w 0x411c52288f12216 0x2442044c01b056e 0x240c5948529013e 0x28fc07787e1135e) (w 0x21a47dd889f1096 0x33943ea8195073a 0x13643f4910906ba 0xbac25a801b0112))) (q (q (w 0x411c522910b221a 0x22615b88bb056e 0x387a0cac1850745 0x87c2db490d847e) (w 0x8fc2d286bb14f7 0x2e2447745a5921a 0x2262d28088921b 0x57c1d790070a79)) (q (w 0x222445e88531d2e 0x3dc22d2c8c5117e 0x106449a4af583de 0x373268ac53f1206) (w 0x264a6c2cff90832 0x148c0654e878b32 0xb9e00d82e71182 0x37f470590470a15)))) (q (q (q (w 0xb1438882950522 0x2bd435e86bb058e 0xb9a6fec2eb11d2 0x109c78f42e7849a) (w 0x3a5e2c485ef1aa2 0x21142928fa511f9 0x1c7474b89171132 0x3a5e35b89890dce)) (q (w 0x24fc2e68525122d 0x1245364e979d2e 0x149449f88fb1d5b 0x245442188971e3f) (w 0x22452382e71d2e 0x8b447482b711e2 0x22fa173c24b049a 0x6c46388bd0f0e))) (q (q (w 0xd1c74d478792ea 0x3f2c7fc90151bc6 0x373a1a3cc6f0d7a 0x1e1c240850b8a16) (w 0x1494291893f1aa2 0x2bd415b86bd0d76 0x934637824b11d2 0x37f404a813d05ce)) (q (w 0x2fbc4374dcf82a2 0x1ed442987a319ca 0x11142138ecf2172 0x230441a8889117e) (w 0x3a5e46388c9119a 0x25d46a98ce5068d 0x20c21a3cc6f0dd2 0x26bc41f883d1e26))))) (q (q (q (q (w 0x31bc2e68347084e 0x136453843478036 0x24c44858e9b888a 0xd1c51f89171132) (w 0x2df4637822d1d2e 0xbac47482b70d76 0x92c126813d012a 0x142a1a3c1511bfa)) (q (w 0x1aec6e7834708e2 0xb9c1268af50d7a 0x5446fe8095027a 0x11c40698f32868f) (w 0x142e35e8fb50c6e 0x6c1ef8f1f1229 0x24bc4bb8843112e 0x142c6378347118a))) (q (q (w 0xadc126824b05ce 0x4f404a82eb11d2 0x346a1a3c1511bfa 0x32343da88f10912) (w 0x242436284eb0e2a 0x2314497887d06da 0x345a1b6c8e9056e 0x6c0978f510a4a)) (q (w 0x21d4292887887bf 0xf7c38a87b51a36 0x6c24490bf1eda 0x2edc2928a6287bf) (w 0x142e4488ed5120a 0x12241ef90bf1e51 0x35421efc01b0a16 0x2d442cd819b06de)))) (q (q (q (w 0x13ac61788bd0b4a 0x22fc065886f0a4a 0x5441ef88cd1182 0xadc4788089148a) (w 0xcbc1ae836d11d2 0x4f41a38e01073a 0xbac0a88dfd012a 0x2e6406984ac827b)) (q (w 0xe7414f8dfd027a 0x309209ec2eb068e 0x291448e89191f7a 0x184c5cc88f10112) (w 0x148c23880b90efa 0xd7414f813d08c2 0xd1c700839d065e 0x5446fe82eb11d2))) (q (q (w 0x247209ec6bd1612 0x12747938dc916a2 0x48c2958527221e 0x23c404482e7063e) (w 0x1f146fe8d8d012a 0x31bc1488ef9053e 0xae41d1839f19e2 0xbac09e8e99104e)) (q (w 0x23a457a82b70d7a 0xb9e57a81ae827b 0x4f4160431f827a 0x3f24844434795ea) (w 0x385c80d8be306e2 0xdb6294852b035e 0x148c1b6808911cd 0x4f44748af5056e))))))))) (q (q (q (q (q (q (q (q (w 0xadc823910c8113 0xdb609e88e915ea 0xb1c0a28191017d 0x29a480d8be306e2) (w 0xbd418f8e170376 0x4f41a3808906da 0x22615b86bd15ea 0x2fe0e98c6d1b5d)) (q (w 0x238a09ec42f11c5 0x13647894145880a 0xc7e20e83fe856f 0xd1e17d84a90dad) (w 0x6841b6c24b0745 0x127665088ec87bf 0x37fc452450b91e2 0x48c6c18fec8b37))) (q (q (w 0x184e051846c8b4b 0xd44566477d8916 0x87420647c598fa 0x28e404486be904f) (w 0x2b3680f80889473 0x2d4635e86450045 0x363a5bed02d1121 0x3f5470d8699053e)) (q (w 0xbd46ff839d026e 0x1a665a88a390046 0x36bc14a858521c1 0x8c17a88271d52) (w 0x28e214acb511472 0xa5614a8b510cea 0x3aa470d86331431 0x91411f82951a32)))) (q (q (q (w 0x8c17a88e30d32 0x1a6686b8b14852b 0x209e0cc836518f9 0x6846de84210515) (w 0x28e66818c6e8517 0x2f8e47686c911e1 0x3942646cff11b5d 0x19146814cf1831a)) (q (w 0x34667e688ec9a2f 0xa545f182951a2e 0x3e0c5c18ea8852b 0xe7a13ac64504ea) (w 0x24e26c1c2eb1df2 0x29145a84daf9ec6 0x29140114dcf8c8a 0x385e6348e369bfb))) (q (q (w 0x1c92258c6510961 0xc6471bca290c06 0x1c5c3a88a3b140e 0x394626c899301de) (w 0x26365db898d0f51 0x1dfa74bd089035d 0x17142fd472b8e56 0xbac17881af085a)) (q (w 0x1cac5224f1f849a 0xbc401181af1e3e 0x380a178c2eb05ea 0x36840d1472b9422) (w 0x2afc5cc80d30c4a 0x1c4414f835d058a 0x93417883a31466 0x6ba0d1cdfd1b9e))))) (q (q (q (q (w 0x28cc39581a319e6 0x29120d1c24d05e2 0x2d6c19180230f5e 0x68c0d581bb026e) (w 0x5120d1c2f11466 0xa5447181a3085a 0x152455941a3959a 0x68a14ac0891d32)) (q (w 0x6b46a141a39a5e 0xc8e244853c85e3 0x17f2312c6431411 0xa6c577472b8b46) (w 0x222c0aa88369413 0x34d23acc75910e2 0x224368436f86de 0x2b363418cca948b))) (q (q (w 0x26fa0f3c1e70da1 0x1a0471e49bf8a5a 0x332e33a8d9696b7 0x3952679c0c521fd) (w 0x54c7ad4d438c9e 0x346e3628d1a9b2f 0x2b62578c6c715e1 0x1b3c84d4ad989f6)) (q (w 0x373e1bc907c9b43 0x3f266fc6c519bd 0x6c7f440fd8a4e 0xc7e2e7831e9c07) (w 0x427270bce170da1 0x17344a44e558d9e 0x3ee36580fa9293 0x2b721bbc3771285)))) (q (q (q (w 0x57487649438d82 0x2c4e00d8b1295bb 0x2df25dac6cd1769 0x17dc12a4b7d9bea) (w 0x15a6404856884ab 0x3d0a404c6c51815 0x58c3a34c0b8036 0x31d63658c748e8f)) (q (w 0x415a59cc6d31671 0x1b1c7f14f1f82b6 0x3ca600d90bc9e4f 0x3fba560c1571581) (w 0xb6486d4f438036 0x3d6e36390dc9ea3 0x3caa789c01b1e25 0x1b046124f2b82be))) (q (q (w 0x4b604f812c984b 0x272a554c6cb1551 0x1b3c1ba49cb8da6 0x177e36985de86eb) (w 0x1a2a355c6ab16d5 0x1b4c60c468b8d92 0x23d647a8bc28da7 0xb225b5ca531e89)) (q (w 0x1b3460442c98036 0x302600d90b08d9b 0x30662178053080d 0x3d161c086d1071d) (w 0xde409987150ebe 0x3e0e0f982269ec7 0x2b627e4c52120b1 0x1a1407e4ad98a42)))))) (q (q (q (q (q (w 0x3ee32a80fa81fb 0x8e2725ce4b1d45 0x1b0441142398d92 0x1b1e3638f429047) (w 0x3d82096c1530259 0x19e47ba4ea38d9e 0xdd632a83748cf3 0x3cd2355c6b30d55)) (q (w 0xde43694f358036 0x1b4e25a88f486f3 0x305a164c64f0591 0x3e453a48f58a36) (w 0x2f6c2354a758a4e 0x33940c890b697b7 0x3d0e16c8c74982f 0x21ea7b0c1990ab5))) (q (q (w 0x385c5234f7581ca 0x385c04480229c2f 0x385c0448dfc9c2f 0xe841758ce89bfb) (w 0x2442175c513073e 0x1b0443486af0ffe 0x5440cf818d0342 0x33a636088f28fff)) (q (w 0x37f428d802309ea 0x33a44784e1791e2 0x37f428d802319d3 0x390e72188ec9fab) (w 0x3f8e42486c91089 0x146c70b8ae51fa9 0x37546fe4ae59bfa 0x66484688769c2f)))) (q (q (q (w 0x1dba7ead0870a3a 0x20b441e882f2072 0x20fc04f8eac9fd3 0x3f52756c90510ba) (w 0x3f5684381510426 0x3ab47f480490b32 0x67c0a88ae50346 0x147470b81a10332)) (q (w 0x16666fe8023210e 0x2d44756c6bb1711 0x35e44954fe98046 0x21f448a892d10c2) (w 0x3fa45848a63125e 0x385c0cc819f15ca 0x174428e83e716a2 0x37f401181a30b32))) (q (q (w 0xf9c3ff88f08b33 0x16646fe851d0346 0x4b44884a639bfe 0x2d4649d8869110a) (w 0x27c6bcc44514e1 0x219c4878e151196 0x247270acb510d82 0x38527f4c91b0d82)) (q (w 0x3f842ab83e508ea 0x35746d785fb0c9e 0x54412981370b8a 0x385c6fe8199033e) (w 0x16647f48a630a26 0x16b46e3425395ca 0xf9c7058ef9098e 0x6bc0d0818d0346))))) (q (q (q (q (w 0x94c6fe8199153a 0x144c3288a630d7e 0x93428942538b32 0x298c62e82530b32) (w 0x1b0442442538ca2 0x28ec78e43e59096 0x84c09b87171b5e 0x5443608883121e)) (q (w 0x3fa453186af0332 0xf94024825315ca 0x68c6fe81a10b32 0x193c65444c79c2e) (w 0x24ec5a887ff1b5e 0xf940248253098e 0xf9c2cc8a631fd2 0x6640cf8ae50346))) (q (q (w 0x94e70b8dfd0342 0x218c247809f20a1 0x68c3d786c91fc6 0x37f40d0819f02a2) (w 0xf9612986751c2e 0x6840d187af1c85 0xf9412986751bfa 0x1aa42fb8e7a87cb)) (q (w 0x340c2a4854f052a 0xa944858a930b86 0x96478744c78cea 0x14746814259852a) (w 0x2bdc1f2890b0ca2 0x1b241298dfd15ca 0x23c412986750f5e 0x173c843876e87cb)))) (q (q (q (w 0xf940118fd51302 0x239c0d18dfd1c2e 0x4b4498455795ca 0x245c431887f1216) (w 0xa5431c8cd4825b 0x6640cf8ae5025a 0x152428e82531c2e 0x23c46fe83e50046)) (q (w 0x2c5c60d412d8aae 0x285c4a889291d66 0x3f54247809f0e32 0x245c7a78863108a) (w 0x6840cc819f02a2 0x4b42ff84c704b2 0x2b940d188f10aae 0x37f42a7851d1c2e))) (q (q (w 0x417c1f2802304a6 0x37f40d08e170346 0x94e0818eba825b 0x333212cc12d0571) (w 0x96452682eb040e 0x2f8c020812d1392 0x68c290906084b3 0x9666fe82590046)) (q (w 0xa5611f8ac70741 0x9b215cc48f0471 0x1041258295852a 0x96609682591b7a) (w 0x27f2175c12d0885 0x40d4160812d069a 0x414c48a42c1825a 0x37f48459106869b))))))) (q (q (q (q (q (q (w 0x21aa1f2c12d1b86 0x224c50f88891ace 0xbac6eb44438d6a 0x245a263c12d1b86) (w 0xd36482883f069a 0x84c6b381551069 0x26243c4871d069a 0x414c43e45578d6e)) (q (w 0x21dc2ccc87f105e 0x24fc35b85570f12 0x68c1f38443098e 0x147435e86bb04b2) (w 0xb0417586b50a42 0x37f484383e515ca 0xc7c369892a8887 0x11ca18fc3e720a6))) (q (q (w 0x24fc18f889902aa 0x2f2c423415587ce 0x23942cc8155106a 0x28ec5038789069a) (w 0x24fc5a786b70ea2 0x6ba0aac68707ce 0x5540e08d831fce 0x68c6e183e50886)) (q (w 0xb0412c812d15ca 0x421c290851d0d7a 0x55617586b51bfa 0xf9457385b506e1) (w 0xb04343824b1d6a 0x21fa0aac12d02aa 0x6ba12cc8830d92 0xc7e0968dbd0842)))) (q (q (q (w 0x424a1a6ce772005 0xae443443e59f8a 0x24bc49d89351222 0x147417584c7063e) (w 0xbcc1658155210e 0x92c5738dfd07be 0x27fc0d742b9825a 0x22141f2884a85e7)) (q (w 0x28fc289831f913e 0x2b940d18ae71d32 0x148416082eb025a 0x37f484382b902aa) (w 0x144c18f893487cb 0x370c15c83e505e6 0xbac0968ae50346 0x37f484385210582))) (q (q (w 0x76c0d742b982aa 0xd9484083a1073e 0x2d9c1b09084863f 0x3f14780815b10d2) (w 0x144c49a889f1096 0x4b457281a3063e 0x421c29082c105d6 0x37f415c908b02aa)) (q (w 0xb065d181ae82ab 0xae484581551b7a 0x8a096c12d1bfa 0x8e175812d17c6) (w 0x4b646386c91195 0x55601182f51421 0x227c425841d1e3d 0x292c0c681a110d2))))) (q (q (q (q (w 0x1b3c01181a3124e 0x2bcc50882b98d86 0x68a175c02305ea 0x20e218fc1a11c5a) (w 0x68c44688571e3e 0xbd432280be87cb 0xf9205fc1ab0046 0x292c0c681a1063e)) (q (w 0x1b3c474431f8046 0x1b3c18f88e887cb 0x3a6405f81ae863f 0xbd418f87c50746) (w 0x360a18fc5670046 0x31f44eb829f1b1a 0xbac18f82b90f8a 0x8c17a86450ace))) (q (q (w 0x16c46ec42b9820e 0x8c32282f50246 0x3a0413e42eb88c2 0x634474427d8b42) (w 0x8c17a827c8843 0x1084175888c84fb 0x34bc13e42eb8d9e 0x8c1758a4b123e)) (q (w 0x1612175c1af0d9e 0x6ac31b8c491c36 0x8c32282f505d6 0x2fe13e80be85d7) (w 0xe8c210ce99035e 0x3f3417587c50887 0x284415c802305ea 0x1b0c479802305ea)))) (q (q (q (w 0x3ed40ef83268573 0x8c17a84a30dae 0x1b8c2b383b688e7 0x2fc0d782811892) (w 0xef400a803302aa 0x1be40338065000e 0x380c20e8bbb0e36 0x224442d883d1daa)) (q (w 0x68c1168473117e 0x41c15c8d2f02a2 0x6840c680231496 0xbd4646400787ca) (w 0x560118e010c8a 0xce1b181af0376 0x34bc0038c2d1c02 0x1e36188f30046))) (q (q (w 0x275c251829f1731 0x1f1417a89271222 0x2bcc210802318fa 0xae400387c50746) (w 0x1b3c083802305ea 0x295444f40078d86 0x249c0c681a10573 0x6340d09060876f)) (q (w 0x291468143bd8346 0x19140d183b7077a 0xbd422143b78046 0x2bcc47983bd8046) (w 0x1b3c01182f5076e 0x23b40038d2f0d86 0x2214361887e800f 0x6bc637908b076f)))))) (q (q (q (q (q (w 0xe8c57981d3077a 0x1c01182f50f8a 0xbd431b8e1a8843 0x128c43b44438046) (w 0x76443e8d95063e 0x110c01181af037e 0x1b0c0038199110a 0x6644428a110842)) (q (w 0x1084003802305ea 0x2d640d741bf8d86 0x110c1b2839d03a6 0x6fc637887b03b3) (w 0x1c01182f50d9e 0x6640ec8c6e837f 0xbd421081bf10fe 0x21fa0dfc0070046))) (q (q (w 0x28e20ecc87b1d46 0xc7e0118645148a 0x290443b83af05d5 0x63400a886b08e6) (w 0x20bc1de841d02a2 0x209c0aa828b10fe 0x25469780070346 0xbd432281bf058e)) (q (w 0xeda00ac31f0046 0xc7c00380152106 0x55457981ae82ab 0x541db81992116) (w 0x8c17a8007063e 0x6bc8648d82800f 0xbd41d1820d0c8a 0x566e1802318fa)))) (q (q (q (w 0x21f44978699112d 0x244434c889082ab 0x5560aa90bf10ee 0x55412e8cf10589) (w 0x54400382f50c8a 0x12040d18199031a 0x55600a80230946 0x20f444880491f9d)) (q (w 0x2134849882c837f 0x224a145ce77013e 0xa2c435889f1ace 0x363430784c9037e) (w 0xb14163825d07a2 0x154c2a68155012a 0x1c32282f50946 0x6340a880231496))) (q (q (w 0x24fc00a81990342 0x30b20aac1a307ce 0x9d40d481df06e2 0x1b5c3228adf0b4e) (w 0x6640aa802305ea 0x23b43dd88bb002a 0x55633e88f4802b 0x566978dff0029)) (q (w 0x30b47008d930065 0xce011801505ea 0xbd405f8c49064d 0x540198d2f0046) (w 0x18dc7e08ff68067 0x2fc50883bd035e 0x5401182f51a5e 0x9f40d740bf8066))))) (q (q (q (q (w 0x30b47008d9306c6 0xbd400a8033017e 0x22468140158046 0xce00a80230c8a) (w 0x41ea05fce190045 0xbd43228d8f0e26 0x34bc75480bf0066 0x5404481370046)) (q (w 0x223400d87bc837f 0xf9c49f80071176 0x25435f86810346 0x31f40a883d1058a) (w 0x363c14f839d0496 0x363409b803318ba 0x22405f8645037e 0x9d601182f5002a))) (q (q (w 0x4094475848b0f0d 0x354413a80bb1bea 0x2540a8824b11d2 0xa7c1628c7d073a) (w 0x317409b8d8f07a2 0x2fc49f81bf1b1a 0xbd40d183e70112 0x5400380230c8a)) (q (w 0x19ec6b340078066 0x249c461891310f6 0x3f2c85d9016802b 0x4294829403392ea) (w 0x17140f785b2817f 0x2246548ca7035e 0x6fe01180070c8a 0x346c4394275835a)))) (q (q (q (w 0x4cc38a87b511e6 0xe8c0a88c6916fa 0x1044748007049a 0xbd432282c5012a) (w 0x1184256427d8046 0x2e6424080d304fa 0xdc4388829f058a 0xe8c5198c690c8a)) (q (w 0x8c17a8d2f049a 0x34e13a800706de 0x34c613835d1d2d 0x1c51981a307ce) (w 0x34e13a802305ea 0x41a452f8c311111 0x14f43e087b51302 0x2542408cf70fd2))) (q (q (w 0x356414f82c51732 0x6bc362871106ba 0x9d40698a6911e6 0x19140d183e706de) (w 0x544519808918d2 0x1c697824d0746 0x226474802305ea 0xb145cc80bb0959)) (q (w 0x2b1c0d78711053e 0x2a7c0c28a330c8a 0x9341d1808902fe 0x8c17a8c691a5e) (w 0x1c440df40d3800e 0x224069813b058a 0xbd4322824d0746 0x162044c023000e)))))))) (q (q (q (q (q (q (q (w 0x9341ef83a3031a 0x22400381a307ce 0x3ea2069c02305ea 0x68e003802305ea) (w 0x33320dfc24d000d 0x30b4103800701a6 0xdc4069c023037e 0x31a414881991a5e)) (q (w 0x68c0df8023185a 0x36da13ac0070112 0xb1404481a319e2 0x8c17a864504ea) (w 0x6bc14f90f284fb 0x634003827d0b46 0x6fc61680890346 0xbd43228275058a))) (q (q (w 0x25ca003c0d30046 0x3efa011c9752016 0x44c2644089888a 0x1faa069c0ff09a2) (w 0x136442e41138916 0x150429f848b1f96 0x15dc42f41a388c2 0x14ac44641bf9f56)) (q (w 0x34d40038d3284eb 0x12746978c2e84fb 0x3dda145c5290b9e 0x42c87e42eb8c92) (w 0xbd648f815114b6 0x2ff218fc5d111d5 0x29240d743278c6a 0x23b21b7c6bb1a3a)))) (q (q (q (w 0xc9c1b783b78b9e 0xc9e32482eb063e 0x136435580ef0515 0x18c40d7892f05ea) (w 0x247c68e82eb0c66 0xc9c24e893f122a 0x223428e85230d76 0x17442e7852b0a52)) (q (w 0x13043d281308517 0xcdc6e587c2864f 0xef6729822686df 0xa2e294828b11c5) (w 0xf460a8811b19cd 0x108642e809d1155 0x110e42982e51195 0x1612239c1911005))) (q (q (w 0xb644b844c7837a 0x1844332847a8a27 0x392c0d745578afa 0x17244bf45779f4e) (w 0x1aec32481af1712 0x19242638577144a 0x227c4e3888a898f 0x22f22bbc8931112)) (q (w 0x166644788f701de 0x1a8a2d0c6bb1bc1 0x81c5ce45b1982a 0x289435d85c70d52) (w 0x161415f85568b93 0x6ba15fc6bb0c92 0xafc31e85c91cb2 0x1aec32486110b42))))) (q (q (q (q (w 0x155e16c891a857f 0x192426382bf19f1 0x85c2d742bf8d76 0x131e0f79098842f) (w 0x34bc67c45a1835e 0x249a2e4c6490d76 0x281c3da868f1a2a 0x17de63787170e2a)) (q (w 0x183e73c90050261 0x147435d8bd10bed 0x7bc1de45f78a52 0x2540208b73035e) (w 0x9d42fb90690c1e 0x17240038d350d76 0x1fa42918d2f0a56 0xdaa1dec51d0a46))) (q (q (w 0x85c08f45b58b6a 0x47c1e883bc823f 0x14ac0828a250122 0x148c69785b50d76) (w 0xb9a08fc5c9000e 0x172408f80b91ce6 0x47c30e8610823f 0x233a08fc6bb0c92)) (q (w 0x223447488f306de 0x8a402088bb11ce 0x34bc2e480070376 0x16bc2e281af0492) (w 0x148c35d8649023e 0xf4208fc51d0a56 0x36743744217820a 0x106c37443bd9a66)))) (q (q (q (w 0x2e473943d182c6 0x172635d8e268b6b 0x248449289451961 0x3bc446f45f7948e) (w 0x199686688a08c7b 0x22c446d82d51265 0x1a8e26d8c088d33 0x2dca35acd4b035d)) (q (w 0x3a1c6058041012a 0x230c42f8cf30d83 0x1c69a88951226 0x245c7de82028da7) (w 0x1624540420391ee 0x231c45c84431f62 0x1c52382030d82 0x24a44a38ea28407))) (q (q (w 0xb944af46c191f6 0x2264718888b109e 0x1d6c69a86c10406 0x23c40038a470da6) (w 0x16e42e381af0b6a 0x14a42918bbd0b5e 0x1724295851d0d76 0x343408f82bf0516)) (q (w 0xb646b0411f823e 0x47e697811e8407 0x2732145cea31265 0x2cca15fcd35000e) (w 0x31da2e4ceef042a 0xb5457846c1859a 0x226411d88308da7 0x15de2bb87119116)))))) (q (q (q (q (q (w 0x207a1dec3bd1129 0x136448147138476 0x1e1e28e88e88eb7 0x2cb453680ed1f0d) (w 0x1e9604e90eb176e 0x1aec3248cfb05d5 0xd0c466411f823e 0x366a175ca5d10de)) (q (w 0x41408d47af8c6a 0x1d6e3ad88f68237 0x1f1648085d11259 0x25ba234c3af08d1) (w 0x3e242db47ff866e 0x274418e48278b5e 0x20f62228267098a 0x211e46d85cd11b1))) (q (q (w 0x24ba42dcd031269 0x24e2435c9350b9a 0xc6c18e833704ce 0x236c20c88d0911f) (w 0x23d620c88c6917f 0x242e0a8810b132d 0x3482395c2490e55 0xf54615490f8c66)) (q (w 0x24ae48788269223 0x14f42a084151d81 0xac0fa8c289273 0x29fa4afc319062e) (w 0xf84277490b9216 0xd144e88aca89df 0x248e133892292df 0x3b4a4b8c44513ed)))) (q (q (q (w 0x1afa4e3c64505f6 0x174442c49c98c7e 0x22347208872939b 0x27f608581ae93a3) (w 0x3ad41af8a1193fe 0xd7c77b4a1790ae 0x239428e8d0e944b 0x22ac81488929473)) (q (w 0x29062be90f4947f 0x2772522c4fb10e5 0x1ca0cfc6bb033e 0x233a037c06f16ca) (w 0x291e52289dd82ae 0x84c22283f711fd 0x38c0ab84c10986 0x25ac52287a30e2a))) (q (q (w 0x1462525c4d30a3e 0x38c0ab812f012a 0x15142a484fb10e6 0x1c5481e85211a6a) (w 0x1466290888d119e 0x2a141aa8f8b0655 0x37c0718e9310de 0xe42526c1db0d76)) (q (w 0x87403a4a5582ae 0x6b406182c3007e 0x37406d8c2314ca 0x13ec28e85210d7a) (w 0x8762a285490a8e 0x13ec4398a55119d 0x1d7c2908d350da2 0x8741658db90a32))))) (q (q (q (q (w 0x355c2d7421d845a 0x13ec35d821d00ea 0x13ec03785490a8e 0x34c2037c5490a8e) (w 0x238c41c80491582 0x87611686d1119e 0x13ec439806f0a3e 0x30a28cc521111a)) (q (w 0x26043b790f51bfe 0x152406d80951d2a 0x40f469a86d10a8a 0x13ec290806f0eb2) (w 0xa6206dc51d1b72 0x2c4c450429989f6 0xaec74e886d1146 0x8a416586d10362))) (q (q (w 0x1c6438a86e50ebe 0xa6406b80951d2a 0x152428e88e501b6 0x1d6481e8d350a8a) (w 0x146427d852100de 0x16428c8f831b72 0x1be290851f00de 0x21ba06bc75f1625)) (q (w 0x228a06dc0e31d26 0x1eac05787691626 0xa66368834514e2 0x1aec15dc6bd19f1) (w 0x237452580d68a33 0x1b442698299088a 0x33e40ab85211a6a 0x223443988cf1176)))) (q (q (q (w 0x13ec29086bd0d76 0xb2c28e88e5207a 0x35c17682e681af 0x17f206bc06f03c2) (w 0x22342a3851f043a 0x23ba0f0ca450a42 0x16ac2e78a232012 0x7944718bbd11da)) (q (w 0x3a4c2a284d30a3e 0x33e210ec52109f6 0x1aec80488ef131a 0x3a4c28e88e509a6) (w 0x1af4290888d09f6 0x291419a821d1482 0x148469a86d10d7a 0x1474472806f207a))) (q (q (w 0x35e46788bb01ae 0x2b3210eca471119 0x146c00c810106aa 0x1bc10e80d709f6) (w 0x1e2482940d78a42 0x78438d88eb11da 0x7945cb80490afa 0x2394471801d1072)) (q (w 0x34d428e851f0d7a 0x14844468a4501c6 0x1bc10e903d01ae 0x36c460401d8a42) (w 0xc0c413406f9cee 0x1aec061809301b2 0x15142a484fb0a42 0x147400e8007144a))))))) (q (q (q (q (q (w 0x41c450b837c803b 0x1e9c4c089f1025e 0x239426984c10f56 0x421c44680071152) (w 0x147427d8549003a 0xea46be40938a42 0x145c51d83b10986 0x21943df848f0e2e)) (q (w 0x111427688ff1166 0x1c47284d30126 0x147427d801d111a 0x3422049c5210a3e) (w 0x134c04989370112 0x293417f800711ca 0x74446835f073e 0x13ec2a48ae70a3a))) (q (q (w 0x54c53840898a42 0x35e44188671196 0x1af435d86150111 0xd7c1cf829b051e) (w 0x27cc83840898a92 0x319c1268af68203 0x28fc460832901be 0x21740a986151232)) (q (w 0x22443c88ab1236 0xb2c17f828f0536 0x1aec573835f073e 0x223400388e50d7a) (w 0x146c27d8549003a 0x1842044c5210a3a 0x6bc5708aef0d42 0x744ff8089000e)))) (q (q (q (w 0x1aec35e85490a8a 0x24dc22280d683c3 0x2bbc28080db0126 0x22a447284d315c2) (w 0x223404488e7000e 0x13ec2a48545003a 0x1af4290851d0a36 0x27fc04481af03c2)) (q (w 0x3efc09740898a92 0x24c07188728127 0x147447288ef088a 0x2246738d3509a6) (w 0x22627d801d0a42 0x224820809f10ad 0x239c290888d003a 0x18c457d401d8a36))) (q (q (w 0x39f47bc801c8113 0x1e94432401d8d76 0x407a06bc8b31232 0x1114262846f07e6) (w 0x28ec04f8bb701b7 0x2c0438c89f10e2e 0x148415f851d11ca 0x173c5de886283c3)) (q (w 0x21d419a88d0843b 0x3cd465d838e8533 0x1bac3b48157066a 0x22ec15f88730ede) (w 0x148428d806f0da2 0xea6165898c86ab 0x173c280cbbd11d9 0x233c1aa8549a03e))))) (q (q (q (q (w 0x18564ee887286ab 0xd5629083551119 0xaea350c1bd1edd 0xaee35d8355000e) (w 0x2b2a38dc3af1485 0x1c5c3a88e6d1722 0x22d23acc7190dca 0x1c3ac88ab1c9a)) (q (w 0x2ec23d2c71913e2 0xb6433f8e9d0b3e 0x24644598937091e 0x1c6437289f10f4a) (w 0x4d24eec0071ea6 0x42b47a884c507ea 0x220c43684450f4a 0x1c4ee88791102))) (q (q (w 0x41a4788837c93bb 0x277442888650eb2 0xafc472851f0d7a 0x146c15d8db900de) (w 0x147429080071152 0xd546348e69203e 0x145c1fa8b4c93bb 0x2284222815312b6)) (q (w 0x2304464886f1b56 0x239463489dd10a6 0x1bc00382bf0a3a 0x146c15d85211b72) (w 0xfd61aa8e69203e 0x12041d78eab1189 0x27c40968c9108de 0x11140a9871903c2)))) (q (w 0x2304464886f1766 0x36e403782bf10a6 0x22a447282bb0a36 0x407c28e8521000e) (w 0x4b61fa83551cd2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,1581239),(8,846849518089030855946956030024),(10,41875671941693915289605617695958351968),(11,1188999232510689289),(13,516155),(14,139103322235101),(17,41874860429884020549983960112287957024),(24,15717511525130361974661126),(25,41875022689163267614986580948110786592),(52,97318054518921),(55,8043618172539943247899),(59,4612122900030191558685),(60,28110329535413350150782982),(62,21269980662232161768513683248290316320),(68,9335174032860487811241),(73,227808473316451472254693490710),(95,2596428236965552770745464290156558),(99,12987016787981636984849),(101,9150593984536695742522),(105,9224371956381260398750),(107,22107643293607367522546988135793171076013007044639),(109,57496047958922479910490371143613235222),(122,222853085496267777941774155791),(125,1035949972367810657),(126,14698373279),(127,9224371956381058842780),(128,10588976081698453446681),(133,106114214789273),(137,309518258860462696725746024473),(139,8302034751046783672473),(140,8117288054694580748432),(141,544759510679549847462653173908),(143,16309280983),(144,66497856865312223794495628),(150,626465670183841365163550933050),(151,10551816850933027127318),(152,10551816850933027127310),(153,10551816850933027094542),(154,10551816850382935736334),(155,16309272759),(158,123709085065294),(162,14899871822),(170,133606166765787),(202,869295894964723865),(207,76472860129882140734496921),(209,7140032168157253376597763792961568),(210,72846045570352084856012944),(211,222104838832168),(223,8264852999535111446559),(228,133605361377458),(229,7302553858654636839461814853500998),(232,36271648864101102483046444),(236,594278924458661462384822190108),(238,127006546550953),(240,37389060819344757731474226317040500761),(243,1121528813467213953),(248,122608097271962),(257,36574175471427282517827601),(265,86441553689108172293513230),(267,4462669912695872074098568789655585),(270,1139494276058177560),(272,8892321541011289374784),(281,307043285918987510467516571665),(284,4464621029226359275576),(286,4132304886632550826000),(296,869297544030838929),(297,68010121003036021777203342),(298,1139543210836000913),(299,1121502421430042769),(300,1117024659453255708),(306,17833685210871661313736710),(310,869291496649851040),(314,14967037982),(315,133603213631642),(316,869296994879168672),(318,1294399),(321,6368958884011645846577117779017768),(325,614090799462380969338409041952),(330,869291496381350030),(332,7600923335263932358715),(337,73751411801025943633633433),(339,16309346526),(347,21270183506135238876872490277729992735),(348,9297870661063897899023),(349,9335146999716509073564),(350,11584825526706189361181),(351,12483543103),(352,869293695404581009),(356,4685689749837355211910856910831642),(367,11585118260681968443421),(371,14966751400),(372,981871590654828571),(373,1135009371148263485),(376,9335142475223409205418),(377,1139516820677787808),(378,8486511173142261317665),(379,8523400165387373060246),(393,53175407539324712568250694166359908384),(395,1414163272303001642),(396,1414163272303001626),(397,1414163272302936090),(398,1414162721943142426),(399,15435948111),(401,106390195037559124419862560),(403,227808473316451472254693490702),(412,12684992682),(418,12765561280206010277917),(419,1121523865665069209),(420,37478951172067865624117276),(422,8043618171432042995739),(426,9335065933821624402076),(428,134702188298408),(429,57128644878783260614418486),(438,106115221422225),(439,41543364942717760942804246024092377102),(441,9298023808193999020188),(442,594280740282788967116012527648),(443,38688024574643932124889113),(444,2535600815195004987139437829029919),(445,1139548159779520731),(446,711654513233231905),(447,11437373169657520209951),(459,76473708765680673073037469),(466,3099404326940615180298),(467,220457719136328),(468,334868257737027822815173965284403403022362),(469,8276050093369543095791263295307786),(473,487302628425351566322527176500861863526471),(474,309521584070648515997811310680),(475,16107036751),(478,41875225666772937053610800589616447518),(483,12987016787981905813536),(488,316945899096179477576721621009),(495,123708011643025),(498,15033442417),(506,626470505961073438659328680092),(509,12322920481182758551622),(510,12322920481182758551566),(511,12322920481182758518798),(512,12322920480632667160590),(521,13577366650333038239821),(528,8043600154838469697559),(530,1392749),(532,29017319088589939268976656),(545,9150422813657874776121),(550,7505328435577908255056601729613842),(553,28110587807869520008265734),(554,7504798598752878630140239046606888),(558,36574064763938495865159742),(564,12618036865563303231567),(565,1540279456911474710),(566,1540279456911376406),(567,1540278906820018198),(569,106114483200153),(585,1837521980254421017),(586,309521584070648515997811302488),(588,616568497062287809880083726488),(590,16711999600),(600,1117028511838036120),(601,137453853433949),(607,1558296054712647754),(608,1558296054712647706),(609,1558296054712582170),(610,1558295504352788506),(611,1035927981665919144),(614,1126021967331410013),(626,1837521980522823709),(628,67404514350052444946505878),(630,8928926776787827171359),(631,32946770778245046251094044),(640,2072688),(642,1116998272919207993),(643,37783212003031553757659196),(644,58491143595836943550005854831098126368),(645,15503130736),(646,2596388617443280787467614304813078),(647,7018560508610361091499881717309471),(648,856689267197407851383156326406),(649,316949224343240762349010214937),(650,12322888959833724805134),(652,133605629575350),(669,12987084341976316444752),(670,12987084341976316444704),(671,12987084341976316379168),(672,12987084341976047943712),(673,2535600817008393658009086796701713),(676,139103322234991),(682,9298140883638609731611),(683,9150566894760553275417),(692,708174245916458614943049252976),(699,343044507118220237439298888728319677956126),(703,135255433879721),(709,1117024664419237999),(714,869298643475431581),(716,8043708259925788049435),(717,1892406),(720,1035927981934379176),(722,38689684759079373372571662),(728,1139548161054572717),(730,1004420926685913241),(736,4575283473772280610860),(740,1139547611231649965),(745,1819515829558755406),(748,767558189680284468151704805398),(751,299615645240530842604924239904),(755,8265069192108837552161),(763,7626800101776549316084055187292256),(768,1135044561158373546),(771,37783396502006285545832488),(775,708167595791297905581151739918),(777,12617969311017995788313),(778,105563585519647),(784,113643749955256794804297784),(786,1121530462063755417),(789,36272091640011414164799540),(790,7627107077052457967525339046019156),(798,9150593972440189042721),(811,517290344804090521445893640713561082110000),(818,9150449853955188408377),(828,626470808118727856323151970474),(831,846824135369716858559388114966),(837,62481180038146773838042969475033530416),(844,9150666030035837517881),(848,15503974569),(849,316945899096174962979964706845),(853,274852008567090856346597449754),(854,118208171548817),(856,21269879222946439962345228523874533407),(858,16980017320),(859,233105055924286),(864,15089945594790259646513),(867,4612181473766201106491),(870,42041906513829068748479597303935991840),(872,1572993),(873,96718677800160054364004384),(874,213856219643910),(875,1121523865061097655),(876,216055242899462),(877,218254266155014),(878,213308745809960),(879,222652312666118),(880,224851335921670),(881,224853617901608),(882,3449143),(883,3481969),(884,38689684948264096450986016),(885,3547451),(886,13688047119174080364604),(889,34456525915544701768908806),(891,2877773149089082458118),(892,3481873),(893,3514641),(895,2269453),(899,3514649),(900,3547417),(901,37782510950181813489213480),(903,3416349),(904,8855301933380122583070),(905,316946806270037927929128943633),(906,3383583),(909,2676337175641967076298643552551276016262447130),(910,3514655),(911,105563317805113),(912,9298167937122211668057),(913,218256548134952),(914,14020088509750865256508),(915,216059672625224),(916,1783487032539791438),(917,136905372598441),(918,162181455118376),(921,3350823),(924,3350827),(925,921139219441970303187357958226),(926,3186995),(928,9298276025712023183453),(929,2892087),(931,316941969902739733151723241489),(933,3547447),(934,136345952133207),(935,3383611),(936,3416379),(940,710635919714376543991970873366),(941,9298140911124588765262),(942,14765744335),(945,3088705),(948,3547457),(949,3187043),(950,195168951697480),(951,237503102435390),(952,218258695880776),(953,3187015),(954,222656742391880),(955,224306009833544),(956,3219787),(957,38689906390267669997142066),(958,12618009843414642122777),(959,1139547061408506029),(960,3285347),(961,139104395665577),(962,3514715),(963,14967038048),(964,3481935),(965,3514703),(970,3383639),(972,2596433184796295188168745448374294),(973,3514711),(977,3383643),(978,390685367715149880096221582583392242966550),(980,4722861911817964634138),(983,9335178534809303949469),(985,96718677800186443045756969),(989,1523775),(990,296760455348834553423999609705628115918870),(991,10551929453568162258970),(993,86441775180659589822799886),(994,1117019165250486383),(997,7121294495597609615513),(998,3449191),(999,3481959),(1000,33853797224871843798065196),(1002,869295895300268189),(1003,4132561606655254822952),(1004,4132561611054912176172),(1006,135255031472278),(1007,1008911879848984609),(1008,316941969755165780562046828561),(1010,309520072839573508968824930384),(1011,2072746),(1012,1135030266030686301),(1013,37782990583552575351013408),(1014,968375087236792473),(1015,1135042910817575071),(1016,3416435),(1017,3449203),(1023,316950432973831394360954322976),(1025,106114483224733),(1026,13651153631026661179442),(1027,7084252354570109820987),(1028,37783211944482009621430304),(1031,38689684907728950354436127),(1032,2332704912893443004169322554933270),(1034,37783396492997435882717244),(1035,1824024375511933004),(1036,1108007568553459801),(1037,1135039060446101664),(1039,38689684804132414358421536),(1040,3383667),(1041,37783396492997436956704830),(1042,230906032668734),(1043,16778690728),(1044,316947410474810426097557692478),(1045,7600743172038122463310),(1054,284753715308100463677694885914),(1059,1080990367291924544),(1069,1108017464627658864),(1077,1135039062928752751),(1095,777502515926371432365142917146),(1108,963870386419859479),(1119,8855365002463449587776),(1129,846824134927031085112714854422),(1146,8855274878243026100282),(1155,864778549226905633),(1157,1008899235867918369),(1158,1135044561695850610),(1159,16712097973),(1160,55497500119360690614915975041151205446),(1169,37783396492986988307603485),(1173,137455665569960),(1180,1010265462251925877840346210336),(1182,100949475365906288218857546),(1183,131956832059503),(1184,2629919),(1185,113643639274792352479641625),(1186,9150621011627119288416),(1187,9150621011629736509529),(1188,13208413754460270542886),(1189,9150666047626010296409),(1190,5801383230797183359292692140400662),(1191,316932297167877614730114940942),(1192,3449209),(1193,16510574751),(1194,846818694760842776950768074774),(1195,8264979067335235330075),(1196,8486150853280932290575),(1198,3088737),(1199,94902890714778204033654824),(1200,36574286124865180886564896),(1201,12986944725439260139551),(1202,13872496542763753201752),(1203,8486484160886587252763),(1204,2892063),(1205,227057741971518),(1206,3088695),(1207,2332704912893258541233834354253850),(1208,316949224343263281998092230681),(1209,38689684948264096987856928),(1210,38689684948261897427730464),(1211,8855473062466563088465),(1212,8855148803293056737310),(1213,1080990366889271354),(1214,1107986123713880115),(1215,136355952591079),(1216,3547423),(1217,12550717582),(1218,4575283464424284061736),(1219,8855419025868775497821),(1220,235304079179838),(1221,8855301932278463569979),(1222,334868425006104404479097852123825200947226),(1223,12987016787981636935697),(1224,105565600006207),(1225,10551947470165694996494),(1226,11585118278274758623261),(1227,1008911880251637793),(1228,68457696234292907224231379659481546784),(1229,123705729663121),(1230,34456378341592113233592338),(1231,9335137991966357586064),(1232,11437526296992653131814),(1233,7627097171416228316220263823319101),(1234,1117027963827069106),(1235,10551974489564368805902),(1236,5111781296717240300404234865836184),(1237,2629947),(1238,309514328670813196232205615135),(1239,76170370064718250629636177),(1240,1035951073422860384),(1241,27506272503542194532073478),(1242,851266649557827642),(1243,869296444452176025),(1244,3121505),(1245,137454457438423),(1246,968361891486441614),(1247,113810192195738),(1248,96718788228420168709439520),(1249,3514721),(1250,2892097),(1251,1121530462734835865),(1252,137455665570014),(1253,2535588431865381737061420299059232),(1254,927825093571960856),(1255,2892123),(1256,86871888756769),(1257,2580767),(1258,892971),(1259,76169447916704787734986908),(1260,3099395317540793450536),(1261,9076888057641853968553),(1263,9334921798840996855961),(1264,127005875372202),(1265,83569393803297),(1266,3383607),(1267,100063678832697),(1268,2629943),(1269,34759827421229969580310534),(1270,69291080491829598976788531425715904543),(1271,2810167),(1272,3449175),(1274,76473745573595479300038825),(1275,38690090862199362336251929),(1276,2547999),(1277,86744670587742212663328790),(1278,869293695673041049),(1279,139101174341792),(1280,127005875388566),(1281,9150593984536427307062),(1282,2892119),(1283,3416445),(1284,614092313313290003285789638808),(1285,9187573042176412975271),(1286,9150593972441799458873),(1287,106114953126060),(1288,1139516820677722265),(1289,113811266027679),(1290,1139516820946149533),(1292,12953485489),(1293,213310893555784),(1294,869296444989079705),(1295,1080977170870689822),(1296,1080977173152391232),(1297,1139547611231617208),(1298,1139534413736353945),(1299,240188176162134634838995894304),(1300,12765561280206010277919),(1301,12550799526),(1302,135254359924886),(1303,12886392895),(1304,1933499),(1305,132504104698040),(1306,2580791),(1307,139104731513051),(1308,136904298922070),(1309,3416411),(1310,2842967),(1314,139103322218524),(1316,135256105345193),(1319,2535600817008984093460176042467390),(1320,14698537053),(1321,16108011631),(1323,127005875323022),(1324,1035941174596984862),(1325,8486367051903113371681),(1328,122060220588182),(1331,9150670557827942449320),(1333,999886538719543441),(1334,38689684790605120855523342),(1335,1080990369439408224),(1336,27808651527885493341773846),(1337,287236849089221411937397956634),(1338,986375740105891990),(1339,968361341596418201),(1340,309520072064607570598071566368),(1341,16778584207),(1342,3039543),(1343,1008893188151312417),(1344,38690090835187110823575608),(1345,122059683381329),(1347,37783396497499936803749944),(1348,16926990841650492131688462),(1349,3099395317538511470598),(1350,1918659564040838266886),(1351,13872496542762679066649),(1352,9298275992726473170974),(1353,135797337145398),(1354,284744949599716521441556217878),(1355,4990044729486551506062854341451798),(1356,1116998270905163831),(1357,37781330205425513064038426),(1359,76171218835662161023672476),(1360,1112502365711941710),(1361,3121467),(1362,74961665682618988334882871),(1363,8892393616199191494800),(1364,309521583664748076135027572765),(1365,8486484127351483146333),(1366,9529810983),(1367,1139548159443116093),(1368,34758831188952601950732314),(1369,139104395952309),(1370,135252212441174),(1371,16577388630),(1372,136351656190009),(1373,136352327213111),(1374,8043708236831950323793),(1375,1695903),(1376,316932297278558078622482178062),(1377,11843088949288446083094),(1378,9298023808193931870364),(1380,126456052400270),(1381,11585073225236054728730),(1382,12617998490),(1383,4612181450124486393898),(1384,16577683610),(1385,9298276038911934242894),(1386,711652309847171095),(1387,13960339615),(1388,1139534414742806685),(1389,9298280544713001730264),(1390,38688024552122085697331214),(1391,76171514222288910711308504),(1392,9187586552975899041952),(1393,1049465169229775018),(1395,106115020226720),(1396,8265123235304366096417),(1397,138555110105277),(1398,8043645186437167136801),(1399,74960522106096258303393944),(1400,11806479192865622130720),(1402,1826989),(1404,986376289995956366),(1405,1121531563521802409),(1406,316941969865886791146456473629),(1407,316941969865886777400950497302),(1408,86441406115155582617075737),(1409,16308986039),(1410,1121530463808970936),(1411,309504657042854804172140847118),(1412,16510673079),(1413,37783396492997435614281784),(1414,38689684925745548692537370),(1415,37782990583552574948458558),(1416,27506161805062804009533446),(1417,96718788228419618752167965),(1418,10551803340134145040406),(1420,8228067599425534058550),(1421,1139543212379611305),(1422,16175079631),(1423,1121528813870252208),(1424,8486466127797655748697),(1425,10551947470165694996502),(1426,869298094524833945),(1427,1126034609567867050),(1428,2596388616234354967852985130106902),(1429,34714767393885933500588333817655048267554657566760),(1430,38689684790618316605898774),(1431,4612181450124486377504),(1432,1414234198319259698),(1434,127008023109782),(1435,12765709902292852490266),(1436,240188176272918688670088126495),(1437,316941969902793790644325449754),(1438,2878034390303264292870),(1439,85768417058849),(1440,12654745688531666354198),(1441,26296202859679909463449626),(1442,13577312604388730871887),(1443,12987052816778052313120),(1444,2596433184796258281169245700333590),(1445,1121523862846480534),(1447,228707009413182),(1449,1842020078430904330),(1450,1139516820946133145),(1451,16779157677),(1453,14698537114),(1454,4722861911267604774938),(1455,316949224121776236378945110041),(1456,827043686681441294707860275270),(1457,1012721393541556220450100592650),(1458,11879547021),(1460,12654745687981574897686),(1461,74962256289192566883811384),(1462,11437733490063571353655),(1463,1842040971433844776),(1464,13208413754460270772294),(1466,240188176162233725026115518486),(1467,9187586561773535568039),(1468,136904701575337),(1469,1089998115900416169),(1471,124527956179568035739041872),(1472,1121530463808970968),(1473,131957033582759),(1474,7707932217884106356745869977944121),(1475,12765561280205473407007),(1476,1135044561695850739),(1477,7464233779847732961745848897241160),(1478,105563720261665),(1479,8855446076609973706895),(1480,106114683740217),(1481,132506990280809),(1482,11622025295916583059516),(1483,86441110967250403264249873),(1485,14430109903),(1487,26297235985448724523532298),(1488,1135033563760001135),(1489,106114483200145),(1490,74962256289212361784426593),(1491,459421589025406982),(1492,8892344075504718160017),(1493,4464607497534541529120),(1494,1108007568552960023),(1495,186368428949510),(1497,86441553801714655652192281),(1498,96718529974004235079254033),(1499,38689684790605120855556118),(1500,106114684551229),(1502,2072817),(1503,38689684804132414358487072),(1504,846824135148410040490903928854),(1505,8486430102296889712670),(1506,316941969865850748603931533326),(1507,106115489857593),(1508,4058720581118111186975),(1509,7708172398800220013494626989596701),(1510,940873120095320660024565923891),(1511,113643749955257344492838937),(1512,2048109),(1513,16913481968),(1514,1108007568621101079),(1515,12618009843415447429145),(1516,27506272508047443628711954),(1517,2821384586537269039418704169435783993393152022),(1518,7707632599820903830486333428211784),(1519,111829918476953286232129607),(1520,842274847224807439),(1522,132503433461929),(1523,37783101318056363772248104),(1524,56831271429370115420857680558029373471),(1525,30830486416546749686562822),(1526,132506721845421),(1527,12765709898993713274909),(1528,1121528813870096557),(1529,9335178537559559864540),(1530,1108004270018650265),(1531,96717644530288698296041497),(1532,15089792453708613804042),(1533,1085473625686147217),(1534,138555110088935),(1535,127008559800489),(1536,12322920488329584156742),(1537,1012735901500022914025269682194),(1538,916177787583101432530488442964),(1539,37782916796570231252451357),(1541,38689684921224353523425302),(1542,1819510327235371014),(1543,4722861911817964568602),(1544,38689684804132414089986080),(1545,1845914700889494800027447644577810),(1547,869298093652418713),(1548,123708950962321),(1550,309521583996848018457052586043),(1551,16913399995),(1552,111225787599531549473382477),(1553,65288783471745004876275848),(1554,309521584070576447957808676896),(1555,1085473625417687185),(1556,234211372765085706),(1559,1035941176476033082),(1560,227057741971515),(1561,9076888057641786720406),(1562,1121531563521540185),(1563,1121531563520761913),(1564,137455665471710),(1565,12618090908207934595091),(1566,1121502421899804825),(1567,9298280542513911357656),(1568,16980345005),(1569,9187586561773535764633),(1570,15975443353523980730400),(1571,11806479192865622065184),(1573,1765467132310904838),(1574,75566792796825545340256426),(1575,3320756248072293531654),(1576,127008090284239),(1577,38689906390267671071047742),(1578,623997044508990743350416441504),(1579,139102986281117),(1580,1121523315305275561),(1581,134706416238771),(1583,309514329630174497402702397472),(1584,14314966168713455632424),(1585,1845914700889494800027449255190534),(1586,65288783368158364753363089),(1588,139104932995265),(1589,284752808613717738307371589654),(1590,76473745663680668939722921),(1592,14899962010),(1593,14020088512500852293692),(1594,36574286124867380446691360),(1595,1842034374364004401),(1596,10551929453568162258958),(1597,1139516820946133137),(1599,1085495067505270953),(1600,86441553801713007995387935),(1601,1135043461982462112),(1602,1139548159443640499),(1603,869298093987979421),(1604,174245177351909006016300147748378201538592),(1605,8486466157489234174016),(1607,1121523315305160857),(1608,12618090910408166268950),(1609,12618090910408166268998),(1610,2535600816705830098665558319235104),(1611,16913400027),(1612,9335174032858675609781),(1613,16926990841650492131713038),(1614,75566165760667019000397979),(1615,2332704912893443004169322554933273),(1616,16712081639),(1617,9187586561773535764649),(1618,8302034753247350349977),(1619,9187586567272771625129),(1620,16510771422),(1621,136905708282071),(1622,777488611213829415970521333810),(1623,8191178615430451503246),(1625,9335065933273478963345),(1626,12550815898),(1627,106114013339790),(1628,114852675792881974466011165),(1630,1842004685268148230),(1631,96718677800160054565314592),(1632,940931148534558564588705980448),(1633,1824007878944710662),(1634,96718788228419618550841369),(1635,1126002723327918234),(1636,316941969865886788397945847837),(1637,139104597450940),(1639,14899970267),(1640,106390084312058685821747280),(1641,2878034390303264333830),(1643,9076883573835046453419),(1644,255032272741467601822619418634),(1645,316941969902793790644325793824),(1646,2023594),(1647,12987070831177367224352),(1648,106114214731921),(1649,1139516820744831129),(1650,106115020071065),(1652,16913465473),(1653,128108541165735),(1654,869295894964723857),(1655,127006546411689),(1658,11409670183),(1659,16510599387),(1660,1126035163081818294),(1662,127005942538390),(1663,1094495120404201654),(1664,139104530211031),(1665,16980558046),(1666,111829918476942290041921591),(1667,11437499272096421175334),(1669,1139548161390330099),(1670,16980582643),(1671,136904097595478),(1672,7464520993120554812133553014702110),(1673,12617969311018801094687),(1675,139104932839607),(1676,16913399937),(1677,12987070831177165439005),(1678,16779190445),(1679,26296202859679909463449614),(1681,12214329375),(1682,102816418193576),(1683,12483739711),(1684,981886985562701887),(1685,13909362977973501091862),(1686,106115288473654),(1687,187),(1688,58),(1690,12886196287),(1691,123709622509688),(1692,9113556364152797864000),(1693,1121502422235340957),(1694,70125925749381245268713536),(1695,75566792796825545541599402),(1696,12416532649),(1697,127005942538418),(1698,4990044729486551506062854274097174),(1699,139104999547050),(1700,16980590765),(1702,1126002722790916238),(1703,12550873257),(1705,1135026963334570077),(1706,1013397337601654926),(1709,9150287705671201398812),(1711,9150566928848098377817),(1712,36574175471427282584936465),(1713,105555331112985),(1714,14429905055),(1716,8265123232005697019962),(1717,14429708342),(1718,139104396050608),(1719,126456253825191),(1720,1035929631336038570),(1721,10671480848),(1722,1121528811319795872),(1723,1035941176878686272),(1724,284754017687187866718277197846),(1725,869297544769216672),(1726,27506272503543844001349638),(1727,137451504345269),(1728,1035947774887977050),(1730,594278926599015239825683587153),(1731,869298093652443279),(1732,1121502421899878560),(1733,1013431976714305625),(1734,75264709168105197135134887),(1736,13577348635934797389872),(1739,10551929455767118389273),(1740,999920078253678749),(1742,9298167939323516395550),(1743,136905708331177),(1744,12987016787981905428497),(1745,123709957988497),(1746,15101190289),(1747,4058720581117775577113),(1748,27808651527886044909617183),(1750,136349643120727),(1752,9150404799260976144438),(1753,131955422388367),(1754,1080987069696835665),(1756,15101321246),(1757,103915929870504),(1759,1121528812863414441),(1760,1117015863091470423),(1762,16510574799),(1764,1117015867252736089),(1766,7896134288640320413774),(1767,10551929459065653248025),(1768,122058072834134),(1769,136902151053472),(1770,123708011454494),(1771,1117024664486863016),(1773,15637749902),(1774,137455665569970),(1775,106115490054324),(1777,74357498204473872100819033),(1778,8855419053355559501905),(1779,74355837817346209910947990),(1780,1302606),(1781,76171551016686865574215773),(1782,2878034390305009393674),(1783,4464634545523806371902),(1784,8855364996965891448886),(1785,65288783476248604570755208),(1787,14430101646),(1788,111225640025575109828288529),(1789,329433212684826089550941604333002040803350),(1791,1892535),(1793,10551803340134145040398),(1794,9298086833846011830353),(1795,7600761199081552486428),(1796,9298194954321929101383),(1798,41210611668871411066626068229866897440),(1799,9298249016208954138736),(1800,3288653839),(1801,27381350499),(1804,16711999671),(1806,105563787214912),(1807,11812577422),(1808,74357977900869188679295126),(1809,7084252339176946802713),(1810,9150693078025169600678),(1811,1126033511935328438),(1812,87420838723600),(1813,111230399353105620941996112),(1815,132502292406414),(1817,136902151209129),(1818,8043645193034236903457),(1819,517286689366230118061172669833153459150879),(1820,137455665397975),(1821,7626800101776549144912080545464376),(1822,137453652009114),(1823,15089576277628300705802),(1826,132502560956561),(1827,279803768429039432424491483185),(1828,1139544861982597307),(1829,14966808749),(1831,128104514527398),(1832,2535585955985303143781221217329166),(1833,1135044561158414506),(1834,12987016787981637378080),(1835,8265010643114659086369),(1837,106115489833105),(1838,136355549864151),(1839,133605495619799),(1840,326707296303419253212327735544831698796566),(1841,137455262687439),(1842,9298280542513239957673),(1843,62476251402708055010567876863376916520),(1844,1013416030842986649),(1845,138005421367527),(1846,11437499272096421175318),(1847,316945898874759999148809240590),(1848,11843372711803125203004),(1850,1004415972641783886),(1853,1139516821281865896),(1855,85772108046369),(1856,1139547611231748280),(1857,1121502422503882920),(1858,136902151184556),(1859,316945898874683429706256343054),(1860,11811512359),(1861,123159933321309),(1862,85771571437601),(1863,702645114417979425),(1864,16711950551),(1869,2535585955985303265378411156332566),(1871,10551803352778528759833),(1872,85768416796697),(1873,4169401058206027333664),(1874,96718788228420168440864793),(1875,1819518574713471015),(1877,1121523315305357481),(1878,1135043462049980639),(1879,623989487689357258621719888020),(1880,96718788228419618752159773),(1881,16376553703),(1882,106115489857681),(1883,136355549880462),(1884,13577312602188029632529),(1885,1013416029702013070),(1886,132506051010705),(1887,1824026575072108616),(1888,1837537373954220104),(1889,1324114368224616471),(1890,1842038771873669164),(1891,571995700487164652685932085296),(1892,123158188507169),(1893,999887088878043281),(1894,869295894964731965),(1895,106390084321065885076029457),(1896,1751932692720738310),(1897,9187586568371209437337),(1899,137455464046799),(1900,12765583798204147130397),(1901,14966579278),(1902,86441110980777694820778001),(1903,1751930493697449994),(1904,55616786528941771532173456),(1905,15089684367317892415494),(1906,309521584070553912365539541018),(1907,16711999657),(1908,27381252195),(1909,720663361889615895),(1910,139104395952245),(1911,1139547611231649980),(1913,11843327642267988451354),(1914,96768432914471),(1915,1013416031648391321),(1916,1107989424464371878),(1917,15975398314778928013338),(1918,869291496448450713),(1919,13872496542763753201720),(1921,316945899096174974526648746013),(1922,1990826),(1923,17833574498879822037737478),(1924,1121502422705283232),(1925,26106183779),(1926,1000367381845531651190460612648),(1929,2596420805395902334365444822269983),(1930,1013410532143865998),(1931,316945899096174972877582630938),(1932,560838512401995935273230198756686181105696),(1933,13651113095329869389874),(1936,7140022261010161706786314215194656),(1937,96718788228417418722279441),(1938,1318502718391216521965959137943558),(1939,309512515282083774287235506190),(1940,4058576462630694920209),(1941,316945899096174978375140761625),(1942,8265006119719191371840),(1943,38689869474234035106930714),(1944,58491143595840572172175143684769849376),(1945,75264709168096399968370840),(1947,11611021454),(1948,102815948218510),(1949,100616656527502),(1950,9335174032858675585177),(1951,846820508149126327687409426454),(1952,1139541007517220880),(1953,299616551934913580619228512281),(1954,11806208975238779502624),(1955,12654858277971051143182),(1956,139104395591761),(1957,9150404794861318774800),(1958,9298140877039728304144),(1960,36574249186331140179812377),(1961,10551803339584254976022),(1962,1121528813870317752),(1963,8043744286519219970071),(1964,11812552719),(1965,309519768837001462063827255318),(1966,6863008500583537827867),(1967,9187564038827596390553),(1968,8302034753247350628509),(1969,19647258394216945615552526),(1970,76472675473257231524511897),(1971,38689684907728950354493462),(1972,118477903405421912725274630),(1973,1292581477406097430),(1974,122601586933790),(1975,15503974566),(1976,1826986),(1977,1004402778501988382),(1978,8264843959346414444571),(1980,16376553695),(1981,9187586567820849619097),(1982,9150512902143969075257),(1983,111829881506892948957519927),(1984,6789122479188201341017),(1985,12550799502),(1986,127247965914538579906150422),(1988,130304208887976),(1989,98967926169768),(1990,6862891410292029530143),(1991,1126036812349145256),(1992,1292580927314640918),(1993,2056306),(1994,708177872841491411418101317646),(1995,869297544567718041),(1996,9076626847212990881945),(1997,1085473625417654417),(1998,7600770206280807202849),(1999,869298093987963033),(2000,1126023616599113886),(2001,8265006119717513207839),(2002,86441110967250403264217105),(2006,9150512885652569923662),(2007,9150566947541339070491),(2008,9150422813660022513722),(2009,137455128617169),(2011,85772108308513),(2012,1004404977257005114),(2013,9298275989428407902297),(2017,9298086840441269624910),(2018,9298140900131283918875),(2019,9298239962829606887517),(2020,1139534415279677597),(2021,9298122867041077305433),(2024,8486186877131357364311),(2025,76170370100764090078830625),(2027,1121518367503212694),(2028,1139547611365474472),(2029,1085473625686122641),(2030,284753715345052498618726211606),(2031,986375740105826446),(2034,106390194929469433955590176),(2037,9076888057641786810537),(2041,6309362994438136619034),(2042,8191223650876633850006),(2043,139104932913374),(2044,8855446079355061403737),(2045,16309346470),(2046,136904701624539),(2047,136355549864119),(2048,79171347030047),(2052,316947410733069348378386087962),(2053,76169927396920719559073873),(2054,8228072115124017766550),(2055,76171476923427309207920729),(2056,8855401009271242760281),(2057,8855139796093801996316),(2058,7896044216647773003834),(2059,7895909108658951888924),(2060,8265105217604838694970),(2062,215426352397781678270938529806),(2063,15101321294),(2064,13892706334),(2065,118208171532312),(2067,14698537102),(2069,1400667868462891030),(2071,6862873421734660751393),(2072,12765664862997775466522),(2073,9335178535359059796149),(2075,9335174020214560587957),(2077,1139531664084762781),(2079,1292583126337929242),(2081,65288783467241405248905366),(2082,136901614207129),(2084,7084369463005371957271),(2085,614076293238047837977504382992),(2086,1414190210337841178),(2087,12323366350190788861966),(2089,100949475365900790123339790),(2090,8486484144393913065499),(2093,135254830153814),(2094,1751915099662180358),(2097,534854781291855223646099546248),(2098,12765664863547799822362),(2099,103367400792108542871592982),(2100,708167595791297905581151739926),(2101,202868486160446),(2102,12080996520),(2103,9150512907648506642489),(2105,911162558709727166455712587793),(2106,1990843),(2107,15503974583),(2108,284755831075894781111074963487),(2111,1932092074401251350),(2112,9335065933821691404445),(2115,63),(2119,56830297804378150674260636176484614166),(2120,471007626116393116615566973361070117437462),(2122,106115422724241),(2123,1085494517749383337),(2124,1035927981665894568),(2127,12765583798203610259485),(2128,720663361889681553),(2129,16175128745),(2131,68009973429081233211719703),(2132,1085473625686319257),(2133,103916399558813),(2134,859166961513258265664530341919),(2135,132503365976118),(2137,1837521980254511180),(2138,101716906614955),(2139,869298094256513184),(2140,2596433184796258276661797782233110),(2141,37782990583546526291984413),(2143,38689426653311919024750614),(2144,6936809416135599331503817682403334),(2145,139104530260190),(2146,139103724880087),(2147,1130525566757953686),(2149,228711304773742),(2151,8855419042361449373723),(2152,4132561616001103700008),(2153,38689869474233485082574874),(2154,9150269686871960772624),(2156,284752808613717738307371589657),(2159,329430553985376263511570144170332956057632),(2161,846853145309220564801958363154),(2162,103367253150599759224029199),(2163,2231260670575223067463113582575647),(2164,1226629469637297482471382427244359035664809990),(2165,316945898874669916708350976025),(2167,9335065933272942092441),(2168,12550742158),(2170,16980426863),(2171,1080987066475487262),(2172,138555244282028),(2173,138554573054124),(2174,8486511167094544711713),(2176,1008911880251703329),(2177,5608458770086332391440),(2178,14966726823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6449f871b115d 0x6842a690691d56 0x239428f8d8902a2 0x22a428d806f057e) (w 0x147429080071cd2 0x21b41338b5e8a2f 0x365c2e782591106 0x239428b87a50ad2)) (q (w 0x22a428d806f057e 0x147429080071cd2 0x15347558dfa84b3 0x1b2449b8d890342) (w 0x13b449885cf176e 0x1c73488a90a3e 0x3cba0d0c51d0a42 0x1b2451490690212))) (q (q (w 0x11142e78759215a 0x2134431885110ce 0x68428b825910ba 0x22a480f83f5025a) (w 0xd5400382bf1cd2 0x146c2908db900de 0x91428e88e50576 0x67c0d7410986aa)) (q (w 0x4241aa801d144a 0x310481b81ae825b 0x27c423584811b62 0x21b45d984450e32) (w 0x67e42888b31156 0x1d445658aaf1a09 0x1c5c47781a18fe2 0x10465b42598d76)))) (q (q (q (w 0xafc834813506fa 0x171c7ec43f580de 0xb6435486a71236 0x24645658e6d065e) (w 0x1aec0cf825910ba 0x1bc15f88e5003a 0x1c5c3a881090576 0x22a41fa87190dca)) (q (w 0x36e4096851d000e 0x22ec290851b06aa 0x6843a282b487eb 0x9647a944ed84ce) (w 0x7427688651102 0x36e403782bf0d76 0x22a447282bb0a36 0x14742908355000e))) (q (q (w 0x22ec1fa81b1025a 0x24644fd8f5284b3 0x146c12c887910ba 0x22a415d8db9057e) (w 0x14841aa8007025a 0x22ec1fa81b10a3a 0x42409688a9033e 0xd540038db90576)) (q (w 0x1474472801d0a36 0x24c2084c521057e 0x4b647f85cf177a 0x23dc2e78bbd122d) (w 0x146c28f812d01b6 0x1c5c51d851d11ca 0x6ba06dc71913e2 0xe7c0ed812d8536))))) (q (q (q (q (w 0xd940cc86a70742 0x315c06d89890da2 0x148415f801d0d76 0x433a06dc71d0212) (w 0x1b444c485cf177a 0x166407788ab000e 0xafc28f871d01b6 0x239a06dc51b0a42)) (q (w 0x96628d819f81de 0x233c15dc0071149 0x36c12cc2591b9e 0x36e42b851d11ca) (w 0x1b4442c821d1311 0xfcc629421d800e 0x115c4148c930ac6 0x1eb43e384f308b6))) (q (q (w 0xf2c1e686d50dbe 0x1e6c3c284c51452 0x1b440778445043a 0x1c42c885d10ca) (w 0x22a4056809f014e 0x147c298868701b6 0x4240838521057e 0x223428e88e50a36)) (q (w 0xd9457740db8a42 0x964472421d800e 0x85a12ccdb90a3a 0x96442b42178122) (w 0x148415f89890e3a 0x664777821c84b3 0x7435d87af06ca 0xd54368825886ab)))) (q (q (q (w 0x342a12cc10901b6 0x24fa1aac6bb0d7a 0xfd65de851f0d42 0x36c3d782592076) (w 0x36e08486bb003a 0x96606d82a50a31 0x23fc46e815d01ad 0x99c12f889b10ca)) (q (w 0x35e36882a5165a 0x20dc559843304a9 0x740ae815b11b6 0x39b40d0874484ab) (w 0x68642e886501de 0x3bc1fc8f511235 0x97e1338b431936 0x170c1bb832f0d51))) (q (q (w 0x246446e893101de 0x1aec2e7825504be 0x956368801d0a36 0x166447f815d03c1) (w 0x68412a88f711a2 0x35c368801d0d76 0x239456a82591532 0x146c15f80db0a3a)) (q (w 0x25c20d0c5210a3e 0x226c44e8a1f1dda 0x35c0d08893109e 0x146c28f86d11532) (w 0x36c56a82bf003a 0x964290851d11ca 0xe7c50486a68343 0x1aec0d083650332)))))) (q (q (q (q (q (w 0x36c1528109003a 0xe7c0ed8e828343 0x42041b281990742 0x1e0c7b7893e83c3) (w 0xb2c18581d501ae 0x239456a82a5057e 0x223410b8c0a84ab 0x407c47685cf11ce)) (q (w 0x36c56a851b0b86 0x1b44290851d11ca 0x68431b810903c2 0x85e35d801d0d52) (w 0x235212fc2d310c9 0x2372185c85d05a6 0x341444d88651d4a 0x35c3f887690616))) (q (q (w 0x1b4456a90cb0ede 0x218c867837687f3 0x407c50f85cf11b6 0x1b4428d851f0a42) (w 0xcbc1fc845b977a 0x146c28f861d042e 0x148415f851d11ca 0x6840f0825901b6)) (q (w 0xcbc22d42178212 0x7435d82170d4e 0x36c08481a103c2 0x234c648825e87f3) (w 0x262406b879b0616 0x954336848107f2 0x1b4410b86a706ce 0x2b5412c81a103c2)))) (q (q (q (w 0x147c35e86bb01b6 0x1474472801d0a36 0x22ec0848521057e 0x42045128a1c81af) (w 0x36e08480d716aa 0x68600e8c570211 0x3bc0f4825d16b9 0x223445d8f710c36)) (q (w 0x146c29086bd11ce 0xfd406d86d10d76 0x1a9c31c81a1035e 0x264a0d0c6bb003a) (w 0x231446c891502c2 0x1b444c480bf0e3a 0xbdc45141e18092 0x1c7409a8095015e))) (q (q (w 0x3bc743898902c2 0x3bc7f942178da2 0x239c44688bb1ee2 0xcbc06d86d10a42) (w 0x6862a4851b0342 0x3d9212acf5d1155 0x7428d8521020a 0x96608480d70326)) (q (w 0x30c43378b7f11d9 0x2de41848f5f127e 0x147c35e81af1176 0x16e420780db0da2) (w 0x64c25485610d52 0x1aec00e810901ae 0x7462b82590342 0x2240d7401d8212))))) (q (q (q (q (w 0x187453988a481b7 0x22ec57d89f501de 0x36c44681af11de 0x239c00e832f06d2) (w 0x35c12c81a10952 0x148435e88e50212 0x76697851b0a3a 0x35e53680411bb5)) (q (w 0x217206dcbe114d9 0x241446a891b179e 0x31e443641098da2 0x185444641a18426) (w 0x97e20e907284b3 0x15d215fc48119bd 0x1c43842f78766 0xd9e16c82e510da))) (q (q (w 0x1aec1b4c29b2065 0x240414589248767 0x11b41f689628517 0x1c543da871913e2) (w 0x258c24384e487eb 0x28f41a243f98a7e 0x303a22dc4451922 0x2122272c0e5066a)) (q (w 0x1484028892502f2 0x13b60a88149028e 0x25d470384db1579 0xd9c42644f392e6) (w 0x27942ec846a86cf 0xa5c0d745178f2a 0x2267778a230112 0x25d22a4c16910f5)))) (q (q (q (w 0x2d0c44a45698912 0xf0c03c45c7915a 0x1a865ca831a8bb3 0x22238dc78b0801) (w 0x58444c40898b92 0x20e22e4c8db108a 0x1e96467878382c2 0x1eb622290ad1451)) (q (w 0x11723d7c61f1a09 0x5d44ba484f89b2 0x1c46748518836 0x111407784c490cb) (w 0x134c26c82209103 0x24bc1a1887c8443 0x433c6e788629137 0x250459148b39132))) (q (q (w 0x8ec79448c995e2 0x1a443d98e6691a7 0x1ba42f286c691bb 0x2b1456645e5965e) (w 0x196428348ff996a 0x3c62283cbbf12e6 0x24663ce87950ed2 0x24c61c585e30d21)) (q (w 0xb74171865b1655 0x24de2b18c048cb7 0x2132408c2cb1021 0x14fa4a1c3671286) (w 0x176c2f086951372 0x19ec67c45db8d8a 0x2714578467b91de 0x258e05b8ff492b7))))))) (q (q (q (q (q (q (w 0x408c4b8c1751071 0x168c63f866e93bb 0x27d67e8891e93e7 0x52a4fdcd4d11fd) (w 0x3b2a504c1810a42 0x28c5ba418b8316 0x239250bc16b0916 0x28c0a78a1d8a56)) (q (w 0x1f2c1d04a23812a 0x4bc0228ed08f97 0x1d0251ec01b0266 0x3c1a51fc4d31566) (w 0x122468d4a41998a 0x291e78490b69487 0x2f1a08bc4a9022d 0x10543bb4a4b865e))) (q (q (w 0x124c4b9897509aa 0x29364c489c31fca 0x3a45db80810989 0x11b2040c9890f0a) (w 0x261252ac3af0912 0x38bc0d243dd87ba 0x274c70141a58452 0x1ce43ed42df85be)) (q (w 0x37b22dfc1eb0b7e 0x130c0fc8021006a 0x1d4451d810f0636 0x106485d40218e1e) (w 0x123c30940358b9e 0x7cc3418b268c27 0xbec32282c48d07 0x111c053909085f7)))) (q (q (q (w 0xa3e1478a008e1f 0x65239cc0b519f9 0xb545df4195849a 0x64408547db96de) (w 0xd4c07b8acc930b 0x1ed4541854086a7 0x1247934a5d8e2a 0xbc1eb85be94bf)) (q (w 0x1e8c3ff84c303f6 0x2cb2017cc470ebe 0x1b445db8bbf062a 0x1e4c87143158702) (w 0x298e2f98ae28b7f 0x3e92532c44520f1 0x173c4314a6982b6 0xcf440a4a7390b2))) (q (q (w 0x2a1612e8d429507 0x2cba54cc4fb0ab5 0x17ba54ec23b02c2 0x2bc255ec65f0712) (w 0x3e92562c337170a 0xcf43d44ac797aa 0x193c35f46c38d86 0x3cbc25c877a95ab)) (q (w 0x12e630f8267102a 0x1bac6838e89062d 0x3702572c2670e96 0x23ba577c4810932) (w 0x35f41fd4af39ff6 0x42fc23784870a72 0x26243cd878b075e 0x14d423284c095ef))))) (q (q (q (q (w 0x135426b8a1a8983 0x2c5e68688ee95f7 0x218a0e4c1c911dd 0x1b2c367886718d2) (w 0x27364e68860964f 0x2c9e3628b2710d1 0x229a4f6c9ed11dd 0x2402595c8330092)) (q (w 0x22b2599c8490092 0x217a5a6c8b10d9e 0x58c4924b27964e 0x244a5a8c89d1092) (w 0x22c25aac9170d9e 0x15025acc8630146 0x123c48d46cb8d96 0x11b4237844510ba))) (q (q (w 0x217c0518bc096cf 0x2d644c38e6096e7 0x2c9c3684b759242 0x2df604e8856964f) (w 0x23ba204c42d0811 0x2c74471442d8c36 0x2e163ac812e96ff 0xdea5cad0c311dd)) (q (w 0x1b3c461437b803a 0x1b3c43d4b99918e 0x37744774b9d90fe 0xf961f288ec9763) (w 0x2eee48f86cf1251 0x1b3e47c86cf11f9 0x2d5487b8527146d 0x23aa5e0c0e501c2)))) (q (q (q (w 0xcf44b74bc78afa 0x1b24280496f81ca 0x23ca364c8f119d2 0x1d62362c8e90d8a) (w 0x148c67b475981c2 0x11ec35e8476979f 0x1b4474286c888f7 0x1b2471981ae97c3)) (q (w 0x169c3384be38da2 0x38cc00e85531fee 0x1b443648c69073e 0x18dc1f286750d4e) (w 0x1b443648c6917c6 0xf9633a8d4917c2 0x1d5c38e8c791ba9 0xcbc11181e9062e))) (q (q (w 0x54431f88ef04ce 0xd7c1b181af1b12 0x190c472804107ca 0x1b3a2a9c6d10d92) (w 0x43dc02b8db50a2a 0x1c7463c85531776 0xc5c3aa87570f12 0x31a4197822303d2)) (q (w 0xd8c0d78d8902a2 0x239432083e506be 0x99c02086d10c86 0x29ec364863f11de) (w 0xf941a888bb0cea 0x1b4400388a50da2 0x22a43ac8e9e8aa7 0x2e645ce90f7164e)))))) (q (q (q (q (q (w 0xf7c676819b169a 0xf941a88365000e 0x3bf459346718da2 0x429a367c6d121ee) (w 0x2bc05186cf022e 0x190c47286bd1b12 0x2a5208bc6d1000e 0x7a408b88bb0d5e)) (q (w 0x154c11481b1044e 0x23bc3388351065e 0x362474286430c7e 0xf941af8363035e) (w 0x229436886c918d2 0x310a08bc6d1000e 0x239402084a71bb6 0x3a7c3df8131164e))) (q (q (w 0x19fa2a9c6d10d5e 0x288c0de8de31d02 0x23945aa82291bb6 0x149c09f852d0272) (w 0x43dc3678efd0a56 0x54438e879b0aa6 0x2f040038b4d1b12 0xd445cc8365173a)) (q (w 0x1b44634801d07ca 0x1d5c5658b168aa7 0x2e645ce8bc10aa6 0x45c35f801d169a) (w 0x6bc3648c691d0a 0xd941b1832f000e 0x1b441f2835106be 0xf941af8a190cea)))) (q (q (q (w 0x38444141178da2 0x1b441268d1886a3 0x45c68c43e5822e 0x3a145f890988aa7) (w 0x1c1d183a11aea 0x154c1f286c90da2 0xf940f386c487cb 0xf9636481170aa6)) (q (w 0x3a1208bc1170d89 0x1b241d183a1040e 0xf96368824d07ca 0x154c1f281e7022d) (w 0x272447741178d92 0xf96125884883cf 0x1ea458688131799 0x3dea2a9c11712d6))) (q (q (w 0xe2454046718c7e 0x1f8c2c984170bde 0x195a20bc11712d6 0xe2c16e82e317ce) (w 0x164e3bb8c77022e 0x31e2274cf3909d1 0x1ed44c0879521ca 0xda32bc0af0f82)) (q (w 0x7c02e808b0dfe 0x1a54660843d03fe 0x2fbc40f810f021a 0x1c343af834309c2) (w 0x2d3c51d896b1026 0x262438e8bb30426 0x45c0718bb7014e 0x3cec27488c0803f))))) (q (q (q (q (w 0x3d5c020883f131a 0x2edc0988b97012a 0x45c4c4871d0d7a 0x262438e8b0110ba) (w 0x130a01bc117120a 0x1c3451d810f07b2 0xd0c4b58b4f003e 0x7e08b84e101c6)) (q (w 0xde5df82cb006d 0x1aec00e86bd1711 0x3cdc79d835880bb 0x10441789c705f6) (w 0x27c0988b97109a 0x26245db871d012a 0x21dc43a887d0ba2 0x7c472408b822e))) (q (q (w 0x43e18f88e2821b 0xda086c11f021a 0x43447b89150ba2 0x96469a808b0686) (w 0x146c28f88cf023e 0xde08b805d111a 0x3d5c12c8d35176d 0x45c08f851b111a)) (q (w 0x740f888fe8117 0x7c04580df069a 0x146c46782591a6a 0x7e08f88e5111a) (w 0x37c037804113f5 0x21b40578bb714da 0x1aec12c8d35003e 0x2394446801d0a36)))) (q (q (q (w 0x6ba00fc117023e 0x218425486711ebe 0x22bc68e80e306ee 0x174443e89151136) (w 0x233c02e801f127e 0x1aec28d851f003a 0x744798117111a 0x9dc037401fa03e)) (q (w 0x7c446851b01be 0x22e581801e80bb 0xbac46683a9177d 0x34d401b8ba10116) (w 0x147c46786bd04b2 0x17400f888d003a 0x146200fcdff022e 0x6fa00fc01f20ea))) (q (q (w 0x48c0a88fa31006 0x17650c87ca806f 0x2232045cb3f119d 0x7c642b810d82be) (w 0x30f213bd0011119 0x15429743438496 0xea60d490fa86ef 0x10cc00e86bb1256)) (q (w 0x91c12081ae87b3 0x1aec2fa85ae89d3 0x17d628f84390a33 0x3ecc338c51f0871) (w 0x3eca357c6bb068e 0x1b2621c86c58d76 0x152c28f86bd0cde 0x1af43648ada8d9f)))))))) (q (q (q (q (q (q (q (w 0x1b262a5801d0a3e 0xc242d08ca10ce1 0x17d435786cf0602 0x7435e8ade8b43) (w 0x17d62d084330a96 0x17d4647830105cd 0x7431d45f58a96 0x17d635e85f51da6)) (q (w 0x1aec2fa81ad21f1 0x17d62d08433003a 0x16862fa83d90b41 0x2fb22fac8b311b5) (w 0x146628f84390a32 0x186a31dc03d0241 0x1af435d81190642 0xdac048854f0a8e))) (q (q (w 0x742a385a10c76 0x14842a78ae1003e 0xf6428c86bd035e 0x1b242a58f790cce) (w 0xc861ab81208233 0x43e435d81a9104d 0x7435d81190866 0x173c83585ee8233)) (q (w 0x10cc87c4357822e 0x4640d6801d0d76 0xa6c33486c50ce2 0x4662a586bd0232) (w 0x152c08c86c50cdd 0x24408d43d98d7a 0x392c87d409186d6 0x38aa1b5c3d9003a)))) (q (q (q (w 0x423c81845198d76 0x235404f80ef088a 0x23bc42a888b1172 0x20944f890cb1476) (w 0x186e08b89890e3a 0x161c4b587e30a31 0x1af42a581190cde 0x45c290827d081e)) (q (w 0x9f44c4871d0bea 0xf6428e836b11ca 0x45c290851b0b42 0x18ee0ff87d68a33) (w 0x1a441c78cc505c2 0x281c3af84df071a 0x1c5c38a8093066e 0x231c04f815d088a))) (q (q (w 0x218c48b85f5219e 0x173c50f893511b6 0x147c1b588e50a32 0x148400e827d0a3a) (w 0x464336861d0b42 0xf6480f86bd0a96 0x27e08b851b11de 0xe8c116835711d9)) (q (w 0x103c290827d013e 0x46433785870a9e 0xf6480f86bd0a96 0x2b846dd839e813f) (w 0x27c319854f0746 0x1af42a581190cda 0x83c106812082bb 0xb8601d8438841f))))) (q (q (q (q (w 0xc8410389e119f1 0x6bc10782e10242 0x151c28f86bb0b4e 0xf6433785a10a9e) (w 0x152c08c866d0c66 0x27c0ae801f0d7a 0x741ec83a90a42 0x12410b81e0813f)) (q (w 0x146c44588b9106e 0x1474472852104fa 0x37fc49f41198b9e 0x297c02486991d0e) (w 0x245c46385c9108a 0x9f444c893511b6 0x173c54e4121822e 0x247441f89171182))) (q (q (w 0x3ab20aec8d51126 0x83e00e809f0d7a 0x204c13184dd11b9 0x1dec804875f1002) (w 0x173c19b80ef1862 0x212c41888350c3e 0x9f44248837108a 0x78210bc117088a)) (q (w 0x9f42e7823b1d8e 0x1474472840f0a42 0x147c09081170a36 0x146c80f815d042e) (w 0x7404f851d11ca 0x34f41ff41218a42 0x262408c878b0b56 0x48446d85cf0c36)))) (q (q (q (w 0x85c207827d0092 0x146c477901f02ba 0x7404f851d11ca 0x1a4208cc1170a42) (w 0x432c19b8a0717a2 0x222c44f8a1f1112 0x147c35d81191522 0x27c477801d0a42)) (q (w 0x17445e34119822e 0x1240b08e871f66 0x239c41c88bb119e 0x147c35e86bb11c6) (w 0x45c290827d0a36 0x14841078119111a 0x16941f9901c8233 0x3bc85680af2062))) (q (q (w 0x23c445284450092 0x238c47388391176 0x146c472827d0a3e 0x27c28e8119000e) (w 0x243408b8521111a 0x27c00e86bd0d76 0x466575839e813f 0x27a090c0411e4d)) (q (w 0x41d4477409f9a5e 0x16bc5ab90fa82bb 0x27c219801d0d76 0x3bc19b831883c3) (w 0x85e074870e841f 0x257a131cbd907f9 0xb860e68267059a 0x2cb2190c3371ca1)))))) (q (q (q (q (q (w 0x434c13380df1dd6 0x35ea1b5c1170036 0x1d6c63a438f85fe 0x28d418e43a995a6) (w 0x10e632588ee87b3 0x23ba28cc67d11dd 0x18fc47745478c92 0x153e31988ee8a97)) (q (w 0x23ba2d0c63511dd 0x186447745c98c22 0x184630b88ee8beb 0xe4230bc5ff0c71) (w 0x45c1c54391822e 0x9ee2ff827a8717 0x14f22a0c1170a81 0x19cc477453d822e))) (q (q (w 0x186e31888ee8c33 0x198a318c1170cc1 0x45c32e4633822e 0x18e608b865e8c6b) (w 0x17a22f6c1170bd9 0x45c34745e9822e 0x192608b86948c7f 0x1a5a2f5c1170bd5)) (q (w 0x45c348464b822e 0x14fe08b853e8cbb 0x1a4a29dc1170a75 0x191c477465f822e) (w 0x194e2ff86528c8f 0xe3213fc5ff04fd 0x45c2f7438d822e 0x198608b89c08bdf)))) (q (q (q (w 0x29b2331ca0b11dd 0x45c4a74667822e 0x188608b86208cd3 0x23ba338c11712e5) (w 0x45c3f046739606 0x1a3e08b8b2c8cfb 0x2ca2348c11716bd 0x45c59d4693822e)) (q (w 0x1a5e08b880e8d2b 0x2fca357cbfd11dd 0x45c35846c58bfe 0x1b2608b896a8d63) (w 0x2092367c1170edd 0x45c5a746d1822e 0x1c3608b89888dff 0x18b235bc1170d6d))) (q (q (w 0x45c4fb462d822e 0x1d5608b8b5c8e1f 0x2f2a3acc117176d 0x17fc61f476f822e) (w 0x203e08b88288fc3 0x23ba412c1171861 0x45c03e42a7854e 0x20a62ff8c5480fb)) (q (w 0x30ca418ccff11dd 0x45c4ba48778bfe 0x22ce2ff8ade9137 0x1ba246ec117152d) (w 0x45c28646e9822e 0x23fe2ff8e0e8a1b 0x3992482c5ff1c41 0x398c477492b8bfe))))) (q (q (q (q (w 0x25ae67c88ee929f 0x39ba3d4c1170f51 0x45c40f4973822e 0x25d608b8f02903f) (w 0x3c4a4c4cf0511dd 0x45c57e49c1822e 0x27de08b8afe9393 0x3c5a4fdc11717b9)) (q (w 0x45c6074a0b822e 0x297e08b8f22946b 0x14223ccc1170f31 0x45c7904509822e) (w 0x29ee08b8f2a94db 0x2f12548c1171c75 0x45c7974a95822e 0x2b6e08b8c88952f))) (q (q (w 0x23ba3bfc5ff0efd 0x3acc4774adf9952 0x4de09b88ee95d7 0x332257ec11716d5) (w 0x45c7984aff822e 0x2a0608b8a809607 0x276a593c1171971 0x17fc33f49db8bfe)) (q (w 0x2ca608b8ba48cff 0x302a4d2c9a511dd 0x45c5a44b2d822e 0x2cfe08b8cda9677) (w 0x2dea1cbc5ff072d 0x45c1644b498bfe 0x1d1e08b87468593 0x38325a6ce5f11dd)))) (q (q (q (w 0x389c4774b4f822e 0x2d5e08b8d4496ab 0x1ef2586c1171619 0x17fc56947bd822e) (w 0x2d7663688ee95a7 0x3f925afc5ff194d 0x45c8044b6b822e 0x2e262ff8fea96f7)) (q (w 0x31325ccc5ff1a7d 0x45c6084b9d8bfe 0x2ece7c788ee974b 0x3ac25dbc5ff18b5) (w 0x34044774bbb822e 0x2b0608b8ac09783 0x434a33cc5ff0cf1 0x45c8754bc5822e))) (q (q (w 0x45c2ff90de9797 0x2b7608b8adc979b 0x42e2589c1171625 0x45c85f4bd9822e) (w 0x1a8e08b86a297bb 0x1692191c1170645 0x45c7b345a5822e 0xade08b82b697c3)) (q (w 0x23ba0d1c1170345 0x45c4c6415582aa 0xce08b8032931b 0x23ba5f1c1171a21) (w 0x8a00ac117002a 0x45c3bd4023822e 0x2fe08b80be8ef7 0x13ca178c5ff05e1))))))) (q (q (q (q (q (q (w 0x243c47744f3822e 0x36e08b80da921f 0x1c4a272c11709c9 0x45c5df4713822e) (w 0x1ffe08b87fe977f 0x35a12fc11704bd 0x45c28940d7822e 0x223e2ff888e8a27)) (q (w 0x23ba5f3c1171d0d 0x45c49c411f823e 0xfe608b83f89273 0x23ba1dec1170779) (w 0x45c2f2436f86de 0xf4608b83d08bcb 0x141a350c1170d41 0x45c5264507822e))) (q (q (w 0x24c608b8930949b 0x2902044c08911dd 0x45c4284a41822e 0x246608b891890a3) (w 0x1f6a040c1170101 0x45c52e47db822e 0xbe08b802e94bb 0x2af22b4c1170ad1)) (q (w 0x45c5624abd822e 0x12e608b84b8958b 0x2dca57bc11715ed 0x45c5ba4b738bfe) (w 0x7e00f88ee822f 0xea21aac35511dd 0x3d2c41b43a98bfe 0x23be2908ca48bff)))) (q (q (q (w 0x27e2ad809f0ac1 0x1af414d83590585 0x231a14dc1ad0356 0x129c23c42c39316) (w 0x262e02b8df688f3 0x230c083876f0029 0x1bfc5038a3b0ea2 0x244c84389210b9e)) (q (w 0x3eec4934015924e 0x2d5c2e7850a96eb 0x18644b5450b91c6 0x2fb630f8a8e96af) (w 0x2fbe48984891235 0x341a5f9c3370cb9 0x28146494bfd85aa 0x30162118e46940b))) (q (q (w 0x278e46789e311d1 0x231c4618ea31179 0x302e133868e9813 0x40658084450201) (w 0x2dea607c04d0269 0x16e432e4c1181ca 0x7b60f682f0982b 0x187c63984ef0cb9)) (q (w 0x32444f886d085e3 0x306e014903089df 0x6f412380510451 0x92c02882949857) (w 0x2d32616cce1052b 0x13643744b4d89ee 0x132435e896a9863 0x186e30d85c89867))))) (q (q (q (q (w 0x23a261fc0df152d 0x230a620c8cf02ca 0x310e45c886f02e2 0x2222624ce7f119d) (w 0x230446190191392 0x244a4e4c8e510de 0x39448d4c4d9eea 0x18e43b1838c98a7)) (q (w 0x314c441476385aa 0x31562a5896a98a7 0xaba62dc7b50a7d 0x21ca62ec2b11d86) (w 0x2234633c8e902b2 0x31b680088e898d3 0x31a41b281511d6a 0x8e2637c88d1d92))) (q (q (w 0x54c42b4c7d8912 0x54e09181bf148a 0x13ec88083651cad 0x23020a9c12302a6) (w 0x6fe34784ef04ce 0xd94637824d190d 0xb2c5a04c6f89f6 0x3fe450a82671922)) (q (w 0x34bc44c88c7122e 0x32444c7883e9683 0x25563cd89c312aa 0x23a24c7d02f1185) (w 0x39b43a489550916 0x3ad41cf82cb131e 0xd940a886b31682 0x1c45280a31a5e)))) (q (q (q (w 0x3ad44c746b391ca 0x224a4c7c1510036 0xb2c0668a1509de 0x31fe00388a50146) (w 0x6fc736848b1185 0x263c367874b18fe 0x22940518c6f0d66 0x215c00383651a5e)) (q (w 0x54c27d84f911ca 0x263e0bb88ce8d67 0x1ace27d86b313c5 0x3372637c3651d69) (w 0x27744744c7f8436 0x14ac0a8814d13bb 0x31fc4ee847e9913 0x321c29584fb1912))) (q (q (w 0x5443598c6f06ca 0x13ec4f18153111a 0x15260bb85488d67 0x215c2a48e2311ad) (w 0x327c066845a8a93 0x40a066c0e50146 0x13d400e8ecb1a5e 0x20e222dc6b302a2)) (q (w 0x215c22d8a4502ce 0x3a820a9c153111a 0x215c0a988e90d66 0x217c0b3887a82a7) (w 0x23a222dce8f1082 0x5bc41a46b39d1a 0x40c4df49dd90de 0x11ea4f1c5cf11c6)))))) (q (q (q (q (q (w 0x2394637c0b7094a 0x349c47689e31822 0x93447388731176 0x1acc27a800709a6) (w 0x23924f1c15102a6 0x1afc1a2864d088a 0x1ea43ab90f50f0a 0x22ec13380e50632)) (q (w 0xcbc34d88e710e6 0x7426989e30742 0x1acc27a8007114a 0x5444ff89df02a2) (w 0x5b4439469b82a6 0x274434d88cf1072 0x1dfc51281ae82db 0x173c5bd8a3919c2))) (q (q (w 0x10cc2a8813d11da 0x13d447380e309a6 0x1eb445d413d948a 0x129447888e51a5e) (w 0x239c09e855f0952 0x233c00388a51a46 0x13d4522888d02ae 0x54c2698151003a)) (q (w 0x4ca09ecc6902da 0xeb42ba44f59ed6 0x111400845518782 0x1ea4146862e8023) (w 0x18be13580f10c16 0xe140f48cf5055d 0x1b443728acb178a 0x1a6e13386ff0ea2)))) (q (q (q (w 0x231a359c90711d1 0x504757477f8b9e 0x23c64c829f01b2 0x1af433685210a4e) (w 0x33ac650843481b3 0x13a401d822900e2 0x376c29680d9035e 0x148435e866f00a2)) (q (w 0x14b47aa84348077 0x410c17d40d98a42 0x364038429f816a 0x89c114820919d6) (w 0x19bc6ed81af09d2 0x60c35e8051053e 0x23e400a887a81b3 0x33ac7aa90fa802b))) (q (q (w 0x22ca483c6bd0cde 0x32644838e2f0b0a 0xa7c06c81ad0a9e 0x1af40c180510cda) (w 0x173c03e88f681b3 0x173c6e6429f822e 0x2394374829f2022 0x2edc61a84ee8a9f)) (q (w 0x173c1a583290146 0x23e4490801510be 0x159c2a78913115a 0x1c47286bb0c82) (w 0x4e40c281510a56 0x149c0bf87e905fe 0x148429681891b6a 0x3cca09ccca1210e))))) (q (q (q (q (w 0x190417f81390c6e 0x4e60c285210a56 0x1a94194cf89044d 0x3ccc1cc8395060a) (w 0x13fc19486a88697 0xca61cc8395060a 0x1aa21cac69f1bbd 0x13fc35d83951cf6)) (q (w 0x4e41a583291b3e 0x4fc0c286bd0d76 0x14ac0bf85210a4e 0x27c45b988ac8653) (w 0xd2e47286d109e6 0x23e41cac44515fd 0x30242e7887511ee 0xd2c5de8399822e))) (q (q (w 0x54400388e50a5a 0x34bc0bf85270312 0x61429585211b92 0x214c2228a1689e7) (w 0x21bc4618d691142 0xca4279801b1a52 0x239429085271a5e 0x6140bf852b000e)) (q (w 0x214c30f85428653 0x21bc45e88c3106a 0x2dca279c8cb119a 0x13fe3cd89c30a12) (w 0x1d5c6838b91062d 0x13cc13384ff0e92 0x2bfc43644ff91ca 0x150e7b98b19115a)))) (q (q (q (w 0x6c40f484ff1142 0xe6412681a5044e 0x149c09190870696 0x1c47285210a5a) (w 0x6240bf81510a56 0xca4697813f030a 0x286470f81ae89ff 0x13fc09c892b0d3f)) (q (w 0x1a7a194c329027e 0x12046e48eab0272 0x4fc0c2852b0652 0x77418741398a42) (w 0x9341d18ae71352 0x173c47c413f800e 0xd2c09f8117053e 0x239429685671b92))) (q (q (w 0x1fa409c852b000e 0x218a08bc5270a42 0x3f2c6e68ca1006a 0x776472848b202e) (w 0xa7c1268d1d04d9 0x159c47481dd0696 0x1fa400388e50d76 0x14ac29681171256)) (q (w 0x116c29385210272 0xe3c0d741178a42 0x1c3a0eec1391256 0x77449283298c3e) (w 0x111406688c304a2 0x244c43d892710be 0x14843f4852b11ca 0x1c45281170a4e))))))))) (q (q (q (q (q (q (q (q (w 0xa7c33840cd9f6e 0xa7e472854f1b0a 0x2b9c4958bf1035d 0x2fec12d813f0272) (w 0x1c2968567053e 0x14843f481390a56 0x33606681170a4e 0x230a09fc25103b9)) (q (w 0xca4492813f12de 0x21ec493885f088a 0x45c0668913115a 0x1fa4295800711ca) (w 0x172066c5270a42 0x5bc29f405d9f2e 0x45e493884b1c0a 0x45c19e8acb1149))) (q (q (w 0x1eac3d186eb0f6a 0x45e222834501ca 0x1aec0ca8d1d136d 0x231c4ee8034827f) (w 0x776466886f117a 0x45e003811710e5 0x21e441f816f0069 0x45c48b8f6d123a)) (q (w 0x30b409f801503ba 0x1fa4066810b00ba 0x148429686bd0246 0x4e4843852b11ca) (w 0x11cc4fe40158a4e 0x40bc604405d99ca 0x78c2c140cd9186 0x1af40de82450746)))) (q (q (q (w 0x173c42741178272 0x2174434886710c6 0x245a09fc85f10b2 0x1d243cd89551922) (w 0x229409f80a31cda 0x37241658db5019a 0x1f541a9824b049a 0x45c0d78ae71a76)) (q (w 0x5402e90871006 0x14ac00388e50272 0x56293852d0a42 0x285408bc30710ad) (w 0x22ec7458c10827f 0x4fc0b7c87311ce 0x149c00a8d2f0a42 0x304209fc52b11ca))) (q (q (w 0x217c42e885309b6 0x11cc0d741e3909a 0x14f212dc21d04a3 0x217c6e484d302a6) (w 0x76c12d8ce50766 0x5bc1b28a15190e 0x148436487b5027e 0x34bc09c88e50a4e)) (q (w 0x215a09fc52b002a 0x321c0ed82f319ca 0x29ca0edc365142a 0x1a5212dcb1b0216) (w 0x39474784451b92 0x214c75a82ff09b6 0xe7c426885f10ba 0x96c0d7835f19c6))))) (q (q (q (q (w 0x14b409f81db13fe 0x4e447285270a42 0x4fe29580151a5e 0x2d0473689550e91) (w 0x33445283990146 0x37240a9824b049a 0xe7c16582ff0766 0x1c4728ae706be)) (q (w 0xbca0edc0c51a5e 0x15fc187425b860a 0x76c35e800704b6 0x149c295852d0a42) (w 0x5409f80c50246 0xd8c507425b8272 0x76c12d839f0746 0x148429685270246))) (q (q (w 0x4fc29580150272 0x148450a816e8273 0x14ac47285271a5e 0x229405181be82df) (w 0x96e0518e6c83b7 0x76a179c8ad1186 0x5bc16582f30916 0x4fc00a8d2f0a42)) (q (w 0x149c09c86d10dca 0x1eec295800711ca 0xfb429d40159a5e 0x1e8c4f887b51926) (w 0x281466841398f4e 0x4e425f83e907e6 0x37c2764139888a 0x19c45bd8b0b012a)))) (q (q (q (w 0x6c3a6813909de 0x122409c8b0a827f 0x6c00a813f11be 0xcdc3768804827f) (w 0x22b446b892504ce 0x14841768301027e 0x5be22282cb002a 0x4fe290813f11d1)) (q (w 0x22c20edc5cf10fd 0x121c58842ed8b9e 0x4fc18482e685e7 0x14ac47282cb02de) (w 0x4fc26c88e8827f 0x2bb209fc8f30a42 0x25406f81512142 0x6c34787a9177e))) (q (q (w 0x93c572416f91aa 0x32543188aed101a 0xc0448d84890c3e 0x245c68e90a3035e) (w 0x99c19b816f0b9e 0x22ac48988d5123a 0x5429386bb027e 0x6c29588e50596)) (q (w 0x14b447190770a42 0x1ad209fc8bb10ae 0x4fc42b83090602 0x41dc5ff830c82df) (w 0x16ac5e3430d802a 0x2ef40d585670d7a 0x4fe09f816f061a 0x35fa0b7c48900f9)))))) (q (q (q (q (q (w 0xc9452b430d8d76 0xdcc5cc43299402 0x6ba1a2c1f3044e 0x50c194834503da) (w 0x5435d80f70282 0x9ea0a0c30d17fe 0x1aec0a0832d061a 0x50c6dd89e08287)) (q (w 0xc345ff86bb0656 0x2ffc1868d250282 0x4e43f5413f827e 0x28bc364414189b2) (w 0x1ed43ca8c9307e6 0x50e222853d167e 0xee0c1803b01b1 0x20e44748179119d))) (q (q (w 0x2c40548ba681b3 0x1e6c3f9846f1efe 0x1d5c3a983cd07e6 0x11145e2831d107a) (w 0x87c7b7418384ce 0x3940c141ed828e 0x22ec47388e310e6 0x1ce40f4817b114a)) (q (w 0x34bc29588e5027e 0x9ee2b385270a5a 0x9ea186c52711cd 0x31340c1427b818a) (w 0xca647c88c3115a 0xc6c13383351145 0x3b643d586eb063a 0x9ec7b8432d81ca)))) (q (q (q (w 0xd164e7853e84f7 0x8667b882191edd 0x2294648826716d1 0xcb4439434b8902) (w 0xca60f484450652 0x18740f782a3035d 0x1fc418b8f1b065e 0x99c15a87450ea2)) (q (w 0x159c19488a503d2 0x239400a89910a4e 0x34bc13f8095061a 0x6c4062813f0e72) (w 0x14ac2968585037a 0x34bc45d85210d7a 0x22ec0c188e284ff 0xca60f480df0547))) (q (q (w 0x230c6218d690285 0x9ec0f64143917a 0x239429685670652 0x9fc186852b1a5e) (w 0x31409f8739114a 0x173c19a87a8827f 0x22b4490887b04ce 0x7b646b88f91186)) (q (w 0x2bfc0f6427b989a 0x76443a41ed81ca 0x12aa0ecc99103da 0x4fc7b841ed9942) (w 0x405c26d829e84ff 0x11144c881d904f6 0x405460441d991ca 0x122c0df429f9186))))) (q (q (q (q (w 0xc2c48b80a30b9e 0x7644558f6d10ba 0x2644472829f04f6 0xcd45618bf6837f) (w 0xc2c43c82670146 0x76645588d510ba 0x21b470380a317b1 0x7642228aff109a)) (q (w 0xcd477d879c83b3 0x22b45b9887b189a 0x23943ef81d911ae 0x16745bc8aee83b3) (w 0x2f3213dc8e51b92 0x230c45088350836 0x6fc13d81d9117a 0x1f7c35e85671322))) (q (q (w 0x2f6447341d991ca 0x48c69781d8853f 0x54293852d0a56 0x23e20ecc52104fe) (w 0xb2c6f143299b9a 0x8ec75c8ba50b0e 0xcb62e786c90fc6 0x7621a9d1031081)) (q (w 0x42ac56641d99bfe 0x76407b8a2b037a 0x2d642e7885883b3 0x1ee43ca8f8517ae) (w 0x150444d82670f6a 0x16746da80cd114a 0x1f7c35e81bd0932 0x33647284451ede)))) (q (q (q (w 0x106c73687430a81 0xc2c460883f0146 0x3344558f6d10ba 0x149c296812303b2) (w 0x2394290827f0fbe 0x546ff8a2f0a56 0x40441968854819b 0x9ec19483530916)) (q (w 0x42ba0ecc8e50fbe 0x1e54222814117ae 0x9ee20d85410f6a 0x22ac08480a30a2d) (w 0x25443da850511ca 0x9ec5ac41098f72 0x106c2a0810917b2 0x2f6a084c8e51d46))) (q (q (w 0x212c3cc827b89a6 0x20dc22281410146 0x42441f88491066 0x141447286bb10ae) (w 0x5bc13d83a88213 0x229c48084450146 0x42447b88d110b2 0x159c0ec80cd0a0a)) (q (w 0x149c29686bd0d76 0x2394290827f0fbe 0x546ff8a2f0a56 0x36d2066c52111d2) (w 0xa7a084c40f163e 0x23a442b816f8146 0x1f7c29388e5114a 0x3342578109002a))))))) (q (q (q (q (q (q (w 0x14b4290827f0a56 0x4b45c040cd9bfe 0x42612482431eaa 0x1f7c1a9832d1e59) (w 0xca40848ff911ca 0x5429084811b92 0x9fc35e852b0a5a 0x3a8c4744109819a)) (q (w 0xb2c1c8412d8fbe 0x2d640ecc76919fa 0x15045ec87c1012a 0x248448b886311b6) (w 0x2540ec88a684f7 0x15045ec816f0f82 0x23dc47c88d110b2 0x36d450e827b025a))) (q (q (w 0x9fc3ef852d0a4e 0x3341168521002a 0x324c41f412d8212 0x270c2a0841b07da) (w 0x2e943af87670f2a 0x504434416f8722 0xc2c0d7863705a6 0xb2c2828b05114a)) (q (w 0x106c5ec416f82de 0x235442a88372092 0x41dc3ef88e902de 0x5413f85271db6) (w 0x924084822d0a42 0x2394066812d0486 0x6fa066d0870a56 0x149c0918f830a92)))) (q (q (q (w 0x144290852d0a56 0x229415188e68213 0x5f40a380df01ee 0x14ac47285270a5a) (w 0x4b6028822703d2 0x1e6c4e1853d16e5 0x50e0a188c082df 0x2dcc2a08f490fd1)) (q (w 0x1d243cd89c302de 0x372428281431a0e 0x50a0dfc54911ca 0x48c6e481bf0a86) (w 0x8a40d888e50a4e 0x424290854900a2 0x9fc0668219025a 0x159c00a852b0a5a))) (q (q (w 0x4b40848ca11f06 0x9fc00a85670432 0x331a00ac0cd00a2 0x30400a40cd83e6) (w 0x249200ac27f0a56 0x41dc00a40c18e82 0x4b616a838c8213 0xe2a0a1c4450ef5)) (q (w 0x23820dfc6cf0ed2 0x1dea0ecc2eb100e 0x111454b8b7b0d1a 0x2714191421984ce) (w 0x164431c427b825a 0xa7e26988ee84ff 0x2fd2185c40f0bd1 0x2794683432d894a))))) (q (q (q (q (w 0x146c27b8d9886bf 0xdce4e2839086c7 0xe3e16a84890bbd 0x17b21cccc050dd1) (w 0x40fa1d4c4270476 0x230c1d9cb2301de 0x41fc386445b9226 0x1266390893a88e7)) (q (w 0x7660ec82eb1171 0xbae48b85cd1229 0x20fa044c54b0111 0x31b444644ab82c6) (w 0x22240af8852895f 0x224c0af885c89db 0x22ac1d988a089ff 0x10de00c84368a87))) (q (q (w 0x11440428baf089d 0x1341d78bdd08e6 0x2163338759004a 0xf6c06785d901a1) (w 0x98e13183fe889f 0x227424084d30111 0xef42b4889b0dd2 0x1734003889512f2)) (q (w 0x2264488899112e 0x1384174833d0041 0xef61558ba48043 0x9464c28ce504a1) (w 0x3142228c6bd1491 0x1ed406344e18946 0x153e05a8a748a93 0x2b122bfc4811589)))) (q (q (q (w 0xcd415e42bf857e 0x5760ae896a857b 0x2bcc0e08f930c8e 0x12c07681308b3b) (w 0x18c604b8e3e8bb3 0x30da31bc0e917f1 0x1dec34784ef0c3a 0x14be08f852e8d1b)) (q (w 0x1a7e09789410719 0x1a9609889410721 0x1ad66b68ddb14cd 0xfc5b28209044d) (w 0x826650831e807f 0x238a00dc01b1709 0x67c00d431f876e 0xb9e48782e68ddb))) (q (q (w 0x374a263c1a9098d 0x47c256470f82a2 0x22346b18856895b 0x12b439cc5210e43) (w 0x2ddc11447438e1e 0x1f7c12380511bb6 0x1c3c3a187392202 0x1acc764470f8d7a)) (q (w 0x1d43c147398452 0x15844468115119e 0x308c39c852103c2 0x19bc0f281df01ba) (w 0x6ac35e8ae10cc6 0x1c3c18481510352 0x14479d815c80eb 0x374c76486bd0d76)))))) (q (q (q (q (q (w 0x1c3c03a84a902a2 0x12a40a88dd301b2 0x57203ac70f00ea 0x3e6206ec6bd0d76) (w 0xc2406e86bd0376 0x19c44d78934822b 0x1b243da85410fd6 0x223463c88a482bb)) (q (w 0x230c2e68a9c83cb 0x21044938921123e 0x25aa387c8d7112a 0x1aec11490f10376) (w 0xdbc43541bb8d7a 0x1aec446884712f6 0x25e42bb47398d7a 0x15dc4c988ba8aef))) (q (q (w 0x1c3c39c870d0e3a 0x9f403a88e71a5e 0x14f449347399dce 0x1ed4240861d0c96) (w 0x198c6c685b9140e 0x28ac51887170e2a 0xcbc1b887e90342 0xe7404488e50322)) (q (w 0x1af439c8007187a 0x1d447381a90356 0x104773827d0612 0x100c395811f06ee) (w 0x186c08a852f0376 0x21aa044c6bd0d76 0x574423897b18be 0x1204697827d0e1e)))) (q (q (q (w 0x91c0ef8b5d0cde 0x2241168249048a 0x239c35e81151dce 0x43e2044c30900ea) (w 0x784254811593e6 0x1af435d8089003a 0xb1c45440898352 0x2f8a0aec6bd012a)) (q (w 0x24206bc0d70e22 0x6ac08f88a90ce6 0x148400f801d0352 0x686124893e8123) (w 0x6a435e86bb0229 0x231208ac1e1003a 0x2cb45ee804121e2 0x11b45e1901f0cce))) (q (q (w 0x27c428f81150902 0x456290827d0da2 0x57433185450121 0x6a408a88a905f2) (w 0x1d4290859d0112 0x572048c11f11ce 0x47c45482f90cc6 0x161c06b41158352)) (q (w 0x2e9206bc6c90fc6 0x20d20aec88b0e22 0x5745968fa501b6 0x35c33782cb03aa) (w 0x65c4f9901f022a 0x1c3438e80910a9a 0x78404481ab0d7a 0x1d4290801f04fa))))) (q (q (q (q (w 0x1cac49f401f91ce 0x24400f88e48123 0x78428f811f0b3a 0xdc43318a2a803f) (w 0x374c71981990a9a 0x740d481ab048a 0x12b400fc01f060a 0x44c47940918112)) (q (w 0x421c42b88e914a6 0x47c62c8dbf11ca 0x7c044807511ce 0x25aa00fc09106aa) (w 0x19ba03ac6bd0d76 0x353c0f986631c9e 0x7c03a81a90d7a 0xdcc6d0401f8122))) (q (q (w 0xe1c1cc407582f2 0x8c411b834909b6 0x24628d8cf68113 0x47c06bc54708fd) (w 0xa14146814281b7 0x3a40068bea8227 0x1d642398487004a 0x45622284ef0cce)) (q (w 0x163c2ba83bb0c69 0x6666ff88ea82bb 0x2dac140833313b1 0x270c0d78a5f062e) (w 0x1fd42d187690dd6 0x182c0bc893f0fee 0xec30e88430286 0x4114133866d0cde)))) (q (q (q (w 0x34bc0f481ef118a 0x2364430892d1ee2 0x424222852d0d7a 0xee843852b11ca) (w 0x6ee25f853307f5 0x2c451d87891622 0x11cc37f86b70152 0x120401d83af0ba2)) (q (w 0x120c24584870912 0x421c29588e5088a 0x318c0db403b914a 0x15ec0e5858d001e) (w 0x1f1c3e985650aea 0xebc3bb87750e66 0x1e240dd83cb0ba2 0x1adc2398a3b0f9a))) (q (q (w 0x121c24486ff0da2 0x421c2e883af0906 0x6de01d852b11ca 0x72e293801f05cd) (w 0xccc07981c719b1 0x1d5415882b50512 0x32c12e81e9062e 0x1aec697842d1ee2)) (q (w 0x1d4429585210d7a 0x421c36886e50dfe 0x11940e588b511be 0x12242e881b7088e) (w 0x3ce01d852b11ca 0x6de35785a115d5 0x72c295874d11c9 0x3004545403b8076)))))))) (q (q (q (q (q (q (q (w 0x25cc25f84c5004a 0x111424684851622 0x41743cf41cba10e 0x2c442508401098a) (w 0x230c0898c6083c3 0x1044c181bf0daa 0xaac0d98e11079a 0x15e41fd83ff0362)) (q (w 0x1b443e683c5077e 0x2c405486b70f12 0x111448f83af08e6 0x32d44614113a10e) (w 0x50c68280df04ba 0x78422b845916f6 0x2a405881cb0226 0x1fc43c484730146))) (q (q (w 0x1bfc35b83af1476 0x111408489b1123e 0xec45688d701ba 0x14ac47285210a5a) (w 0xee1868edb210e 0x21f206ec9f51211 0x247c497889700ee 0x8c20d83528227)) (q (w 0x1b2a0f0d0870066 0x106c41c42458912 0xa36245854084fb 0xaae275833d1849) (w 0x150444d8657143d 0x66c1a142c7a10e 0x2cdc1f48cd085cf 0xc3676f8afa8613)))) (q (q (q (w 0x19c438e84150bb2 0xd0e843870d1136 0x2c4201dc2510075 0xd5624383538906) (w 0x415409c803b01b9 0x24247b881e90306 0x231429888af0a56 0x2ef45d084d91a5e)) (q (w 0xee48a83e7127e 0x1aac87e825114b5 0xec089889701de 0x99c5de8ba109b2) (w 0xf9c49f8d2f118a 0xee2988915115e 0x421c15889f9025d 0x4e612588da8227))) (q (q (w 0x19841c681cd0505 0xa0e84387690dd6 0x226a1b8c9690645 0xdce8438be107de) (w 0x1ba21bbc8ff1265 0x6e420883af1802 0x1b7c37087312166 0x199c075804d06e6)) (q (w 0x421c386878b0eb2 0x88c598839a86e7 0xfc47a3846c8733 0x2bc163839b87da) (w 0xefe0a88148858f 0x421c386878b04c5 0x427c1f4853e84c7 0x2a5c3ab87851386))))) (q (q (q (q (w 0x5f476543e99596 0xfa419e885a87ff 0x245c43f898701ca 0x103c13143e9918e) (w 0x12863f88d0484c7 0x231c86782670225 0x1764021842a895b 0x2bec3b88edf0f1e)) (q (w 0xe42299d08709aa 0x421c7a24391a10e 0xe2e843838a8a8b 0x4ca097d087025d) (w 0x421c0984133a10e 0x4d684381348263 0xaca158d0870561 0x421c1c642b3a10e))) (q (q (w 0x15368438998871b 0xad2157d087055d 0x421c33342b5a10e 0x15ee8438b008aeb) (w 0x289a2c6d0870ce1 0x421c587458fa10e 0x186e8438b0a8c17 0x1faa325d0870cf9)) (q (w 0x421c3474663a10e 0x19c684386908ccf 0x1ac233ed0870d25 0x421c364468fa10e) (w 0x1a4e8438a4e8d23 0x1b42358d0870d9d 0x421c37f46c9a10e 0x1b46843870c8d9f)))) (q (q (q (w 0x2d8a35bd0870d6d 0x421c3ac46ffa10e 0x1c3e8438b968e1b 0x203a388d08714f1) (w 0x421c6604733a10e 0x1d0e8438cbe8e73 0x84a3a6d0871929 0x421c44d4213a10e)) (q (w 0x1dc684388dc8eb3 0x1432374d0870dd1 0x421c6f7450da10e 0x1e3e84388148f07) (w 0x27da3cfd087103d 0x421c50547a7a10e 0x1f568438a948f77 0x8e23f5d08715b5))) (q (q (w 0x421c5404239a10e 0x201e8438ea28feb 0x1b322efd0870bbd 0x421c3a346cda10e) (w 0x20368438b4e8e8f 0x1ef2407d0871619 0x421c83447bda10e 0x207e8438b7a902b)) (q (w 0x407241ed0871f49 0x421c22e4843a10e 0x21568438ba488bb 0x208a435d08721d1) (w 0x421c5da4823a10e 0x226e8438bdc9123 0xc4a459d08721cd 0x421c5f04313a10e)))))) (q (q (q (q (q (w 0xade84382b691bb 0xca47fd0871319 0x421c0114033a10e 0x1dee843877a8047) (w 0x272a05fd087017d 0x421c1454907a10e 0x1c4e84387128517 0x145a484d087177d)) (q (w 0x421c2894517a10e 0x24e84380928a27 0x2f9a193d087064d 0x421c307490fa10e) (w 0x179684385e48c1f 0x141a1e8d08707a1 0x421c5264507a10e 0x213e843884e9283))) (q (q (w 0x2142498d0871261 0x421c48c4851a10e 0x20684380809233 0x154a01ad0870069) (w 0x421c57b4553a10e 0x12e684384b892ab 0x164a1abd08706ad 0x421c18a4593a10e)) (q (w 0x15a68438568862b 0x29a24b7d087158d 0x421c10b4973a10e 0x25e68438edc842f) (w 0x1f6a20bd087082d 0x421c0a047dba10e 0x9ee843827a8283 0x1d8a1c7d087071d)))) (q (q (q (w 0x421c0964763a10e 0x260e8438c7c825b 0x2a0a0eed08703b9 0x421c2394985a10e) (w 0x26368438c0a88e7 0x302234dd0870d35 0x421c6184991a10e 0x40684381009333)) (q (w 0x78a4d4d087181d 0x421c1a541e3a10e 0x6fe84381be8697 0x142a4d7d08718b9) (w 0x421c10c450ba10e 0x26de8438a7a8433 0x21227ad08709e9 0x421c1de4085a10e))) (q (q (w 0x176684385d8877b 0x1a7a346d0870d19 0x421c352469fa10e 0x1d684380748d4b) (w 0x13ba044d0870111 0x421c0a144efa10e 0x45684381148287 0x34e21bdc67706f5)) (q (w 0x746594677800e 0x273e00e90ee9397 0x1ba1a6c1070699 0x14840c5406f8246) (w 0x97e2e7825e8317 0x9e24e8c643179d 0x174405f4279800e 0xdd62ea8374817f))))) (q (q (q (q (w 0x1a8a4ecc6bb218d 0x191425846a382b2 0x277634085b68963 0x5ba3dec3110f79) (w 0x38451a416f88c2 0x2bc7c887be93bf 0x278e38a8c5a93c3 0x11b24f9c33d1469)) (q (w 0x16e42f649f587de 0x18841348a8a93ef 0x300485946218562 0x119e05484671806) (w 0x1fa407184450125 0x114a4fcc885123a 0x24d24fec3b907b6 0x27141c849ff8b9e))) (q (q (w 0x16c70281790a82 0x28067298222938b 0x419c1d78c3b01e9 0xc5c0158318940b) (w 0x1ea4154870c8057 0xc6677985448553 0x2d0c505cdf711c9 0x283e86788c704ce)) (q (w 0xccc50bc0271851 0x99c3d48bc5121e 0x3b7a50ec2cd05a2 0x41343244a278086) (w 0x133429e4a2b8676 0x1e2517c7671386 0x15041e1800309ae 0x270c06880cf0a7a)))) (q (q (q (w 0x44c01287490e0e 0x2740af8c9b0562 0xc076844e80f3 0x4bc4d3853d0a82) (w 0x1c1c38e89c301a2 0x1a52001c09d02be 0x9c407684d70c06 0x1c0439e86d5074e)) (q (w 0x1ec22f808d0dfa 0x34406783c9000a 0x1bca002c28702be 0x2c26b83c10c42) (w 0x269c29e854101da 0x1c2438a87c1025e 0xacc14380050e0a 0x202c3a48a8f0c66))) (q (q (w 0x57c04e80790006 0x12c21540038936 0x1c9c36a878d0086 0x1626a84d715f6) (w 0x1e648082d910b1 0x23b203dc51b0ab9 0x233c2e7835d1fb6 0x6f46138928811b)) (q (w 0x2344c7906d03aa 0x25c40288177044e 0x4e2046c5cf0ba2 0x23443940cf849e) (w 0x5dc0b585cf019e 0x3872046cde912e2 0x8a412580cf0b9e 0x5d471440d180a2))))))) (q (q (q (q (w 0x4e60bb808d01a2 0x21141268d730451 0x3443ef81390b9e 0x5d40628531011a) (w 0x2360af888d02ee 0x234062c25110ad 0x21140b1889881a3 0x3460688e8c8273)) (q (w 0xffa138c53101b2 0x6dc084818301be 0x239c4528ca11176 0x6bc0f481f30382) (w 0x39147178af911ca 0x1443568f371856 0x5442b3887311c6 0x234467817110ae))) (q (q (w 0x1032084c31f04e2 0x9c4084852d00a6 0x16043208eb680a7 0x59444441098b0a) (w 0x59447041719172 0x191c3b84183913e 0x23c455d88eb0546 0x238c24084a91136)) (q (w 0x23ac1518aea836f 0x28d435085d10c3a 0x3f2426988f3066e 0x22ec46781b711de) (w 0x191c33d41b791c6 0x223409f814e850f 0x25405180af10ae 0x2234291819e827f)))) (q (q (q (w 0x4fc4728a2d08fe 0x37c37282b5012a 0x99c0f48bc50d92 0x161410f81b11176) (w 0x1ebc63888e6829f 0x12745de88f111e6 0xc742e7831f01be 0x1d2c3a887f10d62)) (q (w 0xa8e47182670e8a 0x12745de89c30a11 0x1d5c0a8817b11d2 0x355453585cf063e) (w 0x215c5e2831d029a 0x2bc05180df111a 0xa8c15a8095027e 0x238c13381e90362))) (q (q (w 0x17cc2d7413f881a 0x16142c082290d72 0x187c31f41098212 0x13e43f088f311e2) (w 0x133c18f81ed09a6 0x239c4398b5b0a36 0xc7406f80ef01c2 0xad43a28751140e)) (q (w 0x22342d780af0b72 0x1aec35e8015029e 0x7a408481b1027e 0x22ec452828704ce) (w 0x3e6c02c401588c2 0xb6455d8857032a 0x9fc8f10596 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(1,2454411749914675955848129651376153),(2,18611159565004729790858201830017589254),(3,1581239),(8,6937391256114866212516770131591240),(10,8523233531651538665559),(11,1188999232510689289),(13,3914940843157395123115444261830678),(14,16980386015),(15,1121518917392867442),(16,567627212692017488465955961259801769648145),(17,623984045235574541775027240992),(21,1414163272303001611),(23,20771459291823392190458139155609419802),(24,15717511525130361974661126),(25,623986463087249799830395551776),(26,4612194978516896579613),(27,8264920551324593168415),(29,4665506395990577778925579992309839),(31,10470146189),(41,8523260540600892268577),(46,106113610784921),(52,97318054518921),(55,981886983817388059),(58,34155733486830477442940945),(59,4612122900030191558685),(60,9150512885651294593079),(61,1013430877135962272),(62,2332729673507802052770283804803104),(64,4058693564466270035987),(66,2312467072758093872857033860177942),(68,168798831569531184090005423973123270017073),(69,105563586043937),(70,61029405171737),(72,16510623963),(73,27808651527870649867649046),(79,1013430876934242448),(95,4169428079254035374094),(96,9298276029017134923869),(98,12953296920),(99,12987016787981636984849),(101,9150593984536695742522),(102,137451504312474),(103,97316510761024),(104,869273900369584161),(105,9224371956381260398750),(107,122060220317810),(108,123158188392481),(109,14429634674),(110,8486511197880870289497),(121,4523452765601399411570959427772495),(122,222853085496267777941774155791),(125,1035949972367810657),(126,14698373279),(127,9224371956381058842780),(128,299616249482075199291347124249),(132,15503507598),(133,106114214789273),(134,86867928424473),(135,15436726383),(137,16926990841650492131721238),(138,19109883757033655179781368991900229654),(139,136902151184408),(140,9298276040560329818272),(141,544759510679549847462653173908),(143,14967038066),(144,354088633525081903613127950367),(150,11806461178467179749408),(151,1288047087694594070),(152,1288047087694594062),(153,1288047087694561294),(154,1288046537603203086),(155,14899667058),(156,8855148803294063501345),(158,9335047883686570516513),(159,9150670541329428586551),(160,309519770017737215563648327712),(161,4280162599537010729010),(162,14899871822),(167,74357461139825294710784055),(169,1139532211961094177),(170,127008694296690),(174,931039112868096019909816631369),(182,9335047882586253582369),(183,71284395073505132211378290059744043040),(184,7084387480703087362081),(193,9298023791147810037793),(197,123705729695889),(204,1499238),(207,119850727104539),(208,1035941175872528495),(209,871585958027008451779867836448),(210,72846045520812488954937486),(211,222104838832168),(219,20554664013089036512897521770693031105215491948566),(221,57495885414881359612628855841601699910),(223,495431697165647920),(228,120410953105522),(229,3858483556694910362998453838504726118323601414),(232,36271648864101102483046444),(236,1135012671697158205),(237,1080949679925616668),(238,623994322949904849970238595130),(240,2810198823576647126604852281627868607015411744),(241,4543799549295909281605666971770904),(242,10552357352161302282254),(243,137455665397874),(248,86871619936289),(257,36574175471427282517827601),(260,136905371803727),(263,94905288935630121780789279),(265,10551947455322220896270),(267,856757880895007686586643243027),(268,309519770497352560928461611034),(270,76473708544979550105477272),(272,72844864996710577353744448),(281,307043285918987510467516571665),(284,544997684231733304),(286,4132304886632550826000),(290,12987052816778589241376),(296,12953297049),(297,68010121003036021777203342),(298,8043618185727237677083),(299,1121502421430042769),(300,105563720744993),(301,93695994163116321169399833),(303,13577312604387052888081),(305,517492185239027637977648087054),(306,17833685210871661313736710),(310,869291496649851040),(312,79172287078433),(314,14967037982),(315,86871083065377),(316,106115355795616),(317,299610809352780439751368302624),(318,79171347423311),(319,13872496542763081728041),(321,8782565628357388804040473824280608),(323,127006076747890),(325,74962256262181963698995232),(326,12986944724889504055321),(327,1040433231030558870),(330,869287097797959825),(332,7600923335263932358715),(333,1103504516534673574),(335,1013428674085724253),(337,6308401382136802912666675940089898),(339,15503966322),(340,272364944707050416030632632346),(341,309521584070576445756839034909),(343,1396146674501828646),(345,1396146674501730326),(346,1396146124410372118),(347,309518258860462696725544697887),(348,9297870661063897899023),(349,1581110),(350,11584848044704326213661),(351,4237620758467613838740568924691081802153418784),(352,869293695404581009),(353,8855301948774091194429),(355,326705303069887955893950322039325360128031),(356,571983612040409045366091284506),(367,37781108803955435071840270),(368,777461103686879711224725430321),(371,136902150922385),(372,981871590654828571),(373,1080990369036755034),(374,1080963973576777782),(376,63140865400600210088290008187105935388),(377,1967619063543171568573044056276998),(378,8486511173142261317665),(379,59485184133954048623355368225202864200),(381,1121496924475826326),(388,7140264872775600949420385416896538),(389,13577744952702140252264),(390,240188478504301524285701414922),(393,6491138615640113003696900110884896),(394,272366455864320430717473644566),(395,1414163272303001642),(396,284745856294081232413839851546),(397,1414163272302936090),(398,1414162721943142426),(399,16107815023),(400,2535585955985303166299219354181646),(401,12987052816778924843040),(403,27808651527870649867649038),(404,8265105228602035347534),(406,1108009217820975257),(412,12684992682),(417,2231305244275614489411923956981783),(418,1562802403186180128),(419,1121523865665069209),(420,37478951172067865624117276),(421,537320987417808517285672173590),(422,981886975428763675),(424,9150287688076464742427),(425,1967619063543171546052846694842374),(426,240187873967672307867778695174),(427,508963937866866736),(428,134702188298408),(429,57128644878783260614418486),(431,15237528551280588808230),(433,123709756498077),(435,702645112874147868),(436,1139548159443673269),(437,3245579244437869861643665388527658),(438,106115221422225),(439,41543364650560587125450560917668618254),(440,10588976087196683132960),(441,149740360099427063905877957397085660823570),(442,69521425806435164432900128),(443,9298276037806449909872),(444,2535600815195004987139437829029919),(445,16980386011),(446,711654513233231905),(447,11437373169657520209951),(453,1441187618913452080),(454,1441187618913452064),(455,36574175444400187866800160),(456,1441187618644951072),(458,284755528844466903999347687453),(459,76473708689101886349090931),(460,777484682131209762424064794674),(461,2251565369749374948959261915602966),(466,3099404326940615180298),(467,220457719136328),(468,111225344864161881580380177),(469,8276050093369543095791263295307786),(473,27506087995559712257204246),(474,309521584070648515997811310680),(475,16107036751),(478,33247858363856254948081687),(479,999886538786652193),(483,12987016787981905813536),(488,4058720595962793025553),(492,1400651923061030938),(494,4575283467173063131176),(495,123708011643025),(498,1116998822339215376),(500,2743318367382009656219676688773975629644619808),(506,5821326408256448910562221745233942),(508,8276094657397199660131296922034205),(509,12322920481182758551622),(510,12322920481182758551566),(511,999886538988011665),(512,12322920480632667160590),(516,1085491220154278030),(521,13577366650333038239821),(523,299615645720146196218692247585),(528,8043600154838469697559),(530,1392749),(532,29017319088589939268976656),(534,137455463710834),(539,8265082710605039870089),(540,16577388658),(545,9150422813657874776121),(550,7505328435577908255056601729613842),(552,132506655121577),(553,28110587807869520008265734),(554,7504798598752878630140239046606888),(557,4543799549293695357042302686322710),(558,4464607515129210921040),(563,55497500129265117808062694696736448535),(564,12618036865563303231567),(565,1540279456911474710),(566,1540279456911376406),(567,1540278906820018198),(569,495443793270063126),(572,9187586556275910189206),(573,14497276054),(585,1837521980254421017),(586,309521584070648515997811302488),(588,9298276029016866521177),(592,126034796857414182844719159),(597,8043428987816059871263),(598,39881261899389527615064919489227513878),(599,123155906691105),(600,135804250153112),(601,137453853433949),(604,309521584070634994201329623095),(607,1558296054712647754),(608,856683826994317094600625569815),(609,1558296054712582170),(610,1558295504352788506),(611,126456052449453),(614,1126021967331410013),(624,1121523315909517519),(626,4058693559520279740445),(628,12081045649),(630,6862900447730471485473),(631,4243246582945892982806),(633,343045836467945142298108054805103694528567),(634,26599578134303431016497166),(639,8043492068447883051041),(640,2072688),(642,1116998272919207993),(643,2535600815195004987153731815964704),(644,7140032177226189398194071995605024),(645,609136322395048346394384605206),(646,29319845686869884500394006),(647,7018560508610361091499881717309471),(648,856689267197407851383156326406),(649,4464634543873532026905),(650,12322888959833724805134),(651,1022573837773095336522956595222),(652,16846119026),(663,8265145767599375892594),(665,26125590741066019864461759046752073449071746146319),(669,1585320401323098192),(670,1585320401323098144),(671,1585320401323032608),(672,1585320401054597152),(673,4422025862299828705672540457263126),(674,1441187618913386528),(675,16577650802),(676,15200626076826783178769),(677,16712130674),(678,8356652372350208401395432087224352),(679,986388934379675801),(680,108202919603130170765615177),(681,309519770497357066727179378714),(682,9298140883638609731611),(683,9150566894760553275417),(692,4464607515128875319328),(698,495413553277353998),(699,41875550185329618828039415127968317470),(701,10551929440923711389721),(703,63144820787425165611592573603472171040),(709,1117024664419237999),(710,495449291499438112),(711,29319845722916825407553568),(713,34714767659307675242682299632097560472914267439156),(714,869298643475431581),(716,8043708259925788049435),(717,1892406),(718,1892466),(720,139104664068210),(722,4058531411239781974030),(728,1139548161054572717),(730,1004420926685913241),(735,1010262439420710375717817466898),(736,4575283473772280610860),(739,4543710409148386094868209466605594),(740,137455464251506),(745,1819515829558755406),(748,10551947481160811274251),(749,309519166071363266107903713312),(751,36574175444400737622622240),(754,309519166034469777960820236320),(755,8265069192108837552161),(756,13577312605488510992464),(757,13577312605488510992432),(758,13577312605488510795824),(759,13577312605488242360368),(762,137455329493106),(763,7626800101776549316084055187292256),(767,9150449851753615007760),(768,1135044561158373546),(771,37783396502006285545832488),(773,4612181467718820184138),(775,86446239720617418101612558),(776,135256306237554),(777,12618117929805699014681),(778,105563585519647),(779,136355884990579),(780,16980598898),(781,4612231017211601027128),(786,1121530462063755417),(789,36272091640011414164799540),(790,931043344219167655751412547668),(791,506401641288477417215534848260999970512915),(792,1841989291702673418),(793,1693419987324829752),(794,1693419988130267224),(795,123616022718818663056662538),(796,1693419988130267192),(797,4132561606655254863912),(798,9150593972440189042721),(799,1711436585663037532),(803,16577781874),(804,1711436585126035516),(805,3579064710499651502097),(809,9150697576126098096243),(811,874019218673991593613242662943),(813,4237642504136567911247602252765511001269870649),(814,1711436585663037500),(815,1711436585662906428),(816,11806208974139200765984),(817,4612181467718820233248),(818,9150449853955188408377),(819,495426749027729430),(820,19647110820264355939139598),(824,4464607509629169451033),(825,12550856818),(827,1112489719784742976),(828,626465065610260106654147494003),(829,135252413956210),(830,29319698112917294823981078),(831,846820507706404471567714803734),(833,16443203765),(837,62481180038146773838042969475033530416),(838,41377211126327462708431430970532839446),(839,272374314915282700722114183199),(840,3383406),(841,309521584107542003596212895809),(843,4058680060816763838495),(844,9150666030035837517881),(845,351609731832938381291288797210),(847,19647258430245742634549270),(848,37783211921946417352228890),(849,4058720595411695034397),(850,19647110820264355939172366),(853,274852008567090856346597449754),(854,118208171548817),(855,138555109990514),(856,3539054),(857,1008911880318738465),(858,76473708761183123242614926),(859,3473518),(864,15089945594790259646513),(865,37783101322546218027687962),(866,9335178537559157080179),(867,4612181473766201106491),(868,3440750),(869,12987052816778656350240),(870,5132068666238899993710888342716448),(871,3407982),(872,3506286),(873,96718677800160054364004384),(874,213856219643910),(875,1121523865061097655),(876,216055242899462),(877,218254266155014),(878,213308745809960),(879,222652312666118),(880,224851335921670),(881,224853617901608),(882,3449143),(883,3481969),(884,495449291499372576),(885,3547451),(886,4422043191648207389129865458606102),(891,2877773149089082458118),(892,3481873),(893,3514641),(895,123623216985036756824997898),(901,37782510950181813489213480),(902,495413553277386774),(903,10551893412126692425745),(904,37783211921949166198521888),(905,4169459592355524116497),(906,3383583),(909,15827801854637481967630),(910,3514655),(911,105563317805113),(912,105563720712225),(913,218256548134952),(914,14020088509750865256508),(915,216059672625224),(916,1783487032539791438),(917,136905372598441),(918,162181455118376),(921,4243215057748501389391),(924,114859759342597481028821024),(925,921139219441970303187357958226),(928,9298276025712023183453),(929,11806479223652350337056),(931,3579082724898160984081),(933,3547447),(934,309521584070535900715876286496),(935,3383611),(936,3416379),(938,495428397959561242),(940,495449291230937120),(941,9298140911124588765262),(942,14765744335),(945,36574286156377732552253472),(948,3547457),(949,3187043),(950,195168951697480),(951,940939013525403965817992208413),(953,3187015),(954,222656742391880),(955,224306009833544),(956,3219787),(957,522480786076221490),(958,12618009843414642122777),(959,1080966172600033338),(960,3285347),(961,544999334170386520),(962,3514715),(963,14967038048),(964,3481935),(965,3514703),(967,4612231017211601059900),(970,3383639),(972,284755528881373903497283764246),(973,3514711),(975,495431697165582368),(977,3383643),(978,105562780213279),(979,3579078226246335963158),(980,495428948319420442),(982,299616249518986732075724759071),(985,96718677800186443045756969),(989,4058720595412903002138),(990,539804122121293674883617906710),(991,10551929453568162258970),(993,86441775180659589822799886),(994,1117019165250486383),(997,869297544232173721),(998,3449191),(999,3481959),(1000,33853797224871843798065196),(1002,3579078221848289452046),(1003,4132561606655254822952),(1004,4132561611054912176172),(1005,1012672735531911519563734646816),(1006,135255031472278),(1010,309520072839573508968824930384),(1011,2072746),(1012,1135030266030686301),(1013,2515318406800869513226164955185184),(1014,968375087236792473),(1015,1135042910817575071),(1017,3449203),(1018,544996035031400504),(1023,37782916774043986778521632),(1025,106114483224733),(1026,13651153631026661179442),(1027,508960090113040416),(1028,37783211944482009621430304),(1030,614085967374912059343788261408),(1031,495446542653210650),(1032,3752530530693246216296961308573718),(1034,86446239720617418101612566),(1035,1824024375511933004),(1036,1108007568553459801),(1037,1135039060446101664),(1039,4243246583495850123290),(1040,3383667),(1041,4612231017211601191004),(1042,27716862011),(1043,16778690728),(1044,623997044508873637115116912755),(1045,7600743172038122463310),(1048,986406528377864306),(1054,10551893412126692392977),(1057,26297162157915291007500302),(1059,1080990367291924544),(1063,37783396470472290853380176),(1064,4058720593763769720849),(1066,495431696897146912),(1069,1108017464627658864),(1074,1499200),(1077,149735042619477029684782016964518719078406),(1083,9076635854412245549171),(1088,104576326557677776622018591),(1095,777502511240898437642916806682),(1096,11806461178465904492561),(1101,463919145969901590),(1108,963870386419859479),(1113,272370687326063521604055597087),(1119,8855365002463449587776),(1124,309512515282083774287235506198),(1129,4169459592355456983057),(1134,495444343361421334),(1146,8855274878243026100282),(1151,4989928379745182745546102921224218),(1154,74357977648666509967540339),(1155,309520072249192106574746091552),(1156,495431697165647904),(1157,1008899235867918369),(1158,1135044561695850610),(1159,4058693556219932827662),(1160,55497500119360690614915975041151205446),(1164,849264650346164774728439889952),(1169,37783396492986988307603485),(1173,9298280536463375671411),(1176,7708107968795989421022639869624376),(1179,7505368117057444026126415715549268),(1180,123323420671523352985853984),(1182,100949475365906288218857546),(1183,131956832059503),(1184,123314492321287588857249817),(1185,930978063257944152151251673116),(1186,9150621011627119288416),(1187,9150621011629736509529),(1188,13208413754460270542886),(1189,9150666047626010296409),(1190,5801383230797183359292692140400662),(1191,137453383573618),(1192,3449209),(1193,16510574751),(1194,2231320101369585359903599991373830),(1195,8264979067335235330075),(1196,8486150853280932290575),(1197,13023964301730452537376),(1198,3088737),(1199,94902890714778204033654824),(1200,36574286124865180886564896),(1201,8191322748760469225625),(1202,13872496542763753201752),(1203,8486484160886587252763),(1204,2892063),(1205,1126035159256580210),(1206,3088695),(1207,5801378280247059098713278701101073),(1209,10551893411576533925905),(1210,33249039117624152472944669),(1211,8855473062466563088465),(1212,10551893430268634284049),(1213,1080990366889271354),(1214,1107986123713880115),(1215,136355952591079),(1216,3547423),(1217,4464621029226963460152),(1218,37783396492997435882692637),(1219,8855419025868775497821),(1220,1392754),(1221,14430101663),(1222,4243246565351559192598),(1224,72543814246066556087255072),(1225,10551947470165694996494),(1226,11585118278274758623261),(1227,1008911880251637793),(1228,4612181467718820167712),(1229,123705729663121),(1230,34456378341592113233592338),(1231,9335137991966357586064),(1232,11437526296992653131814),(1233,7627097171416228316220263823319101),(1234,1117027959934697586),(1236,10551893411576601034759),(1237,2629947),(1238,309514328670813196232205615135),(1239,93702598165047054264844328),(1240,1035951073422860384),(1241,27506272503542194532073478),(1242,851266649557827642),(1243,4058720595413574082585),(1244,3121505),(1245,137454457438423),(1246,968361891486441614),(1247,113810192195738),(1248,272376128488520100196657659935),(1249,3514721),(1250,5111677288896685996264274927157265),(1251,1121530462734835865),(1252,4543799557759496850596632258363447),(1253,1139534415279661201),(1254,1035941174194331672),(1255,1139534414742790297),(1256,16711901399),(1257,2580767),(1258,892971),(1259,76169447916704787734986908),(1260,138003206561942),(1261,9076635854963142369395),(1262,1794218),(1263,4058553944632155430941),(1264,26297162157928485549760538),(1265,1292586425543950368),(1266,3383607),(1267,100063678832697),(1268,2629943),(1269,34759827421229969580310534),(1270,69291080491793935259281530243451936799),(1271,2810167),(1272,3449175),(1273,4612181446824810487834),(1274,103366404595865470422401039),(1275,13577871053491706396720),(1276,41875225666765077781346149044970577942),(1277,940872213068901044927098134600),(1278,28110587830386968389304326),(1279,1135039055815106639),(1280,1135044561158357158),(1281,9150593984536427307062),(1282,465525387689586840804952064356009705127951),(1283,3416445),(1284,1013397337870123150),(1285,13892698198),(1286,9150593972441799458873),(1287,326707297905905408453996042986470794067999),(1288,1139516820677722265),(1289,113811266027679),(1290,1139516820946149533),(1291,234211372765085711),(1292,12953485489),(1293,213310893555784),(1294,19109883729789301728219344560105709594),(1295,1080977170870689822),(1296,1080977173152391232),(1297,5866758247851269234711),(1298,1139534413736353945),(1299,14351814604369510408207),(1300,12765561280206010277919),(1301,114859537981668596111482906),(1303,794833071276280792522997563424),(1305,132504104698040),(1306,495428948319354906),(1307,139104731513051),(1308,136904298922070),(1309,3416411),(1310,117578587760862821385158673),(1311,74962293128634769458602077),(1312,53170438334111096570304130470648160262),(1313,106390084357094681826557981),(1314,139103322218524),(1315,1121502422705201312),(1316,135256105345193),(1317,106113609998393),(1320,14698537053),(1321,16108011631),(1322,103367622153040725921095702),(1324,1035941174596984862),(1325,8486367051903113371681),(1326,86748618844041565027631136),(1328,122060220588182),(1329,8892398124748231852202),(1330,284755831075917299109211815967),(1333,999886538719543441),(1334,871584748658467005220858331168),(1335,1080990369439408224),(1336,27808651527885493341773846),(1339,968361341596418201),(1342,3039543),(1343,1008893188151312417),(1346,127005942538291),(1347,37783396497499936803749944),(1348,16926990841650492131688462),(1349,3099395317538511470598),(1350,1918659564040838266886),(1351,13872496542762679066649),(1352,931005871798895159290219675704),(1353,135797337145398),(1355,4243246565901516333082),(1356,9335065933273478987933),(1357,37781330205425513064038426),(1358,37783101322549517166567441),(1359,76171218835662161023672476),(1360,1112502365711941710),(1361,3121467),(1362,74961665682618988334882871),(1363,8892393616199191494800),(1364,309521583664748076135027572765),(1365,8486484127351483146333),(1366,9529810983),(1367,1139548159443116093),(1368,34758831188952601950732314),(1369,139104395952309),(1370,135252212441174),(1371,16577388630),(1372,136351656190009),(1373,136352327213111),(1374,62481180028241742366485408990647296033),(1375,1695903),(1376,19647221500728248306376718),(1380,126456052400270),(1381,11585073225236054728730),(1383,4612181450124486393898),(1384,16577683610),(1385,9298276019114752237646),(1386,137454457438391),(1387,13960339615),(1388,1139534414742806685),(1390,2398324453952106733582),(1391,16510599282),(1393,1049465169229775018),(1395,106115020226720),(1396,8265123235304366096417),(1398,8043645186437167136801),(1400,11806479192865622130720),(1402,1826989),(1405,1747449987975569480),(1406,9150666050926826684472),(1407,29319808829438023770046493),(1409,7140032177226632345236223594078240),(1411,309504657042854804172140847118),(1412,16510673079),(1416,27506161805062804009533446),(1417,11806208973589243494429),(1418,10551803340134145040406),(1419,16980582514),(1422,16175079631),(1423,1121528813870252208),(1424,8486466127797655748697),(1425,10551947470165694996502),(1426,869298094524833945),(1427,14020088505352482938909),(1428,9150666050929243381857),(1429,7600878292668978028559),(1430,4058693556219932827670),(1431,4612181450124486377504),(1433,9150512881256066441231),(1434,127008023109782),(1435,12765709902292852490266),(1436,240188176272918688670088126495),(1437,284755528844466903997535723542),(1438,2878034390303264292870),(1441,26296202859679909463449626),(1442,13577312604388730871887),(1443,12987052816778052313120),(1444,1040433780786274419),(1445,1121523862846480534),(1446,1013431426622922866),(1448,9150593953747551846433),(1449,1842020078430904330),(1450,1126018116826349682),(1451,1139545958138691698),(1452,8855256894083166822423),(1455,9187586566719794389107),(1456,827043686681441294707860275270),(1459,846825948315481241548315213846),(1461,12986944727088460570656),(1462,11437733490063571353655),(1463,1842040971433844776),(1464,13208413754460270772294),(1466,9298276029012705771609),(1470,83566574952471),(1471,16175079502),(1473,131957033582759),(1475,12765561280205473407007),(1476,9076635854412983902323),(1477,7464233779847732961745848897241160),(1478,105563720261665),(1479,8855446076609973706895),(1481,132506990280809),(1482,139103724879986),(1485,14430109903),(1486,75564800543959236167942259),(1487,26297235985448724523532298),(1488,1135033563760001135),(1489,106114483200145),(1492,8892344075504718160017),(1493,4464607497534541529120),(1494,1108007568552960023),(1496,137455665037426),(1497,1126036807584383090),(1500,106114684551229),(1501,11806208973589243486237),(1502,2072817),(1504,139103322169458),(1505,8486430102296889712670),(1506,4243246565351491977242),(1508,4058720581118111186975),(1509,33248817612566334175174681),(1512,2048109),(1513,16913481968),(1514,1108007568621101079),(1515,12618009843415447429145),(1519,111829918476953286232129607),(1522,132503433461929),(1524,56831271429370115420857680558029373471),(1526,113643639274792353150722073),(1527,9150593986729276547159),(1529,14020088509751603241019),(1534,93696215650149293986603046),(1535,127008559800489),(1536,12322920488329584156742),(1537,1012735901500022914025269682194),(1539,37782916796570231252451357),(1542,1819510327235371014),(1545,1845914700889494800027447644577810),(1546,1711498158918238268),(1547,869298093652418713),(1548,123708950962321),(1549,104576326557677773400432651),(1550,309521583996848018457052586043),(1551,16913399995),(1552,111225787599531549473382477),(1556,234211372765085706),(1557,127004935708817),(1559,1035941176476033082),(1561,9224362949181804298354),(1564,137455665471710),(1565,12618090908207934595091),(1567,5719008637284275150903),(1568,123158187483167),(1570,15975443353523980730400),(1571,11806479192865622065184),(1572,105563586494497),(1573,1765467132310904838),(1574,8265123215508995792923),(1575,3320756248072293531654),(1576,127008090284239),(1577,9150566931048664883227),(1578,1126036808524021874),(1579,139102986281117),(1583,309514329630174497402702397472),(1586,65288783368158364753363089),(1587,123155771564063),(1588,123155906789409),(1589,284752808613717738307371589654),(1590,123154966257695),(1591,123709487833241),(1592,14899962010),(1593,14020088512500852293692),(1594,36574286124867380446691360),(1595,1842034374364004401),(1596,10551929453568162258958),(1597,1139516820946133137),(1600,86441553801713007995387935),(1601,1135043461982462112),(1602,1139548159443640499),(1605,8486466157489234174016),(1608,12618090910408166268950),(1609,12618090910408166268998),(1611,16913400027),(1614,75566165760667019000397979),(1616,16712081639),(1617,9187586561773535764649),(1621,136905708282071),(1622,777488611213829415970521333810),(1623,8191178615430451503246),(1627,106114013339790),(1630,1842004685268148230),(1633,1824007878944710662),(1637,139104597450940),(1639,14899970267),(1641,2878034390303264333830),(1643,9076883573835046453419),(1646,2023594),(1647,12987070831177367224352),(1648,106114214731921),(1649,1139516820744831129),(1650,106115020071065),(1653,128108541165735),(1655,127006546411689),(1659,16510599387),(1662,127005942538390),(1665,16980558046),(1667,11437499272096421175334),(1671,136904097595478),(1673,12617969311018801094687),(1675,139104932839607),(1678,16779190445),(1679,26296202859679909463449614),(1685,13909362977973501091862),(1686,106115288473654),(1687,187),(1688,58),(1691,123709622509688),(1693,1121502422235340957),(1696,12416532649),(1699,139104999547050),(1703,12550873257),(1705,1135026963334570077),(1706,1013397337601654926),(1709,9150287705671201398812),(1711,9150566928848098377817),(1712,36574175471427282584936465),(1714,14429905055),(1716,8265123232005697019962),(1717,14429708342),(1718,139104396050608),(1719,126456253825191),(1720,1035929631336038570),(1721,10671480848),(1723,1035941176878686272),(1724,284754017687187866718277197846),(1726,27506272503543844001349638),(1728,1035947774887977050),(1731,869298093652443279),(1733,1013431976714305625),(1736,13577348635934797389872),(1742,9298167939323516395550),(1744,12987016787981905428497),(1745,123709957988497),(1746,15101190289),(1747,4058720581117775577113),(1748,27808651527886044909617183),(1750,136349643120727),(1753,131955422388367),(1754,1080987069696835665),(1760,1117015863091470423),(1762,16510574799),(1764,1117015867252736089),(1766,7896134288640320413774),(1767,10551929459065653248025),(1768,122058072834134),(1771,1117024664486863016),(1778,8855419053355559501905),(1779,74355837817346209910947990),(1781,76171551016686865574215773),(1784,8855364996965891448886),(1785,65288783476248604570755208),(1787,14430101646),(1788,111225640025575109828288529),(1791,1892535),(1793,10551803340134145040398),(1794,9298086833846011830353),(1795,7600761199081552486428),(1796,9298194954321929101383),(1800,3288653839),(1801,27381350499),(1804,16711999671),(1810,9150693078025169600678),(1815,132502292406414),(1818,8043645193034236903457),(1819,517286689366230118061172669833153459150879),(1820,137455665397975),(1822,137453652009114),(1826,132502560956561),(1828,1139544861982597307),(1832,2535585955985303143781221217329166),(1834,12987016787981637378080),(1837,106115489833105),(1838,136355549864151),(1843,62476251402708055010567876863376916520),(1845,138005421367527),(1846,11437499272096421175318),(1848,11843372711803125203004),(1850,1004415972641783886),(1858,136902151184556),(1860,11811512359),(1862,85771571437601),(1864,16711950551),(1869,2535585955985303265378411156332566),(1875,1819518574713471015),(1882,106115489857681),(1884,13577312602188029632529),(1885,1013416029702013070),(1886,132506051010705),(1887,1824026575072108616),(1888,1837537373954220104),(1890,1842038771873669164),(1892,123158188507169),(1893,999887088878043281),(1894,869295894964731965),(1895,106390084321065885076029457),(1896,1751932692720738310),(1899,137455464046799),(1900,12765583798204147130397),(1903,1751930493697449994),(1904,55616786528941771532173456),(1905,15089684367317892415494),(1906,309521584070553912365539541018),(1908,27381252195),(1914,96768432914471),(1915,1013416031648391321),(1916,1107989424464371878),(1918,869291496448450713),(1919,13872496542763753201720),(1923,17833574498879822037737478),(1925,26106183779),(1926,1000367381845531651190460612648),(1930,1013410532143865998),(1938,1318502718391216521965959137943558),(1940,4058576462630694920209),(1947,11611021454),(1949,100616656527502),(1950,9335174032858675585177),(1951,846820508149126327687409426454),(1952,1139541007517220880),(1953,299616551934913580619228512281),(1956,139104395591761),(1958,9298140877039728304144),(1963,8043744286519219970071),(1964,11812552719),(1965,309519768837001462063827255318),(1967,9187564038827596390553),(1968,8302034753247350628509),(1969,19647258394216945615552526),(1970,76472675473257231524511897),(1972,118477903405421912725274630),(1976,1826986),(1982,9150512902143969075257),(1983,111829881506892948957519927),(1984,6789122479188201341017),(1988,130304208887976),(1989,98967926169768),(1990,6862891410292029530143),(1993,2056306),(1994,708177872841491411418101317646),(1997,1085473625417654417),(1998,7600770206280807202849),(1999,869298093987963033),(2000,1126023616599113886),(2006,9150512885652569923662),(2007,9150566947541339070491),(2008,9150422813660022513722),(2011,85772108308513),(2012,1004404977257005114),(2013,9298275989428407902297),(2017,9298086840441269624910),(2018,9298140900131283918875),(2019,9298239962829606887517),(2020,1139534415279677597),(2021,9298122867041077305433),(2025,76170370100764090078830625),(2027,1121518367503212694),(2029,1085473625686122641),(2030,284753715345052498618726211606),(2031,986375740105826446),(2043,139104932913374),(2046,136904701624539),(2047,136355549864119),(2053,76169927396920719559073873),(2054,8228072115124017766550),(2055,76171476923427309207920729),(2056,8855401009271242760281),(2057,8855139796093801996316),(2064,13892706334),(2065,118208171532312),(2067,14698537102),(2069,1400667868462891030),(2072,12765664862997775466522),(2082,136901614207129),(2085,614076293238047837977504382992),(2087,12323366350190788861966),(2089,100949475365900790123339790),(2093,135254830153814),(2097,534854781291855223646099546248),(2098,12765664863547799822362),(2099,103367400792108542871592982),(2103,9150512907648506642489),(2108,284755831075894781111074963487),(2122,106115422724241),(2123,1085494517749383337),(2124,1035927981665894568),(2132,1085473625686319257),(2134,859166961513258265664530341919),(2137,1837521980254511180),(2138,101716906614955),(2139,869298094256513184),(2144,6936809416135599331503817682403334),(2146,139103724880087),(2149,228711304773742),(2151,8855419042361449373723),(2152,4132561616001103700008),(2154,9150269686871960772624),(2156,284752808613717738307371589657),(2170,16980426863),(2174,8486511167094544711713),(2178,14966726823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcdc42b90a9119d 0x39b454380a3065e 0x101430f82a3027e 0x167c2f888f3104e) (w 0x16e44788587177a 0x8ec1ab413f8b5e 0x3bf4471841d119e 0x223481088571ae6)) (q (w 0x1620cac0af0146 0x2aec42b8efd19c2 0xa8c18f8e6d0ce2 0x190447886bd04ce) (w 0xc744e9813483db 0x10ec1bd88e701de 0x7b402a84052042 0x6a40ca85af0b96))) (q (q (w 0x22ec13388ed0b56 0x190435c86bd0082 0x1ae4320813f0b0e 0x86c2c285810d7a) (w 0x22ec0f48015043e 0x25b431a4015854a 0x11d404a8481056a 0x2a8c18e413f88fe)) (q (w 0x16e426c80ef0c7e 0x16bc47388e9111a 0x1aec291851d0a56 0x23c4479861f027e) (w 0x37dc18f8ca1177a 0x53c2c381b1043e 0x2394326857d0b0a 0x22ec0f48267002a)))) (q (q (q (w 0x37fc14340158b36 0x2dfc4764015802a 0x53e269881e827f 0x2f20cac1f30029) (w 0x6a623f8475094a 0x6a20f6c09520cd 0x2d120d4c547023e 0x3bc3aa42a38b12)) (q (w 0x239c12e8d2f1176 0x1aec35e8525085a 0xac655f888d03d2 0x215c4678ef7216d) (w 0x31b40ad8161065e 0x7a44878a3502a2 0x1ba21aec0ef1072 0x327426988e918da))) (q (q (w 0xd744738e3d0992 0x1540208abf111a 0xf0645d82b1081a 0xf0428c835d11cd) (w 0x10455f888d1176 0x34bc158840d00aa 0x238c1588145081e 0x1c543da86ca8563)) (q (w 0x23944788c790912 0x1afc4a788a50a96 0x22340a2840f026e 0x2c744748f93157e) (w 0x1cac1ac43c191c6 0x100c21685c9121a 0x43d447183c10d7a 0xac40f78f9314a6))))) (q (q (q (q (w 0xdbc43243c1832a 0x409c35e88e712d6 0x3e4c55f888d081a 0x9c41e0436f9176) (w 0x43d4479836f00aa 0x294c58e88e903e6 0xdbe47181950562 0x1724486801f06b1)) (q (w 0x103481386bd085a 0x3e4c0f7836f0082 0x238c0ca82b121ea 0x13641a29064803f) (w 0x239c472827101de 0x409c294840f0862 0x2c74474840d080e 0x136422283268563))) (q (q (w 0x14a447388e501de 0x278c4c943278a4a 0x278c098434589b2 0x38f426480df09a6) (w 0x103c1a288e70d02 0x1541388327028a 0x22ec47482b10082 0x294c47981f3163a)) (q (w 0x2afc446819521ea 0x792158c01f11c6 0x11fc34288e510ee 0x25406f8ad109a2) (w 0x1c7444685750262 0x2dfc64b41e58da2 0x223429281e518da 0x15410f82b1157e)))) (q (q (q (w 0x34c20f2c01f11c6 0x79410fc8e706ba 0x1541588abf111a 0x87c44641e591c6) (w 0x238c02a82b1157e 0x5145de843a843f 0x79410f852506f6 0x1b820f2c8e300aa)) (q (w 0x42cc05680a701da 0x1d642ba813109ae 0x87e368871d0dd2 0x92c5d1810b04d9) (w 0x87c0a88c6d1d92 0x1f544db887310ae 0x103c47488e711ca 0x101c28f85250a52))) (q (q (w 0x2afc44681e5081a 0x207a0f2c2b111c6 0x4a40938c910a6a 0x7bc822866e843f) (w 0x10ec27482291706 0x12044788f3d177a 0x26643ac856911e6 0x26dc3cd8857043e)) (q (w 0x23a447388e50da2 0x147c2928529081e 0x10420684070d7a 0x223400f82b103ca) (w 0x7e0ca88e3157e 0x111410b83550d1d 0x1e6c38e83af0e66 0x7962e886d10f0a)))))) (q (q (q (q (q (w 0x17440f289410165 0x1afc7b284b08167 0x13ec0cb89cb0cea 0x21cc0d788f3003a) (w 0xcd479d833711d2 0x1c38188cf0166 0x9ac45286d90dc2 0x2cb45e28755146a)) (q (w 0x7bc45d810501de 0x7c2e881e903e6 0x48c473819511d6 0x2bc0d488e48167) (w 0x34c2082c123054a 0x1864479421f81de 0x28d412e8337085a 0x233c45d82b18eaa))) (q (q (w 0x229400386730872 0x7a410f870d020a 0x654475801f0ba2 0xc9e74888f0843f) (w 0x20e4059821f11cd 0x7c026804b0092 0x120423b421f8082 0x32041a188e5068b)) (q (w 0xa14000873f04de 0x1d5451a809500fe 0x34bc45d80ef165a 0x17440f486d10e3a) (w 0x239c0ca88eb003e 0x2cc10f88e90a5e 0x124026804b1072 0x10400f83e70246)))) (q (q (q (w 0x120433188f28167 0x47c6b2847516ae 0x29ac41c411f8a8e 0x29542b480950836) (w 0x3e4c4b5854b11e2 0xebc152877d10ae 0x7c2e886d10f36 0xa0a10fc19511d6)) (q (w 0xcdc59786c703fe 0x23c458b88f309b2 0x229400380fb119e 0x1ac445d81e9043e) (w 0x1744473811f11ca 0x87e0ca88eb003e 0x12245a380092181 0x23cc58b88f114aa))) (q (q (w 0xc5c4678025066e 0x25ac12e80070eaa 0x87c35d86bd085a 0x1e6c4e186eb16d6) (w 0x23941d786d10d62 0x17440f488bb023e 0x239c0ca88eb003e 0x47e69780b3111a)) (q (w 0x28d41978c17036d 0x52c04a80df0206 0x184c42b81871aaa 0x23c42a388e5075e) (w 0x22947c981e712d6 0x1e6c29088e703d2 0x7c2e883e70da2 0x34bc45d819511d6))))) (q (q (q (q (w 0x12047e488f2830f 0x25451a889b066e 0x604504814d01be 0x233c55a84e510e6) (w 0x22ec0c380070872 0x47c47485211a5e 0x23ac00f85d103d2 0x22344738041032a)) (q (w 0x6040a6411f8166 0x266431741b78a42 0x1dd41f58b110ff6 0x122424384830376) (w 0x240db88e916d6 0x11148338873012a 0x239427283af0e66 0x1040038d65119e))) (q (q (w 0x1b443c2879b0f16 0x6ee2e886c90fe6 0x288c0a3817b10ad 0x250442b417b812a) (w 0x23940da8a770dc2 0x23a40bd9067056a 0x3c407288731412 0x2f1413380df004a)) (q (w 0x7cc45d81bb114a 0x1b243da879b0dca 0x223408f86910da2 0x7c2e881e90166) (w 0x239c020819511d6 0x3cc84a88388167 0x419c44d804712d6 0x14ac47488e512aa)))) (q (q (q (w 0x52c50486bb0d7a 0x1b443cd81510082 0x295447240478ba2 0x2ec4474854711e2) (w 0x9747c9818712d6 0x3dc45d8755178a 0x1b443cd804701be 0x7c2e881e9114a)) (q (w 0x239c020819511d6 0x14e447440478166 0x37c25e8a0907f6 0x19cc21c88bb0562) (w 0x1b44239878b088a 0x233c47283af1136 0x7a402380071aca 0x654475801f0ba2))) (q (q (w 0x11e05988e70082 0x22c6248f1511d1 0x1394698408b800e 0x21cc47381e9119e) (w 0x654475801f0ba2 0x3ce697825281e3 0x70c038843700d9 0x92c42b8229007e)) (q (w 0x3cc4748e8d02d6 0x11c439808b01e2 0x10400f83e7032a 0x22ea01fc0b302a2) (w 0x10b412e83250eaa 0x1b443c284c10e66 0x148429588e911ca 0x53406f86bb0d7a))))))) (q (q (q (q (q (q (w 0x7a401f8095028e 0x654475801f0ba2 0x2cc0a888e70082 0x3b240af80c4807f) (w 0x11e44688e918d2 0x92c1ef8d6f0451 0x3a44254906280db 0xacc00c81d51576)) (q (w 0x30a00cc1b10386 0x23c6f980d5094a 0x30c7c0889a80e3 0x307c45d408b91ca) (w 0x273c04581a90d36 0x5442e8807100d6 0x91c0d7808f114a 0x9941a4406b8482))) (q (q (w 0x36442c482010d16 0x6fc15988f10366 0x1ac16583010cce 0x91c47681af0502) (w 0x8a4717822d0482 0x1c8430a81570032 0x544452806d119e 0x1a4440087e3111a)) (q (w 0x174402386c90dca 0x13ec08d401991d6 0x28d419b832f11e6 0x6bc0478d2f1176) (w 0x233c390861503de 0x11c00c80071e76 0x23ac00f85d103d2 0x20e44468151032a)))) (q (q (q (w 0x1340258129024e 0x2cc01f888d0092 0x1b200cc041003e 0xcdc467403f800e) (w 0xdec479803f146a 0x1852035c8bb008e 0x1ac0238363007e 0xfe4468041024e)) (q (w 0x21412e812b0ea9 0x2bf2023c5d1085a 0xb2c7c484890bf2 0x40347c588f10b52) (w 0x215c79d82fb058a 0x15ec452809504ba 0x7a43df870d0eaa 0x1744368871d1176))) (q (q (w 0x1af40ca88eb003e 0x42cc20886e880d7 0x4ac267889b09a6 0x30ec370806b01be) (w 0x12d402086bd008e 0x20e401f804b009a 0x7a400c888d0092 0x1b443cd8d2f1176)) (q (w 0x23ac00f83af0ba2 0x19dc35f4047832a 0x163447988a5066e 0x134c27c87bf146a) (w 0x134426480ff01be 0x12441c803f008e 0x22ec0f48019111a 0x1744368871d1a5e))))) (q (q (q (q (w 0x1a040ca88eb003e 0x2541a240478032 0x37c269870d0b1a 0x148c34084d10992) (w 0x20e401f804711ca 0x174400c888d0092 0x7a40ca801f11d6 0x11e3408fa0807f)) (q (w 0x64697803f11d2 0x16bc34e85f4807f 0x233c00388a5178a 0x28d43aa833504ba) (w 0x37c07c88730a06 0x17440f484d10992 0x22ec29388eb003e 0x65400c803f01fa))) (q (q (w 0x1a0400c406b8a62 0xdec4f988f280db 0x37c07c88e910e6 0x22ec03684d100d6) (w 0x6401f80fd0a4e 0x23ac00f85d103d2 0xcf44394019832a 0x31c406f80f9146a)) (q (w 0x17440f4837b11e6 0x22ec29388eb003e 0x42da01fc19501fa 0x23942d0832302a2) (w 0x2c5c0e485f511e2 0x233c00388a5178a 0x270c197833504ba 0x140c3688a350eaa)))) (q (q (q (w 0x37c07c84d310e6 0x23a434084d10992 0x3f429388bb007e 0x23ac00f85d103d2) (w 0x13e407f403f832a 0x1064280406b8992 0x1ac29188e50a2a 0x6400f819511d6)) (q (w 0x1b601f8fa111d2 0x1924467832f1cb5 0x1c634888130d8e 0x14dc26780df0261) (w 0x1c4439408589a6 0x17ec2dc8085164e 0x106c4768839049e 0x239428a840f0832))) (q (q (w 0x1b443c5871d0a46 0x1c62e886911026 0x2e346368fdb17a5 0x3fc06980df0262) (w 0x1b4479807109a2 0x1744368871d0f16 0x223400c88eb003e 0x3e8447481951176)) (q (w 0xfe6978681007e 0x17441d7871b0da1 0x1c619b88f280db 0x2ef479d8bb31219) (w 0x20e46b981ef1f26 0x145420c841b11da 0x233c3e1888d156a 0x1e2c38e8019000e)))))) (q (q (q (q (q (w 0x239c69788bb0da2 0x23ac00f85d1007e 0x216697867b032a 0xf3420a80b12181) (w 0x14542448a5507a6 0x239447883af00da 0x10e42a3854b114a 0x1744368879b0f16)) (q (w 0x239c00c88eb010a 0x2160ca801f007e 0x3bc5c68bc50575 0xffa045c88d1326) (w 0xf4472808f8a56 0x13f4402811d088a 0xa8a01ec8e711e6 0x2ef42d788ed0b72))) (q (q (w 0x291c478803d0cea 0xc5c439832f02fe 0x2f1413380df01ca 0x1f8c2988007114a) (w 0x1bac36487f30d22 0x21404581ef0d62 0x34bc45d86d10e3a 0x174400c803f11ce)) (q (w 0x7a40ca88eb003e 0x1cc0eb81c2807b 0x23940be82291aca 0x145441c8d73045a) (w 0x16e420c825f0bda 0x2ef42d788ed086a 0x23ac2e883e70cea 0xffc13e40738a62)))) (q (q (q (w 0x16bc47286bb0a2a 0x99c2dc80df1ad6 0xcdc56786c7146a 0x21cc03988f309b2) (w 0x22c01e88cf09ca 0x1c743c587e3010a 0x34bc45d86d10d22 0x23ac00f85d103d2)) (q (w 0xfc4738019032a 0x23c40b986d2807b 0x1ce7488d6b2046 0xebc03684bd08e5) (w 0x20e404a807311ca 0x14840c0818b0292 0x28d406f80ef111a 0x1744348875f066e))) (q (q (w 0x10cc57e407391d6 0x20e41c284810952 0x58451a855b0aba 0x264c07781510e42) (w 0x22ec368871d111a 0x36cc1b54085919e 0x2f046b58bbd1576 0x103c28a88e51d22)) (q (w 0x74042818115b2 0x21cc03988f309f6 0x1b443c588cf09ca 0x7645d88eb0ba2) (w 0xd9427d8369216d 0x28d2039c18d142a 0x94c072821b1772 0x22ec47585d110e6))))) (q (q (q (q (w 0x23a4697801d031a 0x6401f88e7007a 0x2160f48195003e 0x361a039c67500e5) (w 0x37c18b8ebb065e 0x6340f48bc504ce 0x79c64185f48117 0x214039808b1f26)) (q (w 0x1bac290818d04f2 0x22ec47585d10d62 0x34bc00e8007114a 0xfc473803d11d2) (w 0x7a40ca801f0032 0x4d45e2810480e7 0x2294039888d01de 0x34bc45d801d000e))) (q (q (w 0xf447486d10e3a 0x174400c803f11ce 0x7a40ca88eb003e 0x2b4c2e78376803b) (w 0xa241e281d0807b 0x1ed42a283911caa 0x15ac30440738ebe 0x3bc35588d0810b)) (q (w 0x1dfc7dc408b866e 0xe74697808b0167 0x6411340c3865e 0x34bc0598e510082) (w 0x14bc2308ca10186 0x147429585230a52 0x1aac471401984ea 0x34bc61780ef0187)))) (q (q (q (w 0x6613a85290032 0x174448b8ca11229 0x14a400c88f70b9e 0x173c48b40198a46) (w 0x547b840c591ee 0x2ef449f40159a5e 0x14a400c80151742 0x180c6d48d80802b)) (q (w 0x30bc19b8711135a 0x3dc46978d7703d2 0x2ef45d08d1d1d0a 0x6616586bb127e) (w 0x14bc13a80151942 0x14a4291851d0a56 0x545ff801881a7 0x1474295852f04ea))) (q (q (w 0x44a078c5290a46 0x216413380f3813a 0x2cc07786ab114e 0xb2c17783011a5e) (w 0x3dc07881ae81ef 0x9d400a80d3018a 0x147429585230a5e 0x351a078c4610a52)) (q (w 0x173c48140fd8d76 0x3c40f780fd126a 0x3942078c52901a6 0x8a405980410116) (w 0x3a140d781bd1a9e 0x31407b80f115ea 0x118400a801901a6 0x14ac29185290a5e)))))))) (q (q (q (q (q (q (q (w 0x238a00ac2750a3a 0x22e1db80198a52 0x1d6c5d085d11555 0x168c2288d6d0167) (w 0x328455980b281a7 0x22c06980f1835e 0x5426985230a52 0x13644ff875a81a7)) (q (w 0x76c43a40f7818a 0x31426d80f718ae 0x5426980d31a3a 0x5629185290d76) (w 0xe441698de71149 0x14f442c87c10ed2 0x1af42408471094e 0x1a0c33640d38a52))) (q (q (w 0x6bc11686bd01a6 0x93446882490486 0x34e29480150116 0x1d7c04e8715025d) (w 0xc041c888a710b2 0x234406982cb05de 0x90c124824d035e 0x5411682750a52)) (q (w 0x34e13a86ab0116 0x1aec102820d0655 0x77c2c181a081fb 0x3fe29486bd03a6) (w 0x37c07e80cd035d 0x5407f86bb01a6 0x34e650808a819b 0x1aac468802f1535)))) (q (q (q (w 0x2ef40778ba1049a 0x14a406680d3185e 0x175400a822d04ea 0x148c473402f8116) (w 0x134c12180f0819b 0x22c07f80cd005e 0x23a42918529002a 0xb6407940158a3a)) (q (w 0x4bc4b48b02805f 0x148c29480950172 0x22e3c3801504ea 0x1f02069c28f19f9) (w 0x22c5818fc5188a 0xa6c66580d30172 0x1af443281c11df2 0x5413a85230a52))) (q (q (w 0x1b2a045c3110f0e 0x270c4d08067002e 0x1d9c37789e50df2 0xe4476f875f0eca) (w 0xb5456e82671512 0x20fc455841b0092 0x1664075891b11aa 0xc7200bc31101de)) (q (w 0x2cac13389a1155a 0x1d3c09880411666 0x22da033c71513ca 0x134c51f8ab305aa) (w 0xe447be85ff0e8e 0x3c6033875f188e 0x234446a82210d55 0x39c200bc01701e2))))) (q (q (q (q (w 0x2cc5d08c47066e 0x22c3e28d77177a 0x148c294852f002e 0x5413a851d0a56) (w 0x93412781af0f0e 0x5e11682430492 0x24fc35e91051c49 0x14a400b80150356)) (q (w 0x19c3af83908117 0x1a92033c8d120de 0x211446d86990092 0x286427480670b9e) (w 0x1474295852f0116 0x314077822d002a 0x9d42948523002e 0x19c5c48dd680cf))) (q (q (w 0x14bc35e8017127e 0x147429585230a52 0xba00bc311002a 0x2cc355402f84ce) (w 0x174449f8915177a 0x1e1c00c8dff00cf 0x22e294852304ea 0x2452078c451035d)) (q (w 0x3bc2cc85d11bfe 0x148c13a83110116 0x4b2045c5290a56 0x2382079cacb1356) (w 0x2acc442886919ca 0x1aec68e8451035e 0x261c1b28f9e81fb 0x3f446d886301ee)))) (q (q (q (w 0x2d1c18640fd89a6 0x3fe38e89c30bb2 0x1d5c4d08e890639 0x44c07f81058e92) (w 0x99c01780fd05aa 0x13642e8803b0b9e 0x67c47386ab09b6 0x14bc13a80170116)) (q (w 0x14a4291851d0a56 0x347407840fd8f0e 0x229407e8933147e 0x174401d88e70d56) (w 0x22c0cf86bb0b9e 0x14bc13a80150f0e 0x14a429585230a3a 0x7a41ec8d068077))) (q (q (w 0x10411482270362 0x2344082871d0262 0x229c133890120de 0x110424b8a8a81e3) (w 0x14f429f83d30052 0x270c0988b871db2 0x3f626d871d0f0a 0x88c16581b1055d)) (q (w 0xc7419781e9073a 0x99c3a487571596 0x3f41288874820b 0x6c05580a5020a) (w 0x229c017885901e2 0x67c01d8e751202 0x14bc23080170116 0x147429585230a52)))))) (q (q (q (q (q (w 0x563c3801504ea 0x232c7d88f4310a5 0xfc476f8132802f 0x270c5b5853f1436) (w 0x1f4431c403b8e3a 0xec3b3880b0722 0x5600a8d308077 0x203c014844b1679)) (q (w 0x1e14481875b166e 0x18dc386408b8da2 0x17644a086310aea 0x6447386d10e3a) (w 0x3c62918275002a 0x10441fe83d50dd1 0x144207ec6d10f16 0x38c109811d809a))) (q (q (w 0x47608e813081c7 0x17bc2f6820100e5 0x2e4253847a823f 0x11ea093c0f110ae) (w 0x3bc45c41478172 0x17f4476414b91aa 0x1aec2d88f4d0482 0x5ee30b81af09a6)) (q (w 0x1fa47a6818f0235 0x9cc1488293190a 0x106c269817b201a 0x1d64403858d081e) (w 0x51c2408dff0b52 0x14bc35d80b90b6a 0x147429585230a52 0x215c0938019002a)))) (q (q (q (w 0x14cc08e40b981e2 0x476386811b8262 0x341dd86d515f5 0x3a425d83fb07fa) (w 0x1e2c06681278bb2 0x1ba43ac86d10e3a 0x5ee13a80150032 0x3d0441a8e49106d)) (q (w 0x33c30e8bc51e9a 0xd5c1de877b03d2 0x384415682290456 0x1cec2b185790362) (w 0xeec1e283fb096e 0x3344cc8afb168e 0x1b8436a87c90ffa 0x2ac05280410096))) (q (q (w 0x5ec38681310e1e 0x14ac29782750032 0x1ed428e85290a46 0x1b443c5871d0d22) (w 0x115c36487f30f9a 0x33600a87590dd2 0x134c1ad81f30cf1 0x5ee36c8f68819f)) (q (w 0x112c3d48aaf0ef5 0x33c450817b00fe 0x22dc3868131009a 0x22ac4cc85d9024e) (w 0x3c405c86bb019a 0x14ac29782750032 0x147423085290a46 0x1b443c5871d0eb2))))) (q (q (q (q (w 0x1fe00a86e909a6 0x22ea066c0b91149 0x8445ce8f59121e 0x1aec0d6820b042a) (w 0x5ee84b81ae819f 0x5ec0c0c24f1071 0x2b8a0bdc40f11da 0x103c12485fd003a)) (q (w 0x106c0bd88ed035e 0x16a2067c419019e 0x2cb445d417b8356 0x61e00a8275012a) (w 0x130c0f48bc51ad1 0x1bc30783eb1eb2 0x63e36887850e3a 0x22ec47881b117f9))) (q (q (w 0x63c1288585119e 0x5ec358874b0d7a 0x33c207824f0bfa 0x3c442b80cd00fe) (w 0x14ac29780150032 0x2e429485230a3a 0x12442c6417b84ea 0x5ea0d0ca1b032b)) (q (w 0x1fc20d88391a5e 0x46c256417b8032 0x33946978699219e 0x1e1438e8411082a) (w 0x215c06680cf0da2 0x9d400a80b901e2 0x14a4291852b0a5e 0x1fc20c817b0a3a)))) (q (q (q (w 0x261c07140cf8032 0x124450d40e390fe 0x38a08dcedf0686 0x105420c817b019e) (w 0x9d400c878500fe 0x14a429786d10e3a 0x5428e852b0a46 0x1c742ec811a819f)) (q (w 0x6543bb40e38da2 0x13407486e1000a 0x24cc07185750e1a 0x176420884150832) (w 0x412a002c6d10e3a 0x17ec116824f049a 0x9d400a80cf000a 0x6403f841b081e))) (q (q (w 0x106c0c04005819a 0x63a067c01900fe 0x20e4150818718ca 0x3d7c7c483010c4a) (w 0x215c58f8a63094e 0x9d400a80f10172 0x33c2fd80050bfa 0x14a429780cd081e)) (q (w 0x1fc20d851d0a56 0x1669785230032 0x104420a84190239 0x5636887850e3a) (w 0x1fc20c800511d9 0x71411e40058032 0x2eac4d083310666 0x144734019825a))))))) (q (q (q (q (q (q (w 0x1628e88e90a46 0x1fe120823f132d 0xe8405cc24b04ed 0x14ac3c38b8d02a2) (w 0x3e3444440cd800a 0x33c1748ab0819f 0xd8410382230362 0x2b9c1d181af0596)) (q (w 0x544085832f0f96 0x2e3405c8007114a 0x14a42978787019a 0x14ac002851d0a46) (w 0x14ac002878703e2 0x2e62a38adf000b 0x285410e867506d1 0x144a066c15102a6))) (q (q (w 0x23cc24d80cf8c3e 0x1c45280cd11e2 0x23605c810d011a 0x21ca05cc0510299) (w 0x199a046c16b011a 0x3c61338a971496 0x95c7db8d3b0581 0xb02046c151011a)) (q (w 0x20e2086cd3b04ae 0x57c4468175011a 0x1364772408d90ae 0x214c43480ef04ce) (w 0x46e197834f06ca 0x233208ec08d11d1 0x21ca067c8cb019e 0x26320a9c83902ce)))) (q (q (q (w 0x151c478809505b2 0x118423a8a3908ee 0x23ca0b3c8bb000a 0x462066c0cd0c36) (w 0x151c4d2861116ae 0x128c69b82d9019a 0x1c45281670902 0x4740a8827910ae)) (q (w 0x1466e8474819b 0x7466e4119803a 0x92c0288226823b 0x142c475416b803a) (w 0x5ac0a980cd0ba2 0x120408e847f012a 0x1455f88e30232 0x34bc42b8007114a))) (q (q (w 0x19546a0830e819b 0x3ad414b8327003a 0x54e003815107be 0x56e446815b1071) (w 0x23a4066885702a6 0x47423a408d811a 0x3360468005094a 0x33945d18ce1035d)) (q (w 0x2eb47364153811a 0x31a20b5c0050c36 0x33425780cd02a6 0x54e6718a10819b) (w 0x3b820bac151011a 0x352088cb250222 0x2b9c1cf829d00d2 0x33405b8151137a))))) (q (q (q (q (w 0x1a604682fd0356 0x34bc085811113ad 0x144b180b706da 0x741c9822281ab) (w 0xe841268a008217 0x70c0a8801d0216 0x1ae432680070606 0x3340ba806901aa)) (q (w 0x2dc23f808d02a2 0x1a60468005019a 0x230a046ca5b123d 0x42d411540b782e2) (w 0x1a476440cd8452 0x42e0c1892681ab 0x29aa088c4f70995 0x5dc41c88572046))) (q (q (w 0x1447488cf02f2 0x1204628417180d2 0xcb40b9885682eb 0x47403488cf1072) (w 0x5ee252847682f3 0x157a0bcc17902e1 0xc7a0c0c151000a 0x15720c1c01d1c8a)) (q (w 0x23cc0c1861b169a 0x14140b4887315b2 0x1405d88cf11e2 0x120442b806902a2) (w 0x31bc0c0899b0946 0x59c45241699832 0x10bc42b8d650306 0x8e472e88ea82cf)))) (q (q (q (w 0x128c69b88ed0e3e 0x5a421981670902 0x5e40b8806918de 0x59c034825882cf) (w 0x1aa435c87dc82d3 0xcdc04a88f3148a 0xe141978107131a 0x22ec207838713ee)) (q (w 0x2634092888c820f 0xb5419341718712 0x41c54b81710716 0x22ec348875f0fc6) (w 0x129423a410782ce 0x1a400286510e42 0x5e60b381a902e3 0x23b40348107119d))) (q (q (w 0x10cc0b38171114a 0x10cc0b48179063e 0x5a63d2888c820f 0x5c654b83851319) (w 0x59c034810702d1 0x41e03481671d92 0x5a206ac16701a9 0x1a408380d5085e)) (q (w 0x37c5e240d582ce 0x59c0348720820f 0x14252855e82f3 0x3b240bc80d502a2) (w 0x416a034c16700d2 0x193406ac00508c2 0x5e6498863882cf 0x3e4a034cd2f00d1)))))) (q (q (q (q (q (w 0x22ec6b288a501e2 0x23c06f809502fa 0x60655f8182811f 0x23c416c898d16a9) (w 0x23c08688bb114a 0x359404a90230302 0x5f400280b902fa 0xacc1168ef4811f)) (q (w 0xb4c6d380950e96 0x14442b814d0d62 0x233c55f81830d5a 0x23a4452801d011e) (w 0x34bc6b2817d000a 0x1ce420a862a811f 0x198c39285530a0e 0x1eec19b84d91332))) (q (q (w 0x1a443af86cf140e 0x436002847e8173 0x69c29b81fd0c91 0x181c3ba85e90bd6) (w 0x17a20a6c6271842 0x534211845d0d12 0x200416b82cf0c6a 0x1a443fa8a070fc6)) (q (w 0x1c320a6c4890d9e 0x114a002c00517aa 0x344c2a083b9001a 0x347c01280af18d6) (w 0x1d244e1879b1686 0x15020bec26706fe 0x3b04859846d0772 0x2c15a418189ce)))) (q (q (q (w 0x2bc38a89e518f2 0x61e0268cbc8307 0x70a0c7c9c30519 0x190c0038ceb1946) (w 0x3a6074870c832b 0x215a0d4c2670569 0x174406e41ab8916 0x39c0e38372835b)) (q (w 0x6ee3df8e6d056a 0x3bc1d983f313c1 0x6f648d8901088a 0x7264f0857120f1) (w 0x7460a5881f11a9 0x150a0e9c3370e99 0x40425d80ef0006 0x40622287991676))) (q (q (w 0x5bc14683db02f9 0x230473687491386 0x1d22080c1011156 0x436473683ed031e) (w 0x63e199866082fb 0x27d20ebc95b19bd 0x1d6436885750f36 0x1f45ef8c9283b7)) (q (w 0x136433184450c3e 0x337c3da88210f2a 0x1b84709855083bf 0xfc42a041f19afa) (w 0x7ce1fa86570266 0x1d620fec9690a79 0x94006858d13fa 0x1e6c235870d0aea))))) (q (q (q (q (w 0x744ee42058da2 0x82e10288dc840f 0x1e6c47c820508d9 0x247a102c6d11136) (w 0x81610288fb03b6 0x2bea106c2f913b5 0x324c1dc80110ee6 0x1b442c687590f36)) (q (w 0x8145e188dc8023 0x8462e788e2840b 0x84e003823f098d 0x12c098802d00d9) (w 0x300420a846913d6 0x2b44c089f10f12 0x1b2435b858d0eb2 0xebc2e8889b0d62))) (q (q (w 0x86e05788a4842b 0x8760dc86df0e61 0x4c210fc9571225 0x1c743dd903119a6) (w 0xb82110c6d10f0a 0x91e73682438706 0x1b6402580eb0b49 0xad416b81b90e5e)) (q (w 0x1ac43a582671cda 0x9261978c3e8373 0x32c45e81f31171 0x2ef447941f3815e) (w 0x1d7c0c18cbc84a7 0x99c63b8c470632 0x2d246eb4257866e 0x3bc57d809284bf)))) (q (q (q (w 0x2fbc24380af088a 0x311a132c8e51406 0x1da43a586eb048e 0xfe01f85b684e7) (w 0x24420d4c0af0351 0xf1c20c8483090e 0x2fa213ac93d075e 0x24f41e3841907aa)) (q (w 0x9e600e8f7084ef 0x3f7213ec01d0b6d 0x2d4c8594281815e 0x4600881150f76) (w 0xa0e0578215114d 0xa1647d88071251 0xa12147c2830409 0x2302102c2050506))) (q (q (w 0x224c48e883f153a 0x2cbc1218af08507 0x1b3c3a886910ebe 0x22dc64088cc850b) (w 0x53c2b04291923a 0x324c2398481024a 0x1114368879b02a2 0x2bc0de88ca829f)) (q (w 0x4460d890e837b 0x1e1445688a104aa 0x45410f40118da2 0x1c7400880af0f7e) (w 0x232a008c8e50da2 0x1faa08ac8a11392 0x33f2149c489056e 0xdc464040cd819a))))))))) (q (q (q (q (q (q (q (q (w 0xee40098452852f 0x11b468982b30d96 0x139c07589e51386 0x1a7c3af87671232) (w 0xb5419b86d304f6 0xa762c4814c8537 0x22ba150cd9d0bc9 0x2c1c42442a38ba2)) (q (w 0x1922156c8cb113a 0x2402158c3231372 0xa6a160c3c70646 0x1cb44d7429b8912) (w 0xb2604a82c8858b 0x3360e080d30199 0x228443686a31155 0x1ba41f584c281a7))) (q (q (w 0x34e06988ac859f 0x4c404a80410199 0xb4e368871d0e1a 0x232c4508b4701c5) (w 0x38e36889c316d6 0x22da00cc2670031 0xb3c06084d901fe 0x1b4438e81310e1a)) (q (w 0x22b4369892685af 0xb5c46b88c3124a 0xba607788ba85c3 0xb82071c0e31185) (w 0x432c51d8dff05d2 0x2ef435887690246 0x2cdc1f5884e85c3 0x6fc62582b285df)))) (q (q (q (w 0x235c50686d9066e 0x16944d4804b05de 0x1d2c07788a5015e 0x432c51d82170d62) (w 0x18f4368879b0e3a 0x6fe03488e50246 0x88c19b81e91469 0x93c0df81c110ca)) (q (w 0x42c07787a50ace 0x48c17080b7177a 0xcdc56541bf91ce 0x70646f88b51276) (w 0x1d7c45286d311e5 0x3340e088cf104a 0x432c04a80410ea2 0x3bc5de8b2d121e))) (q (q (w 0x143a066c1231176 0x28ec3cd84d30902 0x432c368855d0abe 0x1a447287a50866) (w 0x6fc09180cd02a2 0x336473859d04f2 0x30649280c10d55 0x232410782cb1509)) (q (w 0x6fe59187170ea2 0x3b424b84910075 0x1aac63a833f0682 0x233430f84d90e22) (w 0x232c4508665177a 0x17542b388c31172 0x88e0e282c48077 0x1d9c3a483911a0e))))) (q (q (q (q (w 0x44c199833101fe 0x22dc13382d501e6 0x3fe07786ab09b2 0x22b4170c33701e5) (w 0x3fe07780ff124e 0x2384177c4d90d55 0x2ef406080ff11ae 0x159c6ff803b01de)) (q (w 0xfcc421403b819a 0x2bc85684c507ee 0x11140778dff114a 0x1a447280b70c7a) (w 0xee06681230076 0x3bc19b82c9037d 0x229403880f28183 0x2ef446788f101de))) (q (q (w 0x2292038cdff1176 0x22ec4788dff0f5a 0x1e94219855d09a6 0x1c40a8806911ca) (w 0x239201dc2790076 0x22da038c8c303e6 0x2392066c8ad05de 0x25406dc0af01b6)) (q (w 0x239c01d859c81ff 0x5d60ba88e48077 0x240445386d31205 0x23320dfc8d1117a) (w 0x7ce46586650c36 0x1012164c03b11c5 0xb542e342f9881e 0xbee501848904ce)))) (q (q (q (w 0x229a17ec4890501 0x240c19b80c101e6 0x234445e85991202 0x30447943018246) (w 0x2ef445d88cf061b 0xc460208a0a861f 0x1d5c38e89931902 0xc9607788b50382)) (q (w 0x229447982e1119d 0xc3c45d80ef064a 0xc0601d8bbd0602 0x2b52187c9c30a79) (w 0x25ac13c83010c32 0xc0618086470c32 0x2322192cf931219 0x2aec090432b815e))) (q (q (w 0x22ec20688a511e6 0xc041648dff119e 0x3af2090c8e704f2 0x3af43d242c984f2) (w 0x9e401d812111c6 0x222090c25f0077 0x2424333899904c2 0x173c20c8bab01c6)) (q (w 0x199446188c70922 0x264445e88cb1142 0x98676f86dc84bf 0xccc1988027046e) (w 0x1d54459890f165a 0x24cc13385cf0f52 0x23b2180c0ef116a 0x193423e432d8076)))))) (q (q (q (q (q (w 0x15a4240809511ca 0x173c20c8807165a 0x9e401d8301065a 0xec090825f11c6) (w 0x12c11b886a868b 0xccc055890f1756 0x99c07981130b9e 0x22b450689251242)) (q (w 0x97c077834511f2 0x97e47381210076 0x30416985cf10b5 0x238c13c80ef0c9e) (w 0x422060c03b1176 0x1044528abb16da 0x173c358890f0e96 0x42606088bb065a))) (q (q (w 0x13ec0c984a50ab5 0xa6442c890311ca 0x3cc01782e11686 0x2404453906f04ce) (w 0x30445d80ef0212 0x306473827904be 0x42611d84270a99 0x97e2408c510195)) (q (w 0x1a9439482350e45 0x1540208845121e 0x3cc50783330662 0x231c86789330d32) (w 0xf9c01d85671162 0x230a079c1210182 0xb4e46586650bbe 0x289c591434584be)))) (q (q (q (w 0x11543fb89811326 0x1a921a4c2670dba 0xd241688b430622 0x8ec18c83330662) (w 0xc4613380ef0ace 0xa0483c8f0b04c9 0x99c49288e5088a 0x5d42ef4265916a)) (q (w 0x20cc420838f02eb 0x2bc06388ac8693 0x2c8c6fb88e505f6 0x1d9c02087151386) (w 0x8ec1c886a50ebe 0x3bc09189e70692 0x9e420642fb868a 0x23c417d8055068b))) (q (q (w 0x3ce09080c101e6 0x22ac1c782d502e9 0x3cc48d89171226 0x3ce09080c10076) (w 0x12941338b7d0225 0x2d0a089cc51114a 0x44c47288a504ce 0x30445d80ef1572)) (q (w 0x30647380f30242 0x22ec077821102e1 0x3ce03488e5015e 0x230448d82d51319) (w 0x229405780f3018a 0x239401d832d0242 0x103201dc0c100d2 0x48c4cb80f380aa))))) (q (q (q (q (w 0x44e13c803b0182 0x4860b08da31071 0x9e4089803b0182 0x1c5c32c84a08077) (w 0x3061408c811686 0x17ba01dc03b119d 0x1672039c41900e6 0x191c4bf403b8076)) (q (w 0x5d6323896a8227 0xbee20884e70a7d 0xb6c37184931271 0x32f476042db85f6) (w 0x270c29f812f168e 0x1d9c1f8804d0e2a 0xcdc6238f630ebe 0x125c11a870a865b))) (q (q (w 0x7cc5d58bc907a2 0x233433288a11196 0x19345ea86688693 0x257431c434f84f2) (w 0xcfc38587d10a7e 0x1f4a19fc961092e 0x1c441aac5971d7e 0x8bc11a833f0ec6)) (q (w 0x1c42408497069e 0x233430f834912c2 0x199445088cb0ace 0x230c45e841b0092) (w 0x37fc2ea8835177a 0xcfe091806a80e3 0x2ac36f434984f2 0xd263408348869f)))) (q (q (q (w 0x7e401c43598076 0xc5c03282fb0de2 0x1d3c37c89c31dbe 0x1d7c3b2876701d6) (w 0xcdc62382ad1ec6 0x24ec133841b1582 0x48c45a88491666 0x2cbc5d588b68073)) (q (w 0x1941f1853e83f3 0x32f437c89c30eee 0x1d943b384970922 0x19a41c889c50156) (w 0x212c70282d50d4a 0x1f1c49b4065916e 0x1ddc3ba87910dfe 0x2d1c07584e3074e))) (q (q (w 0x270c0988c7305f6 0x1d9c38a8821140e 0x187c623875f0ec2 0xcb2032c065066e) (w 0x2cac15c82e10256 0x48c01c81f900ca 0x196073834e8073 0xcdc2e9874f0056)) (q (w 0x1d7c13382e11eb6 0x229c837890303f2 0x159c01c8901037e 0x28f201cc03b096a) (w 0x1d5c36e871d1dbe 0x8d41178243059a 0x7ac36f8736865b 0x26b41adc0ab069f))))))) (q (q (q (q (q (q (w 0x3ac073832d1eb6 0x24ec133822f055a 0x48c45a88491666 0x2604240896e855b) (w 0xcb613c86b10eb2 0x1cc47868a7d135d 0x3ac40c864a86bb 0x2ac326835d0dbe)) (q (w 0x2a244728095014a 0xb5411782351a3e 0x159c45b884b04ce 0x3afc1ae436184f2) (w 0x1c440e783c503ea 0xb543b189ad0e9a 0xcdc30f859b04ce 0xe4156856706c2))) (q (q (w 0x37fc03883590baa 0xb840958f5a86bb 0xd7459582b905aa 0x175401c82ad0246) (w 0xae66ff807106b2 0x3d6c2e980eb00c9 0x41bc481828505c2 0xe415682b9114e)) (q (w 0x1c46ff85d50ace 0x281c178403986b2 0x1963b08457078a 0xb7c3a687110ec6) (w 0xcdc30f82670da6 0x249c4568a0d0092 0xe449288f91082 0xec25a807106b2)))) (q (q (q (w 0x73c1aa40399bfe 0x1d343888763092e 0x1a0419f40718c3e 0x9e434084cc839f) (w 0x7ec20a87d8855b 0x197c3ff853f08b2 0xc5c17d82ad0b1e 0x37c3a78a071386)) (q (w 0xc643af87610ece 0xae619b8267188e 0x204c0ff82ad0c91 0x90c166874f047a) (w 0xab606f8337039a 0x26b47ad81f506b5 0x99c07580e7055a 0x158c22642ad8572))) (q (q (w 0x14fc3e4879309c6 0x1341f880a50dc2 0x4c409787bf0096 0x1d4c38e89c30fe6) (w 0xa1415681c10eae 0x22d4133893b096a 0x9e463841c19202 0x125c3708ec0855b)) (q (w 0x1c4407580e70156 0x187c1708f5b0e9a 0x229416a88f3066e 0x16c45d83490382) (w 0xec2ea8dff0072 0x38403240398ace 0x1b4c3a687630e22 0x283419b861f05c2))))) (q (q (q (q (w 0xe44928927115a 0x12d46ff88bb0692 0x1f8c03940398076 0x9e456a405b8b9e) (w 0x24ec2e7828480cb 0x1c2039c8b51266 0x1a6449a82b9066e 0x22da038c0731162)) (q (w 0x70616a86590cb6 0x242413383310589 0x8c411b81c1114a 0x12443f188130e96) (w 0x209435881f9092e 0x1cc03885cf100e 0xec340856700ca 0x238c1ac88bb0072))) (q (q (w 0xcc411b82c48073 0xe447440658666 0x9e4340806a8073 0x32f417d90b280e3) (w 0x1a44386804d0f6a 0x2432039c57503b6 0xec340812300e2 0x21aa01cc0390c8e)) (q (w 0x8c411b804b009a 0x7062e788b30aea 0x16e3af818f00b5 0xf9c340801f0b6d) (w 0x233c01c803b031f 0x76e17688a68073 0x1a040918fa10071 0x1ea01ccc410076)))) (q (q (q (w 0x1ee0a887a50866 0x1a040918fa10071 0x42cc49c40398076 0xae620d832c8077) (w 0x4b200cc019116d 0x124449c406580ca 0xb1617d8b470eee 0x60c36f8c0d0351)) (q (w 0xc643af80eb13ca 0x2eea0c1c2670a8a 0x1d7c07083350552 0x2ac09942a98d22) (w 0x1464035890c85bf 0x61c386406b84f2 0x2ac77141878aea 0xcd44ef42ed830e))) (q (q (w 0xcb60f482248633 0xdd219fc27901f5 0x188c044435584f2 0x2eac0968a910922) (w 0xd54450866505a6 0x2304348875f1002 0x232c46188c712f6 0x2265de86870072)) (q (w 0x9e4169cb291169 0xd5419f88a486ab 0x24021aac039177a 0xcb2180c91b0602) (w 0x3c1c0988bc50082 0xccc0d8800f038a 0x268411683150662 0xc565d582d5025a)))))) (q (q (q (q (q (w 0xd5415282670602 0x1c74348875f177a 0xc0636486e50da2 0x72a196c27914c1) (w 0x29c2228469075e 0x7d41898c2886ab 0x17dc5e28bab0c46 0xd54472832d115a)) (q (w 0x2cb42ec804d012a 0x249448f88f9121e 0x2ef41808913043e 0x1c7434888010ebe) (w 0x1b443c2879b0f16 0xc0601c86c90dca 0x2ca21aac0a70441 0xccc1a7435984f2))) (q (q (w 0x2f1454b80a5004e 0x243c0048359116a 0x48c48d894d01de 0xbda1acc6d10e3a) (w 0x1354302860302ba 0x9c5c384c50eaa 0x1e1434888010052 0x57636487cd0da2)) (q (w 0x20437a8779079d 0x574027c6f7009e 0x1eec084800906aa 0x22c42c4890f165a) (w 0x1a4445788ab04aa 0x99c18a40818072 0x1d7c1ac833f0102 0x1b94368871d0d22)))) (q (q (q (w 0x2061f380390d92 0x220405383d519a5 0x285a17bc009103e 0x2f143118231046e) (w 0xcb445685f71756 0x2cb404a82f711ca 0x87c4928921121e 0xc041f380811226)) (q (w 0x1a4436888010f0a 0x294c0448bbd0072 0x4c2040cbbd0072 0x8ec03a40898096) (w 0x2d1c2488b8a80eb 0xc0620c8807078e 0x192040c3490101 0x22bc1338bab05aa))) (q (q (w 0x1b94348875f1252 0x3bc16b40658d92 0x1f6a16bc6d10f0a 0xcfc450866504fe) (w 0x231445e861f058a 0x20043da88cb119a 0x9fe01c80810d22 0x197417184e70c75)) (q (w 0xcb619f88f0862b 0xd2649d82851169 0x8f436e8ed10e1d 0xcc419981b5038a) (w 0x22dc133812d1342 0xb8c31d41b5925e 0xcdc57887430cba 0x7e40da861f05f6))))) (q (q (q (q (w 0x9fc19681bf0692 0x204c3da875f0baa 0x1b94368871d0d22 0x6d601c80810d92) (w 0x197c32e82e321a1 0xcdc5788b2f0e86 0x230c49289270c3e 0x1d7c40981b5038b)) (q (w 0x6d62ea80810d22 0x1da419f82a3037d 0x31cc388881d05aa 0x2e8419b87c50c3e) (w 0x333c059427f985e 0x6d44d8827f09a6 0x6d613c80810072 0x246c3a080ef0aa5))) (q (q (w 0x2944363432d9276 0xcb434085af0b72 0xcb6465893b066e 0x198c248849713f5) (w 0x1a4440984d91332 0x208c2c8870a8693 0x16e424b812d0c72 0x16bc0f988a10cca)) (q (w 0xd244608681067e 0x1d7c46688c50c3e 0x9820f9c6911002 0xcc419980270626) (w 0x7e445b812d111e 0x3f147ca8b2d067e 0x1a443af8123123a 0x1b2437286d10e3a)))) (q (q (q (w 0xde2130c6b10dd6 0x2cbc5788743062a 0x1d7c130861f066e 0x3c1a130c6911026) (w 0x224411783310156 0x640968247111e 0x187c5f94019916e 0x7e42dc81e90032)) (q (w 0x1a0419f85af0b6e 0x1d7c19681f304c2 0x1b2437286911026 0x71401c86b10dd6) (w 0x204348875f1026 0x83a00cc1b50baa 0x1d3c3d18a071c6e 0x4b619b875f0ec2))) (q (q (w 0x6d647280cb03bd 0x30a20e2c08111e5 0x9c0fa874305c6 0x241c350812d0e22) (w 0x187c07784d91ca2 0x15bc1af412d866e 0xb5436987630ebe 0xcdc30f89151156)) (q (w 0xe40e2833f025a 0x6645d801911e2 0x62096c0df09a1 0x18e200cc8e9040e) (w 0x204c24884970cb6 0x1a443c187e31002 0x23144bd85890c3e 0x71646588c7119a)))))))) (q (q (q (q (w 0x9e42c5828505a5 0xbac14288aa83e7 0x23cc07d81f283f3 0x20400c8039038a) (w 0x125c32d422f84f2 0x204c27186990f06 0xde448480650fc6 0x294c30f83370d22)) (q (w 0x71447981f3045e 0x19600c80810072 0x9740e2c7ed11c9 0xb944af8e6710be) (w 0x8dc22b82cb05ba 0x242445688010dd6 0x1a443588b2f0f1e 0x173419b86930ec6))) (q (q (w 0x249c30f87830b12 0x230c492891f1242 0x20401c801900ca 0x1b7c02181308033) (w 0x28f404d80971482 0x10e0d386dd047a 0x2ea2032cb7d1cd9 0x8041ee408184f2)) (q (w 0xb8c1c18d910bde 0xb0c04bc58905ba 0x16e44d188ec8137 0x13ec35386a90c3a) (w 0xcbc33a88eb0136 0x123c55b8d028137 0xb0c426886d0472 0x164402141f384f2)))) (q (q (w 0x187477f863910c6 0x23ac0f984fb0d4e 0x1a44400875f00ca 0x1b2437286d10e3a) (w 0xcc419a832f0cea 0x1b32021c8550666 0x21cc27d81931b16 0x1f8c19a809b0086)) (q (w 0x9e433a86911002 0xc6450b8e028087 0xc2a04dc6d10e3a 0x65c362855d0b72) (w 0x20b404d836709f6 0x21842c4823b0462 0xb7434887e310c6 0x26e13c82e305ca))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(1,2454411749914675955848129651376153),(2,74356907868073931942649882),(3,1581239),(8,2497980224020006716269854296005444104949596191),(10,19109883744652441029227221383553212442),(11,5030498141343689653481935330533408),(12,614085966415834492645188829215),(13,3914940843157395123115444261830678),(14,171),(15,1400910),(16,567627212692017488465955961259801769648145),(17,623984045235574541775027240992),(21,1414163272303001611),(23,299616248301339463385859964953),(24,15717511525130361974661126),(25,623986463087249799830395551776),(26,4612194978516896579613),(27,8264920551324593168415),(28,1117019714067316767),(29,1010265462141119307110360383520),(30,76171477301759366063349871),(31,2048219),(33,1551065097689069877843565066050895646188657662918108905503),(35,123709756489886),(39,18278730834458142454259168220264087558),(41,8523260540600892268577),(45,68457675951880885720917222854052151328),(46,106113610784921),(50,93697359348278565242593311),(51,4665494012960787947538086543745050),(52,1761313),(53,9150693066477277528178),(54,463918595677175822),(55,981886983817388059),(56,139102919278750),(57,2535573576584762801594275469713430),(58,4169401060404111015953),(59,4612122900030191558685),(60,9150512885651294593079),(61,72846082657526904504197151),(62,2332729673507802052770283804803104),(63,1008903634921177121),(64,1085491220019650705),(66,111829918476949987696984103),(68,10551893412126692425739),(69,2810190655468767215115772685951218992304742406),(70,8486511185786645037089),(71,1008924524702572689),(72,16510623963),(73,27808651527870649867649046),(75,7464233779847732993276542571749433),(77,12706386593561064746042665844240489855473252922064675061104671),(79,1013430876934242448),(89,76170813119893520314540125),(91,8265006138415519318049),(92,2535573576584910375550165492957210),(95,4169428079254035374094),(96,20106906138682655983248190103999471642),(97,510064847456153710713335177242),(98,1080983771161682010),(99,12987016787981636984849),(101,9150593984536695742522),(102,41875225577619793319680848080660586522),(103,5111781294599000354112608525541401),(104,869273900369584161),(105,554663030920027896766253154335),(106,16510550231),(107,122060220317810),(108,123158188392481),(109,675602619959599127),(110,8486511197880870289497),(113,337597330142431763102437197084229925855255),(116,4058693541376458670099),(120,477893216440187936629542043670),(121,14899863697),(122,222853085496267777941774155791),(123,76171182054774994505572445),(125,1035949972367810657),(126,4058720588815833235470),(127,62675854024727),(128,1373279148574574851845795863720805445308424411847330045974),(130,129362183934674533876162586),(131,5719008637284208009258),(132,1020099166546656298997458927633),(133,9298167925029865488417),(134,16510541974),(135,15436726383),(136,1013431976647172250),(137,136355549864050),(138,5030592244737567328732507689680954),(139,136902151184408),(140,1769687),(141,262729393459079590550726792921093025030168),(142,247),(143,37637770661741593477211476902831957633569426636832),(144,8302034746090390298655),(147,3724613749461224184297168169899388744870649883),(150,137453853433883),(151,1288047087694594070),(152,1288047087694594062),(153,1288047087694561294),(154,1288046537603203086),(155,14899667058),(156,8855148803294063501345),(158,9335047883686570516513),(159,15100411982),(160,309519770017737215563648327712),(161,4280162599537010729010),(162,14899871822),(163,118761685704857),(165,8043645209524696244251),(166,2535600816102179021257115685019681),(167,4564057178638644571074693993603103),(169,139101174235289),(170,127008694296690),(173,86871082541081),(174,741813905044479786621998855945155309676334774249708445707),(179,15503917271),(180,105563720646689),(181,51512574841779988675153330249971204151),(182,9335047882586253582369),(183,71284395073505132211378290059744043040),(184,284759456894019337728144130070),(186,1126026912919371890),(188,63145956778113885530151118148204986424),(189,1013431976378704022),(190,1282443950405098243678753142520537729917460502),(192,8276094731445308140653526317793302),(193,1282431698577887532887232733366562950673063954),(195,123616723695108857518088214),(197,123705729695889),(199,1794255),(202,9187514495383337705639),(204,1499238),(207,119850727104539),(208,960678044550219031816847294496),(209,871585958027008451779867836448),(210,72846045520812488954937486),(211,222104838832168),(212,93695994163116321102151711),(213,83569393999959),(214,69521499733040090015539279),(218,2765597333179180155368055130908796149679210528),(219,1013397337870090382),(220,164715775473491244530106167338391746789382),(221,28319783386397801555488526027505307193030473932822),(222,337596333627093023032080347633322467524639),(223,6490995069909336106780441988153376),(224,279798327561775803252376592406),(226,828762948696744022),(228,10505780849885840078824721592845610514970185031706),(229,3858483556694910362998453838504726118323601414),(231,1139532766213783583),(232,4422040718790443597109814249390111),(233,309521584070535900715809177632),(235,309514329630174497402702463008),(236,1135012671697158205),(237,1080977172481302582),(238,623994322949904849970238595130),(239,2535600816706162257166770866077728),(240,2810198823576647126604852281627868607015411744),(241,4543799549295909281605666971770904),(242,284757342454570765627848646662),(243,137455665397874),(246,103368729011731642826022991),(248,32702370427496626141899870971053987423418547519494),(252,39881505367553183936733967026594734112),(254,1292586425544015904),(257,36574175471427282517827601),(258,21925089450588606868558645622950752986699648991263),(259,219),(260,136905371803727),(261,33249039104117200069582870),(262,9187586536482553536627),(263,94905288935630121780789279),(264,13825351791),(265,15436619949),(266,284757342454557254828966543391),(267,856757880895007686586643243027),(268,309519770497352560928461611034),(269,100061396852759),(270,3763315956463528132614),(271,8265123232001669980187),(272,156548167636192798724781129924522738335750),(273,6287799533827022899667315519225895),(281,307043285918987510467516571665),(284,544997684231733304),(289,94904919883651758609063985),(290,12987052816778589241376),(292,6973567381033753993271),(296,12953297049),(297,1974396),(298,8043618185727237677083),(299,556722723802846370701950493530135640408095),(300,105563720744993),(301,93695994163116321169399833),(303,74961924220789191112073274),(305,517492185239027637977648087054),(306,22655773358853015157590241781625125946972052914207),(310,869291496649851040),(312,79172287078433),(313,1072093857196046178592611368982),(314,479173070185690039948825651575115020361760),(315,3925396716716939097658544245706517913192890399),(316,223),(317,299610809352780439751368302624),(318,250),(319,2810231493342327617409134139505247642855153696),(320,284753715345052498620269723679),(321,5111707018198229804422588315418689),(322,37783175109525812004970528),(323,127006076747890),(325,74962256262181963698995232),(326,12986944724889504055321),(327,21011584000516878363632699035932413184368263299103),(328,5801393134317497750423480742182943),(329,164715609380858814522162664116501719810079),(330,869287097797959825),(331,2454411750218125035474440857845791),(332,7600923335263932358715),(333,20771641845888016522526146648240021526),(334,2535600816102179016753516057649185),(335,1013428674085724253),(336,2810198824240287492072264221027441589423964190),(337,1035927977303072822),(339,15503966322),(340,33247858381874501278490653),(341,309521584070576445756839034909),(342,1794202),(343,1396146674501828646),(344,309521583812322030925807845408),(345,1396146674501730326),(346,1396146124410372118),(347,309518258860462696725544697887),(348,609131483149931970381322903569),(349,1581110),(350,11584848044704326213661),(351,4237620758467613838740568924691081802153418784),(352,871584748658291338996532043808),(354,123323420671536547729367072),(355,326705303069887955893950322039325360128031),(356,16174932113),(359,7017986098991966486781545744121871),(363,2810231492345649984703920014419327718447644703),(365,58488567355921001171205125268318715929),(367,10551785325735635435527),(368,309521584070432314625576140826),(371,136902150922385),(372,102260688543771),(374,1012668200510331773432629551114),(375,309518561091917595982979915802),(376,63140865400600210088290008187105935388),(377,1967619063543171568573044056276998),(378,8486511173142261317665),(379,470969905702308629384831669179393446699023),(380,14899863633),(381,12987070831176561827872),(382,2454456317570696583682623694700575),(384,7464798281412636652808848835993632),(388,7140264872775600949420385416896538),(390,623991602017832597665872085023),(391,1932097572630626336),(392,21102738184892953546540006709391250994833431715857),(395,1414163272303001642),(396,4058576462630292283421),(397,1414163272302936090),(398,1414162721943142426),(399,16107815023),(400,2535585955985303166299219354181646),(401,12987052816778924843040),(402,138555110113394),(403,15101255800),(404,8265105228602035347534),(405,2535526531840143661294372874616863),(412,12684992682),(415,126456119107681),(417,2231305244275614489411923956981783),(418,1695886),(419,1121523865665069209),(421,537320987417808517285672173590),(422,981886975428763675),(423,198182024312340486),(424,9150287688076464742427),(425,1967619063543171546052846694842374),(427,508963937866866736),(435,702645112874147868),(438,106115221422225),(445,16980386011),(446,711654513233231905),(447,11437373169657520209951),(454,1441187618913452064),(456,1441187618644951072),(458,284755528844466903999347687453),(459,76473708689101886349090931),(460,777484682131209762424064794674),(461,2251565369749374948959261915602966),(466,3099404326940615180298),(468,111225344864161881580380177),(469,8276050093369543095791263295307786),(473,27506087995559712257204246),(474,309521584070648515997811310680),(479,999886538786652193),(483,12987016787981905813536),(495,123708011643025),(498,1116998822339215376),(500,2743318367382009656219676688773975629644619808),(508,8276094657397199660131296922034205),(511,999886538988011665),(512,12322920480632667160590),(516,1085491220154278030),(521,13577366650333038239821),(523,299615645720146196218692247585),(528,8043600154838469697559),(530,1392749),(532,29017319088589939268976656),(540,16577388658),(545,9150422813657874776121),(553,28110587807869520008265734),(557,4543799549293695357042302686322710),(563,55497500129265117808062694696736448535),(564,12618036865563303231567),(566,1540279456911376406),(567,1540278906820018198),(569,495443793270063126),(572,9187586556275910189206),(586,309521584070648515997811302488),(588,9298276029016866521177),(597,8043428987816059871263),(599,123155906691105),(601,137453853433949),(604,309521584070634994201329623095),(607,1558296054712647754),(609,1558296054712582170),(610,1558295504352788506),(624,1121523315909517519),(630,6862900447730471485473),(631,4243246582945892982806),(633,343045836467945142298108054805103694528567),(634,26599578134303431016497166),(639,8043492068447883051041),(644,7140032177226189398194071995605024),(646,29319845686869884500394006),(650,12322888959833724805134),(651,1022573837773095336522956595222),(652,16846119026),(669,1585320401323098192),(670,1585320401323098144),(671,1585320401323032608),(672,1585320401054597152),(674,1441187618913386528),(675,16577650802),(676,15200626076826783178769),(677,16712130674),(679,986388934379675801),(681,309519770497357066727179378714),(682,9298140883638609731611),(683,9150566894760553275417),(692,4464607515128875319328),(698,495413553277353998),(699,41875550185329618828039415127968317470),(701,10551929440923711389721),(703,63144820787425165611592573603472171040),(709,1117024664419237999),(710,495449291499438112),(713,34714767659307675242682299632097560472914267439156),(714,869298643475431581),(716,8043708259925788049435),(717,1892406),(718,1892466),(722,4058531411239781974030),(735,1010262439420710375717817466898),(736,4575283473772280610860),(748,10551947481160811274251),(749,309519166071363266107903713312),(754,309519166034469777960820236320),(755,8265069192108837552161),(756,13577312605488510992464),(758,13577312605488510795824),(759,13577312605488242360368),(763,7626800101776549316084055187292256),(768,1135044561158373546),(773,4612181467718820184138),(777,12618117929805699014681),(790,931043344219167655751412547668),(793,1693419987324829752),(794,1693419988130267224),(796,1693419988130267192),(797,4132561606655254863912),(803,16577781874),(804,1711436585126035516),(809,9150697576126098096243),(811,874019218673991593613242662943),(814,1711436585663037500),(817,4612181467718820233248),(818,9150449853955188408377),(819,495426749027729430),(824,4464607509629169451033),(829,135252413956210),(830,29319698112917294823981078),(831,846820507706404471567714803734),(838,41377211126327462708431430970532839446),(840,3383406),(841,309521584107542003596212895809),(843,4058680060816763838495),(845,351609731832938381291288797210),(847,19647258430245742634549270),(853,274852008567090856346597449754),(854,118208171548817),(855,138555109990514),(856,3539054),(857,1008911880318738465),(858,76473708761183123242614926),(859,3473518),(864,15089945594790259646513),(865,37783101322546218027687962),(867,4612181473766201106491),(868,3440750),(872,3506286),(873,96718677800160054364004384),(874,213856219643910),(875,1121523865061097655),(877,218254266155014),(879,222652312666118),(880,224851335921670),(882,3449143),(883,3481969),(884,495449291499372576),(885,3547451),(886,4422043191648207389129865458606102),(891,2877773149089082458118),(893,3514641),(902,495413553277386774),(905,4169459592355524116497),(906,3383583),(910,3514655),(912,105563720712225),(915,216059672625224),(921,4243215057748501389391),(928,9298276025712023183453),(929,11806479223652350337056),(933,3547447),(935,3383611),(936,3416379),(940,495449291230937120),(941,9298140911124588765262),(942,14765744335),(948,3547457),(949,3187043),(950,195168951697480),(951,940939013525403965817992208413),(954,222656742391880),(955,224306009833544),(956,3219787),(958,12618009843414642122777),(959,1080966172600033338),(960,3285347),(961,544999334170386520),(962,3514715),(964,3481935),(965,3514703),(967,4612231017211601059900),(970,3383639),(973,3514711),(975,495431697165582368),(977,3383643),(978,105562780213279),(979,3579078226246335963158),(980,495428948319420442),(982,299616249518986732075724759071),(985,96718677800186443045756969),(989,4058720595412903002138),(990,539804122121293674883617906710),(991,10551929453568162258970),(994,1117019165250486383),(998,3449191),(999,3481959),(1003,4132561606655254822952),(1005,1012672735531911519563734646816),(1010,309520072839573508968824930384),(1011,2072746),(1012,1135030266030686301),(1015,1135042910817575071),(1017,3449203),(1018,544996035031400504),(1025,106114483224733),(1026,13651153631026661179442),(1027,508960090113040416),(1028,37783211944482009621430304),(1030,614085967374912059343788261408),(1031,495446542653210650),(1032,3752530530693246216296961308573718),(1034,86446239720617418101612566),(1035,1824024375511933004),(1036,1108007568553459801),(1037,1135039060446101664),(1039,4243246583495850123290),(1040,3383667),(1041,4612231017211601191004),(1042,27716862011),(1044,623997044508873637115116912755),(1045,7600743172038122463310),(1048,986406528377864306),(1054,10551893412126692392977),(1059,1080990367291924544),(1063,37783396470472290853380176),(1064,4058720593763769720849),(1066,495431696897146912),(1074,1499200),(1077,149735042619477029684782016964518719078406),(1088,104576326557677776622018591),(1095,777502511240898437642916806682),(1101,463919145969901590),(1108,963870386419859479),(1113,272370687326063521604055597087),(1119,8855365002463449587776),(1129,4169459592355456983057),(1146,8855274878243026100282),(1151,4989928379745182745546102921224218),(1154,74357977648666509967540339),(1156,495431697165647904),(1157,1008899235867918369),(1158,1135044561695850610),(1159,4058693556219932827662),(1169,37783396492986988307603485),(1173,9298280536463375671411),(1180,123323420671523352985853984),(1183,131956832059503),(1184,123314492321287588857249817),(1185,930978063257944152151251673116),(1186,9150621011627119288416),(1187,9150621011629736509529),(1188,13208413754460270542886),(1189,9150666047626010296409),(1192,3449209),(1193,16510574751),(1196,8486150853280932290575),(1199,94902890714778204033654824),(1200,36574286124865180886564896),(1201,8191322748760469225625),(1202,13872496542763753201752),(1203,8486484160886587252763),(1204,2892063),(1205,1126035159256580210),(1209,10551893411576533925905),(1210,33249039117624152472944669),(1211,8855473062466563088465),(1212,10551893430268634284049),(1213,1080990366889271354),(1214,1107986123713880115),(1215,136355952591079),(1216,3547423),(1217,4464621029226963460152),(1218,37783396492997435882692637),(1220,1392754),(1221,14430101663),(1224,72543814246066556087255072),(1225,10551947470165694996494),(1226,11585118278274758623261),(1227,1008911880251637793),(1228,4612181467718820167712),(1229,123705729663121),(1230,34456378341592113233592338),(1231,9335137991966357586064),(1236,10551893411576601034759),(1240,1035951073422860384),(1241,27506272503542194532073478),(1242,851266649557827642),(1245,137454457438423),(1247,113810192195738),(1248,272376128488520100196657659935),(1249,3514721),(1251,1121530462734835865),(1254,1035941174194331672),(1256,16711901399),(1257,2580767),(1258,892971),(1260,138003206561942),(1264,26297162157928485549760538),(1266,3383607),(1268,2629943),(1269,34759827421229969580310534),(1270,69291080491793935259281530243451936799),(1271,2810167),(1272,3449175),(1276,41875225666765077781346149044970577942),(1281,9150593984536427307062),(1282,465525387689586840804952064356009705127951),(1283,3416445),(1286,9150593972441799458873),(1289,113811266027679),(1292,12953485489),(1294,19109883729789301728219344560105709594),(1295,1080977170870689822),(1296,1080977173152391232),(1298,1139534413736353945),(1300,12765561280206010277919),(1301,114859537981668596111482906),(1303,794833071276280792522997563424),(1305,132504104698040),(1306,495428948319354906),(1307,139104731513051),(1309,3416411),(1313,106390084357094681826557981),(1316,135256105345193),(1320,14698537053),(1321,16108011631),(1322,103367622153040725921095702),(1324,1035941174596984862),(1326,86748618844041565027631136),(1330,284755831075917299109211815967),(1333,999886538719543441),(1334,871584748658467005220858331168),(1335,1080990369439408224),(1336,27808651527885493341773846),(1343,1008893188151312417),(1347,37783396497499936803749944),(1348,16926990841650492131688462),(1350,1918659564040838266886),(1351,13872496542762679066649),(1353,135797337145398),(1355,4243246565901516333082),(1356,9335065933273478987933),(1359,76171218835662161023672476),(1360,1112502365711941710),(1362,74961665682618988334882871),(1363,8892393616199191494800),(1364,309521583664748076135027572765),(1366,9529810983),(1370,135252212441174),(1373,136352327213111),(1374,62481180028241742366485408990647296033),(1375,1695903),(1380,126456052400270),(1381,11585073225236054728730),(1383,4612181450124486393898),(1384,16577683610),(1385,9298276019114752237646),(1387,13960339615),(1391,16510599282),(1395,106115020226720),(1396,8265123235304366096417),(1398,8043645186437167136801),(1400,11806479192865622130720),(1405,1747449987975569480),(1406,9150666050926826684472),(1407,29319808829438023770046493),(1409,7140032177226632345236223594078240),(1412,16510673079),(1417,11806208973589243494429),(1418,10551803340134145040406),(1419,16980582514),(1422,16175079631),(1424,8486466127797655748697),(1425,10551947470165694996502),(1427,14020088505352482938909),(1429,7600878292668978028559),(1430,4058693556219932827670),(1431,4612181450124486377504),(1434,127008023109782),(1436,240188176272918688670088126495),(1443,12987052816778052313120),(1445,1121523862846480534),(1448,9150593953747551846433),(1452,8855256894083166822423),(1455,9187586566719794389107),(1456,827043686681441294707860275270),(1459,846825948315481241548315213846),(1461,12986944727088460570656),(1463,1842040971433844776),(1464,13208413754460270772294),(1466,9298276029012705771609),(1470,83566574952471),(1471,16175079502),(1479,8855446076609973706895),(1481,132506990280809),(1482,139103724879986),(1485,14430109903),(1487,26297235985448724523532298),(1488,1135033563760001135),(1493,4464607497534541529120),(1494,1108007568552960023),(1502,2072817),(1506,4243246565351491977242),(1509,33248817612566334175174681),(1512,2048109),(1515,12618009843415447429145),(1522,132503433461929),(1526,113643639274792353150722073),(1527,9150593986729276547159),(1536,12322920488329584156742),(1537,1012735901500022914025269682194),(1539,37782916796570231252451357),(1542,1819510327235371014),(1545,1845914700889494800027447644577810),(1546,1711498158918238268),(1550,309521583996848018457052586043),(1556,234211372765085706),(1557,127004935708817),(1559,1035941176476033082),(1561,9224362949181804298354),(1564,137455665471710),(1565,12618090908207934595091),(1568,123158187483167),(1571,11806479192865622065184),(1572,105563586494497),(1574,8265123215508995792923),(1575,3320756248072293531654),(1576,127008090284239),(1577,9150566931048664883227),(1578,1126036808524021874),(1583,309514329630174497402702397472),(1587,123155771564063),(1596,10551929453568162258958),(1597,1139516820946133137),(1600,86441553801713007995387935),(1605,8486466157489234174016),(1608,12618090910408166268950),(1609,12618090910408166268998),(1611,16913400027),(1616,16712081639),(1621,136905708282071),(1622,777488611213829415970521333810),(1623,8191178615430451503246),(1627,106114013339790),(1630,1842004685268148230),(1633,1824007878944710662),(1643,9076883573835046453419),(1646,2023594),(1649,1139516820744831129),(1650,106115020071065),(1653,128108541165735),(1655,127006546411689),(1659,16510599387),(1665,16980558046),(1667,11437499272096421175334),(1671,136904097595478),(1673,12617969311018801094687),(1675,139104932839607),(1685,13909362977973501091862),(1686,106115288473654),(1687,187),(1705,1135026963334570077),(1709,9150287705671201398812),(1711,9150566928848098377817),(1712,36574175471427282584936465),(1714,14429905055),(1720,1035929631336038570),(1723,1035941176878686272),(1724,284754017687187866718277197846),(1728,1035947774887977050),(1736,13577348635934797389872),(1742,9298167939323516395550),(1744,12987016787981905428497),(1746,15101190289),(1750,136349643120727),(1754,1080987069696835665),(1760,1117015863091470423),(1762,16510574799),(1764,1117015867252736089),(1766,7896134288640320413774),(1767,10551929459065653248025),(1768,122058072834134),(1778,8855419053355559501905),(1781,76171551016686865574215773),(1784,8855364996965891448886),(1787,14430101646),(1788,111225640025575109828288529),(1791,1892535),(1793,10551803340134145040398),(1795,7600761199081552486428),(1796,9298194954321929101383),(1800,3288653839),(1804,16711999671),(1818,8043645193034236903457),(1820,137455665397975),(1826,132502560956561),(1837,106115489833105),(1838,136355549864151),(1843,62476251402708055010567876863376916520),(1845,138005421367527),(1846,11437499272096421175318),(1858,136902151184556),(1864,16711950551),(1869,2535585955985303265378411156332566),(1875,1819518574713471015),(1882,106115489857681),(1884,13577312602188029632529),(1890,1842038771873669164),(1892,123158188507169),(1893,999887088878043281),(1894,869295894964731965),(1895,106390084321065885076029457),(1899,137455464046799),(1908,27381252195),(1914,96768432914471),(1919,13872496542763753201720),(1923,17833574498879822037737478),(1938,1318502718391216521965959137943558),(1940,4058576462630694920209),(1947,11611021454),(1951,846820508149126327687409426454),(1956,139104395591761),(1963,8043744286519219970071),(1964,11812552719),(1965,309519768837001462063827255318),(1968,8302034753247350628509),(1983,111829881506892948957519927),(1993,2056306),(1994,708177872841491411418101317646),(1997,1085473625417654417),(1998,7600770206280807202849),(2000,1126023616599113886),(2006,9150512885652569923662),(2007,9150566947541339070491),(2008,9150422813660022513722),(2013,9298275989428407902297),(2017,9298086840441269624910),(2018,9298140900131283918875),(2019,9298239962829606887517),(2021,9298122867041077305433),(2025,76170370100764090078830625),(2027,1121518367503212694),(2030,284753715345052498618726211606),(2031,986375740105826446),(2043,139104932913374),(2046,136904701624539),(2047,136355549864119),(2053,76169927396920719559073873),(2055,76171476923427309207920729),(2056,8855401009271242760281),(2057,8855139796093801996316),(2064,13892706334),(2067,14698537102),(2069,1400667868462891030),(2072,12765664862997775466522),(2087,12323366350190788861966),(2089,100949475365900790123339790),(2093,135254830153814),(2099,103367400792108542871592982),(2103,9150512907648506642489),(2108,284755831075894781111074963487),(2124,1035927981665894568),(2137,1837521980254511180),(2146,139103724880087),(2151,8855419042361449373723),(2152,4132561616001103700008),(2154,9150269686871960772624),(2170,16980426863),(2174,8486511167094544711713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404676 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c004826b069d 0x2c5470182bd03ea 0x1bac368871d0632 0x1ccc17b41978d62) (w 0x23940778b231326 0xdec24084a511ce 0x21cc27d81930ab6 0x1e7c04d819711d6)) (q (w 0x23c433a80431212 0x1b443c2871d04a6 0x9e445d80190072 0xe41298a5311e6) (w 0x19740e690d08087 0xcdc5978af10f1e 0x23c430f87431176 0x10c348875f1026))) (q (q (w 0x17445bf409b8baa 0x26c0cbc8eb0327 0x239200cc0190072 0x16f40d38817028e) (w 0x199422182e30b76 0x200431c86930e86 0x1a442c484810ebe 0x23144bd88c70f06)) (q (w 0x205c0e2409b8c3e 0x69c4af863504ba 0x7fc19b89290bc6 0x97473381c4828f) (w 0x1f5c4b2895f08ae 0x1bac40088a5028e 0xb5416581cd0d62 0x1e3c1f0890905ba)))) (q (q (q (w 0x1a44409865d03fe 0x2cbc478861f066e 0xcdc48482e510ae 0xe400c88f10136) (w 0xe400c8a530086 0x49c1e34019919e 0x67c45d40438832 0x26c28c84d08137)) (q (w 0x26e13c80df0032 0x21aa093c279026d 0x22cc02582370462 0x1c3404a80d6826f) (w 0x1efc45240d784f2 0x1b4438e80d711ca 0x71616588fe828f 0x640a38019024d))) (q (q (w 0x104206409b8136 0x48c21c806a828f 0x7ce5288322839b 0x24320e2c1c51211) (w 0x7fe3438f930872 0x1633184810009 0x10041e9802d189d 0x20c07a402d8a2a)) (q (w 0x41ba041c6670aea 0x26a07ac2d50546 0x8be479803921ea 0x6fa11ec0df145d) (w 0x151c19f89ed0ec2 0x1f1400c8f93066e 0x22ec6c080ef0d56 0x8bc34380390166))))) (q (q (q (q (w 0x3ec45341bf8136 0x1aac0df88e504f6 0x1a1c3e283370166 0x26c6c080ef045e) (w 0x6fe13c88bb0072 0x26c2123c5d110e9 0x26c01c81bf032e 0x8bc3438324837f)) (q (w 0x18ea129c0190a8e 0x317c1588b3907ae 0xb5416e88ab09b2 0x976244833705c6) (w 0x75c4558f570535 0xcaa0ebc48904ba 0x75c48988ad141a 0x8bc00c88f103fe))) (q (q (w 0x94c47285d51176 0xe452981bf163a 0x3ec4d841bf8136 0x151c03540fb84f2) (w 0x1a7a0ffc12303af 0x239410d8489047a 0x3ec07a8af103fe 0x23c428c83371362)) (q (w 0x26c45d822f037e 0x26e13c80390032 0x3d613c812d025d 0x7d400080eb0635) (w 0x2b4137899d0e7e 0x311c4af80f5014e 0x1f043b489810dd6 0xb5416e8a0d03e6)))) (q (q (q (w 0x628c833705c6 0x1d9c4e181f311d1 0x75c472800115e2 0x23c4091809b039a) (w 0x6445d822f037e 0x6fc28c8fa08003 0x600081230032 0x243c3688785059d)) (q (w 0x233a00cc8d11aee 0x2b40e540018002 0x1ccc1d7821720ce 0x1e143cd878b0e3a) (w 0x3104000409b8da2 0x24b4833891a81f7 0x230419b82f0825f 0x1234242896720ce))) (q (q (w 0x120454c8fc5025e 0x49403785991e7e 0x55c47281510246 0x1e6c348881302ca) (w 0x49613c80690da2 0x53c22b812904c5 0x207c83382170e66 0x24b448d8901075e)) (q (w 0x1e143cd871d11ca 0x23aa0a7c0690da2 0x26c47341578072 0x53c03488e502ae) (w 0xe400080fb024a 0x9e4090409b91c6 0x26e07d80010136 0xf9c47585cd027d)))))) (q (q (q (q (q (w 0x3ec04d8121821e 0x12344d9409b8072 0x4a4026804b1136 0x1a447284c500da) (w 0x11cc2468c1280db 0x137403684b708d2 0x1c743cd821709be 0x23941d786d10f0a)) (q (w 0x205c316412580d2 0x203c261843d0796 0x1b443c286911002 0x4fe3c087f90f8e) (w 0x1b440b84b708d1 0x1e2c3e3813f1802 0xebc36887850f36 0x2522036c06911ca))) (q (q (w 0x118c09a89b30016 0x364209fc465091a 0x259411c86890712 0x23942468416829f) (w 0x18a40bc41bf80d2 0x7c428a417985ba 0x226c1e68129015a 0x1b243e686d10f16)) (q (w 0x4a603488e5088e 0x120440784c3028a 0x10cc040855f09a6 0x48c12c81510f4a) (w 0x20613c86d10f0a 0x103c11c83890bdd 0x13ec54c855d0902 0x51613c858902a2)))) (q (q (q (w 0x38245b8806d0ac9 0x23b42c481451206 0x48c12c806911ca 0x1b243e686910fc6) (w 0xba404088ec80db 0x404d80fb02ae 0xf3409f8128839b 0x1f8c03488e50826)) (q (w 0x1f342c4871d0d22 0x1e14261880f0d92 0x20403688e30da2 0x3ec0ab88f105d2) (w 0x73401c80010136 0xcdc0bc85928253 0x4940a788bd091a 0x239409484df09ba))) (q (q (w 0x204c40087e30ebe 0xba4040806d0d22 0x23c40e6809b01f6 0xe4000806902ae) (w 0x23b40a288f280db 0x1a443f1812304b2 0x55c47882e90102 0x496000809b01f6)) (q (w 0xeb424686971339 0x83c60e8a2b02f2 0x111c45d83370f66 0x204c400875f101e) (w 0x4a635886eb0d22 0x10a42f486891579 0x137c26e814f091a 0x5940b088e50252))))) (q (q (q (q (w 0x1a434888010fc6 0x494476858907ce 0x23c4174808100da 0x40ab80fb0136) (w 0xe407d812111ce 0x21c37085be8073 0x4d44d4846f0096 0x23ca036c79b0e3a)) (q (w 0x1a1c64b407180e2 0x96427b807b00e2 0xe4000812301f6 0xe66508001919e) (w 0x3794867801511f9 0x243c0048136802b 0x1ee45681c100e3 0x1904040c2791a05))) (q (q (w 0x1ec49040878002 0x1ee46188f91226 0x26e3d880fd09e1 0x70417684570256) (w 0x3ac07787590dd2 0xe4207dc34d04aa 0x99c1074121846e 0x106437588bd1206)) (q (w 0x37c46f280150d62 0x22c419b8a96802b 0x4968678935118e 0x4a646089991199) (w 0x22dc7e280710e19 0x2a5c4524071923a 0x2ac792413f81de 0x70448482370462)))) (q (q (q (w 0x4fc4558a971166 0x1c60948071066e 0x23dc4818337027d 0x54092812900e2) (w 0x40438e1900f6 0x23d445e40158072 0x1ee18688ba80e3 0x1de439383bb16c1)) (q (w 0x2c5c03d88e6810f 0x24d203dc001002a 0x49607784190172 0x23f4481875b0bc9) (w 0x4966f28071024a 0xb7a090c2d10241 0x2664479413f809a 0x544738b17024a))) (q (q (w 0x2cb2092c0010072 0x230c48988ad01fe 0x5600a807b024a 0x1b443cd906720b5) (w 0x1ee13c86630902 0x35447280ad03c9 0x22f4331848100f6 0x154a03dc8c5119a)) (q (w 0x3bc479833709b2 0x43228bbd00f6 0x4964738015024e 0x1c44cc8d031199) (w 0x345a0a2c2790c8a 0x2eb4596414f84f2 0x53c49a84190eb2 0x3bc05c82790c8a))))))) (q (q (q (q (q (q (w 0x53c4814157828a 0x5140778157000a 0x55e09280010c8a 0x2e7c37090b31925) (w 0xa400480a705ee 0x2cb448787bb09aa 0x51407789c11102 0x239436887850f36)) (q (w 0x516092800102ae 0xeac1dd8c03030d 0x3ac07382db093e 0x71411b82310f42) (w 0x2cbc57882fb010e 0x19540a7891d066e 0x1d6437484570c8a 0x1d7c13b86d10f16))) (q (q (w 0x1e6c3c586910f6a 0x379447b89170da2 0x540a288c1122a 0x23b2043c1250002) (w 0x53c47941458832 0x27b43db853e82af 0x5140ab833709b2 0x22ec4718f930c8a)) (q (w 0x239c04381250002 0x794472408791d2 0x228403d813f0c86 0x1c7446288c1117a) (w 0x7a477a407b8da2 0x223c1578125845a 0x240c1338a1d1166 0x3bc0208005116e)))) (q (q (q (w 0x1bac36486e5121e 0xa1448e41458d62 0x190c0a241579156 0x22c05c829111ca) (w 0x243c07780090f76 0x2ef403d8157165a 0x3f5a03dc6d10e3a 0x120438688e5012a)) (q (w 0x22844c880430f7e 0x1ed446088bd118e 0x1b443c5871d0d22 0x2064403404384f2) (w 0x4321807b11da 0x22e13c8b2d012a 0xcc419980271519 0x4845658bc5014a))) (q (q (w 0x2404588fd114e 0x1d7c596890f01de 0x1ec35886eb0d22 0x3ec098408b8002) (w 0x22ac48b813f026e 0x1c740fc8de511ee 0xbcc45340b98da2 0x40c41028483014e)) (q (w 0x22c00488e5015e 0x2e4596890f01de 0x1b443c2807b0086 0x21c00a80010246) (w 0x10e2a5867a802b 0x23a400a8001010e 0x1ee13c81cf002b 0x1632043c0df0559))))) (q (q (q (q (w 0xec497408ba166 0xec1d7802c8077 0x4c405380ad197a 0x1ed425a80fd0aea) (w 0x1b443c5871d0d22 0x22c61d86e0805b 0x1e6c374841107de 0xee025804d0da2)) (q (w 0xcdc039812b0389 0x42cc10a408b925e 0xebc6008c3b0dc2 0x134025803b0116) (w 0x1e6c3c58645005a 0x1914106402d8da2 0x2540c389388077 0x23cc6878dd10902))) (q (q (w 0x1ed43228a37005a 0x238c13c88bb104a 0xb66ff8001002a 0x22e13c86450d7d) (w 0x540168519007d 0x1c3201fc8e9005b 0x10441fc40838106 0x12c50286e113d6)) (q (w 0x4fc2438c3b08e6 0xebc0578c790f7e 0x231445e88a1051e 0x1c7434887b50246) (w 0x6ea05cc6d10f36 0x1b4438e8267015e 0x2f207dc6c90dca 0x190c23f8475094e)))) (q (q (q (w 0x3f609180bd84f2 0x2b465e80890dc1 0xbec03990b31876 0x22bc45b828f075e) (w 0x1a443da812301f6 0x1ce368879b0e3a 0x2cbc56780410249 0x240c1338c790352)) (q (w 0x239405c8073114e 0x1c743728bbd01fa 0x401c86d10d92 0x47c3cf4039807e) (w 0x4c2056c6910fc6 0x1c7409f8137197a 0x115c04d40fd8da2 0x201c1e3813701fa))) (q (q (w 0x4fc15486910f6a 0x2f204dc6d10e3a 0x3f60918001007e 0x47e45e82851205) (w 0x2b404186c12165 0x231c038803505f6 0x2bc34887b5119a 0x20e057820b01f6)) (q (w 0xcdc389800b0ded 0x240c47e81a901ce 0x1efc0128083117a 0x1c7437288a518f2) (w 0x3f447286d10d92 0x12d400086550ace 0x1ec01c803f002a 0x9e424084748107)))))) (q (q (q (q (q (w 0x3c1a056c6431322 0x2a5c16882cd03ea 0x22cc19b8af1159e 0x4fc348875f126a) (w 0x3ee13386d10e3a 0x2b407d82850135 0x229408f88a5096a 0xcdc38986f68137)) (q (w 0x23f4005802501ce 0x6a463c87bf1206 0x239405c88a500e6 0x1b2438e86e50136) (w 0xe403d80830da2 0x5601f80150002 0x215c0328bcb0aad 0x22ec36486e5094a))) (q (q (w 0xb2c1ef407382ce 0x1b2437287bd1cda 0x1ee47280af1176 0x167400388a500e6) (w 0x20e0e3821c80e7 0x25cc16583df21a9 0x129442b8b7d00ca 0x1b94368871d02ce)) (q (w 0x1e4032409b8d92 0x1b9404d8167094a 0x20a032c8bb0d92 0x9407381a90016) (w 0x1b242ba870d0dca 0x22ec05782670cce 0x22942b3806511ca 0x960398155000e)))) (q (q (q (w 0x1ec032c6411955 0x167400388a5004a 0x94320809080e7 0x2c8c473402580e6) (w 0x22ec039c6d10e3a 0xbb465e808880f7 0xb5c48d891d058a 0x1b4438e86910f6a)) (q (w 0xaec07f807a8113 0x2bc05e88e480f7 0x1ce091800700e6 0x20d44a082e710a5) (w 0x1764074883d0dc2 0x2392048c6d10e3a 0x25405783431032 0x230445e813f0122))) (q (q (w 0x9432080731186 0x1ce13c86d10e3a 0x1664073800b0371 0x15d438682b51f5e) (w 0x99c36486e50246 0x2a5c0fb81ea8123 0x243c01386db0e6a 0x26e5e280a50156)) (q (w 0x66c0a940ad81de 0x22415c883f0173 0x2b448988f70842 0x2bc05588e50c9a) (w 0x942b380070122 0x68203dc07300f6 0x38c07486d515f6 0x2d1c5b5813f0bb2))))) (q (q (q (q (w 0x232c46188c1117a 0x1ed438e807300f6 0x9400386910da2 0xd9472d8b2a80e7) (w 0x22b406982d7121e 0x1c45088a71156 0x1c03988a480f7 0x9601288e880e7)) (q (w 0x2bc472864d08fd 0xf92044c279012a 0xad40d882290372 0x104024804d01ce) (w 0x1b242ba870d0dca 0x2332048c56704ce 0x1b8442982c50172 0xad4159826905b2))) (q (q (w 0x20d412582290362 0x1040258049009a 0x1b242ba87b50dca 0x22404888cb0d22) (w 0x1aa012c8e3004a 0x48c01280498c8e 0x9e47fe402580e6 0xad2012c02500e6)) (q (w 0x99c73680e70106 0x239423c88588097 0x9e404a80af013a 0x9601282ba809b) (w 0x1ae13c81470ae9 0x1ce0f9896901e9 0x96044806b0049 0x104210899310a5)))) (q (q (q (w 0x23946288df7094e 0xaea035c0af013a 0x1dd46064025804a 0x10fc1dc801307b6) (w 0x13d423685410a7a 0x1ce34080728027 0x1ed40d481c70025 0x1c6438a86e513e2)) (q (w 0x99c0578c791512 0x1d244e180c68027 0x39c075804b0dee 0x3481582b48097) (w 0x2b4c31a400b8016 0x36d42ee89510172 0xbc33e871910b2 0xb1c47e804b0f7e))) (q (q (w 0x4c00585310246 0x3605782670ace 0x20e126812d0035 0xa2a044c279015e) (w 0x1a042988089001a 0x6a006c025031e 0x24cc126825106a2 0x370424489010b9e)) (q (w 0x9415d80af001a 0x3629888e5031e 0x195c057839b0a81 0x3445e88a10196) (w 0x63c01280070a62 0x173c490400d91ca 0x48c7d0808991f2 0x2ae41589008123)))))))) (q (q (q (q (q (q (q (w 0xaec05780830121 0x3445d827911ca 0x360c780250d02 0x33da041c77f1179) (w 0x48c024800d0c9a 0x34b41cf400d84f2 0x22dc43683650322 0x3f740ef8aff1152)) (q (w 0x22d450188ab088a 0x1262988123000e 0x24648b82fd1265 0x2c52e804b0f7d) (w 0x2bc1f380130082 0x992005c27904ce 0x2440058bef0912 0x14c400388e50092))) (q (q (w 0x15421d400b87ce 0x246a009cdf71736 0x126304891d0c3e 0x342b38e5d0015) (w 0x1e542a488348017 0x11144da8d131cb6 0xe044728115036a 0x230446585310246)) (q (w 0x2332025c0071142 0x19346818091892a 0x230412f88c70096 0x34012800b1196) (w 0x2e13c83e70a62 0x9e43238d030d5d 0x20543f481fc8097 0x1c33d40ad8a62)))) (q (q (q (w 0x2e005804a81a7 0x94442e82d90201 0x3ebc03780ef0912 0x14c4003824d0036) (w 0x2c15d804b815e 0x38e45d88e5001a 0x187c16c8d2b151d 0x39e48d885d123a)) (q (w 0x2b400d825101de 0x2ef41268b35012a 0x2294240800b001a 0x2e00380e318a2) (w 0x94442982d90005 0x2cd404a87a710de 0x229400588cb1182 0x1c0718c510902))) (q (q (w 0xe13c82a7001a 0x22ac12a8bbd0199 0x9400388a703b6 0xed4481400b8a62) (w 0x340c07b86ab11fa 0xa2c14088e50c9a 0x314077800b0a62 0x9e400680250006)) (q (w 0x38e24481bc819b 0x193468180f70185 0x3bc06680e311ca 0x9400180c50016) (w 0x940418279001a 0x108407340c38006 0x21641848868819b 0x41404e87851386))))) (q (q (q (q (w 0x1c06680ef0036 0x1fa41878104819b 0x14c4066825100de 0x3bc17740cd849a) (w 0x14c47d68d5f16ea 0x6c04a89d881c7 0x1204071825100de 0x23944dd90c5019a)) (q (w 0xc00580250096 0x9e4061824d001a 0xe00382871176 0x158c1ea84570ed9) (w 0xecc538800b8776 0x111414089e120f2 0x12e05788e701de 0x2392061c26707ce))) (q (q (w 0x159c06180cd9cba 0x30e45d800d0576 0x2bc00d8b7f043d 0x25459a40e387ce) (w 0x239447380ef0036 0x3400182bb01c6 0x167445d80c3049a 0x99c06081bc8187)) (q (w 0x12945be40c181de 0x30406640d581aa 0x1c0ed800d018a 0x9404180250186) (w 0x248c43d40cd8186 0x217c8628251124e 0x2494060802f11ca 0x1c4568913043e)))) (q (q (q (w 0x30c001800d004a 0x304473400384f2 0xaec061800d004a 0x93406a801a805f) (w 0x239432688e701de 0x3400182bb005e 0xe2ce88bb019a 0x27e2006c2791ffa)) (q (w 0x3a6c7e581af19ca 0xbe05788e70502 0x3061dd876d0ac5 0x29c44f0800b20f1) (w 0x87c222828108b6 0x1bb411f802f1226 0x2f413388e5015e 0xf9c2b381230576))) (q (q (w 0x343208d031256 0x22ec13c8003000e 0xaec133804a8017 0x23941f3800d0ace) (w 0x22ec001800b09c2 0x14341258db48017 0x3dc355804d0dda 0x340c00381db0112)) (q (w 0xbe13c80c501de 0x1d444818f611959 0x120438b83f309a6 0x32044f083b314e2) (w 0x48c22280af0502 0x12e13c826701de 0xbc025806511c9 0x1c0ed800d018a)))))) (q (q (q (q (q (w 0x9400586411a06 0x2c04182790006 0xa9c0018ca1004a 0x97c277400384f2) (w 0x67c078400b9182 0x23940578151001b 0x1c00188a500d2 0xbe3a581a8804b)) (q (w 0x5441d1824b095d 0x99c33382cb0097 0x1c45280af0246 0x22ec001806911ca) (w 0x1d7427c813c809b 0x1960018123192e 0x229405780250015 0xc03488e5000e))) (q (q (w 0x960a8805c8017 0x37241bf89ef1921 0x239c02580250596 0x1a447280af0246) (w 0x319c00388a504ce 0x34405c80908187 0x97c46388c309da 0x2c06188cb1182)) (q (w 0x2e03280030246 0xc1417f8037035d 0xe04005804b060e 0x30a2005c0030246) (w 0xa40e3828903ee 0x39b4565831d1102 0x1d2c3758a3b026a 0x32443ce87971302)))) (q (q (q (w 0x239405784810696 0x3bc452826700d2 0x1740ad88568053 0x1eb4478403782a2) (w 0x544014809f09a6 0x1c452806911ca 0x369445d806511ce 0x20a202ec0030016)) (q (w 0xdc0b6837d060e 0x19044738029013e 0x2c6d288bb00ba 0x1c0a8812300ca) (w 0xc7c026400b8006 0x16411540378016 0x6c4197831703d2 0xb2c0d483df073e))) (q (q (w 0x1ac433386e50dd6 0x2bc0a881230d92 0x2294133806911ca 0x48c023404d800e) (w 0x240202ec03700b3 0x134c3d689330b9e 0x17406280290ab6 0x229403488e502a2)) (q (w 0x2c01b804d000e 0x20a202ec2790006 0xa42ad84d31022 0x3fdc32080c501de) (w 0x544026805d1ffa 0x239400388a5015e 0xdc005800300d2 0x6ba005c8bb04f2))))) (q (q (q (q (w 0xc5c0f48cef0672 0xb2c73687450ea2 0xe8457383a3065e 0x2bc0a88267049a) (w 0x1a44728007114a 0xe45d800b0006 0x2e07784ab043d 0xe001864701a5)) (q (w 0xad416581b10731 0x1bac36486e50cce 0xb2c76640298d62 0x2f1455681a8806f) (w 0x169402086c90dca 0x45c025404d815e 0x325c473405d8246 0x19d4096406581de))) (q (q (w 0x3bc473827900ca 0x9c0fb834e80cb 0x2454b8bc5014a 0x1c7409888a5004f) (w 0x1c032870d0da2 0x20c410d88e48123 0x19400380910e1a 0x27e00288b68123)) (q (w 0x8ca052c6b90cea 0x17bc2f484d5092e 0x109c7678da1018e 0x16241f3815d009e) (w 0x29471c88b500f6 0x20943f187b511ca 0x22ac3dd88af0012 0x1c740988027115a)))) (q (q (q (w 0x1c001870d0da2 0x794110404f84f2 0x22c4455804f014e 0x2401388af115a) (w 0x1b44386871d0262 0x2440328003000e 0x2bc06b88e48013 0x13e03280090e1a)) (q (w 0x23945498d03013d 0x22d41498279000e 0x13c45788b11156 0x2440328003000e) (w 0x9e40048f9303ce 0x13c06d88ac809f 0x1c004870d012a 0x260018a5300ca))) (q (q (w 0x13406880f3127d 0x1a447282ad01be 0x13e13c8007114a 0x48c87e802510f9) (w 0x1b4014406582b2 0x2d44480824b075e 0x239405781510246 0x1b4400388a500d2)) (q (w 0x53463d8e0880db 0x23944c185890596 0x23f40038069114a 0x295434b8f9d10ea) (w 0x48c032806d0912 0x2bc368879b02b2 0x1c452806911ca 0x21c2d28041081a))))))) (q (q (q (q (q (q (w 0x229403488e5015e 0x13c0f384b5000e 0x9e434080030012 0x24fc02a9026809f) (w 0x24001804f01a2 0x92c005404f91d2 0x544133804d0052 0x13c45288e5015e)) (q (w 0x2e003800900d2 0x3bc037802509fd 0x96004804f0246 0x6c451a80370565) (w 0x1b94113822903d2 0xa7447240298d92 0x212c09c803780d2 0x286453f8b5119c6))) (q (q (w 0x79c47580290496 0x3e4c0b181510246 0x239405785a50082 0x9e400388a500d2) (w 0x24001800b004a 0x17ba012c00314a6 0x92c4a2884100c2 0x54401481e7045a)) (q (w 0x1c34887e3114a 0x169413c80411f26 0x29bc490821f0016 0x2bc001804f004a) (w 0x24452806911ca 0x33ac2fc4009800e 0x89c11486bf0b5a 0x4c447280410a8e)))) (q (q (q (w 0x1b44386871d015e 0x9e4001824d000e 0x96043819e8017 0x2e82014c07311e1) (w 0x267c5538ad3182a 0x3e6c4e6404d92b2 0x28cc197824d009a 0x10400189d1081a)) (q (w 0x1dc703404d84f2 0x2e84128819b0a7e 0x19c5de88590eb6 0x94408d8420809f) (w 0x27400387e90e82 0x1842e186b480c3 0x150429f8481032a 0x134027840b081e))) (q (q (w 0x341c1658a330746 0x1d4c3a786e51026 0x8a40f481b1063a 0x4c40208027044e) (w 0x27438e89c311ca 0x99c00d8105015e 0x940018009049a 0x12cc191401b84f2)) (q (w 0xa413c80030f8a 0x151c4728f9303ce 0x2ca014c27915be 0x1f1414b82451e92) (w 0xbe40d1404d9b02 0x220a027c27911ca 0x12645f788490042 0x9446a980ad0646))))) (q (q (q (q (w 0xb241f38123009e 0x2bc38b8029009a 0x23943df87150f6a 0x3e4c0f38adf0a8e) (w 0xc012801b0016 0x2ef413c8009049a 0x2e47482bb0012 0xb246e4889b10b1)) (q (w 0x6bc17a890b0606 0x12c02e821315ce 0x2bc0a88123049a 0x1c452806911ca) (w 0x2c004800302be 0x164004c8bb11d2 0x2df40bd88e48017 0x9e404a8009015e))) (q (q (w 0x1c3200dc007114a 0x2c00d819f14a6 0x184a00dc8bb0006 0x1e405586330ada) (w 0x863e288fb10b2 0x6e00d8b1d0011 0x1744077809b0e19 0x23ac47188e7114a)) (q (w 0x2c00180071176 0x3e4c13e400b8036 0x22f2005c00b0037 0x9646288c120ce) (w 0x16dc340800d1f25 0x1a447280af02a2 0x22ec003800b114a 0x64c529400b803a)))) (q (q (q (w 0x2400188eb0016 0x239c08888728007 0x9e406f80ef01c2 0xe7c12481488013) (w 0x341c15a82cb012a 0x231a005c27904ce 0x230441a88cd1d9e 0xa6001888c801b)) (q (w 0x84c1268e850745 0x1360288cb68097 0x41a027c0710251 0x746b8405983d2) (w 0x176003824d0746 0x182c05880a906a5 0x233401284150282 0x1b443cd88bd0252))) (q (q (w 0x3b140b54061888a 0x23942b1864d0f92 0x12e40a186090676 0x1d2c13385670c3e) (w 0x19636487f30d62 0x1261338f7f0091 0x1c1268d710745 0x9e4081896280db)) (q (w 0x10145c7840c80df 0x119c472407384f2 0xe8c16581191cda 0x1d2c3f185ed045a) (w 0x1a4437484810f16 0x22ec40386d10d62 0xc7c4c488e30832 0x23a42d985b900e6)))))) (q (q (q (q (q (w 0x23b4001888d003a 0xc55f888c80ef 0x934524826c80f7 0x16dc2e286b900ba) (w 0x1de03b801d0b66 0x33a043c43b15ad 0x3372048c8531f62 0x96a02ccad100b2)) (q (w 0x26e48d885d05b2 0x2767dd89951019 0x27e4258995107d 0x109c49a8995122d) (w 0x404c0068267013e 0x1ac437489c30dd6 0x21e204fcd530da2 0x1cc44640a580fa))) (q (q (w 0x13ac59340a78006 0x3744bb8758815b 0x30e3218d028173 0x43144a3830111e1) (w 0x1a1c7d68dc91296 0x1a443f186d11386 0x31e13c8db50eb2 0x2e2061c2790185)) (q (w 0x23946e6901104ea 0x3fdc4e184b50186 0x1d64368878b018e 0x1dc0c281891b6a) (w 0x2e613c80a70052 0x30c472828d03c5 0x1b444e180c70172 0x6246da817f030a)))) (q (q (q (w 0x2e605380770052 0x1e40518517151d 0xb640be407990b2 0x173c4318b590187) (w 0x1ed43dc895100f2 0x23946e4828b0a82 0x24fc0418ff7218a 0x36d40c280070172)) (q (w 0x29c03b80290312 0xd47dd407984f2 0x3f0c7e38e3910e6 0xcc04f86e90d02) (w 0x252a019c2790046 0xd67dd8fad006a 0x258415582d910d1 0xf443980350516))) (q (q (w 0x21d44ca8902806b 0xf42e783e8807b 0x31429f87c10dd6 0xd47fe86411aa6) (w 0x7741338033127e 0x36d40bf818500f2 0x29c03b80290312 0x3844031403384f2)) (q (w 0xd5c06486230062 0x251411c8eff0366 0x26405090c5123e 0x19c43338d0711ca) (w 0x230c1338925154a 0x1ac43a586d10df6 0xc613c86911002 0xad47088bd10bd9))))) (q (q (q (q (w 0x38e447280bf0146 0x19d40188ff7123e 0x624420818510be 0x99c03b817f10f6) (w 0x1f8c358874b1186 0x2612018c2790d22 0x180201ac2791bd6 0xd44928c390426)) (q (w 0x37c62681e90d02 0x249c19e86c3062e 0x99c35886eb0062 0x224490887b11f2) (w 0x36d40bf80331186 0x29c03b80290312 0x80c462403184f2 0xce42988351196))) (q (q (w 0x21f444183671ac1 0x21a01ac82f109a 0xf601480770312 0x1d642698c331abd) (w 0xd44ba8f930dd2 0x5fc0c280070066 0x1dc01481891b6a 0x2142019c031007a)) (q (w 0x23f443188451296 0xa40c281890066 0x2e52019c03d00ee 0x2c5c019406384f2) (w 0xc401e8063127e 0xc40898032807b 0xb642eb8aa88067 0x24bc4a38861180e)))) (q (q (q (w 0x17344bb85cd006a 0x5d42c5897b11da 0x22340c2818902fe 0x1dc00180070066) (w 0x315401e80311f26 0x23a40188f93000e 0x3712019cbbd0063 0x356c275809d00b2)) (q (w 0x1ac437582671f76 0x134c3ae87e8806b 0xf636889c30a7a 0x403c5364035806a) (w 0x1b444e180350046 0xf401140358122 0xd456f85471b92 0xa40bf8189030a))) (q (q (w 0xf613c803300ee 0x232c275861f002d 0x284a00bc8cd10de 0xc41f3824d003e) (w 0x17447d6401f8052 0x91c43e4059928e 0x2e843e280590556 0x5fc0c28017003e)) (q (w 0xf401980770052 0x15b43ca877c803f 0xb645218aa90f6a 0x214c43788cb118a) (w 0x2e4c5544059919a 0x218405682d90b72 0x254401085d110fa 0x1ee41268795140e))))))))) (q (q (q (q (q (q (q (q (w 0x1f1428487b50f6e 0x372402c807b1742 0x7c56f854711ca 0x6240c28031007a) (w 0xcc03b802902fe 0x1dbc42e401f84f2 0x4ec23f4021909a 0x190c5af81c3034a)) (q (w 0x5fc0c28031000e 0x9e400f80770052 0x8c0f08328807b 0x1660d683288047) (w 0x16429e900b0a81 0x7a418b87571386 0x28cc54f832f2132 0x99c12682131d0a))) (q (q (w 0xf44728023185e 0x614018800700f6 0x1dc014817f0312 0x2b7a011c01f0066) (w 0x9e400f80230a96 0x1a043f78ed6803f 0x1d241ca809a8047 0x23946e480a502de)) (q (w 0x159c0c280171316 0x8c6a983e7054e 0x1dc0bf801f177a 0x328413c80310052) (w 0x8200bc031003e 0x4142aa8c5317da 0x1e8c5038951049a 0x1edc3dc89c30dd6)))) (q (q (q (w 0x8658187c10f6a 0x24ec48180a30185 0x250c441402390d2 0x112436f8ea6807b) (w 0xad41d8802b02fa 0x28c5eb877d03f6 0x219c4808809062e 0x13ac155833d164e)) (q (w 0x281c4a88023007a 0x1ee43a586eb0f2a 0x14243e087b50f6e 0x1a044dd88e51b92) (w 0x13cc01a82670042 0x1dc0bf8189030a 0x7c1538033002e 0x328413c80290062))) (q (q (w 0x157a00bc031003e 0x9e42ac401f84f2 0x8e13c855a8043 0x522018c2790995) (w 0x9e466b403384f2 0xf613c8a36806b 0x29aa02cc2791d95 0x9e467b406384f2)) (q (w 0x1e613c8cae80ef 0x79a03dc2790811 0x9e41df408784f2 0x26613c83fe8123) (w 0x21a04dc2791531 0x21431c40879f26 0x216133861f1a0e 0x20200bc01711d1))))) (q (q (q (q (w 0xe5c03780818ca6 0xa4003837b144a 0x103c5e885e880df 0x162411c8481003e) (w 0x215c33a82d911da 0x63434887e300de 0x20419388eb0052 0x2afc49f406f800e)) (q (w 0x25aa037c02900de 0x1bc33a8007023a 0x20600e87e680df 0xebc05480b10395) (w 0x230445e80250e66 0x1b443c2879b0f16 0x63400e881a804b 0x1a4472409d8052))) (q (q (w 0x40c0ea859480d3 0x1640268eb506da 0xdc481404d8426 0x16647c88fd1202) (w 0x1454020801d1591 0x1c02c804d1b6a 0x1b443c5802902a2 0x5c0348081040e)) (q (w 0x213a02cc0a7127e 0x245449788fb0832 0x16448f892d1252 0x5c0348081040e) (w 0x17202cc0a7127e 0x16602c801702a2 0x239c02ec4450d19 0x7a40198cdd012a)))) (q (q (q (w 0xcbc565831701be 0x1ac43758307073e 0x6ac29d403384ce 0x54445d80331fa6) (w 0xce03486910f6a 0x414c02f856b06ad 0x2c7bf891f00d2 0x2484420891311f2)) (q (w 0x1fcc3c580331186 0x1ac436486d10e96 0x2afc043893f1b6a 0x1a40a8804b009a) (w 0x20402c8029002e 0x30ac14a4033840e 0x6c408e8584809b 0x1674358874b0016))) (q (q (w 0x54401980291176 0x9c44744059802e 0xcc014804d00b2 0x1c452801702a2) (w 0x172a014c06f002f 0x742d980290426 0x22340c6801d00da 0x239a014c0170006)) (q (w 0x19d434088f300ca 0x23c4014859d04fa 0x12c04e40299176 0xc446818d0102) (w 0x2a019c029002e 0x19042ce85850362 0xa4358874b0066 0xc45d888d031a)))))) (q (q (q (q (q (w 0x1b4529400b802e 0x200c1364029803a 0x21cc4bf824d1492 0x1a0447988e71246) (w 0x9f435c86751f26 0x2afc18f403391e2 0xa413e80331cd6 0x2c45d888d031a)) (q (w 0x1c45280170006 0xc000888c8007 0x231a005cabf000f 0x5e46188c51306) (w 0x4247d886ad1069 0x1a4411c806911ca 0x2314461897b002e 0x199445c88cb118e))) (q (q (w 0x170200bc003054a 0xc46740298402 0x240c180892e8067 0x1ed43f18935124e) (w 0x5c4848691066e 0x2c01982d5127e 0x2382025c081000e 0x235c46d8847006e)) (q (w 0x1a01bc00311b2 0x122457e404d80e6 0x12c01b82d500d2 0x18a42c940598102) (w 0x6fc20983370c4e 0x23e44a289270bee 0x200440980591242 0x5c348875f0fc6)))) (q (q (q (w 0xdc00382a50006 0x13449f80810096 0x23c065401791e2 0x8d42c888350fea) (w 0x1ed40ec82c50fb6 0x22f45d586911212 0xc61788c5119a 0x204479403785aa)) (q (w 0x125c00784528097 0x341c015880509ce 0x9fc17081d31eb6 0xb54484800304ce) (w 0x1d7c410874f13ca 0x12c00d83370da6 0x204019800b006e 0x362007c8e9000e))) (q (q (w 0xc015c01d1c8a 0x23c40078017000e 0x54404d8258801f 0x22ec57888f2802f) (w 0x1d7c040803305aa 0x15c03d40378d22 0xdc529810f0097 0x247201bc00f000e)) (q (w 0x2a405889030396 0x39b468380850ae6 0x1a4440080250092 0x1e143c586b10e96) (w 0x13636487f30da2 0x2afc57e8f930d02 0xb5413e88eb14a6 0x20401b80690066))))) (q (q (q (q (w 0x15ac3fa4059800e 0x940268d070092 0x1ac4364874b0fe6 0x23ac4c48681032e) (w 0xcc16a801d04fa 0x164025808100d2 0x23c40078007006e 0x225c2e68898801f)) (q (w 0x5c2548720804b 0xde14288f2802f 0x12645d80810066 0x2754363404b94a6) (w 0x3bc4458d9d159e 0x42c0348ae90432 0x16664b804d84ce 0x29bc42381650049))) (q (q (w 0x20400180b700b2 0x37c34d40598096 0x2b2202bc057137e 0x23cc56781e90d66) (w 0x2afc49f8267054a 0xc02c88bb0066 0x24202cc04b0102 0x9c386405f812a)) (q (w 0xa1444f8f951f8a 0x5c2013c6b11302 0x1a444f8fc5015e 0x2a5c004888c80cb) (w 0x22ec032c065066e 0x1640408c9714a6 0x17a02cc04b0066 0x239c10c906701be)))) (q (q (q (w 0x81c47588f311c6 0x2afc49f86d10f36 0x12c03480591176 0x266446a404b8102) (w 0x10a02cc8e1117e 0x12e00782a50096 0x22ec0408207004d 0x15fc331406d8066)) (q (w 0x1a44409875f09b2 0x10c55f806c80df 0x3a036c00f054a 0x722039c2a5017a) (w 0x24bc48e8fc5088a 0x235203dc267113e 0x83a042c8d71d36 0x212043cc8113a6))) (q (q (w 0x239a042c88b015e 0x26e133808f810e 0x270c3af8813057d 0x223204ec7570e9e) (w 0x81c03d80850136 0xf9c001807311ca 0x2afc45d808100da 0x1b600782a50086)) (q (w 0x1b41648abf132d 0x35e2036c04b0006 0x1ce44588d5015e 0x12c1f38b7f00d9) (w 0x2224617803880db 0xe600188c31172 0x52c47084d90031 0xc46b888b11aa))))))) (q (q (q (q (q (q (w 0x19c550809c8033 0x2e840778087041e 0x26c452c8d810166 0xe41338019004e) (w 0x81c5de800f0caa 0x13200cc06d0096 0x23405b85e70ba2 0xc1038bbd0032)) (q (w 0x234200cc06d0096 0x391201cc903050a 0x20d4321824f006a 0x184207841b11ca) (w 0x22f44608c2f0252 0x2ef400c800f1186 0xd6036804b040e 0xd40878037119d))) (q (q (w 0x12c0368003177a 0x12c00180190056 0xe344f4837e8033 0xa9400c8042806b) (w 0x65c0244019801e 0xa9402180190096 0x2444464037801e 0x17410780df012a)) (q (w 0x23cc4738cdd0432 0x22ec13388cf003a 0x1a400186b10dd6 0x3c01b8207177a) (w 0x12c00c81970096 0x3e152800f0086 0x341c19983310445 0x1ac43a5890910aa)))) (q (q (q (w 0x54402b401984ce 0x9f435c897e806f 0x161c5434043801e 0x16e42be861f066e) (w 0x2ef42d986b911e6 0x233c45d827d11e2 0x3c021801d1576 0x3c15282870006)) (q (w 0x1ddc5b785448087 0x121c241841f0bc2 0x1364090807d0a7e 0x12402980b68093) (w 0x1eac3d187690f6a 0x230426c8445097e 0x22e446388c3119a 0x20400785670006))) (q (q (w 0x227c532891c8093 0x11242ed81828097 0x1fdc12b860d0302 0xb34168879d0f82) (w 0x224c7ab803504e6 0x99c15288e5122e 0x1041a24057866e 0x14fc3e0898118f2)) (q (w 0x24c07683a5083e 0x16ca030c3e7015e 0x2042e58067803a 0x230c041804e80db) (w 0x4cc0228cc2809f 0x69c444806b0a1a 0x26042a28341157e 0x1f0416682d10ed2))))) (q (q (q (q (w 0x3421380750476 0x2334460883509b2 0xc45c88c71186 0x36021800f054a) (w 0x244c02b82571dd1 0x1164728917123a 0x90c493805b1269 0xe400c86eb050a)) (q (w 0x16200cc6910d62 0x6201cc8d71442 0xc0278039063e 0x10c32a800f0ace) (w 0x13640e840198102 0xc44588d71442 0x2240b28a1e8073 0x2ba40858039009a))) (q (q (w 0xe603480810006 0x2bb404c80df0f51 0x24744898e35066e 0x1b46508042809b) (w 0x120c030404f801e 0x111403e8049090e 0x4c44488e50022 0x3426c82411426)) (q (w 0x231c46188cd1182 0x2040078567054a 0x81c02781ef07ce 0x24c2438afa801b) (w 0x3bc14080af0ed6 0x12c44f84450ac6 0x112008c267123a 0x99c0438035059a)))) (q (q (q (w 0x3cda01ac33711ca 0x4401a857700aa 0x9c472804f0ace 0x4c1f3800d0066) (w 0xc0078081040e 0x249c01a88948023 0x3c2b380270022 0x3401982070102)) (q (w 0x10c6508abf0026 0x81c00c400d801e 0x3c0218ca1001a 0x1eac0d8802e801b) (w 0x222c02a8a29044a 0x1364222899700fe 0x235c47088d5157e 0x1a404080031172))) (q (q (w 0x13c0f78207001a 0x3b2402980368023 0xc00888bb11d2 0x1922008c00d001e) (w 0x204c19b84d9084a 0x14c34888f3009a 0x17c02e401384ce 0x244c00cc21901be)) (q (w 0x233c00989270112 0x7bc45d82670072 0x3c02186410006 0x34034804f0102) (w 0x10c6508011040e 0x3044f0400d801e 0x52c83c84dd09be 0x222c03984450502)))))) (q (q (q (q (q (w 0x159c00188e111aa 0x138447283e70102 0x3c021800d040e 0x3694425401184ce) (w 0x24d448e889f0622 0x3410380810caa 0x22ec008800f0086 0x4c047888c8027)) (q (w 0x81c27088e50022 0x99c0078043001a 0x5a2008cabf1176 0x2afc00180139b4a) (w 0x3c650800d0022 0xc7c14240118086 0x4404088bb11e6 0x10c0078ca10066))) (q (q (w 0x23540a58218804f 0xc4708a211116 0x3445d804700ca 0x204008802700d2) (w 0x3600888ed0422 0x1a4479801911cd 0x20401388bb04ce 0x10c320800d12a6)) (q (w 0x3284008831f001e 0x190433d800f0086 0x36152800f0086 0xa82007c4a9003d) (w 0x222444a889f004a 0x4600188991116 0x239200cc00d1149 0x23540a58005056e)))) (q (q (q (w 0x1600188b911c2 0x1544878283122d 0x22ec1a280258082 0x325c3228011000a) (w 0x294c00c800b029e 0x87c19b81c4800b 0x235c44a8a6f124e 0x53c64b80051186)) (q (w 0x2c00180190c8a 0x2c2400c4005957e 0x1600580050c82 0xc005cabf1d91) (w 0x944674005800a 0x22ec001902114a6 0x1c0a78c97068a 0x4a008cabf0032))) (q (q (w 0x140018011157e 0x146ff8018800b 0x223419088e6800b 0x53c00188cf11e6) (w 0xd14020864500ee 0x23a445d8019000e 0x2afc00283e716fe 0x2a008c019024e)) (q (w 0x440028003163a 0x22b40ed8014800b 0x3400188a3110e 0x46432800b800a) (w 0x14001803f1119 0x24fa008c0110016 0x2c32280111612 0x2e00d8005000e))))) (q (q (q (q (w 0x1e7a008c00511c5 0x8ec1d48b2f0052 0x121c05a80631092 0x15a46e480cb0906) (w 0xb040088419100e 0x1434887b50fc6 0xcc00c8d6511ca 0x3ffc49f40118016)) (q (w 0x23b400c80050022 0x44322810c8023 0x4e00c800b0176 0x3f0a00ace19127d) (w 0x966e6875b0a9e 0x23cc4cc827511d5 0x1ed43ac86e9004a 0x96368878b0d22))) (q (q (w 0x1443ad8fdf1f85 0x1c46da89030bca 0x9e00580050832 0x140138b090049) (w 0x5447286450016 0xcc002814f0026 0x18a005c0190022 0x2c4764011816a)) (q (w 0x25c42a400b91d2 0x15e2009cb2f0f3e 0x1f8c3e785ef1c22 0x1adc2c4841d017e) (w 0x237c41b8c8b104a 0xc45c88d111b2 0x6200ac8e5000a 0x266a012c0071aca)))) (q (q (q (w 0x236400a88d503da 0x1e6c002800311a2 0x20d200ac8e50da2 0x232c45e88c51bf2) (w 0x1b9c0094027800a 0x8ec41c40138d6e 0x6dc44140138026 0x8ec05f8f290082)) (q (w 0x1400989011092 0x266c01388eb1336 0x19fa009c6b70dce 0x3cfa013c8f70156) (w 0x9c1d7812f1642 0x4c04a80b516ce 0x1e6c01288e5002a 0x24fc00582070da2))) (q (q (w 0x23b40038019000a 0x1c748800a800f 0x6432280768027 0x215a012c007002b) (w 0x242d3857b068e 0x24fc35889810016 0x6401d888d000a 0x22ec003801311ca)) (q (w 0x234483388d48027 0x238a013c0050006 0x2394014c8e720ce 0x2c4cd80950176) (w 0x24fc368879b0026 0xb2c36b402f800a 0x3ae424088550b0e 0x230441a87330476)))))))) (q (q (q (q (w 0x1400188b9117a 0x2382019c6910fc6 0x6dc0a788710ede 0x20dc04a80bf0082) (w 0xc46888d5004e 0x1040db4027800a 0x238c41c8095017e 0xa6438940358052)) (q (w 0xde00280031076 0x394589897d0f51 0xe641f882f066a 0x161c16589050cd5) (w 0xe411d8eb910aa 0x191434887e30ebe 0x20fa01cc033006e 0x254833887911a6))) (q (q (w 0x9c01a80370072 0xbc6b288e50066 0x1bac3cd87850032 0x1a4435886d11026) (w 0x2c0038005127e 0x23b447580250026 0x1e006859b0036 0x134c3f285b900cd)) (q (w 0x18742c388f3081e 0xd1c00b801f0046 0x1c8400084a9138e 0x5440018ec9111a) (w 0x23b40068007114a 0x662005c005063e 0x215c03c8041017e 0x1a40a8883902e6)))) (q (q (w 0xa4093401391c6 0x266c0c5809501f2 0x3e427b8030802f 0x1b443cd80168033) (w 0x23a4009806911d6 0x4442b8dff02ee 0x1418f800b0026 0x233c00688a511da)) (w 0x4462480070006 0x233c476800b0026 0x340018007114a 0x7800a)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,136352328269855),(1,1581242),(2,1695930),(3,1966266),(4,123699017801755),(6,1523767),(7,1121520016233332889),(10,16711901370),(12,123709756268701),(14,171),(16,123709823844560),(21,1085490668384804897),(22,37222562533781193573615816906885038111),(30,16980558043),(51,236),(55,5050929095591584926210689746821152),(69,16779255991),(147,1499250),(260,136905371803727),(335,1013428674085724253),(415,126456119107681),(650,12322888959833724805134),(856,3539054),(859,3473518),(867,4612181473766201106491),(872,3506286),(921,4243215057748501389391),(964,3481935),(973,3514711),(975,495431697165582368),(1041,4612231017211601191004),(1212,10551893430268634284049),(1216,3547423),(1370,135252212441174),(1445,1121523862846480534),(1502,2072817),(1522,132503433461929),(1687,187),(1714,14429905055),(1750,136349643120727),(1767,10551929459065653248025),(1791,1892535),(1826,132502560956561),(1864,16711950551),(1892,123158188507169),(1940,4058576462630694920209),(1964,11812552719),(2087,12323366350190788861966),(2099,103367400792108542871592982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2404676 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x2232005c5f10041 0x22940028ec9005a 0x23a400188cf001a 0x106c7ac85148023) (w 0x2ad43cf8839045a 0xcdc008802b1c8a 0x1adc01e878911e6 0xcfc2e888f10c8a)) (q (w 0x740038dff11d6 0xc467800d114a 0x23a400288e31176 0x4410480008027) (w 0x238c0038003111a 0x19d44794011800a 0x233c045802b00de 0x4c47388bb0006))) (q (q (w 0x1447188eb0ba2 0x23c432280070022 0x3445288e9067e 0x4600688a51bfe) (w 0x215c219819d001d 0x26044bc8dcf1072 0x2474886b111ca 0x22ec00188cf0002)) (q (w 0x23ac2e88011000e 0x413a000c00511c6 0x1e2411685fd1eb2 0x6443986b71e52) (w 0x22ec00188cf003a 0x23ac2e88011000e 0x3594472800511c6 0x344528001111a)))) (q (q (q (w 0x120414f8dac8013 0x16e439988f31046 0x440338127177a 0x1447188eb0ba2) (w 0x239c4788d6511ca 0x223472288390012 0x22945f285a90002 0x26003801d001a)) (q (w 0x2c5a5400f802a 0x1b1c04a848109a6 0x419c39988f3035e 0x49c5de85c50b72) (w 0x22ec00188cf00ce 0x44468d6511ca 0x4400486d10f36 0x1447188eb0ba2))) (q (w 0x1c00688a517ca 0x37fc00788e7003a 0x697800d114a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h95 h97 h117 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u87 := (R u97 (R Z4021 u23 23) 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u119 := (R u127 (R u117 (R u87 Z2847 87) 117) 127)
  have good : Claims4 f s2404676 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3858,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1094 18),Z1984,Z2920⟩,⟨⟨(R u1 Z421 1),Z3958,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,Z2223,(R u127 (R u117 Z3164 117) 127)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4112,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1436,(R (R Z2380 u102 102) u106 106),Z3417⟩,⟨Z807,Z1606,(R (R (R Z2643 u99 99) u113 113) u119 119),Z3663⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R u87 Z1176 87) u95 95),Z2027,Z2968⟩,⟨⟨Z520,Z4034,Z520,Z520⟩,(R u82 Z1334 82),Z2249,Z3222⟩,⟨⟨Z723,Z4137,Z723,Z723⟩,Z1479,(R u127 Z2418 127),Z3488⟩,⟨Z823,(R (R Z1656 u95 95) u128 128),Z2682,Z3726⟩⟩,⟨⟨⟨Z300,Z3909,Z300,Z300⟩,(R u87 Z1211 87),Z2070,(R u127 Z3049 127)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4055,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R Z1388 u95 95),(R Z2299 u61 61),(R u63 Z3265 63)⟩,⟨Z763,Z1515,Z2460,Z3560⟩,⟨(R u87 Z961 87),(R u34 Z1811 34),(R (R Z2778 u50 50) u53 53),Z3764⟩⟩,⟨⟨⟨Z362,Z3934,Z362,Z362⟩,Z1239,Z2170,(R Z3094 u59 59)⟩,⟨⟨Z621,Z4078,Z621,Z621⟩,Z1411,Z2339,Z3327⟩,⟨Z785,Z1540,(R Z2487 u128 128),Z3615⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),Z2869,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3862,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1108 82),(R (R Z2008 u101 101) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z459,Z3965,Z459,Z459⟩,(R u18 Z1299 18),Z2229,Z3194⟩,⟨⟨Z687,Z4118,Z687,Z687⟩,Z1440,(R u63 Z2388 63),Z3439⟩,⟨Z811,Z1623,Z2652,Z3684⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3885,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2033,Z2978⟩,⟨⟨Z528,Z4039,Z528,Z528⟩,Z1344,Z2268,(R Z3227 u128 128)⟩,⟨⟨Z729,Z4154,Z729,Z729⟩,(R Z1496 u95 95),(R u127 Z2425 127),Z3495⟩,⟨(R u82 Z906 82),Z1751,(R (R Z2697 u100 100) u114 114),Z3739⟩⟩,⟨⟨⟨Z309,Z3916,Z309,Z309⟩,(R u87 Z1215 87),Z2080,(R u127 Z3056 127)⟩,⟨⟨Z574,Z4062,Z574,Z574⟩,(R Z1393 u95 95),(R (R Z2323 u101 101) u105 105),(R u63 Z3269 63)⟩,⟨(R Z773 u95 95),Z1525,Z2465,Z3578⟩,⟨(R u18 Z973 18),(R u34 Z1815 34),Z2794,Z3774⟩⟩,⟨⟨⟨Z385,Z3939,Z385,Z385⟩,Z1251,(R Z2191 u59 59),(R Z3118 u128 128)⟩,⟨⟨Z631,(R u97 Z4086 97),Z631,Z631⟩,Z1415,Z2344,Z3337⟩,⟨Z789,Z1546,Z2595,Z3619⟩,⟨Z1023,Z1961,Z2880,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1115 82),Z2013,(R (R Z2959 u105 105) u113 113)⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z3970,(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,(R u82 Z1319 82),Z2235,(R Z3199 u61 61)⟩,⟨⟨Z703,Z4123,Z703,Z703⟩,Z1447,(R u63 Z2396 63),Z3456⟩,⟨Z815,Z1631,Z2656,Z3703⟩⟩,⟨⟨⟨Z249,Z3897,Z249,Z249⟩,Z1197,Z2047,Z2992⟩,⟨⟨Z532,Z4046,Z532,Z532⟩,(R Z1364 u59 59),(R (R Z2273 u100 100) u106 106),(R u63 Z3244 63)⟩,⟨⟨Z748,Z4162,Z748,Z748⟩,Z1501,Z2435,Z3505⟩,⟨Z917,Z1764,(R (R u117 (R Z2748 u113 113) 117) u119 119),Z3749⟩⟩,⟨⟨⟨(R u87 Z334 87),Z3923,(R u87 Z334 87),(R u87 Z334 87)⟩,Z1222,(R u34 Z2119 34),(R u127 Z3063 127)⟩,⟨⟨Z590,Z4067,Z590,Z590⟩,Z1399,(R (R Z2328 u101 101) u105 105),(R u63 Z3273 63)⟩,⟨Z777,Z1530,Z2472,Z3591⟩,⟨(R u18 Z985 18),(R (R Z1877 u33 33) u53 53),(R u63 Z2823 63),Z3794⟩⟩,⟨⟨⟨Z403,Z3946,Z403,Z403⟩,(R Z1260 u17 17),Z2203,(R Z3123 u128 128)⟩,⟨⟨Z637,(R u97 Z4100 97),Z637,Z637⟩,Z1425,Z2354,Z3372⟩,⟨Z793,Z1551,Z2606,Z3635⟩,⟨(R u117 Z1058 117),Z1968,Z2897,Z3835⟩⟩⟩,⟨⟨⟨⟨Z184,Z3876,Z184,Z184⟩,(R u87 Z1156 87),Z2019,(R (R Z2963 u105 105) u113 113)⟩,⟨⟨Z515,Z3977,Z515,Z515⟩,(R u82 Z1328 82),Z2241,Z3210⟩,⟨⟨Z719,Z4130,Z719,Z719⟩,(R Z1470 u61 61),(R u63 Z2402 63),Z3463⟩,⟨Z819,Z1649,(R Z2671 u50 50),Z3719⟩⟩,⟨⟨⟨(R Z272 u2 2),(R u97 Z3905 97),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1201,(R (R Z2060 u100 100) u102 102),(R (R Z3015 u106 106) u114 114)⟩,⟨⟨Z548,Z4050,Z548,Z548⟩,Z1371,Z2283,(R u127 Z3253 127)⟩,⟨⟨Z754,Z4166,Z754,Z754⟩,Z1508,Z2453,Z3525⟩,⟨(R (R Z940 u17 17) u23 23),(R u34 Z1800 34),Z2753,Z3760⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3928,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1226,(R u34 Z2131 34),Z3087⟩,⟨⟨Z614,Z4073,Z614,Z614⟩,Z1404,Z2332,Z3319⟩,⟨Z781,Z1535,(R Z2482 u128 128),Z3596⟩,⟨(R u82 Z1000 82),(R u34 Z1912 34),Z2862,Z3816⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3951,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1282 u73 73) u81 81),(R Z2219 u105 105),(R u127 Z3154 127)⟩,⟨⟨Z648,Z4105,Z648,Z648⟩,Z1429,Z2365,Z3395⟩,⟨Z797,(R u63 Z1563 63),(R Z2619 u59 59),Z3642⟩,⟨(R u18 Z1082 18),Z1977,(R (R Z2907 u119 119) u128 128),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1095 18),Z1993,Z2922⟩,⟨⟨(R u1 Z423 1),Z3959,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1290 18),Z2224,(R u127 (R u117 Z3165 117) 127)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4113,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1437,(R (R Z2381 u102 102) u106 106),Z3424⟩,⟨Z808,Z1617,(R (R Z2645 u99 99) u119 119),Z3670⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3882,(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2028,Z2969⟩,⟨⟨Z522,Z4035,Z522,Z522⟩,Z1337,Z2255,(R Z3224 u128 128)⟩,⟨⟨Z724,Z4138,Z724,Z724⟩,Z1480,(R u127 Z2420 127),Z3489⟩,⟨Z825,(R (R Z1657 u95 95) u128 128),Z2691,Z3733⟩⟩,⟨⟨⟨Z302,Z3912,Z302,Z302⟩,(R u87 Z1212 87),Z2074,(R u127 Z3050 127)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4056,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R Z1389 u95 95),(R Z2300 u61 61),(R u63 Z3266 63)⟩,⟨Z765,Z1516,Z2461,Z3572⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1812 34),(R u117 Z2781 117),Z3765⟩⟩,⟨⟨⟨Z375,Z3936,Z375,Z375⟩,Z1242,Z2172,(R Z3096 u59 59)⟩,⟨⟨Z622,(R u97 Z4080 97),Z622,Z622⟩,Z1412,Z2341,Z3328⟩,⟨Z786,Z1541,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3616⟩,⟨(R u82 Z1011 82),(R u34 Z1923 34),Z2872,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1109 82),(R (R Z2009 u99 99) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z483 u2 2),Z3966,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1303 18),Z2230,Z3195⟩,⟨⟨Z692,Z4120,Z692,Z692⟩,Z1441,(R u63 Z2390 63),Z3445⟩,⟨Z812,Z1628,Z2653,Z3686⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3886,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2034,(R Z2989 u50 50)⟩,⟨⟨Z529,Z4040,Z529,Z529⟩,Z1349,(R (R Z2270 u100 100) u106 106),(R u63 Z3234 63)⟩,⟨⟨Z735,Z4155,Z735,Z735⟩,(R Z1497 u95 95),(R u127 Z2427 127),Z3496⟩,⟨(R u82 Z907 82),Z1752,(R (R Z2699 u100 100) u114 114),Z3741⟩⟩,⟨⟨⟨Z315,Z3917,Z315,Z315⟩,(R u87 Z1216 87),Z2083,(R u127 Z3057 127)⟩,⟨⟨Z575,Z4063,Z575,Z575⟩,Z1394,(R (R Z2324 u101 101) u105 105),(R u63 Z3270 63)⟩,⟨(R Z774 u95 95),Z1527,Z2466,Z3579⟩,⟨(R u18 Z974 18),Z1854,(R (R Z2805 u102 102) u114 114),Z3784⟩⟩,⟨⟨⟨Z398,Z3940,Z398,Z398⟩,Z1254,(R Z2193 u59 59),(R Z3119 u128 128)⟩,⟨⟨Z632,(R u97 Z4092 97),Z632,Z632⟩,Z1421,Z2345,Z3339⟩,⟨Z790,Z1548,Z2598,Z3620⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),Z1962,Z2881,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1119 82),Z2014,(R Z2960 u113 113)⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z3971,(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,(R u82 Z1322 82),Z2236,(R Z3200 u61 61)⟩,⟨⟨Z707,Z4124,Z707,Z707⟩,Z1452,(R u63 Z2398 63),Z3458⟩,⟨Z816,Z1643,Z2664,Z3706⟩⟩,⟨⟨⟨Z261,Z3901,Z261,Z261⟩,Z1198,Z2057,Z2995⟩,⟨⟨Z536,Z4047,Z536,Z536⟩,(R Z1366 u59 59),(R (R Z2275 u100 100) u106 106),(R u63 Z3245 63)⟩,⟨⟨Z749,Z4163,Z749,Z749⟩,Z1502,Z2446,Z3506⟩,⟨Z926,(R Z1768 u33 33),(R (R u117 (R (R Z2749 u101 101) u113 113) 117) u119 119),Z3756⟩⟩,⟨⟨⟨Z335,Z3924,Z335,Z335⟩,Z1223,(R u34 Z2122 34),Z3068⟩,⟨⟨Z598,Z4068,Z598,Z598⟩,Z1400,Z2329,(R u63 Z3274 63)⟩,⟨Z778,Z1532,Z2474,Z3593⟩,⟨(R u82 Z997 82),(R u34 Z1906 34),(R (R Z2829 u23 23) u53 53),Z3799⟩⟩,⟨⟨⟨Z404,(R u97 Z3948 97),Z404,Z404⟩,Z1262,Z2206,(R u127 Z3151 127)⟩,⟨⟨Z638,(R u97 Z4102 97),Z638,Z638⟩,Z1426,Z2355,Z3375⟩,⟨Z794,Z1552,Z2610,Z3637⟩,⟨(R u117 (R u87 Z1064 87) 117),Z1970,Z2898,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3878,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,(R u87 Z1158 87),Z2020,(R (R Z2964 u105 105) u113 113)⟩,⟨⟨Z517,Z3978,Z517,Z517⟩,(R u82 Z1329 82),Z2242,Z3213⟩,⟨⟨Z720,Z4131,Z720,Z720⟩,(R Z1471 u61 61),(R u127 Z2411 127),Z3464⟩,⟨Z820,(R Z1653 u95 95),(R Z2673 u50 50),Z3722⟩⟩,⟨⟨⟨Z287,Z3906,Z287,Z287⟩,Z1202,(R (R Z2063 u100 100) u102 102),(R (R Z3016 u106 106) u114 114)⟩,⟨⟨Z557,(R u97 Z4052 97),Z557,Z557⟩,Z1375,Z2285,(R u127 Z3255 127)⟩,⟨⟨Z755,Z4167,Z755,Z755⟩,Z1509,Z2456,Z3546⟩,⟨(R u87 Z948 87),(R u34 Z1801 34),Z2767,Z3761⟩⟩,⟨⟨⟨Z353,Z3929,Z353,Z353⟩,Z1228,(R u34 Z2134 34),Z3091⟩,⟨⟨Z616,Z4075,Z616,Z616⟩,Z1406,Z2333,Z3321⟩,⟨Z782,Z1536,(R Z2484 u128 128),Z3602⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),Z2863,Z3817⟩⟩,⟨⟨⟨(R u1 Z414 1),Z3952,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1285 u73 73) u81 81),(R (R Z2220 u99 99) u105 105),(R u127 (R u117 Z3161 117) 127)⟩,⟨⟨Z654,Z4108,Z654,Z654⟩,Z1430,Z2371,Z3397⟩,⟨Z804,(R u63 Z1566 63),(R Z2620 u59 59),Z3644⟩,⟨(R u18 Z1083 18),Z1979,(R (R Z2909 u119 119) u128 128),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1103 82),(R (R (R Z2005 u99 99) u101 101) u119 119),Z2932⟩,⟨⟨(R u1 Z424 1),Z3960,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),Z2226,(R u127 Z3166 127)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4114,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1438,Z2382,Z3432⟩,⟨Z809,Z1618,(R (R (R Z2646 u99 99) u113 113) u119 119),Z3680⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3883,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R u87 Z1178 87) u119 119),Z2030,Z2971⟩,⟨⟨Z524,(R u97 Z4037 97),Z524,Z524⟩,Z1341,Z2256,(R Z3225 u128 128)⟩,⟨⟨Z725,Z4139,Z725,Z725⟩,Z1490,(R u127 Z2422 127),Z3491⟩,⟨Z829,(R u34 Z1719 34),(R (R Z2694 u100 100) u114 114),Z3735⟩⟩,⟨⟨⟨Z305,Z3914,Z305,Z305⟩,(R u87 Z1213 87),Z2076,(R u127 Z3051 127)⟩,⟨⟨Z565,Z4059,Z565,Z565⟩,(R Z1390 u95 95),(R Z2302 u61 61),(R u63 Z3267 63)⟩,⟨Z768,Z1519,Z2462,Z3574⟩,⟨(R u18 Z971 18),(R u34 Z1813 34),(R u117 Z2783 117),Z3771⟩⟩,⟨⟨⟨Z377,Z3937,Z377,Z377⟩,Z1247,Z2174,Z3111⟩,⟨⟨Z628,(R u97 Z4082 97),Z628,Z628⟩,Z1413,Z2342,Z3333⟩,⟨Z787,Z1542,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3617⟩,⟨(R u82 Z1012 82),(R u34 Z1924 34),Z2875,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1113 82),(R (R (R Z2010 u99 99) u101 101) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z484 u2 2),(R u97 Z3968 97),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1306 18),Z2231,Z3196⟩,⟨⟨Z694,Z4121,Z694,Z694⟩,Z1442,(R u63 Z2392 63),Z3451⟩,⟨Z813,Z1629,Z2654,Z3690⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3895,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,Z2045,(R Z2990 u50 50)⟩,⟨⟨Z530,Z4041,Z530,Z530⟩,Z1355,(R (R Z2271 u100 100) u106 106),(R u63 Z3235 63)⟩,⟨⟨Z746,Z4156,Z746,Z746⟩,(R Z1499 u95 95),(R u127 Z2428 127),Z3498⟩,⟨(R u82 Z910 82),Z1754,(R u117 Z2735 117),Z3742⟩⟩,⟨⟨⟨Z318,Z3918,Z318,Z318⟩,(R u87 Z1217 87),(R Z2086 u33 33),(R u127 Z3061 127)⟩,⟨⟨Z584,Z4064,Z584,Z584⟩,Z1395,(R Z2325 u105 105),(R u63 Z3271 63)⟩,⟨(R Z775 u95 95),Z1528,Z2468,Z3582⟩,⟨(R u18 Z981 18),Z1867,(R u63 Z2811 63),Z3787⟩⟩,⟨⟨⟨Z400,Z3944,Z400,Z400⟩,(R Z1256 u17 17),(R Z2195 u59 59),(R Z3120 u128 128)⟩,⟨⟨Z633,(R u97 Z4096 97),Z633,Z633⟩,Z1423,Z2348,Z3341⟩,⟨Z791,Z1549,Z2600,Z3632⟩,⟨(R u87 Z1051 87),Z1964,Z2883,Z3831⟩⟩⟩,⟨⟨⟨⟨Z158,Z3874,Z158,Z158⟩,(R u82 Z1120 82),Z2016,(R Z2961 u105 105)⟩,⟨⟨Z512,Z3972,Z512,Z512⟩,(R u82 Z1323 82),Z2239,(R Z3201 u61 61)⟩,⟨⟨Z715,Z4127,Z715,Z715⟩,Z1453,(R u63 Z2399 63),Z3460⟩,⟨Z817,Z1644,Z2665,Z3716⟩⟩,⟨⟨⟨Z262,Z3902,Z262,Z262⟩,Z1199,(R (R Z2058 u100 100) u102 102),Z2998⟩,⟨⟨Z544,Z4048,Z544,Z544⟩,(R Z1367 u59 59),Z2276,(R u63 Z3246 63)⟩,⟨⟨Z750,Z4164,Z750,Z750⟩,Z1503,Z2448,Z3521⟩,⟨Z937,(R Z1769 u33 33),(R (R u117 (R Z2750 u101 101) 117) u119 119),Z3758⟩⟩,⟨⟨⟨(R u87 Z336 87),Z3925,(R u87 Z336 87),(R u87 Z336 87)⟩,Z1224,(R u34 Z2125 34),Z3071⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,Z1401,Z2330,Z3317⟩,⟨Z779,Z1533,Z2476,Z3594⟩,⟨(R u82 Z998 82),(R u34 Z1910 34),Z2859,Z3800⟩⟩,⟨⟨⟨Z405,Z3949,Z405,Z405⟩,Z1265,(R (R Z2217 u99 99) u105 105),(R u127 (R u117 Z3152 117) 127)⟩,⟨⟨Z643,Z4103,Z643,Z643⟩,Z1427,Z2358,Z3384⟩,⟨Z795,(R u63 Z1557 63),(R Z2615 u59 59),Z3639⟩,⟨(R u18 Z1077 18),Z1971,Z2901,Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3879,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,(R u87 Z1161 87),Z2021,Z2965⟩,⟨⟨Z518,Z3979,Z518,Z518⟩,(R u82 Z1331 82),Z2243,Z3220⟩,⟨⟨Z721,Z4132,Z721,Z721⟩,(R Z1473 u61 61),(R u127 Z2414 127),Z3465⟩,⟨Z821,(R (R Z1654 u95 95) u128 128),Z2678,Z3724⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z3907,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,(R Z1205 u23 23),Z2065,(R (R Z3017 u106 106) u114 114)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4053,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1376,Z2294,(R u127 Z3258 127)⟩,⟨Z757,Z1510,Z2458,Z3553⟩,⟨(R u87 Z950 87),(R u34 Z1803 34),Z2768,Z3762⟩⟩,⟨⟨⟨Z356,Z3930,Z356,Z356⟩,Z1235,(R u34 Z2135 34),(R Z3092 u59 59)⟩,⟨⟨Z617,Z4076,Z617,Z617⟩,Z1407,Z2335,Z3323⟩,⟨Z783,Z1538,(R Z2485 u128 128),Z3613⟩,⟨(R u82 Z1008 82),(R u34 Z1917 34),Z2865,Z3821⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3955,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1286 u73 73) u81 81),(R Z2221 u99 99),(R u127 Z3162 127)⟩,⟨⟨Z660,Z4110,Z660,Z660⟩,Z1432,(R (R Z2376 u102 102) u106 106),Z3412⟩,⟨Z805,(R u63 Z1569 63),(R (R (R Z2641 u99 99) u113 113) u119 119),Z3651⟩,⟨(R u18 Z1087 18),Z1982,(R (R Z2910 u119 119) u128 128),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1107 82),(R (R (R Z2007 u99 99) u101 101) u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z3964,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),Z2228,Z3177⟩,⟨⟨Z671,Z4115,Z671,Z671⟩,Z1439,(R u63 Z2385 63),Z3437⟩,⟨Z810,Z1620,Z2647,Z3683⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2031,Z2977⟩,⟨⟨Z525,Z4038,Z525,Z525⟩,Z1342,Z2259,(R Z3226 u128 128)⟩,⟨⟨Z726,Z4140,Z726,Z726⟩,(R Z1495 u95 95),(R u127 Z2424 127),Z3493⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2696 u100 100) u114 114),Z3737⟩⟩,⟨⟨⟨Z307,Z3915,Z307,Z307⟩,(R u87 Z1214 87),Z2077,(R u127 Z3055 127)⟩,⟨⟨Z568,Z4061,Z568,Z568⟩,(R Z1392 u95 95),Z2312,(R u63 Z3268 63)⟩,⟨(R Z771 u95 95),Z1520,Z2463,Z3575⟩,⟨(R u18 Z972 18),(R u34 Z1814 34),(R u117 Z2788 117),Z3773⟩⟩,⟨⟨⟨Z378,Z3938,Z378,Z378⟩,Z1248,Z2179,Z3112⟩,⟨⟨Z630,(R u97 Z4084 97),Z630,Z630⟩,Z1414,Z2343,Z3335⟩,⟨Z788,Z1545,Z2594,Z3618⟩,⟨Z1021,Z1958,Z2878,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1114 82),Z2011,Z2945⟩,⟨⟨Z497,Z3969,Z497,Z497⟩,(R u82 Z1316 82),Z2233,(R Z3198 u61 61)⟩,⟨⟨Z695,Z4122,Z695,Z695⟩,Z1444,(R u63 Z2394 63),Z3452⟩,⟨Z814,Z1630,Z2655,Z3691⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3896,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1196,Z2046,(R Z2991 u50 50)⟩,⟨⟨Z531,Z4044,Z531,Z531⟩,(R Z1363 u59 59),(R Z2272 u106 106),(R u63 Z3236 63)⟩,⟨⟨Z747,Z4157,Z747,Z747⟩,Z1500,Z2430,Z3500⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1763,(R (R u117 (R (R Z2747 u101 101) u113 113) 117) u119 119),Z3745⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3919,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u87 Z1218 87),(R Z2089 u33 33),(R u127 Z3062 127)⟩,⟨⟨Z588,(R u97 Z4066 97),Z588,Z588⟩,Z1398,(R (R Z2327 u101 101) u105 105),(R u63 Z3272 63)⟩,⟨(R Z776 u95 95),Z1529,Z2470,Z3589⟩,⟨(R u18 Z983 18),(R (R Z1875 u33 33) u53 53),(R u63 Z2814 63),Z3789⟩⟩,⟨⟨⟨Z401,Z3945,Z401,Z401⟩,(R Z1259 u17 17),(R Z2196 u59 59),(R Z3122 u128 128)⟩,⟨⟨Z634,(R u97 Z4098 97),Z634,Z634⟩,Z1424,Z2351,Z3351⟩,⟨Z792,Z1550,Z2601,Z3633⟩,⟨(R u117 (R u87 Z1053 87) 117),Z1965,Z2884,Z3833⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z3875,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1121 82),Z2017,(R (R Z2962 u105 105) u113 113)⟩,⟨⟨Z513,Z3975,Z513,Z513⟩,(R u82 Z1325 82),Z2240,Z3203⟩,⟨⟨Z716,Z4129,Z716,Z716⟩,(R Z1469 u61 61),(R u63 Z2401 63),Z3462⟩,⟨Z818,Z1646,(R Z2670 u50 50),Z3718⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3903,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1200,(R (R Z2059 u100 100) u102 102),Z3004⟩,⟨⟨Z545,Z4049,Z545,Z545⟩,Z1369,Z2281,(R u63 (R (R Z3247 u59 59) u61 61) 63)⟩,⟨⟨Z751,Z4165,Z751,Z751⟩,Z1504,Z2450,Z3524⟩,⟨(R (R Z938 u17 17) u23 23),(R Z1770 u33 33),(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u119 119),Z3759⟩⟩,⟨⟨⟨(R u87 Z346 87),(R u97 Z3927 97),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1225,(R u34 Z2128 34),Z3086⟩,⟨⟨Z613,Z4070,Z613,Z613⟩,Z1403,Z2331,Z3318⟩,⟨Z780,Z1534,Z2479,Z3595⟩,⟨(R u82 Z999 82),(R u34 Z1911 34),Z2860,Z3813⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3950,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1274,(R (R Z2218 u99 99) u105 105),(R u127 Z3153 127)⟩,⟨⟨Z647,Z4104,Z647,Z647⟩,Z1428,Z2359,Z3385⟩,⟨Z796,(R u63 Z1560 63),(R Z2616 u59 59),Z3641⟩,⟨(R u18 Z1081 18),Z1974,(R (R Z2906 u119 119) u128 128),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u87 Z1167 87),Z2025,Z2966⟩,⟨⟨Z519,Z3980,Z519,Z519⟩,(R u82 Z1332 82),Z2247,Z3221⟩,⟨⟨Z722,Z4135,Z722,Z722⟩,Z1478,(R u127 Z2416 127),Z3467⟩,⟨Z822,(R (R Z1655 u95 95) u128 128),Z2680,Z3725⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z3908,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,(R u87 Z1210 87),Z2067,(R u127 Z3045 127)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4054,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1381,(R Z2297 u61 61),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩,⟨Z759,Z1513,Z2459,Z3559⟩,⟨Z952,(R u34 Z1810 34),(R (R Z2776 u50 50) u53 53),Z3763⟩⟩,⟨⟨⟨Z361,Z3931,Z361,Z361⟩,Z1236,(R u34 Z2137 34),(R Z3093 u59 59)⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,Z1410,Z2337,Z3325⟩,⟨Z784,Z1539,(R Z2486 u128 128),Z3614⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),Z2866,Z3823⟩⟩,⟨⟨⟨(R u1 Z420 1),Z3957,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1287 u73 73) u81 81),(R (R Z2222 u99 99) u105 105),(R u127 Z3163 127)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4111,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1433,(R (R Z2377 u102 102) u106 106),Z3415⟩,⟨Z806,(R u63 Z1572 63),(R (R Z2642 u113 113) u119 119),Z3661⟩,⟨(R u18 Z1089 18),Z1983,Z2912,Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
