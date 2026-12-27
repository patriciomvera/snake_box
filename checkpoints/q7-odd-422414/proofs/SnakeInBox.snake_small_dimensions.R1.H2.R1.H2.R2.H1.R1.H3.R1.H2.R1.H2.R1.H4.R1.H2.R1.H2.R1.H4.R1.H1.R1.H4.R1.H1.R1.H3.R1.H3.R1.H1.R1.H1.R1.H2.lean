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
private def s1951275 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1999091) (lf 141838208024582) (lf 141838208024582)) (node (lf 53328528777233) (lf 3408225) (lf 53328528777233) (lf 53328528777233)) (node (lf 172627486801970) (lf 1966192) (lf 172627486801970) (lf 172627486801970)) (lf 136904298930391)) (node (node (lf 7674638256168252850316) (lf 778303) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 160532187676712) (lf 3187075) (lf 160532187676712) (lf 160532187676712)) (node (lf 12953526449) (lf 138555109113976) (lf 12953526449) (lf 12953526449)) (lf 68725718605853)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 62126769446929) (lf 131951059927056) (lf 62126769446929) (lf 62126769446929)) (lf 1712209) (lf 6376054815)) (node (node (lf 86441664369572064459407374) (lf 3375425) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11437260579666835849238) (lf 138548935098396) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 12617996333166656798742) (lf 66528037642343))) (node (node (node (lf 11275468937) (lf 13724936103172250435636) (lf 11275468937) (lf 11275468937)) (node (lf 53330676293657) (lf 3514795) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548349) (lf 123159127523406) (lf 1548349) (lf 1548349)) (lf 50033349713947)) (node (node (lf 47832447000599) (lf 2072769) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282306727) (lf 3416479) (lf 12282306727) (lf 12282306727)) (lf 56630687948871) (lf 139103053766813)) (node (node (lf 6107127827) (lf 3211543) (lf 6107127827) (lf 6107127827)) (node (lf 16174686353) (lf 100065759117336) (lf 16174686353) (lf 16174686353)) (lf 53331750412305) (lf 53332287299617)) (node (node (lf 87971601793166) (lf 3293509) (lf 87971601793166) (lf 87971601793166)) (node (lf 101167352037526) (lf 136350046027806) (lf 101167352037526) (lf 101167352037526)) (lf 14497276054) (lf 2072817))) (node (node (node (lf 1171471) (lf 2039929) (lf 1171471) (lf 1171471)) (node (lf 106113677910173) (lf 3457393) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311901) (lf 123159664394326) (lf 68723839311901) (lf 68723839311901)) (lf 1802459)) (node (node (lf 100615985504407) (lf 1974497) (lf 100615985504407) (lf 100615985504407)) (node (lf 11342766217) (lf 3441023) (lf 11342766217) (lf 11342766217)) (lf 44535523139599) (lf 6510338139)) (node (node (lf 14631026843) (lf 3359031) (lf 14631026843) (lf 14631026843)) (node (lf 133602945179827) (lf 123155503644696) (lf 133602945179827) (lf 133602945179827)) (lf 62128917192721) (lf 12986944728738332016672)) (node (node (lf 35736342749213) (lf 3359063) (lf 35736342749213) (lf 35736342749213)) (node (lf 66524816023605) (lf 117660629778496) (lf 66524816023605) (lf 66524816023605)) (lf 53332287348821) (lf 7449927759))) (node (node (node (lf 10671497359) (lf 1711436585662906428) (lf 10671497359) (lf 10671497359)) (node (lf 123705863954585) (lf 3309941) (lf 123705863954585) (lf 123705863954585)) (node (lf 516151) (lf 131956428636256) (lf 516151) (lf 516151)) (lf 53332555817045)) (node (node (lf 100066162573463) (lf 3195139) (lf 100066162573463) (lf 100066162573463)) (node (lf 11812520078) (lf 85771570872336) (lf 11812520078) (lf 11812520078)) (lf 100949364644899552838074382) (lf 6376087639)) (node (node (lf 18144022421519) (lf 3391803) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685058227) (lf 119857237147676) (lf 12685058227) (lf 12685058227)) (lf 63228026216531) (lf 1900775)) (node (node (lf 53328528793617) (lf 3391835) (lf 53328528793617) (lf 53328528793617)) (node (lf 106115288719529) (lf 1753174) (lf 106115288719529) (lf 106115288719529)) (lf 66526426882073) (lf 1657386792661942320)))) (node (node (node (node (lf 1543626759) (lf 16376553650) (lf 1543626759) (lf 1543626759)) (node (lf 53330676293661) (lf 3440993) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414164371881738266) (lf 1982578) (lf 1414164371881738266) (lf 1414164371881738266)) (lf 123709622509721)) (node (node (lf 7674638256168252850312) (lf 210014103650366) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1474728) (lf 3219847) (lf 1474728) (lf 1474728)) (lf 12953460897) (lf 68725987057693)) (node (node (lf 6107144219) (lf 3514795) (lf 6107144219) (lf 6107144219)) (node (lf 12953460905) (lf 136349106503696) (lf 12953460905) (lf 12953460905)) (lf 53331750412365) (lf 6375989279)) (node (node (lf 88521357615255) (lf 3408193) (lf 88521357615255) (lf 88521357615255)) (node (lf 11437260579116744491030) (lf 105563719991326) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 12617996332616565440534) (lf 136905372803303))) (node (node (node (lf 1812062219) (lf 139104933028083) (lf 1812062219) (lf 1812062219)) (node (lf 53330676293649) (lf 3359079) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362575901) (lf 131955220676686) (lf 4362575901) (lf 4362575901)) (lf 12765570287955625001034)) (node (node (lf 47830836371475) (lf 2040049) (lf 47830836371475) (lf 47830836371475)) (node (lf 15503646887) (lf 3359103) (lf 15503646887) (lf 15503646887)) (lf 50033081294923) (lf 139103322218653)) (node (node (lf 120407194837147) (lf 3490079) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466419) (lf 105563317338136) (lf 1466419) (lf 1466419)) (lf 62127843434513) (lf 12986944728738600517712)) (node (node (lf 87971601760398) (lf 3342661) (lf 87971601760398) (lf 87971601760398)) (node (lf 1515577) (lf 1490998) (lf 1515577) (lf 1515577)) (lf 14497276054) (lf 2064624))) (node (node (node (lf 43432789811215) (lf 66528306077753) (lf 43432789811215) (lf 43432789811215)) (node (lf 123705863954589) (lf 3482023) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138589) (lf 136353804124246) (lf 106115557138589) (lf 106115557138589)) (lf 14765744282)) (node (node (lf 118208171548823) (lf 1974465) (lf 118208171548823) (lf 118208171548823)) (node (lf 8560118009301034123400) (lf 3473791) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 43435743043599) (lf 6510338135)) (node (node (lf 8117414157133615939732) (lf 3408183) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12215287987) (lf 136349643374616) (lf 12215287987) (lf 12215287987)) (lf 132506252353743) (lf 15101305049)) (node (node (lf 35736342749209) (lf 3424599) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023577) (lf 123158187999296) (lf 66524816023577) (lf 66524816023577)) (lf 53332287348809) (lf 1974385))) (node (node (node (lf 13892722831) (lf 208915598639164) (lf 13892722831) (lf 13892722831)) (node (lf 106113677910161) (lf 3375481) (lf 106113677910161) (lf 106113677910161)) (node (lf 516127) (lf 136354475212896) (lf 516127) (lf 516127)) (lf 53332555817037)) (node (node (lf 117659959279767) (lf 3326211) (lf 117659959279767) (lf 117659959279767)) (node (lf 1450033) (lf 1179664) (lf 1450033) (lf 1450033)) (lf 1704143) (lf 6376087631)) (node (node (lf 17044242358287) (lf 3506491) (lf 17044242358287) (lf 17044242358287)) (node (lf 16443154611) (lf 123155772080156) (lf 16443154611) (lf 16443154611)) (lf 50033618214931) (lf 15571148966)) (node (node (lf 53330676293663) (lf 3490139) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288719513) (lf 1785946) (lf 106115288719513) (lf 106115288719513)) (lf 53332287332377) (lf 13577312605488242360368)))) (node (node (node (node (lf 92919001391241) (lf 1990834) (lf 92919001391241) (lf 92919001391241)) (node (lf 35736342700049) (lf 3473761) (lf 35736342700049) (lf 35736342700049)) (node (lf 172627486801946) (lf 2031736) (lf 172627486801946) (lf 172627486801946)) (lf 136904298930329)) (node (node (lf 99516339658901) (lf 2072817) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368103) (lf 3375485) (lf 1368103) (lf 1368103)) (lf 869298094524989600) (lf 139103322218715)) (node (node (lf 50029859659795) (lf 3547567) (lf 50029859659795) (lf 50029859659795)) (node (lf 11879653521) (lf 138548129792016) (lf 11879653521) (lf 11879653521)) (lf 53331750412361) (lf 1843297)) (node (node (lf 88521357582479) (lf 3547567) (lf 88521357582479) (lf 88521357582479)) (node (lf 101717107859607) (lf 1294366) (lf 101717107859607) (lf 101717107859607)) (lf 1769687) (lf 136355549880550))) (node (node (node (lf 1179789) (lf 136905641320629) (lf 1179789) (lf 1179789)) (node (lf 88521357631641) (lf 3375473) (lf 88521357631641) (lf 88521357631641)) (node (lf 8389140541) (lf 136353267253326) (lf 8389140541) (lf 8389140541)) (lf 12765570287955625000986)) (node (node (lf 47832447049751) (lf 2040033) (lf 47832447049751) (lf 47832447049751)) (node (lf 126456052383911) (lf 3383707) (lf 126456052383911) (lf 126456052383911)) (lf 50033081278475) (lf 138553499295962)) (node (node (lf 10604478619) (lf 3522847) (lf 10604478619) (lf 10604478619)) (node (lf 7717969971) (lf 1245208) (lf 7717969971) (lf 7717969971)) (lf 62128917192781) (lf 12986944728738600517664)) (node (node (lf 87421510402190) (lf 3457359) (lf 87421510402190) (lf 87421510402190)) (node (lf 35737953558553) (lf 136351656640566) (lf 35737953558553) (lf 35737953558553)) (lf 1761430) (lf 7584211047))) (node (node (node (lf 43432789794827) (lf 1693419988130267224) (lf 43432789794827) (lf 43432789794827)) (node (lf 88521357598865) (lf 3391859) (lf 88521357598865) (lf 88521357598865)) (node (lf 532543) (lf 123159932829786) (lf 532543) (lf 532543)) (lf 1794202)) (node (node (lf 118209782161559) (lf 1843393) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879637135) (lf 3506559) (lf 11879637135) (lf 11879637135)) (lf 100949364644900102929465414) (lf 6510338127)) (node (node (lf 8117414157133615939724) (lf 3424567) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16241819827) (lf 1277980) (lf 16241819827) (lf 16241819827)) (lf 131956429430990) (lf 1013430876934635680)) (node (node (lf 53328528793625) (lf 3490135) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719541) (lf 136352327729216) (lf 106115288719541) (lf 106115288719541)) (lf 66526963769431) (lf 1657386792662138960))) (node (node (node (lf 13892837519) (lf 16980549853) (lf 13892837519) (lf 13892837519)) (node (lf 123705863954577) (lf 3424633) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228309023) (lf 138553498501216) (lf 4228309023) (lf 4228309023)) (lf 68725987057755)) (node (node (lf 7969822190145161576596) (lf 3350935) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 62126769446957) (lf 113259361976336) (lf 62126769446957) (lf 62126769446957)) (lf 13960339598) (lf 6376087583)) (node (node (lf 86441664369572614550798358) (lf 3522875) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1499191) (lf 126454307012636) (lf 1499191) (lf 1499191)) (lf 7852499029) (lf 1892518)) (node (node (lf 35736342732825) (lf 3318163) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107875993) (lf 1835104) (lf 101717107875993) (lf 101717107875993)) (lf 53332287234073) (lf 1974481)))) (node (node (node (node (lf 10201727113) (lf 68727597867123) (lf 10201727113) (lf 10201727113)) (node (lf 53328528744465) (lf 3490145) (lf 53328528744465) (lf 53328528744465)) (node (lf 172627486720026) (lf 2064508) (lf 172627486720026) (lf 172627486720026)) (lf 136354476007576)) (node (node (lf 1237015) (lf 2072801) (lf 1237015) (lf 1237015)) (node (lf 56628540137479) (lf 3391869) (lf 56628540137479) (lf 56628540137479)) (lf 178126521466952) (lf 123709890977949)) (node (node (lf 6107160603) (lf 3383707) (lf 6107160603) (lf 6107160603)) (node (lf 12953460881) (lf 86871619387416) (lf 12953460881) (lf 12953460881)) (lf 62128917192783) (lf 53332555800657)) (node (node (lf 87971601793174) (lf 3178821) (lf 87971601793174) (lf 87971601793174)) (node (lf 101167352135846) (lf 123155906297886) (lf 101167352135846) (lf 101167352135846)) (lf 14497276054) (lf 136355549880488))) (node (node (node (lf 1278093) (lf 138555110105268) (lf 1278093) (lf 1278093)) (node (lf 88521357631633) (lf 3441009) (lf 88521357631633) (lf 88521357631633)) (node (lf 8389107741) (lf 138552290541646) (lf 8389107741) (lf 8389107741)) (lf 12765570287405265141786)) (node (node (lf 84023517546404981246148614) (lf 2040001) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416524455) (lf 3408255) (lf 12416524455) (lf 12416524455)) (lf 1695823) (lf 138553499295900)) (node (node (lf 14631010459) (lf 3326245) (lf 14631010459) (lf 14631010459)) (node (lf 7717937171) (lf 117657945423896) (lf 7717937171) (lf 7717937171)) (lf 62128917192777) (lf 12986944728738600452128)) (node (node (lf 1318945) (lf 3490127) (lf 1318945) (lf 1318945)) (node (lf 66524816023607) (lf 1572928) (lf 66524816023607) (lf 66524816023607)) (lf 1777753) (lf 7584211023))) (node (node (node (lf 43432789794823) (lf 1693419987324829752) (lf 43432789794823) (lf 43432789794823)) (node (lf 106113677910169) (lf 3424627) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592311) (lf 138553095848026) (lf 4362592311) (lf 4362592311)) (lf 1810525)) (node (node (lf 118209782210711) (lf 3162371) (lf 118209782210711) (lf 118209782210711)) (node (lf 1368207) (lf 3539327) (lf 1368207) (lf 1368207)) (lf 100949364644900102929432590) (lf 6510338079)) (node (node (lf 18144022454287) (lf 3522871) (lf 18144022454287) (lf 18144022454287)) (node (lf 7852236853) (lf 113260167282716) (lf 7852236853) (lf 7852236853)) (lf 123159329751184) (lf 13208364209916567142438)) (node (node (lf 35736342749201) (lf 3359067) (lf 35736342749201) (lf 35736342749201)) (node (lf 101717107974297) (lf 1687630) (lf 101717107974297) (lf 101717107974297)) (lf 53332287348761) (lf 1657386792662138928))) (node (node (node (lf 6493974569610265067656) (lf 909375) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 123708011454623) (lf 3449251) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806208975238779568160) (lf 138553901154406) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 53332555816989)) (node (node (lf 7969822190145161576584) (lf 3449251) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 62126769446953) (lf 123154966773776) (lf 62126769446953) (lf 62126769446953)) (lf 1695886) (lf 6376054863)) (node (node (lf 86441664369572614550798350) (lf 3350935) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11437260579666835947542) (lf 136349911810076) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 12617996333166656897094) (lf 1908841)) (node (node (lf 53328528777241) (lf 3375457) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614280857) (lf 1884262) (lf 136901614280857) (lf 136901614280857)) (lf 66526963769369) (lf 1666395641519685682)))))
set_option maxRecDepth 65536 in
private def p1951275 : Prog := (q (q (q (q (q (q (q (q (w 0xa72145c2ad0515 0xa7c1474323853e 0xa7c1414325853a 0x85214ec1d1053a) (w 0xaac111432783c2 0xab414d4247848e 0xaae15682aa8653 0x744195c22304fe)) (q (w 0x88c155829a865b 0xca619482508557 0x88a126c2450499 0x11c02f432f856a) (w 0xa02199c07b0663 0xa1a19ac2a70552 0xa4c13643378512 0x9be144826e84db))) (q (q (w 0x98a11fc23f04a9 0x9da12ac2a70552 0x962131c27f055a 0xac411142598552) (w 0x984156825084ef 0x9ce14f827284a3 0xa9a138c2ad04e1 0x90c12542938552)) (q (w 0x90c14381ce8497 0x28411e824e8487 0x45e08b82ea8143 0xc0211ec2a904f1) (w 0x75a127c2ff03da 0xa2415a41d783c2 0x906120829084f3 0xb6c18e81a10629)))) (q (q (q (w 0xa1e19282168343 0x19a148c29f052d 0x47a14bc033011a 0xa6c10b425584aa) (w 0x8de15082368537 0xb4a14ac2a90529 0x86214fc0ed01de 0x91412e42a18346)) (q (w 0x9760db82e4848b 0xbf2143c28703f5 0x3bc182425d84ba 0x7409f42a785de) (w 0xbf40da82f68553 0x47c12880de855b 0x7600e813c81bf 0x49c000823704cd))) (q (q (w 0xbec0dd82f6827b 0xbdc0df82f8846f 0x99e05581dc84a3 0x4f2158c32b0399) (w 0x85a095c12b025a 0x4b60f0817f053a 0x4f60c682630399 0x7d204ac09500d5)) (q (w 0x9e413a418d828e 0xabc11142638446 0x9ae135812684f3 0xada13ac28904e9) (w 0x88c083829d848a 0x95e1328256855f 0x61a132c02d00b9 0xd60b2816d006a))))) (q (q (q (q (w 0x83a093c269024d 0x61e100820501b6 0x88a107c28904f5 0x992081c103053a) (w 0x6dc199411d823a 0x4f60d8813c836f 0x20d8c23b0001 0xadc11140018472)) (q (w 0x88e15982228473 0x49a000c2a30001 0x97c0d8412784fa 0x4760e0811c8363) (w 0x4e20dbc11b036d 0x9b40c7816300b6 0x9dc111823d04e6 0x92c02e405b84f2))) (q (q (w 0x9c0b5405d865e 0x88e01981688383 0x86411dc3350399 0x57e094815e847b) (w 0x47a121c243065d 0x5640af411f821a 0x8620afc1f104c6 0x2fc050425584aa)) (q (w 0x5d40e840a1817a 0x2fe1228104817b 0xbb2082c1e303b1 0x68c10d40f381e6) (w 0x97e191821483c7 0x42c11080ed01bd 0x80406d80d281bf 0xaa415640d3840a)))) (q (q (q (w 0x3340ff40db84ba 0x37e06680de81db 0x8020dcc1b905f5 0x464175420b8416) (w 0x45c17780fb04bb 0x5240a8830a81f7 0x6740cf82e0822f 0x26604c806a833f)) (q (w 0x3ec07e80f70145 0x21c0a8812c81ef 0x3ee01b816c810f 0x6415d40fd85d6) (w 0x4f60ce813c825b 0x67c16c81a3062d 0x98e0028022833f 0x73a0cfc19f0341))) (q (q (w 0x7840fb41a1828e 0x99607d82f883ef 0x5e60ba817905a1 0x5e416981770635) (w 0xc440bf82ce82f3 0x9b608a82ee84d3 0x5e60bc82690625 0xb92134c16d05f1)) (q (w 0x35407342738236 0xba40bf82e681ab 0xb8c163822f046a 0x8bc07d817882ff) (w 0xbc401b816a82f3 0x5e416582f302ee 0x8d4177416b82de 0x4540bf816b02ef)))))) (q (q (q (q (q (w 0x220b5c25d0236 0x3dc01f806b0032 0x2404b82ee8013 0xbac01880e90152) (w 0x5ac07b811502de 0x2608d82e50232 0xbda04bc03704d1 0x7b415541198552)) (q (w 0x7bc0c6416b864e 0x5fe0de833082f3 0x37a0afc1bb02bd 0x70c02d40df80fa) (w 0x5fe08d817e80b7 0x9520c6c1b50341 0x52416241118222 0x52416b41a1861e))) (q (q (w 0x3d405141b58572 0x8cc13640f581f2 0x45411782ee81f3 0x76e0f381da8377) (w 0x79400380b30145 0x34417280190062 0x1e05c80e901ce 0x2ce13680f504b9)) (q (w 0x6ec07c811b000e 0xbda003c25d03ba 0x19409240f58252 0x39c06a80d905ca) (w 0x46c00380b301d2 0x1e05c826d04ba 0xa14120821f03e9 0xc7c0f0832080cb)))) (q (q (q (w 0x84c15082dc8167 0x194059830503c2 0x8a400380ab0376 0x97413681250212) (w 0xb72032c2810526 0x85c05981e103c6 0xa4c1918065060a 0x6ec00482810506)) (q (w 0x42411480070156 0x19612e826d024a 0x72c0cb8191033d 0x8d4004822100ca) (w 0x28a032c26d0452 0x19417e40b38226 0x49411a80b30602 0x1c054826d01f2))) (q (q (w 0x21c166406584ba 0x4b418082ff060a 0xbf2043c22100d6 0x39404380b3846a) (w 0x3e403280eb01ee 0x1c055826d0376 0x462032c27304ba 0x8d417e8301028e)) (q (w 0x9b407c827300ca 0x52c154830880cb 0x9b404d809f057e 0xaa415e408780ca) (w 0x26c043814702a2 0x45a043c06504da 0x21c18c82c1003a 0x26c04f80f90282))))) (q (q (q (q (w 0xc0200ec06504da 0x87c0eb408781f2 0x356132825c8137 0x9fc14580f50135) (w 0x2411081d105fe 0xbf412e80ab014a 0x1bc0dd80d5060a 0xaa4043801d000e)) (q (w 0xb94032826d013e 0x52c08c40078236 0x31c177401d8576 0xb940038115003a) (w 0x97c147401d8236 0x2ec004821f03f6 0xa1a032c01d000e 0x1c05d8009043e))) (q (q (w 0x8bc182409b803a 0x2d403540d584da 0x974090812301d2 0x2d61368273000e) (w 0x58413981290231 0x2d4013828d04e2 0x2ac17f80090442 0x78417f400984ba)) (q (w 0x87c00481fb01b3 0x2ac06a801d0176 0xdc17c825d000e 0x26139825d016a) (w 0x1941818207060d 0x9b4068822901aa 0x35404d80eb01ce 0x30c051800904ba)))) (q (q (q (w 0x35406c800704da 0x9b4061800903b6 0x1c0f980d50422 0x20415d4007810e) (w 0x1c081400985aa 0xde0ac80ec803b 0x19609481f1026d 0x1a2040c09f00d1)) (q (w 0x2fc11c40878032 0x27e01880988137 0x73c0ba81490619 0x67410c40b5839a) (w 0x7340ba82c2817f 0x6d405e40b5816a 0x68405e40c385be 0x2d406181a30642))) (q (q (w 0xa7c07982c8816b 0x31405480b8817b 0x30e023805c8153 0xa6a01ec16f0079) (w 0xaea068c1e1048e 0x81c0b5407980f2 0xce01982cc81ab 0x40206cc007020d)) (q (w 0x6fc03240e5800e 0x39e003824680cb 0x26a074c007055d 0x6cc05a409b800e) (w 0x3ae0f681f6816b 0x642068c1ed01a1 0x6940c840ed832e 0x1c0ba80d481e7))))))) (q (q (q (q (q (q (w 0xc1c18182ff0602 0xbe41148233060a 0x8a40c38235006a 0x4b2059c2670166) (w 0xb32045c2ef0116 0x1aa044c2ef0112 0xc603780310116 0x2fa00cc0190129)) (q (w 0xbe2045c19d0476 0xc4044409582ea 0x9ac05080ea8063 0x3440b580f102ba) (w 0x5340a78247051a 0xbe2044c32d0562 0x224050c175006a 0xbfc0e280b305de))) (q (q (w 0xb92044c24f000e 0xc403dc2ef00f6 0xc0405980890063 0x2fe0b781c08113) (w 0x22a044c0890609 0xc0c1838207021a 0x2cc17c817505de 0x71401a808903d2)) (q (w 0x22411281868117 0x65417d808b01a3 0xbe40ac813c8117 0x10417d8303060e) (w 0x22c0e28035012a 0x81c076823c806b 0xc0c18382ef021a 0x71405980350142)))) (q (q (q (w 0xd6068808903d2 0xc2041c08305a9 0x36a018c0350166 0x69c0264035846a) (w 0x70c17b40898322 0x6e417c408b85ca 0xb940de82fa812b 0x6440d281ea8143)) (q (w 0x35605080d181b6 0x252076c18102c9 0x6e406a809701a2 0x8c406d409581a2) (w 0x6440504095812a 0x34609d808a812f 0x22c06ac15303d5 0x34404b80db034a))) (q (q (w 0x64411b408b8142 0x25c0e980da812f 0x5a403181928143 0x28406d81d50116) (w 0x9c06f803280c7 0x59c18182d505d6 0xd4177808b012a 0x36c03181a7030e)) (q (w 0x89c06d40638142 0x18e128823700c6 0x18a050c2a90115 0x18e06d822d0276) (w 0x36a068c2210221 0x25406940df81da 0x81c03e80d081e3 0xc14183830305aa))))) (q (q (q (q (w 0x65c04a80bd01e2 0x36c1668237034e 0x25401a82ee812b 0xd406f8250806b) (w 0x88a01ac0a1012e 0xd404580db0306 0x18c06d80d504a2 0x36c0798236806b)) (q (w 0x47a01ac0a1006a 0x1cc1774063800e 0x22e06480b880e7 0x1f616a807d0599) (w 0x17a04ac07b05f9 0xd4030405f806a 0x25e01a818a80c3 0x582050c035039d))) (q (q (w 0xd40b140bd806a 0x34601a818e8193 0x4e206ac0350269 0xd415840db806a) (w 0x3c601a824681bf 0x9da07ac0350471 0xd419740f7806a 0x3a601a80e881f3)) (q (w 0x39a02ec03500b9 0xd419640e7806a 0x40e01a82428203 0x26a00ec0350039) (w 0xd4059409b806a 0xc601a80308167 0x2f201ac0350185 0x83405140bd84ea)))) (q (q (q (w 0x1340ca40c38402 0x41e0c881a7009b 0x4460bd817d04d5 0x2860a1819b0141) (w 0x86a089c24d01e9 0x1c08680f1054a 0x45601882f481e3 0x32201fc03b007d)) (q (w 0x3040fc411782b2 0x46613a80c88183 0x34403081330191 0x4a405e80f880c3) (w 0x8bc05940bd83e2 0x32606680e88167 0xc0a068c129022d 0x44c0bf4117830e))) (q (q (w 0x46e09d82f68227 0xbaa08fc1050601 0x1c01a412184ce 0xc61088030806b) (w 0xc02027c04f0101 0x3bc031408183de 0x146028805280c7 0x8ac118811505e5)) (q (w 0xb5403882ee80a7 0x3be05982ea80e3 0x26a060c14b0181 0x36a08ac0430216) (w 0x81c01b40db84de 0x34e0698302806f 0x21a091c09300d1 0x9c036409d813a)))))) (q (q (q (q (q (w 0x6640a2826a824b 0x28408880df0202 0x182080c0f9066e 0xc0a015c15b0056) (w 0x81418140618416 0x20e04182ee8223 0xc0a015c0450055 0x30c18140458406)) (q (w 0x4ce0ce81028187 0xbf203ec07d05dd 0x35c104407980f2 0x33c02481ff003a) (w 0x35e08c80f8803b 0x34a08cc00502ad 0xbda055c1dd0156 0x1cc16640818102))) (q (q (w 0x71c06a407385ca 0x5c40954097812e 0x23c043413582e6 0x17e003805e810f) (w 0x38a070c00701c1 0x1c06f40e3800e 0x16e003805a81bf 0x3da07ac00701e9)) (q (w 0x1c07c40f7800e 0x176003805c81f3 0x40a09bc00702bd 0x1c05e4103800e) (w 0x44e0038112817b 0xaa080c0070201 0x1c06b402b800e 0x1e003813281af)))) (q (q (q (w 0x26a060c1ef0181 0x1b41724133821e 0x9a4036c027005a 0x10411f80e3004e) (w 0x29406680c901ee 0xbea09cc1dd016e 0xc141838037032a 0x204020811f03d2)) (q (w 0xa5407a80d903de 0x334129825704b2 0xcdc05a403785ee 0x23417e811f03d2) (w 0x7bc040825b00de 0x36403580990032 0x10417282cd0192 0x9c036802d0052))) (q (q (w 0x334052803701c6 0x34c0ee813f05ee 0x2dc0ee401985d6 0x85200cc0dd0032) (w 0x9c0b780e30652 0xc1c103816d02ca 0x20408281e9060a 0x77c05280b7027e)) (q (w 0xbe40ec81dd0272 0x2ac09080cd0032 0x5940c180388033 0x7840bc402982da) (w 0x1e403b8176805b 0x40a01bc2bb0226 0x2240cb82fd00f2 0xdc17d81950322))))) (q (q (q (q (w 0x6c00882a905ca 0xbdc08d8141027e 0x93c0fe811a8037 0x16a00dc0190036) (w 0x4dc0ac802b026a 0x83c13a824b0252 0xba015c1f101f2 0xae0f8802b0202)) (q (w 0xbf4017c227060d 0x924177802b021a 0xbac00081b10166 0x324074809b019e) (w 0x6c0f88047006a 0x617d801905fe 0xae07480cb0221 0xbfc00d81f1008e))) (q (q (w 0x5400082fb0032 0x34a000c01b002e 0x674078401581ba 0xc140308017860e) (w 0xbac059803105de 0x6c0f882fb002a 0xba00ac01905fe 0x48c020809b021a)) (q (w 0x2cc177811505aa 0x7c400a82fd01a6 0x4400c82ff0036 0x5600082e505f6) (w 0x72018c09300d5 0x4c40958299000e 0x5cc0b88097024e 0xc417e80a102ea)))) (q (q (q (w 0x34416a80270006 0x454094813702b2 0x2cc07d82ef05f2 0x83c13a826f0022) (w 0x7c407b829101f2 0x6c408082cc8007 0x38c17c80a7052e 0x48c17e812501a2)) (q (w 0x2c024804305aa 0xbac06480cd0082 0x9fc13a823f0006 0x5407380f901ee) (w 0x6c0f8800105ca 0xbec008801905fe 0x1bc00880688003 0x10406480d28007))) (q (q (w 0x6c0f882eb0006 0xe000801905fe 0x48c06a81c905f9 0x56401580410312) (w 0x2f407c80d704de 0xc07d82f90252 0x6417f801b03e2 0xe00082fb0022)) (q (w 0x20c03e809f05f9 0x45417740078166 0x6c0f882d505f6 0x7a005c01905fe) (w 0x3c05680210232 0x1fc06382cd0172 0x2c02782fd0012 0x6400182d5000e)))))))) (q (q (q (q (q (w 0x1bc008801b025e 0x9c03540038002 0x403780110006 0x2b40aa82628007) (w 0x31c16680b90466 0xbf404a80750166 0xfa003c2e500de 0x2bc15380ed030a)) (q (w 0x29405680e1000a 0xec01e80bc800b 0x94037802905f2 0xc12004c0c50146) (w 0x28c00480ff01d6 0x22c05d80c50602 0x1cc03880050172 0xb9403782eb046a))) (q (q (w 0x3dc11f80e7051a 0xbfc0f8812f000e 0xc1c0d58050800b 0x9404d810d0212) (w 0xbbc03980710146 0x1c00280b30152 0xbfc00d81f1025e 0xaec172806f0032)) (q (w 0xb94009805900ae 0x4400d80010006 0x26c08682ee8003 0x1c0798307046a) (w 0xe172801100ae 0xc0408680b300a5 0x26c0c6830705d6 0x1040cb81a9023a)))) (q (q (q (w 0xc0ca8191009a 0x417280130576 0x3e419b824b025e 0x6417f801b03e2) (w 0x17405f80de800b 0x6540c88041032e 0xaec001800505f2 0x7c400082e50026)) (q (w 0x6400d812f05fe 0xc08382fc8007 0x87402240038002 0xbbc05982eb0192) (w 0x26c074810b0196 0x10402582d5035e 0x7c4002c1950322 0x400182ff0036))) (q (q (w 0xc1a003c1c50032 0xbf416a80f30266 0x65400380410096 0x6c0f880010006) (w 0xb52000c01905fe 0x104025809b021e 0x7c40798307032a 0x1400c82ff0036)) (q (w 0x6417f801b03e2 0x6440d4804c8007 0x8cc0f540058006 0x654020805f00f6) (w 0x7c407c824b000a 0xb9400082ff0036 0xc08382fd0032 0x4a406d80f88007))))) (q (q (q (q (w 0x30c08b400583e2 0xaec09681e90152 0x1940a381490602 0xbbc0db82e504ca) (w 0x9bc12580010166 0x7c400182fb01f2 0x34c00c82ff0036 0x1ec06480ee800f)) (q (w 0x26172817f008e 0x6b402a80870019 0x7a401683008017 0x24411783050016) (w 0x10c07282d50212 0xbac06480cd0082 0x39c14681c50166 0x1c00480f5048a))) (q (q (w 0xc17d80f90496 0xbfc00d81f10002 0x2c4056400b8032 0x23c05c80fb0046) (w 0xaec09680bb05f2 0x51c06081f900ca 0x4bc0f4830102aa 0x5c0e282ff03e2)) (q (w 0x2c177811505aa 0x9bc14680070012 0x7c407c80e70496 0x400c82ff0036) (w 0x18a003c00305f6 0x3f40198305010a 0x62406b400981da 0x2417c8129000a)))) (q (w 0x27403382bb004e 0x10402382e50126 0x39c130810d0136 0xb5401782ff03e2) (w 0xbfc0f882ef022a 0xbec00382fd046a 0x6400d80010006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1951275 : (runProg 5 (evenMask 217) (s1951275,get4 s1951275 0) p1951275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h95 h97 h117 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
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
  have u118 := (R (R (R u117 (R (R Z2747 u101 101) u113 113) 117) u119 119) u125 125)
  have u85 := (R (R (R u117 (R (R Z2752 u101 101) u113 113) 117) u119 119) u125 125)
  have u54 := (R u118 Z2753 118)
  have u21 := (R u85 Z1023 85)
  have u86 := (R u117 (R u87 (R u85 Z1053 85) 87) 117)
  have u93 := (R u117 (R u87 (R u85 Z1064 85) 87) 117)
  have u29 := (R u97 (R Z4052 u93 93) 97)
  have good : Claims4 f s1951275 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z792,Z3759,Z792,Z792⟩,⟨(R (R u29 (R Z1469 u21 21) 29) u61 61),(R u97 Z4096 97),(R (R u29 (R Z1469 u21 21) 29) u61 61),(R (R u29 (R Z1469 u21 21) 29) u61 61)⟩,Z2255⟩,⟨⟨Z403,(R u63 Z3246 63),Z403,Z403⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3866,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u128 Z1650 128),Z4167,(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2339⟩,⟨⟨Z618,Z3335,Z618,Z618⟩,⟨Z1202,Z3914,Z1202,Z1202⟩,Z2011,(R u63 Z2401 63)⟩,⟨⟨Z750,Z3614,Z750,Z750⟩,⟨(R Z1366 u59 59),Z3960,(R Z1366 u59 59),(R Z1366 u59 59)⟩,(R Z2195 u59 59),Z2652⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z2991 u50 50),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z796,Z3763,Z796,Z796⟩,⟨Z1500,Z4105,Z1500,Z1500⟩,Z2294⟩,⟨⟨Z522,(R u128 (R u127 Z3294 127) 128),Z522,Z522⟩,⟨(R u87 Z948 87),Z3875,(R u87 Z948 87),(R u87 Z948 87)⟩,Z1763,Z2365⟩,⟨⟨(R u29 Z637 29),Z3424,(R u29 Z637 29),(R u29 Z637 29)⟩,⟨(R u87 Z1218 87),Z3923,(R u87 Z1218 87),(R u87 Z1218 87)⟩,Z2020,Z2453⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z3639,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3979,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R (R (R Z2219 u105 105) u111 111) u123 123),(R u118 (R u117 Z2781 117) 118)⟩⟩,⟨⟨⟨Z300,Z3071,Z300,Z300⟩,⟨Z806,Z3829,Z806,Z806⟩,⟨Z1516,Z4115,Z1516,Z1516⟩,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125)⟩,⟨⟨Z544,(R u128 (R u127 Z3298 127) 128),Z544,Z544⟩,⟨(R u82 Z999 82),Z3883,(R u82 Z999 82),(R u82 Z999 82)⟩,Z1962,(R u63 Z2385 63)⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u93 93),Z3572,(R (R (R Z670 u69 69) u73 73) u93 93),(R (R (R Z670 u69 69) u73 73) u93 93)⟩,⟨Z1265,Z3931,Z1265,Z1265⟩,Z2031,(R Z2460 u64 64)⟩,⟨⟨Z780,Z3716,Z780,Z780⟩,⟨Z1407,Z4068,Z1407,Z1407⟩,Z2224,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u87 Z334 87),(R (R Z3200 u61 61) u64 64),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z810,Z3848,Z810,Z810⟩,⟨(R u63 (R u29 Z1566 29) 63),Z4137,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2330⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3319,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z3896,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,Z1984,(R u63 Z2394 63)⟩,⟨⟨Z729,Z3591,Z729,Z729⟩,⟨(R u82 Z1319 82),Z3951,(R u82 Z1319 82),(R u82 Z1319 82)⟩,Z2076,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨Z786,Z3735,Z786,Z786⟩,⟨Z1425,(R u97 Z4082 97),Z1425,Z1425⟩,Z2233,(R (R Z2883 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R (R Z2963 u105 105) u113 113) u125 125),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z793,Z3760,Z793,Z793⟩,⟨(R (R u29 Z1470 29) u61 61),(R u97 Z4098 97),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,Z2256⟩,⟨⟨Z404,(R (R u63 (R (R Z3247 u59 59) u61 61) 63) u64 64),Z404,Z404⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114),Z3868,(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114),(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114)⟩,(R u128 Z1652 128),Z2345⟩,⟨⟨(R u29 Z628 29),Z3337,(R u29 Z628 29),(R u29 Z628 29)⟩,⟨(R u87 Z1213 87),Z3916,(R u87 Z1213 87),(R u87 Z1213 87)⟩,Z2013,(R u63 Z2402 63)⟩,⟨⟨Z751,Z3615,Z751,Z751⟩,⟨(R Z1367 u59 59),Z3966,(R Z1367 u59 59),(R Z1367 u59 59)⟩,(R Z2196 u59 59),Z2678⟩⟩,⟨⟨⟨(R u1 Z205 1),Z2992,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z797,Z3784,Z797,Z797⟩,⟨(R u29 Z1503 29),Z4110,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2297 u61 61)⟩,⟨⟨Z525,(R u128 (R u127 Z3295 127) 128),Z525,Z525⟩,⟨(R u87 Z961 87),Z3880,(R u87 Z961 87),(R u87 Z961 87)⟩,Z1854,Z2371⟩,⟨⟨Z648,Z3465,Z648,Z648⟩,⟨Z1235,Z3925,Z1235,Z1235⟩,Z2021,(R Z2456 u64 64)⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z3641,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1394,(R u97 Z4037 97),Z1394,Z1394⟩,(R (R (R Z2221 u99 99) u111 111) u123 123),(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨⟨Z309,Z3086,Z309,Z309⟩,⟨Z807,Z3830,Z807,Z807⟩,⟨Z1538,Z4122,Z1538,Z1538⟩,(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,⟨⟨Z545,(R u128 (R u127 Z3299 127) 128),Z545,Z545⟩,⟨Z1021,Z3884,Z1021,Z1021⟩,Z1971,(R u63 Z2388 63)⟩,⟨⟨Z720,Z3574,Z720,Z720⟩,⟨(R (R (R Z1282 u73 73) u81 81) u93 93),Z3938,(R (R (R Z1282 u73 73) u81 81) u93 93),(R (R (R Z1282 u73 73) u81 81) u93 93)⟩,Z2045,(R u128 Z2473 128)⟩,⟨⟨Z783,Z3719,Z783,Z783⟩,⟨Z1413,Z4070,Z1413,Z1413⟩,Z2228,Z2859⟩⟩,⟨⟨⟨(R u87 Z336 87),(R (R (R Z3201 u54 54) u61 61) u64 64),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z811,Z3858,Z811,Z811⟩,⟨(R u63 (R u29 Z1569 29) 63),Z4139,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,Z2331⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3327,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1182,(R u97 Z3905 97),Z1182,Z1182⟩,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R u63 Z2396 63)⟩,⟨⟨Z735,Z3595,Z735,Z735⟩,⟨(R u82 Z1323 82),Z3952,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z2077,(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z787,Z3739,Z787,Z787⟩,⟨Z1426,(R u97 Z4084 97),Z1426,Z1426⟩,Z2236,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z184,Z184⟩,⟨Z794,Z3761,Z794,Z794⟩,⟨(R (R u29 (R Z1471 u21 21) 29) u61 61),(R u97 Z4100 97),(R (R u29 (R Z1471 u21 21) 29) u61 61),(R (R u29 (R Z1471 u21 21) 29) u61 61)⟩,Z2268⟩,⟨⟨Z497,(R u128 (R u127 Z3292 127) 128),Z497,Z497⟩,⟨Z917,Z3873,Z917,Z917⟩,(R Z1653 u95 95),Z2358⟩,⟨⟨Z631,Z3339,Z631,Z631⟩,⟨(R u87 Z1214 87),Z3917,(R u87 Z1214 87),(R u87 Z1214 87)⟩,Z2016,Z2435⟩,⟨⟨Z755,Z3620,Z755,Z755⟩,⟨Z1375,(R u97 Z3968 97),Z1375,Z1375⟩,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u86 86) u102 102),Z2995,(R (R (R (R Z296 u66 66) u69 69) u86 86) u102 102),(R (R (R (R Z296 u66 66) u69 69) u86 86) u102 102)⟩,⟨Z804,Z3826,Z804,Z804⟩,⟨(R u29 Z1504 29),Z4112,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2299 u61 61)⟩,⟨⟨Z531,(R u128 (R u127 Z3296 127) 128),Z531,Z531⟩,⟨(R (R Z967 u67 67) u81 81),Z3881,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,Z1867,(R (R Z2376 u102 102) u106 106)⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z3467,(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R u29 Z1248 29),(R u97 Z3927 97),(R u29 Z1248 29),(R u29 Z1248 29)⟩,Z2025,(R Z2458 u64 64)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z3684,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1400,Z4048,Z1400,Z1400⟩,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z315,(R (R Z3092 u59 59) u64 64),Z315,Z315⟩,⟨Z808,Z3835,Z808,Z808⟩,⟨(R u63 (R u29 Z1557 29) 63),Z4124,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125)⟩,⟨⟨Z548,(R u128 (R u127 Z3300 127) 128),Z548,Z548⟩,⟨(R u87 Z1161 87),Z3885,(R u87 Z1161 87),(R u87 Z1161 87)⟩,Z1979,(R u63 Z2390 63)⟩,⟨⟨Z721,Z3575,Z721,Z721⟩,⟨(R (R (R Z1286 u73 73) u81 81) u93 93),(R u97 Z3948 97),(R (R (R Z1286 u73 73) u81 81) u93 93),(R (R (R Z1286 u73 73) u81 81) u93 93)⟩,(R (R Z2058 u100 100) u102 102),(R Z2483 u111 111)⟩,⟨⟨Z784,Z3722,Z784,Z784⟩,⟨Z1421,Z4077,Z1421,Z1421⟩,Z2229,(R (R Z2880 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u87 Z346 87),(R u118 Z3220 118),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z812,Z3860,Z812,Z812⟩,⟨(R u63 Z1572 63),Z4140,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2332⟩,⟨⟨Z614,Z3328,Z614,Z614⟩,⟨Z1197,Z3906,Z1197,Z1197⟩,(R (R (R Z2008 u101 101) u111 111) u119 119),(R u63 Z2398 63)⟩,⟨⟨Z747,Z3596,Z747,Z747⟩,⟨Z1341,Z3955,Z1341,Z1341⟩,(R u34 Z2134 34),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨Z789,Z3756,Z789,Z789⟩,⟨Z1428,(R u97 Z4086 97),Z1428,Z1428⟩,Z2241,(R u128 (R u118 Z2899 118) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z2966,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z795,Z3762,Z795,Z795⟩,⟨(R (R u29 (R Z1473 u21 21) 29) u61 61),(R u97 Z4102 97),(R (R u29 (R Z1473 u21 21) 29) u61 61),(R (R u29 (R Z1473 u21 21) 29) u61 61)⟩,(R (R Z2275 u100 100) u106 106)⟩,⟨⟨Z512,(R u128 (R u127 Z3293 127) 128),Z512,Z512⟩,⟨Z937,Z3874,Z937,Z937⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2359⟩,⟨⟨(R u29 Z634 29),Z3341,(R u29 Z634 29),(R u29 Z634 29)⟩,⟨(R u87 Z1216 87),Z3919,(R u87 Z1216 87),(R u87 Z1216 87)⟩,Z2019,Z2446⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3632,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3972,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R (R (R Z2218 u99 99) u105 105) u111 111),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R (R (R Z298 u66 66) u69 69) u86 86) u102 102),(R (R Z3017 u106 106) u114 114),(R (R (R (R Z298 u66 66) u69 69) u86 86) u102 102),(R (R (R (R Z298 u66 66) u69 69) u86 86) u102 102)⟩,⟨Z805,Z3828,Z805,Z805⟩,⟨(R u29 Z1510 29),Z4113,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R Z2302 u61 61)⟩,⟨⟨Z536,(R u128 (R u127 Z3297 127) 128),Z536,Z536⟩,⟨(R u82 Z998 82),Z3882,(R u82 Z998 82),(R u82 Z998 82)⟩,Z1958,(R (R Z2381 u102 102) u106 106)⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u93 93),Z3496,(R (R (R Z669 u69 69) u73 73) u93 93),(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨(R u29 Z1254 29),Z3929,(R u29 Z1254 29),(R u29 Z1254 29)⟩,Z2028,(R Z2459 u64 64)⟩,⟨⟨Z777,Z3686,Z777,Z777⟩,⟨Z1401,(R u97 Z4066 97),Z1401,Z1401⟩,Z2223,(R u63 Z2814 63)⟩⟩,⟨⟨⟨Z318,(R (R Z3096 u59 59) u64 64),Z318,Z318⟩,⟨Z809,Z3837,Z809,Z809⟩,⟨(R u63 Z1560 63),Z4132,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2329⟩,⟨⟨Z557,Z3317,Z557,Z557⟩,⟨(R u87 (R u85 Z1167 85) 87),Z3886,(R u87 (R u85 Z1167 85) 87),(R u87 (R u85 Z1167 85) 87)⟩,Z1983,(R u63 Z2392 63)⟩,⟨⟨Z726,Z3579,Z726,Z726⟩,⟨(R u18 Z1306 18),Z3949,(R u18 Z1306 18),(R u18 Z1306 18)⟩,(R (R Z2059 u100 100) u102 102),(R Z2619 u59 59)⟩,⟨⟨Z785,Z3733,Z785,Z785⟩,⟨Z1423,(R u97 Z4080 97),Z1423,Z1423⟩,Z2230,(R (R Z2881 u54 54) u64 64)⟩⟩,⟨⟨⟨Z400,(R u63 Z3245 63),Z400,Z400⟩,⟨Z813,Z3861,Z813,Z813⟩,⟨(R Z1629 u64 64),Z4157,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2333⟩,⟨⟨Z616,Z3333,Z616,Z616⟩,⟨Z1200,Z3909,Z1200,Z1200⟩,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R u63 Z2399 63)⟩,⟨⟨Z748,Z3613,Z748,Z748⟩,⟨(R Z1364 u59 59),Z3959,(R Z1364 u59 59),(R Z1364 u59 59)⟩,(R Z2191 u59 59),Z2647⟩,⟨⟨Z790,Z3758,Z790,Z790⟩,⟨Z1436,(R u97 Z4092 97),Z1436,Z1436⟩,Z2242,(R (R Z2935 u59 59) u61 61)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1951275 ok1951275)
