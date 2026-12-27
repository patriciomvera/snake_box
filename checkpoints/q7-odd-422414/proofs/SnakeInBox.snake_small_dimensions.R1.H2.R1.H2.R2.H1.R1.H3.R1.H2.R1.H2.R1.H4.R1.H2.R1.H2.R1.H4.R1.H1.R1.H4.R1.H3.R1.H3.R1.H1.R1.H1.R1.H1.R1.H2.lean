import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2001133 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 178126521466952) (lf 3424567) (lf 141838208024582)) (node (lf 4362330129) (lf 63229100089443) (lf 1179664) (lf 4362330129)) (node (lf 91277957943849737030778894) (lf 111225898279995991999184944) (lf 126456051843126) (lf 91277957943849737030778894)) (node (lf 106115288719541) (lf 16846250203) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 113811198713999) (lf 1712209) (lf 3391835) (lf 113811198713999)) (node (lf 12081004712) (lf 136355549880488) (lf 119856968712216) (lf 12081004712)) (node (lf 62126769446929) (lf 16779215091) (lf 119859653066816) (lf 62126769446929)) (node (lf 103916399648939) (lf 1139548161054572732) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1253401) (lf 16711950489) (lf 3375473) (lf 1253401)) (node (lf 11342766217) (lf 13429788193594314162220) (lf 128653330300956) (lf 11342766217)) (node (lf 1466419) (lf 8121147447) (lf 131955220676686) (lf 1466419)) (node (lf 68723570860061) (lf 2056431) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 121508719730843) (lf 139103053766813) (lf 3375485) (lf 121508719730843)) (node (lf 128655344124075) (lf 7449927759) (lf 136350046027806) (lf 128655344124075)) (node (lf 12416622741) (lf 8389615723) (lf 138553498501216) (lf 12416622741)) (node (lf 4362592303) (lf 3514795) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 2885902347) (lf 58829979639883) (lf 3391803) (lf 2885902347)) (node (lf 4362313753) (lf 15973810407) (lf 128652524994576) (lf 4362313753)) (node (lf 96218744414351) (lf 132507057660081) (lf 105565599039546) (lf 96218744414351)) (node (lf 136902151184567) (lf 114852675792889672658419804) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 113261375897743) (lf 132506252353743) (lf 3490145) (lf 113261375897743)) (node (lf 56628003266567) (lf 109412288176133265261609002) (lf 133051108442136) (lf 56628003266567)) (node (lf 106114751783081) (lf 16779206834) (lf 1785946) (lf 106114751783081)) (node (lf 138001394393259) (lf 1056887) (lf 138001394393259) (lf 138001394393259))) (node (node (lf 50029859676187) (lf 104576584825608357357895706) (lf 3482023) (lf 50029859676187)) (node (lf 15637881001) (lf 138554573168874) (lf 138548935098396) (lf 15637881001)) (node (lf 133602945179827) (lf 2039929) (lf 123159932829786) (lf 133602945179827)) (node (lf 139101174472891) (lf 8658067553) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1302559) (lf 138553297944732) (lf 3383707) (lf 1302559)) (node (lf 12684992683) (lf 16175194343) (lf 123156980039726) (lf 12684992683)) (node (lf 93696104730989123407855654) (lf 8255332443) (lf 136354877866086) (lf 93696104730989123407855654)) (node (lf 4228341791) (lf 3490079) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 1171471) (lf 1695823) (lf 3522875) (lf 1171471)) (node (lf 4362280977) (lf 15973802150) (lf 138548129792016) (lf 4362280977)) (node (lf 1071953480082866342) (lf 1085498367919390896) (lf 123157785346106) (lf 1071953480082866342)) (node (lf 136902151184553) (lf 139105067180253) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 936845489248256136) (lf 131956429430990) (lf 3457383) (lf 936845489248256136)) (node (lf 127005875364007) (lf 138004616011947) (lf 100066027552796) (lf 127005875364007)) (node (lf 132504104607919) (lf 136905641320629) (lf 1966192) (lf 132504104607919)) (node (lf 1126003273486450842) (lf 1007711) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 102815008792731) (lf 16779010202) (lf 3252619) (lf 102815008792731)) (node (lf 10994520702001000833034) (lf 1957999) (lf 1294366) (lf 10994520702001000833034)) (node (lf 1089973376620331187) (lf 113643749955258445950943288) (lf 133055537627226) (lf 1089973376620331187)) (node (lf 139101174472885) (lf 8658034753) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 10671571086) (lf 6510338079) (lf 3506559) (lf 10671571086)) (node (lf 15906250925) (lf 16040943823) (lf 133052584837166) (lf 15906250925)) (node (lf 12416639155) (lf 8255135803) (lf 136355146301546) (lf 12416639155)) (node (lf 1581121) (lf 3359023) (lf 1581121) (lf 1581121)))) (node (node (node (lf 43433863553039) (lf 100949364644899552838074382) (lf 3359055) (lf 43433863553039)) (node (lf 160532187676712) (lf 132506789404841) (lf 102264782405656) (lf 160532187676712)) (node (lf 1450033) (lf 64329148424243) (lf 133053390143546) (lf 1450033)) (node (lf 94905178124558541550665770) (lf 139104664527037) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1302681) (lf 63228026183699) (lf 3539307) (lf 1302681)) (node (lf 3825541159) (lf 137454793089194) (lf 113260167282716) (lf 3825541159)) (node (lf 106114751733905) (lf 138554908754100) (lf 119860592590926) (lf 106114751733905)) (node (lf 35738222026781) (lf 909407) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 102265185861787) (lf 68725718605853) (lf 3449251) (lf 102265185861787)) (node (lf 129205167055019) (lf 7584210991) (lf 126454441230366) (lf 129205167055019)) (node (lf 12416622771) (lf 16712016057) (lf 128657893703776) (lf 12416622771)) (node (lf 139100905906333) (lf 3187075) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 6509813789) (lf 1843297) (lf 86871082516496) (lf 6509813789)) (node (lf 1433647) (lf 16040714415) (lf 105565330604086) (lf 1433647)) (node (lf 35737953558553) (lf 16980598971) (lf 138554572243056) (lf 35737953558553)) (node (lf 106115490054320) (lf 3506479) (lf 106115490054320) (lf 106115490054320))))) (node (node (node (node (lf 4764852231) (lf 56630151012359) (lf 3473719) (lf 4764852231)) (node (lf 6509813777) (lf 108203214782563847118798918) (lf 113259361976336) (lf 6509813777)) (node (lf 97318524510351) (lf 111225898279995991998988336) (lf 131953610063926) (lf 97318524510351)) (node (lf 136901614297269) (lf 16846250171) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 113811198828687) (lf 62128917192783) (lf 3473755) (lf 113811198828687)) (node (lf 1368103) (lf 1925227) (lf 123155503644696) (lf 1368103)) (node (lf 106114751783085) (lf 137455330025650) (lf 123158187999296) (lf 106114751783085)) (node (lf 103916399648923) (lf 1139548160517701820) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 1515673) (lf 16644833432) (lf 3408241) (lf 1515673)) (node (lf 15637749927) (lf 139104396091627) (lf 131951865233436) (lf 15637749927)) (node (lf 63225475784723) (lf 7986896999) (lf 133054732320846) (lf 63225475784723)) (node (lf 106115557187765) (lf 2048238) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 990895282651873428) (lf 139103322218653) (lf 3391869) (lf 990895282651873428)) (node (lf 4094009387) (lf 7449927727) (lf 138549069316126) (lf 4094009387)) (node (lf 16443187381) (lf 8389615707) (lf 128658296356966) (lf 16443187381)) (node (lf 4362592287) (lf 3547567) (lf 4362592287) (lf 4362592287)))) (node (node (node (lf 5033517067) (lf 5436448843) (lf 3440955) (lf 5033517067)) (node (lf 6509797401) (lf 130857454854310) (lf 131951059927056) (lf 6509797401)) (node (lf 131403384971431) (lf 132506789224625) (lf 1523770) (lf 131403384971431)) (node (lf 106115288703129) (lf 114852675792889672658419772) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 114910844559503) (lf 123709085573265) (lf 3514795) (lf 114910844559503)) (node (lf 100617059377319) (lf 109412288176133265261412394) (lf 136349643374616) (lf 100617059377319)) (node (lf 97318524493969) (lf 2007157) (lf 1835104) (lf 97318524493969)) (node (lf 102816351084699) (lf 1056879) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 32437539397651) (lf 16779018459) (lf 3359091) (lf 32437539397651)) (node (lf 15637749897) (lf 131957302050988) (lf 95668115193886) (lf 15637749897)) (node (lf 133603213615283) (lf 66528306077753) (lf 126458467762266) (lf 133603213615283)) (node (lf 139100906021045) (lf 8658067521) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 2080595983) (lf 138553499295900) (lf 3408255) (lf 2080595983)) (node (lf 11611234445) (lf 16175194319) (lf 126455514972206) (lf 11611234445)) (node (lf 11437512784544570728498) (lf 8255332411) (lf 138553901154406) (lf 11437512784544570728498)) (node (lf 4228309039) (lf 3178789) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 25839664226315) (lf 52232104534087) (lf 3547567) (lf 25839664226315)) (node (lf 6509764625) (lf 1908841) (lf 85772107743256) (lf 6509764625)) (node (lf 1071953480082866318) (lf 1085498367650955440) (lf 126456320278586) (lf 1071953480082866318)) (node (lf 136902151184537) (lf 139105067180221) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 936845489248239752) (lf 123159329751184) (lf 3359083) (lf 936845489248239752)) (node (lf 100067236446375) (lf 137454927315179) (lf 102265050841116) (lf 100067236446375)) (node (lf 132503030849681) (lf 139104664576181) (lf 1982578) (lf 132503030849681)) (node (lf 1126003273486385306) (lf 1007679) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 120407194837147) (lf 1810525) (lf 3375481) (lf 120407194837147)) (node (lf 102816082665643) (lf 7584211051) (lf 113260301500446) (lf 102816082665643)) (node (lf 133053122248883) (lf 13872528070710259515448) (lf 136354072559706) (lf 133053122248883)) (node (lf 106115557073053) (lf 8657969249) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 2080612377) (lf 6376087631) (lf 3539327) (lf 2080612377)) (node (lf 12684992653) (lf 16040943791) (lf 136351119769646) (lf 12684992653)) (node (lf 12416639143) (lf 16980599027) (lf 138554169589866) (lf 12416639143)) (node (lf 4362575929) (lf 3408175) (lf 4362575929) (lf 4362575929)))) (node (node (node (lf 43433863667727) (lf 15973613775) (lf 3457359) (lf 43433863667727)) (node (lf 1417385) (lf 136905372803241) (lf 105563317338136) (lf 1417385)) (node (lf 35737416622097) (lf 63228563054643) (lf 136351925076026) (lf 35737416622097)) (node (lf 94905178124558541550665754) (lf 139104664395965) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1499289) (lf 2040033) (lf 3178861) (lf 1499289)) (node (lf 7046832169) (lf 137454927306922) (lf 119857237147676) (lf 7046832169)) (node (lf 132504104607913) (lf 138555110105268) (lf 123159127523406) (lf 132504104607913)) (node (lf 68723839311931) (lf 909375) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 119859250954395) (lf 68725987057693) (lf 3473785) (lf 119859250954395)) (node (lf 102266259734699) (lf 7449960551) (lf 128653464518686) (lf 102266259734699)) (node (lf 12685058227) (lf 136905574121656) (lf 131956428636256) (lf 12685058227)) (node (lf 9298010295745849426076) (lf 3350935) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 2080579601) (lf 12987084341976450695248) (lf 100065222246416) (lf 2080579601)) (node (lf 91277957943850287122169894) (lf 8855513644349823500462) (lf 1490998) (lf 91277957943850287122169894)) (node (lf 66524816023607) (lf 16846315755) (lf 136355683172466) (lf 66524816023607)) (node (lf 12953551032) (lf 3522863) (lf 12953551032) (lf 12953551032))))) (node (node (node (node (lf 11275534473) (lf 5436416071) (lf 3522871) (lf 11275534473)) (node (lf 6510092319) (lf 108203214782563847118798886) (lf 119856431841296) (lf 6510092319)) (node (lf 97318524477583) (lf 132507192107185) (lf 136351656640566) (lf 97318524477583)) (node (lf 106115288719529) (lf 16846119099) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 95668115996815) (lf 53331750412305) (lf 3490139) (lf 95668115996815)) (node (lf 56628003282983) (lf 59930565173291) (lf 128653061865496) (lf 56628003282983)) (node (lf 97318524526737) (lf 137455330025650) (lf 136352327729216) (lf 97318524526737)) (node (lf 138001394393267) (lf 1139544861982818492) (lf 138001394393267) (lf 138001394393267))) (node (node (lf 1269787) (lf 104576584825608357357961290) (lf 3441009) (lf 1269787)) (node (lf 12416589993) (lf 139104127639725) (lf 133051376877596) (lf 12416589993)) (node (lf 63225878470707) (lf 7986896951) (lf 136353267253326) (lf 63225878470707)) (node (lf 106115557187757) (lf 8658067577) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 990895282651873420) (lf 138553499295962) (lf 3416479) (lf 990895282651873420)) (node (lf 7315267629) (lf 7449731119) (lf 102266258800686) (lf 7315267629)) (node (lf 16443220149) (lf 8389615675) (lf 131956831289446) (lf 16443220149)) (node (lf 4228341815) (lf 3383707) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 11543904397) (lf 7315497035) (lf 3473723) (lf 11543904397)) (node (lf 6509797393) (lf 15571148966) (lf 133050571571216) (lf 6509797393)) (node (lf 131403384971407) (lf 1085498367919587536) (lf 113262180548666) (lf 131403384971407)) (node (lf 136902151184565) (lf 114852675792889672658288700) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 792713258540826760) (lf 132505178595473) (lf 3359079) (lf 792713258540826760)) (node (lf 127005338443943) (lf 109412288176132714901618730) (lf 138548666662936) (lf 127005338443943)) (node (lf 132503030849705) (lf 68727597867123) (lf 1884262) (lf 132503030849705)) (node (lf 846779546229620890) (lf 1056863) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 50031738724379) (lf 14765744282) (lf 3391859) (lf 50031738724379)) (node (lf 1400875) (lf 138554371817644) (lf 102265185058846) (lf 1400875)) (node (lf 133603213631667) (lf 70926621024313) (lf 128657491050586) (lf 133603213631667)) (node (lf 139100906021021) (lf 8658034801) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10551960982613777399822) (lf 6510338139) (lf 3441023) (lf 10551960982613777399822)) (node (lf 15906218155) (lf 16175194287) (lf 128654538260526) (lf 15906218155)) (node (lf 11437512784544570728486) (lf 8255266907) (lf 131957099724906) (lf 11437512784544570728486)) (node (lf 4228309023) (lf 3326245) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 25840603766799) (lf 43435743043599) (lf 3178821) (lf 25840603766799)) (node (lf 6510092313) (lf 66528037642343) (lf 86871619387416) (lf 6510092313)) (node (lf 1071953480082833550) (lf 1085497268139327664) (lf 128655343566906) (lf 1071953480082833550)) (node (lf 9150418326558640242840) (lf 139105067049149) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 99516339658901) (lf 63228026200147) (lf 3391851) (lf 99516339658901)) (node (lf 126455515512999) (lf 130857723322538) (lf 105563585773596) (lf 126455515512999)) (node (lf 106114751766673) (lf 139104933028021) (lf 2031736) (lf 106114751766673)) (node (lf 1126002723126591642) (lf 974943) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 120409073885339) (lf 68725987057755) (lf 3408249) (lf 120409073885339)) (node (lf 129204361732267) (lf 7584211047) (lf 119857371365406) (lf 129204361732267)) (node (lf 133053390684339) (lf 13872528070710259417144) (lf 138553095848026) (lf 133053390684339)) (node (lf 139101174472877) (lf 8657838145) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 2080612369) (lf 6376087583) (lf 83572547584016) (lf 2080612369)) (node (lf 15906349229) (lf 16040911055) (lf 138550143057966) (lf 15906349229)) (node (lf 101167352135846) (lf 16980599019) (lf 133057014022256) (lf 101167352135846)) (node (lf 106115557171377) (lf 3440943) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 96217938927759) (lf 13960339598) (lf 3490127) (lf 96217938927759)) (node (lf 1482921) (lf 131957033582760) (lf 1245208) (lf 1482921)) (node (lf 62126769446959) (lf 111830139851395719213367346) (lf 138550948364346) (lf 62126769446959)) (node (lf 94905178124558541550600218) (lf 1139548161054703836) (lf 94905178124558541550600218) (lf 94905178124558541550600218))) (node (node (lf 1499295) (lf 1843353) (lf 3244397) (lf 1499295)) (node (lf 11879653543) (lf 1941613) (lf 123155772080156) (lf 11879653543)) (node (lf 132504104607889) (lf 8121147507) (lf 126457662455886) (lf 132504104607889)) (node (lf 33539064504349) (lf 778303) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 119859250970779) (lf 139103322218715) (lf 3539321) (lf 119859250970779)) (node (lf 128654538801323) (lf 7449960527) (lf 131951999451166) (lf 128654538801323)) (node (lf 16443154611) (lf 2056315) (lf 133055940280416) (lf 16443154611)) (node (lf 4362592315) (lf 3449251) (lf 4362592315) (lf 4362592315))) (node (node (lf 4362330137) (lf 15101305041) (lf 102264245534736) (lf 4362330137)) (node (lf 91277957943850287122169870) (lf 62129722695729) (lf 119858981978166) (lf 91277957943850287122169870)) (node (lf 66524279136281) (lf 16846315739) (lf 138554706460786) (lf 66524279136281)) (node (lf 12953551024) (lf 3359031) (lf 12953551024) (lf 12953551024))))) (node (node (node (node (lf 5033287691) (lf 7047028807) (lf 3359035) (lf 5033287691)) (node (lf 1946361873) (lf 108203214782563297027211302) (lf 123154966773776) (lf 1946361873)) (node (lf 131403519221927) (lf 132507057856689) (lf 138550679928886) (lf 131403519221927)) (node (lf 106115288719513) (lf 2072701) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 113261375783055) (lf 62127843434513) (lf 3375457) (lf 113261375783055)) (node (lf 56628540203047) (lf 109412288176133265261609034) (lf 131951596797976) (lf 56628540203047)) (node (lf 132503030849709) (lf 16376553650) (lf 1687630) (lf 132503030849709)) (node (lf 103916399583387) (lf 1056891) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 32437673631771) (lf 104576584825608357357961242) (lf 3457393) (lf 32437673631771)) (node (lf 15637815465) (lf 139104396091565) (lf 136349911810076) (lf 15637815465)) (node (lf 102816619602099) (lf 7986798647) (lf 138552290541646) (lf 102816619602099)) (node (lf 106115557187741) (lf 8658067569) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 990895282651824268) (lf 123160135155868) (lf 3359103) (lf 990895282651824268)) (node (lf 11879686315) (lf 16175194347) (lf 1425454) (lf 11879686315)) (node (lf 1499191) (lf 8255332459) (lf 133056342933606) (lf 1499191)) (node (lf 4228341807) (lf 3408159) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 11544002701) (lf 7315529805) (lf 3506491) (lf 11544002701)) (node (lf 6510092317) (lf 130857454854310) (lf 136349106503696) (lf 6510092317)) (node (lf 792729753094504590) (lf 1085498367919587504) (lf 119859250413626) (lf 792729753094504590)) (node (lf 106115288604825) (lf 114852675792889672121417788) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 936845489248256140) (lf 132506252353681) (lf 3424615) (lf 936845489248256140)) (node (lf 127005875314855) (lf 131407546245291) (lf 86871887822876) (lf 127005875314855)) (node (lf 106114751783057) (lf 139104933028083) (lf 1917034) (lf 106114751783057)) (node (lf 1126003273486450858) (lf 1056831) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 50031738740763) (lf 137453719216282) (lf 3424627) (lf 50031738740763)) (node (lf 58827831894059) (lf 138554573168812) (lf 105563719991326) (lf 58827831894059)) (node (lf 102266796671155) (lf 13872528070710259515496) (lf 131956025983066) (lf 102266796671155)) (node (lf 106115557138589) (lf 8658034785) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 10671579279) (lf 6510338127) (lf 3473791) (lf 10671579279)) (node (lf 12685025453) (lf 16040943847) (lf 131953073193006) (lf 12685025453)) (node (lf 11437512784544503578662) (lf 8255266875) (lf 133056611369066) (lf 11437512784544503578662)) (node (lf 4228243487) (lf 3162411) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 43432789811215) (lf 100949364644900102929465358) (lf 3227973) (lf 43432789811215)) (node (lf 6510092305) (lf 136905372803303) (lf 100065759117336) (lf 6510092305)) (node (lf 1071952929991475342) (lf 1990771) (lf 131953878499386) (lf 1071952929991475342)) (node (lf 1531963) (lf 139104664527069) (lf 1531963) (lf 1531963))) (node (node (lf 12282224793) (lf 63227623530515) (lf 3457387) (lf 12282224793)) (node (lf 126456052383911) (lf 1126030764565946538) (lf 1277980) (lf 126456052383911)) (node (lf 132504104607917) (lf 136355885498548) (lf 2064508) (lf 132504104607917)) (node (lf 1548349) (lf 974911) (lf 1548349) (lf 1548349))) (node (node (lf 120409073901723) (lf 53332555816989) (lf 3424633) (lf 120409073901723)) (node (lf 129205167038635) (lf 7584211023) (lf 123155906297886) (lf 129205167038635)) (node (lf 4094107701) (lf 16712114409) (lf 126458870415456) (lf 4094107701)) (node (lf 139101174472861) (lf 3162371) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 4362330141) (lf 6375989279) (lf 85771570872336) (lf 4362330141)) (node (lf 15906218125) (lf 16040911023) (lf 102266795671606) (lf 15906218125)) (node (lf 1515577) (lf 16980599003) (lf 136355548954736) (lf 1515577)) (node (lf 106115490054320) (lf 3457327) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 113810124972175) (lf 15973605518) (lf 3359067) (lf 113810124972175)) (node (lf 1482925) (lf 136355080093864) (lf 113259898847256) (lf 1482925)) (node (lf 62125695688721) (lf 111830139851395168316571698) (lf 1572928) (lf 62125695688721)) (node (lf 94905178124557991190806554) (lf 1139548161054703804) (lf 94905178124557991190806554) (lf 94905178124557991190806554))) (node (node (lf 12215107736) (lf 2039961) (lf 3342701) (lf 12215107736)) (node (lf 12416524455) (lf 68727060930667) (lf 126454307012636) (lf 12416524455)) (node (lf 8855234388183685070992) (lf 8121147495) (lf 128656685744206) (lf 8855234388183685070992)) (node (lf 33539064438813) (lf 115457138689183988937637950) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 103914386186381) (lf 123709890977949) (lf 3187075) (lf 103914386186381)) (node (lf 128655344107691) (lf 7449960495) (lf 133051511095326) (lf 128655344107691)) (node (lf 12685090997) (lf 8389615731) (lf 136354475212896) (lf 12685090997)) (node (lf 4362592311) (lf 3482023) (lf 4362592311) (lf 4362592311))) (node (node (lf 6509813785) (lf 15101296848) (lf 105562780467216) (lf 6509813785)) (node (lf 91277957943850287122137102) (lf 111225898279995991999184976) (lf 123157516910646) (lf 91277957943850287122137102)) (node (lf 66524816023577) (lf 16846315707) (lf 138555109113976) (lf 66524816023577)) (node (lf 12953518256) (lf 3408183) (lf 12953518256) (lf 12953518256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1606243811f09d1 0x160e2b282d909d5 0x160c16a82e309dd 0x10b6234842c8b07) (w 0x115a2c2c45907e9 0x1164222458788b2 0x11a41f8445788ae 0xa5419f834e87e3)) (q (w 0xf9423383be8b13 0x163623484528b17 0x119a213c469084d 0x10b4229458f88d2) (w 0xb5414a85890506 0x11a42034283867e 0x16461ef8430880f 0x163c2294287850e))) (q (q (w 0x162416a83bf0b1f 0x16341fe4593867e 0x165606182a08b1b 0x119c2cbc4690881) (w 0x166e05380fa8b33 0xefa2cec3f10881 0xdbc287447188e2 0xb6c2b2459f86da)) (q (w 0xd0428045a185a6 0xd1c2b44501867e 0x3f2280c5010a0a 0x20424345a3819e) (w 0x5ec0b445a5810a 0x16a60b1833a8b4f 0xa541aa84570601 0xcfc16d83c5057e)))) (q (q (q (w 0x16ae0ac814e88af 0x16b607480ed073d 0xaca2d7c2290619 0x62c05045b18586) (w 0x10a621584288b67 0x7fa20dc4490835 0x10ac20e45b58276 0x10022dbc3f9083b)) (q (w 0x11a420f45b987ba 0x143c1b1851c883f 0x103e1f0840e8b77 0xf9c2dec4650811) (w 0x103e207842487cf 0x7ec0ff80ef03b5 0x11b623683be8b7f 0x4422d9c18f0b65))) (q (q (w 0xf7c1fb45c18162 0xfdc224846e8b87 0x171607f83f7877e 0x3fc1fdc3e307f5) (w 0x172609181fc8b8f 0x119423145cb83aa 0x173e1f083e88b9b 0x13d42e8c1230141)) (q (w 0x3fc1f083f88ba7 0xd7c1c643e187d2 0x174c09484f487d3 0x2641ed83ec87f3) (w 0xfb609485d087b7 0x14a22e8c1c90361 0x77c27d45d380ae 0x36415b45d58a3e))))) (q (q (q (q (w 0x4c40fc42b78706 0x17662de83fe8baf 0x138a210c4650841 0xf142af45db878a) (w 0xf4c2af45dd8792 0xf3c28245df879a 0x161420045e189fe 0x178e09b81fc8b0b)) (q (w 0xdc42a645e583aa 0x14c22cfc59f0a2a 0x13922f3c52d05aa 0x1332265c4cb03d2) (w 0x132e26581ef03ce 0x139627082770a89 0x17a625e80490a91 0x15b22f5c29f061d))) (q (q (w 0x15da2f6c2db05aa 0x177e2ef855b079e 0x17be0e18147035d 0x13ba223c3df088d) (w 0x13b22f8c56d05be 0x17c62f882d905a6 0x12f42b082590a91 0x10ce23484328be7)) (q (w 0x33c0ce45f588a6 0x27c0ca45f78382 0x116422745f98136 0x112e234844a889f) (w 0xc3a234c2bd061d 0x112c22045fb859a 0x17f60af81da8897 0x114a2ffc45306a9)))) (q (q (q (w 0x57c0d84601880e 0x173422a460382b2 0x181e2c281008c0b 0xfac304c45f07ad) (w 0x121a305c0990002 0x1194226460d80ea 0x5ac2c68352889b 0xf641eb80008c1f)) (q (w 0xf66029807087af 0x18460b6858d06a9 0xfca309c0e701bd 0x1026204861588ca) (w 0x185e0bc817b0955 0x27409d81db03f1 0x33c27946198136 0x22c257461b8a36))) (q (q (w 0x187e05381008c3b 0x11821f1c3e30821 0x8cc1884407880e 0x104614a83548467) (w 0x14d220cc5970831 0x187a0bdc51f02f6 0x12f22cbc3bd0772 0x23423c461f80e6)) (q (w 0x1ec2434621895e 0x112421b462389ae 0x66a224c40d086f 0x33c1554625828a) (w 0xaac224819c8c4f 0x18a623284348893 0x9bc29343ff87fe 0xcac1cf462b8a56)))))) (q (q (q (q (q (w 0x6140fc462d857a 0xc2618482ca8c5f 0x3f2318c3e30331 0x185421a459d8b3a) (w 0x14ac1368528886b 0x185601184e684db 0x10461da83ad0821 0x14921c7c2bf071d)) (q (w 0xdf4128452582fa 0x18d615f83028c67 0x87a217c459085d 0xbd410d445985ea) (w 0xa1415283008c6f 0x31c14f42a581f6 0x117231cc30d0622 0x10c4152445d8b8e))) (q (q (w 0xf741ef844107ea 0xff4200840307ca 0xeb40be829502da 0x29c1de83b9076a) (w 0x10dc15542a5823e 0x10342e180fc87bb 0x8ac00f821c87bf 0xbe4011821e843b)) (q (w 0xff6114821a87cb 0xe0c159440185d6 0x127415285348807 0xf401c823b09f6) (w 0xbd4178852d0a5e 0x29c22e8410854b 0x2ca208c3bd0772 0x10c614882890186)))) (q (q (q (w 0x5f4208845d8a5a 0x8ec27d849d0a6a 0x44273803d0072 0x14c408f82a5043e) (w 0x12041f284e70802 0x4640ff42a5843a 0x9cc15285268823 0x21c24245c78a52)) (q (w 0x7f231dc4a10976 0x4fc31ec1ff02be 0x105231fc09d013e 0x610080010c12) (w 0x16ac0a7815b03f5 0x16ae0b2833a882b 0x31405046098736 0x7ec2fc81630c83))) (q (q (w 0x149a321c60903fa 0x652322c52904e6 0x191e0fe81fb018a 0x5141a986010335) (w 0xc940e08533065a 0x190c285841502fa 0x11402b84fb093a 0x14dc128803d0072)) (q (w 0x97c12e8535096e 0xef41da83b1075a 0x92c2e3823b0782 0x7ea192c3c10b8e) (w 0xca22e3c1ff01de 0xd4a300c37f029a 0xcb41a9c3bf0b1e 0x1084235458f867a))))) (q (q (q (q (w 0xc3a122c3bf048a 0xafc15346438276 0x922324c36105a6 0x1261b682090092) (w 0x124a325c37f0785 0xca326c47500ea 0x144038464f800a 0x194e11182fe8ca3)) (q (w 0x7ea32ac0bd0169 0x11ac1df465783ae 0x196e0e381fa8cb3 0xefc231846508d5) (w 0xf0a232c38908c7 0x1976178846b86f6 0x9ea32fc2f10785 0x11ca213c467084e))) (q (q (w 0xefc0cf846787c6 0x101620984048cc3 0x104e1df816b08e6 0x7fa331c1c10335) (w 0x3240ff466582ee 0x19a6110827e8ccf 0x5d2335c2ef0785 0x16641df466d816a)) (q (w 0x19be177846a8b33 0xa42100c4170401 0x7fa20bc2890b2a 0x13c0cf4595818e) (w 0x19ce061829c8ce3 0x90a33ac04f0491 0x57419d46778076 0x11aa33cc3210652)))) (q (q (q (w 0x109c1df467b85ce 0x10962158424884f 0x66e0cd8467077d 0x10ae02881c70361) (w 0x1622233c0a30509 0xf341414589879a 0x169e0ef85a68507 0x2622fbc3650bed)) (q (w 0x11cc1df409987d6 0xefe23783be87d7 0x8021f7c45f07dd 0xd042d3420188a2) (w 0x117e0f385f688a3 0x3c404d829f0625 0x198a189c639059a 0x101c1c5446f809a))) (q (q (w 0x6c407480dc88e7 0x166418141b1836a 0x17de17483c28b4f 0xb2a331c437077d) (w 0x7f233ec3a101ea 0x964024467f83a6 0x169e15f85a68093 0x7f2340c0bd02e9)) (q (w 0x4643324683836e 0x11bc18c82468ccb 0x3b4167438d871a 0x1922237c2b30576) (w 0xcb414085890bea 0x7ec077813e8beb 0x6dc0fd464983fe 0x1a1e0e281fc8d0b))))))) (q (q (q (q (q (q (w 0x166417f4689826e 0x19f633e839c8b33 0xe3612c804d0719 0x7ea345c165066d) (w 0x1a2c1d1468d830e 0x824122468b873a 0x88c213424585ba 0xb9c1e1442785ae)) (q (w 0xf6e1ed843e8d1f 0x7f21c4c2bf0711 0xdcc1e1443f827a 0x1a4e17782b28d23) (w 0x6ca34ac3330645 0x56c0a946978392 0x37234cc1b50366 0x35c167469b81ce))) (q (q (w 0x162a06bc2bb0806 0x5340ba469d86d6 0x11a608c84688d3f 0x1c2350c13d03fd) (w 0x60c1ad46a38022 0x54c0d74183866a 0x2641f780d08d4b 0xb140ec83a28133)) (q (w 0xdd433540d186ea 0xfbe1c183c283b3 0x7fa353c3750785 0xb1c1cf46a98312) (w 0x1ab60a6866c8d57 0x1c21c6c1c10719 0x3b406d46af803e 0xa6c14b80b48d63)))) (q (q (q (w 0xfa619683e8816b 0x53a302c605069d 0x3d40fe46b382b6 0x103e207819c8d6b) (w 0x67235bc14102e9 0x3c41cf46b987c6 0x1af60b1839e8d77 0xd6a35fc33906b5)) (q (w 0x5540ba46c182ca 0x1b160bf85048d87 0xe3a31ac2d30c69 0xdc433a438f86c2) (w 0x1a761a1869c8ceb 0x44a363c05704a1 0x49c08941338266 0x45430981168d93))) (q (q (w 0x1b2e115827e822f 0x4e4366c18f03fd 0x62e0c581fa8d9f 0x4d433f46d1839e) (w 0x1b4e0e781fa8cff 0xce01980cb0c9d 0x32e0a583310645 0xe3a056c0ad0221)) (q (w 0x101e0e0845f080e 0xf0a36ac15d02a5 0x28c30846d785d6 0x184614482910526) (w 0x49e04d81270bd5 0x167631a80cf0b39 0x9c626882710a55 0xca4190815d029d))))) (q (q (q (q (w 0xc840ae83288db3 0x9c41f2862a8db7 0x1b7601e82708c57 0x156236fc0cf0ab1) (w 0x24424346e18cba 0x1b7e36f85108dc7 0x1ac615d86b10565 0x5ba155c4350555)) (q (w 0xef405385970b0a 0x9441364435876a 0x12022cbc27100de 0x23c25b46e58126) (w 0x1ba604584b68dcf 0x1bae01c849d07b2 0x165c295826d04e2 0x51421a845c8b2f))) (q (q (w 0xf0431586dd09f6 0x33c1be85330022 0x142c30a83810a5e 0x9c41368597070a) (w 0x1bac295826f0a4e 0x9b6138826d0a56 0x182a138c37d0db1 0x11f2052c0a9014a)) (q (w 0xbc41f740a9823e 0x10d61fd80fa87df 0x5a222ec2f10d4d 0xb9c3584597828a) (w 0x66405186b68c17 0x18561fd83e301f6 0xc82315c2bf0715 0x6c23c46b7865e)))) (q (q (q (w 0x5424146dd8032 0x9b236ec6dd09a6 0x22c25a46eb8476 0x133c041847e896b) (w 0x88c10b44cf8a46 0x194e1e986528ddb 0x6ec318c63107d5 0x7b427d46ef86ca)) (q (w 0x13ec0f2850a83db 0x43c17b80b68de3 0x71437846f38226 0x1bd62d981fd030e) (w 0x1bde240808d096d 0x139a37cc6870141 0x13ea37dc4fb03d6 0x48c2d941e583ca))) (q (q (w 0x16ce0c386fb0dea 0x1bd623e808d0965 0x82431a8419042d 0x25c26b4419844e) (w 0xeec1d784188c6b 0xbb40934419877a 0x1bf62d48322824f 0x78e26881e30a3d)) (q (w 0xbb408846ff8b66 0x16ce2d9851e8e03 0x6ba381c0bf016d 0x2fc088470582be) (w 0xb1c0934707818a 0x1bfc01b84fa8e13 0x1c122d9c5b303be 0x2fc08746ff82b2)))))) (q (q (q (q (q (w 0x95c264410f818a 0xf4378425784aa 0x79601e81e48de3 0x442382c2c3061d) (w 0x43c379470b8e06 0x43c0d381fc821f 0x77c28f812f0de7 0x1bc403884fb0902)) (q (w 0x1c3e00e84808e1b 0x1c36387803d0e19 0x15e02b838504a1 0x40c0fe81a90785) (w 0x43601e85d5021a 0x144388c087096d 0x1c56038849d0e27 0x1c3437885b3021a))) (q (q (w 0x1c342d98714821b 0xe0c15d47158de2 0x1c4c386471785e6 0x1c4e37885b3093a) (w 0x2b40af81c50141 0x2b61e0870b03fa 0x46409884190a61 0x14dc2978529015a)) (q (w 0x1c341bc8383070a 0x8c2938011021a 0x2b63788715007a 0x54c05081910cf1) (w 0x180c0d981b5038a 0xf438980ad0d2e 0x1752056c6f1021a 0xa3a056c0ad007a)))) (q (q (q (w 0x96c2aa410d85de 0x15ba12bc2570976 0xf437d425b865a 0xcbc1cf40ad815a) (w 0x1bc604684748833 0xb2a385c1c303f5 0x58c37f839f01b2 0x1c4e0e180a08e1b)) (q (w 0x1c560fd81290246 0x1bec28f871983fe 0x7ea2d9c5b30e37 0x16cc24e471d8e26) (w 0x13422d9c4fb03be 0x1c540fb471f83da 0x1bec2ea81c7015a 0x1c5e06c87168e2b))) (q (q (w 0x16cc37d87110e1d 0x1202390c0710e2a 0x1bec0978723810e 0x1c5425b85d50b66) (w 0x1c9e043870e8e4b 0x1c9439386f30e35 0x1c842ea81f1096e 0x7c62d986fb0e2a)) (q (w 0x17ca2d9c10303f9 0x6440ff425784ae 0x17ce165839e8bab 0x1c7a379c1c903f9) (w 0x1c340fd41f183e2 0xd6a386c1c306f2 0xce619c86738ce6 0x1c1e04d80df0e0d))))) (q (q (q (q (w 0xc3a38ac2950601 0xa7a38dc29705d2 0x1c86188831505d2 0x1252392c0930929) (w 0x824124461d8c3a 0x1ca609881fc8e4f 0x1cae02a8385049d 0x16661e382bf0b31)) (q (w 0xd661ac80c90541 0xefa396c0cf0551 0xf3c2bf472f86ca 0xefa2eec5dd0ac2) (w 0xa1e1b38281050e 0x7fa398c0f50bd5 0x7540fc4733830a 0xbcc35347358246))) (q (q (w 0x4d40e981f68e6f 0x1cee00680668e73 0x1cf6114822f0db9 0x1cfe36181a502e9) (w 0xf0a20cc3730831 0x18d423c474185ee 0xb7c2d145a58b4a 0xc2607883088b47)) (q (w 0x9b2192c32504d9 0xdec34942a5854a 0xade17982b68c6b 0xca2267c5a5099d) (w 0x9d433a45a586fa 0x194e16b86528ceb 0x32a349c2e70d4d 0xdcc35b40cb86fe)))) (q (q (q (w 0xfa61e283e88d4f 0x1c121c7c3c7071d 0x9cc02446b785ce 0x1bb616b86ec8093) (w 0x11ba382c36f0e59 0xf1c203446f8702 0x35e1c180d6880f 0x1c32396c2f50861)) (q (w 0xf342c9470d813e 0x163e1e2858e8b27 0x912213c3d3084d 0x774377424586da) (w 0x1bbe17683c283bb 0xa1a2ccc2d30b31 0xb7c2ce428785b6 0xe361b4838c8b3b))) (q (q (w 0x18420f3c1e70c29 0xdf436d46118682 0x1a5e1bc86968c2b 0x1c1236dc26f0dd9) (w 0xbc423746ed85be 0x163e1af858e88df 0x912137c26f084d 0xf2c0ee424584e6)) (q (w 0xf2e1b0859883bb 0x1672143c343050d 0x3b41654427878e 0x167619d83228b33) (w 0xa1235ec6bd03f5 0x3b406f47058502 0x60405047438222 0x5523a3c1850e8b)))))))) (q (q (q (q (q (q (q (w 0x1704093474982b6 0x170617680f501d2 0xa2a339c0b10ce5 0xbdc148474b8542) (w 0x19a612986688e9b 0x7960f481e509a1 0x7a62b582950afd 0xf0a378c08b0de1)) (q (w 0xf94241474f86fa 0x1d46097851e8907 0x15ea3a9c1d103f5 0xa423aac567052a) (w 0x82415647578162 0x1a561b986948eb3 0x1d1a3adc18103f5 0x4c40f881ff0d12))) (q (q (w 0x17023aec1e5099a 0x7f40f687470312 0x7b63ae813103fe 0x139a2e0c1c50e25) (w 0x17ba389c4d103de 0x1d6a3aec09f01ba 0x4ec317475b8386 0x7b60f687128c5f)) (q (w 0x6ba0f7c1ef09a1 0x53437e471386fe 0x1aae19b86aa8ebf 0x2f4063869f0d7d) (w 0x2f434f46bf813a 0xdfc3af46ad8d5a 0x14dc19685328ebf 0x48c34347618a6a)))) (q (q (q (w 0x282343c74709ce 0x4a40ff4147828e 0xc7422583008e8f 0xecc1d78281052a) (w 0x2621d9c3bb076e 0x4a40fc409981c6 0x53438940e38322 0xeee058874c876f)) (q (w 0x7ea225c379073d 0xcdc22547138312 0x112a3a6c2cb0897 0x11e23a6c74d01e2) (w 0xe0c3354763823e 0xa7e14f85fa8ecb 0xf141af846307d1 0x5140b54463867a))) (q (q (w 0x1d9e0c4859c82d7 0x1da617182df0ac5 0x168a3b5c0470975 0xb7c1b780cf0556) (w 0xde40d742ab83ca 0x1dbe1fd85a28edb 0x1dc60e881d50141 0xcbc1ad477383f6)) (q (w 0x33c16f84488eeb 0x1522224c1e506de 0x6723bbc53b0412 0x7ac27b477986de) (w 0x13c3b544f783ca 0x1dee09d85d48ed7 0xffc0b447738ee6 0xd1414080a70dda))))) (q (q (q (q (w 0xa220b4c14503d6 0x7243b643ff85d2 0x6460c880a08edb 0x1dce3b9877d831a) (w 0x2823bfc29707fd 0x17943b94781831a 0xdac1b385148ee7 0xe940b183368f07)) (q (w 0x198a3c2c3730ee6 0x9b40b486ed0bc2 0x1bdc29541698502 0x1cec0b080a08cc7) (w 0x4f4184827f0cc6 0x5a42ab4663818a 0x1da428885590aba 0x7942cb41698a02))) (q (q (w 0x13402784ae8b2f 0x9cc13a84d28f0f 0xb1c33181fc8f13 0xc3a331c3750f0a) (w 0xf040fa87858726 0x9ee1e7827a8f17 0xc3c09b86430e89 0xf043c586630722)) (q (w 0x11c4214827a8c87 0x13dc3b48535079e 0x140413c826d09ce 0x3ec2c2859684f7) (w 0x15642ab80cf014e 0x13dc2ae84ff0a22 0x9f427484298ed2 0x190c144850104f6)))) (q (q (q (w 0xc3408c81310442 0x198c1298391061e 0xd743b981770f16 0xdcc1ba83790782) (w 0x5a4234842884f7 0x7942af855d067a 0x1e140fc41698a22 0xa121c8c27b0782)) (q (w 0x170c21783bf069a 0x29c0b480fb07ea 0x13fc13685570502 0x7942af855d067a) (w 0x14442ac80cf05be 0x149a0b4c4e70512 0x9cc0fd83930b5e 0xa121a6c27b0782))) (q (q (w 0x10bc18e85970696 0xfcc1fa844d0b72 0x51414080a701f6 0x13f42a9854b019e) (w 0x14042a685510a1e 0x1de21a5c76909ee 0x33c3c3873d07be 0x3f42db821687bf)) (q (w 0x10a602d807087eb 0x8241ef83f50022 0x33c11082290a4e 0x75c1c9850b061a) (w 0x1da41e081fb036e 0x464098837709ce 0xdd41bc827b0722 0x13dc1a5834d0a5e)))))) (q (q (q (q (q (w 0x1dcc1ff816909ce 0xddc1bc83c106ba 0x4c408c837306ea 0x1d240fd41698722) (w 0x4ec09883730cda 0xc361bc827b0722 0xc3618683c10511 0x5a21a6c1e50a15)) (q (w 0x1a143bc4169861a 0xe4e34281e6861b 0x29c1efc43507d5 0x131c25884bf079e) (w 0xfd6280827904da 0x17841e781450af5 0x170c2de83bf033e 0x79413c826d07e6))) (q (q (w 0x1414053856887e7 0x19642de830c886b 0xfcc07d8435079e 0xffc28083f5009a) (w 0x9b416f80cf007a 0x1302186c1e504f2 0x1dcc1868489011a 0x4641b9837506ba)) (q (w 0x4c40b484e7027a 0x1bd413d86570722 0xe441bc8169027a 0x292046c27b0cae) (w 0x6fc0de86610096 0x19b42a581e70282 0x4c051828b0696 0xfac1fd85a301f6)))) (q (q (q (w 0x33c19e81e5079e 0x12142a984bb05be 0x2342a685510a1e 0xf041ae87730cae) (w 0x9ec1b9837506ee 0x139c09e813b0232 0xde40b4827904da 0xfaa009c3910262)) (q (w 0xf3c00a804b8ede 0x154c26a82df067a 0x15342a8850f090a 0x1342046c27904da) (w 0xfec08c85a3002a 0x136a00ac1ed07d6 0x9b400a80a58106 0x5d423d401584f2))) (q (q (w 0x67c0518141028a 0x11e4067804f01f6 0x16f41fd80150912 0x4f408c865907d6) (w 0x560f6827904da 0x5416f80a50911 0x561e7813d067a 0x296246808309bd)) (q (w 0x54247808309c1 0x133200ac13d014a 0x23400a847d0106 0x5a4273801303da) (w 0xe4408c813d0262 0xde41bb837304f6 0x4e3b9835d06ea 0x560f283c70e5d))))) (q (q (q (q (w 0x1a52046c1e50335 0x6240ba40a58296 0x66e09781fc82d3 0x4ca0cfc3250785) (w 0x4d40fe4133803a 0xf1c11385a6837b 0xdc42078248837f 0xc3602886ae84f7)) (q (w 0xaa21a5c01d00e1 0x1ae41f54391886e 0x6741f3806c87e7 0x111c00a43e783ca) (w 0xd443168300802b 0x7941b5862487eb 0xe941ba830887ff 0x1c1a207c27f0742))) (q (q (w 0x10d606482ed0d6e 0xc52234c18d03f5 0xdec15d40338066 0xb7c0678630862b) (w 0x5dc342447b83ca 0x12fe117827e8963 0x6621f3c01b07cd 0x4b421a44e9819e)) (q (w 0x10d606f8700825b 0xb020c1c29d0305 0x57c0ba429d87b6 0x82431343db82b6) (w 0x1b0a27bc2e506e2 0x10243bc44fd8156 0x19b2204c0cf0b46 0x14060c482970262)))) (q (q (q (w 0x152e2d085ed0ac5 0x16161b0835f0add 0x168607a80ef0e35 0x169e16e82d30a81) (w 0xa422d7c3c70ab5 0x1b1424b45b78166 0x149424d44978c2e 0x2ac08a45258c2e)) (q (w 0x29c2e2412b8256 0x15022dec34705c6 0x15522e2c2e505b2 0x2bc36145e186ca) (w 0x17861b885e08bdb 0x150a2b8c61b0ae1 0x181c0b74617867a 0xd140a2808c8c37))) (q (q (w 0x138419f84d88c4b 0xc3c07a85fa8c4f 0x18c606786708c5b 0x282187c0f5061d) (w 0xdbc297464381ce 0xdbc2b746638a16 0x14fa338c7830a32 0xd9c2b946958036)) (q (w 0x1ae61a085348d6f 0x1b1603c808308ed 0x1bd604f81d10be5 0x117a380c76309b9) (w 0xd9428a445f808e 0xdbc1b0851c8e0f 0xf4c1e485788e37 0x145c067856c8e5f))))))) (q (q (q (q (q (q (w 0x27404f813e8e7b 0x18863628620827f 0x1892054c0a90a2d 0x17842dd462586d6) (w 0xdac1b2857c8b77 0x14741af85188bc3 0x183425e45e18bc2 0x6f2306c62109ae)) (q (w 0xdc428c4621838a 0x1fc24d46c586d2 0xdac2a84749810a 0x12622a8c6c50a1e) (w 0x124a362c4a106e2 0x187630e807f00f2 0x11da393c36d0e4d 0x1bc637884930126))) (q (q (w 0x6f23b1c6e90939 0x3b431a41d583aa 0x4e42ea4315862a 0x1afe0c286be8edf) (w 0x11d2392c0830e49 0x1c96392847900fe 0x12e22dac1850b69 0x130a3bcc49f0116)) (q (w 0x6ca3c1c4a70116 0xf6c361478580a2 0x1c1e38d87068f17 0x16162c286b70af9) (w 0x1ade38d87070ae5 0x7e237ec37d0df9 0xc3e1e08137061e 0x282383c22d0c6d)))) (q (q (q (w 0x1c6e39c81fb039e 0x1d9a3c6c09d0b39 0xcfc2b347678302 0xd0c2bd478f867a) (w 0x123419e848e8af7 0x15e42c785748f23 0x147406785728aeb 0x17b604e85ec8f27)) (q (w 0x1e561ae868f0b09 0x15a63c7857b0ad1 0x15da1acc3590519 0x1cfc2fb45758aea) (w 0x4ec0fc809d015e 0x185c2a2457b830a 0x17fe2c585fe8bef 0x17fa30bc6bb0be5))) (q (q (w 0x1fc26846bb852a 0xa6614c85fa8e7f 0x105a3c7c09b0276 0x20c240479785ea) (w 0x1cfc01d849c8107 0x1e6e0b287128f33 0x1e76067833d07bd 0x1e7e2478075098d)) (q (w 0x19b219cc3390d85 0x4e405047a182b6 0x5560aa866c8f47 0x122424582bf0e29) (w 0x1e9e0a480a08f4b 0x18aa12dc2bf04b5 0x15ac2b38563065a 0x74c2f145678aca))))) (q (q (q (q (w 0x1e603c84b68c57 0xdfc0a6875d0b39 0x31c145475d8eca 0xf43cc428b815e) (w 0xa2e1e0828a8f33 0x1ce40ff86d30f45 0x1e8e1be83228e73 0x12ec26084f70971)) (q (w 0x16002802c8f53 0x14c414a81e50bfd 0xb629685350a16 0xc823d5c1e50b1d) (w 0xe424e47ad86fa 0xc5617783148f5f 0x6620cec1e50339 0x7942d1419983ca))) (q (q (w 0x165e1a285968b47 0x1a72099c2ed0265 0xd140b5469d83ca 0xa6e14d850082d7) (w 0x1022280c3cd0e29 0xdbc274440983ca 0x1a1e0f7868689d3 0x109a355c09f0d55)) (q (w 0x79413d442783ca 0x11ee1b7847a84f7 0x18c22dec1eb0b79 0x794330463186da) (w 0xfce0f283f28cc3 0xe3230dc1eb0c35 0xb740df438d83ca 0x159e2c28566837f)))) (q (q (q (w 0x14020b5c1e502d5 0x9cc393450185aa 0x13a60f284e884e7 0x6fa318c1e50c61) (w 0x89410b41bf86c2 0x1c5607680a0844b 0x1d4a393c1390e65 0x13426047338302)) (q (w 0x15623a9c47b011a 0x7642f847b1857e 0x1eac05447b38b06 0x1eae2f686488153) (w 0x7043dac25908c5 0x1ee602684c88f6f 0x7a62ff858f03d1 0x1226252807b0911))) (q (q (w 0x1eee2c187650be1 0x1354242807b0941 0x11de03d8476890b 0x138c24880750991) (w 0x193632684948943 0x1ef627180730991 0x1efe26e80730985 0x12723dec7bd0959)) (q (w 0x1cc23b47c180e6 0x1afc05044778c9a 0x76a326c0ef0386 0xa6c1ad46bf8e36) (w 0xa6e0c4815b02ca 0x12da3e1c7990a55 0x1f16268848100ea 0x1f1e1bb825d0d15)))))) (q (q (q (q (q (w 0xb1438a81470ed9 0x103a0a3c44b0e9a 0xafc28042c5866e 0x1ab63ae86ac881f) (w 0x153238ac04d080d 0x153623d859f0ea6 0x7241db864303f9 0xbdc3a543b78e66)) (q (w 0x7a43aa459f8162 0x4a42cf41e98bfe 0x7a60f485748b3f 0x139c098863d0141) (w 0x1ab40ff45758b6a 0x1d3603d84dc8d5b 0x11aa35dc2d50d75 0x19a417f475385e6))) (q (q (w 0x173422381b7071e 0x46422a845b03fa 0xa5415f845706aa 0x111e0e985c886ab) (w 0x1d7c176878d0cd9 0x1156325814d06fe 0x175c30c8731053d 0x10d222bc2ed0262)) (q (w 0xbb42fd829f0186 0x175c22b81d3053f 0x19ec22a84e70262 0x10b4233817483a7) (w 0x164a21ac4410282 0x129a12dc50104b6 0x96c3de44578f7e 0x159c0f7858508ae)))) (q (q (q (w 0x11040fd81b70232 0x1eec0f7858b08c2 0x1cc270425b8b0a 0xf412d84ab098e) (w 0x1a1c0f4425b8ad2 0x1eec2c28569007a 0x96e12d853502ee 0x2e400581570131)) (q (w 0xa9c154838b06a2 0x10cc2e68587050a 0x11042218445085a 0xafc140832d0602) (w 0x13ac27884ed052a 0x15a427784f309ea 0x7a429a400b8b0a 0x7ec0bb803d0d0e))) (q (q (w 0x464005825b038e 0x16142b487bb032e 0x7140c280a08017 0x2c31e81fd03fe) (w 0x12dc3e084d08017 0xf40fd81c70133 0x55e03d84808173 0x28407380f10571)) (q (w 0x6140c0800b0706 0x6040c286f90172 0x1d9c356400b8172 0x2e005814d06fe) (w 0x2e601e86870e32 0x14b4297840f0a61 0x162c22081c58232 0x16142b481ff0a96))))) (q (q (q (q (w 0x96e05c85370a6a 0x152c2c280b903d1 0x14d412d81770ad2 0x42c2f7859c8173) (w 0x192c0a6837f0d3e 0x2c38b80b90ebe 0x2f40aa400b8076 0x2743d040b98d86)) (q (w 0x42e0ff81fb0172 0xfe429880150389 0x5607c854b0a16 0xafc1d984350a01) (w 0x144c1968281052a 0x147428c85170a2a 0x14ba0a6c54b03ca 0x15ca0e2c501057e))) (q (q (w 0x714142857d0502 0x159c0518457052a 0x7ec0db81cf07b6 0x1104230842f007a) (w 0x540a6858b08da 0x4642b486b70a96 0xec29a800b0216 0xd340f4410b83fe)) (q (w 0x15a400586b70a96 0x42e29a810b02ee 0x7fa0a6c03d0995 0x56005814d002a) (w 0x12cc024821f0a19 0x110420f86d30a1e 0x46408381050a02 0x5941934049857e)))) (q (q (q (w 0x134402481f9020b 0x52430a8175007a 0x147428a810b002a 0x56005814d03ca) (w 0x12615f84110a01 0x14743c984110725 0x12429741078d6e 0x162c22083eb020e)) (q (w 0x138a083c54b0d6e 0x1244256803d00f6 0x42e0ff812f0076 0x129401e807b09b5) (w 0x464097803b0f4a 0x42c02481ff0a96 0x162c220810709ce 0x2c35b854b002a))) (q (q (w 0x33c0f340158a5a 0x41e19f852c8093 0xf43a64015802a 0x4bc01d848b094e) (w 0x139c34280488217 0xfac2b681190216 0x159419f851703ca 0x540ff86b70a96)) (q (w 0x2c28540158016 0x42c0f286ba8217 0x540bb800b0d6e 0x14d429881070a5a) (w 0x41e0398498802b 0x118a085c0730959 0xdec33c417584a6 0x79e04e84fc838b))))))))) (q (q (q (q (q (q (q (q (w 0x1d8429681e50b25 0x14c400585e10a16 0x129c03d848a8017 0x12b403d849083d3) (w 0x540e2800a83f3 0x6fc269400b8a6a 0x5626d870108f2 0x1d720e2c1850bd9)) (q (w 0x92a12dc64b05ee 0x101c129825706fa 0x144426b8559008e 0x96438a4285897a) (w 0x133426d84af09aa 0xc060b886fc8553 0x192405780c70519 0x70c050813903fe))) (q (q (w 0x7ec0ff80ef0016 0x136c3ce84de8387 0x41c259434d899a 0x12434a80fe8717) (w 0x1cc262404987f6 0xfac19e83938952 0x1e5c1a6838b0092 0x13521a6c4e70be2)) (q (w 0x138c26f84af0f6a 0x12e41c685388767 0x108407f801b0a8e 0x19641fd83e308c2) (w 0xe4c19e83eb0b16 0x1e5c2e283b30716 0xd3417783c30702 0x5343c580a30076)))) (q (q (q (w 0x4640e185e109ce 0xf40fd81ff036e 0xcf400a41c38016 0x5626e84e309be) (w 0x11c1a6c01b0811 0x14bc293850b0382 0xd621c5c119096e 0x70e0e1800b02e6)) (q (w 0x14cc28587b70a51 0x5cc1474359896e 0x42e08584c8851f 0x1b2a154c2a909b9) (w 0xa142ad438d84d2 0xd3424f42858ac2 0x41c0238073094a 0x1ea415f84c2820f))) (q (q (w 0x12cc26080490872 0xf9a024c2a9020e 0x1e4c2718547008e 0xe34024851d0992) (w 0x4fc3d180a3050a 0x52401d83db02ca 0x6dc08c80ef03b6 0xf40fd81ff029a)) (q (w 0x1e6433786b70be2 0xbd4147404989ce 0x128423b82a8820f 0x3cc0148004827f) (w 0xaa41c581fd0bfa 0x1ef42738185030e 0xa840838301027e 0x1240c38185007a))))) (q (q (q (q (w 0x70c337825b09ce 0x3a42fe40498016 0x7fc0fe81110352 0x2c43a082f70b3e) (w 0x6fa024c00b0092 0x156c2438107867a 0x4fe2ae85590a76 0x149c29781070a61)) (q (w 0x540fc85330902 0x7bc0fe81190d1a 0x71c3b284e7007a 0x53633f80a08293) (w 0x7ec0c081850292 0x2c12d81c70f2e 0x160409f41498092 0x41c286413f8ab6))) (q (q (w 0x41e28c851508fa 0x170c10485f7077d 0x122415f85a30556 0x1b740f78107090a) (w 0x2a408f848c820f 0x109a083c1070153 0x1464246856f023e 0x97c13f82210b1e)) (q (w 0x7bc3cc813f020e 0x41e27386dd0be2 0x124419e811f0095 0x41c2b9851d0afa) (w 0x1e5c36e801503d2 0xf40f785e10be2 0x61c0bb84e70092 0x5600581490f56)))) (q (q (q (w 0xcf43c8807b0951 0x3fa025c5c3077e 0x5dc3a580a30152 0x71401e81ef0f56) (w 0x134402581e909ce 0xbbc0c381ef0bc2 0x543cb86dd0b8a 0x52401e84e70f56)) (q (w 0x7e427140158016 0xf43d58187002a 0x1afa00ac1490016 0x19fc0e281fb039e) (w 0xcf416c83528097 0x5dc29985310ec2 0xf40f780150096 0x139c024800b0bc2))) (q (q (w 0xa2c33c40158292 0x1d2a025c1ff0c92 0x61433c83c102e6 0x1c6a025c00b0096) (w 0x12c393867f0e8a 0x2c1dd8049002a 0x1e642b0400b8a6a 0x1263a2871c802b)) (q (w 0x2c025c5b50d12 0x3fe0c086d28153 0x131428c845f0add 0x6dc0ba827e820f) (w 0x41c23b843f045e 0xfac1f1823d09ce 0xf40f684d10f2a 0x1a3c1c08358820f)))))) (q (q (q (q (q (w 0x2c0f68569020e 0x42c054803d0f86 0xf43e1823d09a2 0x8a4134827e820f) (w 0xb941e1853d0702 0x41c168876905c6 0x41e27387c30016 0x1d140fd81cf02a9)) (q (w 0x16d4083862b0152 0x1f02083c5350016 0x1e64295810b847a 0x11da08fc4b709a2) (w 0x17f209fc4d1047a 0x7fc327831101ee 0xba421f813d045e 0x47a07bc23d027e))) (q (q (w 0x3fc050413f807a 0x4fc0aac62b0293 0x41e00581070af6 0x50402685a50a91) (w 0x704067847b07e6 0x155c25e8559067e 0x1e6435b8511002a 0xfca0b2c4e70ed2)) (q (w 0xcfc0e080cf0f0e 0x12bc27184db09aa 0x1da435b84cd09b2 0x6a61be867882eb) (w 0x17f20bac47702e9 0x8bc0ff872101ea 0x5d40dfc43f027a 0x6a42738165047a)))) (q (q (q (w 0x115433d85b5007a 0x1e7a0b2c1070016 0x5942af84e1037e 0x41c22a8799007a) (w 0x16d40aa800b0b6a 0x1c1c30641658016 0x704067827b0eee 0x15642a482570bd2)) (q (w 0x144400a84d7097a 0x11e200ac4e70f32 0x11dc2578495010e 0x1e3c07b801482eb) (w 0x554174874f0cf6 0xba412d878f007a 0x2c083867b02ca 0x3de16e853c802b))) (q (q (w 0x15d2083c18503cd 0x2a408385eb0d6a 0x54176813101f2 0x5cc3a140a98016) (w 0x192c0e9829f024e 0x4c407c80a90ea6 0x1d5c005801505da 0x2e005801505da)) (q (w 0x1d6c0fd8185028d 0x180400581c903fa 0x2a639980a0802b 0x72431783790d56) (w 0x72400a862f076e 0xc641a840158016 0x1dac14a8631048e 0x14d429984d10a52))))) (q (q (q (q (w 0x142c298852f0a5a 0x97413186710ad2 0x161c29582c504a6 0xfac236842507c6) (w 0x132c0bb81f508e2 0x1ecc399803d0172 0x15a427387990016 0x12da05cc0150ce2)) (q (w 0x61c04c410780e6 0x7f401e81ff03ae 0xfd205cc00b0172 0x1a7414a844108a6) (w 0x14c429685350a66 0x7ec08c81770a16 0x15a43d9801503fa 0x2e600580b906ea))) (q (q (w 0x4fa093c23d0131 0x2e600580b903ae 0x19b209fc25d0495 0xdcc09f41478d02) (w 0x33c02383f282ab 0x135c25e833f06de 0x14442ab855f0ab2 0x12cc03984cc808f)) (q (w 0xc820b2c54d0932 0x189c23b86cb0736 0x11c0a0815502ca 0x6dc0eb81470076) (w 0x1e6401e81fb03fe 0x2c1b9801509ce 0xdcc0b88328808f 0x1a443d982fb008e)))) (q (q (q (w 0x1272023c00b0172 0x75c08f40b9820e 0x41e005803d03f6 0x26413180d10141) (w 0x11c39987990a56 0x41c0c2803d030e 0x28c38240478016 0x266361852f0a66)) (q (w 0xa5404c81770bfd 0x142c0f2846d085e 0x23204cc663067e 0x6dc0eb81410ed6) (w 0x7ec19187ad09a2 0x164c0bb832b007a 0xdcc19f81e50d76 0x198c28585350132))) (q (q (w 0x152c00a87330a5a 0x14c400580470e6e 0x2362008526808f 0xaf43e385290412) (w 0x14cc14086ed055a 0x14bc067852d0ed2 0x5543b540998d26 0x7f40db81d7033a)) (q (w 0x149c00d85a30232 0x134404c869105d6 0xf41fd83e30c52 0x79419f83eb0cb2) (w 0x14bc2858535019e 0x1da43e186630a5a 0x5400584e70d26 0x1c242ba4015808e))))))) (q (q (q (q (q (q (w 0x2c023801501f2 0x75c16281fc802b 0x1f0c01e812704c6 0xe8a023c00b0e66) (w 0x75c13f81fd0612 0xdcc01e812704c6 0x540ec87c3008e 0x3ac002400b8016)) (q (w 0x5fc24e40158226 0x24c23f40478a3e 0x34604a849c8133 0x41e28480950931) (w 0x44e28f808509a1 0x126a08fc051096d 0xdc429440998132 0xbc435841278a16))) (q (q (w 0x59617c821e82ab 0x5c628483710a41 0x16a20b9c2790ced 0x5fe194832706e6) (w 0x14fa07bc0f70ac5 0x3de07b82db05c2 0x25e04b809508e9 0x1e2426a82770a71)) (q (w 0x136413b853c837f 0x137413b85408387 0x14dc1c4852e838b 0x74e1d883ad0a62) (w 0x76e125825f00b1 0xdf4136803d0c66 0x9dc29341e78c02 0x9dc2a341e989a2)))) (q (q (q (w 0x9d429441ed89c6 0x79c01e81ef89a2 0x7d603e849c83cf 0x7e60f7813f04d9) (w 0xa541da83ad0c09 0x74c129824a848f 0x14c429b832d048e 0x91e11d853483a7)) (q (w 0x9b4299852d03a6 0x74e0f781f903ce 0x3b4125825d059d 0x7a417882bb0566) (w 0x6fa0fcc1d304da 0x6fe0e981f90cbe 0x14fa0e9c2770a85 0x137a0fcc4db04ee))) (q (q (w 0xf0410d41d383a6 0x13440ab849c84af 0x9b411e82570456 0x84c2934157837e) (w 0xcb414082830bea 0x7e40e981ed09ca 0x79c0ab81c3038a 0x1bac0df83770702)) (q (w 0xddc09f415783de 0x55e01e8156837f 0x8ec18941c38dae 0x55c175826d0452) (w 0x7bc0e183770702 0x70e13f826c82af 0xf40f4803d02ad 0xf40f4863702af))))) (q (q (q (q (w 0x9b411481e8838b 0x8ec3cb41c5838a 0x7a40ab81c504da 0x8f401f8157807a) (w 0x22425b41c584da 0x79e0ab84fa83a7 0x14bc29b83550a59 0xc9430883130a62)) (q (w 0xed41dc83bd075a 0x12740be825d038a 0x7a61368247047a 0x74e136825f03a5) (w 0x147c0cf838103d1 0x8f424e81c503a6 0x70c0f3864504da 0x70e04487ae833f))) (q (q (w 0x67c0e9c2a50389 0x74c322419f8dd6 0x183a0d4c1a903a7 0x1ebc196814502fa) (w 0x14d4299850b09f6 0x55c1da83bd075a 0x55e0e98385038a 0x9b40ab827d0495)) (q (w 0x14dc0d481d3033e 0x7f42fc85fc82af 0xddc125419f83fe 0x9b40df81568353) (w 0x55e136823b03a6 0x5ae0b585d907fd 0x15e20e2c52509f1 0x15520e9c3cd078a)))) (q (q (q (w 0xb5c2b641e78f72 0xf1c2bb41e98b4e 0x188c25141ed878a 0x73c23441ef8e4a) (w 0x84e0be861083f3 0x2c268807d0a3d 0xb203ec157007a 0xd040be82130626)) (q (w 0xf1424e807d09f6 0x79413e823b047a 0x142c132824705ba 0xdfc29385370a5e) (w 0xd741e0837306f6 0x1b8c251407d82ae 0xfdc0804097812e 0x95e0ab80a7068e))) (q (q (w 0x7a62d381e90a7d 0x156a0e9c1d30afd 0x64240425b8f62 0x63e0c7874684d3) (w 0x148a136c15903f5 0x153a04bc0970132 0x14d204cc553079a 0x156213ac52b079e)) (q (w 0x139c0678571079e 0x2242914277832e 0x42c25b4283897a 0x42e01e84d104ce) (w 0xa1633c823b04c9 0x42c14282630f85 0x42e03e81970db2 0x65e25b80890939)))))) (q (q (q (q (q (w 0xa620e9c1ed03a5 0x15820f6c2e90136 0x41c288425b84b6 0xa2e0ab8412820f) (w 0xa3e39785af0ac1 0x191a14cc13b03f9 0xdb4209429f8c7e 0xa960ab834105ba)) (q (w 0x14c4228858d0b11 0x14b427382e7014e 0x14bc31a82b70566 0x5ec0ef83d1054a) (w 0x50430084fb0a3e 0x14d4190832b0652 0xa9611e864683bf 0x99c12180430cb5))) (q (q (w 0xe6c19781df054a 0x2943008321072e 0x14a4293850b050a 0x1b2021c07d0216) (w 0x55c124406d82ae 0x2960ab821680fb 0x163a085c1570431 0x55c2c541df82ae)) (q (w 0x8660ab8352842f 0x11b2121c15707d5 0x55c32c424982ae 0xa160ab847084cf) (w 0x1982154c157077d 0x55c0ee42ab82ae 0xade0ab83ca83bb 0x1192143c157050d)))) (q (q (q (w 0x55c23142bb82ae 0x9ee0ab827a858b 0xf7a167c15708f5 0x55c2de42fb82ae) (w 0xc4e0ab83f28603 0x1aea18cc1570c49 0x55c112432582ae 0xb60ab802c844b)) (q (w 0x2a19ec1570bfd 0x29c30d400b82ae 0x16602c825082af 0xaaa1a6c2ed0d91) (w 0x57c1d04351819e 0x147c1ea852a86a7 0xd6637f86a486ab 0xdbe29a83d10a3d))) (q (q (w 0xdba1c4c42504e5 0x7121aac3550476 0x94c13941c5892e 0xdd417382b286df) (w 0x484181438b8a5e 0x8b417583108243 0xe360d380708623 0xaa21c9c6cd0b81)) (q (w 0xde41d1439b87ba 0x57e0af86c08743 0x4421d6c4370551 0x10641ac4111816e) (w 0x3c61bc80e701e2 0xec604f83350be5 0xb741b682090735 0xece06e81ae8737))))) (q (q (q (q (w 0x13821dac2e30b35 0x31432143b78bb6 0xd521dcc1fd03f6 0x1e6c33943bd8b8e) (w 0xeb415643398672 0xefe3a48522875b 0xf2e04d82c70bd5 0xf461a281450555)) (q (w 0x7fa07dc11d01f5 0xf560c487130c9a 0xd742a882610495 0x195c30183b887bb) (w 0xf7e02881cd0366 0x1e121f3c26304fd 0xda429441cd839a 0xee21f5c53306d3))) (q (q (w 0x14aa1f9c1fb02b2 0xfd628f84d1010a 0x14aa161c2c30715 0x1274123838b80fe) (w 0xfde1a484d10076 0xfae1ae86c707d5 0x7fa1fbc03d07ed 0x187c25143f9825e)) (q (w 0x101e1b8854887ff 0x15c413b83cf0a21 0x10261e484e284ef 0x149a207c22b0a4d) (w 0x1dfc29844118436 0x1c4c0e483d48827 0x10661ed871287ab 0xce220fc6a90015)))) (q (q (q (w 0xce600581890162 0xce4210c78b0e25 0x108219cc00b0312 0xfb2210c00b0312) (w 0xce42108673066a 0xfb219ac00b0312 0x1e9c0b486730662 0x107c0948123066a)) (q (w 0x7fa091c00b0312 0x62417a81298caa 0x62409443318016 0x62405786488253) (w 0xac10d40af8252 0xcc410f80af0c7a 0x3bc05041298016 0xcd639381ff0663))) (q (q (w 0x62405787130252 0x1e9c3c540af8016 0x7fc09c81350e26 0x1b82094c1690312) (w 0x14440db878b09d2 0x4a6094800a826b 0xcbe1b9832f0c2d 0x4d42b0825b08e5)) (q (w 0x6dc0b481410f32 0x6243c5865d0d6e 0x1dd4195823b0016 0x19243c580c706b6) (w 0x2bc094871303fe 0x2be273800b0312 0x2f60ff80bd0c91 0xcc2063c22b0435)))))))) (q (q (q (q (q (q (q (w 0x1c4c0ff872702b6 0x8ec29d41298312 0x2c0918799015e 0x1ccc19a8712815f) (w 0x15041e385470247 0xbd406341358312 0x6241fc81ff028e 0xa3c0c48122818f)) (q (w 0x31e0578135018e 0x14c4091c3cd0a69 0x4d409480c6826b 0x2ac05e40c7815e) (w 0x1dd2055c185018e 0x27405586c30b2a 0xf1c29b40ab830a 0x2bc05580bd8a62))) (q (q (w 0x4a604384c68157 0x2ae05780ab0269 0x130a0a3c135015d 0x31c324415b810e) (w 0x5a60a381890156 0x62405887330d85 0x282058c2f90d22 0x1cd429380b10306)) (q (w 0x51c0c480ab02d2 0x5a61de80a08163 0x21c26441838312 0x12b40c180ff0437) (w 0x2c4248828f0482 0x2ac0a38531078e 0x5a2055c0af018e 0x7ea057c1890832)))) (q (q (q (w 0x1042058c18107b6 0x3fe2ee80c78452 0x2be05582eb015e 0x7fc0a3c1370141) (w 0x2bc00581890162 0x168405040af8156 0x28405a830e82d3 0x7fa05ac1890dae)) (q (w 0x62405a87130536 0x2d407f800a816b 0x2be05582eb015e 0x2ba05ac5dd0015) (w 0x9d2057c0ab0b6a 0x60e00580ff8ee6 0x31c05580af0ee6 0x2be29380ab05d6))) (q (q (w 0x31e00583c50a89 0x2ac057813103fd 0x2842f285468453 0x6040c48185018e) (w 0xf2a063c0ab0452 0x28420085dd0eae 0x6040c481850016 0x31c0ff82ed0262)) (q (w 0x2ae05580af0262 0x14c41ea81230015 0x4d400540af8156 0x2bc02580aa818f) (w 0x2ae17585268097 0x1342057c077096d 0xec091c51f03ea 0x6161b3852e8077))))) (q (q (q (q (w 0x1dc28f41898a66 0x6241ae832880ef 0x14bc1b685288313 0x14bc1b0853683eb) (w 0x7361bc81cc8453 0xf7a115c2e90f1d 0x7ac1da425b86f2 0xc3e1b687588537)) (q (w 0xc9207dc1e101f5 0xb8c12b41e1867e 0xc961ba85b084af 0x3c20abc34702ad) (w 0x1241aa40f181de 0x5604d80148093 0xc3a016c5e70059 0xb6407d430f85ba))) (q (q (w 0x7861e681e081f7 0x95a0aac38102a9 0xb8c0ab41eb83d6 0x56092801482af) (w 0x4962e9836d0a5d 0x2c2ef81830169 0x7f40c08146816b 0x14da0a3c1d303f6)) (q (w 0x2c12e8181878a 0x14d20c1c535016a 0x6a400581818302 0x13422441838306) (w 0x154c1e2855483a7 0x12441e2848e84af 0x18f407980a08663 0x8bc09e843f005e)))) (q (q (q (w 0xcd605a81350e4e 0xcd402582690ae9 0xd3427343398022 0xcc40a3801901d2) (w 0x12c2da83390bca 0x2c09a8011066a 0x18f42da80a0828f 0x3d40194335827a)) (q (w 0x61c19a803381e6 0x8bc09e843f03fe 0xf1428e40b5816a 0x4a425540f38a36) (w 0xf1410d84ac81eb 0x27c2df818701ea 0x1a2400580b50662 0x131a07ac62b0bca))) (q (q (w 0x95c02681e7078a 0x28c1f0806c8253 0x12c17281470162 0xdc1db863d0232) (w 0x4a405083af0aea 0x3d42da804901e6 0x5d2024c1830016 0x12602480b500d2)) (q (w 0x2c024803d076d 0x52407a85b50152 0x2e06380f50b6a 0x12626383cd0985) (w 0x92a005c3f70015 0x12e02c825100c2 0x1c7a030c61d07fd 0x862054c1e30016)))))) (q (q (q (q (q (w 0x135a058c34102fa 0x75c32340b58812 0x18e02e8062818f 0x3ce0f786d10c19) (w 0x178207ac2df06a1 0xdac299412987ba 0xd9428541478a16 0x101c08341498a6e)) (q (w 0x5c60b886c5012a 0xb441fe869301ed 0x82405240f78bce 0x1de03b84b6814b) (w 0x31a0bac263096d 0xbfc29840c78016 0x4820c1c2bd0442 0x2c0f84121844e))) (q (q (w 0x78e0b18352830f 0x79e02681b90625 0xa9a0c6c18d0e15 0xaea0f7c20b041e) (w 0x25425a420b8792 0x128c047849a841f 0x83c141408f8926 0x80c000408f811e)) (q (w 0x8e411a830f0012 0x9cc08581ef040a 0x82405282450502 0x109415484370836) (w 0x1b943d74001850a 0x42e1a3852c8013 0x142c0f8803d0151 0xe4c0fe40a983ca)))) (q (q (q (w 0x1a2406480a083df 0x1742101c1ff0c7a 0x11a41dc420586f2 0x8d6130872a841f) (w 0x147a11cc3790ddd 0x13c03642578016 0x50c11b831e80db 0x10ec21e83d70402)) (q (w 0x2ec17e82c1053a 0x81c003800301ca 0xfec382810105f6 0x113415485910486) (w 0xa041d6820d04ce 0x704162400385be 0x2ee2358532800f 0x10dc1cf82bd09ed))) (q (q (w 0x9cc13d8423036e 0x772072c0cf0412 0x16942994143828a 0x12ac3b984a68403) (w 0xa2a103c3cf07a6 0x81c256420d828a 0x19ec29942078792 0x81e10384a2846f)) (q (w 0x7ec0fe80f10c8d 0x3c604f81c90016 0x1b7a139c00b053d 0x9dc3b9873d07a6) (w 0xf243c9427789ce 0x3e41aa82770a22 0x142a13bc52f019e 0x3c2067c52f019e))))) (q (q (q (q (w 0x52c06280a1047a 0x1db40fd81fd06b2 0x2c06783790392 0x602062c0cd06aa) (w 0x31606280cf8476 0x1a243bd818d0141 0x1bfc32040f186aa 0xde40e481fb03fa)) (q (w 0xd5434480f10bba 0x7f419786a4831b 0x177c1bc81c90762 0x31413b818d051e) (w 0x31606683550016 0x14120c6c37f0a65 0xd540058503079a 0x155c1e4856a84ef))) (q (q (w 0x12441e4848684f7 0xa762e083548507 0x141a103c20706a9 0xd5400584ff0792) (w 0x5660ac80a0853f 0xd5409d813703f6 0x54215dc0bd054f 0x2c20a415188d2)) (q (w 0xa9216fc3550583 0x57411d83550016 0xa9c16f83790c2e 0x1b5430b415d8576) (w 0xcbc1aa800b06f2 0x5742ef832f02a2 0xaec15383550016 0x5760fe835482a3)))) (q (q (q (w 0x724359415182a2 0xd54153c00b054b 0x54e18b81528577 0x5441aa82a7019d) (w 0x14441e4851c819f 0x2c152828e854f 0x8ac0b442a586aa 0x1aca0b4c5dd06aa)) (q (w 0x177407883550016 0x54406782a50576 0xd543bd85dc819f 0xa6c332859681e3) (w 0x103420585c30b72 0xd541d381450332 0x16e40b64151814e 0x8ae1d783a90816))) (q (q (w 0x1c4008860702d9 0x5dc115819d008a 0xeac1d483a703fe 0xa7415380a7075e) (w 0xa7c1aa81b701e2 0x414050416d818a 0x544299816d01de 0x6dc14f80cf018a)) (q (w 0x316078829d054e 0x9ec14b815f02d1 0x1772062c5dd018a 0x416062835508d2) (w 0xd5407885e30141 0xd52062c105018a 0x12f2078c0c501e6 0x282079c4c90792))))))) (q (q (q (q (q (q (w 0x4ec09e813701e2 0x81a078c35502ba 0x41606280b50716 0xa0c0e7807501e5) (w 0x3bc09d813d0142 0x4140c981ff06aa 0x177406280b501e2 0x21c24e407586aa)) (q (w 0x1d2043c4b70902 0x13ea03ac1810476 0xca429940b58016 0x3be3488532818b) (w 0x3c61bc81c90765 0x9d2079c30b03f9 0xd5403a8773011a 0xd5407f8074820b))) (q (q (w 0x4de14c835481ff 0xdcc1d1825d0085 0x544182869082a3 0x1d4082821101fe) (w 0x134072415182ba 0x12dc06e876d0a16 0x3e41aa852f0a52 0x33e0828075019e)) (q (w 0xf9c13f8253072e 0xb1c18380130612 0xd5403a80ff02ba 0x5741838013027e) (w 0x39607f807506aa 0x57e1cf86bd066d 0x3cc009416986aa 0x1d41aa877302d2)))) (q (q (q (w 0x57a079c0e502a2 0x57e1aa80750ee6 0x1dcc00585b70c71 0xd5407c815f0782) (w 0x39403a80f302a2 0x3961aa80750ee2 0x9743048395019d 0x26c07f877304a6)) (q (w 0xd5403a81d701ca 0x12dc10481d2819f 0xaf429785290a16 0x7240db8105073a) (w 0x33c1aa807503ae 0x2c36c868a81e7 0x3cc1cc83550ee6 0x33c1aa80750392))) (q (q (w 0x3cc333801281e7 0xd5403a80e50276 0x4e03a80cf0352 0x4e009813701c9) (w 0xf4c2954075826a 0x4fc04c40cf8a62 0x1d2072c5df009a 0x4e00980cf0476)) (q (w 0x1bd203ac78103f5 0x262079c3730666 0x266072804d06ee 0x14c2072c23b051d) (w 0x14d40c083cd0586 0x5dc0b540ff8546 0x9dc1aa81ff0132 0x4c11d80fe8133))))) (q (q (q (q (w 0x14ac1e4853681ff 0x41607f83550ee6 0x33a036c01b00d9 0x1772067c0ff020a) (w 0x177c00982e7064a 0x4d2009c0ff019e 0x4c273815d0262 0x172c27340cf86aa)) (q (w 0x38c03a83550026 0xd54067801309ce 0x4c1f684e680eb 0x33e1aa807503a2) (w 0x38e1aa877100e9 0xd5407180cf0ba9 0x72400586d881ff 0x4161b9835500ea))) (q (q (w 0x7fc09680990091 0x1d40e481d7036e 0x4c27380ff01c6 0x41429980cf06aa) (w 0xd5403a81c90a16 0x7f4101862c8093 0x266024818080eb 0x4c405ec0490179)) (q (w 0x33e1aa801309ce 0x1dec3be85a10221 0xd5400581ff03fa 0x2f417680cf0132) (w 0x1df205ec01309ce 0x2640ff81fd01d2 0x139c1aa8131017a 0x26402480e50026)))) (q (q (q (w 0x147c05784d08027 0xefc22380608093 0x20c268406180d2 0x2be2d581fa8133) (w 0x4c0f283450419 0x33e1348526817b 0x6e268801b0a4d 0x14ca071c37d0a65)) (q (w 0xc8c29940e58296 0x416190853281ff 0x14ca088c3270a65 0xdcc299412d86f6) (w 0x4de009834e826b 0x14ca09dc0130605 0x4c145413f8c96 0x54600982168297))) (q (q (w 0x90a0aec0130431 0x4c124415f8026 0x5ae009826682d3 0xaa20b6c0130509) (w 0x4c12241818026 0x67600982aa8327 0x14ca0d4c2710a65 0x4c14340cb8196)) (q (w 0x74e2ce853283a3 0x14ca0f2c74f0a65 0x19e429942038f5a 0x83618b844a840f) (w 0xb3a10bc6d90a65 0x4c17d42198026 0x90e00983008457 0x14ca122c0130625)))))) (q (q (q (q (q (w 0x4c18c4249862a 0xb6009802c84cf 0x14ca134c0130679 0x10c299417f82fe) (w 0x7ae00981ea8087 0x1a92109c0130425 0x1a9c2994271862e 0x9de00983d084eb)) (q (w 0xe6a13dc0130759 0x180429942838026 0xa1e18b83ea850b 0x79a145c3170d31) (w 0x4c09041e78026 0x3d600980f48243 0x4a2058c0130161 0xc5c0a34129862e))) (q (q (w 0x60e0098182828f 0xa000c0130001 0x3cc29940038026 0x3ce140830e8027) (w 0x1c5c176813100e9 0xfcc10240758472 0x1eba102c6970392 0xa3e240852b0126)) (q (w 0x15c29442978696 0x5b4113841d014a 0x120429785270a62 0x13ec11481e90682) (w 0x44011853503e2 0x1c5c00580710696 0xa5a011c20500ea 0x5b2011c0230476)))) (q (q (q (w 0xb7405482590712 0x2c1dc827080eb 0x1c32052c1c906f2 0x14dc05281c90e52) (w 0x47c022834500ea 0x4942e9800b09f6 0xf9429387170a5e 0x32c10340a58046)) (q (w 0x7da009c18d0026 0x1bc0d181ab021e 0x4c00583ed018a 0x8c052818d0dde) (w 0x70c28f40138e2e 0x1c3a011c013023e 0x1274009851f0122 0x4e01180710072))) (q (q (w 0x14d2037c03d09f5 0x84c16b80a58826 0x4d410b40cb8a4e 0x6041408390824b) (w 0x3b41bc82cc8387 0x3b415880df0562 0x70e1a181c283d3 0x52a02ec05d00c9)) (q (w 0x51407a41f1828a 0x7de0a080fe81eb 0x342102c25f0085 0x65c28f40d18072) (w 0x1e603c852a8427 0x20c295422989a2 0x9c622e80428107 0x127405c82630715))))) (q (q (q (q (w 0xb640f8850a8173 0x10fc273853104b6 0xd140eb83690336 0x195c056817704c2) (w 0x2b4131828e815b 0x2e4268800b09f6 0x147c04a852a815b 0x2b613180ad093a)) (q (w 0x5f40a5428f8426 0xda41a286fb048e 0xd2c009805a852f 0xa6c296405b852e) (w 0x764066811907f6 0x1db40fe815f09ce 0x7240c3801301e2 0x16c0a081450a16))) (q (q (w 0x9741b483450016 0x764297405b83aa 0x149c02d80f705ba 0x13ec056849d043a) (w 0x5d202dc28f0016 0x134424e805b0e46 0x2b4374405b8172 0x16e24e805b0a56)) (q (w 0x7da056c229047a 0x1d429740b98656 0x3c6373851e80eb 0xb4c1c785cd02d5) (w 0x5ae15f81c281ef 0x54a0c3c25f0e55 0xa2c0d880dd013e 0x76604184d083ab)))) (q (q (q (w 0x14b429780a703a1 0x4a40f841d189f6 0x63c22380a083e3 0xbbc218418f8da2) (w 0xa3e135824a83ef 0x3f214bc35f0a6d 0x2a408040fd8152 0x5be054816e8203)) (q (w 0x52a0efc0a903bd 0x2a40a8414b8152 0x576054815c82a3 0x57a137c0a904dd) (w 0x2a40b4415f8152 0x5b6054816c82d3 0x64a0c0c0a90301 0x2a415b41938152))) (q (q (w 0xa7605482c48533 0x782115c0a90455 0x2a413441e18152 0x9ee054827a84d3) (w 0x2c2141c0a90505 0x2a400040b18152 0x82e054820a8003 0xa036c0a900d9)) (q (w 0x2a40e840038152 0x5ae054816a83a3 0x7c2003c0a9000d 0x2a407b41f18152) (w 0x70e05481c281ef 0x52a054c0a90195 0x48205cc15d0172 0xb6c0e140cb85ae)))))))))) (q (q (q (q (q (w 0x70e00586468243 0x3d20b5c2d502d5 0x2c0cf40f5868a 0x616e8000833f) (w 0x91214fc09b016d 0x38c12742a38382 0xad41e082b8849f 0x46c00c80fc854b)) (q (w 0x71c1f981b28033 0x6520d9c0510856 0x7fc31e80bf0efa 0xb44005812f002a) (w 0x104372851f003a 0x1d4408a4015812a 0x120a153c2d1003a 0x25400a82a70126))) (q (q (w 0x4c438781148553 0x25c15482d70916 0xb4413c8015054e 0x134404a80930082) (w 0x2fc086401580fe 0x2c02081950192 0x75c0c8819503da 0x18ac21f86a10c7a)) (q (w 0x14c40058041027a 0xba04bc4e705b2 0x7c357822d00be 0x160c29e813d087e) (w 0x139c17182e5012e 0xbc019800e80bf 0x7c116813d087e 0x10402f87790f06)))) (q (q (q (w 0x134427382d905ca 0x25428f807f002a 0x2603f84d10012 0xb8c005872d0a59) (w 0x149a007c3e509ce 0x12740c784e705ca 0x149c16b8530802b 0x2400780148067)) (q (w 0x133a007c6f70132 0x9e4007849d0072 0x3640fb400f8012 0x4441ab833a802b) (w 0xa2406f809f029e 0x85c09283c1025a 0x5a42dc816e8083 0x142c0a28345028e))) (q (q (w 0x17e17b82910146 0x17c16e84590a4d 0xbdc29782910212 0x7dc070409581c2) (w 0x5bc2c68136812f 0xc9429a8537065a 0x42422c80330efe 0x17c04a82930146)) (q (w 0x25c17b82890522 0x142c0b38345028a 0x2c01e803a80bf 0x17c04ac4fb0077) (w 0x38412480da80bf 0x10602f80410776 0xec202fc08d0a61 0x72c1bc877f002a))))) (q (q (w 0xc94059874a812f 0x105a04cc0d905de 0x37417b83790dde 0xec04e80970132) (w 0xa3204bc041013e 0x37404d80b30542 0x28204cc2f705d2 0xa2414880d30186)) (w 0xec020809d8862 0xbf812e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2474746160255340522540148728651790),(1,168800327113330290232004987473045049655334),(2,6494010602255776071820),(3,37783396492997435882692637),(4,7449878553),(5,1581239),(7,9664585825),(9,12550791327),(10,1058472918575923371),(12,91277958020420826636304401),(13,113260301246479),(17,102816082550939),(22,74962256289192566481403960),(25,16107815023),(29,183),(32,15503671467),(33,121510666289266),(35,105563317805113),(36,12886196380),(37,1126020316050964638),(43,14698373279),(44,1126020315849408668),(45,139103053217907),(46,66498963705999737104867468),(47,15100411982),(48,8264929570074625835039),(49,66498963705999737104867476),(54,10551947481162623344671),(55,1302582),(58,579393721818957954588740919322),(59,12886179871),(60,15033663519),(62,12765696388745191309338),(65,15033565215),(67,10470228112),(70,16175079502),(71,123158188490904),(74,54),(75,139103724544171),(76,9150661549529243238571),(78,8781690613416221638827),(82,15503130736),(84,8781690623856816349209),(85,16175194190),(86,1139532212364083315),(87,1135043461982462136),(88,4501550553319099260953),(90,1581110),(92,619006896344831936912677077047),(93,15973834866),(94,4501523528419377610807),(95,139104194715819),(98,16778674290),(99,9335169500119573962904),(101,13577312604387052888081),(103,113259361722383),(104,10671104065),(107,1135039063466533051),(113,16846119026),(114,102816485367922),(119,16980492402),(120,12886179937),(121,109412029908202684592807978),(122,36876480731300742438445082),(123,37783433399998032458252348),(125,11142342363015744405542),(126,11142328842871013457934),(127,137455329493106),(128,11142328842320922066958),(130,16779214962),(131,1008911882130751546),(133,15436013623),(135,6826115059173484216462),(136,16376021106),(137,12886196321),(139,8781704123664878059662),(143,102815008776220),(144,4501523527323087593514),(145,12886196376),(146,139100704653426),(147,14631256187),(148,102265118482547),(149,8781474434036165386382),(150,16846250098),(153,1085463728873529489),(154,16980598898),(157,13577312605488510795824),(159,15973441650),(161,309520677376270268935730290730),(163,12483256435),(164,16912957563),(165,4501537039218058387506),(166,869293695404581009),(168,227057339383918),(169,100067639189619),(170,1058466322848366766),(171,3800277004654618165262),(172,101716839465128),(173,1080949679992283153),(174,4501550554419013992504),(175,237502699847790),(178,13892968590),(180,230905630081134),(181,37783433386487233576230954),(182,235303676592238),(183,1396180759362289702),(184,8265123235306245652603),(185,16644497505),(186,139103322218524),(189,136352327213111),(191,136351858442354),(192,233104653336686),(193,13577884632466953453672),(194,15704481907),(195,123709756498077),(196,15704932475),(197,106115490029721),(198,16845856882),(199,106114617417881),(201,4353913537139225280591),(203,10470228033),(204,11585104750433446281258),(205,106115489980561),(206,36876591425275983242280986),(207,76171477090079192420417688),(212,120409006981234),(216,9224425981983864504474),(217,1126006022265364637),(222,106115489964177),(223,16980386011),(225,1116998823077904536),(226,1116998272919207993),(230,1139513521471742109),(232,8634112154473641590831),(233,9298285049407979536498),(234,75566497644414017043906675),(236,15033680016),(237,9224385467179940954267),(238,37783285789990254262239274),(239,563016481593212984),(240,549505682576826424),(241,1139548159443673269),(242,15973703794),(243,302093036956004978156319883293),(244,16846266539),(245,4501469454986473979918),(247,106115422879897),(248,460561149306530912287282626615),(250,15705260155),(252,136902151151773),(256,14698299506),(257,16376356978),(258,1013431426018943090),(259,138555244347506),(261,309521886412797394347226832988),(262,76473708738638733941047411),(263,136902151209131),(265,12886179992),(267,137451437211762),(268,4353913519544891490351),(269,1134992876326035473),(270,123708950962321),(274,100949364658410351719751694),(276,15033680028),(277,36876591425269935727001638),(281,72846562344933164710232208),(282,139102919286941),(283,16175161458),(284,139104395681967),(289,4501469454986541129742),(290,36876591425276533602074650),(291,1843320),(295,120960977158258),(299,1499200),(301,1139516821147476125),(307,4243246565901516333082),(308,4501550554418611290168),(310,106115490029747),(311,4501537040870077595727),(312,1139539913173844082),(313,74962256122560483270262928),(314,16980582514),(315,36876480744811541320515610),(317,36876591425302374742835242),(321,4353918048985189834794),(322,12550856818),(323,102815008514163),(325,9224214310052061986931),(327,1135044560085016732),(331,16912441459),(332,4612217505313006092368),(333,11142297321521979711530),(334,4612231017211601059900),(335,126456052424871),(337,309521886412770344707486359578),(338,15839617194),(352,12953534643),(390,932347937874485393),(392,1085497266461343889),(402,139104396099819),(421,96217939001489),(436,14630740083),(439,12766142253354638237722),(454,851283145387139214),(464,1139540462862303419),(476,106115490021547),(492,120407194837134),(497,3547451),(498,13892968607),(499,139103322112157),(500,14020088512500852293692),(503,15772278971),(504,3383599),(506,15033958558),(507,2039991),(508,106115221545105),(512,16175079631),(513,130857723322555),(514,3547447),(519,123709085065294),(520,15973613646),(523,136355549921511),(526,3514703),(530,3514715),(532,981886984019738766),(536,130857387344046),(539,3481963),(543,132504104698001),(547,106114617548957),(551,3449203),(567,1135039063265075407),(600,12952510521),(607,132506252443793),(716,131957302050987),(726,1139548161054187691),(729,869298093920968847),(732,3449143),(733,138553096355963),(737,3481903),(738,131955220668463),(743,3514655),(745,102815008776282),(755,16108011631),(757,74962293218737005958398120),(764,1116994424628682904),(765,76171219038350535755694252),(773,1126032413765877934),(777,128655344148651),(784,106115422855313),(789,132504104575133),(797,981870490875461722),(808,102815008792718),(809,13577312604388730871887),(811,139101174431901),(817,15704998011),(821,16779141351),(826,12765561280205473407007),(830,9335178535360402374876),(831,106114483200145),(833,12953452605),(843,1139516821147566234),(845,128654740144299),(849,10671570959),(856,1126030764498436270),(857,103916332564659),(860,16643973175),(871,106114214731921),(872,106115020071065),(877,12322934001327489499150),(884,10469777433),(888,85772108693601),(889,139101174456496),(897,126456253825191),(903,96217938911248),(904,10469187601),(907,15772115119),(924,106115221397649),(925,8117414163730685657232),(927,10603995161),(945,10470228065),(950,1139516821147631786),(951,136902151053457),(959,16712081639),(972,1499233),(983,1302552),(994,10604478608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2001133,get4 s2001133 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2001133 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xec05f82ef0131 0xe84129807c817f 0x109410480e9008a 0x5b429380dd0362) (w 0x166416882f505ee 0xda400a809d0a5e 0x1dfc13a834502a6 0xec27d8529017e)) (q (w 0x1f604b804106f2 0x1e6268823500f1 0x10403e81bf00ae 0xee40c5849c80fb) (w 0x15425b807700e6 0x13441c28251034e 0x312039c04100ae 0x5ba04bc18d01ca))) (q (q (w 0x5a413d85b90636 0x82404b83450326 0x42410f852705ba 0x10c4148852f0146) (w 0x1040668015013a 0x9541b1803b09f6 0x14dc03985290a56 0x8f401f401580fa)) (q (w 0x1a404bc03b00e7 0x4c2184015802a 0xec020801509a2 0xa40178480802b) (w 0xa642e98221044e 0x13ec1a281d50506 0x14dc29782bf0a4e 0xa41ab81048053)))) (q (q (q (w 0x3ac059828d0526 0x37434d85310136 0xbbc17b82e90132 0x1f400a83c105ea) (w 0x5606680410076 0x5a42dc80a702dd 0xa0a014c34705a2 0x14bc2938531057e)) (q (w 0x139c38b82f905da 0x14a41a383630052 0xe82017c3c104a2 0x8e417c85990086) (w 0x14dc12881a10e2e 0x3140a081ab005e 0x14b414284fb0782 0xe8201dc0cd002a))) (q (q (w 0xa40fa82af04e2 0xbc29b803b09ce 0x5040d581a104a2 0x33414280c509f6) (w 0xbe1e080150a5a 0x92c02a80ad0a6d 0xda41af828704a2 0x1bcc28f403b8782)) (q (w 0xb9c298811d0083 0xc09040698232 0xe1c034852f03a2 0xb4401d822b02ce) (w 0x14b41a184e7014e 0x14c410a80aa8007 0x744140816b055a 0xd0c0c084370a5e))))) (q (q (q (q (w 0x7f2034c2d10a5a 0x14c408e851f071a 0x1a41f782e70036 0x4408c80030a6e) (w 0x59c05381eb0456 0x14b41a182d1019a 0xbc01d84e7002a 0x3f401e801a8007)) (q (w 0xfbc1738531023a 0x2c28f82d100d3 0x94402a804880fb 0x149c104852900ae) (w 0x5ac156853105d6 0x14dc03e852f0502 0x60421b85c30782 0x2c168852d0686))) (q (q (w 0x3a41fb820c8093 0x13ec024809f01da 0xbc273803b0006 0x372024c0cd002a) (w 0x2c28f804900d2 0x6042e1800309f6 0xb4406684e70076 0x54296802f0686)) (q (w 0x92c02a80ac8007 0x824294805704a2 0xa040b5827b0a6e 0x14bc0c285270a62) (w 0xc38b82f905da 0x14b4066802f0686 0xe16883c1002a 0x51427d800b01e1)))) (q (q (q (w 0x974130831d0a56 0x16b41d185290656 0x9ec29b844f0412 0xd0c140816b02d2) (w 0xf0400a852d019a 0xbe4293850b05a2 0x1664298852f0cc6 0xbcc06f80e905da)) (q (w 0x5d4295402f8006 0x9d41d181b902e6 0x7741f185370332 0x3140a082d102be) (w 0x8ec1fa403b8782 0x12619f803d0a6a 0x85c00582570076 0x198c2cc80e9005e))) (q (q (w 0x33417982ed01be 0x142c1e080150a5a 0x124296402f8006 0x49c0f3403b8016) (w 0x14ac0df81750a52 0x14dc13a83a302e6 0x50428f803b03ba 0x142c10b80c50016)) (q (w 0x6c01b80048077 0x6407e84810022 0x149c005851f023a 0x13ec0a280288033) (w 0xd0c0c085c30032 0x39c298803b028e 0xabc04d80eb01d2 0x38406d860b05e2)))))) (q (q (q (q (q (w 0xc285802f09ce 0x14b406683c105a2 0x1ac40704003802a 0xa600183c28033) (w 0xe1429780f30a51 0x50c28f402f8706 0x33c01e81bd09f6 0xd0c27382e30036)) (q (w 0xde28582110a5a 0x46c29883110901 0x464005851f023a 0x440f580fd09f6) (w 0x134201dc2e3043e 0x7ac27d803d00da 0x3a429b8529006e 0x38406d83750702))) (q (q (w 0xec293802f0a16 0x6042e785c3086e 0xa41ae81e902da 0xb8c00180cd0686) (w 0xbe00a852d09ce 0xde096818d01c1 0x6240fa81ab04a1 0xa1427d80cd03d6)) (q (w 0xbc00180370032 0xee27380150a5a 0x6c06780390009 0x26c075803b0022) (w 0x84427380dd0d36 0x60c14a8530800b 0x1c40d580c48093 0x6410880110036)))) (q (q (q (w 0xc273802f006e 0xd8c077853680d3 0x7ac03980570a52 0x6414284fb00d2) (w 0xc273802f006e 0x1a606680150a5a 0x6c062814102ad 0x6e10884e709f6)) (q (w 0x14c4036c2950ca5 0x14dc13a83250a6a 0x170c220818106c6 0x3ec020407d87e2) (w 0x5ba020c3250a62 0xcac2dc80ff0282 0x9541b1820b02d2 0xa6c08c80410a6e))) (q (q (w 0x6c02b852900fa 0x100c15e80690a56 0xd1c17180cd000a 0x6414284fb014e) (w 0x14b40178003006e 0x14d2002c4e7002a 0x6e13a83250092 0x8b429480570049)) (q (w 0x6c29b80d706c6 0xec1f884030882 0x87c00881eb0202 0x29c17180cd0822) (w 0xdc00c828509f6 0x54296802f0006 0x16002852709ce 0x127428f818b0771))))) (q (q (q (q (w 0x91403d8081036e 0xdc40278481019a 0x6e08580948033 0xa407185290032) (w 0xf9426880150a16 0x14001821f0042 0x12740f7851e804b 0xa6240807b0102)) (q (w 0x87c0818021004a 0x149c1f284d10006 0x840074025800a 0x14ac002800f82ca) (w 0x5401285e70802 0x3c29540258a4e 0x149c00a85e70802 0x111c06f400f800a))) (q (q (w 0xa4046851f08de 0x134404187c50102 0x84240810307ca 0x142a017c0050a4e) (w 0x6629480190052 0xd0c1f284d1005e 0x3c00a852d004a 0x1429380210206)) (q (w 0xf9400c84d08053 0x5429680250686 0x149c0108103001e 0x6fc041400f800a) (w 0x13440108029001e 0x594002852707ca 0x1ca007c0050a4e 0xcfc123401982ce)))) (q (q (q (w 0x1c5c0fa40218a5a 0xa7c08b4025824e 0x4b410b402981be 0x144285802904ee) (w 0x33427d86a3008a 0x14b400782e10006 0x140128011002a 0x8c214402f807a)) (q (w 0x44017800500e2 0x1fc0c7849c8047 0x1344295822907ea 0xfe43818114805f) (w 0x1cc0174037825e 0x14bc1b7805c8077 0x35406980eb01d2 0x106294800f000a))) (q (q (w 0x6dc29b826300c5 0x12628582450376 0xa1438b80f30a5d 0x10405080350092) (w 0x4ac28f812300ee 0x109421b803b0016 0xbc010816d0302 0x3c1708003019a)) (q (w 0x9429480150a5a 0x1ac24084d1000a 0x3c01184d1002e 0x2c01b40238022) (w 0x9140dd851e806b 0x8429b80350292 0xde285802f037e 0xbc0c3803500ed))))))) (q (q (q (q (q (q (w 0x1344008806b006e 0x14b41a181e4805f 0xde0ed8250806b 0x134400b802f0901) (w 0xb840028003019a 0x8c00a852d001e 0xacc1cb8202802f 0x3fa017c1470cc6)) (q (w 0xa413b82b3072e 0x50428f800b09f6 0xbc122819d0372 0x11402984b704d6) (w 0xb8406682510496 0x142c008852d001e 0x8c00b8057006a 0x9e400a8003000a))) (q (q (w 0xe0401e80288077 0x8c00b80570022 0x10600a8003000a 0x6fc29b81490545) (w 0x114029852b096e 0xd402082510076 0x8c00b80570a16 0x3c1708003019a)) (q (w 0x12da00bc0150a5a 0x11402982450382 0x12dc00382468047 0x934071825304be) (w 0x14dc0a4802304a2 0x3c17080cd037e 0x15c01a850b0a5a 0x8ca003c0150006)))) (q (q (q (w 0x5ac01185310696 0xddc29786130a6e 0xd7407181e90702 0x3c1708211019a) (w 0x15c01a850b0a5a 0x1c00a8003000a 0x13ec13b82008047 0x6e40a0851f0016)) (q (w 0x9ac0178245033a 0x92c0228053096e 0xd4003802304a2 0xc06680570a16) (w 0x54296800f05c2 0x92c1308058800f 0x9bc2984023800e 0x44c041843f005f))) (q (q (w 0x3c125804b04a6 0x54001803509a2 0xd600380370a56 0x8e01a80230291) (w 0x8fc295808500c1 0x5ac29885eb0476 0x14bc30985370136 0x7a41c0837701be)) (q (w 0x334011835d01c6 0x5429680050006 0xa3a011c00709a2 0x9e41c2825100aa) (w 0x8c003827900f2 0x1dc0cd87c4806b 0x14ac0c38251034e 0xe1400384d1006a))))) (q (q (q (q (w 0x44a003c0050046 0x120429881a1087e 0x89436d818d018a 0x5b413d841d0502) (w 0x82400980cd05c2 0x3c00a852d004a 0x1438b852f002e 0x4fa011c0070a52)) (q (w 0x5429680230686 0x1c3c26840238006 0x9541048675044a 0x4b429b852f0052) (w 0xc3cc8217024a 0x5b4212841d002e 0x14a4011850b0036 0xb840028007004a))) (q (q (w 0x5e00a852d001e 0x13c08982770169 0xd2c006402989a2 0x1b201ac26500ca) (w 0xc941598531057a 0x83c29a803506ea 0x1340cc84b7036e 0x13ec13b8145008a)) (q (w 0x110413c80030016 0x3540af83e302a2 0x60421b80f30a5e 0x142c00d80170052) (w 0x14a400280250046 0x14b400782e1000e 0x2da01ac0cd002a 0x45401e80310182)))) (q (q (q (w 0x4ec240870f0232 0x8c415e82230196 0xdd419282b30a62 0x9e429682e10422) (w 0x7740a2806e8063 0xd428f80310a6e 0x5c079852f0052 0x5440c08441086e)) (q (w 0x334011850b0036 0x14b400782e10006 0x1c0128529002a 0x2443d74017800a) (w 0x13441a5801b8902 0x6ec1228045009e 0x8e29682e10042 0x3cc142801300e5))) (q (q (w 0x14a406687170a5e 0x14ac0108181086e 0x140038025002e 0x54296800f05c2) (w 0x904117802c8053 0x91413f848103e6 0x134402781230102 0x2f2016c51f0a16)) (q (w 0x8ec077806f02f6 0x8c29b8263005a 0x8428f81e7096e 0x8e285852d05c2) (w 0x13408186830489 0x14b417084b70852 0xa4011850b0042 0x14a401280170a56)))))) (q (q (q (q (q (w 0xc002800f000e 0x16ca016c0cd002a 0x1140cc8071036e 0x2ec0668277028a) (w 0xf8c016844701be 0x14b4170802102be 0x8c00584fb0a16 0x9400b852b0052)) (q (w 0x1400780070a52 0x6406680150006 0xa4011800b09f6 0x14a401280170a56) (w 0xc002800f000e 0x74a001c0cd002a 0x4f424040078782 0x73c35980070bf6))) (q (q (w 0x1e11b800b0c56 0x3e378813d033d 0x70c0fd81610e75 0x1e3158007087e) (w 0xa4c29a817d04d1 0x24c004800f000e 0x1e00584fb0d72 0x1c007c18d040d)) (q (w 0xbc29340078086 0x14dc12a8528802b 0x13ec35c8007002a 0x38c10340078016) (w 0xd8c0d984ba802b 0x1c1ae85370b76 0x1e39f808b002a 0x4d43b1825b042d)))) (q (q (q (w 0x1e39f800b000e 0xdd4006843f0595 0x58c0f18067074a 0x75c06385f902c2) (w 0x36005805b0cae 0x14d429b832d0161 0x2c27d800d052e 0x22c25b80070012)) (q (w 0xcac0a08110800f 0x5f40f8815d0296 0x14d41ec850b024e 0x24240801f061a) (w 0x2c27d86b90126 0x56005803e8013 0x1e00386e90012 0x260a2834502dd))) (q (q (w 0x51413384b10295 0x7e40a64017868a 0x1204003876f0ec6 0x29c00440078126) (w 0x1c24e4009880a 0x240af40078a56 0x149c33582e50a5a 0x3d429781550702)) (q (w 0x142c0d4834506d6 0x2602280f909f6 0x44419580b1048d 0x87429382e5002e) (w 0x2428582c1024e 0x127400584fb008a 0xac0ff4009800e 0x10c13f823b02fe))))) (q (q (q (q (w 0x1ce425b4019803e 0x5c0a5804d02ee 0x49c00c8345028a 0x5e160850b0a52) (w 0x5140a5817d048d 0x5c0d4834506d6 0x7c285852705ca 0x2c27d800900e2)) (q (w 0x81a004c007093a 0x1a5c005828b0476 0x6941368152802f 0x5e0058017031a) (w 0x3dc1f480a50a59 0x14bc12c84610002 0xd141c184b702a2 0x640da81b7038e))) (q (q (w 0xd8c1728017035a 0x4400f85370a4e 0x15c29480710d2e 0x1d2000c0f9000a) (w 0xd8c0c68383068a 0x96414e8246802f 0x5c0d781b7018a 0x14dc10e852705ca)) (q (w 0x1402b85290eda 0x408f804501f2 0x7ec09c8158800b 0x400281a303fa) (w 0x2c27d80090c42 0xb6402f4001800e 0x56c245400585ca 0x5e38884808013)))) (q (q (q (w 0x14da00cc001010d 0x36006801f83be 0x5fc0888125015d 0x8ec123817d001a) (w 0xb0424e800b09f6 0x1400c800d800e 0x86c2484005800e 0xa7412c84b68033)) (q (w 0xb640db863b001e 0x71c0e480190012 0x1407c834904e6 0x1c2004c49d0002) (w 0x14400b400f804e 0x12740048401001e 0x1402b800101f2 0x60038247000e))) (q (q (w 0xfe4097801d021d 0x14b2002c0030016 0x3416882e10152 0xf942938005002e) (w 0x4c24e800b09f6 0x600a800109ce 0x1b3c0504005847a 0x1e00086d10cfe)) (q (w 0x76400380050451 0x60008039000a 0x8f424e400587ea 0x1604b8004800f) (w 0xe4109825f0499 0x22400340098002 0x14c28f8007896e 0x147a004c0010012)))))))) (q (q (q (q (w 0x4005c52b01a2 0x6ec10c852e801b 0x142c29b82a5028a 0x3e1a2851f0006) (w 0x120411e80910939 0x3400ac0010a3e 0xcc09984e6802f 0x66293800305ca)) (q (w 0x640ef820504fd 0x22425b83e70a6e 0xf428f8535038a 0x8f411d849d0002) (w 0xb240074019843a 0xbbc08284e70cfa 0x105c19583c105ee 0x78427d852d0162))) (q (q (w 0x14c402382d7007a 0x8ec13e8247081e 0x8f424e8019045e 0x3600b800d0002) (w 0x400683f5012e 0x3e0008122801b 0x241b4803d042d 0x26007800d06ba)) (q (w 0xd9412782610a6d 0x23c08380530252 0x4007800902e2 0x3601c8009801a) (w 0x341fa823d0011 0x77c05c40098002 0x91c21883410782 0x47401e82430a5a)))) (q (q (q (w 0x5e4298801309ce 0x1944008806f093a 0x65c00181cd0a6e 0x24000851f047a) (w 0x814127400d800a 0x341b182970a52 0x65c02881cd0a6e 0x171428f8003047a)) (q (w 0x1400984e70002 0x71400f40038012 0x65c13182050a6a 0xb9411e84bf0476) (w 0x147c01e8527002a 0x1400984e70002 0x6a001c0030012 0x14001851f061a))) (w 0x147c00380010012 0x4002800b0002 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h16 h43 h95 h97 h111 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u80 := (R u16 Z777 16)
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
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u107 := (R u97 (R Z4082 u43 43) 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u108 := (R (R (R u107 (R (R Z2217 u99 99) u105 105) 107) u111 111) u123 123)
  have u75 := (R (R (R u107 (R (R Z2222 u99 99) u105 105) 107) u111 111) u123 123)
  have u44 := (R u108 Z2223 108)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s2001133 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3575,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u16 Z785 16),Z2499,(R u97 Z3905 97),(R u16 Z785 16)⟩,⟨Z1155,Z2881,Z4044,Z1155⟩,⟨Z1421,(R u127 Z3164 127),Z1421,Z1421⟩⟩,⟨⟨Z336,Z2011,Z3735,Z336⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2699 u100 100) u114 114),Z3930,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1202,(R (R (R Z2959 u105 105) u113 113) u123 123),Z4069,Z1202⟩,⟨Z1478,(R Z3226 u128 128),Z1478,Z1478⟩⟩,⟨⟨Z565,(R u108 Z2268 108),Z3826,Z565⟩,⟨(R u82 Z999 82),(R Z2779 u50 50),Z3956,(R u82 Z999 82)⟩,⟨Z1235,(R u63 Z3025 63),Z4110,Z1235⟩,⟨Z1510,(R u127 Z3254 127),Z1510,Z1510⟩⟩,⟨⟨Z707,Z2365,Z3873,Z707⟩,⟨(R (R Z1075 u69 69) u81 81),(R u63 Z2823 63),Z3979,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1328 82),(R u63 Z3126 63),Z4140,(R u82 Z1328 82)⟩,⟨(R u63 Z1562 63),Z3337,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1866,Z3591,(R u1 Z211 1)⟩,⟨(R u16 Z789 16),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3913,(R u16 Z789 16)⟩,⟨Z1167,Z2901,Z4050,Z1167⟩,⟨Z1427,Z3198,Z1427,Z1427⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z2045,Z3762,(R (R Z352 u67 67) u69 69)⟩,⟨Z936,Z2722,Z3937,Z936⟩,⟨Z1213,(R (R (R Z2964 u105 105) u113 113) u123 123),(R u97 Z4084 97),Z1213⟩,⟨Z1482,(R u63 Z3233 63),Z1482,Z1482⟩⟩,⟨⟨Z622,Z2300,Z3830,Z622⟩,⟨(R u82 Z1011 82),(R (R Z2800 u102 102) u114 114),Z3960,(R u82 Z1011 82)⟩,⟨Z1265,Z3071,Z4124,Z1265⟩,⟨Z1530,(R u63 Z3267 63),Z1530,Z1530⟩⟩,⟨⟨Z724,(R (R Z2380 u102 102) u106 106),Z3881,Z724⟩,⟨(R u82 Z1107 82),(R u127 Z2837 127),Z4025,(R u82 Z1107 82)⟩,⟨Z1363,(R u63 Z3136 63),Z4156,Z1363⟩,⟨(R u63 Z1569 63),Z3465,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨Z300,Z1958,Z3596,Z300⟩,⟨(R u16 Z794 16),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3917,(R u16 Z794 16)⟩,⟨(R Z1177 u95 95),(R Z2909 u128 128),Z4056,(R Z1177 u95 95)⟩,⟨Z1438,Z3211,Z1438,Z1438⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z2058 u100 100) u102 102),Z3789,(R Z404 u80 80)⟩,⟨Z961,Z2735,Z3944,Z961⟩,⟨Z1217,Z2995,(R u97 Z4096 97),Z1217⟩,⟨(R Z1496 u95 95),(R u63 Z3239 63),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨Z647,(R (R (R Z2328 u101 101) u105 105) u111 111),Z3854,Z647⟩,⟨(R Z1044 u17 17),Z2806,(R u97 Z3968 97),(R Z1044 u17 17)⟩,⟨(R Z1283 u81 81),Z3093,Z4130,(R Z1283 u81 81)⟩,⟨Z1539,(R u63 Z3271 63),Z1539,Z1539⟩⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u63 Z2392 63),Z3885,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R u127 Z2846 127),Z4031,(R u82 Z1115 82)⟩,⟨(R u75 Z1370 75),(R u63 Z3140 63),Z4160,(R u75 Z1370 75)⟩,⟨Z1606,Z3536,Z1606,Z1606⟩⟩⟩,⟨⟨⟨Z310,Z1984,Z3680,Z310⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2680,Z3924,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,Z2922,Z4062,Z1182⟩,⟨Z1469,Z3221,Z1469,Z1469⟩⟩,⟨⟨(R u107 (R u75 Z545 75) 107),Z2083,Z3809,(R u107 (R u75 Z545 75) 107)⟩,⟨(R u18 Z972 18),(R (R Z2751 u101 101) u113 113),Z3949,(R u18 Z972 18)⟩,⟨Z1225,(R (R Z3016 u106 106) u114 114),Z4104,Z1225⟩,⟨Z1503,(R u63 Z3244 63),Z1503,Z1503⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2339,Z3861,(R (R Z665 u69 69) u73 73)⟩,⟨Z1064,(R u63 Z2815 63),Z3975,Z1064⟩,⟨(R u82 Z1316 82),(R u108 Z3117 108),Z4136,(R u82 Z1316 82)⟩,⟨Z1546,Z3318,Z1546,Z1546⟩⟩,⟨⟨(R u16 Z781 16),Z2435,Z3897,(R u16 Z781 16)⟩,⟨Z1129,(R u127 Z2852 127),Z4035,Z1129⟩,⟨Z1400,(R u127 Z3154 127),Z4164,Z1400⟩,⟨(R (R Z1654 u95 95) u128 128),Z3542,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1765,Z3577,(R u1 Z101 1)⟩,⟨(R u16 Z786 16),Z2615,Z3906,(R u16 Z786 16)⟩,⟨Z1158,Z2883,Z4046,Z1158⟩,⟨Z1424,(R u127 Z3165 127),Z1424,Z1424⟩⟩,⟨⟨Z346,Z2019,Z3738,Z346⟩,⟨Z917,Z2700,Z3931,Z917⟩,⟨Z1210,(R (R Z2960 u113 113) u123 123),Z4070,Z1210⟩,⟨Z1479,(R Z3227 u128 128),Z1479,Z1479⟩⟩,⟨⟨(R u108 (R u75 Z601 75) 108),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3827,(R u108 (R u75 Z601 75) 108)⟩,⟨(R u82 Z1000 82),Z2781,Z3957,(R u82 Z1000 82)⟩,⟨Z1245,(R u63 Z3029 63),Z4111,Z1245⟩,⟨Z1527,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z1527,Z1527⟩⟩,⟨⟨(R Z720 u80 80),Z2371,Z3874,(R Z720 u80 80)⟩,⟨(R u18 Z1081 18),(R u63 Z2824 63),Z3980,(R u18 Z1081 18)⟩,⟨(R u82 Z1329 82),(R u63 Z3127 63),Z4153,(R u82 Z1329 82)⟩,⟨(R u63 Z1563 63),Z3339,(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u34 Z1906 34),Z3593,(R u1 Z213 1)⟩,⟨(R u16 Z790 16),(R (R Z2642 u113 113) u123 123),Z3914,(R u16 Z790 16)⟩,⟨Z1168,Z2904,(R u97 Z4052 97),Z1168⟩,⟨Z1432,Z3199,Z1432,Z1432⟩⟩,⟨⟨Z389,Z2046,Z3763,Z389⟩,⟨Z948,Z2724,Z3938,Z948⟩,⟨Z1214,Z2965,(R u97 Z4086 97),Z1214⟩,⟨Z1490,(R u63 Z3234 63),Z1490,Z1490⟩⟩,⟨⟨Z624,(R (R (R Z2323 u101 101) u105 105) u111 111),Z3833,Z624⟩,⟨(R u82 Z1012 82),(R (R Z2802 u102 102) u114 114),Z3963,(R u82 Z1012 82)⟩,⟨Z1268,Z3086,Z4127,Z1268⟩,⟨Z1533,(R u63 Z3268 63),Z1533,Z1533⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z2381 u102 102) u106 106),Z3882,(R u16 Z726 16)⟩,⟨(R u82 Z1108 82),(R u127 Z2840 127),Z4028,(R u82 Z1108 82)⟩,⟨(R Z1364 u11 11),(R u63 Z3137 63),Z4157,(R Z1364 u11 11)⟩,⟨(R u63 Z1571 63),Z3488,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨Z303,Z1969,Z3620,Z303⟩,⟨(R u16 Z795 16),Z2647,Z3918,(R u16 Z795 16)⟩,⟨(R Z1179 u95 95),(R Z2910 u128 128),Z4059,(R Z1179 u95 95)⟩,⟨Z1439,Z3212,Z1439,Z1439⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z2059 u100 100) u102 102),Z3801,(R Z405 u80 80)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2747 u101 101) u113 113),Z3945,(R (R Z964 u67 67) u81 81)⟩,⟨Z1218,Z2998,(R u97 Z4098 97),Z1218⟩,⟨(R Z1497 u95 95),(R u63 Z3240 63),(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨Z648,Z2329,Z3858,Z648⟩,⟨Z1051,(R u63 Z2808 63),Z3969,Z1051⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z3094 u44 44),Z4131,(R (R Z1285 u73 73) u81 81)⟩,⟨Z1540,(R u63 Z3272 63),Z1540,Z1540⟩⟩,⟨⟨(R u16 Z778 16),(R u63 Z2396 63),Z3886,(R u16 Z778 16)⟩,⟨(R u82 Z1119 82),(R u127 Z2847 127),Z4032,(R u82 Z1119 82)⟩,⟨(R u75 Z1375 75),(R u127 Z3151 127),Z4161,(R u75 Z1375 75)⟩,⟨(R u16 Z1618 16),Z3538,(R u16 Z1618 16),(R u16 Z1618 16)⟩⟩⟩,⟨⟨⟨Z320,(R (R (R Z2005 u99 99) u101 101) u111 111),Z3684,Z320⟩,⟨(R u82 Z906 82),Z2691,Z3925,(R u82 Z906 82)⟩,⟨Z1190,Z2932,Z4063,Z1190⟩,⟨Z1470,Z3222,Z1470,Z1470⟩⟩,⟨⟨(R u107 (R u75 Z548 75) 107),(R u108 (R u107 Z2255 107) 108),Z3810,(R u107 (R u75 Z548 75) 107)⟩,⟨(R u18 Z983 18),(R (R Z2752 u101 101) u113 113),Z3951,(R u18 Z983 18)⟩,⟨Z1226,(R (R Z3017 u106 106) u114 114),Z4105,Z1226⟩,⟨Z1504,(R u63 Z3245 63),Z1504,Z1504⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2345,Z3862,(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u63 Z2817 63),Z3976,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),(R (R Z3119 u123 123) u128 128),Z4137,(R u82 Z1319 82)⟩,⟨Z1551,Z3328,Z1551,Z1551⟩⟩,⟨⟨(R u16 Z782 16),(R Z2456 u44 44),Z3901,(R u16 Z782 16)⟩,⟨Z1151,Z2855,(R u97 Z4037 97),Z1151⟩,⟨Z1401,(R u127 Z3161 127),Z4165,Z1401⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3543,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u34 Z1800 34),Z3579,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u16 Z787 16),Z2616,Z3908,(R u16 Z787 16)⟩,⟨Z1161,Z2889,Z4048,Z1161⟩,⟨Z1425,(R u127 Z3166 127),Z1425,Z1425⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z2020,Z3739,(R (R Z347 u67 67) u69 69)⟩,⟨Z924,Z2707,Z3935,Z924⟩,⟨Z1211,(R (R Z2961 u105 105) u123 123),Z4077,Z1211⟩,⟨Z1480,(R Z3229 u128 128),Z1480,Z1480⟩⟩,⟨⟨Z618,Z2297,Z3828,Z618⟩,⟨(R u82 Z1007 82),Z2788,Z3958,(R u82 Z1007 82)⟩,⟨Z1248,(R u63 Z3031 63),Z4112,Z1248⟩,⟨Z1528,(R u63 Z3265 63),Z1528,Z1528⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z2376 u102 102) u106 106),Z3875,(R Z721 u80 80)⟩,⟨(R u18 Z1089 18),(R u63 Z2826 63),Z4018,(R u18 Z1089 18)⟩,⟨(R u82 Z1332 82),(R u63 Z3128 63),Z4154,(R u82 Z1332 82)⟩,⟨(R u63 Z1566 63),Z3341,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R u34 Z1911 34),Z3594,(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨(R u16 Z792 16),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3915,(R u16 Z792 16)⟩,⟨Z1171,(R Z2906 u128 128),Z4053,Z1171⟩,⟨Z1433,Z3200,Z1433,Z1433⟩⟩,⟨⟨(R Z400 u80 80),Z2047,Z3784,(R Z400 u80 80)⟩,⟨Z950,Z2726,Z3939,Z950⟩,⟨Z1215,Z2966,(R u97 Z4092 97),Z1215⟩,⟨(R Z1494 u95 95),(R u63 Z3235 63),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z628,(R (R (R Z2324 u101 101) u105 105) u111 111),Z3835,Z628⟩,⟨Z1023,(R (R Z2804 u102 102) u114 114),Z3965,Z1023⟩,⟨Z1274,Z3089,Z4128,Z1274⟩,⟨Z1536,(R u63 Z3269 63),Z1536,Z1536⟩⟩,⟨⟨(R Z750 u11 11),(R u63 Z2385 63),Z3883,(R Z750 u11 11)⟩,⟨(R u82 Z1109 82),(R u127 Z2841 127),Z4029,(R u82 Z1109 82)⟩,⟨(R Z1366 u11 11),(R u63 Z3138 63),Z4158,(R Z1366 u11 11)⟩,⟨(R u63 Z1572 63),Z3496,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨Z308,Z1971,Z3632,Z308⟩,⟨(R u16 Z796 16),Z2652,Z3919,(R u16 Z796 16)⟩,⟨(R Z1180 u95 95),(R Z2911 u128 128),Z4060,(R Z1180 u95 95)⟩,⟨Z1444,Z3213,Z1444,Z1444⟩⟩,⟨⟨Z497,Z2070,Z3803,Z497⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2749 u101 101) u113 113),Z3946,(R (R Z966 u67 67) u81 81)⟩,⟨Z1222,Z3004,(R u97 Z4100 97),Z1222⟩,⟨(R Z1499 u95 95),(R u63 Z3242 63),(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨Z654,Z2332,Z3859,Z654⟩,⟨Z1053,(R u63 Z2811 63),Z3971,Z1053⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z3096 u44 44),Z4132,(R (R Z1286 u73 73) u81 81)⟩,⟨Z1541,(R u63 Z3274 63),Z1541,Z1541⟩⟩,⟨⟨(R u16 Z779 16),(R u63 Z2398 63),Z3895,(R u16 Z779 16)⟩,⟨(R u82 Z1120 82),(R u127 Z2849 127),Z4033,(R u82 Z1120 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 Z3152 127),Z4162,(R (R Z1389 u95 95) u123 123)⟩,⟨Z1643,Z3539,Z1643,Z1643⟩⟩⟩,⟨⟨⟨Z334,(R (R (R Z2006 u99 99) u101 101) u111 111),Z3686,Z334⟩,⟨(R u82 Z907 82),(R (R Z2696 u100 100) u114 114),(R u97 Z3927 97),(R u82 Z907 82)⟩,⟨Z1191,Z2934,Z4064,Z1191⟩,⟨Z1471,(R Z3224 u128 128),Z1471,Z1471⟩⟩,⟨⟨(R u107 (R u75 Z557 75) 107),(R u108 (R u107 Z2256 107) 108),Z3813,(R u107 (R u75 Z557 75) 107)⟩,⟨(R u82 Z997 82),Z2753,Z3952,(R u82 Z997 82)⟩,⟨Z1228,(R u63 Z3019 63),Z4108,Z1228⟩,⟨Z1506,(R u63 Z3246 63),Z1506,Z1506⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2358,Z3864,(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u63 Z2820 63),Z3977,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1323 82),Z3124,Z4138,(R u82 Z1323 82)⟩,⟨(R u63 Z1557 63),Z3333,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u16 Z783 16),(R u108 Z2472 108),Z3902,(R u16 Z783 16)⟩,⟨Z1153,Z2872,Z4040,Z1153⟩,⟨Z1404,(R u127 Z3162 127),Z4166,Z1404⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3572,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R u34 Z1802 34),Z3589,(R u1 Z207 1)⟩,⟨(R u16 Z788 16),Z2620,Z3909,(R u16 Z788 16)⟩,⟨Z1162,Z2898,Z4049,Z1162⟩,⟨Z1426,Z3177,Z1426,Z1426⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2021,Z3758,(R (R Z349 u67 67) u69 69)⟩,⟨Z935,Z2721,Z3936,Z935⟩,⟨Z1212,(R (R (R Z2962 u105 105) u113 113) u123 123),(R u97 Z4080 97),Z1212⟩,⟨Z1481,(R u63 Z3232 63),Z1481,Z1481⟩⟩,⟨⟨Z621,Z2299,Z3829,Z621⟩,⟨(R u82 Z1009 82),Z2794,Z3959,(R u82 Z1009 82)⟩,⟨Z1262,(R u63 Z3036 63),Z4113,Z1262⟩,⟨Z1529,(R u63 Z3266 63),Z1529,Z1529⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z2377 u102 102) u106 106),Z3880,(R Z723 u80 80)⟩,⟨(R u82 Z1103 82),(R u127 Z2834 127),(R u97 Z4021 97),(R u82 Z1103 82)⟩,⟨Z1341,(R u63 Z3135 63),Z4155,Z1341⟩,⟨(R u63 Z1568 63),Z3462,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R u34 Z1917 34),Z3595,(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R u16 Z793 16),(R (R Z2645 u99 99) u123 123),Z3916,(R u16 Z793 16)⟩,⟨(R Z1176 u95 95),(R Z2907 u128 128),Z4055,(R Z1176 u95 95)⟩,⟨Z1437,Z3201,Z1437,Z1437⟩⟩,⟨⟨(R Z403 u80 80),Z2057,Z3787,(R Z403 u80 80)⟩,⟨Z952,Z2730,Z3940,Z952⟩,⟨Z1216,Z2992,(R u97 Z4094 97),Z1216⟩,⟨(R Z1495 u95 95),(R u63 Z3236 63),(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨Z634,(R (R Z2325 u105 105) u111 111),Z3837,Z634⟩,⟨Z1038,(R (R Z2805 u102 102) u114 114),Z3966,Z1038⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z3092 u44 44),Z4129,(R (R Z1282 u73 73) u81 81)⟩,⟨Z1538,(R u63 Z3270 63),Z1538,Z1538⟩⟩,⟨⟨(R u75 Z761 75),(R u63 Z2390 63),Z3884,(R u75 Z761 75)⟩,⟨(R u82 Z1113 82),(R u127 Z2843 127),Z4030,(R u82 Z1113 82)⟩,⟨(R Z1367 u11 11),(R u63 Z3139 63),Z4159,(R Z1367 u11 11)⟩,⟨(R u63 Z1573 63),Z3517,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨Z309,Z1982,Z3635,Z309⟩,⟨(R u16 Z797 16),Z2678,Z3923,(R u16 Z797 16)⟩,⟨(R Z1181 u95 95),Z2912,Z4061,(R Z1181 u95 95)⟩,⟨Z1447,Z3220,Z1447,Z1447⟩⟩,⟨⟨(R u75 Z544 75),Z2074,Z3806,(R u75 Z544 75)⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2750 u101 101),(R u97 Z3948 97),(R (R Z967 u67 67) u81 81)⟩,⟨Z1223,(R (R Z3015 u106 106) u114 114),(R u97 Z4102 97),Z1223⟩,⟨Z1500,(R u63 Z3243 63),Z1500,Z1500⟩⟩,⟨⟨Z660,Z2333,Z3860,Z660⟩,⟨Z1058,(R u63 Z2814 63),Z3972,Z1058⟩,⟨(R u18 Z1299 18),(R u108 Z3111 108),Z4135,(R u18 Z1299 18)⟩,⟨Z1542,Z3317,Z1542,Z1542⟩⟩,⟨⟨(R u16 Z780 16),(R u63 Z2402 63),Z3896,(R u16 Z780 16)⟩,⟨(R u82 Z1121 82),(R u127 Z2850 127),Z4034,(R u82 Z1121 82)⟩,⟨Z1394,(R u127 Z3153 127),Z4163,Z1394⟩,⟨(R (R Z1653 u80 80) u95 95),Z3540,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩⟩⟩,⟨⟨⟨Z335,(R (R (R Z2010 u99 99) u101 101) u111 111),Z3733,Z335⟩,⟨(R u82 Z910 82),(R (R Z2697 u100 100) u114 114),Z3928,(R u82 Z910 82)⟩,⟨Z1192,Z2938,(R u97 Z4066 97),Z1192⟩,⟨Z1473,(R Z3225 u128 128),Z1473,Z1473⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R u108 (R u107 Z2259 107) 108),Z3817,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u82 Z998 82),Z2755,Z3955,(R u82 Z998 82)⟩,⟨Z1231,(R u63 Z3023 63),Z4109,Z1231⟩,⟨Z1508,(R u63 Z3247 63),Z1508,Z1508⟩⟩,⟨⟨Z705,Z2359,Z3866,Z705⟩,⟨(R (R Z1074 u69 69) u81 81),(R u63 Z2821 63),Z3978,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1325 82),(R u63 Z3125 63),Z4139,(R u82 Z1325 82)⟩,⟨(R u63 Z1560 63),Z3335,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3903,(R u16 Z784 16)⟩,⟨Z1154,Z2880,Z4041,Z1154⟩,⟨Z1413,(R u127 Z3163 127),Z4167,Z1413⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3574,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
