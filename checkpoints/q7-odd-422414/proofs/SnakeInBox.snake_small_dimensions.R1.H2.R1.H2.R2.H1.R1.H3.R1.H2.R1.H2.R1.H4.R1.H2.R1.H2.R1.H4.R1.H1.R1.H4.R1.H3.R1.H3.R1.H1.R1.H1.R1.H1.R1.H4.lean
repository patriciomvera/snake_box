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
private def s2001133 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 925807) (lf 141838208024582) (lf 141838208024582)) (node (lf 6509797393) (lf 3260709) (lf 6509797393) (lf 6509797393)) (node (lf 483379) (lf 1277980) (lf 483379) (lf 483379)) (lf 100949364644900102929465358)) (node (node (lf 114910844559497) (lf 132506990739632) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416524455) (lf 3473755) (lf 12416524455) (lf 12416524455)) (node (lf 466969) (lf 119859250413626) (lf 466969) (lf 466969)) (lf 15101272217)) (node (node (lf 120409073885339) (lf 8255266907) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992683) (lf 3424633) (lf 12684992683) (lf 12684992683)) (node (lf 35738222026781) (lf 131957099724906) (lf 35738222026781) (lf 35738222026781)) (lf 6510338139)) (node (node (lf 10671538318) (lf 909407) (lf 10671538318) (lf 10671538318)) (node (lf 106114751783085) (lf 1179664) (lf 106114751783085) (lf 106114751783085)) (lf 9298010295745849426076) (lf 1925227))) (node (node (node (lf 43432789811215) (lf 7449960527) (lf 43432789811215) (lf 43432789811215)) (node (lf 6510092313) (lf 3522863) (lf 6510092313) (lf 6510092313)) (node (lf 12416622771) (lf 131951865233436) (lf 12416622771) (lf 12416622771)) (lf 1712209)) (node (node (lf 2080579607) (lf 1024117) (lf 2080579607) (lf 2080579607)) (node (lf 15637881001) (lf 3457383) (lf 15637881001) (lf 15637881001)) (node (lf 1531963) (lf 113262583201856) (lf 1531963) (lf 1531963)) (lf 14765744282)) (node (node (lf 1286173) (lf 114852675792889672658419804) (lf 1286173) (lf 1286173)) (node (lf 1433647) (lf 3375485) (lf 1433647) (lf 1433647)) (lf 106115557187765) (lf 6376087583)) (node (node (lf 4362330141) (lf 8658067569) (lf 4362330141) (lf 4362330141)) (node (lf 106114751783057) (lf 131951059927056) (lf 106114751783057) (lf 106114751783057)) (lf 516127) (lf 1933547))) (node (node (node (lf 43433863667727) (lf 7449731119) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482921) (lf 3473723) (lf 1482921) (lf 1482921)) (node (lf 16443187381) (lf 1294366) (lf 16443187381) (lf 16443187381)) (lf 123709085573265)) (node (node (lf 972878684850651272) (lf 1693423836420833336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 129205167038635) (lf 3408241) (lf 129205167038635) (lf 129205167038635)) (node (lf 94905178124557991190806554) (lf 1835104) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 68725718605853)) (node (node (lf 846763051944411276) (lf 139104664527037) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97318524510351) (lf 3383707) (lf 97318524510351) (lf 97318524510351)) (lf 103916399665309) (lf 15101296856)) (node (node (lf 6509813785) (lf 8657969249) (lf 6509813785) (lf 6509813785)) (node (lf 132504104607917) (lf 105563317338136) (lf 132504104607917) (lf 132504104607917)) (lf 96718788228421268288241712) (lf 68727060930667))) (node (node (node (lf 113811198828687) (lf 111225898279995991998988336) (lf 113811198828687) (lf 113811198828687)) (node (lf 335911) (lf 3375425) (lf 335911) (lf 335911)) (node (lf 1396149973103820822) (lf 131951999451166) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 1777815)) (node (node (lf 50031738724379) (lf 8389615707) (lf 50031738724379) (lf 50031738724379)) (node (lf 128655344107691) (lf 3539313) (lf 128655344107691) (lf 128655344107691)) (node (lf 103366643826842) (lf 128656685744206) (lf 103366643826842) (lf 103366643826842)) (lf 139103322218653)) (node (node (lf 2080595983) (lf 139104597278908) (lf 2080595983) (lf 2080595983)) (node (lf 96218677297294) (lf 3506559) (lf 96218677297294) (lf 96218677297294)) (lf 139101174472885) (lf 1612349146718289958)) (node (node (lf 1946361873) (lf 3514795) (lf 1946361873) (lf 1946361873)) (node (lf 8855234388183685070992) (lf 123155503644696) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12953551032) (lf 131957302050988)))) (node (node (node (node (lf 11275468937) (lf 7584211023) (lf 11275468937) (lf 11275468937)) (node (lf 6510092317) (lf 3359023) (lf 6510092317) (lf 6510092317)) (node (lf 12483723443) (lf 113260167282716) (lf 12483723443) (lf 12483723443)) (lf 1704143)) (node (node (lf 99516339658901) (lf 132506990543024) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416589993) (lf 3490139) (lf 12416589993) (lf 12416589993)) (node (lf 106115288703129) (lf 123157785346106) (lf 106115288703129) (lf 106115288703129)) (lf 104576584825608357357895706)) (node (node (lf 120409073901723) (lf 8255266875) (lf 120409073901723) (lf 120409073901723)) (node (lf 15906218155) (lf 3449251) (lf 15906218155) (lf 15906218155)) (node (lf 68723839311931) (lf 138554169589866) (lf 68723839311931) (lf 68723839311931)) (lf 6510338127)) (node (node (lf 87421510402190) (lf 778303) (lf 87421510402190) (lf 87421510402190)) (node (lf 97318524526737) (lf 113259361976336) (lf 97318524526737) (lf 97318524526737)) (lf 532543) (lf 109412288176133265261609002))) (node (node (node (lf 43433863553039) (lf 7449960495) (lf 43433863553039) (lf 43433863553039)) (node (lf 6510092305) (lf 3424567) (lf 6510092305) (lf 6510092305)) (node (lf 12685058227) (lf 138548935098396) (lf 12685058227) (lf 12685058227)) (lf 62128917192783)) (node (node (lf 10671562903) (lf 2007220) (lf 10671562903) (lf 10671562903)) (node (lf 1400875) (lf 3457387) (lf 1400875) (lf 1400875)) (node (lf 94905178124558541550665770) (lf 123158187999296) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1794202)) (node (node (lf 103914386186389) (lf 114852675792889672658288700) (lf 103914386186389) (lf 103914386186389)) (node (lf 91277957943850287122169894) (lf 3391869) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 106115557187757) (lf 6375989279)) (node (node (lf 6509813789) (lf 1056881) (lf 6509813789) (lf 6509813789)) (node (lf 132504104607919) (lf 138548129792016) (lf 132504104607919) (lf 132504104607919)) (lf 4362575929) (lf 15839617194))) (node (node (node (lf 96217938927759) (lf 62129722695729) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482925) (lf 3506491) (lf 1482925) (lf 1482925)) (node (lf 12685058197) (lf 113260301500446) (lf 12685058197) (lf 12685058197)) (lf 132506252353681)) (node (node (lf 1269787) (lf 1693423835615526968) (lf 1269787) (lf 1269787)) (node (lf 129205167055019) (lf 3441009) (lf 129205167055019) (lf 129205167055019)) (node (lf 103916399648923) (lf 1917034) (lf 103916399648923) (lf 103916399648923)) (lf 139103322218715)) (node (node (lf 990895282651873420) (lf 139104664395965) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 96768768688294) (lf 3408255) (lf 96768768688294) (lf 96768768688294)) (lf 139100906021045) (lf 15101296848)) (node (node (lf 4362330129) (lf 3162371) (lf 4362330129) (lf 4362330129)) (node (lf 106114751733905) (lf 1245208) (lf 106114751733905) (lf 106114751733905)) (lf 106115557171377) (lf 139104396091627))) (node (node (node (lf 113261375783055) (lf 111225898279995991730552880) (lf 113261375783055) (lf 113261375783055)) (node (lf 385063) (lf 3522881) (lf 385063) (lf 385063)) (node (lf 1396149973103722518) (lf 1425454) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1769622)) (node (node (lf 50031738740763) (lf 1007723) (lf 50031738740763) (lf 50031738740763)) (node (lf 128655344124075) (lf 3359091) (lf 128655344124075) (lf 128655344124075)) (node (lf 103366643761306) (lf 131955220676686) (lf 103366643761306) (lf 103366643761306)) (lf 138553499295962)) (node (node (lf 2080563215) (lf 139104060407996) (lf 2080563215) (lf 2080563215)) (node (lf 1450033) (lf 3539327) (lf 1450033) (lf 1450033)) (lf 106115557073053) (lf 1908841)) (node (node (lf 4362313753) (lf 3547567) (lf 4362313753) (lf 4362313753)) (node (lf 1466419) (lf 86871887822876) (lf 1466419) (lf 1466419)) (lf 12953551024) (lf 138554371817644)))) (node (node (node (node (lf 11543904397) (lf 7584210991) (lf 11543904397) (lf 11543904397)) (node (lf 4362280977) (lf 3440943) (lf 4362280977) (lf 4362280977)) (node (lf 1474739) (lf 119857237147676) (lf 1474739) (lf 1474739)) (lf 13960339598)) (node (node (lf 12080873621) (lf 132506722107568) (lf 12080873621) (lf 12080873621)) (node (lf 11879653513) (lf 3514795) (lf 11879653513) (lf 11879653513)) (node (lf 106115288604825) (lf 138550948364346) (lf 106115288604825) (lf 106115288604825)) (lf 1802459)) (node (node (lf 102265185861787) (lf 8255135803) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685025453) (lf 3473785) (lf 12685025453) (lf 12685025453)) (node (lf 68723570860061) (lf 138554572243056) (lf 68723570860061) (lf 68723570860061)) (lf 6510338079)) (node (node (lf 2080612377) (lf 14093889000143992897598) (lf 2080612377) (lf 2080612377)) (node (lf 106114751783081) (lf 119856431841296) (lf 106114751783081) (lf 106114751783081)) (lf 516155) (lf 109412288176133265261412394))) (node (node (node (lf 43432789794827) (lf 909391) (lf 43432789794827) (lf 43432789794827)) (node (lf 160532187676712) (lf 3522871) (lf 160532187676712) (lf 160532187676712)) (node (lf 16443154611) (lf 102265185058846) (lf 16443154611) (lf 16443154611)) (lf 62127843434513)) (node (node (lf 1253401) (lf 16913440948) (lf 1253401) (lf 1253401)) (node (lf 58827831894059) (lf 3285391) (lf 58827831894059) (lf 58827831894059)) (node (lf 94905178124558541550665754) (lf 1687630) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1810525)) (node (node (lf 121508719730843) (lf 114852675792889672121417788) (lf 121508719730843) (lf 121508719730843)) (node (lf 91277957943850287122137102) (lf 3416479) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 106115557187741) (lf 1843297)) (node (node (lf 2080579601) (lf 1056865) (lf 2080579601) (lf 2080579601)) (node (lf 132503030849681) (lf 85772107743256) (lf 132503030849681) (lf 132503030849681)) (lf 4362575921) (lf 1925290))) (node (node (node (lf 113810124972175) (lf 111225898279995991999184976) (lf 113810124972175) (lf 113810124972175)) (node (lf 12081004712) (lf 3522875) (lf 12081004712) (lf 12081004712)) (node (lf 16443220149) (lf 119857371365406) (lf 16443220149) (lf 16443220149)) (lf 131955422773392)) (node (node (lf 32437673631771) (lf 1024123) (lf 32437673631771) (lf 32437673631771)) (node (lf 102266259734699) (lf 3457393) (lf 102266259734699) (lf 102266259734699)) (node (lf 103916399583387) (lf 1966192) (lf 103916399583387) (lf 103916399583387)) (lf 123709890977949)) (node (node (lf 1302559) (lf 139104597410012) (lf 1302559) (lf 1302559)) (node (lf 96768768688270) (lf 3441023) (lf 96768768688270) (lf 96768768688270)) (lf 139100906021021) (lf 15101264080)) (node (node (lf 6509813777) (lf 3449251) (lf 6509813777) (lf 6509813777)) (node (lf 132504104607913) (lf 113259898847256) (lf 132504104607913) (lf 132504104607913)) (lf 106115490054320) (lf 139104127639725))) (node (node (node (lf 97316511015049) (lf 132507057660081) (lf 97316511015049) (lf 97316511015049)) (node (lf 1376423) (lf 3547567) (lf 1376423) (lf 1376423)) (node (lf 1515577) (lf 105565599039546) (lf 1515577) (lf 1515577)) (lf 1777753)) (node (node (lf 102815008792731) (lf 1007707) (lf 102815008792731) (lf 102815008792731)) (node (lf 7315365933) (lf 3375481) (lf 7315365933) (lf 7315365933)) (node (lf 102816283967642) (lf 128657491050586) (lf 102816283967642) (lf 102816283967642)) (lf 138553297944732)) (node (node (lf 10671571094) (lf 1056863) (lf 10671571094) (lf 10671571094)) (node (lf 62126769446959) (lf 83572547584016) (lf 62126769446959) (lf 62126769446959)) (lf 139101174472877) (lf 925801)) (node (node (lf 6509797401) (lf 3383707) (lf 6509797401) (lf 6509797401)) (node (lf 3959857203) (lf 102265050841116) (lf 3959857203) (lf 3959857203)) (lf 12953518256) (lf 138554573168812)))) (node (node (node (node (lf 1171471) (lf 909419) (lf 1171471) (lf 1171471)) (node (lf 6509764625) (lf 3457327) (lf 6509764625) (lf 6509764625)) (node (lf 1482805) (lf 123155772080156) (lf 1482805) (lf 1482805)) (lf 1695886)) (node (node (lf 1237015) (lf 1666398940121808946) (lf 1237015) (lf 1237015)) (node (lf 15637815465) (lf 3359079) (lf 15637815465) (lf 15637815465)) (node (lf 101716906541208) (lf 1572928) (lf 101716906541208) (lf 101716906541208)) (lf 14765744282)) (node (node (lf 119859250954395) (lf 68727329366077) (lf 119859250954395) (lf 119859250954395)) (node (lf 15906250925) (lf 3187075) (lf 15906250925) (lf 15906250925)) (lf 95509714816837451367415836) (lf 6376087631)) (node (node (lf 2080612369) (lf 1056893) (lf 2080612369) (lf 2080612369)) (node (lf 97318524493969) (lf 123154966773776) (lf 97318524493969) (lf 97318524493969)) (lf 516143) (lf 109412288176132714901618730))) (node (node (node (lf 43432789794823) (lf 909359) (lf 43432789794823) (lf 43432789794823)) (node (lf 1417385) (lf 3391803) (lf 1417385) (lf 1417385)) (node (lf 12685090997) (lf 105563719991326) (lf 12685090997) (lf 12685090997)) (lf 132506252353743)) (node (node (lf 828746454143238280) (lf 1693423836420964408) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 129204361732267) (lf 3375473) (lf 129204361732267) (lf 129204361732267)) (node (lf 94905178124558541550600218) (lf 1785946) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 68725987057755)) (node (node (lf 121508719730837) (lf 139104664527069) (lf 121508719730837) (lf 121508719730837)) (node (lf 91277957943849737030778894) (lf 3359103) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 139101174472891) (lf 6510321753)) (node (node (lf 4362330137) (lf 1056833) (lf 4362330137) (lf 4362330137)) (node (lf 106114751766673) (lf 86871619387416) (lf 106114751766673) (lf 106114751766673)) (lf 4362543153) (lf 1941613))) (node (node (node (lf 113811198713999) (lf 111225898279995991999184944) (lf 113811198713999) (lf 113811198713999)) (node (lf 1368103) (lf 3277117) (lf 1368103) (lf 1368103)) (node (lf 1396149973103820838) (lf 123155906297886) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 131956429430928)) (node (node (lf 50029859676187) (lf 8389615723) (lf 50029859676187) (lf 50029859676187)) (node (lf 128654538801323) (lf 3482023) (lf 128654538801323) (lf 128654538801323)) (node (lf 103366643826858) (lf 2064508) (lf 103366643826858) (lf 103366643826858)) (lf 139103053766813)) (node (node (lf 2080595991) (lf 139104597409980) (lf 2080595991) (lf 2080595991)) (node (lf 96768768655502) (lf 3473791) (lf 96768768655502) (lf 96768768655502)) (lf 106115557138589) (lf 876643)) (node (node (lf 6510092319) (lf 3482023) (lf 6510092319) (lf 6510092319)) (node (lf 132504104607889) (lf 119856968712216) (lf 132504104607889) (lf 132504104607889)) (lf 106115490054320) (lf 139104396091565))) (node (node (node (lf 114908697043081) (lf 132506990739664) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879653543) (lf 3490127) (lf 11879653543) (lf 11879653543)) (node (lf 532537) (lf 1523770) (lf 532537) (lf 532537)) (lf 6510288921)) (node (node (lf 120407194837147) (lf 1007675) (lf 120407194837147) (lf 120407194837147)) (node (lf 11879686315) (lf 3408249) (lf 11879686315) (lf 11879686315)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (lf 138553499295900)) (node (node (lf 10671571086) (lf 1007711) (lf 10671571086) (lf 10671571086)) (node (lf 62125695688721) (lf 86871082516496) (lf 62125695688721) (lf 62125695688721)) (lf 139101174472861) (lf 1908904)) (node (node (lf 4362313745) (lf 3178789) (lf 4362313745) (lf 4362313745)) (node (lf 3959840787) (lf 105563585773596) (lf 3959840787) (lf 3959840787)) (lf 58829979639883) (lf 7584211051)))))
set_option maxRecDepth 65536 in
private def p2001133 : Prog := (q (q (q (q (q (q (q (q (w 0xa6a142c2c30509 0xb0c159429b84f6 0xb4414142b38582 0x9f416782648507) (w 0xb0e16882ce8583 0xaa21a3c02b00c1 0xb0c15e42a984ee 0xb4616882ae8587)) (q (w 0x26c06542cf859e 0xb6616c82648693 0x85a153c2d1054d 0x7c40ee82330566) (w 0x7a2159c20704ce 0x48c04a42d183e6 0xd36015805c8697 0xa7a13ec27d0591))) (q (q (w 0x56404a429f854a 0x5e406280f5069f 0x9d4145435182fa 0x9e613c829284eb) (w 0xa8a147c2cd051d 0x104197427984f2 0x3140b04293863e 0x9921a9c17902fa)) (q (w 0x4941a542d585aa 0x86c13d82b88697 0xa1c15b82d68573 0xd56066828784ca) (w 0x5ea1abc27b0511 0xd6e0ae835981c2 0x2521aec2cd0595 0x8d4125435f81c2)))) (q (q (q (w 0xc64101831286c3 0xd8e0a781388627 0xc9a1b2c043065d 0xa14145436782c6) (w 0xa2e078817a850b 0x96089804f0049 0x86a027c2010669 0x9dc15a421b854e)) (q (w 0x23c049812684ef 0xad60fd8220854f 0xaea1b4c1c50621 0x514113824b04fa) (w 0x51612f825d0202 0x6940d5803f037d 0x5860878160844f 0x4e2125c2bd0465))) (q (q (w 0x45a13ec109021e 0x40405680cf050a 0x2da142c26304c2 0x30609c813d0182) (w 0x413f82c704e5 0x42c0824001811a 0xcc209cc13d0276 0x89c188427386d2)) (q (w 0x7041978331038a 0xd7415841c58662 0x9ee13d8294844f 0xc9a031c02700c5) (w 0x704197427f823e 0x70c19641c18662 0xac60c382958662 0x7b40f481f50169))))) (q (q (q (q (w 0xa5400c81ab0086 0x9cc15881c1038a 0xa1604d82848577 0x412163c06d05cd) (w 0x54e060813b02a6 0xaaa163c2c7062d 0xa4614882ab856e 0x4b204fc09f01a9)) (q (w 0x2b40f242b78202 0x794148812e85cf 0x87610e81f883cb 0x70418f804302a5) (w 0x54e13982bb038a 0x10c06080930209 0x9fa060c0bb016e 0xa140cb811d06a2))) (q (q (w 0x71414a80150306 0x7040608153000e 0x9cc15883330192 0x6418d40c18576) (w 0xcc40e1832d02a7 0x30615882730182 0x77a0cbc1f10499 0x29e10f8223014e)) (q (w 0x6160c880150309 0x60a0e0c019030d 0xae414441c3831e 0x1c04d80cd03ba) (w 0x37c0c181870312 0x70418d81c3066a 0x98412e818505c2 0x1e417240cd84c6)))) (q (q (q (w 0x5ea0e2c2f7060a 0x3e410fc17d021e 0x207cc0910126 0x762000c0fd01fe) (w 0x3f60ee809b0436 0x3fe12981150459 0x86e0a7814d0379 0x3f6130825d01f9)) (q (w 0x88e19781c70659 0x5ec0bc80a3024d 0x9941618230845b 0x68a129c2290463) (w 0xde120817f006e 0x18204fc09f01b1 0xf402f4263802a 0x62e0c5821484e7))) (q (q (w 0x992142c15f02f1 0xb34169428985a6 0x924148c2650596 0xac613d82da852b) (w 0xa32098c2650262 0x46416d828d853a 0x2a40be411984ca 0x74a14ec0f5044a)) (q (w 0xb3c13242b98312 0x85411382488577 0x92615282a2844f 0x4b609682b104c9) (w 0x992046c2810119 0xb5c132428185b6 0x236156808c84cb 0x23c0efc1df0449)))))) (q (q (q (q (q (w 0x29e05381fb018e 0x5ea0fdc2bb0431 0x7c40fd422582b6 0x36c09f817a83f7) (w 0x7b406181fc8547 0x1c0c342a583d2 0x3c40a5817a855b 0x96c08a822a8563)) (q (w 0x3dc0bd411584aa 0xb0e0a7813a8577 0x7b40f480b103f9 0x5e401280308163) (w 0xb2e01f805c804b 0x4da166c00700bd 0x5402f42cf820a 0x2d606180b485a7))) (q (q (w 0xd820fac1f504ad 0x7400142d78452 0x9e613c812e803b 0x95a097c27b025d) (w 0x44412b42db818e 0x65e11b819685cb 0x35217bc0430355 0x27406c435181da)) (q (w 0x4940be409f813e 0x5e21b4c0f306c3 0xdb60ab836b8246 0x5e2112c0ef0449) (w 0x25c06c415782ae 0x7b405a81e881b3 0xdbe0418300816b 0x32a06fc0df01f9)))) (q (q (q (w 0x40408b40cb86ae 0xdc6090811681fb 0x17217fc07d05fd 0x9c40c54373807a) (w 0x9c60b2831e8317 0x7b21bac17b0296 0xdd41a543778166 0xde60b3831a86eb)) (q (w 0xdd4092812306bd 0x2721afc32706f2 0x43c09b43758142 0x28c05080d286f7) (w 0xd7e0b1835e86fb 0x5ea1bdc10906f5 0x35606a837f826a 0xb840b1832701d2))) (q (q (w 0xb821c0c27100be 0xe061c083838026 0x5ec10d819903a1 0xdfc02e80870662) (w 0xd9c17b80d105e6 0xdfe03c83008437 0x17c1798385807a 0xe04138835f0436)) (q (w 0xbcc1c283808437 0x4f21c0c27106be 0x86c1c0827d020a 0x7e209ec37904e2) (w 0x4441bd82570166 0x86e0b483108167 0x384138c1490129 0x5f4070c17901ca))))) (q (q (q (q (w 0xbcc1af8379064e 0x3840ba416382c6 0xde41b3814d027a 0xde41bf838281c3) (w 0x5d602f80e102c6 0x3a41afc07905c1 0xc041b3816306f2 0x1e41c1438181c2)) (q (w 0xd9c180838101aa 0x58c1bc80e102ea 0x386068817a81ab 0x4440b1c1f904ad) (w 0x7e60a7817a82eb 0x2ce0a480b302f1 0xdf206ac0d50435 0x85a05cc08f0172))) (q (q (w 0x53c0bb414983ba 0xbbc044830e82ef 0xbbe04382ee8437 0x5ea187c17f0345) (w 0x1040d4438181d6 0x6400981948353 0xc60118030832b 0x30210ec0c70439)) (q (w 0x80c0c540cd819a 0xb5e13382d68317 0xda0cbc269032d 0x24c0594037838e) (w 0x94e13382528167 0x94a113c269044d 0xb940bc4253846a 0x7660eb81d885cb)))) (q (q (q (w 0x18215cc1ad0571 0x7f40f543858026 0xe1e0bf81e683fb 0x5f2138c14b04e1) (w 0x23414b40e581ca 0xa5e0a6817a811b 0x95a0bac09302e9 0x31c0f543898456)) (q (w 0xa4416b41eb83fa 0x920fec267046a 0x960be81d1014a 0xc12052c1d50181) (w 0x82c0f24035806a 0x7960b28243015a 0x4da01ac03b0069 0x59407e4291829e))) (q (q (w 0xe401d82fa81fb 0x32e065828085af 0xbe2096c1650259 0x5ea17dc31700de) (w 0x4c1a8430581d2 0xe2e077817a86a3 0x7ee134818d03f5 0x68e12282790345)) (q (w 0x85a13cc03d05a5 0x17a10bc22f048e 0x4bc140422f8026 0x91e0c881d4825f) (w 0xade0b2823f056d 0x74a169c04700bd 0x5fc173438d8326 0x51a173c211048a))))))) (q (q (q (q (q (q (w 0x7fc19d408d811a 0x48417841478412 0x26c1aa438f823e 0x8ec19e4355841e) (w 0x404096433d847a 0x89e0f88226825b 0x2521c8c23f0639 0x8ec1a14393817e)) (q (w 0x5660ac836a8687 0xc92096c23f0259 0xe2a192c23f046a 0x1c4178414b8296) (w 0x8fc190438b80ee 0x9041874321847a 0xbbe03a82ee861f 0xbbc16f807105b9))) (q (q (w 0xb7e01e813a85bb 0x92a177c2350685 0xb6c0b1424b8582 0x7d60ae81f482c7) (w 0x7d216dc1dd0495 0x1d417041f58456 0xa2e0ad828a80eb 0x92a14ac1f10529)) (q (w 0xc7c19a81dd02ca 0xd0e01582f28497 0x5d2095c1650255 0x24c0fa4175821e) (w 0x96092802483eb 0x68a0a4c26b0291 0x59c1aa41a382ca 0x4c60b2813086ab)))) (q (q (q (w 0x7ea097c165025d 0x8040a441fb8412 0x71e0e3830e8293 0x2da0fdc23703f5) (w 0x19c18040bf817e 0xcea033c31105c2 0xb6a11bc201041a 0xae410a42db8402)) (q (w 0xd7413b813f032e 0x36c15f82c502f6 0x7740f882b30466 0x56e0ad8358832f) (w 0xc520f8c23f063d 0x86a01ac2d7006a 0xf418042158716 0xe001802e8437))) (q (q (w 0x8ce19380770621 0x9de103820d0671 0xace19380830435 0x72e18881cb0659) (w 0x72618881c9065d 0x72215cc1d30181 0x60c0e542bf834a 0x8a40ee8226858b)) (q (w 0xa9419b83350666 0x97c13081cb031e 0xafc06081b3035a 0x7260e482c50312) (w 0xcda0e5c07b0601 0x65e19a8333032e 0x3040e5c1b50395 0x9740538196844f))))) (q (q (q (q (w 0x3040d9819d04c2 0xa7406881de814f 0x29c15280b503da 0x18402e83270086) (w 0x6cc0908199044e 0x3040d082f30392 0x29605282b90446 0x292053c0cd0391)) (q (w 0x63c19a40a58306 0x37a066c0c1014a 0xb840eb80a50312 0x7240e0831b0666) (w 0x33405280c10322 0x51418040a58446 0x8a40d681d7063e 0x6ac0d28043007e))) (q (q (w 0xcdc05281c90666 0x5ec15381608087 0x6cc0d240cd82fa 0x294060804301bf) (w 0xbcc0e582228087 0x3ac15240a58182 0x29419380cd016a 0x3040218223036a)) (q (w 0x10c0d282228087 0x72417b82228087 0x66a021c0a70086 0x6840e480a58056) (w 0x292021c0430182 0x37c11140a58342 0x10e05380c10086 0x99c1a240a78582)))) (q (q (q (w 0x80c1a040c184d6 0xb1c17c40cd828e 0x1d4198414585ba 0x60e037832682c3) (w 0x10c04d8287019d 0x51c0668338831f 0x51e0348302819b 0x65e10a82fb0655)) (q (w 0x392005c00b05c1 0x3b406b40e5824a 0x726136833081db 0xcaa0a2c3050289) (w 0xbca0e5c30700f6 0xd320efc30100f6 0x6840ea4215807a 0x13602681368447))) (q (q (w 0xbf2113c0690619 0x97618e83230106 0x60207cc0f90459 0x10c12941818086) (w 0x466021811884a7 0xa02118c0430461 0x10c16a425f8086 0x9b6021828884c3)) (q (w 0x992140c04305b1 0x10c09842658086 0x7f602181fc8263 0x7ea0d1c0430345) (w 0x10c06541fb8086 0xa1e02183548197 0x4b2097c043025d 0x10c16d412d8086)))))) (q (q (q (q (q (w 0xa5602182948513 0x4c2021c0430495 0x43c12c424b815a 0xa761bd82ce84b3) (w 0x71a137c26f064d 0x6e40e842a58492 0xae60f48332854f 0xc0215fc07305c1)) (q (w 0x9c201bc333006e 0xaac132427186c2 0xb1610783488583 0x5ec0bc80a30725) (w 0xb1e03483088147 0x4c20f3c2c103cd 0x6dc0d241318202 0x9f405142c18642))) (q (q (w 0x55409d828504fb 0x6e40e9413b807a 0x5560aa82de85ab 0x28a16bc23d065d) (w 0xcc216cc1790212 0x1de193831100ee 0xb5a0f9c1f30571 0x3a40be42b985ee)) (q (w 0xb760c8832c85b7 0xc2216fc26b0669 0x1e418542fb80f2 0x8ee11d833280f3) (w 0xb12167c0a3059d 0x9041c342c582ce 0x63e107818e8607 0x85a134c2690529)))) (q (q (q (w 0x13c021421784d6 0xa5610483028087 0x63a144c26b0511 0x7fc134416782ce) (w 0xd941208332831f 0x79601c81e483ff 0x8b2118c1210461 0x82c125424182be)) (q (w 0x92e16083248417 0x9da134c20d05e9 0xb0602781c305a2 0x31406380930711) (w 0x3160bf81808127 0x31e1808069064d 0xca20c0c1b90601 0xb1c18c4147828e))) (q (q (w 0x4460888258858f 0x96601c8141025d 0xbc217ac08905fd 0x20e17682f90106) (w 0x20e04182f50395 0x90c0e5c1ed0665 0x35418f4243863e 0xac415a42ed82ca)) (q (w 0x9c6138817a856b 0x87c15880a90129 0xb5a054c2b502fa 0x6d40e842b18356) (w 0x95c0f782e6856b 0x68c150813f0556 0x68e056817f038e 0x2b619980ad063d))))) (q (q (q (q (w 0x2520e3c267066d 0x3c40bc81098212 0x304078c26f01ea 0x8b4049834a8183) (w 0x58c086826f02f2 0x9ba049c0c101e2 0x24e04980c182f6 0x9bc0e3814f0205)) (q (w 0xcb2049c0930216 0x75c0f140f18386 0x40e07881c881eb 0x68a07ac2ab01e9) (w 0x2dc148831f0072 0x9bc199832f0602 0x40c0e380930192 0x74c0d6824f0127))) (q (q (w 0x3040fb821d05aa 0x71c06f81c70392 0xb94115410b8392 0x42c0e3826f04ae) (w 0x4360ae834e8217 0x57613781c70216 0x6b40d980ff0125 0x57c0ae808f0392)) (q (w 0x792047c26f038e 0xcbc18f830102fe 0x40c12a81ef0666 0x71c0af814f027e) (w 0x452049c08f04de 0x23c0e3809304a2 0xb7c085808f034a 0x9ac0f98334811f)))) (q (q (q (w 0x23c049c1e1038e 0x3fe07582de811f 0x9bc047831b0182 0x23c07f831a8183) (w 0x43406040ff84de 0x53c05c410384de 0x9bc047831b0182 0x9bc081817d0126)) (q (w 0xc42047c1c701fe 0x2c4199407580ea 0xcc03181188127 0x23c0b281310202) (w 0x2e005832c80c7 0x4618880110659 0x86205cc08f02e1 0x23c12640c1811e))) (q (q (w 0x40e047811881ff 0x97a053c08f014d 0x23c130410b811e 0x456047826c821b) (w 0x99208cc08f0501 0x23c065415d811e 0x58e04782868197 0x4b2097c08f025d)) (q (w 0x23c021412d811e 0x59604781668087 0x79a098c08f0261 0x23c12c4167811e) (w 0x68e047820a82e3 0x33a047c08f0461 0x2b60308007015a 0x2a20e3c1d70529)))))))) (q (q (q (q (q (q (q (w 0x5da054c37701d6 0x2a4161814f04fa 0xb641b140a981d6 0xd0a0bbc2c3029e) (w 0x7261708331010e 0x3140f0c2f7065d 0xcd408c818d053e 0x3341708333065a)) (q (w 0x1c00c80d505de 0x2a41bb805f045e 0xa9408c401982ee 0x2a610482ed0362) (w 0x2ca066c14f059d 0xcdc066814f0702 0xd9410d80330152 0xcb41bb833303fe))) (q (q (w 0xe0a00cc0190382 0x64193809f00fe 0x75c0b3409f8436 0x27c059c0ab0153) (w 0xcb40bf820903fe 0x7041bb833306ca 0x4e204fc01906ce 0x82404f817f0166)) (q (w 0x641b381c1065a 0xddc199401983c2 0xddc11d40198032 0x3d40ae40198032) (w 0x33604482f28167 0x68a07ac1010205 0x77c19341678202 0xcc4035830082ef)))) (q (q (q (w 0xaec0b0406b8622 0xc4403b806b02be 0x1960328300831b 0x26c08d41a385e6) (w 0x5e4085811d051a 0xa4038833f040a 0xc6c0db82d7031a 0x65c0b4815f028a)) (q (w 0xbcc02a81a30372 0xa3404d80fc80ab 0x4ec102831f0216 0xc1415d831b066a) (w 0x4740db815f05ae 0xc6a07ec285027a 0x7b40ba413b82c6 0x1c09d80eb01a2))) (q (q (w 0x4ee11680db05ae 0x4ea030c1c900c1 0x5ec0dc806102be 0x3f414281b702be) (w 0xcc2030c0550622 0x3f617983270112 0x5dc030c1b900c2 0xa3404d83708277)) (q (w 0xb5c1bc831b0216 0x8bc00c8046827b 0xd5c1624047827a 0x42c18d80ab01b6) (w 0x35400c829102f6 0x3ec080831f029e 0xb040d982d7008e 0x11e09d806105e6))))) (q (q (q (q (w 0x11c1af80610601 0x11e02a831105e6 0xcc4030807d0601 0xc02023c2f3008e) (w 0xcc402ac2e10102 0x2060d0819a80c3 0x19c02380a500c1 0x7d40ac809480c3)) (q (w 0x464124803706d2 0x64c16e83350406 0x6cc19782d7035a 0x1a419381690446) (w 0x18402381810622 0x45a030c06b006f 0x4c40b580ab01b2 0xa3c0868275056e))) (q (q (w 0xc9a06ac101022a 0x22c19340d986de 0x45617083310117 0x45e085829b0171) (w 0x69209dc1b50351 0xc9a022c045036a 0x584188413d857e 0x3d612580f4828b)) (q (w 0xdb4072815b0129 0x57e0df81a482b7 0x4a41498239066d 0x5d611a833682d3) (w 0xbca0c6c23f04b9 0x33a0c1c3110306 0xbb405c40cf85da 0x46e176811a8173)))) (q (q (q (w 0x40a0cbc2ed04a5 0xbb4053410385da 0x42e176810a814f 0x462086c2ed0219) (w 0xbb40ae411985da 0x68e17681fc82bb 0x32a0d4c2ed03f5 0xbb414440cb85da)) (q (w 0x63e176818e8367 0x2a2047c2ed011d 0xbb407a40a985da 0x35617680d481eb) (w 0x45a059c2ed0165 0xbb4056411785da 0x31610480c4815b 0x2ca0dfc2b30465))) (q (q (w 0x7bc06040b3840e 0x764154815c8183 0x75e0f580d28393 0x8340ecc1c105c5) (w 0x28409341e1810e 0xc9c074817d043e 0xb6044802d03c2 0x4c06b80e9064d)) (q (w 0x4c04381d88027 0xc441068089005a 0x83c18d401380e2 0xb2009c013005b) (w 0x84419640878382 0x21c134815b0636 0x15602a80750026 0x15602a808b05c1)))))) (q (q (q (q (q (w 0xcd203ac0b50175 0x31c188408781e2 0x3740fc83268117 0x84c11083348143) (w 0x72406180cb03b6 0x2dc05f823b0166 0x26c10780ab0666 0x33419340b38636)) (q (w 0x3fc09f817b016f 0x8d405382c9035e 0x6f41c640bb81b6 0x2ea05fc2f704e6) (w 0xcbc05f8331068e 0x61c008800b05ee 0x8d40b280cb000e 0x26c10782d1066e))) (q (q (w 0x2e0f481ef0636 0xae406580db0141 0x4618d820f0022 0xcc4050c1dd0315) (w 0xb5c14180df055e 0xcb40088165019e 0x7bc18d809b041e 0x2c058833503d2)) (q (w 0x69414980608023 0xb5c11e82b105ee 0x44156812902ca 0x2ac059800b0162) (w 0x28a005c0750636 0x4fc179832706d6 0x2ac097806d00e6 0x46122803b05c2)))) (q (q (q (w 0xcbc0d5804502c1 0x5c0e083110022 0x4618f800b030e 0x1cc1798271064d) (w 0x5c00882e100da 0x704188818701a2 0x152008c00b065a 0xcc40058187002e)) (q (w 0xcb4008804f0386 0xc841bb833c8023 0xf4098831e802f 0x83405582cd0066) (w 0x11600580170022 0x2c02f809f05a5 0xbca022c007008a 0x1ac03b807102b6))) (q (q (w 0x35a027c3110662 0x15607482db06ea 0x18604b827f0235 0xc7a038c1a10061) (w 0xb540e380d50126 0x25410680710042 0x232010c0e301ce 0x77405e82170002)) (q (w 0x45c08d80990292 0x41c010811d0206 0x38c0738335012a 0x18406b80ed01b6) (w 0xc9c0c180c700d2 0xaf4157831100aa 0x9d40ae82ab014e 0x2ac106804f021a))))) (q (q (q (q (w 0x2c00b832f0022 0x3402d805905c2 0x1141888009001e 0xc9a000c0070022) (w 0x154192812f0286 0xc7c02780df066e 0x4ec02a80c6801b 0x1c02c800d009e)) (q (w 0xc4400482e10622 0x44106800b0156 0x7c409840098002 0x83405581ab0066) (w 0xbdc006c31f0022 0x60008009001f 0x7340d5804102bd 0x6940db806a8013))) (q (q (w 0x3400781cd0012 0x31c18280668013 0xcc409d81ab026a 0x3400783110012) (w 0x83405440098016 0x4400b817f0156 0xcbc00583770666 0xec098400d8012)) (q (w 0x8bc002400f8622 0x282002c1bb00a6 0xb440f4833503de 0x4ac180813f000a) (w 0x4c408080330072 0x9ec05382af039a 0x71c19980af0216 0xc7c007815d0556)))) (q (q (q (w 0xcbc0058017001a 0x2ac008820d0012 0xb840428342800b 0xc44117805d0043) (w 0x50c09780330076 0x64c0214039841a 0x74c170816b033a 0xec039812f03a2)) (q (w 0xee193831f0622 0xb4413f819500c5 0xb540c480c50666 0xe419b81b90076) (w 0xa7c19381710602 0xe618f820d0232 0x4ac02f813f01c1 0x2ac09881010066))) (q (q (w 0xc7c106810b04f6 0x14198800d0072 0x4004832f002e 0x3c055800b0022) (w 0xcbc00b800d063e 0x2c008820d0012 0x44412040018156 0x23a002c047050a)) (q (w 0x5d419b819f0452 0x1f41808013000a 0x3616d831a8013 0xbca007c12901e9) (w 0x4619880098012 0x8fc0b380b50665 0x4e01980c9063e 0x8fc08081210205))))))) (q (q (q (q (q (q (w 0x5418f832d0422 0x4c02e805f004e 0x2c09c401385e6 0x6c40d140158192) (w 0xcb41088137027e 0xcbc1488337030a 0x86c064800b05ee 0x3cc084400b802a)) (q (w 0x2c099817b02f2 0x44009814b002a 0x4e17d82e88017 0xbcc00ac37f05c1) (w 0x48407a40178016 0xe618f819b004e 0x1401dc197066d 0xbcc01c819d0242))) (q (q (w 0x5e1078017000b 0xc02020c07905d5 0x4fc0e281a30362 0x53c0208013040a) (w 0x5c06480f9029a 0x17a009c2f30016 0xf400a401b8036 0xbcc00981c30036)) (q (w 0x5c17b800b0192 0x9dc081400b8022 0x7b4013823f0202 0x52008c0010336) (w 0x7b41c28277000a 0x48400880010332 0x70400c831f05e6 0x49a002c00b0636)))) (q (q (q (w 0xc14087800106fa 0x1b4170400b85b6 0xbcc00580118622 0x83c007400b800a) (w 0x4c14b83228027 0xc5c014817d023a 0xc6c002800905e6 0x81404340098016)) (q (w 0xa4090800f0422 0x2414b8311063e 0x2c18d800505e6 0x55c1bd831e8013) (w 0xa40908205001e 0xc4419a80950002 0x2407b80f301de 0x2c18d800505e6))) (q (q (w 0x2403283108013 0x14008800505e6 0xa2c19a400585e6 0x941998095031e) (w 0xdb4114823903da 0x6d419b832f0002 0x6840e881ad0372 0x72a004c00500ce)) (q (w 0xcd40008229031e 0x6b401b8175066e 0x240ea819303a2 0x252005c0050342) (w 0x3e1b6822506d2 0x2600280090016 0x1aa005c00f0009 0x240a2800b0012))))) (q (q (q (q (w 0x58c151812c8013 0xa4418f8243041e 0x1c18d8001020a 0x5641a68033068e) (w 0x252005c0050012 0x564005835b01ca 0x12c001400b800a 0x74017400382f2)) (q (w 0xd1c10f81790226 0x48c04880090056 0xc1a9400f800a 0xc6c006801901ca) (w 0xac0be80db02c6 0x5d41a68347000e 0x6740e883308007 0x68c0cb81ad039e))) (q (q (w 0x5cc069831b041e 0x36000811d027e 0xcb419a81a90665 0x54c075838303ae) (w 0x5ec06d81630636 0x1c0008337001a 0x5d41a38125013a 0x24005800f0006)) (q (w 0x1603b8003800a 0x1bc17981a10569 0x1400183270622 0x69a004c0030116) (w 0x1740158177036a 0xe14016400b8006 0x1ec09682e10686 0xc7c180814100fe)))) (q (q (q (w 0x2c019803f064e 0xd0c165400b8006 0xc19883270112 0xcc2006c0090016) (w 0x2c001800d01b2 0xac05b40098012 0x3e131800d8006 0xd5c0f6809b0159)) (q (w 0xcb410880010216 0x3400783850636 0xc08a400d8662 0xd0c040400d801a) (w 0xc9c170808505e6 0x46006800f8006 0x84411b83510635 0x65c009c32d0002))) (q (q (w 0x1ec18082d5066e 0x7540ce8327071e 0x61405282f30006 0x5dc0098038802b) (w 0x4e0c882f30006 0x67419a838f0365 0x29400a81930026 0x36008800d0006)) (q (w 0xbf2008c0350259 0x80c0a34013844e 0x50418040158626 0xb1c00980150022) (w 0x340048003064e 0x60412d40098326 0x4fc0248143066e 0xc7c0c4816d0182)))))) (q (q (q (q (w 0x3d402b83108023 0x47c05c401582de 0xabc008812d002a 0x3418f80a70532) (w 0x64c19a8003064e 0x64c00483350402 0x4609e83108013 0x1dc001800d0012)) (q (w 0x12004c003001a 0x6440084015801a 0x340018009002a 0x3400181828013) (w 0x540048222802b 0x26006800300ee 0x632005c00b05ad 0x2c00480030496))) (q (q (w 0x4c1c8400b8012 0x24005824b047e 0x54402840098006 0x7c0ea400b8046) (w 0x414e400d8342 0x140d0800d0062 0x40a006c00902a2 0x91c09b827701f6)) (q (w 0x66c0f6827f004e 0x3400581690002 0x2400182a702a2 0xc04580050342) (w 0x4e402680c68017 0x7441888001020a 0x140d080090006 0x60c00180110016)))) (q (q (q (w 0x2e00780058006 0x58a006c0a50009 0xcd400c831b01ba 0x340ef8273000e) (w 0x140048003064e 0x340ef815502ea 0x1400183270002 0xe3c01d40018012)) (q (w 0x7540ef81b9033a 0x8440c9800d071a 0xc193832d0016 0x2400280190636) (w 0x9e401040018002 0x14000832706e6 0x77a000c0030012 0xc1938001001a))) (q (w 0xcc40df805c8003 0x1400180830056 0x3f2003c0010012 0x140008007042a) (w 0x30012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2001133 : (runProg 5 (evenMask 217) (s2001133,get4 s2001133 0) p2001133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h43 h95 h97 h111 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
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
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R u97 (R Z4037 u91 91) 97)
  have u51 := (R (R u97 Z4092 97) u115 115)
  have u57 := (R (R u97 Z4098 97) u121 121)
  have u60 := (R (R u97 Z4100 97) u124 124)
  have good : Claims4 f s2001133 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 (R u51 Z2811 51) 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u16 Z792 16),Z3493,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u97 Z3948 97),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z1982⟩,⟨⟨Z398,(R (R Z2907 u119 119) u128 128),Z398,Z398⟩,⟨(R u82 Z998 82),Z3738,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u60 (R u27 Z1404 27) 60),Z4055,(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩,(R u107 Z2256 107)⟩,⟨⟨Z654,(R u63 Z3138 63),Z654,Z654⟩,⟨(R u82 Z1107 82),Z3860,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1503,Z4158,Z1503,Z1503⟩,(R u63 Z2385 63)⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u63 Z3244 63),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1210,(R u97 Z3905 97),Z1210,Z1210⟩,Z1551,Z2700⟩⟩,⟨⟨⟨Z309,(R u63 Z2820 63),Z309,Z309⟩,⟨(R u16 Z796 16),Z3543,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u82 Z1316 82),Z3957,(R u82 Z1316 82),(R u82 Z1316 82)⟩,Z2011⟩,⟨⟨(R u27 Z518 27),(R u60 (R u57 Z2966 57) 60),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u82 Z1011 82),Z3789,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1447,Z4067,Z1447,Z1447⟩,(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,⟨⟨Z671,Z3198,Z671,Z671⟩,⟨Z1129,Z3873,Z1129,Z1129⟩,Z1527,(R u63 Z2398 63)⟩,⟨⟨(R u16 Z780 16),(R u63 Z3266 63),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1216,Z3914,Z1216,Z1216⟩,(R u63 (R u27 Z1572 27) 63),(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨Z320,(R u63 Z2826 63),Z320,Z320⟩,⟨(R u82 Z907 82),Z3594,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1329 82),(R u97 Z3968 97),(R u82 Z1329 82),(R u82 Z1329 82)⟩,Z2046⟩,⟨⟨(R Z617 u80 80),(R u60 (R Z3094 u59 59) 60),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1058,Z3827,Z1058,Z1058⟩,⟨Z1473,(R u97 Z4086 97),Z1473,Z1473⟩,Z2339⟩,⟨⟨(R Z718 u80 80),Z3221,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1158,Z3881,Z1158,Z1158⟩,Z1532,(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,⟨⟨(R u16 Z784 16),(R u63 Z3272 63),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1223,Z3925,Z1223,Z1223⟩,Z1628,Z2755⟩⟩,⟨⟨⟨Z346,Z2883,Z346,Z346⟩,⟨(R u51 (R u27 Z926 27) 51),Z3614,(R u51 (R u27 Z926 27) 51),(R u51 (R u27 Z926 27) 51)⟩,⟨(R (R u27 Z1364 27) u59 59),Z3977,(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,(R u123 (R u107 Z2206 107) 123)⟩,⟨⟨Z628,(R u63 Z3127 63),Z628,Z628⟩,⟨(R (R Z1074 u69 69) u81 81),Z3832,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4109,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2371⟩,⟨⟨(R u16 Z726 16),(R (R Z3226 u125 125) u128 128),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3885,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z1539,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R u16 Z788 16),Z3337,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1231,Z3931,Z1231,Z1231⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2802 u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u63 Z2814 63),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u16 Z793 16),Z3536,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u121 121),Z3949,(R (R (R Z1283 u81 81) u91 91) u121 121),(R (R (R Z1283 u81 81) u91 91) u121 121)⟩,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119)⟩,⟨⟨Z497,(R (R Z2909 u119 119) u128 128),Z497,Z497⟩,⟨(R u82 Z1007 82),Z3739,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1432,Z4056,Z1432,Z1432⟩,Z2300⟩,⟨⟨Z660,(R u63 Z3139 63),Z660,Z660⟩,⟨(R u82 Z1109 82),Z3861,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1504,Z4161,Z1504,Z1504⟩,(R u63 Z2390 63)⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R u63 Z3246 63),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1211,Z3906,Z1211,Z1211⟩,(R u63 (R u27 Z1560 27) 63),Z2722⟩⟩,⟨⟨⟨Z310,(R u63 Z2821 63),Z310,Z310⟩,⟨(R u16 Z797 16),Z3575,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u82 Z1319 82),Z3960,(R u82 Z1319 82),(R u82 Z1319 82)⟩,Z2019⟩,⟨⟨(R u107 Z545 107),(R (R (R (R Z3015 u106 106) u114 114) u121 121) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1023,Z3806,Z1023,Z1023⟩,⟨Z1469,Z4070,Z1469,Z1469⟩,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125)⟩,⟨⟨Z703,Z3200,Z703,Z703⟩,⟨Z1151,Z3874,Z1151,Z1151⟩,Z1528,(R u63 Z2402 63)⟩,⟨⟨(R u16 Z781 16),(R u63 (R u60 Z3269 60) 63),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1217,Z3917,Z1217,Z1217⟩,(R u16 Z1618 16),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨Z334,Z2872,Z334,Z334⟩,⟨(R u82 Z910 82),Z3595,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1331 82),Z3969,(R u82 Z1331 82),(R u82 Z1331 82)⟩,Z2057⟩,⟨⟨Z618,(R u60 (R Z3096 u59 59) 60),Z618,Z618⟩,⟨Z1064,Z3828,Z1064,Z1064⟩,⟨Z1479,(R u97 Z4094 97),Z1479,Z1479⟩,Z2358⟩,⟨⟨(R Z721 u80 80),Z3222,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3882,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,Z1533,(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,⟨⟨(R u16 Z785 16),Z3317,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1225,(R u97 Z3927 97),Z1225,Z1225⟩,Z1643,Z2781⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z2884,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u51 (R u27 Z935 27) 51),Z3619,(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,⟨(R (R u27 Z1366 27) u59 59),(R u97 Z4021 97),(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩,(R (R u107 (R (R Z2218 u99 99) u105 105) 107) u111 111)⟩,⟨⟨Z634,(R u63 (R u57 Z3135 57) 63),Z634,Z634⟩,⟨(R (R Z1075 u69 69) u81 81),Z3833,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R Z1497 u95 95) u125 125),Z4110,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R Z2376 u102 102) u106 106)⟩,⟨⟨(R u16 Z729 16),(R (R Z3227 u125 125) u128 128),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1182,Z3886,Z1182,Z1182⟩,Z1540,Z2647⟩,⟨⟨(R u16 Z789 16),Z3339,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1235,Z3940,Z1235,Z1235⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2804 u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R u63 Z2815 63),(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨(R u16 Z794 16),Z3539,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R (R (R (R Z1285 u73 73) u81 81) u91 91) u121 121),Z3951,(R (R (R (R Z1285 u73 73) u81 81) u91 91) u121 121),(R (R (R (R Z1285 u73 73) u81 81) u91 91) u121 121)⟩,(R (R (R Z2006 u99 99) u101 101) u111 111)⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R Z2910 u119 119) u128 128),(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨(R u82 Z1008 82),Z3763,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1437,Z4064,Z1437,Z1437⟩,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125)⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u63 Z3140 63),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z1113 82),Z3862,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1510,Z4164,Z1510,Z1510⟩,(R u63 Z2392 63)⟩,⟨⟨(R u16 Z778 16),(R u63 (R Z3247 u59 59) 63),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1213,Z3908,Z1213,Z1213⟩,(R u63 (R u27 Z1566 27) 63),Z2724⟩⟩,⟨⟨⟨Z315,(R u63 (R u51 Z2823 51) 63),Z315,Z315⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3579,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1323 82),Z3965,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z2021⟩,⟨⟨Z565,(R (R (R Z3017 u106 106) u114 114) u124 124),Z565,Z565⟩,⟨Z1038,Z3823,Z1038,Z1038⟩,⟨Z1470,(R u97 Z4080 97),Z1470,Z1470⟩,Z2329⟩,⟨⟨Z707,Z3201,Z707,Z707⟩,⟨Z1154,Z3875,Z1154,Z1154⟩,Z1529,Z2435⟩,⟨⟨(R u16 Z782 16),(R u63 (R u60 Z3270 60) 63),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1218,Z3918,Z1218,Z1218⟩,(R u16 Z1620 16),(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨Z335,Z2880,Z335,Z335⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3596,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1332 82),Z3971,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R (R Z2060 u100 100) u102 102)⟩,⟨⟨Z621,(R u63 (R u57 Z3125 57) 63),Z621,Z621⟩,⟨(R (R Z1070 u69 69) u81 81),Z3829,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1481,(R u97 Z4096 97),Z1481,Z1481⟩,Z2359⟩,⟨⟨Z724,(R (R Z3224 u125 125) u128 128),Z724,Z724⟩,⟨(R (R Z1179 u95 95) u119 119),Z3883,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,Z1536,(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨⟨(R u16 Z786 16),Z3333,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1226,Z3928,Z1226,Z1226⟩,(R (R Z1653 u80 80) u95 95),Z2788⟩⟩,⟨⟨⟨Z385,Z2901,Z385,Z385⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u91 91) u115 115),Z3620,(R (R (R (R Z967 u67 67) u81 81) u91 91) u115 115),(R (R (R (R Z967 u67 67) u81 81) u91 91) u115 115)⟩,⟨Z1394,Z4050,Z1394,Z1394⟩,Z2223⟩,⟨⟨Z647,(R u63 (R u57 Z3136 57) 63),Z647,Z647⟩,⟨(R u18 Z1094 18),Z3858,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4128,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R Z2380 u102 102) u106 106)⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u63 Z3235 63),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1191,Z3895,Z1191,Z1191⟩,Z1541,(R u60 (R u51 Z2652 51) 60)⟩,⟨⟨(R u16 Z790 16),Z3341,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1236 27),Z3945,(R u27 Z1236 27),(R u27 Z1236 27)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2805 u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨Z300,(R u63 (R u51 Z2817 51) 63),Z300,Z300⟩,⟨(R u16 Z795 16),Z3540,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1288,Z3952,Z1288,Z1288⟩,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119)⟩,⟨⟨Z512,(R (R u57 Z2934 57) u59 59),Z512,Z512⟩,⟨(R u82 Z1009 82),Z3784,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1444 u91 91) u124 124),(R u97 Z4066 97),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R (R (R Z2324 u101 101) u105 105) u111 111)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3195,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u82 Z1115 82),Z3866,(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z1525,(R u63 Z2396 63)⟩,⟨⟨(R u16 Z779 16),(R u63 (R u60 Z3265 60) 63),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1214,Z3909,Z1214,Z1214⟩,(R u63 (R u27 Z1571 27) 63),Z2726⟩⟩,⟨⟨⟨Z318,(R u63 (R u51 Z2824 51) 63),Z318,Z318⟩,⟨(R u82 Z906 82),Z3591,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1325 82),Z3966,(R u82 Z1325 82),(R u82 Z1325 82)⟩,Z2045⟩,⟨⟨(R Z612 u80 80),(R u60 (R Z3093 u59 59) 60),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1053,Z3826,Z1053,Z1053⟩,⟨Z1471,(R u97 Z4084 97),Z1471,Z1471⟩,Z2332⟩,⟨⟨Z716,Z3220,Z716,Z716⟩,⟨Z1155,Z3880,Z1155,Z1155⟩,Z1530,(R u16 Z2448 16)⟩,⟨⟨(R u16 Z783 16),(R u63 (R u60 Z3271 60) 63),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1222,Z3919,Z1222,Z1222⟩,(R u16 Z1623 16),Z2753⟩⟩,⟨⟨⟨Z336,Z2881,Z336,Z336⟩,⟨Z917,Z3602,Z917,Z917⟩,⟨(R (R u27 Z1363 27) u59 59),Z3972,(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,(R (R Z2063 u100 100) u102 102)⟩,⟨⟨Z622,(R u63 Z3126 63),Z622,Z622⟩,⟨(R (R Z1072 u69 69) u81 81),Z3830,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u97 Z4102 97),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2365⟩,⟨⟨(R u16 Z725 16),(R (R Z3225 u125 125) u128 128),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3884,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z1538,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u16 Z787 16),Z3335,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1228,Z3930,Z1228,Z1228⟩,(R (R Z1654 u95 95) u128 128),Z2794⟩⟩,⟨⟨⟨Z392,(R (R Z2906 u119 119) u128 128),Z392,Z392⟩,⟨(R u82 Z997 82),Z3686,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u60 (R u27 Z1401 27) 60),(R u97 Z4052 97),(R u60 (R u27 Z1401 27) 60),(R u60 (R u27 Z1401 27) 60)⟩,(R u60 Z2242 60)⟩,⟨⟨Z648,(R u63 (R u57 Z3137 57) 63),Z648,Z648⟩,⟨(R u82 Z1103 82),Z3859,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1500,Z4137,Z1500,Z1500⟩,(R (R Z2381 u102 102) u106 106)⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u63 Z3239 63),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1192,Z3897,Z1192,Z1192⟩,Z1542,(R (R (R (R Z2697 u100 100) u114 114) u115 115) u124 124)⟩,⟨⟨(R u16 Z791 16),Z3488,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u27 Z1247 27),Z3946,(R u27 Z1247 27),(R u27 Z1247 27)⟩,Z1866,(R u63 Z2808 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2001133 ok2001133)
