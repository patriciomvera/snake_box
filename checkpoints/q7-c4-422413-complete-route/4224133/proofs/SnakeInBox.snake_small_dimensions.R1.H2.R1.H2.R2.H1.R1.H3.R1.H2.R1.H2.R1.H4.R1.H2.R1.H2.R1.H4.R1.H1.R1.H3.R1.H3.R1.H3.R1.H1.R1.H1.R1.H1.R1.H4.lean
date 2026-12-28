import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2014693 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1490998) (lf 90119) (lf 90119)) (lf 1368103) (lf 113813078204559) (lf 1135043461982617780)) (node (lf 43432789811215) (lf 91277957943850287122169870) (lf 16443482325) (lf 3449251)) (node (lf 954862087519273109) (lf 16711590041) (lf 121510733455517) (lf 3490127)) (node (lf 102814874558603) (lf 127007486173319) (lf 1117020816129196200) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 126457662455886) (lf 13355786375) (lf 13355786375)) (lf 1035927981531652230) (lf 7583965201) (lf 16712114409)) (node (lf 113810124955787) (lf 11879702701) (lf 118211661586583) (lf 3408159)) (node (lf 47832446984199) (lf 846779546229620890) (lf 6376087583) (lf 3408225)) (node (lf 85837127663781805736280076) (lf 14564335817) (lf 7584211047) (lf 100065759117336))) (node (node (node (lf 2885787659) (lf 133055537627226) (lf 2885787659) (lf 2885787659)) (lf 1342097980676988938) (lf 63228026200147) (lf 14020102025498287898684)) (node (lf 7674566190327676371080) (lf 32439284424723) (lf 136903762043093) (lf 3522863)) (node (lf 7896026202252887867526) (lf 16980091037) (lf 61029942616103) (lf 3244397)) (node (lf 88521357615247) (lf 119860593516682) (lf 132506990739632) (lf 117658213859356))) (node (node (node (lf 7453250302387237781643) (lf 138554706460786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686315) (lf 1089990970819895442) (lf 14093888997944969642046)) (node (lf 12013723795) (lf 1499191) (lf 121510733373595) (lf 3178821)) (node (lf 32437673631771) (lf 1745097) (lf 62129454243881) (lf 3424633)) (node (lf 88521357631641) (lf 14832738445) (lf 2007157) (lf 131951999451166)))) (node (node (node (node (lf 1204363) (lf 138550679928886) (lf 1204363) (lf 1204363)) (lf 10847144907794660253702) (lf 114363102445710) (lf 8121147447)) (node (lf 43432789794823) (lf 97318524510351) (lf 1761367) (lf 3383707)) (node (lf 47830433718291) (lf 16711491737) (lf 139103053717661) (lf 3424599)) (node (lf 102815008776331) (lf 1035945575462789254) (lf 68727060930605) (lf 113259361976336))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 132505178595529) (lf 2072819)) (node (lf 113811198697607) (lf 132503030849705) (lf 118211594469526) (lf 3522847)) (node (lf 87421443301511) (lf 68723570860077) (lf 6241787937) (lf 3514795)) (node (lf 8117288054694580748428) (lf 14564270217) (lf 7449927727) (lf 119856968712216))) (node (node (node (lf 2885902347) (lf 131956831289446) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 63228026183699) (lf 16980484285)) (node (lf 7674638256168252833928) (lf 102816485367955) (lf 136903762043033) (lf 3408183)) (node (lf 84628054144109948558278664) (lf 4228341807) (lf 128108608643271) (lf 3375473)) (node (lf 87971601793166) (lf 6241787981) (lf 1990771) (lf 131951865233436))) (node (node (lf 86321394720907) (lf 12685025453) (lf 7852433491) (lf 8658034801)) (node (lf 14161436819) (lf 93696104730988573316399126) (lf 990912328639266970) (lf 3293509)) (node (lf 50031738724379) (lf 47834058006599) (lf 66528037642281) (lf 3187075)) (node (lf 10805829785) (lf 44535523139655) (lf 68727329415221) (lf 100067235512366)))) (node (node (node (node (lf 1543626759) (lf 126456320278586) (lf 1543626759) (lf 1543626759)) (lf 127005875314855) (lf 5436465225) (lf 7986798679)) (node (lf 113809185431691) (lf 96768768688294) (lf 65426781003799) (lf 3277077)) (node (lf 30238247673863) (lf 11584834534455804051482) (lf 1135028616763703452) (lf 3391835)) (node (lf 120409073868939) (lf 7047094345) (lf 139104396091597) (lf 1179664))) (node (node (node (lf 13745036271623) (lf 1753174) (lf 13745036271623) (lf 13745036271623)) (lf 1450153) (lf 132505178546321) (lf 1990843)) (node (lf 7600842263877932630150) (lf 16174686381) (lf 5973401625) (lf 3326245)) (node (lf 100615985488019) (lf 12685107381) (lf 12987084340327048937504) (lf 3342691)) (node (lf 8117414157133615890572) (lf 50033081278475) (lf 62129722695729) (lf 133051108442136))) (node (node (node (lf 11476770955) (lf 1966192) (lf 11476770955) (lf 11476770955)) (lf 102266259726474) (lf 133605361361107) (lf 1056863)) (node (lf 3422724115) (lf 1089971177462849682) (lf 1794139) (lf 3522871)) (node (lf 10268893333) (lf 4228243487) (lf 127558852821190) (lf 3391859)) (node (lf 18144022470681) (lf 7315496973) (lf 16443662563) (lf 95668115193886))) (node (node (lf 112711552966797) (lf 15906349229) (lf 7852433429) (lf 3187075)) (node (lf 29139004497941) (lf 100617260679318) (lf 8389369947) (lf 3342663)) (node (lf 50029859659787) (lf 12027736546106405347334) (lf 136905372803303) (lf 3416479)) (node (lf 10805813393) (lf 61028197556239) (lf 13724918087124272185396) (lf 1425454)))) (node (node (node (node (lf 4765048839) (lf 136351925076026) (lf 4765048839) (lf 4765048839)) (lf 127005875298439) (lf 7583965261) (lf 113643749955258445950943320)) (node (lf 96217938927759) (lf 1450033) (lf 103367511432038389123694614) (lf 3522841)) (node (lf 47830836371475) (lf 102816351084699) (lf 778319) (lf 3539291)) (node (lf 8043618172539877081226) (lf 14027399367) (lf 138554573168844) (lf 138548129792016))) (node (node (node (lf 110512261177481) (lf 138552827412566) (lf 110512261177481) (lf 110512261177481)) (lf 15637749897) (lf 1080978823360086160) (lf 68727329366109)) (node (lf 88520417992845) (lf 8855234388183685070992) (lf 5973385241) (lf 3326251)) (node (lf 118208171532423) (lf 12685058205) (lf 23757471843) (lf 3506535)) (node (lf 86441664369572614550798350) (lf 113813212455051) (lf 132507057856721) (lf 95667980976156))) (node (node (node (lf 13624270987) (lf 133057014022256) (lf 13624270987) (lf 13624270987)) (lf 7315234859) (lf 133605092909203) (lf 974911)) (node (lf 10134659219) (lf 1482931) (lf 12765570287955624935450) (lf 3506491)) (node (lf 14563877013) (lf 12617908384) (lf 127008761233574) (lf 3342709)) (node (lf 18143888220177) (lf 14832771277) (lf 16309313715) (lf 117658348077086))) (node (node (lf 1171471) (lf 26941189349415) (lf 14295916693) (lf 3285391)) (node (lf 99516339658901) (lf 1499289) (lf 8389369933) (lf 3342667)) (node (lf 102815008792731) (lf 127008023060679) (lf 136904835915945) (lf 3441023)) (node (lf 1417385) (lf 100949364644900102929432590) (lf 136905641320629) (lf 113261912113206))))) (node (node (node (node (node (lf 141838208024582) (lf 131953610063926) (lf 141838208024582) (lf 141838208024582)) (lf 30239724216359) (lf 114363102478534) (lf 8121147507)) (node (lf 43433863553039) (lf 91277957943850287122137102) (lf 14832803989) (lf 3482023)) (node (lf 1237015) (lf 1384601) (lf 139103053766861) (lf 3244369)) (node (lf 120407060603019) (lf 127008023044231) (lf 1117024664621220008) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 1687630) (lf 10134610055) (lf 10134610055)) (lf 7046766631) (lf 101553901283135817486237712) (lf 16712114393)) (node (lf 113811198697611) (lf 97318524526737) (lf 118761685926086) (lf 3440927)) (node (lf 87421443301523) (lf 1548349) (lf 6376054815) (lf 3440993)) (node (lf 85837127663781805736230924) (lf 15638077641) (lf 7584211023) (lf 102264782405656))) (node (node (node (lf 1812062219) (lf 136354072559706) (lf 1812062219) (lf 1812062219)) (lf 102816082665643) (lf 50033483997203) (lf 16980549869)) (node (lf 7674638247921714299016) (lf 63225878470707) (lf 119311441764505) (lf 3162419)) (node (lf 7896026205551422750854) (lf 139100905906333) (lf 57731273252903) (lf 3309933)) (node (lf 88521357582479) (lf 1679437) (lf 132506990543024) (lf 119857237147676))) (node (node (node (lf 15944059559947) (lf 138555109113976) (lf 15944059559947) (lf 15944059559947)) (lf 12684992683) (lf 1089990970954113170) (lf 8658067577)) (node (lf 14161207443) (lf 11437512784544503578662) (lf 14698569931) (lf 3195205)) (node (lf 50029859676187) (lf 1745101) (lf 66527500755017) (lf 3449251)) (node (lf 88521357631633) (lf 15906480269) (lf 68727597867123) (lf 133051511095326)))) (node (node (node (node (lf 9799024774) (lf 113262180548666) (lf 9799024774) (lf 9799024774)) (lf 10847144912192706764806) (lf 113813011087502) (lf 7986896999)) (node (lf 43433863667727) (lf 97318524477583) (lf 65426915254355) (lf 3244301)) (node (lf 17044108140551) (lf 1116992775226982552) (lf 139103053652125) (lf 3490135)) (node (lf 120407194820747) (lf 5436416071) (lf 68726792233005) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 138552290541646) (lf 13355901063) (lf 13355901063)) (lf 1384615) (lf 114912858284177) (lf 2072795)) (node (lf 113811198828687) (lf 11879702673) (lf 1777753) (lf 3178789)) (node (lf 118208171548823) (lf 68723570860061) (lf 12987084340327049003088) (lf 3539297)) (node (lf 8117414157133615939732) (lf 15638012041) (lf 7449731119) (lf 126454038577176))) (node (node (node (lf 5033385995) (lf 133056342933606) (lf 5033385995) (lf 5033385995)) (lf 102266259734699) (lf 120410953392339) (lf 1139544861982818492)) (node (lf 1204243) (lf 102816619585683) (lf 1117012018962530456) (lf 3424567)) (node (lf 10330573015638421454868) (lf 4228341791) (lf 128108608643239) (lf 3457393)) (node (lf 87971601760398) (lf 7315529805) (lf 64329148424243) (lf 133051376877596))) (node (node (lf 95117487743115) (lf 11879686285) (lf 6241853525) (lf 1056889)) (node (lf 7748434236364146507923) (lf 12282388647) (lf 1810525) (lf 3342661)) (node (lf 32437673615379) (lf 56630687948871) (lf 62129453998121) (lf 3219847)) (node (lf 10805829777) (lf 61028331806795) (lf 68727597867093) (lf 113261375242286)))) (node (node (node (node (lf 2617368583) (lf 1523770) (lf 2617368583) (lf 2617368583)) (lf 100617059360903) (lf 7583965263) (lf 7986798647)) (node (lf 87420906365063) (lf 96768768688270) (lf 103367511432038939215151174) (lf 3375385)) (node (lf 47830433718279) (lf 11584834534455803985946) (lf 1135028616763637916) (lf 3440987)) (node (lf 8043618172539944263826) (lf 5436416009) (lf 139104396091565) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 131955757547606) (lf 22541666230281) (lf 22541666230281)) (lf 15637815465) (lf 1080978823360118984) (lf 1794235)) (node (lf 1187857) (lf 11879653521) (lf 66526426882121) (lf 3162407)) (node (lf 118208171532435) (lf 12685107373) (lf 12987084340326780502048) (lf 3359079)) (node (lf 1302559) (lf 1486230763086635018) (lf 111225898279995991999184976) (lf 136349643374616))) (node (node (node (lf 13624254603) (lf 1982578) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 133604958691475) (lf 1056831)) (node (lf 1812127763) (lf 1089973376486105234) (lf 51133398278171) (lf 3359035)) (node (lf 10805780631) (lf 1548465) (lf 127558852821158) (lf 3506547)) (node (lf 2214846493) (lf 14027432139) (lf 16443662547) (lf 100066161770526))) (node (node (lf 918820095555379338) (lf 15906218125) (lf 14564368595) (lf 3195139)) (node (lf 46731190542357) (lf 1499317) (lf 6241869853) (lf 3424585)) (node (lf 50031738740763) (lf 12027736550504451858438) (lf 132506789404873) (lf 3359103)) (node (lf 10805780625) (lf 61028197523471) (lf 13724936101522781667380) (lf 131953073193006)))) (node (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (lf 819750800968704134) (lf 5436448785) (lf 13872528070710259515496)) (node (lf 113810124972175) (lf 26941189333009) (lf 119311441748167) (lf 3490077)) (node (lf 30238650327047) (lf 12550824107) (lf 778271) (lf 3244381)) (node (lf 1286173) (lf 14564270279) (lf 138554573168812) (lf 85772107743256))) (node (node (node (lf 900812294652502150) (lf 126458467762266) (lf 900812294652502150) (lf 900812294652502150)) (lf 1400875) (lf 1080978823225868432) (lf 68727329235005)) (node (lf 114909770817679) (lf 1466419) (lf 8120901705) (lf 3359023)) (node (lf 118209782210711) (lf 16980091061) (lf 1884387) (lf 3178857)) (node (lf 86441664369572614550765582) (lf 120410416439435) (lf 132507057856689) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 136355548954736) (lf 11476885643) (lf 11476885643)) (lf 7315267629) (lf 1089990970954121427) (lf 909407)) (node (lf 12013707411) (lf 1548469) (lf 12765570287405265141786) (lf 3522875)) (node (lf 14563942553) (lf 630857) (lf 1908841) (lf 3252619)) (node (lf 2214830105) (lf 15906513101) (lf 16309182643) (lf 119857371365406))) (node (node (lf 43431850270731) (lf 25841409253391) (lf 14832836821) (lf 3293443)) (node (lf 117108525703317) (lf 2039991) (lf 8389369885) (lf 3359055)) (node (lf 120407194837147) (lf 118210990497927) (lf 136905372803273) (lf 3473791)) (node (lf 1482921) (lf 100949364644899552838074382) (lf 1135043461982863540) (lf 117659958689846))))) (node (node (node (node (node (lf 1138823) (lf 133053121708086) (lf 1138823) (lf 1138823)) (lf 30239724199943) (lf 936862535504150670) (lf 8121147495)) (node (lf 43432789794827) (lf 91277957943849737030778894) (lf 16443416725) (lf 3514795)) (node (lf 17044108140563) (lf 2039977) (lf 121510733389981) (lf 3359063)) (node (lf 102815008776339) (lf 963883583378350214) (lf 1941613) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (lf 7046832169) (lf 132505178595533) (lf 16712016089)) (node (lf 96217938911367) (lf 132503030849709) (lf 118761685926038) (lf 3473695)) (node (lf 100615582834835) (lf 33539064504349) (lf 6375989279) (lf 3473761)) (node (lf 103914386186381) (lf 14027399305) (lf 7584210991) (lf 113259898847256))) (node (node (node (lf 2885804043) (lf 138553095848026) (lf 2885804043) (lf 2885804043)) (lf 96218878664843) (lf 63228026216531) (lf 16980549853)) (node (lf 7674638256168252850316) (lf 63225610002451) (lf 136903762043081) (lf 3309875)) (node (lf 1253401) (lf 9298010295745849426076) (lf 108203214782563847118569510) (lf 3342701)) (node (lf 720663361889681550) (lf 5436448843) (lf 132506722107568) (lf 126454307012636))) (node (node (lf 42333143965709) (lf 11611234445) (lf 5973385299) (lf 8658067569)) (node (lf 12013756563) (lf 11437512784544503578646) (lf 120410684874907) (lf 3227973)) (node (lf 50029725442067) (lf 14228750536) (lf 66527500754985) (lf 3506553)) (node (lf 10805829789) (lf 8707854109071898132620) (lf 66528306159701) (lf 136350046027806)))) (node (node (node (node (lf 1006706695) (lf 117660227125306) (lf 1006706695) (lf 1006706695)) (lf 100617059377319) (lf 1712209) (lf 7986896983)) (node (lf 87420906365067) (lf 96218744414351) (lf 48934106587159) (lf 3522833)) (node (lf 30238650343447) (lf 1531963) (lf 1135028616763703500) (lf 3539287)) (node (lf 120409073901723) (lf 7047028807) (lf 1639371844329504812) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 119861129461846) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 132505178595473) (lf 2072763)) (node (lf 6420178585566483398790) (lf 16174686383) (lf 66526426882133) (lf 3195173)) (node (lf 118207768879239) (lf 68723570810909) (lf 12986931216839938277408) (lf 3162467)) (node (lf 8117414157133615939724) (lf 1663051) (lf 13503521126143398363182) (lf 1245208))) (node (node (node (lf 9597722763) (lf 136354877866086) (lf 9597722763) (lf 9597722763)) (lf 95669055742090) (lf 133605092925651) (lf 1056887)) (node (lf 1543675923) (lf 133602945163411) (lf 1117012018962432152) (lf 3473719)) (node (lf 10330573015638421454856) (lf 4228309039) (lf 128108608413863) (lf 3482023)) (node (lf 87421510402190) (lf 5436448781) (lf 13651122103080490516530) (lf 136349911810076))) (node (node (lf 95118293049483) (lf 15906250925) (lf 7852499029) (lf 1056881)) (node (lf 1220629) (lf 12282388631) (lf 6241869909) (lf 3162439)) (node (lf 50029859659795) (lf 47834057990151) (lf 13282160193960348811304) (lf 3375485)) (node (lf 88521223381137) (lf 61028331806791) (lf 68727597867061) (lf 119858445107246)))) (node (node (node (node (lf 4764852231) (lf 131953878499386) (lf 4764852231) (lf 4764852231)) (lf 127005875364007) (lf 5436465169) (lf 7986667575)) (node (lf 96216999387271) (lf 96768768655502) (lf 103367511432038939215151126) (lf 3424537)) (node (lf 47832447000599) (lf 11584834533905444192282) (lf 778331) (lf 3473755)) (node (lf 8043618172539944263818) (lf 7047028745) (lf 132507057627309) (lf 133050571571216))) (node (node (node (lf 40133852274697) (lf 133055269191766) (lf 40133852274697) (lf 40133852274697)) (lf 1384585) (lf 941365585509941392) (lf 138554707230906)) (node (lf 26939175837705) (lf 16174686377) (lf 66526426882073) (lf 3211559)) (node (lf 118209782145171) (lf 12685107357) (lf 12987084339227268874272) (lf 3424615)) (node (lf 17044242358287) (lf 1486237360156401674) (lf 111225898279995991998988336) (lf 138548666662936))) (node (node (node (lf 10403045515) (lf 2031736) (lf 10403045515) (lf 10403045515)) (lf 4094009387) (lf 133605361377491) (lf 974959)) (node (lf 3422773267) (lf 1482805) (lf 12765570287955625001034) (lf 3391803)) (node (lf 10268893321) (lf 1548449) (lf 1044962122311188646) (lf 3539315)) (node (lf 2214846489) (lf 14832738507) (lf 134706483716307) (lf 102265185058846))) (node (node (lf 918828891648401546) (lf 8707709976289488486540) (lf 14832804051) (lf 3219847)) (node (lf 10182981059645553156114) (lf 16711606453) (lf 68725718605853) (lf 3162443)) (node (lf 87421711769747) (lf 118211393167559) (lf 132506789404841) (lf 3383707)) (node (lf 725166411895472272) (lf 100949364644900102929465414) (lf 139104933028083) (lf 136351119769646)))) (node (node (node (node (lf 10134560903) (lf 117661569302606) (lf 10134560903) (lf 10134560903)) (lf 1035923583082487942) (lf 7583965257) (lf 13872528070710259515480)) (node (lf 113811198713999) (lf 62125695688721) (lf 119311441748119) (lf 3522845)) (node (lf 47830836371463) (lf 12550824091) (lf 6376087639) (lf 3318163)) (node (lf 33537051025429) (lf 15638012103) (lf 131957301805228) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 1785946) (lf 1138699) (lf 1138699)) (lf 32438747504683) (lf 1728595) (lf 14020102025498824900700)) (node (lf 114910844690577) (lf 32439284441139) (lf 5973286937) (lf 3440943)) (node (lf 118209782145159) (lf 12684992669) (lf 1982691) (lf 3211625)) (node (lf 86441664369572064459407374) (lf 113263389532298) (lf 132506789224625) (lf 102265050841116))) (node (node (node (lf 13624369291) (lf 138554572243056) (lf 13624369291) (lf 13624369291)) (lf 7315365933) (lf 981902380739747986) (lf 909375)) (node (lf 14161191059) (lf 1482901) (lf 14832853203) (lf 3350935)) (node (lf 14563877001) (lf 178126521466952) (lf 66528037642343) (lf 3375481)) (node (lf 2214830097) (lf 14027432077) (lf 133605898215603) (lf 126454441230366))) (node (node (lf 43431850270727) (lf 61026049777679) (lf 16443449557) (lf 3326211)) (node (lf 810733705035423890) (lf 1482905) (lf 105181121517887267174711324) (lf 3440975)) (node (lf 102814874558611) (lf 127008023109831) (lf 136905372803241) (lf 3506559)) (node (lf 1482925) (lf 114912858300615) (lf 1117027414004367540) (lf 119858981978166))))) (node (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 114363102478478) (lf 8121147479)) (node (lf 25840603750407) (lf 97318524510375) (lf 9003002018649834406036) (lf 3547567)) (node (lf 30238247673875) (lf 2039961) (lf 139103053766813) (lf 3408215)) (node (lf 120407194820755) (lf 1035941177416278150) (lf 68727060930637) (lf 102264245534736))) (node (node (node (lf 13355835527) (lf 133054732320846) (lf 13355835527) (lf 13355835527)) (lf 7046766601) (lf 114912858316945) (lf 136905574121688)) (node (lf 113810124955783) (lf 11879702697) (lf 118761685827734) (lf 3490079)) (node (lf 118207768879251) (lf 33539064438813) (lf 6241853521) (lf 3490145)) (node (lf 6936696433977169445004) (lf 15638143177) (lf 7449927759) (lf 117657945423896))) (node (node (node (lf 5033287691) (lf 1884262) (lf 5033287691) (lf 5033287691)) (lf 102815948431499) (lf 50033618214931) (lf 16980484317)) (node (lf 7674638256168252850312) (lf 11289920815357093109778) (lf 119311441666201) (lf 3359031)) (node (lf 48930482233367) (lf 4228341815) (lf 108203214782563297027211302) (lf 3162479)) (node (lf 87971601793174) (lf 7315497035) (lf 1085497268139327664) (lf 1277980))) (node (node (lf 9887797121270329483274) (lf 15906218155) (lf 6241820755) (lf 1056893)) (node (lf 14161240211) (lf 11437512784544503480342) (lf 14698569883) (lf 3260741)) (node (lf 50029725442059) (lf 1630279) (lf 66528037642313) (lf 3539321)) (node (lf 88521357598865) (lf 1695823) (lf 66528306159669) (lf 138549069316126)))) (node (node (node (node (lf 2617319431) (lf 119859250413626) (lf 2617319431) (lf 2617319431)) (lf 127005338443943) (lf 5436465229) (lf 7986896951)) (node (lf 96216999387275) (lf 792729753094504590) (lf 65426915254295) (lf 3178773)) (node (lf 47830836387863) (lf 11584834534455804051498) (lf 995415378645057692) (lf 3359067)) (node (lf 120409073868947) (lf 5973352521) (lf 1639378441399271468) (lf 126453501706256))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 15637749927) (lf 132505178579089) (lf 1990875)) (node (lf 7600770206283894702214) (lf 11879686289) (lf 8120901719) (lf 3309861)) (node (lf 118209782161559) (lf 68723570745373) (lf 12987084340327049003040) (lf 3309923)) (node (lf 8117414155484147122316) (lf 50033081294923) (lf 1974385) (lf 131951596797976))) (node (node (node (lf 10403029131) (lf 138553901154406) (lf 10403029131) (lf 10403029131)) (lf 102266125508746) (lf 118211795902611) (lf 1056879)) (node (lf 1812111379) (lf 837769598330101906) (lf 1117012018828214424) (lf 3506487)) (node (lf 10330573015638421438472) (lf 4228309023) (lf 127008828350631) (lf 3506545)) (node (lf 1318945) (lf 7315628109) (lf 13651122102529593851954) (lf 138548935098396))) (node (node (lf 95118293082253) (lf 12684992653) (lf 6241820693) (lf 3162371)) (node (lf 15944596496403) (lf 12282290327) (lf 6241869901) (lf 3211591)) (node (lf 32437673615371) (lf 56630151012359) (lf 13282196222757367775272) (lf 3391869)) (node (lf 10805813401) (lf 61028331806735) (lf 68727329169461) (lf 126455514972206)))) (node (node (node (node (lf 4764917767) (lf 133053390143546) (lf 4764917767) (lf 4764917767)) (lf 127005338427527) (lf 62127843434513) (lf 2039929)) (node (lf 113809185431687) (lf 96218677297294) (lf 103367511432038939215052822) (lf 3490073)) (node (lf 30238650327059) (lf 12685107371) (lf 778327) (lf 3490139)) (node (lf 8043618171440365453450) (lf 99135754527527676485877768) (lf 139104127393965) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 136353804124246) (lf 110511187435657) (lf 110511187435657)) (lf 1908905) (lf 1080978823360118928) (lf 2072701)) (node (lf 82209907429036952849072136) (lf 16174686353) (lf 8120901717) (lf 3309867)) (node (lf 100615985488007) (lf 16980091067) (lf 23757373539) (lf 3457383)) (node (lf 86441664369572614550798358) (lf 120410416455883) (lf 111225898279995991730552880) (lf 86871887822876))) (node (node (node (lf 11476787339) (lf 2064508) (lf 11476787339) (lf 11476787339)) (lf 3020251149) (lf 120410953375891) (lf 974943)) (node (lf 5570256915) (lf 7852171315) (lf 12765570287955625000986) (lf 3440955)) (node (lf 14563877015) (lf 1450145) (lf 127558852591782) (lf 3309941)) (node (lf 2214846481) (lf 15906480331) (lf 16309313747) (lf 113260301500446))) (node (node (lf 918828892453707914) (lf 1433647) (lf 16443416787) (lf 3227907)) (node (lf 117108525670547) (lf 1499305) (lf 8389369941) (lf 3293515)) (node (lf 87421711769739) (lf 127007486189767) (lf 136904835915977) (lf 3408255)) (node (lf 160532187676712) (lf 100949364644900102929465358) (lf 136905641320661) (lf 102266795671606)))) (node (node (node (node (lf 11208302727) (lf 119860592590926) (lf 11208302727) (lf 11208302727)) (lf 1035927981128999046) (lf 5436416017) (lf 13872528070710259417176)) (node (lf 96217938911371) (lf 62125695639569) (lf 119311441649815) (lf 3359007)) (node (lf 47832447049751) (lf 12550758555) (lf 6376087631) (lf 3375457)) (node (lf 85837127663781805736280084) (lf 13490512009) (lf 138554371571884) (lf 95667712540696))) (node (node (node (lf 1006739467) (lf 131956025983066) (lf 1006739467) (lf 1006739467)) (lf 32438747488267) (lf 50033618231379) (lf 14020102025498824769596)) (node (lf 6493974569610265067656) (lf 63225878454323) (lf 8120901657) (lf 3457327)) (node (lf 6715326495144419672198) (lf 16980091053) (lf 1892455) (lf 3309929)) (node (lf 88521357615255) (lf 119860459298954) (lf 132506990739664) (lf 113260167282716))) (node (node (node (lf 13624500363) (lf 136355683172466) (lf 13624500363) (lf 13624500363)) (lf 7315234829) (lf 1089988771796639890) (lf 778303)) (node (lf 10403111059) (lf 2007221) (lf 121510733439131) (lf 3547567)) (node (lf 1269787) (lf 1679561) (lf 62129454243913) (lf 3408249)) (node (lf 2214797329) (lf 15906611405) (lf 1099011914909499570) (lf 1294366))) (node (node (lf 25840603766799) (lf 91277957880799342247591950) (lf 14564368533) (lf 3350935)) (node (lf 954862087250813074) (lf 2039989) (lf 139103053766869) (lf 3457359)) (node (lf 120407060603027) (lf 118211393151111) (lf 1080992019110232232) (lf 3539327)) (node (lf 12081004712) (lf 114912858267791) (lf 1135041812513849524) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21962d085a31041 0x101a433c3a106c9 0xe642034869881a 0x16943f7486b8816) (w 0x16a43f947ef9092 0xa023f7c7ef0b42 0x1dd4399486d80fe 0x21be3ba869e8e67)) (q (w 0x1eba438c4bf0f55 0x2132439c85b097e 0x1d8c3b0487190e2 0x21de1d084ce90eb) (w 0x1aea43cc4c706c9 0x1d8c39146bb8eea 0x14cc43ec76110f7 0x1862440c61d10ff))) (q (q (w 0x1c7a30cc55d0c0a 0x22160dd888390de 0x221e34487730cc1 0x1c7a444c7750eb9) (w 0x1dd43b9488b8eea 0x1984447c71f111b 0x1d72449c5331123 0x1dd436948958e66)) (q (w 0x1e3a44bc71f0da7 0x1cda44cc8490842 0x22343ae489b8d06 0x222644486c6911b) (w 0x102244ec22f0b05 0xf4c433489f8046 0xd92451c4091143 0xd92213c4270856)))) (q (q (q (w 0x1a1c354442b8772 0x1b943ad8740914b 0x1f222c7c35d0b1e 0x19823a0c83f09e6) (w 0x1a1c3bf48a78efa 0x1022354c6a90cc2 0x77c29948a986ce 0x4b425348ab8842)) (q (w 0x1814303882e825b 0x21343088836915b 0x5cc0dc48ad915a 0x181c30a8806915f) (w 0x20dc30487fa9163 0x228c20548b19162 0x181430487fe9147 0x201c309884c9167))) (q (q (w 0x1da436148b39166 0x22d609d81cc8d87 0x22de1ce854d0b01 0x170245cc2df0c01) (w 0xea45dc5c507b6 0xe8425348bd803e 0x10941b248bf8732 0x6ea460c399070e)) (q (w 0x230e1a781d5021a 0x14b2462c2d9059d 0x1a7e34f86890e3e 0xd72463c2150aa5) (w 0x7fa33cc6790dce 0x1dc439046e785fa 0x4ac0e548c98ede 0x233605581c89197))))) (q (q (q (q (w 0x1bfa467c7290e4d 0x1ca438046ff8e9a 0x234619d81fe8e03 0x14c2365c6810d95) (w 0xd1c3ea48d39106 0x235e3ba870e91ab 0x1dc436a48d98e3e 0x14c246dc6a10dab)) (q (w 0x1a2638786890e3e 0x1ac41ae867f0dd5 0x23761be84028e1f 0xd623bcc7790cc1) (w 0xc0c37348df84da 0x21e6261887891c3 0xeca471c2150521 0xd7437086710dea))) (q (q (w 0x1fb4055881e8deb 0x239e34186be91cb 0x2074474c0a10015 0x48c09585190a2e) (w 0x23ae0f481c9038e 0x64e0ca80090325 0x61c0cac18b0015 0x23be3ba86c691db)) (q (w 0xb9c478c6850d9d 0x1d8c38448f38d4e 0x125c47bc6a311eb 0x1c163ba870491f3) (w 0x23ee41c860710c5 0x1dea47ec6cb0d45 0xa0c33086bf0e9a 0x1b0634386c08d7f)))) (q (q (q (w 0xd623a6c2450525 0x240619f88ff8542 0x201a281c50306c9 0x1c7a481c7fb095e) (w 0x1dc43b749058e0a 0x1a9e34286a6920f 0x1a1634287270a61 0x624484c0a10391)) (q (w 0x243615081fe9217 0x2a487c0ab0525 0x1b841ae49118312 0x245618181fe9227) (w 0x245e40686071031 0x24663ec86070fc9 0x246e2d285a90ad9 0x19fe0fb867f0d61))) (q (q (w 0x71a358c09f0391 0x247e0c2891d8246 0x1d8434087230a69 0x248e153890c9243) (w 0x1d8434087230a61 0x1d8619881fe8d03 0x19d633a86ad03ed 0x2a356c4a10815)) (q (w 0x1c7a492c189030a 0x73235dc2830d76 0x24a60c48927813e 0x1b22495c0ab0399) (w 0xeec005492d8daa 0x24c60c381c6925f 0x14c2499c1870015 0x1dd437d49358a2e)))))) (q (q (q (q (q (w 0xfe43bac71f0df7 0x24e63b88710926f 0x17d4313493b8e0e 0x24f615883588beb) (w 0x164056493f867e 0x6ea056c4090806 0x111441d494191f2 0x15742a249439096)) (q (w 0x20742d3882e928b 0x252628d87de928f 0x28c4a5c2490525 0x253e46085c4929b) (w 0x25462858343035d 0xd9446085950b7d 0x130c22784a492a7 0x17041d1858092ab))) (q (q (w 0x168442849578b86 0x834153829492b3 0x1844305883492b7 0x1f740b087c492bb) (w 0x1ca43be495f9022 0x1aa635481ba8efb 0x25861d083a70b89 0x102c1d083d30875)) (q (w 0x1a0c3a549638812 0x21442d287f08e97 0xd841b1843a92cb 0x25a62f1861c92cf) (w 0xc2a4b5c3810811 0x167a4b6c1f903fa 0x25be2e285c107b6 0x1dc43644971846e)))) (q (q (q (w 0x25ce05388e88d93 0x187a4bac2db0689 0x145c41849778eba 0x25ee28c882292f3) (w 0x4e44bec1330015 0x26062e1885092ff 0x20c24c1c35f0b3d 0x4e40ca49858272)) (q (w 0x261e3b4866e832b 0x26260fb80030d56 0x1e1a4c5c5e50c39 0x263640587d50136) (w 0x1f924c7c4bf0c39 0x1dc43a849918bc6 0x26464c887e68ea3 0x19be338866f0005))) (q (q (w 0x14d2338c3990711 0xac2044993897e 0x265e2f185cc932b 0x222617388890c3d) (w 0x102c338c671080d 0xa54130824e9333 0x145441e499b852e 0x267e2148364933b)) (q (w 0x263a343c6870db5 0x73236dc4bf1242 0x29c0e549218206 0x268e27d863c9343) (w 0x187a341c6830d99 0x14d629a89a590fa 0xb8a4d3c55d0c3d 0x13fc281492d925a))))) (q (q (q (q (w 0x140e23e85fc89ff 0xa4a4d4c37f0015 0xa4a4d5c26304d2 0x1a0c39b49ad8452) (w 0x1cde23b845e8d07 0x14d6210855d0a69 0x210a4d7c5e31055 0x29400549339266)) (q (w 0xb7423f81009363 0x1d8c39a49b381d6 0x26d61be840a8e6b 0x26de014802d0951) (w 0x101a4dcc47b06c9 0xdd420149bb8156 0x170c1198580937b 0xdfc25449bf8b7e))) (q (q (w 0x1b2636487109383 0x17fa4e1c47506c9 0x13a24e2c62705be 0x1a0c17346ad8d5a) (w 0x8dc2bf46838a8a 0x9c446f49c78c4e 0x2726055840a91bf 0xbc44e5c22b0439)) (q (w 0x273e16d8358939b 0xd7400189870dc1 0x3bc01a80310dc3 0x7640a5814d01e6) (w 0xaf4160898883b3 0x1b419e81a68583 0xd64118830a930f 0x274e04681c893a3)))) (q (q (q (w 0x7da4eac33d0361 0xe41b2470f8e1e 0x14441b185128073 0x144e21085328a23) (w 0x12923a7c7290e9d 0x21e409649d788aa 0x276611b8626825b 0x276e254839b0949)) (q (w 0x6dc4eec8830a5d 0x263e304898e93bf 0x2786291810f036d 0x1a824f1c2f31245) (w 0x223430e46a18ee2 0x180c2f1888d8cc2 0x2246448852e93cb 0x13544f3c9390eed))) (q (q (w 0x145433384f10cc2 0x27ae019814c93d3 0xb0c26b86c905c9 0x1b82364c347088a) (w 0x155a4f6c3af0762 0x6ea4f7c3a30732 0x167a4f8c2e511fa 0x127c24349f387be)) (q (w 0xad42e049f58942 0xfdc3ba852a93ef 0xea4fcc5a30826 0x8d4010c021073e) (w 0x27ee2b885c4873f 0x27f624b89050a65 0x27fe0b9834b036d 0x27fc350c6a10e21))))))) (q (q (q (q (q (q (w 0x1b82388c17309b2 0x27ca500c447087e 0x280e2e285bf04da 0x83c005824503fd) (w 0x16541b24a05842e 0x28264b085c1140f 0x6e4505c8830a65 0x6da506c081082a)) (q (w 0x187a507c34b02c2 0x284e25f8a1190fe 0x6c01d4a158aba 0x12a200dc0c9018a) (w 0x26b414b4a1786fa 0x102401280ac935b 0x17402a84069433 0x135c46c852e9437))) (q (q (w 0x19f436e86f8943b 0x72a50fc0030766 0x1d3c3934a2183ce 0x1d3e0bd81c88e4f) (w 0x288e299877507e9 0xb94478c8f10e15 0x289e47e82e4944b 0x1c26384887b0a5d)) (q (w 0x6da43dca0b036d 0x23e61a7811f11f2 0x1c2a514c4bf0a5d 0x125c3bec6610efa) (w 0x28b63bb86609457 0x2242517c4fb1121 0x1dc43bb4a3189e2 0x18f43b7c6610ede)))) (q (q (q (w 0x1bae375835c8ee3 0x2fa3bbc34f0fd1 0x222c36347e982aa 0x28ce2dc86268d8f) (w 0x1dce3b9888b0a55 0x28aa385c7290e15 0x1dfa445c11f069e 0x198418a8a2b8d0e)) (q (w 0x28de44181b6946b 0x1dfc368c6df0da1 0x129251cc66105ca 0x100a51dc4a30056) (w 0xba251ec407004e 0xe1c2514a3f8da2 0x220c0dc4a419476 0x6da521c5311107))) (q (q (w 0x1c743ab4a45823e 0x17ce1ae85f30dd2 0x1d5e39188f50929 0xd72108c2110aa5) (w 0xb41c246e58dca 0x1562523c5510aa6 0x22742ac43818702 0x15c4313489d8aa2)) (q (w 0x292e0b984d89493 0x293624b89050a55 0x128c254812f099d 0x1ba6374835c825f) (w 0x163a527c5210cc1 0x1dcc330425b84b6 0x1dce49b85328b1f 0x198238bc7290e2d))))) (q (q (q (q (w 0x47c1724a2b9456 0x28ae515831094a3 0x14c23bbc7770fa1 0x1f462788a4f111e) (w 0x223e33089e709ad 0x6e24f3c37d0945 0xd9c1fc4a4f8102 0x8b611688bc94a7)) (q (w 0x230a30cc6690c31 0x49c4aa48bd8a36 0x254603889509187 0x27fa4aac66b131d) (w 0x19b4455498f8a42 0x262e301898a9157 0x2912289c66d0a25 0x19b44fc49ff869e))) (q (q (w 0x1b6e33586da93f3 0x27f24f8c34f13e1 0x146451149fd8a2e 0x28362928a0c9447) (w 0x2932518c5151461 0x146c43d4a458a2e 0x287628a8a1c90f7 0x1b22445c6151115)) (q (w 0x146c3e846c98c1a 0x28563358a148fa3 0x14d6302866d0a69 0xa33dc67b0005) (w 0x19cc001467d8cfa 0xe33b80028ce7 0x7da33bc6ab03ed 0x1b8c1ae41f78d5e)))) (q (q (q (w 0xe5e379839686bb 0x19822d6c7470b59 0x1dec33046ab8efe 0x1a563b186948cc3) (w 0x1a5a1cbc763072d 0x1ca434d46978e52 0x1a3636f868c8d37 0x1a7234cc6df0d31)) (q (w 0x1da4396469d8dbe 0x1b7e3b486ec8d5f 0x16b2359c7690d65 0x1dac33945ad8ed2) (w 0xd763b5835c8ce7 0x1b92001c75b0005 0x1c7437b46e38eb6 0x19ee38e867a8dcb))) (q (q (w 0x1ae2374c71d0dd1 0x1b7433e46b98dba 0x1b7611788b68cfb 0x27e2376c52313fd) (w 0x148438846f38a32 0x1b6e30486da8def 0x28c2388c1d71419 0x148c445471d8cce)) (q (w 0x1b2628e86c88e53 0x2852396c6670fa1 0x6d41fd47478c0a 0x23d437f84db0932) (w 0x28b43bc86611272 0x7e42c085c4836b 0x1d6e4df859f04da 0x170a3b1c2ed1189)))))) (q (q (q (q (q (w 0x1dae1ab876987be 0x158e2b185650e1d 0x159600380e31399 0x1bb2362c67b0d89) (w 0x16444df477b82c6 0x1f4602c83be8eff 0x167a445c4090806 0x22de2df85c504da)) (q (w 0x6a24fcc5f71491 0x27fe0bb81c9009a 0x1172506c33d06b1 0xac40ff4a1581c6) (w 0x293600381969463 0x280a52ac16313c1 0x4f40054a578ae2 0xe0c2544a59826a))) (q (q (w 0x229c35381b694b7 0x1f41b783f894bb 0x1db431f436f8b4e 0x298618281fe94bf) (w 0x1a8426b4a6385fe 0x299e098800a94cb 0x45424a4a69826e 0x29b6012800a94d7)) (q (w 0x29be2c686e90e85 0x24c0e54a7184ba 0x125c03c88a894e7 0x29d651e800a9153) (w 0xad453bc33903fd 0x161c3874a798562 0xccc1ac4a7b8b12 0x10f42524a7d8562)))) (q (q (q (w 0x58c27a84d694ff 0x1596074856489eb 0x12a2540c29906b1 0x1bbc1b94a83804e) (w 0x156c100855286e7 0x168c209858e950b 0x2a1e09584a48b1f 0x2a26284850b06c9)) (q (w 0x1182545c603114d 0x2a3625384a301c6 0x2a3e1bc85730aa1 0x1542548c2b706b1) (w 0xe8c2e04a9386f2 0xadc2e24a958b86 0x11c008867c952f 0x22da1fac3f907ea))) (q (q (w 0xef254cc35f0ae6 0x38c0054a9b87ae 0x2a7e15981fe953b 0x13f6371871b09f9) (w 0x96a38dc13d14b5 0x15742d985b7079e 0xf3e1b384a684b7 0x18fc52dc8c90a5d)) (q (w 0x2a8e011800a9543 0x2a962ac839d0aa5 0x129a3abc7570a5d 0x234c0db4aa78706) (w 0x2aae1b385509553 0x27b2556c5850b8d 0xdac2494aaf823a 0xd841cc8a8c9563))))) (q (q (q (q (w 0xd841bc8a8c9567 0x29fe0818a7e956b 0xd92532ca65036d 0x2a9a280c5050a02) (w 0x1a1445345058272 0x232646486408d0b 0x2ade27d832b0a62 0x154c2a8802d0435)) (q (w 0xbc416c82d29573 0x2af609b82191577 0x734253807914a5 0x228623988a0957f) (w 0x131626284c106c9 0x2a9a2bbc5771525 0x12044e24a93827a 0x11ec1ec88669583))) (q (q (w 0x75408789fc90cf 0x1be633e86f89587 0x17fa562c2cb05e1 0x13620fdc57f03f6) (w 0x17122bfc52f11b2 0x11145584ac7881a 0x169c3be8ab18c16 0x10342e1477d8c1a)) (q (w 0x2a661d08a989593 0x6da565c33f03fd 0x9ac0d84acd821a 0xed637c83b4959f) (w 0x72237cc06f017d 0x1542568c09b03c6 0xd6c1b84ad386fa 0x34c33e8a1f0de2)))) (q (q (q (w 0x135426b80170096 0x156200bc4950926 0x227c25340d38a7a 0x12c4535435b86fe) (w 0x10840ee85308de3 0x287e39385b4913f 0x101a00bc445002d 0x4d450b4a6b80ae)) (q (w 0x2b5e2f1863e95ab 0x234243ec87d0a5d 0xd8428748d1867e 0x2b6e2e582e495b3) (w 0x86a56ec11f0375 0x1c5c26c4adf804a 0x4d42524ae1914e 0xf5c2df4ae388b2))) (q (q (w 0x267e212899e95cb 0xd94214857b116d 0x26f621489bc95cf 0x1292574c2b503fd) (w 0x1f442044aeb88b2 0x7223e8c37d11ba 0x2bbe2058aed80ba 0x267a578c11f131d)) (q (w 0xdd44454af3889a 0x2bde138835895eb 0xd62572cae5116d 0xe7445b4af983ca) (w 0x10a41af862f1116 0x2bf61ea89c295f7 0x5a57fc367092d 0x14bc38f870511ae)))))))) (q (q (q (q (q (q (q (w 0x259444840178c1a 0x2c0e15786e69603 0x2c162d987270a65 0x2b4a583c4af0a65) (w 0x10042744b098ae2 0x11cc2304b0b8952 0x129c07189e6961b 0x37c50b4b0f86fa)) (q (w 0xf4c1df4b1181ce 0x15441d3889c9627 0x1d4e3858752962b 0x86a58bc0310291) (w 0x1c9c2db4b198452 0x2c6e21085130e4f 0x125258ec33d03fd 0x4c40e34b1f888a))) (q (q (w 0x135449d84989643 0x2c8e46c852c9277 0x2ba2592c10d13e1 0x1a1c1894ae98562) (w 0x1b2608a86c8964f 0x1562594c59314c5 0x18bc4e24b2b9432 0x13ec464852e965b)) (q (w 0x108450f85129193 0x2cbe27d8aa0943f 0x2cc627d81dd1541 0x29ea599c09b0395) (w 0x2a59ac5ed0bd6 0x194c4b44b378052 0x2ce639188750cb2 0x196432985690c3d)))) (q (q (q (w 0x2cf60b484d69677 0x1dde0f482f90eed 0x22ca59fc0291539 0x14aa5a0c8b106fa) (w 0x294c2534937926e 0x2d0e155829494a7 0x102a5a2c32b0c81 0x2d1e4e0837f09ca)) (q (w 0x2d262b3856914f5 0x2d2e0b5816f0cf9 0x2c625a6c60b110d 0x287258cc0250516) (w 0x5cc3884b4f89e6 0xa4a388c65d0c9e 0x18bc29e4b51854a 0x2d562b8855116a7))) (q (q (w 0xa5a5abc0a30815 0xa424d6c9ad043e 0x43c4a04b59849e 0x2d6e05584089283) (w 0x28525aec02b0711 0x236426a4a1588e6 0xd842664b5f8a5e 0xe5c39144cb8996)) (q (w 0xd601a81df0a66 0x28321cbc33d14ed 0x22542a244cd855e 0xeac00d48958c3e) (w 0x87a00dc0c90472 0x9c2534239845e 0xccc3b043ab8396 0x28363068b1e8ec3))))) (q (q (q (q (w 0x29de0b185210371 0x1eda58fc4770bf9 0x2b043134b6183ba 0x27140fd89c69583) (w 0x10a6214840283f7 0x2d8e2518b3f094d 0x15642ad82011111 0x38455148898aa2)) (q (w 0x7e4152895696cb 0x171445d843496cf 0x4cc0c381cc96d3 0x2c3658684a696d7) (w 0x266a5b6c0e10015 0x93a5b7c0050052 0x266c4d6821f03f2 0x2dce4d6805b16e3))) (q (q (w 0x2724589cb130811 0x2dde17d84ce96eb 0x7fa5bcc15b06c6 0x22842534b7b84ce) (w 0x6540e448a18812 0x4cc49841958396 0x2df61cd83869263 0x13a25bfc4a9094a)) (q (w 0x10ec22f8b8187b2 0x2f42a985bd12ce 0x85431782950a7a 0x27244dd83990712) (w 0x4c409b800b0776 0x2ac0e681c90276 0x10ea5c1c94912f6 0x128427483d9055a)))) (q (q (q (w 0x72414a80bd12f2 0x26ec1cc80ab039a 0x25244bd83bb1392 0x2e1e115821e970b) (w 0xeec4e48b8986fa 0x2e2c47581409717 0x2ac0e68009170a 0x23ae5c1894912f6)) (q (w 0x23ac4bc8b6b0015 0x26144a4897b0156 0x25240558517039a 0x13944e448eb92f6) (w 0x2dbc4bc837f1382 0x6340c581870016 0x25244bd80ab11d6 0x26160ad8b7691d7))) (q (q (w 0xdd45b88b79077d 0xdf402f89ac96d7 0x20f25b7c409080e 0x2bba475c51511d6) (w 0x8bc10d4aef8142 0x210a10dc5510ab2 0x11cc2534b718aba 0xc425bbc37f1382)) (q (w 0x25cc4bd492d925a 0x2e0e09981c696f3 0x15625c2c3a70aad 0x62c0e44b8b86fa) (w 0x2e3e1be821a971b 0x26744bc893112e5 0x24c40ca897b1292 0x6564a4899d12f2)))))) (q (q (q (q (q (w 0x26724bcc9cb1575 0x12a25c8c94911da 0x2d1c4ce4b93961a 0x6544a481bf1722) (w 0x2e460f58790968f 0xdd45cac3d90875 0x17325cbc40b080e 0xb0c17145cd8ea2)) (q (w 0x2e6e49789b49733 0x285a5cbc1eb172d 0x22861be89b51142 0x2e76239849b1145) (w 0x6525cfc37d0aad 0x26743568949172e 0x233c4c94b97968e 0x197c32882e70d9e))) (q (q (w 0x13ac0ca81cf0cae 0x2e862a288469327 0x156c17386cd1136 0x197c4c988550c4e) (w 0x230424086570cb6 0x2e5c3d6840d06ce 0x4e45cd812b0206 0x101c24f89490266)) (q (w 0x2d1c4ce86ad0816 0x2d1c4a488b51002 0x211c10387f08d5b 0x2e6c356880111d6) (w 0x252445a81330272 0x4e44978b47133a 0x7344a4899d0266 0x129a356c949168e)))) (q (q (q (w 0x2aea366c3a7073a 0x230631784e7136e 0xe001868b00cd 0x182033c6ad12f5) (w 0x2df2345c26704e6 0x1ab625484a5004e 0x264e4bc80251575 0x15621e7c4ab079d)) (q (w 0x19a5a3c025004e 0xb8a5bcc94916f2 0x195c32f86bd0d96 0xa744c046578586) (w 0xf7c32b82830532 0x197c429879106ca 0x25ec04d80790cb6 0x81c317894900ce))) (q (q (w 0x23ac3f886331026 0x704585847b108e 0x25ec25483ff06ea 0x70c5bc8457094a) (w 0x20040ca894900ce 0x129423d8375130a 0x70422b8b0b0952 0x19c4bd81950386)) (q (w 0x129232bcb791292 0x22fc57a465b899e 0x195c4ce46bd86be 0x15642eb853c8caf) (w 0x70c32b837d142e 0x2524033897b032a 0x115c50b89ca8caf 0x29c32b800b133a))))) (q (q (q (q (w 0x19c0e1897b0142 0x20c40ca88eb1292 0x7a40a040678a2e 0x140048140832b) (w 0x23ae2b885528caf 0x25aa4a4c55b0b89 0xddc5c2496b814e 0x26061ce838892f7)) (q (w 0x82a4c2c27503fd 0xe22105c6730d6a 0x3bc0cf46b58736 0x22c3c2499d82ca) (w 0x1fc3c44b0b8106 0xfe2585cb0b0fae 0x104c3c44b7986d6 0x19b42098b0496fb))) (q (q (w 0xd441a687d2960b 0x2e5e04586a8970b 0x2e6e08f86150929 0x202c3eb81610f7d) (w 0x2c162d18b049747 0x27c25d2c4fb0a5d 0x1a2426c49f1823e 0x2e9e32f865309e6)) (q (w 0x2ea61488263049d 0x2eae09480a50395 0x247246ac8d50fa5 0xbe44004bad830e) (w 0xa4402a8a6c975f 0x2ec61218a6d8526 0x240c5d9c4451439 0x20142788bb58ff6)))) (q (q (q (w 0x18c43fe84a51012 0x2ec40c780e70c5a 0x63e1a7865302be 0x3a40b184a51769) (w 0x201416887fd09f6 0x18b431886331012 0xd3c3dd818f0642 0x54c0f7815b0fbe)) (q (w 0x90c1ac81cf03d2 0xbe432981ff0666 0x63e181830705fa 0xbe40f48b850eed) (w 0x2e1619981fe8eef 0x63c3bb876106b1 0xd2c3fb418f8606 0x27c4d84777869e))) (q (q (w 0x2ebc1a388129763 0xbf4486418f831e 0x63e0c7890d8606 0x2ebe190863105a1) (w 0x2ed63f8834d1001 0x23520c7c2f9031e 0x11d423047778eee 0xa9453644df89be)) (q (w 0xa44175832091ab 0xa5412289b0976f 0x18725dcc2a50522 0x2ac10e4bbb90fa) (w 0x2efe0e589a1177b 0xe125dec0251779 0x8ac1484bc1954a 0x79c5394bc38462))))))) (q (q (q (q (q (q (w 0x2f1623a845c83cf 0x2d9a5e3c0e505e1 0x10844124bc98b26 0x13cc3e74bcb882a) (w 0x6244094bcd89e2 0x2c0c28812979f 0x1c6c3564bcf979e 0x2f4e22a819697a3)) (q (w 0x394178828d04a1 0x26ea5eac13b0016 0x255c2678b6b12ce 0xa1c0e5822b05f6) (w 0x4ec1788215070e 0x72c0f582670736 0x61c128824f0276 0x2f5407384a9094a))) (q (q (w 0x4ec0c7800b01ca 0x2f561ab829296d7 0x2f5e09d81cb16d6 0x194c2898b7d0a65) (w 0xa7450f4b7d8cbe 0x205432f865d0ca6 0x2f663f883490f0e 0x1cc13a85c50b0a)) (q (w 0x133c1b181ff086a 0xbcc1ab81eb06aa 0x2734588854d05f6 0x63c0e581cf17ae) (w 0x394178822b02ea 0x12a4252839b0956 0x2dac09d800b01ce 0x1ab410a80b096d7)))) (q (q (q (w 0x2f6e50b8bbc97af 0x103420985c51029 0x14bc38f86fb07f2 0x1ef4407898d09e6) (w 0x1e432f865d0ca6 0x104c2e287f2931b 0x1c7c37d83f9081a 0x1ee43f584f30a5e)) (q (w 0x194c4c683490fda 0x1fae03c865f0cba 0x1fce3dc81db0f3d 0x26363d181db0f79) (w 0xabc3f587f30692 0x1b7405984ab03fe 0x5d40d982fb05e6 0x63c1b384a5030e))) (q (q (w 0x2f6c356821517ae 0x3941788b6b0456 0x4ec00580e70952 0x2d3e3298b4e8fd7) (w 0x10d446a837d1399 0x241b1896703fe 0x11cc26748d580b6 0x2f6e2ae8b0496d7)) (q (w 0x1f343e287c90f7e 0x20fc5ed883a97bb 0x2f745a78843103e 0x12fc5a74bdb8cbe) (w 0x1e8c3de880f1032 0x73c0af87f10692 0x20a25efc13b0396 0x1514298855d0826))))) (q (q (q (q (w 0x1c5446b889b0e3e 0x197432c865309ae 0x12fc3cd47158cbe 0x13cc38a489b8f9a) (w 0x210c25f87a88e2b 0x10f41498bde97c3 0x62c0bb805b031e 0x1540e5835705f6)) (q (w 0x2dfa5efc13b0fd6 0x2f8e09d82151376 0x16145f185c517b1 0x133c46a81ff04ea) (w 0x12a4255839b0dba 0x7ac1aa8bdf094a 0xbac17d82f306ae 0x17402d818f0456))) (q (q (w 0x1540e581cf009e 0x1fc246ac13b0fd6 0x2f7e5e78bd98692 0x23545ef8357051d) (w 0x1fac02a805b0396 0x105c3a347eb8276 0x2f7e366858091ab 0x197432984150ee5)) (q (w 0x12ac1b387738cbe 0x15125f2c4a50952 0x21c443984f316e2 0x79417d85c51136) (w 0x1bec39a871f0a62 0x10543b98abf0dfa 0x197c32e86590ca6 0x73c45a8079031e)))) (q (q (q (w 0x129c1b38457038e 0x129407482f10402 0x1d1c41246fd8276 0xbec2e28bcb1052) (w 0x197c37e87a51042 0x4ec0e381cf031e 0x1e4c0b487148dfb 0x79417d85c50f06)) (q (w 0x1b3437e878d0f1e 0x85414583871566 0x3a41b382f10402 0x129c571843d08ae) (w 0x2640e381cf094a 0x22d404f800b0156 0x5a45a746fd8276 0x10f422b878d0e2b))) (q (q (w 0xef4274863496e3 0x11ec5f3c64b077b 0xb34133836308fa 0xe6c1788291099e) (w 0x7fc5b884a917ae 0xbdc1ab83550f06 0x63c0f282fb05e6 0x2ac04c81c7039e)) (q (w 0x4ec45a809f0016 0x1fac40986fd0956 0x11ec1338be696e3 0x133c0ff829106c6) (w 0xbdc1ab83550a06 0x3a4254839b05f6 0x85417882d9059a 0x23543d44bd7831e)))))) (q (q (q (q (q (w 0x210c472883f1076 0x16145ed8bdd02d2 0x171403981ff04ea 0x197c0f282f306aa) (w 0x21dc1af81cf031e 0x71c0c784cf17be 0x113c22b843d0956 0x1ab407482f10456)) (q (w 0xa2c17d813b116a 0x1ab407482f1051a 0x9dc09d81c717ae 0x22d404f80ab0132) (w 0x27c00586fd16e2 0xa2e40987eb116a 0x1ee43cf84bf0e29 0x1bf61a487f50fda))) (q (q (w 0x12a238ac4210e8d 0x2f64409479f87fe 0x29414a428b8516 0x10f422a86fc8f73) (w 0x73446081968fd7 0x1ee43f589c117a2 0x73c40981e506ae 0x4ec55d8005031e)) (q (w 0x1c523dcc28b000e 0x1e1c40a87eb83be 0x1fb63d188191022 0x26840e585db17a1) (w 0x1c1788abb0f72 0x1bf23dcc13b0516 0x73c40981e509ce 0x26dc0e681cb087a)))) (q (q (q (w 0x63c3dc8213004a 0xa2e17d828b0276 0x204c1a3c3471001 0x13cc3de46fd8516) (w 0x1fd608881d88f73 0x2492460c1751705 0x1bf40e581c90272 0x23960c28b8291ab)) (q (w 0x1bf44728bb111a9 0x26dc0168b0c91ab 0x2e0e5c888d496e3 0x7324d9c9b30949) (w 0x26ca5ebc139014a 0x2c099818f0636 0xc6e37e824917ae 0x21543d6871510a1))) (q (q (w 0x133c4b08715908e 0x1c524d9c18f0cbe 0x154c4d984a7129e 0x63c32f830b046e) (w 0x1c560998a61039e 0x1b6a4a7c5e30db5 0x214c2f1841509f6 0x208c3e388550f5a)) (q (w 0x1c5417f880110ae 0x90c5c1818f0c5a 0xa2405581cf0dfa 0x73414682f1051a) (w 0x14f422780e90266 0x2f5c005831b08b2 0x1bf418f86fd0492 0x23944d8431b83ca))))) (q (q (q (q (w 0x25fc0e546db8492 0x1bf4124831b0db6 0x1b6e04f8bd48637 0x2c0528213051d) (w 0xc8416c8bae851f 0xd5414782930382 0xc6c46a86db06ae 0x2f94411428f8dfa)) (q (w 0x73c0e680790156 0xc8409980e91706 0xc6c0c288d506aa 0x2a147c28f0dfa) (w 0x2f4218dc08d0126 0x2c0538027161a 0x2ed236dc189031a 0x1fc238ac28f05f6))) (q (q (w 0x9c0e648d5869a 0x2db405881cc9363 0x26c609c89b09367 0xd7c1b184610cb5) (w 0x2db617981fe8cb7 0x13ec4224b8385ee 0x209a5e8cbcd0f86 0x178c42949af935e)) (q (w 0x1e525ebc85717ab 0x2eea5edc7990bc6 0x2f7632f86590ca6 0x2f745f2c4bf0f59) (w 0x2f440c7885517ae 0x79431881cf0c66 0x1bf431686fd0e2a 0x2e4e3188b928e2b)))) (q (q (q (w 0x72c0e38027031a 0x1bf438a88e50272 0x71c09d8bb497af 0x2f5c472800b0312) (w 0x1bf637e8715051e 0x1c560e48b650641 0x986118826103fd 0x1d5a384c7091419)) (q (w 0x1d5e32f86590ca6 0x28061d883af1401 0x298a5b2c18f0f59 0xc7c14b4bd78486) (w 0x2fa61a787de97cf 0xd3c4004beb9002 0x2fbe5d88bb497db 0x7fc19882c90641))) (q (q (w 0xa9e14482a1054e 0x722164c3171785 0x8ac0ff4bf1830a 0x2fd61b5877297e7) (w 0xa5a5f7cbef0391 0x72c014831f014a 0x6245da800b014a 0x4544fe4bef97de)) (q (w 0x2fce1988bf297ef 0xd625f8cbf117dd 0x2fcc14842898512 0x2438a8333054e) (w 0x6140e38bb517e2 0xc5c14442a797de 0x2fac5da8bf1054e 0x129451d813e8513))))))))) (q (q (q (q (q (q (q (q (w 0x1c5610b8294854f 0x2fbe01180290529 0x10e25f8c5a50b6d 0x10d221bc43706be) (w 0x104c298443986c6 0xa5402b824e97e7 0x8ac0fc8bc317f3 0x15c42e04bc38462)) (q (w 0x2ff621681f497f7 0xe1a218c43106c9 0x2ffe2308a8d000e 0x189411b83a70b05) (w 0x30062bc8552874f 0x218a601c05d0331 0x2952602c6670cd6 0x194c32884f30d3e))) (q (q (w 0xd0c32546518962 0x111449d43439512 0xd240b48ae08d3f 0x140168b629277) (w 0x2a261d1858294ab 0x2b8625784b10f65 0x301e3f2828b106d 0x1e72604c4bf0f4d)) (q (w 0x301c604828b097e 0xd2c18682fb15c2 0x2f1c590428b868e 0x302441b4bc78262) (w 0x1a2459e4ae195c2 0x194c3e684f30842 0x12c440e46898cbe 0xbec41b4c098f4a)))) (q (q (q (w 0xe74520428f851e 0xd2c3ef4c0b8946 0x303e25887ac981b 0x20c2608c4b10f61) (w 0x9c40ff4c0f981e 0x15c1484c138b86 0xa2e0c7828a982b 0xa525b7c0a316dd)) (q (w 0x1d4c2e74c15982a 0xa523a9c445141a 0x22d260bc233045e 0xefc4354c19924a) (w 0x236449a4c1b86be 0x10241d6840d09b2 0x24d628e80ab1392 0x2b3260ec57d12dd))) (q (q (w 0xd443f84c1f83a2 0x7fc1218bb69843 0x252a5dbc2f705e6 0xdac4fe494b813e) (w 0x30961578a9e9847 0x137a50ac49d1429 0x148452544df81ce 0x2b5e3318ad69497)) (q (w 0x28325cdc5231735 0x4a40f34a0d8a3a 0x13d629084f483cf 0x2aca527c525149d) (w 0x18543784ab38742 0x148629088ae8de3 0x2b72457c51f1561 0x14645824ab18a46))))) (q (q (q (q (w 0x2c163368bf295bb 0x2b0a55ec0071579 0x147c3be4ac38962 0x1df60028b6e8a3f) (w 0x30720e8c1d10ca1 0x198c4f2465183f2 0x163e336858e93cb 0x2cc250fc66d143d)) (q (w 0x107c01a4b318cce 0x25062918940806b 0x25da0dac5250369 0x18244444b6f8cd2) (w 0x96e2d0825a9113 0x1bc200bc515002d 0xd2c29046f18a2e 0x2ac61a78ab08a43))) (q (q (w 0x2c125c9c6331725 0x18ac5964b058a32 0x163e28c858e965b 0x2dd255bc667156d) (w 0x12f401a4b758156 0x1a7e28e869e806b 0x167212dc66904b5 0x20c1fc4bf384ce)) (q (w 0x145e28b836b082a 0x138602e84e1077d 0x2a0a60ec1d30f9d 0xa40e54a838046) (w 0x30a62228b4e984f 0xfe2615c37d1359 0x197c32e807d06da 0x27f403c892086db)))) (q (q (q (w 0x248632c86530ee6 0x2da2616ca0109b1 0x5a45d94b69855a 0x29325d9c28b0ca6) (w 0x153411c4a4d800a 0xbdc6094c2f805a 0x10341a38359139e 0x13ec467852e9863)) (q (w 0x194c4644c338eca 0x27c5ac48c98cbe 0x164c5b6895b041a 0x20ac20a879896b3) (w 0x1e0c20a87be986b 0x30e619588c8986f 0x30ee1458c35186e 0x17c61ec267049d))) (q (q (w 0x30ec05589bb0526 0x170c2c28bd916b2 0xd1c18681eb03ca 0x30c661881cf081a) (w 0x30f261cc28b1871 0x303261dc291182a 0x1cc429c4c319862 0x1ccc1fa88af0a8e)) (q (w 0x291438f86fb0e0a 0x197432c86530a56 0x23b40e643f58cbe 0xa4c1228b828e63) (w 0xbec4ab4a45868e 0x8544ad829304ce 0xa4c522824f052a 0x30b2522c347061a)))))) (q (q (q (q (q (w 0x30b632f816909e6 0x20e2522ca4517b1 0x2e0a61fc7c1156e 0x310e1ac8c41867a) (w 0x1602622c2f3068d 0x170454a821505f6 0xd1c13182710522 0x14f2623cc4503fe)) (q (w 0x85417885590bb2 0x312654a8b67070a 0x213a5b4c58116d1 0x1efa625c82b06d6) (w 0x312c61c87c506d6 0x14cc38f87050926 0xa2c32f86590ca6 0x2c08080eb087a))) (q (q (w 0x8541758b6906c2 0x16145ac8c3f1876 0x70c37e82fb1892 0x73c0f481e50382) (w 0x31140ff8c4706b2 0x30c41a3830d0cbe 0x26404f80a50156 0x2f641a382f7148a)) (q (w 0xe1c25340eb981a 0x98c4718b668203 0x8344ab4a4584e2 0x2fe41484b59842a) (w 0x260e4c1858096d3 0x2cbe32f8653165d 0x2c825fcc2fb068d 0xb341784c3182ea)))) (q (q (q (w 0x31161b58920987f 0x2eca623cc1b0711 0x16c5364bb389e6 0x154c55285829893) (w 0x2c05287de8b07 0xbdc2c1853d059a 0x2fe4075834b05e2 0x312e14a8c15068e)) (q (w 0x8c00581310fbd 0xd2c14a8c151896 0x73c5be4c4b868e 0x1d94467828b06b2) (w 0x1964329855d0c3e 0x22aa5bec8470516 0xdac1fc86fb0e3e 0x213441b8797082e))) (q (q (w 0x19745be87b31052 0x1e45fc828b0cbe 0x1dca20bc6fd031e 0x21241b58359039e) (w 0x105c3c988251066 0x303404c80ab0dfa 0x312c075828b04c6 0x2e0c148829500f2)) (q (w 0x2fd43cb4417868e 0x20ca3b9c829106e 0xa2c0df813b188a 0x2df620a81cf068e) (w 0x2fd632c86531845 0x308e427855d10c5 0x72a622c1770391 0xcf45e64bb19762))))) (q (q (q (q (w 0x312e0ff882d067e 0x13c419f833d0f9d 0x1e9440f81ff03b6 0x14ac2998c4b06d6) (w 0x1d9439988cf0a8a 0x194c2ae861f16de 0xd6432f865d0cb2 0x105c10a884696df)) (q (w 0x2de44194c4b868e 0x313632f865d104a 0x2dbc6038b791051 0xc3432f865d189a) (w 0x2efc100828b0696 0x1bf45d881c7030e 0x83410a818f05e6 0x72c03c80eb17f2))) (q (q (w 0x105c606834705de 0x2f4419f8b8296df 0x2dbc37d871f0a56 0x61c145865f0ca6) (w 0xbbc5d881c702ea 0xd6420b8c0d068e 0xd1c20b8215108e 0x1964329889496df)) (q (w 0x9bc1ac48958cba 0x1e4c5bcc099018a 0x103441281ff082a 0x1e245bc81fe9763) (w 0x10345d884130842 0x8541068bbf05e6 0x2dbc1a3841705de 0x1e325b7c0eb181a)))) (q (q (q (w 0x14bc0c38b7989e6 0x1ce409888cf1256 0xd9c02f85450016 0x2ac5ad89bb0526) (w 0x1e5c3c487830aba 0x194c44c84130842 0xa2c32f865d0cb2 0x84c1008bf901d6)) (q (w 0x73c1a38417042a 0x10345b781eb03ca 0x1bf40c38c468e73 0x2ec600581311256) (w 0x2d6c4dd829300be 0x1ce43c98bcb0156 0x85410980eb081a 0x2dbc0f58347082e))) (q (q (w 0x24d41d686708e73 0x20cc41f84f3174e 0x24ac0af86fd030e 0x19c609886530156) (w 0x2f8c419836b07e9 0x13cc5d3843d075a 0x8041458169169e 0xd1c10a88490426)) (q (w 0x1bf403c8c4c87eb 0xfd441f8187039a 0x4c43388437104a 0x85442482130196) (w 0x7943e48347082e 0x14cc38f86fb03d6 0x73c329828b01d6 0x19c639c865f16de))))))) (q (q (q (q (q (q (w 0x24d64768b7d0399 0xeb42238be31065 0x2d3c5d383f5087a 0x209449a883f02d2) (w 0x73c109828b086e 0x1e4c1a382151092 0x21ac45a838887eb 0x111e02f805b0816)) (q (w 0x2c04f83f50526 0x84c07587c90ce2 0x7941a38417042a 0xfd639c8b6f03d6) (w 0x2ac14984471761 0xd1c20b8213042a 0x4c40e6818716ea 0x2ac14984470016))) (q (q (w 0xd1c20b82150426 0x197432c8944888f 0x61c49088208ce3 0x124c338878f1286) (w 0x1c7c39987050cb2 0x19c632f86530a66 0x24d619585e31661 0x213a4a1c28b0cbe)) (q (w 0x2ecc41d89430c56 0x208a4a1c78f1096 0xa2c338894306d6 0x22bc49989208ce3) (w 0x20a43cb885f06d6 0x7ac0048671109a 0x84c299871f0e0a 0xd1c10a83f5088e)))) (q (q (q (w 0xa2c5fc84170402 0x197c5b781cf0ca6 0x18bc42146718e72 0x15142af8c2d1243) (w 0x1e5c1b5836f0926 0x197432c884d1052 0x2d3a1b7c28b0cbe 0x18bc41d8169185a)) (q (w 0x159c410878f06da 0x19c41b7861f0aba 0x1c1437d81eb0cb2 0x21d438f873311ae) (w 0xfd422385330e46 0x105c1008347042a 0x73c329828b17f2 0xdb639c865f16de))) (q (q (w 0x1e9c4178747106d 0x2fe432f86fd06da 0x73c1a38417042a 0xfd439c8b6f03d2) (w 0xdbe43a861e86db 0x197c32c86531421 0x19c62ae85458516 0x1a2621e86891085)) (q (w 0xd1c6258671051d 0xfd439c8b6f039e 0x40c3988842851f 0x217c04f8bf51766) (w 0xa2c426800b1052 0x19c61a382150426 0x1cc632c8653134d 0x14cc4a1872310ea))))) (q (q (q (q (w 0x854145865f0ca6 0x2fe41478671068e 0xfd439c8417039e 0xdb45b781eb088e) (w 0x2cc459a8c38851f 0x197c314884f0656 0xda401a46718516 0x1e3c59d86710ace)) (q (w 0x21d439887ab1042 0x197c32985330e46 0xfd439c81cf0516 0x2dbc0f481eb051e) (w 0xd1c20b8447042a 0x1cbc29c8546806b 0x42438f867b0e66 0xdac5fa85330022))) (q (q (w 0x1ecc4148773007a 0x122401a884d0016 0x197c32e86590ca6 0x84c1008bf90516) (w 0x73c1a38417042a 0x1ce45b781eb03d2 0xa3c2e4836d088e 0x2dfc22a8688806b)) (q (w 0xd1c41b87970276 0x57c5a7883c8213 0x2dfc22a88b5087a 0x854109828b0276) (w 0x111c5b781cf082e 0xda604f8347051e 0x197c1b487470f4d 0xa3c084873903d2)))) (q (q (q (w 0x73c0f281eb088e 0x105c109821516de 0xd46258bf9068e 0x84c1b6800b07ea) (w 0x1f1201ac347082e 0xd43e6879b0e8e 0x7940f4873907ea 0x105c10a8bf90cbe)) (q (w 0xd65b781cf068e 0x1f942ae81cf0a89 0x105c10a87dd17f2 0x1f845b78413068e) (w 0x1f5c1a5803501d6 0x1022084c34b006a 0x144c2068785013a 0x1d941b388cf0a66))) (q (q (w 0x1964329861f112a 0x73c145834b0cbe 0x1f943ee81090aba 0x8545b780350fc2) (w 0xd1c1a584170402 0xd243f88bf901d6 0x53c05a81a2806b 0x3ae03e80b6816b)) (q (w 0x2a084c4f30afd 0x29ea0d1c0a90146 0x217a145c5610abe 0x2152147c84b0aba) (w 0x15621a4c8470aba 0x278c1a3434b9782 0x20e201acbd9006a 0x22da1a3c8350bc6)))))) (q (q (q (q (q (w 0x4221b4c5bf07c6 0x2f72084c65f0ca6 0x21f430f436d897e 0x105e23b84a487eb) (w 0x1f1a223ca7d1705 0x170c2c288571192 0x19440fa8ae10176 0xcc419a81ff12b6)) (q (w 0x2edc1918333066e 0x187a19bc1cf055a 0x156c20684eb0d02 0x9942e085c3035e) (w 0x2e0c17782911876 0x194c1aa82fb1032 0x37c156865f0cb2 0x203425881cf01b2))) (q (q (w 0xd409287a3026a 0x49406f8135066e 0x8545fa88108a73 0x2ec21682951016) (w 0x15160e78035081a 0x15142e182ef1875 0xab4258853903ea 0x4d419b87a3101a)) (q (w 0xd4092810301be 0x2912092c7df17da 0xd645f68b8305f6 0x30540054337855a) (w 0x4941568bef05de 0x4fa29cc7df066e 0x2fbc0928539031e 0x4963ef8337055a)))) (q (q (q (w 0x196432984151425 0xf8c03b45398cbe 0xa5436e84088a8b 0xab41988c128a8f) (w 0xd7c319888a8663 0x83417d85810dba 0x154057457f842a 0x16e4198857f176e)) (q (w 0xcc6109820d055a 0x2bc5fe817d0015 0xcdc5db818f00aa 0xcc42e282130fbe) (w 0xa4414982fb16b2 0x20da198c2ad17d6 0x217c4148843115e 0x1c1443a861f109a))) (q (q (w 0x1964329871f0e46 0x1b345e88ae10a5e 0x1d6c31886330ab6 0x2ec2c985950b8a) (w 0x63c5c181f1013a 0xbec5ac87610662 0xa44149820d042a 0x73c156865f0ca6)) (q (w 0x2fac09287df066e 0x4941218b82824b 0xd4409412597d6 0x1f7a092c125031f) (w 0x1f7a092c1251842 0x13ec5ee420d86a2 0x1cc13a4331897e 0x17fa19bc59900e7))))) (q (q (q (q (w 0x178c42c457f88ee 0xb420445ff90ba 0x1a06085867c8ce3 0x18e02580630341) (w 0x197e32f8653113d 0x1a2619a817d0641 0x2e12397c2f703fd 0x1124337473185ee)) (q (w 0x12a41cd89b88893 0x13c13a4733894a 0x1dce1cd84ce8e73 0x25ba43ec29d0f09) (w 0x1dbc56b48959306 0x297a3b7c6030cc6 0xb0c172489f910e 0x151e0558546915f))) (q (q (w 0x1f0a4a1c5a9108d 0x6e4290898382c2 0x26e62b88ab8934f 0x284601a834d0fed) (w 0x7d24c1c1731305 0xa5405d84350156 0x284e003821f0686 0x297e005821f1829)) (q (w 0x297c51d86c9105d 0x1f14287816908ea 0xd0c41d87ff09d6 0x14b2364c84b0f56) (w 0x22bc36784b1119e 0xd40338831022a 0x12c459184d695af 0x1eec3fd844502d2)))) (q (q (q (w 0x1eb40338ad70ffa 0x11d451d895d10a6 0x1b2452f834306ca 0xf64275840d152a) (w 0x241429646c98b86 0x2b5e08a84b1141a 0x203452f89c31475 0x1e8c3fb880f15ae)) (q (w 0x73c50986c9102e 0x1fc427583d906b2 0x1034316864b0c56 0x170c31085710c4a) (w 0xc1c17d85c1152a 0x18a41588067060a 0x1b265948a63067e 0x1e9a039c25100e5))) (q (q (w 0x1a12128c11f021a 0x1ec441a895d03a2 0x19c42587cb1082 0x20f40338ad683a3) (w 0x257640088310f5a 0x212c2d481d10fc5 0x143c23a8a4112ba 0x284427581f1085a)) (q (w 0x7460e783d9081a 0x212c10386130d05 0x81c34147e3900a 0x28443f1860b1002) (w 0x5040e646839286 0x1f8e20584a309c2 0xe2434181030949 0x2405087e306ce)))))))) (q (q (q (q (q (q (q (w 0x10d40fa8073000a 0xf64287847504ee 0x1cc0f581d080e7 0x15c43128343108e) (w 0x2a542e183590ab6 0x18b431586450b82 0x18a4158830705f6 0x1b245948a63067e)) (q (w 0x192c31085c080e7 0x298c158833f00e6 0xb7c0ff40739652 0x170432582b103a3) (w 0x19ac342434393ee 0x19ac25f88908c8b 0x1b2603387b10d07 0x284403386830f59))) (q (q (w 0x2ae437388b31286 0x2db43f888550a7a 0x20f427987c68d07 0x7740ed87808fc7) (w 0x7fc17e895d8f8e 0x1d24e1c7e30d06 0x284e0d881ab009e 0x270c50982dd03fd)) (q (w 0x8c41ab82b7055a 0x270e33588928463 0x2ae44a188b317ca 0x79409281ff05e6) (w 0x1a0c42a87e303de 0x19c3f881cf0a7a 0x2b5e25f88548d07 0x270c42a4b238f5a)))) (q (q (q (w 0x154c4a188b31646 0xc0c17b822b1422 0x73c29e87f10d06 0x5cc566468380ce) (w 0x13cc3e681e50fca 0x1b3c35388cf0a5a 0xd430782c305c6 0x210c40c87b3100e)) (q (w 0x2e62296c1cf10be 0x1b444008acd806a 0x180c40985330e56 0x214c3358067039e) (w 0x80459180670a5a 0x2f0c61d81ff05fa 0x1eda296c6831706 0x1ef2341c16902e6))) (q (q (w 0x43c4064b2382c6 0x1fea594c7a30faa 0x94612887a1021e 0x17141ac840d0a59) (w 0xd0c2c985910462 0x18a4315862d00e6 0xd4c32485c08463 0x12fc335852a8687)) (q (w 0x17041588b828a5b 0x16461a182310c8e 0x1e843d582071599 0x233c29687a30f62) (w 0x19ac35588a70da2 0x1fc4508894310aa 0x7fc17e88b300ce 0xac420685911572))))) (q (q (q (q (w 0x27dc2e085bf055a 0xd0c11884eb0c8e 0x18a429e862d00e6 0xd0e21685c48463) (w 0x14b6582808b1109 0xd622c8c11f05cd 0xd451545bf83d6 0x192623e88b88c8f)) (q (w 0x26123d0c023038d 0x211a4c2c057009a 0x211a4fbc3f906d6 0xa0c515c801040e) (w 0x2cd62d588229573 0x7fa59dc2ab06b1 0x6e2180c3010612 0x1ba2184c17300fe))) (q (q (w 0x13e42b14b5989ee 0x13e427b86ea96df 0x2d6627c8b5889ef 0x24721c0c2170701) (w 0x2640e4491d82ea 0x826359820896fb 0xa4a359c4f10a61 0x5dc4e94b838146)) (q (w 0x2cfe1dd8b3e93a7 0x2e6604883bb080d 0x30025d8c16f0cdd 0x99c4b74bb3841e) (w 0x2c9c3554bb797f6 0x2efe016840a964f 0x1f0427d84150d09 0x2f665ac81f69783)))) (q (q (q (w 0x199633284210d65 0x1ace3c581df0f4d 0x1b825f1c11b0cdd 0x11c40668011071e) (w 0x14c431f83cd007e 0x67c0dc81b70a5e 0x1a9c467876d0342 0xc4436c86d30d36)) (q (w 0xd4195816109f6 0x2aa2008c6670a36 0x146c01a817309e2 0x9ac0d3403f8cce) (w 0x67e0128238819b 0xf3611d82010521 0x223234dc4f31679 0x101a369c06715c2))) (q (q (w 0x287a5cac86b172a 0xf7c1b24a1f80ce 0xd0a1efc5c312c2 0x80c1714343856e) (w 0x2ec60b58bb097cb 0xb025f1c11717c5 0x8f411f82050406 0xb061958b308407)) (q (w 0x14da496c0351259 0x1abe33b85378d5e 0xf7a598c2510fb1 0x10bc21843df88f6) (w 0x10c63018834885f 0x17f2108c2370421 0x14825f6c1b1090a 0x27741844bf58116)))))) (q (q (q (q (q (w 0x2fe6333803509e2 0xf44020825f0005 0xc4c32081050216 0x1a1c4838a0f0342) (w 0x1cac39088a50d3a 0xe0b0832b006a 0x97e3e585e30f9d 0x217a1e8c959108d)) (q (w 0xb1a600c6070c1a 0x221429946c58d8a 0x303602586f4980f 0x20a2609c3670aad) (w 0x14bc29884af082a 0x30b605482949843 0x1b1261cc2950fe1 0x2a438a46c581aa))) (q (q (w 0x14cc20f84f68e2b 0x47c51386ec89ef 0x14bc2488a36944f 0x123c5324491943a) (w 0x2172245c4910916 0x1440d7448f8842 0x1246278863e80a3 0x28de138826917f5)) (q (w 0x2002532c5ab172d 0x12bc3cb4b97823e 0x2c1a610cc210a5e 0x2c1a623c7cd186e) (w 0x311c27d8863186a 0x2f2c3c84b079842 0x277e0b189de9797 0x308621085a50d09)))) (q (q (q (w 0x311e27d8b390cbd 0x1ffa625c5790aad 0x207a626c6150c22 0x14bc29984f1082a) (w 0x227e278889e989f 0x314612182a30525 0x1e72609c2011825 0x314e2448251022a)) (q (w 0x43c62ac08b0375 0x316623384fc98af 0x1dee3bd84f313b9 0x123638b848d09ad) (w 0x184c2d482070d7d 0x1f1c27980168d7f 0x123452e4c5b90a6 0x122e2458891114e))) (q (q (w 0x1252246c4f313bd 0x224452e870b09a6 0x169441244d3914e 0x156c56349df8b56) (w 0x2a6e02f8a9a98bb 0x1c9e20987271609 0x317e42e84f1107d 0x31863cc84f10f19)) (q (w 0x318e11d82010509 0x2972632c1730915 0xf2c5384c6782e6 0x136231fc63d0c7e) (w 0x28b43428939078a 0x12bc62d4a7189de 0x1f2a62dc855107a 0x1c0cc4c6989f6))))) (q (q (q (q (w 0x1c0c2114c6b800a 0x119c1c584ef0dc6 0x1c7c24a84970a5e 0x21ec351886f11ea) (w 0x108e0b984af131e 0x210c43184f118c9 0x1c0e1e28c0c8dc7 0x191a606c603104d)) (q (w 0x2132636c60f0586 0x11144474c6f8a2e 0x20dc3e6885f09e6 0x31ce10c800a98e3) (w 0x10c66008431106d 0x1fea600c6151001 0x1fee626882f0c26 0x20be2e0827112dd))) (q (q (w 0x215c626c4f11079 0x31de13885c098eb 0x1ffa63cc2cd0015 0x1ef263dc60f0c16) (w 0xabc0ff4c7d83a6 0x74c0b081b898ff 0x320e30788009903 0x2f063c58bc11071)) (q (w 0x215c428807310a9 0x19b43358667190b 0x32265188358990f 0xc0c17e8acb9596) (w 0x1f7c18487909917 0x22c6404c8d9026 0x204c41187df0f8e 0x22c0e989a69903)))) (q (q (q (w 0x203c40f87db0f86 0x211c28b8790991f 0x204428b87869923 0x324e64888228a2f) (w 0x29da645c1e91915 0x1ff2469c4f311a6 0x1e4264ac8430c12 0xc1c42a4c9783ae)) (q (w 0x1e0a64dc4af1933 0x320264ec1d303ae 0x2c0c1ac4a0b9416 0x1e42581c30311a2) (w 0x1f82640c851053a 0x229414181b910fa 0x7743c8487d8d82 0x328653b8c8e993f))) (q (q (w 0x328e336866710b9 0xbf41ac83031709 0x32745b08784994b 0x3276301885296c3) (w 0x329e405808b0fa9 0x1e22654c60b108d 0x1fc2655c825053a 0x234a508c2891422)) (q (w 0x74c50748d38826 0x328665087bc995b 0x18243224caf934e 0x32c630388288c8b) (w 0x1f1a646cc8d1079 0x74c3bd4cb383a6 0x32d60eb87968ef7 0x122a62dcc5b1061))))))) (q (q (q (q (q (q (w 0x1c72245cc651646 0x75c5fc4c658b4a 0x1ea463387a297f3 0x1e8c5fa879c996f) (w 0x134a65cc7a50f52 0x224a269c4b1021e 0x12343e64cbb8842 0x58452e4cbd9086)) (q (w 0x32dc26987c3101e 0x1ea4279848a996f 0x122e65b810f0f36 0x32de0ea81d30f35) (w 0x32dc3ce81db0f6d 0x1e9425f8828996f 0x21442098a0a997f 0x8346574a0b841a))) (q (q (w 0x234e04588d2995f 0x33063c38bf50f19 0x16dc14185690415 0x2fd441f420b853a) (w 0x1d1c1054cc3902a 0x1d1e25f88188417 0x2f8465f8cb917ea 0x1e5c25f87809973)) (q (w 0x14bc2988cbf082a 0x331e15785be998b 0x331a664c0830f21 0x33360ff8ccb867e) (w 0x195430386e3122d 0x1fc3c346e38912 0x12fc4314ccf8376 0x329c6504cd18f6a)))) (q (q (q (w 0x1d1c3d14ca18faa 0x246462b87b28e8f 0x1aa2653c4890c0e 0x221a669cb0b166a) (w 0x229438f85ab194e 0x2e8c4f04ca78e56 0x13ec3e64cd58f4a 0x1efc27d882a99af)) (q (w 0xc244f0878099b3 0x2ca466749e182e6 0x30d24f0c48913c2 0x333e299852f09e2) (w 0x1f2266dc10f14c9 0x20aa66ec85d09f6 0x22945fa87bf0006 0x13c46684cdf8e56))) (q (q (w 0x12c441c4ce1998a 0x335c4314ce38f6a 0x333e6708cce99af 0x14ba670c9e51081) (w 0x170a604cc0919b2 0x104c4394ce597fa 0x339e2978531197e 0x33a60eb81df0f39)) (q (w 0x33a43c281d50f01 0x32261cb8c8899d3 0x20c2658ccb11039 0x33b642a8ceb8c0e) (w 0x33be42186071059 0x33ae42a8ceb1125 0x2242678c60710a9 0x104c4284cf399da))))) (q (q (q (q (w 0x1e940ed87be99eb 0x1ea427887b499ef 0x1e5a67ccc6103be 0x221c30387b303be) (w 0x2f2c67c852b0e3e 0x221a67ccae10d66 0x1034295871f19da 0x1ebc0ed87c899f7)) (q (w 0x33fe676858e99fb 0x1efc40f8c29104d 0x2ce442047bf903a 0x2082420c843108a) (w 0x20a43c488250fd6 0x31bc41b47eb8f4a 0x120c07f4b398f2e 0x263a0d6c1a7035a))) (q (q (w 0x2f2a241c4f113ba 0x1e124eec2af0562 0x1eda3c2c20d19b6 0x334a637c20d19b6) (w 0x277419e835903e2 0x302465881ff021e 0x514244820d0fae 0x334e31784309813)) (q (w 0x7c41ac4cdb8912 0x1e144ee8d01867a 0x105466d8c6f03fe 0x14cc17982fb1812) (w 0x18bc413478589f6 0x32c4414861d0bc6 0x1c8c43a82fb194e 0x514244820d0f0a)))) (q (q (q (w 0x1aa447a88a88f0b 0xd9c59548a98ef2 0x9dc3c8807f1282 0x14f44a18b2b841a) (w 0x31be08788a89813 0x2594658c42d0f21 0x1e403f88a70812 0x43c56181bb06ce)) (q (w 0x1cac45288cf04ee 0xbec66d4ac38a66 0x1f1c68081fe99b7 0x18bc6378c09056e) (w 0x25946374c09841a 0x2b0c2068c0904ee 0x1e1466d82f309f6 0x1f7a3c2c7df041a))) (q (q (w 0x1e163c28ac383aa 0x7fc01782af0df1 0x2c2c17981f1029a 0x315c0dd8cd500f2) (w 0xbe0a2820d021e 0xbc3eb82fb194d 0x1a644528145041a 0xbe3c2852f0e56)) (q (w 0xd9c5808cb10811 0x1c7c3828277092e 0xbec66946f98a5e 0x6ec03c807f0df2) (w 0x2294244820d021e 0xbc3c2852f0e56 0x20aa017cac30fbe 0x1be608781d514ca)))))) (q (q (q (q (q (w 0x1e16449840d1151 0x1b8a017c02f10ad 0x8340ea802f05f6 0x202c241881e8dc7) (w 0x22a60f88a908907 0x301a580c02f1899 0x301e1068b0b1796 0x122417d86290861)) (q (w 0x1b8e17b84b10dc6 0x122417d86310861 0x299424146e38dc6 0x754106802f0df2) (w 0x1be6371810f0962 0x8345328ba314b9 0x224458088449813 0x316424a4b0189a6))) (q (q (w 0x204c5fc842298af 0x169442b883d10aa 0x7541068b0098b3 0x3164258802f0dc6) (w 0x83401786f907ce 0x1b8c08784b103aa 0x15741b7402f85f6 0x18a4017436f8ef2)) (q (w 0x10b44f0878c8df3 0x1e403f83670812 0x229438281bb092e 0x2786106872b0e3e) (w 0x263a580c62b005d 0x207c4138a0d11ee 0x8345808a651016 0x1b8c08784b103aa)))) (q (q (q (w 0x2cc2114b018df2 0x20f442a88131656 0x14cc206853d1286 0x5142d789e10f0a) (w 0xf9c08784b103aa 0x108e10686e30c56 0x23d41e4841d18ad 0x1de4449883f0336)) (q (w 0x2594269848b1122 0x18dc580862b0846 0x9dc17d86f9005e 0x12c40ea8145041a) (w 0x18c4017c6e3021e 0x108e319802e8337 0x20f44298c750e11 0x12c40ea819b0846))) (q (q (w 0xbdc017862d021e 0x66e23e84a4805f 0x6ec0db808b1745 0x122e20988928847) (w 0x1c7c2998ccf17c1 0x2c2c5e581b910de 0x6bc0d8815f03e2 0xfc5f046e3841a)) (q (w 0x1bda37cc74719a2 0x2f846274785875a 0x33146678c61108a 0x2c0628681ae93c3) (w 0x21bc38f8a2910a9 0x5cc50e4a2997a2 0x28a465c8ca1191e 0x7540a2820d17a2))))) (q (q (q (q (w 0xcf41ab80cc9657 0x2e8e1fc8caa819b 0x834585888513c1 0x20ac65f8482910b) (w 0x2f2c5d182828907 0x2e8e4ef820d1616 0xfdc025820b10a9 0x1d2c0dc8cc31982)) (q (w 0x42c36088a50df6 0x1cac38f8725020a 0x2f2c4f088850fd6 0x7540a2820d1616) (w 0x1b437147eb93be 0x1fc66f46e3867a 0x313e6578ca1191e 0x315e17784a10ab1))) (q (q (w 0xd94253854d1175 0x316654782b1099e 0x2e8c15781f10191 0x8b436086fb06ce) (w 0xd7c395871f113a 0x13ac28683d919ce 0x2c0368c590dc6 0x315c17882010432)) (q (w 0x175c59581ff01fe 0x51421e8459089a 0x754017862f1062 0x28a2116c2fb05e6) (w 0xabc04581bb1a02 0x834442848303fe 0x177a371c1d5028a 0x153c267888588fa)))) (q (q (q (w 0xbc425484a506f2 0xbc4188145045a 0xbcc17d86e30206 0x220c4f0422d8c5e) (w 0x6bc0f8815f1616 0x83419e806d06b2 0x28a4627852e86f3 0x7fc158837917a2)) (q (w 0x2c255847f08f6 0x2a9438d84a5099e 0x17642ed82eb0b06 0x1b8c081822d059a) (w 0x51410682f305f6 0x754017862f1062 0xd640f887ea845b 0x133c19e80cd12c2))) (q (q (w 0x113459581ff01fe 0x295463589b7087a 0xb8417889cd000e 0xbc418814504ee) (w 0xbcc3718103045a 0x323a066c62f05f6 0x2f441bccca119be 0x9c439581af114a)) (q (w 0x255c29980b304e6 0x1d6c158840d086a 0x339a3adc1d5041a 0x7c45e88a2906f2) (w 0x10cc05982af018e 0x11ec0ff875b0fd6 0x31ac267836308fe 0x1ab4010837b0956)))))))))) (q (q (w 0x176c25484a516fe 0xbcc3718103019a 0x834170822d05f6 0xbc3178831028a) (w 0x123a066c2f703aa 0x14cc2978c61189a 0xde603f8790845b 0xdee3a38cad1135)) (q (w 0xdec65e86051121 0x2f4451481b712be 0x1e343c2878686f7 0x6ec03c807f0816) (w 0x1ab60ea8bd11452 0x23743adc3d70b85 0x10b415b87858fa2 0xfa3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,480499972275831630055566572161109843976208),(8,4611951758295341195293),(11,2596433186307452462687031917133856),(13,70427603630808318149271692),(16,109412682498185),(23,453133811671113827532008579097),(26,516155),(28,954875282531164297),(31,37782289530698984778358806),(40,66497856824778177679360139),(49,703177750375228977241928114187),(51,95),(57,16980582641),(86,62871780463815627174445190),(90,386607293668238145668508312490921693446161),(102,343045005335314885351765321235084077162521),(105,133056410730662),(117,673463562802440916150167601159),(128,69521204589668203077222534),(132,27506309356490795795062810),(146,16174530623),(150,968386083359498375),(151,74961333870937287085834423),(199,1523775),(201,981886983952629915),(202,64684246689392452439261318),(205,1103500120501665942),(207,1049465169229701263),(209,113811198722191),(214,465519862336850895076083253388),(218,174244180207748708588369014474763848368159),(232,16443080872),(236,693273021171880193123770572810),(243,87421443252359),(251,222104838832168),(253,623997044361407791259610415304),(257,2176963526717933445159),(260,14352026281799475060742),(261,1240281788711501171055293187968774084397587802804865642440249663635462),(262,10603716655),(264,127008761110697),(269,8523413684433464967302),(278,7140032174808780426770590852644896),(280,16980517096),(284,1049465169229701254),(296,963870386016215063),(301,7464233779847732961745848897241160),(303,9298248970029465772060),(304,12081045675),(324,102816552321087),(325,37783101318067910724976692),(327,9150675058121249792105),(339,65289927304997658451706002),(352,37783211930969009769652241),(356,103916399616169),(384,16711516313),(388,5801001906877113450976767297970193),(397,87420973490319),(408,37783396497475192960032793),(411,41875550150666088433361839619449159818),(417,132506722099345),(419,9298249001915302977622),(420,136354877808745),(421,8523413693231168536710),(429,972895730972352647),(430,216059672625224),(436,1135039612819472525),(438,4464634533976249466905),(439,2596448046424402014536582933708862),(441,14462706768234112671750),(444,79167991570447),(445,12656157506242435227720591999635185991331959116825588320641046),(448,1040455772629491847),(459,12684951709),(463,13355909257),(467,16108036313),(469,7969961801734012715143),(474,3320756248072293531654),(478,5111766449597903710057007028584586),(486,96768767647783),(487,118207567044679),(488,16108011631),(495,1085489020795486384),(506,316949224417000720346632618016),(523,1103500670391722134),(529,389317259151364486269027935060214692438038),(531,116562259992721),(532,1085481323207401670),(533,954876934080757899),(535,132505379938449),(536,136355683942519),(539,131955422773392),(540,959381633421082768),(547,132503702003872),(548,14352084853336527945734),(577,2810231491348485608866204468797023679055912982),(581,2596440617272898275206363431288864),(582,2596381189501108768187486969241622),(583,1135039055814860817),(584,14020102025498824761404),(610,136903762043084),(613,136354006220952),(614,95118494507153),(617,21270041529267106620814811673278013465),(623,133055739748507),(624,121509726740635),(634,12765709898993713274909),(635,8276094666767776777760066656010257),(638,37480131907821365445066780),(639,139103053766856),(640,121510733349021),(641,1117027414004408500),(642,1040450275608092807),(648,138553297944732),(649,12987016786332369551377),(651,6774894316258092966342113570013231),(655,316947410474810426097557692478),(656,10551947470165694996494),(662,2292145045748233125346855126032406),(666,36574175471424535953408017),(667,26106183779),(668,36573843321928871447830545),(674,1067447680156934282),(675,74961997935707891241967775),(689,36573880323514957748928556),(690,1035943925054292115),(699,1121523315976626377),(703,1135041812513841332),(705,9150666051479267508390),(711,4353940558736788152382),(712,93696104843582412626903071),(726,14352071353534037737518),(735,103365905473681),(742,15385116046009188368434),(761,37481017459623294560436276),(762,1139547611231748312),(767,9298249016208954138736),(780,13872496542763753201752),(799,7707632599820903830486333428211784),(802,299614738435503689835632582688),(803,316948317427443049505212481562),(804,138555110105305),(808,1135044011469701289),(811,963870386017198219),(813,614091407541384104182428123282),(815,12987016785231180177425),(816,15643415500136571977790),(818,106390084321064235808587793),(823,213856219643910),(824,936862533154881671),(825,216055242899462),(826,216057524879400),(827,213308745809960),(828,220457719136328),(829,222652312666118),(830,224851335921670),(831,224853617901608),(832,15089576277628300705802),(833,711654509138894875),(834,316948317427443067098807910432),(835,3547451),(836,842270998262947987),(837,8744666513181148037259),(838,3547409),(842,3449113),(843,3514649),(844,3547417),(845,12765570287405265018909),(846,3547421),(847,292188609283274450427336769558),(848,2842911),(851,3514655),(852,2596440616365613470539055221620750),(853,15938563405315924803646),(854,1544941100739985903250298131170911379547941173142174769174),(855,459421591307386920),(856,788217906391629963),(857,963853892805378081),(858,1035947225669755014),(860,3350827),(861,106691762143936809099640846),(862,981902930159935638),(863,316943783365179566349508534286),(864,3547439),(865,3186995),(866,34456525915544701768908806),(867,2892087),(868,4908719494430006986613568968310816),(869,3449143),(870,128107534688406),(872,3547447),(873,5030567465986332464735787311546430),(874,3416379),(877,4908875494824631247585896018624655),(878,136355079839911),(879,3187015),(880,3099395317538511470598),(881,188591442961422697331927316416141753352308839015456790),(882,3318091),(883,11544101017),(884,222656742391880),(885,224306009833544),(886,10551929453568162258970),(888,1540278906819895321),(889,4169378540207890579470),(890,3099404326940615180298),(891,27808651491856696322809878),(892,41875712444604633397984004186944299030),(893,3383631),(894,14429708351),(895,3481935),(896,3514703),(897,3099417838839008919579),(898,3383639),(900,2596433183889600823457773567344662),(901,3514711),(903,3099395317540793450536),(904,33551049198087576614068241),(906,1040445325188653191),(907,3514715),(909,1040449725516931207),(910,37783285790004549859655712),(915,316946806270213584808546009120),(916,38689684907728950354436127),(918,309520677191717268052253081631),(919,12282396844),(920,103916399681716),(921,995413729243398294),(922,3449191),(923,1103514963975757970),(924,71333560125763489681858699),(928,1080983767806247005),(931,1116994972370542650),(933,3481969),(934,792729753295634571),(935,986376289995956366),(936,3416435),(937,2393609089062083725809225067544598),(939,27808540869951695685419030),(941,1085481873164558512),(944,12685107368),(945,102266595106962),(948,1085489020191482032),(949,1085489020191482017),(951,309521584070634995852744572988),(952,2596457949944826978045973163114558),(953,1117012018828206232),(954,2892111),(955,102266796490815),(956,15495841547546895564862),(957,316941063171522080174575443997),(958,7933036814229268979851),(959,76473708761179823231574216),(962,72846304009446391815987376),(975,7933045822529712865423),(976,720663361889624199),(988,837755298839748666),(991,40213568967687903469126005783353622554),(1000,8892371094903123992721),(1009,14631010397),(1012,53198639710281036591120524),(1014,614090803521065521110080798778),(1015,131956831797359),(1017,783712107270357025),(1018,5679292589441001790777809206067207),(1021,126458199982199),(1047,1135039612819316912),(1056,874061839212789247239357399103),(1074,126457662546031),(1075,14832836817),(1076,113813010628689),(1077,113813011112078),(1078,747749031476021552104815714321),(1079,3383583),(1080,1117019161626460249),(1081,1117024659184681049),(1082,3449209),(1083,1117012018828288152),(1084,119311441690777),(1085,316939249376847164780711198742),(1086,4828438032809297867177642863195302087002112014),(1087,13909421544012258082848),(1088,316949224417054763541892562976),(1090,8966135552649935339698),(1091,15237587130514961842238),(1092,4685796227187843842207020829040662),(1093,981899081869263046),(1094,316949224417054772338388303934),(1095,2596440616365613605679483058634778),(1096,316948317427443067099344781344),(1097,316948317427443064899784654880),(1098,623996742093045888653330841768),(1099,2892091),(1100,1080990364070625361),(1101,1116978479696125980),(1102,9150666051479267770566),(1103,2596457949944826978038276380147772),(1104,1040449725315334286),(1105,977397681265098894),(1106,3547423),(1107,15790989452726248390718),(1108,132503768899729),(1109,12987016786332369494033),(1110,136354878636151),(1111,93696104969683202461851670),(1112,136353804632183),(1113,136354878374007),(1114,968374535870169230),(1115,1135039612819472588),(1116,138555110105300),(1117,132506722082992),(1118,1288059732078305294),(1119,118211527385238),(1120,968361891486474387),(1121,118211795427475),(1122,102266796662930),(1123,1044962122311065775),(1124,37782916756028488824389661),(1125,968361891486441614),(1126,932341340871843994),(1127,3514721),(1128,16980091048),(1129,21269940077604099968131356162317869085),(1130,11677458487),(1131,3383643),(1132,2892123),(1133,2580767),(1134,1040449725382910154),(1135,15906218144),(1136,1409177),(1137,1040432131049119914),(1138,968376734960574611),(1139,3481903),(1140,932332543839166598),(1141,1121528813870399654),(1142,120407194820742),(1143,3383607),(1144,2810167),(1145,10588962557153864106006),(1146,3449175),(1147,2810143),(1148,2393557092557860841790336626057242),(1149,1135043459901522039),(1150,2547999),(1151,103365838479520),(1152,139099966382240),(1153,1117010367546597430),(1154,2892119),(1155,3416445),(1156,932333094467485835),(1157,932347937941610635),(1158,11879702681),(1159,932341891634380959),(1160,842260551895761030),(1161,213310893555784),(1162,12081004697),(1163,1117010367815278650),(1164,1117010365936230430),(1165,13282155690358707970088),(1166,720663362091032723),(1167,842261101920067731),(1168,136355750281306),(1169,12081045679),(1170,102815008776326),(1171,788217356300238987),(1172,842269348257251467),(1173,932341340804694166),(1174,35665525553663023740403738),(1175,986402131471908998),(1176,986406526632845459),(1177,74959267578856266007511130),(1178,309521584070562934957956898833),(1179,2596420804489207956139827110920206),(1180,3416411),(1181,21270041529267106657726320818088435741),(1182,132503769030816),(1183,139104395567264),(1184,2393542236974530736983432948293646),(1185,15435948079),(1186,886401642488316187993707167782),(1187,1035945575864721494),(1188,132505111232617),(1189,842269899086880907),(1190,932347939015483531),(1191,309521584070553923360387235865),(1192,9334975834338937225364),(1193,596757225119548087985425981574),(1194,1693419988129865753),(1195,9150670557827942449320),(1196,16107036775),(1197,100617059377294),(1198,85772108693537),(1199,8486340030308973068315),(1200,132505715417264),(1201,8855414550312466382990),(1202,16107552879),(1203,131955691233424),(1204,113643749973274493862174808),(1205,1040445877024710791),(1206,136351657074840),(1207,1135039612819210412),(1208,1135039609061081257),(1209,113810124980367),(1210,1135011022429847708),(1211,15200693644017347133528),(1212,599232499111764944048062873734),(1213,1040450824827379878),(1214,968361341193633926),(1215,118208171532426),(1216,1049465171377447046),(1217,981870484633411611),(1218,71333560143779537324466315),(1219,6383294111765882896523),(1220,1918659564040838266886),(1221,13872528070710057959509),(1222,837755302798901281),(1223,10551947470165694996502),(1224,9298275992726473170974),(1225,599232499111764944048062873743),(1226,936862532081139847),(1227,111830250545372059864285234),(1228,8486466158039661658246),(1229,837765749099577482),(1230,703177750965524787600633831443),(1231,132505379938511),(1232,932333094467453063),(1233,14020102025498824900637),(1234,13023977843319620042840),(1235,5801308935653081399160779732934670),(1236,968387732693991562),(1237,103915594293390),(1238,8486322025257252274310),(1239,9298248997517256466510),(1240,968383331963191431),(1241,510085402036187522577743298694),(1242,1040449725315760270),(1243,118211594215559),(1244,75264524642109965081100456),(1245,936862535503962271),(1246,1085485721589465289),(1247,9150670557827942711496),(1248,968389382498336903),(1249,299617156877447741051196915744),(1250,9298280542513307254996),(1251,9187577558973267247304),(1252,932356186829086879),(1253,126455515504774),(1254,8486326530506415587462),(1255,12148146336),(1256,9150431837357522288792),(1257,720663362090967179),(1258,8117346603139205333132),(1259,1094495120471548054),(1260,136905573990569),(1261,118211594494102),(1262,113261577347153),(1263,131955220668463),(1264,58491143595840572172175143684769824800),(1265,12282372271),(1266,37783396492997436017147966),(1267,1040450275608510671),(1268,37783285790004549457100862),(1269,84628054184646193696653329),(1270,27506161805062804009533446),(1271,127007620407462),(1272,292182262238091882956704702478),(1273,138554371711148),(1274,73752592532275843088703636),(1275,827013463535968947225359933454),(1276,9187573055923462799573),(1277,1121528813870252208),(1278,316948316615754796060454944790),(1279,8117288055794293702795),(1280,27506272503543844001349638),(1281,1135039612819579088),(1282,8523206506205483950226),(1283,1085497816552898733),(1284,8892375597952793968813),(1285,326705303637911808993021530027512809512992),(1286,12618090910408166268950),(1287,86441664356061815668711446),(1288,100067236380735),(1289,544755279439118145865691332752),(1290,119861331779735),(1291,1040449725517127830),(1292,62871780463815627778539664),(1293,114363102093451),(1294,38689020838453646253621274),(1295,34156213174246631775928337),(1296,716156463458951310),(1297,316945898764084041055226871840),(1298,12654997893409333985302),(1299,292180145695570353670171385882),(1301,126456051392551),(1302,15348267594957219151934),(1303,2596457949944605545048497346314269),(1304,132503232192680),(1305,9187577559523492823249),(1306,2596440616365613470553899903827994),(1307,1121528813870096557),(1308,316948317427443050604455673878),(1309,118761685926023),(1310,114363102478471),(1311,130870573684138420438614038),(1312,8486475169637500305608),(1313,2596381189803045075185964910067726),(1314,74962292998031483535220909),(1315,8560329705974331457736),(1316,1121530463808970968),(1317,12765561280205473407007),(1318,981886983818403975),(1319,86441110967250403264249873),(1320,93696104843582412627001375),(1321,6774859662701926528833210783752206),(1322,118761685573767),(1323,9298280541963484373200),(1324,118209782145162),(1325,14056995496602202996768),(1326,2596440616365613470539055221653526),(1327,69519950035413760782516358),(1328,16711581868),(1329,2039980),(1330,2596440611529356789766573640638486),(1331,824246153117778054),(1332,100615985488010),(1333,936862535503929483),(1334,792729753094414482),(1335,4132561611054912176172),(1336,2596440616365613601168185507446810),(1337,720663361621205127),(1338,936862535503724682),(1339,86441553689108172293513230),(1340,132503836172445),(1341,37783101318056363772248104),(1342,132503701921952),(1343,118761684885527),(1344,12617777201),(1345,118211594018951),(1346,127008760471591),(1347,972895731106177177),(1348,1117024664621293736),(1349,129359785610246975551946814),(1350,8929206035155875692742),(1351,1085494518957662409),(1352,132503768924305),(1353,1040450275608289415),(1354,132506990485680),(1355,132506722107537),(1356,1135039612752437449),(1357,130305953980587),(1358,116008611299462),(1359,98967926177937),(1360,316950433268988321584915120160),(1361,83022926962826),(1362,127008761258150),(1363,1040450275608019079),(1364,2596381189803045075185964910067734),(1365,127558852821063),(1366,1085495067505197165),(1367,1845914700889494800027447644577810),(1368,10551929453568162258958),(1369,1089990971021205705),(1370,8929264583050610270409),(1371,37782916783059432370339869),(1372,747785303678107800093986250766),(1373,8929061901822569136274),(1374,8929264565456209174663),(1375,55499650356856903830861492215396040783),(1376,9298280542513307295960),(1377,10603470873),(1378,842273746773524627),(1379,132506721845329),(1380,132506990280785),(1381,1139543208956854432),(1382,11437512813681830191142),(1383,66497856851808571939332244),(1384,932332544577454225),(1385,1044962122311327951),(1386,8523364151436311453843),(1387,16643727385),(1388,995415378108162204),(1389,767558491985670474837187289110),(1390,4169450606598625550368),(1391,819750800968704143),(1392,136353804386393),(1393,1094493471136735379),(1394,1135039612819472587),(1395,9298280541962209190092),(1396,16174710961),(1397,1094493471136465043),(1398,914318695957905547),(1399,932353985255563403),(1400,86441553801713007995387935),(1401,8966203105544700043471),(1402,8043748804420351656137),(1403,130303940468896),(1404,103365905473693),(1405,1135040712935071945),(1406,121510196502728),(1407,103370499912668569821437974),(1408,5111707026057944930555035043135628),(1409,139098959585425),(1410,1585329197416046624),(1411,58491143595836943550005854830896799776),(1412,9187564043226314367183),(1413,927828394320977935),(1414,73148055835491134084399250),(1415,1040450275608486035),(1416,1040449725315375251),(1417,8043712772873949134986),(1418,9150666051479267909830),(1419,693273019548548698589418889223),(1420,100067437764751),(1421,2596428236965589695763755963777041),(1422,103915929796765),(1423,1117027414004359348),(1424,824246703410593939),(1425,6862891406993494630427),(1426,292182261057477734345484738574),(1427,2596440616365613470554450263621658),(1428,7896044219949998620695),(1430,1121523865262686420),(1431,37783211903933668177215517),(1432,7896026205551489368087),(1433,932333094467453073),(1434,13825335343),(1435,91819355553930),(1436,6774938895400273953103781550481455),(1437,103365838373009),(1438,104575551798932480008347677),(1439,8080624277619236724887),(1440,1117006520397512823),(1441,96218408689806),(1442,114852675792881974466011165),(1443,127008760782983),(1444,37783396483989687744757812),(1445,1842004685268148230),(1446,124826313759667769133744190),(1447,27506309392519592814026778),(1448,1085463729074946190),(1449,1859803),(1450,1121528813870342342),(1451,932356186829086859),(1452,222659493994568),(1453,936862535235526815),(1454,1035945575462789271),(1455,316941063208429079672444764192),(1456,86871888756769),(1457,972895730300936330),(1458,516120),(1459,9150670557827942441133),(1460,837766299459616934),(1461,1117012018761105560),(1462,12282331304),(1463,309521583701668588630869180460),(1464,73148055835466941607329927),(1465,69520097636387947350704262),(1466,8043712770123626700938),(1467,968391031765778567),(1468,981863889845329936),(1469,130304208887976),(1470,788217906391629969),(1471,8486470663288824971398),(1472,8080619775119255486618),(1473,932341891634380939),(1474,103916399657128),(1475,126456052375686),(1476,7933032306231595032710),(1477,1040455773166624934),(1478,986376289995833483),(1479,69823804979453883109982342),(1480,10805829648),(1481,968382784086392978),(1482,8855432564711244300430),(1483,100061396852759),(1484,986402681496150155),(1485,12617969311018801094687),(1486,977399330801049742),(1487,1044962121573064870),(1488,108207346889268453679087654),(1490,106390195055571873393016861),(1491,27506014208585616442236954),(1492,6973707026161670078602),(1493,788217906391621767),(1494,986376289995923603),(1495,56826413423925238221193362),(1496,1751932692720738310),(1497,1121523315976298665),(1498,12215238719),(1499,76171514199765414411894955),(1500,8892118868581690892434),(1501,316949224417054763542161063968),(1502,8486434611399444652175),(1503,932356184748441735),(1504,2810185202643809740895327940626005023200362528),(1505,12483682473),(1506,995415378779332754),(1507,824250002012627091),(1508,9335169526511208620205),(1509,131955220938833),(1510,138548934844507),(1511,87421577379898),(1512,138553096110173),(1513,601703846640862854327546560650),(1514,133049296560245),(1515,136901748449451),(1516,4612104892778641981480),(1517,9298248963432396005392),(1518,4464634533977927442464),(1519,9150634525731381903510),(1520,1117012564556595289),(1521,1751930493697449994),(1522,93696104730988573316472873),(1523,842269348727054478),(1524,10603716663),(1525,12215107647),(1526,5030644245472993602326812893094028),(1527,96768768532615),(1528,111225898279992691584794671),(1529,131957301805227),(1530,86441553765684210439553055),(1531,2596440609716263289327248451305497),(1532,309513422935809783131481038865),(1533,1121528814205984944),(1534,72845492303137862524829848),(1535,4908912642396202648349303235002568),(1536,12214788183),(1537,8043694749126906568850),(1538,16913465473),(1539,326705303069969669305939624565735218733078),(1540,2297229951785060651393571310670078038977536022),(1541,8597218685024632193230),(1542,1089984367642468430),(1543,14362542169),(1544,1089954680358510679),(1545,127558851551271),(1546,96768768655499),(1547,128104850071694),(1548,7932942225441410891910),(1549,981898531710288010),(1550,1134992876326101023),(1551,708130114515642441191771029529),(1552,2596440617272307970374509672005649),(1553,9298276032309361516649),(1554,12081045649),(1555,752189109372567687),(1556,284753715345052500817749450778),(1557,532376786146502467953674535046),(1558,932341891634348167),(1559,128106460790951),(1560,824246703410618515),(1561,113945981428163305734930461),(1562,1135020365459718225),(1563,927827294809628700),(1564,96768164479022),(1565,1067455378080784550),(1566,130304611541130),(1567,1094475325906272403),(1568,12685074589),(1569,100617126412445),(1570,720663362090942603),(1571,309521584070648503351145373713),(1572,792729752087707787),(1573,1121523314097201318),(1576,842269349196734606),(1577,6715326495140123959319),(1578,708130115142863273691581767702),(1580,41210956502043482504298913643090870422),(1581,5030636810578981467284724664352800),(1582,132502963167313),(1583,1135039062123348061),(1584,1135026962529230864),(1585,91280208919539326428504078),(1586,309520677302397736892557025312),(1587,21270041529267106620702220033326309398),(1588,1089956880120168541),(1589,981886983952621703),(1590,316947410733078338533331492890),(1592,2765621833508989998076653058764203699105939482),(1593,1040432130444902538),(1594,16913219677),(1595,1085495066230128813),(1596,1094475326778589318),(1597,126456051982451),(1598,837755296490463263),(1599,98967926145169),(1600,131951059410991),(1601,12214788211),(1602,8322482288),(1603,129),(1604,1085466477518389405),(1605,139104395452569),(1606,5801308944722386598826346277101600),(1608,100953792088674267801706543),(1609,100953792367916137939918895),(1610,1117012566570098778),(1611,9663946783),(1612,1253496),(1613,10268385367),(1614,16241336439),(1615,9663946781),(1617,16913399937),(1618,102816149667993),(1620,15436013683),(1622,10551960980964509982742),(1623,389319253399075680964821130732787137241102),(1625,10469253151),(1626,1116971880478416927),(1627,86871888822305),(1629,2596440617272898275206362290192401),(1630,337596332612828941804164855476438935265302),(1631,1117005967486820430),(1634,7140022261010161706786314013868064),(1635,103365704147089),(1636,79170139185167),(1637,139099832049809),(1638,1139509673046827153),(1639,58491143595836943402431902241220419616),(1640,1135043455740772441),(1642,389317259151364486271167869979800128192543),(1643,1135043456009175133),(1644,1135020366264770638),(1646,1135039057962598493),(1648,4908882903724229138865732348215358),(1649,1135024764043100249),(1650,596758433196655324194147631256),(1651,7140022271288023457899419649409056),(1652,86871620321313),(1653,5030567458732113342647673689718816),(1654,16644751479),(1655,1117012568717582426),(1656,16643973207),(1657,5030567458732113342649873249845280),(1658,16106790991),(1659,927827295346475041),(1660,23021416407073636806909382848860949401636757291041),(1661,5030567483213525344691461399707710),(1662,1080949682677350433),(1663,74961296531527897853845566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014693,get4 s2014693 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014693 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204c41e803f10ad 0x220e03f8c608fd7 0x216a514ca890159 0x14cc28988990c0a) (w 0x21cc33287969657 0x51466884bf17c2 0x2e8e30288548ccb 0x129a626c5db142d)) (q (w 0x57c0d74c4f962a 0x103419e806d10f6 0x2b4356847f08f6 0xe9c4bd87d1099e) (w 0x2c0ff89e70956 0xdf45c585570bae 0xbcc0ea814504ee 0x4d409e82ef05f6))) (q (q (w 0x18bc06681031062 0x4ba4bdc20d005e 0x2bcc2ef84a308fa 0x1be443d412f815a) (w 0xac44ab868b02be 0xffc1fe81ff0016 0x22e41b188b7081a 0xd0c09784a10bbe)) (q (w 0x7540a28afb0b02 0x4d409e810305e6 0x4be17d82ed0a76 0x1be660183d31601) (w 0x6bc580c3d90a19 0x1b437c840b00aa 0x7fc07f833d0016 0x9dc05686ad12ce)))) (q (q (q (w 0xdea356c145041a 0x250c0ea8145041a 0xcf403681ae86f7 0x7fc0058a1b00db) (w 0x22e4242848112ce 0x20c435684a10bbe 0x7c426644858206 0x1214356c1ff099b)) (q (w 0x25ec29d812f06f6 0xbb4418813d026a 0xbc10682770206 0x33417d82f30c5e) (w 0xc26687c0825f 0x13c45fc852f0f16 0x20e440681ff15c2 0xdee0ea8145105a))) (q (q (w 0x1f445798a1905e1 0x121650b8c4d06fa 0x27041bf8af31431 0x6e237cc2f1139a) (w 0x1cac0af88a506f2 0xff44ab85330d16 0x22dc158840d07fe 0x2c267836303fe)) (q (w 0x12a425289c10956 0xd0c37c82cd0bb6 0x9dc57d848517be 0x3340ea8145041a) (w 0xbcc17d837b025e 0x2272242c02f0c5e 0x285c1be86bd0bae 0x1996332822c8df3))))) (q (q (q (q (w 0x22944bdc20d1919 0x18bc0ea86650e56 0x295460d84ce8ccb 0x27340028b77012e) (w 0x1814423409785e2 0x2f4444888551383 0x129425581ff099a 0x9dc4b2820d0bb6)) (q (w 0xe7c1d484a695e7 0x1ac06143a98076 0x2bee00583a90122 0x1be43328af3012d) (w 0x9dc097837b090a 0x18bc01781d5028a 0x25e17d82f3019a 0x1fc3c681730f0d))) (q (q (w 0x25a066c1bb036e 0x7fa04bc63105ee 0xdd44fa858112a6 0x3b420684eb015a) (w 0x1c7c0a585330a5e 0x40c351886f0d2a 0x4be3058a64815b 0x12fc65f887110be)) (q (w 0x212a1bdc1d5028a 0x2244242c6030c0a 0x7fc2668bd1197a 0x10c4532881c8ccb) (w 0x108e106842292a7 0x2162579cc6910c1 0x14cc3018cd90826 0x21bc38f885519ce)))) (q (q (q (w 0x9dc4b28c090846 0x300e03f86a896ef 0x2b4a3c5c4310f16 0x9dc3c5837d1452) (w 0x281c2e14a29841a 0x3b4158840d13ea 0x40c0a581ff0a66 0x149c1fc49f58bf6)) (q (w 0x15641b389f5197e 0x281e2758145151e 0x6bc4b084e70945 0x17141398581073a) (w 0x306e19e82b112ae 0x30dc005818300d9 0x14cc0768c3509f6 0x281c1bd814b03fe))) (q (q (w 0x1bfc38f8cc509d6 0x1a8c352886f0d2a 0x2c2c09a813d0376 0x83459a89530dc6) (w 0x40c01781d5028a 0xbcc04b853d05f6 0x2e2c418437b85de 0x306a503c53d0dc7)) (q (w 0x14cc07684eb081a 0x1a5438f814b0a5e 0x1e6260dc6a310de 0x1fc3ca879713ca) (w 0x7d460d8c4d8376 0xac44ab827106b2 0x7540a2820d03fe 0x1e5c3058c029837)))))) (q (q (q (q (q (w 0x306c25f887110be 0x18d450389430f16 0x7540a2820d06f6 0x25c17d8103005e) (w 0x27d21bdc2ef05e6 0x1a5438f852f09d6 0x133421186a310de 0x2b5c08181d503fe)) (q (w 0x108e29e8aa50ab2 0x30244fac48510a9 0x254c21181ff099a 0x40c0ea820d166a) (w 0x258427184a28847 0x2e2c2c089bd06ea 0x108c1a186351062 0xbec017837b056e))) (q (q (w 0xbbc17980970a7a 0x2264302879686f7 0x1c7c45385331656 0x3134211c86f0d4e) (w 0x4f456b8c071452 0x40c0ea820d0f16 0x1e2e13b89650a7a 0x335a4a9c6ad16ed)) (q (w 0x21cc0ff852d099a 0x8344a984bf197e 0x217a4a9c1d5028a 0x224c4af86050c16) (w 0x84061496190f6 0x1ac4b0840d080a 0x133400583bb0122 0x8340ff8665055e)))) (q (q (q (w 0x2e2c56b827712ca 0x20c409a813d12a6 0xbcc177837b0f16 0xbc0ea81450a7a) (w 0x8617d8103012e 0x1e5a1bdc18309d1 0x1fc3c5c7950c06 0x1c7c45288870376)) (q (w 0x11cc4cf49538e56 0x285c1be8a19094e 0x14f45c583bc92c3 0x18d41fe84e8877b) (w 0xef45bf8bdf0b8a 0x11ec1b181ff0562 0x12a4252839b099e 0x1c00480e501d2))) (q (q (w 0x17121decabb05e2 0x112c21a84a90a9a 0x7fc1588c5906c6 0x2a3c0a2827712c2) (w 0x2adc3e54a198a7a 0x2154301881710c2 0x170420685851126 0x12942a684ab152e)) (q (w 0x3164266844b0952 0x14f40a2820d03fe 0x153631a8a19056e 0x10b450b845715f5) (w 0xadc2a68b3503fe 0xef410c86351432 0x28222a6c14505e6 0x26dc15884a708e6))))) (q (q (q (q (w 0x8745ef81ff005a 0xbcc41883bd0a9a 0x25c01082fb04ee 0x15360a281d5005e) (w 0x20dc57089e51069 0x319441648359072 0x20e457084311066 0x21744f28858905b)) (q (w 0x14cc2098cd89413 0x282466b4a198a5e 0x1f3250cc52f1432 0x20644318cd70006) (w 0x27944154a2983aa 0x180c3ca482b904e 0x214402488550416 0x6e42c18201050a))) (q (q (w 0x1c9436088a50e96 0x224c082810b0e56 0x2c2c5e58c070a66 0x259429e82e115ae) (w 0x25c17d854d04ee 0xa024c20d03aa 0x205c43087cb09f6 0x1c7c51488870c06)) (q (w 0x12fc66b400383aa 0x13340018ce71432 0x83405982f303fe 0x25c0a281d505f6) (w 0x12413b854d12ca 0x82e1be8c4e8093 0x1534418853d0092 0xbc04b802105f6)))) (q (q (q (w 0x22342108bda8043 0x215450484851126 0x75417d820d15ae 0x9dc2a68965012e) (w 0x13ec61140498042 0x21d4446861f04be 0x335c50484850ef2 0xc56b825f8a5e)) (q (w 0x2cc17981ff099a 0x15344b280210092 0x754106827705f6 0x2cfc46e4003812e) (w 0x227454489e7156a 0x160c1be8ad3162a 0x1266398aba8043 0x2aec4c9867112f1))) (q (q (w 0x2aec01689788167 0x144c42842858aca 0x153645388cf0f22 0x221a001c2f70005) (w 0x8344f0871f193a 0x2f4464e88908acb 0xbcc0ff8565099a 0x18cc0ea820d10aa)) (q (w 0x514001809705f6 0xbc1778a068ce3 0x1f4441a4795812e 0x25845c5489d8c66) (w 0x19c444e8795106a 0xbec017820d04ee 0x51400180970a7a 0x1f4417789608ce3))))))) (q (q (q (q (q (q (w 0x19c459a88311716 0xbc13b853d0c66 0x20a2338c003012e 0x4be426885f025e) (w 0x121453289af1119 0xbec0ea8103025e 0x335c2668796825f 0x182c4498891082a)) (q (w 0x182e426885f1052 0x182c2428ac71385 0x7fc5ef82b1041a 0x83409782f3106a) (w 0xbec01781d5028a 0x6ea097c0970ce2 0x254c056852f1106 0x9dc0818665027a))) (q (q (w 0x514017883503aa 0x2b604b85fb041a 0x1712097cb35025d 0x7fc0568bdf0562) (w 0x224c20682f3106a 0x27d409789430c66 0x514106867105f6 0xc04b802f03aa)) (q (w 0x4be1778582815b 0x277c319856510a9 0x12164158828827b 0x1c7c4438c9d10a9) (w 0x7fc09e84cd1432 0xc17d820d05e6 0x277c0a281d5012e 0x282442d4003815a)))) (q (q (q (w 0x20c429e8020827b 0x18cc105882c8acb 0x14f410545fb8a7a 0xbec00185651062) (w 0xe0568097005e 0x22643c98bdb0c31 0x133412f45658f2e 0x229c46782f303fe)) (q (w 0x182e3f782fb13ea 0x182c2b285130279 0x229c44388cf0eba 0x1fbc17d89f51126) (w 0x834056800304ee 0x4f2001c09703aa 0x216a04bc4850826 0x20a2056c8590c06))) (q (q (w 0xbdc001460b981a 0x186617d8ad68007 0xdf425340038006 0xac4564887a8ccb) (w 0x7fc42181730b26 0x25da338c0731032 0x2cd464e8795910e 0xbbc33886e31057)) (q (w 0x14f4106810305e6 0x156c315862905ee 0x10b441446718462 0x22941848bf50f2e) (w 0x170c20685330e56 0x7fc42185930562 0x2582184c0731032 0x20ac4188b8b0fa2))))) (q (q (q (q (w 0x156c33882f30612 0x9dc17b862b0462 0x19c6314853d041a 0x8c4184855b0f29) (w 0x250c17982f70c56 0x1cc106867113ea 0x75401780030c52 0x1cc56b80030c5a)) (q (w 0x57c43e43098006 0x14cc03686718e56 0x8345e581f51616 0x108e21180cc80db) (w 0x12363e2848d1075 0x216c42188d30f99 0x1dcc25446e39052 0x18a40014773894a))) (q (q (w 0x20b61be88a29057 0x14f417d82f7025d 0x1542097c82b0612 0x2a2a41ac49b074e) (w 0x282c65788270d4e 0x133406186e300f2 0x9b41ac806d104f 0x7fc19f864b04e6)) (q (w 0x1184219847908ea 0x277c10680490cb6 0x2244505860a8093 0x25442cb864b09d6) (w 0x113c07380dd06ca 0xcfc4ef820d0092 0x20d455a8b1f03fe 0xea4100862b05e6)))) (q (q (q (w 0x14f417d85830432 0x834413404985ee 0x19c40d7406d93be 0x2f2c0fa8b0b0a66) (w 0x9cc136835900da 0x11fc23d84330c96 0x1dcc1cd850306c6 0xcfc02484a50952)) (q (w 0x80410c83a903fe 0x14f4106862b0b06 0xbdc17d82f313be 0xbc0ea81451062) (w 0x4bc001882b0612 0xbec10588308093 0x14f4017812f0092 0x12630c83091056))) (q (q (w 0x1e54045855d1041 0x13343718caf0e82 0x224c44886a71796 0x27d40ff862b114e) (w 0x83417982fb05ee 0x294a036c2770fde 0x104c45381030e02 0x32fc4fa808b14ca)) (q (w 0x9dc3f7887315c2 0x83403682fb0956 0xc2400181d5028a 0x203a036c0491056) (w 0x105c2fe40dd8f72 0x7c40d5412f8a06 0x1d041b7848c8737 0xe6a1d4c891197a)))))) (q (q (q (q (q (w 0x57c07683a90682 0x1a5c52e814b0846 0x1fbc44884eb114e 0x372076c1d504ee) (w 0x101c0d78079134e 0x27341df80e501b6 0x1c004859704e6 0x13ac32580b303fe)) (q (w 0x3b4081812f11a2 0x2244353840d0c56 0x75441888a71126 0x27d417982770fde) (w 0xbec56b82fb05ee 0x834415804900da 0x18b41848003005e 0x25ba001c7df0006))) (q (q (w 0x7e415a802f8aea 0x157430287948093 0x2ce13682b880db 0x21543c889350f8d) (w 0x36e42b881310a6 0x216c66b8c210f2d 0x108414e8bf081db 0xbe43d643098aba)) (q (w 0xea614e8b1a8737 0x105e507898f0f85 0x2072211c41507f1 0x221c38f8b071782) (w 0x15942108cdc8867 0x221c3ae88911126 0xc1cd444f93ea 0x2f445708cf28007)))) (q (q (q (w 0x211c3088830891b 0x36e57080da8a07 0x15d666b860315e5 0x165e61a84fb186d) (w 0x226a30cc8911126 0x18646628cd109f6 0x1866443871f12ba 0x20ca338c1df0f59)) (q (w 0x1f22371c7af0962 0x1be23c1c7830842 0xc317848d0276 0x224a37cc27712ca) (w 0x24223dccbcb19f2 0x145c405481d82ee 0x140c4484517901a 0x224a405c78309f6))) (q (q (w 0x32ea281c80b0a06 0x20e4427885d0c22 0x1fbc281880b8f32 0x12c43e0450384ee) (w 0x2b8428147c18f36 0xc243c0450392ba 0x21c4439874b097e 0x2172184c66101da)) (q (w 0x1e0a413c7990752 0x20ae448889309f6 0x1fbc42e8c23104d 0x123c3cc482784ee) (w 0x1e4a247c82b1126 0x20543e485ff0582 0x3b424785a510ba 0xb065e88cfe81db))))) (q (q (q (q (w 0x7240cb8cfb1435 0x33f41608cf70136 0x2b8413b8965091a 0x2e32160c18f17a2) (w 0x2345764799811a 0x21f609b8a72906b 0x30c443e89d30015 0x4ec0e5488383d6)) (q (w 0x163c67b489d8636 0x234e44888d199fa 0xc0f28c310015 0x13462081ac9213) (w 0xbe417981770392 0x33aa49ac1e51862 0xd644ee82b119f2 0x196432a81ff067a))) (q (q (w 0x5ec4d082f705e6 0x24d44848137038e 0xbe4570800303ca 0x17645a3495185f6) (w 0x278464986b292a7 0x198444386ff0e3e 0xbe44a9818f166a 0x71c0bd89a105f6)) (q (w 0x7940e5802505e2 0xc49a8909026e 0x2b3c1ac466192a2 0xd7c28681ff067a) (w 0x2a0c22684cf01fe 0xbe41798661094e 0x5ec61882f705f6 0x4dc0e58027038e)))) (q (q (q (w 0xc49a890903ca 0x1ace01a87ec8cc3 0x175c4f7848706c9 0x17842a988bb0b8a) (w 0x215430f861d0ab6 0x33b4297872310ea 0x25743178bd10a22 0x132c57083570cc2)) (q (w 0x422243c2f905f6 0x241c0a58641033a 0x206c3de880f0d32 0xeb439587210f46) (w 0x1614345852f006a 0x255c5e8848d03fe 0xbcc24389430c5e 0xd5c330895d05ee))) (q (q (w 0x42617d82f915c2 0x9dc4b2865919d5 0xd437c848f1796 0x257413b89651026) (w 0xbec17c8ae10cc2 0x209c359882a891b 0x42424688ad0fde 0x6fc57080fd14ce)) (q (w 0x4ec09882ef0386 0xbcc00182770206 0xbe4330895d05f6 0x215c55b87c68213) (w 0x132e20685851026 0x187c2ad85c50b82 0x14bc391887510aa 0x2574570868b99da)))))))) (q (q (q (q (q (q (q (w 0x153c44246b397a2 0xbc437fc4a90ee6 0x2c166845915c6 0xbec17c862f0d66) (w 0x1ace08483570cc2 0x20ae10e8c7905e1 0x42417b82770d66 0x9dc246882a8d67)) (q (w 0x1bfc4e6482b85ee 0xb3422c8ae305e2 0x9dc359882b0016 0x1ace08482fb05f2) (w 0x25743178bd10d15 0xbec570866106ae 0x2d1442b468b85f2 0x20ae39089070f8e))) (q (q (w 0x10d42a5836318b1 0x16142e18a950b82 0x2282442cbd11056 0xd8c3b949098142) (w 0x170c54a85db086a 0x20ac442858505e2 0x2f441ab82fb05f2 0x14bc40988858c5e)) (q (w 0x18bc5e882f912ba 0xbcc17b81ff0cc2 0x424359868b1212 0x22143a349358006) (w 0x7fc484893513c2 0xbec17980030c5e 0xbe4330895d05ee 0x221634586b30212)))) (q (q (q (w 0x25742e284cb12ad 0xbdc5ef835705f2 0xbec34588850212 0x16c39c44cb8cc2) (w 0x16140ff8985116a 0x18bc5e889e11056 0x123440986fd0df2 0xbdc17d82f30006)) (q (w 0xd5417c866112ba 0x1a2e26586b306ae 0x1f1237cc5db16fd 0x215418886050656) (w 0x8b4247872b0d0e 0xd413b87ef104e 0xcac5d18646845b 0x8b44388cd11136))) (q (q (w 0x1be405088b502be 0x1fb401a85030c5e 0x8743f782f10576 0x42435984cb0d16) (w 0xbdc17d800304ee 0x42617c866112ba 0x3f424385db0e35 0xbcc17c8661000e)) (q (w 0x42409b821905e2 0x17742aa40fd8006 0x2a4c1c1871b074e 0x86417880fd091a) (w 0x3f60018109026e 0x29c0e6862f032d 0x2c1a116c007000a 0xd440685170eea))))) (q (q (q (q (w 0x20aa1d3c8ad0866 0x11344098877155a 0x27844d884a70952 0x18bc5ef8bd1032e) (w 0x25744a1822d074e 0xbc2116c007000a 0x73425480250bb6 0x140c31781971362)) (q (w 0x3f411687ed006a 0x4240028007026e 0xbec17c800306ae 0xd6207ec66105ee) (w 0x7fc084c2b118ee 0x21d442a861f0ab6 0x2b84676852f0e46 0x1c058422d97a2))) (q (q (w 0x72c02a81971622 0x18bc116813b038e 0xbec179800304ee 0xbe4330895d05ee) (w 0x33c424743a781fa 0x20c44b28813006a 0x257417d827715c2 0xe9e1d382f90cc2)) (q (w 0x1540588b110015 0x1c5e9871a8867 0x71c0e580550866 0xc13b83a70276) (w 0x8b21d3c0fd0cc2 0x2f1a116c95d0c5e 0x65a10ec007043a 0x18bc0e381cb00aa)))) (q (q (q (w 0xbcc11684878276 0x87433082fb05f2 0xc17b80fd074e 0x1154541422d84ee) (w 0xd42438502891b 0xe9c10e822d0fda 0xc13b866101fa 0x3f617b82fb05f2)) (q (w 0x21d4676861f10a9 0x170c206852b0e46 0x2f4408482710ab6 0x2a44570839712ea) (w 0x1b74084422d856e 0x11645e381ff0952 0x18bc116813b113a 0xbdc17d82f905e6))) (q (q (w 0x8b600180fd03d6 0x1e6400581871641 0x234a1d3c1eb10fa 0x9dc4b28bd119da) (w 0xe9401d448795c2 0x121a01dc0bf018a 0x299c0e5809b031e 0x220c1d381eb10fa)) (q (w 0xbe4116800301fa 0x2416043a585f6 0xe9c0f582f9074a 0x8b400180fd1106) (w 0x1bfc5e3422d85f6 0x2274166845915c6 0xbec17c822d0276 0x8b600180fd03d6)))))) (q (q (q (q (q (w 0x7240278c7f0075 0x874160c00b011a 0x3f40f5887d045a 0xbe4179800304ee) (w 0x252430f40fd85ee 0x224c3ae8cd7081a 0xcc2116c8871122 0x205c40c87bd0bc6)) (q (w 0xcc601a87a31036 0x3f400181e501b5 0x2c21d2c2f905f6 0x1ccc50b84e900b2) (w 0x7fa1d3c3630896 0x23b40e683a718b2 0x4ec55e853d077a 0xbcc13b83a50c6a))) (q (q (w 0x3f417b82fb05f2 0x10c407643a78006 0x20c35d448795c2 0x1e2c3058cc5053a) (w 0x186410080ad0aea 0x14f44b285830416 0x121c09d82f704ee 0x73c0f28331074e)) (q (w 0xc17c82fb01fa 0x2ef45ce8a54874f 0xef430c89cb136e 0xbdc17982771286) (w 0xe9c4fa83a50276 0xc0f281cf0662 0xe9617c82fb01fa 0xe943f7830901d9)))) (q (q (q (w 0x79419883a713ea 0xbe40018277039e 0x24f2184c0fd05f6 0xbcc64443a5867a) (w 0x3f406d43a785ee 0x72a06dc2f905f6 0x121e09d81c70866 0x2af424383a701b5)) (q (w 0x9dc001830901fa 0x13458e81ac8997 0x30c400581770392 0x257419880ec8a2f) (w 0x2b8421884cb0a2e 0xc13b8abd090e 0xbdc17d82f905e6 0xe9a076c30901fa))) (q (q (w 0x72a06dc0db0612 0x87609d821d1326 0x26840e3817b0f71 0xd42818517026e) (w 0x2b8406d87ef0fda 0xc2407689f5043a 0xbe4179800304ee 0x36e07e82f705f6)) (q (w 0x57c3ca8c711265 0x3b65708b350862 0x4de01a898d0661 0x3b444e89310c69) (w 0x26c53381c7026e 0x9bc2ad803b011a 0xbe41d389750212 0x21f407e82f705f6))))) (q (q (q (q (w 0xadc00181eb1522 0x21f428b40ed81b6 0x277c469430983d6 0x61c0e58bd10136) (w 0x4dc0f581311642 0xbdc06d80ed0612 0xbe4570800305e6 0xb0407e82fb0862)) (q (w 0xbdc06d81eb10fa 0x4c617c800305e6 0x12ac2428097126d 0x12a425289df06ce) (w 0x2f4410e80e71622 0x71c0e5893100f2 0x4dc098813b113a 0x36c0f580ed0612))) (q (q (w 0xbe417d82f701fa 0x25e001827705e6 0xd1c2ad8aab092d 0x1c7c3828bdd0c3e) (w 0x36e297872310ea 0x217c41b87091085 0x316a06dc43101b6 0x91c0ff40ed8b56)) (q (w 0xbac0e683210162 0x3f6186834b179e 0x7dc2f4832d165d 0x44c61481670cf6) (w 0x1f3442f88430536 0x187c43187970f66 0x1e42e0827f0ab6 0x734100823b04ce)))) (q (q (q (w 0xb2c0c28ac50642 0x44e12981030196 0x624098c0a10399 0x3f629e80fd0016) (w 0x2d1c178831d0399 0xd1c1b641878432 0x3f408987a7106e 0x36c08181ff030e)) (q (w 0x221c179835506ae 0x1c8c360887501da 0x10c4297872b0e3e 0x7a417d81cf15c2) (w 0x18c429e82f70a7e 0x25c3198bd104ee 0x121206dc00303ca 0x2e4c48483670846))) (q (q (w 0x306403c813b0016 0x2b14631832081fb 0x221c3c580fd0596 0xc60c80790276) (w 0x215a07ec6fb012e 0x195442a885312d2 0x1c8c360887501fa 0x3f6297872b0e3e)) (q (w 0x1c7c3c586fb0845 0x2cd44f08cbf0c32 0x12ac253836706fa 0x7041aa86fd01fa) (w 0x4ec0c38c1900f2 0x14f43198bd101b6 0x7a417d81e5039e 0x36e04b80030c62))))))) (q (q (q (q (q (q (w 0x151207ec3d509c1 0xb84629411384e6 0x86601a8310830f 0xc52123c0350625) (w 0xd41874273806a 0xa6e3078acc84ff 0x32b2160c5150d35 0x78c4e943098a36)) (q (w 0xc4601a8b4c861f 0x307a189c60d0d3d 0x18542c84315869e 0xdb630788ae8663) (w 0x2f921d3c6671345 0x185452843d58c12 0x12160ef85388847 0x2fe2243c52313e1))) (q (q (w 0x168c39344cb8a2a 0x140e1a78a2689c3 0x1dea28bc52311f1 0xd3435f45238a2a) (w 0x151601a8a348a73 0x2aa22aac66b1101 0x18343a9451b8a36 0x164601a8ab88aeb)) (q (w 0x27da2eec66d1635 0x146429645e98a3a 0x460e980108a33 0x2992296c667113d) (w 0xd459345258a4a 0x1a2e28a87088cc3 0x297a34dc5ab1671 0x7a4465469f83f2)))) (q (q (q (w 0x1aee0f2874e8d67 0xdb2198c34f0661 0xd341ea436d806a 0x108e1a7842287ab) (w 0x121a248c6670921 0x19b427044878c2a 0x140e30a850289c3 0x15d228bc6150a2d)) (q (w 0x250c2c8451d8a3a 0x14661a885188aeb 0x149228ac5150a59 0x7ac06d452586a2) (w 0x36e04b84470006 0xbb41908b7b12ad 0xbdc179835706aa 0x25c17d80db037e))) (q (q (w 0x1a6c41442ed8006 0x164620a83f68a5b 0x165e29985970a5d 0xd1a21cc3610871) (w 0x1efc2968bdd1922 0x26ba34dc94317a2 0x14b45ee83471922 0xc8416589731286)) (q (w 0xbc2296cae1039a 0x1a6c00583bf177e 0x7040c48185063a 0x1654133852d02be) (w 0xd5c1aa895703fe 0x1c7c37d82f705e6 0x250c5e888910a5e 0x27d457082ed0c66))))) (q (q (q (q (w 0x25c31882fb01b6 0x7a40f581e5039e 0x2b1c34242ed8006 0xbdc1ab86fd17be) (w 0x4ec4a1863317a2 0x27d40e781e505da 0x25c31882fb01b6 0x36e04b84470006)) (q (w 0x23940e386db0395 0xc76210856485db 0x15441b383f91045 0x1e42223c5b70ab6) (w 0x311c429452d8842 0x214442a87c710ae 0x2594218848f0f22 0x73c247cae104ee))) (q (q (w 0x18c40f481eb03ca 0xbec001809701b6 0x71c0468a668acb 0x21f4492887d0392) (w 0x123e4ae848e8d37 0x6b41ac826b0571 0xbdc0bc83351862 0x9dc24782f905e6)) (q (w 0x159417c82fb01b6 0xc34d8003012e 0x25c3188565012e 0x6345b88c18891f) (w 0x2a2b2c13b0382 0x2e4c2cc89b1130a 0x1a6e45a813b0cb6 0xb2c05885fb1399)))) (q (q (q (w 0x122413b80070012 0x17ec319869a8bf7 0xbcc17b813b116a 0x7fa2fdc2fb0dfa) (w 0x196c1788319066e 0x6340c481850aca 0x7940e7813b0bf6 0xbcc17b81e903d6)) (q (w 0xc1aa82fb06ae 0x36e24780db012e 0xc6654180271619 0x4ec04b80db05d9) (w 0x25c3188003091e 0x20cc61487c8812f 0x2de206dc859107e 0x224c3a087830842))) (q (q (w 0x18b404b42ed9122 0x3b62d480ec866f 0x1e1c14e855d0bb9 0x123e40a88111032) (w 0x8c406e855b07e9 0x170a2b2c8190c56 0x10340ff85dd8b26 0x18ac07645fb9126)) (q (w 0x1a6e31582ec81db 0x25c13b8965031e 0x7940e78431066e 0xc0f48ae103d6) (w 0x159401a85fa8d7f 0x3b417b82f306ae 0x7940f48ae10d7e 0xcdc04b8003039e)))))) (q (q (q (q (q (w 0x2fb432540ed8862 0xae4059826b0acb 0x18ac176834106b2 0x25940c7889109d6) (w 0x2b842188ccd04ee 0x1e1c0ef87a285db 0x103453a8bca8bf7 0x159427580fd0a56)) (q (w 0x17ec01a88870e3e 0x2cc13581ad02ee 0xd0461883590572 0x2a07ec96512ba) (w 0x333407e42b9861e 0xbcc17c8ae105da 0x25c001827705ee 0x3f60768431066e))) (q (q (w 0x3f417b82f31595 0x3b617d809701da 0x3f624780350a99 0x3b604b862901d9) (w 0x3f2176cccb0e5d 0x7ac4b281cf13ea 0x9dc00180970c5a 0x3a450b89b281fb)) (q (w 0xb4e169800901ca 0x2b4c14180830c15 0xea4395855b0d82 0x2b43c5829d0a26) (w 0x1bf4178869b0402 0x4ec07e8abd05a6 0x7ac17981e5039e 0x3b4316853d12ca)))) (q (q (q (w 0x2b613b8003012e 0x13cc16088d919cd 0xa141be862b17c2 0x1d1c25384a5087a) (w 0x4ec05684ab1136 0x18b40f481e5039e 0x9dc001809701da 0x2f7a056c0970c52)) (q (w 0x2b411880fd85ee 0x25c07680030276 0x129c5b584a8850b 0xbcc16982f10dba) (w 0x18a41188abd0d9a 0x9dc056862d050a 0x7ac076813b012e 0x2b617d800303d2))) (q (q (w 0x10ca10ec2f70439 0x18b410e8abd05da 0x4ec0e381cb05e6 0xa160598358843b) (w 0x3b405686290439 0xe13b8003012e 0x13a204bc26f0075 0xb2c34440ad88e6)) (q (w 0x1e544f28c2281db 0x156c57f8556843b 0x1de447a84b50f2a 0xc84165800a85a7) (w 0xa4c04f81c1014a 0x113a19bc24305db 0xd5c5b68337031e 0xc3f882f7039e))))) (q (q (q (q (w 0x2b840f281eb07a2 0x1bec2f443a983d2 0x104c38f8841068e 0x1efc2978bdd01b6) (w 0xc840af889107a2 0x23c04a800b0596 0x90c1498079013a 0x2f441e881cf0862)) (q (w 0x1b2410e8a08811f 0x73c218808f031e 0x23e5e88ae107a2 0x1ecc421810f0d15) (w 0x23c42f88370fca 0x73c5e881f516da 0x212a047c2f915c2 0x17fc29a884f0bc6))) (q (q (w 0xa3a06dcbdd17b6 0x21d430f8c230bc6 0x144c21087230aaa 0x36e06d8c6118be) (w 0x36c405871d19c1 0x1d5a06dc3d10862 0x1114087871d09e2 0x218c3f287b31086)) (q (w 0x7c406d885f106e 0xd5c17c8ae1011e 0xbdc0e784310752 0x23e1e880030fe2) (w 0x1fb206dc33703fd 0xc72165c0350c66 0x221c4498a090eba 0xf440e784310596)))) (q (q (q (w 0x18cc09b42cb95c2 0x1c7c12f433785f2 0xb2c0f88337110e 0x2b841e881cf0862) (w 0x7c418e425f85f2 0x2244449875d19ae 0x18cc40c80350622 0x97c42f885b109a)) (q (w 0xf4404782f915c2 0x160a047c1cf0862 0x14f4047825f842a 0x23e00187f105ee) (w 0x2092165c4af1019 0xc7643288490b4e 0x8763ca821d051d 0xbb2047c355011d))) (q (q (w 0xbcc4ab81ff04ce 0x1fc4176c2f7055a 0x156c5e883f4866f 0x314405d85c50c66) (w 0x7d415682f303fe 0x10c400183370fe2 0x2b8404782f7039e 0x29b4190433790aa)) (q (w 0xa4419b82eb01da 0xbcc4ab81ff04ce 0xbe417b87f1055a 0x165a19bc003011e) (w 0x178c30e8765119e 0x2154218885310ae 0x73c0f281eb177a 0x169c4af434795c2))))))))) (q (q (q (q (q (q (q (q (w 0x1d9c45281b919aa 0x8b430f87df128e 0x21540928ae10862 0x27405d85c50ab6) (w 0x1e415681cf03ea 0x1e045a584f6845b 0x18f4594810f023a 0x241c46781bb0372)) (q (w 0x1d9c3af8765114a 0x215c41885e30c3a 0x7c442a87df10a6 0x1e41a38125045a) (w 0x161413382910526 0xab4179895703fe 0x73c21883370fe2 0x23c17c8ae105ee))) (q (q (w 0xffc1a5410f8006 0x14f45a385c30ab2 0xa4414a81ff04ce 0x1fc410a82ad05e6) (w 0x23c00182f7021e 0x43e44a8956811f 0x1712047c355011d 0x1cc41ac411d9302)) (q (w 0x23c3f889e3139e 0x87442a422d8006 0x4dc21883d1027a 0xbe413188e315c2) (w 0x278c4e78359068a 0x4f64f18c42826f 0xc3f8822d026e 0x273c0ff4137811e)))) (q (q (q (w 0xbdc3f882ad043b 0xd6452287f0845b 0x23c09b822d0562 0x30cc3de408f8006) (w 0x1fb42ae81f10c3e 0x73c40d88151022 0xcde2d0836e826f 0x1f1209bc1371031)) (q (w 0x224c517889903e2 0x1e540e7855d1846 0x22421a3cae1115a 0x17b42f5825316de) (w 0xd1c42e884903fe 0x22b40e78795111a 0x7c43cb434795c2 0x216c448851319ae))) (q (q (w 0xd4443871f068e 0x22b40e78ae1026e 0x18c417982f905ee 0x63a09bc08f07a2) (w 0x20e21a3c08f0c62 0xb4c3ce434b895e 0xb4e35487d90fca 0x208c3f5809d0a59)) (q (w 0x13c4297436f8b46 0xdbc42e883f0753 0x6ec437871f15c2 0xdbe03c81cf0fbe) (w 0x21bc38f8ae10751 0x245c6778919131e 0x63c1b782d311f6 0x1764178810314d2))))) (q (q (q (q (w 0x1e417c82f704be 0x8543178295182a 0x1fc40e78357026e 0x4de04780030c62) (w 0x2d640ff825303ed 0x17b42b485671122 0xbcc17b86d30c3e 0x2b8445688870eba)) (q (w 0xb4c38e892085a7 0x2b844568347011e 0x218c036884e85a7 0xb4e570834705a6) (w 0x217438e862f107d 0x22b41a3808f05a6 0x25c0ff42d395c2 0x16fc04c887d139e))) (q (q (w 0x257465b82ab05ee 0x4dc00187f1027a 0xcf447f409785a6 0xd6460a8ba8827b) (w 0x25a169c9e3042a 0x4dc16983d105f2 0x23c00186310fe2 0x43c1178b68812f)) (q (w 0x296c5a2413792de 0x1f1c42b8ae117a2 0x1c7c1d44347839e 0x1f7c570852110de) (w 0x204c41e834703ca 0x9c442b8359039e 0x1614133829300f2 0xab4317813716ce)))) (q (q (q (w 0x25c00186310fe2 0x30fc5dc4347811e 0x254c178436f94d2 0xab410a829517de) (w 0x24640b9851a8753 0x2062218c91719de 0xfc43143f587ea 0x21fc30f88430fca)) (q (w 0x6bc275843107ea 0x2b8407b810301be 0xb34672899f05e2 0x4941d4800b015e) (w 0xd640e780bb06de 0x156c206826304ca 0xa542e085c3049e 0x85461d8291182a))) (q (q (w 0x18bc31887f1055a 0x23c04b8003068e 0xc3f8408f85f2 0xd5c1aa80da812f) (w 0x186206dc2f305ee 0x71c44e80ab02f2 0x1bf406d88e50396 0x27d404b808f0276)) (q (w 0x2a400540db87a2 0x16644c240a9929a 0x84c177865b015e 0x3b405482910c66) (w 0xd6417b82f303ea 0x2a3207bc2430526 0xd8c1c384cf0c66 0x25413a859906be)))))) (q (q (q (q (q (w 0xa4c07b809d0172 0xbcc1ac81ff0486 0xbcc5c289e305ee 0x36c04b808f05ee) (w 0x186a04ac2f90c62 0x12fc19b40b997aa 0x25440987ad006a 0x21444e0884705f2)) (q (w 0x1ab43f6409590aa 0x82c117802081b7 0x97a010cad31716 0x14f404b80f785ee) (w 0x58410c420b812a 0x305452c422f8656 0x18c417882d306ae 0xbdc12f820b0bb2))) (q (q (w 0x2540478097042a 0x165457a8580812b 0x33942e2810f0c66 0xbb453e420b97fa) (w 0xbcc17b81ff0ec2 0x20f40b187c684eb 0xb4e03c8c16859b 0x40c2e28a7717be)) (q (w 0x297420686a71136 0xbb639688a70e3a 0xab4105809d12b5 0x169c176420b84ea) (w 0x82c411884710ae 0x20f416682f903ea 0x18cc4fa82ad0fbe 0x23c04b8275024a)))) (q (q (q (w 0xc82092c1cf012a 0xbac05480af0302 0xa4414980ed0426 0x255c0928b7b03e2) (w 0xab41aa82f705e6 0x2a604a809704ea 0x2540548a7d0459 0x30f2054c09704ee)) (q (w 0x24ac055829300b6 0x171445d88bf086a 0xab409d81eb01fa 0x3f405d85c481db) (w 0xbe4177829303ea 0x3b409b8c3b04ce 0x2a415682f712ae 0x3b604a808f012e))) (q (q (w 0xd9421a844b0f3d 0xbbc07e85c5117e 0x99c2ca8c3b0526 0xab431a813716ce) (w 0x23c05480ed03e2 0x8b2054c095012e 0xbdc4ab80a915ee 0x25404b82ad04ee)) (q (w 0x11340cd85de8153 0x2f7c2e288bf06ca 0x165461d82ef05d6 0x14ec09b82f716ce) (w 0xab404780a90c62 0xef2054c095012e 0x2e2c5a380af0276 0x116456a40ed8a7a))))) (q (q (q (q (w 0xea41b7800b015e 0x170c1ac80bb01da 0x7fc5bd824304c6 0x305417b82f305f2) (w 0x2a410a8291052a 0x23c04a8097055a 0x2db204ac62d011f 0x2062054c2f71792)) (q (w 0x240439740ed8596 0x18ac06e40fd85e6 0x20442ae80db07ea 0xd417982f91032) (w 0x25417b89f5011e 0x179c2f2870e81b7 0x1e544468569051e 0xf2420e81ff04a6))) (q (q (w 0x4964fa88911126 0x1f3431584f31085 0x2244289879703e2 0x4de45388cf039e) (w 0x27d409b82f30249 0x23c0e782f701b6 0x262c2f3856281b7 0x2db41298795111a)) (q (w 0x2244449875d0792 0x216440a8311006a 0xbdc06d885b1092 0x73c1e8809513ea) (w 0x25c07e808f0c52 0x12fc1cd4095811e 0x266a04ac855012a 0x260c3ed40db8402)))) (q (q (q (w 0x2a404b40fd8d06 0x3da04ac08f012a 0x25404b86290a7a 0x10e43b940a9811e) (w 0xe1409a82f101d2 0x2c17c80bb07fe 0xa5449f85dd004e 0xbcc0ff8559182a)) (q (w 0x15cc04b82ad042a 0x18a411882f70a7a 0x23e04780950152 0x25614982650075) (w 0x124204bc0991441 0x302054c4f114b6 0x27c45a4037806e 0x177c314864881d3))) (q (q (w 0xd84239810081ef 0x17c535410188c2 0x4060808b7e824b 0x26fa09ac77f06c9) (w 0x222c201835f07ae 0xd8c2128134826f 0x66e2f18aa0826b 0x208a105c99f0805)) (q (w 0x2e62109c8470b4e 0x1c18c422d885a 0x4c60c5813084eb 0x7fa147c0590811) (w 0x170a166c9230e9a 0xe741c342eb93e6 0xbbe587800a85db 0x1fd20c3c1871661))))))) (q (q (q (q (q (q (w 0x4e453940018002 0xbde095809685e7 0x268217cc13315d5 0x8a432843118252) (w 0x8a64dc85710aa6 0x26b218cc2010535 0xefc20543478492 0xe1609c83aa86df)) (q (w 0xe1e1ac896d12e9 0x21521cdc6091001 0x168c42843a98c12 0x9c01184a68757) (w 0x176c36e82f0877b 0x135a178c4a5094e 0x1a841ebc06702e6 0x4ec17843f5931e))) (q (q (w 0x18a40f2851085e3 0x10ce21c8b008863 0x32fc0ef86091121 0x1e2441487f90f4a) (w 0x77c342444f80ce 0x1e443d684150c12 0x113c033880110aa 0xbc43738b35006a)) (q (w 0x298c31484eb180a 0x170c15a82ad0fe2 0x10c428883a513e6 0xbaa15ac6291406) (w 0x144415a83a5056e 0x129215ac4310c52 0x10e423a830f12fa 0xe1415a83d90a1a)))) (q (q (q (w 0xad631485110862 0xfd452b843d1815 0x19c40f84eb0906 0x1fe417d808e85d7) (w 0x1e9433382eb021a 0x280c15a86310fae 0x293a175c0670c52 0x22943ef879102e6)) (q (w 0x19c01a8cc50e56 0x1dac28642f1907a 0x280c52b8c0b08ea 0x301417844318c52) (w 0x7bc175843105e3 0xad428884eb039e 0xbc2175c6290866 0x208c57482fd05fe))) (q (q (w 0x33a417e8ae885e3 0xe944f985c305e2 0xad428884eb05d6 0x18a442b86290866) (w 0xbae11b81fe856b 0x13340f889cf12de 0x144415a8629056e 0x2f2c32242b58c52)) (q (w 0xbc6033880110aa 0x189a218c2b91795 0x111c178855b0ba2 0x4ec14e8bf10aea) (w 0x71c3c887f100f2 0x5dc18786b1188a 0x1bec3a588510016 0x1cac38f87250d82))))) (q (q (q (q (w 0xeac33384310a62 0xbe40f283851046 0xf5a178c067006a 0x1c7c25288d7087a) (w 0x199c01f85310206 0x20f4428841300ce 0x13ac17888230fbe 0x2452178c6290a22)) (q (w 0x19c2218c2fd099a 0xc3c0e387910256 0xbe41c2800b02ee 0x10c43c84385839e) (w 0x1f7c0ea81d70f5a 0x18a428882f1070a 0x204c31482b510ae 0x189426742b58c62))) (q (q (w 0x8cc0ff82f185fa 0xd7c50183df074a 0x79423d850d07b2 0x2152119c6290a22) (w 0x19c04783858736 0x15d460982828737 0x1fc417d808307f2 0x10ce0338035027a)) (q (w 0x10cc3c8833d198d 0x13842ad839b14c6 0x1b0401a889103ca 0x14bc38f86fb0e56) (w 0x10ce03388510826 0x2384223ca63099d 0x10cc14c8359067a 0x10ce1d581e50956)))) (q (q (q (w 0x2f2c2668431088d 0x113e2668a60888f 0xbfc3d681df0f22 0x221c219839b0992) (w 0x14ac01a83ab0e3e 0x208c03384ab088e 0x144427582331946 0x11ec314850d06be)) (q (w 0xbc45744233856a 0xf641af8a0307be 0xad423d86290a1a 0x20604088bc85e3) (w 0x1e4415581f10189 0x148452787f100f2 0x1f7c41e817317ea 0x13ac297872b114a))) (q (q (w 0x10ce03380350956 0x163c3d684c90735 0x10cc3ef885103aa 0x208c01a84ab09d6) (w 0xf8411982f11946 0x18a4288850d07b2 0x18c440982b508f6 0xad61ec87688467)) (q (w 0x208a178c6130ff9 0x234005439b8756 0x211c309880087b3 0x386070876287c3) (w 0x10ce0ea810d0a31 0x20ea223c2ff089d 0x184c40442f185e2 0x19c59e87c6889f)))))) (q (q (q (q (q (w 0x32545f088908907 0x23cc0db448f80ce 0xd7c56c449180ce 0x144e480891489ef) (w 0xba28cc1f11675 0x83c625402f83f2 0xe0c10b85588a37 0x19c67a83f88a6b)) (q (w 0x15760f7830a8a9b 0x158e42482071005 0x14c22b2c067111d 0x183c42f457380ce) (w 0x180c40345838c12 0x290a2c1c583100a 0xfae03383f107d6 0x1c7c0dc83ef0a61))) (q (q (w 0x136438c88d7114a 0x2eea1f5c06707d6 0x19c0db43f180ce 0x6ee03381ba836f) (w 0x14ca249c0670925 0x19c297453180ce 0x6e603381b88a5f 0x22aa0dec0670379)) (q (w 0x19c26c453380ce 0x135e03384d689b3 0x14aa26ac06709a9 0x19c24b452b80ce) (w 0x12660338498892f 0x136a24ac0670929 0x19c1fb44db80ce 0xfe603383f887ef)))) (q (q (q (w 0x1aa21fdc06707f5 0x19c448459780ce 0x16fe03389e48b33 0x28e22ecc067141d) (w 0x19c44345db80ce 0x1796033888c8bbb 0x1de22f4c0670d55 0x19c516460b80ce)) (q (w 0x191603388a68c33 0x29722a2c0670a89 0x19c55f464980ce 0x19c60338ab68cb7) (w 0x24ea344c0671125 0x19c2aa469b80ce 0x1a1603386848aab 0x1dc218ac0670629))) (q (q (w 0x19c3b746a980ce 0x191e03386468d57 0x29c229cc0670a71 0x19c33046ad80ce) (w 0x1afe0338cce8cc3 0x134a364c06719cd 0x19c59244d380ce 0x1b6e0338c6c8da7)) (q (w 0x25ea036c06700d9 0x19c00146f980ce 0xcde03383368007 0x105a2c8c0670b21) (w 0x19c066441780ce 0x1bfe0338ba4819b 0x1e52384c06713c1 0x19c517470f80ce))))) (q (q (q (q (w 0x1c6e03388d28e33 0x66a047c067011d 0x19c054419b80ce 0x122e033848a8153) (w 0x3152392c06718cd 0x19c5af472780ce 0x1cb6385849680cf 0x61e12881870fa5)) (q (w 0x1262128c2ad0fe1 0x9410f472f91ee 0xa440cf82928e63 0x6dc4c78b22833f) (w 0x1d061db88dc8e73 0x15fa13ac02304e9 0x6a22bfca4905be 0x12f4375474780d2))) (q (q (w 0x13bc2b9474d8972 0x5840dc440f881e 0x119c06b86e08ea7 0x11bc06786e088cf) (w 0x11be22b8a16819f 0x17a23abc2b70fd1 0x31223afc1bd114a 0x5dc0d447618012)) (q (w 0x54233476380d2 0x1dae0f481c68ed3 0x8342d2829d10d9 0x2c4c205420d8366) (w 0x1bfc48284968edf 0x1dc632c86530962 0x10542b987750b21 0x7322c8c65d0ca6)))) (q (q (q (w 0x2f421d477397ce 0xb0c0b08502817b 0x9a413780c88eeb 0xda61b481b084d3) (w 0x44a26dc6a109b5 0x30e20380c300a6 0x44e12e8259048d 0x116a12cc2c31259)) (q (w 0x14e43fb445b97fe 0x91a2bac5751022 0x111424c46a191b6 0x105c39c880e8ef3) (w 0x1ce627987da882f 0x15421b7c00506dd 0x12623bdca470732 0x173430c477f8e16))) (q (q (w 0xc560b183148b9b 0x2eba3c1c42d0b85 0x13c4297478b85fa 0x1e7e60088308f2b) (w 0xa422a4c5490c4d 0x722398c2930e62 0x104c29847a39222 0x1e9e27984d88f4b)) (q (w 0x2ac5ba86dd0529 0x1ee658c84088dbb 0x1bfa3dfc09b0811 0x320414146ff934a) (w 0x98613083588fa7 0x12c429889051419 0x199c27d86848faf 0x1e9e0b487a68fb3)))))))) (q (q (q (q (q (q (w 0xdac396c72d0c89 0xab414a47e98b4e 0x122e2d1848a8fd7 0x244a3f6c5e30d51) (w 0x19da20dc41b083e 0xa4a20fc32d065e 0x2b4c4da85bd00be 0x4ee04f813b0efa)) (q (w 0x15123faca3f0bd1 0xdb22a2c60f0586 0x200e24b87f991e2 0x1da1f9c3f3092d) (w 0x1de06380c9009a 0x31e08f872f1561 0x214a1efc86707bd 0xdac3bc472f8c1a))) (q (q (w 0x14035803a8ef3 0x1f3c3a987e68077 0x2fa43af406b9036 0x4543b8475f8366) (w 0x9244bf892a8ee3 0xdf41bf89ad124a 0x12c45fb48058156 0x7a43d488051062)) (q (w 0xd44078289039e 0xd9c17086590ca6 0x20164dd840d1392 0x125a405c633031d) (w 0x205e258880d822a 0xac1248c2b0cad 0x11143828498903f 0x18c42b98c110e3e)))) (q (q (q (w 0x20c44fe87c109e6 0xac40f800b0266 0x2ac32c86530206 0x7a40f281cf06ce) (w 0x207e3ef82e10512 0x614005802d17cd 0x2ac40f81cd1252 0x20144dd840d1392)) (q (w 0xa4a402c7df1016 0x20140c7481f97ae 0xab4559843a900b 0xeec1dc877d0c62) (w 0x10ee00581411296 0x1401586330edd 0x7a40f580ab0876 0x1ea43b888448877))) (q (q (w 0x1dc43e548258f86 0x209418987b110c2 0x18cc5ba8bd106ce 0x7940e786310c5a) (w 0xa24004810303d2 0x10ec17081331062 0xc4e1708289075a 0x1e6c3c0865f0f5d)) (q (w 0x235c47a871f102e 0x196441284d90e26 0xa54156862d17a2 0xd9c1bf802d1062) (w 0xb8414481cf075a 0x614005876f02be 0xc4c0e68929031a 0xa240f581e503d2))))) (q (q (q (q (w 0x72a0c2c0ab05c2 0x37e05588cd01be 0x1f7c4028185031d 0xa0c2c8d51046) (w 0xe3f88bb50ca6 0x23a0c2c1851001 0x614189c65305f6 0xaac3b088cc830b)) (q (w 0xc4c5f5443b83d6 0x6160c281b30627 0x6ce20583d30811 0x14ba1e9c72f0e59) (w 0x1e640054713895e 0x1cbe5d681e70e5b 0x1c9a3b8ccb30fbd 0x78c3b1472786a2))) (q (q (w 0x7860f0891c83c7 0x1d4a3b1c6670f29 0x185440b4753806a 0x1e5633687a48f03) (w 0x2512242c4850309 0x199c05445a18b42 0x1e6e30189968153 0x31a2c8c5910309)) (q (w 0x7e401d40c78c2a 0xcde30283368077 0x1c92066c3510199 0xd3c2484351806a) (w 0xfc633583f0869f 0x200a248c3ab0a99 0x180c3f6454d8c1a 0x184630887e88e4b)))) (q (q (q (w 0x1c62269c1d509a5 0x198c0cd47198cce 0x1bfe33586fe8337 0xfaa04ac1f90129) (w 0x18142d043eb8c9e 0xcde33483368b43 0x122a327c6630e49 0xa8c04a448b8cda)) (q (w 0xa8e32e83ea812b 0xfc21f5c1e90391 0x150c1b84663895e 0xbf40f782608cd3) (w 0x144168b628cdb 0x2e3c5c58b4706fa 0x17562ea84a28e4b 0x23e42a866b011d))) (q (q (w 0xd622cac5950b85 0x6b23d2c2a11356 0xbec04741ad809a 0x338c3ec87c0811f) (w 0x26943b142fb8d12 0x64c02781b08f5f 0x2f0c0ff41938332 0x1f2e30485e48333)) (q (w 0xf023f4c3e10d09 0x98c14843c180b2 0x1c00480ae8fdb 0x20164ee83589007) (w 0x213a40bc8bd0fbd 0x54337444f889e 0x209e1cc8434904b 0x1912415c6a70371)))))) (q (q (q (q (q (w 0x1802364c6c9119e 0x23c3bb447d88fa 0x1fdc30988108c03 0x1dde0ea87ac8c27) (w 0x202364c8b30d91 0x1c243cb872b114a 0x2063d981d51052 0x33a20c9c1930355)) (q (w 0x1b7c39d41ab85fa 0x1c2c57084948dbf 0x1cee04788008e13 0xdd44cf828f1379) (w 0x20a61818ce8851f 0x1ef2419c2330c69 0x260c40781630d06 0xacc01c807682c7))) (q (q (w 0x1a8c365836c8073 0x23c1a089d080ef 0x29dc55887ba8d07 0x102402c82ee906f) (w 0x30da02cc35b11ba 0x27ea177c1e503d6 0x2b6c24a425184a2 0x27ea1adc70511de)) (q (w 0x129241ccbfb07b6 0x28c2420c44d0986 0x199c35448458092 0x212e25786888d53) (w 0x1982426c393019d 0x1a22427c6470406 0x1d3a42cc41503be 0x1f823a7c17b0f42)))) (q (q (q (w 0x26523d0c79300fe 0x267c09b485d8046 0x140518346826f 0x21861b38780868f) (w 0x2a22177c2ef0aa9 0x2e3c3be8c170276 0x1daa09dc13915a6 0xbfc50245558256)) (q (w 0x12417f8a308ed7 0x175454748658c52 0x17d445b83650732 0x20e426289f91492) (w 0x214c43283998ae2 0x215430a88310c1e 0x16f43dc45d58c12 0x16f61be8ad31716))) (q (q (w 0x177a2fac1b306c9 0x17541f040e181c2 0xb841f045d585c2 0x17dc07084a48f73) (w 0x1cc29d8ae7089a 0x4344c745f7898a 0x21b60998a1690cb 0x2ac39285d70016)) (q (w 0xdf445180a70142 0xf9446f859a90ef 0x23402684c5086e 0x18bc41983c112fe) (w 0x208a1e0c1c30c52 0x18942ab44379992 0x1fc421b87d30402 0x1cac36086550cb2))))) (q (q (w 0x12ac3268bcb0a62 0x20ce17f82cc8cb3 0x127c00586590a36 0xc341e081330272) (w 0xea426088770baa 0x20c430788530f72 0xea28dc2e10c2a 0x7ac17f8a63184a)) (q (w 0x4e4264800b0a36 0x130443b83c10266 0xc342ea83a90f72 0x214c17086151062) (w 0x3c18c1e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,693273021171997288913306787847),(1,1425471),(8,562982392370028573),(11,2596433186307452462687031917133856),(13,70427603630808318149271692),(16,74962330121229603585056975),(23,1135039612752101545),(26,516155),(27,62871558931738411075223692),(28,524949448326667491403189420177),(29,53199119357152700186869899),(31,37782289530698984778358806),(36,138554640228521),(40,66497856824778177679360139),(44,8523368657784785199302),(49,703177750375228977241928114187),(51,38689020838453646253965344),(53,5801393124645058058744727620288526),(54,38690090848701209247416382),(57,16980582641),(59,1292596318933803030),(64,41875712444610678027329801706508050463),(71,183),(74,52896887902249042893193350),(75,788217356233130129),(84,4612208486017848016928),(86,8117553800061904306330),(89,8855504605810728960144),(90,386607293668238145668508312490921693446161),(92,113647955844436297746661480),(94,8855378519866314465441),(97,586846450401634976841080094856),(99,26297162157928485549760526),(102,708167595791243854139286085654),(103,28110329535413350150782982),(105,133056410730662),(109,837765747488931879),(110,981886983817895994),(111,932341340871843987),(112,9003105606938620543127),(116,7932924206644854997131),(117,673463562802440916150167601159),(118,1117010367815032890),(123,9150679559528766914738),(126,981871590654828571),(128,599232500292500697545736077446),(132,132506721820832),(135,76171477306276163790143656),(137,1414190210337841178),(142,72846267097939996992471174),(146,114363102224523),(150,968386083359498375),(151,9150688575523980214422),(152,986402128519151755),(154,76473708761179823164465352),(155,74962293182698312127078598),(157,41210753665564720753453910325527167115),(158,96218878574749),(177,8043618172539943247899),(194,639039),(195,963870386419859479),(199,1523775),(201,4462669911486872350414054800654482),(202,64684246689392452439261318),(204,102266662412460),(205,37783396492987540009615392),(207,8597218666330316988586),(209,113811198722191),(213,99516406693921),(214,3813538712263482532463274011779211),(217,113813212414094),(218,174244180207748708588369014474763848368159),(219,10551816850933027127318),(220,10551816850933027127310),(221,10551816850933027094542),(222,10551816850382935736334),(232,16443080872),(236,693273021171880193123770572810),(240,87421711753363),(241,8117283551094550700171),(243,87421443252359),(251,222104838832168),(253,623997044361407791259610415304),(257,2176963526717933445159),(260,14352026281799475060742),(261,1085484072322023622),(262,11142342353119804121105),(264,127008761110697),(265,15436726383),(268,1414163272303001626),(269,8523413684433464967302),(270,96768567345312),(276,76171514199764864320585902),(278,1085487920612253835),(279,11585118260681968443421),(280,16980517096),(281,1094496220117393614),(284,1049465169229701254),(291,1414163272302936090),(296,1121528813870252078),(300,35667554700016930777251866),(301,7464233779847732961745848897241160),(303,74962256293718160435437736),(304,103366174007456),(308,7674696810111240904840),(313,1414162721943142426),(314,1089990971020664967),(319,1414163272303001642),(322,72544293780341087542706320),(324,102816552321087),(325,37783101318067910724976692),(327,8892299034010014261387),(333,1396179110363324454),(337,33551086105086521103343642),(339,65289927304997658451706002),(346,132505983885488),(348,716158662213771398),(352,1558295504352665629),(356,103916399616169),(357,963872582959571002),(358,810744151469572235),(361,128104850071567),(373,15637840044),(374,1049465170840576134),(375,4178575043104159973017532298952732),(376,1035947773277429850),(377,968361891486376071),(379,968370137823649937),(380,1094493471136538771),(381,41875022689163267615022616891955331104),(384,16711516313),(388,1288061931101593622),(391,87421711687819),(392,932333094467477639),(393,1294399),(394,10551947467966604615705),(396,1396207701423775799),(397,87420973490319),(398,131956832059503),(408,1396163716931960863),(411,544997684231733310),(417,132506722099345),(419,8486434621845811880075),(420,136354877808745),(421,1135024762164027481),(423,35665340991634048811221014),(424,316948317427429538154762461206),(429,8376927355522734606064547657080854),(430,216059672625224),(436,5111763977344971542020220362399892),(438,1396179110363324438),(439,8043712773423704948871),(441,14462706768234112671750),(444,79167991570447),(445,8117553796212875042955),(448,1040455772629491847),(450,16644489335),(451,623996740063656312877886963864),(459,12684951709),(460,9187573055923462791344),(461,16107815023),(463,13355909257),(466,132502762291357),(467,1711436585663037469),(468,16643973175),(469,16107036751),(474,3320756248072293531654),(478,118761685377159),(480,65590092458818040999895072),(486,96768767647783),(487,118207567044679),(488,16108011631),(489,599201668699031782001530617878),(490,11437526291494759424041),(491,12765561280206010277919),(492,716152614832693382),(495,132505983983792),(496,15436529783),(501,87421510426766),(504,4464643554371590357024),(505,846786654278452288556441452559),(506,27808651527885493341773846),(507,12322920481182758551566),(508,12322920481182758518798),(509,12322920480632667160590),(519,12987084338676909056032),(523,708167595791297905581151739926),(525,213310893596689),(527,1747465378990456861),(529,1396163716932059167),(531,116562259992721),(532,1085481323207401670),(533,954876934080757899),(535,132505379938449),(536,10537345169),(537,34155548960837447029350425),(539,113259361722383),(540,117112015798416),(541,932341340804620427),(547,16711393425),(548,14352084853336527945734),(551,1135033562149388407),(557,599232500292505204447992463560),(563,28110587807869520008265734),(567,8523382168583599734931),(574,1135043461982658740),(577,12765849511132521971771),(578,544992733744537617),(579,3209981194294905790478),(581,4353940556537160777760),(582,1094495120403849351),(583,41210489885282106328056144753622237216),(584,1504334222239252494),(585,12618104419557713788998),(586,12618104419557713788950),(587,12618104419557713690646),(588,12618104419007622332438),(610,136903762043084),(613,37782289566727782803955729),(614,11611119761),(617,316948317427429553549938515993),(618,1558296054712647754),(619,1558296054712647706),(620,1558296054712582170),(621,1292583126337929242),(623,133055739748507),(624,4169432585602442068000),(634,12765709898993713274909),(635,121510666248348),(638,37480131907821365445066780),(639,139103053766856),(640,121510733349021),(641,3209981194294905790490),(642,1040450275608092807),(648,138553297944732),(649,1139509673516597401),(650,37783285817036593185669180),(651,26599578080272879938953242),(652,103365838348433),(654,34760233285634986286137366),(655,316947410474810426097557692478),(656,10551947470165694996494),(657,38688983931454148384645149),(658,38689980015079740278038550),(661,1585337443753328720),(662,9664602193),(663,1585337443753328672),(664,1585337443484827680),(665,1585329197147168785),(666,1040455773166362759),(667,26106183779),(668,4722830383871055749134),(674,38689869474233485082574874),(675,74961997935707891241967775),(676,9187577554025263595719),(678,34759864332729216101965846),(682,118208171557017),(686,9150404814659441139869),(689,8855473083357954695207),(690,316948317427434059349931573274),(697,1585337443753263136),(698,747785303826006048140717056014),(699,1121523315976626377),(703,76171514204273961841918163),(705,136355683680375),(711,4353940558736788152382),(712,3394534210571746811918),(714,1085481873164337325),(715,316948317427298918922094559246),(716,38689980154716071496499232),(720,13208413754460270542886),(726,14352071353534037737518),(734,72846304045475188767637681),(735,4612231017211601027134),(742,316948317648898581471236177970),(746,16174211127),(748,10551803340134145040406),(749,38689980154699576607391766),(750,1860057022767939646),(754,38690090871222506388914238),(756,1945625415687979070),(761,37481017459623294560436276),(762,954876933879414926),(763,616567590700027555275819548858),(765,837753103238774817),(767,9298249016208954138736),(768,12483543103),(773,1891582220159533118),(776,38689426653311919024750614),(777,1035930181091385402),(780,1873567821650051134),(799,7707632599820903830486333428211784),(802,1927611017178497086),(803,38689980154698477364199450),(804,316948317427298918922094592022),(807,37783396492997436956704830),(808,1135044011469701289),(811,963870386017198219),(813,6774859662702258768415709498835023),(815,12987016785231180177425),(816,38689980154698477364133914),(817,4464643554371590348832),(818,1040450275608486038),(820,98531328466168114862940166),(822,103365569912985),(823,213856219643910),(824,4612172451171568713757),(825,216055242899462),(826,216057524879400),(827,213308745809960),(828,220457719136328),(829,222652312666118),(830,224851335921670),(831,224853617901608),(832,15089576277628300705802),(833,9335169492971406205080),(834,38689980154716070959628320),(835,3547451),(836,38689980154713871936372768),(837,316947410068982056475947171862),(838,3547409),(842,3449113),(843,3514649),(844,3547417),(845,2596440616365539814190241200594973),(846,3547421),(847,69519950035413761118060678),(848,1292566082363932698),(851,3514655),(852,37783285817036594326765630),(853,37783396492997435882717244),(854,316948317427429548052380385306),(855,459421591307386920),(856,788217906391629963),(857,118208171548814),(858,1035947225669755014),(860,3350827),(861,120407194837134),(862,981902930159935638),(863,7140032177226189380179675566530592),(864,3547439),(865,3186995),(866,34456525915544701768908806),(867,2892087),(868,337599989490908798379657678150515481362464),(869,3449143),(870,128107534688406),(872,3547447),(873,35665341045677244339658766),(874,3416379),(877,38689869474234035106930714),(878,614088687458253926528391045258),(879,2957639),(880,3099395317538511470598),(881,1080981568514555993),(882,3318091),(883,11544101017),(884,222656742391880),(885,224306009833544),(886,10551929453568162258970),(888,1540278906819895321),(889,4169378540207890579470),(890,3099404326940615180298),(891,27808651491856696322809878),(892,86446239720618525129564192),(893,3383631),(894,14429708351),(895,37783396506504935961264157),(896,3514703),(897,3099417838839008919579),(898,3383639),(900,1062227515003563458440353955862),(901,3514711),(903,38690090871219207451377726),(904,33551049198087576614068241),(905,12987084355170455969824),(906,1040445325188653191),(907,3514715),(908,37783285790002898847137821),(909,39881018436209064592303514724330045502),(910,37783285790004549859655712),(914,69823804979456633566838958),(915,10551893420373096783894),(916,38689684907728950354436127),(918,8080394567646136377478),(919,986376289995923601),(920,8486322025807343861928),(921,995413729243398294),(922,3449191),(923,1103514963975757970),(924,981871586426732573),(925,54),(928,8523382168583667310797),(931,66496823744058005491163275),(933,3481969),(934,224306345377817),(935,986376289995956359),(936,3416435),(937,10551803340134145040398),(939,72843684279018760680095884),(941,1085481873164558512),(943,316948317427267393174611607566),(944,96768768565387),(945,1585335794418778144),(948,230281935322067132098109628426),(949,9187518976440023703698),(951,981898531508961418),(952,10604478497),(953,6899870504772298784910),(954,34759827313132030967144477),(955,10200817695),(956,846786654426093797340089016342),(957,8560329705974331482318),(958,7933036814229268979851),(959,15827837887833084313622),(960,1540278906014588953),(961,1085497266461343889),(962,72846304009446391815987376),(965,56826413423919739589304466),(970,1585329197147611168),(972,986376289995858059),(973,13651153631026661179442),(975,14362787959),(976,8855148803294063091727),(977,6899802946928725049478),(978,96218878574734),(979,1558295503815794717),(983,316950433453563855310338850848),(988,15436013623),(991,936862535235395729),(992,963856092365529116),(997,38690090862212007122681911),(1000,8892371094903123992721),(1001,747788324590704287064929910798),(1003,316947410032070549528281030678),(1004,37783285789998500800626717),(1009,14631010397),(1012,569507428918929321492606337056),(1013,132502896558222),(1014,851277098341736614),(1015,131956831797359),(1017,783712107270357025),(1018,316948317427298931567753478166),(1020,1544797898066550806),(1021,126458199982199),(1025,927828394523099279),(1026,927844888942477393),(1029,1794111),(1030,103367511405016790554042393),(1035,1288116358537748494),(1038,932333094467510411),(1039,1121499123365044366),(1042,1751939288917991434),(1043,941365585509933200),(1044,92919336927265),(1045,15827585656013958889486),(1046,8523373161384681005198),(1047,1135039612819316912),(1049,1121492525758136459),(1050,914318695957930123),(1051,5801219803970142283908184690384910),(1052,1121528813870227632),(1056,1094492921246458006),(1058,1135039612752134321),(1061,316949224417027738095300624416),(1062,230281330858954635311359008774),(1063,2596440616364359078443889547599898),(1068,316948317427416038353009844241),(1070,114363102060679),(1072,1540340479806595097),(1074,86441553675610017862246425),(1075,14832836817),(1076,113813010628689),(1077,113813011112078),(1078,8523364151436311257235),(1079,3383583),(1080,1117019161626460249),(1081,1117024659184681049),(1082,3449209),(1083,601708682565632876907769282719),(1084,119311441690777),(1085,316939249376847164780711198742),(1092,4685796227187843842207020829040662),(1093,981899081869263046),(1099,2892091),(1101,1116978479696125980),(1104,1040449725315334286),(1105,977397681265098894),(1106,3547423),(1108,132503768899729),(1112,136353804632183),(1113,136354878374007),(1116,138555110105300),(1118,1288059732078305294),(1120,968361891486474387),(1121,118211795427475),(1122,102266796662930),(1123,1044962122311065775),(1124,37782916756028488824389661),(1125,968361891486441614),(1126,932341340871843994),(1127,3514721),(1128,4868288383326301785064883735740449),(1131,3383643),(1133,2580767),(1134,1040449725382910154),(1136,1409177),(1138,968376734960574611),(1139,3481903),(1140,932332543839166598),(1141,1121528813870399654),(1143,3383607),(1146,3449175),(1150,2547999),(1152,139099966382240),(1153,1117010367546597430),(1154,2892119),(1155,3416445),(1157,932347937941610635),(1158,11879702681),(1159,932341891634380959),(1161,213310893555784),(1162,12081004697),(1165,13282155690358707970088),(1167,842261101920067731),(1169,12081045679),(1170,102815008776326),(1171,788217356300238987),(1173,932341340804694166),(1175,986402131471908998),(1176,986406526632845459),(1180,3416411),(1183,139104395567264),(1184,2393542236974530736983432948293646),(1185,15435948079),(1189,842269899086880907),(1191,309521584070553923360387235865),(1194,1693419988129865753),(1195,9150670557827942449320),(1196,16107036775),(1198,85772108693537),(1201,8855414550312466382990),(1202,16107552879),(1203,131955691233424),(1205,1040445877024710791),(1206,136351657074840),(1207,1135039612819210412),(1208,1135039609061081257),(1214,968361341193633926),(1215,118208171532426),(1219,6383294111765882896523),(1220,1918659564040838266886),(1221,13872528070710057959509),(1223,10551947470165694996502),(1224,9298275992726473170974),(1228,8486466158039661658246),(1229,837765749099577482),(1230,703177750965524787600633831443),(1231,132505379938511),(1232,932333094467453063),(1236,968387732693991562),(1238,8486322025257252274310),(1242,1040449725315760270),(1245,936862535503962271),(1247,9150670557827942711496),(1250,9298280542513307254996),(1251,9187577558973267247304),(1252,932356186829086879),(1255,12148146336),(1256,9150431837357522288792),(1258,8117346603139205333132),(1259,1094495120471548054),(1260,136905573990569),(1261,118211594494102),(1262,113261577347153),(1263,131955220668463),(1267,1040450275608510671),(1268,37783285790004549457100862),(1269,84628054184646193696653329),(1270,27506161805062804009533446),(1271,127007620407462),(1273,138554371711148),(1276,9187573055923462799573),(1277,1121528813870252208),(1278,316948316615754796060454944790),(1279,8117288055794293702795),(1280,27506272503543844001349638),(1286,12618090910408166268950),(1288,100067236380735),(1289,544755279439118145865691332752),(1290,119861331779735),(1291,1040449725517127830),(1293,114363102093451),(1294,38689020838453646253621274),(1295,34156213174246631775928337),(1297,316945898764084041055226871840),(1298,12654997893409333985302),(1301,126456051392551),(1305,9187577559523492823249),(1307,1121528813870096557),(1309,118761685926023),(1310,114363102478471),(1312,8486475169637500305608),(1316,1121530463808970968),(1317,12765561280205473407007),(1318,981886983818403975),(1322,118761685573767),(1328,16711581868),(1329,2039980),(1334,792729753094414482),(1335,4132561611054912176172),(1339,86441553689108172293513230),(1340,132503836172445),(1341,37783101318056363772248104),(1342,132503701921952),(1343,118761684885527),(1344,12617777201),(1345,118211594018951),(1346,127008760471591),(1347,972895731106177177),(1350,8929206035155875692742),(1351,1085494518957662409),(1352,132503768924305),(1354,132506990485680),(1356,1135039612752437449),(1357,130305953980587),(1358,116008611299462),(1359,98967926177937),(1361,83022926962826),(1363,1040450275608019079),(1367,1845914700889494800027447644577810),(1368,10551929453568162258958),(1376,9298280542513307295960),(1377,10603470873),(1384,932332544577454225),(1385,1044962122311327951),(1390,4169450606598625550368),(1391,819750800968704143),(1392,136353804386393),(1394,1135039612819472587),(1396,16174710961),(1399,932353985255563403),(1400,86441553801713007995387935),(1404,103365905473693),(1406,121510196502728),(1409,139098959585425),(1410,1585329197416046624),(1412,9187564043226314367183),(1413,927828394320977935),(1415,1040450275608486035),(1416,1040449725315375251),(1417,8043712772873949134986),(1419,693273019548548698589418889223),(1430,1121523865262686420),(1433,932333094467453073),(1434,13825335343),(1435,91819355553930),(1437,103365838373009),(1440,1117006520397512823),(1441,96218408689806),(1442,114852675792881974466011165),(1443,127008760782983),(1444,37783396483989687744757812),(1445,1842004685268148230),(1447,27506309392519592814026778),(1448,1085463729074946190),(1449,1859803),(1450,1121528813870342342),(1451,932356186829086859),(1453,936862535235526815),(1454,1035945575462789271),(1456,86871888756769),(1457,972895730300936330),(1458,516120),(1460,837766299459616934),(1461,1117012018761105560),(1465,69520097636387947350704262),(1466,8043712770123626700938),(1469,130304208887976),(1470,788217906391629969),(1472,8080619775119255486618),(1473,932341891634380939),(1475,126456052375686),(1476,7933032306231595032710),(1477,1040455773166624934),(1478,986376289995833483),(1479,69823804979453883109982342),(1480,10805829648),(1481,968382784086392978),(1482,8855432564711244300430),(1483,100061396852759),(1485,12617969311018801094687),(1486,977399330801049742),(1487,1044962121573064870),(1488,108207346889268453679087654),(1491,27506014208585616442236954),(1493,788217906391621767),(1494,986376289995923603),(1495,56826413423925238221193362),(1496,1751932692720738310),(1497,1121523315976298665),(1499,76171514199765414411894955),(1505,12483682473),(1506,995415378779332754),(1509,131955220938833),(1510,138548934844507),(1512,138553096110173),(1515,136901748449451),(1516,4612104892778641981480),(1517,9298248963432396005392),(1520,1117012564556595289),(1521,1751930493697449994),(1529,131957301805227),(1533,1121528814205984944),(1538,16913465473),(1543,14362542169),(1546,96768768655499),(1550,1134992876326101023),(1554,12081045649),(1555,752189109372567687),(1558,932341891634348167),(1559,128106460790951),(1564,96768164479022),(1570,720663362090942603),(1582,132502963167313),(1584,1135026962529230864),(1589,981886983952621703),(1594,16913219677),(1597,126456051982451),(1598,837755296490463263),(1600,131951059410991),(1601,12214788211),(1602,8322482288),(1603,129),(1605,139104395452569),(1611,9663946783),(1612,1253496),(1613,10268385367),(1615,9663946781),(1618,102816149667993),(1620,15436013683),(1626,1116971880478416927),(1627,86871888822305),(1635,103365704147089),(1636,79170139185167),(1637,139099832049809),(1640,1135043455740772441),(1659,927827295346475041),(1662,1080949682677350433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2014693 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc0ba8b470015 0x146e0f281c70396 0x65c22c80e50bbd 0x19660e381cb00aa) (w 0x1e443ec3f91045 0xd9c16780e5039a 0x20c432a84a90bbe 0x183c42982e10c2a)) (q (w 0x249c00542cf861a 0x7060e08b4715be 0x29340cb82cd0435 0x15642bc81c1039a) (w 0x196422c849b0aa2 0xb3a0e0c62f0a36 0x1934298871f0df6 0x12ac26088770382))) (q (q (w 0x20c418687b90782 0x214c1d482e10c2a 0x19640f58bcb0c1e 0x21dc317830d0a36) (w 0xf042ea83a90982 0x20c430788530f72 0xea431182e10c2a 0x21f20e0c3a905fe)) (q (w 0x10dc61c42cf8caa 0xd5c5e582cf00f2 0x9a4402435783d6 0x1e4167840d1796) (w 0x1c7c37d83570396 0x12ac3268bd10a5e 0x72c0bb80b084d3 0x79409e84cd038e)))) (q (q (q (w 0xe0c2a7839f04d2 0x175c2548a6306ce 0x21dc26485d50c52 0xf040e0862f0982) (w 0x183c42987b90752 0x70617086151062 0x1c60f2807113a9 0x21b2134c6710f8d)) (q (w 0x29c050800b08b2 0xdf42fa42cf905a 0xe0e0f28c4486af 0xe7e4f3844d06ad) (w 0x129407085f90599 0xa4a070c09f1766 0x138414c8c150ed6 0x174c41186270ab6))) (q (q (w 0x2c04f80e1073e 0x141417c885118ea 0xc3431785770baa 0x1854418860f10a6) (w 0x3861d481c10f72 0x175c2e885490945 0x1ee41d4862901c2 0x20c430788530382)) (q (w 0x7ac01d40e18c2a 0x17bc0fb403b811a 0x7de2af85610dd6 0x2940948a4d0389) (w 0x7340f28a4c873f 0x23020e6c1390396 0x28dc0cf43c183ca 0x3cc370451b84c6))))) (q (q (q (q (w 0x5340a7807b020e 0x4019856b016e 0x7a437e8c0e8067 0xc4c047818f0512) (w 0x19bc0888b1680f7 0x35c0b38824816f 0x2e9c51186f300ce 0x19e0c2865d0ca6)) (q (w 0x12442f8807d0891 0x11a4375838d0ace 0x2da03ec7590b5e 0x1f45a78165033a) (w 0x19fc03383af0762 0xcbc19682250cee 0x194c4648a1f0c7a 0x16bc5e581cf0cba))) (q (q (w 0x2d9403d818507ce 0x1bec39586991002 0x197c39089070e3e 0x2f440f587910f8e) (w 0x23c0c7828903ca 0x19e26886370626 0x15ba018c03101d5 0x53c0fb85ed072a)) (q (w 0x19dc20f80f10152 0x19bc33d867d0e7a 0xe5453d407d8ce6 0x135c19681490886) (w 0x5944ce80ef020e 0x20045b2807b039e 0x235c395869d0d32 0x1e443e3865f0e3e)))) (q (q (q (w 0xa240f28bd103d6 0x18dc189808f031e 0x2e9a054c06709a2 0x2de0c283b102ce) (w 0x1a6403d80a900f9 0x16c401885870b12 0x197c395868d00ce 0x2d943c884d117a2)) (q (w 0x2f2c0f287c7016e 0x6141f381eb0b5e 0xa240e786370626 0x16c4019808f031e) (w 0x1a3434c80670b0e 0x1f1c3c8865f0e56 0x7945e881cf1002 0x7ac2d78bcb09a2))) (q (q (w 0x63c144818507ce 0x1ec31b8313011e 0x3c405a403196ca 0x41c3378677083e) (w 0x1a6434e800103b2 0x1cac2c48587053e 0x197c56e80b709c2 0xc440087c70f22)) (q (w 0x16bc5e58b6500f6 0x7ac0e7818507ce 0x63c14481e517a2 0x134431b8313011e) (w 0xc637e88308003 0x7ac3c881d9022a 0xce189808f0512 0x23c0c78b910511)))))) (q (q (q (q (q (w 0x12c401840678626 0x164403c881e8063 0xab424283af10aa 0x2dc40088510066) (w 0x15cc39586990f8e 0x7945e88185082a 0x73c32984d10626 0x19c018808f0512)) (q (w 0x18dc189818f0006 0xa240f487ad0002 0xc6189808f031e 0xc2c2f083a11465) (w 0x7f40fc863d086a 0x17144b7858507b6 0xce04786370b82 0xca000c00110a1))) (q (q (w 0x1c844838001055a 0x194c03384150ae6 0x73c001818507ce 0x7945e881e903d6) (w 0xc4c047818f0512 0xc42ad84d10c6e 0x15441ff88268003 0x1cc405d86310a7a)) (q (w 0x7e41218a7d16a2 0x17042e2896f07b6 0x1545d74003811e 0x7a401280af1006) (w 0x29f4199829116a2 0x9604781fd0486 0x1f7c1698a770f8d 0x22cc10985e9114a)))) (q (q (q (w 0x7a40f786e70092 0x94001808f039e 0x94373857d180a 0x1f92012cca50006) (w 0x214c41b89910cc6 0x201a018c4d117a2 0xcc43dd89030dfe 0xc435186cb0fbe)) (q (w 0x199431888311162 0x54c0ad820100f2 0x90c1488b51033e 0xc2ad808f0002) (w 0x32940f781e9039e 0x1b9a018c637060e 0x40128031046e 0x29b2012c6370006))) (q (q (w 0x1eba018c17d063e 0x2044034033897e 0x1eb2033c00b0e2a 0x18dc033807b8066) (w 0x8045c5406789a2 0x21d405c885480fb 0x20631b86bf0e46 0xfc441884ab161d)) (q (w 0xcc3d885e30cc6 0xa343b740a989e2 0x1a2a05acb8b06fa 0x43405a883115c2) (w 0x2a43d9880710be 0x134427880670102 0x160c29e8637180a 0x1f94019879c80cf))))) (q (q (q (q (w 0xc4190824900ce 0x43c16c86310b06 0xcd411b896d0616 0xc2ad808f03ea) (w 0x18dc60281cf004a 0x18c42c180808063 0x252c36e81cf011e 0xc2ad8c050062)) (q (w 0x96012863709a2 0x19442b88bd70e61 0x18dc001808f004a 0x273c53e82ea804b) (w 0x160c03d88548063 0x23c5318c050c62 0x940f981cf0ab6 0x19e31b80030062))) (q (q (w 0x90c4b68571033d 0x940f9808f00ce 0xe31b80030062 0xbea012c5df10a5) (w 0x1fec00086370cce 0x199c27887e88063 0x10342b880010426 0x1344617828d0ede)) (q (w 0xbfc13081cf048a 0x67c13385c30a36 0x19e531808f0ae2 0x10d407f82b5035d) (w 0x30b463581f50872 0x1ee05d8007014a 0xaec243803f0fed 0x20c40c385df0fbe)))) (q (q (q (w 0x1a7c4cf85f708a6 0x18dc05784250c6a 0xc1c001808f09a2 0x10340e7853b14c6) (w 0xc2040c0bb00f2 0x70c10982ed094e 0x1ec04081e50156 0x73c20680671336)) (q (w 0x99c13282610b86 0xbfc0cf851b048a 0xc1c53186250c42 0x23c26885710af6) (w 0x79c3d140318006 0x982033c91f0636 0xb740d3407b85fe 0xa0c10185da8103))) (q (q (w 0x2a62f486c10502 0xd64191884f05cd 0x17a436880a90532 0x19a436f856c8153) (w 0xb9c0198205071a 0x12bc08a89eb0f02 0x1c1439586d10d32 0x2be27887130e3e)) (q (w 0x171a05ac0a70399 0x6e138826f0036 0x1baa05bc10d0e4d 0x166434484ed0822) (w 0x1914467840f0e9a 0x35e0bb86b08173 0x1d4a001c2ad0005 0x1d12075c22f11b6))))))) (q (q (q (q (q (q (w 0x194120858d0d72 0x68432082570082 0x168c20987d88083 0x3be25a880c80cb) (w 0x3c6205805f0edd 0x1022079c571176d 0x171407fc295185e 0x15c41ff8550821f)) (q (w 0xb24185414993f6 0x23c1ac89cf070e 0x596303884a829f 0x1ea20b3c1ad0391) (w 0x17a20bec7b50002 0x25ba0cec8530c06 0x67e04782ad12da 0x1620d0c361051d))) (q (q (w 0x39c00541ad86fa 0xa6c1e6827e83b3 0x7d616186d10d0e 0x7de27684ef1225) (w 0x81617989310015 0x2cca112ccb50fc9 0x19ac298422f83d6 0x95e47786928487)) (q (w 0x24fa130c63110a5 0x23c0fe81f90aba 0x1dc0db426580e6 0xd841ce813680ef) (w 0x18a442941378b02 0xc9415f821884ff 0xa0641586448433 0x229438283f31561)))) (q (q (q (w 0xa0e08f872b0e3e 0x321c2d5808b0501 0x6c41ee8a128503 0x2142144c2dd05b6) (w 0x14041bd428f8692 0x9ec3fa429f8776 0xd342a2860f0586 0xabc664427b990e)) (q (w 0xbfc1c242bb9046 0x2a7c21b42bf811e 0x214a15dc2bb057e 0x18bc42942bf88aa) (w 0xb4e2e485fc8593 0x214a175c5c90a79 0x172416842ed8bae 0xc4e2e4846085a3))) (q (q (w 0x14ba18dcc870a61 0x321c30e431f990e 0xcbe643861e864b 0x214a198cc870c35) (w 0x11444294333889a 0xd362e4845e8693 0x214a1bdc5c908c5 0x174c429439d88b2)) (q (w 0xebe64385b48743 0x18f21d8cc870b65 0x321c32043cd990e 0x107e643857287e7) (w 0x18d221bcc870a55 0x321c2db44438b92 0x113664385968893 0x262a228c5c90e6d))))) (q (q (q (q (w 0x321c4fe4453990e 0x11662e489c488ab 0x176a22fcc870b31 0x321c43d4461990e) (w 0x12166438a1c88c7 0x2a3225acc870e51 0x27e442944e18b92 0x6d664381b48a37)) (q (w 0x1792295cc870bb9 0x321c2f4452f990e 0x14f6643860a8a63 0x19122a4cc870c31) (w 0x321c324455d990e 0x147e643851e8abf 0x1a2200bcc87002d 0x17240fd4561990e))) (q (q (w 0x15ae2e48ac083f7 0x1a6a26fc5c909bd 0x17245ed456d990e 0x15ce64386848adf) (w 0x191a2bbc5c90bfd 0x321c2914579990e 0x14e664385388a47 0x14922bdcc870c7d)) (q (w 0x321c3564525990e 0x162664386608b0f 0x134a2c8cc870d15 0x321c36d44d3990e) (w 0x1b6643806c8b2f 0x4ba010c5c90041 0x321c387412f8b92 0x16c66438b448b33)))) (q (q (q (w 0x214a2d9cc870e35 0x321c1a840f781ee 0x9d62e4827486a3 0x160a080c5c90201) (w 0x8cc42945838b92 0x123e643848e8467 0x15922dacc871111 0xbe44294565990e)) (q (w 0x15fe2e4857e85f3 0x15d2207cc87081d 0x172422d4575990e 0x1516643854488b7) (w 0x18422dbcc870fad 0x321c38945c7990e 0x174e643875e8ba3 0xf4e2e48c8707a5))) (q (q (w 0x173217dcc8705f5 0x321c36445cd990e 0x176e64387ca8baf 0x2ba167c2cf10a5) (w 0x321c05c40af990e 0xce64380328173 0x214a2eec9d710a5 0x321c02045df9082)) (q (w 0x2a664380a88083 0x21621ccc39910a5 0x123442945e5990e 0x5966438164891b) (w 0x6762e48c870339 0x732069c5c901a5 0x79406b41cd814a 0x1dcc0168b9281af)))))) (q (q (q (q (q (w 0x215a016c139000e 0x29401645c98002 0x17a60fc8970805b 0x17be41e800310ad) (w 0x20222f8c62d0c66 0x175a000c7fd0002 0xd1c4be45d787a2 0x215a2fac02d1256)) (q (w 0x40be8855129e 0x18cc5e885d70003 0x17c404785f51796 0x7ac0f281cf0c5a) (w 0x20bec26103d2 0x2f2c04781e9039e 0x843198bd103d6 0x9842f882eb02fa))) (q (q (w 0x2f442b9862d03ca 0x841cd8bcb0c66 0x984175858302fa 0x23c0e781e503d6) (w 0x2a000c62d0be2 0x40bec6b111ca 0xb40be4001805a 0x2f441cd857282fb)) (q (w 0x17262e4883c8baf 0x23c3198c830bae 0x7ac5e581e5039e 0x9842f8862d02fa) (w 0xc14419800a82fb 0x5f4055892b0266 0xb4492802d0002 0xe6c2b882128003)))) (q (q (q (w 0x2c02f890e805b 0x1420bec0ab136a 0x8e44b7405180b6 0x1404782ad182a) (w 0x116e22d8a408baf 0x215c2e484f10c9d 0x17d6319883d0c5a 0x12ac38e81cf00f5)) (q (w 0x16142fa885508b6 0x172418b8ca90426 0xd7c319883d10ae 0x99c316859f06c6) (w 0x12bc180885480f7 0x1ec418851f181e 0x18b431985c9107a 0x1ee423882304ce))) (q (q (w 0xc045bd82f5030d 0x190c08189d9124e 0x92c41e84430ef2 0x20c4133824f00b6) (w 0x13a41b1834c8603 0x99c31589f30b3e 0x6d218bc05b0012 0x12cc2568119155e)) (q (w 0xc0449388550fbe 0x11143bc84ab0206 0xdac18b883d0a3e 0x93c02d824b1062) (w 0xd42ae870b04ce 0x151439d41199026 0x166a0dac7df02e6 0x93c125862b0bae))))) (q (q (q (q (w 0x2002180c07b04ce 0x40c0da80e906da 0x464180883d0202 0x16c01a85310da2) (w 0x92c40980050012 0x211c654807b049e 0x99c11d82131046 0xbd412f407b9536)) (q (w 0x84414a8b7b0b76 0x15c1758215118e 0x107a02bc2670496 0x13cc20a8273112e) (w 0x7ac3e3879102d2 0x20f435880d7039e 0x1b2c18c8c1481d3 0x9cc1cd86d7055a))) (q (q (w 0x3a43ef81730a8a 0x204c04788010586 0x99c11d862d0496 0x3a602d883d1046) (w 0xbac11485f510a9 0x9243f88b35011e 0x161407484430b36 0x20f2074c07b04ce)) (q (w 0x18b442b859b0006 0x3a4133824d049e 0x1d54368829a81d3 0x3cc10088550f36) (w 0xb0c42b82ad182a 0x13a402b843d1002 0x204c4f9859b00b6 0x18cc315824f0496)))) (q (q (q (w 0x1ec54d826701d2 0x23ac14380f280af 0x1db42d887c680f7 0x9421e848311ae) (w 0x67c5e68c150a96 0x204c2eb82ad05fa 0xd8c45c859b0b0a 0xb7402882d90b3e)) (q (w 0xb6c127827f13e6 0x99c1258bc316f6 0x9fc42b805704c2 0x15c164883d00ae) (w 0x15e2ea880080a3 0x1461338a6300a1 0x93c31985ef0499 0x99c2cf8425024a))) (q (q (w 0x95c0a540e980a2 0x20043d682e7097e 0x16e4118410190aa 0x3a4316824f024a) (w 0x93a074c05104ce 0x166c1ed862d024a 0x99c02880e917e6 0x3a616087cc80a3)) (q (w 0x1c6208cc2c31001 0xbfc574412583b6 0x20e41568228836b 0x23d429e421180e6) (w 0xc6a10ac60d141a 0x1c7c21b42318e3e 0x3260ae80c88493 0x57617e83a51229)))))))) (q (q (q (q (q (q (q (w 0x8ca125c8a50a61 0x15ca126c8b10b06 0x18e42b9425789e2 0x99e0e7893e84bf) (w 0x192a143c07f0a71 0x7f41698365056a 0x1f3215ac593152a 0xb4e3f288190eea)) (q (w 0x12bc3ed84450909 0xb6616180fd0a06 0x203c16585230fa9 0x1eda165c8310f7a) (w 0x3f416c85030e72 0x20c416982cb0586 0x192c23a82b481fb 0x54c07e812f094a))) (q (q (w 0x9fc185815b03d2 0xcfc158893f0c5a 0x7e40fe82e100e6 0x994133862b0b26) (w 0x3a6074884281fb 0x107a0a9c2451705 0x162c1f9415b8e3e 0x1bbc1ae86750652)) (q (w 0x88c1c6801906e2 0x7f620c84368033 0x174a132c33b1521 0x203a133c5a504f6) (w 0x183423082150586 0x2a440ef8790856b 0xb2e3d68341039e 0x1b8c1618a251419)))) (q (q (q (w 0x18b43068815107e 0x2834299878c85a7 0x1b3c258870b119e 0x1fc459d85fb06da) (w 0x73c32e82d30b4a 0x200408a862d0682 0x17ea169c831011e 0x73c01a8a111676)) (q (w 0x12c415a42d9811e 0x45416582d305b2 0x23c1a0862d1002 0xad628388310f5a) (w 0xb2e18782f30015 0xc4c285897f0e65 0xad428385090782 0x134040816685a7))) (q (q (w 0xf041698177188a 0x1f7c1a082b5039e 0x169423040818eee 0x99459d8cfd0fe6) (w 0x23c40081cf0676 0x109c21788d084cb 0xb0c13281ff0072 0x1f0408a87bd006a)) (q (w 0x183c0e788310c5a 0xd7c0ed808f1002 0x13dc3cc820506c2 0x32dc66584eb039e) (w 0x2a442d940398102 0x15e40548323028e 0x1e404c87f30b56 0xd41618cf702be))))) (q (q (q (q (w 0x1ef411781c70396 0x183c0e788e50266 0x8d405f414783b6 0xb0c13281ff0566) (w 0x13c08187bd006a 0x2340e481cb0312 0x73c17981470016 0x332c04788010c1e)) (q (w 0x1fe4506414783b6 0x18b43e081150f7a 0x13fc3e181471062 0x200427581db0072) (w 0x1eb40408cb7011e 0x1e1a01cc08112ba 0x1f1a040c7bd03ba 0x74c3e14147993e))) (q (q (w 0x8d63078266840b 0x922132c72518f5 0xbac3bd4267881a 0xad648282428567) (w 0xaa415281d11491 0xa9615689fa83a3 0x2cd442a82510735 0xa1e14e828684a3)) (q (w 0xa760d0842b0415 0xaa604884270809 0xb4e4c7817309b5 0xbac4f7834906c9) (w 0x8c2ac885d0366 0x14c02e81a885b3 0xb863bf855c85b7 0x1d1a17ac3790fe1)))) (q (q (q (w 0xd2c431430183da 0x12bc15a8494861f 0x325c3ef42b590aa 0xac271840a8627) (w 0x23c07181430046 0x8c015836e862f 0x11741b1808f0286 0x6a218bc0e3062e)) (q (w 0x38c551433b83de 0xc5c25083498816 0xa1e14387908697 0x1e4c3d081d70375) (w 0x75c03f844c86bb 0xa1c400435f8f1e 0x1a9c3ef835d06be 0x25945c782650aba))) (q (q (w 0x141548b570fe2 0xf9c0c2820b0696 0x112c250808f0206 0x138c18b82bf05d6) (w 0x28c0788b828697 0xdae1758b8f0b7a 0x88405180f11359 0x8821b5cb6306d6)) (q (w 0xaac5c14221971e 0x244205805f0442 0xa4445836b12ce 0xd8c175808f16c6) (w 0xc5c24e84a109c2 0x3c414b42218696 0xc0420b436b8146 0x134205436f819a)))))) (q (q (q (q (q (w 0x3721b8c1a905b6 0x8140de84d704f6 0x73c400837102c6 0x3761f3818506de) (w 0x6f4400827b1025 0x1a9c38b80dd02be 0xdac3f889430aba 0xf9c0c28005027e)) (q (w 0x38c3ef843d0206 0x1284270847508f2 0x2e2c63d834b093a 0x23c17583170442) (w 0x2c011840a81bb 0x12842708363077e 0x38c06e8317093a 0xefc1a440dd8696))) (q (q (w 0x127425084e106c6 0xdc20b1c34b062e 0x13d43e341bd8302 0x18b40de8205183a) (w 0x6142ae8717039e 0x103444541bd87ce 0x6143168bd10ae6 0xc043c8420587ce)) (q (w 0x11340af807f040a 0x1fc44a181bd0abe 0x58c0028347027e 0x8845c58c7b01ba) (w 0xbac1b1847908ea 0x40c1f3818509c2 0x127404780e3087a 0x1f7c18b834b0942)))) (q (q (q (w 0x2bf206ec26100ff 0xaa403481ed006e 0xbc2034c4270122 0x2d5a0b1c61307ea) (w 0x33426a87f1075a 0x1cac38f88a511ae 0x1034213883d083e 0xccc21e816300b2)) (q (w 0x58e1a5883c80b3 0x214432a8c810891 0x1f4c1008b9f0ab6 0xf9c0c289b500f2) (w 0x9fc22741bd8caa 0x2d5c3f884f1037a 0x1a941d6874b11ce 0x206a0dec98f05a6))) (q (q (w 0xaa20f6c4f104fe 0x7b416981bd075a 0xccc14e843d02c6 0x1f7c03f80dd00b2) (w 0xc5c24e84a10696 0x113a0b1c103011e 0x6b4178827f09e2 0x37402c8163081a)) (q (w 0x12841a587df00fe 0x40c0478317093a 0x113403c840880b3 0xf9c0c281ad07a2) (w 0xb4c40941638206 0x10f45ab83ad107a 0x259412580cc837b 0x58c21381bd0fe2))))) (q (q (q (q (w 0xf9c0c280dd00b2 0x1f7c1a5849d0206 0x128403f8333053a 0x3e44914059862e) (w 0x2d5c07882db1706 0x109c64b40cd8146 0xc5c03f83330fbe 0xa1c1ae40dd80b2)) (q (w 0x2d8406687f106be 0xf442ae86a7039e 0xd92066c3e7030a 0xaa41dc8053006e) (w 0x6b406680378122 0xd2c24e810301ba 0x1fc199829d0fbe 0x1409f83170942))) (q (q (w 0x16440081cf01c6 0xee428740cd811e 0x69a034c2a900d2 0x174286834102a2) (w 0x2d840e783b900a6 0x1e1c1eb878c81bb 0x25942ae871703ae 0x13ac03480dd16ae)) (q (w 0x10f41f38185019a 0xccc14e87df0696 0x4fc18b84a100fe 0x164071808f000a) (w 0xde213803680d3 0x1a430483070449 0x73c400803704c2 0x38c002813f00b2)))) (q (q (q (w 0x1fc19984a1011e 0x267c42e4037862e 0x2c011876e80b3 0xdc1a584a101c6) (w 0xd341644037862e 0x1c14118406988ba 0x217424a840d00ff 0x40c418814115c2)) (q (w 0x33604780e3087a 0xe8c0be80bd0d61 0x2c4a05ecad3171e 0xa404787fb05b2) (w 0x3760158037014e 0x3e61b183b708b9 0x1cc524894305f5 0x1fac20687f1019a))) (q (q (w 0xa41f381850812 0x23c0a080a70056 0x1c22066c03701c6 0x25ac4b2855d138e) (w 0x11dc066896716b6 0xf9c0c2836108e6 0xdc418843d0206 0x38c04781410056)) (q (w 0x12c403f86f0819b 0x214440087ad0a5a 0x7ac06680591062 0xefc27286bb0392) (w 0x195c07c80a701ba 0x23c071843d0282 0x38c4974059806e 0x2a7203fc0370272))))))) (q (q (q (q (q (q (w 0x2062066c0370272 0xf442b940dd81d2 0xefc206899f017a 0x70c0df81b30812) (w 0x23c07183e7030a 0x2f4425080370272 0xbb40668aef03ca 0x127425084e104fe)) (q (w 0x33601b805900fe 0x2f41d186271165 0x10241df8365133e 0x38c0e181bf0366) (w 0xbb41d08139011e 0xdc24e84a109c2 0x3a4577800a81d3 0xdc250813901c6))) (q (q (w 0x33602c80cd00fe 0x160c0d68a490179 0x15c405e40e998f6 0x38c0d68ad30276) (w 0x28424e8139011e 0xb4419040bd806e 0x1cc17f83550886 0x58e26a848e8277)) (q (w 0x15845f084f31135 0x1024206813b02c6 0xf9c0c2855d0e2e 0x4ec4b3888a8277) (w 0x2f44d687f11286 0x7240f581e501d2 0xbac050805d00be 0xd8c23b8333077e)))) (q (q (q (w 0x38c21e807f019a 0xdc09c83ad011e 0x16602c84a1093a 0xefc02e80a107d5) (w 0xdc02c812b01f2 0x164094892f01c6 0x86a02cc03701c6 0x17e047840b0046)) (q (w 0x204c42b82c30f35 0x1d442bf880110aa 0x1264170870712ca 0xf9c0c2805f06ce) (w 0x20c4175843d0206 0x38c1a68473011e 0x23341c0819480bf 0x18ac02c803700be))) (q (q (w 0x23c31982c905d6 0x27245c7405f81c6 0x17c03fc1390942 0xbac02c808f006e) (w 0x12845ae405f8592 0xdc055840b10d6 0x128424c8830817b 0x33621e810306ce)) (q (w 0x3a6205802311d1 0x250c2ae870b019a 0x61402f80bd0fe2 0x16401b80e307ce) (w 0x31ec03f883080bf 0xb24175805f0c1a 0x139c02c808f006e 0xad4050886880bf))))) (q (q (q (q (w 0x1fe4b2851b0016 0x107c05ec27f18e9 0xb8403f89bb081a 0x10f408183e7030a) (w 0xd9c50a8059006e 0xd841c4837b1062 0x1284071805f08ba 0x334382871f0056)) (q (w 0x17e04784a10f3e 0x16402f80e301d1 0x13940e44059806e 0xac20581b3077e) (w 0x73c01b8a9d014e 0x1284577402b80b2 0x1640e7808f0cae 0x2bba02fc0370056))) (q (q (w 0x9fc5e8407f839e 0x7240af883d09ae 0x10da053c0a103c6 0x31145e880dd095e) (w 0x259c28d826104fe 0x1c1449c871f014e 0x1fc06683890e0e 0x11745e2836108f2)) (q (w 0x38c21e8a1506f6 0xac0508005039e 0x17c09588310c2a 0x23c02c8801006e) (w 0x73c5c6405f881a 0x1fe01b80a100b2 0x1fc02f8a1b0391 0x73c01b802b0142)))) (q (q (q (w 0x1334373402b80b2 0xcd4336878a806f 0x17e050838280b3 0x279c4d6824511c1) (w 0x28c0158005011e 0x127c26188a280ff 0x3360f7815c814f 0x1fe05180a700fd)) (q (w 0xa7c1ba84c70945 0x20440b9823481bb 0x1f743ff883b1092 0x20542d0881881c7) (w 0x81c17482c3060e 0x1cd436580e31002 0x38e0478c7b0a7a 0x6c415880551729))) (q (q (w 0x238413582af034e 0x3a60f7835902a2 0x38c012c53b0049 0x2382071c08f118a) (w 0x4fc07480f9867a 0xcea074c08f000a 0x38c1b2848101f6 0x164251836706ea)) (q (w 0x279c1f38185011e 0xee402e80dd0206 0x1fc3f8894300a6 0xac4f380e9027e) (w 0x16604780050286 0xd9407d80f9034d 0xee402980590342 0x4fc0f780e900ba)))))) (q (q (q (q (q (w 0x55c04780050286 0x14e0478005027e 0x238202cc8cf086d 0x1409f81ef130e) (w 0x1409f8151011e 0x9e4106407f811e 0x3763ef87910ac6 0x174c23082c30fa9)) (q (w 0x40c0a881930466 0x3e40af81ef0c02 0x14c03f81830302 0x23c0028143027e) (w 0x23c029839b1002 0x3a6486829281c7 0x3a43f88b0b01c5 0x1fc02a805b00a6))) (q (q (w 0xdc0478005027e 0x23c002813f0606 0xc1c1268192806f 0x6040c181ef02a2) (w 0x4fc029807f01f2 0xde01b808f000a 0xda029c08f00ad 0x23c002813f019a)) (q (w 0x15e1588594806f 0x5e41e8c75002d 0x1fe16e828906d1 0x215442b81df0065) (w 0x38e3d6883d0f22 0x662074c11505cd 0x7941d280f9939e 0x1944079821e81f7)))) (q (q (q (w 0x532079c08f00e6 0x4ee1e4814b109a 0x28041f48121092d 0x14a4208856509b2) (w 0x18542ae87170e16 0x55e24d86b482a3 0x3e20aec1b517f5 0xac33240f9827a)) (q (w 0x58e262813d93ce 0x5f609e886711b9 0x21604281710371 0xb2a0c0c1050d01) (w 0x30a0c2c3c103ca 0xd403b40c38136 0x1de35081b6806b 0x64e27784ed0be5))) (q (q (w 0x65609e84c106ad 0x63c316880b0b91 0x27ec21c8458831f 0x686258831a8333) (w 0x66e27d832b0335 0x10440428be303ed 0x15742b0845f0d4e 0x10441b941ad831e)) (q (w 0x46c1fb83fb0ce6 0x63c2ae844d0e02 0xb9447e81b6836b 0x132401041bd831e) (w 0x74c3f04021827a 0x132417c41bf8f92 0x9820e1c3a90c1e 0xb5c0c941d38c1e))))) (q (q (q (q (w 0x1c7c192831f0ec6 0x1a8c437838b10ea 0x1bb428b84630a06 0x78e0c7811f0c2a) (w 0x1d8c16b83910325 0x1c7c192832f063e 0x6f4351886f10ea 0x7b60c781b708c6)) (q (w 0x6ea0dbc18f036d 0x63c0dc41bb831e 0x8160c782e48373 0xb8a110c18f05cd) (w 0x63c1744225831e 0x8d60c7844c8463 0x27a2125c18f08bd 0x63c2df424d831e))) (q (q (w 0xa1e0c7871c84f3 0x118a144c18f08c1 0x63c295429d831e 0xad60c7852e8553) (w 0x14c2168c18f0b1d 0x63c29e42d3831e 0xb860c7854885b3 0x157a171c18f0ab9)) (q (w 0x63c2b042e5831e 0xba60c7894085cf 0x1aa2178c18f0ae5 0x63c3554301831e) (w 0xc860c78514862f 0x134a199c18f0b0d 0x63c0364335831e 0xcde0c7833680db)))) (q (q (q (w 0x1c6219dc18f0b31 0x63c2d94347831e 0xd2e0c7848a8693 0x15921a6c18f0b69) (w 0x63c3e94357831e 0xd7e0c7864e86bb 0x1f621b0c18f0b8d 0x63c1e94363831e)) (q (w 0x1ae0c7806a86d3 0x173217dc18f05f5 0x63c1ad436b831e 0xdbe0c785da86b7) (w 0x2e2057c18f015d 0x63c05440b9831e 0xdc60c785e48153 0xa02032c18f00c9))) (q (q (w 0x63c0b24281831e 0x6760c7819c82cb 0x95a092c18f0249 0x63c0804257831e) (w 0x97e0c7825e8203 0x542074c18f01d1 0x63c0424151831e 0x1de0c78076810b)) (q (w 0xda0c7c18f0429 0x181c07740378012 0x73600081cc81df 0x2742074c60701d1) (w 0x211429d4215811e 0xde6047838686e7 0x26620b3c00902cd 0xd721bdc3bb000a))))))))) (q (q (q (q (q (q (q (q (w 0x87a1aec0790122 0x16c4d6438383f2 0x141dd89b5011e 0x18ac2eb43878146) (w 0x26d404789ad048a 0x91605180050776 0x28c1dd82ab1729 0xebc14584488713)) (q (w 0x11ac439887119a2 0xb540d582f10636 0x233c14c892305fa 0xf44154874905c6) (w 0x55c495842703f6 0xe24274802b0896 0x21ac5ab8005048a 0xb2463d8407081a))) (q (q (w 0xe1c315808f136a 0x30520abc0a30776 0x26d40028157170e 0x55e04780a30776) (w 0x6dc122c8fd0461 0x204c3ef88010586 0xa2c5cb87de8517 0x248c0d588310c1a)) (q (w 0x1d8414b82010556 0x16c0c8818b0592 0x55c051808f02be 0x273c07c834480b7) (w 0xb32145c2ab1676 0x1e9414588290356 0x18cc31581cf0392 0x13a20d5c0a300b6)))) (q (q (q (w 0x244b38b9500d2 0xeec0518297880e 0x115202dc05b02ae 0xa2c0f98187181e) (w 0x16c155843b02a6 0x101c2068b5706ce 0xb2430686330c56 0x55c41880a30776)) (q (w 0x25ba02dc1ab011e 0x30540a980a3985e 0x2d5c047805b055a 0x305202dc3bb0c56) (w 0x1e6c3f240a38146 0x3b4187811f0586 0x1d5424984991206 0x3b6418860d0e1a))) (q (q (w 0xa5a056c8670159 0x8342bb41538776 0x83442d41579322 0x1e5a0abc99102ae) (w 0x20c20abc1570ade 0x18345a08c7b032a 0xdac08c8812830f 0x1b04030823b02ae)) (q (w 0xd9416981fb07ba 0x112c5ce8943133e 0x18ac02d87f1136a 0x102c0c384070c66) (w 0x23c16483bb10d6 0xbd45584061887a 0x20043ef879103ae 0x2b42bf80ed114a))))) (q (q (q (q (w 0x20c40a9806906f6 0x16c004843d00c2 0xd9c20386330c56 0x23c16483bb0816) (w 0xb0c17a80ea80c3 0x200440987df0f8e 0xa7c5b0806990ae 0x18cc315805b00c2)) (q (w 0x23c16483bb10d6 0x13ac4a182f080c3 0x73c0a084e9136a 0x4c40e481e90056) (w 0x101c206818700c2 0x14164886b0816 0x1fc404783bb0012 0x7ac3cc402b80b6))) (q (q (w 0x1dc417840618056 0x102c2038187081a 0xeec274829f09d6 0xac1168965011e) (w 0x1f7a075c06100b6 0x112c4188499023e 0x102c2038367084e 0x200430782e30e16)) (q (w 0x8b44b2808f0776 0x10f4030805b0056 0xb241dd886b01d6 0x28404883128057) (w 0x28ac5d040618056 0x3ae4a182d90e6a 0x28404880dd06b9 0x156c07540dd9286)))) (q (q (q (w 0x267c10585c506ce 0x1b042ba829901ba 0x2e3c132894305a6 0x14225863305d6) (w 0x1e402d87f1011e 0x3ae1dd82c90056 0x129408181bb0fbd 0x15d414c80dd07be)) (q (w 0xb8c16986a70d82 0x13a40be8c7b1286 0xeec16480eb0c66 0x1e402d87f1011e) (w 0x3ae030802b0142 0x2152076c3ff0239 0x13ac2b5806b06be 0x18405084e9053e))) (q (q (w 0x10a417186a70c56 0x16e42c2820b015a 0x1414c80ed0806 0x1e42ba80dd0776) (w 0x18344a182d30d82 0x18cc07588310592 0x23c02d87f10056 0x189c0b2885480d7)) (q (w 0x242dc806b08a2 0x103410580ad00c2 0xa6406e80ed0806 0x250c16986c10aea) (w 0x23c41882c90c1a 0x18cc02d87f100f2 0xeec002802b01d6 0x160418382fa80d7)))))) (q (q (q (q (q (w 0x20c430689430bd2 0x6bc1aa81a8815b 0x18ac26e8479015a 0x13ac20f40ad8592) (w 0x1ac2e080ad09d2 0x82c2148403081a 0x15d414c80dd01da 0xb8c16988cf0d82)) (q (w 0x1fc41dd80051286 0xac026807900b6 0xb24306863300c2 0x13604780eb1062) (w 0x1f7c14f843d018d 0xddc1b380691002 0xb24175804d0436 0x16c002862b0c66))) (q (q (w 0xac050809100f2 0x23c075883100c2 0x136437815a8057 0xa6a030cc7b0591) (w 0x211c409806b840e 0xb2416986d10e76 0x18402d87f11286 0x186047802b0322)) (q (w 0x2462e9827b18f9 0x62c0c1822d16c1 0x57c04840ad8056 0x6fc2d286150322) (w 0x1fc40c1818b015a 0x20c4400811f00b6 0x1541dd8061136a 0xb243ef808f0056)))) (q (q (q (w 0x1f7a048c02b0316 0x1a2056c02b0316 0x47c1728965045a 0x57c02d862b1002) (w 0x2440c581910306 0x20c4164860d015a 0x1541dd8061136a 0x1b82015c08f0056)) (q (w 0x1861028453058a 0x1a619b83cf0b41 0x541c583c908cd 0x1bb40d0824b0086) (w 0xaa438f81d5117a 0x1c2c08a84950d4e 0x7440cc401585c6 0x44c1f940918ae2))) (q (q (w 0x13bc06740ad8652 0xc7c18d8393001a 0x1a5c467814d0296 0x8140de80430d9e) (w 0x31e08681d50da6 0xc6c00681710275 0x5340db88bd063e 0x75434b86a7119e)) (q (w 0x172c242400d821a 0x19e4163817109de 0x1a3c34886c30cde 0x3c068847101ea) (w 0x7540a6814b072a 0x18436240cf85ae 0x5c400984ef0722 0x6dc45e831f0636))))) (q (q (q (q (w 0x1a4c34c886f0e56 0xcbc11082d7019e 0x343b286cf12aa 0x12fc0ea810d018e) (w 0x186302832e8027 0x33e3c781df0f55 0x34604c80ab0f11 0x37c40e8c270015)) (q (w 0x872068c0d10f12 0x1e4c10782ad074a 0x3442d385a3019e 0x77c0a281cf12ba) (w 0xce445483aa819f 0x7fc1d283aa81a3 0x33c0e780d10456 0x8ba068c1db0f8e))) (q (q (w 0x37c21d80dd966e 0x3ae0a281cf19ee 0x37606f881d01b9 0x2fc0e281a51151) (w 0x85c00f8029063a 0x7e06e82ab0132 0x273c1158a630615 0x23c155801f012a)) (q (w 0x33c06880eb0132 0x2d0a00fc145039e 0x77c00f87910132 0xc2a00fc1d50fbe) (w 0x273c1a08a61005e 0x51415b83a51152 0x312014c965011e 0x26c568842d034a)))) (q (q (q (w 0x1fbc41082b71152 0x1fc42d485ab0052 0x1f7c0ed81cf0f8e 0x77c3c881d5003e) (w 0x1eb40f0800a803f 0xa60e7881d003e 0x73c01483110f59 0x3341cd4029803e)) (q (w 0xc4c00f80290f5a 0x1342904029828e 0xe0c4cd404d89e2 0x2a141974095849e) (w 0x1c14368875d01d2 0xd341b384970e1a 0x2fe307811505d6 0xdb4062c6331025))) (q (q (w 0xc942f18856819f 0x33c068c8ef0eba 0xbba067c62b0c1e 0x3ec0a7801f0336) (w 0x415685e31026 0x5143ef839b10ae 0xc6440d40dd8c2e 0x1f9c2ad80010aa6)) (q (w 0x3ae30782790676 0x37402d846f0015 0x40c08680d101d6 0x183c1758535019e) (w 0x16e05f88310c56 0x1b8205fcb350fe1 0xf1402384410976 0x292c160831f083e))))))) (q (q (q (q (q (q (w 0x1a9c38b88cf0372 0x804112404789e6 0x1b64139823b0522 0x2e2067c2c30d9e) (w 0x149408581050cfa 0x34617186a7010a 0xb94044816d0cdd 0x1a9c0428181046a)) (q (w 0x12dc48940dd85c6 0x1a9c0428be3035a 0x183c12c408585c6 0xe9453c896e81d7) (w 0x257415b837881db 0x1fc10a4105839e 0x1fe1d280ed1152 0x6143cb84bf0675))) (q (q (w 0x73c082807f0ab6 0x20041d481df003e 0x8cc5618261011e 0x226c5e8834880ff) (w 0x10dc1658bca81db 0xb2c63041059182 0x6143cb410b9182 0x3b40858105097e)) (q (w 0x76c0ef81cf00fe 0x7c154871f1586 0xb2404788010752 0x22a42ce407f84fe) (w 0x6c432583e300ea 0x25b416e82df13fe 0x73c01c83410d06 0x12fc1b74039811e)))) (q (q (q (w 0xe40c287970ade 0x77c00f808f1002 0x262201cc07f1586 0x165c2a28255047e) (w 0x71c04c815f0fe2 0x44408382230396 0x1ef41b6829b0206 0x1f3c36885e70c5a)) (q (w 0x9e416982b50676 0xe44ae889b0f9a 0x7c0e78ac300fe 0x23c40083a903b6) (w 0x1b4410382208073 0x1fc44da82d30f8a 0x4cc005843b106a 0x26c179822f0206))) (q (q (w 0x7c0e78cb712ba 0x23c40083a903b6 0x25fc4d040758072 0x73c460805f0016) (w 0x111c01c80751586 0x77c3c881db0f8e 0x23c4b640398f5a 0xde01b800a80bf)) (q (w 0xc5a03ac4310071 0x1d43b8407f865a 0x266081822080eb 0x8c2034c20700d2) (w 0x29c09e40ed8402 0x49c01b40a79142 0x1d603a8312806f 0x416058848d0465))))) (q (q (q (q (w 0xd6409780b30c95 0x7e419f893f060e 0x1cca059c12b11c2 0x2cc26f81470a16) (w 0x1d417e812b0aaa 0x144c13f81cf0072 0x2ce0e7803905fa 0xbf40598ccb1229)) (q (w 0x322059c03900ea 0x2f4415484ab04ce 0x2c49881c305f2 0x331c157826f099a) (w 0x155402a8b35122a 0x1fc4465809b05e6 0x10da04dc12b012e 0x2f2c0ac807117a2))) (q (q (w 0x1c6154871f0956 0x1c41d28a7d032d 0x9c096848d000e 0x155402a809b020a) (w 0x1fc409589a1166a 0xef426483a9014a 0xe2003c8e11196 0x1fb41ac4027922a)) (q (w 0x153c16780b10542 0x132423e80f7004a 0xe7407282f90952 0x26c00380270016) (w 0x232c02a808f1002 0x177c0598555039e 0x1e01c80750256 0x1c012c2fd0071)))) (q (q (q (w 0x10041ff83e4800f 0x277c1548248804f 0x2c4064840d085e 0x1c62558bd10fe2) (w 0xa4410080eb0101 0x9bc013807105ee 0xc8c1a9827104c6 0x183c0af88cb00aa)) (q (w 0x9418181ff11ca 0x12940478801000e 0x276c46183650952 0x155407385110256) (w 0x24c4059803903c2 0x2c2038c075039e 0x9b413582a1004e 0x14440388359198e))) (q (q (w 0x230c4ed84a906ca 0x24c40f081ff01ce 0xc0c2aa88cb00aa 0x4ac0e780b3004a) (w 0x154005803900ea 0x1d42aa81cf1196 0x139c54140258072 0x9413a88cb0aaa)) (q (w 0xe403a88cb000e 0x5fc2744007839e 0xf3c1fc402588ae 0xe63a7872c804f) (w 0x8e01183d90285 0x13ac01782d110a1 0x6a41a0839706a6 0x211c0e380d9034e)))))) (q (q (q (q (q (w 0x5d4568882306c2 0x1f7c08a8c0f039e 0x1c418879f03aa 0x10c43d6808f1002) (w 0x71c01181c8805f 0x2f421b4023811e 0x1c60e780c1081a 0x24c038801d0395)) (q (w 0x233c01181770016 0x20f40c7879f05c6 0x7543ef802f0072 0x23c4008115039e) (w 0x7c0038c0f1062 0x6200ec4310f5a 0x31d415e854305a2 0x204c19d885110ae))) (q (q (w 0x5e442a8a9104fe 0x298c1448221034a 0x20f40c7843f0046 0x45460781cf0072) (w 0xb8448381d50fbe 0x1bc43c082d30da2 0x1e7c00f82e30e16 0x23c40080071062)) (q (w 0x7403784310f5a 0xcec2ad85568033 0x298c11088550402 0xb4c3688801022a) (w 0xd84423808f0f3e 0x640ba8ad11046 0x1e041b3801d00de 0x7c3ef82e30e16)))) (q (q (q (w 0x1eb460781d5022a 0x1e7c40088310862 0x2f6200cc007011e 0xa14325401d8bda) (w 0x13ac00e88571202 0x10842b38569086e 0xcf41d285e110a2 0x12bc192833b04a6)) (q (w 0xc0c17e885503fe 0x1eb4467875d060e 0xa40ef82e30552 0x20c40e780190f22) (w 0x66003808f0f3e 0x10dc0fe841d0de9 0x15b419088cf08d2 0x1fc44b282e306ae))) (q (q (w 0x214416888230876 0x13cc003808f0f3e 0xcac01e872f107a 0x76c3d68b0310ae) (w 0x73c3b881dd0f22 0x204c3ab80190f8e 0x72c0af804f0312 0x1dc40e7808d0392)) (q (w 0x76c3d681dd0f22 0x16200fc0190f8e 0x1fc459a82e302a2 0x71c04b882302be) (w 0x7c0058123045e 0x1e7c400883103ce 0x20f42798007011e 0x1e440ed87ad0e5e))))) (q (q (q (q (w 0x1f1c0e7877103ba 0x76c3d68c9b0032 0x1c41880190f8e 0x8bc0aa80c2800f) (w 0x2cd415b842d0f06 0x65a00cc7f112ca 0x25c65287610246 0x7a400c8b7d0556)) (q (w 0x13cc00382f08033 0x29bc2d8401f907a 0x1bd442b8413015a 0x5a4279803d1606) (w 0x1cbc41e80671026 0x484418402383d2 0x1fc44f680a9150e 0x72c04b882300f2))) (q (q (w 0x2c0658123045e 0xccc21e84650046 0x1c5c36a87a70582 0xaa417182e10eda) (w 0x2004003801f071e 0x6425581e7011e 0x20f4033881302d2 0x8e3e381e90e5e)) (q (w 0xa60f381e10571 0xc1c1c240238046 0x8e0478023005f 0x20043cf81c1150d) (w 0xe400c824a8073 0x5a40118485087a 0x204c01487c709e6 0x1c397883d00ce)))) (q (q (q (w 0x238200cc1e9011e 0x208c06f81a30f4a 0x7a442880070696 0xa6015800a8047) (w 0xc446458c75175a 0x1054210882310a2 0x7a400382e70496 0xa201cc0190f22)) (q (w 0xcac0fa40298622 0x334156872b0f8e 0x10543f882c90636 0x1c0148823166a) (w 0x1e440f4808f1002 0x27c16640298032 0x3341cf82fd0016 0x20c201ec1e90606))) (q (q (w 0x1acc1b38103092e 0x2c0508aef0396 0xf43f88b350622 0x20f43b1871f0e0a) (w 0xe40f480070052 0x1b943a14029861a 0x18c1e383b30b1a 0xcac2d887a7015a)) (q (w 0x7840e387c702be 0x1e4400387f10b56 0x2eb441e81230032 0x104123403d83d2) (w 0x3343e3832b02d2 0x235c483803d04ee 0x1c7c390869d0d0e 0x20f463a87630e56)))))))) (q (q (q (q (q (q (w 0x1c2d78029175a 0xe400c879103d2 0x8c4b2402990ae 0x322c01440238072) (w 0x326c41840238046 0x2cd44a1813d0053 0x2ac5b9403d8956 0x84c3f88311119a)) (q (w 0x1540ec40419286 0x2a1c2aa8aa7009f 0x1560f488cb0256 0x8c02084ab0052) (w 0x8e18681e9011e 0x2a1c2aa83bd009d 0x215425788311196 0xa625581e9060e))) (q (q (w 0x96c1d8825f0661 0x1c42a828f0976 0x1062358851108e 0x8e01180290071) (w 0xe61888bab017d 0x5e40c6801f0f8d 0x8c4098039038e 0xc4441184150252)) (q (w 0xe600c879103d2 0xc6c59a82a90e3d 0x208c35884150fe2 0x247c005890b0312) (w 0x8c40980290072 0x643c881e9000e 0xe1426480548033 0x23c00c83e10f3e)))) (q (q (q (w 0x8e047802e8033 0xa61728a7f06ad 0xbe2528a3b006d 0x19dc35b83d50481) (w 0x1141938be30cf6 0x45c2a285970432 0xc243a981610236 0x1a435740378586)) (q (w 0x240442887f107aa 0x215c2f38253127e 0x1e6c1b585cf03fe 0xbc21e830305fa) (w 0xb0c01b87c703de 0x23c40080071026 0x1b4445280190fbe 0xc1c42a819d0d0e))) (q (q (w 0xb6439a82e10ea2 0x2c1437a40378046 0xf2c12e8a6f0096 0x93401484bb096e) (w 0xa1c12b8321079a 0x18b442b8c750bc6 0xbc21e8633107a 0x215400c87df000e)) (q (w 0xaa43b6871f060e 0xcc201cc0370046 0x12ec25b857b1692 0xd1c1b183a709f6) (w 0x1db43ae80070bc6 0x3f447040458552 0x13ec03f80448097 0xe43e3862d10ae))))) (q (q (q (q (w 0xc1c42a8023006e 0x18ac023883c806f 0xd442b811b022e 0x5840088035819e) (w 0x1f1c2f888130586 0xe63f882ad019a 0x2004003894307a2 0x8c00c87df011e)) (q (w 0x11601b830710aa 0x4f459a80390735 0x20040038037008a 0x8c00c87df011e) (w 0xd201bc30710aa 0x3343e381610336 0x23c4008007055a 0x215401180190fbe))) (q (q (w 0xd601b84ab060e 0x5bc0da811b0769 0x22c29281ad02d6 0x1c944118b350502) (w 0x200400380350fe2 0x8c00c87df011e 0x130c25582eb0912 0x14fc01b88790786)) (q (w 0x841a588228073 0x86175800710a2 0x18cc59a8c750495 0x18b42f887f10e4a) (w 0x1c01080391026 0x12ac1758023011e 0x2382010c0370986 0x84c173840d00ae)))) (q (q (q (w 0xc0201cc023000e 0x16142f18c750b52 0x26fc42b86330fe2 0xe409a84250be2) (w 0x12ac18388550046 0x211c01b84c710f2 0x16a415a40458042 0xd442b87f10bc6)) (q (w 0xc1c42a8023026a 0xdc26388790956 0x1144098021108e 0xdc43c84ab0072) (w 0xcdc42840358042 0x21540108847006a 0x8601b84ab060e 0x1c12582c918e9))) (q (q (w 0x1cc40288956806b 0xde3f882ad0bd2 0x8c04780351286 0x8413f8021060e) (w 0x23c02588008073 0x11e0108260808b 0x5cc014803d006d 0x204c164883d18ea)) (q (w 0xe42558045008e 0x643ef808f000e 0xde01083070046 0x12ac01485270081) (w 0xaa43a4875d00da 0x204c164883d02e6 0xdc4288959008e 0x643ef8007108e)))))) (w 0x8418388550046 0x53 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,118210050777247),(1,1085470326278561883),(3,33),(6,15827716291191088865305),(8,562982392370028573),(9,299617156176309318518418145305),(10,292187097978407956355314081817),(11,623987670500211208338719490080),(12,1302681),(13,596749970051835241733584781457),(14,37783396501995287946297384),(15,981849597335437341),(16,14429659251),(17,1253495),(18,8117553798961654112403),(19,827008931539956976956268470286),(20,15436800153),(21,14698537099),(22,136904835711087),(23,7969961829221736358041),(24,75264524651089676074983515),(25,37783396506504936162590745),(26,1134971984934715480),(29,6494033124102673408139),(31,37782289530698984778358806),(36,138554640228521),(38,37782289530698984778358798),(40,1941675),(41,1974391),(45,571994493295375012531790077977),(47,16644415640),(48,1693419987324952664),(50,4612217505311126454301),(53,11437499296285878313007),(57,16980582641),(59,18136064199188913963876374),(61,76171514199764864320528555),(62,1040455773166624807),(66,164716273933962429193321493772886171967511),(71,183),(72,5111783787106089066645849631752307),(74,569508639837290073493062369414),(76,1396198905532047398),(81,623994624923087333194286334091),(83,1040449725315358862),(87,11419330897364078598821405200119763193726293450769),(90,8043748803869186187399),(91,86441110935733452277014553),(92,123314787527739563365892121),(94,14630666333),(98,1794106),(99,35666669382399982926290969),(102,16174522521),(103,1059729872821240472777588662298),(104,292187098089052378804869390361),(105,127006881923187),(107,96217939026059),(109,837765747488931879),(110,8296468680911467601447072997564441),(112,6457076563563996700704),(113,76171477202650489259212904),(116,11437526309087280939033),(118,11437733491712570310678),(119,12618117929805699014681),(120,981898531509198990),(121,9187564012986053222534),(124,837766299459518621),(125,8892168409827463389341),(126,139104395567159),(127,70427603770432002836521102),(128,614073271218682726034016747540),(132,132506721820832),(135,72845455409661261185933454),(146,4612217503662462967833),(155,74962293196215708481609896),(157,46524866334467123999770030479937454086),(158,127008090284239),(164,75264524642109966758838415),(174,136905372827879),(177,1121523315238363340),(179,465519862336859903924739702923),(194,118208171581585),(201,37481017459628243369394228),(207,9298276038363923734680),(208,1585314902959194137),(217,113813212414094),(219,1288047087694594070),(221,1288047087694561294),(222,35665341045677244339666966),(224,8006603065755599036448),(230,981902928012107911),(233,12550332471),(241,2454453839877118603033487310315546),(246,20106967042857918741117715599769944086),(251,213311497658440),(257,2176963526717933445159),(258,1396180759362289686),(260,14352026281799475060742),(264,9187564043226314285238),(265,15436726383),(269,8523413684433464967302),(272,1396180759362191382),(276,76171514199764864320585902),(280,11437512780695877238806),(282,4353927014948731535374),(284,1049465169229701254),(289,1585333595194130464),(290,10588962553305237864470),(293,531485235343982624),(294,4612217503662664728650),(296,1040445876957282415),(299,4612217503662664712224),(304,1532018),(308,5755947160329798508576),(319,2072690),(321,7159982777489249522517790358241311),(323,4612217503662664777760),(324,531485232860643350),(333,1396179110363324454),(334,3246987262537337356310),(337,33551086105086521103343642),(338,1121528813870252207),(339,65289927304997658451706002),(340,27716927598),(345,8560329699376926146675),(349,927838838003720207),(351,120410953375858),(356,1794162),(359,69823472938063306794721394),(361,28991996014),(365,8117481711128026448011),(369,28723560558),(370,4353927014948731568150),(371,531485235075481632),(372,292180448849430005111681392654),(373,1859699),(374,15235440754),(376,531485235343917088),(380,972895727683526770),(394,10551947467966604615705),(397,193519952724000),(399,193520221224992),(407,1693419988264484952),(410,4353927047388082724889),(411,66528037625944),(413,545000433480695896),(417,132506722099345),(419,4612217503662462992413),(421,531486884342915104),(423,35665340991634048811221014),(424,35667370372187780586659862),(427,4353927047938107392026),(429,1022574140078458814216863670294),(432,463919145969901590),(436,4243246581296558293014),(438,1396179110363324438),(439,544999333968937015),(440,4353927045738278363153),(441,1135039612483698865),(448,1040455772629491847),(450,16644489335),(459,12684951709),(460,9187564043225575850098),(461,16107815023),(466,132502762291357),(478,118761685377159),(480,118208171581587),(488,16108011631),(496,15436529783),(504,4464643554371590357024),(519,1585317101915709472),(525,213310893596689),(527,193520221159456),(529,1396163716932059167),(537,34155548960837447029350425),(545,138553096355955),(554,35666558697445686279143446),(579,3209981194294905790478),(584,1504334222239252494),(602,4058680060816763838495),(610,136903762043084),(613,37782289566727782803955729),(614,11611119761),(638,37480131907821365445066780),(640,121510733349021),(641,3209981194294905790490),(642,1040450275608092807),(652,103365838348433),(654,34760233285634986286137366),(657,3357703786014794047517),(662,9664602193),(665,1585329197147168785),(667,26106183779),(675,74961997935707891241967775),(678,34759864332729216101965846),(698,91282385720947998554710030),(703,76171514199764863649734771),(708,4353927030343773536282),(712,34760011924706101771370518),(726,14352071353534037737518),(731,34759975013199154105229334),(744,1585333595462623264),(746,16174211127),(747,9298244507115392958603),(748,10551803340134145040406),(750,986407080079573106),(756,138554639777961),(760,16174768303),(808,1135044011469701289),(811,963870386017198219),(813,6774859662702258768415709498835023),(818,1040450275608486038),(824,4612172451171568713757),(828,220457719136328),(833,9335169492971406205080),(842,3449113),(844,3547417),(847,69519950035413761118060678),(851,3514655),(856,788217906391629963),(862,981902930159935638),(864,3547439),(867,2892087),(869,3449143),(870,128107534688406),(872,3547447),(884,222656742391880),(885,224306009833544),(891,27808651491856696322809878),(892,86446239720618525129564192),(893,3383631),(895,37783396506504935961264157),(896,3514703),(897,3099417838839008919579),(898,3383639),(901,3514711),(904,33551049198087576614068241),(914,69823804979456633566838958),(920,8486322025807343861928),(928,8523382168583667310797),(941,1085481873164558512),(945,1585335794418778144),(948,230281935322067132098109628426),(951,981898531508961418),(958,7933036814229268979851),(960,1540278906014588953),(962,72846304009446391815987376),(970,1585329197147611168),(975,14362787959),(979,1558295503815794717),(991,936862535235395729),(1000,8892371094903123992721),(1009,14631010397),(1013,132502896558222),(1035,1288116358537748494),(1047,1135039612819316912),(1072,1540340479806595097),(1074,86441553675610017862246425),(1079,3383583),(1082,3449209),(1084,119311441690777),(1105,977397681265098894),(1106,3547423),(1108,132503768899729),(1118,1288059732078305294),(1127,3514721),(1131,3383643),(1134,1040449725382910154),(1143,3383607),(1159,932341891634380959),(1165,13282155690358707970088),(1169,12081045679),(1171,788217356300238987),(1185,15435948079),(1194,1693419988129865753),(1196,16107036775),(1201,8855414550312466382990),(1202,16107552879),(1207,1135039612819210412),(1229,837765749099577482),(1231,132505379938511),(1236,968387732693991562),(1238,8486322025257252274310),(1242,1040449725315760270),(1252,932356186829086879),(1262,113261577347153),(1277,1121528813870252208),(1291,1040449725517127830),(1310,114363102478471),(1322,118761685573767),(1329,2039980),(1344,12617777201),(1351,1085494518957662409),(1356,1135039612752437449),(1394,1135039612819472587),(1400,86441553801713007995387935),(1404,103365905473693),(1410,1585329197416046624),(1412,9187564043226314367183),(1416,1040449725315375251),(1430,1121523865262686420),(1434,13825335343),(1445,1842004685268148230),(1449,1859803),(1450,1121528813870342342),(1453,936862535235526815),(1460,837766299459616934),(1461,1117012018761105560),(1466,8043712770123626700938),(1469,130304208887976),(1472,8080619775119255486618),(1476,7933032306231595032710),(1485,12617969311018801094687),(1487,1044962121573064870),(1496,1751932692720738310),(1533,1121528814205984944),(1543,14362542169),(1546,96768768655499),(1554,12081045649),(1582,132502963167313),(1594,16913219677),(1602,8322482288),(1612,1253496),(1613,10268385367),(1635,103365704147089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2014693 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c7c1a8840f0109 0xb2441e40378552 0x8c13f80348073 0x17643e340358042) (w 0xafc2ee802f0206 0x4f44118037107a 0x1a9c01a84ab0976 0x23c400800705c6)) (q (w 0x215401180190fbe 0x204c0148021060e 0x215c296804c8047 0x29c13f8079013a) (w 0x1c42889650736 0xa401080190fbe 0x1fc42658856805f 0x10943c282ad04fe))) (q (q (w 0x1f4425588790f22 0x20f400c87df027a 0x1f8a014c0290042 0xa441182a3019a) (w 0xb2441e8173005e 0x643ef80070046 0x8413088130042 0x1c7c05e831e8043)) (q (w 0x9844098af110de 0x20040108831000e 0x20f400c87df011e 0x8e01088311936) (w 0x18b463a8c9b0b21 0x23c400811f000e 0x20f401180190fbe 0x140a014c0211062)))) (q (q (q (w 0xa440982c302e6 0x20c4003883d0046 0x1f7c04788010042 0xa631580238032) (w 0x1b3c46785d11931 0x204c16180070846 0x643ef808f1002 0x1da2017c0211062)) (q (w 0x15345cd831b0716 0x140c2438043023e 0x108c36788cf0e16 0x204c0038c9b0586) (w 0x643ef808f1002 0xbc27c80211062 0x8c319802910ae 0x129200cc0230592))) (q (q (w 0x266a010c4570266 0x8e0028a55077a 0xb9437580891695 0x208c01683c3046a) (w 0x2c366802b06ca 0xa9c2258b2d027e 0x18cc40982c90c1e 0x1eb440087df021a)) (q (w 0x1e406d82308053 0xbe16982350da2 0xab404884cd12dd 0xd61cd8213005a) (w 0xab420083fd021d 0x4f428083d1004a 0x128c017803506ea 0x1f1c014800908ae))))) (q (q (q (q (w 0x1c3ef810d0022 0x215c30784bd0972 0xb2440982c30c56 0x18cc011808f1002) (w 0x303c3d684bf10aa 0x1faa008c4ab0032 0xab42f48091043e 0x1f1c0f5806510a2)) (q (w 0x35c04f86b11046 0x84005818b0056 0x183c42b80230022 0x2154164862b0c66) (w 0x1c2558c0f097e 0x643d6808f1002 0x1cc04882c88023 0xd2c17388510426))) (q (q (w 0x1e44409841501c2 0x1ac432b81eb0002 0x2004003818b124e 0x208c0088019011e) (w 0x1a7c05140298056 0x214403982ad0afe 0x1774253860f0696 0x444008007054e)) (q (w 0xa409f802b1046 0x64004808f000a 0xa9415982c8806b 0xd8442888470ae2) (w 0x208c00880070696 0xde047879f1062 0x643d68801021a 0xa43ef8035011e)))) (q (q (q (w 0x16c11c40298056 0x18ac1648c15033e 0xd6002808f055a 0x1c01a834b10a1) (w 0x4400c87ad1002 0xe1442a802b1046 0xa60148035811e 0xab4108869f0bad)) (q (w 0x183c1a5885100e6 0x1c26282c905d6 0x14008808f1002 0xa401588230012) (w 0xac01b4005806a 0x144188115006a 0x23c40080190f5a 0x10345ad87de800b))) (q (q (w 0xda4173802f06ce 0x2640982c3000e 0x1b3c20688cf0341 0x1cc402882050b86) (w 0x23c1e882ad060a 0x5241494029822a 0x22f2017c2ad00f6 0x1f7c03c8201048a)) (q (w 0x1e7c48782930522 0x643d68831022a 0x3fa01ac08f1002 0x15440d0828d081a) (w 0x1b3c1b388cf01a6 0x1c01a82050a9a 0x20c408a879f0022 0xb0c17580190f5a)))))) (q (q (q (q (q (w 0x23c40086331026 0x1b4407680d2806b 0x14cc22a872b06ce 0xd415587910842) (w 0x24014802f10a2 0x18ac31988130586 0x140088007006e 0x1eb441881150f3e)) (q (w 0xbac04788010032 0x108417340098592 0xaac42883d10f22 0x3e2014c007055a) (w 0x1e44155802f83e2 0xb9c1a384210f8e 0x2c445c04035800e 0x2c3a083b708ae))) (q (q (w 0xd41e8838102c6 0x1c428834b1046 0xb241758633000a 0x44004862b10ae) (w 0x2541ff84a2806b 0x18944cf80230896 0x1cc402885c10b86 0xbac319808f1612)) (q (w 0x8e1648305055a 0x42421a80bb0525 0x2a3c108807b12de 0x23c109802d04a2) (w 0x1f1a016c2ad0c2e 0xdc41a38791005e 0xab40118823005a 0x18cc1758857006a)))) (q (q (q (w 0x1eb400382c90c56 0x2400280110032 0x2630782c8800b 0x160478801000a) (w 0x8e1738c5d0675 0xcdc428862b033d 0x1442a8019108e 0x1e440b402d8022)) (q (w 0xc6c206810f0a8e 0x1d9c3b288a5119e 0x84c016855b00c2 0xa419b88510046) (w 0x1eb442a8007108e 0x23c1c288010032 0xb2402d8011000a 0x1eb400288550022))) (q (q (w 0x1604788010032 0x6841f683ef05d1 0x5425a40118506 0xa1c0118c84802b) (w 0x8e428883d000e 0x80418f86c701d1 0x3f407d8b690fc6 0xca016c2ad0c5a)) (q (w 0xb442b819f0ab6 0x443ef883d0c2e 0xd2c42882ad0046 0x643d68831000a) (w 0xb6003808f1002 0x161440980fb04d1 0x9445fd8003081a 0x1f7c0168855190a))))) (q (q (q (q (w 0x214415680230022 0xf9c1b0834b108e 0x454002883d000e 0x200400c87ad1062) (w 0x243c3ef4011811e 0x1704452886516f6 0xc4395881305fe 0x194464287630006)) (q (w 0x1c2d782ad00e6 0x643d68005107a 0xe42a808f1002 0x272432b805d124d) (w 0x984409402d96ea 0xd9c01687df10ca 0x1c7c45287050f02 0x18dc3b180170e56))) (q (q (w 0x1eb40478801000e 0x2564002883d0032 0x5e41888230006 0x107428e853703ed) (w 0x9fc2db82c30b22 0x5c42b862d1026 0x1c001885112b2 0x20c408a8005107a)) (q (w 0x23c40080190f5a 0x150410440039046 0xe4c007822703ee 0x53407485d1065e) (w 0x1a64368871f0eba 0x3bc22a870d0e0a 0x5cc0f14017822a 0x3400986cf06da)))) (q (q (q (w 0xd9c01687df0a46 0x9dc0038003002e 0x20c408a8005107a 0x23c40080190f5a) (w 0xb2001c0111046 0xb8c3ef870b10c2 0x444118003066a 0x1eb404788011062)) (q (w 0xe002883d0032 0x108442882ad0045 0x1f1c1a085190f22 0x92c173885709e6) (w 0x1441e8007050e 0x14fc11b8136801b 0x16b415680730b8a 0x1e44210841b10a2))) (q (q (w 0x31d427683410a32 0x208c002883d04ee 0x2ac40b4011881a 0x1eb4047880100f2) (w 0x1d6c1e840178032 0x101c1be83bf0052 0x1cac45280170812 0x10343be8011063e)) (q (w 0xc002808f000e 0x2e22008c823001a 0xa5414980f106fe 0xb6a011c08f055a) (w 0x11ec23f876f03e2 0xdf44da88a312c6 0x5c01183d1027a 0x4418d872b114a))))))) (q (q (q (q (q (q (w 0x340018005000e 0x9fc0cf40119046 0xa540798239019e 0x26d401483d1135a) (w 0x204c0b487a7075a 0x5c3ef81cd0002 0x233c45288d7062a 0x13cc18f872b0e3e)) (q (w 0x208c00680110f8e 0x1eb40478801000e 0xc002883d0032 0x21542ad86fe8003) (w 0x9fc1cc8857033e 0x5a418f88cf019e 0x23c40087c70fc6 0x204c156883d0032))) (q (q (w 0xf9c00682130be2 0x41a588510006 0x1e42001c005000e 0x3e43ef81f10e22) (w 0x17c4409800301f6 0xd2c42882ad001a 0x1441e80070002 0x17045bd87308003)) (q (w 0x110c018839905fe 0x1cc32885f1190a 0x20f404785af055a 0xa8457c400390aa) (w 0x37418281ff0fbe 0x215c0fb834105fe 0x7c12b82f10f8e 0x208c1cd84130172)))) (q (q (q (w 0x215425e883d000e 0x1eb425f800310a2 0x140008019181e 0x2954182821e801b) (w 0xbfc4914011811e 0x1a9c00b8011052a 0x3409e83d105c6 0x303c25f88550006)) (q (w 0x643d680010956 0x23744114001800a 0x1bdc2068413075a 0x1f7c428810d007e) (w 0x215c63a80e10baa 0x1e7c130827f1026 0x20f4000860f07c2 0x23c4008007000a))) (q (q (w 0x2f2000c0190f5a 0xc7c18d840d0e82 0x4340dd886f0e3e 0x1e417582cf0fbe) (w 0x12ac26081b30e4a 0x1c09e837d02c6 0x643d6808f1002 0xa6c13f40038002)) (q (w 0x211c103862d1026 0x250c16986d11002 0xc1f080010fe2 0x1c0c1264005811e) (w 0x264252843d06ae 0x95c25584b9097a 0x1442b8c75050e 0x1c41e82d30da2))))) (q (q (q (q (w 0xf841f380190f5a 0xc42382071286 0x23c40080010fe2 0x129c22b89a8800b) (w 0x262006c02b094a 0x3600682d30da2 0x13ac51e80250015 0x494125840d0f8e)) (q (w 0x12ac26283b705ce 0x643d68007001a 0x211c103894307c2 0x200400087f10006) (w 0xe002802b011e 0xc006c62b10ad 0x7945404003800a 0x1f1c3198575072e))) (q (q (w 0x49463a85710afa 0x2144642807315ca 0x1efc03c87910842 0x1e041b384030812) (w 0x1c2c360840d0fbe 0xb4c173824b002a 0x1eb4400800705c6 0x20c430b80010fe2)) (q (w 0xc607808f0f3e 0x229437c40058032 0x1cac1b38b5515f2 0x19c40d084550f8e) (w 0x9844fd8813081a 0xdcc1a1882f0b0a 0x15c40ae8c8505d6 0x1694039822905fe)))) (q (q (q (w 0x1c00289651286 0x1e7c30b80010fe2 0xc4188115181e 0x23c40080190f5a) (w 0xbfc61289fa8007 0x211c3c88851081a 0xd841b8834b05ce 0x20c43cf8c0f022a)) (q (w 0x1eb40478801000e 0xc59a88230032 0xb22002c0010fe2 0x23c400884700d6) (w 0xb4c36886331026 0x43f88003166a 0x1cc5a982288023 0x40c1b64015811e))) (q (q (w 0x2c0c5865b0592 0x104c25580210a0a 0x4400a88510f2a 0x1c0436880b70fbe) (w 0xb8c169871f0d4e 0x23c40080070552 0x2cd441180190f5a 0x1400087f10006)) (q (w 0x200400486331026 0x2f42194009811e 0xc41180010fe2 0x1eb404788010012) (w 0x74c40040118032 0xec3c84015811e 0x208c15d8083002f 0x128c176821a8043)))))) (q (q (q (q (q (w 0x1bec010849106ce 0x107c0ff800b0e3e 0xc1428282f905fe 0x5440981c1017a) (w 0x214420980110fbe 0x1c30783e100a6 0x1fc400c808f1002 0x1400188230002)) (q (w 0x5dc0b340118012 0x5a00ac1e5072e 0x1f1c00f841513ba 0x3443ef81f9002a) (w 0x2cd4004883d0022 0xc41180190f5a 0x298c00087f1000e 0x7ac00d8cc6802b))) (q (q (w 0x21440ff87910562 0x2c14182840d082a 0xaa438f84f3003e 0x20f400880d10fbe) (w 0x643d68b350012 0x1fc400380031046 0x9a00bc2ff0002 0x20c20a83710272)) (q (w 0x6141e087910016 0xbfc00a80170f8e 0xb8c06887010fbe 0x2441e80050022) (w 0x1c0018823166a 0x43f880190f5a 0xe9402481fe8007 0x215c14389651286)))) (q (q (q (w 0x1fc400381e50d06 0x12fc04783850002 0x643d6800310aa 0x5cc16181ec800b) (w 0x1f7c0868013018e 0x20041c28007000a 0xc42a84bf011e 0x163e380190f5a)) (q (w 0xe441e4863b09f9 0x2554197831f08da 0x21bc03b88750e3e 0xd3c0db82030d46) (w 0x43425f829d037a 0x12402f81fe8013 0x1fc41b789651286 0xc42a84bf0002))) (q (q (w 0x643d6808f1002 0x1a4c13e82a88023 0x1a3c07a814b0202 0x1fc400380871762) (w 0x215425f83850002 0x23c400810d0006 0x4e0b580190f5a 0x90c18f800f0275)) (q (w 0x1b2c38f814d0442 0x12fc351886f0d2a 0x17b42f58012801f 0x3c0dd88570022) (w 0x1fc4002800902de 0xc42a83850002 0x23c40087df021a 0x18ac00380190f5a))))) (q (q (q (q (w 0x20f40628005107a 0xdb41644009800a 0x178c164400f91de 0x204c007875d12aa) (w 0x1a0c08188570c66 0x240f2817b038e 0x23c4008005107a 0x643d6800310aa)) (q (w 0x3542c440058f8e 0x8f448d80f50512 0x7439f863b0d22 0x89c37484fd0cf2) (w 0xcbc1c983c908da 0x534121831f12aa 0x1a4c38f875d0296 0x1c268800f097e))) (q (q (w 0x21541c280010fe2 0x200400c87ad0006 0x2600282d5011e 0x2bc2ad8b9f1061) (w 0x22a442b879101c6 0x2cd42d5820104fe 0x25942d489430b4a 0x23bc154836d0442)) (q (w 0xe1400087f1000e 0x643d6800310aa 0x1419c808f1002 0x3e004883d0f8e) (w 0xb0c39f891b0511 0x13b40c982270dd2 0x255419783950792 0x5341218763063e)))) (q (q (q (w 0x3c349871f0eba 0x1fc40038009107a 0x23c40083850002 0x1eb40018855097e) (w 0x1600282d50032 0x31d413085e307e1 0xe14003862d10ae 0xc42a84bf011e)) (q (w 0x18cc40980190f5a 0xdc2002c0051026 0x2c05a8823166a 0x1e440bb817902f6) (w 0xf040c281e5038e 0x45408688310fbe 0x20043e380050206 0x23c1c280010fe2))) (q (q (w 0x1eb40018855097e 0x1af45b540058032 0x250c59a8665142e 0x1c41e84f30496) (w 0x12fc1c280010fe2 0x40c002800310aa 0x643d681151062 0x133a004c08f1002)) (q (w 0x285c31584731532 0x25944a18b350cca 0xd1c006400b8fe2 0x400380090016) (w 0xc42a84bf070a 0x4544188103000a 0x643d6808f1002 0x1427980388013)))))))) (q (q (q (w 0x20c41b380ee8017 0x8042ad8b9f0aae 0x1c1443a8221065e 0x1cac38f87230da2) (w 0x92c18f8943166a 0x12fc00087f10016 0xc42a83850012 0x23c40080190f5a)) (q (w 0x1f4418400b800e 0x1c7c368835b0442 0xfc44a18b350e56 0x43f8824b063e) (w 0x21541c28009097e 0x200400c87ad0006 0x2c1758007011e 0x13ec006883c8003))) (w 0x2800109e6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h53 h92 h95 h96 h112 h117 h123 h125 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2014693 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4045 u53 53) u117 117),(R u1 Z8 1),(R u1 Z8 1)⟩,Z917,Z1997,(R Z3017 u114 114)⟩,⟨Z309,Z1153,(R u98 Z2160 98),Z3333⟩,⟨(R Z511 u66 66),(R u92 Z1436 92),Z2362,Z3686⟩,⟨Z652,Z1791,(R Z2697 u114 114),Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z969 u81 81),(R u48 Z2031 48),(R u92 Z3112 92)⟩,⟨Z341,(R u96 Z1210 96),Z2211,Z3462⟩,⟨Z532,(R Z1494 u95 95),(R u63 Z2398 63),Z3759⟩,⟨Z695,(R u98 Z1836 98),(R u63 Z2811 63),Z3923⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4130,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1046 u17 17) u53 53),Z2070,(R Z3201 u61 61)⟩,⟨Z401,Z1247,Z2252,Z3543⟩,⟨Z562,(R u96 Z1542 96),Z2601,Z3813⟩,⟨Z752,(R (R Z1904 u97 97) u117 117),(R (R Z2907 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨Z244,Z4166,Z244,Z244⟩,(R u82 Z1103 82),(R Z2115 u97 97),(R u63 (R Z3247 u61 61) 63)⟩,⟨(R u65 Z446 65),Z1341,Z2311,Z3632⟩,⟨Z621,(R u98 Z1736 98),Z2654,Z3860⟩,⟨Z804,(R u98 Z1949 98),Z2965,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4049,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z940 u17 17),(R (R Z2009 u111 111) u119 119),(R u63 Z3025 63)⟩,⟨Z318,Z1158,Z2170,Z3341⟩,⟨Z516,(R u92 Z1440 92),Z2374,Z3719⟩,⟨Z658,(R Z1796 u97 97),Z2768,Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),Z2043,(R u127 (R u125 Z3151 125) 127)⟩,⟨Z345,Z1215,(R (R Z2222 u111 111) u123 123),Z3467⟩,⟨Z543,Z1509,(R u48 Z2450 48),Z3763⟩,⟨Z719,(R u98 Z1840 98),(R u63 Z2824 63),Z3930⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4154,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,Z2083,(R u125 Z3212 125)⟩,⟨Z405,Z1267,Z2259,Z3574⟩,⟨Z587,(R u63 Z1568 63),Z2623,Z3826⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1916 34),Z2912,Z3957⟩⟩,⟨⟨Z275,(R u82 Z1113 82),(R u34 Z2125 34),(R u63 Z3269 63)⟩,⟨(R u65 Z452 65),Z1367,(R Z2324 u111 111),Z3639⟩,⟨Z628,Z1751,Z2665,Z3866⟩,⟨(R u96 Z809 96),Z1959,Z2972,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4059,(R u1 Z99 1),(R u1 Z99 1)⟩,Z952,(R u48 Z2016 48),(R u63 Z3035 63)⟩,⟨Z330,(R (R Z1177 u95 95) u119 119),Z2186,Z3417⟩,⟨Z520,(R Z1470 u61 61),(R Z2378 u112 112),Z3735⟩,⟨Z664,(R u34 Z1811 34),Z2793,(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨Z146,(R (R Z4119 u53 53) u117 117),Z146,Z146⟩,(R u92 (R u82 Z1007 82) 92),Z2056,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z349,(R u96 Z1223 96),(R u48 Z2230 48),Z3496⟩,⟨Z550,(R u96 Z1527 96),(R u48 Z2459 48),Z3774⟩,⟨Z723,Z1867,Z2872,Z3937⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4158 u53 53) u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1075 u81 81) u117 117),Z2096,(R u63 Z3235 63)⟩,⟨(R u1 Z414 1),(R Z1285 u81 81),Z2276,Z3579⟩,⟨(R u92 Z594 92),(R u63 Z1573 63),(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨Z778,(R u34 Z1924 34),(R u125 Z2943 125),Z3963⟩⟩,⟨⟨Z293,(R u82 Z1120 82),(R u34 Z2137 34),Z3318⟩,⟨Z471,(R (R Z1393 u95 95) u123 123),(R u48 Z2332 48),Z3651⟩,⟨Z633,(R Z1769 u33 33),Z2678,Z3875⟩,⟨(R u96 Z817 96),Z1974,(R Z2989 u50 50),(R (R Z4029 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4063,(R u1 Z104 1),(R u1 Z104 1)⟩,Z963,(R u48 Z2025 48),Z3092⟩,⟨Z334,Z1182,Z2196,Z3439⟩,⟨Z525,Z1490,(R u63 (R u48 Z2390 48) 63),Z3741⟩,⟨Z670,(R u98 Z1826 98),(R (R Z2800 u114 114) u117 117),Z3917⟩⟩,⟨⟨⟨Z186,Z4123,Z186,Z186⟩,(R u82 Z1012 82),(R Z2062 u112 112),Z3194⟩,⟨Z381,Z1231,(R u48 Z2236 48),Z3525⟩,⟨Z556,(R u96 Z1538 96),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3791⟩,⟨Z748,Z1882,Z2897,Z3943⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4162,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1083 18),Z2106,(R u63 Z3243 63)⟩,⟨(R u65 Z434 65),(R u92 (R u82 Z1316 82) 92),(R Z2300 u61 61),Z3595⟩,⟨(R u92 Z607 92),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z2646 u119 119) u123 123),Z3849⟩,⟨Z788,(R u98 Z1942 98),(R u125 Z2956 125),Z3970⟩⟩,⟨⟨Z300,Z1130,(R u98 Z2152 98),Z3324⟩,⟨Z497,(R u96 (R u92 Z1426 92) 96),(R u48 Z2343 48),Z3670⟩,⟨Z647,Z1780,Z2682,Z3883⟩,⟨(R u82 Z906 82),Z1983,Z2995,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4046,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z922,(R (R Z2005 u111 111) u119 119),(R u63 Z3019 63)⟩,⟨Z310,Z1154,(R u98 Z2161 98),Z3335⟩,⟨Z512,(R u96 (R u92 Z1437 92) 96),Z2363,Z3691⟩,⟨Z653,Z1792,(R Z2699 u114 114),Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4109 u53 53) u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z974 18),Z2034,(R u92 Z3113 92)⟩,⟨Z342,Z1211,(R (R Z2217 u111 111) u123 123),Z3463⟩,⟨Z539,Z1500,(R u63 Z2401 63),Z3760⟩,⟨Z697,(R u98 Z1837 98),(R u63 Z2814 63),Z3924⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4131,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1051,Z2071,(R u125 Z3208 125)⟩,⟨Z402,Z1248,Z2253,Z3553⟩,⟨Z564,Z1546,Z2604,Z3816⟩,⟨Z755,Z1905,(R (R Z2909 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨Z249,Z4167,Z249,Z249⟩,(R u82 Z1107 82),(R Z2116 u97 97),(R u63 Z3265 63)⟩,⟨(R u65 Z447 65),(R Z1363 u28 28),(R u125 Z2319 125),Z3633⟩,⟨Z622,(R u98 Z1739 98),Z2655,Z3861⟩,⟨Z805,(R u98 Z1950 98),Z2966,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4053,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z941 u17 17),(R (R Z2010 u111 111) u119 119),(R u63 Z3029 63)⟩,⟨Z320,Z1161,Z2173,Z3375⟩,⟨Z517,(R u92 Z1444 92),Z2375,Z3722⟩,⟨Z659,(R u34 Z1800 34),Z2773,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4113,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 (R u82 Z998 82) 92),Z2044,(R u127 (R u125 Z3153 125) 127)⟩,⟨Z346,(R u96 Z1216 96),Z2223,Z3488⟩,⟨Z545,Z1510,(R u48 Z2456 48),Z3764⟩,⟨Z720,(R u98 Z1841 98),(R u63 Z2826 63),Z3934⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4155,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1071 u81 81) u117 117),Z2091,(R Z3229 u128 128)⟩,⟨Z406,Z1273,(R Z2272 u112 112),Z3575⟩,⟨(R Z588 u28 28),(R u63 Z1569 63),Z2624,Z3829⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1917 34),Z2922,Z3958⟩⟩,⟨⟨Z276,(R u82 Z1114 82),(R u34 Z2128 34),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z455,(R u92 Z1369 92),Z2329,Z3641⟩,⟨Z630,Z1763,Z2666,Z3868⟩,⟨(R u96 Z811 96),Z1961,Z2977,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4060 u53 53) u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,Z960,(R u48 Z2019 48),(R u63 Z3036 63)⟩,⟨Z331,(R (R Z1179 u95 95) u119 119),Z2191,Z3432⟩,⟨Z521,(R Z1471 u61 61),(R Z2379 u112 112),Z3737⟩,⟨Z667,(R u34 Z1812 34),Z2794,Z3914⟩⟩,⟨⟨⟨Z158,Z4120,Z158,Z158⟩,(R u82 Z1009 82),(R Z2058 u112 112),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z353,(R u96 Z1225 96),Z2231,Z3498⟩,⟨Z551,(R u96 Z1528 96),(R u48 Z2460 48),Z3784⟩,⟨Z724,(R (R Z1875 u33 33) u53 53),Z2880,Z3938⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4159 u53 53) u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,Z2100,(R u63 Z3236 63)⟩,⟨(R u1 Z417 1),(R Z1286 u81 81),Z2283,Z3589⟩,⟨(R u92 Z597 92),(R u96 (R u92 Z1643 92) 96),(R (R Z2642 u119 119) u123 123),Z3840⟩,⟨(R u48 Z781 48),(R u98 Z1932 98),(R u125 Z2944 125),Z3964⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1121 82),(R u98 Z2145 98),Z3319⟩,⟨Z472,(R u96 (R u92 Z1421 92) 96),(R u48 Z2333 48),Z3654⟩,⟨Z634,(R Z1770 u33 33),Z2679,Z3880⟩,⟨(R u96 Z820 96),Z1977,(R Z2990 u50 50),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z964 u81 81),(R u48 Z2026 48),(R Z3093 u28 28)⟩,⟨Z335,Z1188,Z2198,Z3456⟩,⟨Z529,(R u125 Z1491 125),(R u63 (R u48 Z2392 48) 63),Z3745⟩,⟨Z671,(R u98 Z1827 98),(R (R Z2801 u114 114) u117 117),Z3918⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4127,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1023,(R Z2063 u112 112),Z3196⟩,⟨Z388,Z1235,(R u48 Z2240 48),Z3536⟩,⟨Z557,(R u96 Z1539 96),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3793⟩,⟨Z749,Z1893,Z2898,Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4163,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1089 18),(R Z2111 u97 97),(R u63 Z3244 63)⟩,⟨(R u65 Z440 65),(R u92 (R u82 Z1325 82) 92),(R Z2302 u61 61),Z3596⟩,⟨(R u92 Z610 92),(R u34 Z1719 34),Z2647,Z3854⟩,⟨(R u48 Z790 48),(R u98 Z1943 98),(R u125 Z2957 125),Z3971⟩⟩,⟨⟨Z304,Z1141,(R u98 Z2154 98),Z3325⟩,⟨Z498,(R u96 (R u92 Z1427 92) 96),(R u48 Z2345 48),Z3680⟩,⟨Z648,Z1781,Z2690,Z3884⟩,⟨(R u82 Z907 82),Z1984,(R Z3013 u114 114),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4047,(R u65 Z24 65),(R u65 Z24 65)⟩,Z934,(R Z2006 u111 111),(R u63 Z3023 63)⟩,⟨Z315,Z1155,(R u98 Z2163 98),Z3337⟩,⟨Z513,(R u96 (R u92 Z1438 92) 96),Z2364,Z3716⟩,⟨Z656,(R Z1794 u97 97),Z2753,Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4110,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z983 18),Z2040,(R u92 Z3117 92)⟩,⟨Z343,Z1212,(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨Z541,Z1506,(R u63 Z2402 63),Z3761⟩,⟨Z705,(R u98 Z1838 98),(R u63 Z2815 63),Z3928⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4132,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1052,Z2076,(R u125 Z3209 125)⟩,⟨Z403,Z1251,Z2257,Z3560⟩,⟨Z565,Z1551,Z2619,Z3817⟩,⟨(R Z771 u95 95),(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),Z3955⟩⟩,⟨⟨Z262,(R u82 Z1108 82),(R u34 Z2119 34),(R u63 Z3266 63)⟩,⟨(R u65 Z449 65),(R Z1364 u28 28),Z2320,Z3635⟩,⟨Z625,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2656,Z3863⟩,⟨(R u96 Z806 96),Z1955,Z2968,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4054,(R u1 Z89 1),(R u1 Z89 1)⟩,Z948,Z2011,(R u63 Z3030 63)⟩,⟨Z328,Z1167,Z2174,Z3399⟩,⟨Z518,Z1447,(R Z2376 u112 112),Z3724⟩,⟨Z660,(R u34 Z1802 34),(R (R Z2776 u50 50) u53 53),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),Z2047,(R u127 (R u125 Z3154 125) 127)⟩,⟨Z347,(R u96 Z1217 96),Z2226,Z3489⟩,⟨Z547,Z1519,(R u48 Z2457 48),Z3765⟩,⟨Z721,Z1852,(R Z2829 u53 53),(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4156,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1072 u81 81) u117 117),Z2093,(R u63 Z3233 63)⟩,⟨(R u1 Z408 1),Z1277,(R Z2274 u112 112),Z3577⟩,⟨(R Z590 u28 28),(R u63 Z1571 63),Z2630,Z3830⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1918 34),(R Z2935 u61 61),Z3959⟩⟩,⟨⟨Z281,(R u82 Z1115 82),(R u34 Z2134 34),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z459,(R u92 Z1370 92),(R u48 Z2330 48),Z3642⟩,⟨Z631,Z1764,(R Z2670 u50 50),Z3873⟩,⟨Z814,Z1964,Z2978,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4061,(R u1 Z101 1),(R u1 Z101 1)⟩,Z961,(R u48 Z2020 48),(R u63 Z3037 63)⟩,⟨Z332,(R (R Z1180 u95 95) u119 119),Z2193,Z3434⟩,⟨Z522,(R Z1473 u61 61),(R u63 (R u48 Z2385 48) 63),Z3738⟩,⟨Z668,(R u34 Z1815 34),Z2795,Z3915⟩⟩,⟨⟨⟨Z159,Z4121,Z159,Z159⟩,(R u92 (R u82 Z1010 82) 92),(R Z2059 u112 112),(R u125 (R Z3175 u117 117) 125)⟩,⟨Z365,(R u96 Z1226 96),Z2233,Z3500⟩,⟨Z554,(R u96 Z1529 96),(R u48 Z2461 48),Z3787⟩,⟨Z735,(R (R Z1877 u33 33) u53 53),Z2883,Z3939⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4160 u53 53) u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1081 18),Z2102,(R u63 Z3241 63)⟩,⟨(R u1 Z423 1),Z1288,(R Z2297 u61 61),Z3591⟩,⟨(R u92 Z599 92),(R u96 (R u92 Z1644 92) 96),(R Z2644 u123 123),Z3841⟩,⟨(R u48 Z784 48),(R u98 Z1936 98),Z2946,Z3965⟩⟩,⟨⟨(R Z296 u66 66),Z1126,(R u98 Z2148 98),Z3320⟩,⟨(R Z484 u2 2),(R u92 Z1424 92),Z2339,Z3661⟩,⟨Z645,Z1777,Z2680,Z3881⟩,⟨(R Z825 u112 112),Z1979,Z2992,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4103,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z966 u81 81),(R u48 Z2028 48),(R Z3094 u28 28)⟩,⟨Z336,Z1192,Z2200,Z3458⟩,⟨Z530,(R u125 Z1492 125),(R u63 Z2394 63),Z3756⟩,⟨Z677,(R u98 Z1828 98),(R (R Z2802 u114 114) u117 117),Z3919⟩⟩,⟨⟨⟨Z194,(R (R Z4128 u53 53) u117 117),Z194,Z194⟩,Z1025,Z2064,(R Z3198 u61 61)⟩,⟨Z399,Z1236,(R u48 Z2241 48),Z3539⟩,⟨Z558,(R u96 Z1540 96),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3794⟩,⟨Z750,(R (R Z1901 u97 97) u117 117),Z2904,Z3945⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1094 18),(R Z2112 u97 97),(R u63 Z3245 63)⟩,⟨(R u65 Z441 65),(R u92 (R u82 Z1328 82) 92),(R u125 Z2308 125),Z3613⟩,⟨(R u92 Z611 92),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2652,Z3858⟩,⟨(R u48 Z792 48),(R u98 Z1944 98),Z2958,Z3975⟩⟩,⟨⟨Z307,Z1148,(R u98 Z2157 98),Z3327⟩,⟨(R Z506 u66 66),(R u96 (R u92 Z1432 92) 96),Z2354,Z3683⟩,⟨Z650,Z1789,Z2691,Z3885⟩,⟨(R u82 Z910 82),Z1985,(R Z3015 u114 114),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R (R Z2008 u111 111) u119 119),(R u63 Z3024 63)⟩,⟨Z317,Z1156,Z2166,Z3339⟩,⟨Z515,(R u96 (R u92 Z1439 92) 96),Z2365,Z3718⟩,⟨Z657,(R Z1795 u97 97),Z2767,Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4111,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z986 18),Z2041,(R (R Z3118 u123 123) u128 128)⟩,⟨Z344,(R u96 Z1213 96),(R (R Z2221 u111 111) u123 123),Z3465⟩,⟨Z542,Z1508,(R u48 Z2446 48),Z3762⟩,⟨Z718,(R u98 Z1839 98),(R u63 Z2823 63),Z3929⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4153 u53 53) u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1057,Z2077,(R u125 Z3211 125)⟩,⟨Z404,(R Z1260 u17 17),Z2258,Z3572⟩,⟨Z572,(R u63 Z1566 63),Z2620,Z3818⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1911 34),(R Z2911 u128 128),(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1109 82),(R u34 Z2122 34),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u65 Z450 65),(R Z1366 u28 28),(R u125 Z2321 125),Z3637⟩,⟨Z627,Z1746,Z2664,Z3864⟩,⟨Z808,Z1958,Z2969,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4055,(R u1 Z91 1),(R u1 Z91 1)⟩,Z950,(R u48 Z2013 48),(R u63 Z3031 63)⟩,⟨Z329,(R Z1176 u95 95),Z2180,Z3412⟩,⟨Z519,(R Z1469 u61 61),(R Z2377 u112 112),Z3733⟩,⟨Z663,(R u34 Z1810 34),(R (R Z2778 u50 50) u53 53),Z3912⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,(R u82 Z1000 82),Z2053,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z348,(R u96 Z1222 96),(R u48 Z2229 48),Z3495⟩,⟨Z548,Z1520,(R u48 Z2458 48),Z3773⟩,⟨Z722,Z1854,Z2859,Z3936⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4157,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1074 u81 81) u117 117),Z2094,(R u63 Z3234 63)⟩,⟨(R u1 Z411 1),(R Z1282 u81 81),(R Z2275 u112 112),Z3578⟩,⟨(R Z591 u28 28),(R u63 Z1572 63),Z2636,Z3831⟩,⟨Z777,(R u34 Z1922 34),(R Z2938 u61 61),Z3960⟩⟩,⟨⟨Z287,(R u82 Z1119 82),(R u34 Z2135 34),Z3317⟩,⟨Z460,(R u92 Z1375 92),(R u48 Z2331 48),Z3644⟩,⟨Z632,Z1765,(R Z2671 u50 50),Z3874⟩,⟨(R u96 Z815 96),Z1968,Z2984,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4062,(R u1 Z103 1),(R u1 Z103 1)⟩,Z962,Z2021,Z3071⟩,⟨Z333,(R (R Z1181 u95 95) u119 119),Z2195,Z3437⟩,⟨Z524,(R u125 Z1482 125),(R u63 (R u48 Z2388 48) 63),Z3739⟩,⟨Z669,Z1824,Z2799,Z3916⟩⟩,⟨⟨⟨Z185,Z4122,Z185,Z185⟩,(R u92 (R u82 Z1011 82) 92),(R Z2061 u112 112),Z3177⟩,⟨Z378,(R u96 Z1228 96),(R u48 Z2235 48),Z3524⟩,⟨Z555,(R u96 Z1530 96),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3789⟩,⟨Z747,Z1880,Z2884,Z3940⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4161 u53 53) u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1082 18),Z2103,(R u63 Z3242 63)⟩,⟨(R u1 Z424 1),(R u18 Z1297 18),(R Z2299 u61 61),Z3593⟩,⟨(R u92 Z601 92),(R u96 (R u92 Z1649 92) 96),(R (R Z2645 u119 119) u123 123),Z3848⟩,⟨(R u48 Z786 48),(R u98 Z1937 98),(R u125 Z2955 125),Z3969⟩⟩,⟨⟨(R Z298 u66 66),Z1129,(R u98 Z2151 98),Z3321⟩,⟨Z492,(R u96 (R u92 Z1425 92) 96),(R u48 Z2341 48),Z3668⟩,⟨Z646,Z1778,Z2681,Z3882⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1982,Z2994,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z967 u81 81),(R u48 Z2029 48),(R Z3096 u28 28)⟩,⟨Z340,Z1201,Z2205,Z3460⟩,⟨Z531,(R u125 Z1493 125),(R u63 Z2396 63),Z3758⟩,⟨Z694,(R u98 Z1829 98),(R (R Z2804 u114 114) u117 117),Z3922⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4129,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1037,Z2065,(R Z3200 u61 61)⟩,⟨Z400,Z1242,(R u48 Z2242 48),Z3540⟩,⟨Z559,(R u96 Z1541 96),Z2594,Z3799⟩,⟨Z751,(R (R Z1903 u97 97) u117 117),(R (R Z2906 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4165,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1095 18),(R Z2114 u97 97),(R u63 Z3246 63)⟩,⟨(R u65 Z443 65),(R u92 (R u82 Z1329 82) 92),Z2309,Z3620⟩,⟨Z618,(R u98 Z1735 98),Z2653,Z3859⟩,⟨(R u48 Z795 48),(R u98 Z1948 98),(R Z2962 u123 123),(R (R Z3976 u53 53) u117 117)⟩⟩,⟨⟨Z308,Z1152,(R u98 Z2158 98),Z3328⟩,⟨(R Z509 u66 66),(R u96 (R u92 Z1433 92) 96),Z2361,Z3684⟩,⟨Z651,Z1790,(R Z2696 u114 114),Z3886⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1991,(R Z3016 u114 114),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
