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
private def s2012356 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440925) (lf 90119) (lf 90119)) (lf 720663361889681550) (lf 5436416071) (lf 14966972575)) (node (node (lf 918828891648401546) (lf 3490135) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288703019) (lf 100949364644899552838074382) (lf 131957301805228)) (node (node (lf 15944596496403) (lf 3539327) (lf 15944596496403) (lf 15944596496403)) (lf 133603213631667) (lf 6241820693) (lf 68727597867061)) (node (node (lf 32437539397651) (lf 126456320278586) (lf 32437539397651) (lf 32437539397651)) (lf 33539064504349) (lf 51133398278219) (lf 139105067245757))) (node (node (node (lf 9597689991) (lf 3309863) (lf 9597689991) (lf 9597689991)) (lf 88521357631633) (lf 14027399305) (lf 56631493189671)) (node (node (lf 9731956871) (lf 3514795) (lf 9731956871) (lf 9731956871)) (lf 11879669903) (lf 62127843434513) (lf 62129722695729)) (node (node (lf 47830836387863) (lf 86871619387416) (lf 47830836387863) (lf 47830836387863)) (lf 12685058197) (lf 65426915254295) (lf 8121147507)) (node (node (lf 102814874558603) (lf 1753174) (lf 102814874558603) (lf 102814874558603)) (lf 12685058205) (lf 120410684874907) (lf 1007711))) (node (node (node (lf 92919001325703) (lf 3309881) (lf 92919001325703) (lf 92919001325703)) (lf 56628540137479) (lf 119860459298954) (lf 66528037642343)) (node (node (lf 82209907429036952849072136) (lf 3441009) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450157) (lf 1080978823360086160) (lf 1990771)) (node (node (lf 118209782161559) (lf 117658213859356) (lf 118209782161559) (lf 118209782161559)) (lf 12282380438) (lf 999917878962176198) (lf 113643749955258445145505848)) (node (node (lf 33537051025429) (lf 1966192) (lf 33537051025429) (lf 33537051025429)) (lf 12617908384) (lf 8389369933) (lf 1056889))) (node (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (lf 7046766601) (lf 15906513101) (lf 136904835670185)) (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (lf 32439284441139) (lf 133605092925651) (lf 134706483585203)) (node (node (lf 84628054144109948558278664) (lf 133051511095326) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 94905178124558541550600218) (lf 8120901705) (lf 16980598971)) (node (lf 8117414157133615939724) (lf 12027664488512367419398) (lf 1826911) (lf 3424519)))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1204359) (lf 1204359)) (lf 999886538786652302) (lf 5973352521) (lf 12987084340327049003040)) (node (node (lf 17043571204107) (lf 3391835) (lf 17043571204107) (lf 17043571204107)) (lf 7315365933) (lf 113813078204559) (lf 7584211023)) (node (node (lf 10182981059645553156114) (lf 100065222246416) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1089973376620331187) (lf 16443416787) (lf 13724936103172250435636)) (node (node (lf 50031738724379) (lf 136351925076026) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860061) (lf 67626206978075) (lf 139104664395965))) (node (node (node (lf 10134610055) (lf 3326251) (lf 10134610055) (lf 10134610055)) (lf 10805829777) (lf 8560262142083443769480) (lf 108203214782563297027211302)) (node (node (lf 10671480971) (lf 3342691) (lf 10671480971) (lf 10671480971)) (lf 11476983951) (lf 5436416017) (lf 111225898279995991730552880)) (node (node (lf 47830836371475) (lf 117657945423896) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 103367511432038939215052822) (lf 7986896999)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 16980091037) (lf 9224371956933029675162) (lf 909407))) (node (node (node (lf 900812294115631238) (lf 3506491) (lf 900812294115631238) (lf 900812294115631238)) (lf 15503532199) (lf 6241755211) (lf 66528037642281)) (node (node (lf 114910844559501) (lf 3539313) (lf 114910844559501) (lf 114910844559501)) (lf 11879653521) (lf 63227757764691) (lf 64329148555315)) (node (node (lf 100615985488007) (lf 131951865233436) (lf 100615985488007) (lf 100615985488007)) (lf 66524279136309) (lf 999917878962077846) (lf 16712106200)) (node (node (lf 85835946946058649289785356) (lf 133057014022256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1679561) (lf 139103053766869) (lf 3195139))) (node (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (lf 11879653513) (lf 8707854109071898132620) (lf 1117024664621220008)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 63225610002451) (lf 133605092909203) (lf 133605898215603)) (node (node (lf 119307817394327) (lf 113261912113206) (lf 119307817394327) (lf 119307817394327)) (lf 138001394393267) (lf 136903762043093) (lf 1135045111048782010)) (node (lf 86441664369572614550798358) (lf 127007486189767) (lf 778271) (lf 3375377)))) (node (node (node (node (lf 1006706695) (lf 3522847) (lf 1006706695) (lf 1006706695)) (lf 18144022437905) (lf 7047028745) (lf 1859683)) (node (node (lf 43432789811215) (lf 3539291) (lf 43432789811215) (lf 43432789811215)) (lf 11611234445) (lf 8781650092566125297806) (lf 1974511)) (node (node (lf 954862087250813074) (lf 119856431841296) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639475) (lf 14564368533) (lf 139104664576213)) (node (node (lf 50029859659787) (lf 126457662455886) (lf 50029859659787) (lf 50029859659787)) (lf 12685107373) (lf 104576584825608357357961242) (lf 1139548160517701820))) (node (node (node (lf 13355901063) (lf 3326259) (lf 13355901063) (lf 13355901063)) (lf 10805780625) (lf 50033081278475) (lf 128108608413863)) (node (node (lf 113810124955783) (lf 3506535) (lf 113810124955783) (lf 113810124955783)) (lf 130853696258214) (lf 114912858316945) (lf 132507057856689)) (node (node (lf 87421443301523) (lf 131951596797976) (lf 87421443301523) (lf 87421443301523)) (lf 93696104730989123407855654) (lf 119311441748119) (lf 7986798647)) (node (node (lf 120409073868947) (lf 133055537627226) (lf 120409073868947) (lf 120409073868947)) (lf 4228341815) (lf 1810525) (lf 2056431))) (node (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (lf 15503515783) (lf 7315628109) (lf 136905372803303)) (node (node (lf 7674638256168252850316) (lf 3506547) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16174686353) (lf 63228026216531) (lf 111830139851395719213367346)) (node (node (lf 6715326495144419672198) (lf 100066161770526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279119897) (lf 66526426882133) (lf 8389615731)) (node (node (lf 85837127663781805736230924) (lf 138554706460786) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1630279) (lf 139103053766813) (lf 3293443))) (node (node (node (lf 7453250302387237781643) (lf 3539279) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1400875) (lf 61028331806791) (lf 68726792233005)) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (lf 11289920815357093109778) (lf 1089988771796639890) (lf 1099011914909499570)) (node (node (lf 972861642219094152) (lf 1490998) (lf 972861642219094152) (lf 972861642219094152)) (lf 102816351084699) (lf 136903762043033) (lf 68727329366109)) (node (lf 88521357615247) (lf 118211393151111) (lf 6376054863) (lf 3178773)))) (node (node (node (node (lf 4764852231) (lf 3309861) (lf 4764852231) (lf 4764852231)) (lf 2214830105) (lf 15638012103) (lf 1982691)) (node (node (lf 87420906365067) (lf 3408225) (lf 87420906365067) (lf 87420906365067)) (lf 12684992653) (lf 5436465229) (lf 1974385)) (node (node (lf 30238247673875) (lf 133050571571216) (lf 30238247673875) (lf 30238247673875)) (lf 7852204085) (lf 1761367) (lf 1135043461982863540)) (node (node (lf 102815008792731) (lf 136353267253326) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021045) (lf 121510733439131) (lf 1056879))) (node (node (node (lf 22541666230281) (lf 3522871) (lf 22541666230281) (lf 22541666230281)) (lf 1482921) (lf 113813212455051) (lf 1071984270166999206)) (node (node (lf 1187857) (lf 3244397) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 132505178579089) (lf 1085498367919587504)) (node (node (lf 100615985504407) (lf 86871887822876) (lf 100615985504407) (lf 100615985504407)) (lf 93696104730988573316399126) (lf 122609976631495) (lf 66527500640313)) (node (node (lf 8043618172539944263826) (lf 131956831289446) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 12685025441) (lf 6241869853) (lf 8658067577))) (node (node (node (lf 5033385995) (lf 3260741) (lf 5033385995) (lf 5033385995)) (lf 3825606697) (lf 14832738507) (lf 136904835915945)) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 12470404365078758055954) (lf 138005152948435)) (node (node (lf 7896026205551489900678) (lf 119857371365406) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1531963) (lf 66526426882121) (lf 8255332411)) (node (lf 121508719763613) (lf 56630687948871) (lf 995415378645057692) (lf 3482023))) (node (node (node (lf 95117487743115) (lf 3342675) (lf 95117487743115) (lf 95117487743115)) (lf 11611234443) (lf 61028197523471) (lf 139104396091565)) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (lf 102816485367955) (lf 6241820755) (lf 68727597867123)) (node (node (lf 17044376608787) (lf 138550679928886) (lf 17044376608787) (lf 17044376608787)) (lf 1126003273486450842) (lf 1117012018962530456) (lf 114852675792889672658419772)) (node (lf 122606352326799) (lf 1035941177416278150) (lf 14967070927) (lf 3375385))))) (node (node (node (node (node (lf 155655) (lf 3490077) (lf 155655) (lf 155655)) (lf 999887088878043286) (lf 5973286983) (lf 1004422578034032798)) (node (node (lf 918828892453707914) (lf 3539287) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 114912858300615) (lf 138554371571884)) (node (node (lf 29139004497941) (lf 83572547584016) (lf 29139004497941) (lf 29139004497941)) (lf 133602945163411) (lf 7852433429) (lf 68727329169461)) (node (node (lf 50029725442067) (lf 1523770) (lf 50029725442067) (lf 50029725442067)) (lf 68723570860085) (lf 67626206978131) (lf 139105067180221))) (node (node (node (lf 10134560903) (lf 3326247) (lf 10134560903) (lf 10134560903)) (lf 10805829789) (lf 15638143177) (lf 108203214782563847118798918)) (node (node (lf 113809185431687) (lf 3539297) (lf 113809185431687) (lf 113809185431687)) (lf 16040468651) (lf 7583965261) (lf 111225898279995991999184976)) (node (node (lf 30238247673863) (lf 100065759117336) (lf 30238247673863) (lf 30238247673863)) (lf 16443220149) (lf 65426781003799) (lf 8121147495)) (node (node (lf 120407060603019) (lf 131955757547606) (lf 120407060603019) (lf 120407060603019)) (lf 16980091061) (lf 138003407855771) (lf 1007679))) (node (node (node (lf 92919001391241) (lf 3326265) (lf 92919001391241) (lf 92919001391241)) (lf 1324114368224616454) (lf 119860593516682) (lf 62129454243913)) (node (node (lf 114908697059465) (lf 3457393) (lf 114908697059465) (lf 114908697059465)) (lf 11879686289) (lf 1080978823225868432) (lf 65428794531923)) (node (node (lf 100615985488019) (lf 119857237147676) (lf 100615985488019) (lf 100615985488019)) (lf 12282282134) (lf 8191327264458147414166) (lf 136905641238745)) (node (node (lf 51129237069837) (lf 1982578) (lf 51129237069837) (lf 51129237069837)) (lf 1441952) (lf 6241755165) (lf 1056881))) (node (node (node (lf 13624254603) (lf 3424585) (lf 13624254603) (lf 13624254603)) (lf 11879653543) (lf 15906611405) (lf 1117024664621465768)) (node (node (lf 3422773267) (lf 3506553) (lf 3422773267) (lf 3422773267)) (lf 63225610018867) (lf 133605361361107) (lf 138005018599635)) (node (node (lf 84628054252200188107210772) (lf 136350046027806) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 94905178124557991190806554) (lf 5973286937) (lf 16846315739)) (node (lf 1302559) (lf 12027736546106405347334) (lf 778331) (lf 3211529)))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1204363) (lf 1204363)) (lf 1318945) (lf 7047094345) (lf 12987084340327048937504)) (node (node (lf 43431850270731) (lf 3440987) (lf 43431850270731) (lf 43431850270731)) (lf 7315234829) (lf 8781650092566125297862) (lf 7449927759)) (node (node (lf 99516339626131) (lf 102264245534736) (lf 99516339626131) (lf 99516339626131)) (lf 1089971177462849682) (lf 14295916693) (lf 139104933028083)) (node (node (lf 32437673615379) (lf 138550948364346) (lf 32437673615379) (lf 32437673615379)) (lf 68723570810909) (lf 67626072694811) (lf 1139548161054703836))) (node (node (node (lf 11208351879) (lf 3211569) (lf 11208351879) (lf 11208351879)) (lf 88521223381137) (lf 1663051) (lf 131407277777123)) (node (node (lf 113810124955787) (lf 3359079) (lf 113810124955787) (lf 113810124955787)) (lf 16040419495) (lf 7583965201) (lf 132507192107185)) (node (node (lf 30238650327047) (lf 119856968712216) (lf 30238650327047) (lf 30238650327047)) (lf 34638441930803) (lf 103367511432038389123694614) (lf 7986896983)) (node (node (lf 102815008776331) (lf 126458467762266) (lf 102815008776331) (lf 102815008776331)) (lf 139100905971869) (lf 9224371956933029609626) (lf 909375))) (node (node (node (lf 900812294652502150) (lf 3522875) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875314855) (lf 6241787981) (lf 62129453998121)) (node (node (lf 114910844690577) (lf 3359091) (lf 114910844690577) (lf 114910844690577)) (lf 16174686377) (lf 63228026200147) (lf 64329148424243)) (node (node (lf 118208171532423) (lf 133051376877596) (lf 118208171532423) (lf 118208171532423)) (lf 31339772715033) (lf 999917328870719638) (lf 16712007896)) (node (node (lf 85837127537679366701088780) (lf 136355548954736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1745097) (lf 121510733455517) (lf 3219847))) (node (node (node (lf 11476885643) (lf 3440975) (lf 11476885643) (lf 11476885643)) (lf 15637815465) (lf 1695823) (lf 1941613)) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (lf 63225878437907) (lf 133605361344659) (lf 1126034063570518226)) (node (node (lf 720660063086346376) (lf 117659958689846) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916399583387) (lf 119311441764505) (lf 2072701)) (node (lf 86441664369572614550798350) (lf 127008023060679) (lf 6376087639) (lf 3457297)))) (node (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (lf 2214846489) (lf 99135754527527676485877768) (lf 23757373539)) (node (node (lf 43432789794827) (lf 3244381) (lf 43432789794827) (lf 43432789794827)) (lf 15906218155) (lf 8781650092566125265038) (lf 16040911055)) (node (node (lf 954862087519248530) (lf 126453501706256) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171315) (lf 16443482325) (lf 139104664576181)) (node (node (lf 50031738740763) (lf 1687630) (lf 50031738740763) (lf 50031738740763)) (lf 12685107357) (lf 104576584825608357357895706) (lf 1139544861982818492))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (lf 725166411895472272) (lf 1486230763086635018) (lf 131407143526599)) (node (node (lf 13892706439) (lf 3539303) (lf 13892706439) (lf 13892706439)) (lf 130853696258190) (lf 132505178595529) (lf 132507057660081)) (node (node (lf 100615582834835) (lf 133051108442136) (lf 100615582834835) (lf 100615582834835)) (lf 93696104730989123407855638) (lf 122610110881991) (lf 7986667575)) (node (node (lf 120409073868939) (lf 136354072559706) (lf 120409073868939) (lf 120409073868939)) (lf 4228341791) (lf 6241869909) (lf 2056415))) (node (node (node (lf 1812062219) (lf 3178821) (lf 1812062219) (lf 1812062219)) (lf 1035927981128999046) (lf 6241755149) (lf 132506789404873)) (node (node (lf 7674638256168252850312) (lf 3539315) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686289) (lf 50033618214931) (lf 111830139851395719213236274)) (node (node (lf 7895918115861830975622) (lf 102265185058846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279021593) (lf 5973401673) (lf 8389615707)) (node (node (lf 103914654638235) (lf 138555109113976) (lf 103914654638235) (lf 103914654638235)) (lf 47834058006599) (lf 139103053717661) (lf 3326211))) (node (node (node (lf 15944059559947) (lf 3211601) (lf 15944059559947) (lf 15944059559947)) (lf 163831125213227) (lf 44535523106831) (lf 1639371844329504812)) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (lf 102816619602099) (lf 1089990970819895442) (lf 9224471048769685307570)) (node (node (lf 972865490711134344) (lf 131953610063926) (lf 972865490711134344) (lf 972865490711134344)) (lf 138001260044443) (lf 136903762026649) (lf 68727329366077)) (node (lf 122606352326811) (lf 127007486173319) (lf 6376054815) (lf 3277077)))) (node (node (node (node (lf 4764917767) (lf 3326245) (lf 4764917767) (lf 4764917767)) (lf 2214830097) (lf 13490512009) (lf 1892455)) (node (node (lf 9731956875) (lf 3440993) (lf 9731956875) (lf 9731956875)) (lf 15906349229) (lf 5436465225) (lf 62129856946281)) (node (node (lf 47830433718291) (lf 136349106503696) (lf 47830433718291) (lf 47830433718291)) (lf 12685058227) (lf 65426915254355) (lf 1117027414004367540)) (node (node (lf 120407194837147) (lf 138552290541646) (lf 120407194837147) (lf 120407194837147)) (lf 103916399599773) (lf 121510733373595) (lf 1056831))) (node (node (node (lf 40133852274697) (lf 3178809) (lf 40133852274697) (lf 40133852274697)) (lf 1482925) (lf 120410282221707) (lf 1071984270166769830)) (node (node (lf 26939175837705) (lf 3309933) (lf 26939175837705) (lf 26939175837705)) (lf 62125695672337) (lf 132505178546321) (lf 1085498367919390896)) (node (node (lf 118208171548823) (lf 100066027552796) (lf 118208171548823) (lf 118208171548823)) (lf 100617327796375) (lf 122609976631447) (lf 113643749955258445950943320)) (node (node (lf 8043618172539944263818) (lf 133056342933606) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12617908384) (lf 68725718605853) (lf 8658067569))) (node (node (node (lf 80396297311661228071944203) (lf 3293509) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 3288670217) (lf 15906480331) (lf 136905372803273)) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (lf 16174686377) (lf 12470512451469814947858) (lf 138005152948403)) (node (node (lf 7896026205551422750854) (lf 126454441230366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 67623924949019) (lf 66526426882073) (lf 8255135803)) (node (lf 121508719730837) (lf 47834057990151) (lf 1135028616763703452) (lf 3514795))) (node (node (node (lf 112711552835723) (lf 3359063) (lf 112711552835723) (lf 112711552835723)) (lf 12550758539) (lf 100949364644900102929465414) (lf 139104127393965)) (node (node (lf 14161436819) (lf 3441023) (lf 14161436819) (lf 14161436819)) (lf 133603213615283) (lf 7852433491) (lf 66528306159701)) (node (node (lf 17044376608779) (lf 113262180548666) (lf 17044376608779) (lf 17044376608779)) (lf 1126003273486385306) (lf 1117012018962432152) (lf 114852675792889672658288700)) (node (lf 87421577519247) (lf 1035945575462789254) (lf 14967070879) (lf 3490073))))) (node (node (node (node (node (lf 141838208024582) (lf 3522845) (lf 141838208024582) (lf 141838208024582)) (lf 999887088878043278) (lf 7047028807) (lf 6241853521)) (node (node (lf 918828892453732493) (lf 3211609) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315234859) (lf 114912858300559) (lf 1957999)) (node (node (lf 46731190542357) (lf 85771570872336) (lf 46731190542357) (lf 46731190542357)) (lf 133603213598867) (lf 14564368595) (lf 13724918087124272185396)) (node (node (lf 32437539397643) (lf 131953878499386) (lf 32437539397643) (lf 32437539397643)) (lf 33539064438813) (lf 51133398278171) (lf 139104664527069))) (node (node (node (lf 11208302727) (lf 3244331) (lf 11208302727) (lf 11208302727)) (lf 88521357598865) (lf 14564270217) (lf 108203214782563847118798886)) (node (node (lf 10671497359) (lf 3162467) (lf 10671497359) (lf 10671497359)) (lf 11879637135) (lf 5436448785) (lf 111225898279995991999184944)) (node (node (lf 47832447000599) (lf 102264782405656) (lf 47832447000599) (lf 47832447000599)) (lf 16443154581) (lf 103367511432038939215151174) (lf 8121147479)) (node (node (lf 120409073885339) (lf 133055269191766) (lf 120409073885339) (lf 120409073885339)) (lf 12684992669) (lf 9224371956933029675210) (lf 974959))) (node (node (node (lf 110511187435657) (lf 3359035) (lf 110511187435657) (lf 110511187435657)) (lf 12282306727) (lf 1679437) (lf 62129454243881)) (node (node (lf 114909770817679) (lf 3482023) (lf 114909770817679) (lf 114909770817679)) (lf 16174686381) (lf 1728595) (lf 67627817787443)) (node (node (lf 118208171532435) (lf 126454307012636) (lf 118208171532435) (lf 118208171532435)) (lf 100617260679318) (lf 999917878962176150) (lf 136905574121688)) (node (node (lf 51131384569883) (lf 2031736) (lf 51131384569883) (lf 51131384569883)) (lf 630857) (lf 8389369885) (lf 3162371))) (node (node (node (lf 10403045515) (lf 3162443) (lf 10403045515) (lf 10403045515)) (lf 11342766217) (lf 14832738445) (lf 1080992019110232232)) (node (node (lf 5570256915) (lf 3539321) (lf 5570256915) (lf 5570256915)) (lf 63225878454323) (lf 133605361377491) (lf 138005018599603)) (node (node (lf 84628054252200188107210760) (lf 138549069316126) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399648939) (lf 8120901657) (lf 16846315707)) (node (lf 17044242358287) (lf 12027736550504451858438) (lf 778327) (lf 3358987)))) (node (node (node (node (lf 9799024774) (lf 3473695) (lf 9799024774) (lf 9799024774)) (lf 18144022470681) (lf 5436416009) (lf 12987084340326780502048)) (node (node (lf 17043571204103) (lf 3473755) (lf 17043571204103) (lf 17043571204103)) (lf 11879686315) (lf 8191291231262545068174) (lf 16175194343)) (node (node (lf 99516339658901) (lf 113259361976336) (lf 99516339658901) (lf 99516339658901)) (lf 1089973376486105234) (lf 14832836821) (lf 136905641320661)) (node (node (lf 50029859659795) (lf 117661569302606) (lf 50029859659795) (lf 50029859659795)) (lf 68723570745373) (lf 67626072629275) (lf 1139548161054703804))) (node (node (node (lf 13355835527) (lf 3162419) (lf 13355835527) (lf 13355835527)) (lf 10805813401) (lf 50033081294923) (lf 128108608643271)) (node (node (lf 13892706443) (lf 3424615) (lf 13892706443) (lf 13892706443)) (lf 16040386703) (lf 101553901283135817486237712) (lf 132507192074417)) (node (node (lf 47830836371463) (lf 126454038577176) (lf 47830836371463) (lf 47830836371463)) (lf 34638441930791) (lf 122610110882003) (lf 7986896951)) (node (node (lf 120407194820747) (lf 1785946) (lf 120407194820747) (lf 120407194820747)) (lf 139100905906333) (lf 9224362949183415074970) (lf 778303))) (node (node (node (lf 900812294652559497) (lf 3162431) (lf 900812294652559497) (lf 900812294652559497)) (lf 12282290311) (lf 7315529805) (lf 13282160193960348811304)) (node (node (lf 7674566190327676371080) (lf 3391859) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450129) (lf 50033483997203) (lf 65428660052019)) (node (node (lf 118209782210711) (lf 136349911810076) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136297) (lf 1777753) (lf 136905574121688)) (node (node (lf 85837127663781805736280084) (lf 138554572243056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1745101) (lf 139103053766861) (lf 3227907))) (node (node (node (lf 13624369291) (lf 3457359) (lf 13624369291) (lf 13624369291)) (lf 15637749897) (lf 61028331806795) (lf 68727060930637)) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (lf 11289668611578937106450) (lf 1089990970954121427) (lf 1126034063570518194)) (node (node (lf 7969714099905612644488) (lf 119858981978166) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 138001394393259) (lf 136903762043081) (lf 68727732084845)) (node (lf 86441664369572614550765582) (lf 118210990497927) (lf 6376087631) (lf 3490065)))) (node (node (node (node (lf 1543626759) (lf 3195173) (lf 1543626759) (lf 1543626759)) (lf 2214846481) (lf 14027399367) (lf 23757471843)) (node (node (lf 43432789794823) (lf 3318163) (lf 43432789794823) (lf 43432789794823)) (lf 12685025453) (lf 8781650092016033906830) (lf 1958119)) (node (node (lf 1237015) (lf 1179664) (lf 1237015) (lf 1237015)) (lf 4094107701) (lf 14832803989) (lf 139104933028021)) (node (node (lf 87421711769747) (lf 131955220676686) (lf 87421711769747) (lf 87421711769747)) (lf 16980091067) (lf 104576584825607806998102042) (lf 1056891))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 160532187676712) (lf 1486237360156401674) (lf 127008828350631)) (node (node (lf 13892837519) (lf 3211625) (lf 13892837519) (lf 13892837519)) (lf 130853696225422) (lf 114912858284177) (lf 132506789224625)) (node (node (lf 118207768879251) (lf 136349643374616) (lf 118207768879251) (lf 118207768879251)) (lf 93696104703966975552176150) (lf 122610110881943) (lf 2039929)) (node (node (lf 6862900449933387776138) (lf 138553095848026) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 4228309023) (lf 6241869901) (lf 1958111))) (node (node (node (lf 2885804043) (lf 3195205) (lf 2885804043) (lf 2885804043)) (lf 1384489) (lf 7315496973) (lf 132506789404841)) (node (node (lf 7674638256168252833928) (lf 3309941) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16174686381) (lf 63227757748243) (lf 111830139851395168316571698)) (node (node (lf 7896026205551489900690) (lf 113260301500446) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 11511025036863824265240) (lf 8120901719) (lf 8389615675)) (node (lf 121506840682651) (lf 56630151028807) (lf 139103053652125) (lf 3350935))) (node (node (node (lf 24740957921293) (lf 3162451) (lf 24740957921293) (lf 24740957921293)) (lf 163830185680906) (lf 61028331806735) (lf 1639378441399271468)) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (lf 100617462112403) (lf 1089990970954113170) (lf 1126033512673722546)) (node (node (lf 972865490711117960) (lf 133053121708086) (lf 972865490711117960) (lf 972865490711117960)) (lf 846779546229620890) (lf 136903761928345) (lf 68727329235005)) (node (lf 88521357582479) (lf 127008023044231) (lf 6375989279) (lf 3293461)))) (node (node (node (node (lf 4765048839) (lf 3162407) (lf 4765048839) (lf 4765048839)) (lf 2214797329) (lf 14564335817) (lf 61029942616103)) (node (node (lf 113809185431691) (lf 3473761) (lf 113809185431691) (lf 113809185431691)) (lf 15906218125) (lf 7583965263) (lf 62129856946257)) (node (node (lf 17044108140551) (lf 138548129792016) (lf 17044108140551) (lf 17044108140551)) (lf 12148170901) (lf 48934106587159) (lf 1135041812513849524)) (node (node (lf 102814874558611) (lf 119861129461846) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021037) (lf 122610245066907) (lf 1007735))) (node (node (node (lf 9740205152083657170950) (lf 3211577) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12081004712) (lf 120410416439435) (lf 1071983720075411622)) (node (node (lf 82209907356971112272592904) (lf 3342701) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 62125695639569) (lf 941365585509941392) (lf 1085498367650955440)) (node (node (lf 100615582834823) (lf 102265050841116) (lf 100615582834823) (lf 100615582834823)) (lf 100617260679318) (lf 118211661586583) (lf 113643749955258445950943288)) (node (node (lf 8043618171440365453450) (lf 136354877866086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1540272) (lf 8389369941) (lf 1056893))) (node (node (node (lf 9597722763) (lf 3342661) (lf 9597722763) (lf 9597722763)) (lf 7046832169) (lf 13758980237) (lf 136905372803241)) (node (node (lf 3422724115) (lf 3408249) (lf 3422724115) (lf 3422724115)) (lf 16174686353) (lf 12470512453668838203410) (lf 134706483716307)) (node (node (lf 1253401) (lf 1294366) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665770) (lf 8120901717) (lf 16980599027)) (node (lf 8117288054694580748428) (lf 56630151012359) (lf 1135028616763637916) (lf 3547567))) (node (node (node (lf 112711552868493) (lf 3408215) (lf 112711552868493) (lf 112711552868493)) (lf 102266125508746) (lf 100949364644900102929465358) (lf 138554573168844)) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602810945683) (lf 6241853525) (lf 68727329415253)) (node (node (lf 32437673631771) (lf 117660227125306) (lf 32437673631771) (lf 32437673631771)) (lf 1126002723126591642) (lf 1117012018828214424) (lf 114852675792889672121417788)) (node (lf 122606218076311) (lf 1035945575865442438) (lf 14967038159) (lf 3522841))))) (node (node (node (node (node (lf 1138823) (lf 3359007) (lf 1138823) (lf 1138823)) (lf 999887088878010510) (lf 4899528713) (lf 12987084340327049003088)) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 122609573945487) (lf 7584211047)) (node (node (lf 10182981059645284720658) (lf 86871082516496) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 837769598330101906) (lf 14832804051) (lf 13724936101522781667380)) (node (node (lf 50029725442059) (lf 133053390143546) (lf 50029725442059) (lf 50029725442059)) (lf 68723570860077) (lf 51133398212635) (lf 139104664527037))) (node (node (node (lf 13355786375) (lf 3309867) (lf 13355786375) (lf 13355786375)) (lf 10805829785) (lf 15638012041) (lf 108203214782563847118569510)) (node (node (lf 13892722831) (lf 3309923) (lf 13892722831) (lf 13892722831)) (lf 16040468647) (lf 7583965257) (lf 111225898279995991998988336)) (node (node (lf 30238650327059) (lf 113259898847256) (lf 30238650327059) (lf 30238650327059)) (lf 1098981675319574676) (lf 103367511432038939215151126) (lf 8121147447)) (node (node (lf 102815008776339) (lf 136353804124246) (lf 102815008776339) (lf 102815008776339)) (lf 16980091053) (lf 8191345281055680184474) (lf 974911))) (node (node (node (lf 756688309946753158) (lf 3391803) (lf 756688309946753158) (lf 756688309946753158)) (lf 11342766215) (lf 5436448843) (lf 66528037642313)) (node (node (lf 114910844559503) (lf 3506545) (lf 114910844559503) (lf 114910844559503)) (lf 1450153) (lf 50033618231379) (lf 64329148555347)) (node (node (lf 118209782145171) (lf 1277980) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813337) (lf 972895731106496662) (lf 16712106216)) (node (node (lf 51131384569869) (lf 2064508) (lf 51131384569869) (lf 51131384569869)) (lf 178126521466952) (lf 105181121517887267174711324) (lf 3187075))) (node (node (node (lf 11476787339) (lf 3342667) (lf 11476787339) (lf 11476787339)) (lf 15637749927) (lf 15906480269) (lf 1117020816129196200)) (node (node (lf 5570453523) (lf 3187075) (lf 5570453523) (lf 5570453523)) (lf 63225878470707) (lf 120410953375891) (lf 138005018468531)) (node (node (lf 84628054252200188107194376) (lf 102266795671606) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916399648923) (lf 103972048106303450790821912) (lf 16846119099)) (node (lf 86441664234464075638292494) (lf 118211393167559) (lf 778319) (lf 3244303)))) (node (node (node (node (lf 1105927) (lf 3490079) (lf 1105927) (lf 1105927)) (lf 2214846493) (lf 7047159881) (lf 12987084339227268874272)) (node (node (lf 43431850270727) (lf 3490139) (lf 43431850270727) (lf 43431850270727)) (lf 12684992683) (lf 8781587041621250719886) (lf 16175194319)) (node (node (lf 117108525703317) (lf 117657408552976) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 16443449557) (lf 136905641320629)) (node (node (lf 32437673615371) (lf 119860592590926) (lf 32437673615371) (lf 32437673615371)) (lf 12685107381) (lf 104576584825608357357961290) (lf 1139548161054572732))) (node (node (node (lf 11208417415) (lf 3309875) (lf 11208417415) (lf 11208417415)) (lf 10805813393) (lf 43435877294091) (lf 128108608643239)) (node (node (lf 10671480967) (lf 3457383) (lf 10671480967) (lf 10671480967)) (lf 96768433111182) (lf 132505178595533) (lf 132507057856721)) (node (node (lf 47832447049751) (lf 1245208) (lf 47832447049751) (lf 47832447049751)) (lf 34638441930775) (lf 119311441748167) (lf 7986798679)) (node (node (lf 120409073901723) (lf 131956025983066) (lf 120409073901723) (lf 120409073901723)) (lf 9298010295745849426076) (lf 9224371956382669815962) (lf 115457138689183988937637950))) (node (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (lf 15503646887) (lf 5436448781) (lf 13282196222757367775272)) (node (node (lf 7674638247921714299016) (lf 3424627) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1974449) (lf 63227623530515) (lf 111830139851395719213367378)) (node (node (lf 118209782145159) (lf 138548935098396) (lf 118209782145159) (lf 118209782145159)) (lf 66524279136281) (lf 5973401685) (lf 2056315)) (node (node (lf 85837127663781805736280076) (lf 136355683172466) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 14228750536) (lf 121510733389981) (lf 3285391))) (node (node (node (lf 13624500363) (lf 3490127) (lf 13624500363) (lf 13624500363)) (lf 1044931881915957384) (lf 44535523139599) (lf 68727060930605)) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (lf 11289920813158069854226) (lf 981902380739747986) (lf 1126034063570387122)) (node (node (lf 972865490711134356) (lf 126456051843126) (lf 972865490711134356) (lf 972865490711134356)) (lf 138001394393243) (lf 119311441666201) (lf 68727732084829)) (node (lf 88521357615255) (lf 127008023109831) (lf 6376087583) (lf 3522833)))) (node (node (node (node (lf 2617368583) (lf 3227941) (lf 2617368583) (lf 2617368583)) (lf 18143888220177) (lf 14564270279) (lf 1884387)) (node (node (lf 9961593089371192508422) (lf 3375457) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 15906250925) (lf 1712209) (lf 1958095)) (node (node (lf 17044108140563) (lf 131951059927056) (lf 17044108140563) (lf 17044108140563)) (lf 3825639445) (lf 16443416725) (lf 136905641074869)) (node (node (lf 87421711769739) (lf 133054732320846) (lf 87421711769739) (lf 87421711769739)) (lf 103916399665309) (lf 122610379350171) (lf 1056887))) (node (node (node (lf 13745036271623) (lf 3506487) (lf 13745036271623) (lf 13745036271623)) (lf 1417385) (lf 120410416455883) (lf 1071984270166999238)) (node (node (lf 7600770206283894702214) (lf 3309929) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 130853293572238) (lf 132505178595473) (lf 1085498367919587536)) (node (node (lf 87421443301511) (lf 138548666662936) (lf 87421443301511) (lf 87421443301511)) (lf 93696104730989123407757334) (lf 119311441649815) (lf 66528440393817)) (node (node (lf 8043492070650799079562) (lf 1884262) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1432179320012849182) (lf 8389369947) (lf 16779165918))) (node (node (node (lf 5033287691) (lf 3227973) (lf 5033287691) (lf 5033287691)) (lf 3825541159) (lf 14027432139) (lf 136904835915977)) (node (node (lf 1204243) (lf 3342709) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 63228026183699) (lf 138005152948451)) (node (node (lf 7896026202252887867526) (lf 117658348077086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11511308765289616048152) (lf 5973401625) (lf 8255332443)) (node (lf 103914386186381) (lf 56630687899719) (lf 1135028616763703500) (lf 3449251))) (node (node (node (lf 86321394720907) (lf 3277139) (lf 86321394720907) (lf 86321394720907)) (lf 12550774955) (lf 61028197556239) (lf 139104396091597)) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (lf 133602945179827) (lf 5973385299) (lf 2007157)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (lf 1126003273486450858) (lf 977398781112287384) (lf 114852675792889672658419804)) (node (lf 122606352326807) (lf 963883583378350214) (lf 14967070935) (lf 3326229)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3211559) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88521357631641) (lf 15638077641) (lf 57731273252903)) (node (node (lf 87420906365063) (lf 3490145) (lf 87420906365063) (lf 87420906365063)) (lf 11879669927) (lf 5436465169) (lf 62129856913489)) (node (node (lf 30238650343447) (lf 85772107743256) (lf 30238650343447) (lf 30238650343447)) (lf 16443154611) (lf 65426915254343) (lf 1135043461982617780)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021021) (lf 138003407855819) (lf 1007727))) (node (node (node (lf 84122371432583) (lf 3277113) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 113263389532298) (lf 1908841)) (node (node (lf 82209907429036952849072140) (lf 3375473) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1369121227708629008) (lf 1080978823360118928) (lf 1085497268139327664)) (node (node (lf 118207768879239) (lf 113260167282716) (lf 118207768879239) (lf 118207768879239)) (lf 12282380454) (lf 122609976533143) (lf 113643749955258445950812216)) (node (node (lf 8043618172539877081226) (lf 138553901154406) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1540256) (lf 6241820701) (lf 8658034801))) (node (node (node (lf 10403029131) (lf 3211591) (lf 10403029131) (lf 10403029131)) (lf 7046897705) (lf 14832771277) (lf 132506789159081)) (node (node (lf 1812127763) (lf 3424633) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 120410953392339) (lf 134706483716275)) (node (node (lf 48929945346069) (lf 131951999451166) (lf 48929945346069) (lf 48929945346069)) (lf 94905178124558541550665754) (lf 5973385241) (lf 16980599003)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 1135028616360984732) (lf 3383707))) (node (node (node (lf 774704907479523466) (lf 3424599) (lf 774704907479523466) (lf 774704907479523466)) (lf 1417261) (lf 100949364644900102929432590) (lf 138554573168812)) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (lf 102816619585683) (lf 7852499029) (lf 68727597867093)) (node (node (lf 50029859676187) (lf 119859250413626) (lf 50029859676187) (lf 50029859676187)) (lf 1548349) (lf 1794139) (lf 139105067245805)) (node (lf 122606218076303) (lf 1646665) (lf 14967038111) (lf 3391773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a244eac5e708f5 0x1a244c849d7893a 0x10741e749d98d0e 0x125420a849093b7) (w 0x22ae47b88aa93bb 0x24b24efc8f7100d 0x159449849e18aca 0x27844de49e39396)) (q (w 0x27960bb837893c3 0x23024f3c8e111bd 0x15f24f4c8df11c2 0x15bc1e749eb883a) (w 0x27be470889a93db 0x27ce30689f191be 0x1c8c39d49f58e7e 0x277c44b49f78c82))) (q (q (w 0x1f7c47a87ae93f3 0x27f647b88da93f7 0x23d24ffc8f7112d 0x280e44b8a0191ee) (w 0x281e3068a058f5e 0x2112504c8ab11b5 0x282e44b884591ee 0x28364dc84ab1225)) (q (w 0x22ba507c4ab120d 0x280446d48af8fb2 0x27f64fe88329403 0x124a508c2670cd1) (w 0x115c4ed4a138052 0xf3a50bc493142b 0x2042258c4b1096a 0x236445c44b58fba)))) (q (q (q (w 0x22e61e3867510ae 0xd0a3f6c8a10fd9 0x286e09e8a19849a 0x28764d785b91291) (w 0x240250fc8ff0f5d 0x204640887af0fba 0xd02510c3d10925 0x8743064a23822a)) (q (w 0x1c944cf4a258956 0x17944ce4a278e46 0x1cbc4d34a298bc6 0x7aa515ca27137a) (w 0x1ccc4bb4a2d8326 0x1c9c4b54a2f8e4a 0x1252517ca2f134e 0x1c9c4b74a17942e))) (q (q (w 0x1cc44de4a318e46 0x2502518ca3112ee 0x267449485b9043e 0x183430585550aca) (w 0xc14006421f8416 0x20b6473882c9467 0x199a51ac14d0411 0x152251bc4190c62)) (q (w 0x7b251cc415083a 0x28ee1da8213023e 0x28f614782930f19 0x1d2a51fc24f0c71) (w 0x1c2c3774a418ae2 0x1f3c42c83c69487 0x216613d800c8f9f 0x291647688ef1131))))) (q (q (q (q (w 0x4ec1034a478c16 0x292e05a82049493 0x227a526c7df11d5 0x23144364a4f9142) (w 0x21be450886e90db 0xb6c528c3a30479 0x294e1e183bf052a 0x201a41ac7d71069)) (q (w 0x27e43054807949a 0x79e2f481e7149b 0x3252ac3b112a5 0x6760ce8a578342) (w 0x225c52cc8f7110d 0x25fc3a9898a94b7 0x297e3ed884894bb 0x2024423c8ef108d))) (q (q (w 0x297e52f888e94c3 0x221c3ef88970c15 0x221e52c88ea8fbf 0xefc1e18295075d) (w 0xf1c3ea885c94c7 0xfbc2454a659036 0x23ee47d87ae94cf 0x27b2534c2970781)) (q (w 0x219421949ed8ad6 0x29ae1e388530f8e 0x32536c4e50a81 0x17944c68a6f8156) (w 0x80c098813b0bce 0x29c62f08227040a 0x6e60dd800b0371 0x6ee0d481ad0019)))) (q (q (q (w 0xd7a539c8f71065 0x1f6c41b4a7585be 0x29e6470887e94ef 0x29f62948a7b9016) (w 0x236c43dc8f710f5 0x2a0641a880a94ff 0x2a0e4cc872712d1 0xf02542c2790565)) (q (w 0x2a261d38a878582 0x25da545c5cd079d 0x225a546c96b0aaa 0x23bc4764a8f90f6) (w 0x203e3ed880e9523 0x8f2549c5710e91 0x99c11e4a9584d6 0x20f44748814952f))) (q (q (w 0x227c3054a99846a 0xb1c11e47db8fb6 0x81254ec38f1537 0x2a860d58a9f8156) (w 0xaca551c2c10479 0x1d443bd4aa5816a 0x2aa642983c6954f 0x2aae4a8872712c5)) (q (w 0x2ab64af868912a9 0x1f5611a87d51035 0x81240dc065056d 0x4c41014aaf8152) (w 0x1d22559c1a71563 0x226c3074ab58e16 0x2a8a307c8df0fae 0x2ade1de88df858e)))))) (q (q (q (q (q (w 0xe441de828d06ed 0x1d2c3878a969573 0xe3c11e4a978e92 0x1f2c40a82349577) (w 0x205654c83568f97 0xdda54cc39506f1 0x3255ec37900d6 0x82255fc1ab034e)) (q (w 0x2b0e0d58ac18152 0x2b1605a86010411 0xef2563c6970f6d 0x1a143db4ac9859e) (w 0x2b3621e800c9597 0x1bb2567c74f1531 0x1ac0064ad18e16 0x2b563af87b695a7))) (q (q (w 0x182a56bc1a90019 0x23dc4344ad98bca 0x11fc56dc89710d3 0x2b7e477888895bb) (w 0x22b43134ae190fa 0x2b9616789cc95c7 0x2b8a573c70b0e89 0x91411e47d78fae)) (q (w 0x92432a863a95c7 0x2bae16a83c095d3 0xc8428a81db0225 0x145618d833e83b7) (w 0x7b2576c8df054e 0x1d6c4d64aef94fa 0x3a40ed4af19306 0x76e0dc807081d3)))) (q (q (q (w 0x2bce127851511bd 0x18ea57ac43d0b49 0xada57bc24f0d2a 0x1a2c4aa4af9849e) (w 0x13444d54afb92b6 0x19043134afd9376 0x9ec40d837a95ff 0x267a40dc7b50f66)) (q (w 0x2572580c98d0d16 0xc740894b038bd2 0x2c1e13d82b2960b 0x107c3334b09815a) (w 0x2702585c6bb0d72 0x1b6c1864b0d8d0e 0xb1c15a4b0f863e 0x1ca44d24b11848a))) (q (q (w 0x5f44a24b138e5e 0x23fa58ac98112b6 0x20440f648ff9142 0x1f0c3e089ca962f) (w 0xe3c17983769633 0x2c7617f83409637 0x2c7e20e84230d79 0x125420e84570985)) (q (w 0x1f644614b218926 0xf2c1e684c28fb3 0xdec07b830a9187 0x23844674b2386ee) (w 0x232e47b88ca919f 0x1af435c84610d05 0x16bc22c843e964b 0x2ca605a8b278b52))))) (q (q (q (q (w 0x29ba2a1c9ed0a85 0x236c3a04a6f8162 0x2cb62f289a09657 0x32597c5e71325) (w 0x2cce0a58b31828a 0x268259ac3c90d05 0x2a4446e4b378296 0x2ce647387c491bb)) (q (w 0x2cee11a80051026 0x1cfa59ec6fb0e7d 0x1be44b14b3f8aca 0x233647788cc9683) (w 0x1225a1c5110225 0x5bc1348b45884a 0x2d044b24b4782d6 0x1f1c3e280049683))) (q (q (w 0x1f1e20a83fa8f8b 0x1b4a5a4c0310925 0x27f43a04b4b8df2 0x1f1c24849fd866e) (w 0x2d3621e87c7892a 0xadc15a828d04f9 0x2d4628385de969f 0xef25a9c28f0779)) (q (w 0x8e416d8b55875e 0x6bc2d44b57846e 0x2d6e03785ae96b3 0x212a5aec4b3079d) (w 0xd3c39f47dd8fba 0x2cfe1a78b3e9097 0x822307c5650c1e 0x21144754b5f822a)))) (q (q (q (w 0x2d8e058820696c3 0x1d025b2c5c50eed 0x12ac3544b6793e2 0x17245454b698c82) (w 0xdea5b5c5a51517 0xc7c3c74b6d872a 0xa3c14a82b296df 0x2dce13182b296e3)) (q (w 0xd7a5bac3a30f1d 0x14242784b7785ce 0x1ace359868096f3 0x1e425bdca8b0b55) (w 0x239c43a4b7d8a26 0x21925bfc85310eb 0x2b5c4d9486591ce 0x2e06057800c95af))) (q (q (w 0x1a9a5c1c3950f1d 0xbc1044b858572 0x13942d74b878162 0x23844564b898ec6) (w 0x1a4c1f78494915b 0x299e3498a669717 0x2e3601780330a95 0x15145c7c50d079d)) (q (w 0x124251cc45f1472 0x122a5c8c0b50d2e 0x3c42a24b9387ce 0x1aec1358666972b) (w 0xfc42a54b978d6e 0x2e6e28383ce9733 0x1d2a5cec28f055d 0xa6c5344b9f84d6))))))) (q (q (q (q (q (q (w 0x1a5c05a849494d3 0x1459c88529743 0xec01b8853878e 0x58c0b281050202) (w 0xc6c1df4b39842e 0x1a5430b4ba3860e 0x2e9e191871e974b 0x2e943764ba98f12)) (q (w 0x2eb604c82049757 0xdea5d7c30106f9 0x299411a4bb18722 0xf0c14a83be94cb) (w 0x26740c489409767 0x2ede20b83f6976b 0x176e2ed83cd0bb9 0x12522eec4ab0c19))) (q (q (w 0x22844634bb980da 0x2ef627285449777 0x15125dfc5130dd5 0x149a5e0c54b082e) (w 0x1e843ce81e914f6 0x2f0e4fc86088f43 0x11642d44bc583d2 0x1c9c59f4bc78b5e)) (q (w 0x17cc09081e8967f 0x1d9418086f49793 0x2f3617a83409797 0x1cfa5e7c8ef1011) (w 0x1be4500c7af1402 0x28143044bd18e42 0x2f4e56f88f8940b 0x2f56216843110a5)))) (q (q (q (w 0x2f5e20f84150c75 0x10fa5ecc29b0f15 0x2f6e2d485a500da 0x2f761998a8103d9) (w 0x2f7e18f86e10e35 0xde25f0c4630d05 0x13444b54be3835e 0x2f962fd85ff12da)) (q (w 0x181a5f3c2db0d71 0x1a2424e847d15b6 0x2fae32886bc97d3 0x2fb62948a8f0c19) (w 0x2fbe0c983b303d1 0x22225f8c22d077d 0x164c5f78889979e 0x131c4294bcf8326))) (q (q (w 0xa5c5f04bf389a6 0x8f25fac6bd0d6e 0x944124800d04f2 0xc7c191837697ef) (w 0x2fee4fc860c97f3 0x2ff6048849f03d6 0x2ffe1d9817d03d1 0x27ce2b289f30e81)) (q (w 0x155c53e4c018c82 0x1eda601cbc90242 0x1d743c54c058eca 0x17f41f7854a980f) (w 0x2dce5b982b69813 0x1942484c0b8d2e 0x296c3044c0d80da 0x213c4334c0f8b22))))) (q (q (q (q (w 0x10ce00284330fa6 0x812433cbbb113d 0x2b6c23d489f8336 0x29dc4404bbb8c1a) (w 0x3046540833294ef 0x21fe43f89ef0c11 0x1a8a4f7cbfb03d1 0x29f40f44bfb893a)) (q (w 0x183253ec3b5025e 0x15943044c138936 0x305e16c83c2982b 0x220260cc3a9077d) (w 0x14a447fc7af11fe 0x307647c87ae9837 0x281260fc5c51409 0xe4c5f84c218b6e))) (q (q (w 0x23b447788f89847 0x23e63bb88ed8f5e 0x2fc242ec85d078d 0x1d4c6104c258752) (w 0x20ce4ff88329843 0x23d647a89ff0c0d 0x306a440c8a11101 0x24024ffc12f076a)) (q (w 0x1ebc1b18c1b8fba 0x30a64fc81e8984f 0x240441cc8511071 0x1512615c7af0666) (w 0x122a616c5410062 0xd7a617c491005a 0xfe42a04c318712 0x27e40f54c33985a)))) (q (q (q (w 0x12743534c358c16 0x17f41fd848e986f 0x4bc0f44c398f6a 0x216c44a88d49877) (w 0xf0a61ec3c70e0e 0x29e42934c3f85ba 0x3d41a04c419136 0x311632c874a9887)) (q (w 0x311e38782f70dd9 0xfda42bc857078d 0x312631b86390066 0x18321f9c3f30c79) (w 0x284431e4c4b8416 0x19443a24a118c6e 0x313e3858c06989b 0x1bba628c2670cc9))) (q (q (w 0x164a629c70f05ee 0x2a3c3034c558326 0x216c1e34c578a52 0x1d4c2f787ae90b7) (w 0x1bd418f871e98b3 0xa1c45c4c5b8dd6 0x317e4f8873a98bb 0x182a47ac8f50f5d)) (q (w 0x3186048847d15b6 0x13745bfcb7f078d 0x2b7656e860c98c7 0x16ba447c8a1111d) (w 0x306c3d74c658366 0x319e09783329837 0x182a60dcc1b06bd 0x280e2db8c591406)))))) (q (q (q (q (q (w 0x164262cc37f0779 0xde25e9c7af17a6 0xfbc2a04c698726 0x31b632886b698d7) (w 0x1ed41018065040d 0x31c604881ea98df 0xcfa639c3d108fd 0x2c1263ac341005e)) (q (w 0x17dc5c44b0581da 0x2e463008b909713 0x2e82533c5fd14cd 0x144c5d44ba18c02) (w 0x27de3df89f69753 0x2c2251dc5e91475 0x17e457a4b098d2e 0x2e662fe8b9895eb))) (q (q (w 0x2cfa5c3c601170d 0x17bc5f74b3f8f82 0x28963e18a2497df 0x177259ec7211679) (w 0xed461d45dd8f86 0x2fa63e18be89877 0x87a5e7c75b179d 0x1f04307421f9452)) (q (w 0x28a61da8bdc8c1f 0x2eea5eec5e517d9 0x17d45fe4bbb8bce 0x2ff62f18c2097db) (w 0x315a601c5e91805 0x17a44f74c218bca 0x303e2f18c0e93df 0x280a4ffc73313fd)))) (q (q (q (w 0x1f046004a038bd2 0x8461088bee9803 0x123e8c7d10009 0x1f2400247d38fa6) (w 0x163e680048f93 0x16a00fc7e1003d 0x204c11a405b8fca 0x1f8640b82348f9b)) (q (w 0xeda11ac8190469 0x21541e343b7909a 0x104e4318412878f 0x1eba3f2c9010f5d) (w 0x23bc3ff47af91fa 0x7e470801e8fff 0x1faa209c8e10825 0x23dc02d47eb918a))) (q (q (w 0x1fee45087fa80b7 0x1fba401c8a11005 0x21443fe47ef90a2 0x201642888048ffb) (w 0x2072409c8e71149 0x239c1db481791ce 0x1f2647487c8876f 0x121e3c8e9078d)) (q (w 0x23643f0400591b2 0x206646c88568fc3 0x1f423fac8950fe9 0x225442d47d1912a) (w 0x1fde42787f6903b 0x20a2411c84f1045 0x213c4184829909e 0x210e42788429063))))) (q (q (q (q (w 0x28da3e9c84f0fa5 0x14245ef484d84ce 0x1ace23086b2909f 0x2fa2428c5f31875) (w 0x17bc5e748558bce 0x87e3e0821e90af 0x2fb2307c7270c1d 0x1ef45fe485b842a)) (q (w 0x22561098c0290c7 0x280a450c5f313fd 0x1c8c60048a58f7a 0x14ac0f28480918b) (w 0x2b7c53c886d0b2a 0x120660e88fb0f5e 0xa5c11b86670d79 0x30c246ccb970d06))) (q (q (w 0x118c35d48e18312 0xde403581b691cf 0x23be3e8882e91d3 0x149a47bc43b0b55) (w 0x214247ec73f14fe 0x141c5df490182fe 0x1bb428486f493ff 0x28de34687b69407)) (q (w 0x124c24580690881 0x1af414b868294ff 0xa6c3404bbf8d6e 0x6641bc4bcf8f1e) (w 0x4b409487d297bf 0x1c346264be983da 0x81402e81dc97db 0x201c3be4bfd832e)))) (q (q (q (w 0x300656f8c1c900f 0x13ba601c7d90d4d 0x3ec2774c3181ea 0x315e38f86ee9877) (w 0x1bba63bc2d50479 0x31ee16f8c79898a 0x2f2263ec0090379 0x50c1a04c7f82fe)) (q (w 0x19445fa4c818606 0x32161ca87909907 0x32643c4c50a4d 0x13142d44c8987ea) (w 0x1baa645c52702ee 0x1e844084c8d8dee 0x7a2408c1211792 0x1dea647ca1f101e))) (q (q (w 0xf7423f4c919522 0x2f521eec68b011e 0x23ac3bd4c9389ae 0x32466488808992b) (w 0x231a47ec12511f9 0x22242c84c97911e 0x2e163358b849933 0x326e0a481430019)) (q (w 0x149a64ec1150a91 0xac0064c9f824a 0x23f61a788fc9943 0xa24339881d1175) (w 0x22ee04f82068ce7 0x288629480871441 0x8f2651c0310019 0xb6414a8ca58742)))))))) (q (q (q (q (q (q (q (w 0x19bc3368a64994f 0x23845b08aa69953 0x16ec3ab86cd0d86 0x1b365e7878a8d87) (w 0x1d225b0c4c50a89 0xf643114bcf8dee 0x5fc2dd85909957 0x32be07d8c42995b)) (q (w 0x152a658c3d10a95 0xa5411e4cb3805a 0x136e5bf84da996b 0x32de31f823f0c71) (w 0x23d6344849d11e9 0x1512326c25f0c99 0xf3a65cc5ff0276 0x1e4265dc5d30baa))) (q (q (w 0x1d5c50f4cbd852a 0x3d42794cbf8e42 0x18da660c5490a82 0x330e1f5868d0ca6) (w 0x5dc662c4c50b21 0x332616e83c0998f 0x18da665c6130da1 0x107c35c4ccd87d6)) (q (w 0xc643834ccf8d76 0x13843754cd18e82 0x1cea669c75d0e22 0x1c4c3764cd199a2) (w 0x15c00a87d299ab 0x137266bc47f08f6 0x3366292852901c2 0x336266dc45b087d)))) (q (q (q (w 0x193439f4b7f96fe 0x3d4006464d8e76 0x337616c823c99b3 0x171e40c88930b8d) (w 0x11fc23d80570869 0x1aa42288c5c886b 0x206632086a308f7 0x1502449c4c51919)) (q (w 0x29143044c5d87d6 0x5c266fc77b191b 0xa40064ce1960a 0x18f420c863899c7) (w 0x3106620860899cb 0x15225e5c6171795 0xc6c1854ce787ea 0x7a2674c37d06f6))) (q (q (w 0x4d40064ceb949a 0x3e42784ced827e 0x3dc1a04cef8b56 0x2f560968bd499e3) (w 0x5d2679c3d90a49 0x3a61df817301d2 0x330267ac66d0d45 0x330267bc3cb082a)) (q (w 0x2d8267cc3cb07d6 0x10fc2d54b61822a 0x33f6180833e99f7 0x182a64ccc9903d1) (w 0x172c1e74cff8b8a 0x52c67345cb8b9e 0x10d44328aa89a03 0x1f6e3ed8a1e886b))))) (q (q (q (q (w 0x182c432ca450ef9 0x1e2a522c5c50712 0x1a346414d038cee 0x34162a687489907) (w 0x31ce2a4808718e5 0xf3a683c5051429 0x3332684c56d0ad2 0x105c62446578cae)) (q (w 0x15cc1e74ccd8c6e 0x329c1e14d0b8aea 0x117c4ed4ca797e2 0x33bc2d249db8a1a) (w 0x343638a874699df 0x343e109812117b9 0x1c72688c41f0e95 0x8e438e4d138646))) (q (q (w 0x132c6494d158cca 0x182452d85929927 0x346624b86bc9a2f 0x33ca68dc5330c6d) (w 0x23fc679c72909a2 0x23fe39587570d16 0x1e3a68ec70f0e91 0x219c3054d1f8536)) (q (w 0x348e1d3823c9a43 0x1692692c11f03d1 0x313a693c46308b6 0x4542a54d298b9a) (w 0x17dc6938d089a57 0xf3a696c76309ca 0xbec3774d2f88be 0x34b46944d318e1e)))) (q (q (q (w 0x19e43c64d299a12 0xf3c33b8c4e9a5b 0x1bac61d86ec9a67 0x34d61c883bc9877) (w 0x34de30a88130f99 0x199269cc0fb0019 0xfbc31b4d3b84d6 0xf141f14d3d8d26)) (q (w 0x37c3e9843310c2 0x163c2c8801b00b2 0x18f200dc5270a4a 0x1c5c3a443c58c32) (w 0xfc4509854887c7 0x1b5418987088867 0x155c64f47098d9e 0x12ac10d860a90c3))) (q (q (w 0x327e07983789427 0x34fe0f5817b17d1 0x1dda6a0c8670d4d 0x1c8437c873b0d36) (w 0x6e268801a8d37 0x350e1e583e71981 0x1a6a6a2c0670921 0x226c4fd8a9113ce)) (q (w 0x1c8430388971132 0x6e3ab801a8d37 0x2a9a6a3c2330785 0x27c43044d498df2) (w 0x35361e3885e9a97 0x17626a7c3a714a1 0x237439d4d518796 0x1a6c34e869f0eee)))))) (q (q (q (q (q (w 0x7b234dc7210df2 0x353c3c748dd825e 0x207446a87049aa7 0x149c2c581e89aab) (w 0x355e22c8b8e8b17 0x321a6acc395077d 0x10642454c87822a 0x138438686ea8917)) (q (w 0x13ac0d885ae9ab7 0x357e22d86b69abb 0x2e4a5aec4af16b9 0xb6c11e4b938966) (w 0x358e27485449ac3 0x359624a806d0409 0xc1a6b3c12f17dd 0x357c5df4d698636))) (q (q (w 0x35ae11183c09abf 0x6a5cdc4591735 0x182444b887b14b2 0x207446a401b8e56) (w 0x1a8c433860c9adb 0x35c62aa860c9adf 0x13ca6b9c6511a79 0x3d46354d758a0a)) (q (w 0x35de1f785fd0a92 0x35e607c80f11811 0x28426bdc4570881 0x18326bec6370846) (w 0x22044684c5f98be 0x360601b81609aff 0x1aa26c1c3cd0d01 0x12ac2ee8d8590ce)))) (q (q (q (w 0x36261d2823c9b0f 0x80a6c5c4d10a4d 0x2b842954d8d8286 0x1c543a44ae18b1e) (w 0x364608f8a289b1f 0x35826c9c7130f1d 0x118c35b4d9585aa 0x1d0c35b4d97879e)) (q (w 0x1e326ccc6770f16 0xae41de4d9b852e 0x367e02e807e9b3b 0x21962e288650c11) (w 0x1d1c6d0c50f0e39 0x12ac6a085dc9b47 0x36962e28cde9a83 0x369e2e2821b19bd))) (q (q (w 0x1b44267832b05d9 0x22a441686130d9e 0xbb665487d50f9a 0x133e38086ff1951) (w 0xe24324864705d9 0x1cec4fb838d0716 0x1be455387770e7e 0x232c3d387a30f36)) (q (w 0x279c44c8a91112e 0xc4466542ed9136 0x191c5548ca91026 0x27dc3bc85bd0b82) (w 0x1be43bd873f0e76 0x232c3d387a30f36 0x279c44c8a91112e 0xd4c3a043119136))))) (q (q (q (q (w 0x1b3e3d3879b0c92 0x1aa23bcc1890b21 0x3362665c7d90c7e 0x4ec4914da9805e) (w 0x36b6434847e9b57 0x36aa6d7c56510c5 0x36ae4bb8a8d0aca 0x1df26d8c2cd0569)) (q (w 0x8a41034db38712 0x191c3248ca89b6b 0x62c0c787d28c93 0x31563ad8c549b6f) (w 0x303a6dcc765146d 0x14143754dbb8b72 0x28415a4dbd8a1e 0x1e640c9885a9b7f))) (q (q (w 0xb141594dc18f56 0x371605684949b87 0xada6e3c50509dd 0x16926e4cc0b04a6) (w 0x1bc26e5c5ab01f2 0x48457742fd85fa 0x3736124863895df 0x124a6e7c9e70e75)) (q (w 0xc41fd4dd1816a 0x30c62828c309ba7 0x163a6eac87b1655 0xdda2c7c60914b6) (w 0xf2c2bd4a5b85f6 0x35b466845798af2 0x1834209889a8af7 0x3292209c03b043a)))) (q (q (q (w 0xe841df4cd1874a 0x375e18283789adb 0x28263a08a090c4d 0x1bb26ecc26704a5) (w 0x15226edc2fb0e1e 0xf0a6eec207005a 0x9241584ddf8452 0x378e1c88aba9bc3)) (q (w 0x37961bd80f706ed 0x2026f3c2950d75 0x2060ee81df0532 0x7aa6c5c72b1b15) (w 0x1c1a6f4c17f0bde 0x20bc46a82f10eaa 0x86c49c482f8626 0x2dae3af8b6a9bd7))) (q (q (w 0x28e1f880a30919 0x37b63af8a8b0b51 0x1d226f7c2e70da1 0xc2a68ac74b1a2a) (w 0x36a42a44df1863e 0x8fc4fe4df38a82 0x37d631b863d0c7e 0x37de11b82c51615)) (q (w 0x12f2632c76718c9 0x6a41044df988ae 0x35d42a44dfb828a 0x37fe079800c9bfb) (w 0x16bc2d585071a5d 0x1c0178b4e9a5f 0x94c11b827c9c03 0xc1a701cb4f1b92))))))) (q (q (q (q (q (q (w 0x381637a86eb063e 0x380e6e4806b1c05 0x2e846bdcd7b0925 0x3826149823c9c0f) (w 0x341e2498d070a91 0x1514705c41707f1 0x139437a4e0d8a96 0x1bac18f86f49c1f)) (q (w 0xc1c37a4e1189ca 0x8d2709c4e51c22 0x9ec6744e158576 0x386634882b29c2f) (w 0x169a70dc24f0685 0x130c2788e1d88be 0x32c31c86b51186 0x93c3b182b50c32))) (q (q (w 0x2e4420a83fb1a5e 0x524006843d1742 0x81434b814d0286 0x2cbc05a85e10412) (w 0xb3c2614e1f9606 0x2cb429e85a708be 0x81434b82b50196 0x105405a85e10412)) (q (w 0x2cbc21e8ba11722 0x172c5aa4e219606 0x9e414f82390ebe 0x94c2d78c650b4e) (w 0x1a5c1f7853d1b92 0x105405a85e10412 0x2d5621e8ba11722 0x38845aa8a7102ad)))) (q (q (q (w 0x2d42f082090016 0x29c670f8b03165e 0x29c45968dfb0019 0x2c0c59780b50bc2) (w 0x17942f08209166e 0x29c65978b03016a 0xfc45cc85a11741 0x6a40068e01165a)) (q (w 0x2d453881af035a 0x29c65818b2f0d2e 0x12441f7806f1b91 0x26b2581c6970926) (w 0x3592538c5e314e2 0x1d9c6744b2d8156 0x2cde0a28202965f 0x34ba5aac3ef0c79))) (q (q (w 0x34be24a8491082a 0x384a6b2c1ad0409 0x37f42a54e018ec6 0x384e3ae87b69bfb) (w 0x1e3c3c684630bb1 0xf866a683e09c3f 0x1b4a6a6c45f0985 0x1d2c4e24e21919a)) (q (w 0xcc617383309c47 0xfbc5c58d071811 0x389616a8d349a0f 0x389e21184190a91) (w 0x382a714c7891a25 0x382e2a58545005a 0x38ae015802d0c79 0x1522716c76706f5))))) (q (q (q (q (w 0x3d41044e2f87d6 0x89c0ab4e318352 0x13c428385aa9c67 0x2c0ab4e3598ca) (w 0x5246ff4e37800e 0x1eda71cc343067e 0x138c6f64e3b8d1e 0x12cc1fd4e3d879e)) (q (w 0x390609b800c9c7f 0x10641fd4e438262 0x391e20b83fa9c8b 0x392603980751675) (w 0x392e0c181010399 0x3936347865b0d6d 0x11fa727c63d0cc9 0x12744864e5187b2))) (q (q (w 0x395625086a89ca7 0x35be3e1849d1add 0x395e09787330a4d 0x25ec4aa817d127d) (w 0x35be3448d6e9cb3 0x28a272dc5c50c11 0x1f0c5fd4a29825e 0x1f5e3eb886a97f7)) (q (w 0x1e6c2dc87df0b25 0x3212435c7ad0f46 0x19ac2d88c858ec2 0x397e147827c9cbb) (w 0x1d9c1be4e618562 0x2bc1034e63835e 0xec44b64e65826e 0x29544a84e6792fe)))) (q (q (q (w 0x2ac60d48ab094ab 0xacc157869504a5 0x39ae2aa8c0e9cd3 0xacc15880651941) (w 0x39b62688c0e9943 0x39be1da83b312cd 0x2dc4738c0a91701 0x2d8e3008b629ce7)) (q (w 0xdea73ac2770479 0x39bc52a4e7790b2 0xdec6f28ca094ab 0x13ca737c2771bcb) (w 0xd1273cc5990a0e 0xac273dc24d027a 0xdb41584e7d8d22 0x4c40d382089cff))) (q (q (w 0x8243d983789d03 0x352e6a5873e9d07 0xfda742c0fb0b5d 0x89445d43f799ca) (w 0x22ee4558624844b 0x1e8c3cd84d11cd5 0x3a1e1ce8b229cd7 0x1c6a744c50709dd)) (q (w 0x1a443404b7d96fa 0x28f43c7878d08c6 0x3dc1a24e8b8f62 0x19e43488df69d1b) (w 0x9dc5b8837a9bef 0x3a463b385aa9d1f 0x265238ccb7d0e31 0x253a5bec49f0956)))))) (q (q (q (q (q (w 0x2e42749c5b70b72 0x394c3064e959186 0x394e3d6879b0bba 0x36ea5d5c7b11755) (w 0x266274bc7a30f36 0x189c3058641093a 0x223452c88af112e 0x1e9c3d1879b0b22)) (q (w 0x247a446c7ad0f56 0x2232457c94d0aca 0x1594495488d8b72 0x22bc4468e999366) (w 0x93c5c88e0c911b 0x2b72457c14d0bfe 0x1eb43d5879b093e 0x3a6e2d3876895bb))) (q (q (w 0x3a761e684bd0d75 0x3a7e10e84ab1189 0x24f2750c3b112e1 0x1a547064ea38b72) (w 0x3a9e0918b389d4b 0x2cda754c06b04f9 0x82259bc5ff034e 0x3ab60a58eab815e)) (q (w 0x2ca46fd4eaf8bfe 0x1d9c757800d09ce 0x2ca613d85ff035e 0x183a6fdc6f90c1d) (w 0xd12307c49f0b8a 0x2e041034eb1849a 0x38b60d78e2c9703 0x16426ebc7651bad)))) (q (q (q (w 0x17144da4c97992e 0x2462759ce931286 0x1e3275ac91d0df2 0x1d946fe4eb78d56) (w 0xa36146823c9bfb 0x310243fc87f1b15 0x3ae63d687a70f36 0x1aa275dc2d91bc5)) (q (w 0x21a4463847f080a 0xec06087e90fda 0x12843d687ab0f36 0x5cc5a1816a8fd3) (w 0x24ba3f6c1370082 0xdac1574b439cca 0xe3c1df4ebd8782 0x10c42168bf29d7f))) (q (q (w 0xefc1c788de9d83 0x8041b583c09d87 0x2bc15982b5005e 0x2d0e5a18ec30f6a) (w 0x3b163db8373056d 0x1e3c3c684630d01 0x3b261da895c9d8f 0x2d0e5a18ecb92e2)) (q (w 0x8f2766c3b512e1 0xacc15b82630636 0x1ed41bd837d1d1e 0x6ac13d82050f66) (w 0x4c41004ecf801a 0x2d1a767cecf034e 0xf0c150837d01da 0x69c55981310f66))))) (q (q (q (q (w 0x2ace76780a51ce2 0xe3c5a3c2f906e9 0xa8416082c7047a 0x3b2c559892e9d9f) (w 0xb1c1e14b439686 0xe3c769c23d1da3 0x1ed407983791d1e 0x69c10282010f66)) (q (w 0x3b5e1ec8adc9dab 0xefa76cc31d0479 0x237c15a4edb8726 0xe3c0ab802f1dbb) (w 0x8041df87b50bfe 0x2d0c0ae8e71040a 0x1ed47618ca09687 0xdac14f83c09dbf))) (q (q (w 0xdac1df4edf9dbe 0x7fc3da8edf056e 0x2bc76182ae9dbf 0x3af61518ebc9dc3) (w 0x1eda63cc6f718f1 0xbc77083731d7a 0x3b7c00680af040e 0x2f725a1cb430356)) (q (w 0x3b545a14ebd824a 0x3b5476783c29dab 0x2d0e7658b43034e 0x3b3e4b983b512bd) (w 0x375c3b280f90ddd 0x3b7e3b08ec69dab 0x3b862a28c2d02a1 0x3411e82471b7d)))) (q (q (q (w 0x32771c27704f6 0xacc0508ee58136 0x2841574ee39dc6 0xad2773c2c9048e) (w 0x1ed4774c029005e 0x3bb639189fa9dd7 0xd0c19f8eeb1bfd 0x117c54585d89ddf)) (q (w 0x3142778c5131976 0x1d1c3a48ef38846 0xf2c628874a9deb 0x3bde77a871d0a1e) (w 0x12fe25f83c90981 0xcfa260c3cd0979 0xa5c1584ef9853e 0x182a77dc7b50526))) (q (q (w 0x19c13e4efd893a 0x19043524eff856a 0x3c061ca83bc8d4b 0x3bc63c68ef10f21) (w 0x3c0e328868d0d71 0x1de2782c06d0369 0x1a3433347798eb6 0x8ca783c6bb0d7e)) (q (w 0x12ec1e74f09896e 0x3c2e328895a8977 0x13cc660800907f1 0x3c3e2db89589e1b) (w 0x1eba788c6590c71 0x156c47e4f138eaa 0x3c5603681be91fb 0xee01d803914c9))))))))) (q (q (q (q (q (q (q (q (w 0x123a78bc6930f6d 0x1af2246c48d0f6a 0x82c1e1448f8d1e 0x1714523877a9e33) (w 0x1ef43e089d2948f 0x2b463ae8ad09e37 0x2492570c4d115c1 0x37ca78ec9890ab6)) (q (w 0x19a278fc0070066 0xa941e14f21883e 0x3c8e0a682070686 0x32d2792caed0785) (w 0x1d241df83c30646 0x15542ab89349e4f 0x3c8e2ff8f229e53 0x24a2795c963134e))) (q (q (w 0x15944904f2d8aca 0x3ca47958f2d1e46 0x3a841d9854d1e4e 0x3a346c64f239da2) (w 0x3ec1864d8d8286 0x3862746c31f0dc2 0x386620f86650d6a 0x3cae7948f2d134d)) (q (w 0xacc0358cf10379 0x3cbe11181f103de 0x3cbc0dc81d30779 0x1aa42db8c969e5f) (w 0x1d2c38a863f12ca 0x159425589630e92 0x1534490823d12be 0x1f7c3bc4c9782ee)))) (q (q (q (w 0x1e6c4a685b90956 0x2e441fc47df8f5a 0x1b9c27983cb1186 0x1f7c79685450a92) (w 0x1b43a48f2913c6 0x93407b81bd161e 0xd0c1a087b7049e 0x325c11181ef03e6)) (q (w 0x1eac3d1879b0a9a 0xb1c15c820b0f5a 0x3c8c79782c1059e 0x2e41ac83b31d42) (w 0x2c3c3a48f2a8173 0xd042a287b701ee 0x1b9e2a681ef03e6 0x259435485b71a41))) (q (q (w 0x1d243a587150c7e 0x257c2b284ab12c6 0x13143738921047a 0x1eac3cd854d0172) (w 0xb1c15c820b0f5a 0x3c8c79782c1059e 0x2e61ac83b31d42 0x3a342b287491235)) (q (w 0x241c0f786e70682 0x3cbc05c82cd1206 0x3a841d983590a9a 0x8fc44640b99e46) (w 0x15141a183d1098a 0x278c4e28f2d0a92 0x1b9e2a68f2913c2 0x2a44446c77b138d))))) (q (q (q (q (w 0x1e8c3cd8efd1132 0x155c4c64b0f8f5a 0x2c3c4e04c97924e 0xdfc1d38eb3192e) (w 0xc7c2a283bd047a 0x1bdc7468245054e 0x1b9c3a483430682 0x82c2a6822303de)) (q (w 0x1a4434b87b502ee 0xc7c19f46e78d2a 0xb04153823d161f 0x258c3a483bd058e) (w 0x24840dc81d30aca 0xd642a680b90dce 0x2e67918ea10766 0x6e62a28e8d0681))) (q (q (w 0x155c4d9899d0e92 0x24ac0f781f30aca 0xd642a680b912b2 0x2e67918ea10766) (w 0x6a40d68a190019 0x109c06741d383de 0x1a541228c511c32 0xb3415982af0d22)) (q (w 0x1ac02f80650466 0x53c0a3800d0346 0x1d2c3a485f70372 0x155c0e9896312ae) (w 0x24820dcc54d0aca 0xd6405c81b903a6 0x2e67918ea10766 0x54a0dcc1470019)))) (q (q (q (w 0x106461946e7849a 0xecc4ae4a198a82 0x2a4273800c9a43 0x53451a8eaf0a8a) (w 0x196c74e4f298bf6 0x1d243a58ef70e3a 0x3cbe2ab892e9d3b 0x2682798c5571265)) (q (w 0x2e47948f2f9e5e 0x3ca6690854d1d42 0x15141a080a91a71 0x5342ff8a351d5e) (w 0x1b6c14d8e9c9a73 0xef43db823d0f02 0xab4122824f063e 0xd0c1a080b5054a))) (q (q (w 0xeba74ec7490412 0x2adc5cec3b9173a 0xcec18f830d0e16 0x1ec430b86f49e67) (w 0xb0427783bd16e2 0x8f279aca970e1a 0x3bdc3488ac916e2 0x24b41ec8ae09e6f)) (q (w 0x1e8c2ab8c971256 0x3acc79887ad0f4e 0x2ed45be886a9e73 0x3ce44ce8941121e) (w 0x21424980710856 0xa7c1e48d11001a 0x2b241de8c51054e 0x82c79b823b0646)))))) (q (q (q (q (q (w 0x1d2c7228245022a 0xcfc1278f350292 0x7d41ac82231e66 0x1d241148e9d0286) (w 0x3c8c05c8d391e56 0x34462a68f291d42 0x1edc3c08aa30779 0x348c1de4aa38e2a)) (q (w 0x344438a8aa3054e 0x7d4799833f048a 0x88c1ac8e9d0286 0x34e479587490452) (w 0x15347508f230172 0xb041d383bc9547 0xc7c794c23d1a23 0x3ce65b883bc9e6b))) (q (q (w 0x3cdc54b8f3b8582 0xd04127831f1e6a 0x7e40fb8b110686 0x3cac3a48aa30f6a) (w 0x3c8c750854d1a72 0xa6c11e40b98172 0x19c1584aa38d76 0xcfc079830c9a73)) (q (w 0x2e44ae4f238686 0x9a411e40b98766 0x5bc76c834084d3 0xb04163854d0272) (w 0x36aa76cc2270786 0xc84191816f0e92 0xefc2a68ed9047a 0x89c1e182c1058e)))) (q (q (q (w 0xecc4ae80b90762 0x344452389648173 0x1bdc1bf8323047a 0x24e42558cfe948f) (w 0x82c118822d120e 0x2c0e0568b0299ff 0x3c2a69ccd390569 0x36ae4a88aab0e62)) (q (w 0x3b667918369067d 0x13446c58d7f0da9 0x9ac13382b49e17 0x3cf655f8a349e6b) (w 0x39167228e190925 0x349279fc65d1649 0x10643a54d25841a 0x127c48a4f418a82))) (q (q (w 0x2c760a18b1c9e87 0x3a0a7a2c0a9160d 0xdea741c1a705f2 0x6ac13d82090f66) (w 0xef414f837a9e8f 0x327a4c2090f66 0x3d2e1c78e831e8e 0x2bf27a6c3d917b9)) (q (w 0x131437a852907b2 0x264c4d081250a4e 0x1e6c304889710f6 0x3caa7a7c7ad0f4e) (w 0x25c27a8c54d0e96 0x37647a8892f1e9e 0x3d4e124823c9e9f 0x3d4c30b4f4f9e9e))))) (q (q (q (q (w 0x3acc1b28f4f1ea7 0xee41c883950566 0x18041058223044e 0x1ecc3da85fb0bfe) (w 0x2c7410482011e92 0x2c760068f4b034e 0x8041dc87b51e89 0x2c740d58f470412)) (q (w 0xdec13d8dfe8403 0x1a543db4b1d86f2 0x16c42d48eb29e8f 0x1a1c77688da9e93) (w 0xb4c66e4eed93ee 0x3376320896e85a7 0x3fc16f86f7064d 0x2a440e6835f0ef6))) (q (q (w 0x1d541c487ff108e 0x3d2e1e6857681ff 0x30c2359c2970d65 0x144c7144f4f8a62) (w 0x39e607c8e789c53 0x31b2536c5f714d9 0x17fc51a4c6d8d1a 0x2e2e2fe8b8a946b)) (q (w 0x305a7aac22d1ad9 0x15547964f578462 0x383e3b18e0e9e5b 0x31aa7acc7610f6d) (w 0x1d8c6ae4c6b8bfa 0x31562f78c549abb 0x227a574c68d15d1 0x17f45c9489f8bf6)))) (q (q (q (w 0x2fee3448bfa9727 0x376a051c5fd0145 0x1b144174ddb8eca 0x20be2fd8e308d8b) (w 0x3522259c4b31c99 0x17cc72b4d498f72 0x362e2f58d8a9c63 0x8926f0c6951bc1)) (q (w 0x17ec5584225826e 0x2d563498b549563 0x32b20a7c14f1d61 0x1d4c4704cad8bde) (w 0x31c62fa8c7091c3 0x218267bc41d19ed 0x17bc51648618e66 0x28b62f68cf28bdf))) (q (q (w 0x350a219c5fd0865 0x83463f4cf38bfa 0x23762f988dc841b 0x35ba596c6011659) (w 0x1ed47524c7f8bce 0x35be3d98dfc9a87 0x39526fec7c31df9 0x15b47a04e4d8d12)) (q (w 0x1e863d187a09cab 0x23fa687c5571a1d 0x1a5c6e448ff8bda 0x2c0e0038b029b93) (w 0x23f2683c5fd1a0d 0x8e43f648fd8e66 0x395e11b8f3e8fdb 0x2f42752c7bf1dd9))))))) (q (q (q (q (q (q (w 0x1f0c47a4bd18f72 0x1b0e3cb86c291eb 0x3502522c7551489 0x1ef46d34d418f86) (w 0x381e3008e069b4f 0x34ba209c4a90825 0x17cc5774d2f8bf2 0x2b863ab8ae095df)) (q (w 0x317a307c2170c1d 0x17cc5f44c5f8f82 0x380e34b8e0297d3 0x204267fc7c319fd) (w 0x1ea434d48118be6 0x1ea634b8e448d37 0x37d2240c5f50901 0x1a1c40c45f58e4e))) (q (q (w 0x6e2f1801a9033 0x5560aa800902b1 0x38420acc68f1725 0x1d845b64b938ec6) (w 0x32b63a98cac96db 0x17ba430c5e510c1 0x15b467945ef8766 0x23761da88dc99e7)) (q (w 0x35ba6a1c6971a85 0x179c6fe4d6f8ece 0x37f61828ed49beb 0x341a581c5fd1605) (w 0x2c70b4d078d26 0x1fb600487ec9c23 0x2f4270bc5ff1e79 0x179c47a4bd18ea2)))) (q (q (q (w 0x1b0e1c486c291eb 0x381a522c7bd1489 0x158c2094e07816a 0x2b862f58ae08827) (w 0x1a6a67fc22719fd 0x302c3d4469b8f32 0x20663df88188f53 0x25a605c2930d01)) (q (w 0x1102002c0050fce 0x253a04bc06d0b36 0x1c7c37647e7841e 0xa46594e459406) (w 0x2be634a8af89967 0xf0c1df82c719a1 0x397e72f82ae9d63 0x3a5a76ac02f040d))) (q (q (w 0xfbc6e44eed89a2 0x23c1ed847e9dfb 0x2d7a1edc7ad0f56 0x1e6c56e8bdd010e) (w 0x3b042c94b5f8f4e 0x3cf6191823c9d83 0x16fc2e1828914c9 0x60408081cb0392)) (q (w 0x29965c682ae8393 0xe8c35c8f350479 0x3d063488b710f06 0x1e8c3cd81891cd9) (w 0x1c63e4e6d8172 0xcc3188dd898fb 0x1e8c3cd88649eb7 0xe8c1de48658f5a))))) (q (q (q (q (w 0x24727afc23d1ebb 0x24fa7b0c99b093e 0x21927b1c905093e 0xa4c13e4f658712) (w 0x28d42bb87489ecf 0xf241e6806b0cce 0x3da6149868304fa 0x3d9a7b2c0b91ec9)) (q (w 0x2f327b3c2b11a72 0x22a430a4f6b8286 0x22ac66b8a2d0c52 0x308444b886910f6) (w 0x1eac3d3879b0c0e 0x6ec1044cd78f5a 0x38fc5d04f6d8bf6 0x3d2c25e4e3f9722))) (q (q (w 0x2c2c35d8ccf0e92 0x3d041918b251ed2 0x8a40fb87b7047a 0xd6409c83c3077a) (w 0x3a8415a824f1622 0x3d0634882b304f2 0xef47b4c31b0681 0x9e47a08f6f847a)) (q (w 0x3a8458882b3146a 0x1a4479c4f418d22 0xacc7a0827d1ee3 0x3b027a0c3590d22) (w 0x1eb43d181890b72 0x3aa61ac8ea89d83 0xd0400680fb1c19 0xacc7b88ea89ee7)))) (q (q (q (w 0x38fa754cf410d22 0x3dac0a6800d00de 0x3dc458882b31ede 0x1a3c15a824d049e) (w 0xf0c1118f71075e 0x3dc411e83bd0746 0xd64754868f1622 0x7d47b44e3f9d42)) (q (w 0x38fc75083c3077a 0x3dcc7a58e9c9d53 0x7e40f881f5097a 0x93c33383c3044e) (w 0xa6c15886b9199e 0x2d47508aa3051e 0x38fc05280a9015e 0x26fa74ecea9047a))) (q (q (w 0xef2754c99b07b2 0x7d41a14e9d9d3a 0x3a7412283c31e83 0x34843488e3f1d42) (w 0x93c1228b0a9c7f 0xa41a14e9d8d22 0x3dbe77f82b09e97 0x37fa59acb350ccd)) (q (w 0x3dd61a1833f1e96 0x36927bbc2b51a72 0x36963d687a30f36 0x1bdc1228cd11272) (w 0x38fc7bb824f1dea 0xf0c10583bd06fe 0x25941d980b91d42 0x3ddc1278ef50e16)))))) (q (q (q (q (q (w 0x3de67508e3f0766 0xf0c1118e73075d 0xd6438583231902 0x3bd2739cf791d42) (w 0x3d0415a4f7b849e 0x38fc73983c31ef6 0x39ce1de8f791d42 0x1f1a7a0c3d916bd)) (q (w 0x348c77b4f7980de 0x3dec12782450646 0x38fc73983bd1eee 0x7d44ae4e739d42) (w 0x3a841d982ad0686 0x39b62dc8e6c9eef 0x1a541228d231e6d 0xc8c75083591e46))) (q (q (w 0x394c5be89169e6f 0x394e3d6879b0c1a 0x149c4a08da51351 0x1e9c729889710f6) (w 0xcec37a84c50f5a 0x3a8405c8115029a 0x3acc4464f7d8416 0x2a443d1879b111b)) (q (w 0x8240dd8e531132 0x1a5c5d2824d1efa 0xc8c79b870b173a 0x1ed405c83590dee) (w 0x82c1bf8ea10f62 0x2e7611182291eee 0x5347918dbd0aed 0x3dec33283430472)))) (q (q (q (w 0x108c3d88695174a 0x2e7479bc7490e8e 0x25747508359044e 0x38fc1d983bd0786) (w 0x3dec1a14b9d9ce6 0x9345698ca09ce7 0x2b4e1a0834301ee 0x19a27bbc06b1941)) (q (w 0x3a82334c63919ca 0x50c4ae4ce58686 0x34e46728029001a 0x3a841d98695056a) (w 0xad47ba8ea099cb 0x3b5c48d4f759a72 0x268a76bc999134e 0x2e40f7814d1e82))) (q (q (w 0x3d0624f820b1d42 0xaba7bece3f1381 0x3dfe054820500d6 0xf643208dd50a51) (w 0x37563d687a70f36 0x3dfc5c08c9b1d41 0x3dd43da8ea11b1a 0xef40fa8e5e9703)) (q (w 0x2e0475083590686 0x1e9c3cd8f4c9b1b 0x3e0605c89a11eff 0x190462f88930a4d) (w 0x21ec7c08999131a 0x1e9c7298b7d112e 0x2e7471f80b90f5a 0x394e24e8f7e9127))))) (q (q (q (q (w 0x2e4449890d121e 0xcfc1de831b061a 0x82451a8115136e 0x2c05482af00d6) (w 0x2e0410582291b1a 0x339475083591efa 0x2e9434b87b10f6a 0x20f41aa48939eea)) (q (w 0x224c4ae4b818f96 0xc6469b48938766 0x226c4f389f70622 0x33967b5823c8623) (w 0x26da6c6c1970409 0x3dd67508893049e 0x1eac4ca8e511345 0x1e6c5044e518f5a))) (q (q (w 0x2442504c7ab0f4e 0x18240d48f7d8b72 0x22c40a18a4f158a 0xf440378627001a) (w 0x1a5c6e88b910566 0x24143208601016a 0x1274255891b121a 0x1eac3d3879b141a)) (q (w 0x2e7471f80b90f5a 0x224c127824d047e 0x8a4111820b1d42 0x2b12458c4970786) (w 0x340a18ad395a6 0x2e44159806f1f03 0x245c5be80b50d2e 0x93471f84971162)))) (q (q (q (w 0xf0c1148ea11126 0x50c34b8ad29163 0x268c1ec8cd695a7 0x21ac262842b115e) (w 0x2e40c48e970b72 0x93c4dc824d047e 0x21c7284cd79d42 0x17ec0d482091ee6)) (q (w 0x12fc4ca8cd7135e 0x2c06b814315a6 0x224c12789b9049a 0x8a411189491d42) (w 0x38fc306889710d2 0xf0c105879b0172 0x822569c8b10f5a 0x39462fd81bb1e82))) (q (q (w 0x10ac26988af1345 0x3a5c4358cd7098a 0x265472889af0312 0x82c12680b9097e) (w 0x245c750824f1372 0x277451a83fa89a7 0x335e037806b092a 0x134c30086970566)) (q (w 0x2524569800d0152 0x224c127824d1c7e 0xf0c11482231d42 0x180466b44d39162) (w 0x2d434b82b31f02 0x3a84449824d049e 0x2c2ff8f7295a7 0x1e9c57f4cd78286)))))))) (q (q (q (q (q (q (q (w 0x2d7c4c84e518f56 0x244c57e85fb0352 0x21ec3d385251ca2 0x1e6c30688971156) (w 0x1be46d34f418f5a 0x2e43d687a30712 0x26fc3af8b7a9f03 0x21c23e842b1f02)) (q (w 0x26ac2fd81a90412 0x264448989bb1cda 0x21a475081430f56 0x1e6c05c860d112e) (w 0xf644c94b7b8f5a 0x2dee05c8f4116f6 0x26cc56b85fb16bd 0x246c4e783d9145a))) (q (q (w 0x2c5bd89bd1332 0x198c25f83fd0852 0x91411480471c7e 0x183444b887b0af2) (w 0x134c569824d19ae 0x8fc750824f044e 0x1e6c05c8b9d1126 0x22c43d683c30416)) (q (w 0x2b5e3b187b6945b 0x32045164b5f8bf6 0x10bc33a4a2d9d42 0x1f5404588bd08fa) (w 0xd4414384cf1676 0xf541ee86a90d46 0x27dc3208e51118a 0x26344d3890f0d9e)))) (q (q (q (w 0x279c5168929133e 0x226c43488ab0fb2 0x335c3068897113a 0x1eb43d5879b01ae) (w 0x93411f8b9d0172 0x82c7508893049e 0x22c41e18229044e 0x722217cad309a6)) (q (w 0x1bec3e8885d08aa 0x72600689a5009e 0x2a427981bb1469 0x38342a48f730a0a) (w 0x93c12685ff029a 0xf541ee81c88ceb 0xafc1aa8675131a 0x1f543e5882b107a))) (q (q (w 0xa1c12c8319046a 0x1aa4351874107a2 0x22ac3ec89e71ca2 0x227444d880510d2) (w 0x183462f88a3112e 0x1eb43d587a70f36 0x93411f83b10172 0x26ca0e4c6411d42)) (q (w 0x74c15fc4c50fbe 0x17fc0a68e0d146a 0x344d3891b0152 0x9345ce8f750392) (w 0x82c7508893049e 0x22c41e182290446 0x7262178ad309a6 0x39b408a8f6d1365))))) (q (q (q (q (w 0x26644e780a91efe 0x93405c89bd001a 0x149a0e9cea1049e 0x1b1c02787d10236) (w 0x249c4cb800d046a 0xf7c14382590632 0x1aa4351874107b2 0x190472889f70c4a)) (q (w 0x1eb43d587a70f36 0x1f6444b88ab10f6 0xd5644d89e7113a 0x6ec1048c871bd9) (w 0x3e044d589bf0bf6 0x244c4dd80a91cda 0x225c43d8355001a 0x1eb43d3879b0c1a))) (q (q (w 0x93c126823f0172 0x15e421481d31d42 0x198c0e4851907fa 0x11c1058b9d049e) (w 0x224c1228227049a 0x12fc26988b11d42 0xf0c71f822915a6 0x27fc61d41c9885e)) (q (w 0x266c603875d1516 0x184412c866b099e 0x1d041eb83d90dee 0x27dc31286a90d46) (w 0x1e9c3cd86411ca2 0x1de20e9c5190f56 0xd563d685b91d82 0x1d7471e8a8b11ed)))) (q (q (q (w 0x369c2678f648763 0x6ec1d889bf0712 0x1e8c1aa89ab0bf6 0x104a1aac0b90f5a) (w 0xf6c1aa864707a6 0x24b44c889130d9e 0x1f644f381d3001a 0x226c4348a591156)) (q (w 0x1e6c3068897113a 0x82c11f80b90f5a 0x72421784d31162 0x198c25f85790852) (w 0x8a40238b9d1c7e 0xff412283c3044e 0x934569824f0a32 0x18a2023cea11126))) (q (q (w 0x1f4445588a70c2a 0x183400a811b112e 0x3b5c02783d91efe 0x26f400689351332) (w 0x1e9c3cd8519008e 0x2e7405c87ad0f56 0x224c127824d047e 0x8a4113820b1d42)) (q (w 0x10bc56988b10786 0xafa023c1c90d82 0x17fc0a68e0d09ca 0x46e75089a71236) (w 0x13140bb8e971359 0x53470684e5146a 0x93c12680b90bfe 0x2b4c1e1820b1126)))))) (q (q (q (q (q (w 0x74e0548ea10392 0x189435482871a6d 0xd4c1a888ab0fb2 0x31fc4628897113a) (w 0x74c494898d0c1a 0x1eb43d587a70f36 0x22c4113823f0172 0x72408d86410d82)) (q (w 0x82c111822915a6 0x224c126824f0786 0x11c7ba8b9d1d42 0x934217800d09a6) (w 0x3ca2023cea11126 0x335c33a894f05ee 0x2504267814d0682 0x39441e883d907aa))) (q (q (w 0x31fc1a988971156 0x1904462860d18be 0x253448f8945127e 0x22c42698ad3008e) (w 0x1e9c3cd8223044e 0x8fc5ce80b90f5a 0x224c127824d048a 0x11e1e1820b1d42)) (q (w 0x259408dcd111ebd 0x1d041ea8259099e 0x1f644f38e510d52 0x225c44e889b1156) (w 0x1e6c3068c5f18fe 0x2e43d687ab0f4e 0x19041058245047e 0x93c4ad8b9d12c6)))) (q (q (q (w 0xf0c24e8ea11126 0xecc0238e3f12be 0x74e03482b28393 0xecc02381c912a9) (w 0x16e42fc89588393 0x8bc05389390926 0x17743048497120e 0x238c1e88a4f0c1a)) (q (w 0x1e9c3cd87411412 0x82c05c83b30f5a 0x124a143c6970c82 0x29c4ac82bf8bf2) (w 0xf4424b89070b72 0x394430685dd0c12 0x236c47188ab149e 0x2e41d987ad0f36))) (q (q (w 0xc4445d43558d2e 0x3d94304866f112e 0x1e9c3cd83890b8a 0x190405c87ad0f56) (w 0x8c450786a88763 0x96444e89210fb2 0x17141d886090d9e 0x1eb43d5879b06aa)) (q (w 0x19041d9820b0172 0x1dcc1884259850e 0x189435486a30576 0x225c44e88ab0fb2) (w 0x12ac512835318be 0x8bc11689071242 0x1e9c3cd82591272 0x82c05c87ad0f56))))) (q (q (q (q (w 0x46c4b286410766 0x258c1e18245047e 0x224c127895b173a 0x11c7508e3f12be) (w 0x72414381c90766 0x11c4af896312b6 0x224c11f824f0786 0x2e7471f8ea10766)) (q (w 0x59c05d81d0808f 0x72604587d08177 0x306212cc08f0181 0x88c6b642878446) (w 0x321aac23d0623 0x814103806d0292 0x38e4126800c8763 0x6242dc8d1687ab))) (q (q (w 0x88c21e89051222 0x33941d883d50416 0x2e43d687a30f36 0x180416382c11d42) (w 0xb34483890d016a 0x2e4421583b3008e 0x12741668907121a 0x125c02383b30956)) (q (w 0xece19187468763 0x2cc1ebc0ad0019 0xff60598b4887b7 0xc7c1a044138d2e) (w 0x312c1df44298e8e 0x1862267ca4f085f 0xcfa269c33f05ee 0x18a617b870f1ef6)))) (q (q (q (w 0x32a2331cdcf1181 0x1b3e32286758c86 0x1bee4dd8641139d 0x1dce4db86411389) (w 0x11a1a8c3511d3d 0x198c35447cb91be 0x2e43d587a70f36 0x198e1d880470572)) (q (w 0x33c21fbc3f70c79 0xf5464d8ac50286 0x169c23280848287 0x2e47bf482b80e2) (w 0x82c10481150762 0x17ec05481ad040a 0x10f4415483d9a42 0x3dec41e8b791326))) (q (q (w 0xb3457c82b7136e 0xb0411e86290016 0x88c4d08699058e 0x6b451a85fb040a) (w 0x11c69080a91d42 0x15dc74a83f69057 0x1d243a384230cca 0xa7c037833f1e66)) (q (w 0xb341ac86191056 0x4e451a800b000e 0x8f431482230412 0x6b410282c70582) (w 0x11c69085fb0152 0x3cda415cea10d32 0x20ac153833f1e66 0x4e4005869906b2))))))) (q (q (q (q (q (q (w 0x8141118ea10412 0x34842fd80a9035a 0x1a5c5a6482b808e 0x2bdc4de8f7f1332) (w 0x22743ec86a90c7e 0x269c5ee860d07a2 0x81408a820b1056 0x2a40d68a350412)) (q (w 0x1eac3d3879b000e 0xae475080b90f5a 0x34842fd83b1008e 0x20f667283d49057) (w 0x20f2449c1ef0685 0xb046908ea11056 0x3a82415c047058e 0xb1c1608d21107a))) (q (q (w 0x143c2bb483d808e 0x53409c874b0e8e 0x2bcc26788c6914f 0x229c31f86650d52) (w 0x2e43d687ab0f36 0xb1c69083b10572 0x133e7508699008e 0xf7c3368bf3131d)) (q (w 0x14a457e8ea907b2 0xf7e3d687a70a4e 0x25045da886b1339 0x1c4590842b07be) (w 0x2bdc19f829f054e 0x1d1c6868417063e 0x1aa4353863f0e96 0x225c44e887b0fb2)))) (q (q (q (w 0x1eb43d5879b0c1a 0x20ac1d882b90172 0x53408a80a9009e 0xffc75086990c52) (w 0xb3426783c9010a 0xb1c41e823d0622 0x7bc10580470582 0xeca042cd2103ee)) (q (w 0x21479383bf0846 0xb1c160823d099e 0x27aa042c9c5008e 0x17fc45785451186) (w 0x62443589a70856 0x1f7c4a684c509a2 0x1a641058223044e 0x246c1a180070762))) (q (q (w 0x348441589b3059a 0xb0411e82f7139e 0xd0402382c7107a 0xc6c1df8ea1010a) (w 0x11c16382c1047a 0xf7e75080850682 0xf7c7bd831f0479 0xb1c04283430682)) (q (w 0x1a640238ea10582 0x251473689aa810b 0x1aa432086fb133e 0x1e6c10f889d0fb2) (w 0xec402382b90f56 0x17fc10580850e6a 0x22ba10fcd210bf6 0x267c26287931472))))) (q (q (q (q (w 0x26ac7368e970ed2 0x190437d866b128a 0x22743ec86a90d4e 0x5dc0d6806d0c1a) (w 0x82c10f82090f6e 0xc7c17b831b077e 0x386c1a18341054e 0x1eb43d5879b0622)) (q (w 0xae475080b906b2 0x21439a83b1008e 0x8f469080a9000e 0x87e02382c70582) (w 0x87c3e58f6b07a9 0x246210fcd211d42 0x1b1c3788933144a 0x4e43d586250c22))) (q (q (w 0x11c11f82cd1a42 0x293c4558ea10676 0x21ec29384c5118e 0x87c08a87a7117e) (w 0x198c37b80b90f5a 0x289449643df810a 0x4e41ef84cf9226 0x11c12782cd1a42)) (q (w 0x87c4638a4f1d42 0x133a1efc0b90f5a 0x231c52783df0c82 0x4e404280b90f5a) (w 0x11c12782cd1a42 0x26da1efcea1043e 0xf7c35484cf8c82 0xec415c87ab0f36)))) (q (q (q (w 0x3a84023824f010a 0x231c5278a2487bf 0x24a44cf86410d52 0x1e6c12783df121e) (w 0xae405c87ad0f56 0x53409c80850762 0xb346908ea1043e 0x1be44d4421f808e)) (q (w 0xc6c21743df934a 0x231c52780b90f5a 0xec402382b90d52 0x3a8419f879b0f56) (w 0xb1c160823d043e 0x1a544db40b9808e 0xec604280b90c82 0x2e604284cf0171))) (q (q (w 0x2e433484d30479 0xb04163821f0762 0x3a8434c80850e6a 0x230c2bb4085808e) (w 0x87e3ae8cd48173 0x11c1d8c2cf1381 0xd9419e4047810a 0x10be3358864810b)) (q (w 0x542267c2671649 0x133c73e44d381e2 0x21944a344cf8d22 0x31435d866b138e) (w 0x2c4472b82331e56 0xe541c78393047a 0xb3c1de837f0722 0xcfa314c20b0d22)))))) (q (q (q (q (q (w 0xe841d2866395c6 0x2602363c0f31592 0xad44bd824f1efe 0x11c24b80c5096e) (w 0x262a25bc20b0d22 0xdfc55188650746 0x19ac02382451592 0x1bee34882cf0d76)) (q (w 0x3d9a3c9c37f1591 0x8cc25b86bb0df6 0xb3c2ab86c7127a 0x24944be820b0d22) (w 0x4cc08a81470c52 0x12de4ae8ecd008e 0x32314c2cf0785 0xf646d646c79a72))) (q (q (w 0x504305897d112e 0x1eac3cd82330b8a 0x11c49e820b0f5a 0x2b4127897b1302) (w 0x262c73e8497018a 0xe94551800d010e 0xe447b88d11051e 0x3ba4023823b046e)) (q (w 0x12dc56482cf0d22 0x109c02546fb8c52 0xf3c2b487488f97 0x33c20f84b90cce) (w 0xacc0308b250f96 0x3ba40a982330136 0x1a4469c824f048a 0x155421747df859e)))) (q (q (q (w 0x25f43a489891d3a 0x262c3ef814102d2 0xc8c1d083a3127a 0x3469c8245047a) (w 0x1a44774820b008e 0x12dc564837f059e 0x1b1a217c6fb0c52 0x10bc1c7823d048a)) (q (w 0x1a447748ac90df6 0x10be31484b7059e 0x34d478084cf1bc5 0x2954006827b1592) (w 0xb3c77484b7085e 0x27ca217c6290d22 0x1eb43d3879b093e 0x133e05380ce896f))) (q (q (w 0x1b1e15a884d0925 0x91437dcde31591 0x3b2c1678e7d0fbf 0x378c122833c9057) (w 0x10bc4158ac906ca 0x11c4c1442f9d96 0x39aa217c42f1057 0xb6c1de483d82fe)) (q (w 0x22ae0a08340914f 0x34b2457c76506ed 0x8d2458c6790e32 0xbcc11e48bb871a) (w 0x23061608d34917b 0xef2463c5090e39 0xe3c58d88f7853e 0x282616383bc93e7))))) (q (q (q (q (w 0x122e332841f0915 0xde2507c6410e79 0x1baa516c1b11d0a 0x13946164a3989ca) (w 0x5ec0bc87d29547 0x2bf608e87d295a7 0x284a59dc8050399 0xf0a3d6c7ad0f36)) (q (w 0xdd2509c3bf1d76 0x3b8a5a4c39705e6 0xc0445742c98592 0x27c64f889f6915f) (w 0xc0467e802f0681 0x2dee24e895e969b 0x54a5cec7610f19 0x3ba40064bf38a6e))) (q (q (w 0x2e72625c0f3180f 0x135c3e247198e32 0x152c20b8b8e89af 0x105c2be4b8f8a8a) (w 0x6e60a781b8990f 0x1d8438c8d830e35 0xac7a54cd59dbe 0x107c20e874a99af)) (q (w 0x33c66bf86d299cb 0x1c7268bc4bf08d1 0x8f2690c30105e6 0x6845a44d378cb2) (w 0xdd407883408343 0xa5c38c4b4985fe 0x2cd45924cd599aa 0x35fe0a38340966b)))) (q (q (q (w 0x22f26c1c24f067d 0x36b61a083430496 0x1ee43a888ed1a91 0x164463c877a91db) (w 0x27ec44788eb18f3 0x1d2a6e7c753143e 0x38f632e8da39b46 0x1eda476c72111d9)) (q (w 0x27ec64a4e3f8bee 0x17f43db4c958ea6 0x39b632c8da29ca3 0xd3c2ad812513f9) (w 0x3a16173833293fb 0x368438e85091859 0x1d841cc83789b43 0x1ac0378b889d2b))) (q (q (w 0x1b1e05a86c69d3b 0x2f6474fc75f0f1d 0x9141a14bd98ebe 0x17dc2fe898e9d43) (w 0xbd617a833e9d77 0x17bc760c17d1285 0x1d841bb4ed783d6 0x3c9e6a78ac89dc7)) (q (w 0x1d1c3c3869117cd 0x2f9e7938ac90cba 0x3b02793c70b0e8d 0xe547714ec18326) (w 0x3cce1ca8b9c9dc7 0x3479bc2531a71 0x3d2e3ac89829e83 0x24a27afc7311375)))))))))) (q (q (q (q (q (w 0x1f6a494c12f023e 0x16e44a34f658f82 0x8644814f6b935a 0x281a7b6c9470436) (w 0x11c1984f718f82 0x3c7e3d98f1e8663 0x1c015827d0565 0x6240c989389ee7)) (q (w 0x3e060bf893c9eeb 0x24944a9812112f9 0x248c090896a9f07 0x1e0c35c49299252) (w 0x15943e086069f0b 0x1ec47c283bc9f0f 0x3e261d183be9f0b 0x16a27c2c2cf1f09))) (q (q (w 0x17dc2728bc7171e 0x10642118a6c971f 0x3421e8a189f17 0x29b4377862d01e6) (w 0x355c28989ff1546 0x2e3c5c48f8b079e 0x17dc3b185a9178e 0x1eec7894d5789ca)) (q (w 0x4bc19b4f13808e 0x3e3e11483c09f1b 0x87a60dc0471835 0xa541584f9185f6) (w 0x20c641888d69f27 0xbbe18982ef0e0a 0x1dec30486f71a09 0x3e5e0be8c1a9f2b)))) (q (q (q (w 0x30e21080c30091 0x11fc7ccc3d9136d 0x3e7616683c09f37 0x3e7e1ec868b08fd) (w 0xad27d0c24f1df5 0x128c67a4fa3848e 0x3e9614d8de499eb 0x16f62e085bd10b9)) (q (w 0xfca609c5611825 0xbe41bc43f384a2 0x18e479a86689f4f 0xd341a487d49f53) (w 0x3eb608a81e89f57 0x22e240bc8170485 0x310c37a48b988a2 0x26c5834c438606))) (q (q (w 0x3ebe2db860a960f 0xfda7d8c0ad0565 0x3eac42e4fb39c56 0x3ede2e289409f6b) (w 0x2eb27dcc0b3169d 0x10f46d44bad832e 0x3ef621e84909f77 0x1d1a7dfc18f0f89)) (q (w 0x9247884fc18ca2 0x3f0e0be89409e23 0x3f1678182931649 0x13ba7e3c5f90f6d) (w 0x1f6a7e4c6f51406 0x3f2e4a085c5093e 0x31e27e6c26304a5 0x243a63cca9115be))))) (q (q (w 0x3bfc6f04fcf96d2 0x37d27e8c2491dff 0x12ac7d74fd3912e 0x17143ed4faf8f76) (w 0x3f563dd8a710956 0x214a7ebc12b0f89 0x140c06c80150812 0x182c3bd844f00a2)) (q (w 0x7340f581e90c12 0x203c52788eb039e 0xd7c42488451006 0x11c1c4817d0b8a) (w 0x1463de85e90eaa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2877773149089082458118),(13,2596433186307452462687031917133856),(15,127242025229758921382625287),(29,25390246351217788077613065),(35,516155),(40,4611951758295341195293),(45,124824321182498850242396171),(64,544755278406032920444406988938),(66,6973711533609319710870),(75,121509726740635),(81,7933036814230610911367),(92,72543556027690973073178768),(93,3167086949730206889318536343312767618132377617),(97,941344690694856838),(116,995414275643351176),(127,567622228553459391273257831869271528153114),(141,16979984552),(161,113811735699594),(167,118209782366343),(170,963870386419859607),(172,1085485721589465289),(206,102814874558598),(208,6899906541816393212043),(220,968374537145213066),(221,120407194820742),(228,14942218493972044701702),(233,1071968323556950155),(237,4422065477593258662771390460035211),(243,316940458302531670870973399054),(256,56523443995659346562302015),(262,86441553801714655652192281),(264,86441553675596823252877329),(271,1139544311555596466),(274,999886538719502471),(282,222104838832168),(300,673463562802440916150167601159),(308,98967926177929),(323,16979845277),(326,98967926169768),(351,8781636581767243153550),(356,8781492451183453946001),(361,12081045649),(374,7160000111673110308158931550593053),(375,36272091640008663909163026),(378,100617462005907),(382,9003105606938620502163),(392,12148007069),(408,93696104969681552993083430),(424,36574175471425633116168209),(426,94569275580573),(472,1450096),(473,136904768463029),(475,1751934893556154398),(482,1090001967211135142),(483,216059672625224),(490,100615985447050),(491,113809252540550),(493,13892731023),(494,100949106390483070995275783),(495,9298249001915302977622),(496,25995004526041467670028294),(497,136903694917813),(505,1071983720075485319),(507,71939609680763667063554182),(510,8781650092566124880007),(521,999913480378310791),(532,1121523862846480534),(535,16174530623),(537,8781623074816718921863),(538,55497500121836570693486735591016562758),(573,500916914270852575423221409599978816012360),(576,1427413770109361527243751217473391537794039839),(581,594283158540468290710104785064),(582,936862535504150670),(583,1085495067505451184),(600,116562259992721),(601,1121528814205788361),(602,3547423),(603,299612924493241328095237185553),(605,1085484072456257681),(607,131955422773392),(608,959381633421082768),(615,7674777876552794341512),(617,6715326496793754263686),(619,14352084853336527945734),(621,34457559077345613054541842),(650,103916131229862),(673,67103316034431699526033558),(700,136354006220952),(701,511805950012342415712714069789440450592840),(709,3813816732415768103091356063246359810049040406),(711,2596450515050150818781621819883552),(734,224308761436232),(739,37480131907821365445066780),(741,121510733349021),(749,138553297944732),(750,12987016786332369551377),(759,10551947470165694996494),(762,323987199351426540033887986189674905788438),(775,309521584107388850967010287633),(788,1974432),(804,37783396483989687744757812),(806,62481017786297585044886326282075963464),(811,9187550532427432255689),(817,100617394995372),(820,74962256325246109491724454),(825,4132561611054912176189),(826,309519165997612324659009060904),(845,2535603294400293739227754491740222),(850,911162559004888583535338512432),(857,15906513073),(865,309520979607639614095909937181),(866,14905523218638552064018),(867,614090199168998338614890201247),(870,9335178535360402260172),(871,37783101318067910724976692),(883,64684283609901647933923474),(893,16174768296),(900,61816606602597945616106508825641254994),(908,626473226892803394847127330996),(953,136354877808745),(956,104575551798932480008347677),(969,1974333),(976,304559849242337851056201089046),(980,576949579732933302138698842246),(982,12987016785231180177425),(983,128150859795137595272052798),(994,213856219643910),(995,589328980125787104889837568134),(996,216055242899462),(997,1049431082355728518),(998,213308745809960),(999,220457719136328),(1000,222652312666118),(1001,224851335921670),(1002,224853617901608),(1003,101251891319779729364008998),(1004,3481969),(1005,2596450522304369832769048183029792),(1006,3547451),(1007,132503702003879),(1008,218256548134952),(1010,130568711434366853621465150),(1011,1134992876326101023),(1012,2292107901804066561900119276527630),(1013,3481873),(1014,6235720160275852370055),(1015,3547409),(1018,3318037),(1019,3350805),(1021,3514649),(1022,3547417),(1023,3416349),(1026,3547421),(1027,86745150486849543809499196),(1031,3514655),(1032,174244180207741280948133225608828426600473),(1033,3187043),(1034,4427475311459307946008),(1035,1751956332824813574),(1036,7464233779847732961745848897241160),(1037,1004406083547349131),(1038,222656742391880),(1041,3350823),(1044,3350827),(1045,1523775),(1046,3186995),(1047,986404327542382734),(1048,3055923),(1049,2892087),(1050,3449143),(1052,3547447),(1054,2454456316059539309166534706061341),(1057,3350841),(1058,3383611),(1059,3416379),(1061,930969599633477189229053665305),(1062,136355079839911),(1063,136355885244595),(1064,10551929453568162258970),(1065,3099395317538511470598),(1066,4169378540207890579470),(1067,27808651491856696322809878),(1068,102815814008966),(1069,38688873210443563975000081),(1070,224306009833544),(1072,1540278906819895321),(1073,37783285790004549859655712),(1074,37782916756028488824389661),(1075,3023201),(1076,3383631),(1077,27506014208585616442236954),(1078,3481935),(1079,3514703),(1082,3187027),(1085,3383639),(1087,2596433183889600823457773567344662),(1088,3514711),(1091,3121499),(1092,2842911),(1094,940910600227007778617507610684),(1095,3514715),(1097,824250002079735963),(1098,35666521727386446972796953),(1103,986376289995956366),(1104,316949526353235657380768178207),(1106,309520677191717268052253081631),(1107,16174776489),(1109,118209782366361),(1110,3449191),(1111,1094478076094898346),(1112,626473226892803397595906343085),(1116,4575283473772280610860),(1117,14905532195049333653533),(1118,842273747646120104),(1120,1532077),(1121,131955691233424),(1122,299615645461918801333137440793),(1123,1135041812513841332),(1125,3383667),(1126,3416435),(1127,3449203),(1132,623996742093050392255105958088),(1134,10551929453568162258958),(1135,1474737),(1136,94905288935628472513347613),(1139,8892402621749313249456),(1140,5071142199596459437692559943762066),(1142,309521584070634995852744572988),(1143,168776242905094),(1146,36876591438804926616690750),(1147,12617867431),(1148,21270183535852147602715405446500024382),(1149,126941933975522966097346622),(1150,316949224343168704206558650393),(1151,316947410474810426097557692478),(1152,86441553801710807428620317),(1172,963870386016215063),(1258,12322920481182758551622),(1259,1504264403250921542),(1260,126457662546031),(1261,14832836817),(1262,8781650092016033931406),(1263,3383583),(1264,1117019161626460249),(1265,1117024659184681049),(1266,1126003273486450715),(1267,3449209),(1268,3088753),(1269,1117012018828288152),(1270,119311441690777),(1271,316939249376847164780711198742),(1272,13023946315373113827416),(1273,1126002723462226087),(1274,2596448046424512622935183876096032),(1275,13872496542763753201752),(1276,2892063),(1277,124826313791197365041610814),(1278,2596448046424069869537922126233625),(1279,1126033512673812693),(1280,21270122686147456569133365357963624504),(1281,1126033512673747122),(1282,2596450522304369832769048719900704),(1283,2596450522304369832766849159774240),(1284,1540265),(1285,2892091),(1286,1080990364070625361),(1287,930969599633477189230731780152),(1288,74962256325246109491986630),(1289,12550668433),(1290,119311240405195),(1291,71939277598836844201033870),(1292,70428415494743934782554318),(1293,12282175623),(1294,1080983767806247005),(1295,129359785614752224446758974),(1296,465545826983928396898393923582554643021839),(1297,12282380311),(1298,12987016786332369494033),(1299,126458199482487),(1300,2393557092254485621197366150553614),(1301,136354878636151),(1302,75566055066682432146595987),(1303,136353804632183),(1304,136354878374007),(1305,1094477525801844870),(1306,968374535870169230),(1307,137455128600798),(1308,9224471048769685381335),(1309,1288059732078305294),(1310,1139548161054187691),(1311,1071984270166999223),(1312,136904768675993),(1313,9335178538109382574258),(1314,37782916783059432370339869),(1315,333508126001756153987626935719404616531997),(1316,8191322730618527359118),(1317,999912927468445850),(1318,10589007610744807227424),(1319,3514721),(1320,139100905898152),(1321,16980517024),(1322,102266796490815),(1323,842259452384133254),(1324,3383643),(1325,9224466514930870689962),(1326,1135026965348048954),(1327,2842939),(1328,2580767),(1329,1135009372759654556),(1330,67103316034416304484106375),(1331,1040449725382910154),(1332,15906218144),(1333,3099404326940615180298),(1334,1094495120471548102),(1335,113810124980367),(1336,95),(1337,3383607),(1338,94907281323600021660590106),(1339,2810167),(1340,3449175),(1341,2810143),(1342,2393557092557860841790336626057242),(1343,71939277603338244805198022),(1344,2547999),(1345,1117005969500332110),(1346,1071953479948419211),(1347,12617883808),(1348,16979959968),(1349,139103053766856),(1350,1117010367546597430),(1351,2892119),(1352,3416445),(1353,136905573982361),(1354,128105185681580),(1355,1121529912374952103),(1356,1139548157229023386),(1357,12081045676),(1358,103916399632556),(1359,8191286701821508403339),(1360,8191286716664982528139),(1361,8966117539351138852999),(1362,1071970522580205727),(1363,114852675792886374056296508),(1364,213310893555784),(1365,1116992773750186014),(1366,1080977170870689822),(1367,999887088878043275),(1368,986376289995923603),(1369,842261101920067718),(1370,139104933011672),(1371,1540276),(1372,137451504287917),(1373,103916399591592),(1374,1126003273486450827),(1375,102815008776326),(1376,999886538786652299),(1377,999901932284985483),(1378,113810125045910),(1379,16779034831),(1380,1974460),(1381,16779034735),(1382,986402131471908998),(1383,1139513522008572027),(1384,1139547611231699122),(1385,1841989291971141638),(1386,139104194642139),(1387,133606636503259),(1388,12987084339227201765408),(1389,2892111),(1390,26599282932372098632523790),(1391,3416411),(1392,292188609283274450427336769558),(1393,100617394946215),(1394,138550344384624),(1395,1139547611231748312),(1396,132506654916777),(1397,132503769030816),(1398,131404324593841),(1399,2393542236974530736983432948293646),(1400,14631256187),(1401,127006278082737),(1402,9224362949183415115915),(1403,127558852591799),(1404,127005875323022),(1405,1035941174596984862),(1406,15089576277628300705802),(1407,886401642488316187993707167782),(1408,1035945575864721494),(1409,968388282986971275),(1410,116560246309013),(1411,1071959527463723147),(1412,113812004274315),(1413,74962293218737005958398120),(1414,16107036775),(1415,134702456807590),(1416,130854166012046),(1417,133055269232743),(1418,8486340030308973068315),(1419,21270122678717397669908908336199417870),(1420,16644964481),(1421,1126002723462226090),(1422,9224218816399394660486),(1423,1085498366644265136),(1424,594283158134581366046397169806),(1425,75566792796825545340256426),(1426,9298244511517264707756),(1427,75566055066686831400796298),(1428,986406528444883103),(1429,124524082331790107717861432),(1430,8781582533071002132619),(1431,73148092602862547139510418),(1432,968361341193633926),(1433,118208171532426),(1434,5111781311226268844891118148878504),(1435,968376734960574611),(1436,5679292589441038684265956960772106),(1437,130869614444426742494085140),(1438,113643749955256794804297784),(1439,1693419988129865753),(1440,9298275992726473170974),(1441,102816552321087),(1442,977373487780929670),(1443,6936818044362321772691),(1444,846779546565165203),(1445,916113412504594915006008148018),(1446,133603213631623),(1447,1071958977036796042),(1448,1135028616293875868),(1449,11812577451),(1450,1040455773166624934),(1451,1135039609732145308),(1452,75566055071195379099197599),(1453,75566055066686829051986059),(1454,132505379938511),(1455,133606636478623),(1456,999917878961135639),(1457,932333094467453063),(1458,114852675792889672658419741),(1459,106692426492474327390945336),(1460,911162559004888583535002517521),(1461,9335052420824927125704),(1462,139100771664026),(1463,9335178522162772746419),(1464,130854568697998),(1465,130853293596814),(1466,1139548161054572725),(1467,777463221151747451945881100314),(1468,1103514963975757970),(1469,1080950777423978526),(1470,131955220422673),(1471,465525886373209100274775834087947212750918),(1472,2103172047373022330904),(1473,1139548161054572731),(1474,111229919958444332773392464),(1475,932336942758183047),(1476,1094495120404332698),(1477,1040449725315760270),(1478,999917328870465671),(1479,9224466531975179747478),(1480,114363102478495),(1481,1094498968963571893),(1482,8191327264458147061907),(1483,74962293218737005958660296),(1484,968389382498336903),(1485,121510196502728),(1486,1139544861982556347),(1487,136903694622889),(1488,113813011087519),(1489,837769598262837394),(1490,1958115),(1491,1135043461982617789),(1492,136355885326525),(1493,134156728000690),(1494,8191075032089131884683),(1495,9224466514380846350490),(1496,1126002722791047322),(1497,1417376),(1498,8043744272225300602907),(1499,977398780709625990),(1500,71939277553793147855814795),(1501,316945898764084041055226871840),(1502,8966117539351138853014),(1503,9298244511517264969932),(1504,999917328870744214),(1505,10589007610744807292960),(1506,2596381189803340223091144262893590),(1507,9224371956382669840538),(1508,86441406115155582617075737),(1509,1094501167382618295),(1510,100617461874835),(1511,16711876725),(1512,309521584070634995852476137528),(1513,21270122678717397670044048764036431898),(1514,1845914700889494800027447644577810),(1515,1071983718934585510),(1516,1139544860909068461),(1517,75566055071195379099353292),(1518,316948316615754796060454944790),(1519,9224218816401005338781),(1520,138554371711148),(1521,9224358428539813773471),(1522,8228067599425534058550),(1523,16980582641),(1524,1012721393541556220450100592650),(1525,9187564047074940551344),(1526,9187573055923462799573),(1527,10551947470165694996502),(1528,12617752729),(1529,65591568229887283272237190),(1530,9298244511517265076432),(1531,1040430481446068370),(1532,1126034609567867050),(1533,1657386792527921231),(1534,67103500276667713489895563),(1535,86441664356061815668711446),(1536,104879037767555983658958910),(1537,128453091209504457738551344),(1538,133606636503227),(1539,1071953478472056970),(1540,1040449725517127830),(1541,131957301805227),(1542,8781650092566124912779),(1543,316949525689166382076667363354),(1544,86744781268205005653295126),(1545,106390195037557474279890976),(1546,106390195037557475151970329),(1547,11342708881),(1548,16979853469),(1549,2596450522304369832751454587600922),(1550,125733008155908336922640446),(1551,21270183535852147381282407970683224093),(1552,316948316763333256098720825366),(1553,12550643865),(1554,16979828889),(1555,21270122678717397669908923180881625114),(1556,106691171848117653227126806),(1557,21270122678717397669908921531949793302),(1558,999917878962176135),(1559,8781650092566125297799),(1560,981904030141407383),(1561,69521425955105635693084872),(1562,2596381189803045075185964910067726),(1563,111225898279995991998980144),(1564,569519823360496332880223518854),(1565,75566866831521262576779476),(1566,37481017459623294560436276),(1567,16174547089),(1568,2596440611529836522228073988620310),(1569,1126033512673501331),(1570,136904701575337),(1571,9224493566767821938869),(1572,71939646596776410226475208),(1573,1071955129417261194),(1574,1121530463808970968),(1575,1139547611231781084),(1576,1080992019110232231),(1577,9224493566766748197045),(1578,12765561280205473407007),(1579,623997346814237124704293257394),(1580,1441853),(1581,76171551124784806201295058),(1582,8523395679932775022793),(1583,299617157098853709231057141792),(1584,21269879230375591281545052162349064209),(1585,34457706651298202730954770),(1586,8191340772507713495179),(1587,767558490878627124790486777887),(1588,1126002723126485146),(1589,1040450275608510671),(1590,1121528814205984976),(1591,1076448282543308939),(1592,86441110967250403264249873),(1593,55499772053807330633323923470079885391),(1594,12282380423),(1595,132503232192680),(1596,4650045696639466821300363761592467678583816218),(1597,1126034063569346611),(1598,981886983818403975),(1599,4169450606598625550368),(1600,133602944999571),(1601,9298280541963484373200),(1602,139104060407995),(1603,1117012018828206232),(1604,1040449724778430602),(1605,465547820825951788459923587263630166679574),(1606,14056995496602202996768),(1607,21270122678717397669908908336199450646),(1608,86745150486849544346370108),(1609,34759974995184208725999622),(1610,21270183525948022604089560657872535612),(1611,963883580156223566),(1612,20272633710031183635254380965589630998),(1613,100615985488010),(1614,999917878962077719),(1615,9224218816399394660499),(1616,1071953479747199122),(1617,109411541598346),(1618,103915392925853),(1619,87971467567249),(1620,37783101318056363772248104),(1621,886400735498763035597200875599),(1622,12765709898993713274909),(1623,14161469587),(1624,999917328870326343),(1625,999917328870269063),(1626,103915929870504),(1627,1071983720074649639),(1628,972895731106177177),(1629,139103053611165),(1630,9335178530961013219501),(1631,1059715363719143223721548537918),(1632,73148203422957272563351750),(1633,1085494518957662409),(1634,104579868472155366803333146),(1635,104579868620789547803574363),(1636,132503768924305),(1637,128456965093315580556607536),(1638,71939646596776410427867342),(1639,1085498367919333552),(1640,12684951709),(1641,1139544311555875029),(1642,5132068674705845428602065605001393),(1643,12282093703),(1644,116008611299462),(1645,130305953980554),(1646,8486321995566612815926),(1647,2596457951153752725594211803955232),(1648,65289816484907333759189128),(1649,83022926962826),(1650,16711819465),(1651,8523395679932774531207),(1652,75566792792319196128297106),(1653,2596381189803045075185964910067734),(1654,118207768879242),(1655,619043167846122103570580537546),(1656,103669890568996972283969586),(1657,9187568539678377894089),(1658,111225898334040836929290317),(1659,8929224050653896777929),(1660,73148535482366097423524041),(1661,619037123143232543382744285322),(1662,133603213631654),(1663,106391412666798571898257438),(1664,8523395679932774604935),(1665,9335178535360469369037),(1666,16712106073),(1667,1040449725315334286),(1668,136903762043084),(1669,136903761952921),(1670,139104932921525),(1671,38689980051126681788997657),(1672,2072749),(1673,1135041812513849533),(1674,623997044361407791259610415304),(1675,594282553597835041741827342476),(1676,1085498367650693201),(1677,71939646596776410830545111),(1678,136905506881717),(1679,9335178535360200933549),(1680,9298262511619103187123),(1681,139100905963688),(1682,708130114515642441191771029529),(1683,9224439512026951860429),(1684,9335174031209609765079),(1685,999917328870719511),(1686,9335178535360469106861),(1687,75566645362495540570570894),(1688,9224493566766748229813),(1689,76473745663681218024734920),(1690,12550799533),(1691,1121524415823511724),(1692,130853696225419),(1693,1080992019110232241),(1694,1044962122311327951),(1695,8296213658008971214565050306240526),(1696,279807698323455451097475579921),(1697,1076478522535624838),(1698,71939277558301698439864459),(1699,792720406306029712),(1700,14020088512500852293692),(1701,2596448046424512622937383436222496),(1702,1080985420631179408),(1703,16980091048),(1704,995415378108162204),(1705,1139548161054572712),(1706,36272091640008665385730100),(1707,1094502817254269082),(1708,16980074656),(1709,9224493566767822201045),(1710,8966117539350199099539),(1711,9298244511517264969931),(1712,132503232192684),(1713,8966117537701803770003),(1714,8191340745017036750987),(1715,86441553801713007995387935),(1716,851282596369686674),(1717,103365905473693),(1718,12148015261),(1719,9261233907786281304210),(1720,106390195037557474816819232),(1721,9187564043226314367183),(1722,1089990971155439762),(1723,1040450275608486035),(1724,1040449725315375251),(1725,589326562126542395645128458378),(1726,74962256325246109492125894),(1727,118209782366355),(1728,693273019548548698589418889223),(1729,15503646898),(1730,106692426456441132325404720),(1731,2596428236965589695763755963777041),(1732,103915929796765),(1733,12618090910408166268950),(1734,8191075032089131860107),(1735,139104932790453),(1736,2393557082885273603167948818817038),(1737,9335178534809304006837),(1738,16174710961),(1739,72846562326917117336223944),(1740,5132068675008039981027970424373453),(1741,9335178535356912246957),(1742,1540145),(1743,774704907479539853),(1744,76171366630310925731004551),(1745,1135044011537268916),(1746,37783211903933668177215517),(1747,309521886338911326762736787473),(1748,116009685147786),(1749,8892380082307343507486),(1750,1040434330542112918),(1751,309521584181315458643720929305),(1752,130853024964750),(1753,940873120095352194018654511133),(1754,999886538518175886),(1755,1842004685268148230),(1756,1094507216106143931),(1757,316949525652259379828475797530),(1758,1126033512673779925),(1759,1071953479478681735),(1760,33551049198087576614068241),(1761,1085498363691221134),(1762,8781650092016033906827),(1763,981904030141407378),(1764,8486434619096227233926),(1765,9224371956933029609619),(1766,1071984270166999209),(1767,22838672866139294998878404295509824770070337257498),(1768,8781650092566125265055),(1769,1035945575462789271),(1770,2454451367623817491130021256298518),(1771,1094478076094660755),(1772,1049465169229701254),(1773,1121529913046163637),(1774,67103352950413653208907911),(1775,11812462737),(1776,127005405561001),(1777,12685107368),(1778,9224443996932733796522),(1779,8892402629995650326701),(1780,86441553689108172293513230),(1781,711654505246343185),(1782,9335052420824927109274),(1783,916112505662633731795905372215),(1784,1103514961828012178),(1785,8191327264457341853834),(1786,1585329197416046624),(1787,1139547061341700269),(1788,941365585442832528),(1789,309521584070553923360387235865),(1790,1099011912359174291),(1791,98416425255046),(1792,73450582456316567458594962),(1793,69520872417657289952051334),(1794,75566829861463123251609746),(1795,8781632077617255669898),(1796,130304208887976),(1797,69521425950599287017750671),(1798,69521425950599287017750662),(1799,1094498968963571890),(1800,9224462010781151740043),(1801,139104530317534),(1802,14905478146905801555985),(1803,7932942225441410891910),(1804,8597218681173321253006),(1805,15503646870),(1806,67103463608387038451679386),(1807,76473782561660320150421660),(1808,126035018231867612016033842),(1809,15571026040),(1810,16174768301),(1811,1049460773398061206),(1812,134706416558269),(1813,1071983720074961031),(1814,986391685037899935),(1815,8523395679932774949014),(1816,12617969311018801094687),(1817,64684246689392452439261318),(1818,41543283761114278759935602358188392587),(1819,963870386017198219),(1820,100616455315594),(1821,137455128527055),(1822,9298280542513910939817),(1823,137454927175895),(1824,716156463526068362),(1825,87421443301514),(1826,76171551124784806201032882),(1827,1035947225669755014),(1828,15717511525130361974661126),(1829,703177750965524787600633831443),(1830,111225898279992691517685777),(1831,594283158540450264216363139238),(1832,137454927143119),(1833,279805581965369832403850493974),(1834,1121518367436062921),(1835,9298280541963953766569),(1836,7600896314770914394139),(1837,106390195055571873393016861),(1838,139100771164253),(1839,6973707026161065902218),(1840,8781501461681713496202),(1841,986391134678106271),(1842,999887088878035079),(1843,981886985562701887),(1844,6715407569834457809030),(1845,299616249518986732075993006106),(1846,9298280542513239851177),(1847,9224443996932733796525),(1848,10671505551),(1849,1121530463741468822),(1850,102816418193576),(1851,9224218816399394619526),(1852,133055739748507),(1853,100617260572807),(1854,132502963699878),(1855,9261337485629908713638),(1856,8191196629278802469006),(1857,56826413419410092379496590),(1858,767558491911644794567556259862),(1859,626473226671194738295756398762),(1860,995415378779332754),(1861,1139544862183882923),(1862,134704335896755),(1863,9224443996382038278286),(1864,8191345281055143190682),(1865,138548934844507),(1866,1139513522210095258),(1867,27506309392519592814026778),(1868,1117012564556595289),(1869,5111788739168145639693879095017626),(1870,1094495120404078731),(1871,1139544860909068476),(1872,12282306710),(1873,837755298839748666),(1874,302093943871829718097587798078),(1875,46524764892700989860755427303318700039),(1876,9298194954321929101383),(1877,999886538786652295),(1878,999917325447807111),(1879,118208171556999),(1880,1310877),(1881,138553096110173),(1882,9298248963432396005392),(1883,76473782561672966346080433),(1884,27808540869951695685419030),(1885,122609975640142),(1886,2596440609716263289327248451305497),(1887,12550840480),(1888,981870484633411611),(1889,12550807712),(1890,8781650081018501357710),(1891,9335178535360401997996),(1892,10603716663),(1893,12215107647),(1894,12214329375),(1895,1080963976731164735),(1896,1384608),(1897,12081004704),(1898,8191106557836413485191),(1899,5801308935653081399160779732934670),(1900,9261355500028149792934),(1901,12550668445),(1902,130853964660878),(1903,9335151511560124850348),(1904,549710667370013839713662861458),(1905,139100771729578),(1906,80274080784518),(1907,93469830946951),(1908,130853696102535),(1909,122607358894215),(1910,284753715345052500817749450778),(1911,1004403334030082186),(1912,9335178530960275210428),(1913,1080992019110371495),(1914,1121530463741853863),(1915,76171514204273412018700455),(1916,100617260769451),(1917,130307094585510),(1918,64987400652649226709352582),(1919,71939609500598788966129830),(1920,16980074672),(1921,1121528814205984944),(1922,7490215850328657715346),(1923,74962293209714411527602344),(1924,72845492303137862524829848),(1925,20273120544809029145508866894342799382),(1926,40213812376413816909377341111314006216),(1927,981871588574732318),(1928,1121527164602957993),(1929,128150749096656005726191675),(1930,8043694749126906568850),(1931,137454457438415),(1932,1441825),(1933,16913465473),(1934,9150422813659485626426),(1935,1130522268155568263),(1936,1117024664621293736),(1937,1089973376687440038),(1938,131404324593824),(1939,139104933011688),(1940,16980017320),(1941,136353804386393),(1942,117657945710681),(1943,14362542169),(1944,1089954680358510679),(1945,139104597409979),(1946,130857521455246),(1947,71939572589096242768863366),(1948,130853696282766),(1949,15973326990),(1950,134702859387048),(1951,76171514199768709255757993),(1952,71939572589096242768920710),(1953,9664340047),(1954,1071959527463837835),(1955,16779108574),(1956,76171551007673069249708125),(1957,12483256435),(1958,2596440614249772037900951835901974),(1959,119861331779735),(1960,127557711364185),(1961,124806650757287),(1962,12147990681),(1963,11342651537),(1964,139104194642107),(1965,128106460790951),(1966,16980025520),(1967,1089997561647743031),(1968,1135020365459718225),(1969,927827294809628700),(1970,2474753588802381239464814877065248),(1971,1071987015925760166),(1972,103916131229846),(1973,14631010397),(1974,85772108693537),(1975,1071958977708130470),(1976,2474753588802381239462615853809696),(1977,8781487945385004818567),(1978,711654509138894875),(1979,1071953478740492427),(1980,4827783005190447963240506927964294),(1981,1121530463741468839),(1982,981863889845329936),(1983,255042247670913658701652164630),(1984,6862891406993494630427),(1985,7896044219949998620695),(1986,139105067213032),(1987,12987052815129657344025),(1988,16980025504),(1989,1094502817254269129),(1990,767558490878627124790486679583),(1991,103365905473681),(1992,1139544311555645621),(1993,1071960626774229158),(1994,63145469824496819153502619094271623200),(1995,21270122678717397669899915981626794013),(1996,126449676312647),(1997,827013463535968947225359933454),(1998,12617777297),(1999,100949106390486919353589774),(2000,1067480120246591661),(2001,1071953479679983751),(2002,75566645443549337002287274),(2003,9224218816401206624403),(2004,74962256325246109491708046),(2005,1842038771873669164),(2006,86443767442528698257104922),(2007,106390084321064235808587793),(2008,1071970522580205707),(2009,71939609680763667063554191),(2010,36573105438660073663946796),(2011,963856090553622614),(2012,8781582526474334847111),(2013,8080624277619236724887),(2014,71939277607841844432060555),(2015,14351832618768288333830),(2016,136905574195431),(2017,7895909072372517560347),(2018,623997044324505297013454536875),(2019,137454927175887),(2020,75566829861467523177136274),(2021,19549324031671655445280115771071029058081143390225),(2022,1035927981732978822),(2023,61148828598326733016084069864866234416),(2024,8781690612866063106217),(2025,1855545175058276384),(2026,2535603293493525574002746828496913),(2027,14351814604369510416394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2012356,get4 s2012356 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2012356 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c0c985b719d5 0x2b2206cc7bd0bd2 0x333c65d41cf8636 0x1af2227c6790f22) (w 0x2d12210c4270842 0xc840b7816b004a 0x5ae0158dd8804b 0x1de2401cadf1989)) (q (w 0x1d645bb4b458b72 0x1c2c3c74b77808e 0x35342484cc58eba 0x89c1e14d4d93ba) (w 0x35065388d409fb3 0x11c3ad85b90fb5 0x2c7c23183ce9fb7 0x62c7df4fdd8d76))) (q (q (w 0x3f5e0938fd69f7f 0x184a7efc5610c0d 0x8c40694fe19026 0x3f8e07d830681a7) (w 0x3f727f2c92912ad 0x64c63c4fdd8a1a 0x64c53a87550b6e 0x159a53ac755008e)) (q (w 0x12ea2b3c3c7110a 0x4545f744bb8972 0xcfc69c8c4a910b 0x3bda625c24f1c36) (w 0x3bba7f3cef5063e 0x9f473e4eef9a72 0x1c844d24fe99a72 0x3fb6099800c9fd7)))) (q (q (q (w 0x2ad479384231a75 0x199421187489a77 0x87a7f7cd0d0e2a 0x914791421f85ee) (w 0x8e4012833c9fe3 0x1be44a740258636 0x2c344db4ff39296 0x3fde3a989ac9feb)) (q (w 0x3fe6392872b139d 0x2c92477c8ef05e1 0x13443694ffb84ee 0x3ffe1268eee9ffb) (w 0x182c2aa849f1331 0x1d4c63c50018c12 0x400e05982b498f3 0x225c4048a911f29))) (q (q (w 0x8fc15a4f9593be 0x23ba802c2b9010e 0x17e448840e381c6 0x401e2fc899291df) (w 0x30460978c1110a1 0x303c30485231851 0x148464c45238f3a 0x1e82290c5230a36)) (q (w 0x12ac4e645238b06 0x16dc3a9877a8b07 0x32663a889c29853 0x402649c85fb1285) (w 0x402e1e786610e95 0x403674985c52011 0x403e14d82951e05 0x40464cd85f91369))))) (q (q (q (q (w 0xf4c2a9849b17b9 0x404e05982b687a7 0x273a80ac12f12e1 0x155448d501789a2) (w 0x35c2800d0010c12 0x35c280cc94d1ec6 0x40642e289d31ec2 0x2df448a4d71a002)) (q (w 0x251c2e289c696fb 0x3cfe16d8f3ea003 0x2b2480cce571bc5 0x40762138048a037) (w 0x271a80fc5551389 0x5fc5e250219fee 0x12ac2aa89ca978b 0x1eb2811c60b0c12))) (q (q (w 0x2af2812c5c505da 0x196431d4abd8f66 0x1ccc397896ea04f 0x40ae24f898ea053) (w 0x40b6304860d0b6e 0x1434817c4230aed 0x3252818c7490e8e 0x4944904c958b6e)) (q (w 0x30ea819c5191252 0x16e45e14c3b8e16 0x14742c850359202 0x1d5c4e1451d911e) (w 0x40e618980e2a06f 0x281450f851d191d 0x14743ce85208a3b 0x14862dc8bc48a3b)))) (q (q (q (w 0x323c44085850a4d 0x16b22c2ca1f140a 0x12744c945ad81f6 0x1e442cb8378978b) (w 0x300c40645978f66 0x346631f8d189807 0x2fea66dc06f19b5 0x44a81dcdf510ce)) (q (w 0x37d2075c0eb0a2e 0x24426c2c49d1b0a 0x259281ec91d0b6e 0xfe42a34f0f9e1e) (w 0x410624f88a4a07f 0x410e2e185bf10b9 0x14760c9875b0a39 0x41160c9875b191d))) (q (q (w 0x3ff63d2879f1ff9 0x26d2823c2df1835 0x92c79150498eaa 0x413613186b8a097) (w 0x413e49d87271299 0x37a2828c6510e95 0x11343395053901e 0x148a339c7770ef6)) (q (w 0x21ec2c545238b12 0x16264518897096a 0x148e2c485230c11 0x1f6c56f84470b25) (w 0x26b22c4c5b5183a 0x240db458ba06e 0x1ecc5215037800e 0x415e32e874aa0ab)))))) (q (q (q (q (q (w 0x77a82cc04902e9 0x41221d5c10d0756 0xbdc45550498eb6 0xd040998fc8a0b7) (w 0x34843a4505d8f66 0x1cb41738c1a9a43 0x17e43008958a0bf 0x25542fd898ea0c3)) (q (w 0x1ed47d95061a0c2 0x25442fd896c9f67 0x41963d98b22a0c7 0x1ecc38c831f1739) (w 0x3fe47f589a6a0cf 0x3f7e24d8fde9fd7 0x324e2c98c930b21 0x25c27fcc2fb06f1))) (q (q (w 0x1cc44b550698e66 0x1d1a4b5d029133e 0x1cac4dd50298cb2 0x256a589cb13133e) (w 0x281a835c9630e46 0x2c92836c5530936 0x26b2837c6b90536 0x1bb2838c9c70b6e)) (q (w 0x3f8e3d986eb1fc6 0x1d1a839c0f906f1 0x1b7c3a350758e1e 0x41e614d86b8a0ef) (w 0x25ba83dc26b0519 0x25d283ec72d0e52 0x270a7afd07d1ebe 0xe9c458507f9e96)))) (q (q (q (w 0x42063e089c49163 0x251a841c7bd138d 0x1cb44b85085850e 0x329e1168ca6a10f) (w 0x3f2e4878fcb1351 0x271c4e08be71389 0x1f0c3e087bd2113 0x270450789c4a117)) (q (w 0x89c5294a0f936e 0x16e45268de894a7 0x26cc393896ca11b 0x424610a8914a11f) (w 0x424e10782151209 0x425611d83a31d8d 0x1bb284bc7c12111 0x42663d9831b0646))) (q (q (w 0x260a84dc21b1229 0x1ef44e6509d8eaa 0x1f9c4b2509f8f86 0x428635489c08fcf) (w 0x428e4bc872713a5 0x22aa852d01f1341 0x30fa670c14119c2 0x37ac48350a78462)) (q (w 0x8c45094deba126 0x42a639489b69427 0x417a855c5f71355 0x412452e505f8eb2) (w 0x41261078bfe94bb 0x42b63ac875513a1 0x262c857c751130d 0x1c9c7b250b1a15a))))) (q (q (q (q (w 0x259c3938988a167 0x42de11683c0a16b 0x3fb285cc7b51e7d 0x25f263ac34118ea) (w 0x8c41e14fc39f86 0x42f61078946a177 0x40d285fc7c31381 0x1c4c7635035841e)) (q (w 0x430e3d9823b2183 0x32d61e18cb5077d 0x2af61bc8abd036d 0x35861e183a51ac1) (w 0x1e3a862c2d50779 0x1d6c4c350c7a062 0x1d644d850c98eae 0x272a3acd0c912fe))) (q (q (w 0x3112864c9730e4e 0x148a68dc7b51a36 0x155c09085850aae 0x16162558a068a47) (w 0x247a865c20b077d 0x24e2866c213041e 0x433686689210432 0x26e2867c7352111)) (q (w 0x15944cc50d187b2 0xbdc1a050d3924e 0x435e2b28988a1ab 0x127c48d85651205) (w 0x4366304860b21a6 0x436e49b856513a5 0x263286bd0d71249 0x17dc74c4ebb9d76)))) (q (q (q (w 0x3edc4d450dd9e56 0x2f227dbceb30bee 0x253286fc9271cb2 0x17144cd50e18b8a) (w 0x16dc7b050e3927e 0x2562872c60d0c12 0x1372873c9570bee 0x17144a450e98006)) (q (w 0x16dc86d50eb939a 0x155c4d450eda1b2 0x43844e950ef926e 0x439687690e4a1c3) (w 0xf0a876cf090d75 0x43ce16c90f1845e 0x98c1358cfd1b45 0x8dc85c50f58472))) (q (q (w 0x43de24e89e2a173 0x43e6304860b21a6 0x43ee10a821d1241 0x43ec48382131205) (w 0x43f686690f321f7 0x43fe4ce872f1355 0x2702880c2f70479 0x8644a45103893a)) (q (w 0x145479151059262 0x263c7768996a20f 0x26c24cbc98d127e 0x250c4da89af05da) (w 0xf7c3bd42ed9366 0x3eb2776c9a9134e 0x5f407f83411012 0x16dc5e18bee9f5b))))))) (q (q (q (q (q (q (w 0x323c53c8c8a9787 0x2882645c12111f6 0x288647d8b1714f2 0x322a884c22f187d) (w 0x442e0908a210f62 0x2572856d0ad215d 0x8bc5d950af8426 0x2882887c23d221b)) (q (w 0x263a888ca07092e 0x33225e1c97b1786 0x2f645285113845e 0x15da528c70b198a) (w 0x3c9c55a8dbd0cc2 0x28142d88c8a8cc3 0x15ea5ecc5570426 0x8ec4584c8b89fe))) (q (q (w 0x326664c89c69163 0x198284ed09d138d 0x127450346618eba 0x26d474c902ca22b) (w 0x40b686c90e5207a 0x2f0e4cd90d31785 0x1d2a88bccd10775 0x41e41de51198c62)) (q (w 0x26d283cc7b105aa 0x1aea88dc98b0326 0x32941df511d88b6 0x447e39189c4994b) (w 0x1ba4890cd7d0a91 0x175a891cc0907de 0x1c8c4db512588be 0xd02894c9c5224f)))) (q (q (q (w 0x1c8c4dd512b8602 0x44be4e2912d8e42 0x26244e980511299 0x42b41ef8ea4a263) (w 0x269c79589a3133e 0x127487143df9352 0x4482856c6090c1a 0x27dc4a2512187de)) (q (w 0x3eec5334ff39fe6 0x28447908c6b19f2 0x19a41f78d3d1afa 0x33e611c904a9423) (w 0x2aee69a8abb0779 0x27da7ddc1b30019 0x246c50689171d6a 0x412e11c8e3c9d6b))) (q (q (w 0x3302899c05910a5 0x44d61f78c6b0a12 0x431289bc3ef0a91 0x27ec59550c5874e) (w 0x366e6cd8ec69657 0x1c2c55a8f4f0dd5 0x1d6c4c751398eba 0x321c2a5513b92f6)) (q (w 0x19045954c878a8a 0x2dbe1d18b6ea27b 0x2c92751cea312fd 0x8dc16d913f8caa) (w 0x3c1c22d8a7ea283 0x450e1f7868f14ce 0x236c25184a71915 0x27ec7b88a051d4a))))) (q (q (q (q (w 0x3622645c6410e46 0x14dc5db4d899eaa 0x3d5411e4bb78062 0x429c48a4f71a126) (w 0x445e1169116a127 0x24f48a2c17f12fd 0x4ce0998bcca28f 0x3c8a5e6c5551341)) (q (w 0x99467051499dee 0x5042a2834309c2 0x2534107913084cb 0x2ffc5f78942a297) (w 0x453e8758a04a29b 0x42b64fd8897215a 0xe3c1c890f50479 0x18e287ac3bf0786))) (q (q (w 0x8f28a8c24b04d6 0x3f2c4c651539c4a 0x3f2e4fd88971ae2 0x281c75a84ab21d5) (w 0x44bc4fd88db140a 0x25047ea89a8a2ab 0x45542aa890f1346 0x369a8abc735225e)) (q (w 0x244c4cf86f90aaa 0x26ee4df89bb128a 0x328acc393216d 0x35841df413d827a) (w 0x26826b0c2230622 0x24ba8adc9b70e5e 0x155c4d1515d843a 0x12ac4a4515f9262)))) (q (q (q (w 0x65c54f5161920a 0x25143978940953f 0x24942ab897ca2c7 0x27343978584a2cb) (w 0x459e48e89a9137e 0x45a648f85571281 0x281450385c522c1 0x281c2c1891ca2d7)) (q (w 0x2646b24583a2d6 0x1d8c0d68b8ea2d7 0x45be2728cb2a2db 0x25a575c3a515d5) (w 0x9b43e5409788b2 0x8601080c288b3 0x2a8a061c32501d5 0x1d8c51c40eb8bee))) (q (q (w 0x1f2e0a68340864b 0xd7a51cc3292065 0x11c1b0435f808e 0xd8e023836286c3) (w 0xeda1aec04706b9 0x11c47043b7808e 0x2a8e3008dd091c3 0xcc251fc695147d)) (q (w 0x1d9469843318e5a 0x37463b18e3e9a63 0x2d122f8c5f11f3d 0x1a5c8094b458bc6) (w 0x3e7e3da8ffe9c7f 0x346a7ffc76b2019 0x17a48244d1b8cb2 0x22c65f388b0a01b)))))) (q (q (q (q (q (w 0x45aa5d6c2211759 0x11c36150138bf6 0x381e34b8e068d87 0x3492570c72b15c1) (w 0x1d9c5164d25876a 0x3e363998f8c945b 0x3a12736c2391cd9 0x1eec67a4e858e5a)) (q (w 0x304e2f38c1299eb 0x312a5b2c7bd16c9 0x1efc3524c4b8d2a 0x3ebe2f18fae8d4b) (w 0x3f7a777c7b51ddd 0x1ccc6334fdf8f82 0x40ce5f3904a98cf 0x12da6d9c7551b65))) (q (q (w 0x1c9c4fe44b7843a 0x1c663b0871893fb 0x3b5a363c6010d8d 0x17cc5144ed7808e) (w 0x36163448d849453 0x29f2608c3b51821 0x178c81a4a7d8be6 0x41262fe9134a06b)) (q (w 0x1a6a613c047184d 0x1f044fa469b8f56 0x17a62f48cea93eb 0x361a675c72b1e15) (w 0x17ac7cd4d878f86 0x14610780509e17 0x148264ac7bd1929 0x179481145218bc6)))) (q (q (q (w 0x21fe2f1887e9f37 0x43b2811c5e32119 0x17f4890504b8d1e 0x33563b08cd4a11b) (w 0x3cfa7a0c2371e81 0x17cc69f4f3f97ce 0x17962f28d708be7 0x3e5207fc04701fd)) (q (w 0x1d5c6494d3f8f7a 0x28462fe8a109927 0x292253ac5e314e9 0x35c61138a498bfe) (w 0x2a8a44fc223113d 0xed47c64aa38d2e 0x3a160238e849f1b 0x304a5c7c763171d))) (q (q (w 0x1a1c3524c138f82 0x179e2f38fde8d4b 0x30a21dac3b518cd 0x1a5c3634c298f7a) (w 0x28a63998a288d8f 0x3042633c7c31b09 0x1ccc53e4c118e66 0x1a6e3cf869a94fb)) (q (w 0x32522f5c5eb19d5 0x83c29045e38bc6 0x325610790228a43 0x448a1d6c3ad089d) (w 0x178469f444f8bfa 0x17b62f68c928bc3 0x38d253ac7bd14e9 0xf2c2604c9380d2))))) (q (q (q (q (w 0x33ae2558eb48983 0x13c428383cd19f5 0x12ac48a4cfb964e 0x36161bf83be9a7f) (w 0x38d648885b91209 0x243c4888e6b1235 0x12ac7be49199232 0x28145038a1d22c2)) (q (w 0x36ee0c48dba9cd7 0x361a3acc7591cd5 0x8744924e6b8c82 0xf645bf4eb59216) (w 0x243c489890d20da 0x22045028a070896 0x127c4c94b7f943e 0x198630b86609efb))) (q (q (w 0xd7a7cac189128d 0xc0c7824fdf8fba 0x408e37a85a90b4a 0x17c2876c12117fd) (w 0x3c744be512190da 0x448e1ec89aa9e3b 0x26f289ac4a10be1 0x264c77685f11376)) (q (w 0x225c44c88691522 0x3acc64c8b7d0c16 0x54c11880b71926 0xabc0438cd703ea) (w 0xe4c1b283670d2e 0xcfc1a187b705fe 0x82c1228ed91e46 0xb1c1de837f0472)))) (q (q (q (w 0x92c76c8f469377 0x8e416383bd1376 0x1a944f489f68497 0x26ee19d83748d4b) (w 0x326c19e83710411 0x27a614f827b0542 0xadc3d8889306f5 0x8040f789ba9127)) (q (w 0x2d247388893049a 0x82c8aa882b13d2 0x88c1148ff51932 0x32449c2271e56) (w 0x224c1de49bb85fe 0x27a616088bc9127 0x2444c68555132d 0x45448c8b7d03ce))) (q (q (w 0x1b41a080650f8e 0x1ec40bb81b7206e 0x3be45a4837706ea 0x257475982cd13d2) (w 0x25f441e8986836f 0x25740db893d12fe 0x455c75989c5008e 0x3fd464c820b138a)) (q (w 0x1b9c1a041b7859a 0x22f477c8b49067e 0x24ac51289ae83cf 0x459c4318897207a) (w 0x260c02389fb140a 0x3fd464c8feb03ce 0xb340db822d1e56 0x224c1de820b0582)))))))) (q (q (q (q (q (q (q (w 0x9ec71c41b78496 0x11c4c18e2d053e 0x3264105823322ae 0x22f41bc41e79fea) (w 0x11c4c18767034a 0x257c88589308dcf 0x125c5be8ceb1346 0x281450388db0b62)) (q (w 0x79c11186e713f6 0x32641058feb1e56 0x79e16682c11fea 0xcf413d81b10279) (w 0x22f44f98b1b06f2 0x1d9c1de82c1047a 0x11c8ab413d9306 0x82c0f38bf1027a))) (q (q (w 0x6dc7fa8c990496 0x4f64e283bd059a 0x6de12786950cd1 0x4f61258619027a) (w 0x26144c08e6b1215 0x25f20f3c0470f56 0x11c0f386e78aaa 0x26e43458994907b)) (q (w 0x8b4796489393b2 0x82c5be8fcb140e 0x26360be8bc89233 0x261448590251279) (w 0x455c023898b130e 0x3cac7fa8c991bc6 0x89c11489c5132f 0x262a4ecc20b0446)))) (q (q (q (w 0x1be45a08937131a 0x32647f98ea51386 0x236c79583df229e 0x27ec4db8a1f101e) (w 0x32647fa8feb1056 0xf7c118915687bf 0x3fd464c820b1056 0x27144ec8de319a2)) (q (w 0x263628a8ed887bf 0xf7c12786950f6e 0x2b2409ec13d0496 0xac40fa80848497) (w 0x1a446f182451622 0x201c4e340858772 0x54c07a81ed1e92 0x1aec19e866b022a))) (q (q (w 0x2844ae836506d6 0x3b641588087018a 0x378c1228b111932 0x1a44042842f0466) (w 0xee41bf813d0416 0x216125838f0726 0xd9419e8ee91fd9 0x378c12282b11a72)) (q (w 0x4f404283b90d22 0x2cd458540858496 0xcf6585829b0143 0x2145ab86910772) (w 0x26321efc13d0496 0x3dba403ca37049e 0xe944c6c23d048a 0xee434883df0742))))) (q (q (q (q (w 0x4f41258085100e 0x4f62108048810b 0xf0a125cb570679 0xf7e042833d9d86) (w 0xefc4e28f6d132d 0xefa210c2cd058e 0x20f48ab480795e6 0x37ac7fa89c52162)) (q (w 0xefc1d780250272 0xb3416088070842 0xb1c65283c30572 0x2141ef83c30582) (w 0xf7e30c81b6804b 0x9604286290049 0x2e9472289f319f9 0x21660283010eca))) (q (q (w 0x2bc47598ff51409 0xbdc19f82a715ae 0xb340f38a2b11be 0xae401280851e56) (w 0x26bc108895e8843 0x190448a89851262 0x256c8888918932f 0x203c39d8997133e)) (q (w 0x27ec50f86f711b6 0x42c5788ff5064e 0xa9c08a815315ae 0xbdc19f8341049a) (w 0x79c210822311be 0x21416682b90416 0x42e7958a2b004a 0x1a1c02387550b09)))) (q (q (q (w 0x272c4de89891236 0x82c795810b13a6 0x28ac0128085059a 0x25247d6895e8217) (w 0x2452193c9cd130a 0x24664db858596d2 0x3fd44fd88bf064e 0xa9c56b8af11d66)) (q (w 0x20f446f82f7067e 0x28ac16682b90416 0x8b41138025010a 0xbdc7d643278216) (w 0x43844a68963008e 0xc9c4e98989047a 0x82c0858227045a 0x9404282c1058e))) (q (q (w 0x93c372833e8217 0xb1c0858f47036e 0x44f2085c3b9004a 0x8bc4a243278d0e) (w 0x265e5038c1f141a 0x1774870822f1235 0x42c1de49d9940a 0x94042882a93d3)) (q (w 0x125c34b8a2093ef 0x24e450390ad0242 0x250259acc1f123e 0x160a59acb35183e) (w 0x2cd61058b350452 0x243c483910b1205 0x17745bf903d092e 0x225c5028a0710c6)))))) (q (q (q (q (q (w 0x8bc11181d913f6 0x3a9464586ff166a 0x1bfe7958a2b0416 0x88c3b18bd912bd) (w 0x307c4318949135e 0x82c4e689a31262 0x82c4cb89be966b 0x265c37f89d8932f)) (q (w 0x82c3608f2b166a 0x27dc51589fb112e 0x947fa8085213a 0x82c2c146ff93d2) (w 0x25047ea890e93b3 0x15544d449e98aaa 0x82c4ec89e9166b 0x160a4ecc22d0462))) (q (q (w 0x82c4ec89a30aaa 0x20ac4e2822d0462 0x42745158ff50dfe 0x42c6258025010a) (w 0x42c21083c28217 0x10848708a048843 0x27dc0128085213a 0x42c7588f2b1456)) (q (w 0x160e16683c28843 0x10840858eb11eda 0x1bfe1d28a868843 0x34e473049d9847a) (w 0x201c12786950782 0x371c1e59058900f 0x39ec3788ad709de 0xbdc190813315da)))) (q (q (q (w 0xb3416383bf0646 0xb1c160823d0786 0x3fd430b84210786 0x94042810b100e) (w 0x42e3488c04810b 0x1a44167824b1591 0x2841338fe88497 0x312a210c691164a)) (q (w 0xe9421049e9859e 0x42c1678ac90496 0x96012808513d2 0x216312801d07c1) (w 0xf5412680a91c2d 0x5343e582ff0686 0xd0c1798ae28217 0x921eac8c10682))) (q (q (w 0x295c1ba410b8216 0x53c6bf833f053e 0xb341dc8233117a 0x3b921f0c8c1058e) (w 0xd9412282af1dce 0xe3c33182ff117a 0xf841de83930466 0xcf4460810b004a)) (q (w 0xcf61e88c9c8217 0xd0c17988c115c5 0x9408588ab0282 0x16144f089968217) (w 0x44bc7fa89fb117e 0x20ac16689c1213a 0x321f0c10b0572 0x1aa44c984971f7a))))) (q (q (q (q (w 0x27042c2c6411c9a 0x35fc15289150ed2 0x14544db87b7029e 0xf841df8aed0636) (w 0x237c41589fb117e 0xae4897909d1fea 0x2714012810b059a 0x3ec6588626829f)) (q (w 0x3c8c186823f0676 0xe944a3430d8636 0xf864c1823d17fe 0xf845ff83a1128d) (w 0x534122895d1306 0xc341a0833f022a 0x22b43f284b50c82 0x27047fa882b11f6))) (q (q (w 0x2714897909d136e 0x42c1e183bd0416 0x161448a430d804a 0x27ec45f89b71382) (w 0x3fd446f882b0266 0xb3415c912f213a 0x1edc3b482a5049a 0x53c0a08343054e)) (q (w 0xf860858025061a 0x8f44b18f552295 0xb7c1528d7107c2 0x53c0a088ab0686) (w 0x9418682c70582 0x42c415414f8216 0xf86255903c861b 0x4540a6821112c9)))) (q (q (q (w 0x24741a089b5126e 0xb3417b8b9320b6 0x16164c5861711be 0x89c16f8f9712c9) (w 0x436c64546259156 0x189610586250cc7 0x18944a7822d0cc5 0xf0c1de820b06fe)) (q (w 0x12d4360898b0b0a 0x16167fa909d0fca 0x4540a6821112b9 0x24541a089ad125e) (w 0xb3417b8b9320b6 0x8464c1861711be 0x18961058565183d 0x22ac67f82df00a1))) (q (q (w 0x27ec44b8625125e 0x24542b285dc8c4b 0x251c116822f125e 0x8441e1820b0c4a) (w 0x12d444b85851306 0x9418687e513f6 0x53c085909d1fea 0x2df2012d127136e)) (q (w 0x944e0414f8d2e 0x84616f86f0804b 0x1de2012c0251389 0x211452c835f18f6) (w 0x161611c8ff0861b 0xe94312c2c10779 0x80c63781bc8cc7 0x42341338a108f97))))))) (q (q (q (q (q (q (w 0x21163498d3d16aa 0x6dc34a91511895 0x16924cbc0250c32 0xd7a4fbc4e50ec6) (w 0x152a508c38902fa 0xb1c3344a578c66 0x93c19f8c4b0dca 0x31741e746e58d2a)) (q (w 0x2b5e1638c4a950f 0x947a386e5132d 0x1b9625a8884804b 0x92a442c17f128d) (w 0x1082125c0250216 0x42c12582cf0cc6 0x941678c4b004a 0x33541518b1a804b))) (q (q (w 0x3d647808761072a 0xaac19f410b804a 0x42c6028301115e 0x42e01283951592) (w 0x92e023883d1311 0x1d64503814f15a9 0x8f415c8f5c829f 0x89c795814f0496)) (q (w 0x3444515820b0452 0x41fc7fa8025050e 0xf0a210c10b0b0a 0x20f67c4875991be) (w 0x1f32210c0250842 0x242c15d82bd06a2 0x26244c28981124a 0x92e02383b70496)))) (q (q (q (w 0xabc00684c516b5 0x7bc0fa81490a4e 0x91443d8343022a 0x2bc411e8897058e) (w 0x2df4503860d1342 0x3cac12582290416 0xca41058229044e 0x34440f18a2b0216)) (q (w 0x1a5c6408ff50eba 0x108430b821f1c26 0x3c941df424b804a 0x942108e130496) (w 0xa9c5878ec68497 0x42c41542bb8f62 0x240c0908a20876f 0x125c5be890f120e))) (q (q (w 0x287c5278a070bba 0x10867958a2b1fea 0x281c090911116f9 0x10844d1895f1262) (w 0x8cc1d483bd0576 0x34442c28f2b047a 0x3fd483f83b7004a 0x42c515824b0416)) (q (w 0x265e16683bc8843 0x8f42108a218746 0x42c0128d110b0a 0x41fc7fa814e8843) (w 0x2bb608580251456 0x2d062aa8fcf133d 0x410c5adc0890fa5 0x3e6c0f5812d0252))))) (q (q (q (q (w 0x246c2a9817d201a 0x269c4c4894d12c6 0x15545a089a296d3 0xe8c1de82b916d2) (w 0x8c41168aed047a 0x203c105824b0842 0x1ebc3ec8a1f149e 0x28ac7fa907f076e)) (q (w 0x42c0128d110b0a 0x272c2aa89a28497 0xf6424e8bdc876f 0x2b8c1a144219326) (w 0x108408a8aed9a22 0x82c51589a1136e 0x10864e08617043e 0x1082373c6e71311))) (q (q (w 0x92c7098697214a 0x161411e424b804a 0x2d065448ed28843 0x92e012824b1079) (w 0x79e15c82cd03cd 0x9402389890236 0x26ca5b4c10b0b0a 0x1a5c4a68ad50b72)) (q (w 0x127448d8999045e 0x82c5028a070bba 0x24525bfca1f149e 0xb3450f8a4f0bba) (w 0x2da48978f291eba 0x94105810b0b0a 0x47408b8b5a96d3 0x16cc5f785ef10ba)))) (q (q (q (w 0x8b44d7895f1262 0x53c56a84a90446 0x3d7416682bb122e 0x203c688823d0746) (w 0x28145038a1f0896 0x41fc5b48985008e 0x3fd4085912f0b0a 0x26420a7c20b004a)) (q (w 0x1dac5bf91151916 0x1a5c41586c11fea 0x42c105814f1c26 0x8a481142bb804a) (w 0x18245be85b1045e 0x238c527820b0c1a 0xc9432086f70e76 0x271457889b709ca))) (q (q (w 0x92c30b810b0576 0x53c70986970eba 0x20f44e09129004a 0x89c497414f804a) (w 0xf4411f8afe8577 0x24bc0a085490686 0x22b42b2854d15ff 0x3b1a5adc04711f6)) (q (w 0x3f6c1d189ab0ebe 0x28344a2884f047a 0x8b445585451a22 0x2d6c4f081410462) (w 0x53c2a68ff51306 0x41fc2c2912f0416 0x271408580250496 0x8b41328f2896b7)))))) (q (q (q (q (q (w 0x2bfa5b4c92504cb 0x2da402388fb115a 0x2bfe012854d0aca 0x9962a6826513c1) (w 0x106c46f826f0479 0xcec1fc8d111f16 0x383c0758a6d0a8a 0x2712137c21f09ca)) (q (w 0x9bc88f8af115fe 0x384c10f869704ca 0x185c7fa810b16b6 0x53c2a680250496) (w 0x53e01289c1107a 0x251210fc23f169d 0x1082125c95b17fe 0x1a446fb8f5d1c26))) (q (q (w 0x94085814f059e 0x18642c281b68217 0x42c34a8e131eb2 0x3d74791414f804a) (w 0x384c7ac82cf049e 0x94085814f0d1a 0xcfc14f8376804b 0x6ec102410b917a)) (q (w 0x6ee1228d38829f 0x9962db8c8d1851 0x9be4bd9045131d 0x16ac26285b11881) (w 0x1a5c24a441b8b5e 0x22f627086ee8843 0x2eba066c0450199 0x2a451a4aff8eca)))) (q (q (q (w 0x2da60378d4496b7 0x6ea5bfc68f0929 0x91415841bb8596 0x2ebe37c8cde9727) (w 0x2f264c0868b12f5 0x2f665608ac5087d 0x31064db868b1325 0x1f1a62ed02b1221)) (q (w 0x1bd2637c06d00ca 0xef2640c0f701f2 0x1a5c5a74c8d86ce 0x39541e74c938166) (w 0x22f638888bc993b 0x2a1646f8a850479 0x33ba652c43b0b49 0x32658c3cd08b6))) (q (q (w 0x32945ed4cd59aee 0x24fc508897a97b7 0x47c4974a1192aa 0x28e651c8fe4994b) (w 0x33ae0b3810510b9 0x3a9a677c05f00fd 0x2ca41be40018002 0x35160a28d6299ff)) (q (w 0xea6b1c13716c5 0xee0b181650206 0x3722198c23f0661 0x110424a4d7784f6) (w 0x37de0a58ddc9b8f 0x25c270bc4150a81 0x1c9c4e24e2d8e4e 0x413c1c490a29c73))))) (q (q (q (q (w 0x398634489c09c9b 0x1522735cf670d75 0x2412016c02d0052 0x1eec4e54e718122) (w 0x21c6d84e7b8f72 0x2c5c04889109d4f 0x29c41378a71208a 0x29c40c9859084df)) (q (w 0x3b66048891c9d87 0x3b9e4cc87231321 0x3bb65f788891d85 0x28d42a4802d07f1) (w 0x88c2ed4f25829a 0x13048924f8b8eba 0x286436c87489f2f 0xb3c35d4f9b9906))) (q (q (w 0x3ef65758be11f5b 0x1d743d88f8b0bb6 0x37de3d98df69f97 0x141c5d68b310a89) (w 0x3f2c22f85d70982 0x176c3d98f8b1bee 0x131450c4f8b8eba 0x16c45e18eed1906)) (q (w 0x9250cca71131e 0x15144b486d90e92 0x1ef450c8115023e 0x1d3c3d98955124e) (w 0x1ec45fa8f8b0eca 0x31c250cca710eba 0x12d44ae89150326 0x29c402390d91146)))) (q (q (q (w 0x1ecc7cd4bc3935a 0x3e6e3ae87b117ea 0x28647cd8f1b1785 0x176c2d8820b045a) (w 0x3ef43ae8f971f16 0x1d743d88f970bb6 0x176c884875d138e 0x2df48594a198eba)) (q (w 0x2f0e5388971138a 0x347c5c197155d 0x1ecc6a282231bee 0x29642628ec29f2f) (w 0x182c08a88970a8a 0x1ef43a787b301b2 0x26b44e0849d14e2 0x16c47cb899312ba))) (q (q (w 0x3a27cbc75d0bb6 0x3d54886823d0086 0x245409d915c81d3 0x340cb8bad0406) (w 0x82c3d98d451bee 0x24bc0748914975b 0x2eb44ae8213042a 0x1d742ed8f970416)) (q (w 0x260c3ae8a19138e 0x9ac1aa40e98eca 0x1ec45fa8fdd15d6 0x88c28685d708be) (w 0x8f250cc75d0bb6 0x2eb61888aeba1e6 0x945face2d1389 0x9927cbca711bef))))))))) (q (q (q (q (q (q (q (q (w 0xefc3a3837f0dee 0x319c31f8f9714e2 0x1d3c50282230f66 0x3e6e53889c1008e) (w 0x26b47cd82b90785 0x3e6e73082230a9a 0x2eb65be910d1759 0x87448a910d15d5)) (q (w 0x3e5c2b88311125e 0x225c4fd87b31f36 0x181c3a780471cc2 0x271c538854d175a) (w 0x16c450c909f1326 0x2866074875d0bb6 0x1ec4575c2cf1fb9 0x14343ae85d708be))) (q (q (w 0x24451d4bad81d2 0xb3411780d09f37 0x17bc6388087122a 0x12d44ae89ad0326) (w 0x15342d886091146 0x3e5a068ca71008e 0x84c47a892f0ae2 0x16c4068895d1382)) (q (w 0x11c2a6874f0f66 0x28645d6909f1326 0x176c2eb845f08ca 0x346074850d0eba) (w 0x260a074c14b1bfd 0x17d2068c76501a2 0x411c6e745f5869e 0x1eda50cca71008e)))) (q (q (q (w 0xf2c2eb4bad8d22 0x1c3c6264dcf8792 0x35866b085da9f7b 0x29c424f8a4d18e1) (w 0x17bc2378c54949b 0x307445284b515be 0x3f2e53880470fca 0x4492473c45f11cd)) (q (w 0x25727e7cc8317da 0x136c7614fd59ac2 0x2b7c09384090aba 0x411445288630b12) (w 0x64c0238727183a 0x27a44b44fdd94e2 0x1b0428c89991fba 0x3f762d8835914ba))) (q (q (w 0x3f9666891131211 0x3f927f4d1091235 0x3f2c7f4872713d2 0x11c2d88fdd149a) (w 0x64c2ed835914ba 0x18a24f4c68d2282 0x27a64f48fcb8416 0x2b7c0128a311839)) (q (w 0x13145cb8ec30f6a 0x175c62d845f08c6 0x16c44f4861713fe 0xd6452e804701a2) (w 0x24524f4ca711b9e 0x1a444734b9785ba 0x16c44c98a4d172e 0x43ea5cbc193008e))))) (q (q (q (q (w 0xb6c16a82dd1ee2 0x185c4ff85d711ce 0x27fc2eb8b970d22 0x3f544f48fcf0c2e) (w 0xb563de8d6101a2 0x1bbc0e786630479 0x239c2eb85070a26 0x176c6209141059e)) (q (w 0x3cc81f4b978d0a 0x3445cb4d618012 0x2e5c16a89ac972f 0x39844c942d5938e) (w 0xfe40ea8ddc972f 0xe240c48a189bbb 0x3dc6761895c9433 0x24bc6b8813b18e5))) (q (q (w 0x27044e2849d1f0e 0x287c527886f0bfe 0x31ce53880471cf6 0x39c4148275184d) (w 0x10b41c384db10ba 0x3b0c53a855d0862 0x23d42f3819318aa 0x31cc4e089c512ba)) (q (w 0x1f7456f8a4f1326 0x14643f28c1d143e 0xd6452e80470d82 0x179e5388b971cf6) (w 0x31ce5388e7b1bed 0x8bc6fbca4d1229 0x64c4db88070416 0x2fd44e2895d0e46)))) (q (q (q (w 0x179c4c98c730bfe 0x11c06885b10bb6 0x26b416a8e7b06b2 0x201e27483068bcf) (w 0x31ce4db873112e1 0x5347928ddd0a91 0x17fc6804ddd8bfe 0x88c6228cb49a03)) (q (w 0x27ea65ac5db0622 0x39ee538804718e6 0x39ec4758d850ef5 0x32d43a48ddd0dee) (w 0x1a142ed8dcf0446 0x3442d885ff0f6e 0x32d62f3835914ba 0x20246eec84714e9))) (q (q (w 0x3c962f7895c9cf7 0x8bc4ae81931bed 0x27646fbc0470416 0x176c3a4870f1326) (w 0x32d42f385b1188a 0x2e7e5cf83c29f0f 0x37dc5cf86650e95 0x3e1c2ed8dcf1326)) (q (w 0x179c16a85b1196a 0xb564e389ad0f7a 0x32ca2f3c7231371 0x2a0c0068c1d1006) (w 0x1314659480394e2 0x26e65388591001a 0x12748648a371461 0x2b7c44b8c1d0c0e)))))) (q (q (q (q (q (w 0x9440189b914b2 0x127c303480394e2 0x287c04f8a4f1222 0x200c4c7908f001a) (w 0x5dc0cb81951596 0x946b8813b0406 0x257204fca71045a 0x14342be809f13d2)) (q (w 0x15342ed87bd1b9e 0x11c1ac8a5d05aa 0x2702401c5b101a2 0x2fd44dcc04711ea) (w 0x1ef401289931006 0xd6452e82d50a9a 0x352401ca710b62 0xb74021cf070086))) (q (q (w 0x28144d782151222 0x263c4ac908f11ea 0x94116809f1006 0x297402385b10afa) (w 0x117c6e785db0a9a 0x14342eb846508c6 0xd6456582d50f7a 0x31ca04fca7101a2)) (q (w 0x282206ac7b70d2a 0x198c758823d03b2 0x1196504823c83b3 0x1edc5d28c4703b1) (w 0x264c5d689b901aa 0x176c2a68a5d0b62 0xb5404f80d106b2 0x382c6638202813f)))) (q (q (q (w 0x3565388d710276 0x7664c7849d135d 0x8b47aa86ff1da5 0x373c2ed857d1007) (w 0x1baa4dcc2d50a1a 0x320c35b86170e86 0x25746c28a7493d3 0x181c45188990fba)) (q (w 0x29c46fb89c1093a 0x27a44c985db135a 0x276c28685d708c6 0x16c42a687b50a5a) (w 0xb5404f85ff1372 0x27e4e387bd01a2 0x251a16ac73112f1 0x2b7c4dcca710ef2))) (q (q (w 0x27a65388047183a 0x2bc40238bf513f5 0x24ba53aca7106b2 0x287c52789c5182a) (w 0x3a645024c1594e2 0x24fa623ca71211e 0x1bd2641c98f168a 0x32ce2a28e0501e6)) (q (w 0x32d61ac8af11ee1 0x2a1c0a086171965 0x43e465a84c50a8a 0x307450f8adf149e) (w 0x2e5c1ac8af1008e 0x38bc1e74cc794e2 0x296444b90f90282 0x2a1c2628bf51ee2))))) (q (q (q (q (w 0x174c663835915e2 0x16c4068809f0baa 0x16c4663912914e2 0x27c2e985d501a2) (w 0x136c0708bfe8ba7 0x331e538893f12aa 0x331c2378ed712b9 0x18242c4840909ee)) (q (w 0x293c65a85930c16 0x307450f8adf101e 0x3dd41ac8af1008e 0x3e4c3c64cc794e2) (w 0xd1436f8fa1147a 0x3a8412781b7047a 0xd163da905b0282 0x131445186e50a8d))) (q (q (w 0x29c40c98c0f0c12 0xd143298af68dbf 0x32ec1f586df21a6 0x16c44aa8ee71506) (w 0x179c4e543458bfe 0x1b961e48d508bcf 0x228a5bdcb7b12a9 0x1d6c7614d519fbe)) (q (w 0x17a487b86de9b0b 0x11c08a853f0282 0x3bb229fc1930eb6 0x34451b46df8eb6) (w 0xc1c84b8024946f 0x1a643b58e1f0746 0x1bac27486ed19a6 0x27c1ac8a370c2e)))) (q (q (q (w 0x2eaa6e7ca7101a2 0x3d1c7098c33100e 0x42541ac8b19004a 0x29c4068809f1b9e) (w 0x2a1e5438616900f 0x26b2403c6e5100d 0x11c50f888f196a 0x373e538835915e2)) (q (w 0xf026fbc0d11759 0x366c6b585d30416 0x37dc4038b190752 0x174e4d680d1013e) (w 0x1c4c5d48d950779 0x320a403c09f0ba6 0x29c40238a831802 0x89c5fa8c149803))) (q (q (w 0x2c6401283bf0416 0x2b2c57880470b62 0x174c5d480d106b2 0x251a60aca71100e) (w 0x287c407895d201a 0x2c645fa8a71008e 0x2b2c5788545022a 0x29c458c802506b2)) (q (w 0x2c645fa89e89907 0x25641078df493d3 0x225c4f48943135e 0x320c2628c0114ea) (w 0x2bc42d88b19004a 0x201c06883591596 0x32ca403ca71182a 0x88c1df49e9950e))))))) (q (q (q (q (q (q (w 0x28c48408dce94eb 0x3072543cacb1986 0x11c7b88adf1f2e 0x2a1c4d68a711632) (w 0x27a426286dd14ea 0xd645658af10b62 0x17545d4871101a2 0x174c04f88071976)) (q (w 0x945d68b188ba7 0x174e53880d10ba6 0x18b431a8f670d71 0x73c18380f30a8e) (w 0x239c2ec89ff117a 0x331a388c7b5059e 0x3443884807a19a 0x358437a471186b2))) (q (q (w 0x34438886171c0a 0x239a388c6e506b2 0x1c4428385d9059e 0x1c462e9809f0f6a) (w 0x3e245448f570479 0x201c663820b1bd6 0x201e5cb8b1917ea 0x423c24e820f1ec9)) (q (w 0x26cc4a189af12b2 0x2e5c4038a71131e 0x201e1ac804715e2 0x1b042d885190e22) (w 0x1c462e985ff013e 0x1c444f4c3a91591 0x3e7487d4a75813e 0x2c6487c8a878416)))) (q (q (q (w 0x225c5f88a8994e2 0x2bc41d4804713f6 0x29c45cb8b1906b2 0x82c1178bc29803) (w 0xd645788047077e 0x16c453a83a9172e 0x39aa388c09f0e22 0x353c11e8efb1de2)) (q (w 0x27fc30b8ad7049e 0xb3c7ae88e70bb2 0xd6406886e50f6a 0x3dd41af49ff813e) (w 0x3a9c76b4a758eb6 0xfe25e1c4b5049e 0x237c15a8033049e 0x3b5c08a80870a8e))) (q (q (w 0x1644262895d229a 0x228c44b84b514b2 0x1ed48618a8721f2 0x2c647ba835915e2) (w 0x251a1fcca710bfe 0x433487c8897061a 0x3441fc837f0f12 0x3dd41ac8af10dca)) (q (w 0x29c42d885ff1632 0x50482d8aec87f3 0x26ac5e1891095db 0x3b04645885b1146) (w 0x256486e90cd21f2 0xfe44c789b3135e 0x11c36085b115da 0x2c642ff87b50ed6))))) (q (q (q (q (w 0x29c45cb835915e2 0x1c442e9809f13fe 0x3d741d6823c87f3 0x1ed41d488a7059e) (w 0x27c2e983f901a2 0x151c1f59128914f 0x131465d895d0a7e 0x2a2444b8a591ee2)) (q (w 0x16c45438c01068a 0x1c445f885ff01a2 0xfe41d4875b1632 0xd1604f85d3114e) (w 0x385229fc22f1f39 0x23141a88c6706a6 0x1f4442f83e50c82 0x63c0c5811d0f92))) (q (q (w 0x24463881ed08fe 0x14fc25a88691222 0x84c1ff88a3112e 0x32ec344849d0c0e) (w 0x26bc4ac90dd1256 0x2c641a2898f1366 0xfe41d48bf1114e 0x16c428c85d30bfe)) (q (w 0x2ad4538809f008e 0x1e24375411d813e 0x32d46f584c51992 0x281456f820b01aa) (w 0x16c40128a31183a 0x15f43ad854d008e 0x28dc30b80d11596 0x27c08e850d0dca)))) (q (q (q (w 0x2baa1a2d08114e2 0x176422f83450f6a 0x32021a2c11d0a1a 0x1f2c10184e914ae) (w 0x25221a8c13b1c26 0x2574107893f11ea 0x2814105835106a7 0x2e5c3ad8359008e)) (q (w 0x2c640128bf514e2 0x3541a9435194e2 0x30745028adf0416 0x11c01283511462) (w 0x29c458c8b970eb6 0x17fc576880681ab 0x1b942be834501aa 0x34436085b10a32))) (q (q (w 0x474286854d013e 0x82c66490fa81ab 0x945fa8287140a 0x1d6c2a680470b62) (w 0x425c5388acb0752 0x1a6406a811d0ed6 0x2c7a1a2c0d1013e 0x27b41a287b5059e)) (q (w 0x35404f8cbb0baa 0x82c60c4345823a 0x1d6c0238bf5140a 0xd465388b19172e) (w 0x17fc6008af72251 0xd1458c8351004a 0x35465d8423082e 0x27c08e854d0b62)))))) (q (q (q (q (q (w 0x164206ac9ad14e2 0x1f747ba8a7518f6 0x29c444b8a591146 0xc360c4830c868b) (w 0xd645788897128e 0x1274882435194e2 0x29c44c986090c0e 0x16c45f38351217e)) (q (w 0x387c1bf85710a9a 0x35404f870b0a1a 0x25b21a8c0d1023a 0x185c39891390686) (w 0x3c9c32c82671356 0xe9c4d7823d11ea 0xd444c78be7212a 0x11c06885b11c3e))) (q (q (w 0x1c2c08e850d0a9a 0xd64578809f01aa 0x3542b6809f1976 0x1d6c186409f823a) (w 0x5fc69240d594e2 0x24d44a6896312ee 0xbec73a411d94e2 0xd4624f8c60861b)) (q (w 0xd4e3468237227d 0xde21a8ca7106a1 0x36fa186c37b061a 0x27c4c143e584a2) (w 0x1a54124902687f3 0xfd4128863c882f 0x1a5478845d38d2a 0x29c4881847e8bab)))) (q (q (q (w 0xd4610a83508e23 0x282418681d5077d 0x27c06889830726 0x664756409f8bb6) (w 0x66617d89e481a3 0x854526858d1ec9 0xd4653887c106a2 0x24ba2c6cd391465)) (q (w 0x1e2653889b7118a 0x3c02068c5ff01a1 0x2e947c887cb91be 0x201e04f83f91c26) (w 0xe547638d9b1a69 0xe544748ee290bf 0x23a65388bd2914f 0x3c024f2ca710c15))) (q (q (w 0xe5456449ff859a 0x28dc86187ca946f 0x201c04f83f9072a 0xfe62969054813f) (w 0xd02403c63f18fd 0x1cb44e74a579e9e 0x1c844bb4a758e4e 0x30d24baca7512ea)) (q (w 0x11b6538847708da 0x225c0f584750c15 0x164c4488a59096a 0x352a236ca7108da) (w 0x44c44b1447794e2 0x7a653881e88c17 0x14920f6ca7103d9 0x29c4306452594e2))))) (q (q (q (q (w 0x182653886088c1b 0x28920f5ca7103d5 0x29c42c94a2594e2 0x164653885908b27) (w 0x14a2303ca710c0d 0x29c4295452994e2 0x149e53885268a57 0x11f22caca710b29)) (q (w 0x29c423f447d94e2 0x29d65388b1688ff 0x1772502ca711409 0x29c45e845dd94e2) (w 0x2b2e5388bfe950f 0x30aa462ca711189 0x29c44fd4aeb94e2 0x28065388a0093f7))) (q (q (w 0x23ea3f2ca710fc9 0x29c460e48fb94e2 0x287e5388a1e95db 0x23f23d7ca710f5d) (w 0x29c461348fd94e2 0x2f0e5388c8e962f 0xf725e8ca71197d 0x29c452243dd94e2)) (q (w 0x10d65388434948b 0x281a5e9ca711b4d 0x29c43bc4a0794e2 0x2ffe5388c5e8ef3) (w 0x291a4faca7113e9 0x29c43ed4a4794e2 0x30065388ea48fb7 0x23e260aca711a49)))) (q (q (q (w 0x29c476b48f994e2 0x23b653888ec983b 0x306a613ca711b0d 0x29c47b24c1b94e2) (w 0x30d65388f129857 0x3f6a62fca7118f1 0x29c428e4c6194e2 0x162653885888a3b)) (q (w 0x43e263cca7121c9 0x29c42914c7b94e2 0x320e5388d908a47 0x417a647ca7120d9) (w 0x29c46454cb394e2 0xc9e53883269917 0x43b265aca712299 0x29c472d4cbb94e2))) (q (q (w 0x331e538902c997f 0x307a595ca711655 0x29c40124c1f94e2 0x2ebe5388bae804b) (w 0x337a132ca7104c9 0x29c488a4cc994e2 0x3496538904499bf 0x92a20dca710835)) (q (w 0x29c42c7424b94e2 0x79e53881e68b1f 0x14a2538d053143d 0x28e44a84d359102) (w 0xe4418349299252 0x28e61de831b047a 0x38a52bca570de1 0x29ec2954d4b812a)))))))) (q (q (q (q (q (q (q (w 0x361e01582529a9f 0x36464048adf0b21 0x5ae73e816b0565 0x3e026d3cf0b1341) (w 0x7b26dfc1e917de 0x10dc5334dcf8122 0x382e3b08e869bef 0x279219ec33d08fd)) (q (w 0x1d847a34e1593f2 0x157c2b1885c9c3f 0x22e62d988b89c5f 0x136a72dcb0f0e91) (w 0x279228dc4f70a36 0x151273ac4990b6a 0x19926b0cd610bfa 0x5f40f54e879c4e))) (q (q (w 0x16f402c87d29d43 0x370a02cc9e508fa 0x2c3c7e04dc38d22 0x1c0058152961f) (w 0x277c44b860c9d4b 0x13e407288529d4f 0x140406d88529d87 0x14062738c0881b7)) (q (w 0x1eda5f5c68d17d5 0x19e46f34ed78ece 0x3b9e56d89e49bcf 0x1f92783c5fd226d) (w 0x1d2c0124f0b896a 0x3c4e0548dc29e23 0x3dda7b2ca9115d9 0x65c0ee4f718016)))) (q (q (q (w 0x10940254f7780ee 0x3e0600c8ec28097 0x12743068adb08fd 0x1c1c41882f095b7) (w 0x20c611382028e0f 0xf5a748c1af1d21 0x3c41be4f879c7e 0x35ec2104f9185fe)) (q (w 0x3e4e34a863c9af7 0x14a25b9cb730479 0x155c65f8f97951e 0x18f27e7c7a70f36) (w 0x9441004fd5849e 0x3b1676282088403 0x2ad27edc0cb0985 0x33fa7eed1391a52))) (q (q (w 0x5f46084cff8ece 0x16527f2c2e71fbf 0x20bc27845959112 0x21c425a81ea9113) (w 0x3fae77482089fd3 0x9f400380ad1ef1 0xa2414283609ef3 0x1840378468850b)) (q (w 0x30ee3ae8c3a8513 0x5dc2938a7b03d1 0x116c69385ab098a 0x13b678684ec94f7) (w 0xd82693cfe908f9 0x13442954a6194c2 0x32d46df897e9e1b 0x371e0038dc69fd3))))) (q (q (q (q (w 0x18da7f8c5b113c9 0x1eba624cc49082a 0x64c4744ff38fb2 0x408e4c7913b12f6) (w 0x18e22ddc5bb1431 0x1ed43348fb31e6a 0x3b763da8edc9433 0x1bba710ce2115d9)) (q (w 0x40963d983230636 0x1ecc504810b0779 0x34e405b410b9182 0x42a813cb11048a) (w 0x5fc60a502b871e 0x15fc0f18602982b 0xe4c29f502d88d6 0x1ad431782b0a06f))) (q (q (w 0x40fe2db8608a07b 0x1af2822c7610f21 0x2682823c6550d1a 0x18b43a25053a0d2) (w 0xe441608de4a0ab 0x1a4c7e3505984ee 0x3e42ce84eea0bf 0x42641bc86f51406)) (q (w 0xac2834c76505f6 0x2ad26c3c2b31b0e 0xc7c84a506d9a16 0x423625589e4a103) (w 0x164a84bc49d0c19 0x397435350998b72 0x119272ec4ab211a 0x429613b8ec7063e)))) (q (q (q (w 0x3b1a73fc7b11cfd 0x243a856c23b0e2a 0x3e9459250b3a11a 0xad27d2c6910d72) (w 0x213605a8e07109a 0x124a864c86f143d 0x12ec35e50d9854a 0x166407c84eea1c3)) (q (w 0x2d9c65f50e58a0e 0x1a447fd8fa4a1db 0x3d967b2877c9f4b 0x38427b805710a5) (w 0x223c2c4877918aa 0x287c40781eb002a 0x2814204817d1786 0x125c4f240158fb6))) (q (q (w 0x153c2a9885c9ff7 0x139c272830aa1ef 0x18345478d8aa1f3 0x17143ed4d8b8aae) (w 0x62484c51038f7a 0x34d669a8a1ea133 0xad2882c68b07b2 0x1a2466f510b859e)) (q (w 0x1d4437c88f899bf 0x29c63ab8a70a21b 0x2fc30687eb1139 0x12942548aa88fd7) (w 0x169478285a88953 0xe2c1c687cc9e0b 0x93c6d48bcaa223 0x3d7a5e5c27b19fa)))))) (q (q (q (q (q (w 0x1bc7344f5f89ca 0x2e2c1f78ae90d6a 0x1c0a68b031a7a 0x2ea42d44e698152) (w 0x8dc33c8b0aa227 0x1cb41738b16a22b 0x1eec3438a1e962f 0x14a453b8e84a23f)) (q (w 0x30340358e18a24b 0x3de2893c0b50c02 0x449c51a87a904f6 0x2d43008143000e) (w 0x362a51ac23b0472 0x25fc4928987024a 0x1ca639489c29ef3 0x8e4893c4230cc9))) (q (q (w 0x14a2898d1490e8e 0x353c0f4447988f2 0x10840bb84c507a2 0x2b5289bc5ab0b4a) (w 0x3c464f51398d2a 0x11c08f8d24993f 0x1e3c5fc9064a277 0xe7e1cf8bdea0cb)) (q (w 0x7a2462c49d1189 0x84c74c860913f2 0x23725efc7a30f2a 0x16ba6a7c12f1a9e) (w 0x287a5a8c5ab16a2 0x26a4407872f213a 0x11c08a81411596 0x3a1a89ec94f1316)))) (q (q (q (w 0x42342b8874b1f6e 0x1cbc52789d31352 0xd7c60d88490e46 0x44f41a082df213a) (w 0x312c4df86990d0e 0x306e4a7898b02fa 0x26a42fc85f11335 0x21b43b18dd1175a)) (q (w 0x7ac64a880d136a 0x370c35d8087092e 0x306c4e64dc38d22 0x24744b2817d1b86) (w 0x26fc1188227008e 0x312c1e1894f1316 0x8dc1bf83a50722 0x306e14a829b051e))) (q (q (w 0x116622c8e19019d 0x7d40b48ee50465 0xd0c0148ed10726 0x27926e1cda304ce) (w 0x1dec4788a4f16fa 0x26c58487bb1e92 0xe4c1bf89c11dde 0xda46ff8c99138e)) (q (w 0x3c041de88c706ce 0x40cc5cf826b0416 0xa419d82f30602 0xd9e3a486f70e96) (w 0xd9c1b4c8c10479 0xbcc1b4436785e6 0x28247808dc28f77 0xc041b387bb058e))))) (q (q (q (q (w 0x348217fc2f305fe 0x368c33283cb0846 0x149a1b3c2f30602 0x401c2c547bb99e2) (w 0x7a44fc903e99e3 0x270a690c9571352 0x1f4c87b4dc38e56 0xabc1b283bc9c33)) (q (w 0x3b9619d82f311be 0x3c324ddc9bb19ae 0x19748a94f0d87b2 0x2f9c18082f31b46) (w 0x2d662fd8b589e93 0x13ca772c2ff1dc9 0x9ac1b350078a12 0x368c17f8af9055e))) (q (q (w 0x3d2419d82f30602 0x1d2217fc9bb04f6 0xfea1b3cd75200e 0x36b47f349bb8a6e) (w 0xc0411e8e3d0686 0x2e4a6d1cee505e6 0xbcc3da823d058e 0x42e460810b06ca)) (q (w 0xcfc55c902b15c5 0x1b9a085c10b0f66 0x360c0f390d71156 0xc7c179c0470216) (w 0x3e247ae820b1592 0x1e345048d11047a 0x42cc4d14b938f66 0x2df42aa88970bfa)))) (q (q (q (w 0x3fd46158a0513f6 0x2b24166912d20fe 0x3d7418f820b1b06 0x1e343e087131f12) (w 0x1e363d987910b62 0x1ecc6e88e51013d 0x1e347944dad8f6a 0x1e360858a091726)) (q (w 0x2e4e16382451ddd 0xe9c1d18e3d847a 0x26ba3c6c78d1e93 0x2b24840502b90fe) (w 0x42063d9833f1e92 0x44b483f82f31fe5 0x430c5b78b7d0d4e 0x118422d8c391fea))) (q (q (w 0x1f043d983c908c6 0xb3415c8f890416 0x4204152824f049a 0x282411e8ac91eba) (w 0x1e340858f490cd6 0x1e347a48ac90d02 0x12d46e7895ea167 0x1f9408a81f7132a)) (q (w 0x116c83f83411872 0x3fd4861831f0792 0x11c84a86b30d02 0x42cc4c289170bce) (w 0x4204126824f054a 0x3d741058ac9059a 0x1f043d9823d1f12 0x42c3c68f491412))))))) (q (q (q (q (q (q (w 0x2fba2f3c9c51a22 0x17e44b189b30242 0x27e465f478d8c02 0x269c49a90dd1976) (w 0x17ec4b1820f0bee 0x246c16690bb1366 0x17140be820f149a 0x26642fd8963008e)) (q (w 0x7b261cc9b30bf2 0x244090860d13f2 0x246c49a90dd093e 0x3ac4105822f045a) (w 0x26644d38c39129a 0x17ec2fc85f712c6 0x182261cc0471366 0x269c795878d13f2))) (q (q (w 0x64c52689990bfa 0x88c48d893512c6 0x3ac4105822f045a 0x262461c85b7008e) (w 0x179c4e98f1b0216 0x12942638a6a8f1b 0x215c77685210812 0x13c4d381150bd2)) (q (w 0x266463a85fd0682 0x452c526823305be 0x16dc3aa804703c6 0x30e43c6894d0312) (w 0x26242f38f1b13a6 0x131e48d820b0216 0x134437b80d5139d 0x31e46dd8bd3112e)))) (q (q (q (w 0x180411389a71e56 0x246c26389630bfe 0x30e42db87550f66 0x1e344a683891e36) (w 0x179c4e9810b1312 0x1b2c17740d58416 0x36ec66480e709f6 0xbbe1c485b70eaa)) (q (w 0x146c62f88991ce9 0x1ecc07386c3139e 0xb7c0c483890b6e 0x22440af8b3a898f) (w 0x542638b451dda 0x3cac2fe899908da 0x182c49a82ef0ac6 0x354114823112c6))) (q (q (w 0x1d5402383290416 0x25340c483890b6e 0x3c6c4e98c390f1a 0x35608589890bce) (w 0x269a0afca231dd9 0x298c4559025202e 0x5228dc4c5077e 0x17f44cc846d098e)) (q (w 0x146c49a8f2b0ac6 0x258c30582df02be 0x16dc3aa80471e36 0x26244a6818913a6) (w 0x3da4531415f8216 0x17fc7958139077e 0x35420afc10b02be 0xca40af8cbf05de))))) (q (q (q (q (w 0x274c1c487551e36 0x42c4c4894d0312 0xbbe1668dde82bf 0x86c107891b12c6) (w 0x1e344a680d502be 0x42c4c489d31872 0x37aa06ac5e71e36 0xb3418d83410272)) (q (w 0x82c1df83c314c6 0x3db417790cc82bf 0x35b44ec415f82be 0xbbe1058ed102be) (w 0xbdc82d8d831455 0x29aa263c7211386 0x1484204844709ee 0x4542f488571dda))) (q (q (w 0x40b402882df0682 0x344ab8941009e 0x30aa027cf75008e 0xef444982cd16fa) (w 0x5040e7831b1c36 0xefa28dc8ab0bfa 0x182e11381391ed2 0xb7c17b88e11295)) (q (w 0x25841c48c5e8d87 0xd0408a81e91272 0x134425a87dd0d86 0x182460788a31132) (w 0x11c3d9804f0aaa 0x43544e8404f9eea 0x303c29084d1022a 0x2cd44b2894f1352)))) (q (q (q (w 0x146c3058f75009e 0x3d5450d8133098e 0x15fc52e80d51e36 0x13e02385e70216) (w 0xbdc8968ff51409 0x4541a08e1b039e 0x228c25a804717de 0x73c6c144c78c12)) (q (w 0x360a28dcaad15f6 0x2f4483589c305ee 0x255c2fe851b140a 0x11c3048a4f098e) (w 0x247c39180148a37 0xf0c625822f13c2 0x11b45268903059a 0x24842fe819321a6))) (q (q (w 0x3c6c28d85651e5a 0x42c2bf8a5d01aa 0x146e02780470bce 0x2ebc07f90251349) (w 0x303c1c48899098a 0x3cb45da89410c12 0x3c6c28d85ff0622 0x42c2bf8a5d01aa)) (q (w 0x224a027c04f0bce 0xd046c181f70c52 0x1be47fe40ff8c02 0xc4407f82df0d86) (w 0x225c3ee88cb12ba 0x18242638a051146 0x271c02785550e4a 0xbbc71e857f14ba)))))) (w 0x42c2f38f1b01aa 0x4f808e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(2,2877773149089082458118),(10,174244844984052921108500913562488852963357),(13,2596433186307452462687031917133856),(15,127242025229758921382625287),(16,114910240563337),(18,136354341511296),(22,999917878961627271),(29,381130874163315303672878127829024814317585),(33,41210956514417442177399991615158886540),(35,516155),(37,977373488317800582),(39,74961628888217179275354171),(40,562982392370028573),(44,32156760419973362096763486075382499842938787446790),(45,124824321182498850242396171),(64,544755278406032920444406988938),(66,3991994022093162792976291258357423073951023175),(75,14832722075),(79,1094496220117393614),(80,623996742093050392252958212264),(81,7933036814230610911367),(92,72543556027690973073178768),(93,3167086949730206889318536343312767618132377617),(97,134700644655253),(102,62871558931738411075223692),(104,968376734893449351),(105,7674638252319962153096),(106,136354408620152),(108,37782289530698984778358806),(109,28110329535413350150782982),(113,34456525915544701768908806),(116,968372336846889098),(117,1094495120471548039),(127,1004403334164242543),(133,14966808759),(141,16979984552),(142,708176662587380121594640662619),(153,100617461899411),(158,72846562074686396581355654),(161,113811735699594),(167,8191340745017036750982),(170,963870386419859607),(172,1085485721589465289),(175,1135009372960948257),(181,72846562331425662752391338),(204,9224466514930870689819),(206,102814874558598),(208,6899906541816393212043),(219,9150666051479267631272),(220,968374537145213066),(221,1085498364362301579),(228,14942218493972044701702),(231,16174719155),(233,1071968323556950155),(236,1080983771161509969),(237,4422065477593258662771390460035211),(243,594280738954596372209482588192),(244,10551816850933027127318),(245,10551816850933027127310),(246,10551816850933027094542),(256,69822365917216961224359999),(262,86441553801714655652192281),(264,1099011914909499443),(271,1071958975426150439),(274,999886538719502471),(282,222104838832168),(293,708171221535739103332985470998),(300,673463562802440916150167601159),(306,38690238436154151438614560),(308,98967926177929),(311,19915257038583010604261651631574104016082736242710),(322,11585104777371481120794),(323,16979845277),(324,8707854109071897878667),(326,98967926169768),(349,10805829656),(351,8781636581767243153550),(356,8781492451183453946001),(361,12081045649),(362,1135007169977966695),(374,480520577804869152488502464714038332555327),(375,138550948847649),(377,5030631860328838001255472656015392),(378,100617462005907),(382,9003105606938620502163),(383,9298280512273448853655),(390,9224466514930870583450),(392,12148007069),(402,1099011914909573335),(403,2596450523211359430959640187748408),(408,11437733490063571353655),(414,6774874518287027485022052459667470),(418,480520245416743018939739276339608725979195),(424,20106967032954700769082657331415867409),(425,1135039612752101545),(426,94569275580573),(430,11585104750433446281258),(431,11585104750433446281242),(432,11585104750433446215706),(433,11585104749883086422042),(435,1121529362753675410),(436,12550832296),(463,9335178504020159619229),(469,76472675473257231524511897),(470,76473782548160513968545949),(472,1450096),(473,136904768463029),(474,11437373169657520209951),(475,1117024663345430617),(482,1090001967211135142),(483,216059672625224),(489,38689980051126132234518550),(490,12550856854),(491,113809252540550),(493,13892731023),(494,12322888955985366491143),(495,9150675063626660241576),(496,9298140877040802046033),(497,136903694917813),(498,1071983716719534215),(505,1071983720075485319),(507,71939609680763667063554182),(508,76473745663671322218782898),(510,8781650092566124880007),(521,999913480378310791),(523,136904701427881),(525,340319257440169372402801757672431520317462),(528,999912930287337614),(532,1121523862846480534),(535,16174530623),(537,8781623074816718921863),(538,6774597181632231059923805372219462),(551,5030639293109037827459080837816470),(556,38718430767250794057099002636770836614),(562,12617941164),(566,21270122661380796843121431900475088922),(571,316949224417054762442380738592),(572,846786654278452288556441452559),(573,500916914270852575423221409599978816012360),(574,12322920481182758551566),(575,12322920481182758518798),(576,1427413770109361527243751217473391537794039839),(581,594283158540468290710104785064),(582,936862535504150670),(583,1085495067505451184),(596,213310893596689),(600,116562259992721),(601,1121528814205788361),(602,3547423),(603,36573843321928873058443281),(605,132505379938449),(607,131955422773392),(608,117112015798416),(615,7674777876552794341512),(617,6715326496793754263686),(619,14352084853336527945734),(621,34457559077345613054541842),(630,4908912643605202259443826875285704),(640,8523382168583599734931),(650,103916131229862),(654,2596420803884708148330868529954847),(656,38688983931440402878668822),(657,2596440616365502902681096390172697),(658,12618104419557713788998),(659,12618104419557713788950),(660,12618104419557713690646),(661,12618104419007622332438),(671,12617752721),(673,67103316034431699526033558),(691,36271058496239748084465688),(700,136354006220952),(701,511805950012342415712714069789440450592840),(705,1310865),(706,133053390708905),(708,2596450522304369819250001755504666),(709,16242131067),(710,73451025034039356531458182),(711,316949525689166382076667707424),(712,12765696388745191374874),(713,12765696388745191309338),(714,10588980587497104424986),(715,76473265958251212253388978),(726,75565981279706136704139411),(733,41543303810762741874614336572115869725),(734,224308761436232),(739,37480131907821365445066780),(741,121510733349021),(745,127008761372807),(746,136904701657257),(749,138553297944732),(750,1585329197147226129),(752,710652846409890162362487898144),(753,37783285817036593185669180),(754,7140032177226189398194074075979808),(755,139104865738935),(756,316940458302666779409885904918),(757,302092129818918422061672448022),(758,856689267197407851383156326406),(759,10551947470165694996494),(760,12322888959833724805134),(761,1012721393541556220450100715534),(762,323987199351426540033887986189674838433814),(771,1585337443753328720),(772,1585337443753328672),(773,100617461948569),(774,1585337443484827680),(775,309521584107388850967010287633),(786,1540269),(788,1974432),(804,37783396483989687744757812),(806,62481017786297585044886326282075963464),(811,9187550532427432255689),(816,76473745663675170307776664),(817,1417373),(820,74962256325246109491724454),(825,63140926257734657715737494368144728136),(826,309519165997612324659009060904),(845,37783396492999086425473112),(850,36574286196933771584536624),(857,15906513073),(866,14905523218638552064018),(867,9150634513636217192607),(870,9335178535360402260172),(871,37783101318067910724976692),(879,27808651527885493341773846),(882,121510666248348),(883,1117010367815032890),(893,16174768296),(895,11611144349),(899,307044495029234019142147137554),(900,61816606602597945616106508825641254994),(904,12323505965626991099918),(908,76473708765686720051503284),(916,16241320039),(940,1474720),(953,136354877808745),(956,12765561280206010277917),(964,69518842983037267937263648),(969,1974333),(976,304559849242337851056201089046),(980,576949579732933302138698842246),(982,12987016785231180177425),(983,15643415502336132235326),(989,2474746160557867057792241581309974),(994,213856219643910),(995,589328980125787104889837568134),(996,216055242899462),(997,16980074676),(998,213308745809960),(999,220457719136328),(1000,222652312666118),(1001,224851335921670),(1002,224853617901608),(1003,101251891319779729364008998),(1004,3481969),(1005,316949526648482644501373370400),(1006,3547451),(1007,132503702003879),(1008,218256548134952),(1010,15938563407515485061182),(1011,1134993977985957921),(1012,2292107901804066561900119276527630),(1013,316939249376784114384988389388),(1014,6235720160275852370055),(1015,3547409),(1018,3318037),(1019,3350805),(1021,3514649),(1022,3547417),(1023,3416349),(1025,1286297),(1026,3547421),(1027,8596691704486078046240),(1031,3514655),(1032,174244180207741280948133225608828426600473),(1033,3187043),(1034,4427475311459307946008),(1035,1751956332824813574),(1036,7464233779847732961745848897241160),(1037,1004406083547349131),(1038,222656742391880),(1041,3350823),(1044,3350827),(1045,1523775),(1046,3186995),(1047,986404327542382734),(1048,999886538786676886),(1049,2892087),(1050,3449143),(1052,3547447),(1054,2072736),(1057,3350841),(1058,74962330121229603585056975),(1059,3416379),(1061,930969599633477189229053665305),(1062,614090199168980323664544391306),(1063,136355885244595),(1064,10551929453568162258970),(1065,3099395317538511470598),(1066,4169378540207890579470),(1067,27808651491856696322809878),(1068,102815814008966),(1069,38688873210443563975000081),(1070,224306009833544),(1071,1139548161054736571),(1072,1540278906819895321),(1073,37783285790004549859655712),(1074,37782916756028488824389661),(1075,3023201),(1076,3383631),(1077,27506014208585616442236954),(1078,3481935),(1079,3514703),(1082,3187027),(1085,3383639),(1087,316947410068982056475947171862),(1088,3514711),(1090,85768014127131),(1091,3121499),(1092,73148092724476232504434830),(1094,940910600227007778617507610684),(1095,3514715),(1097,131956832059503),(1098,35666521727386446972796953),(1103,120407194837134),(1104,316949526353235657380768178207),(1106,309520677191717268052253081631),(1107,626473225785751020557198131346),(1110,3449191),(1111,1094478076094898346),(1112,1139548160920527021),(1116,4575283473772750372908),(1117,14905532195049333653533),(1118,9335178534808968667314),(1120,1532077),(1121,131955691233424),(1122,36574175471417386980343833),(1123,1135041812513841332),(1125,3383667),(1126,3416435),(1127,3449203),(1132,623996742093050392255105958088),(1134,10551929453568162258958),(1135,1474737),(1136,11585118278274758623261),(1139,1085498366912733360),(1140,2596450522304369823761299306692634),(1142,37783396492997435882717244),(1143,1004416526021509136),(1146,36876591438804926616690750),(1147,12617867431),(1148,2596457951153826611659595391402046),(1149,15495841549746455822398),(1150,38690090862199362336251929),(1151,316947410474810426097557692478),(1152,86441553801710807428620317),(1164,911193387461906544011993006128),(1172,963870386419859479),(1205,126458199982199),(1210,136355683680375),(1222,8781487949233832460460),(1227,1540241),(1244,12765849511132521971771),(1245,8486479664990051819654),(1258,12322920481182758551622),(1259,1504264403250921542),(1261,14832836817),(1262,8781650092016033931406),(1263,3383583),(1264,1117019161626460249),(1265,1117024659184681049),(1266,1585337443753263136),(1267,3449209),(1268,16980517021),(1269,1117012018828288152),(1270,119311441690777),(1271,316939249376847164780711198742),(1272,13023946315373113827416),(1273,1126002723462226087),(1274,36574359997409868644810784),(1275,8966117539901095993546),(1277,15237587132714522099774),(1278,316949223900415307494430392345),(1279,16980074641),(1280,2596450523211359444474287360557112),(1281,1126033512673747122),(1282,316949526648482644501910241312),(1283,316949526648482642302350114848),(1284,1540265),(1285,2892091),(1286,1080990364070625361),(1287,931005871798895127404517163064),(1288,6369186703063690575630513719590962),(1289,12550611089),(1290,119311240405195),(1291,71939277598836844201033870),(1292,614090803558139192279956045990),(1294,1080983767806247005),(1295,15790989454925808648254),(1296,16980025489),(1298,1585329197147168785),(1299,126458199482487),(1300,26296202859679909463449614),(1301,136354878636151),(1302,8191340768108727459987),(1303,136353804632183),(1304,136354878374007),(1305,1094477525801844870),(1306,71939683485750510577164447),(1307,16980517051),(1308,819753550284652690),(1309,1288059732078305294),(1310,1139548161054187691),(1311,127558852821175),(1312,136904768675993),(1313,9335178538109382574258),(1314,4612172451171568713757),(1315,40711441162323749266067733476882497565),(1316,968361891486441614),(1317,999912927468445850),(1318,316940458265773291262466801681),(1319,3514721),(1320,9335174031209676890280),(1321,139104395452569),(1322,102266796490815),(1323,73753441132045579616444594),(1324,3383643),(1325,9224466514930870689962),(1326,138553096355963),(1327,2842939),(1328,10588980570453130428442),(1329,1135009372759654556),(1330,67103316034416304484106375),(1331,1040449725382910154),(1332,15906218144),(1334,1094495120471548102),(1335,113810124980367),(1336,21270041541651342716834466455542276110),(1337,3383607),(1338,2596450522304369688620871469678606),(1339,2810167),(1340,3449175),(1341,22838606023808684013807582518170263299475082829846),(1342,26599578080272879938953242),(1343,71939277603338244805198022),(1344,2547999),(1345,1117005969500332110),(1346,1071955678636130443),(1347,37783396492997435614281784),(1348,871584749913088820806335791196),(1349,139103053766856),(1350,1117010367546597430),(1351,2892119),(1352,3416445),(1353,136905573982361),(1354,128105185681580),(1355,1121529912374952103),(1356,1139548157229023386),(1357,12081045676),(1358,103916399632556),(1359,8191286701821508427915),(1360,8191286716664982528139),(1361,114363102445727),(1362,1071970522580205727),(1363,114852675792886374056296508),(1364,213310893555784),(1365,1116992773750186014),(1367,999887088878043275),(1368,986376289995923603),(1369,842261101920067718),(1370,139104933011672),(1371,1540276),(1372,137451504287917),(1373,12550799528),(1374,5071154588063832872629420101435538),(1375,102815008776326),(1376,999886538786652299),(1377,999901932284985483),(1378,113810125045910),(1379,16779034831),(1380,1974460),(1381,10551803340134145040406),(1382,986402131471908998),(1383,1139513522008572027),(1384,1139547611231699122),(1385,1841989291971141638),(1386,139104194642139),(1387,15503646889),(1388,12987084339227201765408),(1389,316946806270141520067078389774),(1390,26599282932372098632523790),(1391,3416411),(1392,34760011924705551143452694),(1393,100617394946215),(1394,138550344384624),(1395,1139547611231748312),(1396,132506654916777),(1397,2596450522304369688634067220054038),(1398,15348267597156779409470),(1399,2393542236974530736983432948293646),(1400,14631256187),(1401,127006278082737),(1402,9224362949183415115915),(1403,127558852591799),(1404,127005875323022),(1405,1035941174596984862),(1406,15089576277628300705802),(1407,1094477526070542490),(1408,1035945575864721494),(1409,968388282986971275),(1410,116560246309013),(1411,1071959527463723147),(1412,113812004274315),(1413,74962293218737005958398120),(1414,16107036775),(1415,9187564043223428407462),(1416,130854166012046),(1417,133056343752823),(1418,8486340030308973068315),(1419,316949526537802161915496316954),(1420,16644964481),(1421,1126002723462226090),(1422,9224218816399394660486),(1423,1085498366644265136),(1424,594283158134581366046397169806),(1425,75566792796825545340256426),(1426,9298244511517264707756),(1427,75566055066686831400796298),(1428,986406528444883103),(1429,2596450523211359417449391061450808),(1430,8781582533071002132619),(1431,73148092602862547139510418),(1432,968361341193633926),(1433,118208171532426),(1434,1135024762164027481),(1435,968376734960574611),(1436,5679292589441038684265956960772106),(1438,113643749955256794804297784),(1439,1693419988129865753),(1440,16980017312),(1441,102816552321087),(1442,1558295504352665629),(1443,6936818044362321772691),(1444,846779546565165203),(1445,916113412504594915006008148018),(1446,133603213631623),(1447,1071958977036796042),(1448,623997345854898342081756102810),(1449,11812577451),(1450,1040455773166624934),(1451,1135039609732145308),(1452,9224362949183414952095),(1453,968374535870169227),(1454,132505379938511),(1455,133606636478623),(1456,999917878961135639),(1457,932333094467453063),(1458,14020088513050675347485),(1459,106692426492474327390945336),(1460,8781650092566125043851),(1461,9335052420824927125704),(1462,139100771664026),(1463,1139548159443640499),(1464,130854568697998),(1465,1071955678904795278),(1466,1139548161054572725),(1467,11585073225236054728730),(1468,1103514963975757970),(1469,1080977170870444062),(1470,131955220938833),(1471,8892330556458291216526),(1472,2103172047373022330904),(1473,1139548161054572731),(1474,111229919958444332773392464),(1475,932336942758183047),(1476,1094495120404332698),(1477,1040449725315760270),(1478,999917328870465671),(1479,1094495120403939478),(1480,114363102478495),(1481,14966775977),(1482,8191327264458147061907),(1483,16107815023),(1484,968389382498336903),(1485,121510196502728),(1486,1139544861982556347),(1487,136903694557344),(1488,113813011087519),(1489,837769598262837394),(1490,1958115),(1491,1135043461982617789),(1492,136355885326525),(1493,134156728000690),(1494,16779190494),(1495,2596457951153937287610541074251808),(1496,1126002722791047322),(1497,1417376),(1499,119310837670039),(1500,71939277553793147855814795),(1501,316945898764084041055226871840),(1502,8966117539351138853014),(1503,9298244511517264969932),(1504,999917328870744214),(1505,2596450522304369688620871469711382),(1506,13825351761),(1507,9224371956382669840538),(1508,1035941176476033082),(1509,1094477526070550679),(1510,14362288217),(1511,16711876725),(1514,1845914700889494800027447644577810),(1515,1071983718934585510),(1516,8191273214662126289046),(1517,75566055071195379099353227),(1518,316948316615754796060454944790),(1519,41210489810996937930485443359123120150),(1520,138554371711148),(1521,9224358428539813773471),(1522,8228067599425534058550),(1523,16980582641),(1524,1012721393541556220450100592650),(1525,1121528813870252208),(1526,9187573055923462799573),(1527,10551947470165694996502),(1528,12617752729),(1529,65591568229887283272237190),(1530,16644489335),(1531,1040430481446068370),(1532,1126034609567867050),(1533,1657386792527921231),(1534,67103500276667713489895563),(1535,36574359997418665274900512),(1536,36876702132791713634910270),(1537,86745150432799751211188272),(1538,133606636503227),(1539,1071953478472056970),(1540,1040449725517127830),(1541,131957301805227),(1542,8781650092566124912779),(1543,316949525689166382076667363354),(1544,26296202859679909463449626),(1545,1585333594590093344),(1546,10551947467966604615705),(1547,11342708881),(1548,16979853469),(1549,5111768916107810905977371264778272),(1550,86446239585456102966550542),(1551,2596457951153826584625899911774237),(1552,316948316763333256098720825366),(1553,12550643865),(1554,16979828889),(1555,34156213156232233266446353),(1556,1711436585662898236),(1557,302093943945603177545290203168),(1558,999917878962176135),(1559,8781650092566125297799),(1560,981904030141407383),(1561,69521425955105635693084872),(1562,15643401989337891323963),(1563,111225898279995991998980144),(1565,76473745663672971553325268),(1566,37481017459623294560436276),(1567,16174547089),(1568,15436726383),(1569,1126033512673501331),(1570,136904701575337),(1571,337596333140231015039878740745337080102944),(1572,71939646596776410226499790),(1573,15503646896),(1574,1121530463808970968),(1575,1139547611231781084),(1576,1080992019110232231),(1577,9224493566766748197045),(1578,12765561280205473407007),(1579,623997346814237124704293257394),(1580,1441853),(1581,76171551124784806201295058),(1582,981897978128842833),(1584,316948317427429549701446500381),(1585,34457706651298202730954770),(1586,8191340772507713495179),(1587,4169432585602442068000),(1588,1126002723126485146),(1589,1040450275608510671),(1590,1121528814205984976),(1591,589328980125787104886683426950),(1592,86441110967250403264249873),(1593,15436529783),(1595,132503232192680),(1596,7140032177226189380179675566530592),(1597,871584749913088801013112733728),(1598,981886983818403975),(1599,4169450606598625550368),(1600,1126033512673271955),(1601,292170776262191395368325029902),(1602,139104060407995),(1603,74961592138866218084008086),(1604,1040449724778430602),(1605,174245177372208747082843980392769518026784),(1606,102816351125659),(1607,2596450522304369801236703496093728),(1608,86745150486849544346370108),(1609,932347388588277895),(1610,38688983895411605859704846),(1611,963883580156223566),(1612,16913416315),(1613,100615985488010),(1614,9187478466036361740492),(1615,1126003273486229651),(1616,1071953479747199122),(1617,109411541598346),(1618,83566574952471),(1619,10537345169),(1620,37783101318056363772248104),(1621,886400735498763035597200875599),(1622,12765709898993713274909),(1623,14161469587),(1624,619043168399533433531213201613),(1625,38689869474234035106930714),(1626,86446239585456102966550550),(1627,1071983720074649639),(1628,972895731106177177),(1630,9335178530961013219501),(1631,12987084357369210339357),(1632,73148203422957272563351750),(1633,1085494518957662409),(1634,1139547611231649980),(1635,7140032177226632345236223594332192),(1636,316950433490448329661231890464),(1637,128456965093315580556607536),(1638,71939646596776410427867342),(1639,1085498367919333552),(1640,12684951709),(1641,1139544311555875029),(1642,8523368657784717525126),(1643,12282093703),(1644,116008611299462),(1645,130305953980587),(1646,8486321995566612815926),(1647,316949526648496153101165117472),(1648,65289927314005407328051336),(1649,83022926962826),(1650,16711819465),(1651,8523395679932774531207),(1652,75566792792319196128297106),(1653,67796307077620151147195837428663525384),(1654,118207768879242),(1655,774704908217745549),(1656,133055873245262),(1657,9187568539678377894089),(1658,13577366650333441097805),(1659,8929224050653896777929),(1660,1089998115900416169),(1661,5071201630995395356439648268337290),(1662,133603213631654),(1663,8080642281020952141978),(1664,1040450275608092807),(1665,9335178535360469369037),(1666,16712106073),(1667,1040449725315334286),(1668,136903762043084),(1669,136903761952921),(1670,139104932921525),(1671,38689980051126681788997657),(1672,2072749),(1673,1135041812513849533),(1674,623997044361407791259610415304),(1675,594282553597835041741827342476),(1676,1085498363892015185),(1677,9187519004481060266153),(1678,136905506881717),(1679,9335178535360200933549),(1680,343040185910130875204012175997566303027222),(1681,139100905963688),(1682,2596440616365502790089456438468630),(1683,2231263150686984742230787879026702),(1684,9335174031209609765079),(1685,999917328870719511),(1686,9335178535360469106861),(1687,75566645362495540570570894),(1688,1121529911972421813),(1689,76473745663681218024734920),(1690,2596450522304369805744700968648726),(1691,1121524415823511724),(1692,130853696225419),(1693,9335174031211019157681),(1694,1044962122311327951),(1695,9664602193),(1696,34156213174246631775928337),(1697,1076478522535624838),(1698,8966117537701803843731),(1699,792720406306029712),(1700,14020088512500852293692),(1701,2312390306873840593909834773028874),(1702,594283158134599380445175087246),(1703,292180146433507673361743077390),(1705,1139548161054572712),(1706,36272091640008665385730100),(1707,1094502817254269082),(1708,16980074656),(1709,9224493566767822201045),(1710,8966117539350199099539),(1711,9298244511517264969931),(1712,569517707998579934009062768787),(1713,932333094467477639),(1714,8191340745017036750987),(1715,86441553801713007995387935),(1716,851282596369686674),(1717,103365905473693),(1718,12148015261),(1719,9261233907786281304210),(1720,118208171548814),(1721,9187564043226314367183),(1722,1089990971155439762),(1723,69520872422160888706982022),(1724,1040449725315375251),(1725,71939277603337694444896394),(1726,74962256325246109492125894),(1727,118209782366355),(1728,693273019548548698589418889223),(1729,15503646898),(1730,12765561280206010277919),(1731,8781686107067412463784),(1732,103915124400281),(1733,316947410032070549528281030678),(1734,8191075032089131860107),(1735,139104932790453),(1736,10588980588047464284186),(1737,9335178534809304006837),(1738,16174710961),(1739,72846562326917117336223944),(1740,5132068675008039981027970424373453),(1741,9335178535360401998001),(1742,1540145),(1743,774704907479539853),(1744,76171366630310925731004551),(1745,9298280512273448853676),(1746,37783211903933668177215517),(1747,827013467372963774350007853070),(1748,116009685147786),(1749,8892380082307343507486),(1750,133605629862103),(1751,309521584181315458643720929305),(1752,130853024964750),(1753,114852675792881974466011165),(1754,999886538518175886),(1755,1842004685268148230),(1756,1094507216106143931),(1757,316949525652259379830287761437),(1758,1126033512673779925),(1759,708157923277643610149401911318),(1760,33551049198087576614068241),(1761,16241320023),(1762,8781650092016033906827),(1763,589326562126542396194884272263),(1764,8486434619096227233926),(1765,9224371956933029609619),(1766,1071984270166999209),(1767,86441110967250403264217105),(1768,133606636478679),(1769,1035945575462789271),(1770,2454451367623817491130021256298518),(1771,1094478076094660755),(1772,1049465169229701254),(1773,1121529913046163637),(1774,1032517559593413683397358215199),(1775,11812462737),(1776,127005405561001),(1777,12685107368),(1778,9224443996932733796522),(1779,9335137999663073304749),(1780,86441553689108172293513230),(1781,86871888756769),(1782,9335052420824927109274),(1783,916112505662633731795905372215),(1784,1103514961828012178),(1785,8191327264457341853834),(1786,1585329197416046624),(1787,8523382168583667310797),(1788,941365585442832528),(1789,309521584070553923360387235865),(1790,1099011912359174291),(1791,98416425255046),(1792,73450582456316567458594962),(1793,69520872417657289952051334),(1794,75566829861463123251609746),(1795,981898531509100682),(1796,130304208887976),(1797,76473487157030168680571050),(1798,69521425950599287017750662),(1799,1094498968963571890),(1800,9224462010781151740043),(1801,139104530317534),(1802,1292603467974180896),(1803,8191327264458147504329),(1804,3283912300070531317766),(1805,15503646870),(1806,67103463608387038451679386),(1807,139103724880059),(1808,2596450522304591288283420611297330),(1809,15571026040),(1810,16174768301),(1811,1049460773398061206),(1812,134706416558269),(1813,1071983720074961031),(1814,12214804599),(1815,224306345377817),(1816,12617969311018801094687),(1817,64684246689392452439261318),(1818,981870490338172944),(1819,963870386017198219),(1820,16643973175),(1821,137455128527055),(1822,122607828893868),(1823,113810863341703),(1824,716156463526068362),(1825,87421443301514),(1826,76171551124784806201032882),(1827,1035947225669755014),(1828,15717511525130361974661126),(1829,703177750965524787600633831443),(1830,76171477040523100018942011),(1831,594283158540450264216363139238),(1832,137454927143119),(1833,279805581965369832403850493974),(1834,1121518367436062921),(1835,9298280541963953766569),(1836,7600896314770914394139),(1837,1121515066753458342),(1838,61151627840740797424909207322121994257),(1839,6973707026161065902218),(1840,16107036751),(1841,986391134678106271),(1842,999887088878035079),(1843,981886985562701887),(1844,596756922740532746382944166027),(1845,8892402614601011036326),(1846,1135044011537260713),(1847,9224443996932733796525),(1848,5756032712776511356943),(1849,1121530463741468822),(1850,12987084338676909056032),(1851,9224218816399394619526),(1852,133055739748507),(1853,710653149379214811923585916959),(1854,132502963699878),(1855,1130507422869618854),(1856,8191196629278802469006),(1857,56826413419410092379496590),(1858,11437499272096421175318),(1859,72544146395566073649102998),(1860,995415378779332754),(1861,1139544862183882923),(1862,134704335896755),(1863,9224443996382038278286),(1864,8191345281055143190687),(1865,138548934844507),(1866,1139513522210095258),(1867,27506309392519592814026778),(1868,1117012564556595289),(1869,5111788739168145639693879095017626),(1870,1094495120404078731),(1871,1139544860909068476),(1872,86440483764441098257408014),(1873,981886983817895994),(1874,963857191877664907),(1875,1292603467705745440),(1876,9298194954321929101383),(1877,999886538786652295),(1878,999917325447807111),(1879,118208171556999),(1880,1310877),(1881,138553096110173),(1882,837753103238774817),(1883,76473782561672966346080433),(1884,27808540869951695685419030),(1885,1004415972641783886),(1886,2596440609716263289327248451305497),(1887,12550840480),(1888,981870484633411611),(1889,28110587807869520008265734),(1890,71939277463703563390861454),(1891,9335178535360401997996),(1892,10603716663),(1893,12215107647),(1894,12214329375),(1895,1080963976731164735),(1896,1384608),(1897,12081004704),(1898,8191106557836413485191),(1899,130856783667387),(1900,9297807599670978142223),(1901,12550668445),(1902,122607627452558),(1903,9335151511560124850348),(1904,549710667370013839713662861458),(1905,139100771729578),(1906,1121499123834839191),(1907,1508776250087964704),(1908,130853696102535),(1909,122607358894215),(1910,302085178237160672568728084502),(1911,122607828861094),(1912,9335178530960275210428),(1913,1080992019110371495),(1914,1121530463741853863),(1915,76171514204273412018700455),(1916,100617260769451),(1917,130307094585510),(1918,64987400652649226709352582),(1919,71939609500598788966129830),(1920,16980074672),(1921,1121528814205984944),(1922,5071152112789361013395944358772882),(1923,1040450275608486038),(1924,72845492303137862524829848),(1925,10589007626139715092542),(1926,846786654426093797340089016342),(1927,1135026963468754974),(1928,1044957173837652096),(1929,1085462629361901707),(1930,8043694749126906568850),(1931,137454457438415),(1932,1441825),(1933,16913465473),(1934,9150548933144977547322),(1935,1130522268155568263),(1936,1117024664621293736),(1937,1089973376687440038),(1938,10552249228934726811662),(1939,139104933011688),(1940,16980017320),(1941,136353804386393),(1943,14362542169),(1944,1089954680358510679),(1945,139104597409979),(1946,130857521455246),(1947,71939572589096242768863366),(1948,130853696282766),(1949,15973326990),(1950,134702859387048),(1951,1121528814339719337),(1952,71939572589096243104465030),(1953,9664340047),(1954,1071959527463837835),(1955,16779108574),(1957,12483256435),(1958,2596440614249772037900951835901974),(1959,119861331779735),(1960,127557711364185),(1961,124806650757287),(1962,12147990681),(1963,11342651537),(1964,139104194642107),(1965,128106460790951),(1966,16980025520),(1967,8486488680436449329271),(1968,1135020365459718225),(1969,927827294809628700),(1970,2596457951153826584636897041563708),(1971,1071987015925760166),(1973,14631010397),(1974,85772108693537),(1975,1071958977708130470),(1976,130853696135307),(1977,8781487945385004818567),(1978,711654509138894875),(1979,66496823753066854013345931),(1980,40213568898346939737557742266958143520),(1981,1121530463741468839),(1982,13825089553),(1983,255042247670913658701652164630),(1984,230281935322067132098109628426),(1985,7896044219949998620695),(1986,139105067213032),(1987,932338592495321231),(1988,16980025504),(1989,999887088878067851),(1990,11437373169657520111647),(1991,103365905473681),(1992,9224214310601817776275),(1993,127008761233574),(1994,85768014356507),(1995,13023932789179323826198),(1996,126449676312647),(1997,10551893424771076136977),(1998,12617777297),(1999,122607828861063),(2000,1067480120246591661),(2001,1071953479679983751),(2002,9298285045563178574000),(2003,9224218816401206624403),(2004,74962256325246109491708046),(2005,1842038771873669164),(2006,132507124990160),(2007,12987070839973459787793),(2008,1071970522580205707),(2009,69823805015486530030190735),(2010,36573105438660073663946796),(2011,1135029712113606742),(2012,8781582526474334847111),(2013,986391133134405766),(2014,9187573055923462799541),(2015,1751932692720738310),(2016,136905574195431),(2017,7896044218846057586715),(2018,623997044324505297013454536875),(2019,137454927175887),(2020,75566829861467523177136274),(2021,1974305),(2022,1035927981732978822),(2023,309511306540749601599324889110),(2024,8781690612866063106217),(2025,1855545175058276384),(2026,1071983720075411639),(2027,1751930493697449994),(2028,11812462745),(2029,8855378519866314465441),(2030,9335174031210079510679),(2031,215419400557778545337688121373),(2032,26106183779),(2033,73753441132048326315131060),(2034,284752505349182113926925770781),(2035,76171514204273412018692263),(2036,708167595791297905581151739926),(2037,71939277414160118863478919),(2038,824242854582894726),(2039,9335174029561080225960),(2040,1585388573459873824),(2041,13614273654228081557566),(2042,16108011631),(2043,14630756475),(2044,9224466514930870689946),(2045,1585381976390205472),(2047,1004388487199957022),(2048,16912711773),(2049,1071970522580172935),(2050,130845172359183),(2051,1103514964244193426),(2052,1004388484850630684),(2053,1121515068699803817),(2054,1288061931101593622),(2055,1121528813870096557),(2056,1135029709966098510),(2057,986376289995858059),(2058,100061396852759),(2060,76171514199768710128296112),(2061,9298280541963953856688),(2062,1049431081818857606),(2063,16643727447),(2064,16913219707),(2065,296760455348794936320428063620894699274271),(2066,1094497319091937461),(2067,589321725131852221685930524806),(2068,136905574113449),(2069,39881261755788483058122955333147295766),(2071,1049458024551973016),(2072,1121530462466654360),(2073,136905439977641),(2074,38688983931454148384645149),(2075,12550643857),(2076,35365286342613526883942406),(2077,4169450606598893985824),(2078,72846562331426215528374442),(2079,12987084357369412124704),(2080,2535593387554547855380457617350673),(2081,224306613780509),(2082,1139540462862303419),(2083,1085494517749383337),(2084,74055635715979087561023695),(2085,596758433196655324194147631256),(2086,8892402629997260775591),(2087,1116992773615968284),(2088,136905372786904),(2089,14362787959),(2090,9187577554025263595719),(2091,136905372663977),(2092,137454926913709),(2094,601707171629732799402598613145),(2095,137454457413839),(2096,122601586933790),(2097,1004402778501988382),(2098,5132068672891755632833328332587178),(2099,626472622208505629903435554995),(2100,8966135555948537143477),(2102,1139547611231518873),(2103,9298244511517264814256),(2104,16913219677),(2105,9224322399742794809491),(2106,136905507012789),(2107,1121529913449144499),(2108,138004884422829),(2109,128105185681579),(2110,126456051982451),(2111,16241868923),(2113,2064513),(2114,16979845148),(2115,12214788211),(2116,8322482288),(2117,129),(2118,12987084350772409008145),(2119,1117012566570098778),(2120,9663946783),(2121,16174489616),(2122,1139548161054736565),(2123,12987084350772140957728),(2124,12765696388194294521885),(2125,9663946781),(2126,16912957563),(2127,16913399937),(2128,111230030418222497080672304),(2129,1135043457754038391),(2130,76473782543629427288727723),(2131,16174489745),(2132,15436013683),(2133,1035950524270952538),(2134,9335178538109181067445),(2135,10603470873),(2136,138554706968699),(2138,1116994974384054330),(2139,103365905457305),(2140,1135044011470086313),(2142,10469253151),(2143,1966209),(2144,76473782557168813540286636),(2145,9335147007962846298293),(2146,16980517037),(2147,76473782584192612072652952),(2148,12359895057215832047678),(2149,1540129),(2150,86871888822305),(2151,16711123056),(2152,8855473044873370263623),(2153,1117005967486820430),(2155,1116994972370542650),(2156,71939277558301698171478183),(2157,1135043455740772441),(2158,1117015313335664729),(2159,389317259151364486271167869979800128192543),(2160,8892402627796895400081),(2161,1135020366264770638),(2162,121510397894811),(2163,1004389584362717214),(2164,12470512453668838203399),(2165,1135039057962598493),(2166,2596457950851595102700644451221533),(2167,1135024764043100249),(2168,11812446353),(2169,11342684305),(2170,1135044007845879968),(2171,224306345467980),(2172,8080642294215360282803),(2173,86871620321313),(2174,92919336992801),(2175,1035947775424913498),(2176,1094475326778867880),(2177,309521886412770356253700653085),(2178,2596450522304111551327669638905878),(2179,1089975026156232870),(2180,16174522513),(2181,132507124416654),(2182,2596457950851595152252338470355006),(2183,98967322075281),(2184,1747465378990456861),(2185,619044982083410760103968088218),(2186,76473708761184222754242733),(2187,96768298819737),(2188,1121523315305406631),(2189,9298140900131283918875),(2190,8892402614602286325936),(2191,129359674934287782390849598),(2192,15680196381248863199246),(2193,8486484108109022879815),(2194,2393609086039510827764083023339542),(2195,1080992019110371496),(2196,16644882551),(2197,133603213631638),(2199,136355684073591),(2200,5111783788013189367826031138259127),(2201,25390246454815972804149254),(2202,100949475365900790123339790),(2203,22838438765497269701870704548698073564608318398486),(2204,139103724880091),(2205,2596440616365502776576458533101593),(2208,1135039613222314153),(2209,337600155664730306061707620345395767804072),(2210,8043618117555973234715),(2211,8043618171433854951451),(2212,623997044361407791257596911796),(2220,102816149643417),(2221,15436791927),(2223,1080981568514555993),(2225,1035945572509343772),(2226,963872585039945786),(2228,963856092365529116),(2230,8966104026349407748235),(2231,8966117539351071154311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2012356 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27bc2fe81211351 0x64c42d83e11336 0x436c4b2891d15ca 0xc4411783bd126e) (w 0x3acc75883a11eaa 0x15fc023804f0b6e 0x179c78d82ef1c7a 0x13e08589830216)) (q (w 0x2dc2263c10b1305 0x1ed41e183bd03f2 0x1ed479c451b8582 0x17f45bd46c38582) (w 0x155440785ef12ae 0x11c5028a1f1856 0x22461278ff48f1b 0x2244455cb530561))) (q (q (w 0x21c16087b50f1a 0x26840ac8c408f1b 0x1af435d8fa10cce 0x182421584970aaa) (w 0x2b7c44b8c5513ca 0x25742f7880913be 0xef20acc0870f6a 0x125c35d88918536)) (q (w 0x1ed43c681591856 0x29745c980d51e36 0x146c16085e70216 0x56602386c30afe) (w 0x19ac7d08777137d 0x182424b87370d76 0x277c548889713ca 0x1ed44ae85ef1012)))) (q (q (q (w 0x24b239bc7230582 0x15946258a0d0462 0x277c44b89e50c12 0x1cdc39182c10bde) (w 0x146c361808702b2 0x354085857f14ba 0x146c4ae85e71e36 0x5643318eb282b3)) (q (w 0x131c1e1857f0bce 0x179c177804f0582 0x42ac513404f8216 0xb0462581598e46) (w 0x15547e181ea85df 0x30ac502880f16f6 0x224c023909d143e 0x26141ec8ada898f))) (q (q (w 0x26044be897b0dce 0x2c2c0438893098e 0xef40af829b16e2 0x35478d87b50cc6) (w 0xb0408585e71726 0x131e2fb85f90bf6 0x84c1ec8f970c11 0x254c4bd89251f06)) (q (w 0x57a361c98112fa 0x131a39bc20b0dfe 0xbbe06a89ad05de 0xbbc263c24f1ddd) (w 0xb0426342ef8582 0x42746208a1e898f 0x3c6c26381590f1b 0x354027810b0bce))))) (q (q (q (q (w 0x25842fc89ac92c3 0x427c60d4961809e 0x8cc35d85e11dee 0x29c2438a5d1d66) (w 0xf0c331823b0bf2 0x2dc414d837f0a36 0x93c0858d110e6e 0x1ed41de828f0562)) (q (w 0x12744e649a58582 0x269e3bd89e51336 0x1cbc8b185c5137d 0x269c7598fb70bee) (w 0x3dec44986f7143e 0x147c23f49a7849e 0x3edc8718c410f1a 0x1aec24b860d13ca))) (q (q (w 0x273e043829b0f6a 0x2a444e7909d134d 0x225c406886d1012 0x1cdc1bf866313be) (w 0x93c5b8810b1a22 0x1ed41de828f0562 0x203c4b089a50582 0x25924b0cd112106)) (q (w 0x26964c5894f1d42 0x1ed424b86bb16f5 0x1cbc1a290e6934f 0x27943ed8a470e52) (w 0x3a844ad8afb134e 0xb0411b87b30eaa 0xa6c1bf851b0cc6 0x1ef43da8b71010e)))) (q (q (q (w 0x127c88143458b8a 0x1cbc118890b213a 0x25fc2fb8fc31f06 0x2f246f481eb03da) (w 0xd144c0895312f6 0x21c4d282c10786 0x198c28d87b516e2 0x8c47b143459a22)) (q (w 0x21b444b8059123e 0x27ec6478121025a 0x17dc8b18fc30f5e 0x7b460e868b0316) (w 0x251449f875503d6 0xf0c1a2893d1272 0x21c4d287bd0582 0x198c28d87b516e2))) (q (q (w 0x40743a540599a22 0x2c1419d854d02e2 0x1bdc386905d1992 0x1aec7bd8ef70c2e) (w 0x121c52e8eb30466 0x1642fc85fd014e 0x21c12789a50f7a 0xa6c5b887370562)) (q (w 0x3e7c28d837f051e 0xef468886630786 0x8dc11d810b0f6a 0x162090c9610582) (w 0x198c1de8eb30bf2 0xbbc26387370582 0x258409085e7009e 0x198c49e40598216)))))) (q (q (q (q (q (w 0x13c4c582ef0b8a 0x164023810b0bce 0x242c267897a8243 0x1eb46fa8ce5084e) (w 0x23c43a58a4f18a2 0x1bdc6d2877b0a9a 0x10bc2e28f7b130a 0xa6439b898b127a)) (q (w 0x146c6258eef06fe 0x4841de8d110cc6 0x164023879b0f46 0x17ba02cc2c10216) (w 0x3c2430141219e16 0x1aec29a816903ee 0x3bd43a48629059e 0xbdc1ef42ef8f6a))) (q (q (w 0xd161278d831cb6 0x1ebc3ec89191381 0x1b9a1efcff5225e 0x11c0f3897f0bee) (w 0xb3485883df03cf 0x3540278b190572 0xbdc73983bd0bce 0x386c0e7831f0636)) (q (w 0x79a1efc10b0682 0x12ac47741e7859e 0x121e32086a916fa 0x245c2fc8dcf1329) (w 0x203c24389af12be 0x121e3d78a1f0fb2 0x224c34385f9135d 0x29d2243c159090e)))) (q (q (q (w 0x224c4c884c78122 0x26ac489895b0bf2 0x26fa243c159090e 0x309a28dc9810eaa) (w 0x273448e87378c82 0x1b9c39b48ef966a 0x23bc3aa89851216 0x1e7c52e85f70a36)) (q (w 0x13c58c81e7090e 0xae408585e701aa 0x40ba0f3c2cd059e 0x17dc243c4e302d2) (w 0x29746298d1d20ea 0x179e08587b32162 0x314c68e848720e9 0x25f2243c5f70f66))) (q (q (w 0x11c4c2897b1ca6 0x332c61a4737940e 0x43bc8af91651ea2 0x1f648504755a13e) (w 0x1ca45be88930f5e 0x24f42e28c6691df 0x11c4c2898b12f6 0x1d2c7aa863f11de)) (q (w 0x1ca439b854d0eaa 0x17dc4498b7d090e 0xb3415c810b0bf2 0x79c2f382cf213e) (w 0x82c1ef811503ee 0x3d54656893c91df 0x362c44b892514b2 0x25f426884ab1f5e))))) (q (q (q (q (w 0x262c4bf890b12a6 0x1d5248cc985130e 0x1f6c5038eb31eaa 0x14744834755a13e) (w 0x12ac1f08911121e 0x11c84f86870eaa 0x13442db8eec87c3 0x26bc4af89c91346)) (q (w 0x1ca448c83e115ca 0x34721f0d09f0572 0x1ecc1f08c531862 0xb3c0fb81150216) (w 0x82c1ef85e7059a 0x11c137895c87c3 0x1ca44c18893213e 0xf842fe853b18a6))) (q (q (w 0x42c3d985e711de 0x7dc0f382cd059e 0x9be10583df022a 0x1c5429a8169218d) (w 0x131a1f0c7b31b1e 0x121c44989911626 0x3644d585f90bee 0x2834489895b008e)) (q (w 0x179c1378981137e 0xb340f383e1213e 0x45408583b9059e 0x9be10583df03ee) (w 0x225c06a8555197d 0x1ef42e289df0bc2 0x146c4a2824b133e 0x92e0858981137e)))) (q (q (q (w 0x7a465a85f91cb1 0x17e44a143e1808e 0x277c44b8cbf127e 0x1554882906107c2) (w 0x17e458043e1808e 0x255c7e1899d1786 0xf848829010890f 0xf8602384870aaa)) (q (w 0x3dfc118842f16f9 0x2f244bd86c3183e 0x1b9c49e85f90b8a 0xf844c5897f12fa) (w 0x42745158f1b0416 0x92c08580d5009e 0x3d741de837f0742 0xf7c08a81f704de))) (q (q (w 0x348424343e18416 0x133a243c9571f86 0x3bd417786030d5e 0x266c87185e085df) (w 0x121c882906121be 0x22540be898a890f 0x253c4d48ea9126e 0x17e424387bd12ca)) (q (w 0x409439482ef0afe 0x3a941e685050106 0x5a402585770466 0x1d2432d842f0a9a) (w 0xf841d985e71dea 0x8e402c810b0496 0x82c1ef81f7022a 0xe841bf8f9f1eba))))))) (q (q (q (q (q (q (w 0x9bc1de83230a2a 0x26c486e8bae8107 0x3540278f1b136a 0x3edc52e90250e92) (w 0x17dc29d85350282 0xe8419180830a32 0x9bc7ae83bd06fe 0x20e10583df0216)) (q (w 0xf7c11c81690689 0x20c62582cf0416 0x9be66b8b4e8497 0xbd408581531d4a) (w 0x82c1ef81f70496 0x92e041824f0f6a 0xb3c12585350689 0x82c1ef80831896))) (q (q (w 0x307c4da40838472 0x3fc8048f2b14ba 0x78c2ff85fb0c16 0x13c0f3815905e6) (w 0xf7c77a811501aa 0xc6c28a832315e6 0xf0c1df815f213e 0x20c7c48d6d0c52)) (q (w 0x16471e404f8216 0x34ec791404f809e 0x30fc87d405984c6 0xe8c85640838416) (w 0x1c3c52b8d1c81ab 0x4947e740ff85ee 0x9ec5998ac482b3 0xfbc1f88dc9157e)))) (q (q (q (w 0x155c75e415f816a 0x89c495815f1342 0x11c4bf8b430416 0xf4419487a70f36) (w 0x57e5c884971742 0xad411482cf1a99 0x34018803316c6 0x16bc2d281ad0352)) (q (w 0x180405a86971742 0x24948b28ebc83cf 0x26845b1820b044e 0x6b400683f10062) (w 0x1e9c3cd80471a5e 0x2b545a8424b87a2 0x92c74881af08be 0x1a5c30081e7105e))) (q (q (w 0x227c5c884971742 0x1d9c41541e7816a 0x49429441e783ce 0x38da177c5570497) (w 0xbce018827b1dfa 0x225c268887b0a55 0x16e43b289e51e62 0x26845ee91690f6e)) (q (w 0xc4179800d028a 0x18043d3879b022a 0x82c1e88697016a 0xca45a182270446) (w 0xbbc49742f392ba 0x3acc4f2889710f6 0xb3c3598d4d0f22 0xadc15a836b06e6))))) (q (q (q (q (w 0x341f880331342 0xbcc1048ac3034e 0x2d434b87a70f36 0x125c5d083d10c02) (w 0x82c0f3815f1722 0x2d0c11382230452 0x57e415895d0652 0x1d941678cf70985)) (q (w 0x3d1421e84391606 0x18040068157163a 0x177c5ac41e78d2e 0xde41868889214a) (w 0xb3c16387671186 0x3ba415b8d7b08ae 0x52c5c380310826 0x2d430081e7000e))) (q (q (w 0x89c11182290d2e 0x2c2460341e783de 0xee40f342f38d2e 0x5644da41e785e6) (w 0x252a179c9431256 0x2b8449989d102b2 0x381c75983d105e6 0x375c64f87610ece)) (q (w 0x45411382230416 0x26845a181ef0016 0x1eda0acc329028a 0xdb417ac6970c02) (w 0x79c0ac83b90566 0x2d0c2158697016a 0x1eb449841598652 0x225c177891f1206)))) (q (q (q (w 0x164c4458a5914f2 0x3acc3d387a305e6 0x25c220845b190a 0xcc4d082b5059e) (w 0x10ac34b83d107e2 0x5dc1948b430416 0x6bc0d3800d1af6 0x89c0ac82091586)) (q (w 0xca45a182290446 0x56634b80b50c02 0x180452580f1040d 0x56441541e7816a) (w 0x5664c9895d02be 0x57e1df839521e9 0x285a0acc15912e1 0xbce3a38e470a1e))) (q (q (w 0x1a5c2148e1b1469 0x28d41798f108637 0x50c0038697016a 0x2e2179c601004a) (w 0x2da472d8b0f13ba 0xbcc57c824f00de 0x2a1418d814d0272 0x1e6c58880250286)) (q (w 0x257405a860102b2 0x3dc452541398d2e 0x1a5c3008229059a 0x1ac57c8c6e8287) (w 0x32c15a431b8d2e 0x1a5c57c824f16d2 0x2a8c7238f10868b 0x1bc55287a90196)))))) (q (q (q (q (q (w 0xc6c52583450f8e 0x1e6c0a4814d1936 0x32e34b80b50c02 0x180406580b51b69) (w 0x264c0ac895d0272 0x5a45f98b208197 0x345467987a88273 0xa9416681391e22)) (q (w 0x526012802f049e 0xef40128f7b0e2e 0x1ec43b28767077e 0x1e6c58d838f0f66) (w 0x56619d8ee3085e 0xc6e012824f1ded 0x3b8c1bb88af0f66 0x1a5c02787b6868b))) (q (q (w 0x5641a2836f06e7 0x78c217879b01e2 0x56619d89930196 0xdd43d9838f0635) (w 0x3b8c0ac8aff06fa 0x32c0f1842f0f36 0xe3c57141598676 0x5660ac88f70722)) (q (w 0x3b9418dc04f0049 0x56419f43458f36 0xf5a0acc82b068a 0x56476543458052) (w 0x3bc20acc0cb03c6 0xdbe4ee84910d66 0x25c642845b1815 0x237c18f837906de)))) (q (q (q (w 0x1a5c82c8ec7056a 0x309a04bc761072a 0x25dc546866919ba 0x430c85689090c32) (w 0x3b7415c82cd058e 0x3b3406543d7856a 0x1a5c0278f5887bf 0xf7c0ac83d487c3)) (q (w 0x8f468891488827 0xd0418f82450db6 0x947398e1b0686 0x104c4bd83730f66) (w 0x78c217815907be 0x32e023879b0196 0x3f9c36d83731325 0x91418f823d1a22))) (q (q (w 0xd0c1a08e731c36 0x6e44ab4159804a 0x2b47f682328373 0xa3c5b88aa5014e) (w 0x185c07f898d0cc6 0x3ba462583730ec6 0x941de83c30d2e 0x1e04191914881ff)) (q (w 0xef407f91071ef6 0x3fe1b980251896 0x285a179c14d05e5 0x1a5c3d48f111c8e) (w 0x524566848a86e7 0xdcc6bf81391e22 0xc8c38b83bf05e6 0x3dec14f82a52292))))) (q (q (q (q (w 0x94017833b049e 0x4e616382cd0d2e 0xfbc00680b916d1 0x1a5c15b8b210062) (w 0x108c1a280b982d2 0x396c18f87472262 0x441c79180f3077e 0xb340128139067e)) (q (w 0xc405a81528273 0x199431e8b550172 0x396c68681690846 0x441c79180f3077e) (w 0x186434b8025067e 0x3dec38a88de8173 0xb3401281390172 0x1c3c46f40b9858e))) (q (q (w 0x2e4880833f1ef6 0x264c07f82c70582 0x124a05cc02502b2 0x34d207fc49508ae) (w 0x1c2c6cd41399b86 0x42fc05c41538eba 0x2edc30c8e4e8173 0x3dec0a984230f62)) (q (w 0x3d746c790951ce6 0x8f438a83a31a1a 0x3bcc19f41539a22 0x56617b8d1d20ea) (w 0x92179c515077d 0x29c249433b9e36 0x5a44dd8f090466 0xd0432d8a350e92)))) (q (q (q (w 0xecc19183a1049a 0x2b243488515039e 0xcec1678c4b0786 0x1da43868b5c868b) (w 0x3284078817086e7 0x1c7471485a70a2e 0x1d241b98763118e 0x4f425784851a16)) (q (w 0x29c05986bb2096 0xa3c5b8829b154a 0x38ec1a2823d0cc6 0x2b24348811b0676) (w 0x2632078c2cf0786 0x1a440788239046e 0x13c05c8993059e 0x9450481528173))) (q (q (w 0x42c4e083e10f86 0x264a078c0b9072a 0x2d241ba81ef0292 0x1c5c153829f0ece) (w 0xe3c1de89f302b2 0x9147bd824f047a 0x23041ea8da3067e 0x3c419d909f02be)) (q (w 0xd0a078c0b90216 0x264a08dc33f1dca 0x301209ec0f10d1e 0x4f605c813d0216) (w 0x40cc11e838f1591 0x3c405c8e25027a 0x2e451b833a827b 0x2e4085813d01e2)))))))) (q (q (q (q (q (q (q (w 0x3c60d78cfe8173 0x1a0409ec23b1c15 0x10dc21041499816 0xde20a9c0b307e2) (w 0xcee1ca8b6d214a 0x27021a2c6910d79 0x3a7c69685b11bea 0x1afc16b891486e7)) (q (w 0x270424b849f0cb6 0x2a2c3c28df515b2 0x30dc4e042d78b62 0xb5c822866b0cf2) (w 0x1e543a7839d06e6 0x41fc64c858b0f3e 0x182216bc8c91146 0x27fc48a43738aaa))) (q (q (w 0xf7e83f8c990122 0x46c1f0c2a70f6d 0x104e3a7804f077a 0x237425a82d708c9) (w 0x42b41ef841312e2 0x326483f874f072a 0xae4780907e85af 0x37b216bcc9905ae)) (q (w 0xd121efc3cb09be 0xe5464c43458cba 0xa9c76b4413a0fe 0x1e54012811b077a) (w 0x96209907f0b16 0x150a22fcc0318e1 0x4bc49789a107da 0xfb64b88115023e)))) (q (q (q (w 0xde40a48df11739 0x2c8c5048e0888cb 0x128422f4485990a 0x32c40a989151326) (w 0xb34105895d001a 0x6cc4e081490572 0xefc0bb81b1035e 0xc7c1bc8ac91e02)) (q (w 0x32145c1866b090a 0x1e7c3d187950e9e 0x942098c990b16 0xdbc5be4153a0fe) (w 0xb3c15082cd0546 0x104c3a78ee31e02 0x39e41f685e90b36 0x6cc00685cd1516))) (q (q (w 0x16c43d180250362 0x41fc0d7895d041e 0x32640a985d1128e 0xdbe0bb87950b16) (w 0x1aac48a8c2f1ef9 0x3ccc84a8f0105ba 0x17a424b836f1be2 0x257400683ed041e)) (q (w 0x6bc0d98e790b36 0x1e543a781770362 0x16c4012907f0f46 0x17444a38a8b0b9a) (w 0xfb62c58c9902a6 0x119479986ab1eb1 0xde417c831f1e02 0x94209874f07da))))) (q (q (q (q (w 0x162c0a985cd20fe 0x2d7435e43ed9932 0x38247458d950cbe 0xcea22fc7850292) (w 0x10fc22f87190966 0xde4185800b145a 0x54c2e48a8b0b9a 0x1d3c5918c990b16)) (q (w 0x41fc20983ed004a 0x54c1b8836e82a7 0x1d3c01283ed1646 0xb5a012c41320fe) (w 0x419c4a38be7041e 0x326464285970ba2 0x2684678841320fe 0x942fd895d0bee))) (q (q (w 0xdc42d641538b16 0x27ba19dcb6f0616 0x251c10782d7203e 0xcec1bc8177034a) (w 0x12742e6845b20ca 0x1e543a789c10292 0x104c83f8c990f46 0x25744b8812f19e2)) (q (w 0x942fb89a10bf6 0x104c56442d78b16 0x41fc085815305ae 0x2f2c1a04025804a) (w 0xe3c0128153915e 0xcee1ca902085af 0x341ce81b32041 0xd041228f91047a)))) (q (q (q (w 0x943a78b4d19fa 0x2bfa16bc36b05ae 0x9416b912b1796 0x29420a9c02502a6) (w 0x108c30b8a8b0cb2 0x9455a8f2715a2 0x54e0a98af1213a 0x54e0a987950635)) (q (w 0x2ac411290130019 0x245410c892f15e2 0x82c107895d0436 0x24541d48f9c844b) (w 0x25741078215128e 0x2bc484e820b0bf6 0x443c16c83ba85af 0x1d3c1d4878f0e26))) (q (q (w 0x2bc484e85d1004a 0xb5c11289470416 0x854143895c86df 0x8944a3836f122a) (w 0x3562112d09d05ae 0xb6484d436f8416 0xe4c1e18947047a 0x894105838f0722)) (q (w 0x42f44ae4225a196 0xfb62178ece85b3 0x27da0ddc6910375 0x17fc6a244138bee) (w 0x11963b08b8288bf 0x2a92242c76716b1 0x180452544878d2e 0xe7e3b0839e8917)))))) (q (q (q (q (q (w 0x32fa259c76717c5 0x1a348a044c78f7a 0x146e3ae88bc899f 0x3d1a28ec6971b89) (w 0x1a541f245358bfe 0x14ee13c8f1287cb 0x4232110c2211eed 0x1ef481f45438f86)) (q (w 0x166e3ad90988b2f 0xbba2d6c0471d41 0x1f0c84b42ef8e66 0x179e34a8dcc8bc3) (w 0x17aa305cadd0195 0x12dc06545eb8eae 0x9963de8264896f 0x2f6a32fc7211695))) (q (q (w 0x1d94186466595ea 0x1a1e3998d4e861b 0x32a0dccc9b0371 0x3dfc06546ab8fd2) (w 0x1afe6ea80ca8d67 0x113a193c723064d 0x1d6c6dd444f8d26 0x1b9e3de8cc88d87)) (q (w 0x53a38bc0471a49 0x15c4670414f8bf6 0x1c7610a8a4c8e33 0x11da3aac761114d) (w 0x398438844778f82 0x5ae348816a8e23 0x35823abc6971af5 0x1cac892478181f6)))) (q (q (q (w 0x1ea6390910c8f0b 0x40f23e3c72f2209 0x52433e47e98d1a 0x19f68948a0e8293) (w 0x307a291c2130a45 0x1ee45d748898f7a 0x217e3b0885e9117 0x43b244ac6911cd5)) (q (w 0x1e64236489f8f82 0x16ee3a985ba88db 0x21321a8c49f06a1 0x5745ef47998d2e) (w 0x229e2fe9142909b 0xea457c46314f5 0x17e489b403b842e 0x560238014842f))) (q (q (w 0x197a1ebc3d712e5 0x17dc1ef465f8ea2 0x22f611b8f3e87bf 0x1e02193c7bf064d) (w 0x1ee43d4478181e6 0x19f658c867c8f53 0x337a3a8c7511115 0x1eac23647b98f86)) (q (w 0x1efe163902688db 0x4292445d047114d 0xfd430b48a78ec2 0x17dc2728e0f0a96) (w 0x21440f489a1022a 0x231e11280250f46 0x85a464c57101d5 0x187c12142178166))))) (q (q (q (q (w 0x137407383390c3f 0x410c3e7882310ee 0x101430485c309f2 0x166410b899281cf) (w 0x26dc37a83d90b42 0x1d2c11e86590c2e 0x38c4295854d1a3a 0x29e411287a30e9e)) (q (w 0x4bc0bb88c71016 0x178210bc0250f3a 0x31144c989c10a9a 0x185c11e905f099e) (w 0x85c26286f51a62 0x225c112874f1572 0x6c400688c713be 0x40840bb909d0366))) (q (q (w 0x3cbc2634217804a 0x85c80f84c689bb 0x277c44b89c7128e 0x6940bb8225118e) (w 0x40840d981b1001a 0x5c81c4217a13a 0x14c7c683b50e7e 0xfa61f484169047)) (q (w 0x131a43bc6511649 0x407a463c9df112e 0x231e463854d188a 0x8941e1823109b9) (w 0x24434344dd9536 0x2cc7d1468787b2 0x225c26e48ef8d2e 0x1a1c295891510f6)))) (q (q (q (w 0x34477899307b2 0x26dc37a84c509d6 0x894012879d0c2e 0x9ec09785192042) (w 0x271c11e8c69128e 0xde4147838f1536 0x25c410b874f06fa 0x7b226ed09d02a6)) (q (w 0x92415a8087118e 0x8f454d84dd0d2a 0xa3c634838f128e 0x4bc4e3837906fa) (w 0x8943d1874f042e 0x85e0a98971213a 0x185c3a785f71e8d 0x137601290211c1e))) (q (q (w 0x212a10bc2171342 0x3aaa343c79d0f2a 0x17ec13d800d026e 0x212e84e9021035e) (w 0xdf2463c2270409 0x25740d7874f1096 0x212e84e9021042e 0x4c46ae8bc717b1)) (q (w 0x943a7884b09d6 0x257481081af0bf6 0x8f2098d09d042e 0x144c30b83cf07d2) (w 0x1bbc5e38d31164e 0x9ec01284850dea 0xdf4259828f0bf6 0x85c4ae81af0e9e))))))) (q (q (q (q (q (q (w 0x1eda1f4d09d2042 0x17ec3a78513974a 0x1eda425c95d2042 0x257481085fb0e9e) (w 0x26dc7978f4c91df 0x377c5be88f79326 0x23bc34b82a30d22 0x3e4c08a879d0f2a)) (q (w 0x2bc1048da90062 0x9ec275800d1096 0x268409885fb07d2 0x6bc1be822509ba) (w 0x4274810821712ba 0x1bba098c0250e9e 0x12cc01284851752 0x408410b895d213a))) (q (q (w 0x3faa1f4c1310e9e 0x34057838f1536 0x138c5d3827b1756 0xa3c09883e909d6) (w 0x17ec0d784b306fa 0x4274810821712ba 0x2b42098c0250e9e 0x2e947e442178a26)) (q (w 0x1376567813087d3 0x1bbc01a871304d1 0x218417784c507a2 0x225c2f083b084d3) (w 0xad413b826910f6 0x342ab8251056e 0x7f47e489930c2e 0x54c30081ff12e2)))) (q (q (q (w 0x24bc0d58131044a 0x13740d381af07d2 0x7f63a780250a32 0xc4c28180dd0e0d) (w 0xd3c34381630666 0x156c3ce87a3024a 0x236c44188390ffa 0x2a5415a41ff90f6)) (q (w 0x2bc128863b0e26 0x1d3c00689b70dde 0x264c1ec8131004a 0x149c1e884c51c0e) (w 0x27142ad81ff0a52 0x1b043ce8277042e 0xd64098876b044a 0x14640d383e90356))) (q (q (w 0x25c4092874f004a 0x7f47718153035e 0x7f609884dd125e 0x85e09883950965) (w 0x1e3a134c83103f9 0x943a786ef21ca 0x89c73243b18262 0x7f41348abf0967)) (q (w 0x9a60fe827b1c86 0xe641f480af16e5 0xddc0d38abf073a 0x4c4012874f06fa) (w 0x9dc3f6823c873b 0xfa438983b087d3 0x4c41cf836b03e6 0x3b721cfc025073a))))) (q (q (q (q (w 0x185c128839f1d2a 0x4c400480af1f92 0x9a4012874f03fa 0x7f610b8519073a) (w 0x1d3c0fe8abf1531 0x207436241fd8262 0x29448148616842f 0x4c40128ad10e16)) (q (w 0x102c06e821684d3 0x1d040b1833309fe 0x9a44e2834f11fa 0x182430685b10896) (w 0x1ff441c889711b6 0x1e54430888310f6 0x2bc4112879d0f46 0x54c0fe8971024a))) (q (q (w 0x37463142178aae 0x58c19982ef080e 0x1ff441c887b02ca 0x112c27c88e511b6) (w 0x1bdc4fa84770e7e 0x1d3c4e286ef069e 0x1b043ce87a30f2a 0x2bc42bf8225004a)) (q (w 0x155c0a98971024a 0x1314521839d898a 0x4c4012874f042e 0x173483641fd83fa) (w 0x2bc4098802504d2 0xe7e41e8130842f 0x7f60fe892f044e 0x7fc1ad88390769)))) (q (q (q (w 0xe7471888111106 0x1e743cf87a30f2a 0x1dac11280250d82 0x25740a989710262) (w 0x40c20ffc73503fa 0x943858269042e 0x7fa10bcaf10262 0x439437741ff869e)) (q (w 0xd6e1ca837908ca 0x14641ad87130f95 0xd6e09880250e9e 0x208419c861f0e75) (w 0x1bbc3e880e30dee 0x131400c8349069a 0x14a40bd81791046 0x214446e8acb1c62))) (q (q (w 0x12d441c887b13ce 0x182445188971136 0x251c10b89c50aaa 0x1e543a785b10ba2) (w 0x94360879d0f46 0x2bc428c8131044a 0x25c40fe895d025e 0x16a210bc15306b6)) (q (w 0x373c0bb89930bf2 0x2bc43d1874f10a2 0x43a4073439d825e 0x12a443a873f04be) (w 0x14a4304860d0b7e 0x29e444b873b1c62 0x202c4ef89e7106a 0x8b448a8947073a)))))) (q (q (q (q (q (w 0x1e743d187950462 0x2bc42bf80250d82 0x25c2073c555025e 0x27142aa815303fe) (w 0xd6c578821704d2 0x16fc3e284a883ff 0x2374304860d011a 0x220c43d84b5112e)) (q (w 0x1e84293817b02f2 0xe76097879d0f2a 0x131437786f701cd 0x8b448a8947073a) (w 0x15540ff892f0462 0xe7c11280250e9e 0x7f44ae815312e2 0x2bc410b8269138a))) (q (q (w 0x17e456340e786b6 0x152c0d48c8882a7 0x13942fb916d171e 0x7f634b8e508353) (w 0x1c4c57887cb0261 0x2bc40fe809f08ca 0x268409880250e9e 0x17dc89c41ff81ce)) (q (w 0x39c4d08e0f0c2e 0x39e0ff8131004a 0x1a02098c6dd0a81 0xc6a0ffcd11175a) (w 0x2ec210bc9c50f82 0x448c4ce422582ee 0x364a134cda708fe 0x2dc41e0431b8746)))) (q (q (q (w 0x16ec49c435b8582 0xe7e7609144873b 0x16611c8059042d 0x85c32c8f2719f1) (w 0x259202cc0590763 0x1a541e243e99db2 0x108c7ee8576880f 0x3c9c6de834302d2)) (q (w 0x91430b875d156a 0x344411e83b10b0a 0x433c10b43b1842e 0x137684f87c30ed6) (w 0x3fbc17b8bb7080d 0x2e423582391b1e 0x101e10b8343067e 0x85c02c8fef1e51))) (q (q (w 0x3d7478083b089d7 0x101c11e43b18786 0x13ac02c8d11049e 0x1d841f040598762) (w 0x85c1d8811b0216 0x9bc6ff405980b2 0x1a546c18e1b0236 0x1d1a137c217049e)) (q (w 0x161418f8e5b224e 0xcfc13780592292 0xef21d8c2170236 0x46c66b88df1cbe) (w 0x85c13783b102b2 0xcfc1a180f3001a 0x225c43482688763 0x27040a38df5093a))))) (q (q (q (q (w 0x1d8c7598341001a 0x263477b86630db6 0xf0c55d83230416 0xab415287b7077a) (w 0x11ac4498059010e 0x3bd412682450172 0x85c027826f0762 0x1ec4621800c828f)) (q (w 0x8f416083bd16e2 0x934122821702b2 0x51c13786170762 0x2df447b89a0828f) (w 0x35fc0998b1308d6 0x45410582cd001a 0xc8c1a083bf077a 0x13740a38ef71fce))) (q (q (w 0x9bc77a80b900b2 0x4ce1d8824d042e 0xd0c7068e8d1de9 0x11ac0a681478682) (w 0x4cc00382170172 0xab61118f8a84df 0xec6027826f22b5 0x1f6a1f0c2ad0265)) (q (w 0xf847598b7d1056 0x137452e804f0762 0x2e4235889300b2 0x459439787368763) (w 0x101e449898112fa 0x281c877910322d1 0x454203804722b6 0x42745578ac1044e)))) (q (q (q (w 0x224c02c84dd16fa 0x4cc0d680b908d6 0xf841d885fb04de 0x4272137c3b10bf6) (w 0x432489a43b180b2 0x3a1c21443e18e5e 0x1ca411c8a75022a 0x16426e82172292)) (q (w 0x101e05c846b1126 0x5041e785cf1a8d 0x383472a866511be 0x5643b184e51ab6) (w 0x1c10b80b908d6 0x268420386170266 0x11ac44989b707c2 0x11c26e826f0762))) (q (q (w 0x43fa0a0c0b90122 0x21b425a87af0bde 0x566023826910e2 0x85c05c846b028d) (w 0x150a0a3c133000e 0x7b44ef889720e2 0x5040ac8147022a 0x11ac5be83b11126)) (q (w 0x244023805909ba 0x257448a89c10172 0x506027898304de 0x5a43a5863f18cd) (w 0xae43b382331d66 0x8f455d89f30342 0x27041ea88c1048a 0x2e4099805904f6))))))))) (q (q (q (q (q (q (q (q (w 0x85c0a0811b02be 0xdd41dc8aba828f 0x2b0c13d82ff048a 0x85c0af811b00b2) (w 0x51c09981ab0216 0xb3455d410b8282 0x42c10b811b048a 0x15dc20981da8283)) (q (w 0x33c20e89db142a 0x1e422c874b0096 0x2a1411e870d0556 0x3bd412283232292) (w 0x26c0a0800700b2 0x8bc6ef83bd0266 0x85c16683c30462 0x9e41d740798216))) (q (q (w 0x8bc03c8515055e 0xb3404d83bd0786 0x504085813300b2 0x98c1918a8480b3) (w 0x1e677a82a7054a 0xf0c03c82f311bd 0x85c02c820b077e 0x2edc1e240598266)) (q (w 0xb0446f91011cb6 0xd0c625869515ae 0x85c05c846b067e 0x16602c824f00b2) (w 0x1e610b811b0fbe 0x3a6a085d00f10ed 0x46e0068caf0606 0x5f4099c5c50e39)))) (q (q (q (w 0x255c48789410f7a 0x1f5c2f841419352 0x4ca0a3c3d90e5e 0x256c48989450f7a) (w 0x25f2099c9bf162a 0x1c6409981470282 0x31401084c10466 0x18fc620823f092e)) (q (w 0x41e40438e7d0d76 0x198c5b8828f0536 0x2f9c05c846b046e 0x2b240278bad0d22) (w 0x1e41678c4b0786 0x4ce02c842f042e 0x35fc4d484c71281 0x7b44ef8897001a))) (q (q (w 0xf0c1058be70372 0x335c0438059059e 0x50610b8341022a 0x14642bb83cd0d05) (w 0x26c06286bb0282 0x1d242a681690466 0xecc19183410cb6 0x2f9c34883af039e)) (q (w 0x1e416783c31592 0x4cc02c842f042e 0xe843df823c8283 0x11ac66b81412212) (w 0x16456486910172 0x12e406741418266 0x9f475280611a12 0x1d240b4804b0466))))) (q (q (q (q (w 0x73c1d083230682 0xacc588824d047a 0x1a440998141056a 0x1e416783c31592) (w 0x1aea025c21700b2 0x15dc1e684c10d06 0xd0432d8749029a 0x8f40e783b30646)) (q (w 0x1a4405c846b16e2 0x2d5c11382291592 0xb3c1e1804b0446 0x16410b8be700f2) (w 0x12f4473811a80c3 0xa6c35d8ccf1bf2 0x2a41a081cf047a 0x18466b81f503e2))) (q (q (w 0x12c114822316ae 0xb3c5d68ac90786 0x11ac02780790d22 0x85c02c8be70172) (w 0x13e346810a8097 0x3ec202cc4bb016d 0x35543bd40618d2e 0x157c028838905c2)) (q (w 0x250c4b684990aca 0x10243de898f1256 0x2e61c4894680f3 0x279430480791bba) (w 0x2a4444b89c70f7a 0x3074025880913be 0x43344c18eb30d82 0x42e025895080f3)))) (q (q (q (w 0x25c208dc5ff12b9 0x2aea099c521194a 0xb340a0c2b50492 0x21c7f489111356) (w 0x28ec08f8f9b0e62 0x12d4099892b12da 0x281402586091146 0x43342fb87b51fee)) (q (w 0x3fa20a3c5ff0236 0x24ac4b6811f08ca 0x51c0258133136a 0x228c25a8dad0bee) (w 0x17fc08d90cd0c12 0x22142364133928e 0x3b2a0a3c79f135a 0x4cc4c9414d8096))) (q (q (w 0x4ce2ff814d0bfa 0x14cc60a8af712d1 0x31343288927127e 0x2e5c62089ad028e) (w 0x12d42fb85fd0266 0x46c86686091146 0x5fc23641338bfe 0x1bfc4a341598f3e)) (q (w 0x39ba0afc20b041e 0x51c0c989830736 0xb144d6879f08da 0xeb44a34169972e) (w 0x57c0b490710b72 0x57e4d68b97058a 0x19dc519851b079d 0xfac1fa8f671a72)))))) (q (q (q (q (q (w 0x2ba412486b906a6 0x5a63da86550596 0x64c4c183970619 0x1e7c236814702ee) (w 0xc6c8388fcb135a 0x31040af8169047a 0x17dc3da87b3172e 0x17fc2fe895d1b5a)) (q (w 0x6e65b385968343 0x264a0edc4c50b21 0x258a0d0c5fd0342 0x24844ac89651b5e) (w 0x24ac08f896c842f 0x24dc59f8978848b 0x2cfc4b6424d93a6 0x98e2db892b1366))) (q (q (w 0x151c013c02702e1 0x3f346f24269827e 0x9ec3da87b31036 0xdfc1c9888c84df) (w 0x1e04134800d04de 0x3b2c51889fb11d6 0x3c6c2fb90210bfe 0xdfc131877a84d3)) (q (w 0x932137c24d1e36 0x3c6c4fd88db04c6 0x125c46c424d9d96 0x93486589e518f6) (w 0x236c475826904de 0x381451889fb112e 0x17fc2fe87b51d96 0x356c78d83cd0342)))) (q (q (q (w 0x138437585170dee 0x1e0466985f72042 0x1ecc6de83cb1406 0x544a742638096) (w 0x9a64da90a31316 0x31ec44b8bf513f5 0x423c2db90a284df 0x3d6c76e424d849a)) (q (w 0x130405b826f0d7a 0x1ed446f804b21f6 0xb865a9827c854f 0x46a179c7b50566) (w 0x40842fe87b300f2 0x43c403cc5ff0bee 0x237c15382f3010e 0x408478d81a10bfa))) (q (q (w 0x17fc0258ecb0bee 0x1bdc6ad81a1049a 0x334c2fb90210dd6 0x151c00580090bfe) (w 0x280c0258e0501e6 0x9363d98dbd09c2 0x5c40b782310091 0x307464882688093)) (q (w 0x408478d898312ba 0x21a43888a1082df 0x1dec47988eb0fba 0x21c021816f0fce) (w 0xdfc14d82990042 0x8c47ce816d06b6 0x8dc02590211e36 0x10e5fa87da8043))))) (q (q (q (q (w 0x38240b6c6b916fa 0x2dc76e82b30c62 0x408478d80211bd6 0x237c1e8804b1d96) (w 0x1bfa010c2370f6a 0x3acc010416f845a 0x9f46f0402182de 0x93446f8021047a)) (q (w 0x2400580f30a8e 0x17dc2fe804b1c0a 0x36f41e581a10bfe 0x280c16f8d5b19a6) (w 0x138437585170dee 0x3792010c2630f66 0x1ecc2f1837f11be 0x9ec1808ecb0f6a))) (q (q (w 0x17fc5fa89c71466 0x174c4d683010342 0x138437586f71ab6 0x280c01082630bee) (w 0x311a010ccd30f66 0x9364ac892b0426 0x98e1058edb2199 0x9242f3826b0b19)) (q (w 0xfac6be854684d3 0x1ecc36683cf0dc2 0x280214ccdad0f6a 0x15944b88727069e) (w 0x151a153c92f138a 0x4162179c6eb0e86 0xbfe11e87b50f66 0x9a62e987b504d2)))) (q (q (q (w 0x99c11e87b31571 0x1bd429c86370c7a 0x9a63da87b304d2 0x328416182971a2d) (w 0x3c540df827900be 0xc0e0348a8480bf 0x26c25f889108d1 0x1ec1818071054a)) (q (w 0x18f431b8267047a 0x1ee0c9898280e3 0x174c5fb80710019 0x8432b83cf00be) (w 0x18dc133823d0ca2 0x1bd427485390c7a 0x17fc6d682690f66 0x17e3da85fd0bee))) (q (q (w 0x27046c288b917f5 0x16cc7da4071935a 0x2664811873d0b6a 0x2b7c038898f12d2) (w 0x22fc47d89e715da 0x2c644ae898313f6 0x295431f83ff0ca6 0x19ec1d3879080e3)) (q (w 0x1ecc03883cf0137 0x99c11e876b04fe 0x14e43da863d0c6e 0x17f42fb85ff098a) (w 0x391402580e717ea 0x1bd437686f700be 0x840d08dad0f66 0x12c183405f84d2))))))) (q (q (q (q (q (q (w 0x9a402f84e900e3 0xc0e68f878a84ff 0xa9a179c2f30c6d 0xa9e58c8a5515e2) (w 0xcfe7608a611839 0x19541368171054d 0x18e438586f7047a 0x8dc862866884db)) (q (w 0x18f4299870b04da 0x6842ff85f70f6a 0x12c70280f301da 0x9fc375805f04d2) (w 0x1645b8426d8f66 0x413202cc23d1bce 0x19dc3c880590caa 0xa6202cccc3079e))) (q (q (w 0x164124823d0136 0x17f43da870b04da 0x17fc37580211b5a 0x3814079800b0012) (w 0x9a413f87b30096 0x1ecc179405980be 0x21c03c409b8f6a 0x1e63da8b71074a)) (q (w 0xefa136c5332231 0x11a415880c5051e 0x2d3c05b807d0586 0x17fc6d687b51df6) (w 0x9b42fb85fd0886 0x195c11e83cf0136 0x3cc02c8c5b1a36 0x12c70280090016)))) (q (q (q (w 0x1ecc134805f04fe 0x7aa02cc0210f6a 0x1bd202fcc1d228e 0x159a03ec4e9060a) (w 0x3cea04dc6270806 0x1643da82530056 0x110a134c2370096 0xb04455426d80d2)) (q (w 0x9a6134827f8f6a 0xa66004800b016d 0xa9e13b82c11b0d 0x1ef410a849f0fb5) (w 0x31cc4e39071122a 0x3b2c810895d1326 0xbce51d895c8587 0xe6e84f88bd1e35))) (q (q (w 0x9a411e807d0591 0x2422164c7b30f6a 0x25444b689792082 0xb0a1d8cecb12d2) (w 0x1640d085fd0592 0xb0e2ff804b0bee 0x26fa164c7b50735 0x290487e42d585aa)) (q (w 0xe6e2ff8f1904d6 0x293c8388df51325 0x27047658c730f1a 0x17dc2fe823d0736) (w 0x8f21cdd09f0bfe 0x3f8c38f839b2172 0x8402582690586 0x643e2426980b2))))) (q (q (q (q (w 0x5ac87082988587 0x251a1cdc2cb0566 0xf565a283b3984a 0x3814005827d0735) (w 0x2cfc49783d5098a 0x2bb447d8adf13ce 0x25c44c189c50f82 0x1ecc2178af10f6a)) (q (w 0x17f40d089ad1462 0x8411e85ff0bee 0x1641348fe30e16 0x445433c8cbc8043) (w 0x1ecc7f1870b0042 0x9a402c8dad0f6a 0x12c7f140218096 0x2fea010c0210dee))) (q (q (w 0xe6e6fa849d08f6 0x11fc4de90050135 0x11441cd84031826 0x22b44378bfb0d52) (w 0x12744fd88bf11f6 0x293c6fa87b909fa 0x26e5788a31143e 0x103c4d98e750acd)) (q (w 0x1ee404d84fd0e72 0x28c450f8a4f1bea 0x279c33e439b95e2 0x2c6452a8a3111f6) (w 0x82c1cd43d595e2 0x574688823d1da2 0xf544e0876b0f6a 0x1bdc3858b1914aa)))) (q (q (q (w 0x2e141de439b9fc6 0x3c6450343e18f22 0x2fec35387390572 0xffe24e89fb117e) (w 0x1cec10585650135 0x279c15c86a10786 0x2c6452a8a3111f6 0x83c4a2409b95e2)) (q (w 0x1ce43208a0712b6 0xea41ff809b0d52 0x22fc3b5849d07c2 0x2bc458c8a3113f6) (w 0x36b43da87b314aa 0x68428c83d51382 0x17dc2ff86f70e16 0xf841d4811c8137))) (q (q (w 0x26c4d9849d0736 0x287c4078dad0f66 0x14644e089fb117e 0x29540d080591462) (w 0x3f8c3858af11632 0x17fc13480210096 0x83c00a409b8bee 0x249c612893f0b72)) (q (w 0x25a44bd8999167e 0x279c04d8955131e 0x1c2c58c8a3111f6 0x12c52a8fe30dee) (w 0x17dc2fe8af10042 0x9a402c81a10bfe 0x863ad8120802b 0x9a202cc7b31579)))))) (q (q (q (q (q (w 0x85a00ac0150f96 0x229486e409b9556 0x3414099411d940e 0x31ec5278a1e8243) (w 0x85e0258a548267 0x8f417f80790c49 0x9fc317874a80f3 0x8c40b642698ae2)) (q (w 0x1ed43128a630536 0x3acc1608a5d0096 0x6842fe862f1e36 0x17dc17f85ff042e) (w 0x5411e861704d2 0x203c7268a1e82db 0x9c44c1805f067e 0x297415a82b1010e))) (q (q (w 0x15ac62b427f9e36 0x9fa19fc7b30a5a 0x85c0d087b502da 0xb0417f804b0bfe) (w 0x8f430b82690bee 0x2aac1ce416d802a 0x5b44ac896512a6 0x1ecc03c82691e36)) (q (w 0x8f40d085ff0bee 0x5430b804b05fe 0x245403d871c80f3 0x8f4331807880f7) (w 0x5b610586fe80f3 0x82c0b682ff14c5 0xef203cc23d00f2 0x1e41d38791052e)))) (q (q (q (w 0x1e611e8dad0f66 0x5b6662829b189d 0x436a10bcea703d5 0x218a08eca07023a) (w 0x9a64c7899b21a6 0x196420b85330e95 0xe6e2db899a84ff 0x5403c81690c2d)) (q (w 0x151c270811282d3 0xcfc1fa804102e2 0x33b41b280b70532 0x378413f8d39056a) (w 0x1ed41d786171ea6 0x3d5c11b85ff0bfa 0xb1c1de80151006 0x3d4c77f404180f2))) (q (q (w 0x2de11b87b50c2e 0x5416380411e02 0xe54504404180f2 0xb1c05b411380f2) (w 0x1e400a8113016f 0x5405b80788227 0x2574109892e816f 0x1e413f86168533)) (q (w 0x3acc1374015802a 0x472137d0211d96 0xefc1178b7d17ea 0x54131826f0726) (w 0x1040b481a10bfa 0xb242ff804b1d96 0x44c2fb902100f2 0x562ff895d016e))))) (q (q (q (q (w 0x4ca020cddd1249 0xd3c46240b79462 0xfe46c7411d9366 0x546d687b316de) (w 0x29d40c88d4a8267 0x47c89d8bc315d6 0x409457283bc82d3 0x540998d1d0a5a)) (q (w 0x274a131c7c30f7a 0x1ecc131826f9aa6 0x1ef400a82391b5a 0x1c4c4e942638f82) (w 0x1f04131827f8e1e 0x253a131c0150f7a 0x216c290891d045e 0x24dc1df911b023e))) (q (q (w 0x14b42b890251a62 0x26d44bc899b0a9a 0x17f40998d1d12ca 0x98c00a85ff0bee) (w 0xd3c81081688267 0x259418786c10426 0x8c42c14169936a 0x3acc1a8891d0593)) (q (w 0x428c0b489371eaa 0x25944da89791336 0x534099826f16ea 0x17fc2fb85fd0f66) (w 0x5411c81a11b5a 0xd4448e413384c6 0x26d47aa82311d66 0x3d841178eb282d3)))) (q (q (q (w 0x436c1a789f508ee 0xefc1058169126e 0x25944bc899b2146 0x1c4c191827f1d96) (w 0x17f409986f70e1e 0x540d085ff0bee 0x1d4c59f892a8267 0x225c44d89fb13ce)) (q (w 0x3b2c3b58cc70762 0x9be191899682d3 0x1bdc1378e2d02d1 0xc8c1df820b0e1e) (w 0x9fe71689fa82d3 0x2df44f288972042 0x3d541188ac91d66 0x6842fb85fd02d2))) (q (q (w 0x4cc765876b04c6 0xc8c1df820b0bfe 0x24464a4169802a 0x2b244a6891b16fa) (w 0x26641df8f550462 0x228c25a8f9a867f 0x9bc1a8ccc71236 0x25dc4cc833f126a)) (q (w 0x82c0b489631366 0x17f43878323077e 0x1dac13180150bee 0x5a62ff81331d96) (w 0x24d410983511331 0x3fa473d898884df 0xef41bf838f0742 0x84c08f826f059a)))))))) (q (q (q (q (w 0x258c4d98977126a 0x932137cecb0ed6 0xe3c1d08a5d1d66 0x21340cc8a5c849b) (w 0x3aca0ccc213140a 0x218c12681990a7e 0x1dac109811f0aca 0xef20ccc7271d96)) (q (w 0x9362db8a8905ba 0x9341bf838f0081 0x1d4c4fd8aed112e 0x3b2c39381991256) (w 0x37744b3404184de 0x39320ccc37f071e 0x9363b58ddd0a7e 0xde4377817703b5))) (q (q (w 0x664126896705f6 0x165c44b889914b2 0x1d4c109856510c6 0x1044b689230b6e) (w 0x9fa020c26f1d96 0x3e6c48841998ea6 0x12d40cc896d1256 0x43ec66388a3112e)) (q (w 0x9bc765876b0082 0x2a0c10982688083 0x3b2c3b58041124e 0x159447a895e8083) (w 0x2aac49087530106 0x25544ac8f0f0136 0x1dac3d9826f0082 0x1ec4c940419d96)))) (q (q (q (w 0x3b2c2db8121045e 0x14b481283bf1a62 0x4cc0b480411a3a 0x17dc2ff81a104c6) (w 0x26b408d80150bfa 0x1444bf40418bee 0x244203dc2df05f6 0x1f6c38e81d9214e)) (q (w 0x250c4c78a5d073e 0x20c1c780588107 0x250c03d86ef09d2 0x17fc2fe87b312b2) (w 0x547aa8eb30342 0x16203dc76b0bee 0x16617d838f1bfa 0x164427b80e109b5))) (q (q (w 0x3fa402f81e50b12 0x102450f888f101e 0x20e43187530fb6 0x1ec041839d12a5) (w 0x6843d986c10a32 0x3d5402c876b1d66 0x2fd42fb85ff002a 0x2a4c0998ecb04c6)) (w 0xb642ff81690082 0x542ff80411eaa 0x2b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(2,2877773149089082458118),(10,133605629812918),(13,2596433186307452462687031917133856),(15,127242025229758921382625287),(16,2596440616365502790089456438468622),(18,1982587),(19,7969889740291080093831),(22,999917878961627271),(29,46524764912514075155380629188968103953),(33,5030488230570041872227642236190752),(35,516155),(36,65289373713508319360090246),(37,183),(39,9298280541963484111024),(40,562982392370028573),(45,124824321182498850242396171),(47,708167595791297905581151739918),(48,113811266027659),(56,102266662445202),(60,1094497319427408040),(62,9224466535823470715027),(64,544755278406032920444406988938),(66,3991994022093162792976291258357423073951023175),(75,626470203618866013515160010894),(79,1094496220117393614),(80,623996742093050392252958212264),(81,7933036814230610911367),(91,2765619113909524876326155699463075916467912736),(92,85770296074299),(93,3167086949730206889318536343312767618132377617),(97,134700644655253),(101,639039),(102,62871558931738411075223692),(104,968376734893449351),(105,7674638252319962153096),(106,1139548161390280885),(108,37782289530698984778358806),(109,28110329535413350150782982),(113,34456525915544701768908806),(115,1458299),(116,968372336846889098),(117,1094495120471548039),(120,986406528444940447),(127,8781650092016235233422),(133,10603642910),(137,1139544311354548404),(141,14967037982),(142,5030577357718697529698633554067481),(152,74055672591455035493900486),(156,4908660073610057478252615579451414),(158,9335142475223409205418),(160,1071983717457985678),(161,113810124972171),(163,65892213053098428876455967),(164,8929305125891811532982),(166,1294399),(167,986376289995833478),(169,16779010255),(170,963870386419859607),(172,33551086105086521103343645),(175,619041958772665460661265489951),(181,8892380108697233653930),(182,1139547611231649965),(183,11611119769),(206,102814874558598),(212,8966158071747717619862),(219,9150666051479267631272),(220,2596457950851595102702295866343456),(221,132503433453707),(228,14942218493972044701702),(231,16174719155),(233,1071968323556950155),(243,113810192195731),(244,10551816850933027127318),(245,10551816850933027127310),(246,10551816850933027094542),(254,16778977487),(255,1139548160584827084),(256,69822365917216961224359999),(262,86441553801714655652192281),(264,1099011914909499443),(267,316939249376847164780711198734),(271,1071958975426150439),(272,8117283551094550700171),(274,1126002722791047195),(282,222104838832168),(290,8043600154838469697559),(293,103367511405016790554042393),(300,673463562802440916150167601159),(306,4612208486017848016928),(310,119860593516687),(322,11585104777371481120794),(323,16979845277),(324,8707854109071897878667),(326,98967926169768),(332,10604445729),(339,8781686109816594210984),(342,122056462278795),(349,10805829656),(351,8781636581767243153550),(353,1751939288917991434),(356,1253521),(361,12081045649),(362,1135033562149388407),(363,122608029753377),(368,102266393944202),(374,480520577804869152488502464714038332555327),(375,1540278906014588953),(377,1288116358537748494),(378,16778911903),(382,9003105606938620502163),(383,122608097329320),(385,1139548161054572717),(390,1094478076094775450),(392,12148007069),(397,1139548160987463861),(402,1099011914909573335),(403,36876702119275416187813944),(408,11437733490063571353655),(413,119859452534907),(414,6774874518287027485022052459667470),(418,1121528812326486185),(425,1135039612752101545),(426,94569275580573),(429,130853494849678),(430,11585104750433446281258),(431,11585104750433446281242),(432,11585104750433446215706),(433,11585104749883086422042),(435,1121529362753675410),(436,12550832296),(439,16980074529),(441,12987084355170455969824),(461,1135020362036895822),(469,76472675473257231524511897),(470,76473782548160513968545949),(473,16979795996),(474,11437373169657520209951),(475,1117024663345430617),(482,1090001967211135142),(483,216059672625224),(489,38689980051126132234518550),(491,23112782560155340022471221331534349391944705556512),(493,13892731023),(494,12322888955985366491143),(495,1139531116678127770),(496,7464553207369674258485549325992016),(497,136903694917813),(498,127005405356167),(500,9297870661063897899023),(502,100066162245695),(505,1071983720075485319),(507,71939609680763667063554182),(510,8781650092566124880007),(521,1094495670428688586),(523,136904701427881),(525,340319257440169372402801757672431520317462),(528,999912930287337614),(535,16174530623),(537,8781623074816718921863),(538,6774597181632231059923805372219462),(551,614091710584567810178229362838),(559,1094493471136538771),(562,139104597278907),(566,302090920671737873596489654298),(571,36574359997412068204937248),(572,846786654278452288556441452559),(574,12322920481182758551566),(575,12322920481182758518798),(576,1427413770109361527243751217473391537794039839),(578,990912328639144095),(579,113811266027679),(581,113810192195738),(582,936862535504150670),(583,1085495067505451184),(596,213310893596689),(600,116562259992721),(601,122056462246023),(602,3547423),(603,4464580474837332598801),(607,131955422773392),(608,117112015798416),(611,1585335794216992797),(615,138554640228521),(617,6715326496793754263686),(619,14352084853336527945734),(630,4908912643605202259443826875285704),(640,8523382168583599734931),(654,999912930287337611),(656,38688983931440402878668822),(657,316948317427429553549938515993),(658,12618104419557713788998),(659,12618104419557713788950),(660,12618104419557713690646),(661,12618104419007622332438),(666,137454457381023),(669,132502762283147),(671,12617752721),(691,36271058496239748084465688),(700,136354006220952),(701,511805950012342415712714069789440450592840),(705,1310865),(709,16242131067),(711,316949525689166382076667707424),(712,12765696388745191374874),(713,12765696388745191309338),(714,10588980587497104424986),(715,1585335794418778144),(717,1558295503815794717),(726,10551803340134145040398),(734,224308761436232),(739,37480131907821365445066780),(741,121510733349021),(745,127008761372807),(746,136904701657257),(749,138553297944732),(750,1585329197147226129),(752,1585329197147611168),(754,7140032177226189398194074075979808),(755,127558852821161),(756,316940458302666779409885904918),(757,34760233285634986286137366),(758,856689267197407851383156326406),(759,10551947470165694996494),(760,12322888959833724805134),(761,1012721393541556220450100715534),(762,323987199351426540033887986189674838433814),(771,1585337443753328720),(772,1585337443753328672),(773,3246942243583560917006),(774,1585337443484827680),(775,309521584107388850967010287633),(788,1974432),(804,37783396483989687744757812),(806,62481017786297585044886326282075963464),(811,9187550532427432255689),(815,13651153631026661179442),(816,76473745663675170307776664),(817,1417373),(818,9224371956933029675147),(820,74962256325246109491724454),(825,63140926257734657715737494368144728136),(826,309519165997612324659009060904),(835,113643565487816607464349721),(845,37783396492999086425473112),(850,36574286196933771584536624),(853,279796514099209852773021655054),(857,31133086873890826404233238),(863,299615645461891783584133873686),(865,38688983931451399874019357),(866,14905523218638552064018),(867,9150634513636217192607),(870,9335178535360402260172),(871,37783101318067910724976692),(879,27808651527885493341773846),(882,121510666248348),(883,37783433390979287056089120),(893,16174768296),(895,11611144349),(900,61816606602597945616106508825641254994),(904,1504334222239252494),(907,316948317427429538154762461206),(936,37783396492987540009615392),(938,76472601713312430122303634),(939,8191336267258549878922),(940,1474720),(953,136354877808745),(956,12765561280206010277917),(962,284752808613717738307371589654),(964,69518842983037267937263648),(969,1974333),(972,74961997980743887515541642),(980,37783396492997436956704830),(982,12987016785231180177425),(988,36876591438802726989316128),(989,2474746160557867057792241581309974),(994,213856219643910),(995,316949526094981240349438492694),(996,216055242899462),(998,213308745809960),(999,220457719136328),(1000,222652312666118),(1001,224851335921670),(1002,224853617901608),(1004,3481969),(1005,316949526648482644501373370400),(1006,3547451),(1008,218256548134952),(1010,15938563407515485061182),(1012,8892380109250009637034),(1013,316939249376784114384988389388),(1015,3547409),(1018,3318037),(1019,3350805),(1021,3514649),(1022,3547417),(1023,3416349),(1025,1286297),(1026,3547421),(1027,8596691704486078046240),(1031,3514655),(1033,3187043),(1034,4427475311459307946008),(1035,1751956332824813574),(1036,7464233779847732961745848897241160),(1038,222656742391880),(1044,3350827),(1045,1523775),(1046,3186995),(1047,986404327542382734),(1048,999886538786676886),(1049,2892087),(1050,3449143),(1052,3547447),(1054,2072736),(1057,3350841),(1058,74962330121229603585056975),(1059,3416379),(1063,136355885244595),(1064,10551929453568162258970),(1065,3099395317538511470598),(1066,4169378540207890579470),(1067,27808651491856696322809878),(1068,102815814008966),(1070,224306009833544),(1071,139104597442747),(1072,1540278906819895321),(1073,37783285790004549859655712),(1074,37782916756028488824389661),(1075,3023201),(1076,3383631),(1077,27506014208585616442236954),(1079,3514703),(1085,3383639),(1087,316947410068982056475947171862),(1088,3514711),(1091,3121499),(1092,309521886412770360651747164189),(1093,5030634338628059649980674887712944),(1095,3514715),(1097,131956832059503),(1098,1085481871889268902),(1103,309521584181288435396286611485),(1104,316949526353235657380768178207),(1107,9335133468574245871787),(1110,3449191),(1111,2787915774390688180681025917815729372088492054),(1112,1139548160920527021),(1117,14905532195049333653533),(1120,1532077),(1121,131955691233424),(1123,999886538786676878),(1124,9187573043827760636039),(1125,3383667),(1126,3416435),(1127,3449203),(1134,10551929453568162258958),(1135,1474737),(1136,11585118278274758623261),(1140,2596450522304369823761299306692634),(1142,37783396492997435882717244),(1148,2596457951153826611659595391402046),(1149,15495841549746455822398),(1151,316947410474810426097557692478),(1152,86441553801710807428620317),(1172,963870386419859479),(1205,126458199982199),(1210,136355683680375),(1234,5801393124645058058744727620288526),(1244,12765849511132521971771),(1258,12322920481182758551622),(1259,1504264403250921542),(1261,14832836817),(1262,8781650092016033931406),(1263,3383583),(1264,1117019161626460249),(1265,1117024659184681049),(1266,1585337443753263136),(1267,3449209),(1268,16980517021),(1269,1117012018828288152),(1270,119311441690777),(1271,316939249376847164780711198742),(1272,13023946315373113827416),(1274,36574359997409868644810784),(1277,15237587132714522099774),(1278,316949223900415307494430392345),(1282,316949526648482644501910241312),(1283,316949526648482642302350114848),(1284,1540265),(1285,2892091),(1289,12550611089),(1291,71939277598836844201033870),(1292,614090803558139192279956045990),(1294,1080983767806247005),(1295,15790989454925808648254),(1296,16980025489),(1298,1585329197147168785),(1300,26296202859679909463449614),(1303,136353804632183),(1304,136354878374007),(1305,1094477525801844870),(1308,819753550284652690),(1309,1288059732078305294),(1310,1139548161054187691),(1311,127558852821175),(1313,9335178538109382574258),(1314,4612172451171568713757),(1316,968361891486441614),(1319,3514721),(1321,139104395452569),(1324,3383643),(1325,9224466514930870689962),(1327,2842939),(1329,1135009372759654556),(1330,67103316034416304484106375),(1331,1040449725382910154),(1332,15906218144),(1334,1094495120471548102),(1335,113810124980367),(1336,21270041541651342716834466455542276110),(1337,3383607),(1338,2596450522304369688620871469678606),(1339,2810167),(1340,3449175),(1342,26599578080272879938953242),(1343,71939277603338244805198022),(1344,2547999),(1346,1071955678636130443),(1347,37783396492997435614281784),(1349,139103053766856),(1350,1117010367546597430),(1351,2892119),(1352,3416445),(1353,136905573982361),(1355,1121529912374952103),(1356,1139548157229023386),(1358,103916399632556),(1359,8191286701821508427915),(1360,8191286716664982528139),(1361,114363102445727),(1363,114852675792886374056296508),(1364,213310893555784),(1367,999887088878043275),(1368,986376289995923603),(1369,842261101920067718),(1370,139104933011672),(1371,1540276),(1372,137451504287917),(1373,12550799528),(1375,102815008776326),(1376,999886538786652299),(1377,999901932284985483),(1378,113810125045910),(1379,16779034831),(1380,1974460),(1381,10551803340134145040406),(1382,986402131471908998),(1385,1841989291971141638),(1386,139104194642139),(1391,3416411),(1395,1139547611231748312),(1398,15348267597156779409470),(1399,2393542236974530736983432948293646),(1400,14631256187),(1406,15089576277628300705802),(1409,968388282986971275),(1411,1071959527463723147),(1413,74962293218737005958398120),(1414,16107036775),(1418,8486340030308973068315),(1419,316949526537802161915496316954),(1420,16644964481),(1422,9224218816399394660486),(1423,1085498366644265136),(1424,594283158134581366046397169806),(1425,75566792796825545340256426),(1426,9298244511517264707756),(1427,75566055066686831400796298),(1428,986406528444883103),(1429,2596450523211359417449391061450808),(1430,8781582533071002132619),(1431,73148092602862547139510418),(1432,968361341193633926),(1433,118208171532426),(1435,968376734960574611),(1436,5679292589441038684265956960772106),(1438,113643749955256794804297784),(1439,1693419988129865753),(1440,16980017312),(1441,102816552321087),(1442,1558295504352665629),(1443,6936818044362321772691),(1447,1071958977036796042),(1450,1040455773166624934),(1451,1135039609732145308),(1453,968374535870169227),(1454,132505379938511),(1455,133606636478623),(1456,999917878961135639),(1458,14020088513050675347485),(1460,8781650092566125043851),(1461,9335052420824927125704),(1462,139100771664026),(1463,1139548159443640499),(1464,130854568697998),(1467,11585073225236054728730),(1468,1103514963975757970),(1470,131955220938833),(1471,8892330556458291216526),(1472,2103172047373022330904),(1476,1094495120404332698),(1477,1040449725315760270),(1478,999917328870465671),(1479,1094495120403939478),(1480,114363102478495),(1482,8191327264458147061907),(1483,16107815023),(1484,968389382498336903),(1485,121510196502728),(1487,136903694557344),(1488,113813011087519),(1489,837769598262837394),(1490,1958115),(1491,1135043461982617789),(1494,16779190494),(1497,1417376),(1500,71939277553793147855814795),(1501,316945898764084041055226871840),(1502,8966117539351138853014),(1503,9298244511517264969932),(1504,999917328870744214),(1505,2596450522304369688620871469711382),(1506,13825351761),(1507,9224371956382669840538),(1510,14362288217),(1511,16711876725),(1514,1845914700889494800027447644577810),(1515,1071983718934585510),(1518,316948316615754796060454944790),(1520,138554371711148),(1522,8228067599425534058550),(1523,16980582641),(1524,1012721393541556220450100592650),(1525,1121528813870252208),(1526,9187573055923462799573),(1527,10551947470165694996502),(1528,12617752729),(1530,16644489335),(1531,1040430481446068370),(1532,1126034609567867050),(1534,67103500276667713489895563),(1535,36574359997418665274900512),(1536,36876702132791713634910270),(1540,1040449725517127830),(1541,131957301805227),(1542,8781650092566124912779),(1543,316949525689166382076667363354),(1544,26296202859679909463449626),(1545,1585333594590093344),(1546,10551947467966604615705),(1547,11342708881),(1548,16979853469),(1552,316948316763333256098720825366),(1553,12550643865),(1554,16979828889),(1556,1711436585662898236),(1557,302093943945603177545290203168),(1558,999917878962176135),(1561,69521425955105635693084872),(1565,76473745663672971553325268),(1566,37481017459623294560436276),(1568,15436726383),(1570,136904701575337),(1572,71939646596776410226499790),(1573,15503646896),(1574,1121530463808970968),(1575,1139547611231781084),(1578,12765561280205473407007),(1580,1441853),(1582,981897978128842833),(1584,316948317427429549701446500381),(1586,8191340772507713495179),(1587,4169432585602442068000),(1588,1126002723126485146),(1589,1040450275608510671),(1590,1121528814205984976),(1592,86441110967250403264249873),(1593,15436529783),(1595,132503232192680),(1596,7140032177226189380179675566530592),(1597,871584749913088801013112733728),(1598,981886983818403975),(1599,4169450606598625550368),(1600,1126033512673271955),(1601,292170776262191395368325029902),(1602,139104060407995),(1603,74961592138866218084008086),(1605,174245177372208747082843980392769518026784),(1606,102816351125659),(1609,932347388588277895),(1610,38688983895411605859704846),(1611,963883580156223566),(1614,9187478466036361740492),(1615,1126003273486229651),(1617,109411541598346),(1619,10537345169),(1620,37783101318056363772248104),(1621,886400735498763035597200875599),(1622,12765709898993713274909),(1625,38689869474234035106930714),(1627,1071983720074649639),(1628,972895731106177177),(1632,73148203422957272563351750),(1633,1085494518957662409),(1634,1139547611231649980),(1635,7140032177226632345236223594332192),(1638,71939646596776410427867342),(1640,12684951709),(1641,1139544311555875029),(1642,8523368657784717525126),(1644,116008611299462),(1645,130305953980587),(1649,83022926962826),(1651,8523395679932774531207),(1652,75566792792319196128297106),(1653,67796307077620151147195837428663525384),(1654,118207768879242),(1655,774704908217745549),(1658,13577366650333441097805),(1660,1089998115900416169),(1661,5071201630995395356439648268337290),(1664,1040450275608092807),(1665,9335178535360469369037),(1667,1040449725315334286),(1668,136903762043084),(1669,136903761952921),(1671,38689980051126681788997657),(1672,2072749),(1673,1135041812513849533),(1674,623997044361407791259610415304),(1676,1085498363892015185),(1678,136905506881717),(1681,139100905963688),(1683,2231263150686984742230787879026702),(1684,9335174031209609765079),(1685,999917328870719511),(1687,75566645362495540570570894),(1689,76473745663681218024734920),(1691,1121524415823511724),(1692,130853696225419),(1693,9335174031211019157681),(1694,1044962122311327951),(1695,9664602193),(1696,34156213174246631775928337),(1697,1076478522535624838),(1700,14020088512500852293692),(1702,594283158134599380445175087246),(1707,1094502817254269082),(1709,9224493566767822201045),(1711,9298244511517264969931),(1713,932333094467477639),(1714,8191340745017036750987),(1715,86441553801713007995387935),(1716,851282596369686674),(1717,103365905473693),(1719,9261233907786281304210),(1720,118208171548814),(1721,9187564043226314367183),(1722,1089990971155439762),(1723,69520872422160888706982022),(1724,1040449725315375251),(1728,693273019548548698589418889223),(1729,15503646898),(1730,12765561280206010277919),(1731,8781686107067412463784),(1732,103915124400281),(1733,316947410032070549528281030678),(1734,8191075032089131860107),(1735,139104932790453),(1736,10588980588047464284186),(1738,16174710961),(1739,72846562326917117336223944),(1740,5132068675008039981027970424373453),(1741,9335178535360401998001),(1742,1540145),(1743,774704907479539853),(1744,76171366630310925731004551),(1749,8892380082307343507486),(1752,130853024964750),(1753,114852675792881974466011165),(1755,1842004685268148230),(1756,1094507216106143931),(1758,1126033512673779925),(1759,708157923277643610149401911318),(1760,33551049198087576614068241),(1761,16241320023),(1763,589326562126542396194884272263),(1764,8486434619096227233926),(1765,9224371956933029609619),(1767,86441110967250403264217105),(1768,133606636478679),(1769,1035945575462789271),(1771,1094478076094660755),(1772,1049465169229701254),(1773,1121529913046163637),(1777,12685107368),(1778,9224443996932733796522),(1780,86441553689108172293513230),(1781,86871888756769),(1783,916112505662633731795905372215),(1784,1103514961828012178),(1785,8191327264457341853834),(1786,1585329197416046624),(1787,8523382168583667310797),(1789,309521584070553923360387235865),(1791,98416425255046),(1792,73450582456316567458594962),(1793,69520872417657289952051334),(1794,75566829861463123251609746),(1795,981898531509100682),(1796,130304208887976),(1799,1094498968963571890),(1800,9224462010781151740043),(1801,139104530317534),(1802,1292603467974180896),(1803,8191327264458147504329),(1804,3283912300070531317766),(1805,15503646870),(1806,67103463608387038451679386),(1807,139103724880059),(1808,2596450522304591288283420611297330),(1809,15571026040),(1811,1049460773398061206),(1812,134706416558269),(1813,1071983720074961031),(1815,224306345377817),(1816,12617969311018801094687),(1817,64684246689392452439261318),(1818,981870490338172944),(1819,963870386017198219),(1820,16643973175),(1823,113810863341703),(1824,716156463526068362),(1826,76171551124784806201032882),(1827,1035947225669755014),(1828,15717511525130361974661126),(1829,703177750965524787600633831443),(1835,9298280541963953766569),(1836,7600896314770914394139),(1837,1121515066753458342),(1838,61151627840740797424909207322121994257),(1840,16107036751),(1841,986391134678106271),(1843,981886985562701887),(1844,596756922740532746382944166027),(1846,1135044011537260713),(1848,5756032712776511356943),(1850,12987084338676909056032),(1851,9224218816399394619526),(1854,132502963699878),(1855,1130507422869618854),(1856,8191196629278802469006),(1857,56826413419410092379496590),(1858,11437499272096421175318),(1859,72544146395566073649102998),(1860,995415378779332754),(1861,1139544862183882923),(1863,9224443996382038278286),(1865,138548934844507),(1867,27506309392519592814026778),(1868,1117012564556595289),(1870,1094495120404078731),(1873,981886983817895994),(1876,9298194954321929101383),(1878,999917325447807111),(1879,118208171556999),(1881,138553096110173),(1882,837753103238774817),(1883,76473782561672966346080433),(1884,27808540869951695685419030),(1885,1004415972641783886),(1887,12550840480),(1888,981870484633411611),(1889,28110587807869520008265734),(1890,71939277463703563390861454),(1891,9335178535360401997996),(1892,10603716663),(1896,1384608),(1897,12081004704),(1898,8191106557836413485191),(1902,122607627452558),(1903,9335151511560124850348),(1904,549710667370013839713662861458),(1905,139100771729578),(1907,1508776250087964704),(1909,122607358894215),(1914,1121530463741853863),(1915,76171514204273412018700455),(1916,100617260769451),(1920,16980074672),(1921,1121528814205984944),(1922,5071152112789361013395944358772882),(1923,1040450275608486038),(1926,846786654426093797340089016342),(1931,137454457438415),(1932,1441825),(1933,16913465473),(1934,9150548933144977547322),(1935,1130522268155568263),(1936,1117024664621293736),(1938,10552249228934726811662),(1939,139104933011688),(1940,16980017320),(1941,136353804386393),(1943,14362542169),(1945,139104597409979),(1946,130857521455246),(1947,71939572589096242768863366),(1950,134702859387048),(1952,71939572589096243104465030),(1953,9664340047),(1954,1071959527463837835),(1955,16779108574),(1957,12483256435),(1959,119861331779735),(1962,12147990681),(1963,11342651537),(1964,139104194642107),(1965,128106460790951),(1967,8486488680436449329271),(1968,1135020365459718225),(1969,927827294809628700),(1970,2596457951153826584636897041563708),(1973,14631010397),(1974,85772108693537),(1975,1071958977708130470),(1976,130853696135307),(1977,8781487945385004818567),(1978,711654509138894875),(1980,40213568898346939737557742266958143520),(1984,230281935322067132098109628426),(1986,139105067213032),(1987,932338592495321231),(1990,11437373169657520111647),(1991,103365905473681),(1994,85768014356507),(1996,126449676312647),(1997,10551893424771076136977),(1998,12617777297),(2002,9298285045563178574000),(2003,9224218816401206624403),(2004,74962256325246109491708046),(2005,1842038771873669164),(2006,132507124990160),(2007,12987070839973459787793),(2009,69823805015486530030190735),(2012,8781582526474334847111),(2013,986391133134405766),(2014,9187573055923462799541),(2015,1751932692720738310),(2016,136905574195431),(2018,623997044324505297013454536875),(2019,137454927175887),(2024,8781690612866063106217),(2025,1855545175058276384),(2026,1071983720075411639),(2027,1751930493697449994),(2028,11812462745),(2029,8855378519866314465441),(2031,215419400557778545337688121373),(2032,26106183779),(2034,284752505349182113926925770781),(2036,708167595791297905581151739926),(2040,1585388573459873824),(2041,13614273654228081557566),(2042,16108011631),(2044,9224466514930870689946),(2045,1585381976390205472),(2047,1004388487199957022),(2048,16912711773),(2049,1071970522580172935),(2051,1103514964244193426),(2052,1004388484850630684),(2053,1121515068699803817),(2054,1288061931101593622),(2055,1121528813870096557),(2058,100061396852759),(2060,76171514199768710128296112),(2061,9298280541963953856688),(2064,16913219707),(2068,136905574113449),(2069,39881261755788483058122955333147295766),(2072,1121530462466654360),(2073,136905439977641),(2074,38688983931454148384645149),(2075,12550643857),(2077,4169450606598893985824),(2083,1085494517749383337),(2084,74055635715979087561023695),(2087,1116992773615968284),(2088,136905372786904),(2089,14362787959),(2090,9187577554025263595719),(2091,136905372663977),(2092,137454926913709),(2096,122601586933790),(2097,1004402778501988382),(2100,8966135555948537143477),(2103,9298244511517264814256),(2104,16913219677),(2105,9224322399742794809491),(2106,136905507012789),(2107,1121529913449144499),(2109,128105185681579),(2110,126456051982451),(2114,16979845148),(2115,12214788211),(2116,8322482288),(2117,129),(2120,9663946783),(2121,16174489616),(2125,9663946781),(2126,16912957563),(2132,15436013683),(2135,10603470873),(2138,1116994974384054330),(2139,103365905457305),(2144,76473782557168813540286636),(2146,16980517037),(2147,76473782584192612072652952),(2149,1540129),(2150,86871888822305),(2152,8855473044873370263623),(2155,1116994972370542650),(2156,71939277558301698171478183),(2157,1135043455740772441),(2161,1135020366264770638),(2165,1135039057962598493),(2168,11812446353),(2169,11342684305),(2171,224306345467980),(2172,8080642294215360282803),(2173,86871620321313),(2177,309521886412770356253700653085),(2181,132507124416654),(2183,98967322075281),(2184,1747465378990456861),(2185,619044982083410760103968088218),(2187,96768298819737),(2189,9298140900131283918875),(2190,8892402614602286325936),(2191,129359674934287782390849598),(2192,15680196381248863199246),(2201,25390246454815972804149254),(2204,139103724880091),(2220,102816149643417),(2223,1080981568514555993),(2231,8966117539351071154311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2012356 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52020c39b131d 0xf6429240158096 0x1ee3b281fc80b3 0x2c72041c33b15e1) (w 0x32e44ae81e902ee 0x203c46d8b3f125e 0x25c43d1883714e6 0x1bac37b8c2d0602)) (q (w 0x20c3a783eb0c2e 0x150420c8ae7138a 0x40840898545022a 0x162c57880e705f6) (w 0x40843a781fe8137 0x1d3c041879101c3 0x39c17d90210226 0x30ca090c58b15e2))) (q (q (w 0xbec810811300f6 0x4ce2c58af101ce 0x20c3c786e11c3e 0x44c3a781210792) (w 0x162c07382fb2042 0x1ba4635408395e2 0x3e1c15b41218c2e 0x2cc1f8875682d3)) (q (w 0xc140b4827b1466 0x39c17d90210226 0x3d62059c58b15e2 0x39c17d90210226) (w 0x3cca0b4c58b15e2 0x1b841f383cf08c6 0xce408a85450a92 0x44c16f879d0f46)))) (q (q (q (w 0x2bc4180897105f6 0x20c04f812119a6 0x6662c5902101ce 0x118c79986e10265) (w 0x27c34980e70792 0x2bc4810858b0106 0x7a460582248267 0x257408a8f331d8e)) (q (w 0x26c14385490dc2 0x4cc1e785d907ce 0x44c3d1874f072a 0x4846698af105f6) (w 0x5a4347902101ce 0x203c2c58083013e 0x150204dc199106e 0xf3c6cd83e70dc2))) (q (q (w 0x82c1ca81330782 0x1d3c0b4868f0136 0x334c57882fb0226 0x39c041809f0242) (w 0x2ca04dc58b2042 0x27c04d823f0d2e 0x4082041c58b0106 0xf8204dcaf106de)) (q (w 0x367435240b390ce 0x1e3c4e2866b0dee 0x40843a78cc50f22 0x27c430441218b16) (w 0x366c10589c50dee 0x16c478083bf1a76 0x2bc43ca874f0242 0x26dc4e0858b2042))))) (q (q (q (q (w 0x4868108af1072a 0x127404d80b30c19 0x4843498993013e 0x1e543a789c1072a) (w 0x162c57890210f3e 0x382041c0830a9a 0x1a3c04f8c850cee 0xbec81081130106)) (q (w 0x3d642c58af101ce 0x40842c582fb0226 0x1aa2041c0e715e2 0x3d546f5409b978a) (w 0xc5445d40b3a1f6 0xce453b852a81c3 0x48686889948227 0x365a099cd0b0e95))) (q (q (w 0x2bc20b4c50d13b6 0x49449641999516 0x68602c852712de 0x2ad20ecc04b12e1) (w 0x940cc8f270846 0x82c7684199a13a 0x796165834483b7 0x7fe3a78b6f01cd)) (q (w 0x89638590290cc1 0x5b40ff823d002a 0x7fe012909d0332 0x34cc79388071381) (w 0x264c0ff85750ae6 0x153416b8af10bf2 0x313c335870b0e92 0x7fe0cc8025213a)))) (q (q (q (w 0x342c22d8dcb00e1 0x2dbc3a481ff189e 0x1c2c0cc8af101ce 0x1c6012874f213a) (w 0x8f43a48d290449 0x2bc40b680e716de 0x1d3c84e870b0332 0x162038c071004a)) (q (w 0x1bc202cc5e1151e 0x27c3b4416d8e86 0x1de452f8b768333 0x5fc7ba893c83ff) (w 0x936760897f044b 0xaca131cd9103d1 0x2422134c7b5010e 0x4bc407896918e2))) (q (q (w 0x2862137cbc3143e 0xb6c823427f8492 0xb5e62c8b76850f 0x335216cc809108e) (w 0x10cc533849300d2 0x216042862280d3 0xb6e1a7804b1275 0x281c7b185b918b9)) (q (w 0x8a47b142dd940a 0xb6c48f43058446 0xcee1678bea85b7 0xcfe01282fb01cd) (w 0xd16781846117d5 0x23e21a8c4cf18ed 0x1554503436f8f7a 0x244890880c8737)))))) (q (q (q (q (q (w 0x36a1cecdcf093e 0x17dc8b7439f881a 0xebe5f490f6874f 0xec62fb80150b15) (w 0x296a1eac38f1ff1 0x87450343f1871e 0x2b46bb43f9893e 0x376469c43ff800e)) (q (w 0xa3c13e8b25000e 0x2b241678e571b0e 0xf4417744078d22 0xc1618289f4883b) (w 0x1d841ca90730ea9 0x10a637b8c288847 0x3c82219c0151c25 0x34f45818f351cd2))) (q (q (w 0x4ec41844518d26 0x133c83a8c7688b3 0x1a340b48d330ca2 0x5a632885690ada) (w 0xf3c20a81311985 0x4c63468015177e 0x19445738fbd06a1 0x3134573813086a3)) (q (w 0x19441a28d0917da 0x4c40b483508263 0x1ccc4d0872d1386 0x43620b4c727138a) (w 0xfbc69e8b550d6a 0x3fc1e743518d1a 0xca40b48c72882b 0x116e1948c7282d3)))) (q (q (q (w 0x30ca17ec4e905f9 0x541e5856909c2 0x12e670b8c3288f7 0x285a25dc11f17dd) (w 0x541f78693016a 0x11a4534867e897b 0x26402e8d09097e 0x1d8c0cc826d1666)) (q (w 0x2ff202ec1f50eba 0x2f1c0888a63013e 0x290c684870f001a 0x7ec5d1805d0dde) (w 0x15a42b8801503ea 0x1760a2814b0a62 0x1b9a04ccd8d14c5 0x3acc3ce89c70172))) (q (q (w 0x88c0f78bc70173 0x1bbc52186f70132 0x18ac0069075060e 0x15343db8e051a12) (w 0x1740a2814b0a62 0x116c00a8569097a 0x270c1ac81691c72 0xca439989a10e5a)) (q (w 0x18bc14482b68133 0x2a1411d90750cfe 0x14dc0068d09082e 0x1ec402e81450296) (w 0x1d741ac87630332 0x12f40b484bf0132 0x270c22d8e390ad2 0xca439989a10e5a))))) (q (q (q (q (w 0x5b60b686368223 0x1ac3a3862f056d 0x340888229040a 0x1740a2814b0dae) (w 0x116c00a8569097a 0x26841ac81691c72 0x2643d883290e66 0x252202ec72d1386)) (q (w 0x26c4e689af11c2 0x228c44e87dd0fb2 0xb341888b7d0c1a 0xb7c51c83070572) (w 0x18dc0b6863f0cb2 0x1ec43ae876300ba 0xd643d287970132 0x15a425e854d02d2))) (q (q (w 0x1cb44e1845b1c72 0x26840a285370a62 0x3202ec3290e66 0xc1c37687b11c56) (w 0x80c1038197032a 0x1bc204cc0150446 0x1940de84e901ee 0x44600a8203040e)) (q (w 0x824043847f1325 0x1bc41e8830701ee 0x268400a87a50a96 0x1cb44e183290e66) (w 0x2b04006416d86b2 0x6f20cac1f11c56 0x19640ca8209150a 0xc1c37687b10c6e)))) (q (q (q (w 0x44400a84e90a5e 0x5b20cac1a90132 0x1e5c306889710d2 0x15342b484bd032a) (w 0x26841ac845b00ba 0x270c71c83290e66 0x4441148b7d0e5a 0x12f40d483590132)) (q (w 0x1740b48e390ad2 0x268439689c308b6 0x12fa04cc3290e66 0x75c33f8469018e) (w 0xefc1e1826d074a 0x2e41118203040e 0x342404c86f70e16 0x153400a81a9013e))) (q (q (w 0x15a425e805d02d2 0x1ccc4d0845b1c72 0x11a204cc72d1386 0x11a205cc26d1b3e) (w 0x82467781bd00da 0x1d7418d40c78172 0x8a425f80c70cfe 0x1c3c18882fd0222)) (q (w 0x342404f80990476 0x12f40b483590352 0x17422d8e390ad2 0x268439689c3002a) (w 0x1b8c3db40998e66 0x54316862b0a96 0x31c36b8746818f 0x116c71c805d0132))))))) (q (q (q (q (q (q (w 0x1ccc4d0872d1386 0x5b652289468223 0x18cc2a586dd0e8d 0x26406381110f6e) (w 0x1cb44e1801500ba 0x1ccc4d08e3908b6 0x2661f7841480bb 0x31e00a8c6b09c2)) (q (w 0x1a543a4870f1509 0x117c00680a90baa 0x268439689c31a02 0x38e402e845b0e66) (w 0x1b5c82a85408223 0x44400a85350dc6 0x270c02e845b1c72 0x17639989a10e5a))) (q (q (w 0xfda088c6951fa9 0xadc018827b1662 0x8d20cac6950c7a 0x190c322885d0e06) (w 0x155c0928eb8832f 0x88c63e41998432 0x17fc0a582070412 0xa3c807816a8353)) (q (w 0xe43258cea837b 0x20a43f08e2f0696 0x41442941d7904a 0x5940b3808b0232) (w 0x401c864b0182 0x1aac08c81c88073 0x40658ca90076 0xee33782350cda)))) (q (q (q (w 0x10c40c3808b00b5 0x58c08c87d11c92 0xe411a803b020a 0x9cc3f788970002) (w 0xb0411e830f03ae 0x2454113892f058e 0x1ff43368971128e 0x1a9c3378c671146)) (q (w 0x22743ec80470f56 0x15fc1118eb313ca 0x2df415c820b0f36 0x32c23582290d32) (w 0x534025882b1686 0x132c33a403b8ed6 0x1bdc36886d30c26 0x204c83a89c30e8e))) (q (q (w 0xd2c1a787cd138a 0x18fc3d387530656 0x19bc44b88cb18ce 0x24bc4b887ab0d4e) (w 0x1f6411e830f044e 0x88c75989e5113a 0xae4105879b0afe 0x11ac114869916fa)) (q (w 0x12c4158b430196 0xb1c160876b029a 0x15342b28e2280b7 0x24bc02d803b0183) (w 0x82c15c8c670c7e 0x15fc1118eb3044e 0x12c4158b430196 0x30201dc76b029a))))) (q (q (q (q (w 0x10a43a4405b8c7e 0x27146548a910716 0x158c81d82bd1132 0x1eb463385650abe) (w 0x82c0658947122a 0x2d0c1118eb30452 0x1dac0a6804b1056 0x16e02d854d0afe)) (q (w 0x12c41582bb1685 0x48c6c040c1829a 0x61c16141058f8a 0x2eec42a858f01ca) (w 0x32c3d5879b10d6 0x1c1404784d681cb 0x217420286470e22 0x48e46b869909f6))) (q (q (w 0x3a5c0c181c10209 0x39421684310246 0xe2c12e87cd0faa 0x21946a08777071a) (w 0x82c3d5879b0ea6 0x32c235869916fa 0x1ff44b880c100b6 0x2a4444b88691146)) (q (w 0x24544a387ad1132 0x2d0c1118eb30452 0x1dac0a6804b1056 0xdc12c40e58afe) (w 0x1c04208864e820b 0x40c1328167032e 0x22d43e69111068e 0x1f243e287d10fa6)))) (q (q (q (w 0x13342088ca88247 0x4642c8838b02c2 0x1d4c0c18e4b0202 0x25c4060805b0416) (w 0x296445188050ffa 0x24544a387ad112e 0x2d0c1118eb30452 0x1dac0a6804b1056)) (q (w 0x21aa080c0e50afe 0x5860658431030e 0x25c402d81010245 0x414336866f0ffa) (w 0x228c3f780e50d42 0x24542bf8eb30f5a 0x88c4a381610182 0x11ac114869916fa))) (q (q (w 0x82c3b5814d0196 0x406025882b1686 0x1a84080834b0071 0x1fbc3fe80e50cda) (w 0x251c48a87ad1146 0x88c759820b12e2 0x8a434c8b7d0afe 0x20ac5a180cb08d6)) (q (w 0x16c3b5814d0096 0x40c05d40398182 0x4643e287cd2222 0x105a000c0011672) (w 0xf7400f89b707a2 0x392c3e28037011e 0x23041bf838f047a 0xd3c3e689c5077a)))))) (q (q (q (q (q (w 0x4196832f068e 0xaf43fe880510d2 0x225c44d866f0cda 0x31fc0b08c671146) (w 0x25c44a389150f5a 0xec060805b0072 0x32c235869916fa 0x88c75982290416)) (q (w 0x534025882b1686 0x2712000c57f0ed6 0xd3c00fcac92032 0x7a01bc691059e) (w 0xb3c3488037096e 0x2d0c11489151382 0x43b5814d0096 0x24bc02589711056))) (q (q (w 0x12c4158b43044e 0x2304592401f829a 0xe63b580378d22 0xe2000c0011381) (w 0x18fc4158001059e 0x37a44a34001803e 0xe6348901a803f 0x1df43358ffb0d75)) (q (w 0x20244ef8a91112e 0x15fc3b58eb30ea6 0x21c1bf895d003e 0x3c6c37d8f351592) (w 0x82c113822d0072 0xdc34880010786 0x15940dc401f8ed6 0x8cc1c98ac88073)))) (q (q (q (w 0x133c37d403b803e 0x31044fd405b8ed6 0x31e444b805b1462 0x12c00087530ed6) (w 0xec7a287990416 0x15fc01b86911e36 0x1a4480d801f0ed6 0x19ac7b2401f8ed6)) (q (w 0x31405386bb1882 0x197479a8a311e36 0x2b241bf8de3099e 0xf0c00f90371d66) (w 0x1d4c2bf876b006e 0x7e348804b0002 0x9f405082671a71 0xde348816b051e))) (q (q (w 0x25740a38c95127d 0x18429d80430afe 0x13a40fa854a8077 0x1e464a800d1b56) (w 0x12c5178975209e 0x13141084043810e 0x1d0416d86c311c2 0x228c44d87dd13ce)) (q (w 0x249202dc9e5138a 0x16c4e2896713fa 0x1da42a489a11e56 0x13045d689eb0e3e) (w 0x89c3cc81f503f2 0x10c11f87e90c7e 0x3acc04380c50076 0x3d6c3a9820b0afe))))) (q (q (q (q (w 0x1aec24b8e7d0056 0x198c5b8828f0536 0x12c01b84cf0476 0x1a44564906f1e36) (w 0x400f83c30ed6 0xee64a89528057 0x10e0008c9512b9 0x1aec24b802b128e)) (q (w 0x198c5b8829b010e 0x1dac56486911e36 0xacc04380428057 0x1f741b08271128e) (w 0x1d4c7ba89e51146 0x1dac7598f1b06fe 0x341c4d040438afe 0x25ec0438115025e))) (q (q (w 0x56401d82250bd2 0x42d449e89530fb6 0x43a9804312ce 0x15fc3b58eb31e36) (w 0x153408a80488077 0x30542cb8dbf124a 0x44b3893d12a6 0x21c79240438096)) (q (w 0x3dd41b082710566 0x12d43ee8a4f0086 0x19ac3be88f311e2 0x125c44a86bb1ee6) (w 0x82c1bf87530076 0xc843298f1b0786 0xac11e83a11d66 0x1a448378037099e)))) (q (q (q (w 0x1dac564804b003e 0x125c363403b8afe 0x270a021c9e5198e 0x1b2c3f480498de2) (w 0xd842c88271098a 0x19ac35d8f9506be 0x2964548877b0efa 0x228c44b88990fba)) (q (w 0x3c6c34887530086 0x10e2bf876b1d66 0x249402dc34f113d 0x42d44c4893d21ae) (w 0x8a4113804312ce 0x73c1d083230076 0xdc267802b047a 0x82c1bf801f0096))) (q (q (w 0x2b24837863f0786 0x3cda015c76b0d22 0x6f46c3827d000e 0x41bc0158e570ca2) (w 0x1a44025876b1592 0x2347df402b803e 0xde02381ed03d2 0x1aca01dc7611531)) (q (w 0x15542634043824a 0x1d9c0d28c6880f3 0x16cc24d885c8177 0x39d47178a05140e) (w 0x14a2060ca1f149e 0x11f2062c3d90aaa 0x16a421585b11dce 0x3fc42d240e58b5e)))))))) (q (q (q (q (q (q (q (w 0x349c4ef842b112e 0x396072817703d6 0x33a00fc2cf003d 0x33e21f845d08ae) (w 0x440a080c34f066d 0x92a081c689093a 0x99c7b741058ab6 0xb3c7ec4119846e)) (q (w 0x108403787568247 0x5863288fc4828f 0x2eb20b3c22d1da1 0x3d6c24941838ec2) (w 0x61e34886bd056a 0x36520cbc6b102d5 0x6e66c18c4b05ee 0x24aa0dec7250735))) (q (q (w 0x1f920e0c9370002 0x7264e180250e42 0x1a44167906f0779 0x80e1f7806883af) (w 0x373a07cc0f90019 0x80a108c091067a 0x16d455442038d26 0x383c4e142258b66)) (q (w 0x9663d883c48497 0x97645f88971cb9 0x996484809112d1 0xb1c16090c10479) (w 0xe543b08f01059e 0x9ce6a0890884db 0xa2616783951dbd 0x1fac6a0828b1701)))) (q (q (q (w 0x2424132847704be 0xfb47648c6712ee 0x12c4ae826f0196 0x2a3476487da84bf) (w 0x2684119815d04be 0x2f72119c20b0096 0x3401a812507a2 0x1b94026c04d12e2)) (q (w 0x7bc0d3892f1e56 0x7541198227035e 0x26841368dc30b62 0x7560bb820b0096) (w 0x69c4978f2b0099 0x9b46e1822703de 0x2c64105804b1342 0xfb47648272809b))) (q (q (w 0xf82119c95d04de 0x2a341db8ec91fe6 0x1a041e4804d0466 0x2c640ea8c850cd6) (w 0x26841368dc316fa 0xc3c16682b90096 0x1c5437b8ebf0416 0xa7c150827b01ce)) (q (w 0xc7c1bc817717f2 0xb3c5cb8761072a 0x136163823d0512 0x2144483825d12bd) (w 0x287c4fd83d7101e 0x18043348b191fea 0x13423580cb012e 0xa8c150829f02ee))))) (q (q (q (q (w 0x1c541bc80e70c32 0x82c144831f17f2 0xb1c166823d1d7e 0xe543b082b9059e) (w 0x12c4d0826d1b86 0x4f2026c395077a 0x12c136804d04ee 0x24c40928972809b)) (q (w 0x4f63e0860c812f 0x28742ee8e350c11 0x40aa0eaca4f0c12 0x270a04bc097143a) (w 0x36e44e142338eca 0x97e75b87b684bb 0x7a2136c6f51385 0x384c4e1426f85b2))) (q (q (w 0x1d542118b9484e7 0xa263da804d0076 0x7fe0c4838903fd 0xa2e1c082e506bd) (w 0x444a147c6951fa1 0x2c9a150c32521f2 0xe9c53242bb8bf6 0x3ec73142c38f6a)) (q (w 0x3ee3b385fb164e 0x240738a330049 0x11e446e42d98016 0x228c44b84b510f6) (w 0x36f455a42db825e 0x543d990211876 0xce411f8fb285cb 0x220c11e88391d1e)))) (q (q (q (w 0x15346668e310cb2 0x4bc16f87b50f66 0x1bac262859d0e92 0x25743ce87a30f66) (w 0x25c400a89a10bf6 0xc0419f82e50bf2 0xbfa17ec0e700e2 0xc7e038833f188a)) (q (w 0xbf418f87431999 0x543da82e50bf2 0xbfa17ec0e720ee 0x1c419f82fd0cb2) (w 0xac41b28a0885fb 0x39c3da826b04ce 0x3e644c9426b80e2 0x12740f289c0863f))) (q (q (w 0x422c3ce8bdd092e 0x1534135874a8643 0x25c409781db0642 0xc7c4c985fb12ba) (w 0xbf430b82e50bf2 0x39c03883011342 0xa9c11e426b802a 0xcfc180826b0f6a)) (q (w 0x9ae17e80e700e2 0x373a153c7731381 0xb96845849f1c2a 0x270a17ec76101a9) (w 0x1d8c4e1430189ca 0xbde17b89c28643 0x270a17dc2fb1385 0x1c4c4e143298e1e)))))) (q (q (q (q (q (w 0xcb637689c28657 0x1c6a197c6f31385 0x28cc4e1433d8d82 0xd2e3608618868f) (w 0x270a1b0c6e91385 0x1b0418543818dc6 0xe3636084f28617 0x18221cdd08b0c19)) (q (w 0x1d744e143b7a116 0xf5e38589c2878b 0x1d021eed08b0e7d 0x422c39d43e1a116) (w 0x1016845873c87db 0x270a20ac4e11385 0x1b04278442389c6 0x10b636084f48853))) (q (q (w 0x1a9a218c6d91385 0x422c351443fa116 0x116e845877688af 0x279222ed08b0ef9) (w 0x422c303445fa116 0x11e6845877a88ef 0xc2225bc6c10ed1 0x422c35443098d82)) (q (w 0x13068458aa6897b 0x29d2266ca971385 0x2e244e144d7a116 0x13763608b7889b7) (w 0x2f72270d08b1679 0x422c50244e3a116 0x13a68458c2089cb 0x303a275d08b13dd)))) (q (q (q (w 0x422c45044f1a116 0x13d63608cc089e7 0x120227dcbed1385 0x422c4fd4481a116) (w 0x144e845864c89ff 0x23ea28ad08b0fc9 0x422c576451ba116 0x14b68458a1e8a4b)) (q (w 0x270a299d08b1785 0x29b44e145359ab6 0x14ee8458d0e8a73 0x270a2a1d08b11fd) (w 0x422c00d455b9b7a 0x15b670089c28037 0x34522b9d08b140d 0x376c4e145778d82))) (q (q (w 0x16263608b2e8b0b 0x344a2c6c6c11c21 0x422c2bd458f8d82 0x16763608e288af7) (w 0x270a2d2c6c11ded 0x39144e145af9bae 0x3ae07589c28b77 0x1f6a192c3251385)) (q (w 0x422c2f445bfa116 0x173e3608da08b9b 0x270a2eec6c11cd9 0x37444e145e39d3a) (w 0x181e6ab89c28bd3 0x270a304cb8f1385 0x2ad44e1460d998a 0x187e5af89c28c33))))) (q (q (q (q (w 0x40d2311d08b18c1 0x422c2904625a116 0x18ae84586728a43 0xf4a318d08b10fd) (w 0x422c2f243d3a116 0x18ce8458c7a8bcb 0xbb2291d08b0a45 0x422c65942ed8d82)) (q (w 0x19068458c8a8c6f 0x270a321c6c11089 0x1b04824444f889e 0x191e84586c28c8b) (w 0x331a325c6c11161 0x422c595464da116 0x194e8458db28c9f 0x106a32dd08b0e2d))) (q (q (w 0x1b0467c441ba116 0x198664089c28cbb 0x270a331c6c112e9 0x104c4e1409f813e) (w 0xc3618689c28827 0x23a22fad08b0be9 0x1b048194669a116 0x19ce8458e748cdb)) (q (w 0x2c8a33ac6c119f5 0x1b0427646778d82 0x19ee68e89c289db 0x270a33ec6c11be1) (w 0x422c58b46a1a0d2 0x422c3608f788d47 0x1a9e8458d8a8d4b 0x29c2354d08b0f8d)))) (q (q (q (w 0x422c1b946aba116 0x526360814886e7 0x4e6360908b0271 0x33a21b3c6c106cd) (w 0x1b046ba46b38d82 0x162e360858a8d73 0x270a012c6c10049 0x422c71046c39192)) (q (w 0x1b4e36090068da3 0x270a10bd08b042d 0x422c16e407b80f6 0x2de84580b685bb) (w 0x8218dc31b1385 0x544e14021a116 0x1f603e89c2802b 0x270a04dd08b0135))) (q (q (w 0xfc44e143d587aa 0x30684580c087e3 0x270a01cd08b0071 0x2ef44e140c7818e) (w 0x4c609889c28daf 0x270a1fcd08b07f1 0xe9c4e1447b88f6 0x39684580e4874f)) (q (w 0x6f20dcc1b91385 0x422c0e441bda116 0x1b0412c41c98d82 0x10ce21989c284b3) (w 0x25a0ead08b03a9 0xa844e14097a116 0xb0e16189c28543 0x1522135c26b1385))))))) (q (q (q (q (q (q (w 0x13c56446c18bfe 0x6a2027cbe7059e 0xcc6b741a9815e 0x242ff87b71d8a) (w 0xfc41b446d98296 0x1ae415582470f62 0x3ab40d78009171a 0x1c2ff80331be6)) (q (w 0x8f4684900a8067 0x14d42c28469048f 0x23041b3807f0cfe 0x1a445d287b10012) (w 0x176c00386970886 0x17fc75681af01a2 0x1fe34b8691097e 0x237c11e8277055d))) (q (q (w 0xaae1ca82fd1412 0x1fc0198691015e 0xef41518bf880ff 0x15a42ff85cf0b1e) (w 0x1ec434880330556 0x3a1c3a342a3815e 0xaae34a8691058e 0xaac157836b0779)) (q (w 0x2bc019814b0546 0x3232151c5ff1d5a 0xa8c2c2826d11be 0x17fc756807f185a) (w 0xd203fcba50f62 0x321c2be852f084a 0x9b600089c6806b 0x3acc2df864d05da)))) (q (q (q (w 0xd4287855b10be 0xd65be80830a9a 0x24ac4d5811d135d 0x225c52c859112da) (w 0xcac46f411d8c66 0x3acc42f8f010da6 0x24065811d0547 0xd42a284c50106)) (q (w 0x35c434a804b1462 0x1a4434b803300fe 0x82c3d88685174a 0x52c0688177040e) (w 0x17fc75681af015e 0x47415185be823b 0x35c451880350a8a 0x82c06880090096))) (q (q (w 0x1ec4057814b040e 0x20c34a8ba50d0a 0xcc2ff8ead035e 0x1fc34b869116fa) (w 0x2bc0a582070452 0x2bc36c40098bfe 0x39fc5d640098012 0x17fc6f1906f04ce)) (q (w 0x271a019c691059e 0x1d9c01ac9ad003e 0x60c0198ac880ff 0x229c01d40338bfe) (w 0x3460198b6d072a 0x47611985af1ced 0x60e449820b016d 0x99e4b6800112f1))))) (q (q (q (q (w 0x99c0e0834f0669 0x60c32688a31072 0x3acc1578115047e 0x27140548ac30106) (w 0xb7c1b283470542 0x3d1c30b8a310b76 0xf5408e83b903fa 0x12c00485ff0466)) (q (w 0x88c10580d10066 0x2da0c1c2270452 0x2cc205bcff5004a 0xa860048ac507fe) (w 0x1d9c2c4858d01f5 0x271a151c04b1652 0x99c0e089c51bf6 0xa8c75980b70557))) (q (q (w 0xcc02582a116fa 0x8a4111820b01a2 0xaaa05bc183044e 0x2df402582270416) (w 0x190c1518eb30452 0x60c019834b016e 0x3acc2df80d10446 0x190c5cb8b7d0546)) (q (w 0xd2c0128663016e 0x82c11182290306 0x2de06880330096 0x60e5578b370019) (w 0x2de00485ff016e 0x60e00485ff0305 0x3acc0128b970b7d 0x9b613689ac8557)))) (q (q (q (w 0x12c15190870556 0x8a45be82230416 0xa8e01980d10306 0x3272155c0d104d9) (w 0x136c18080e90876 0x11ec15580f10c12 0x2dc2ff82331e8e 0x177c24240e98546)) (q (w 0x136c180800d0876 0xb542df40f18012 0x1bdc2a686e68557 0x21641578ef5099a) (w 0xee433f82470172 0x2408e837f0722 0xaac04f83d5097e 0x1f407880831d66))) (q (q (w 0x3a4111847b0c2e 0x17fc15182331e8e 0x60c105822916fa 0x3440198b97016e) (w 0xf8c542409f8096 0xfbc00680991642 0xd2c11486570bba 0x1a5c24582a1028a)) (q (w 0x27c05a8ac500f6 0x17fc01980d1016e 0x2455f804b0012 0xce1808b268013) (w 0x2665cb86511881 0x2e2c006806f090d 0x1a547d4409f816a 0x2e65fb82b2816f)))))) (q (q (q (q (q (w 0xb3c69c8dd91649 0x34600387b10096 0x3a63d984ed1865 0x3a42a690cb10c5) (w 0x9b41b690a91882 0xf243b389ad138e 0xa4c3b08683079a 0xdbc5e789c481d3)) (q (w 0x150c2a690710aaa 0x271c4d680e91342 0x31043b0876704da 0x26dc3a7866b1326) (w 0x1dfc3a440e9a152 0xf3421440f1896e 0x1d7c5f086830b4e 0x1ac00582930f66))) (q (q (w 0x4a45ea8480823b 0x27144ae85590aa2 0x153408a80f11582 0x26b42a184d11e1a) (w 0x1ecc4d083d9023a 0x2204149827d00d6 0x1d3c4c180470a5a 0x64c35181d881e3)) (q (w 0x34433f418392ba 0x3a4149827d0ebe 0x1a8c0c49084848f 0x12dc0c18b5b12e2) (w 0x1ac0788247135a 0x42a4074827d1306 0x1d3c6208993136e 0x3a666d829304e2)))) (q (q (q (w 0x38243588e5b036d 0x197415a83430a6e 0x1ec41278a3f0222 0x117a033c0670696) (w 0x16e424f83631416 0x8a44a389150312 0x1ecc55782ad0416 0x2e5a078c9ad0e9e)) (q (w 0x25740c986a31592 0x12c4b882e701e2 0x1d3c3b087831306 0x1ac4d6899304e2) (w 0x3c413d84b681e3 0x19fc00f89ac81e3 0xa4c13e8761138e 0x1e4c1ae40f181e2))) (q (q (w 0x271432f88d30fba 0x1ec43a782cf02c2 0x25c417389c704e2 0x4742d38067098a) (w 0x260c5f0867f00d6 0x3c43b3875f04fa 0x3a466d82930f66 0x3a615483f680cf)) (q (w 0x382405082f71df1 0x9f43d881bb0372 0xa4c1e2867f0466 0x117444389b88143) (w 0xe840248e93098a 0x38243178983138e 0x1af46b48ba71a72 0xdfc06882cf050e))))) (q (q (q (q (w 0x19ac3d8874f1592 0xf3413e800b0cfe 0xf14149868308c2 0x26b403380a10466) (w 0x3f02024c0670642 0x11840f28e090652 0xa4c33f80490d06 0x9f40688067078a)) (q (w 0xa4c1e2867f0466 0x1fc13e404980ce 0x1ecc3d884af16d2 0x19e02482930d06) (w 0x9f45b486af1f09 0x1ec43d980670ec2 0x9f2033c0490526 0x19fc230876116d2))) (q (q (w 0xa4c02480671816 0x2532024c7b10f66 0xb9c4b84067968a 0x25ec39687b88143) (w 0xd12078c98512ce 0x225c1cd4111859e 0x277c4348210823b 0x16dc3a985be82c3)) (q (w 0x1db43b885be8307 0x19e03389b2836f 0x117a0ddc27900c1 0x2402641e5912e) (w 0x11c76489810423 0x1172123c04b12de 0x1554193424f8ce2 0x11c7ce8eb484f7)))) (q (q (q (w 0x426c4a3427d8416 0x198407986088543 0x3ce190856d0496 0x77c18e80ed0615) (w 0xc8c3a440ed86f2 0x11dc3ac83bf0a9a 0x13fc2df88970416 0x319c8af80968497)) (q (w 0x2aec10582270572 0x92c065882b1686 0x3acc39585190b16 0x1a2400d898e8497) (w 0x1a2464b42a3812e 0x162c2df82a322be 0x186c154c9a10e56 0x89c10585ff0096))) (q (q (w 0x2df42fd82231d66 0x92a155c6010452 0x3a0c33e87470c7e 0x1eac415838f06f2) (w 0x17ec3d98b7d0556 0x88c02589a10c02 0x7dc0f981f90452 0x92e02782390bfe)) (q (w 0x92c38a83a3218d 0x92e11385ff0f66 0x40c43a383031a6d 0xb563c38ab68557) (w 0x1ecc16a8d230f21 0x18444688dee85ab 0x25c466681d50d4a 0x162c62286590a9a))))))))) (q (q (q (q (q (q (q (q (w 0x2df402589a10e56 0xb542ce8ab683ab 0x2f9c15586f703aa 0x18043da87b30496) (w 0x17ec11382290416 0x7562ff804d0446 0x1ed476e88df0171 0xcf4284851701fa)) (q (w 0x7540fb81f303f2 0x12c2ff804d0612 0x92451e823c8173 0x1ecc76e88df0566) (w 0x2e60fc80b90f6a 0x2684395858b05b9 0x263c268864681fb 0x25c0788689127e))) (q (q (w 0x3f456480978b16 0x82c02589a10c02 0x13411185fb0452 0x3c611385ff1e56) (w 0x259c49284d10331 0x11c733893d1d46 0x75405c83a301e2 0x12c4d085fb009a)) (q (w 0x2e611382230bfe 0x242c49286f90c1d 0x26244c5893d12f6 0x75652785e481e3) (w 0x7544248c5906b9 0x26842c580f105ce 0x2f94323893a81e3 0x9c4078896720c6)))) (q (q (q (w 0x3f404b82cf0566 0x17ec3da81e31056 0x17fc02589a10c02 0x89c11482230416) (w 0xd4151409783f2 0x286201aceb30096 0x1ed4100834b2216 0x7dc0fc86010bfe)) (q (w 0x3c401a80fc81e3 0x18042fd861b012e 0x88c10585ff1342 0xd605c82270452) (w 0x20ac7818b9701f9 0x8f455d82b30526 0xd412585dd11be 0x18042ff85fb0f6a))) (q (q (w 0x7e411482230416 0x2df415440358172 0xacc4158e091e06 0x92c11e88df1d1e) (w 0xd42a68f2b188a 0x18043da87b30c36 0x8a410585ff0096 0x3acc0f981f9044e)) (q (w 0xd62fd82230172 0x25e7688ebf05fd 0x251c4b881ff1305 0x25c4d684d1138e) (w 0x12c4d080351d66 0x117a05cc5fb0bfe 0x3c648e8f610436 0xd542ee84cf04fd))))) (q (q (q (q (w 0x1bfc30085ff0696 0x8f205cc0350172 0xd441e40fd82de 0xd2c62440358172) (w 0x756547813c8173 0xfda01fc03f02e5 0x2de34a80b7016a 0xd2c0b9c69507e5)) (q (w 0x38dc1138aae83e7 0x26b20d5cac30356 0x3a044d08f2f0c62 0x69c10481150416) (w 0x1a543db87671d66 0x7cc00681e70446 0x2d401a804b0356 0x2afc1288194834f))) (q (q (w 0xd410282070696 0x9440ca8ec483e7 0x65601a834b0d2a 0x7de01a8abf0411) (w 0x7dc0f78b4702ad 0x1a541fb823d053e 0xd2c11382c70096 0x69c54e81f3032a)) (q (w 0x1a540a04195809a 0x3a41ba4141832a 0xd2c1a9823d039e 0x2bc0d383c103e2) (w 0x378a074c2cf0d2a 0x2da074c0e9099e 0x2bc2ee82490696 0x5041c780e9047a)))) (q (q (q (w 0xa941de40b7809a 0x2bc1a5869507ee 0x1340d38141016e 0x2de3b382ba815f) (w 0x3a64e2833b172d 0x50604e84b10919 0x6565f781930b29 0xd2c5eb8423079d)) (q (w 0x18f42fc83fd01fe 0x7720d3c0290d26 0x400a0f8c06300da 0x342c017874d0d6a) (w 0xf2c26184dd02aa 0xa407f83fd0852 0x3d40ad80310bf2 0x8c40ba41f38096))) (q (q (w 0x8c214850b03e6 0xa407f81551a16 0x3d40ad80310bf2 0x107c09941f38096) (w 0x5540f98423079e 0xa401883fd01fe 0x12c2fc80f502b6 0x15540ea85268267)) (q (w 0x131408a81d5938a 0x56c1fe84971342 0x12c4b585f901ea 0x42444ae41f38266) (w 0x82c0ba41f383e6 0x12c4282850b03aa 0x4544b5813303e6 0x8c0aa89a1098a)))))) (q (q (q (q (q (w 0x3d40ad83fd092e 0x37aa099c5f90096 0x69c09940818102 0x3d40ad8031005e) (w 0x1232099c6970096 0xc400384411186 0xf34025815b0052 0x55607a813309de)) (q (w 0x1a82040c20b0101 0x1ad4146863b0c2e 0x3bac71f8fb90596 0x1c2208b7f091a) (w 0x1a3c0148031005e 0x10b4025815b02aa 0x3d409984ef079a 0xa40188dc682ab))) (q (q (w 0x56c09984ef079a 0x3baa099c04b01ea 0x55434b8133059a 0x4ce02580f502b6) (w 0x14f421080f519c5 0x17f428e81330bfa 0x7f20aac1330a7a 0x55609981550b3e)) (q (w 0xd44056814700c1 0x37220adc34b0bfa 0x37cc0ad80ad028e 0xb34030415b8bfa) (w 0x230c04e849500de 0xbc34b8a7f02b6 0x13d41e6804b1be6 0x4cc2fe85310a7a)))) (q (q (q (w 0x51c15b415b82aa 0x17f429e8697015a 0x5d6099815b02aa 0x43340ee80c90785) (w 0x204006813f0146 0x1104283850b0416 0x14c429e84f5079a 0x5d40df81330bfa)) (q (w 0x3a62040c15501ea 0x1d2488d85730306 0x3fd43d885330d9a 0x12345bf8495092e) (w 0x11ac0658029027e 0x3404185fd022a 0x25740ba84410102 0x141c1e680f50da6))) (q (q (w 0x17f4298853d09ea 0x56c5aa907d02aa 0x206025834b0266 0x34014c0290ead) (w 0x4cc2fe853d01ea 0x2d5404083ff02aa 0x4cc025834b02b6 0x34f41b0837c8103)) (q (w 0x1254063806f083e 0x17f434980690466 0x1945dc4069815a 0x17f41ff869300d2) (w 0x4cc29e80810a62 0x3345cd40698096 0x2740a080770456 0x6544c140778962))))) (q (q (q (q (w 0x131428e842b135a 0x45403485fd0106 0x4cc29e895d02aa 0x18408688de80d3) (w 0x2b428e814703e2 0x2574258909080c3 0x1a40998081082a 0x82c0308dea8147)) (q (w 0x18c06683ce80c3 0x18404e81410872 0x10540aa85fd0146 0x544099853d0102) (w 0x1a410580f5000e 0x10e42ec40618096 0x175a031c14100ee 0x14746f58439184a))) (q (q (w 0x5542fe806100c6 0x4cc29e8081082a 0x3d4025800702a2 0x17f4014406180d2) (w 0x1840aa853d001a 0xff2014c0f50266 0x2a82030c68f16ba 0xc8469740638c02)) (q (w 0x1a62778429087a 0x2aba03bc87b0239 0x34f420f809f1fb6 0x10dc27740818c02) (w 0x1a3c885409d879a 0x12c0ab80b1005e 0x2a8a017c02901ea 0xc4014802f1186)))) (q (q (q (w 0xbe07a804b02ae 0x34fc2ab807710c1 0x26844e08971125e 0x814114802f00c2) (w 0x27405884410b42 0x3d426281571c6e 0xbe014804b0c02 0xa40a580f51599)) (q (w 0xa40a58cd880c3 0x19e033898880ef 0x2ac0378f171b91 0x18040a5804b00ee) (w 0x16fa04fc029005e 0x125c5ae80811fea 0x7bc07f84930882 0x3d423580cb03ea))) (q (q (w 0x14f4014814b0c02 0x2cb41118eb30106 0x1ec41e2838100ee 0x14c429e84f5013e) (w 0xa401780610c02 0x107c3a28a3080ef 0x11041e78b5d0102 0x7d40f780ff0926)) (q (w 0x1ec40a5804b01ea 0x14f427a83810862 0x27e01486010a62 0x1ec404f8b2d0019) (w 0xa429e814b01ea 0x3c5c639409f80c2 0x12c3008077013e 0x20203bc02f0052))))))) (q (q (q (q (q (q (w 0x80c69e84510ca2 0x52c025860101ea 0x372401480ab0a62 0xd2c055806d00de) (w 0x1dc1e684150882 0xa40a5804b00c2 0xb7c196402f805e 0x8fc1e886350226)) (q (w 0x2ac30088c680c3 0x4ec04e844100da 0x2b3407a8029005e 0xa407a802f026e) (w 0xa407a8e40805f 0x24bc2ab841a80df 0x1bc66c814b1342 0xbc0148601022a))) (q (q (w 0x1de7af896a80df 0xbc697869300de 0x3d4719406f8096 0x12c0148601040a) (w 0x16fa037c06f000e 0xc042468025092e 0x16ac2d8806f0a7a 0x32c34280290c02)) (q (w 0x34bc349807708d6 0x3d4537804b005e 0x5cc719406f8052 0xc841a580290916) (w 0x20607a804b00de 0xa4040853d1741 0x14f46e94081805e 0x180405a842113ba)))) (q (q (q (w 0x14ac4d0409d8052 0x131408a83d10a7a 0xbc040809c813f 0x3362037c06f0f62) (w 0x206014806f035a 0x14b44408f2f0a4d 0x42745b78306813b 0x32c04e40a381ce)) (q (w 0x268405184c508d6 0x1dc040814b026e 0x45424a86850d26 0xbc025860101ea) (w 0xa40d7859903f6 0x6b4651806f0b46 0x1be01480f500de 0x125c22f827320e1))) (q (q (w 0xbc01486011722 0xf2c1fd8693085a 0x14f407a806f09de 0x27c43d88970062) (w 0x40840268af080df 0x14f4829806e80ef 0xa40178ba10096 0x11042d08204805f)) (q (w 0x2c4018849501fe 0x82c014860119b2 0x14f45964031805e 0xbc105804b1c6e) (w 0x2cb2037c0290062 0xf1475940818416 0x26b415b859100c2 0x18c0bb806b15e2))))) (q (q (q (q (w 0x11ac0658221040a 0x18639980ab0c02 0x3acc033855508ed 0x13ec12e82731b1a) (w 0x2b7c44b80611186 0x27c1fd887d10f6 0xf2c28585090102 0x3d3c21684ef1d12)) (q (w 0x180407a84c5022a 0xc405580070416 0x1bc09d89a10e66 0x12c01789710052) (w 0x18046b24061892e 0xa4055802f0416 0x184606820480c7 0x180401880ab00c6))) (q (q (w 0x1a5c017820b0052 0xbe050835c8053 0x17f429b856b142d 0xb3c0b391168063) (w 0xe841d28ed280c3 0x1c5f8815080c7 0x8b403140678096 0x19c025800702a2)) (q (w 0x26b4838801a80cf 0x1be09281008037 0x592040c2230785 0x2762258163073e) (w 0x3c1a04fc52f1c8d 0x3424050cc6b0052 0x2c63008a9e8157 0x31e049819103d5)))) (q (q (q (w 0x3e9a064c11715f9 0x5430140cd872e 0x3fe023826e81eb 0x116a080c4171fe9) (w 0x190c5e641139522 0x1a647fa8b970d36 0x16cc61e41178696 0x2dac84e411d8b6a)) (q (w 0xfd400681b300da 0x18245e0854b01ee 0x5404180e70602 0xb3c3488e56802b) (w 0x3de217882b0422 0x3cd41b681f91759 0x12c05781d702d6 0x84400482cf0d22))) (q (q (w 0x13141974133846e 0x279c1f681a10dee 0x226c1b289c510f6 0x18fc0b58617112e) (w 0x8cc0eb83530bca 0x2b2407b8f2b0266 0xb3c065846b0f4e 0x8a410582110246)) (q (w 0x244d08b430446 0x1bec025842f1056 0x240a640f79056 0x155c02141339056) (w 0x8a4123892516fa 0xf0c2ea8fd90416 0x53407b80cb08d6 0x11c02689671342)))))) (q (q (q (q (q (w 0x237c1a58f290096 0xa3c12340438266 0x3c741a781250d7e 0x344411e8fd9124a) (w 0x53446f80431312 0x259c07b89851342 0x12c0238133009a 0x2df489c86a48087)) (q (w 0x11ac1e18f8f0416 0x259c4d080f70196 0xe8c0258047009a 0x4cc0a680350086) (w 0x44e413e86a4826f 0x53401a80430746 0x4dc166890b0942 0xd3c09286bf048e))) (q (q (w 0x26844c48967124a 0x2614065804b1e3a 0x3dc0238133009a 0x4de113883c806b) (w 0x1d7c10584a10d49 0x288406a883d1216 0x259c0218137006a 0x32c023804d130a)) (q (w 0x4cc4d0814d01ee 0x1644db40358096 0x10e06587a71e5e 0x245c8af81210c15) (w 0x2bc02180cb08d6 0x3ec4178277010e 0x11ac05b8675098a 0x82c4d080f70196)))) (q (q (q (w 0x6bc5a182270452 0x12c41581ab0ece 0x9b4099814d0bf6 0x155c2744035806a) (w 0x99c0e08eb3024a 0x1a5430f40438f4e 0x11e108826d006a 0x17ec0d781ab016d)) (q (w 0x17140cc89ab098a 0x25bc4a2892d0002 0x32c23583d91d52 0x8445a18223044e) (w 0x11c02580091342 0xe6c54781a08003 0x131479780cb0f4e 0x17ec0d781ab0576))) (q (q (w 0xd411980010086 0x84411182270416 0x3dc065846b16fa 0x244d08b430452) (w 0x20ac0a680470096 0xd630c90708003 0x26f458a8555042d 0x25a2021c5f10002)) (q (w 0x23740ec40478096 0x25744518091096a 0x264c2aa839b122a 0x26842fd8deb16fa) (w 0x1664e285f90bee 0x10c01281b912e1 0x21a445184b511ba 0x10e2aa839b112e))))) (q (q (q (q (w 0x257402180911229 0x2be2fd895c8087 0x2444a385ad1305 0x32e0258908816f) (w 0x6f405782db016e 0xe6c45184b50086 0x155402c85fb1bd6 0x17dc4d089c50e4a)) (q (w 0x29f406540438002 0x10a05bc17d08e2 0x10e2fc89931e86 0x11e25a8851008d) (w 0x32e22f8be721c5 0x3c41c48bcf08f1 0x3562a6860517ce 0x3542638be71335))) (q (q (w 0x1452065c93f0196 0x438c30c872b172e 0x2df41cd845f0a9a 0x11c45188f30196) (w 0x15fc830897b1cb2 0x37ac2fb89a10bf2 0x402180710bf6 0x1cac7308514808f)) (q (w 0x3ffa065c0010c32 0x3561f485c51ce2 0x1a2428a851f08fe 0x117c2a680cb21d6) (w 0x37ac2fc8b7d0736 0x32e00088710bf6 0x241a07bd051136d 0x3d8c24f890b016e)))) (q (q (q (w 0x1a2c07b854d0736 0x37ac2fb89a10bf2 0x2de02380430bf6 0xf5c30c8d031a15) (w 0x400405b85150e56 0x11c06587b30b62 0x17dc4d0804300e2 0x19e435d40b78002)) (q (w 0x1ed46c7823d058a 0x1a2c65540f7a0ae 0x244c31f872b0d92 0xc4c63686b70e0a) (w 0xe24028866b08f2 0x235407b80f10ca6 0x12644858907103a 0x153c24b8f63093e))) (q (q (w 0xedc22f854d0aa6 0x22cc47980cb016e 0x17dc4d085f90f6a 0x1c439a85fb1bd6) (w 0x99205bc0470086 0xb7c42881150682 0x1440be900d0b5a 0x127c7b0890b120e)) (q (w 0xebc1cd40cb9ec6 0x170449e81eb031e 0x3544d285c51ffe 0x26842fc80cb08be) (w 0x11c2fd8deb0bee 0x35600080b7096a 0x1f2412d87e30079 0x63c09680bf017a)))))))) (q (q (q (q (q (q (w 0x31c46e7845301be 0x24f448285c70122 0x11c0ae857f2012 0x1dac05b87ef096a) (w 0x153c2a9845f01aa 0x26842fd8deb0736 0x386201ec0010bee 0x16b409681290126)) (q (w 0x2442f940bda01a 0x405e890b21ee 0x37e173810a817b 0x37c1ae828104e9) (w 0x6140e181c5017e 0x17ec4a9861900e2 0xa0c1b140f19052 0x37e06f87d506be))) (q (q (w 0xaf411e864b12bd 0x42a06fc0df04aa 0x37c05f81c716ee 0x1c43d980f10516) (w 0x17ec4a986191b1e 0xd8c1c28274817f 0x1f4c0c082eb06be 0x20a405f808b011e)) (q (w 0x2f44a9890721ee 0x153430c803d0b86 0x17dc4d0839b08be 0x10c03885fb1bd6) (w 0x1f743f784b5008e 0x366201ec0d5016e 0x3dc2ba8d0b1516 0xf424b8b7d0117)))) (q (q (q (w 0x17e43da87b301aa 0x22c065403d8086 0x1ed43d9849716fa 0x37ac2fb89a10bf2) (w 0x12d402380430bf6 0x992021c03d1146 0x5f42d688510096 0x22e4858907120a)) (q (w 0x4544b38e1b1629 0x373c46e85ad0be2 0x2bc000809118e2 0x10c44b8869008e) (w 0xf445184b50116 0x17ec2fb89a11bd6 0x386c49d408f8bf2 0x23742f88b15022a))) (q (q (w 0x40240488c711b9e 0x21a4021808b011e 0xf44518897096a 0x26842fc857f008e) (w 0x42fd8deb0bee 0x10e2ab839a807b 0x11e2e283890ea1 0x126c0638fd70449)) (q (w 0x14b42b984e5101e 0x2a040f4408b8002 0x190a047c0010666 0x12a2057c0a10ae2) (w 0x2c3412140b7806e 0x165c189811c817b 0x279c44b83dd076e 0x304440589df0802))))) (q (q (q (q (w 0x1ccc4288a7d09d6 0x7a205fc001025e 0x40f640cb8002 0x37e00081ea81ab) (w 0xcda078c0010665 0x419c40f78002 0x42e00084d681f7 0x2a1a08ec00109c9)) (q (w 0x443141218002 0x4b600084ea8253 0x1452099c00109fd 0x428d41378002) (w 0x53600085248283 0x14ca0aac0010a59 0x463841578002 0x59e000820c82b7))) (q (q (w 0x15ca0bac0011bd1 0x457741818002 0x65600085be830b 0x30020ccc0010b99) (w 0x41b741a18002 0x6be00088ec834f 0x14820dcc0011855 0x429141bd8002)) (q (w 0x7060008640837f 0x193a0e1c001064d 0x444441c58002 0x75600087b8838f) (w 0x19a20eec0010be9 0x47f441e98002 0x7b60008dce83d7 0x1ea20f7c001115d)))) (q (q (q (w 0x435441f38002 0x7de00086aa83eb 0x440a0fcc001223d 0x409c41fb8002) (w 0x7fe00086d08273 0x82100c00104c5 0x402f40218002 0x30600080c080bf)) (q (w 0xe72101c00107f1 0x407242098002 0x40e000810281cb 0x722106c00105c9) (w 0x413d41c98002 0x58600081608423 0x6da0c1c0010305 0x403741b78002))) (q (q (w 0x600080c680df 0x31e0bb83930619 0x1f20f1c1e30499 0x17dc36b407d8466) (w 0x19e0058066842f 0xc6a110c04b1745 0x8541064223878a 0x4163928104841b)) (q (w 0x1ba0d4c0090351 0x83c0ac406f8e4a 0x31639180c482b3 0xca0d5c04b0355) (w 0x1a4488540338bee 0x57e235815e841f 0x372210ac04b080d 0x10f45c5804b00d6)))))) (q (q (q (w 0x34211bc0ad000e 0x34bc6e482790ebe 0x2e2c0258697046e 0x90e0568007087a) (w 0x10f42fc82cd1a99 0x12f2123c0ad0d2e 0x37ac0ca90eb0ee6 0x41f47fa8133117e)) (q (w 0x1b3c25e42499e96 0x278c4f090db087e 0x2cc0ca839b09fa 0xae446f8f55061e) (w 0x4cc45f8155149e 0x12c42bb82491fea 0xa426f809f158a 0x1c12182470b4e))) (q (q (w 0x124424b89dd0a3a 0x136c7a5907d0bf2 0x1d7c0258b8b07fe 0x2b421e82371a5e) (w 0xba014c2b90d2e 0x4dc3ee83bd06fe 0x3d6c4c18b251fea 0x9c413c80291a72)) (q (w 0x41f47a5875f1b92 0x1c11b84db1a5e 0xffc2fc86970a3a 0x12c056843d1716) (w 0xbe54080fa8053 0x25744b882e70196 0x9f9306 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10551947481160811274251),(2,2877773149089082458118),(4,14429937823),(10,1040449721489907826),(13,623987670500211208338719490080),(15,132503701528667),(16,35667370372187780586659854),(18,1007731),(19,7969889740291080093831),(20,120410953343115),(21,132502963331163),(22,999917878961627271),(23,10588962553305237864470),(24,71939093122386155447443598),(25,75565944368205788120957042),(26,1121516168479129693),(27,117578587760862821385158673),(28,309521584181288437045554053145),(29,139100771729562),(30,8228234247457905778832),(31,7969714099905612619911),(32,1135026966689980494),(33,1585314902959194137),(35,37783396492985339039973405),(36,16846266539),(37,183),(38,16980295867),(39,16712081639),(40,562982392370028573),(44,9150666047080751136912),(45,2535600817613114862765830165471257),(46,716137765653635104),(47,86446239720617418101612558),(48,16174522521),(49,12684886173),(51,86871955923083),(52,4827743388086765601561349381537931),(55,11437526309087280939033),(56,16711630971),(59,14631485563),(60,12987070844371237863453),(61,118211393052786),(62,1017931725836279922),(63,138555311399099),(64,11812462749),(65,14631493755),(66,487303957775044286251988678998708871331912),(69,20273120532427512911055748318619754519),(71,292170776262191395368325038102),(75,14966808736),(76,136904835711087),(77,13577731441903258107952),(78,381131705011954687059855483829009095147526),(79,3772978844210434401588349891723286),(80,127008090284239),(81,9224362931039593709691),(85,1121523315238363340),(87,72544072590571531473723507),(88,932333094467510411),(89,99516406693921),(91,708127092902087694368196706321),(92,71939646596769812821164147),(93,120409074057373),(94,10847766440277365284870),(95,20106885856273355596054844290183192602),(96,1010195948648295597895059767321),(97,134700644655253),(98,12618117938602933084182),(99,842265499832041499),(100,1841989291702673418),(101,1288047087694594070),(102,9224214309501433757843),(103,62267169880960587116134536),(104,9298289549162671603851),(105,7674638252319962153096),(106,1288047087694561294),(108,37782289530698984778358806),(109,28110329535413350150782982),(111,1288047087694594062),(112,14905532195049669197853),(113,34456525915544701768908806),(114,41542878105491841570248442980182777870),(115,1458299),(116,1040445876957282415),(117,986407080079450226),(118,5071147151356616597222010668662899),(120,11437512781245968695318),(121,8338914727845095194738),(122,1004422577496768626),(123,11437512781245968597014),(124,116008879734918),(125,11437512780695877238806),(126,98967322075289),(127,435789652622731293624763629590),(128,1121528261899526255),(129,37783433399998030578712605),(130,12618117929805699014681),(133,36876591425261138560073742),(136,136905372786893),(137,15385147574505182167132),(139,74958013047124220634325084),(140,1071984816902504617),(141,14967037982),(142,4501537039220474576928),(144,4612231017211601027128),(145,16174538905),(148,4612217503662664777760),(150,3246987262537337356310),(152,9187564043225575850098),(153,227057339383918),(155,237502699847790),(156,36876480744827486386831382),(158,1585333595194130464),(160,230905630081134),(161,113810124972171),(163,8191336267258550116494),(164,8855504620655008465011),(166,228706606825582),(167,986376289995833478),(169,16779010255),(170,235303676592238),(171,36876591425261138560106518),(172,4095591565562319462429),(173,10551893412126692425745),(175,75566645357973243138007071),(176,68625898512183373402225748470468435985),(179,10551947485558790660121),(180,16174211127),(181,8892380108697233653930),(182,5755947160329798508576),(183,11611119769),(185,127008761307271),(186,10551947455322220896270),(192,4501537039220206075936),(193,4612217503662664712224),(194,292180448849430005111681392654),(195,72845971923012668978757774),(202,4501537039220474511392),(203,8892398124748231852202),(204,3394561215127013769238),(206,102814874558598),(208,4501550553319300980824),(211,37783433399999681927151708),(212,119861197136007),(213,999916777571082379),(215,4612231017211601059900),(219,37783285821540194021146656),(220,36876702141797262883946528),(221,113811266052235),(222,409875946682949654),(223,4353927047388082724889),(224,2515320884796605175315110803734560),(225,4501550551669362327608),(226,36876702141797263689318456),(227,37783433399996381915250717),(228,237502632714350),(231,16174719155),(233,1071968323556950155),(234,4501537040869473509408),(235,16913408232),(236,54),(237,1384481),(238,4827785482278861670450123669446678),(241,981886983817388059),(242,226505569992736),(243,113810192195731),(244,36876591425294127935930394),(245,86446239720617418101612566),(246,10551893412126692392977),(247,340321749803550803305789296608363388592150),(248,8117481711128026448011),(249,4612231017211601191004),(250,4501469473131100495894),(251,292188609947357206841424846862),(252,15790975944126926561383),(253,37783433399996381378379805),(254,16778977487),(255,36876591452328371358941234),(256,302085178237160657725253959702),(257,36876591425291928106901521),(260,31133049944347491539533841),(262,414374598507937809),(263,16174596238),(264,4501550551669362319416),(266,1135044011470143674),(267,986407080079573106),(271,1071958975426150439),(272,102266595180690),(273,139102986346610),(274,213311497658440),(281,16845856882),(282,222104838832168),(290,8043600154838469697559),(295,114852565098897936226943021),(300,1130530513351917683),(302,1085494518688997490),(303,76473782561672965205229745),(308,122607359049743),(309,136904163942514),(313,139104194642034),(322,11585104777371481120794),(323,132506654998697),(324,626469901239877689665305952412),(325,94905178363248771642662938),(332,10604445729),(336,10470162465),(339,136355549855849),(342,122056462278795),(351,8781636581767243153550),(353,591801535400081476734384398450),(356,1253521),(361,12081045649),(363,11585347975049894092826),(364,12550561915),(365,7159982777489249522517790358241311),(368,102266393944202),(375,1540278906014588953),(377,1288116358537748494),(378,16778911903),(381,102816485367922),(384,120410953375858),(386,34230886753109278498959624594631426076),(392,12148007069),(399,126457662332999),(400,16846119026),(402,1099002568590942322),(408,11437733490063571353655),(413,136905372786896),(414,1117027411990839411),(415,12550840443),(418,1121528813870227632),(419,842271545871089778),(421,1859699),(429,130853494849678),(433,11585104749883086422042),(441,1585333595462623264),(454,981901281160478835),(461,193519952724000),(467,986406525491798130),(469,76472675473257231524511897),(470,76473782548160513968545949),(472,14967038075),(473,16979795996),(474,11437373169657520209951),(475,193520221224992),(482,16980598898),(483,216059672625224),(489,4353823457998643920918),(493,13892731023),(494,13872496543863466033208),(495,1139531116678127770),(496,13872496543862660726840),(498,127005405356167),(514,13872496543863466164280),(521,990912328974811250),(526,1540340479806595097),(537,139104194584690),(538,6774597181632231059923805372219462),(551,614090803558089643885612679282),(555,13577312605488510992464),(556,999917325447807129),(558,14020088513050138345532),(559,193520221159456),(562,139104597278907),(566,302090920671737873596489654298),(572,14020088513050675216444),(574,12322920481182758551566),(575,12322920481182758518798),(579,113811266027679),(581,113810192195738),(583,1085495067505451184),(601,122056462246023),(602,3547423),(604,69521425955105635693109454),(605,86441553675610017862246425),(608,14020088509752073224252),(611,1585335794216992797),(615,138554640228521),(617,6715326496793754263686),(621,986406529451376754),(624,13872496542212319518776),(625,35666558697445686279143446),(628,35666706275905724545024022),(632,36875632109031702491562010),(633,36876296178307006592376863),(640,8523382168583599734931),(649,7627077364375673550625158113984584),(654,999912930287337611),(659,12618104419557713788950),(660,12618104419557713690646),(668,986407080079966322),(669,4353823458548198400025),(671,12617752721),(691,36271058496239748084465688),(700,136354006220952),(701,62476231120299055858678230929751244872),(705,1310865),(710,9224214310050988122227),(713,12765696388745191309338),(715,1585335794418778144),(717,1558295503815794717),(722,76171514195260711850270835),(726,10551803340134145040398),(734,224308761436232),(741,121510733349021),(745,127008761372807),(750,1135044010798555251),(752,1585329197147611168),(753,986406527370879090),(755,127558852821161),(756,130856582307954),(757,34760233285634986286137366),(758,856689267197407851383156326406),(759,10551947470165694996494),(771,1049459124130234482),(774,1139547609687883890),(780,139104932790386),(785,35667370372199327270699037),(786,3357703786014794047517),(788,1974432),(789,7707625171273973753493712152436808),(792,34760011924706101771370518),(795,4243246565901516333082),(802,74055229829061571216269427),(804,37783396483989687744757812),(813,35667370372187780586659862),(815,13651153631026661179442),(818,9224371956933029675147),(822,136905372278899),(825,1585317101915709472),(827,75564800543959236167942259),(829,136903694655602),(830,1103481976277581939),(835,113643565487816607464349721),(849,36876480744811541320515610),(851,34759975013199154105229334),(857,75564763627946491797192819),(864,972895730300870806),(865,9187464955233519591538),(866,14905523218638552064018),(867,9150634513636217192607),(879,27808651527885493341773846),(893,16174768296),(900,61816606602597945616106508825641254994),(936,37783396492987540009615392),(939,8191336267258549878922),(962,284752808613717738307371589654),(964,69518842983037267937263648),(989,2474746160557867057792241581309974),(994,213856219643910),(996,216055242899462),(999,220457719136328),(1000,222652312666118),(1001,224851335921670),(1002,224853617901608),(1006,3547451),(1018,3318037),(1019,3350805),(1021,3514649),(1022,3547417),(1023,3416349),(1025,1286297),(1026,3547421),(1031,3514655),(1033,3187043),(1034,4427475311459307946008),(1035,1751956332824813574),(1036,7464233779847732961745848897241160),(1038,222656742391880),(1046,3186995),(1049,2892087),(1050,3449143),(1052,3547447),(1057,3350841),(1059,3416379),(1063,136355885244595),(1064,10551929453568162258970),(1065,3099395317538511470598),(1067,27808651491856696322809878),(1068,102815814008966),(1070,224306009833544),(1079,3514703),(1085,3383639),(1088,3514711),(1093,5030634338628059649980674887712944),(1095,3514715),(1103,309521584181288435396286611485),(1110,3449191),(1120,1532077),(1121,131955691233424),(1126,3416435),(1127,3449203),(1134,10551929453568162258958),(1135,1474737),(1152,86441553801710807428620317),(1172,963870386419859479),(1258,12322920481182758551622),(1259,1504264403250921542),(1263,3383583),(1267,3449209),(1268,16980517021),(1270,119311441690777),(1274,36574359997409868644810784),(1284,1540265),(1289,12550611089),(1291,71939277598836844201033870),(1294,1080983767806247005),(1298,1585329197147168785),(1300,26296202859679909463449614),(1309,1288059732078305294),(1316,968361891486441614),(1319,3514721),(1321,139104395452569),(1324,3383643),(1331,1040449725382910154),(1337,3383607),(1340,3449175),(1342,26599578080272879938953242),(1346,1071955678636130443),(1349,139103053766856),(1352,3416445),(1353,136905573982361),(1361,114363102445727),(1364,213310893555784),(1367,999887088878043275),(1368,986376289995923603),(1369,842261101920067718),(1372,137451504287917),(1373,12550799528),(1376,999886538786652299),(1379,16779034831),(1380,1974460),(1381,10551803340134145040406),(1385,1841989291971141638),(1386,139104194642139),(1400,14631256187),(1409,968388282986971275),(1411,1071959527463723147),(1413,74962293218737005958398120),(1414,16107036775),(1423,1085498366644265136),(1424,594283158134581366046397169806),(1426,9298244511517264707756),(1439,1693419988129865753),(1440,16980017312),(1442,1558295504352665629),(1447,1071958977036796042),(1451,1135039609732145308),(1454,132505379938511),(1456,999917878961135639),(1458,14020088513050675347485),(1462,139100771664026),(1467,11585073225236054728730),(1470,131955220938833),(1477,1040449725315760270),(1478,999917328870465671),(1483,16107815023),(1484,968389382498336903),(1487,136903694557344),(1488,113813011087519),(1490,1958115),(1494,16779190494),(1497,1417376),(1506,13825351761),(1523,16980582641),(1525,1121528813870252208),(1528,12617752729),(1530,16644489335),(1535,36574359997418665274900512),(1540,1040449725517127830),(1544,26296202859679909463449626),(1545,1585333594590093344),(1546,10551947467966604615705),(1547,11342708881),(1548,16979853469),(1553,12550643865),(1558,999917878962176135),(1561,69521425955105635693084872),(1568,15436726383),(1570,136904701575337),(1578,12765561280205473407007),(1586,8191340772507713495179),(1588,1126002723126485146),(1593,15436529783),(1601,292170776262191395368325029902),(1609,932347388588277895),(1615,1126003273486229651),(1619,10537345169),(1620,37783101318056363772248104),(1622,12765709898993713274909),(1627,1071983720074649639),(1628,972895731106177177),(1640,12684951709),(1651,8523395679932774531207),(1654,118207768879242),(1658,13577366650333441097805),(1667,1040449725315334286),(1668,136903762043084),(1672,2072749),(1676,1085498363892015185),(1685,999917328870719511),(1687,75566645362495540570570894),(1692,130853696225419),(1695,9664602193),(1697,1076478522535624838),(1700,14020088512500852293692),(1702,594283158134599380445175087246),(1711,9298244511517264969931),(1713,932333094467477639),(1715,86441553801713007995387935),(1717,103365905473693),(1721,9187564043226314367183),(1724,1040449725315375251),(1730,12765561280206010277919),(1731,8781686107067412463784),(1732,103915124400281),(1735,139104932790453),(1752,130853024964750),(1755,1842004685268148230),(1760,33551049198087576614068241),(1772,1049465169229701254),(1778,9224443996932733796522),(1781,86871888756769),(1786,1585329197416046624),(1787,8523382168583667310797),(1791,98416425255046),(1793,69520872417657289952051334),(1795,981898531509100682),(1796,130304208887976),(1806,67103463608387038451679386),(1811,1049460773398061206),(1816,12617969311018801094687),(1819,963870386017198219),(1858,11437499272096421175318),(1861,1139544862183882923),(1865,138548934844507),(1873,981886983817895994),(1879,118208171556999),(1885,1004415972641783886),(1889,28110587807869520008265734),(1896,1384608),(1898,8191106557836413485191),(1904,549710667370013839713662861458),(1905,139100771729578),(1920,16980074672),(1921,1121528814205984944),(1922,5071152112789361013395944358772882),(1932,1441825),(1935,1130522268155568263),(1940,16980017320),(1943,14362542169),(1945,139104597409979),(1947,71939572589096242768863366),(1950,134702859387048),(1952,71939572589096243104465030),(1955,16779108574),(1962,12147990681),(1963,11342651537),(1964,139104194642107),(1965,128106460790951),(1973,14631010397),(1974,85772108693537),(1975,1071958977708130470),(1976,130853696135307),(1984,230281935322067132098109628426),(1990,11437373169657520111647),(1997,10551893424771076136977),(2002,9298285045563178574000),(2005,1842038771873669164),(2006,132507124990160),(2007,12987070839973459787793),(2013,986391133134405766),(2015,1751932692720738310),(2019,137454927175887),(2025,1855545175058276384),(2027,1751930493697449994),(2031,215419400557778545337688121373),(2032,26106183779),(2034,284752505349182113926925770781),(2042,16108011631),(2054,1288061931101593622),(2058,100061396852759),(2064,16913219707),(2088,136905372786904),(2089,14362787959),(2091,136905372663977),(2092,137454926913709),(2104,16913219677),(2109,128105185681579),(2115,12214788211),(2116,8322482288),(2121,16174489616),(2126,16912957563),(2135,10603470873),(2139,103365905457305),(2146,16980517037),(2168,11812446353),(2169,11342684305),(2171,224306345467980),(2183,98967322075281),(2190,8892402614602286325936),(2201,25390246454815972804149254),(2204,139103724880091),(2220,102816149643417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2012356 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac04f901512b9 0xb3446f80b31342 0xc847b882b7047e 0x1ac0d981ad02a6) (w 0x2b434b804b02ee 0x2cc542409f8052 0x82c102858303b6 0x1a5c056809f0bf2)) (q (w 0x353403485a68167 0x1a5c248800b1186 0xa421e80ad0bf2 0x3cbc2714069813e) (w 0x50c2c182311252 0x125c28e83d100d2 0xc8439585f90922 0x2b421e809f1a5e))) (q (q (w 0x12c01489a10d2e 0x3d6c59240298166 0xb3c69c81bb00d3 0x17e428e804b0052) (w 0x10f404f8d2f0ebe 0x34e2014c697015a 0x277c0f2406980d2 0x2b608a80d4813f)) (q (w 0x16a2059c02504d5 0x214a06ac3210602 0x50e07884e105d2 0x3b0a03ec07d01e5) (w 0x14c00c84010896 0x28ec4288043023a 0x203c09988970426 0x55444081250a4e)))) (q (q (q (w 0x76e34489cc8377 0x7961c3828508b9 0x103400885b501b5 0x5940b183b70736) (w 0x14c41b87fb149e 0x84c64180f1011e 0x64404e40db823e 0x28ec1db839b0022)) (q (w 0x203c52781650196 0x4608f82130ff6 0x6442da86cb09e1 0x1f143e786c505e2) (w 0x1fc43f987f5105a 0x4c06e85030212 0x84c0b281630822 0x50c071409d8626))) (q (q (w 0x64400b85b50816 0x32c51d83b70736 0x1fe43fe89df1146 0xf8407b8313013a) (w 0x444718837167e 0x1594109811f01b6 0x22404984ac813b 0x8941e387c510e6)) (q (w 0xf82044c5b30b6a 0x2d448640cb8e46 0x3b5400640db814a 0x24340f380b10c02) (w 0x18a448b40b181b6 0x82c7b680b10d12 0x82c2c1821d02ba 0x1a140528db08163))))) (q (q (q (q (w 0x257410e80b1122a 0xf4427440a58426 0x16dc04f85ee8163 0x1bc65b83e0813f) (w 0x220c43d883911b6 0xd2c0ee83d10a52 0xd3c3968695024a 0x260c3b38bac81b7)) (q (w 0x18e431f81c5172e 0x1a5474280f7047e 0x271a06ec34b0e5a 0x29cc46d83dd0df2) (w 0x7741f780dd01c7 0x941a7872d0d2a 0xd2c06d89a12272 0x294023830481bb))) (q (q (w 0xb3c37c89830786 0x25745cb89c70012 0x18e4198898a814b 0x7144b2863f0012) (w 0x42639686950242 0x29401485010019 0x45408f80e30212 0x1cb41a585d301ba)) (q (w 0x268489c8025069e 0x342482840a581b6 0x1a244d740dd868a 0x3745cb40e3931e) (w 0x3762fe8c410bfa 0x2e5a047c11f011d 0x179c62041098bfa 0x76c02041218696)))) (q (q (q (w 0x422020c0e30b6e 0x37606e80e3859e 0x23e173834f011d 0x42da0a1c1931359) (w 0x10450e81638752 0x18449740419262 0x1e940478041128e 0x26b423685b90d12)) (q (w 0x46c07183b10286 0x17f42fb85ff01ea 0x3740258971138a 0x132c2b088528083) (w 0xedc22f844700ae 0x293c06f8c55168a 0x15e2dc880f111e 0x24fa0c8c84905ad))) (q (q (w 0x49c0c880571006 0x23c49380ff0256 0x10475d899912d2 0x1464071804b0286) (w 0x17fc2fb85fd01ea 0x10606e87a50236 0x482047c5fd1325 0x3766208b970caa)) (q (w 0xe647498159128d 0x3dac23640e3872e 0xbe41bc8177033a 0x8f40718de510b2) (w 0xd2c4d6815f0ba6 0x46c1d887b50f66 0x17fc07a808f01ba 0x17f462085fd0bee)))))) (q (q (q (q (q (w 0x42416780411306 0x2540c687d28083 0x304064810b02ae 0x3760aa880f0002) (w 0x38e8798cd10a7d 0x37412281ed1222 0x4260aa880f02ba 0x8e42ee866d0b49)) (q (w 0xb3455d8f01056a 0xd3c04389111366 0x25b408581ed03d6 0x554407815d048a) (w 0x4263da810901ba 0x21c488823f1b61 0x25b408581ed01ee 0x1ed408480dd048a))) (q (q (w 0x20e40aa880f02ba 0x11240ca40dd826e 0x554437849908fa 0x2540c687c481ef) (w 0x4064810b02ae 0x372064c155101e 0x17dc2fe80f50096 0x10408d83b10bfe)) (q (w 0x2542f640dd811e 0x762084c17f02ea 0x17f407a80dd0e5a 0x89206ec5ff0bee) (w 0x11f400c84030f8a 0x40c6858713aa 0xeac16981628243 0x170c4da89430456)))) (q (q (q (w 0x13f42d88aa90b82 0x8ac676803e8287 0x1acc4a1858d10b2 0x3efc06b817912fe) (w 0x25448881430f8a 0x24bc3d980910126 0x46c04780dd0096 0x15342fe85ff01ea)) (q (w 0x44ca01fc5f702ee 0x3dc23e812b024e 0x48427e803f0216 0x6040aa880f10de) (w 0x10404783b1032a 0xb24488403f8236 0xfc201847f0122 0x23c06e892f0242))) (q (q (w 0x6040ca85f70236 0xec40aa886f101e 0x284c497403f8082 0x1e3c4da40f781ba) (w 0x7fc1bf87750dee 0x3dc4bf82e716ee 0x1ecc28c891109b2 0x17fc2fb85fd01ea)) (q (w 0x13f42d881370fba 0x23c0ad8181032a 0x5544078157024e 0x21e408d80410762) (w 0xad4166891481ef 0x1c243098627047e 0x100c20789d50b02 0x3dc0c182251826))))) (q (q (q (q (w 0x1f4c3e288a911ae 0x4ac09380870126 0xfc0ab80df02b6 0x3d408d808f0f6a) (w 0x225c2fe85f70bfe 0x554437880f0266 0x13f40a088cf115a 0xec40208181032a)) (q (w 0x3d4843804b12e2 0x12c2fe85f70bfe 0x271c2db81f2807f 0x17c4c48985075a) (w 0xa5c33b82690042 0x1ecc11d82930536 0x1cb40aa880f0f6a 0x3d5c48a40218cd6))) (q (q (w 0x1274010823d093e 0xe3407781708043 0x17dc2fe80f50a8e 0x33b2049c3cb0bfe) (w 0x109c049813f1e6e 0x1ed43338b1f0832 0x3a8a049c2d10472 0x9a42c982710d46)) (q (w 0x203c0f1805f08de 0x1843968155111e 0x24bc0ec803f05a2 0xec4020808f01ba) (w 0x17f42fb85ff01ea 0x3344a3405f8236 0x203c0fb80df02ee 0x472066c72d02aa)))) (q (q (q (w 0x22455480df8aba 0x33404a87c5138a 0x17c583800d01ae 0xb4435e809307ca) (w 0x126c24b87b50f66 0x55440780010932 0x764010849d0e5a 0x12c06e892f007e)) (q (w 0xec408d8041011e 0x17f42fb85ff01ea 0x23c01f849f122a 0x252450e810880bf) (w 0x22c2ae8aa88127 0x3d54049408b9fae 0x12c497802100be 0xfc24d849d01ba))) (q (q (w 0x203c08d808f111e 0x3d40ec872d02aa 0xec42ff85f70bfa 0x404540218082) (w 0x217202fc155101e 0x6343e9808901be 0x17c0858157012a 0x126424d849d1396)) (q (w 0x3eb40aa880f0002 0x46c02087b50042 0x23c01f84970762 0x17f407a81d90e5a) (w 0x69a000c5ff0bee 0x2a4c37b89c720e2 0x19ac0cb8e091b1e 0xb3c35d86bd17d6))))))) (q (q (q (q (q (q (w 0xfc24b87b520ae 0x42b881d90e5a 0x10406e804b125e 0x17dc2ff80f50762) (w 0xb245be40018bfa 0xfc06e892f0002 0x62fb89ad0bfa 0x3c6416688031bd5)) (q (w 0x414c80010bfe 0xc4488740018bfe 0x8644a3820b182e 0x24bc857821d122a) (w 0xfe033800c8043 0x6ba010cca70041 0x2a2c78240418716 0x14e410b83eb026a))) (q (q (w 0x3ea044c0010602 0xc4050408b847e 0x4d401f40319a0e 0x139c0cf85a6807f) (w 0x95c40a408f8002 0xb346c482a08127 0x82c1df83c31da2 0x8448a821d125e)) (q (w 0x2454164892e8043 0x844a3821b0432 0x33611385828043 0x260c041804d2041) (w 0x16e40108623032a 0x41c405840d7935a 0x147408a83bf0746 0x268411e814f00da)))) (q (q (q (w 0xc41ad800d040e 0x79c1ed86011ac6 0x264c3428ff50916 0x12ac01081d50302) (w 0x3b4406689151382 0x2ac411040b1844e 0x2c406ec0e715e2 0x372058c359044e)) (q (w 0xa400640dd844e 0x358c52990711562 0x127c25589931382 0x89c0108181023a) (w 0x2c2066c0cd122a 0x2e7c79e40b18246 0x380a06fc3bf0e92 0x31046b1848b016a))) (q (q (w 0x19603280f881df 0x4ec65c845919ce 0x3d611380011492 0xf0c1df829501bd) (w 0x26842aa89c501ef 0x3bc2a6822701ea 0xd64113804b0162 0x3be11380f68163)) (q (w 0x32e422c802d00c9 0x15544d080011492 0x153411380ef138a 0x19bc7d5840480cb) (w 0x206422b81b70b7a 0x844e282a70ac2 0x3be27e89c1136e 0x37405880650199))))) (q (q (q (q (w 0x25c259406586b2 0x2acc0328983044e 0x19611380651306 0x414c5fa857101e9) (w 0x196025806518e6 0x25e00082330f6d 0x251c0b085c51fa5 0x2ecc118822d122a)) (q (w 0x271c4c989c1093a 0x18640509051047a 0x42b88c450cf6 0x1cb4639905317ea) (w 0x12c4b880210f4a 0x392058c06512ba 0xc0419089150122 0x60c5d989ad0462))) (q (q (w 0x264c04c89c1093a 0x31140509051047a 0x2c4032895d0042 0x271c33d874b0002) (w 0x3eea066c5710c32 0x1b0c30380f300fa 0x251c611898281bb 0x159c27b8cad1b0a)) (q (w 0x69c204844d111e 0x84094818302aa 0x2c4032895d02ba 0x3fd404b821481eb) (w 0x20c01a80f50d0a 0x33430b80dd135a 0x14640258619138e 0x1bdc2b8874b0e6a)))) (q (q (q (w 0x2f9c10a40cd9526 0x2643228ff501bb 0x196c5b081fe81eb 0x25c44c182e701ea) (w 0x9437b80010096 0x2d840f440f5935a 0x3fd207bc00102ae 0x3d6432289c7003e)) (q (w 0x16e407b86850132 0x3d4611894702fe 0x1944ae8021135a 0x1d2c54980010162) (w 0x3d606680250ae2 0x19b45f386fb0429 0x1d2c04c80a11fea 0x1a5c04d40f98ae2))) (q (q (w 0xef415c86ad1382 0x271c2e284c106fe 0x23ac45f863f0dee 0x26e01280b10266) (w 0xe54780907b0ced 0x251c3db809b1b1e 0x40258c230ece 0x3d42b8874b1526)) (q (w 0x251a04dc0cd01f2 0x4d4565800d00ce 0x13142a28c2d022a 0x26c4c182e703fe) (w 0x9407c8155101e 0x15c454986f7019a 0x257402589710042 0x26e00080b100ca)))))) (q (q (q (q (q (w 0x42a28c2d007d 0x197c60c89c6807f 0x2334116803f098a 0x260c1738025029a) (w 0x9d2066c04b12e2 0x1541c287d1104e 0x4ac09386a30c6e 0x15680685ad02fa)) (q (w 0x260c02a80cd128d 0x257402589710042 0x27140e484b500ca 0x33601280b10136) (w 0xd3420240f59846 0x15743158ca90c92 0x7ec5b285c50ac2 0x236c01086f9038e))) (q (q (w 0x3e6012813311d6 0x3406180270a91 0x1ac0d88e8b19da 0xe54771803b0512) (w 0xb8c07c89c71eb2 0x194025897105be 0x26c4e280010162 0x9e07a8947019a)) (q (w 0x1bdc2a284c503fd 0xec0358e8b19da 0x47ac80251dc6 0x327c2a2403b872a) (w 0x1ae000884f0cfa 0x118c0a4825f1e01 0xec0358f3308ca 0x40258761072a)))) (q (q (q (w 0x171402080f88077 0x251c013803b138e 0x12c4b880cd01ea 0x9e04d89c50162) (w 0xee5d68f5900fd 0x49c56a80571359 0x64407f89c70256 0xb9c0be80510083)) (q (w 0x1844a3803b1306 0x847fa8057859e 0x1944ae804b12e2 0x1a1404d89c50002) (w 0x15c5cb406b804e 0x9c342806b0142 0x257402589710042 0x26c4e2800100ca))) (q (q (w 0x5f40238040804f 0x841678061128e 0x1944ae804b12e2 0x153404d89c50002) (w 0x11e3468041804e 0x2bc02bc1d51325 0xd2c01280211382 0x11c01d898280d7)) (q (w 0x4058806b0d1a 0x424a023c0270a9a 0x264c6208181093e 0xea035c0b10042) (w 0x94000806b0d1e 0x1fe02380270a9a 0x1fc4c1868f0081 0x9c2a6802500d6))))) (q (q (q (q (w 0x1544a34041808e 0x119411889831832 0x12ac2d889c7122a 0x47437b86f9096a) (w 0x2c340d081c90302 0x11c4db80411382 0x257402589710042 0x26c4e280b100ca)) (q (w 0x9e013854d004a 0x251c07981a501a9 0x4740e385b120e2 0x1064e380010042) (w 0x361c023c0491615 0x1260fe806116ae 0x1a1462082cf00f6 0x26c058804b0082))) (q (q (w 0x2eb202ac617004e 0x402a806b878a 0x40354055804e 0x8cc5d6406b804e) (w 0x12203fc0270002 0x3dc3428c41059e 0x3cc4d690710326 0x1534035807f1306)) (q (w 0x2574025802100aa 0x9c04d80b100ca 0x1d3c5d640498c2e 0x2e62024c0010092) (w 0xc040148347027e 0x12740778df480ab 0x2aa44098615010a 0x10467a85610aba)))) (q (q (q (w 0x14644b88021138e 0xa9c4e08617138a 0x4cc46d88bf112e 0x26dc5868141115a) (w 0x127440c8df480d7 0x1ec2b0855d1326 0x22fc035876b0382 0x12c0108133112e)) (q (w 0x26dc58689c1138a 0x245402280d280f7 0x21c0488c330972 0x12745ff80e50a9a) (w 0xc9402a86f71326 0x20c19f88df0602 0x84119807b01ce 0x4058806512ba))) (q (q (w 0x270430b8027138a 0x12415389b7161a 0x181407740458136 0x1dac0e0854d01ee) (w 0x4cc03588bf11b6 0x3cc4d680830326 0x270458680451306 0x8430b89b70092)) (q (w 0x1944ae804b12e2 0x9c04d89c50162 0x196c339805e808b 0x6d2024c133112e) (w 0x354332803f026a 0x26b41808321042e 0x264c6fa85b10092 0x842a685610142)))))))) (q (q (q (q (q (q (q (w 0x1944ae804b12e2 0x9c04d89c50002 0x4cc44b8983008a 0x17bc4d640558162) (w 0x299c4f68087086e 0x264c34980a10062 0x1540c081d5092e 0x114032895d0042)) (q (w 0x2c40aa880f1306 0x4314111823c80ab 0x55c3168d2a80d7 0x35420981771abe) (w 0x1ac02090710602 0x47424b85b1050e 0x257402580210302 0x9c00080b100ca))) (q (q (w 0x251a020c0450d1a 0x85c01f81151596 0x264c02489ad0602 0x1042a685610142) (w 0x55440780551382 0x257402589710042 0x26c4e280b100ca 0xfe4c18045004e)) (q (w 0x4020c3211e8d 0x271c69f809e8093 0xc41398087014e 0x257401089c1172e) (w 0x114013800100ca 0xb3c44540558d0a 0x2844f6856f095e 0x3daa035c0450136)))) (q (q (q (w 0x1ac4c9846d00c2 0x1244d6819300aa 0x1944ae8021007e 0xfe4c18045004e) (w 0x19c545856f0111 0x4fc09a8dff0146 0x39c0418015213a 0x194025803f0e9e)) (q (w 0x74a01fc045004e 0x2164632869511be 0xcfc16c813f1bfe 0x401f80e7002a) (w 0x1560138301008a 0x2db44c98103138d 0x19c0d98029128e 0x4fc09a800d0bc6))) (q (q (w 0x270405880650042 0x9c000803f04ba 0x15a033c055008a 0x19c10b8c090a9a) (w 0x2c4010830100aa 0x401f825d1382 0x55a02ac045004e 0x21bc2da812100be)) (q (w 0x5542b081b9101e 0x264c5cb81d5093a 0x251a02bc9c10042 0x13c40bb817f18d2) (w 0x84604844f098a 0x1534000825d0466 0x228c25a80ad0142 0x15340439071076e))))) (q (q (q (q (w 0x1a4c05080311eb2 0x1544d6808300ae 0x9c022803f04ba 0x84000809b138a) (w 0x1944ae804b12e2 0x308c4a340278162 0x4bc4d681bd0063 0x12c4b880271342)) (q (w 0x144a01fc06512ba 0x271437b857b0d3e 0xea445b860d0f1e 0x41c42da881d078a) (w 0xedc2cb84f90b62 0x29e444b84010a4e 0x277c0968a7d13ce 0x359c32d81931016))) (q (q (w 0x6f44a3803f1306 0x268409780b10042 0x25740258971004e 0x44a022c9ad00ca) (w 0x196c06c88090d3a 0x260a02ac12f1ace 0x27044e380551182 0x19ec30c86f7047a)) (q (w 0x1d2401a8c4520a2 0x1142a68555138a 0x12c4b880210c36 0x2684058806512ba) (w 0x18aa01ac9ad004e 0x203c0cc8a9103f2 0x251c480817f1012 0x27143a48c230dee)))) (q (q (q (w 0x15342a785550aa6 0x13401f89c720e2 0x268409780b10042 0x25740258971004e) (w 0xd44db89ad00ca 0x155406e89c4807f 0x3fd403089470c4a 0xd401f89830cb6)) (q (w 0x268409780b10042 0x25740258971004e 0xc201ac9ad00ca 0x134838820102fe) (w 0x12c4b8812f0042 0xd4268806512ba 0x9c4d089ad00ee 0x41c42dc83b28063))) (q (q (w 0x134401889830dbe 0x844d68077006a 0x25c401389a1025e 0xc6032895d0096) (w 0xb34340805903dd 0x2b2439a855517e2 0x1e4440a81911a22 0xdfc18a828304ae)) (q (w 0x20d45bb836301f6 0x2024405880f108e 0x57401088511822 0x9c4d0812f0162) (w 0xb9c012806512ba 0x1d7c02589711306 0x2f9c34040358062 0x43c14e8467067a)))))) (q (q (q (q (q (w 0x77c0f087910f1e 0x251c11683a90756 0x257401a817702fa 0xc43af898300ca) (w 0xdcc1c28092806b 0x225c5bb828b01f6 0x202c4ef8847106a 0x5f48068fe51012)) (q (w 0xd42d885d1128e 0x4bc058815d0042 0x1944ae80271342 0x260c17380250062) (w 0x24a01ac04b12e2 0x79407d83730706 0x2a4441a889716ee 0x202440589df108e))) (q (q (w 0xb9c09788511822 0xe1c12787ce807f 0x1161ab8815107e 0xc5402ac31908f1) (w 0x153c2a98045808a 0x3ec1b983b704ae 0x2a4441a88971d0a 0xb9c404880b13be)) (q (w 0x1bf42a787ba80af 0x87c07d40598992 0x1a14014883900bf 0xedc08e89931146) (w 0x2c4010855307a6 0x25c401389a1025e 0xc4032895d0096 0x2dc0024067810e)))) (q (q (q (w 0x3ec22f801708ea 0x23c441c8133149e 0x2452002c8f311d6 0x117c05b806b8592) (w 0x3ec03dc837149e 0x14033804504ae 0x62c0c7805711ba 0x271c02c815d007e)) (q (w 0x944c182e7006a 0x2c401389a1025e 0x12c4b8806512ba 0x5c3e840458042) (w 0xe1c41c823501f6 0xd341a48d491146 0x2374002804506e6 0xfc0c5818f00ae))) (q (q (w 0xd44e3805902ba 0x4bc012898305ce 0x257405880271342 0x84025897100ca) (w 0x1403d83b4800b 0x1640ae802100ae 0x260c1738035138e 0x12c4b8812f004a)) (q (w 0x9c4d0806512ba 0xdc03540058162 0x4bc01085531552 0x12c4b880271342) (w 0x3e0201bc06512ba 0x38c401fc39b0802 0x28a4029812f0f0a 0x20dc52788811822))))) (q (q (q (q (w 0x203c01b82e7076a 0x16401083b5106e 0x4bc012898305ce 0x1944ae804b12e2) (w 0x170405880271342 0x11601a89c7000a 0x36dc18788df0321 0x3ec12b801706ae)) (q (w 0xdc405880f106a 0x5742aa90f71086 0x944c182e700b2 0x25740258971025e) (w 0x2c401389a100ca 0xd44e380050b82 0xafc4c94037808a 0x1a141e88473092e))) (q (q (w 0x225c0aa85290736 0x202c4ef880f14f2 0x2f202bc0870042 0x5c3e48061103e) (w 0x20dc0aa80fb04ae 0x38c401f852880b3 0x63c02c8881149e 0xdc02b88510316)) (q (w 0x268409780b10042 0x251c0128031004e 0xb9c032895d00a2 0x170402589711306) (w 0x11401a89c7000a 0x14a4200839a806f 0xfe2e085bd21ee 0x15544e2816f01bd)))) (q (q (q (w 0x2c400e85290a9a 0x25c401389a1025e 0x8b4032895d0096 0xe1c1c187d4803b) (w 0xfc00e8db716ee 0x29e444b80fb04ae 0x202c4ef8847106a 0x11401b88dd1012)) (q (w 0x271c0288947000a 0x844c182e7006a 0x9c4d0812f0162 0x1944ae804b12e2) (w 0x73200ecc23000b 0x95c1ab8317062a 0x1ffc0978c1101f6 0x214440588351012))) (q (q (w 0xefc1188914806b 0x7340e5837f00e6 0xba417187d3020e 0x5743fb8843006a) (w 0x25c442888090ffe 0x424c4e040378096 0x216201fc4a3094a 0xdfc1bc83770362)) (q (w 0xb7c1718107039a 0xdc01a800f0006 0x1f3c87b88410fe6 0x6642a7803f103a) (w 0x131c03c85c50aa6 0x1ffc44b801d128e 0x84428880913be 0x268409780b102ba))))))) (q (q (q (q (q (q (w 0x1944ae804b12e2 0x1344e380310ece 0x2002001c027000a 0x9040e88f8d106a) (w 0x1f544db891500ea 0x9546228f5706ae 0x41c1bf838f047a 0xb7c1718ab906f2)) (q (w 0x1fdc0ae804b12e2 0x271461189471086 0x237400b80fa801f 0x5e09789df14e6) (w 0x95c1ab80e100a9 0x7609783b501f6 0x7201ac08d00d5 0x202c01f8835103a))) (q (q (w 0xd444b88dd08be 0x2b4c007801711d6 0x154c611894702f2 0x842a6854f0aaa) (w 0x25740ae804b12e2 0x944d080b100ca 0x1344e380310ece 0xc0bb8027000a)) (q (w 0x643e9400f9086 0x38c4294805309aa 0x225c25a887b11ba 0x3c09783b71146) (w 0x257402589710042 0x9c4d080b100ca 0x2b244e0400f8006 0x4741bf8117002f)))) (q (q (q (w 0x8439a85550ea2 0x271c01289a10162 0x660138005009a 0xb6c3428fc71325) (w 0x25c401083b7023a 0x944d080b10096 0x1401380310ece 0x117201bc06512ba)) (q (w 0x41c1bf81d108aa 0x7416f82e306f2 0x1f143e887f11076 0x20e454888dd006a) (w 0x228c44c84b5100a 0x153c87b803f08be 0x251c0bd8179006e 0x8400780191846))) (q (q (w 0x25740ae804b12e2 0x944d080b100ca 0x1344e380310ece 0xc0bb8027000a) (w 0x8b41c980ec801f 0x3c2d885c5128e 0x1d9c4e3800302ee 0x9c0258005009a)) (q (w 0xb1c8ac40038062 0xdec0f08291047a 0x2ec1c981a505f6 0xeea002c22d0642) (w 0x43411680fd058e 0x17144a3822d03be 0x251c11680630b62 0x944649400f8b8a))))) (q (q (q (q (w 0x340308b971fea 0x5dc0d1819f02ae 0x251c002909d001e 0x2c4010876b0b8a) (w 0x25c401389a1025e 0xc4032895d0096 0x2d02002c5b10006 0x271c0018223045a)) (q (w 0x3ca2007c5b1000a 0x271c2d880030446 0x2b1c4c94019800a 0xf47a389b70412) (w 0x8400c8f57122a 0x3c01880030642 0x4bc00289c7009a 0x12c4b880271342))) (q (q (w 0x264a002c06512ba 0xb2448a820d02a6 0xc40018321000a 0x257401389a1025e) (w 0xe025897100ca 0x3cc03e800902a1 0x275a002c21701d6 0x1b5421580fb0c42)) (q (w 0x2b0426285ab022a 0x3e0128665035a 0x251c1e885c30869 0x3abc0a5819b0d82) (w 0x5142a240198afe 0x64006801d89ce 0x244c182e7001e 0x534466815510de)))) (q (q (q (w 0x6542d881371072 0x3e24e8021004a 0x5440038023019d 0x139c4eb83d10a92) (w 0xb342d585a90856 0x55c043891502ee 0x257408f8a3b1f36 0x203c43785b1001e)) (q (w 0x140128155032a 0x31cc4e08993093a 0x1a1434b8ba5136e 0x843db8f47175a) (w 0x157c2a6804b12e2 0xc4978f2f0ac6 0x3c7c0168b4e800b 0x36da007c7b1000e))) (q (q (w 0x42c0ab885d012a 0xf3c4c98099088a 0x5440068e270052 0x1d3c77084df0e96) (w 0x1d9c4c183210e5a 0x24bc4b8895d023e 0x20e4043805e8033 0x3102011c1370216)) (q (w 0xb65cb8027a0a2 0xb3c2448483030d 0x2842e58ff5011e 0x1504011802d07ce) (w 0x251c00c800b09ce 0x844ae811f00a2 0x1ec43a785630abe 0xb9c3af89c70e5a)))))) (q (q (q (q (q (w 0x12c4b883211306 0x27140028767001e 0xc797892f0aca 0x94c10740198a9a) (w 0x40c4e08b5720a2 0xab40548993128e 0x6400e800d0052 0x1d9c39689c7001e)) (q (w 0x143a783210ebe 0x15347978565138a 0x24bc02589710042 0x9c4e040058006) (w 0x127c02e81d50302 0x2448a898300e2 0x2b045578e370452 0x12c4b88021035a))) (q (q (w 0xa44c980050006 0x41447a08068801f 0x27043488be7059e 0x1524012872d03aa) (w 0x144b88021042e 0x3c0a880291326 0xc005804b000e 0xcec05c83208033)) (q (w 0x26dc3488bad0ca2 0x840ea81f51382 0x414c4d08993000a 0x127429d401d8096) (w 0x2eb47a389c1063e 0x47c4c9801d0e9e 0x2684001892f12e2 0x64013c04b20a6)))) (q (q (q (w 0x3e014800f12ba 0x270407888330bc1 0x1d3c0738bad05be 0x27141a78bf50042) (w 0x12c4b88003125e 0x2eb406d83208033 0x7540fa89c1136e 0x844d081250032)) (q (w 0x14001892f12e2 0x2fd44e280291326 0x2946ec402d8096 0x2b542f48d3903ae) (w 0x1c0258691059e 0x6408a82168063 0xc44e081d5004a 0xc49789710042))) (q (q (w 0x27140148993000a 0x3c016804b17ea 0x6408a8014801f 0x12740ea8789004a) (w 0x15e41a780311382 0x25c401089c517ea 0x14001892f0096 0x5600780291326)) (q (w 0x136c6a181ad09a5 0x6600383010bd2 0xb3c0888f4101a1 0x27043488be7175a) (w 0x64012872d03aa 0x25c40108d090876 0x1c00280030096 0x3c01489930016))))) (q (q (q (q (w 0xa400e4007802a 0x1c4d08125002a 0x12c4b88003125e 0x6ac013895c8017) (w 0x54003800b00e2 0x127427140078052 0x26dc4e0899307b2 0x1edc7a38bad0d2e)) (q (w 0x414c00280210642 0xc49789a1024a 0x2572005c04b12e2 0x8c1e884971546) (w 0x9401081390302 0x3e4c182e70d2e 0x28ea00ac2151fe9 0x2574043823f005e))) (q (q (w 0x414c24382b30562 0xc49789a1024a 0xb8434b804b12e2 0x1d9c4c182e7000e) (w 0x12c4b886970f6e 0x20e404582588033 0x289427188a307a2 0x6416689150956)) (q (w 0x3c00a804f1382 0x2b543b3898305ce 0x8400e86970f6e 0x4948298007000a) (w 0x25c4001892f1342 0x2e00580250096 0x3fd448a84ab0301 0x8416782cd1382)))) (q (q (q (w 0x27045e28180801f 0x1edc5d686850d2e 0x38c48a40158042 0x6040e384ab128e) (w 0x35e470e40198042 0x346fb843709ce 0x647fa81730156 0x844e081d51326)) (q (w 0x271c190834b000e 0x1400580150ebe 0x1d7c6b98214801b 0x66190834b0ece) (w 0x251a00ec04f1881 0x80c0e3891521e2 0xb3c00c8993003a 0x543af89c7001a))) (q (q (w 0x14001892f0042 0xdc4157400d8016 0xcc1d38b8d11be 0xd1c17d830103fa) (w 0x1d3c073802500e2 0x1cb40248c72802b 0x25c40058015001a 0x712005c0070096)) (q (w 0x2eb4342800d854e 0x271419085e91e8e 0x3200ac04b17ea 0x271434286950d22) (w 0x60468c81c4801b 0x11940c889828033 0xf7c52786f702ee 0x2d7409e89f50b92))))))))) (q (q (q (q (q (q (w 0x540eb848f092e 0x70c4e080191882 0xd3c006800f136e 0x2fd44b88003125e) (w 0x1400589c50096 0x21c179401d8042 0xe6c24b81870d8e 0x239447184b5149e)) (q (w 0x310400e863f0196 0x3c0e189c10032 0xd3c0068021136e 0x25c4001892f138a) (w 0x14005804b17ea 0xd3c0028015014a 0xc497800b138a 0x10200ac04b12e2))) (q (q (w 0x1400589c5014a 0x12c4b88003125e 0x5ac08c8046803b 0x1edc56a803b03ae) (w 0x3c10889c10096 0x544d0801d136e 0xd3c5fa8005001a 0xc497800b138a)) (q (w 0x1a1a006c04b12e2 0x293c46d83730ede 0x271c078883714e6 0x844d0804d024a) (w 0x25c4001892f069e 0x5607382df0096 0x7f416183710065 0x237c00a83010bd2)))) (q (q (q (w 0x1c002833f068e 0x12c0058bf5138a 0x3401280e70e9e 0xa9c167848e800f) (w 0xf844c984970c7e 0x293c46d80c50086 0x3c441b8a731102 0x1c07989a1024a)) (q (w 0xd3c5fa80050042 0xc497800b138a 0xb7c012804b12e2 0x26dc30b800d01ce) (w 0x16006874f1e8e 0x73c44f80bb128d 0x133c7d2823d0c7e 0x7544db89c1059e))) (q (q (w 0x841a7801503ea 0x414c4d0892f12e2 0xc2fd89291e5e 0x41642fc89930096) (w 0x1344e387b30f6a 0x2702003c0050bee 0x7d40ea89b7009e 0x8400389c50166)) (q (w 0x24a479790531342 0x17dc02580030bf6 0x1e00285f91326 0x125c02182db0301) (w 0x7544db89c10676 0x25c401080b303ea 0x3cbc82989a1125e 0xc2fd892912ba))))) (q (q (q (q (w 0x17e44c985f70096 0x11d40c2400b800a 0x3616d804308e2 0x245200ac1bb09e5) (w 0x2441d4801d8a7e 0xb7c6418fdf128e 0x3400a80e7213a 0x260c00589c5069e)) (q (w 0x3cbc4ae8993000e 0x17ec2fc89a120a6 0x25c401080050bee 0x16001892f0096) (w 0x62003c08300ed 0x840949089069e 0xc497804b12e2 0x2e4e08007135a))) (q (q (w 0x8fc1db883300dd 0x43140408f6f1ed6 0xe200ac2cf009a 0x544e381d70c7e) (w 0x344ae89ad069e 0x1a544e082cf0016 0x75409281f5136e 0x24bc4d08005000e)) (q (w 0x8402589710006 0x260c040816c802b 0x3c0c00f84970cd6 0x544e2908901d2) (w 0xb3c005800d12ba 0x7544db89c10d2a 0x26b4010846b03ea 0x26840928005000e)))) (q (q (q (w 0x12c4b88003125e 0xb3c0159088801b 0x1400ac9ad0d32 0x38dc0368ac08033) (w 0x7e70386011742 0x21444c180c7128d 0x7c4ae84bb02ce 0x21ec17783d10202)) (q (w 0x6c4518897096a 0x25c4010876b0b2e 0x26b4001892f0096 0x6458689c5000a) (w 0x7200dc9a11326 0x251c09683a90956 0x26b401086250326 0xc4978125000a))) (q (q (w 0x89200ec04b12e2 0x18c425385eb1fc2 0xbd41e286a705ce 0x1344c1801d12ba) (w 0x2704586801b138e 0x144d680210032 0xc49789a1024a 0x664c9804b12e2)) (q (w 0x984112861d102d 0xdcc1f0840d0026 0x225c46d816500de 0x220c43d87fd1072) (w 0xd3c092810509c6 0x3a140c980be8027 0x1894008809d106e 0x4c1e8801f12ba)))))) (q (q (q (q (q (w 0x26b40108019069e 0x24bc4d08125000a 0x264c02589710006 0x107400f4011801a) (w 0x6fc0aa895d1102 0x268400689930022 0xc497804b12e2 0x360028007135a)) (q (w 0x12ac4e082cf0015 0x251c1d4853f122a 0x4740c089c70b72 0x1c4d680210252) (w 0x12ac00b400b800a 0x41c41d4853f122a 0x2d41794011800a 0x24bc0258971010e))) (q (q (w 0x44747fa40138006 0x12441f78441001e 0x228c25a80130926 0x125c5818011076e) (w 0x14003804b0042 0x1a5c005800d0002 0x27a40eb40119326 0xad415981471eb6)) (q (w 0x1a5c000804b059e 0x1d5c11781f0802f 0x285c590850d0a22 0x3fd405083ef1716) (w 0x228c25a8013002e 0x1401080110736 0x1a5c005800d0002 0x10cc0eb40119326)))) (q (q (q (w 0x3fd415a8dd90322 0x166c2158b8b001e 0x6a400489830312 0x296460a801312ba) (w 0x228c44b8a4f096a 0x444a385b9076e 0x844c986970016 0xc497804b12e2)) (q (w 0x340028007135a 0x271431f805a8013 0x10cc09889c703ae 0x6241db8a4f0322) (w 0x12c4b889471ed6 0xb3c4d68003125e 0x2c620803b1306 0x1a44006800108d6))) (q (q (w 0x8400481d51382 0x2452007c005000e 0xf0c4ae822f1b82 0xec4c1800f0102) (w 0x270434882cf0016 0x34000800903aa 0x1400389ad0042 0x25741608d6a8013)) (q (w 0x363c0648a09047a 0x251c4e382250752 0x30406b8183032a 0x844c98b97093a) (w 0x27142b18007135a 0x24bc2b280151382 0x14004854d0006 0x3c7c6ec874a8017))))) (q (q (q (w 0x3ebc4e3400d8096 0xb3446f89151b1e 0x203c009800d056a 0x3fd40998155112e) (w 0x2c34b80a10f6e 0x44e280151382 0x242a68f2f0aca 0x26b4001892f0042)) (q (w 0x264a000c005000e 0x125c24e842b14ce 0x270408f80d910ae 0x41c402e816912ba) (w 0x25c2198983138e 0x1cb463990530d2a 0x8400289ad0002 0xc497804b12e2))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  intro h53 h87 h92 h95 h96 h112 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2012356 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3454,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z771 u95 95),(R u34 Z1800 34),(R u127 Z2428 127)⟩,⟨⟨(R Z296 u66 66),Z3722,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1077 18),Z1984,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z460,Z3886,Z460,Z460⟩,Z1274,(R u34 Z2135 34),Z2978⟩,⟨⟨Z624,Z4059,Z624,Z624⟩,Z1506,Z2281,Z3210⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R u65 Z115 65),(R u65 Z115 65)⟩,Z805,(R u98 Z1838 98),Z2610⟩,⟨⟨(R u87 Z332 87),Z3763,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u87 Z1158 87),Z2021,Z2872⟩,⟨⟨Z519,Z3919,Z519,Z519⟩,(R u82 Z1331 82),Z2180,(R u63 Z3019 63)⟩,⟨⟨Z652,(R (R Z4119 u53 53) u117 117),Z652,Z652⟩,(R u96 Z1538 96),Z2320,(R u63 Z3239 63)⟩⟩,⟨⟨⟨Z175,Z3586,Z175,Z175⟩,Z937,(R (R Z1903 u97 97) u117 117),Z2652⟩,⟨⟨Z378,Z3828,Z378,Z378⟩,(R u96 (R u87 Z1210 87) 96),(R Z2062 u112 112),Z2912⟩,⟨⟨Z548,Z3950,Z548,Z548⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2217 u123 123),Z3096⟩,⟨⟨Z677,(R (R Z4158 u53 53) u117 117),Z677,Z677⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u48 Z2343 48),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3651,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z986 18),(R u98 Z1943 98),Z2693⟩,⟨⟨(R u1 Z421 1),Z3861,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1236,Z2093,Z2948⟩,⟨⟨Z587,Z3978,Z587,Z587⟩,Z1471,(R u48 Z2240 48),(R u127 Z3154 127)⟩,⟨Z721,(R Z1768 u33 33),Z2382,Z3343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z776 u95 95),(R u34 Z1810 34),(R u48 Z2458 48)⟩,⟨⟨Z302,Z3735,Z302,Z302⟩,(R u18 Z1094 18),Z1997,(R u63 Z2814 63)⟩,⟨⟨(R Z484 u2 2),Z3901,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1283 u81 81),(R u98 Z2151 98),(R Z2991 u50 50)⟩,⟨⟨Z628,Z4063,Z628,Z628⟩,Z1510,Z2286,Z3222⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3525,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z811 96),Z1850,Z2620⟩,⟨⟨(R u87 Z340 87),Z3774,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u87 Z1167 87),(R u48 Z2029 48),Z2884⟩,⟨⟨Z525,Z3929,Z525,Z525⟩,Z1341,Z2195,(R u63 Z3029 63)⟩,⟨⟨Z657,Z4123,Z657,Z657⟩,(R u96 Z1542 96),Z2325,(R u63 Z3244 63)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3595,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u87 Z950 87),(R u34 Z1910 34),Z2665⟩,⟨⟨Z395,Z3832,Z395,Z395⟩,(R u87 Z1214 87),Z2067,Z2921⟩,⟨⟨Z555,Z3957,Z555,Z555⟩,Z1398,(R Z2221 u123 123),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z692,Z4162,Z692,Z692⟩,(R u98 Z1735 98),Z2361,Z3319⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1008 82),Z1955,(R Z2699 u114 114)⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1251,Z2106,Z2958⟩,⟨⟨Z598,Z4038,Z598,Z598⟩,Z1480,Z2252,(R Z3175 u117 117)⟩,⟨Z747,Z1778,(R u63 (R u48 Z2392 48) 63),Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3467,(R u1 Z89 1),(R u1 Z89 1)⟩,Z782,(R u34 Z1815 34),Z2488⟩,⟨⟨Z309,Z3741,Z309,Z309⟩,(R u82 Z1108 82),Z2008,(R u127 (R u87 Z2841 87) 127)⟩,⟨⟨(R Z509 u66 66),Z3908,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1290 18),(R u98 Z2158 98),Z2997⟩,⟨⟨Z633,Z4108,Z633,Z633⟩,(R u96 Z1528 96),Z2299,(R Z3227 u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3561,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z820 96),Z1867,Z2630⟩,⟨⟨Z344,Z3791,Z344,Z344⟩,(R (R u87 Z1177 87) u95 95),Z2041,Z2898⟩,⟨⟨Z539,Z3936,Z539,Z539⟩,Z1363,Z2200,(R u63 Z3036 63)⟩,⟨⟨Z663,Z4130,Z663,Z663⟩,(R u63 Z1566 63),Z2329,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3620,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u87 Z962 87),(R u34 Z1922 34),Z2678⟩,⟨⟨Z403,Z3840,Z403,Z403⟩,(R u87 Z1218 87),Z2076,Z2934⟩,⟨⟨Z559,Z3964,Z559,Z559⟩,Z1410,Z2226,(R u63 Z3125 63)⟩,⟨⟨Z697,Z4166,Z697,Z697⟩,Z1746,Z2365,Z3325⟩⟩,⟨⟨⟨Z244,Z3688,Z244,Z244⟩,Z1023,Z1964,Z2773⟩,⟨⟨(R u65 Z443 65),Z3878,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1260 u17 17),(R Z2114 u97 97),(R Z2962 u123 123)⟩,⟨⟨(R Z615 u92 92),(R (R Z4045 u53 53) u117 117),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1490,Z2259,Z3194⟩,⟨Z752,Z1790,(R u63 Z2399 63),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3495,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u48 Z790 48),(R u98 Z1828 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z328,Z3759,Z328,Z328⟩,(R u82 Z1119 82),(R u48 Z2013 48),Z2859⟩,⟨⟨Z515,Z3915,Z515,Z515⟩,(R u18 Z1303 18),Z2170,(R Z3013 u114 114)⟩,⟨⟨Z647,Z4112,Z647,Z647⟩,Z1533,Z2309,(R u63 Z3234 63)⟩⟩,⟨⟨⟨Z158,Z3579,Z158,Z158⟩,(R u82 Z907 82),Z1882,(R Z2642 u123 123)⟩,⟨⟨Z353,Z3813,Z353,Z353⟩,Z1182,Z2053,(R Z2907 u128 128)⟩,⟨⟨Z544,Z3940,Z544,Z544⟩,Z1367,Z2207,Z3091⟩,⟨⟨Z667,Z4154,Z667,Z667⟩,(R u96 Z1646 96),(R u48 Z2333 48),(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3637,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z981 18),(R u98 Z1936 98),Z2682⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1225 96),(R Z2086 u33 33),Z2944⟩,⟨⟨Z563,Z3971,Z563,Z563⟩,Z1447,Z2231,(R u63 Z3137 63)⟩,⟨Z713,Z1763,(R Z2377 u112 112),Z3335⟩⟩,⟨⟨⟨Z276,Z3706,Z276,Z276⟩,(R u87 Z1052 87),Z1977,Z2794⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1267,(R u34 Z2122 34),Z2966⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,(R Z1496 u95 95),(R Z2272 u112 112),Z3199⟩,⟨Z759,(R Z1795 u97 97),(R u127 Z2422 127),Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z773 u95 95),(R u34 Z1801 34),(R Z2430 u112 112)⟩,⟨⟨(R Z298 u66 66),Z3724,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),Z1985,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z471,Z3895,Z471,Z471⟩,Z1277,(R u34 Z2137 34),Z2984⟩,⟨⟨Z625,(R (R Z4060 u53 53) u117 117),Z625,Z625⟩,Z1507,Z2282,Z3212⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z806 96),(R u98 Z1839 98),Z2615⟩,⟨⟨Z333,Z3764,Z333,Z333⟩,(R u87 Z1159 87),(R u48 Z2025 48),Z2880⟩,⟨⟨Z520,Z3923,Z520,Z520⟩,(R u82 Z1332 82),Z2186,(R u63 Z3023 63)⟩,⟨⟨Z653,Z4120,Z653,Z653⟩,(R u96 Z1539 96),Z2321,(R u63 Z3240 63)⟩⟩,⟨⟨⟨Z184,Z3587,Z184,Z184⟩,(R (R Z940 u17 17) u23 23),(R (R Z1904 u97 97) u117 117),Z2653⟩,⟨⟨Z386,Z3829,Z386,Z386⟩,(R u87 Z1211 87),(R Z2063 u112 112),Z2915⟩,⟨⟨Z550,Z3951,Z550,Z550⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2218,Z3111⟩,⟨⟨Z680,(R (R Z4159 u53 53) u117 117),Z680,Z680⟩,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R u48 Z2344 48),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3654,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z997 82),(R u98 Z1948 98),(R Z2695 u114 114)⟩,⟨⟨(R u1 Z423 1),Z3863,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1239,Z2096,Z2955⟩,⟨⟨Z588,Z3979,Z588,Z588⟩,Z1473,(R u48 Z2241 48),(R u127 Z3162 127)⟩,⟨Z724,(R Z1769 u33 33),(R u63 (R u48 Z2385 48) 63),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R u65 Z28 65),(R u65 Z28 65)⟩,Z777,(R u34 Z1811 34),(R u48 Z2459 48)⟩,⟨⟨Z304,Z3737,Z304,Z304⟩,(R u18 Z1095 18),Z2005,(R u63 Z2823 63)⟩,⟨⟨Z491,Z3902,Z491,Z491⟩,(R Z1285 u81 81),(R u98 Z2152 98),Z2992⟩,⟨⟨Z630,Z4064,Z630,Z630⟩,Z1519,Z2295,(R Z3224 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R u65 Z126 65),(R u65 Z126 65)⟩,Z814,Z1852,Z2621⟩,⟨⟨Z341,Z3784,Z341,Z341⟩,(R u87 Z1168 87),(R u48 Z2031 48),Z2889⟩,⟨⟨Z529,Z3930,Z529,Z529⟩,Z1342,Z2196,(R u63 Z3030 63)⟩,⟨⟨Z658,Z4127,Z658,Z658⟩,Z1545,Z2326,(R u63 Z3245 63)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3596,(R Z191 u66 66),(R Z191 u66 66)⟩,Z952,(R u34 Z1916 34),Z2666⟩,⟨⟨Z399,Z3833,Z399,Z399⟩,(R u87 Z1215 87),Z2070,Z2922⟩,⟨⟨Z556,Z3958,Z556,Z556⟩,Z1402,(R Z2222 u123 123),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z693,Z4163,Z693,Z693⟩,(R u98 Z1736 98),Z2362,Z3320⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3683,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1009 82),Z1958,Z2753⟩,⟨⟨(R u65 Z437 65),Z3873,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1254,Z2109,(R Z2959 u123 123)⟩,⟨⟨(R Z612 u92 92),Z4039,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1481,Z2253,Z3177⟩,⟨Z748,Z1780,(R u63 Z2394 63),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u48 Z784 48),Z1824,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z315,Z3745,Z315,Z315⟩,(R u82 Z1109 82),Z2009,(R u127 Z2849 127)⟩,⟨⟨(R Z510 u66 66),Z3912,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1297 18),(R u98 Z2160 98),Z2998⟩,⟨⟨Z634,(R (R Z4109 u53 53) u117 117),Z634,Z634⟩,(R u96 Z1529 96),Z2300,(R Z3229 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z825 u112 112),(R (R Z1875 u33 33) u53 53),Z2632⟩,⟨⟨(R u87 Z345 87),Z3792,(R u87 Z345 87),(R u87 Z345 87)⟩,(R (R u87 Z1179 87) u95 95),Z2043,Z2901⟩,⟨⟨Z541,Z3937,Z541,Z541⟩,Z1364,Z2201,(R u63 Z3037 63)⟩,⟨⟨Z664,Z4131,Z664,Z664⟩,(R u63 Z1569 63),(R u48 Z2330 48),(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3632,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z967 u81 81),(R u34 Z1923 34),Z2679⟩,⟨⟨Z404,Z3841,Z404,Z404⟩,(R u96 Z1222 96),Z2077,Z2935⟩,⟨⟨Z560,Z3965,Z560,Z560⟩,Z1414,(R u48 Z2228 48),(R u63 Z3127 63)⟩,⟨⟨Z700,Z4167,Z700,Z700⟩,Z1751,Z2374,Z3327⟩⟩,⟨⟨⟨Z249,Z3690,Z249,Z249⟩,(R (R (R Z1045 u17 17) u23 23) u53 53),Z1965,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1262,(R Z2115 u97 97),Z2963⟩,⟨⟨(R Z616 u92 92),Z4046,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1493,Z2265,Z3195⟩,⟨Z754,Z1791,(R u63 Z2401 63),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3496,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u48 Z792 48),(R u98 Z1829 98),Z2594⟩,⟨⟨(R u87 Z329 87),Z3760,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u82 Z1120 82),(R u48 Z2016 48),Z2860⟩,⟨⟨Z516,Z3916,Z516,Z516⟩,(R u82 Z1319 82),Z2173,(R Z3015 u114 114)⟩,⟨⟨Z648,Z4113,Z648,Z648⟩,Z1534,Z2311,(R u63 Z3236 63)⟩⟩,⟨⟨⟨Z159,Z3581,Z159,Z159⟩,(R u82 Z910 82),Z1887,(R Z2645 u123 123)⟩,⟨⟨Z365,Z3816,Z365,Z365⟩,Z1198,Z2056,(R Z2909 u128 128)⟩,⟨⟨Z545,Z3944,Z545,Z545⟩,Z1381,Z2209,Z3092⟩,⟨⟨Z668,Z4155,Z668,Z668⟩,(R u96 (R (R Z1653 u92 92) u95 95) 96),Z2339,(R u63 Z3266 63)⟩⟩,⟨⟨⟨Z218,Z3639,Z218,Z218⟩,(R u18 Z982 18),(R u98 Z1937 98),Z2690⟩,⟨⟨(R u1 Z411 1),Z3858,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1226 96),(R Z2088 u33 33),Z2945⟩,⟨⟨Z564,Z3975,Z564,Z564⟩,Z1466,Z2233,(R u63 Z3140 63)⟩,⟨Z716,Z1764,(R Z2378 u112 112),Z3337⟩⟩,⟨⟨⟨Z283,Z3716,Z283,Z283⟩,(R u87 Z1063 87),Z1979,Z2799⟩,⟨⟨(R u65 Z452 65),Z3883,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1268,(R u34 Z2125 34),Z2968⟩,⟨⟨Z620,Z4053,Z620,Z620⟩,(R Z1497 u95 95),(R Z2274 u112 112),Z3200⟩,⟨Z761,(R Z1796 u97 97),(R u127 Z2424 127),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3458,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z774 u95 95),(R u34 Z1802 34),(R u48 Z2446 48)⟩,⟨⟨(R Z299 u66 66),Z3726,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1083 18),Z1988,Z2806⟩,⟨⟨Z472,Z3896,Z472,Z472⟩,Z1280,(R u98 Z2145 98),(R Z2989 u50 50)⟩,⟨⟨Z626,Z4061,Z626,Z626⟩,Z1508,Z2283,Z3220⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R u65 Z117 65),(R u65 Z117 65)⟩,Z808,(R u98 Z1840 98),Z2616⟩,⟨⟨(R u87 Z334 87),Z3765,(R u87 Z334 87),(R u87 Z334 87)⟩,(R u87 Z1161 87),(R u48 Z2026 48),Z2881⟩,⟨⟨Z522,Z3924,Z522,Z522⟩,(R u82 Z1334 82),Z2191,(R u63 Z3024 63)⟩,⟨⟨Z654,Z4121,Z654,Z654⟩,(R u96 Z1540 96),Z2323,(R u63 Z3241 63)⟩⟩,⟨⟨⟨Z185,Z3589,Z185,Z185⟩,(R u87 Z948 87),Z1905,Z2654⟩,⟨⟨Z388,Z3830,Z388,Z388⟩,(R u87 Z1212 87),Z2064,Z2919⟩,⟨⟨Z551,Z3955,Z551,Z551⟩,(R (R Z1393 u95 95) u123 123),(R Z2219 u123 123),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z681,(R (R Z4160 u53 53) u117 117),Z681,Z681⟩,(R u34 Z1719 34),(R u48 Z2345 48),Z3317⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3661,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z999 82),(R u98 Z1949 98),(R Z2696 u114 114)⟩,⟨⟨(R u1 Z424 1),Z3864,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1242,Z2102,Z2956⟩,⟨⟨Z590,Z3980,Z590,Z590⟩,Z1478,(R u48 Z2242 48),(R u127 Z3163 127)⟩,⟨Z735,(R Z1770 u33 33),(R u63 (R u48 Z2388 48) 63),Z3361⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3464,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z778,(R u34 Z1812 34),(R u48 Z2460 48)⟩,⟨⟨Z305,Z3738,Z305,Z305⟩,(R u82 Z1103 82),Z2006,(R u127 Z2837 127)⟩,⟨⟨Z497,Z3906,Z497,Z497⟩,(R Z1286 u81 81),(R u98 Z2154 98),Z2994⟩,⟨⟨Z631,Z4103,Z631,Z631⟩,Z1520,Z2296,(R Z3225 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z815 96),Z1854,Z2623⟩,⟨⟨(R u87 Z342 87),Z3787,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u87 Z1174 87),Z2034,Z2892⟩,⟨⟨Z530,Z3934,Z530,Z530⟩,Z1346,Z2197,(R u63 Z3031 63)⟩,⟨⟨Z659,(R (R Z4128 u53 53) u117 117),Z659,Z659⟩,Z1546,Z2327,(R u63 Z3246 63)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3606,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u87 Z960 87),(R u34 Z1917 34),(R Z2670 u50 50)⟩,⟨⟨Z401,Z3835,Z401,Z401⟩,(R u96 (R u87 Z1216 87) 96),Z2071,Z2928⟩,⟨⟨Z557,Z3959,Z557,Z557⟩,Z1403,Z2223,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z694,Z4164,Z694,Z694⟩,(R u98 Z1739 98),Z2363,Z3321⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3684,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1012 82),Z1961,Z2767⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1256 u17 17),(R Z2111 u97 97),(R Z2960 u123 123)⟩,⟨⟨Z613,Z4040,Z613,Z613⟩,Z1482,Z2257,Z3182⟩,⟨Z749,Z1781,(R u63 Z2396 63),Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3489,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u48 Z786 48),(R u98 Z1826 98),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z318,Z3756,Z318,Z318⟩,(R u82 Z1113 82),Z2010,(R u127 (R u87 Z2850 87) 127)⟩,⟨⟨Z512,(R (R Z3913 u53 53) u117 117),Z512,Z512⟩,(R u18 Z1299 18),(R u98 Z2161 98),Z3004⟩,⟨⟨Z645,Z4110,Z645,Z645⟩,(R u96 Z1530 96),Z2302,(R u63 Z3232 63)⟩⟩,⟨⟨⟨Z139,Z3575,Z139,Z139⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1877 u33 33) u53 53),Z2636⟩,⟨⟨(R u87 Z346 87),Z3794,(R u87 Z346 87),(R u87 Z346 87)⟩,(R (R u87 Z1180 87) u95 95),Z2044,Z2904⟩,⟨⟨Z542,Z3938,Z542,Z542⟩,Z1365,Z2203,Z3071⟩,⟨⟨Z665,Z4132,Z665,Z665⟩,(R u63 Z1572 63),(R u48 Z2331 48),(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3633,(R u1 Z206 1),(R u1 Z206 1)⟩,Z970,(R u34 Z1924 34),Z2680⟩,⟨⟨Z405,Z3848,Z405,Z405⟩,(R u96 Z1223 96),Z2080,Z2938⟩,⟨⟨Z561,Z3969,Z561,Z561⟩,(R Z1415 u32 32),(R u48 Z2229 48),(R u63 Z3128 63)⟩,⟨Z701,Z1752,Z2375,Z3328⟩⟩,⟨⟨⟨Z261,Z3697,Z261,Z261⟩,(R (R (R Z1046 u17 17) u23 23) u53 53),Z1968,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1264,(R Z2116 u97 97),(R Z2964 u123 123)⟩,⟨⟨(R Z617 u92 92),Z4047,(R Z617 u92 92),(R Z617 u92 92)⟩,(R Z1494 u95 95),Z2269,Z3196⟩,⟨Z755,Z1792,(R u63 Z2402 63),Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3498,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u48 Z795 48),(R u98 Z1836 98),Z2601⟩,⟨⟨Z330,Z3761,Z330,Z330⟩,(R u82 Z1121 82),(R u48 Z2019 48),Z2862⟩,⟨⟨Z517,Z3917,Z517,Z517⟩,(R u82 Z1322 82),Z2174,(R Z3016 u114 114)⟩,⟨⟨Z650,Z4114,Z650,Z650⟩,Z1535,Z2315,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3582,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1893,(R Z2646 u123 123)⟩,⟨⟨Z375,Z3817,Z375,Z375⟩,Z1201,(R Z2059 u112 112),(R Z2910 u128 128)⟩,⟨⟨Z546,Z3945,Z546,Z546⟩,(R (R Z1388 u92 92) u95 95),Z2211,Z3093⟩,⟨⟨Z669,Z4156,Z669,Z669⟩,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R u48 Z2341 48),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3641,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z983 18),(R u98 Z1938 98),Z2691⟩,⟨⟨(R u1 Z414 1),Z3859,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1228 96),(R Z2089 u33 33),Z2946⟩,⟨⟨Z565,(R (R Z3976 u53 53) u117 117),Z565,Z565⟩,Z1469,(R u48 Z2235 48),(R u127 Z3151 127)⟩,⟨Z719,Z1765,(R Z2379 u112 112),Z3339⟩⟩,⟨⟨⟨Z289,Z3718,Z289,Z289⟩,(R (R Z1074 u81 81) u117 117),Z1982,(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,Z1271,(R u34 Z2128 34),Z2971⟩,⟨⟨Z621,Z4054,Z621,Z621⟩,(R Z1499 u95 95),(R Z2275 u112 112),Z3201⟩,⟨Z763,(R Z1798 u97 97),(R u127 Z2425 127),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z775 u95 95),(R u34 Z1803 34),(R u48 Z2456 48)⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,(R u18 Z1089 18),Z1993,(R u63 Z2811 63)⟩,⟨⟨(R Z483 u2 2),Z3897,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1282 u81 81),(R u98 Z2148 98),(R Z2990 u50 50)⟩,⟨⟨Z627,Z4062,Z627,Z627⟩,Z1509,Z2285,Z3221⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z809 96),(R u98 Z1841 98),Z2619⟩,⟨⟨(R u87 Z336 87),Z3773,(R u87 Z336 87),(R u87 Z336 87)⟩,(R u87 Z1162 87),(R u48 Z2028 48),Z2883⟩,⟨⟨Z524,Z3928,Z524,Z524⟩,(R Z1337 u92 92),Z2193,(R u63 Z3025 63)⟩,⟨⟨Z656,Z4122,Z656,Z656⟩,(R u96 Z1541 96),Z2324,(R u63 Z3243 63)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3591,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u87 Z949 87),(R u34 Z1906 34),Z2664⟩,⟨⟨Z389,Z3831,Z389,Z389⟩,(R u96 (R u87 Z1213 87) 96),Z2065,Z2920⟩,⟨⟨Z554,(R (R Z3956 u53 53) u117 117),Z554,Z554⟩,Z1397,(R Z2220 u123 123),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z691,(R (R Z4161 u53 53) u117 117),Z691,Z691⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2354,Z3318⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3670,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R Z2697 u114 114)⟩,⟨⟨(R u1 Z426 1),Z3866,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1248,Z2103,Z2957⟩,⟨⟨Z591,Z4034,Z591,Z591⟩,Z1479,Z2247,(R u127 Z3166 127)⟩,⟨Z746,Z1777,(R u63 (R u48 Z2390 48) 63),Z3385⟩⟩⟩,⟨⟨⟨⟨Z88,Z3465,Z88,Z88⟩,(R u48 Z781 48),(R u34 Z1813 34),(R u48 Z2461 48)⟩,⟨⟨Z307,Z3739,Z307,Z307⟩,(R u82 Z1107 82),Z2007,(R u127 Z2840 127)⟩,⟨⟨Z498,Z3907,Z498,Z498⟩,Z1288,(R u98 Z2157 98),Z2995⟩,⟨⟨Z632,Z4104,Z632,Z632⟩,(R u96 Z1527 96),Z2297,(R Z3226 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z817 96),Z1856,Z2624⟩,⟨⟨(R u87 Z343 87),Z3789,(R u87 Z343 87),(R u87 Z343 87)⟩,(R (R u87 Z1176 87) u95 95),Z2040,Z2897⟩,⟨⟨Z531,(R (R Z3935 u53 53) u117 117),Z531,Z531⟩,Z1347,Z2198,(R u63 Z3035 63)⟩,⟨⟨Z660,Z4129,Z660,Z660⟩,Z1551,Z2328,(R u63 Z3247 63)⟩⟩,⟨⟨⟨Z194,Z3613,Z194,Z194⟩,(R u87 Z961 87),(R u34 Z1918 34),(R Z2671 u50 50)⟩,⟨⟨Z402,Z3837,Z402,Z402⟩,(R u96 (R u87 Z1217 87) 96),Z2074,Z2933⟩,⟨⟨Z558,Z3960,Z558,Z558⟩,Z1404,(R u48 Z2224 48),Z3124⟩,⟨⟨Z695,Z4165,Z695,Z695⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2364,Z3324⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3686,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1021 u92 92),Z1962,Z2768⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1259 u17 17),(R Z2112 u97 97),(R Z2961 u123 123)⟩,⟨⟨(R Z614 u92 92),Z4044,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1483,Z2258,Z3183⟩,⟨Z751,Z1789,(R u63 Z2398 63),Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3491,(R u1 Z100 1),(R u1 Z100 1)⟩,Z788,(R u98 Z1827 98),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨(R Z323 u23 23),Z3758,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1115 82),Z2011,(R u127 (R u87 Z2852 87) 127)⟩,⟨⟨Z513,Z3914,Z513,Z513⟩,(R u18 Z1302 18),(R u98 Z2163 98),Z3007⟩,⟨⟨Z646,Z4111,Z646,Z646⟩,Z1532,Z2306,(R u63 Z3233 63)⟩⟩,⟨⟨⟨Z146,Z3578,Z146,Z146⟩,(R u82 Z906 82),Z1880,(R Z2641 u123 123)⟩,⟨⟨Z348,Z3799,Z348,Z348⟩,(R (R u87 Z1181 87) u95 95),Z2047,(R Z2906 u128 128)⟩,⟨⟨Z543,Z3939,Z543,Z543⟩,Z1366,Z2205,Z3074⟩,⟨⟨Z666,(R (R Z4153 u53 53) u117 117),Z666,Z666⟩,(R (R Z1574 u23 23) u32 32),(R u48 Z2332 48),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3635,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z972 18),(R u98 Z1932 98),Z2681⟩,⟨⟨Z406,Z3849,Z406,Z406⟩,Z1224,Z2083,Z2943⟩,⟨⟨Z562,Z3970,Z562,Z562⟩,(R Z1420 u32 32),(R u48 Z2230 48),(R u63 Z3136 63)⟩,⟨Z705,Z1754,(R Z2376 u112 112),Z3333⟩⟩,⟨⟨⟨Z275,Z3703,Z275,Z275⟩,(R u87 Z1051 87),Z1974,Z2793⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1265,(R u34 Z2119 34),Z2965⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,(R Z1495 u95 95),(R Z2271 u112 112),Z3198⟩,⟨Z757,(R Z1794 u97 97),(R u127 Z2420 127),Z3420⟩⟩⟩,⟨⟨⟨⟨Z113,Z3500,Z113,Z113⟩,Z804,(R u98 Z1837 98),Z2604⟩,⟨⟨Z331,Z3762,Z331,Z331⟩,(R u87 Z1156 87),(R u48 Z2020 48),Z2865⟩,⟨⟨Z518,Z3918,Z518,Z518⟩,(R u82 Z1323 82),Z2178,(R Z3017 u114 114)⟩,⟨⟨Z651,Z4118,Z651,Z651⟩,Z1536,Z2319,(R u63 Z3238 63)⟩⟩,⟨⟨⟨Z172,Z3585,Z172,Z172⟩,Z917,(R (R Z1901 u97 97) u117 117),Z2647⟩,⟨⟨Z377,Z3826,Z377,Z377⟩,(R (R Z1203 u23 23) u32 32),(R Z2061 u112 112),(R Z2911 u128 128)⟩,⟨⟨Z547,Z3949,Z547,Z547⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2214,Z3094⟩,⟨⟨Z670,Z4157,Z670,Z670⟩,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R u48 Z2342 48),(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3644,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z985 18),(R u98 Z1942 98),Z2692⟩,⟨⟨(R u1 Z417 1),Z3860,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,Z2091,Z2947⟩,⟨⟨Z569,Z3977,Z569,Z569⟩,Z1470,(R u48 Z2236 48),(R u127 Z3153 127)⟩,⟨Z720,Z1766,(R Z2381 u112 112),Z3341⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3719,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1076,Z1983,(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,Z1273,(R u34 Z2134 34),Z2977⟩,⟨⟨Z622,Z4055,Z622,Z622⟩,Z1500,Z2276,Z3208⟩,⟨Z765,Z1799,(R u127 Z2427 127),Z3452⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
