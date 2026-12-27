import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2519578 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 161630893957126) (lf 114912858316945) (lf 3293453)) (node (lf 96216999387275) (lf 1071953480082866318) (lf 1810525) (lf 3539297)) (node (lf 10268893319) (lf 138001260109979) (lf 130857454813350) (lf 138549069316126)) (node (lf 1288047087694594062) (lf 15638077641) (lf 1657386792527921200) (lf 1288047087694594062))) (node (node (lf 13356032135) (lf 15637749927) (lf 8855378520966094717072) (lf 3309861)) (node (lf 7600842271574581174410) (lf 132503030849681) (lf 121510733389981) (lf 3391869)) (node (lf 972861642219094152) (lf 68723839311901) (lf 1630362445917470794) (lf 119859653066816)) (node (lf 53328528793629) (lf 120410282221707) (lf 679987) (lf 53328528793629))) (node (node (lf 13624254603) (lf 837765199746654346) (lf 16443449557) (lf 3350935)) (node (lf 7674566190327676371080) (lf 12148170899) (lf 14967070927) (lf 131951059927056)) (node (lf 120409073885339) (lf 139100905906333) (lf 9224444023324234301610) (lf 131956025983066)) (node (lf 53330676293649) (lf 15906480331) (lf 16846250171) (lf 53330676293649))) (node (node (lf 95118293082253) (lf 15906349229) (lf 1008925627771322520) (lf 3408207)) (node (lf 14161240211) (lf 11946737814) (lf 123710025113761) (lf 113260167282716)) (node (lf 121506572230805) (lf 14228750536) (lf 1135039063399416012) (lf 121506572230805)) (node (lf 123708011454621) (lf 8191291231262545068174) (lf 1139544861982818492) (lf 123708011454621)))) (node (node (node (lf 9799024774) (lf 1384615) (lf 132506252353743) (lf 3211543)) (node (lf 113809185431687) (lf 35737416622097) (lf 68725718605853) (lf 3391851)) (node (lf 1253401) (lf 1126003273486385306) (lf 1908841) (lf 123156980039726)) (node (lf 88521357582479) (lf 15638012041) (lf 132507192074449) (lf 88521357582479))) (node (node (lf 110511187435657) (lf 1044931881915957384) (lf 6107603027) (lf 3326251)) (node (lf 82209907429036952849072140) (lf 106114751733905) (lf 139103322218701) (lf 3383707)) (node (lf 32437673631771) (lf 139101174472891) (lf 131407546245323) (lf 1687630)) (node (lf 35736342749201) (lf 129206509461643) (lf 16980549813) (lf 35736342749201))) (node (node (lf 11476885643) (lf 4094009387) (lf 16443416725) (lf 3506497)) (node (lf 7674638256168252833928) (lf 4094107701) (lf 1843297) (lf 102264782405656)) (node (lf 120409073901723) (lf 1581121) (lf 62129722712141) (lf 138553498501216)) (node (lf 123705863954589) (lf 14027432077) (lf 1711436585663037532) (lf 123705863954589))) (node (node (lf 918828891648401546) (lf 11142049619144025096206) (lf 1558296054712582170) (lf 3211609)) (node (lf 99516339658901) (lf 1531963) (lf 123709622460577) (lf 128653330300956)) (node (lf 121508719730837) (lf 113263121064070) (lf 16175194347) (lf 121508719730837)) (node (lf 123708011454609) (lf 8781650092016033906830) (lf 16779165918) (lf 123708011454609)))) (node (node (node (lf 2617434119) (lf 1384489) (lf 123709085556881) (lf 3359007)) (node (lf 96217938911371) (lf 106114751783085) (lf 105180088500219139439820828) (lf 3457393)) (node (lf 88520954929289) (lf 35738222026797) (lf 16175145129) (lf 1523770)) (node (lf 999887088878043286) (lf 58829979639883) (lf 1085498367919390896) (lf 999887088878043286))) (node (node (lf 1006739467) (lf 10994736881380184383498) (lf 5973385299) (lf 3506479)) (node (lf 114908697059465) (lf 7084346957107568115856) (lf 139103053652125) (lf 95667175669776)) (node (lf 50029859659787) (lf 139100906021037) (lf 130307900137643) (lf 131955220676686)) (node (lf 35736342732825) (lf 1053962173263995018) (lf 16376463576) (lf 35736342732825))) (node (node (lf 15944059559947) (lf 11879686315) (lf 1549287205720621080) (lf 3195205)) (node (lf 3422773267) (lf 12685058197) (lf 1585320401323098144) (lf 119856968712216)) (node (lf 8043618171440365453450) (lf 12953551024) (lf 132507057873101) (lf 8043618171440365453450)) (node (lf 106113677910161) (lf 8707854109071898132620) (lf 139105067245757) (lf 106113677910161))) (node (node (lf 43433863553039) (lf 1360113478899384334) (lf 121510733373595) (lf 3539291)) (node (lf 1237015) (lf 1414163272302936090) (lf 1013431976446263456) (lf 102265185058846)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 1958123) (lf 8117414157133615939732)) (node (lf 8265006124671624773776) (lf 62128917192783) (lf 3293443) (lf 8265006124671624773776)))) (node (node (node (lf 10134610055) (lf 3825541129) (lf 132505178546321) (lf 3522847)) (node (lf 113810124955783) (lf 97318524493969) (lf 123709890977949) (lf 3252619)) (node (lf 119307280490633) (lf 35738221977629) (lf 16175145129) (lf 131953878499386)) (node (lf 1318945) (lf 12175328513094859710474) (lf 958547) (lf 1318945))) (node (node (lf 5033517067) (lf 102816082649227) (lf 14564368595) (lf 3391803)) (node (lf 114908697043081) (lf 8855301943827497287824) (lf 9298154428528259072156) (lf 1179664)) (node (lf 102815008792731) (lf 106115557073053) (lf 129207851638955) (lf 1917034)) (node (lf 53330676293661) (lf 5436448781) (lf 16980599019) (lf 53330676293661))) (node (node (lf 86321394720907) (lf 12685025453) (lf 15101272265) (lf 3162443)) (node (lf 10403111059) (lf 11946737814) (lf 123710025212113) (lf 138548666662936)) (node (lf 85837127663781805736280076) (lf 178126521466952) (lf 139104396091597) (lf 85837127663781805736280076)) (node (lf 106113677893785) (lf 1504246261309030414) (lf 1139548161054703836) (lf 106113677893785))) (node (node (lf 43433863536647) (lf 97318524477583) (lf 9224371956933029675162) (lf 3408225)) (node (lf 87421443301523) (lf 138001394393267) (lf 15638225063) (lf 119857371365406)) (node (lf 1302559) (lf 14564270279) (lf 1958063) (lf 1302559)) (node (lf 1482921) (lf 62128917192777) (lf 3482023) (lf 1482921))))) (node (node (node (node (lf 1138823) (lf 11745435815) (lf 123709085573321) (lf 3244303)) (node (lf 113809185431691) (lf 1071953480082833550) (lf 68725987057755) (lf 3211625)) (node (lf 10671546515) (lf 846779546229620890) (lf 127558517047462) (lf 105564793733166)) (node (lf 1288047087694561294) (lf 14027399305) (lf 1657386792527724592) (lf 1288047087694561294))) (node (node (lf 84122371432583) (lf 11879653513) (lf 8855446076609906966672) (lf 3326245)) (node (lf 7600842271574581174406) (lf 106114751766673) (lf 139103053766813) (lf 3416479)) (node (lf 972865490711134344) (lf 106115557187765) (lf 1630362445917470762) (lf 123158187999296)) (node (lf 18144022437905) (lf 129206375243915) (lf 2007157) (lf 18144022437905))) (node (node (lf 10403045515) (lf 1053937981860438154) (lf 14564368533) (lf 3375425)) (node (lf 7674638247921714299016) (lf 102816485367955) (lf 14967070879) (lf 138548129792016)) (node (lf 102815008776339) (lf 7084401006900703232156) (lf 9224444022773874507946) (lf 138553095848026)) (node (lf 88521357631641) (lf 13758980237) (lf 16846119099) (lf 88521357631641))) (node (node (lf 112710479126669) (lf 15906218125) (lf 1794139) (lf 3457359)) (node (lf 14161436819) (lf 35737953542169) (lf 123709890961617) (lf 1277980)) (node (lf 121506572230797) (lf 1630279) (lf 1080994218401956012) (lf 121506572230797)) (node (lf 106113677861009) (lf 8781587041621250719886) (lf 2056431) (lf 106113677861009)))) (node (node (node (lf 1105927) (lf 11745419399) (lf 123709085573265) (lf 3391773)) (node (lf 96217938927759) (lf 62126769446959) (lf 68725987057749) (lf 3244397)) (node (lf 48929945346069) (lf 1126002723126591642) (lf 197919140020264) (lf 128654538260526)) (node (lf 122606352326807) (lf 8560262142083443769480) (lf 132507057856721) (lf 122606352326807))) (node (node (lf 900812294115631238) (lf 1400875) (lf 6107586579) (lf 3359023)) (node (lf 82209907429036952849072136) (lf 132504104607913) (lf 123709890863261) (lf 83572547584016)) (node (lf 50029859676187) (lf 103916399665309) (lf 131407546245291) (lf 119860592590926)) (node (lf 53328528793617) (lf 129207314768011) (lf 16443416757) (lf 53328528793617))) (node (node (lf 13624369291) (lf 7315234859) (lf 1777753) (lf 3522881)) (node (lf 1543675923) (lf 12685058227) (lf 53332555800657) (lf 105563317338136)) (node (lf 120409073868947) (lf 1441187618913386528) (lf 68727060930637) (lf 131957099724906)) (node (lf 88521357598865) (lf 15906611405) (lf 1711436585663037500) (lf 88521357598865))) (node (node (lf 1171471) (lf 1360113478899417126) (lf 1558295504352788506) (lf 3359067)) (node (lf 117108525703317) (lf 33539064422427) (lf 1013431976714764496) (lf 131951865233436)) (node (lf 121508719730829) (lf 1646665) (lf 1974511) (lf 121508719730829)) (node (lf 7084274890716363292816) (lf 1712209) (lf 3162371) (lf 7084274890716363292816)))) (node (node (node (lf 9597689991) (lf 3288670247) (lf 132505178579089) (lf 3408159)) (node (lf 113810124955787) (lf 97318524526737) (lf 123709890978005) (lf 3482023)) (node (lf 119307817394327) (lf 35738222026781) (lf 1908937) (lf 119859250413626)) (node (lf 999887088878043278) (lf 50033081278475) (lf 1085498367650955440) (lf 999887088878043278))) (node (node (lf 2885787659) (lf 102816082665643) (lf 6241853525) (lf 3522863)) (node (lf 97317584773263) (lf 8855301943827497320616) (lf 8265136760400524181660) (lf 102264245534736)) (node (lf 50031738740763) (lf 139100906021021) (lf 131407411765419) (lf 138552290541646)) (node (lf 53328528777241) (lf 1679437) (lf 1999080) (lf 53328528777241))) (node (node (lf 42333143965709) (lf 12684992683) (lf 15101272277) (lf 3227973)) (node (lf 10134659219) (lf 16443220149) (lf 1585320401323032608) (lf 123155503644696)) (node (lf 1286173) (lf 12953551008) (lf 132507057873069) (lf 1286173)) (node (lf 123705863954577) (lf 1695823) (lf 139104664527069) (lf 123705863954577))) (node (node (lf 25840603750411) (lf 1360112928808026126) (lf 122610245001371) (lf 3244381)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 1013430876934635680) (lf 105563719991326)) (node (lf 8117414157133615939724) (lf 7047159881) (lf 16040943823) (lf 8117414157133615939724)) (node (lf 8265006124671490523280) (lf 53331750412305) (lf 3326211) (lf 8265006124671490523280)))) (node (node (node (lf 11208351879) (lf 7046897705) (lf 132506252353681) (lf 3178789)) (node (lf 113811198828687) (lf 132503030849705) (lf 139103053766869) (lf 3187075)) (node (lf 720660063086346376) (lf 68723839311925) (lf 15638012073) (lf 138550948364346)) (node (lf 18144022470681) (lf 12175328519691929477130) (lf 958515) (lf 18144022470681))) (node (node (lf 9597722763) (lf 129205167055019) (lf 14832804051) (lf 3473723)) (node (lf 97317584773257) (lf 8855301943827363070096) (lf 15101321435) (lf 119856431841296)) (node (lf 120407194837147) (lf 139101174472877) (lf 9224444023324234498250) (lf 1966192)) (node (lf 35736342700049) (lf 7315496973) (lf 16980599003) (lf 35736342700049))) (node (node (lf 95117487743115) (lf 11879686285) (lf 123709622395033) (lf 3244363)) (node (lf 12013723795) (lf 1458342) (lf 123710025212065) (lf 86871887822876)) (node (lf 103914654638235) (lf 1679561) (lf 139104396091565) (lf 103914654638235)) (node (lf 123705863938201) (lf 114912858300615) (lf 1139548161054703804) (lf 123705863938201))) (node (node (lf 43433863667727) (lf 131403519221927) (lf 9224371956933029609626) (lf 3473761)) (node (lf 10268893331) (lf 103916399583387) (lf 16040927399) (lf 123155906297886)) (node (lf 18144022454287) (lf 15638012103) (lf 16040714415) (lf 18144022454287)) (node (lf 1482925) (lf 62128917192721) (lf 3514795) (lf 1482925))))) (node (node (node (node (lf 1204359) (lf 11745435815) (lf 132505178595529) (lf 3490065)) (node (lf 87420906365063) (lf 1071952929991475342) (lf 53332555816989) (lf 3342697)) (node (lf 10671546503) (lf 1126003273486450858) (lf 130857454583974) (lf 1425454)) (node (lf 1288046537603203086) (lf 15638143177) (lf 1657386792259289136) (lf 1288046537603203086))) (node (node (lf 92918464454791) (lf 15637815465) (lf 8855446076609906933904) (lf 3309863)) (node (lf 7600842271574514024582) (lf 132504104607917) (lf 139103322218709) (lf 3506557)) (node (lf 972865490711117960) (lf 106115557187757) (lf 1630362445917274154) (lf 128655746220096)) (node (lf 35736342749209) (lf 129207314800843) (lf 8389566549) (lf 35736342749209))) (node (node (lf 11476787339) (lf 1053944578930204810) (lf 16443482325) (lf 3408193)) (node (lf 7674638256168252850316) (lf 12550824083) (lf 14966972575) (lf 85772107743256)) (node (lf 102815008776331) (lf 9298010295745849426076) (lf 1941613) (lf 128657893703776)) (node (lf 88521357631633) (lf 14832771277) (lf 1135045110511911098) (lf 88521357631633))) (node (node (lf 112711552868493) (lf 8707709976289488486540) (lf 1558296054712647754) (lf 3490127)) (node (lf 1220629) (lf 35737953443865) (lf 123709890961569) (lf 119857237147676)) (node (lf 121508719763613) (lf 13893181639) (lf 1135037413930401964) (lf 121508719763613)) (node (lf 123705863905425) (lf 8781650092566125297806) (lf 2056415) (lf 123705863905425)))) (node (node (node (lf 1543626759) (lf 1433767) (lf 132505178595473) (lf 3490077)) (node (lf 113810124972175) (lf 62125695688721) (lf 68725987057741) (lf 3375473)) (node (lf 48932092846103) (lf 1548349) (lf 1974505) (lf 131953073193006)) (node (lf 122606218076311) (lf 1663051) (lf 1085498367919587536) (lf 122606218076311))) (node (node (lf 900812294652502150) (lf 58827831894059) (lf 14228807826) (lf 3408175)) (node (lf 79724190736521) (lf 132503030800529) (lf 139103322218653) (lf 85771570872336)) (node (lf 50031738724379) (lf 139100906021045) (lf 138004616012003) (lf 123159127523406)) (node (lf 53330676293663) (lf 981897982156300426) (lf 138554908508340) (lf 53330676293663))) (node (node (lf 13624500363) (lf 4094009357) (lf 53332287332377) (lf 3547567)) (node (lf 1812127763) (lf 12148170901) (lf 1585320401323098192) (lf 113259898847256)) (node (lf 120409073868939) (lf 1441187618644951072) (lf 13429788191944845393964) (lf 138554169589866)) (node (lf 106113677910169) (lf 14832738445) (lf 1711436585662906428) (lf 106113677910169))) (node (node (lf 25840603766799) (lf 11142049619144025096206) (lf 122610379350219) (lf 3391835)) (node (lf 954862087250813074) (lf 1414163272303001642) (lf 1013431976714764448) (lf 138548935098396)) (node (lf 6936696433977169445004) (lf 5973286983) (lf 16175194319) (lf 6936696433977169445004)) (node (lf 8264866511433774596240) (lf 62127843434573) (lf 3195139) (lf 8264866511433774596240)))) (node (node (node (lf 10134560903) (lf 3825541159) (lf 132506252353737) (lf 3473695)) (node (lf 113811198697611) (lf 132503030849709) (lf 123709890977997) (lf 3506545)) (node (lf 119307280507017) (lf 68723839311931) (lf 1908905) (lf 123157785346106)) (node (lf 999887088878010510) (lf 58829174300683) (lf 1085497268139327664) (lf 999887088878010510))) (node (node (lf 1812062219) (lf 102815948431499) (lf 7852499029) (lf 3211577)) (node (lf 114910844559503) (lf 8855234388183685070992) (lf 9298167940976811344028) (lf 105562780467216)) (node (lf 87421711769747) (lf 106115557138589) (lf 138004481728715) (lf 1785946)) (node (lf 35736342732817) (lf 6241755211) (lf 1999064) (lf 35736342732817))) (node (node (lf 9887797121270329483274) (lf 11611234445) (lf 123709622493337) (lf 3293509)) (node (lf 10403094675) (lf 1098981675319574676) (lf 1585320401054597152) (lf 128653061865496)) (node (lf 51129237069837) (lf 106115489988768) (lf 139104127639757) (lf 51129237069837)) (node (lf 123708011454623) (lf 1504246261309063238) (lf 139104664527037) (lf 123708011454623))) (node (node (lf 43433863536651) (lf 97318524510375) (lf 9224371956933029675210) (lf 3318163)) (node (lf 17044108140551) (lf 103916399648939) (lf 1859683) (lf 113260301500446)) (node (lf 8117414155484147122316) (lf 7047028745) (lf 16040943791) (lf 8117414155484147122316)) (node (lf 160532187676712) (lf 62127843434513) (lf 3350935) (lf 160532187676712)))) (node (node (node (lf 11208417415) (lf 11879653543) (lf 8855446076609906966728) (lf 3195173)) (node (lf 6420178585566483398790) (lf 106114751783057) (lf 121510733455517) (lf 3219847)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 1925227) (lf 113262583201856)) (node (lf 18144022470673) (lf 129206509478091) (lf 7852417075) (lf 18144022470673))) (node (node (lf 10403029131) (lf 129204361715851) (lf 16443416787) (lf 3506491)) (node (lf 114910844690577) (lf 1466419) (lf 15101321423) (lf 123154966773776)) (node (lf 102814874558611) (lf 139101174472861) (lf 9224444023324234498218) (lf 2064508)) (node (lf 53328528744465) (lf 14027432139) (lf 16980598971) (lf 53328528744465))) (node (node (lf 112709673787531) (lf 15906250925) (lf 15101272217) (lf 3342667)) (node (lf 14161207443) (lf 1458326) (lf 123710025179345) (lf 102265050841116)) (node (lf 121506840682651) (lf 1745097) (lf 132507057627309) (lf 121506840682651)) (node (lf 106113677893777) (lf 122609573945547) (lf 1139548161054572732) (lf 106113677893777))) (node (node (lf 81605370651179753903570950) (lf 792729753094504590) (lf 9224362949183415074970) (lf 3490145)) (node (lf 87421443301511) (lf 102816351084699) (lf 15637995687) (lf 128653464518686)) (node (lf 10551681742394114621454) (lf 13490512009) (lf 1974385) (lf 10551681742394114621454)) (node (lf 12081004712) (lf 123709085573325) (lf 3547567) (lf 12081004712))))) (node (node (node (node (lf 1204363) (lf 11342766215) (lf 114912858284177) (lf 3522833)) (node (lf 96216999387271) (lf 1450033) (lf 51133398294557) (lf 3359083)) (node (lf 711652314142883974) (lf 1126003273486450842) (lf 130857051930790) (lf 119858445107246)) (node (lf 122606352326811) (lf 14564270217) (lf 132507192107217) (lf 122606352326811))) (node (node (lf 92919001391241) (lf 15637749897) (lf 8855446076609772716176) (lf 3162411)) (node (lf 1187857) (lf 132503030833297) (lf 123709890928797) (lf 3539325)) (node (lf 1269787) (lf 106115557187741) (lf 1630361895557480490) (lf 131954281152576)) (node (lf 53328528793625) (lf 120410416439435) (lf 16980549845) (lf 53328528793625))) (node (node (lf 13624270987) (lf 1417261) (lf 14832803989) (lf 3473729)) (node (lf 7674638256168252850312) (lf 102266662445202) (lf 1008928926708908190) (lf 86871619387416)) (node (lf 120407194820747) (lf 9298023808193998979228) (lf 68727060930667) (lf 131956428636256)) (node (lf 106113677910173) (lf 15906513101) (lf 2072701) (lf 106113677910173))) (node (node (lf 112711552966797) (lf 1433647) (lf 1558296054712647706) (lf 3539279)) (node (lf 86321931657363) (lf 1405154423310975000) (lf 123709890896033) (lf 123155772080156)) (node (lf 121506572181645) (lf 13893165191) (lf 1135039063399170220) (lf 121506572181645)) (node (lf 123708011454617) (lf 8781650092566125265038) (lf 1958111) (lf 123708011454617)))) (node (node (node (lf 2617368583) (lf 1368199) (lf 132506252353741) (lf 3522845)) (node (lf 113811198713999) (lf 62126769446929) (lf 68725987057693) (lf 3408241)) (node (lf 119307280507029) (lf 35738222026805) (lf 16175145161) (lf 113262180548666)) (node (lf 720663361889681550) (lf 50033081294923) (lf 1085498367919587504) (lf 720663361889681550))) (node (node (lf 1138699) (lf 58827026554891) (lf 1744981) (lf 3457327)) (node (lf 97316511015053) (lf 132504104607889) (lf 139103053717661) (lf 86871082516496)) (node (lf 50029859659795) (lf 103916399599773) (lf 138004616011979) (lf 128656685744206)) (node (lf 18143888220177) (lf 1053955576194228362) (lf 16443580633) (lf 18143888220177))) (node (node (lf 7453250302387237781643) (lf 7315234829) (lf 53332287234073) (lf 3178821)) (node (lf 3422740499) (lf 16443154611) (lf 12986944727638820388896) (lf 1245208)) (node (lf 8043492070650799079562) (lf 106115557105825) (lf 139104396091627) (lf 138554572243056)) (node (lf 123705863954585) (lf 15906480269) (lf 1711436585126035516) (lf 123705863954585))) (node (node (lf 43432789811215) (lf 1360113478899417102) (lf 122610379350171) (lf 3490139)) (node (lf 954862087519248530) (lf 1414163272303001626) (lf 1013431976714698912) (lf 95668115193886)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 16175194287) (lf 8117288054694580748428)) (node (lf 8265006124671624773784) (lf 62127843434569) (lf 3227907) (lf 8265006124671624773784)))) (node (node (node (lf 11208302727) (lf 7046766631) (lf 123709085524113) (lf 3490079)) (node (lf 96217938911367) (lf 106114751783081) (lf 139103322218715) (lf 3539313)) (node (lf 119307817394325) (lf 68723570860061) (lf 16175145161) (lf 128655343566906)) (node (lf 999886538786652302) (lf 12175256455500821782538) (lf 958563) (lf 999886538786652302))) (node (node (lf 2885902347) (lf 129205167038635) (lf 7852433429) (lf 3359035)) (node (lf 97316510998665) (lf 8855301943827497320592) (lf 9298167940976811278492) (lf 113259361976336)) (node (lf 87421711769739) (lf 139101174472885) (lf 138004481728683) (lf 1835104)) (node (lf 53328528777233) (lf 6241787981) (lf 1900760) (lf 53328528777233))) (node (node (lf 9887797121271134789642) (lf 15906218155) (lf 14564368537) (lf 3342661)) (node (lf 12013707411) (lf 12013854871) (lf 123710025212121) (lf 131951596797976)) (node (lf 85837127663781805736280084) (lf 12953452704) (lf 139104127639725) (lf 85837127663781805736280084)) (node (lf 88521223381137) (lf 1504246261309063182) (lf 139104664395965) (lf 88521223381137))) (node (node (lf 25840603750407) (lf 97318524510351) (lf 8191345281055680184474) (lf 3375457)) (node (lf 1252013892092182534) (lf 103916399648923) (lf 1917155) (lf 1294366)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 1958095) (lf 8117414157133615890572)) (node (lf 1417385) (lf 62128917192781) (lf 3416479) (lf 1417385)))) (node (node (node (lf 13355901063) (lf 11342766217) (lf 8265082710607389065360) (lf 3227941)) (node (lf 7600842263877932630150) (lf 132504104607919) (lf 139103053766861) (lf 3375485)) (node (lf 972865490711134356) (lf 68723839311917) (lf 59930564976683) (lf 1572928)) (node (lf 35736342749213) (lf 113813212455051) (lf 811059) (lf 35736342749213))) (node (node (lf 11476770955) (lf 129205167022219) (lf 14832836821) (lf 3522875)) (node (lf 6493974569610265067656) (lf 12550840499) (lf 15101321375) (lf 128652524994576)) (node (lf 102814874558603) (lf 139100905971869) (lf 8781713157805590528170) (lf 123159932829786)) (node (lf 53330676293657) (lf 14832738507) (lf 16846250203) (lf 53330676293657))) (node (node (lf 95118293049483) (lf 12684992653) (lf 14564270233) (lf 3359055)) (node (lf 12013756563) (lf 1360022) (lf 123710025179297) (lf 105563585773596)) (node (lf 103914386186389) (lf 1745101) (lf 139104127393965) (lf 103914386186389)) (node (lf 123705863938193) (lf 8781650092566125297862) (lf 1139548160517701820) (lf 123705863938193))) (node (node (lf 87420906365067) (lf 1071953480082866342) (lf 9224371956382669815962) (lf 3514795)) (node (lf 10671562903) (lf 138001260109995) (lf 130857454813382) (lf 131951999451166)) (node (lf 1288047087694594070) (lf 14564335817) (lf 1657386792527921232) (lf 1288047087694594070)) (node (lf 1368103) (lf 132505178595533) (lf 3244301) (lf 1368103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4635e828d0e11 0x1c0e146828f0e05 0x1c0c358828b0d69 0x1d4e1bf83608e07) (w 0x190c308c6a90c21 0x1d5e35486428eab 0x192a3acc13302fd 0x1aa4315464b8bfa)) (q (w 0x1d760d684d48eb7 0x60c3afc6110ced 0x18de35486368ec3 0x1d4a315c7570c55) (w 0x1d8e1f38757877a 0xd823b2c6a90d19 0x18623b3c401080e 0x19fc30246198bfa))) (q (q (w 0x1da611d82848c0b 0xd323b5c75b0d19 0x1214375476d8516 0x1a4c30a476f8e82) (w 0x3c416e47718c5e 0x1dd609981808ee7 0x20c01d82b904c9 0xfa23bbc045012a)) (q (w 0x1ddc0fe47638ec6 0x1de6116826e8eef 0x1af23bdc6ef0de2 0xb23bec1ad0352) (w 0x18dc321477f802e 0x12fc0ea81948f03 0x1e162a7858c8f07 0x1e1e2fc862f04e1)))) (q (q (q (w 0x194a3c4c1830c2a 0x12441ac86730d32 0x19ce10685008923 0x1d561a587550305) (w 0x134a3c5c45b09e1 0x1a8c33c478d8ec2 0x1024278478f8d42 0x1e4e28b85b08f23)) (q (w 0x223cac0ff0321 0x19fc33e47978122 0x134c3cdc6490f33 0x198a3cfc34b0f3b) (w 0xaac1ab46638d26 0x1e8620a84f08d27 0x1996318867f0cc9 0x5f43d1c75f09a5))) (q (q (w 0x1a84351864482fb 0x17ec324834a8f4b 0x1aa433547a78cfa 0x18f23d4c6770cd7) (w 0x1a8c31c47ab8bf6 0x19ba3d7c6130f5b 0x19ac34f466f8f56 0xd5c12c83448f57)) (q (w 0x100c1b047b186a6 0x13b427884a9094a 0x12a41fe84ee8f67 0x1ecc22d845506c2) (w 0x12941b047b5897a 0x1ed439444a58952 0x18be2fc862e8f6b 0xd823c3c7870c8d))))) (q (q (q (q (w 0x17f434b47b787fa 0x3fc08d47b98b0a 0x1ef62fe86328f77 0x1a823dfc49f06c1) (w 0x17ec30b46a18d46 0x18d434e861c8bf7 0xa440fe461783ea 0x18d625f85e88c3b)) (q (w 0x17d60fa85f50c45 0x17a2311c0430509 0x2440c947c18b7a 0x1f1607c81908f87) (w 0xa5c30e47c78286 0xd4412883048c3b 0x7343dd47c9864a 0xc1c02483048f97))) (q (q (w 0xca42de83088f9b 0x1f463ad86768f9f 0x1f5626987d384e2 0x1f5e0a281430011) (w 0x1f662e0823b0a81 0x1f6e04d84c5032d 0x17a23eec29f06a1 0x1e1c1a547df8b76)) (q (w 0x1f8e25e85e88fc3 0x19dc3f2c6a90cbd 0x1fa6351866c8fcf 0x12941b0840f09d5) (w 0x16d42db85a70a2e 0x1fb633186148fd7 0x7f23f7c50d0e75 0x16d42db82d3044a)))) (q (q (q (w 0xd4c1ab845d04b2 0x5a407747f183ce 0x2723f9c2d1088e 0x1fd61f383df008e) (w 0x13bc1ef83bf06c1 0x1fe616582da8fef 0x13b43f9c0d30fe5 0x18723fdc1250246)) (q (w 0x3ba3fec20d0ff2 0x110c16880d502be 0x3fc3dd87fb0322 0x1eee0f38353097e) (w 0x1fee10685790a09 0x1343ffc20d0509 0x200604a857b07ca 0x1b8a401c2390509))) (q (q (w 0x185c17348058626 0x8e4311830885cf 0x3ba30bc5e70bca 0x8e41404623859a) (w 0x202616782c6900f 0x202e19182bf0609 0x3ec406c2c505b9 0xdfc1c28592901f)) (q (w 0x204e1de84269023 0x20561f383e906fe 0x1cfa40bc5f90d21 0x206637387490912) (w 0x206e12982610a81 0x20761ae835f084d 0xf9a343c6a90d0d 0x8b417846a986ce)))))) (q (q (q (q (q (w 0x1dac2c0481f862e 0x11fc1df83ae9043 0x1a6c2f5482388f2 0x7d4000861b0bd7) (w 0x209e1c3802a904b 0x18ae137862b0695 0x9aa414c6a10d1d 0x944122482b8c5e)) (q (w 0x18e4351862c848b 0x1e063c082f0905b 0xd82417c14908f1 0x17f431f4831880a) (w 0x18fe31b869e8bfb 0x20ce024804b0a85 0x191a32fc7650cbd 0x64a2fcc6910bf2))) (q (q (w 0x1efa348c049008a 0x208413747658936 0x94c12c82808f7f 0x20d610e82809043) (w 0x1a2241bc22d0a49 0x10f421646898d46 0xc3431c82f09073 0x15142ef45f78bee)) (q (w 0x20ee287858c8c73 0x19623b5c76b04dd 0xd641cb864f0d36 0x20f60ea81908cb3) (w 0x8a241fc5a70bb9 0x1b021bec37d06f6 0xa2c386c70d0512 0x1c0c386484184ce)))) (q (q (q (w 0x210e2a385ce8e1b 0xd82422c5470b05 0x10fc1b04847892a 0x26c2bd83e49093) (w 0x213622c83609097 0x211a170c2bd05c1 0x7dc15b48478926 0x14242db42b78572)) (q (w 0x213e11e82848573 0x18ca201c4030f6d 0x37c16e46338f72 0x1ee608181910f6f) (w 0x314154802d0181 0x17ac327485180fe 0xd822f5c3590002 0x1fc0c9464f882a))) (q (q (w 0x13c41e284ec90a7 0x215e28485b290ab 0x178c42cc3250611 0x21762b8873890b7) (w 0x217e277837f09d9 0xd84430c4410bb1 0x218e2f1840f0b0e 0x219639a812d0dc5)) (q (w 0x219e03f81d30325 0x1342434c37906d1 0xd7c25b47a78f4e 0xfec26a44b5896a) (w 0x21ae33f8694896f 0x21b625f81cf0f8d 0x1342437c4970bb9 0x21ce0bf88718ebe))))) (q (q (q (q (w 0x184a43ac2c105b9 0x1ebc0c048778d46 0xe041bb850490f3 0x11d402583ae90f7) (w 0x77c210487d88f2 0xd7c1ae84eb09da 0x2206155858e90ff 0x164a441c5470a41)) (q (w 0x7641a948858a1a 0x19b643b866c910f 0x21de09984690eb2 0x116e22d845506c1) (w 0x193a426c4531099 0x4ac234440f881e 0x15741b0464f8722 0xc12444c8110b1e))) (q (q (w 0x1352445c2cf05a6 0x4a40bf488d8ebe 0x1aac0ce86c4911f 0x314009802c9123) (w 0x120c23448938192 0x20d641a8284912b 0x6c3fa48978af6 0x10c1f2489987ce)) (q (w 0x1ea4268489b8096 0x190432e47a988ce 0xe6600083990be6 0x63a32ec86b0cf9) (w 0xc2233ec07f0396 0x22340bf486b861a 0x8242888500911b 0x227e1548356913b)))) (q (q (q (w 0xb7a450c33d06a5 0xc9c44348a3840e 0x195e32b8358914b 0x173a453c33d110d) (w 0xc5c17748a98f4a 0x22b60f383529157 0x16da457c2ab06a1 0x1d7c0c048b18896)) (q (w 0x22ce1f885828ebf 0x140245ac5150b6d 0xd6245bc5150412 0x20a42e446538ca6) (w 0x841b448b98afe 0x1502010c4ff0a02 0xbca45dc22b071a 0x168c2e648bd8266))) (q (q (w 0x23060998468917f 0x134a32ac65506b1 0x230e03783d70fce 0xeb2462c14d08fd) (w 0x231e29e853b009a 0x2326277843f09e1 0x652465c50d0b19 0x23362f381910086)) (q (w 0xb6a467c06f0301 0x1dfa468c2dd003a 0x35c311421f843e 0x1dfe262884a8c47) (w 0x219a386c3490e19 0x16ec437484b897e 0x21be048884e90cf 0x1eca451c1011145))))))) (q (q (q (q (q (q (w 0x129c43f47b3897a 0x218e271886290ff 0x1d623fbc4bd0fed 0x17c400048d38346) (w 0x17ce2f980008be3 0x22f6c5ed0001 0x186c0fa40018bde 0x186e30f81f48bdf)) (q (w 0xd620fac62103e9 0x1a8c30543598ca2 0x183633f860c8c17 0x183a303c64d0c0d) (w 0x1a6c313460f8c9a 0x17b634e85ec8c3f 0x21acc69d06b1 0x1a6430d40018d32))) (q (q (w 0x188634c86528c37 0x17c2300c6750c01 0x19d432a45f18cea 0x18a632086288c4f) (w 0x21ba2f9c6410be5 0x105443146418aea 0x19463d682ee8c9b 0x234a329c12d1155)) (q (w 0x90a32ac6970c32 0x94c12146758092 0x160a33fc30b060e 0x1fb40c046998bf2) (w 0x1a762bb85e88d37 0xec2351c56b0bd1 0x1fb61f383df008e 0x16342c9825d0ac9)))) (q (q (q (w 0x1774130856290c7 0x22ae18f85f490df 0x4dc0c9803b02dd 0xc542fc834a91a7) (w 0x22a6454834a91ab 0x5cc06982d101d9 0x13ba46bc19102de 0x2366255841103be)) (q (w 0x172a34cc6990695 0x21e417848db9052 0xfd434d83d690f3 0x23760d1869b80de) (w 0x164c2a282871151 0x177a454c50d0b1a 0x15c42f448df8652 0x238e3d285cc91c3))) (q (q (w 0x1734329859d08cd 0x23962b985e88b3b 0x22473c43d0bb9 0x2140ca48e98036) (w 0x23b609488ce91d7 0xd5c1a982590569 0xa94192835491df 0x239625e88e491e3)) (q (w 0x21be2d3886f0bb1 0x16d2479c50d0b6d 0x4b42ce48f58b4e 0x12c41b0459d8912) (w 0x10fc43044af895e 0x10a421585ea90c3 0x23de2a385c88853 0x17a247cc2cf060d))))) (q (q (q (q (w 0x13dc27f48fb8b82 0xdec1bb858c91fb 0x16441c0858e91ff 0x240e10482de9203) (w 0x7f2482c3c1075d 0xabc1ab49078552 0x302485c1dd1213 0x15a43c243c38786)) (q (w 0x17d62fa86848f0b 0x24362e6878f09a1 0x243e0a683ab08f9 0x1402488c38d07ad) (w 0x5fa489c50706f6 0x5fa48ac0f10c32 0xe143c249178f46 0x4fc184491986fe))) (q (q (w 0x11ec070842c9237 0x247e20784ee923b 0xd4c09187f30249 0x248611b83088fe7) (w 0x143c4314923864a 0x17a2287c35b0ad6 0xebc23d49258b7e 0x10b400380e1124f)) (q (w 0x34c07740e190fa 0x134a069c123024a 0x12741b0487d891e 0x168c2d9449d8942) (w 0x19e435085cd0943 0x22a645483eb09a6 0x22a2494c5690bd1 0x1e3c2e748a98a1a)))) (q (q (q (w 0x1e3e247831709a6 0xb7a495c5590bb1 0x24be082892d841e 0xd82498c44b0b69) (w 0x144c27f49338a2e 0x13fc1bc8020926b 0x117c22b8360926f 0x10fc1e287529273)) (q (w 0x24ee2a8858c8ea7 0x11d249ec5130b6d 0xc541a5491d923a 0x15ac2868936927f) (w 0x250e2d485b29283 0x25162ab83310bbd 0x251e2d4832d0bb9 0xc1a4a4c5ab0b69))) (q (q (w 0x16b24a5c32b057e 0xd042ef494d85a6 0x23824a7c5b90aae 0x23542c249518b72) (w 0x254e2dc85e891ab 0x63a4aac01f10d1 0x103c49d4957824e 0x256618a88a89277)) (q (w 0x1772287c37f0a1d 0x156c2ed495b84c2 0x257e192835092bb 0x64a2cec3170b39) (w 0xd824b0c08d038a 0x2340c949638aa2 0x21be437836092cb 0x160a4b3c5731249)))))) (q (q (q (q (q (w 0x1141f249698cba 0x25b61ae84b292d7 0x16024b7c1270301 0x7741a94971850e) (w 0x21261df884892e7 0x16324bac3a907c9 0xffc41849778782 0x2464430836087ff)) (q (w 0x12c0c948318a9e 0x25ee169835292f3 0x22024bbc97710c5 0x197426a48818a22) (w 0xd9449a497d8afe 0x19742c249358aee 0x26061fd84b712ff 0xbc24c1c1030321))) (q (q (w 0xaf416d466f8cde 0xde448c87ec930b 0x16a42da47ed86b6 0x261e2d485e09233) (w 0x16c24c4c44506c1 0x12924c5c5d90ea6 0x263627884ef08b2 0x263e1b083cb0b19)) (q (w 0x13fa3f6c56d0fd9 0xff442649918a1a 0x264e29f85c487fb 0x16cc4cac4410b59) (w 0xfec4b484b6932f 0x123c0db890c92d3 0x26660968466921b 0xc224cdc5090b09)))) (q (q (q (w 0x123c3d3499d8472 0x1e7449f499f8642 0x74004479d8906 0x268e11f830a9343) (w 0x119623285990b99 0x166618a8781127d 0x1e0625584a706c1 0xc224d2c1410611)) (q (w 0xa8414049a78656 0x26ae11d83089353 0x91414249ad8b82 0x24ec42642458506) (w 0x7240c9493b88a6 0x26c625f8139135f 0x13ba4d9c7e707ad 0xcd41a949b58816))) (q (q (w 0x5cc06a8176936f 0x89c1c488929373 0x37c18249bb8192 0x4ac0c049bd8612) (w 0x270627b8506937f 0x210a4e1c1b70db5 0x18fe18b881f0c7e 0x27162dd876508f1)) (q (w 0x11da4e3c1ff04e1 0xf7c1f487530086 0x15142c14477874e 0x23162e188c49393) (w 0x1daa319c63304e1 0x107a3b5c845045a 0xb2c1a349cb877a 0x224e7c259139b))))) (q (q (q (q (w 0x92441249d181b6 0x209610682de8493 0x1aa24e9c82d05e1 0x20b417646a98aee) (w 0x27561c28504905b 0x12ca0a3c1470325 0x275e2ee85db0796 0x1aca4ecc48f0c7d)) (q (w 0x15cc47d49db851a 0x168c46d858093bb 0x236e2db85b50a12 0x1524efc2a512bd) (w 0x253202ac0010bfe 0x9842b345ff8bae 0x278e416827293c3 0x224f2c5c30611))) (q (q (w 0x10b24f3c1050206 0x2316462847b0876 0x26124f4c9e7032d 0x9ac176898583fe) (w 0x27b63de85fd13d7 0xb7c16d810513a1 0x27c62b685e893df 0x1014431837b07cd)) (q (w 0x239c4e248638ada 0x140224dc35d0936 0x89447748e78a1a 0x15dc1b289d4938b) (w 0x27ce2af85de93ab 0xb1a4b1c81112c5 0xe7c42649f58596 0x4dc0c949f787ca)))) (q (q (q (w 0x23962dc88e493f3 0x150e29e83c10a85 0x1aba3dfc28b0f7d 0x1ada4fdc07100f6) (w 0x27ee4fd86f500da 0x25f24fec3f50b09 0xd5c1a3497d87e2 0x26cc26a49ff82de)) (q (w 0x6ac35a4a0187e2 0x642501c7230de6 0x4a43704a058272 0x1baa503c70f0dea) (w 0x282638c86ff0252 0x1c72505c3f107ad 0x15fc2c083f10516 0x14f44f08308941b))) (q (q (w 0x1ec37949e18a86 0x15d44274a0f8e3a 0x237e2de88de909f 0x284607e80970329) (w 0xa0413f804311d1 0x284e0a2830891d3 0x26f44744a15846a 0x9fa474c2330612)) (q (w 0xf1c2b24a178ade 0x2250cc58f0b26 0xc1a50dc091012e 0x270250ec30b04a6) (w 0x244c1b44a1f8af2 0x288e0e588ea9443 0x8ce11988210611 0x1414281857109ed)))))))) (q (q (q (q (q (q (q (w 0xfcc1fd87309043 0x120c24286ec944b 0x28a62078592944f 0x2042071c0e3058d) (w 0x13dc2804a2b8ad6 0x28be2a7858e945b 0x12ac27783c902ed 0x5260a489e49463)) (q (w 0x289c372848f0e85 0x28ce2e0824293cb 0x158a51ac32306a5 0x14242804a378796) (w 0x1da62ba87689473 0x12e61ad835d0971 0x217a40cc9e51031 0x151c37e44b98972))) (q (q (w 0x176c51b85dc90bf 0x104420b8360946f 0x6400e82829477 0xb6c4e885e7147b) (w 0x1d942594a3f85be 0x12bc1e284a51483 0xd6c21243c5888a 0xd7c20f44238846)) (q (w 0x222c0248306883f 0x10962f282cf05a6 0x179c12b825d04fd 0x290e1f884d29117) (w 0x291615382ad03f9 0xd424d2c3331349 0x8740fe4a478652 0x20ee2b5883a9493)))) (q (q (q (w 0xf162ed83c50bbd 0x292e286856b0b1d 0xe442344a4d84b2 0x9bc01a82f0949f) (w 0xd6116875b0c6e 0x9c2291c22d0a45 0x12042ef46658cca 0x294e289836094a3)) (q (w 0xf861f085e707c5 0x17821f1c56d0b25 0x262252ac4af0682 0x13c442a84ed0702) (w 0xb3c0714855897e 0xd741af842081c7 0x295e16782da9313 0xd423ffc5790ffd))) (q (q (w 0x9fa52cc2910676 0x36c1634a5b808a 0x254a52ec2df05b6 0xfec43e4a5f8aea) (w 0x78c0ec86af0db6 0xcd40fe487d8332 0xa0a531c33914c3 0x116c3d04a5b94b6)) (q (w 0x22ec37e4a6586b6 0xfcc3bd826f07ae 0x1bbc35786f513f6 0x299e15281fc8ef7) (w 0x11044b14a698556 0x258e2db8a190b66 0x2862431c35b10c5 0x40c4064a6b8a32))))) (q (q (q (q (w 0x201e0488806901b 0xc1c184823913a1 0x142c1ac868294db 0x70437d4683842e) (w 0x160a3bec77d0d5e 0x28ec15a46398c72 0x3a40924a6f881e 0xaf42d182d494e3)) (q (w 0x55c17785cd01ca 0xc5c30587ad0d42 0xc4c0dc879e81cb 0x18c1a185de85ab) (w 0x11142ff4343879e 0x248e2e089228bff 0x1f624a3c5bd128d 0x15ac46547d98aea))) (q (q (w 0x1df63be8a0294e7 0x243a440c56b1101 0x16e44a2490f8b82 0x25862628960928b) (w 0x288a4b3c4c112cd 0x15a45174a0381fa 0x26962de89a49447 0x20c23f6c37f0fd9)) (q (w 0x15a449d48318b72 0x267e0dc899e9277 0x2142517c1f714d5 0x1941a148518006) (w 0x22a62b588a88687 0x28605080030145 0x2142051c5bb0935 0x130423b449b83a2)))) (q (q (q (w 0x21460e6887c88ef 0x158a1a1c3cd0685 0x11c41d8487d84ae 0x68437643b18096) (w 0x1e642684a6b8e92 0xcdc1a84a75891e 0x29e642685b494ef 0xeb243ac10310e9)) (q (w 0xb2c16e4a7b877a 0x1cdc3c7873c94fb 0x27d416c478f8dc6 0x260a002c0050032) (w 0x36c4fa4a7f826a 0x29724fac2df05b6 0x21842304a8183f2 0x2a1629b84f69507))) (q (q (w 0x1aba41ec4bf1079 0x7f2543c6fb03d2 0x121435d487590ea 0x2a2e1048a5c9513) (w 0x14f429d804d0481 0x2a360e388a08a77 0x29722fac5f50a15 0x71c4db4a8f843a)) (q (w 0x2a4e01e849a9523 0x2a564f7820b0011 0x1cb254bc2d30b65 0x177254cc6bd07ea) (w 0xb3c16e4a9b895a 0x150c2b34a9d8b66 0x288428345438a7a 0x1ede08187b69443)))))) (q (q (q (q (q (w 0x1f6e54a89e70fb6 0x53a54fc81d08c1 0xe240164aa181b2 0x2a8e19181fc8713) (w 0x265c2db4aa5864a 0xc0c5198306954f 0xc1a519c00701b2 0xc8c0fd880b0cea)) (q (w 0x2aae2ad85de9553 0x7f2556c2570609 0xa444af4aaf857e 0x2ace21e85ac9563) (w 0x1f6255ac5c30bd1 0xe3423449c99392 0x2ae614b8350956f 0x26f4184804b029d))) (q (q (w 0x18a631486568097 0x17a255dc4c108fd 0x22fc2da4abd8af2 0x20a442248bf8d42) (w 0x15bc4d448299086 0xc241978aae9353 0x15c42a04abf8616 0xa8c1548aae9583)) (q (w 0x2b1655782dc9587 0x13da103c01d040e 0x11c40254ac78fb2 0x169c21f85b49593) (w 0x2b3608081209597 0x2b3e00d801905bd 0xdfe1c0837f0b6d 0x16b21c0c45d020d)))) (q (q (q (w 0x82c1424ad1857e 0x2b5612c8a5a95a7 0x2b5e2a1825d0a79 0xb6a56cc28d0d5d) (w 0x8245574adb841a 0xd4256ec2dd05be 0x1a344224adf85ea 0x2b8e089810695c3)) (q (w 0x89410e85b705be 0xc1c1a88353155e 0x2b9e28c8aa695cb 0x265e28a89971169) (w 0xc941918ae983fa 0x88c3f94aeb8652 0x79e0f3835709da 0x26423f1c5770fc5))) (q (q (w 0xcb418347f38bc6 0x16ec2ee49918b7a 0x2bbe10182de95db 0x1c41c889b3099d) (w 0xb0616082da899f 0x27bc16f810103d9 0x1dd409486e49367 0x14342d94af18302)) (q (w 0x2bd62d481fc95e7 0xd4415288af15e6 0x128628484a0915f 0x2bde19b833b03f9) (w 0x4a43744af9915e 0x16cc2ea888095f7 0x220657c88af0a32 0x1acc3878485099d))))) (q (q (q (q (w 0x1c5c36e87150e26 0x16c427185d8899f 0x16c42d3840e8b63 0x16c62c785950bc6) (w 0x22be0db81b30d55 0x2be609681330db5 0x2bf60d181a70d79 0x2bfe13787710ee9)) (q (w 0xd4a3e8c7d104dd 0xe342924b01866e 0x2c1611687389607 0x8b435f806d0df9) (w 0x2c260368afe960f 0x132438783f3099d 0x133e36e86b3036e 0xf8a585c56b0a01))) (q (q (w 0x1ec3b043e3881a 0x7441aa4b0d9486 0x2c4600c8190961f 0xb7a589c28b0695) (w 0xf3c2b34b15840e 0x142e10b850a962f 0xa1c13a826b0e09 0x2258cc1ff0456)) (q (w 0xb4c0fd84251466 0xb3c16d82dd003a 0x2c7603d872c9637 0x16da58fc07b0f11) (w 0x73c22e85b510aa 0x24c62d1893090ab 0x1c9a590c5cd09a2 0x148a381c8410e06)))) (q (q (q (w 0x12ac22d48418a8e 0x88c1594b238dc6 0xd52592c0c50182 0x203454a4b27853a) (w 0x296c4f74b29900e 0xd5615183549657 0x11a20e7c1cf0f15 0x2a6c371466f8cde)) (q (w 0x179418a83130e7a 0x222e106888a8f17 0xc4c371848102e5 0x192c3cc834b09a6) (w 0x18e254dc6970d2a 0x1cf424287350b76 0x13fa31cc2d5091e 0x14841ea84f506c6))) (q (q (w 0x233c20c86b886c7 0x10f437b83610252 0xe3423d847d0986 0xd821b1c3eb06c6) (w 0x1ca426084050146 0x161c2a7873906c6 0x17742a283c70b16 0x16ec31c873b0bbe)) (q (w 0x1cf430887e50d0e 0x121424786430e6a 0x1b8c18982d50696 0x28e1f58a9b02e6) (w 0x4cc16ac06d0301 0x12fc0ea819286c7 0x10161168b0887ab 0x64220cc06d0ded))))))) (q (q (q (q (q (q (w 0x122c313443d93ce 0x148618d88aa89eb 0x28442c3c1370011 0x189e2c381928b17) (w 0xa4e149829903f9 0xb7a27ac48d09e9 0x17d231cc20f0202 0x3ac21645f58436)) (q (w 0x2a6e04589b09157 0x1352161c2c3060d 0x2c261fc857f06e6 0x1bda596c13f0011) (w 0x4e44b04b2f80f6 0x2cce10181fc9663 0x123424583f10cb1 0x210c4228b090906))) (q (q (w 0x192435088170f32 0x151c1a586450c8e 0x123609e80088917 0xe9439a848308c9) (w 0x19ac1c683f10e52 0x119632286a10c86 0xb6a32cc1350f89 0x8f414047c5955e)) (q (w 0x134c093875e847b 0x2cde24184d2966b 0x1bda59cc48f0dc5 0x2cf639a8b3b8266) (w 0x1bdc59fc07b0301 0x2d0e50180089683 0x16d2429c13710a5 0x2c8c08f4b4588ba)))) (q (q (q (w 0x2d1e0a981db02de 0x28625a4c1290dc5 0x1cec3f78a4b04ae 0xa6c14a81fc9433) (w 0x286413a85009697 0x28ea50cc5790fde 0x116c27884ed094e 0x1ae43718b4d91b2)) (q (w 0x6b40d4819f0e6e 0x2d3e0d286cf0332 0x21925a8c5bf0e69 0x27f24d7c127135e) (w 0x19643714b53851e 0x240dd81b50d9e 0x22c04b80910d72 0x1240044b558332))) (q (q (w 0x3e409a818e96af 0xa0451e8b5696b3 0x162c371428181b2 0x3640dd81b50d9e) (w 0x2d540cc81950326 0x2d5e19c81fc8b17 0xd5a5adc335110d 0xb4c1a24b5d83b2)) (q (w 0x2d745ad861c96bf 0x2cde1fd8b3696bb 0x1ae25b0c4bf0e6d 0xdbc2f54b638116) (w 0xc421b80cb001a 0x134426985cd0772 0x5640ab818102fe 0x18342fd87990d3e))))) (q (q (q (q (w 0x123c177863d0c6e 0x245a006c3170252 0x7f2018c1330906 0x2942065c33f0682) (w 0x1e642c184d30a8a 0xee63238649102e 0xfec1fa87b50e6d 0x5c41344378b06)) (q (w 0xb46168811f0236 0x2662306c66d0c9d 0x24e42db464f890a 0x7f23dac5590a32) (w 0x11e2413c7b50ab6 0x145c51449998976 0x169c51d84f28a2f 0x3e43cb4a2988ba))) (q (q (w 0x162a07cc1910326 0x189a2c5c1c116c2 0x223cbcb591422 0x1e5c07c8091026a) (w 0x64a07cc1c31422 0x160a3cbc1950502 0x115451d4a1187f6 0x1ae2528c4ed09de)) (q (w 0xfc43944b618542 0x2d9e0e6835696cb 0x1d742a283eb14e5 0x16dc2d1844b0b96) (w 0x2da639d87ef15e6 0x258c2db84411111 0x1fbc5258af30ad6 0x1ec39448898e76)))) (q (q (q (w 0x280c09a858696d7 0x1b8c36786b912c2 0x13140dc81bf0382 0x15442098a72826b) (w 0x1cec3f785b71272 0x20441e583608b0f 0x26ec2ca48118b22 0x213422e83cb079a)) (q (w 0x74c20d84f109de 0xa2c144873b0d72 0xf8a4b0c4bf050e 0x16024ddc73b0fde) (w 0x12544264b6d8a8e 0x1e4625e879096df 0x21325b8c4830b99 0x2dce27784f10956))) (q (q (w 0xffa5bac28d0d71 0x282c3944b778b4e 0x17c25bcc38d074a 0x13ba5bdc07700e6) (w 0x26d25bec1d30836 0x10fc40849b583d2 0x2dfe20485929023 0x26e42f085a901d9)) (q (w 0x114c51883c9078e 0x2dcc276884d08ba 0xc4c37184ad0392 0x9ba1e4c4bf061a) (w 0x2140044a318ee2 0x1cd25c0c18f0cfa 0x70c3ca4b838986 0x1cd4371813b170b)))))) (q (q (q (q (q (w 0x120c5c18483091e 0x1ae415085908277 0x1cec1f583f30a8a 0x1a8452184d30b9e) (w 0x2e0e32487990c8a 0xd661ac866908a1 0x1146128825d0a81 0x151c01a848b0a49)) (q (w 0xd2c3218687045a 0x24ca245c3150516 0x14962c885930aba 0x1d6c2aec9c705bd) (w 0xd2c3aa864301e2 0x2e1e11682ec8cd3 0x18ac0388a450d71 0x4dc54a4b89850e))) (q (q (w 0x1a843cc8b689717 0x2da61a586450c92 0x1cf418a8737050e 0x22242be8b8d8e22) (w 0x8343204b8f8afa 0xa5414d8875152a 0x2e4e2a98a4a9723 0x21d450d823d1529)) (q (w 0x2e445c98b2b0406 0x286c50c87fe847b 0x15f414a829b10ea 0x1bdc11e888909ee) (w 0x8f6382857d171e 0xa6e035822b0ffd 0x3c415e875505da 0x18dc106882505b6)))) (q (q (q (w 0x1cf418a834b0c86 0x28f400448758e22 0x209452e8a5b0582 0x1c1443a8287041a) (w 0x2866261892490eb 0x1f6a50dc0610189 0xfac394877f0752 0xc541a5879d1706)) (q (w 0x286439a84830e22 0x2caa3bfc73d0e6e 0x1bdc3bf8287041a 0x19ca3bfc70510ea) (w 0x191c40b85810a12 0x1c1438883150696 0x1dfc39c854709ee 0x8f611e873b0e7a))) (q (q (w 0xb6c52d8a3d13a1 0x1c143bfc20d104a 0x1c7a11ec23d050e 0x1f6e44486f7171a) (w 0x1cc06783f70731 0x230452182ef00ee 0x4cc3ba87590f3a 0x19ac31b86110906)) (q (w 0xd2c32487990c86 0x2de21ccc3150516 0x2daa43ac3a516d6 0x1cf418a866912ce) (w 0xa2c1cc87350e22 0x1cf439b851d0fb6 0x1bdc38f823d0e22 0x1f6e03686b88733))))) (q (q (q (q (w 0x230618a8b690e6d 0x230451ec2871111 0x1ce424587110e7a 0x1cdc38886f70732) (w 0xe6638f823d0e7a 0x1ae4262808d07c9 0xfc41fd872908ca 0xa2c1a5879d07d6)) (q (w 0x1cd424189590e76 0x8f439b83151432 0x2c2a232c7110e7a 0x1d6c3f7826b03fe) (w 0x1cec18a834b0c86 0x8b427b873d147a 0x8f438884650e72 0xe6423287390916))) (q (q (w 0x1cf439b8711047a 0x15ac39d423d8e3e 0xe64245885c8733 0x1c4411e85790e0a) (w 0x8f638f873d0e6e 0x22c5ac8b8b031d 0x24dc2db446581fe 0x161c27b87ef0917)) (q (w 0xbbc03589568b0f 0x1e763ad863704e2 0x1a7c26689310b99 0xa2c1f8879d0cee) (w 0x1ee45a144cd862a 0x13342c385e7119a 0xaf40ff84650e0a 0x4ec39482dd05be)))) (q (q (q (w 0x1b3c35c813501fe 0x6fc0e086f70dc6 0x8f40cc81ad0372 0x1cdc38f87110e7a) (w 0xa6e14d82f0847b 0x28fa266c1330eea 0x2ccc52e458794b6 0x230648083c48f3b)) (q (w 0x1cec5a587ef1285 0x2902498c23d0efe 0x17742aa8acb095e 0x16a416585130bb6) (w 0x83456d8a5d1286 0x112c15c49578b72 0x2f43a980a292b3 0xfc51b85e51002))) (q (q (w 0x274404787ff0092 0x7c1b482bb0b6a 0x141c0fd85a90596 0x13dc52e88b71226) (w 0x20943bf82db050e 0x24c42be8957041a 0x1c7c39b87110e0a 0x22ec2344049847a)) (q (w 0x190c31b866b05e2 0x219437183130696 0x16e43b284af0e6a 0x94114408f8902) (w 0xf8c282887b06d2 0x9628882090b26 0x8ac2db87570a81 0xffc394830d1712))))))))) (q (q (q (q (q (q (q (q (w 0x28c1bf83c48147 0x1e14511898b0b4e 0x14344a185b90a9e 0x9ac0ff8a2c8147) (w 0x8b41a586430eb6 0x156c01281fc86d3 0xa1c1448a4b0d72 0x14344a1871106d2)) (q (w 0x2ddc52a40258e72 0x156c53988ff0042 0x13dc45b84ff03fa 0x28c01283130dc6) (w 0x28e388850d1286 0xd0c1e8839d0e51 0x13541b083eb07e2 0x112c43085ff06f2))) (q (q (w 0x82445a85b30a0a 0xadc15981f90a2a 0x19243cc85b904ce 0x1cec145830d0696) (w 0x1cdc11e80490146 0x9c35c42b38e3e 0x21841be84b708c2 0x22d428282290896)) (q (w 0xd0e39b85150412 0x16a4289808f0bb1 0xacc1a181fd1286 0xd2c32487990b72) (w 0x28c39d828b061a 0x1c4438f823d0092 0x175442b85808567 0x191c40b82b30a8a)))) (q (q (q (w 0x1cec145830d0696 0x1c7c024823d0146 0x4a450c86f68567 0xd0e371871110ca) (w 0x1cd450c88750ded 0xd0c17785a10c9e 0xacc1a0881b0dc6 0x190c31b87e50cd6)) (q (w 0x1cdc388830d0696 0x1c7c051873b0516 0xace11e85b90092 0x13441a1c44b1169) (w 0x177c2d4848103fa 0x2754230437d8bb6 0x7f42d389390412 0x14244a185b30b6e))) (q (q (w 0xdf42a285550b02 0x205c3cc83f10e52 0x1cdc32386490772 0xde4282437d8b72) (w 0x144c10488b5073b 0x177c2d4808f03fa 0xf1638885b90bb6 0x24e4104839d08c1)) (q (w 0x16cc2db81fd0b4e 0x12bc41f439d9286 0x15541ce851306c2 0xd2c18986e3078a) (w 0xdf62dc871106fa 0x144c14588b10f4d 0xbac55b8540873b 0x1ef4335826b0456))))) (q (q (q (q (w 0x1414340867703fe 0x16dc225837909a2 0xc4c37184a30e6a 0x12040478513073a) (w 0xacc1be85570bbe 0xa2c39b87110b72 0x1c7c11e80a30e76 0x4b41cb408f8092)) (q (w 0x149c2a483f10dc6 0x167c2c085850196 0x196c1b485090a2a 0xbb400780d10002) (w 0xd440b826b05e2 0x191c3ad86370d0e 0xc341a5862b0c86 0x1c4439c822d0516))) (q (q (w 0x1d6c31b89ea825b 0x8b4145834b0c86 0x1ca2159c7110e72 0xf1c1e0806b07ca) (w 0x15142b187bf12fa 0x12bc2f2844b0bc2 0x14242898a370b6a 0x22dc0fe89430b52)) (q (w 0xacc18986e309ee 0x1cec0968739045a 0xace38887370146 0x1f42938133072d) (w 0x4301865b0b3e 0x3442a483f107f6 0xbb42c08585001e 0xd440b826b05e2)))) (q (q (q (w 0x14243ad86370d0e 0x18ac1b486430c8e 0x6116828b0696 0x75c1cf89b90011) (w 0x19c35c83eb07a2 0xd8425b84d5095e 0x112c1bc893708c2 0x1e642d985b70b4e)) (q (w 0x7fc107826b0c62 0xa2c39b850109fe 0x1bda007c0a30e76 0xf9c035808d15fe) (w 0xfc41fd87290d72 0x1d6c346858507d6 0x1cd40ff84fd04d6 0x177c2f285bb14ba))) (q (q (w 0x3c2848513095e 0x28c39d828b0e6e 0x17d2007c71103f6 0x1a341a685811612) (w 0x18c43ad87990c86 0x9ac0ff8a5c806b 0x151401ac03500fb 0xc3c37184f7001e)) (q (w 0x7ec12380010626 0x1ce4116812d0566 0x28c39d828b011e 0x1c7c39b87110092) (w 0x57c5c04001847a 0x32c013811b01ce 0xb84179400f81fe 0x1ac0ff818f024e)))))) (q (q (q (q (q (w 0x126116877904d6 0x65450180430011 0x23607f8a7f0f2a 0x1263de85fd0091) (w 0x23e289845f0b6d 0x12bc4a78af50bb9 0x1a5a051c209011e 0x1514506828b0092)) (q (w 0x842ef85090fde 0x1ce427b808f095e 0x2342f282df0146 0x3fc00784650e0a) (w 0x1b8c36786b9026a 0x6e40df81c10dee 0x1c440008199035a 0x611e871f0e6e))) (q (q (w 0x10cc2f5400f8af2 0x135406883730a92 0xbc42c285831486 0x18dc40b879905da) (w 0x191c324807500f2 0xfc41a5862b0c86 0x15dc39d87290516 0x1c14116830d0ad6)) (q (w 0x15c439c8711001e 0x12638f87370002 0x17742a285a90069 0x1f201ac28b0bbe) (w 0x144c34089430f7a 0xd424084af1486 0xc44189830f0dc6 0xa2c1f883b90696)))) (q (q (q (w 0x15ac2bb873b0e52 0x3c382822d0092 0x1cdc38885710e72 0x42f1823d0e3e) (w 0x1b3c04686b8801f 0x6fc0e086f70dc6 0x3c0cc81ad0372 0x1c7c39b80010bce)) (q (w 0x3e143877e8003 0x133439a4035927e 0x1c4425f84bb0dee 0x12fc25d8b3c8093) (w 0x24bc320800880eb 0x1b8c37b81c914fe 0x16fc39a859d099a 0x19ac350804911c2))) (q (q (w 0x190c32286110c6e 0xc54000820d006a 0x12638f87110e7a 0x143403cc93b0b6d) (w 0x1ca2046c00100fb 0x2dca051c0751682 0x1ca420580d183be 0x6041b1807b0d72)) (q (w 0x138c46b412d8266 0xec09ac9890b6e 0x64c42587950126 0x2446a81370a12) (w 0x7245b98a7f07d6 0x1b8c09686f7125e 0x17a42df87350b3a 0x1914350866b0c6e))))) (q (q (q (q (w 0xa2c49f86430c22 0x1c14046873b0002 0x1c4438f873d0092 0x12fc25e80a2826f) (w 0x24fc3218611026e 0x1c44046873b0516 0x1c1439e80010e3e 0x24421e40498092)) (q (w 0x49c43289af0392 0xfac06840a38e22 0x1604147857f0d72 0x19cc28487ef0a8e) (w 0x1cf40008647102e 0x12427b87390e3e 0x1cf409486e3006a 0x346382871f0e22))) (q (q (w 0x184431b829b0301 0x190c01a41378e22 0xc54068823d826e 0x1c1438f87110e7a) (w 0x151c4b8828281a3 0x288428487ef0136 0x205c106892f0ce6 0x13dc39c873d0c8e)) (q (w 0x34437b80350092 0x1c7c388873d0e0a 0x292c1438368806b 0x21042a2873b0fde) (w 0xbb42cd859f0b96 0x191431b86870d42 0x1c4411683150c86 0xa2c44440d18e72)))) (q (q (q (w 0x1cf4068893f050e 0xd4024871f0e22 0x1c4418a823c806b 0x8b403d887881a3) (w 0x1bdc39480d10e0a 0xd425f84bd00ea 0x1c4439e83150002 0xd602487390e3e)) (q (w 0x1d64024c0f105bd 0x8ac04d87fe81a3 0x28c49782f11442 0x83406886f70792) (w 0x18dc308871f09ee 0xd439a89530e22 0x2014178409b8002 0x18dc3088133025a))) (q (q (w 0x1ac4d740a3845a 0x25841e4877905e2 0x18dc3ad80a30dee 0x26c382822d0e6a) (w 0x254c39c87110e3e 0x247204dc001006a 0x177c2d385451606 0x28e24b85bb10ce)) (q (w 0x26e01a87df0135 0xd2a068c9530069 0x261c52e423d801e 0x1fbc00785810a8a) (w 0x12b410686730a12 0x8f418683130dc6 0x1c4434680010e3e 0x190c068803509ee))))))) (q (q (q (q (q (q (w 0x9439d400f8136 0xf42012c34b0516 0xd8420181fd00ce 0x12b42f085a70b52) (w 0xe442a28729126a 0x11ac29188b7071a 0x1a2417985a10b3e 0x4cc30987ad0fd2)) (q (w 0xf2437186f7025a 0x13dc012830d0626 0xd439a80010e3e 0x1c440078705045a) (w 0x26c32180d10e72 0x960fd8a5c801f 0x19e2ac884d0fd5 0x3e01a87df001d))) (q (q (w 0x8f204dc391106d 0x1d438f81370c86 0x400784bf0dee 0x169c49940d18e22) (w 0x156442685b50b6e 0x177c445879c825b 0x1e2c37185a9095a 0x1c44068830d0626)) (q (w 0x3c2f280350e3e 0x135c3c940d18002 0x4de2f285d9094a 0x4dc2d3840f14e5) (w 0x8f62d48a5c826f 0x9c4186878b03fe 0x4dc39d828b0696 0x190c30a862f0e3e)))) (q (q (q (w 0x1ca403d81810c22 0x1d425f86f7097a 0x1c1401a87110002 0xae209bc00f01a2) (w 0xa2c2aa8581109a 0x4b404d873b0e72 0x1a2440b81370a8a 0x1ec0c086130c2a)) (q (w 0x1cd439480d10e0a 0x12ec25e80750dee 0x1c7c388800f097e 0x1ae2007c0350002) (w 0x1ac038819303a6 0xc542cc862b024e 0xd459d8598806b 0xbc43d78774806b))) (q (q (w 0x258437b813300f6 0x1ca439c822d006a 0x15bc2b685690e0a 0x13b203ac3150bce) (w 0x346208809b909a 0x1ca401a822d10b9 0x15e4382828b0aee 0x439a80750e76)) (q (w 0x1c4439e800f0bce 0x7fc02440358e3e 0x17ec13980498306 0x1d631d863d0c5e) (w 0x13c2096c56b001d 0x13b209bc4ef16de 0x104451d884d0926 0x4de35c81d3026e))))) (q (q (q (q (w 0x1bdc094859b05dd 0x13bc24886b903a6 0xedc1f5837107ea 0x21142c08481086a) (w 0x1a8440b88430b96 0x190c32286470c6e 0xc542f384c9127e 0x151c2bb872908c6)) (q (w 0x3c01a85710e72 0x1cf4388871f0002 0x13ba01ac12d0e76 0x15e438240d181a2) (w 0xd4007829b8516 0xd6096873b0e3e 0x18dc37b89af05e1 0x18ac321806b00f6))) (q (q (w 0x1ec57f412d8696 0x1ca409683c90dee 0x15c439c822d0aee 0x1c7c38885790e0a) (w 0xd400785e70002 0xa2c1cc412d8e6a 0x1c7c09685790e0a 0x794528412d801e)) (q (w 0xb862bc800e8567 0xbae2d385291239 0x1bda187c571001d 0x4de03d8071026e) (w 0x18b418686890145 0x1ca409b87790c56 0xc3c39c822d0aee 0x1c7c38882e10e0a)))) (q (q (q (w 0xd400785e70002 0x16bc27540a3825a 0x19c2d885d90b12 0x1cea033c5e30bce) (w 0x28c14380670536 0x438f812d092e 0x2d82007c035001e 0xf2c46540358b16)) (q (w 0x1e4420484ef109a 0x3c0cc8001097a 0x28e0dd86ce80cf 0x13b448f86b908aa) (w 0x2d3c37b819916fa 0x2d5401a8796825b 0xd65a786f70332 0x2194253840f16e5))) (q (q (w 0x1ce411683910cde 0x120401a8705011a 0x3c0cc8001025a 0x1c7c388873d062a) (w 0xd639a80670e52 0x19e11689d30ef1 0x1bdc0d2845d0d9d 0x4007871f097e)) (q (w 0x29c45228516811b 0x129c25583610052 0x1b3c20d808d09e6 0x6a40d286e30d72) (w 0xd425f86f7033e 0x1c7c00781990002 0x6c40e786ce806b 0x1b8c2078361011b)))))) (q (q (q (q (q (w 0x1bdc24c8493092a 0xd425d8b4f025a 0xd638f8001001e 0x129437184150119) (w 0x2d3c09686f7095a 0x164411280ca811b 0x116c2ac858d0bbe 0x1b3c256841b09e6)) (q (w 0x6a40d286e30d72 0x179425f86f7033e 0x438f8035011a 0x1ae201ac00f0332) (w 0x13b4068845d0146 0x4007808d8332 0x28ec5b940a38e3e 0x6c435c86e3094e))) (q (q (w 0x2154068c6cf0376 0x4b65a786f70332 0x1b3c35c8a3b039d 0x1b8c1b081b1036a) (w 0x1bdc24c8493092a 0x4b40514137969e 0x4b600780010e3e 0x9e416e81150181)) (q (w 0x3a40bb87f90596 0x37c00442798526 0x46404082dd168e 0x3240628023022a) (w 0x13cc22d806304f2 0x2e4140816e822b 0x2c608f81250162 0x297439c84f9118d)))) (q (q (q (w 0x28ec2d585450a8e 0x2d142db88db0822 0xc540cc845d09e6 0x12ec2f287110e7a) (w 0x1ae401a873b097a 0x1bdc0d286cf0352 0x3c000812d097e 0x3ac05842798e3e)) (q (w 0x1c1408a84dd1476 0x66413c82870516 0x67c37180350e76 0x69436781a90d72) (w 0x409684bf0dee 0x1142058c71f001e 0x2406480c1008e 0x59c08081fd0e72))) (q (q (w 0x48c28d854701ce 0xc542db88db024a 0x1cec2f287110e7a 0xa453884d9006a) (w 0x1ae425584a706c2 0x1b3c05884d70352 0x1bdc0cf86e3034a 0x1c7c000812d097e)) (q (w 0x49201ac00f0332 0xd414380c902ce 0x129c25583610052 0x1b3c05884d709b2) (w 0x6a40d286e30d72 0x4b425f86f7033e 0x3c0cc80010e3e 0x2360468000806b))))) (q (q (q (q (w 0x9c05c80cb02ed 0x137451d80eb024a 0x32e22e84f28163 0x1b8c35c86cf0162) (w 0x1bdc0cf81a9034a 0x438f80a3097e 0x28e01a800f0332 0x1ae425f8417039d)) (q (w 0x6c40da86f70d9e 0x12b425286e3033e 0x438f80350146 0x179c0464035801e) (w 0x236007871f006a 0x13c41b083830239 0x2c8c25384ab02c2 0x1edc0a840a38dc6))) (q (q (w 0x1e5446680a302a6 0x2d3c37b819901fe 0x3c01a85e7026e 0x234068871f0002) (w 0xd42f381990002 0xb62000c00f0e3e 0x3e16581f905a2 0xd6241887106c5)) (q (w 0x152046c9630b1d 0x3d41dd8033049e 0x56417885cf01e6 0x183c2fe86a1111e) (w 0xc5c34086790c32 0xaa453140338252 0x156000835306ae 0xd4c1ab82a915ed)))) (q (q (q (w 0x1352058c0010147 0x7fc13440d18ec2 0x3c418482df0456 0x6040c1830d024e) (w 0x192c3de86190696 0x82c2c341158bca 0x4de11c891a825b 0x5d20a8c13f157d)) (q (w 0xcbc2f28abf04aa 0xc2c129834682a7 0x9ca0acc5e5060e 0x3c411581830ee2) (w 0xb6c16e830b03fe 0x95c18441cf8bca 0x2c8213cc26104d3 0x184433b86130d42))) (q (q (w 0x27ec26086ba8503 0x14642c9429b80da 0xb6604a889685a3 0xb7c1108153155d) (w 0x16d42d98113022e 0x228c0a981fc85c3 0xc2401f817482a7 0x1a845b8430f8bca)) (q (w 0xd2c3aa86450536 0x3c413f87050e1a 0x884112851905be 0xc3419782f5155e) (w 0x16dc0a98009061e 0x168c568899501d6 0x70c0cc82bf05c2 0x1b820a9c80f03ae)))))))) (q (q (q (q (q (q (q (w 0x146404642e18642 0x1b6c26186e48623 0xc5628d85b68627 0xc4e513848f0625) (w 0x19121a3c2611499 0x267c1a5844b117e 0x240118acc86d3 0x203c2da8ad10892)) (q (w 0xb4c08985b486e7 0x17940ac830705ba 0xc46155831082b3 0x289435b83f10d81) (w 0x257c128885886fb 0xe6621281fc872f 0x16dc2da82210012 0xb6c3e481130202))) (q (q (w 0xe7640785e505ba 0x21ca1cbc5e5072d 0x17943e643b78256 0xeee28a85048773) (w 0x16d21e2c44515a1 0xe1423043c98bfe 0x103e2da85b3087e 0x103428c82ad0b25)) (q (w 0x2241b383e0882b 0x10960fe82350012 0x2bcc2db844115a1 0xb940fa44358a1a) (w 0x10f603d818285cb 0x119646883b90011 0x8dc2ab804b0a81 0x131426085e70bca)))) (q (q (q (w 0x124e19881fc8923 0x10d439d44958772 0x1cf408a8681166e 0x1c1403682890332) (w 0x209c508873a899b 0x23c25785df0a8a 0xccc15f81150d2e 0x1ae4144806d099a)) (q (w 0x1c140cc85e503ae 0x1cec1458368899b 0x1cf41908369886a 0x1b8c242871f0332) (w 0x138e26087350e6e 0x119c268843106b1 0x18441fc87e90cee 0x3c40bf89170c26))) (q (q (w 0x109413280bb0242 0x157c03285df077e 0xd8419883b30802 0x22d42d381fd0c46) (w 0x66408485e50b6a 0x1bdc371812b090a 0x1cd415f82c5098a 0x1822032c08f0982)) (q (w 0x1cc05dc0f70bda 0x186408a817f00ee 0x13443d486810856 0x42414580650896) (w 0x1bdc371812b090a 0x6642608735098a 0x1cec52289ba80cb 0x7c427182bf00ca))))) (q (q (q (q (w 0x130439a8705099a 0x1cdc38f84c50dee 0x5fc093815880cb 0xc340fe8281065e) (w 0x16dc1dc8b1b0442 0x3c408980090b6a 0x203c16e82db11a2 0x1cd40cc873d0906)) (q (w 0x1cdc26286f70982 0x88424a40f780ca 0x44c00489190b6e 0x203c16e82db11a2) (w 0x452032c06501ee 0xea42a040f78512 0x17941988aac82b3 0x179411f815886b3))) (q (q (w 0xcc424841598bce 0xede24283b68753 0x179418283b90485 0x177c2378306884b) (w 0xab42c744918bca 0x248224ac5e70a32 0x9a2266c5e50662 0x134a134c5e50662)) (q (w 0x120411584e38fa2 0x145e2f285df0612 0x9442d388c10a49 0xcc4134830912ba) (w 0x2aaa134c5e70bca 0x1252291c5e50662 0x11bc29144958f6a 0x117c3b2426984d2)))) (q (q (q (w 0x241222fc9471232 0x20e423e804d0a62 0xccc0a08aed0bbe 0x14962f289a50946) (w 0x1a5a293c28b1165 0x1ec1458527022a 0x15061d585408a63 0x15262c2895909a9)) (q (w 0x191c32488170f32 0x155e14583f10696 0x15062f385e50a81 0x73a2bfc1011629) (w 0x1974521458980f6 0x112407745278a4e 0x25fc52140d581aa 0x120c3a040ef87e2))) (q (q (w 0x120c35d458d8e9e 0xa2c077458f8d86 0x167e19082808b33 0x9e22d0c4490c45) (w 0x1c0c27142798bca 0x1d3a271c70506fa 0x1d022d8c6eb0642 0x1db22ddc6eb0256)) (q (w 0x23e22e7ca430f36 0x1e7a2eac5e50656 0x18644b745db8642 0x134c11586810612) (w 0x138e2f2837d09c6 0x117c24a826903f9 0x164420984b288bf 0x25742ad82a70b4e)))))) (q (q (q (q (q (w 0x104e2f385e50a46 0x16122f6c60d137d 0xcc420946038572 0x182603287288827) (w 0x1a04306c48109a5 0x50407b858902a6 0x179c0e184c70dee 0x1cdc1f9873d0332)) (q (w 0x4ec2ed415380e2 0xa240a981f10dc6 0x1c7c39e86b907e6 0x1c1403281990e6e) (w 0x1494263413b8c12 0x7fc3ea41538386 0x1cd416f84850bb7 0x7c437184c30316))) (q (q (w 0xfcc038828902a6 0x66439b871f0d72 0x1c14304813b101e 0x112c479413b80ca) (w 0x1cec51e899f02a7 0x66439e83210aae 0x1c140eb86e30e3e 0x177c237851683e3)) (q (w 0x14c4145830d0a8a 0x117c39d83f10aae 0x131c37b807b03e2 0x179439b871f0e52) (w 0x72c38280650332 0x85417340658276 0xd341388319063a 0x4ee31886490696)))) (q (q (q (w 0xa0415e8773111d 0xb7408988f283e3 0x196032800085cf 0xa2418ec1ad0cd1) (w 0x1fbc458445f80da 0x120c59b84d108df 0x209c21b873a8c13 0x12bc4a385df0a8a)) (q (w 0x1cd404786090e7a 0x1a0434b845f061a 0x1794144806d01ee 0x1c1403286b9035a) (w 0x26fa21bc7290982 0x1cd4371813b0bf6 0x1b414484c10212 0x1ca435c81ad0e0a))) (q (q (w 0xd640fe4437886e 0x112c265860286b3 0xa9e1538a1a8997 0x5b42da83cd1271) (w 0x3a419585d502e2 0x100403180c082e3 0x175601388b51272 0x302301caf30e75)) (q (w 0x48c03089390802 0x100601181010afe 0x17940fe8235157d 0x5c42ea857f827e) (w 0x1ac2008009027e 0x2242004171901e 0x203c09f80090113 0xdcc45a857e8803))))) (q (q (q (q (w 0x45434084d10896 0x120c21a873b0516 0x73c15f87350e7a 0x6b438281710802) (w 0x203c59641718982 0x2c9420384ae839f 0x105415381fc8803 0x5cc20085e7081a)) (q (w 0x2402c8083046a 0x73c1838309057e 0x17940b883330112 0xda416e4089901e) (w 0x167c190817f01e2 0x1cd4371873d0256 0x13040d6870513ca 0x5c603284370112))) (q (q (w 0x73e45a891903f9 0xea40ac85551272 0x56640784c1029e 0x4ec23380770851) (w 0x184c2fd83f90fd2 0xecc078817f122e 0x169c06a8361023e 0x4ac0d681090b6a)) (q (w 0x2ea06ac28b090a 0x1a04215811500ee 0x6b41db84d10f52 0x35205dc4850256) (w 0xa2c05d844b1232 0x104c1cc40bb8212 0x22dc05d873b0c06 0x53c0ac802f09ee)))) (q (q (q (w 0x1b8c04781790bce 0x2ee260880f0e6a 0xcc406ac2350611 0x22d40fe41158bca) (w 0xedc22581ce82b3 0x2408a8add01e2 0x1cd437180bb0c72 0x194407808902e2)) (q (w 0x130421b81ad0e0a 0x2ee2f2894a8113 0x5ca0b8c13f0919 0x8dc29e41cf80c2) (w 0xa9e2f385e504f2 0x48c08d84430c45 0x7f4557899086d3 0x18412880be8733))) (q (q (w 0x228c56781fd157e 0xece05d85e50046 0x52e0a6814b0011 0x5b2044c0890e51) (w 0x1794197830904aa 0x179419780d487f3 0x127448084e281ab 0x95412881730902)) (q (w 0x179419782790612 0x13d2200c1410bce 0x134c3ae81f506da 0x1a0418d821107b2) (w 0x117c18f8aaf0cce 0x1cf420083f301ee 0x5042c4807b0d72 0x203c29281ad0e0a))))))) (q (q (q (q (q (q (w 0x46405f421187a6 0x3541288373014a 0x2afc557806107f2 0xc7208cc3b30bca) (w 0x22ac23e431b80f6 0x11c1bf849d13fe 0x2402c80bf0192 0x1794186831b050e)) (q (w 0xf4c40785250176 0x9c0fb81410766 0x3041bf849c863b 0x2402c804502e6) (w 0x464013831d0612 0x162429282110766 0x6b40bc85e5101e 0x1940a0870507a6))) (q (q (w 0x5e404483d3098e 0x84619684928233 0x234416f801706d1 0x272c2c840178202) (w 0x155c51e431d9202 0x6b439e83210636 0x2a40aa81808637 0x1a0430285fb09a6)) (q (w 0xa241f980f70276 0x145a07bc07b035a 0xa2c2ab8545061a 0x125439d83f10a62) (w 0x4540fe80f70d72 0x5342c482bf0636 0x42440780170012 0x464371807b035a)))) (q (q (q (w 0x19404483d3098e 0x5ba00bc70502f2 0xd040e7408980c6 0x46601480c881ef) (w 0xd042f284b113e5 0x16dc1108a5c8277 0x1cdc00b800082ab 0xbb44c28272802f)) (q (w 0x130426286f8839f 0x18e450a80088637 0x179437b80ff15ba 0xd060008017101e) (w 0xda639785470e61 0x7f21b9c68d1335 0x19f400443b38656 0x1b8c0dc87e10e1a))) (q (q (w 0x6c56e8435065e 0x7fc17b818f00d6 0xc3440782df05ba 0x100638286f701fe) (w 0xcc437b80ff15b9 0xd0400b80650802 0x128c2ef40178002 0x14f4129853a80cb)) (q (w 0x1cda1a0c5e70bca 0x262c3c24017802e 0x10062f2850d0a9e 0x22f2203c1a10dbd) (w 0x5c38f4413845a 0x105625985de802f 0x602214c25103f9 0x117e0d084378252))))) (q (q (q (q (w 0x12361ab8259120d 0x124e0ec8b5b110e 0x1bf4374807b08bd 0x2bc222fc7170e5e) (w 0x1be4372807b0342 0x7f224ac7130e56 0x1e8c4df449d866e 0x161436044a3890a)) (q (w 0x6840d586ac8967 0xd661ac849089c7 0x1a0430c81810ded 0x13d656c86fe8923) (w 0x1ef430c82710302 0x12564df84948a2f 0x1d2a292ca6b0e01 0x7f2298c719045a))) (q (q (w 0x14f62f38a2f12be 0xd4c19d8b0103f9 0x8b441687788aab 0x2a3c2aa45578e22) (w 0x8a22c4c3571602 0x82448185110222 0x8a644080168223 0x7f40aa81131205)) (q (w 0x5c2c4833b066e 0x7e40fd82b482ab 0x144454782b48a23 0x12042ed8a5c8b3f) (w 0x17942cf825d0bbe 0x167e28882870e0a 0x18c42fd8b490301 0x1c4437b87790bab)))) (q (q (q (w 0x167c1a845db8e0a 0x27ec114837d02aa 0x16240cc81e3039a 0x177a0aac705002e) (w 0x9743cc859f8c1a 0x78c48446038c62 0x117c24782808c13 0x1bda306c74d0dd2)) (q (w 0x1c4411682ed00ea 0x27ec17382bd0e0a 0x7341a8830d0c1a 0x18241ab819903b2) (w 0x1d60aa8705002e 0x188e27189c30d5d 0x188c31bc7890ded 0x7fc07880ff13f6))) (q (q (w 0x1c141a787f9001e 0x18240fe8b5b050e 0x5c03a82ab054a 0x1ba418b860c801f) (w 0x2bca1a7c7170e9a 0xd4c173860d859e 0xa9415581fd001e 0x2c7a007c01700ea)) (q (w 0x1cbc37e86e90342 0x1c3c03d86f080eb 0xfc442287008c73 0xbc45038a0902f6) (w 0x9ac34b862d0f5a 0x5ee31c822d13da 0x281c50483f11089 0x19c0c286f08c9f)))))) (q (q (q (q (w 0x17ec34685250c9e 0x5ec13886310eb6 0x193c03d870082f7 0x18b43d682f1140e) (w 0x8b44f6826b0d2e 0x193c03345258c72 0x1d6c37887010d1a 0x5ec29282710f12)) (q (w 0x29f407880ff00ea 0x124c1a287f903fe 0xd5c1868259050e 0x5c38281e306a6) (w 0x1bfa0bdc00f02aa 0x124e37887010ed6 0xaf44fd85570e71 0x87416f82db01fe))) (q (q (w 0xd5c477830d050e 0x149638281d9110e 0x23bc2abc21d05bd 0x193e0e680ff06ae) (w 0x184c3d6822d039d 0x60c38886150c5e 0x8b44f141cf81e2 0x19be4ed87188cd3)) (q (w 0xb7c15e81ff0cd2 0x27ec27a81cf05ba 0x1c6c57087188ce7 0x7fc13886690eb6) (w 0x73c16e82df057a 0x27ec1be86730926 0x124e4fe8718839f 0xc341a882870bb5)))) (q (q (w 0x188c1a789fb039e 0x5ec00b85250c9e 0x3e3828155001e 0xa9453482bf0849) (w 0x14f20aac329148e 0x7f20bdc3510646 0xa941558aaf1552 0x5c2f2815502f6)) (q (w 0x4545724155801e 0x179408089d1029a 0xca42328353039a 0xd4c0e684c7101e) (w 0x1158652 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1573050),(2,851282595295649927),(6,37782510797047329315872797),(7,579423646459632088550531604577),(11,1008928924963815577),(16,1071984269831291080),(18,12483666086),(24,309514329630138465305336471574),(25,7160000102906331715791505682800656),(26,2535541388330389455694742132350993),(36,1288050936052441102),(37,619035913590084008211354206364),(42,102265320087697),(50,9335178530960946200733),(51,32340979549718945017839630),(58,38884097444323345958835446234615169046),(60,132506923630817),(62,16175161569),(68,66498483964537087903039633),(70,9298244511517264707756),(71,1646745),(77,1013431976714666144),(80,927837191354318991),(81,139101174235281),(88,139100704473233),(93,1004405533388808346),(101,1013430876397371545),(104,29319698112917294823948302),(105,65289816489413132611166344),(106,8228090125123071459467),(112,619040749994482874312096858316),(113,134704335896755),(114,8458230324886023307713366859161626),(119,34155991763780352463994912),(123,76472675437228434505547921),(124,999895335215276185),(136,1085464278562250905),(138,626465367952476542845861437591),(140,62871559003799853940744332),(150,1071979318673268871),(154,21925111752697593870601025988858351467942529597580),(155,9224218816400803995787),(157,1139533315029967005),(163,8191340745017036750987),(164,986391685037899935),(165,120409073868934),(168,9224214303454858027147),(169,1974361),(170,596757829361146509308256788577),(172,14496989356),(184,102814874558598),(190,240188175866838093827227697166),(243,8302034751046783672473),(248,2535541388631587892932470714392605),(250,222104838832168),(259,102815881289863),(264,139100906021032),(271,109962371203209),(276,9335137991967498420377),(281,75566645218362758362513550),(286,139104664109222),(290,71939720181062681064751242),(292,18438037404183536125165574),(308,9335137991417474277549),(316,1067475719784079514),(320,10588994101595192393760),(329,98967926202513),(333,67403444263210696227151887),(339,8670987650767372263578),(345,1013431976714248337),(347,1080969475564880016),(348,1769577),(352,12148064403),(353,9224218816401206624403),(360,1085498366040080553),(362,10551749296938616569873),(364,932341341543014539),(368,7600761188634916823101),(370,14905261976872668200985),(371,132503097843865),(373,5132068673799040369941693456941275),(391,552187755378176438376726691979),(392,9298244511514647429289),(393,76170554586208780323364894),(394,14497161385),(397,122609438769182),(398,596759038729692485308034449552),(416,71335294344913888814252206),(417,1384537),(419,16174784685),(426,869298093786661009),(428,626465065573366618506594238632),(433,86441553675605619815735313),(436,8855491110951476633678),(441,1855611147165237296),(446,1080977169931051089),(447,1712329),(448,8302012201159990853766),(452,1049431082355728518),(459,1004408832326475930),(460,1139513521606033562),(462,8228117154418826420377),(468,76473229064756467697295516),(472,1053963822531436699),(473,851283145454321821),(475,29319808829410534100279318),(476,1004406083547447435),(477,130855172645030),(481,62871706699349633019265160),(482,1135041811104358579),(484,14832828605),(490,1013416029702013070),(496,936862535504150670),(497,1085495067438088337),(508,67404514305009850864844948),(510,123709622460623),(511,132505379938511),(512,1139544862318485727),(513,123709286916303),(514,264946673646399610962649014289),(515,7084252339176946802719),(519,134155452784792),(521,94904624852840169098043423),(522,5132068671078403787905528015323292),(524,86864572850191),(527,8265100726655300206736),(529,1080987069898670224),(530,70730388542092227409985708),(532,98967926169768),(538,138554639868083),(539,10551803340134145040398),(542,10551893420373096783894),(552,9224444022772263690413),(557,123709622419609),(559,5801348564849305909820899254345775),(562,1004406083547447442),(567,917593),(571,71939166918371302432096395),(581,130857454813390),(582,869298644012236945),(584,1589857532028076046),(585,911196411325873973292039536657),(586,3189303323845227978463814813643456670536540174),(589,515043509754858294182025461899),(590,1139516821281800360),(592,958569),(593,29319808793381737081315342),(594,139103322218696),(599,139103053611165),(601,111230030490276790972842000),(602,1135030266232520860),(603,12987016787981636993041),(604,76170628670473784838586524),(613,13577312598340678656048),(614,9335110969817562456218),(615,38884340952089902338810253204984905775),(625,702640713216827423),(634,8855148803289835233310),(645,197919140020263),(647,1135039612953764041),(648,1080963428250927248),(651,8782877617357913024862267493269518),(656,1842040971433844776),(657,9335137991417541386413),(659,279807093454708262015361998880),(664,8855491099955487432747),(669,619041959436878880846095171756),(672,8707921671313585160331),(673,623997346519066714172260974762),(676,111234162421333865173221408),(682,139101174300832),(683,11879653526),(686,1360169554059583502),(703,8228090128972100378763),(707,1071979318673268902),(708,139101174448288),(709,788217350326591505),(710,9298239996914467348573),(711,9298140877039728304144),(716,279805884528888647386187292704),(718,114860719424487787185266717),(719,871586261439433328551722090528),(720,134702188167317),(728,9298239962829606625341),(733,8855419025868774957083),(743,279803768724178326555694850080),(746,11179429502647598833678),(757,3099395317538511470598),(758,264946977058585738679398146062),(759,213308745809960),(760,222652312666118),(761,224851335921670),(762,472917547118133292),(763,1878104952422088730),(764,3023169),(765,3514655),(766,3547451),(767,16443482301),(768,3318029),(769,6146196583131135039793402617659424),(770,3514641),(771,3547409),(772,132504104411281),(773,3416349),(774,16174719155),(775,3547421),(776,3383583),(779,8228094636420488282251),(780,3547423),(781,218256548134952),(782,106114953126063),(783,3186987),(784,218258695880776),(785,711654512695975969),(787,67101286662874168466456710),(788,164382626119752),(789,19647258394225192691040270),(791,3481903),(793,34155991687194967395319822),(794,137454927224991),(795,47754340973899003872854030),(796,7600896314764337471503),(799,309519165923766777377276010522),(800,1058442130840871051),(805,3547457),(806,9335138000213970198737),(807,8855306445776850460816),(808,1878034033922162714),(809,11585118278274758623261),(810,111526764432600378628030481),(811,224306009833544),(812,8191075032089131950227),(814,3023201),(815,3023183),(817,3481935),(818,1508732266602610702),(821,3383643),(822,2842911),(823,8855274904080005603375),(826,1053937981860438171),(831,75566497644411818020651146),(833,472924145463132199),(835,3383659),(840,999893136259145867),(841,132504104542368),(844,34156139261156903793066016),(845,34155069322960886986653713),(846,16779034831),(848,3416445),(849,16779190494),(852,999913480378237063),(897,8855301942176215605295),(902,1080959577744744497),(936,8264925050529462878257),(937,14832836817),(938,19647258394216945615552526),(940,10551947470165694996502),(941,3383599),(943,1589788262728417294),(945,71939277598836844201033870),(946,139103053766856),(947,116562259992721),(948,1058448728514674830),(949,309519165923712734181814820878),(950,11806425149669892284448),(951,8855419025868775497821),(952,2482463),(954,10551947470165694996494),(955,4868362675143939162794154221756555),(957,30512214432129492782568111466455661020346308755486),(958,1008911880251637793),(959,15973351599),(960,123709890822301),(961,1013416029701980302),(963,1445681871819423758),(964,14508844000472858901004302),(966,29319845686869884500361230),(967,76170591479687580752502816),(972,3514721),(976,8892344075504450085024),(978,3121473),(979,29319845722916825407553568),(981,3121499),(982,3416379),(983,2580767),(984,9298028310144358809756),(985,1139534415280070816),(987,10671579283),(988,122056529404051),(989,1013416029702004872),(990,3547439),(992,139104194642107),(993,8191142586633432547467),(994,102815881298086),(995,8191196629828960985235),(996,1126006022265520301),(997,869282149525782664),(999,1139516821147566234),(1000,1589797059895312398),(1001,1589797059895279630),(1003,102815008776326),(1004,1062978718233223343),(1005,79167991570447),(1006,132504104698031),(1007,139104194642139),(1008,19647258394225192422604814),(1009,16779059407),(1010,3383631),(1011,2892111),(1012,3416411),(1013,1139543211977195736),(1014,76473450421187801912041673),(1015,1908848),(1016,15101075609),(1017,138004884373702),(1018,4827763193918320733557128191672454),(1019,589327468599550683531280171168),(1020,12685058214),(1021,15570878639),(1022,106115557105839),(1023,11745443982),(1025,8781492448434473517195),(1027,8781492448984833450123),(1028,134702658117778),(1029,1126006022265544874),(1030,12550660243),(1031,12550611091),(1032,8892402621749917253808),(1033,8855446076609705607312),(1034,4868367632043137972941084997845134),(1035,3481969),(1036,1135030266030686301),(1037,9224444022772263788717),(1038,1080987070167130256),(1039,94905289007684416478355482),(1040,15570878630),(1041,619040749994478365764264083594),(1042,1433750),(1044,37783101309053563100954672),(1045,1914056233065988134),(1047,75566055071195379099197599),(1048,1139543212648243404),(1049,9224444022773874122891),(1050,1071952929991499918),(1052,16443400338),(1053,132506990543049),(1054,1013416029702013078),(1057,14020088508102268911676),(1058,13577366650333239574576),(1059,123709890977992),(1060,121510599155912),(1061,1013397337668722827),(1062,15101272268),(1063,1058442130840731787),(1064,871568124268244830591187165214),(1065,8191075032089131884683),(1068,9224241334398806737050),(1069,8818412964777196601498),(1071,8633787863964255625246),(1073,76171219020329538498928782),(1074,119857236893723),(1075,1139544861244612796),(1076,119310837670022),(1077,1126002722589589565),(1078,1013412731167121555),(1079,76473782543654718270963912),(1083,27808651491856696322809878),(1086,1080994218401956011),(1087,72543851211628798608523421),(1088,16980517057),(1089,13356005721448725102666),(1090,132507124760752),(1091,106115489833113),(1094,29319698112917294823981078),(1095,10551803340134145040406),(1096,5756068777307792465944),(1097,515043509127709532471063355532),(1098,12765709902292852490266),(1100,4827763193918320733557128795766928),(1101,8781650092566124912779),(1102,132507124908201),(1103,106114214789265),(1104,139101174235293),(1105,11342651527),(1106,106115422724249),(1107,139101174210713),(1108,72842392754699580916334624),(1110,123708011675801),(1111,684626314707345437),(1112,1900633),(1114,1769641),(1115,15973761193),(1116,37783212016548400826384464),(1121,240188175867049786649616834577),(1122,619037123106262483592943911051),(1124,1013431976244936864),(1127,10551893412126692425745),(1128,1458311),(1129,67103500276667713489895563),(1132,1013431975707648145),(1133,7969556451925602828336),(1134,34155069322960336895287313),(1135,1139540462862344379),(1136,16779141342),(1137,1445724207648047164),(1138,139103993340111),(1139,132507124908198),(1140,75566645222872955261149357),(1141,8191075032088662122631),(1142,86441110953739604382162961),(1143,8855306445777454497936),(1144,1085473625619144864),(1145,1974488),(1146,16980312277),(1147,14020088509751939129436),(1149,130857656107195),(1150,130857589080262),(1156,132504104468625),(1157,132504104444049),(1158,37783211944479808718872593),(1159,8670960626972128403595),(1160,1504313881341321230),(1162,1950141653927059482),(1164,16980312245),(1166,9224371956933029691594),(1167,8892344075504718610592),(1169,1058452027854921882),(1170,130857656107227),(1171,5071181823954803706361398793814154),(1172,137455128633566),(1173,9335178535360469369037),(1174,1228935),(1175,1302663),(1178,15168299209),(1180,14564294809),(1182,1769673),(1184,132506319528142),(1185,16980443317),(1186,1139539913106481325),(1187,139102986395829),(1188,14497259701),(1190,138554908508349),(1192,16980467934),(1194,119310837670039),(1197,9335178535360200933549),(1199,106115422879917),(1202,8191286701821508403345),(1203,15772377295),(1204,34156139337730741036646417),(1205,71939277558301698439864459),(1206,8265136760399987286172),(1209,106115489833105),(1210,71939757236698559762514059),(1211,76171219038350535755956427),(1212,8191268687422998823051),(1213,134703127896224),(1215,1589832797848731696),(1216,34155991763778151360233489),(1217,999887088878043283),(1222,1139534415682732192),(1223,72846562326917117336223944),(1224,1139513522210095258),(1225,5111788737959736355939309598490794),(1226,138554908549300),(1227,16912908457),(1228,9224385467731911786650),(1230,9224218816400803971211),(1232,91819355553930),(1233,9224430485583491711115),(1235,9224214309502306197658),(1236,1085463728873414798),(1237,9224430486133851676826),(1238,1058449279075868826),(1240,1013412731167154318),(1241,67705970942617016933105799),(1242,8302034753246746648721),(1243,106115020095645),(1245,113811265822832),(1246,1126003273486385299),(1247,10551947455322220896270),(1248,130857588801702),(1250,72544146228908145673240720),(1251,1360178899908419598),(1252,911194900759269116913597939760),(1254,9298023808193931870364),(1255,9298023808193931911324),(1256,98416425255046),(1259,626473226745148367570164220060),(1260,309519165923789295375412863002),(1262,129207516127419),(1263,132504104689837),(1264,5111786262684194522499162911883418),(1267,10671546506),(1268,999886538786586762),(1271,11141374090),(1272,137455128527055),(1273,9335178522163913654445),(1274,12685099174),(1275,589327468968526097952342655115),(1276,8191075032089131860107),(1277,927828394320977935),(1278,13577312602188029493265),(1280,34155733468823776722681870),(1281,999886538719502471),(1282,8191196629828961018006),(1283,7600896314770914394139),(1284,8855274911783164182555),(1285,12322934001327489499150),(1287,7600923336362504347663),(1289,9224218816400468467851),(1291,1085464278964977830),(1294,1126002723126616218),(1295,128656149438630),(1296,1071980969953902726),(1299,1134992874514653275),(1300,76473598008652286156546193),(1301,132505715417264),(1304,1292559484488859662),(1305,56826413405907541311021203),(1306,106115422920864),(1308,130857051668585),(1309,123709286916241),(1313,12987016787981905813536),(1314,132503232192657),(1315,139101174456496),(1316,98967926177959),(1317,16175169712),(1319,12765628834750780792858),(1321,15638102220),(1323,16443154598),(1324,139101174358189),(1325,1071953480082833547),(1326,12483723430),(1327,139103993315503),(1328,869298643475431581),(1329,106115557032093),(1330,8892344075503443116185),(1331,1085473625149415592),(1334,75564800543955386132258950),(1335,68009899714159784504950952),(1336,7969808679346547925128),(1337,16175169744),(1338,15827869418528436387869),(1339,139101174407344),(1340,16376406220),(1341,981899631557959818),(1342,12685058198),(1343,999887088878067859),(1344,12483633318),(1345,76473782525634822001983640),(1346,16846184619),(1347,7121168378859754864656),(1348,8043428987816261165072),(1349,12483723433),(1350,139101174227101),(1351,102266662428841),(1352,106115020087453),(1353,515043509754858295831762706571),(1354,96217938935946),(1355,15570804917),(1356,8265069165717538734161),(1357,8301877102517555536017),(1358,15570739350),(1359,72543814295618803889012880),(1360,8043492070650799120522),(1361,869298644482097320),(1362,106115557187752),(1363,16913334452),(1364,75566497671438364057157806),(1367,102816351092904),(1368,106115422871725),(1369,138554908500148),(1370,130856783667387),(1372,106115489980585),(1373,9224358440635784052890),(1374,16779034799),(1375,9224214303454858027162),(1376,1126029664986939562),(1377,869297544433639569),(1378,102815881298070),(1379,1062974320186712239),(1380,5071149631770203907549063053279387),(1381,16980353237),(1383,1171591),(1384,1135041810500378803),(1385,1071952929991278727),(1386,8781501455634198216843),(1387,623997346519066714172261015722),(1389,1458351),(1390,12550766742),(1391,869297544433631403),(1393,8006612094401505280134),(1395,138554639810729),(1396,16912908460),(1397,12953559227),(1398,1139544860909068476),(1399,11745435798),(1400,86446239585456102966550542),(1401,1999089),(1402,139104663994536),(1403,139101174472872),(1404,711654509138894875),(1405,8633778846316015902747),(1406,1008885483583037465),(1408,139101174407328),(1410,128646820257835),(1411,70727990267133884027461647),(1414,279803768724178316658479456278),(1415,869298093987979409),(1416,8191075032088930541703),(1417,11806425149670160719904),(1419,1135039063398908045),(1420,166038135464103),(1421,1103504516803109038),(1422,8265069139324829949967),(1423,23878056036510077672480790),(1425,1013431426757107740),(1426,4868293345967603203088656224075916),(1427,869298093920878737),(1428,1071959527463968927),(1431,86866720579599),(1432,932347937874485393),(1433,98967791960231),(1434,46849454592792328503812110),(1435,106390084321065885076029457),(1436,85770296369245),(1439,10551893420373096783898),(1442,16376406169),(1444,85765866643483),(1446,8302034720258042044561),(1447,122050153029663),(1448,16846250074),(1449,13577312602188029632529),(1451,869298644012302493),(1452,5903674262249740066958),(1453,106115020071065),(1454,106114617417881),(1455,9298262498974652268700),(1457,96217938911248),(1458,113257281757265),(1459,106114684543129),(1462,13577366650333239771184),(1465,1013431975908999325),(1466,79172420902959),(1467,1139545412074086607),(1469,1823983689688825871),(1470,8892344075504718176401),(1471,8892402627797768069296),(1474,999886538988011673),(1475,11585037196439035723823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2519578,get4 s2519578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2519578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120437a8a430dfd 0x1e6409388df0302 0x18c41cb825d0bf6 0x7fc10e8271155e) (w 0x27ec08a82dd05be 0xa1c0cc81e3039a 0x1c141948a4706a6 0x4560aa800f002e)) (q (w 0x193c1ab8ac305b9 0x7f20bdc1cd01fe 0x73e51a8353064a 0x2c321a7c1e3113e) (w 0x1cf43718729091e 0x14f6078873b0a4b 0x176e398828d0d6d 0x1bda334caeb06a1))) (q (q (w 0xc4c38046738a7a 0x1e6409384d30302 0xad431883970bf6 0xb7c0ff821d04e2) (w 0x188c33482870ce6 0x5ec1a7837d13f6 0x3c4528155022a 0x1bea007c0170e0a)) (q (w 0x7640e686e711da 0x3c39b41158332 0x55651a81fc801f 0x206a0bdc1a1111d) (w 0x179c2f28553063a 0xd3e14689fc863b 0xc4224ac4950db9 0x7340aa46698bce)))) (q (q (q (w 0x554192835282ab 0x78c44f4155839a 0x1a261128aa68cfb 0xb2c0fe46b783f2) (w 0xd5c1a982dd04b2 0x7f236ec1cd01fe 0x9640fe431d863a 0xd5a18ec2cb063a)) (q (w 0x3c304831d05ce 0x298c31142e7802e 0x1d5e30489fb0c6e 0x2c7c5ad819d0dcd) (w 0x1cb437d81fd0d7a 0x206c17382870eae 0x3ec0ff80090756 0xb6c46884c701e2))) (q (q (w 0x1794304831d05ba 0x3c36e87050bce 0x68437142e7802e 0x1c1433986f7063b) (w 0x9c43b881848eaf 0x1bec373807b0252 0x3c43ab872d0e2a 0x1fe416581ff05ba)) (q (w 0x1b7424e81fd16b6 0xa1c38282e7002e 0x19cc16e418584b2 0x1b740ec81990596) (w 0x1f9c428449d8e0a 0x1bd438086ff07ae 0x223abc1e306fa 0x1d7616e88d101f6))))) (q (q (q (q (w 0x1d8616f89b313a1 0xa3435981290d59 0xbbc38747719412 0x184c33387ad07ae) (w 0x1dce4fd81810a2e 0x281c3b8866507ad 0xaf43b081ff0ee6 0x15041c687570eba)) (q (w 0x7f413082531036 0x179c2f2837d093a 0x7640cc82e7061a 0x6141ab81e313f6) (w 0x1b742638af70e0a 0x61639b8017001e 0x94e00b86dd098d 0xb6c07881ff0c6d))) (q (q (w 0xd44143819905ba 0x1c141a981e313f6 0xb9e00b86dd030a 0xa940fe82cf0b69) (w 0x1c4224ec2df0226 0x17ec0c086659692 0x1dcc31882708ee7 0x7fc4fd86f70ef3)) (q (w 0x66444382e7093a 0xd4c0f18351050e 0x1c1400b86dd030a 0x6643b9875685cf) (w 0x1af224ec1e313f6 0x12743968715022a 0x7fc13886310bf6 0x11b43ae87610bbe)))) (q (q (q (w 0x9742288541071a 0x94c17382b504a2 0xd440f1828713f6 0x1b740c28353110e) (w 0x3c2f385e50e0a 0x52c1834185802e 0x1142129c5e511a2 0x94c557892308e6)) (q (w 0x5545528351098e 0x3c2f385e5030a 0xaac3274155802e 0x131c0c2c67d16ce) (w 0xd5a173c01702aa 0x7e40ec846d951e 0x12761d5800888e7 0x196a327c20905b5))) (q (q (w 0xf5c1da839b0c42 0xdb41be89fb0bb6 0x10cc1be89fb07b2 0xf5c01c84d309aa) (w 0x199c31782730bb6 0x60428b84910c2a 0x1bdc4fd851d0ee2 0x7fc37b877906fa)) (q (w 0x66423189fb1502 0x184c15e86508073 0x1b9c08a81290c9e 0x1cb438a86fb0d7a) (w 0x19f41ab88810072 0xb9c2398345061a 0x5c00781850e0a 0x2a3c0aa81f903ee)))))) (q (q (q (q (q (w 0xd4201cc15503f2 0x7e401c8115951e 0xd5a01cc01702aa 0x13a088c2ab0222) (w 0x53411f8541162e 0x7dc19481110012 0x228c40784c7093a 0xb9e33987368223)) (q (w 0xb7c1b6c1130b6d 0xd4c1a88225043a 0x61405080390222 0x5c00781550cfa) (w 0x1b6c57c863e801f 0x131418d86fd0de2 0x7f201cc4c50e02 0x128a050ca3511e2))) (q (q (w 0x1cd439d83fb00da 0x44635c86e30dee 0xd520aac19903c6 0x4443824185864a) (w 0x8a40cc81e30223 0x229c2628af706a6 0xe6e00784c1002e 0x19f431182290221)) (q (w 0x3c26284c10736 0x44639b8017114e 0x8a600784c50ded 0xe6e5ad8b57110d) (w 0x1c441b183170501 0x188c371873d0d72 0x2bc21dac4c50c12 0x1d0c14d83170502)))) (q (q (q (w 0x13041da87130dca 0xa6e26286090c46 0x2844ef8aaf0739 0x2064114839b0536) (w 0x130408880170736 0xc7411440a1801e 0x5ea14dc0170736 0xc5c0f8439d81e2)) (q (w 0x1bac38c81f1801a 0x7c43a143b58e9e 0x1c421ecc7130dca 0xa6c371873d03e2) (w 0x5c1cd88190452 0x8a600784c10222 0xe6c1148155039d 0x5c00784c1098a))) (q (q (w 0x6ac01a40a18142 0x764452846c806b 0x19a40aa41cf83f2 0x73c0fb86b706ae) (w 0x44400b84c10142 0x1c1439b800f098a 0x16a420785dc801f 0x2862f2833f002f)) (q (w 0x4460d681a70d95 0x5560d681bf0d8d 0x184440b86770a91 0x1b41fd81830c2a) (w 0x7f20e7c6b90e76 0x1b41fd82710c06 0x1ae439d81ff0412 0x17940e780f105be))))) (q (q (q (q (w 0xd4c05081dd050e 0x99c007888106a2 0x28637b833d0992 0x2840e7c19906a5) (w 0xcdc54540a1867a 0xa6e57b82298652 0xaa4151801703f9 0xa6c1a8835303da)) (q (w 0x99c00785e50992 0x2a8416e40178992 0x7b456183070772 0xa6e2f2835106a6) (w 0x1b1200bc0a1002d 0x1b6a050c1a70342 0xcfe05086c70366 0xd4c1a882af03d9))) (q (q (w 0x5e00b871e8867 0x94a236c665167d 0x2bda129c3511586 0x7741aa44739516) (w 0x1864024827086ab 0xdf42cf40498f7a 0x2204288449184ba 0x128e1518b0e893b)) (q (w 0xd440c582870ab9 0x1ef419d851786a6 0x1c435c451d8d02 0x7f419d851d0946) (w 0x220424883508a3b 0x13142f2833b0946 0x1314394851d03fa 0xd4c0e8849c8923)))) (q (q (q (w 0x99c248833706a2 0xd440c585568923 0x2194177449d86a6 0x74444f44a38e22) (w 0x15060fc8a8a8a3b 0x8a624882290939 0x124636781bd0d71 0x22bc36281bd0d59)) (q (w 0x8a40cc85548a93 0x2a3428e85488aab 0x99c00782290aaa 0x5e00b871f0992) (w 0x1252114c3630d71 0x1bda24ac6f10c72 0x1cf2236c72908da 0x130439a45559672))) (q (q (w 0x1864236c46d0aaf 0x123c399459f8d02 0x8a437b45db8dc2 0x1a0430c82298e22) (w 0xd459b846e8c07 0x1c4437b873d0d72 0x12437b46038c06 0x1a04310c9fb0c13)) (q (w 0x1ae2311c2870aae 0x11ba317c72907e6 0x1a5c26a84d30996 0x27ec14386090c5e) (w 0x774301862308df 0x155c1a883530332 0xd4c0cc81dd0c06 0x1bfc1898a428997))))))) (q (q (q (q (q (q (w 0x1baa189c7010dea 0x282438c81fd01ca 0x1ca452186130e9e 0x11b62ab855508da) (w 0x11b21ecc81907b1 0xa043ac446d8b3e 0x18e43708733062e 0x289c1898789163e)) (q (w 0x1c4443b86f68c07 0x3c430183e1071a 0xb6c16e81ff09fa 0x16dc2da81fd059e) (w 0x180e51384d10896 0x1b8c33280e503f9 0x182651387110e7a 0x1b6c0fe8af901c9))) (q (q (w 0x19e430487010de2 0x2f42368a270c06 0x10cc0f682a30166 0xd440cc82870996) (w 0x1324133800f06a6 0x163c25b858c81cb 0x1354268837d0982 0x1dec2a2896888db)) (q (w 0x27ec02486af0dfe 0x1ef42f385e504ce 0x3940fc81148997 0x456129829a81cb) (w 0x99c007846f03ba 0xd441a980e50992 0xa6e0ee829a84a7 0x2abc05d813d08c9)))) (q (q (q (w 0x11961a882a503fa 0x1864237c17f0ded 0x1cf42c6c8950ce2 0xb7c1f080f1071a) (w 0x241078acf06ce 0x4fc2da85ad103a 0xe5c22582c5024e 0x144415a846d0f92)) (q (w 0xd4c2f281ed08ca 0x94c260873506a2 0x1324133800f01ca 0xd4c12984c10536) (w 0x3942648267001e 0x774007811484a7 0x131a08ac26706a6 0x454310436788c6))) (q (q (w 0x41a08ac351050e 0xafc09e82dd11a2 0xb5437b413d8176 0xe5c09382d58d72) (w 0x7b409e8a67056a 0xa6c2648267001e 0xd4c1a881150982 0x18642648267001e)) (q (w 0x39607282530d02 0x3940fc868906a1 0x14ec1d740e5839e 0x1c06c856708fa) (w 0x41c207835f0872 0x2bcc2898461098e 0x23442da85b309f2 0xb2c16987f905ba))))) (q (q (q (q (w 0x4562f385e503f6 0x4f639d85551485 0x16441f5855509a5 0x73e2f38729027a) (w 0x73a129c4c907b1 0x98412c83390b3e 0x33c2f941cf81ca 0x5ec32b807300ee)) (q (w 0xa042268775001a 0x1ccc366870f0dc2 0xc4c1da8a4307ee 0x134c1f5836f0b22) (w 0x99c00785e709a2 0x117a067ca270992 0x11a4116838d1036 0x19ac24a8af905e2))) (q (q (w 0x1a0433b86190bfa 0x73c2318a27019e 0x7f419c825904c2 0x3c2f385e5022a) (w 0x39418684c904ce 0x1304129831a819f 0xedc01c86fe822b 0x13e42a186e3022a)) (q (w 0x16d42d98af30896 0x132440c85e70bca 0x41c00382410982 0x1fe416e88d101e2) (w 0x7ec19a82cb05a6 0x3942648267001e 0x42c0ab4039819e 0x1b8c33287590217)))) (q (q (q (w 0x99c00786cf0e22 0x1a9c30786f70992 0x16d414085a30b9a 0xc34268844b0e7a) (w 0xcc371415781ca 0x3c367873d0e22 0x1b6a019c4c904ce 0xcc38086f10b3a)) (q (w 0x19e42fe866b0d42 0x29c0ab86810cee 0x206408a835703da 0x3c0fe833904b2) (w 0x130407284c904ce 0x3945528039019e 0xcc531833e8067 0x3942648267001e))) (q (q (w 0xe615582d08067 0xaa4067c1dd06ad 0x11b41f58038822b 0x2a9a01cc5e709aa) (w 0x3c416f81578442 0x4544fd81f90306 0xc4427a84ca82f7 0x19dc30c87e502f6)) (q (w 0x7dc2f380390d02 0xcc08a80e5064e 0x11f448887288073 0xd3c3a0417b8bca) (w 0x198c0bd872b0d76 0x1bda0bdc37d102e 0x38c0bd86150306 0xb6c0b2815b01e2)))))) (q (q (q (q (q (w 0x88428c835705be 0x16d42db8509044a 0x39419380390896 0xd9c019811513f6) (w 0x120c14040398992 0xe42ab82290e7a 0x3941868327022a 0x2bac1a240398066)) (q (w 0xcc0fb81f90072 0x6f4363403981ca 0x69c35540e38356 0x454071c0e30d5e) (w 0x3c0198039067e 0x2d5a019c4c904ce 0xe60e383531522 0xc9c54740e58066))) (q (q (w 0x3940fc849d06ae 0x7f2072c033038e 0xa9416e81158c1a 0x56e1a983510316) (w 0xc342e685a315e5 0x19e4350815b0e7a 0x1324072881909a2 0x56e0a980330986)) (q (w 0x59639580710d75 0x8b43a686530dd1 0x13e4553417b899e 0x5940bd8ad7039f) (w 0x7fc58c82bd04d6 0xa1c16f82dd0a22 0xd4428b818b03a2 0x179c2f2826706a6)))) (q (q (q (w 0x9c2114c4c50986 0x1d0435d8165051a 0x133c0bd82ec82cb 0x3bc1b4873282f7) (w 0x9ac56b85310b02 0x13e41ab82871632 0x7fc2d9818b0a12 0x17943fc82d314fa)) (q (w 0x132407288190bce 0x94e01984c50986 0xb740b282bd02f5 0xd5c1a0818b03a2) (w 0x96413081ff09f2 0x94c0fe8a5d154e 0x17f440b8229061a 0x1344340867b0f7a))) (q (q (w 0x1324072881904ce 0xcc26184c502b6 0x1c41be84b282cb 0xd4428b81d1050e) (w 0x1a842e6830d06a6 0x19ec33c87bd102e 0x142409e85a30d02 0x22c4394873d0b6a)) (q (w 0x39440c81650896 0x13140ad84c30992 0xe5c56e413d8066 0xad20b2c18b030e) (w 0xd440c381d1072e 0x99c09e8aa506a6 0xd5a09ec15b0066 0x12741a286b702ca))))) (q (q (q (q (w 0x39409e81f903ee 0x6cc36740e58066 0x99c00780390dc6 0xe601980e50992) (w 0x124209ec1390611 0xcc07280390a3a 0x1c7c2648267001e 0xdfc41d4017802e)) (q (w 0x11042e484610a8a 0x143457985b70b46 0x9cc10982008067 0x19b4527403984de) (w 0x4e405d40e58302 0x5cc22380ec82b7 0x16ac230416582da 0x11841b2889882f7))) (q (q (w 0xb3c2d582db07fe 0x14344858aa70b6e 0x25ca0d9c56d15e6 0x6cc2194201867a) (w 0x2bcc2868aa705a6 0x97403281ec8367 0x1961a983510546 0xd42109c57111f5)) (q (w 0x1dac3c7828714c6 0x1cec03d854707e2 0x1cf438887290e72 0x1ec50342298992) (w 0x1daa129c18302fe 0xa0603683fb051a 0x7b202ac1dd00a9 0xd141a983510552)))) (q (q (q (w 0x2c3214dc1f703f2 0x96c0ba42d18906 0x7b4178c33906a2 0xc4e19c83548623) (w 0x33e15480cf0535 0xc4c0ee8a6106a5 0x1aec09986b28537 0xc6e0c1817f00da)) (q (w 0xfc427e83df0e51 0xcc268873b1162 0x21dc3508677071a 0x120c1f586130c22) (w 0x1c4439a80310eb2 0xd42018c4c90e7a 0x23bc15a81ed066a 0x16fc018403383f6))) (q (q (w 0xd2400b88e10ae2 0xc616d81a70212 0x5c34e86a30451 0x1434245433d8692) (w 0x1b82114c2290683 0x1cc42ed8a070c7e 0x1d458f870f0e66 0x178c27b822880eb)) (q (w 0x19944ec433d867a 0xa0435c80550dc6 0x1c4439c81b30e76 0xd3e26482670e7a) (w 0xd5624781290c7d 0x5c018834f0679 0x3c40d381090692 0xd45a889288063)))))))) (q (q (q (q (q (q (q (w 0x1b8c0ee86b90066 0x99c39e8711001a 0x1434019433d8992 0x1c4400686e303ba) (w 0x16cc26482670e7a 0xb1c16582cf06a6 0x42401882bd01b6 0x14345534031834e)) (q (w 0x4521d7c2cb06cf 0xb741d78351054a 0x103c22285ac822b 0xb1c06f80d705e2) (w 0x23bc01981ed03fa 0x112c19e403385ba 0xb2c16783530b6a 0x1b8a06bc2dd057a))) (q (q (w 0xc4c39e8711001a 0x45401980d703fa 0xb7415e84c904ce 0x37e54e8aa681af) (w 0x37c27d834f0451 0x5c16f80d709ee 0x1ec50040d78692 0x42401880d6822b)) (q (w 0x1182018c541034e 0x1fcc2db844106f2 0x84c27b850d15e6 0xc41a480170d46) (w 0x342114c4c90212 0x1ca4068c07b07e2 0xafc55442c78e76 0x2abc561895e85e3)))) (q (q (q (w 0xbc427d8aa6867b 0xb1a1a7c2130bd2 0x260439d43af81e2 0xcf44af82870d72) (w 0x37c16e8add0a12 0x60c0ee87da876b 0x1a04193861906a6 0x120c1db84d10dc6)) (q (w 0x1a742e1873d0e6a 0x5c1da80f1075e 0x8a401881a70692 0xf6619e82da875f) (w 0x265a219c1f915cd 0xebe1d7844783f2 0x1cec35c881713f9 0x257c30a82870e52))) (q (q (w 0xb6c4fd8aaf0306 0x5c133834f07b2 0x112c2db85090692 0x1cd4168873a88bf) (w 0x117c2e1873d0e52 0x112418842d181e2 0xc041e28ad111de 0xb7456e834f067a)) (q (w 0x99c2da82d105be 0x112c1a480170992 0xebc01881a70212 0x1dc2f942d18452) (w 0x5fc0c1812f0262 0x1a9c1fb86190cae 0x151c24185c91172 0x1cf439c87350e76))))) (q (q (q (q (w 0x13f419e87f480ef 0xb7c16e83eb041e 0x151c24180f11172 0x1ce439a873b00ee) (w 0x14242d185c30e7a 0x16dc2da82130d3a 0x15dc1a4801704ce 0xc40d382d100ef)) (q (w 0xebc227844d0896 0xc61d783430452 0xe4408a412f9102 0x1cec39c87290e6a) (w 0x1ef431280388263 0x13541ca86810be2 0x8b403d83f1022a 0x1ce439480f301ea))) (q (q (w 0x69c39d82c70e22 0x19619d80648073 0x16dc2da84fb0479 0x4bc0d382c6822b) (w 0x80435c422981e2 0xedc14386e3080a 0x1ce457b873506a2 0x15dc3ef80f10e22)) (q (w 0xd2400b869d0b72 0xc40d382290a82 0xc44a880388403 0xe60978349002e) (w 0x8b431d82871055 0x1ce439a841306a2 0x1f7c4a8871115ee 0x7fc16e82bd0a82)))) (q (q (q (w 0xe42bb822985be 0xd2400b80310402 0xa1c58f87288073 0x174407881ff06a2) (w 0x16a42f4822914ba 0x69c22585b5022a 0xa8c20286b8822b 0x1cd40fe8351050e)) (q (w 0x16a42e887110e72 0x1f7c34e89510b6a 0x45422585410aee 0x69c1a480170072) (w 0x19456e40398062 0x1324163813101e2 0xd2400b82130b7a 0x2afc0ae88de80cb))) (q (q (w 0x2abc0f6825104ba 0x16dc27d82db07b2 0x16f41a88353116a 0x1f04032844b0652) (w 0x1961a480170992 0xb7416f821d155d 0x4240324115948e 0xc401c812f034e)) (q (w 0x4be2de869c8213 0x42401c8349002e 0x29d431e40318062 0xc601886f68073) (w 0x1b0418b806d00cd 0x1c643a58a090dd6 0x1d7c25b41098e9e 0x1ba435f812900da)))))) (q (q (q (q (q (w 0xd5435641318e2e 0x69e2a389690d66 0x8b403687d1096d 0x4c40d3871b0d86) (w 0xd4c14381e30212 0x2d5a084c88706a2 0xe440f413196b6 0x1d2c0988a090dd6)) (q (w 0xe7201cc74f0e32 0xaf434082dd0c32 0x1ba4247800d09a2 0x80638b874d0262) (w 0x1dc435989d90d59 0x19a0d3c1a7051a 0x1b0c094806d051a 0x19e0d3871b0dda))) (q (q (w 0x6ac27181310d55 0xcfa0d3c19906a6 0x1b42114c1fd066a 0x33c114423d806a) (w 0xd5c12c84c90d56 0x1f4a067c19906a6 0x8a603684b7051a 0x1baa163c25d0569)) (q (w 0xb463a78719001a 0x1aac364823d0db1 0xd441a982af0226 0x16dc55380df05a6) (w 0x1a0211ec50d15e6 0x33c26880d7122a 0x1b4424180350266 0xd601886c90db2)))) (q (q (q (w 0x1b0c359800d0d59 0xaf40ff82d10452 0xc6c07882dd05be 0x206426886810c32) (w 0x132413388ef03b2 0x94c0358762801b 0x3c422b84fd0306 0xb742da85b30c32)) (q (w 0xb2c16987f90d02 0x96440c834509a2 0x78c1a983570262 0x8f401a84c9001a) (w 0x15c42f485bf0062 0x362a08349002e 0x6841a981310dc5 0x150401a800d0332))) (q (q (w 0x5c2b885e90b7e 0xce41a9400d8692 0x14340d9848a806b 0x33e27b82670ad6) (w 0x37c169811306a5 0x143457985b7154e 0x5c26480cf01af 0x1b12067c00d0692)) (q (w 0xa041aa86ab0536 0x1b2436c86d70daa 0x2423b85c48263 0x3ec21685e900ea) (w 0x115c27d84fd01e2 0x83c2da85b305ba 0x1fe416982cb03fe 0xd5c14382a3068a))))) (q (q (q (q (w 0x80401c806703c6 0xd2400b8109061a 0x3406781310736 0xe6c18e85410062) (w 0x150400680cf0262 0x17dc1a8400d8062 0x10141b182870c26 0x1c44099822d0356)) (q (w 0xe639c86b90e6a 0x5f2033c1530019 0x69c078806d07f6 0x132413380330d56) (w 0x25ec0fe40338dae 0x4cc019831303ba 0x16d42df86d10906 0x150436c86c911c2))) (q (q (w 0x342258349002e 0x7c2019c03100ce 0xcc05086c5091e 0xce01886c90db2) (w 0xd4203ac5410735 0x482050c51105a6 0x207401588990ce6 0x16b410784fd0892)) (q (w 0x99c0d380a114ba 0x16dc2a085710062 0x5c047844b0b6a 0xcc03a84c90692) (w 0x2d7a015c00d00ce 0x78c1ab835304b2 0x112c2da802b019f 0xae006803300ea)))) (q (q (q (w 0x1ae439e82810e21 0x112c2db87ef0e72 0xe6c067802b001a 0xc445a85b50262) (w 0xac033800d0896 0xdcc2db400d8dee 0xc601886ce8057 0x2c2019c28d1301)) (q (w 0x1f7c01cc03903c6 0x19e1a4801712a2 0xd442ef81e3058d 0x2bdc047876506a6) (w 0x5c4a885410072 0x19c2f182670692 0x1bdc00680311102 0x142414380ee801b))) (q (q (w 0x123c56e80df12be 0x1cf439d853d0e52 0xe600688a50dc6 0x19e1da80f1076d) (w 0x19ac03b843108cd 0x172445c869f06de 0x16dc2da85090b46 0x151c09580670896)) (q (w 0x1cf439d87390e6a 0x15dc2e188b71032 0x132437180390d3a 0x34452821309ee) (w 0xc406b8349002e 0xe635b81fc8063 0xd5c033c323064a 0xc40cc807586a6))))))) (q (q (q (q (q (q (w 0x8942804031801a 0x5743e740778412 0xad4163825111be 0xd4c0f68a471102) (w 0x1a74032408f8652 0x6642de8349002e 0x34018832906a6 0x1324133808f0556)) (q (w 0x1960068031148e 0x237c3e784811669 0xb1c1be89fb04a2 0x99c351869d056a) (w 0x291c2de8349002e 0xc419483530332 0xdb408a408f801a 0x7dc067c32906a6))) (q (q (w 0x291c0478065044a 0xbc2032c031001a 0xaa40fe808f8426 0x99c52380650546) (w 0x342de8349002e 0x1fca006c6f70062 0xdfc1bc883b0a5a 0x23cc579844108c2)) (q (w 0x1cf42ce87348063 0x1a8a032c7110dc6 0x13241a480170062 0x3ee22084608063) (w 0x4264798af30a1e 0x2432018c4c90062 0xc5c14685850942 0x1d343a586bf0dd2)))) (q (q (q (w 0x1d2c35f83fb0e2e 0xfac1f3837c822b 0x4c634882408243 0x2a441ab8a8f11dd) (w 0xc40068267038e 0x19ac350806482a7 0x1a0433b86790bfa 0x196264881909a2)) (q (w 0x62416e82bd0945 0x17f43cc84d30242 0xc5c2e686a70d4a 0x13f437187110a92) (w 0x16d42d180a114ba 0x194225873d1162 0x15240068349002e 0x99c018854111de))) (q (q (w 0x16fc0a984c91032 0xd2400b85710bd2 0x2a9c05085b280cb 0x1ab401986ea8243) (w 0x17342cd8b8682fb 0x17f440b86a1022a 0x1344340867b0cf2 0x1d3a08ac48f062e)) (q (w 0x1c620d3c6c30066 0x69c08a86b30066 0xfec35c411582fa 0x1a943cc84d302fb) (w 0x1b8c24783170b9a 0x168c388873d0e76 0x142408a844b0b6a 0x1942a482670242))))) (q (q (q (q (w 0x22018c03102a6 0x1fc0a34065959e 0x2410789ee822b 0x54e03f8978828f) (w 0x220d9c10511d5 0x74453f81b310a6 0xd2400b800d0062 0x4540a9899283b3)) (q (w 0x17a41af80090ace 0x144c27c84fb08c2 0x1fe416985b50b66 0xa8c15783450262) (w 0x1ee40d9835306ae 0x3401881d903a2 0x99c2648349002e 0x10c3dc80648063))) (q (q (w 0x3fc0c8819500cb 0xd2400b8031039a 0xdd42f54031801a 0x3141c1802c82a7) (w 0x84c08441d9817e 0x7c604981968213 0xec2100c56911f5 0x89c1c44229877e)) (q (w 0x9061318b16847b 0x2272129c2670e05 0x4fc06a42818ad6 0x15602a800081ab) (w 0x26d214dc4bf16f9 0x70c5ac42a9897a 0x4b62f3812c8387 0x452168c1c510a5)))) (q (q (q (w 0x6c00241158986 0x6e06d8a32800b 0x161a188c5790efd 0x220421943138bce) (w 0xc760eb8b4c8637 0x278219ac77109e9 0x2b24184433d8b82 0xd0e0d083b6867f)) (q (w 0xf5a06bc0d70211 0xd7420f410987e6 0x5c06b8030868b 0x216a06bc4c90692) (w 0x1f121aac95f04a2 0x17a41aa8447069e 0x99c1a480170062 0x10ec1af8926869f))) (q (q (w 0x51a1b1c823085a 0xd3c1b6c143028a 0x1afa1a7c00d0062 0xcc2c0836f8a8e) (w 0x69c33d88170e76 0xfec1b741a789a2 0xdce2c2858106df 0x1a84269836f0b91)) (q (w 0xdcc34a868f0f32 0x1cf439d85b50b46 0x7440cc81a70896 0x170c40c80d70b82) (w 0x132400681c70062 0x257c5518350834f 0x22dc0d3828706df 0x14242e084f70bc6)))))) (q (q (q (q (q (w 0xd3c06b80310242 0x69e133800d03a2 0x99c09089c506ad 0xe206bc1a701ae) (w 0x6141a983570646 0xc60d3803101ae 0x13443e847f0829 0x11841ad89ef047e)) (q (w 0x16cc2db88390b4e 0x7f4162821d044a 0xca43e7830706aa 0x220452381cd038e) (w 0x14441b685bd0bd2 0x13241338a471102 0x7440188349002e 0x95c0fe4039801a))) (q (q (w 0x69e1fd8a8881af 0xc4194803906a5 0x1c644b486b28073 0xf5c28f826c838f) (w 0x118449a870f00e2 0x1f942d985b70b4e 0x1a0433b85090f7a 0x71c25b83fb0066)) (q (w 0x132438b87190d66 0x1ef4582826a8067 0x71e1be84d50d02 0x9b61f3881307d1) (w 0x16cc2db85a708c1 0x13540d3876e869f 0x9c4318879909a2 0xd3c27e826d00d6)))) (q (q (q (w 0x71c49a85770fbe 0x2a3426480330dc6 0x220427b81cd03a2 0xd441438a5d03fe) (w 0xe42a081fd0676 0xc40068349002e 0x1a340be85848067 0x1ce4116826b0eb6)) (q (w 0x1c4439d88b10a12 0xcec1a882870066 0x74452e81ff03fa 0xc401c85411102) (w 0x14441a84033801a 0x2544019417d866e 0x5c13381d102fa 0xc4440800d0692))) (q (q (w 0x5f65248a5c8067 0xe42c481990065 0x94412140338062 0x69e01987368073) (w 0x1afa0e3c5c30d39 0x8b61168531051a 0x1ab2136c7b9028d 0x224436343378346)) (q (w 0xd3e0cd888e8693 0xcde1a4819b066d 0xdb62768455123d 0x221b9c2d315e5) (w 0xc443824375858a 0x282446786c086f3 0x6640ea81e90dfe 0xe262ba89248707))))) (q (q (q (q (w 0x4a618b812905dd 0x4ce1be81331119 0xd2436d81af0d5d 0x7841c14337866e) (w 0x41c06c8a6c8693 0x9d4182438385ba 0x18721cacaaf05b6 0x83416d8311057e)) (q (w 0x4440aa86f2873b 0x6f60de86b482ab 0xe620e5c1cb0f8d 0xebe2de83090662) (w 0xe661d782350731 0xc1c115830d0c55 0xdd4183430b8616 0x6f60de86ca875f))) (q (q (w 0x75e07381d70235 0x1b6a1d8c4070de5 0xec61d881b9035a 0xed62de8333075d) (w 0x25aa1dbc44902e9 0x1c46243d9809a 0x5241d7804d809a 0x26741d744058b86)) (q (w 0x104e1d588c4880f 0x170c1d7804d0611 0x170c0038412809b 0x7040df86aa8827) (w 0x1c0a688c4882b 0xd7c1e0891c883f 0xdfe1bf84208863 0xe861d0814d08f5)))) (q (q (q (w 0x10863b6828b0f0d 0x1602219c09312e9 0x27d41a8443b8516 0x115e1158ac088ab) (w 0x20a21d3c3a7083d 0xc84421445f851e 0x1b8c39c873b0e7a 0x117e190845e88cb)) (q (w 0x1bea233c1451095 0x38e07186d315fa 0x1b7c365819b0de5 0x11de0d286c488db) (w 0x11f63c081c90f41 0x105436981bb0d79 0x210c3d58a4e882b 0x125642f86fe8917))) (q (q (w 0x1bea23bc19f08ed 0xec439186e7033e 0x12761ad896c8763 0x6f620a81bd0e45) (w 0x11dc36381b10db5 0xb84399446d88da 0x11de3d28b1285c3 0xeea250c3f31185)) (q (w 0x210a102c579040a 0x6ac25043bb88ee 0x1b7c2f6872488ef 0x105c0e984f08943) (w 0x128625087208947 0xa12259caef1589 0xb1416b80090032 0x132600c8ad2896f))))))))) (q (q (q (q (q (q (q (q (w 0x132e2f38ad50c2d 0x16d2267c5e71651 0xf2427544df89be 0xc8c3ee801a8793) (w 0xb6c103810703fa 0x277c18d8aaf05ba 0x106620c86b889c7 0x195a27ac06f0305)) (q (w 0xde2226c44d089e 0x113e1a58b13050e 0x16d227ac0f109e9 0x2b1c510451794ae) (w 0x1ffc26484b7008e 0xb6c52e825104ba 0x8342bc88250622 0x19e19480668a33))) (q (q (w 0x7fc30c84f505bd 0x1ec4fe86330d2e 0x20f4032878289eb 0x140a032c4bf03aa) (w 0x147628a88b510d2 0x12e453c84110935 0x126e40884f08823 0x2afa25cc0f30be5)) (q (w 0x28c40c1451f8282 0x141c29c84f68a63 0x1c083453987c2 0x854124453b8006) (w 0x9bc06680370022 0x1ef40c1818104e2 0x2212008c2c90c32 0x29cc12e80378ad6)))) (q (q (q (w 0xd34008834a819b 0x1ef42ae40118c96 0x5142e089a2842b 0x165403085648493) (w 0x1e041c383850192 0xa6c23e8569095a 0x1e02030c8d90836 0x3b21c3c4ed0946)) (q (w 0x5cc22182cd022e 0xc24183803f02ea 0x13ca23ec13f000e 0x2c4a251c1e508b6) (w 0x7340c844ad8642 0x121414587a6839b 0x9dc13a85388a7b 0x9de19f8ac084eb))) (q (q (w 0x104a19fc1c91409 0x25400444138986 0x150626481068a73 0x8e4119883503f9) (w 0x107e2e1841e8467 0x150e422865f07ad 0x3322a4c2090a39 0x5c39144098812)) (q (w 0xf842b98228802f 0x7f2114c4e707ce 0x47a2aac001128e 0xffc539411f8b42) (w 0x38624b80e08aaf 0x198c27583eb07ad 0x60407286150902 0x5141cc455d8722))))) (q (q (q (q (w 0x15bc14a88e88acf 0x80e1018312852b 0x86010837709fd 0xc4e252802901a5) (w 0x1ca2147c28f0b05 0x78401a4377897a 0x13fe2f28a1c806b 0x15a626b893d0949)) (q (w 0x21ba2c3c84d1279 0x17942c4c5df0abe 0xe541a8458f8662 0xc8c55885e51572) (w 0x166e0f089b6872b 0x7f4193821d13e9 0x78401a835706a6 0x6d45b186f6806b))) (q (q (w 0x13dc5104327833e 0x150e1c885428b3f 0x17042de87390e7a 0x205c4e487388b73) (w 0x1a6c30a838d0722 0x1c7c00081a90302 0x10ac0a945c987ea 0x27f40288053090e)) (q (w 0x2a4055846908d6 0x1f9430387e90d1a 0xe441eb86670cc2 0x25c10587690e72) (w 0x51437180090016 0x42c581390286 0x1cec1fa81270e3e 0x2c2e486f68017)))) (q (q (q (w 0x1c144d581270e76 0x17bc30f823104de 0xc34164824d0432 0xd2c1a680a90156) (w 0x1c7c32587bd0c0e 0xfd42dc857d05d2 0xe4439c83930002 0x15c256854c8017)) (q (w 0x7d430d86010d16 0x146127834d0592 0x2a2029c45704dd 0xd34302821b00a2) (w 0x18c43ad86430696 0x15143ec870500a6 0x2c34b89fd0b06 0x41fa85b90e3e))) (q (q (w 0x1ce41c9838f071a 0x12fc5c2400b8722 0x1b8c36787370272 0x6d40dd81c10dee) (w 0x438f800b0352 0x1464aa85b68017 0x15e410805385be 0x27f404bc50903fe)) (q (w 0x1f943de868d04e2 0xf4c1fa83d70cce 0x154c27b80208153 0x292c066850d1376) (w 0x2aea055c73b0ad6 0x8c0634143874a 0x5c41614087810e 0xa8409b80870012)))))) (q (q (q (q (q (w 0x7f401381d682a7 0x54c14a8a6d0012 0xa840438171026e 0x2d3c07c86f6826f) (w 0x2c9c38f81370bca 0x21b400441378332 0x67c39b86f7100e 0x1c7c09b86e30372)) (q (w 0xa84043856f164e 0xbec0c940878332 0x1cdc37b89a9097e 0x6640dc819f064e) (w 0xf3c11d8564826f 0x9c11080c9142e 0x1b8c195833303fa 0x9841ab871f026e))) (q (q (w 0x164c2c88199010e 0x2043c56f0542 0xa841ab413786ae 0xa0c4d0818e82a7) (w 0x4e404588070386 0x6e40d686e30dee 0x106c39b81530e3e 0x15bc0cc8137010e)) (q (w 0x2a6c37b40878542 0x6c40d287370dc6 0xd5c38f4153837e 0x1b3c150819902a6) (w 0x6641508137010e 0x6644848000810f 0x75e0cc890882a7 0x12fc14d80610935)))) (q (q (q (w 0x1cdc37186f70836 0x6640df81b1034a 0xc72030c1d70e3e 0x72c00441f5897e) (w 0x7d40078a0305a2 0x280c23380088397 0x1cdc37b84bf10da 0x54c0dc819f03eb)) (q (w 0x7f2105c1d70e3e 0x3140138045134e 0x128a10cc0590192 0x31c1e780290f02) (w 0x9e410c40c5818a 0x17940e58171014a 0x86e00780c5097a 0x32409183cf08b5))) (q (q (w 0x31410d80230032 0x179c007841b0b22 0x1b8c0e586f7169e 0x66403086cf0416) (w 0x75c38f8153010e 0x5dc26b811c80c3 0x2be01180af0032 0x316031845b14e1)) (q (w 0xcac01180af0182 0x2dc06240af81d2 0x3a4057817102da 0x12fc37b81a50d9e) (w 0xcac0eb871f0332 0x106c0a98061148a 0x1860cc841b16e6 0x6b436781cb0ded))))) (q (q (q (q (w 0x21c0308737037e 0x1860eb871f02a6 0x1b8c0d8820b0d9d 0x1860eb871f00c2) (w 0x1cdc043c7f10d9d 0x2be37181a10336 0xcc382829d026d 0x45420840b78332)) (q (w 0x24169884b007a 0x6cc1a987b90f62 0x2dc39b84bf0fe2 0x15405880af0dee) (w 0x66451a80558332 0x2bc44f81fc815f 0x1560cc8055030a 0x6e40cf81f50d9d))) (q (q (w 0x15438f80010362 0x23644268386815f 0x2bc3718199097e 0x5b4056811c8163) (w 0x9c09240ad94da 0x664056832b03fa 0x2bc37180550002 0x135c044845a804f)) (q (w 0x179401380a4815b 0x1b3c00480e707f2 0x2bc3718199034a 0x438f86f7169e) (w 0x12ac044402780aa 0x136414981188113 0x5b40b7832b0f02 0xa4536811c814b)))) (q (q (q (w 0x49205bc78102d6 0x2dc05cc4a30172 0x2b400085e5014a 0x240738089169e) (w 0x2c437b81a50d9e 0x2bc37180550e3e 0x22405c40a58332 0x6c08e408981ce)) (q (w 0x2243c0816b0052 0x39c056800107f2 0x1b8c0d286cf0012 0x2d3c0528199015e) (w 0x15438f80b10dee 0x5bc26c8b248113 0x2b401380a50112 0x66400480e707f2))) (q (q (w 0x18405786e30002 0x6943678b4f097a 0x15438f80b10dee 0x1e040148124804f) (w 0x1b3c0cc80ad02de 0x2bc3718059034a 0x1c7c05886f7169e 0x5a4065402980aa)) (q (w 0x88c06080450612 0x3a451d81fd0432 0x16406a802901d6 0x1b8c0008199004e) (w 0x69436785e5015e 0x1c7c05886f7169e 0x2b3c060402780aa 0x1b3c0758a3b0046))))))) (q (q (q (q (q (q (w 0x1c7c05886f7034a 0x66405786e300aa 0x59c2514029804e 0x3ac51d802900c6) (w 0x69436780af0dc6 0x15438f80b10dee 0x2b4080811c8053 0x1b3c01380230052)) (q (w 0x2c437b8b4f034a 0x1b8c02a871f0332 0x13740924027815e 0x1b3c0118b4f0332) (w 0x1c7c09c86f7034a 0x2bc371802702e2 0x46a014c0550002 0x128c03180c10032))) (q (q (w 0x1b3c01181990052 0x1c7c09c86f7034a 0x2bc371802702e2 0x302014c0550002) (w 0x13640b1811d0032 0x2d3c0cc80291646 0x1bdc0d286cf0046 0x9c0b8871f0272)) (q (w 0x15400080af0dc6 0x58451d80ca8047 0x694367802301d6 0x66401381390dee) (w 0x1b8c02a871f0002 0xcac1194023815e 0x70c07e800914da 0x22c2f285e7031e)))) (q (q (q (w 0x1bdc0e5813901f2 0x1cdc0df81ad0d9e 0x1c7c05786e30046 0x8e0cc80550002) (w 0x1bdc0cc81c30c4d 0x1b8c5ae800f0356 0x1ae40e0871f036e 0x9e01187370922)) (q (w 0x9c00480431709 0x1bdc5ae800f0cb2 0x1c7c0db86e30356 0x1cdc24886b90382) (w 0x221a013c1990046 0x65400987cb02be 0x3c01380fd039a 0x1c7c37186f716ba))) (q (q (w 0x7040db84910356 0x8c35c81990e6e 0x4e43dd8000804f 0x3f40ca81910026) (w 0x9a014c0270332 0x79c1cd405588ba 0x1bdc0d4871f00aa 0x9c01186b90052)) (q (w 0x221c4518a628053 0x12fc37b81a90e3e 0x9c01186b90052 0x65400987ba8053) (w 0x1c7c37b84bf01fa 0xa437181b5033a 0x9c01186b90332 0x4e458889b08027))))) (q (q (q (q (w 0xd4c38f4029897e 0x4c36781990376 0x65400280230d72 0x1bdc25f802913ce) (w 0x1b3c0d781a30dc6 0x1ae40cc80030026 0x2dca002c0270046 0x10c01d8093026a)) (q (w 0x1b8c53f800913f2 0x1ae43dd86cf035e 0x1a4c00280270046 0x6641ab82250446) (w 0x1b3c02a81e68027 0x1ae400986f70346 0x21a009c0270046 0x4c53186e3035e))) (q (q (w 0xd4c01380230d72 0x2d6c01a40138332 0x6740d186e30d9e 0x1ae400984bf0dee) (w 0xdb2009c0270046 0x234a014ca650f02 0xd625f8b23021e 0x126439a800b0151)) (q (w 0xa439d803509da 0x24c38287290512 0x162c0c8800900d6 0x5c425f87c71362) (w 0x6a436786e30dee 0x438f81bb036a 0x1ae401380050026 0x177a002c1990046)))) (q (q (q (w 0xe4423b40138b7a 0xa619783b2804f 0x2cba01ac00f08c1 0x3a02ac377097e) (w 0xfc426a4061897e 0x169c1898a2880c7 0x21e0f289190b6a 0x13ac2ee85a70805)) (q (w 0x1cf424784648113 0x19d4182408b8dc6 0x8b433740a5860e 0xe2a054c27104e6) (w 0x2b627384a509ca 0xaea057c4591279 0x8e452d82850102 0xa1402184b68103))) (q (q (w 0x255410240b185ae 0x44439140b7916a 0x316145826a8173 0x23ca064c7af0251) (w 0x15442ab40cb9062 0x3a63218b1281cf 0x90a075c3bd0785 0x3e6184803912be)) (q (w 0x284a07ec3330279 0x1b43c44111847e 0x4665a28106822b 0x22b438280310e6d) (w 0x27402187cf020e 0x2ac419282511586 0xb1445a81fd12be 0x23ba018c019057e)))))) (q (q (q (q (q (w 0x2ac44ef8ac315c6 0xafc16281fd12be 0x41a018c0310032 0x7dc2238515019e) (w 0xc600c82c50062 0x202021c095016d 0x2542bc83670a32 0xc416b82bf0086)) (q (w 0x14640fe40438122 0xe0401a4081857e 0x17a417f8284806b 0x75417b8352819f) (w 0x1dc214411b87aa 0x1da409684c909ee 0xdd456782d7057e 0x57400940778bce))) (q (q (w 0x291c47782c703da 0x4761988881072e 0x7c16b83851041 0x163a091c93d06ea) (w 0x2082094c9450a46 0x129409481fd0a2a 0x4b600f82d7057e 0x1cea09ac2bf132d)) (q (w 0x4f634b81378b02 0x94c09e861905a9 0x90413c80c3024e 0xd7c1d68ac10a8a) (w 0x66426f84e115a2 0xd9c55385090bca 0x5409a81fd046e 0x48c09684bb159e)))) (q (q (q (w 0xdd40828705057e 0x1aba0a9c4bd00ee 0x60a0aec6ff13fa 0x1ae20afc6f7000a) (w 0x185440b87ef13fa 0x142412989fb02be 0x29ec1318ac082bf 0x57c0a980c7017e)) (q (w 0x7f411b836706ee 0x1c145678015026a 0x1dc091812d154e 0x179425e84bb057e) (w 0x31e0788375020a 0xeb402581df01d5 0x57c063845104b2 0x7f411b836706ee))) (q (q (w 0x4140788705026a 0x179c2f28015159e 0x4b455384bb097a 0xafc1ba80770246) (w 0x54e28a81fc818f 0x1d40f0814f072e 0x12ec08282c5018e 0xdd4091812d154e)) (q (w 0x7c16b89c1057e 0xd5a063c5e706ea 0x69405c412d9586 0x4b40aa86d30df6) (w 0x53a05cc19901c6 0x25142668765095e 0x5561e2840e825b 0x2afc371812b0ded))))) (q (q (q (q (w 0x1844237415f824e 0xf841c6858c82c3 0x58433b84d307d6 0x1cdc39e848302be) (w 0x2b3c07884c70e6a 0x40405c85e5003e 0x14943f7415f820a 0x130428f87370dee)) (q (w 0x8dc382812d02be 0x208428a84f703fa 0x48c06380b90a0e 0xb142f285e700ee) (w 0x41416b80f1057e 0x1de1ba801f0202 0x58434f808b0e3d 0x15c41b181270282))) (q (q (w 0x16d2045c5c30aee 0x31e559842d0872 0x2e407880330115 0x4041628ab5020a) (w 0x170c351807706ea 0x170c351408b80ee 0x20e429485d88247 0x11fa096c47908f6)) (q (w 0x175c21683090a66 0x170c0968acb081e 0x174c2388ac0825b 0xbac5764141881e) (w 0xbdc17e81410026 0x4a096c5c3025a 0x1d9417b886f0862 0x140c2bb851306c6)))) (q (q (q (w 0x48c09684f70b86 0xb5c1628ab50116 0xdd403b801f0202 0x48e14588448117) (w 0x2ad2045c08b0e6d 0x22c38280770af2 0x4b647d89c08117 0x14242c2828b0e3d)) (q (w 0x50626a88b10e76 0x1ce433183911415 0x1ec21e86150fde 0x15c439a86f70e52) (w 0x2e409688210aee 0x7c03b808b0202 0x3c416b8375020a 0x15e4067408b8e6e))) (q (q (w 0x2b3c16b808b0e0a 0x9f2045c07706ea 0x2ba2067c61d15be 0x57e15f895f148e) (w 0x2b20b1c1a70e09 0x14ac21485df044a 0x16f43e087cf01f2 0x9742948562815b)) (q (w 0x3e62ef84750782 0x1b6436188dd0e65 0xda409e41678e9e 0x59c39d86b90d36) (w 0xe3437b817f0c32 0x144c093884708ea 0x7f41aa87e30426 0x2a9c06386b70a12)))))))) (q (q (q (q (q (q (w 0x40408284e301e2 0xa1c1ba82c5057e 0x19c1a981991586 0x1dc55a85c302be) (w 0x20e407c41678116 0x2ad40b38867092e 0x138c03b82c50b86 0xdd408081050116)) (q (w 0x270207cc15f00ce 0x1adc0fe83551246 0x78407c814f015a 0x33c0af806706a6) (w 0x41416b82bf058a 0xdd400f8015159e 0x26a00ac08b00ee 0x19e3c088d903be))) (q (q (w 0x1b8c3f784ad0e79 0x11b40b086430e3e 0xadc184812700ce 0x141c3ff85e30e0a) (w 0x7f421482590a26 0x2b3c16b80f1044a 0x5403b801f0202 0x2a9c27b8375020a)) (q (w 0x1ce204dc2bf0116 0x10f439440ad8a8e 0xc442bb8705169e 0x3e634b86190e3e) (w 0xde2056c0ad0b01 0x2b40a7c71f0516 0x95412140ad81f2 0x2b439e40f98186)))) (q (q (q (w 0x5403b80f10e76 0x26c15f8aa70a12 0x4b41ba81050dee 0xdd403b801f05ae) (w 0x1ecc1fe898c8137 0x4b619889f2815b 0x144c0fe84a510de 0x59e2de88210a2a)) (q (w 0x4b625485bd0259 0xb5c15f81670135 0x84c1ba808b003e 0xab40f5409b80ee) (w 0x16bc0fe83330b2a 0x24ac096898d0bbe 0x213432684a50ab2 0x16f43f585e908b2))) (q (q (w 0x22c00a809b06ce 0xdd4082810100ee 0x15ac4734015857e 0x22e16b84f700ef) (w 0x153c56083a30195 0x542de808b047e 0x26e49c81068117 0x4061e283b715a1)) (q (w 0x22e15f808b06cd 0x59e197805f0201 0x20520b4c4c3105d 0x200a0b5c3e709d2) (w 0x117a0b7c0930af6 0x1b8c35c87350912 0x1fbc39c871f0e7a 0x16d41e284eb07d6))))) (q (q (q (q (w 0x5dc1fe89f682ef 0x13144d8811b1096 0x22dc2b381450126 0xb5c27b85770a02) (w 0xc841dd411b802a 0x1c7c39e86e302ef 0x1c140c2c7ef0e72 0x63e15b82d11032)) (q (w 0xe7c2b0826502c6 0x13140c981990082 0x10611a81450126 0x17c02d895f03e5) (w 0x63c061419584b6 0x8f40c9819903e6 0x102061c1450006 0x6540278567065e))) (q (q (w 0x24c0a284c50326 0xc94020418f846a 0x13c1ed818f0186 0x7f411a811b032a) (w 0x141c28088b70ace 0x24c0c9816f0aee 0x22c16b82bf098a 0x13dc00a814501fe)) (q (w 0x7f41aa8a208083 0x51400182d7057e 0x540018549002a 0x179c510409389ee) (w 0x612061c4f70006 0x1c1440c811b800a 0x7f4553823502a2 0x167c2f1851d0ace)))) (q (q (q (w 0x10404984f70006 0x5be15f82d7002a 0xa6455380fd03e5 0x101c12c81fd044a) (w 0x1f0c142827d0bc6 0x30c0b782390122 0xc16b82bf0126 0x10400a814501fe)) (q (w 0x9f411280808123 0x1c1400a82d70472 0x1f941eb806b00e2 0xe445a983f50d1a) (w 0x1c7c39487350d72 0x15c28487390e76 0x104048884b0126 0x540a2808b05ae))) (q (q (w 0x205c3cc81408083 0x1314323864906fa 0x18d447d8b130e6e 0x4441868571000a) (w 0x2d940a040578b82 0x84c40b8799098a 0x1cdc58986470c92 0x1c1402b884b000a)) (q (w 0x1704088830d028a 0x2ba202bc73b0e3e 0x190402b89230f9e 0xb5c15f8041047e) (w 0x10600a81450116 0x144c0b4884702a9 0x14742b38aa7018e 0xc16b82bf058a)))))) (q (q (w 0x51420984f701fe 0x1042e184c3074e 0x16f455e4041802a 0x1c1400a82d70c2e) (w 0x8e402187fe80af 0x1c1402b8043802a 0xbdc05b839880af 0x1c14021801500ae)) (w 0xaf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1573050),(2,33),(5,475403130597653385856057221134),(6,106113476075567),(7,123160269013145),(8,130868618266211813188427790),(9,1139540462862303419),(10,102816350920842),(11,1008928924962914351),(13,6936818040514165268627),(16,1071984269831315662),(17,1187873),(18,12483666086),(19,32342344757422828875407377),(20,103916399558813),(21,1855601801316401200),(24,7121285483999100330127),(25,12952805423),(26,4523514671671820280497580052463750),(27,16174940336),(28,1053939631262097546),(32,102816350986391),(33,1135009922448482455),(36,15975096566455256473614),(37,619035913590084008211354206364),(38,8191340760412078686342),(40,127557174878359),(41,127557174878374),(42,123710023786511),(43,927844339589242926),(48,122607224742041),(49,12987016787981637378080),(50,123708011438230),(51,1013431975372103825),(58,138551418642592),(59,16175087782),(60,132506923630817),(62,16175161569),(67,9335065929970917515409),(68,626473226044163086669726736572),(69,132503701971095),(70,9298244511517264707756),(71,9224371942087474978990),(75,13825286183),(77,8006805749185482211462),(80,9039985566143269421200),(81,139101174235281),(82,75566497648920365718945964),(84,747788327911460538984306098190),(85,96768634265712),(86,1139534415682724000),(87,1843401),(88,71937986155594555243847831),(92,8264983616569092538401),(93,1004405533388808346),(98,11142342363015744405542),(100,10588994080701652656157),(101,139104396075212),(102,16174940333),(103,58337570689435776014663822),(104,279803768576604364068803043350),(105,65289816489413132611166344),(106,1004405532851937419),(107,130304208887976),(111,16913334422),(112,5132068670473977789604608184271052),(113,1008893188151312417),(114,264946977058585738679398121486),(115,1085496717041328333),(116,15200626059232718217248),(117,7564079388915934544008),(119,34155991763780352463994912),(123,76472675437228434505547921),(124,4746598883509989897574609851596936),(125,1103505068572344472),(128,623995833443101097848047091852),(132,12322861933837510909966),(133,5760432135305116150217077826986007),(136,9224430486133851545739),(138,14508844000472858901004305),(140,9003024504757972779142),(141,76170960761392410839973935),(142,344402978231326945662565383781655336124560),(143,74054676251068184176828566),(144,9298240004616485191824),(145,111225787599529898595065903),(148,9335056924973639098541),(150,1139534414541709485),(151,139103120777403),(152,67102245961128243788775583),(153,39881018406481879554240489490697412630),(154,138551015923881),(155,1657456611516284976),(157,1139533315029967005),(158,1945686987667996720),(161,9224430503177825673370),(163,10671505546),(164,986391685037899935),(165,120409073868934),(167,105564928352305),(168,9224214303454858027147),(169,15637840044),(171,138550546079911),(172,14496989356),(173,1004405533388824733),(174,911196410293036462894704099358),(175,106115422904496),(176,1860073509670305814),(177,15033966766),(178,465519862336850895076083253388),(179,623995833406171577605074141323),(181,4868367631438490550652086755917966),(184,102814874558598),(187,309519165923766780675810918429),(189,9039913521744646152344),(190,102266662428844),(194,623992510557326629601066475552),(211,15033966639),(222,1008911879848984609),(227,122060489220283),(231,138553700286631),(236,435805674616520401644369838214),(248,8191286701271417012363),(256,132506923548859),(257,122607359090857),(259,102815881289863),(264,139100906021032),(265,15772401851),(266,1950141105245118478),(271,109962371203209),(276,557140121215802970188746547342),(278,594281947880267333963476230187),(286,128103306305670),(290,71939720181062681064751242),(292,1058448728715944075),(297,1080969473349263407),(308,9335137991417474277549),(310,122056529404042),(314,71938761044959085465034923),(315,5071186779644006515496154536591516),(320,16175087785),(327,13577312604387119996945),(339,8670987650767372263578),(340,1013430876330533009),(345,1013431976714248337),(347,1080969475564880016),(348,1769577),(352,12148064403),(355,8855504605810728960144),(362,10552249258070979641370),(364,932341341543014539),(368,9298086840439994327101),(370,14905261976872668200985),(371,5111761499046524597998774187843616),(376,9224425985283003424942),(389,5071065444290491200995693122813966),(391,552187755378176438376726691979),(392,1441967),(394,14497161385),(397,16174817449),(410,594267439737468380210417491995),(411,711654513233231905),(414,623994324130717185555184304282),(415,8302034735101583270038),(416,132507124908238),(417,3579078226246335963158),(418,1008923428546789520),(419,16174784685),(420,708174246322318525155548987471),(423,10551803339584254976022),(428,626465065573366618506594238632),(436,8855491110951476633678),(439,106115422879912),(441,16174784693),(442,102816350814342),(443,15101321294),(446,1080977169931051089),(447,1080978823360118928),(448,8302012201159990853766),(449,619026846056096045539689431174),(452,129207516225711),(458,1004408832326541487),(459,1004408832326475930),(460,1139513521337483403),(462,12953542831),(464,75566055071195378763653259),(467,9224371956382468366475),(468,76473229064756467697295516),(471,9224218816399394553990),(472,1008911880251736097),(474,9334894760749350076550),(476,1004406083547447435),(477,309519165923766780676683456544),(482,1135041811104358579),(484,1013431976446263485),(492,8781650092566125043851),(496,936862535504150670),(497,1085495067438088337),(510,123709622460623),(511,132505379938511),(512,1139544862318485727),(513,123709286916303),(514,67103463509295748934221958),(515,9224218816400803971206),(516,132506252337325),(519,134155452784792),(522,1008889889078911009),(524,86871082655759),(527,999919527357014155),(528,34154552733070276633559054),(529,1080987069898670224),(530,70730388542092227409985708),(532,98967926169768),(537,71939757236698559762653323),(538,138554639868083),(539,10551803340134145040398),(541,13577312604388730609711),(542,10551893420373096783894),(550,1837521980254421017),(551,1441214007528095776),(552,9224444022772263690413),(554,106115355771046),(566,864778000343957537),(569,1139516821281915060),(574,75565981270691241404899467),(581,309519165923766794971609792538),(582,869298644012236945),(585,911196411325873973292039536657),(586,8855491084563197567006),(590,1008927827197239452),(592,38884340917418511933696502232697266190),(594,139103322218696),(598,96718677764131256539545629),(599,139103053611165),(601,102816082657430),(602,1135030266232520860),(604,15089576277628300640262),(612,1071952929991352455),(613,8228090126223656927371),(614,9335110969817562456218),(615,1004405533053411487),(623,134155519910049),(634,2292169800922241311058070801211409),(639,1004405533187612826),(645,197919140020263),(647,1135039612953764041),(648,1080963428250927248),(651,14496997542),(656,1842040971433844776),(657,9335137991417541386413),(659,279807093454708262015361998880),(664,14508844018487257410486286),(668,932341339932188806),(669,86871620378763),(670,2292152473086569437636120713363485),(672,71937543393195042511446162),(673,309519165923762285324668370958),(676,124258639749254),(682,1139531664890101928),(686,37389040611205208690875883326982537230),(691,1139513521337524363),(692,139103322235101),(703,8228090128972100378763),(707,15101165769),(708,626473226597619452075467833517),(716,279805884528888647386187292704),(717,123708011618461),(718,114860719424487787185266717),(720,134702188167317),(728,9298239962829606625341),(733,8855419025868774957083),(743,279803768724178326555694850080),(746,11179429502647598833678),(762,472917547118133292),(764,3023169),(765,3514655),(766,3547451),(767,16443482301),(773,3416349),(774,16174719155),(776,3383583),(779,8228094636420488282251),(782,106114953126063),(788,164382626119752),(793,34155991687194967395319822),(794,137454927224991),(795,47754340973899003872854030),(800,1058442130840871051),(805,3547457),(810,111526764432600378628030481),(814,3023201),(831,75566497644411818020651146),(833,472924145463132199),(835,3383659),(841,132504104542368),(844,34156139261156903793066016),(846,16779034831),(848,3416445),(852,999913480378237063),(859,16912883881),(902,1080959577744744497),(936,8264925050529462878257),(937,14832836817),(938,19647258394216945615552526),(941,3383599),(947,116562259992721),(948,1058448728514674830),(950,11806425149669892284448),(955,4868362675143939162794154221756555),(958,1008911880251637793),(964,14508844000472858901004302),(966,29319845686869884500361230),(972,3514721),(979,29319845722916825407553568),(982,3416379),(987,10671579283),(990,3547439),(992,139104194642107),(996,1126006022265520301),(999,1139516821147566234),(1003,102815008776326),(1006,132504104698031),(1007,139104194642139),(1008,19647258394225192422604814),(1010,3383631),(1012,3416411),(1014,76473450421187801912041673),(1015,1908848),(1016,15101075609),(1018,4827763193918320733557128191672454),(1019,589327468599550683531280171168),(1020,12685058214),(1021,15570878639),(1022,106115557105839),(1023,11745443982),(1028,134702658117778),(1029,1126006022265544874),(1030,12550660243),(1031,12550611091),(1035,3481969),(1036,1135030266030686301),(1038,1080987070167130256),(1039,94905289007684416478355482),(1040,15570878630),(1042,1433750),(1049,9224444022773874122891),(1058,13577366650333239574576),(1059,123709890977992),(1060,121510599155912),(1061,1013397337668722827),(1062,15101272268),(1063,1058442130840731787),(1068,9224241334398806737050),(1073,76171219020329538498928782),(1077,1126002722589589565),(1087,72543851211628798608523421),(1088,16980517057),(1089,13356005721448725102666),(1094,29319698112917294823981078),(1095,10551803340134145040406),(1097,515043509127709532471063355532),(1100,4827763193918320733557128795766928),(1101,8781650092566124912779),(1104,139101174235293),(1108,72842392754699580916334624),(1114,1769641),(1124,1013431976244936864),(1128,1458311),(1133,7969556451925602828336),(1135,1139540462862344379),(1137,1445724207648047164),(1138,139103993340111),(1143,8855306445777454497936),(1145,1974488),(1146,16980312277),(1147,14020088509751939129436),(1150,130857589080262),(1159,8670960626972128403595),(1164,16980312245),(1172,137455128633566),(1174,1228935),(1175,1302663),(1178,15168299209),(1184,132506319528142),(1185,16980443317),(1186,1139539913106481325),(1187,139102986395829),(1188,14497259701),(1190,138554908508349),(1192,16980467934),(1194,119310837670039),(1197,9335178535360200933549),(1199,106115422879917),(1202,8191286701821508403345),(1203,15772377295),(1211,76171219038350535755956427),(1215,1589832797848731696),(1217,999887088878043283),(1223,72846562326917117336223944),(1224,1139513522210095258),(1226,138554908549300),(1227,16912908457),(1228,9224385467731911786650),(1238,1058449279075868826),(1246,1126003273486385299),(1247,10551947455322220896270),(1251,1360178899908419598),(1254,9298023808193931870364),(1255,9298023808193931911324),(1256,98416425255046),(1259,626473226745148367570164220060),(1262,129207516127419),(1263,132504104689837),(1267,10671546506),(1268,999886538786586762),(1272,137455128527055),(1274,12685099174),(1277,927828394320977935),(1278,13577312602188029493265),(1283,7600896314770914394139),(1285,12322934001327489499150),(1287,7600923336362504347663),(1295,128656149438630),(1301,132505715417264),(1308,130857051668585),(1315,139101174456496),(1317,16175169712),(1321,15638102220),(1324,139101174358189),(1326,12483723430),(1327,139103993315503),(1331,1085473625149415592),(1335,68009899714159784504950952),(1337,16175169744),(1339,139101174407344),(1341,981899631557959818),(1343,999887088878067859),(1345,76473782525634822001983640),(1346,16846184619),(1347,7121168378859754864656),(1351,102266662428841),(1353,515043509754858295831762706571),(1354,96217938935946),(1355,15570804917),(1356,8265069165717538734161),(1359,72543814295618803889012880),(1363,16913334452),(1367,102816351092904),(1368,106115422871725),(1369,138554908500148),(1370,130856783667387),(1375,9224214303454858027162),(1376,1126029664986939562),(1377,869297544433639569),(1383,1171591),(1384,1135041810500378803),(1389,1458351),(1390,12550766742),(1393,8006612094401505280134),(1401,1999089),(1402,139104663994536),(1405,8633778846316015902747),(1408,139101174407328),(1411,70727990267133884027461647),(1417,11806425149670160719904),(1421,1103504516803109038),(1422,8265069139324829949967),(1423,23878056036510077672480790),(1432,932347937874485393),(1433,98967791960231),(1435,106390084321065885076029457),(1442,16376406169),(1449,13577312602188029632529),(1462,13577366650333239771184),(1465,1013431975908999325),(1466,79172420902959),(1467,1139545412074086607),(1469,1823983689688825871),(1471,8892402627797768069296),(1475,11585037196439035723823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2519578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x169c2db822701a5 0x6642368b4508ba 0x43c18a84ae8103 0x2460b6817302ca) (w 0x22d404d84b108f9 0x16f4001813f0732 0x2de2d788208127 0xd7c2de849f13ae)) (q (w 0x30c05b85dc8187 0x16f4001809b12aa 0xafc2af8158816f 0x16dc2da85a714a6) (w 0x540208093016e 0x30e00982c505ae 0x1d02063c23f04ed 0x34e37f874b01ca))) (q (q (w 0x1bec3a280e50e7d 0x1bea069c0d301de 0x34c03d86ff01de 0x7f413282870e52) (w 0x49c0a6803d116a 0x16dc28480050612 0x16d42e980c70902 0x24c06182d7016e)) (q (w 0xb1415f808b00ae 0xf600a80410b7a 0xbf4061c8b50731 0xb1404980b7007a) (w 0xf6020801505ae 0x136001814d0099 0x10a428385e3157d 0xafc55382d7044a)))) (q (q (q (w 0x992049c015027e 0x12d40498153046a 0xf341e58035009a 0x26c4aa8385087e) (w 0xc16283c50b6a 0x15c0208267002a 0xf427b82bf154e 0x45c22180ec809b)) (q (w 0x4040ba81730b6a 0x4d2049c2bf058a 0xb843aa40b7807a 0x24a063c6f50e3a) (w 0x7f4173813f00be 0x5415f804d016e 0x1402b80410116 0x131c109403d807a))) (q (q (w 0x170411f8309029a 0xf60208015007a 0xd2a026c9950231 0x160402fc7270b62) (w 0x185430888170c86 0x1c7417088da8127 0x24c21e87310e66 0xda4487872a8127)) (q (w 0x10f437087330256 0x12b438e40b782fe 0x34e39886e10e66 0x152c1f786290461) (w 0x39612585850a8e 0x39408381e50d85 0x27f42c283eb09e6 0x34c03d853100be))))) (q (q (q (q (w 0x185430888170c86 0x3c41748093016e 0x2aa017c02f0006 0x49411381fd029e) (w 0x94c143810703ca 0x2acc5538509005e 0xbe001804d0b6a 0xf402fc7f1020d)) (q (w 0xb1400a80030082 0x243c0258ac08127 0x151424a85c1047e 0x1c04190828b11b6) (w 0xbc37f86f30db6 0x1404580570b42 0x2b4421783c51566 0x10401e804d0b6a))) (q (q (w 0xb1415f80150006 0x4fc187404b8126 0xf14025844910fe 0xb1402685b515a2) (w 0x22c00a8003057e 0x3b2025c03d0082 0xfc0ba817303b6 0x1522049c13f0612)) (q (w 0xc11f80d709ee 0xafc00a804b0026 0x58434681368157 0x1fc42db82530a12) (w 0x41c078845d010e 0x24c0558309024e 0x177400985a70a8a 0x5400182bf058a)))) (q (q (q (w 0x1404580570082 0x4e02585bd007a 0x12c00980af0949 0x107c25a4013807a) (w 0xd428a839902a2 0x46421f8385077e 0x17fc2da85b30136 0x3c083403d8006)) (q (w 0x16d41cc8ab28097 0xe8423c809b116a 0x612043c0030096 0x22d40fe83250762) (w 0xf404388190b6e 0x4c17b82f905ea 0x54020805704ce 0x30c10982c5057e))) (q (q (w 0x24e00982f7002a 0x1d54323881702b9 0x27ec06380170696 0x97c0f7889304a6) (w 0x22d40fe832504b2 0x2b441ae835f083a 0x24c00780b90186 0x3c42da85b70a12)) (q (w 0x99c00982f7061a 0x54045804100ae 0x16643794093857e 0x2ae37f86f50df6) (w 0x1d1c37583430e81 0x1d543d38b1c815f 0x128438e40b78516 0x2ac05780b7141e)))))) (q (q (q (q (q (w 0xc3407883b10426 0xd7c1ad80350896 0x206400180930136 0xbe417a803d010e) (w 0x15c133801305ee 0xb1400a808b0082 0xd615f8aa70a12 0x2a9c01a885902a5)) (q (w 0x4c17b82f905ea 0x3a43914035857e 0x2ae21e80d10c22 0x1b8439683430e55) (w 0x1be2055c0af0156 0x1bec37986db0a7a 0xca41d880ab0dfe 0x3c4049844b006a))) (q (q (w 0xbd401e8087061a 0x99c00982f705f2 0x54045804100ae 0x2afa01ac2c5057e) (w 0xafc01a8333132e 0x4c17a82f705f2 0x13cc011837e806b 0xbdc17c803d0332)) (q (w 0x15c133801305ea 0x16d4568835f0116 0xc0208035009a 0x8e16282bf002a) (w 0x1be4589848911c5 0x1bfc37986db0e02 0x1342da85a3005e 0x145455f402f8006)))) (q (q (q (w 0x11242178aa7005e 0x8c001804d0b6a 0x2acc4cc8ad1061a 0xafc001804d0b6a) (w 0x99c17a803d006a 0x54045804100ae 0x4c17b82f9058a 0x54020800300be)) (q (w 0x23d2011c035058a 0xe0445a402f88a6 0xbdc01a80230732 0x5400182c50026) (w 0x89405f40138082 0x4fc55f8059044e 0x8e0cc83b10efa 0xd61be8a990e8d))) (q (q (w 0xf60cc80bf0ef9 0x4641c083c509d9 0x89401e804d897a 0xc1628aa7044e) (w 0x1140cc80130082 0x5411a81fd007e 0x2041d8403d857e 0x7f401e8091008b)) (q (w 0xb1417e8235007e 0xd4c0208015057e 0x12f4056403d8332 0x16f4184813f0762) (w 0xb14026403f8332 0x4c02080150006 0x5b408785b4809b 0x1df409f80590202))))) (q (q (q (q (w 0xfc02680b90762 0x10400a8353007a 0x8a01ec1990026 0x2a9c026877d0106) (w 0x4c0208015057e 0xf417c82f50332 0xccc02283988047 0x10400a82bf0046)) (q (w 0x1d2011c03d05ee 0xbd417b80230f9e 0x1cda011c199007a 0x41c3f88705001a) (w 0x10401880cf0006 0xb1415f82d7002a 0xe643bb8228801b 0x174c252851b06f6))) (q (q (w 0x16dc20183c909d6 0x4641c0802f015a 0x12a017c003097a 0xb5c34e80030c2e) (w 0x4c006802f0b7a 0xafc00a808b0082 0x12c0974031858a 0xbd417b839905b2)) (q (w 0x3401780030062 0x5404580410026 0x1a72017c2c5057e 0x4409e403185f2) (w 0x1c7c37b8545007b 0x1ac28485150eee 0x54018808304a6 0x1c1415f8aa70046)))) (q (q (q (w 0x10c0098041001a 0xf2018c08b005e 0x1cec39c84190a8e 0x94c38f86f70e7a) (w 0xfe40c8184807b 0x16d422281670566 0x13c1cf809b06c2 0xbfc180803d00b6)) (q (w 0x1a740e381fd020e 0x277401885150a26 0x22c00a8003058a 0x2a9c28480230026) (w 0xbc0218705057e 0x12a006c041001a 0xbc021800d06ee 0xc020801307a6))) (q (q (w 0x612006c2c5002a 0x30405f83dd08a2 0x16c1d8881903de 0x179428a81fd0afe) (w 0x3c11e84c10bce 0x4e3828003097a 0x1cec39c828b16d9 0x20cc19e40158e7a)) (q (w 0x8e2f385e5047e 0x57a009c2bf0025 0x15fa009c0131586 0x1d416f81ed0442) (w 0x15fc011803e805f 0x130416f822109f2 0x3c017870501c6 0x10644df402f897a))))))) (q (q (q (q (q (q (w 0xc637b86e30e6a 0xafc01780830025 0x4e15f8aa7001a 0x4c11c80950ffd) (w 0x8342654013886a 0xb7a017c00d0966 0x3456e403d801a 0x542fc84ac807f)) (q (w 0x142437187ef0e7a 0x47a00ac7050e3e 0xec42368b4508ba 0x2a9c00680150332) (w 0x17ec0184015857e 0x27ec13886310083 0xa1c561814d0e0a 0x1d44af88590332))) (q (q (w 0x2a9c27c8023002a 0x4c2f282bf03fe 0xbc01f80d5046a 0x4e00682df086a) (w 0x1ce41a383bb0e75 0x76200ac30d0e7a 0xc0cc841500fe 0xa9c0e782de8047)) (q (w 0x1c1400b8023002a 0x97c4e784cf00c2 0x8d406a83091032 0x179400682bf03ee) (w 0x4c26184bf028a 0x51401f823510b2 0xe5a009c5e50026 0x83c0044015830e)))) (q (q (q (w 0xb14006801305be 0x257c561811c802f 0x8e558800f03ee 0x5c011801506a5) (w 0x2cca00ac03f064a 0x6c0044017872a 0xc8c178823f0047 0x5c2f281fd1016)) (q (w 0xbc0fc8156805f 0x17943e482dd11a2 0x8a021c01505b6 0x5c02183290772) (w 0xb6c3e482dd11a2 0x80a00ac0150bca 0xdf43c64017852e 0x8e427809500d6))) (q (q (w 0xd4a021c2910621 0x145a022c3570ffa 0x12e10688250226 0xbcc38784930d65) (w 0x1a0433d85fd102e 0x5d41be812709aa 0xd7c40e806904ea 0x103c289844b08c2)) (q (w 0x8ac3fd85090b6a 0x41c29d8541003e 0x1ff439b8043002a 0xaf414f82870582) (w 0x7b456d82cd059e 0x664412818b0096 0x8342f38311053a 0x5c0fe4045808a))))) (q (q (q (q (w 0x58c00bc0450086 0x1161b885f48087 0x12e1a9832900e9 0xe0437a81330e59) (w 0x1ffc264872b0312 0x17a427b8a850b7e 0x25540cc85790a0e 0x1fe428b83530896)) (q (w 0x36c078829d0c3a 0x1c3c106845505b6 0x75454f404d904a 0x7c0048ae307b2) (w 0x44c2bd828502d6 0x15c00c853880af 0x145c16785b3070a 0x27d452e80db06a6))) (q (q (w 0xc4414e820d05b6 0xf9a026c825009a 0x5aa02bc3e9077a 0x16e2da85b309fa) (w 0x75402fc4190c6d 0x11040b5836508c2 0x66407887050226 0x75402f870480c3)) (q (w 0x13f41f38057084e 0x16c03085b70a26 0x96415183530332 0x3c4143821d03fa) (w 0x2dd402f405783fe 0x1fbc39b81d503d2 0x7fc38280330b6e 0x16a02fc3570332)))) (q (q (q (w 0xcec0f484530b5a 0x8240fe805f06a2 0x1cdc02b835701e2 0x23ba02bc7050066) (w 0x16e0fc80a100b6 0x1cda02fc1e90e6d 0x16d427e83e707fa 0xcc1a982d3152e)) (q (w 0x15c02d803300be 0x1e2437d40578e0a 0x14ea02dc7470ea2 0x62404e805b0fe2) (w 0x3c410488ef0332 0xcc035801d03fe 0x2cc1a9405b8e0a 0xcc02f406186a2))) (q (q (w 0x2124277873680bf 0x17c1ab80b507be 0x2a5c2da838509fa 0x184382803305a6) (w 0x1a62bb805700b6 0x184034805f0919 0x1c142bb805700b6 0x6404189d080af)) (q (w 0xd4c0f1853a8033 0xb6c4e88a5d0ff2 0x17e4fa835280b7 0x2f4354406183a2) (w 0x16c02f89f506a2 0x6616d801900c2 0x297202dc0c9111d 0x641a880698a22)))))) (q (q (q (q (q (w 0x6602b89f500ae 0x15e1358b070151 0x2e1c1778afb0df9 0x1d602b862d0f5a) (w 0x1b8c03a83170e79 0x7a40f081d50e22 0x1fe1a88353050e 0xbb431e85fb05a9)) (q (w 0x1c4403a822d066a 0x211c1ab82a90332 0x7f42e282590672 0x82434e8065126a) (w 0x1fc18682cb09ee 0xaf416f81ff0e0a 0x1d2032c01905ba 0x1d639d86b9051a))) (q (q (w 0xc203fc1e11141 0x18c42bb85fb0fbe 0xc341a8828700ae 0x7fc382833700ea) (w 0xb7c3f882dd057a 0xc6032807f0032 0x23ba02bc1e90145 0x1c4203ac357043a)) (q (w 0x15c03a81d50062 0xc600c82df00ca 0x1fd41f584190c65 0x7fc382850909fa) (w 0x10431e40658e76 0xcd41a8830d05de 0x7843888065050e 0xaf438280750332)))) (q (q (q (w 0x37c10789670ae6 0xb7c01888e505ba 0x23243fb40418032 0x102032c1e90816) (w 0x13f4032807503aa 0x15cc47280df0a26 0x1cdc00c82df0062 0x13439487050066)) (q (w 0xcec15183508033 0x1060ea83808063 0xb7c15e80f100b5 0x1fe41a9404d85b6) (w 0x36c4048af280cb 0x1d600c82db05be 0x624219886308c1 0x15b40208009020e))) (q (q (w 0x25da040c3ff0226 0x40c04e83e50a5e 0xffc5398081000e 0x744798af30b56) (w 0xabc30682dd0a1a 0xd4200ec9f10ada 0x7f200ec01d06e6 0x2065338351068e)) (q (w 0x20400e837306a5 0x2062ea8270803b 0xc6c00c801d00e9 0x7600c88810032) (w 0x299a03ac8810031 0x1a4c1a9835706e6 0x207c03e872e810f 0x27ec21b86130f5a))))) (q (q (q (q (w 0x75437086f5140e 0x21c0cc81e903c2 0x1c1400c80750e66 0x1cb203ac01d0e1e) (w 0x1c1400e80750066 0x1d614f8310803b 0x10a00cc019003a 0x23a00cc01906ee)) (q (w 0x58a00ec5bd002a 0x62021c019073a 0x18cc39d4087873a 0xfac4af82870832) (w 0x142411084eb03fa 0x16b45538995088a 0x7540f487050142 0x1ca2045c1ff0096))) (q (q (w 0x16cc27e84e91132 0x7540f4808b0b6a 0xddc04387c10096 0xb6a043c0190086) (w 0x13ec06f403d807a 0xddc34e87288117 0xf404385e30086 0x44c07d40438032)) (q (w 0x23cc579850f0082 0xc8c10087dd0036 0xb7418d81fd005e 0xf44ef803f040e) (w 0x10c00c804b1102 0x213404480e08033 0x6e2f185e7092e 0x50a017c099032d)))) (q (q (q (w 0x1704088403f8b7e 0x10e26281f08083 0xba043c56d16fd 0x13041d3402f898a) (w 0x17e025805e811f 0x1012048c2fd0161 0x12f40444093828a 0x20619b80808113)) (q (w 0x15dc16f80510a05 0x14628a82090a02 0x24a047c5c3011d 0x1ec38240938986) (w 0x236286808c812b 0x2a3a04cc0810ded 0x2c040be409d83f2 0x22c55a40a186ae))) (q (q (w 0xf407885bb0976 0x6641a481830302 0x640f486c100de 0x92045c1d50dfe) (w 0x255450f4025807a 0xb7c00c83d31232 0x9b45378a928153 0x1ec02a86f70326)) (q (w 0xe1400c87f100d6 0x834477870508a6 0xb4c2da8a9700ca 0xd4c1ab825903fa) (w 0x9b41d5853e8157 0x1ce439a84bf0262 0xd3c2a3859d0dee 0x1514367873d0e22)))))))) (q (q (q (q (q (q (q (w 0x1a842fd868d0b02 0x18c43ad87ad0fd2 0x1fc405582710c5a 0x1c1427c86e309f6) (w 0x83416582dd01e2 0x1940ff8a970a12 0xd4c12c81fd0b36 0x1cec0258357050e)) (q (w 0x1bda032c3570d6e 0x1cf2055c06503aa 0x13610686e3009a 0xa3427a80970101) (w 0x2ac037804d0e0a 0x7540cc87f107a6 0xfd403281e103d2 0x13638880190e76))) (q (q (w 0x132428385370489 0x7a402686b880df 0x7a435c404d80ca 0x834090408180ca) (w 0x27f40454097807a 0x18c43ad85fb0d1a 0x2040ff81e104e2 0x1c144fd80970a12)) (q (w 0x7a4026803d041a 0x641e9806503aa 0xf4104836f050e 0x13ec2db404d809a) (w 0x136c27287c100cb 0x8340f482c70bbe 0x12c19485bd043a 0x262025c04d007a)))) (q (q (q (w 0x7540f4871113f6 0xa1c03f87f107a6 0x640258705009a 0x1fc05188ee80ff) (w 0x134025809d03fe 0x9402b82b480ff 0x134025809d00fe 0x2a426f8950804b)) (q (w 0x83405081fd0b52 0x12c04e802514b2 0x291c2394025809a 0x94025c35114ee) (w 0x2a40fe4025809a 0x2964106801714be 0x58c025809d004a 0x940d3404d804a))) (q (q (w 0x1bbc013870680af 0x15c38486b10e16 0xc400c8567029a 0x97446f89510902) (w 0x7421487cf03fa 0x542de85e904f6 0x12c01e821d004a 0x26f41078009009a)) (q (w 0x17a413d801d0852 0xf410e8025002a 0x13419485bd0096 0x760128162802b) (w 0x2744567801f00dd 0x2b6c412803d0bd2 0x9400b820d0af2 0x16c373401d803a))))) (q (q (q (q (w 0xaf407881dd150e 0xb6c16f805f00c2 0x17c0cc8715014e 0xf4034401f807a) (w 0x1c140198749003e 0xf422a8025002a 0x1cfc32a89fc802b 0x1c5435e86d30df6)) (q (w 0x8c37f401f8e8e 0xf44240801f01de 0xe24427809b0076 0x13dc29685350c82) (w 0x44c4aa85090a0e 0x108c28b85b30332 0xa7430e880906a6 0x15e42f482870ffa))) (q (q (w 0x3c400a80170622 0xf4c16d803d05be 0x1c00180250032 0x8340b14003803a) (w 0x232001c0250006 0x255447e4015868e 0xb74286856b11e6 0x5e001801907a6)) (q (w 0x69c38280750005 0x143403c80168033 0x7f430680030032 0x5e00182a50556) (w 0x5c1a8856b0029 0x1762001c0031102 0x282c54c401592b6 0x1d4c4c7401787ae)))) (q (q (q (w 0xc0004019887e 0x2dcc20b80668003 0x1ec4df86e2803b 0x4104803c803f) (w 0x15a44a381fd0047 0xfd414740258002 0x40948024804f 0x9409685870ad2)) (q (w 0x2542ae40258002 0x1439c8579109a 0x942f486f70e6a 0x1ca442680888063) (w 0xdfa018c0310067 0x213427584ed03a6 0x4b4018803307a6 0xc24093855b128a))) (q (q (w 0x9419885df04ae 0x169c2f4801b0b7a 0x251400a812d004a 0x160a00ac3310b7a) (w 0x4b42c3401b8516 0x200ac015094a 0xf1c01b4031807a 0xd7c07340339496)) (q (w 0x12e001871e8077 0x3e2026c105005d 0x83c01e40398072 0xfa02dc00100af) (w 0x13a01fc0dd01b2 0x226c1cf805d07b2 0x154c560405d8106 0x1864bf84d280bf)))))) (q (q (q (q (q (w 0x19e066850d0041 0x1132034c0ff1049 0x21c010406f8972 0x23ca010c50d006e) (w 0xa2c319407589ba 0x83438f870500aa 0x1cec01e800303fe 0x16dc28483eb0002)) (q (w 0x160202ac07509ba 0x2022c583008a 0x29ec02f40758b7a 0xd1c27b8041046e) (w 0x179c2f280cd00ce 0x3a02fc4c50986 0xd82033c4bf00d2 0xae45a940338066))) (q (q (w 0x1ca435c88f30e76 0xfcc269867b102e 0x1cdc35c8729090a 0x130c02586e30e6a) (w 0xc03381bd098a 0x2c00b4069897e 0x23cc10a873b0cce 0x1c4144830b001a)) (q (w 0x1ca409c83110e0a 0x179439a80010d72 0x19c0de84c50986 0x12fc001804b00d2) (w 0xfac01b8034802f 0xdc1a28032806b 0x2c08440339456 0x1cd435c872900e2)))) (q (q (q (w 0x19dc3f2873b0e0a 0x112c0de84c309aa 0xcc188870d006a 0x12c262801700ce) (w 0x12fc39b84bf0006 0xac410e80308017 0x99c15b800100be 0xc2005c00b0006)) (q (w 0xce3828017841a 0x3dc2aa400b8016 0x1b8c39e81c50272 0x424084850906) (w 0xb5c12489e6806b 0xde000803115ba 0x56c4c8811b152d 0x7f40c68035084a))) (q (q (w 0x2b7401b820905ae 0x99c00580030062 0x12fc39b84c30e6a 0xdac54140378002) (w 0x14242fa85b7154e 0x149c03082e30a8a 0x1cec14585cf07e2 0x7dc123805f006a)) (q (w 0x4394803703f6 0x12c39a8737000a 0x12fc00180670016 0x1b3c2f284c3098a) (w 0x2e00b80670e0a 0x2cda01ac4bf067d 0xde1fd88450cba 0x7ec02fc2070079))))) (q (q (q (q (w 0xd2c048886a80cf 0x184432182db05be 0x9fc03582870302 0x834025823b0ed2) (w 0x14c28240698aea 0x14e28a85e70412 0x1e62db82210079 0x100a009c01306e9)) (q (w 0x1fe27884ed094e 0x2040c1710001 0x15ac01040298052 0x20e04780008043) (w 0x21e0008b1b0b69 0x179416983831635 0x19e03382bf0b6a 0x16d44a683b91529))) (q (q (w 0x252415f8067101a 0x19e00080871232 0x426680810751 0x7bc07583e0810f) (w 0xfac09d86b900d6 0x1841b081150f12 0x14242d381ff09fa 0xa2c2db85b5007a)) (q (w 0x1c7c00080170e0a 0x15fc1da40618006 0xb403086f68113 0x7f404384f7126a) (w 0x2c263805b00ce 0x8bc039826e805b 0x1e6426983f700de 0x1db432186490eb6)))) (q (q (q (w 0x1bdc01680f5021a 0x1c7c00b87050516 0x1ce4479873b0006 0x2c263805b010e) (w 0x1b3c225806703fa 0xb42408588805b 0x23cc04384f7126a 0x179400584c700b6)) (q (w 0x19c0fe80010662 0x204044402d8896 0xb439e40618002 0x182c085817e805b) (w 0x113c32186450c22 0x1b8c19088a90e76 0x4c27f81270102 0x400586f700b6))) (q (q (w 0x120c2e380030e3e 0x7f401686cf0e6a 0xe62016c44b00ce 0x34496406f829a) (w 0xd64162806f0012 0x19c0fe833100df 0x1cf42258079005a 0x52c27f40738002)) (q (w 0x1cc2e380570026 0x19c03c81fd005a 0x1439b80010896 0x184400f8704805b) (w 0x113c39c864300d2 0x1794066873b0916 0x1b8c19084890002 0x49c04080030e3e))))))) (q (q (q (q (q (q (w 0x1e400981fd09fe 0x1cd439486f70e7a 0x154225800100ce 0x12ec25e84bf004a) (w 0x7e002802d00b6 0x49c38282111359 0x1560688704805b 0x7fc382828b163d)) (q (w 0x15e39d803d15b6 0x9402d801300fa 0xd0402b40678002 0x16c009806709ee) (w 0x179c1e984c7004a 0xeba02bc00102f2 0x2ec01180290afe 0x1cdc1a186e30102))) (q (q (w 0x15c39484bd00b6 0x400f85e508c6 0x9a457a840080cf 0x1a626080530002) (w 0xfc4068802d1119 0x400f80690e76 0x1cdc260872900a6 0x25042db402d8976)) (q (w 0x1ce26080698a1a 0x49c02d8211080d 0xfc4068888d0e0a 0xb427b80730e76) (w 0x14c000801f0bca 0x12ec39b84c10e52 0x2c6a016c0670e6a 0xf45798aa7041a)))) (q (q (q (w 0x1cea029c50d0002 0xf4029820d00aa 0x1cdc0168001003e 0x1cd426084bb0e52) (w 0x127400c402d80ce 0x250c0fe80610a46 0x42f388f30a1a 0x201ec023004a)) (q (w 0x2dec172405395ba 0xc6432580110eda 0xa2c26887a70d02 0x1cec3718705090a) (w 0x16c01e8061002e 0x91c0fd801f0e6a 0x1bc01287370046 0x3cc00080230662))) (q (q (w 0xb4078805303f6 0x4e00982dc803f 0x3c400f800100b6 0x23ca00fc71f005a) (w 0x1bda016caf302f6 0xc002801f0016 0x5c007400b8d9e 0x3c4009400b8016)) (q (w 0x1bdc38f80570002 0x16c25f80250976 0x1400583770016 0x3e4a8800b8006) (w 0x1f7a009c00b0bd1 0x2c4b240178016 0x961468036803f 0xf9201bc00b07cd))))) (q (q (q (q (w 0x2c0cb403d8016 0x156005819080a7 0x226a02bc00b0325 0x2c49440618016) (w 0x1be005898280cf 0x27a2039c00b0fd9 0x2c4ee40798016 0x2060058a7e80fb)) (q (w 0x1a72043c00b16e5 0x2c10040898016 0x23600582128117 0x2ad2047c00b07b1) (w 0x2c00e40918016 0x176005805c803b 0x1fa04ac00b0f81 0x99c04f400b8016))) (q (q (w 0x25e13382b080ff 0x29204cc2670cfd 0x99c01c409d84ce 0x760ef801c8073) (w 0x72400583fd010d 0x151c18f80448017 0x21e1b28360808b 0x21a022c2c90089)) (q (w 0x15dc3b3803700ba 0x5e2b68016806f 0x178201dc03b0195 0x156c066834716ee) (w 0xec27b805103fa 0x250c00b80730032 0x5e286856d11e6 0x662b689770079)))) (q (q (q (w 0x201dc2bf0001 0x1704000403d865a 0x17611f800080a3 0x2039c1450001) (w 0xc0c0004087827e 0x2862e18000813f 0x2051c2ff0001 0x1f5c00040a5858a)) (q (w 0x2a64078000814f 0x203ec07d0001 0x2abc00040ab8292 0x22e0458000815b) (w 0x2046c08d0001 0x92400040998132 0x2460488000815f 0x2058c5670001))) (q (q (w 0x104000409d813a 0x3600680008083 0x200ac0150001 0x24c0004095812a) (w 0x2ce59880008127 0x201ac0350001 0x17c00040b586ea 0x112c03280308003)) (q (w 0x44340405f80c6 0xa2c03d873700be 0x12c04a87290023 0x1082031c73b0066) (w 0x11614587e1008a 0x2441f885430e69 0xa2c39c87370e7a 0xc03d871f0022)))))) (q (q (q (q (q (w 0x18c04680330e52 0xf40fe40118e76 0x1d400a80ad013a 0x169429085ca807b) (w 0x142c10b86830d0a 0x11421d83ef07da 0x1ce439e85470246 0xa2c02486970d4e)) (q (w 0x8c01e807b0096 0x1ca4019808d0022 0x271c01840118e76 0xa2c02f86810f7a) (w 0x4600886f6807b 0x22c02fc4f700d1 0x18e03e80118022 0x151c0ff8a390875))) (q (q (w 0x1a5c39e8739008a 0x12c019828b0092 0x1cec2bb809509ee 0xeec24486e2808b) (w 0x6a014c30d0052 0x3141f5875b0d1a 0x36404f822b0072 0xb7405481ff043e)) (q (w 0x16c05a80090062 0x151c03686b9126a 0x1ce404887350052 0x1cec2bb80950e7a) (w 0x12c011804500d6 0x27a00dc03309ee 0x14240308aa70076 0x254091843b07d6)))) (q (q (q (w 0x165c44140398a8e 0x13c241838d11ee 0x7404380590e6e 0x1a1c35084ad0dc6) (w 0x1a5c346868f0c96 0x25439e80330072 0xaa00ec0910e6a 0xb741f5875b0136)) (q (w 0x8ac051808f018a 0xd7c01881ff003a 0xa400d8007006e 0xa2c04480910e6a) (w 0x1ae439d873d0e72 0xcc022806b00da 0x8c031804b00b6 0x6e0088577012a))) (q (q (w 0xa1c14483e30d71 0x1e2407880de803b 0x106420680188053 0x7fc00e802900d6) (w 0x25400d850d00ee 0x13dc02580330aee 0x262008c01100c6 0xcc0508083016a)) (q (w 0x2401f82dc8033 0x1bda00dc083016a 0x51a008c0050022 0x1ac03c801d8f6e) (w 0x1cec38f8737007a 0xcc01180b10e52 0xa600880750026 0x120c18680930e69))))) (q (q (q (q (w 0x1ce42a385270d32 0x2404683f10516 0x1cdc39e87290e76 0x40c16e402b8e3e) (w 0xcc497802b014a 0x72014c0290022 0x1d4044401d80e6 0x62018c0290057)) (q (w 0x2cc371401b8036 0x941dd86b90642 0x1cec241808d0e72 0x1c7c39e87350e6e) (w 0x4401980310036 0x16c053802900b6 0x2aa00dc0050022 0x2c4c137830d0456))) (q (q (w 0x6a012c64b0f7a 0x6c02f805100ce 0x15b402880128053 0xb455340138036) (w 0x3fc00b89350a1a 0x4c27b801b0022 0x2d416e40138052 0xa400880130086)) (q (w 0x740088029009a 0x21402b40138022 0x4e0018012802f 0x74c42589e700a9) (w 0x14a00dc0130022 0x9845608047001a 0x1740578041139a 0x144008800f0012)))) (q (q (q (w 0xa603f8052801f 0x6c00780070206 0x2ba007c0110066 0xd40408009001a) (w 0x4c008800f0392 0x3e0e9801e801b 0x14400685730c69 0x5da006c0130022)) (q (w 0x74c014401b8912 0x4401180b0803f 0x1a5c01287348047 0x1c41fa80270a86) (w 0x1ce439e86b90a8e 0x94c38f87290e76 0x13dc008802580d2 0x2442580230066))) (q (q (w 0x260088013001a 0x1c0378103003d 0x4c00880330012 0x1cec00d873c800f) (w 0x12c37187390e6a 0x102414080968013 0x3c27b80090042 0x2c00c80330056)) (q (w 0x3400380130022 0x260e98016800f 0x5404684f70049 0x41401780090002) (w 0x4c0088033000e 0x4400e8003000a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h57 h59 h92 h95 h97 h107 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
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
  have u60 := (R u63 (R u59 (R u57 Z3019 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3029 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3030 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3031 57) 59) 63)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u91 := (R (R (R Z4039 u27 27) u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u115 := (R (R (R Z4118 u43 43) u51 51) u107 107)
  have u124 := (R (R (R Z4122 u43 43) u60 60) u107 107)
  have good : Claims4 f s2519578 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z941 u17 17) u27 27) u51 51),Z2041,Z3378⟩,⟨Z329,(R Z1179 u95 95),Z2329,Z3764⟩,⟨(R u91 Z546 91),Z1492,(R (R u115 Z2642 115) u123 123),Z3980⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1837 98),(R (R Z2881 u55 55) u64 64),(R (R Z748 u31 31) u47 47)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1000 82),Z2060,Z3495⟩,⟨Z350,Z1218,Z2364,Z3874⟩,⟨(R Z615 u92 92),Z1516,(R (R Z2721 u55 55) u61 61),Z4069⟩,⟨Z781,Z1887,(R u59 (R u57 Z2928 57) 59),Z781⟩⟩,⟨⟨(R u65 Z227 65),(R Z1070 u81 81),(R u98 Z2157 98),Z3613⟩,⟨Z401,(R u91 Z1264 91),(R u127 Z2422 127),Z3914⟩,⟨Z654,Z1546,Z2750,Z4129⟩,⟨Z797,(R u98 Z1937 98),(R u127 Z3165 127),Z797⟩⟩,⟨⟨Z287,(R u82 Z1120 82),(R Z2271 u107 107),Z3682⟩,⟨(R u65 Z450 65),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2470,Z3949⟩,⟨Z704,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2800 u114 114),Z704⟩,⟨Z819,Z2006,(R Z3229 u128 128),Z819⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u115 (R u91 Z952 91) 115),Z2045,Z3424⟩,⟨Z333,Z1190,Z2339,Z3803⟩,⟨Z565,(R Z1497 u95 95),Z2647,Z4025⟩,⟨Z755,(R u98 Z1841 98),Z2891,Z755⟩⟩,⟨⟨Z185,(R Z1021 u92 92),(R u57 Z2070 57),Z3525⟩,⟨Z377,Z1225,Z2369,Z3881⟩,⟨Z621,Z1530,Z2729,(R (R Z4103 u43 43) u107 107)⟩,⟨Z785,Z1894,(R u124 Z3004 124),Z785⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1081 18),(R u98 Z2163 98),Z3618⟩,⟨Z405,(R u18 Z1299 18),Z2435,Z3924⟩,⟨Z660,Z1606,Z2756,Z4140⟩,⟨Z807,(R u98 Z1944 98),(R (R Z3198 u61 61) u64 64),Z807⟩⟩,⟨⟨(R Z296 u66 66),(R Z1150 u31 31),(R (R Z2300 u47 47) u61 61),Z3726⟩,⟨Z497,Z1447,Z2479,Z3956⟩,⟨Z716,(R (R Z1794 u97 97) u107 107),(R u127 Z2834 127),Z716⟩,⟨Z823,Z2010,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z970,Z2052,Z3460⟩,⟨Z340,Z1210,Z2351,Z3829⟩,⟨Z596,Z1502,(R u115 Z2680 115),(R (R Z4054 u43 43) u107 107)⟩,⟨(R Z773 u95 95),Z1866,(R Z2909 u128 128),(R Z773 u95 95)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1048 u17 17),(R u34 Z2119 34),Z3542⟩,⟨Z386,Z1229,Z2375,Z3900⟩,⟨Z633,Z1535,Z2736,Z4110⟩,⟨Z789,(R Z1903 u97 97),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z789⟩⟩,⟨⟨Z249,(R u82 Z1103 82),(R (R Z2247 u43 43) u60 60),Z3633⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),(R (R Z2458 u47 47) u64 64),Z3930⟩,⟨Z669,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2782,Z669⟩,⟨Z811,Z1955,Z3210,Z811⟩⟩,⟨⟨Z310,(R (R Z1154 u31 31) u55 55),Z2311,Z3741⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R Z2486 u128 128),Z3965⟩,⟨Z720,(R u34 Z1811 34),(R u127 (R u115 Z2843 115) 127),Z720⟩,⟨Z827,Z2019,Z3325,Z827⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z984 18),Z2056,Z3467⟩,⟨Z344,Z1214,Z2359,Z3854⟩,⟨Z606,Z1512,(R u124 Z2691 124),Z4061⟩,⟨Z777,(R Z1875 u33 33),(R u59 (R u57 Z2915 57) 59),Z777⟩⟩,⟨⟨(R u1 Z213 1),Z1063,(R u98 Z2145 98),Z3591⟩,⟨Z392,Z1233,Z2380,(R (R Z3907 u43 43) u107 107)⟩,⟨Z647,Z1540,Z2745,(R (R Z4119 u43 43) u107 107)⟩,⟨Z793,(R u34 Z1918 34),(R u127 Z3152 127),Z793⟩⟩,⟨⟨Z275,(R u82 Z1113 82),(R u124 Z2266 124),Z3661⟩,⟨(R u65 Z443 65),(R (R (R u91 Z1388 91) u92 92) u95 95),Z2463,Z3939⟩,⟨Z695,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2793,Z695⟩,⟨Z815,(R (R Z1983 u47 47) u55 55),(R Z3224 u128 128),Z815⟩⟩,⟨⟨Z319,Z1161,Z2325,Z3759⟩,⟨Z539,Z1480,(R u115 Z2624 115),Z3971⟩,⟨Z724,(R u98 Z1827 98),(R u127 (R u115 Z2850 115) 127),Z724⟩,⟨(R u82 Z907 82),Z2028,Z3335,(R u82 Z907 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u91 Z948 91),Z2042,Z3385⟩,⟨Z330,(R Z1180 u95 95),Z2332,Z3794⟩,⟨(R u91 Z550 91),(R Z1494 u95 95),(R (R u115 Z2644 115) u123 123),Z4019⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1838 98),(R (R Z2883 u55 55) u64 64),(R (R Z749 u31 31) u47 47)⟩⟩,⟨⟨Z172,(R u82 Z1008 82),Z2061,Z3496⟩,⟨Z351,Z1222,Z2365,Z3875⟩,⟨(R Z616 u92 92),Z1527,(R (R Z2722 u55 55) u61 61),Z4070⟩,⟨Z782,Z1888,Z2965,Z782⟩⟩,⟨⟨(R u65 Z231 65),(R Z1072 u81 81),(R u98 Z2158 98),Z3614⟩,⟨Z402,Z1267,(R u127 Z2424 127),Z3917⟩,⟨Z656,Z1547,Z2752,Z4132⟩,⟨Z804,(R u98 Z1938 98),(R u127 Z3166 127),Z804⟩⟩,⟨⟨Z288,(R u82 Z1121 82),Z2276,Z3684⟩,⟨(R u65 Z452 65),Z1406,Z2472,(R (R Z3950 u43 43) u107 107)⟩,⟨Z706,Z1746,(R Z2802 u114 114),Z706⟩,⟨Z820,Z2007,(R u127 Z3254 127),Z820⟩⟩⟩,⟨⟨⟨Z88,(R u91 Z960 91),Z2046,Z3452⟩,⟨Z334,Z1191,Z2341,Z3813⟩,⟨Z569,(R Z1499 u95 95),(R (R (R Z2671 u50 50) u51 51) u60 60),Z4029⟩,⟨Z757,Z1850,Z2897,Z757⟩⟩,⟨⟨(R Z190 u66 66),Z1023,(R u57 Z2083 57),Z3536⟩,⟨Z378,Z1226,Z2370,Z3895⟩,⟨Z622,Z1532,Z2730,Z4104⟩,⟨Z786,Z1898,(R u124 Z3007 124),Z786⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1083 18),Z2223,Z3619⟩,⟨(R u1 Z408 1),(R u82 Z1319 82),Z2446,Z3925⟩,⟨Z663,(R (R Z1630 u31 31) u64 64),Z2767,Z4158⟩,⟨Z808,(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),Z808⟩⟩,⟨⟨Z300,(R (R Z1151 u31 31) u55 55),(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨Z498,Z1455,(R Z2482 u128 128),Z3957⟩,⟨Z717,Z1799,(R u127 (R u115 Z2837 115) 127),Z717⟩,⟨Z824,Z2011,Z3317,Z824⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z971 18),Z2053,Z3462⟩,⟨Z341,Z1211,Z2356,Z3830⟩,⟨Z598,Z1503,(R u124 (R u115 Z2681 115) 124),Z4055⟩,⟨(R Z774 u95 95),Z1867,(R Z2910 u128 128),(R Z774 u95 95)⟩⟩,⟨⟨(R u1 Z200 1),Z1051,(R u34 Z2128 34),Z3543⟩,⟨Z387,Z1230,Z2377,Z3902⟩,⟨Z634,Z1536,Z2742,Z4113⟩,⟨Z790,Z1905,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z790⟩⟩,⟨⟨Z262,(R u82 Z1107 82),(R u124 Z2261 124),Z3635⟩,⟨(R u65 Z434 65),(R u82 Z1332 82),(R (R Z2459 u47 47) u64 64),Z3931⟩,⟨Z671,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2783,Z671⟩,⟨Z812,Z1958,Z3220,Z812⟩⟩,⟨⟨Z314,(R (R Z1155 u31 31) u55 55),Z2317,Z3745⟩,⟨Z513,(R (R Z1473 u31 31) u61 61),(R Z2487 u128 128),Z3966⟩,⟨Z721,(R u34 Z1813 34),(R u127 Z2846 127),Z721⟩,⟨Z829,Z2020,Z3327,Z829⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z985 18),Z2057,Z3488⟩,⟨Z346,Z1215,Z2361,Z3866⟩,⟨(R Z612 u92 92),Z1513,(R u124 Z2693 124),Z4064⟩,⟨Z778,(R Z1877 u33 33),(R u59 (R u57 Z2916 57) 59),Z778⟩⟩,⟨⟨(R u65 Z221 65),Z1064,(R u98 Z2148 98),Z3594⟩,⟨Z396,Z1234,(R u127 Z2411 127),Z3908⟩,⟨Z648,Z1541,Z2747,(R (R Z4120 u43 43) u107 107)⟩,⟨Z794,(R u34 Z1924 34),(R u127 Z3153 127),Z794⟩⟩,⟨⟨Z276,(R u82 Z1114 82),Z2267,Z3665⟩,⟨(R u65 Z446 65),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2465,Z3940⟩,⟨Z700,(R u98 Z1735 98),Z2794,Z700⟩,⟨Z816,Z1985,(R Z3225 u128 128),Z816⟩⟩,⟨⟨Z320,Z1162,Z2326,Z3761⟩,⟨(R u91 Z541 91),Z1481,(R u115 Z2627 115),Z3972⟩,⟨Z726,(R u98 Z1828 98),(R u127 Z2852 127),Z726⟩,⟨(R u82 Z910 82),Z2031,Z3337,(R u82 Z910 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u115 Z950 115),Z2043,Z3397⟩,⟨Z331,(R Z1181 u95 95),Z2333,Z3800⟩,⟨(R u91 Z555 91),(R Z1495 u95 95),(R (R u115 Z2645 115) u123 123),(R (R Z4023 u43 43) u107 107)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1839 98),(R (R Z2884 u55 55) u64 64),(R (R Z750 u31 31) u47 47)⟩⟩,⟨⟨Z173,(R u82 Z1009 82),Z2062,Z3505⟩,⟨Z352,Z1223,Z2367,Z3878⟩,⟨(R Z617 u92 92),Z1528,(R (R Z2724 u55 55) u61 61),Z4074⟩,⟨Z783,Z1892,(R u57 Z2971 57),Z783⟩⟩,⟨⟨(R u65 Z232 65),(R Z1074 u81 81),(R u98 Z2160 98),Z3615⟩,⟨Z403,(R u91 Z1273 91),(R u127 Z2428 127),Z3918⟩,⟨Z658,Z1551,Z2753,Z4136⟩,⟨Z805,(R u98 Z1942 98),(R Z3175 u121 121),Z805⟩⟩,⟨⟨Z289,Z1126,(R (R Z2297 u47 47) u61 61),Z3686⟩,⟨Z459,Z1411,Z2474,Z3951⟩,⟨Z713,(R u115 Z1778 115),(R Z2804 u114 114),Z713⟩,⟨Z821,Z2008,(R u127 Z3255 127),Z821⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u115 (R u91 Z961 91) 115),Z2047,Z3456⟩,⟨Z335,Z1192,Z2343,Z3826⟩,⟨Z575,Z1500,(R u124 (R u115 Z2678 115) 124),Z4030⟩,⟨Z763,Z1852,(R Z2906 u128 128),Z763⟩⟩,⟨⟨(R Z191 u66 66),Z1038,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3538⟩,⟨Z380,Z1227,Z2371,Z3896⟩,⟨Z628,Z1533,Z2731,Z4105⟩,⟨Z787,(R Z1900 u97 97),(R (R Z3016 u114 114) u121 121),Z787⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1093 18),Z2236,Z3620⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),(R (R Z2456 u47 47) u64 64),Z3928⟩,⟨Z664,(R (R Z1631 u31 31) u64 64),(R Z2778 u50 50),Z4161⟩,⟨Z809,(R u98 Z1949 98),(R (R Z3200 u61 61) u64 64),Z809⟩⟩,⟨⟨Z308,(R Z1152 u55 55),Z2304,Z3735⟩,⟨(R Z509 u66 66),(R (R Z1469 u31 31) u61 61),(R Z2484 u128 128),Z3960⟩,⟨Z718,(R u34 Z1801 34),(R u127 Z2840 127),Z718⟩,⟨Z825,Z2014,Z3319,Z825⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z972 18),Z2054,Z3464⟩,⟨Z342,Z1212,Z2357,Z3831⟩,⟨Z600,Z1504,(R u124 (R u115 Z2682 115) 124),Z4056⟩,⟨(R Z775 u95 95),Z1868,(R Z2911 u128 128),(R Z775 u95 95)⟩⟩,⟨⟨(R u1 Z205 1),Z1057,(R u34 Z2134 34),Z3582⟩,⟨Z389,Z1231,Z2378,Z3903⟩,⟨Z645,Z1538,Z2743,(R (R Z4114 u43 43) u107 107)⟩,⟨Z791,(R u34 Z1910 34),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z791⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1108 82),Z2262,Z3639⟩,⟨(R u65 Z437 65),(R Z1337 u92 92),(R (R Z2460 u47 47) u64 64),Z3935⟩,⟨Z680,(R (R Z1656 u95 95) u128 128),Z2787,Z680⟩,⟨Z813,(R (R Z1979 u47 47) u55 55),Z3221,Z813⟩⟩,⟨⟨Z316,Z1156,Z2323,Z3756⟩,⟨Z517,Z1478,Z2488,Z3969⟩,⟨Z722,(R u34 Z1815 34),(R u127 Z2847 127),Z722⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2021,Z3328,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z997 82),Z2058,Z3489⟩,⟨Z347,Z1216,Z2362,Z3868⟩,⟨Z613,Z1514,Z2700,Z4067⟩,⟨Z779,Z1881,(R u57 Z2922 57),Z779⟩⟩,⟨⟨(R u65 Z225 65),Z1065,(R u98 Z2151 98),Z3595⟩,⟨Z399,Z1235,(R u127 Z2416 127),Z3909⟩,⟨Z650,Z1542,Z2748,(R (R Z4123 u43 43) u107 107)⟩,⟨Z795,(R u98 Z1932 98),(R u127 Z3154 127),Z795⟩⟩,⟨⟨Z277,(R u82 Z1115 82),(R u124 Z2268 124),Z3670⟩,⟨(R u65 Z447 65),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2466,Z3945⟩,⟨Z701,(R u98 Z1736 98),Z2795,Z701⟩,⟨Z817,Z1986,(R Z3226 u128 128),Z817⟩⟩,⟨⟨Z322,(R Z1176 u95 95),Z2327,Z3762⟩,⟨Z543,Z1490,(R u115 Z2630 115),Z3976⟩,⟨(R Z746 u47 47),(R u98 Z1829 98),Z2859,(R Z746 u47 47)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2039,Z3339,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u91 Z951 91),Z2044,Z3399⟩,⟨Z332,Z1182,Z2336,Z3801⟩,⟨(R Z560 u107 107),(R Z1496 u95 95),(R (R u115 Z2646 115) u123 123),Z4024⟩,⟨Z754,(R u98 Z1840 98),Z2888,Z754⟩⟩,⟨⟨Z184,(R u82 Z1012 82),Z2063,Z3517⟩,⟨Z353,Z1224,Z2368,Z3879⟩,⟨Z618,Z1529,(R (R Z2726 u55 55) u61 61),Z4075⟩,⟨Z784,Z1893,(R u124 Z3003 124),Z784⟩⟩,⟨⟨(R u65 Z233 65),Z1076,(R u98 Z2161 98),Z3617⟩,⟨Z404,(R (R Z1286 u81 81) u121 121),(R Z2430 u107 107),Z3919⟩,⟨Z659,Z1552,Z2755,Z4137⟩,⟨Z806,(R u98 Z1943 98),Z3177,Z806⟩⟩,⟨⟨Z293,Z1129,(R (R Z2299 u47 47) u61 61),Z3688⟩,⟨Z486,(R (R Z1418 u27 27) u60 60),Z2476,Z3952⟩,⟨Z715,(R u115 Z1791 115),(R Z2805 u114 114),Z715⟩,⟨Z822,Z2009,(R u127 Z3260 127),Z822⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u115 (R u91 Z963 91) 115),Z2051,Z3458⟩,⟨Z336,Z1202,Z2345,Z3827⟩,⟨Z595,Z1501,(R u115 Z2679 115),Z4053⟩,⟨(R Z771 u95 95),Z1854,(R Z2907 u128 128),(R Z771 u95 95)⟩⟩,⟨⟨Z194,Z1039,Z2117,Z3540⟩,⟨Z382,Z1228,Z2374,Z3897⟩,⟨Z631,Z1534,Z2734,Z4109⟩,⟨Z788,(R Z1901 u97 97),(R u124 Z3111 124),Z788⟩⟩,⟨⟨Z244,(R u18 Z1095 18),Z2241,Z3632⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),(R Z2457 u47 47),(R (R Z3929 u43 43) u107 107)⟩,⟨Z666,Z1646,Z2781,Z4164⟩,⟨Z810,(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64),Z810⟩⟩,⟨⟨Z309,(R (R Z1153 u31 31) u55 55),Z2306,Z3739⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u61 61),(R Z2485 u128 128),Z3963⟩,⟨Z719,(R u34 Z1810 34),(R u127 Z2841 127),Z719⟩,⟨Z826,Z2017,Z3321,Z826⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z974 18),Z2055,Z3465⟩,⟨Z343,Z1213,Z2358,Z3832⟩,⟨Z604,Z1510,(R u124 Z2690 124),Z4060⟩,⟨(R Z776 u95 95),(R Z1874 u33 33),(R u59 (R u57 Z2914 57) 59),(R Z776 u95 95)⟩⟩,⟨⟨(R u1 Z211 1),Z1058,(R u34 Z2137 34),Z3589⟩,⟨Z391,Z1232,Z2379,Z3906⟩,⟨Z646,Z1539,Z2744,(R (R Z4115 u43 43) u107 107)⟩,⟨Z792,(R u34 Z1916 34),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z792⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1109 82),(R u124 Z2265 124),Z3641⟩,⟨(R u65 Z440 65),(R u91 Z1381 91),Z2462,Z3936⟩,⟨Z694,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2788,Z694⟩,⟨Z814,(R (R Z1982 u47 47) u55 55),Z3222,Z814⟩⟩,⟨⟨Z317,Z1158,Z2324,Z3758⟩,⟨(R (R Z536 u27 27) u43 43),Z1479,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),(R (R Z3970 u43 43) u107 107)⟩,⟨Z723,(R u98 Z1826 98),(R u127 (R u115 Z2849 115) 127),Z723⟩,⟨(R u82 Z906 82),Z2025,Z3331,(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z999 82),Z2059,Z3491⟩,⟨Z349,Z1217,Z2363,Z3873⟩,⟨(R Z614 u92 92),Z1515,Z2710,(R (R Z4068 u43 43) u107 107)⟩,⟨Z780,Z1882,(R u59 (R u57 Z2927 57) 59),Z780⟩⟩,⟨⟨(R u65 Z226 65),Z1069,(R u98 Z2154 98),Z3596⟩,⟨Z400,(R u91 Z1262 91),(R u127 Z2418 127),Z3913⟩,⟨Z652,Z1545,Z2749,Z4124⟩,⟨Z796,(R u98 Z1936 98),(R u127 Z3164 127),Z796⟩⟩,⟨⟨Z281,(R u82 Z1119 82),(R u124 Z2269 124),Z3680⟩,⟨(R u65 Z449 65),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2468,Z3946⟩,⟨Z703,(R u98 Z1739 98),Z2799,Z703⟩,⟨Z818,Z2005,(R Z3227 u128 128),Z818⟩⟩,⟨⟨Z328,(R Z1177 u95 95),Z2328,Z3763⟩,⟨(R u91 Z544 91),Z1491,(R (R u115 Z2641 115) u123 123),Z3977⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1836 98),(R (R Z2880 u55 55) u64 64),(R (R Z747 u31 31) u47 47)⟩,⟨Z917,Z2040,Z3375,Z917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
