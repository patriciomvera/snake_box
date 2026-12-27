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
private def s2050604 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119859653066816) (lf 90119) (lf 90119)) (lf 127005338443943) (lf 15906513101) (lf 3293443)) (node (node (lf 25840603750411) (lf 131957099724906) (lf 25840603750411) (lf 25840603750411)) (lf 96218744414351) (lf 53332287332377) (lf 3244363)) (node (lf 87421443301523) (lf 16711688375) (lf 1695903) (lf 15369109520)) (node (lf 10805829787) (lf 680003) (lf 132507057873069) (lf 1335363))) (node (node (node (lf 4764917767) (lf 2031683) (lf 4764917767) (lf 4764917767)) (lf 11879653513) (lf 1712209) (lf 3424537)) (node (lf 113811198697611) (lf 106114751783085) (lf 136903761928345) (lf 3318163)) (node (lf 10805780629) (lf 1414163272303001626) (lf 128658163130530) (lf 123155503644696)) (node (lf 35736342732825) (lf 1630279) (lf 1657386792259289136) (lf 2031651))) (node (node (node (lf 92919001391241) (lf 1884374) (lf 92919001391241) (lf 92919001391241)) (lf 102816082649227) (lf 132505178579089) (lf 3162411)) (node (lf 114909770817677) (lf 7084346957107568115856) (lf 53332555817037) (lf 3285391)) (node (lf 87421711769747) (lf 68723570860061) (lf 62129453998121) (lf 123155772080156)) (node (lf 8264866511433774596240) (lf 7047028745) (lf 679987) (lf 131953073193006))) (node (node (node (lf 13624500363) (lf 131956428636256) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 5973385299) (lf 3375425)) (node (lf 12013723795) (lf 1482931) (lf 123709890863261) (lf 3383707)) (node (lf 121506572230797) (lf 106115557073053) (lf 1630362445917274154) (lf 119857371365406)) (node (lf 827433) (lf 99740291179273090748661770) (lf 2072701) (lf 16912924796)))) (node (node (node (node (lf 1204359) (lf 15436611648) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 1695823) (lf 3514795)) (node (node (lf 43432789794823) (lf 138554572243056) (lf 43432789794823) (lf 43432789794823)) (lf 96218677297294) (lf 136903762043093) (lf 3408207)) (node (lf 100615985488019) (lf 12953493657) (lf 1585320401323098192) (lf 16644177936)) (node (lf 1318945) (lf 696387) (lf 139104396091597) (lf 1753251))) (node (node (node (lf 13355786375) (lf 123159127523406) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 53331750412305) (lf 3359007)) (node (lf 7600842271574581174410) (lf 97318524493969) (lf 9150593986187843141784) (lf 3473761)) (node (lf 14563877001) (lf 103916399648923) (lf 1876195) (lf 16644243480)) (node (lf 35736342700049) (lf 127008023060679) (lf 132506789224625) (lf 12215238702))) (node (node (node (lf 1812062219) (lf 16913186940) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 132506252353681) (lf 3359023)) (node (lf 7674638247921714299016) (lf 8855301943827363070096) (lf 68725718605901) (lf 3482023)) (node (lf 120409073885339) (lf 68723839311901) (lf 132506789404841) (lf 131951865233436)) (node (lf 8265006124671490523280) (lf 15638012103) (lf 139104933028053) (lf 12886392896))) (node (node (node (lf 95117487743115) (lf 1884389) (lf 95117487743115) (lf 95117487743115)) (lf 15906349229) (lf 16443416787) (lf 3522881)) (node (lf 10182981059645553156114) (lf 2007221) (lf 8265136760400524181660) (lf 9663963152)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 1062978719843958954) (lf 128653464518686)) (node (lf 10773348927599370633250) (lf 981897982156300426) (lf 1711436585126035516) (lf 14362820666)))) (node (node (node (node (lf 1335443) (lf 138551351017536) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1504246261309063182) (lf 3326221)) (node (lf 87420906365067) (lf 35737416622097) (lf 136903762043081) (lf 3211601)) (node (lf 118209782145159) (lf 16711688361) (lf 15101305049) (lf 10939990040)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 9298240007368016167116) (lf 1335397))) (node (node (node (lf 11208417415) (lf 128656685744206) (lf 11208417415) (lf 11208417415)) (lf 58827026554891) (lf 62128917192721) (lf 3490079)) (node (lf 82209907356971112272592904) (lf 132503030849681) (lf 50033349713947) (lf 3178857)) (node (lf 50029859676187) (lf 103366643826842) (lf 128108608643271) (lf 10940022812)) (node (lf 88521357631641) (lf 963883583378350214) (lf 132506722107568) (lf 113261375242286))) (node (node (node (lf 9597722763) (lf 15436824666) (lf 9597722763) (lf 9597722763)) (lf 4094009387) (lf 8855446076609906933904) (lf 3522863)) (node (lf 1543675923) (lf 102816619602099) (lf 68725987057693) (lf 3449251)) (node (lf 8043492070650799079562) (lf 106115557187741) (lf 136905372803241) (lf 10940039198)) (node (lf 1368227) (lf 14027399305) (lf 1135043461982748852) (lf 14631223386))) (node (node (node (lf 112711552966797) (lf 2031717) (lf 112711552966797) (lf 112711552966797)) (lf 26941189349391) (lf 14832803989) (lf 3227973)) (node (lf 117108525703317) (lf 12282388631) (lf 1843415) (lf 102264245534736)) (node (lf 8117414155484147122316) (lf 175926223011888) (lf 68727060930667) (lf 11677319203)) (node (lf 1876137) (lf 7315529805) (lf 139104597278908) (lf 15436562490)))) (node (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (lf 1384615) (lf 114912858300559) (lf 3424531)) (node (lf 113809185431687) (lf 62126769446957) (lf 136903762026649) (lf 3359067)) (node (lf 48929945346069) (lf 1116998272785121432) (lf 15101206689) (lf 105563317338136)) (node (lf 35736342749201) (lf 1745101) (lf 1974385) (lf 15704342563))) (node (node (node (lf 22541666164743) (lf 14631485530) (lf 22541666164743) (lf 22541666164743)) (lf 129204361732267) (lf 132506252353743) (lf 3309861)) (node (lf 97316511015053) (lf 106114751733905) (lf 1558295504352788506) (lf 3391851)) (node (lf 50029859659795) (lf 35738222026805) (lf 127558852821158) (lf 105563585773596)) (node (lf 106113677910161) (lf 7047028807) (lf 958515) (lf 11677769774))) (node (node (node (lf 11476787339) (lf 138553095848026) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 120410953392339) (lf 3506491)) (node (lf 82814444134824463330082835) (lf 819754100241744018) (lf 139103053766813) (lf 3391869)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 1925227) (lf 105563719991326)) (node (lf 368675) (lf 50033081294923) (lf 16712114409) (lf 1884342))) (node (node (node (lf 17043571204107) (lf 15705358442) (lf 17043571204107) (lf 17043571204107)) (lf 1360112928808026126) (lf 14564384919) (lf 3162439)) (node (lf 1237015) (lf 12282405017) (lf 1794255) (lf 14362476560)) (node (lf 1288047087694594070) (lf 12953559217) (lf 110016382146554406048989228) (lf 12482723875)) (node (lf 1026919682631073954) (lf 14832738507) (lf 3187075) (lf 138550948364346))))) (node (node (node (node (node (lf 548871) (lf 123158187999296) (lf 548871) (lf 548871)) (lf 127005875314855) (lf 14027432077) (lf 3326211)) (node (node (lf 43432789794827) (lf 16644915306) (lf 43432789794827) (lf 43432789794827)) (lf 96768768688294) (lf 53332287234073) (lf 3293515)) (node (lf 87421443301511) (lf 12282306713) (lf 1008926177661403294) (lf 15436218384)) (node (lf 10671579287) (lf 811075) (lf 139104127639757) (lf 13825064995))) (node (node (node (lf 4765048839) (lf 16912449603) (lf 4765048839) (lf 4765048839)) (lf 15637815465) (lf 53331750412365) (lf 3391773)) (node (lf 96217938911367) (lf 97318524526737) (lf 9150593986187843240136) (lf 3375457)) (node (lf 14563877013) (lf 1414163272302936090) (lf 860261) (lf 15369175064)) (node (lf 53328528777241) (lf 43435608825863) (lf 132507057856721) (lf 2031779))) (node (node (node (lf 110511187435657) (lf 15705227370) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 132506252353737) (lf 3244331)) (node (lf 114910844559501) (lf 8855301943827497320616) (lf 68725987057755) (lf 3375473)) (node (lf 102815008792731) (lf 35738221977629) (lf 1621353596925313064) (lf 15369207836)) (node (lf 8265006124671624773784) (lf 99135754527527676485877768) (lf 6644457523) (lf 16644423726))) (node (node (node (lf 7453250302387237781643) (lf 16644833376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686285) (lf 6241853525) (lf 3408193)) (node (lf 12013756563) (lf 12685058227) (lf 139103322218653) (lf 83572547584016)) (node (lf 121506572181645) (lf 139101174472877) (lf 1630361895557480490) (lf 123155906297886)) (node (lf 434221) (lf 129206375243915) (lf 1711436585663037532) (lf 105565599039546)))) (node (node (node (node (lf 1335431) (lf 128655746220096) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 44535523139599) (lf 3547567)) (node (node (lf 43433863536647) (lf 16913465468) (lf 43433863536647) (lf 43433863536647)) (lf 1450033) (lf 123709622509769) (lf 3457359)) (node (lf 118209782145171) (lf 16711688373) (lf 1585320401323098144) (lf 138548129792016)) (node (lf 18144022470681) (lf 827465) (lf 139104396091565) (lf 14630469667))) (node (node (node (lf 10134610055) (lf 13825253454) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 62127843434513) (lf 3408159)) (node (lf 7600842271574581174406) (lf 132503030849705) (lf 9150593986187708924056) (lf 3490145)) (node (lf 7969714099905612644488) (lf 102816351084699) (lf 1908965) (lf 138548666662936)) (node (lf 53328528744465) (lf 127008023109831) (lf 132506990739664) (lf 102266258800686))) (node (node (node (lf 2885804043) (lf 123159932829786) (lf 2885804043) (lf 2885804043)) (lf 8633859947400709554314) (lf 8265082710607389065360) (lf 3408175)) (node (lf 7674638256168252850316) (lf 1466419) (lf 68725718605853) (lf 3506545)) (node (lf 102815008776331) (lf 95509714816837451367415836) (lf 136904835915977) (lf 16644276252)) (node (lf 319523) (lf 13490512009) (lf 139104933028021) (lf 1491011))) (node (node (node (lf 112711552835723) (lf 15705350250) (lf 112711552835723) (lf 112711552835723)) (lf 15906218125) (lf 14832836821) (lf 3547567)) (node (lf 86321931657363) (lf 12685058197) (lf 9298167940976811344028) (lf 10939924496)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 129758144315562) (lf 131951999451166)) (node (lf 1417379) (lf 1679437) (lf 139104664527069) (lf 119859250413626)))) (node (node (node (node (lf 89070240874630) (lf 13825065027) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 1504246261309030414) (lf 3244303)) (node (lf 96216999387275) (lf 62126769446959) (lf 136903762043033) (lf 3178841)) (node (lf 6715326495144419672198) (lf 16711688345) (lf 15101305041) (lf 95667712540696)) (node (lf 18144022437905) (lf 1679561) (lf 8855504637150434525356) (lf 1876131))) (node (node (node (lf 13356032135) (lf 131955220676686) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 101553901283135817486237712) (lf 3522847)) (node (lf 82209907429036952849072140) (lf 106114751766673) (lf 1558296054712647754) (lf 3211625)) (node (lf 50029725442067) (lf 103366643761306) (lf 128108608643239) (lf 95667980976156)) (node (lf 88521357631633) (lf 1646665) (lf 1085497268139327664) (lf 14362722350))) (node (node (node (lf 10403029131) (lf 128657491050586) (lf 10403029131) (lf 10403029131)) (lf 4094042157) (lf 1728595) (lf 3326257)) (node (lf 1812127763) (lf 100617462112403) (lf 139103322218715) (lf 3187075)) (node (lf 8043618172539877081226) (lf 139101174472891) (lf 8855486620552901755048) (lf 95668115193886)) (node (lf 1400995) (lf 15638143177) (lf 1117027413064843444) (lf 15033876576))) (node (node (node (lf 918828891648401546) (lf 2031845) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417126) (lf 16443416725) (lf 3260741)) (node (lf 810733705035423890) (lf 12282290327) (lf 1843407) (lf 105562780467216)) (node (lf 8117414157133615890572) (lf 175926223011872) (lf 62129722712141) (lf 11678277678)) (node (lf 1482925) (lf 5436448781) (lf 139104060407996) (lf 128655343566906)))) (node (node (node (node (lf 2617368583) (lf 1884227) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 14027448519) (lf 3326229)) (node (lf 96217938927759) (lf 62126769446953) (lf 136904298930377) (lf 3391835)) (node (lf 48929945346057) (lf 1531963) (lf 1013430876934635680) (lf 113259898847256)) (node (lf 53328528793617) (lf 1876173) (lf 1657386792527921232) (lf 15704809578))) (node (node (node (lf 40133852209159) (lf 15034138720) (lf 40133852209159) (lf 40133852209159)) (lf 102815948431499) (lf 132505178595473) (lf 3326245)) (node (lf 114908697059469) (lf 132504104607913) (lf 14832853147) (lf 3539307)) (node (lf 32437673615371) (lf 35738222026781) (lf 127558852591782) (lf 113260167282716)) (node (lf 88521223381137) (lf 5973352521) (lf 7852417075) (lf 15369355310))) (node (node (node (lf 13624270987) (lf 15369764960) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 119860996235410) (lf 3522875)) (node (lf 10403094675) (lf 837768498751226002) (lf 139103322218709) (lf 3416479)) (node (lf 103914654638235) (lf 139100906021037) (lf 59930564976683) (lf 10603749406)) (node (lf 434211) (lf 58829979639883) (lf 16712114393) (lf 15704965226))) (node (node (node (lf 25840603766799) (lf 16108011632) (lf 25840603766799) (lf 25840603766799)) (lf 97318524510375) (lf 14430036119) (lf 3342663)) (node (lf 17044108140563) (lf 16711606453) (lf 1794207) (lf 119856431841296)) (node (lf 1288047087694594062) (lf 106115489988768) (lf 110016824868412175078228012) (lf 12483584058)) (node (lf 1368103) (lf 15906480331) (lf 3195139) (lf 12885450816))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885729344) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059360903) (lf 15906611405) (lf 3350935)) (node (node (lf 43433863536651) (lf 138554169589866) (lf 43433863536651) (lf 43433863536651)) (lf 96768768688270) (lf 1549287205720621080) (lf 3342667)) (node (lf 100615582834823) (lf 16711606441) (lf 1843297) (lf 128652524994576)) (node (lf 10671579279) (lf 598083) (lf 139104127639725) (lf 13825761358))) (node (node (node (lf 10134560903) (lf 14362984526) (lf 10134560903) (lf 10134560903)) (lf 1384585) (lf 53331750412361) (lf 3490077)) (node (lf 113811198697607) (lf 132503030849709) (lf 8265118743802991411352) (lf 3408225)) (node (lf 10805780617) (lf 1414162721943142426) (lf 893029) (lf 15436283928)) (node (lf 35736342732817) (lf 1468213065706651654) (lf 132507057856689) (lf 16912449571))) (node (node (node (lf 900812294652502150) (lf 16107880560) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361715851) (lf 123709085524113) (lf 3309867)) (node (lf 6493974569610265067656) (lf 8855301943827497320592) (lf 53332555816989) (lf 3408241)) (node (lf 102814874558611) (lf 68723839311925) (lf 136905372803303) (lf 15436316700)) (node (lf 8265006124671624773776) (lf 14027399367) (lf 2007157) (lf 138550143057966))) (node (node (node (lf 9887797121271134789642) (lf 138553498501216) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15906250925) (lf 7852466261) (lf 3473729)) (node (lf 14161436819) (lf 16443154611) (lf 139103053717661) (lf 85771570872336)) (node (lf 121508719730837) (lf 139101174472861) (lf 129758144512202) (lf 15369224222)) (node (lf 827437) (lf 129207314800843) (lf 1711436585663037500) (lf 12482797626)))) (node (node (node (node (lf 1204363) (lf 131954281152576) (lf 1204363) (lf 1204363)) (lf 6715398561535624495238) (lf 43435743043599) (lf 3383707)) (node (lf 43433863667727) (lf 35737416622125) (lf 136904298930391) (lf 3490127)) (node (lf 100615985488007) (lf 16711590041) (lf 1585320401323032608) (lf 85772107743256)) (node (lf 18144022470673) (lf 827469) (lf 132507057627309) (lf 14631067738))) (node (node (node (lf 11208351879) (lf 15369617486) (lf 11208351879) (lf 11208351879)) (lf 32438747488267) (lf 62128917192781) (lf 3440927)) (node (lf 7600842271574514024582) (lf 106114751783057) (lf 1794139) (lf 3514795)) (node (lf 1269787) (lf 846779546229620890) (lf 1941733) (lf 86871887822876)) (node (lf 53330676293657) (lf 127007486173319) (lf 132506990739632) (lf 105564793733166))) (node (node (node (lf 2885902347) (lf 14630559834) (lf 2885902347) (lf 2885902347)) (lf 8633913990596238000266) (lf 8855378520966094717072) (lf 3457327)) (node (lf 7674638256168252850312) (lf 3557187603) (lf 68725987057749) (lf 3539313)) (node (lf 120409073868947) (lf 106115557187765) (lf 136904835915945) (lf 138548935098396)) (node (lf 352291) (lf 14564335817) (lf 136905641074869) (lf 13825917006))) (node (node (node (lf 95118293082253) (lf 16107044965) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 16443449557) (lf 3178821)) (node (lf 99516339626131) (lf 16443220149) (lf 9298167940976811278492) (lf 95667175669776)) (node (lf 8117414157133615939732) (lf 9298023808193998979228) (lf 129207784521898) (lf 16644292638)) (node (lf 1417385) (lf 5436448843) (lf 139104597410012) (lf 123157785346106)))) (node (node (node (node (lf 1105927) (lf 1753155) (lf 1105927) (lf 1105927)) (lf 7046766631) (lf 1504245711217672206) (lf 3457297)) (node (lf 113809185431691) (lf 62125695688721) (lf 136904298930389) (lf 3211609)) (node (lf 7895918115861830975622) (lf 16711491737) (lf 15101304993) (lf 12215058456)) (node (lf 35736342749209) (lf 1745097) (lf 9298226494919463764140) (lf 1884195))) (node (node (node (lf 7305658333200028598407) (lf 16644685902) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90068884532266470469812234) (lf 132505178595533) (lf 3178789)) (node (lf 82209907429036952849072136) (lf 132504104607917) (lf 1558296054712647706) (lf 3342697)) (node (lf 50031738724379) (lf 102816283967642) (lf 127008828350631) (lf 12215091228)) (node (lf 106113677910173) (lf 5436416071) (lf 958563) (lf 119858445107246))) (node (node (node (lf 13624254603) (lf 131956025983066) (lf 13624254603) (lf 13624254603)) (lf 7315267629) (lf 6107603027) (lf 3359035)) (node (lf 3422740499) (lf 102816485367955) (lf 139103053766869) (lf 3219847)) (node (lf 1286173) (lf 103916399665309) (lf 9150634525732254580904) (lf 12215107614)) (node (lf 1466531) (lf 15638012041) (lf 1135041811574325428) (lf 1491045))) (node (node (node (lf 918828892453707914) (lf 16912449637) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899417102) (lf 9003002018649834406036) (lf 3293509)) (node (lf 954862087250813074) (lf 100617260679318) (lf 1843359) (lf 9664225296)) (node (lf 1302559) (lf 1441187618913386528) (lf 68727060930637) (lf 1490979)) (node (lf 1876141) (lf 7315628109) (lf 1139544861982818492) (lf 131953878499386)))) (node (node (node (node (lf 4764852231) (lf 15704342595) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 13893197967) (lf 3211543)) (node (lf 113811198713999) (lf 62126769446929) (lf 123709622395033) (lf 3490139)) (node (lf 10330320810210796666888) (lf 33539064422427) (lf 1859683) (lf 14362542104)) (node (lf 53330676293663) (lf 1876181) (lf 1657386792527921200) (lf 16107044899))) (node (node (node (lf 40133852274697) (lf 1753189) (lf 40133852274697) (lf 40133852274697)) (lf 129205167038635) (lf 132506252353741) (lf 3162407)) (node (lf 114909770817679) (lf 132503030800529) (lf 1810525) (lf 3244397)) (node (lf 50029859659787) (lf 68723839311931) (lf 127008761233574) (lf 14362574876)) (node (lf 106113677893777) (lf 7047094345) (lf 811091) (lf 15436464174))) (node (node (node (lf 11476885643) (lf 15436873824) (lf 11476885643) (lf 11476885643)) (lf 11611234445) (lf 119861130453138) (lf 3326269)) (node (lf 12013707411) (lf 1482805) (lf 123709890928797) (lf 3506557)) (node (lf 121506840682651) (lf 139100906021021) (lf 1630362445917470794) (lf 113260301500446)) (node (lf 368681) (lf 50033081278475) (lf 16712016089) (lf 16107618416))) (node (node (node (lf 43432789811215) (lf 2031846) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510351) (lf 972895731106496662) (lf 3424585)) (node (lf 17044108140551) (lf 12953510057) (lf 1761487) (lf 123154966773776)) (node (lf 1288047087694561294) (lf 581699) (lf 139104396091627) (lf 12885426211)) (node (lf 1324080283297005574) (lf 13758980237) (lf 3227907) (lf 113262583201856))))) (node (node (node (node (node (lf 1138823) (lf 15369502784) (lf 1138823) (lf 1138823)) (lf 127005875364007) (lf 15906480269) (lf 3482023)) (node (node (lf 25840603750407) (lf 16644964464) (lf 25840603750407) (lf 25840603750407)) (lf 96768768655502) (lf 123709622509781) (lf 3359055)) (node (lf 118209782161559) (lf 16711606425) (lf 53332555800657) (lf 131951059927056)) (node (lf 720663361889681550) (lf 630851) (lf 130307900154029) (lf 1753123))) (node (node (node (lf 11208302727) (lf 119860592590926) (lf 11208302727) (lf 11208302727)) (lf 1908905) (lf 62128917192783) (lf 3522845)) (node (lf 7600770206283894702214) (lf 106114751783081) (lf 9150593986187843240088) (lf 3440993)) (node (lf 14563942553) (lf 103916399648939) (lf 958565) (lf 131951596797976)) (node (lf 53330676293661) (lf 127007486189767) (lf 132507057660081) (lf 16912769148))) (node (node (node (lf 5033271307) (lf 2031830) (lf 5033271307) (lf 5033271307)) (lf 129205167022219) (lf 132505178546321) (lf 3326251)) (node (lf 7674566190327676371080) (lf 8855301943827497287824) (lf 68725718605909) (lf 3457393)) (node (lf 102814874558603) (lf 68723839311917) (lf 132506789404873) (lf 128653330300956)) (node (lf 8265006124671624741008) (lf 14564270279) (lf 8389566517) (lf 12483739706))) (node (node (node (lf 86321394720907) (lf 1884261) (lf 86321394720907) (lf 86321394720907)) (lf 12684992653) (lf 5973385237) (lf 3506497)) (node (lf 29138736029715) (lf 1548469) (lf 139103053652125) (lf 86871082516496)) (node (lf 121508719730829) (lf 139100905971869) (lf 129758144512170) (lf 15436333086)) (node (lf 827445) (lf 129207314768011) (lf 1711436585662906428) (lf 113262180548666)))) (node (node (node (node (lf 1335435) (lf 16644571200) (lf 1335435) (lf 1335435)) (lf 8486322024707362447522) (lf 1504246261309063238) (lf 3195149)) (node (lf 81605370651179753903570950) (lf 35737416622121) (lf 123709622509721) (lf 3539279)) (node (lf 118209782210711) (lf 12953395353) (lf 1585320401054597152) (lf 86871619387416)) (node (lf 35736342749213) (lf 827477) (lf 139104127393965) (lf 15033720928))) (node (node (node (lf 13355835527) (lf 15436726350) (lf 13355835527) (lf 13355835527)) (lf 58827831894059) (lf 62128917192777) (lf 3473695)) (node (lf 1187857) (lf 132504104607919) (lf 51133398212635) (lf 3539297)) (node (lf 32437673631771) (lf 103366643826858) (lf 2007269) (lf 10469269532)) (node (lf 53330676293649) (lf 127008023044231) (lf 132506990543024) (lf 11677491246))) (node (node (node (lf 5033385995) (lf 15369715802) (lf 5033385995) (lf 5033385995)) (lf 1417261) (lf 8855446076609906966672) (lf 3506479)) (node (lf 7674638256168252833928) (lf 3959840787) (lf 68725987057741) (lf 3252619)) (node (lf 120409073868939) (lf 106115557187757) (lf 136905372803273) (lf 10603487262)) (node (lf 811043) (lf 15638077641) (lf 139104664330421) (lf 1753270))) (node (node (node (lf 112710479126669) (lf 16108003440) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 16443482325) (lf 3195205)) (node (lf 99516339658901) (lf 12282388647) (lf 1843419) (lf 12214992912)) (node (lf 8117414157133615939724) (lf 1581121) (lf 1941613) (lf 138549069316126)) (node (lf 1482921) (lf 6241755211) (lf 139104597409980) (lf 15369453626)))) (node (node (node (node (lf 2617319431) (lf 14630469699) (lf 2617319431) (lf 2617319431)) (lf 11879653543) (lf 14027448523) (lf 3522833)) (node (lf 96216999387271) (lf 35737416605713) (lf 123709622493337) (lf 3277145)) (node (lf 1253401) (lf 864791196094234776) (lf 15101272273) (lf 102264782405656)) (node (lf 53328528793625) (lf 1876169) (lf 9298240007367613317292) (lf 1884323))) (node (node (node (lf 13745036271623) (lf 138552290541646) (lf 13745036271623) (lf 13745036271623)) (lf 102816082665643) (lf 132505178595529) (lf 3227941)) (node (lf 79724190736521) (lf 132503030833297) (lf 1558296054712582170) (lf 3359083)) (node (lf 32437673615379) (lf 1548349) (lf 127558852821190) (lf 102265050841116)) (node (lf 88521357598865) (lf 5973286983) (lf 958547) (lf 123156980039726))) (node (node (node (lf 10403045515) (lf 16644784218) (lf 10403045515) (lf 10403045515)) (lf 7315365933) (lf 6107586579) (lf 3391803)) (node (lf 3422773267) (lf 102816619585683) (lf 139103053766861) (lf 3375485)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 9150666052578913616040) (lf 102265185058846)) (node (lf 1859747) (lf 1663051) (lf 136905641238745) (lf 1876150))) (node (node (node (lf 1171471) (lf 16913309820) (lf 1171471) (lf 1171471)) (lf 1360113478899384334) (lf 14564384967) (lf 3342661)) (node (lf 954862087519248530) (lf 12953510069) (lf 1794263) (lf 113259361976336)) (node (lf 17044242358287) (lf 175926222913568) (lf 68727060930605) (lf 1491107)) (node (lf 1876149) (lf 14027432139) (lf 3162371) (lf 16644522042)))) (node (node (node (node (lf 2617434119) (lf 16107044931) (lf 2617434119) (lf 2617434119)) (lf 1450153) (lf 936862535504150670) (lf 3277079)) (node (lf 96217938911371) (lf 91882494582086001678942224) (lf 136904298930329) (lf 3539291)) (node (lf 10805780631) (lf 1414163272303001642) (lf 126459139874978) (lf 119856968712216)) (node (lf 18143888220177) (lf 125358554317000) (lf 1657386792527724592) (lf 16107462768))) (node (node (node (lf 84122371432583) (lf 1876182) (lf 84122371432583) (lf 84122371432583)) (lf 129204227498123) (lf 123709085556881) (lf 3211559)) (node (lf 114910844559503) (lf 132504104607889) (lf 53332555817045) (lf 3309933)) (node (lf 50031738740763) (lf 68723570860085) (lf 1908841) (lf 119857237147676)) (node (lf 123705863905425) (lf 7047159881) (lf 811059) (lf 128654538260526))) (node (node (node (lf 13624369291) (lf 128657893703776) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 1744981) (lf 3350935)) (node (lf 10403111059) (lf 4094074901) (lf 139103322218701) (lf 3539325)) (node (lf 121506572230805) (lf 106115557138589) (lf 1630362445917470762) (lf 14362591262)) (node (lf 434217) (lf 99739700883462732043010058) (lf 136905574121688) (lf 2031798))) (node (node (node (lf 43433863553039) (lf 16913318012) (lf 43433863553039) (lf 43433863553039)) (lf 97318524477583) (lf 1777753) (lf 3162443)) (node (lf 1252013892092182534) (lf 12953510041) (lf 1761439) (lf 9664503824)) (node (lf 1288046537603203086) (lf 614467) (lf 132507057873101) (lf 12886237248)) (node (lf 100617059377319) (lf 14832771277) (lf 3260675) (lf 14362869824))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223614a829d0f59 0x223437682930de5 0x223e213840e911b 0x18a2448c3cd073d) (w 0x225633088938dc2 0x5e244bc6e10cc1 0x182c3344899827e 0x199a44ec3771137)) (q (w 0x227e31883770c12 0x143a450c6e10c91 0x224c35148a3833a 0x1952453c17d114b) (w 0x225c32446558dc2 0x22a61fb8890912f 0x18ca455c6e10d85 0x1b3c35e46338c16))) (q (q (w 0x15ee1c8857b0ce2 0xcca35ec2430511 0x9d409688ad8456 0x1834314864902f6) (w 0x22be09683328c93 0x1d22458c29306ed 0x18ba459c855098a 0x5ea45ac64d0d92)) (q (w 0x22e60ce88b7827e 0x22ee43d82030fb9 0x1bf245ec22f04e9 0x11245fc19d0332) (w 0x97c2f74027804e 0x195433048c184b6 0xcf41b9831f1187 0x15f42d548c5833a)))) (q (q (q (w 0x181c3268276918f 0x232e10385389193 0x1f2440488cd8a8a 0x233e407880d0f5a) (w 0x5f2468c57d0ac9 0x1a92469c375112a 0x143446ac6d90db6 0x23662a785de91af)) (q (w 0x1aaa46dc7890025 0x237e33388dd8d5a 0x238e1ba88e18a1a 0x1a32345c6c90d15) (w 0x2396327868d8d5a 0x198a473c8a50a19 0x1432474c6d90db6 0xdd2475c6090d56))) (q (q (w 0x23b635586090cce 0x1a8c34cc6e10d31 0x195e36d865691df 0x1e3400948f18c56) (w 0x23ce34c86d68f1b 0x4a3bfc77f0025 0x1dec009478f8f1e 0xe4430286768ef7)) (q (w 0x136c1cf48f58c76 0x9941bd44db89be 0xa0a47bc3630be6 0x181c32648f9840e) (w 0x232646486648c9b 0xe7c3c9c7930025 0x14b429785ec91f7 0x127e24f884691fb))))) (q (q (q (q (w 0x1b32314c8ab0c51 0x19a633485a10c16 0x19423bbc7770025 0xa841bd46518c16) (w 0x240610382f491ff 0x1b62481c4d7073d 0x182431846d98db6 0x18c624987de8c13)) (q (w 0x1e2641f878903f1 0x17ba482c66d0721 0x7e2483c52d0a5e 0x18ea3d3c8770f4e) (w 0xa22302c1e90c0a 0xbbc009863b80ae 0x8dc199832f01c6 0xcc402e832e9213))) (q (q (w 0x24361a983329217 0x104a487c8a10d45 0x15aa306c60d0d0e 0x183435149118486) (w 0x244e37086868c1b 0x1b6c34d49158d46 0x21fc2a28888922f 0x246e345862e9233)) (q (w 0x1514420491d8826 0x152429d491f908a 0x59407b49218402 0x14ea07bc2eb08e2) (w 0x81c14442eb840e 0x1ccc1a487c488e3 0x249644f817c9247 0x18ee120863b0665)))) (q (q (q (w 0x4a3b9c7730025 0x4c442547858f0a 0x90414249278e82 0x139c1b481709253) (w 0x8460e882109257 0x16bc2d683cf0aa9 0xf341e985b08aab 0x24be30386c6925b)) (q (w 0x24c602f856b0a41 0x1d0443284cb1095 0x96c134856a9267 0x1ade37086b6926b) (w 0xdda370c29106ed 0xb5c19849379192 0x24ee10f82c09273 0x165249ec8e906e5))) (q (q (w 0xb9c19845958a5a 0x230c190493f85c2 0x1b4c2fb48c386e6 0x7a400286351283) (w 0x9d444b83748c6b 0x17e42fb80049287 0x17e636c86c48bef 0x83a362c2590499)) (q (w 0xcdc456420f83a2 0x251621b839e915b 0x147a305c60b0cb5 0x1b5a28fc1d70a52) (w 0x17c2b6465b8caa 0xf3c22546d780ba 0x1a1a4a3c5ad0b5e 0x22ae2d086879156)))))) (q (q (q (q (q (w 0x181e36386070cc9 0x240a363c57d0bd9 0x98414244d589aa 0x85c142490384b6) (w 0x252e17285d29293 0x17ca35cc6db0d71 0x16aa4a6c3370ade 0x11bc2f9494f8a8e)) (q (w 0x19fe369867e92a3 0x254e1c883df0cda 0x1c1a4aac5b11019 0xa4c4abc7c10522) (w 0x22344ab495984de 0x256e2b885e892af 0xb224aec5710b3d 0x9841b5495f83e6))) (q (q (w 0x126e24d839e92c3 0x258e2ef82e90ba9 0xb1616381ed0589 0xb1e29f85c50bbd) (w 0x25962ef82270aa5 0x259e17a82190421 0xdea388c7110025 0x2504336496985ce)) (q (w 0xe7a336c391000a 0x14bc4b144438886 0xd3c19949418bbe 0x23d647a81e892d7) (w 0x25b641c81350e79 0x13b2476c8ed0a15 0x143a275c4eb0732 0x1ab436544ed8862)))) (q (q (q (w 0x25be11385de8d97 0x18aa29ac5350a3d 0x23c40bd49718db6 0xf641ee866c91e3) (w 0xf3c1e2853a92e7 0x25de13485ec92eb 0x15724bcc34906e5 0xf2c022497b8ae2)) (q (w 0x89611280298052 0x1f821e5c5450b61 0x25c434d497d867a 0x127424b839e8d37) (w 0x126e24a849a892f 0x12da221c43d0885 0xe7a24ec3db0262 0x25c649685ad0b1a))) (q (q (w 0x5ec452c8a50a1d 0x260603e842912ff 0x11661cf845907d1 0x636371818d0e19) (w 0xa224c1c4c3096d 0x23bc28549499292 0x1a124c3c4b5130b 0x141f086030cbe)) (q (w 0x1aae36586aa8d0b 0x1b2e2878915081d 0x11f24c4c3370665 0x22940bc498b8912) (w 0x2636213859a914b 0x263e10185490a71 0xe424c8c35d0e65 0x23a42f446778cee))))) (q (q (q (q (w 0xcf40d683731327 0x265e210850c932b 0x25e22d1c5a30bbd 0xc824ccc6af1136) (w 0x1aac284499b8682 0x1a1c2cd499d8b36 0x167a4cfc427111e 0x86429c49a1884e)) (q (w 0x14e24d2c54d1347 0x26a62a689a78406 0x178a338c6710721 0xec22fcc59b0bf2) (w 0x26ae29b85390066 0x177a4d6c3ad0a79 0x4fc3d549af8a8a 0x8ac1eb856a9363))) (q (q (w 0x26d609f83249367 0xe424dbc13f096d 0x11042d746758cea 0x104448a850c9373) (w 0x1eaa4dec07d1377 0x264609f81311322 0x1a72306c60d0a1d 0x2664285469d8d5a)) (q (w 0x159403083e89333 0x196c2f349bf8ace 0x27062a285aa8cb7 0x104a4e1c07d02f5) (w 0x24740bd49c58742 0x9a4e3c07d123b 0x75416d40278436 0x8360e8820c8437)))) (q (q (q (w 0x175216dc52f0ba5 0x75c29045d38a5e 0xb660ea82d88a43 0x932124c1d30491) (w 0x74c125424d83a6 0x174629785d08497 0x154a2c9c52d0b25 0x14ac2ab45538a56)) (q (w 0x165e29685968aaf 0x255a2c8c52d0b21 0x74c36245d586de 0x252e297894a8d8b) (w 0xe92119c1cd0465 0xdfc1f043a586fa 0xf7e1bf83de87c3 0x150a11ac1cd0469))) (q (q (w 0x14942bc45438a46 0x72e0e581fc8af3 0x1a12038c0711255 0x75c49841fd86fe) (w 0x24ae1bf89728d0b 0x12484c1eb1211 0x180c00246018c02 0x17ee2fd80048c07)) (q (w 0x122fec5fd0009 0x186406c40058bfe 0x17fe31b81e881b3 0xe420f4c63903d1) (w 0x19cc1c846198cde 0xf0e33e83c28723 0x1882311c6db0c45 0x1b4406c46218da2))))))) (q (q (q (q (q (q (w 0xf0e36883c281b3 0x189230ac6c90c29 0x19ac30b46258d5a 0x189e33586268c2f) (w 0x18f231bc6d30cf1 0x1b4c32046398da6 0x183e36a860e8c7b 0x18622fdc6d50bf5)) (q (w 0x1b3c2fe46198daa 0x17fe36785fe8bfb 0x12320c6cf0ce1 0x1b041c840058d82) (w 0x19ae35086828723 0x19d2300c6a10c01 0x197c308466f8d42 0x186e32f861a8c23))) (q (q (w 0x194a323c65f0c8d 0x197c32e46538cbe 0x180e32f86028cbb 0x4a0e8c1d10025) (w 0x74c00941d783ae 0x7560ea801283a7 0x4a0f5c1eb0025 0x1e44009465f8f02)) (q (w 0x19ce3a880128ce3 0x4a33ac7970025 0x1cc400946798f3e 0x1a0e3d180128cfb) (w 0x4a350c79b0025 0x2c0fc40138dd6 0x3e00781f88017 0x1482008c01103f1)))) (q (q (q (w 0x11a44a541f98a52 0x17602e86848a43 0x266a342c19b1301 0x2c0ea46ad826a) (w 0xcec1b946c1801e 0x1b3e34d817a8d93 0x1054368c91b02f5 0x17c413485928da7)) (q (w 0xd1e1a386048dab 0x127236dc36106f5 0x264c1ba46eb8996 0x1d4619b85e88e63) (w 0x1dca3c0c8f10645 0x1e4600780110016 0x1cc2368c6d10821 0x16ac2d8856f0516))) (q (q (w 0xd4c2f947318a8a 0x1e6e36c85e68f2f 0x103a3cfc4571255 0x13c43d947a38742) (w 0x1ab42dd84b491e3 0x22541b9491b8bce 0x252e1ae85f09263 0x255e2f6856f0b35)) (q (w 0x1afa4b9c02d03a1 0x95c2bcc5790cde 0xad41a7837a8d7f 0x264e2b8859a9303) (w 0x17042db865b0d59 0x1b542f6465b8996 0x15144d546ad8b92 0x266e2c085ac8dab))))) (q (q (q (q (w 0x246e26581351235 0xdda4e4c89d0d99 0x132c25a46698cd2 0xbb42f949cb8262) (w 0x5bc06d80f485db 0xbfc38940f582e6 0x27360ce81970f5a 0x1e424e7c4ff0ea5)) (q (w 0x741d247918f76 0x27462138411111e 0x12400e86030cf5 0x223c20889d108ae) (w 0x274621384b3096e 0x139627284e7073d 0x1eb41b289d38be6 0x1eec0c8819d0e66))) (q (q (w 0x26444e9873293ab 0x273c4c8c7bb0262 0x1a8c34c89cf896e 0x1e424ebc50913a7) (w 0x151c29b49d9856e 0xafc1bd49db8752 0x277e1d4853693bb 0x27861e483c50b55)) (q (w 0x278e2d783cf0b59 0x14ea4f2c2bf0b61 0xd9c3c849e78406 0xff61fe80c693d3) (w 0x179c46ac8d50a15 0x27b61eb841093d7 0xf2629e83c90a71 0x91c4f7c1470665)))) (q (q (q (w 0x14fc1d0853693e3 0x27d611e833293e7 0x15d42cd49f7869e 0x3f404186348aeb) (w 0x94c1a1829b01f6 0xdcc1bb817902f6 0xdca1a1c89b0c66 0x27e635786359136)) (q (w 0x1cc639884210a1a 0x8324fdc2bf0b5d 0xce29c85370066 0x27f617a82e10435) (w 0x16ac10f89d90895 0x153c1cf49d98b5a 0x1244244839e93ff 0x280e2a585369403))) (q (q (w 0x26aa4efc54b13bd 0xe7a1e3c537078e 0x1eca24cc4a10932 0x258a250c7b509ee) (w 0x1ed62a289af08de 0x224623583ff1121 0x28161ca854f12c5 0x258a503c57f0b55)) (q (w 0x87c3c84a098a96 0x17cc2d685cb04c2 0x282e2be86c70a8a 0x28362c289350be5) (w 0xddc3c882b50f59 0x283e4f1828b043e 0x46e05a811b02f9 0x1c4a508c33d06e5)))))) (q (q (q (q (q (w 0xdd2509c197060e 0x175c4ab4a15867a 0xd6c2f949578a7e 0xd5c2f84a178b0a) (w 0x38c16c4a198b96 0x28761978a1b8666 0x287e1ca83cf12c5 0x1dca510c48d0f65)) (q (w 0xb5c17a49399272 0xf2a512c10b1447 0xc143d44a278842 0x27642c08a298f22) (w 0x28144b185cd0732 0x10243dd8545135e 0xb1c2cd4a2b8f86 0x1b64354892f0bc6))) (q (q (w 0x114c4c542c78d4a 0x262e0bc84b501f2 0x42c19b89f10ee5 0x16dc23e85e70222) (w 0x27d23b9c7a908a6 0x4fc3c887ab06b2 0x262c09681310e66 0x9b24c5c54d0a62)) (q (w 0x1eac145806d047a 0xcf449183770baa 0x179c3c887ad066e 0x177c2e283050602) (w 0x1d4c3e282fb1316 0x28241cf492389fe 0x10243dd89bf1246 0x248e25084ad0f86)))) (q (q (q (w 0xe8439987730f55 0x12dc4478131027e 0x1a6448984c30966 0x1dce35286d90d46) (w 0x12d407c845308f9 0xb44198498b82f2 0x8f43c88a0986aa 0x4c409f87330f56)) (q (w 0x1594298898b025a 0x15343b983d70ad6 0x15bc491839912c6 0x18cc34c86d9058e) (w 0x1abc35186a51136 0x1ea426187bb0a1a 0x1d4c3e187c1084e 0x284c3e284a109fe))) (q (q (w 0x13fc3a98a2b0f52 0x1ef43e187b70f66 0x248e1b485f28ee7 0x237c5074a138b0a) (w 0x1bb43d681af0a1a 0x27643c88447056a 0x172c10f842107fe 0x26bc2d685ab097a)) (q (w 0x10242be8a0b0a8a 0x27a2505c7c30f6e 0x28a24f4c5f112de 0x1ccc50989e90b96) (w 0x1e424f4c4bd098a 0x283e2c282fb060a 0x264427383430e65 0x1ebc3dc87bb073e))))) (q (q (q (q (w 0xdcc19b85f30ee2 0x12c44c543439136 0x28a61d983a913a2 0x172418083430f59) (w 0x187c29880ff0bbe 0x2241eb80050aca 0x5ec4c584b70106 0x115c514899102f2)) (q (w 0x1abc31987710f5e 0x283c35186991226 0x13fc3a989cd0a1a 0x1ea425087b313d2) (w 0x282c3e087b7084e 0x1e42002c7c30ee6 0x15ac1a1c2fb047a 0x4fc1eb87ab0c3f))) (q (q (w 0xc1400284b50966 0x14343518699141e 0x1ea427f8753139a 0x282c3e0842713d2) (w 0x1f0c3db84a10f66 0x87c2d640058ee6 0x1ef23b9c57d0aa2 0x9641604005800a)) (q (w 0x154c0f785d28583 0x1647880048aa7 0x1b0c2da86b712f5 0x109c2b8859b0bf2) (w 0x14fc3de85450f82 0x130c3df83db0f86 0x108447545b58942 0x9942f185b10dba)))) (q (q (q (w 0x14322fcc56f0b22 0x1f042138571058e 0x1eb40d685f913b2 0xc1c18087910e26) (w 0xe642e285cd060a 0x258c2ef87a9072a 0x1efc3e184090f76 0x1f142da84a10986)) (q (w 0x1e42163c0050f6e 0x1d4a2dac36706d2 0x4b427f83331362 0x15842de822b0972) (w 0x1b0c34c86b70aba 0x1efc1ed856f0b36 0x17363e084270f66 0x16d42e685d90be9))) (q (q (w 0x14fc25e84c50e66 0x17363de854d0a8a 0xedc489869913a1 0x267c2cd899d0d86) (w 0x273a2fcc42707b6 0x1d4a475c689122e 0x1a9428684ff13aa 0x17e42b789cf122e)) (q (w 0x152c3e084270b9a 0x14fc3d987bd0a8a 0x1efc1ed87710f5e 0xb1c3db84a1000a) (w 0x10843d145cd8f86 0x17ca2fcc5ab0a6e 0x277c1cf87a38b1e 0x172c18285b50f22)))))))) (q (q (q (q (q (q (q (w 0x1ecc3de87a90b92 0x12f426287330bbe 0x140fc84a10f76 0x17343e182c70f6e) (w 0x163c47585f88b6b 0xe7c2e583050f22 0x17e63dd85df0b92 0x1f0421389d30a19)) (q (w 0x1eb42c781ad0bf2 0xc041cf87910e26 0x1ea44ef8305060e 0x177c2e485cb0f66) (w 0x1efc1ed81f90f76 0xb1c3db84a1000a 0x1ef42da85cd0f86 0x11543cf400591e2))) (q (q (w 0x142ee87c2858f 0xaf417d87908b6b 0x1bb42e6c5b1056e 0x108421384290f82) (w 0xcdc4f889388bf3 0x16dc39987ab0bce 0x82c098813f025a 0x1d4c4c184b303f2)) (q (w 0x11dc27f85370a76 0x1a8c34c87a90f66 0x130c28486a50db2 0x15041e1479f88fe) (w 0x19042ff803b0746 0xcfc11986430bfa 0x178c2f383250aee 0x115422b85c10962)))) (q (q (q (w 0x1dc43d787b90b6e 0x1d4201dc3dd07b6 0xcfe2b583330ade 0x178c3d5856f0c3d) (w 0xf5c3d485b70076 0xcfa01dc3db0f7e 0x4b409f87ab0686 0x1f0422085cc867f)) (q (w 0x12d44e1803b0dda 0x1d4c1018197067e 0x1efc23b84ff0a76 0x1b643cf83d707b6) (w 0x1a9c319860b0d32 0x142435786a30d4a 0xfac38985b50bf2 0x1ecc3d48a010926))) (q (q (w 0x11fc25087bb0986 0x275a01dc7c3000a 0x24bc4ab84bd080a 0x1f04213850f0d52) (w 0x1eec500847f0a8a 0x284c399433f8922 0x12da1a1c4bd098a 0x26441a1850b11de)) (q (w 0x7e410185830f22 0xcfc17d85370a76 0x11dc27f8753139a 0xec3e2847f0942) (w 0x1eec50087a90f6e 0x143e187b30922 0x224405680c8867f 0x283412c823f04ba))))) (q (q (q (q (w 0x9c101820b0f22 0x1bb42ee82fb0a76 0x13fc3a989910d0a 0x1efc2c1856b08ee) (w 0x124c19f83d707b6 0x1ecc3d48a010922 0x11fc25084090f76 0x1edc01d87c5000a)) (q (w 0x281a01dc7bd0f86 0x288401d423f8886 0x16ba002c7c3000a 0x24f42f3403b8842) (w 0xd0e4d28032867f 0x1cc21d1c2b70b65 0x109c4c943c3867a 0x8f449a833288ab))) (q (q (w 0x128603680c48923 0x246a258c58b0bdd 0xeac29b45098682 0x241433f83e08a83) (w 0x15442a282108b67 0x160415b85ae8423 0xd0e18383428b6b 0x167a2e6c6ad073d)) (q (w 0xe5427445f98d56 0xa6414d86048bff 0x1906096817a8c3f 0x1aba21ac4351289) (w 0x87c2d84643913a 0x1a9e15a85ae8cff 0x143d884fd0f65 0xd0e2a28342800b)))) (q (q (q (w 0x143a356c22b0ac5 0x82c4d646ed8d56 0x82c1d6853a8e27 0x1d4609e86028e67) (w 0x8323b8c3a71405 0x1aac2d04791842e 0x1eae21884ed0f3f 0x1baa3dbc5cb0be1)) (q (w 0x10142d546eb8d9e 0x175c2d547b9873e 0x13b22ebc5890bda 0x12d2276c4310bf2) (w 0xd7439a45f9826a 0x1eee26184c50fc2 0x26623dec2410665 0x90c19a47bf89a2))) (q (q (w 0x130c4708a148f83 0x1f1601881d28f87 0x179a475c89704e9 0x4ec30148f18b6e) (w 0xd141b94137826e 0x4e409e86008277 0x138426e839e9237 0x24e619c837289bb)) (q (w 0x24f6146828f03d1 0x251619982e30669 0x1f5c008800f0eed 0x255e0a483328eef) (w 0x1e46016827f0f21 0x261a4c5c3550665 0x2c3bb4987898a 0x264604b82868eef)))))) (q (q (q (q (q (w 0xcca4c9c2b10509 0xa9414249998486 0x267e17185f0933b 0x1b1614386c50511) (w 0x8fe24a823f0935 0x14e224ac2b1050d 0x23bc25949ad8402 0xfec1f449b18a16)) (q (w 0x10424e6c56d0ace 0xe542544915922a 0x1f5c3bb44a7894e 0x1b6e15986da8953) (w 0xa20b6c14502d9 0x1dde06380cb0442 0x273e1b0835f0951 0x5ca076c0ed02d9))) (q (q (w 0xa0a06dc16f01b6 0x38c197416d8402 0x9842d749d18666 0x275618784a893a7) (w 0x25924ebc13102f5 0xa122a9c9630aa6 0x169e2ca85a704be 0xdb24b1c3f70895)) (q (w 0x752171c26105c6 0x744144496581c2 0x97c2d649d983a6 0x27c61d5853c93d3) (w 0x21a2501c51f0ad1 0x281e294852b0a82 0x165a44bc89704e5 0xbc29e4a0b84d2)))) (q (q (q (w 0x42446d402d805a 0x151429c4a0f821a 0x214e2b588529443 0x15b2514c26d001d) (w 0x271a1fdc56707f6 0x1f9c37887570856 0x1fc04686e69457 0x1d7403d86f6945b)) (q (w 0x10ac2d04a2f945a 0x245648a850e9463 0x5cc0a84a33884e 0x1d640cd86f2946b) (w 0x13442854a379006 0x28ee2c085669473 0x1ff251ec4270821 0x166c2ce84270526))) (q (q (w 0x159c5058332947f 0x2343ac4a0b87f6 0xa843604a418ffa 0x2c3bd42a7854e) (w 0xa0a3bdc7ef001e 0x3c00581d303a2 0xa0c02b89729487 0x443bd4973850a)) (q (w 0x29160a583328ef7 0x290a4b9c9d112e5 0x25cc1994a438022 0x290c523c23712e7) (w 0x3c3394a498eca 0x1d9400887650016 0x17bc23782da8ce7 0x443bf4a4b8be6))))) (q (q (q (q (w 0x2936403800b001e 0x1652527c0a30efd 0x29462d685b10802 0x293a529c3db1001) (w 0x96c1984a4f813e 0xf6c4dd4a55866a 0xeb401a49bb8852 0x29661e483b094af)) (q (w 0xa0a52dc2e7065d 0x287252ec21f0432 0x254416d4a5f86b6 0xa2411c86c485b7) (w 0x8e42c285668d8b 0x8dc481833292a3 0x296e1708a5a94c3 0x20ca16dc2db0ba1))) (q (q (w 0x1d322e8c4290862 0x27f2531c4c3098a 0x7e429c4a65840a 0x29a62be85ac94cf) (w 0x1042535c3db081d 0x81417a4a6d87b6 0x1cfc268885894df 0x100c03a4a7194c6)) (q (w 0x164a539c0c5019a 0x14fc29c4a75880a 0x29e612189cc94ef 0x26aa53dc2430ad9) (w 0x14a453ec3970a56 0x24ce538893294ff 0x29c62f78a750be1 0x1d8a53ac24314a1)))) (q (q (q (w 0x8241434a8189e2 0x11141cf4a83805a 0xc41434445887e 0x13542744a858056) (w 0x11bc27283ff09b6 0x2a2611c8a3a950f 0x113e227839308a1 0xa0a228c3990895)) (q (w 0x1432545c25f04ca 0x1641264a8d884e 0x8640f68a5d050e 0xaf43394a8f843e) (w 0x10c0954a91856e 0x255e1ae89569527 0x16c42c582170ce5 0xad44f14a958b56))) (q (q (w 0x1d6410c86730b16 0x19841bb4a97835e 0x24da54dc8a11533 0x151c54a8435145e) (w 0x151e0fd8765072a 0xbb62be82ed0d8d 0x1b1e2c5894f0ecd 0xad43a985470eb1)) (q (w 0x278c54b828b054a 0x111c37387670a76 0x7cc36383cf078a 0x2a1c2f943cf8b16) (w 0x15142d645478bde 0x9843b68767150f 0x162c3b28547152b 0x2a562c58a94952f))))))) (q (q (q (q (q (q (w 0x1da43ae8a2f1375 0x1d642b584fd034a 0x9643af86e70ea6 0x16bc54882a5056a) (w 0x1d8c3b0872d07f2 0x136c26a84e5073e 0x17bc2f984bd08de 0x7cc3b28a97152a)) (q (w 0x110c3b141a58b16 0x6941ca86c7079e 0xd5c2f741a58eca 0xc143aa43cf8b96) (w 0x1d4e17d87548d8f 0x1b1e3a986c70ce5 0xe7a3a9c3db096d 0xf4c2ab4769888e))) (q (q (w 0x26ee2ee822707a7 0x195413a80490645 0x157a548c22f1142 0x130c3b0455f845e) (w 0x2a5e2a68538952b 0x17d254ec4bd0be5 0x113254fc4e506d2 0x2212550c3950732)) (q (w 0x164141488587b6 0xa0c10385549547 0x2a960f6825b04d2 0x2a9e1b0835f0ce5) (w 0x2942551caa3050d 0x27c4944aa98aa2 0x14ac25285de9253 0x2aae1cb852f073a)))) (q (q (q (w 0xcc4199824112c9 0x186400181ca92cb 0x150c35886b30c72 0x1f3a001c523042a) (w 0x6bc3b1463989fe 0x12a2358c8bf0dce 0x12a215dc2bb056a 0x1f3245fc2b30572)) (q (w 0x173c1cf4aad811a 0xcec0d388e28b9f 0x43e0878a0e955f 0x3b2358c6b1146d) (w 0x4436040ed86aa 0x283e11c899c8d83 0x17251bc11114dd 0xe5c502405d8a52))) (q (q (w 0x16ce1bf85b2940b 0x2aa2537c1f5153d 0x7d44b84a9f83da 0x2a400380aa92e3) (w 0x2ae1a0865a8153 0x1dea32dc25f0b25 0x15f43ee477b8fde 0x2a8c12f824c9553)) (q (w 0xbdc5214ab18506 0x2ad61fb83e89567 0x26fe1cd852d137d 0x14b42d64ab78a52) (w 0x8e40fc4ab98a56 0x14e41e485569577 0x159403082488aaf 0x4344ec40618ace))))) (q (q (q (q (w 0x10ac41442498212 0xfec2cb4abd8dfa 0x444ec45978ace 0x3c008868293b3) (w 0x2b064398abf8016 0x158a52cca590a79 0x8e41414ac387b6 0xf561ea8044958b)) (q (w 0x290a563c40700e9 0xcc21a6c34f069a 0x162c2f94ac981be 0x2b3612f832e9597) (w 0x2c007801103ad 0xb443604acf8a52 0x2b4e00881d095a3 0x5422e9c4690ba5))) (q (q (w 0x2b564e8833300be 0x15bc2b889110fb5 0x2b66121897295af 0x2b4256dc0fd0c05) (w 0x2b7619a833306b2 0xcb256fc0970511 0x81c28f432d828a 0x2b8e271815095c3)) (q (w 0x2b9619a80571205 0xcba573c2050511 0x9845514ae595ca 0x165c132856695d3) (w 0xdec05e80a68b2f 0x16042c582690b4e 0x16c400685ad0802 0xc5c1068113056a)))) (q (q (q (w 0x8641798031159e 0x26bc29b853b05d2 0x13fc2a2847908f6 0x2974567411389fa) (w 0xc14567420d94b6 0xd5c198447985f6 0x232646483708b4f 0x1c8c00780110e21)) (q (w 0x17c2388c7230016 0x8dc4e8497792ee 0x4400581d295d7 0x13dc27e882695db) (w 0x3c005878495df 0x1cfa578c82d0022 0x5ec45b8af3825e 0x2bde2a2803295eb))) (q (q (w 0x12a2579c13f15e5 0xc44180830b0b16 0xc4418584a895f3 0x2ae45214afb8602) (w 0x2bfe115828295fb 0x17bc2ec82b50b59 0x2be657c8afb06c6 0x3c008800b0f1d)) (q (w 0x4d409f872c95f7 0x1f6c53687cc9603 0x64c0cb86fc9607 0x9d445a88b6960b) (w 0x4e0078012916b 0x9d257dc85b15f5 0xbdc560490f921e 0x440058674960f)))))) (q (q (q (q (q (w 0x1042584c869001e 0x22d2585c27511ca 0x10ec2d84b0d80f6 0x6e60dc837a961f) (w 0x150a588c29306e9 0x2344144215842a 0x14bc29585de9627 0x1640288a28962b)) (q (w 0x2564446880c9453 0x256610f82c2911b 0x20fc39e84e1092d 0x884161448f891e) (w 0xdea161c0cb018e 0xbbc14142ad855a 0x26c4c944e1865e 0x2c66159837a962f))) (q (q (w 0x212258dc2071515 0x1cf444d84e5142a 0x12f42868aaf0d5e 0x1ec0bd4aaf907e) (w 0x2c361178b0c963b 0xd1a58fc07b0ebd 0x10b42ba4347868a 0xa8c15487888aeb)) (q (w 0x133c26686769643 0xb5616a83309647 0x10bc2cd83bf0a1d 0x2c96046875e877f) (w 0x133c266842712a5 0x90457249538986 0x25741df895295cb 0x1b6449788dd12b6)))) (q (q (q (w 0xdd433186650cce 0x51446d49538ae2 0x2ca61eb89b6964f 0x2092595c5391081) (w 0x2cbe2138b2d89f2 0x14321fac3f50af5 0xb452c457b8986 0x2cce33d83a49663)) (q (w 0x134439e4b358c06 0x20e409f875e966f 0x1d7c046817a9673 0x2cf610282869677) (w 0x2a5a462c2cb1189 0x97c5284a978402 0xa943c44a51950e 0xa745184b3f8556))) (q (q (w 0x4040a081869683 0x5061b087888203 0x5025a1c077050d 0x10c42bd414186be) (w 0xeee1dd866c8af7 0x1392336c8e106ed 0x2d162c585f313c6 0x167c286856f1539)) (q (w 0x1994333892f11ba 0x2d2634d849c968f 0x2a1a2fcc4c50bf1 0x162c3c44b4b8afa) (w 0x89c5348a8e969b 0x2d3e4cb85ae951f 0x2d325a8c4271049 0x11fc4d74a8f951e))))) (q (q (q (q (w 0x10842f288a30b8a 0x247c54385b10ade 0x20925a6c841108a 0x247c5874b53811a) (w 0x130c2f34b0f908a 0x2d5e2e4843496ab 0x9da4a7c975129d 0x28f441249758516)) (q (w 0x18025acc3d707ca 0x150a5adc0870102 0x95c2cf859d077a 0x15f42d7425784a6) (w 0x5f40448136877b 0xc143c44b5d82f2 0x3f409b4b5f85f6 0x4de2418b2316ba))) (q (q (w 0x1212591c2390ad5 0x15aa34ac6190d2a 0x15825aec25904ca 0x8bc2b88a9112a6) (w 0xa4c1ba86610d6e 0x16344ff4561867a 0x1da24a9c5af0b62 0x27fe4a987698882)) (q (w 0x265446e856f169d 0xdcc38e82a50cce 0x20ec3e7830716be 0x211c3f48849067a) (w 0xaf415b8788969f 0x211c1528b5e96c3 0x23745a64b638f9e 0x20ec33186670db2)))) (q (q (q (w 0xdcc2cc8b4d867a 0x1fa4424833d16c6 0x21025b1c7b3108e 0x13ec41c4b65840e) (w 0x212441d8b4f0986 0x2d3e3d98b630ebe 0x15ac412807d16b1 0x1be42bd883909f2)) (q (w 0x8e441d82a304ca 0x2d8c5b2828296c7 0x1984333891311ba 0xcf45af83730472) (w 0x1ecc42387e91092 0x2d8e5a788450f9e 0x2d9603b822b08e1 0x6cc151806d0195))) (q (q (w 0x1be439e84210136 0x23742bd85090a1a 0x199c32a86990db2 0x2d7c1b986610cc6) (w 0x211c3f4833d0f9e 0x20e4424883b0986 0x1ecc5b1875f09f6 0x16722bdcb4f108a)) (q (w 0x19dc2e3853f0c3e 0x13342f283bf1196 0x24bc46e8841099e 0x199433389950db2) (w 0xc1c1b9871d0cc6 0xcf43c3883d102a 0x232a1dfc7cf0fd2 0xefc41d44cd8a7e))))))))) (q (q (q (q (q (q (q (q (w 0x15c40fc87b3108e 0x2114424857b1086 0x12f41e143bf969e 0x1cf451d816f0a3e) (w 0x1ec0bd812d025e 0x98413186f9038e 0xc1c5af82b704b2 0x1d7c1df88470f9e)) (q (w 0xa2c1ba86611126 0x20ec3f48849067a 0x21022bdc8450ffe 0x1f3c5af8581150e) (w 0x15ee422857b108e 0x20406a842d03f9 0x26dc5468321010e 0x4fc45b88990f86))) (q (q (w 0x1a6432a88930986 0xdd433388dd0cc2 0x2d6206ac33d0526 0x143a0fec3e516a6) (w 0x109c546817b026e 0xc1c38e8b2d011a 0x211c3e7883d102a 0x20e433388dd1126)) (q (w 0x19843c3855901aa 0x212419e829306ea 0x15ec41d83bf0fd2 0x1be206ac75f0ffe) (w 0xa2c15b88bd00f6 0xdcc3308b4d1142 0x212419e87cf16be 0x210c42288470fd2)))) (q (q (q (w 0x3544218561077e 0x1fa441e88150ebe 0x1ffc1df88491076 0x109c280882480f7) (w 0xf0c42282930f86 0x13ec41c84c31082 0x211c42483bf1076 0x1ee3ff807b0fd2)) (q (w 0x1ec0d683070e39 0x20ec3ff87cf108e 0x22dc5b2832280f7 0xb9c2f740d5827e) (w 0x278c2a3413785d2 0x143425e8976877f 0xcec1b9866711ba 0x17642108a6f0e7a))) (q (q (w 0x2a3c2d685af13c6 0x1fa417d8b5f167e 0x20ec42288470f9e 0x2d1a1f2c07b0ffe) (w 0x9844128377084e 0x11c4141841d0516 0x159c2b5851f040e 0x1f3c5af85850472)) (q (w 0x13342d0441d9076 0x199421881f9125e 0xa2c59083770df2 0x10c455744cd8f9e) (w 0x17d404e86f9053a 0xf2401685d914b2 0x2ac412d81f91196 0x81c26682870506))))) (q (q (q (q (w 0x1fa417d8b5f1082 0xf94423841d0f9e 0x1ec3ff883b0f66 0xf9611389a6813b) (w 0x1a6419189b3096d 0xcec1ba86610caa 0x139441c896d0e7a 0x107625e883f09aa)) (q (w 0x14742af86350d75 0x80c2d685390ade 0x9845af44cd8a92 0x17cc25e866c8a3b) (w 0x29a4210828b0a3a 0x21042a2857d118e 0x7ec533451d8f9e 0xdd433088a104e6))) (q (q (w 0x13343c4455f845e 0x157c1458a870b16 0x1f3c2a282fb0fd2 0x2d5c53744cd9086) (w 0x162c4e089e11356 0x7e44d485370f12 0x1474266833b0e7a 0x20fc420854505f6)) (q (w 0x13363e7883b0fd2 0x211c28ecb5f0f9d 0x4bc27d875e8ac3 0x15ee39e87e912da) (w 0x20e427d81fd0ebd 0x15ec19085c10bf2 0x15841b489350e7a 0x198432a89130d32)))) (q (q (q (w 0x20ec3f4833706ea 0x211c26688450526 0x7f603d809d0ffe 0x14042d989b70ebd) (w 0x20e446482730096 0x14ec597848103f6 0x209418383a70e3a 0x228434c8427085a)) (q (w 0xdd44768661168e 0xa4c3e787e9107a 0x12e2a583b30ab2 0x8b418e85b3096d) (w 0xe9c29d81fb04e6 0x10b428588250902 0x228434c88dd084e 0x1c743308667168e))) (q (q (w 0x1fa441e830706ee 0x152c1d982930f9e 0xcec39e84d91072 0x17cc25e841d0096) (w 0x7f4420851d0b0a 0xa4c41d87e90ab2 0x1ec42384cd108a 0xf7a025c09d0ffe)) (q (w 0x16fc0478563027e 0x10c42fe86130d02 0x6c06b8573084e 0xc8c18f859d0b42) (w 0x1adc548892f04e6 0x199429f88a10caa 0xdd44a1855f0cc2 0x9ca00dc22f0526)))))) (q (q (q (q (q (w 0xa4c29c81fb1536 0x29ba047c4cd108a 0x23e047854b0bb2 0x14e429f89c90b39) (w 0x15bc54d827303f6 0xcec39e81f9011e 0x8bc420851d0036 0x2114149804b1086)) (q (w 0x205404e8847099a 0x1ffc41d87e90f0e 0xc1c423401b80f6 0x6c0d6871d0097) (w 0x6e3ff883b0f9e 0xa4c2138b471161 0x1d7c06a8838811f 0x1f3c3f484f509de))) (q (q (w 0x13d42778b38813b 0x35e4f6856a81ab 0x198444986550139 0xcf400d88411422) (w 0x2763ff87e91092 0x2d20fec08d116d 0x1be42bc807f007a 0x112414588250bca)) (q (w 0x13cc36c86150842 0x198c33289c10b5a 0x93c2c084c70992 0x2d7c19f83730e3a) (w 0x8fc2ef85c5060e 0x210427785451072 0x20fc41e88150b32 0x1fa4424833d0036)))) (q (q (q (w 0x15643e788470ffe 0x209201ec09d0f66 0x13d427980d51676 0xa4c50a86611126) (w 0x1ffc3f4803d108a 0x2743d988490036 0xc8c5b28840807b 0x1fa4449865502f6)) (q (w 0x1984508409d8f9e 0x8b63f4833d013a 0x1ecc117808d0f01 0x3543af8825045a) (w 0xcf400d84f509e6 0x210c3ff87e91092 0x162c5af403d807a 0x2743308372845b))) (q (q (w 0x13d43af80d50ffe 0x210204ec7e90036 0x138c2f9851d1636 0x27419b833b0e7a) (w 0xf43ff87cf0fd2 0x236204ec8470036 0x8fe2f684db0a22 0x172442084431381)) (q (w 0x211211fc83f047e 0x1ffc11f831d9162 0x2340bd88930cc2 0x13d43af84f3104a) (w 0x211c3f4801b01aa 0x8fe04e87b3007a 0x198411f822d0639 0x1ecc046817b1126))))) (q (q (q (q (w 0x1d7c4128847013a 0x1fa427a84f301aa 0xf400d87ff0f9e 0x12e02587ce807b) (w 0x13d43af81950e3a 0x6e3ff803d0036 0xbf40a08b190f11 0xf63e7801b05ee)) (q (w 0x19441ba88ad04e9 0x143a04ec6af1136 0x9044f740d5914e 0x8b61d0853a8283) (w 0x2c00781d105e9 0x5c211fcad10022 0x96c1b6431d84ba 0xcca18fc331066a))) (q (q (w 0xe9e134836d84be 0x5ea1efc4210191 0x15443ee441d912a 0xc7419944c78952) (w 0x13262c3856a863b 0x12266c3490e75 0x157e03b808d14c2 0x2a1a2b0c24315bd)) (q (w 0x13222b9c26904c2 0x29414444c9847a 0x1f642a287dc8af3 0x1bdc21387068af7) (w 0x153429d45878ba2 0x154415e85b08b67 0x171e15182848b7f 0x2ab43aa45d1846e)))) (q (q (q (w 0x17d60fd822c8bcb 0x17f615481ff050d 0x184e0ff821f050d 0xb6230fc00f15d9) (w 0x18d60a2815d1432 0x92c0b8858300e5 0xb6412f800d01d6 0xc5436040738be6)) (q (w 0x542340cb15061a 0x15aa35dc011001e 0x13e411e858515aa 0xd6c00747818a02) (w 0xc1c3e748a79216 0x118434a48ad89fa 0x3fc2fd861c88c3 0xadc15e86c081ff))) (q (q (w 0x232644d86e08c3b 0x2366443857d1105 0x25b618182f9047d 0x1e024d3c35b1599) (w 0xba42f7478186b6 0x22b442349a986ae 0x1cc19848ad89fa 0xd740a48a1900e7)) (q (w 0x255e0e2895709b2 0x27260f9825f1435 0x92e197890b0495 0x27862f984bb0661) (w 0x27b6567861f0acd 0xdb24f7c35b13e9 0x243c286436d86b6 0x17241df8952921f))))))) (q (q (q (q (q (q (w 0xdb419984b104b2 0xd6c56543bf86b6 0x292a25dc4bb13eb 0xa4c4d0436d86da) (w 0xf9e1f3856a9343 0x241c198836d0d81 0xe7427488fc86db 0x1aac4c64a158736)) (q (w 0x1e7c54646ab951a 0xf6c4c1479f884e 0x1c2c26186fa9437 0x29a627b87ce94cf) (w 0xd24214829111c5 0x212437c873d1266 0x13ec41d87ff104a 0x1e7a471c1c509fe))) (q (q (w 0x2d842d7479f8526 0xddc0bd8758951f 0x1434357889b0c66 0x145178587111a) (w 0x19dc22f89529523 0x10842128423068e 0x1bd437486ff0e16 0xdcc286828b051e)) (q (w 0x198435183770dc2 0x2384370445f83ea 0x5ec37386ff8852 0x239a22fc45f1126) (w 0x1d64379817b0852 0x28bc0968a9108be 0x2234487445f800a 0x112a385c0050b0e)))) (q (q (q (w 0x1c2c4f185af07fe 0x8ac12c825d02e2 0xd6422f83a70666 0x1dba1ffc005145e) (w 0x20141c8445f952a 0x1044370869707de 0x118c3458661090a 0x18bc449837d076e)) (q (w 0x10a40bd89c70d0a 0xe44096831c8723 0xffc25e8a6708be 0x1451783590f9a) (w 0x97425e8170863b 0x524412833307fe 0x1f4c1ac831d09ee 0x22b40c481170362))) (q (q (w 0x22b40c488e30242 0xe9c5474121800a 0x2a340968421108a 0x224c46e817b0a1a) (w 0x2344bc86610cce 0x21243af873d09a2 0xc760f987ff104a 0x23744c1840b0a19)) (q (w 0x25e433086670d32 0x2343b787610e5a 0xd2444443919482 0x15c0a843ff8e92) (w 0x9ac4e8840b8192 0x10841ff85af04be 0xddc28683370516 0x198435183731162))))) (q (q (q (q (w 0xd242db833e8d2f 0x1dbc3b0872d096a 0x1a5c449869902f6 0x4b41c887c9025a) (w 0x1214212850c8d2f 0x199c349846511ba 0x1efc4bc85f7067e 0x1d8439681330692)) (q (w 0xe443b7874f0eb6 0x2162af808b010a 0x14341ff828b0075 0x1a8c1b988b106ee) (w 0x4c442a403b8cc2 0x237c458408b8e92 0x8ec0314133951a 0x11f401a80e503aa))) (q (q (w 0x104420983d70742 0x83c21080c1017a 0x7b415b8a870b5e 0x22c0bd4035874e) (w 0x244c09980350ed6 0xe9c042803b1126 0x13dc3e68697063e 0x7cc0c48005063a)) (q (w 0xd4546880c8077 0x18bc449868b0d46 0x2004520873913ae 0x1a5c18f803b0eb2) (w 0xc7427b89330f9a 0xd60f980050312 0x249c046841d12f1 0x200c414874109ee)))) (q (q (q (w 0xd441d88650ec6 0x49409081bb036e 0x62408b8127023e 0xcd201ac005115a) (w 0xcd201dc6c10c3e 0x1b0430f832f02b6 0x124c58a830d062a 0x6c401a88ad0a06)) (q (w 0x22b40c488e314d2 0x1b0418f4085800a 0x2c5418683150d76 0x6dc53485030926) (w 0x22b401a80850376 0xccc3198640806b 0x1c2c286822b0d5e 0xd43ef40858b0e))) (q (q (w 0x3064ab8502806b 0x20e4262809d0a19 0x6c427d81810e7a 0x10a403f82910182) (w 0x6243ff88250df2 0x27601a8005115a 0x1bba060c8c90d5d 0x293208fc0050dfe)) (q (w 0xf6c1df880b0ee6 0x244c0bd8411025a 0x143435786a30c66 0x200437980850852) (w 0x28bc58a811f0eb2 0x1cc1994085800a 0xc5430f407386ba 0x18d44d3811f865e)))))) (q (q (q (q (q (w 0x21425e85f300e6 0x2c540e2835d0f9a 0x124c27f84f7061a 0xd44568189013a) (w 0x2c0c4d08aa880e7 0x2162b7868f0d9a 0x1982039c0730fbd 0x1cc3e9409d8c92)) (q (w 0x48611e8a1c80e7 0x124c1868681023d 0x5ec2628b48823f 0x22c42a8881011a) (w 0x13a2092c7490ed6 0x1724093c5af0882 0x27d4258858b056e 0x13145a489d682b7))) (q (q (w 0x2904400880b0303 0x49404787390eb2 0x285408f812102b6 0xcd208fc30d09ee) (w 0xc54092c61f0d76 0x1f3408f835b0d02 0x13dc2498a15061a 0x6dc0dd81890f9e)) (q (w 0x2741bb411f8fa6 0x27d42378126813b 0x49e15b84b10b16 0x12bc2b7855b10a5) (w 0x28f44d08a8d07ae 0x244c49788dd02f6 0x1994333822b1126 0xa4c1ba89430cc2)))) (q (q (q (w 0x47c3ef415b811a 0x22b4002803500e6 0x1ce4238035860e 0xfbc08fc4bf0d29) (w 0x1044286850f076e 0x232434786af0826 0x218c38488570852 0x20d40dbc82110e2)) (q (w 0x13dc01a8189022e 0x22b403984ff145e 0x71601a880f000a 0x272a107c63313ad) (w 0x18ac48b86d911e2 0x215c3a5834913ae 0x23418ec9331116 0x13fc41a876d09ee))) (q (q (w 0xadc15e8ac0863f 0x221c46c85af1352 0x12742868a8d0842 0x18ac44989170d46) (w 0x215c3a584c513ae 0x13dc002808d10c6 0xc7c41a876d067f 0xd400288ad0312)) (q (w 0x7140dd807309fe 0xdda01ac035101e 0x4d439d40738cce 0xd400d41c5904e) (w 0x1fdc18387c68723 0x107627e87cc87df 0xa443e887c30fc1 0x21406b446f8852))))) (q (q (q (q (w 0x18cc3ed822b0d16 0x7f458688b50c5e 0xa44214846f0fa2 0x28bc27b841d0dde) (w 0x1418384ff09fa 0x224c33086e0810b 0x2bbc37b88b901af 0x11be27f84fd145e)) (q (w 0x1c2442b80d703f9 0x6241f7808508de 0xe4401a800509ee 0x218c18387d281af) (w 0x9c419140d781ae 0x9c6333865906ea 0x119c06883f30775 0x56444c850d0a16))) (q (q (w 0x189430488dd02ae 0x1cec19d84c504e2 0x1e0c4158aef038a 0x21c04680811026) (w 0xc82068c4f709fa 0x56619d85f90b82 0x224c33086c90e7d 0x71627b80d115ea)) (q (w 0x245c32b81590e69 0x71409f83070c56 0x13dc00280d115ea 0x71627b885682b3) (w 0x19840ac86c90e95 0xfbc0688af51126 0x13dc01a80050312 0x34606b81bb0722)))) (q (q (q (w 0x1d040fe833b1261 0x3443f688291096 0x140c480d70376 0xe4427b84fd006a) (w 0x13fc183875481a3 0xe4427f80d10eda 0x14341db811e81a3 0x271c3fd88050d0a)) (q (w 0x10a420883d90852 0x200c0c481170de6 0x13f43fe84ff0eb2 0x118206bc4f71002) (w 0x2014286850b084a 0x26dc1ec84c50ff6 0x6ec39c84c50bf2 0x245c34586a301ae))) (q (q (w 0x4fc315862f1126 0x1ff45208801116e 0x34440187e30eb2 0xe4427f84fd09ee) (w 0x45c0c48035000a 0x1cc30489d6806b 0x1afa039c19d0e6a 0x3462f185e707e2)) (q (w 0x35e19789a70c3d 0x241c06b89c90d81 0xef415b89ec823f 0x47c2f941598afa) (w 0x6ee11d8332823f 0x41404c820b14ad 0x51c5934391807e 0xfbe036816e8777)))))))) (q (q (q (q (q (q (q (w 0x2b74198823b03a9 0xfc60f681f506b2 0xfce003800902a1 0x11861b988b107fd) (w 0x119e1d3823d0acd 0x11be0078ad10b4d 0x5a2092c6c10249 0x12161ac833304ba)) (q (w 0x47a0ddc3590375 0x44009411f9432 0xd6c01d40138016 0xb94360403b86ae) (w 0x1c004815286af 0x156e19b826c82a7 0x2b3c0078af70ce9 0x266a2afc00b0022))) (q (q (w 0x126454945a7856e 0x3ac06d84e709ca 0x36e036836903ea 0xfba24cc06f02d5) (w 0x10c06743ef86d2 0xda427387a28bcf 0xd5e1ab85f08c4b 0x18d6183841d0095)) (q (w 0x2340ce83370139 0x1f7439887d88c93 0x130c324815b0cb3 0x56e002819d0fa2) (w 0x1f84039835d0139 0x23427b819d0fa2 0x1ce00284f702b6 0x12c0adc4f70fa1)))) (q (q (q (w 0x143451387d88c93 0x1f7426188930d46 0x16c411e84c68ceb 0x104c1ed84210fb6) (w 0x9e4327868d082a 0xc3400f80210456 0x5ec096891b0666 0x1f7449e867502fa)) (q (w 0xd143ea87750f96 0xa4c145819d066e 0x6742618659011a 0xd643d344c78526) (w 0x47a32cc03b0e9a 0x221233ac9190aa2 0x157c08f84110b02 0x16b418683150842))) (q (q (w 0x124c58a86750b62 0x25bc25884a8823f 0x47c2f58a868963 0x1f7418684b10fb2) (w 0x124c317868b0fc2 0x36c18a855e823f 0x1bbc39a830d05b2 0x4b419887e10fba)) (q (w 0x5f40bd89d701f2 0x2342498b15023e 0x4b432c40db800a 0x1984449817b13ae) (w 0xcdc186831506e6 0x67432484c701b6 0xa2c0468493162a 0x18d403982910526))))) (q (q (q (q (w 0xc1c00280350096 0x272039c7df006b 0x27627e8835011a 0x1d2c04e835912d9) (w 0x21cc0ce889f13ae 0x20d404684f710ae 0x178a04ec10709fa 0x16bc33b856f08ca)) (q (w 0x142c2108423084a 0x224c36c86a30a1a 0xc0c00740db8c56 0x5416b868307e2) (w 0x4b448d83311412 0xc7c49e80db02f6 0x17842618345068e 0x1e8443888731042))) (q (q (w 0x20d404684f710ae 0xa3c145819d09fa 0x36e19b8293110e 0x222c19f8b4512d9) (w 0x41c439833701b6 0x27414988870516 0x20d404684f7036e 0x1cc08b819d09fa)) (q (w 0x27601a80050096 0x8ac13c801f01fd 0x4b409e81390666 0x224c450817d02f6) (w 0x208408b83730cc2 0x23427b88570f42 0xc7200fc4fd106a 0x7c4b6835906b6)))) (q (q (q (w 0x13dc0838873013a 0x67427e8835011a 0xd4002804b00e6 0x215c183815a803f) (w 0x25f43e3403589ee 0x12a42d381f880e7 0x1f642bd83150686 0x214047830d0fba)) (q (w 0x10740ce80730f8e 0xcdc002804b003e 0x24c40fe40738fbe 0x10740ce80730f8e) (w 0x14025801f006a 0xc0c17c8abe80e7 0x1d2c4458b4510e6 0x21cc19b833b067a))) (q (q (w 0xa2c149888706e6 0x7f4449889f0cc2 0x1cc18387f7106a 0x13f40ce8005006a) (w 0x1b4a00fc01f0096 0x9b201ac37d06fe 0x1ce036823d0b02 0x218a042c01f0fa5)) (q (w 0x7e042801f060e 0x1614042c3e90ad5 0x13f4312823d011f 0x89c4d1409d89ee) (w 0x12dc16384b481b7 0x1d5427d87d081ff 0x6de27f8754823f 0x6dc27f83070ed9)))))) (q (q (q (q (q (w 0x26e200fc01f0096 0x15c4419404b8afe 0x4433e42c79062 0x2b1a16cc00f0016) (w 0x16bc06780cd00a2 0xda41b3877a80a3 0x2c0088678863b 0x207c47a431f801e)) (q (w 0x1bca19fc79d10da 0x108421485af056e 0xd1600f87c88687 0xfc63ff84f71001) (w 0x1ce2232c4fd0ffd 0x8bc4da44b18322 0x157e27f87fe898f 0xd122f5c4f70ffd))) (q (q (w 0x16244e04345860e 0x20342c583428c6b 0x131424e4649884e 0x19d613485ac8cb3) (w 0x7e00f8345101d 0x1f7a1a2c2590c3d 0x1a7a33ec01f0626 0x83e32c8191041e)) (q (w 0x1cfc046819115e9 0x1a063f588270ec2 0x1a4e26288e713ad 0x1a5e48380d713c1) (w 0x1e22340c9d70d01 0x1d5a35dc12509ee 0x19f235fc7e7011a 0x215a00fc01f05fe)))) (q (q (q (w 0x1a0439b467d8d26 0x211a364caf50d03 0x26fc30f41c5838a 0x211a37fcacf139a) (w 0xd3c58c470b89fa 0x6740cb87188e7f 0x241c4fa83568e9b 0x6740d6870e86af)) (q (w 0xacc15c8b068e9f 0x1e3215cc1bd06f6 0x1dee008800f0016 0x13f43e1c301108d) (w 0x1b8c159871090a7 0x1c32456c19b032e 0x1cb245ac1970322 0x22d645a870f0346))) (q (q (w 0x119218fc86f063d 0x49c0e0446590a6 0x109c33e41279302 0x1d2c4438835011a) (w 0x9bc00f8125024e 0x14143e184f7142a 0x1a9a093c2fd05ee 0x10844438ac111b2)) (q (w 0x131432c8693151a 0x224c48b86a310ae 0x20d404686c90c56 0x1f0c27b81270e96) (w 0x1e32093c2fd05ee 0x23437f86a10302 0xb64008800f0016 0xbf4093836315e2))))) (q (q (q (q (w 0x1f0c27b8a1505ee 0x1db2093c3010a0a 0x22d409381818602 0x49e282826f003e) (w 0xd5c47b81bd0b0d 0x12f42f980d715a2 0x224c351850b0a1e 0x241c41a808d02f6)) (q (w 0x7061b2836d025a 0x35c178852108f9 0x12f41d085f30be2 0x241c2138a8d0826) (w 0x27d40ae898081af 0x1b0430f832e82bb 0x1a8c06b888702ba 0x5ec31788930d16))) (q (q (w 0x70423f8835011a 0xd94483836d025a 0x35e17e830105ee 0x1dea0aec1bd1631) (w 0xad44a341c1909e 0xd94312815d0b16 0xdb60fe87f686af 0x220a290c857106a)) (q (w 0xf5c1ed84bd141a 0x161c4438411151a 0xd94282815d06ae 0x1a2c3518ac1106a) (w 0x234290862f1126 0x13dc06b883510ae 0xbdc18082fd108e 0x10a438440d7824e)))) (q (q (q (w 0x22b21abc50d106a 0x6241bd82f705fa 0x1414137801f01ae 0x35e0c0812706ca) (w 0x46e31986170235 0xf6c3f189ef1015 0x4b427b8801116e 0x244c0bd84110ffe)) (q (w 0x49e35786a30c66 0x7e42e689df1011 0x17cc50987ff0b16 0xda4093850d097a) (w 0x293418c86250c92 0x9bc00f874d100e 0x109c4aa41278a0a 0xc1440741818842))) (q (q (w 0x19f617d880e86cb 0x29043fe8365024e 0x49e23280d70eb2 0x1924350c69307e1) (w 0x1414137801f0e9a 0x119406b867c8c93 0x60411480508d4f 0x10a440686f3057a)) (q (w 0x29343508421084e 0x1ce40e186490d4e 0x1ff4520874d024e 0x7c23280d70eb2) (w 0x211a028c50504de 0x49e18080d789fe 0x60638e81ab0df1 0x1ffa009c7010025))))))) (q (q (q (q (q (q (w 0x14602884ff024e 0x1abc319836d0ed9 0x19cc0ae86e686db 0x1fa427e87e688cb) (w 0x2bc427e87888c93 0xae618082b88d43 0x130c15c836d06ad 0x211c27e88351116)) (q (w 0x7f43b6436d8602 0x1a02353c6af0c66 0x1a9c31987570d7e 0x1db2340c4ad0d5e) (w 0x17a436f86330a42 0x14863a584ad0682 0x15bc21089fb110d 0x14841ab850d151a))) (q (q (w 0x211c27e88350d02 0x1414499888b0fee 0xc041b68521895a 0x1a06577882486db) (w 0xdb4353c3010389 0x13dc59b884886db 0x1cb2364c5051266 0x1c3c0d181ab08ca)) (q (w 0xdb40c4837b115a 0x1414137801f05ee 0x130c445436d85fa 0xafc18f435786ae) (w 0xf5420544658566 0x97c13583f313a2 0x2ae42d78125074e 0x221c232842113ca)))) (q (q (q (w 0x20d45318a8d0a1a 0x1a9c25683570572 0xdb4282826f003e 0xc04385830105ee) (w 0x1be458e875e8573 0x10844e2853c86af 0x21e21f9c5af0aaa 0x161c2ab841107b6)) (q (w 0x9640fc883507e6 0xccc1d389f705de 0x7d418089130662 0x4b40bd876c87e7) (w 0x18cc3538ac107e6 0x1abc18082f70d46 0xdb6517836d0572 0xc0417b815d1581))) (q (q (w 0x275c3a5415d86da 0xdb4046883486db 0x18cc0ae86a70eda 0x1c2c15c86af0602) (w 0x1b9a0aec2fd0602 0x1c3c33981ab0566 0xdec17b82fd115a 0x9bc00f815d0312)) (q (w 0x14840e2415d8a0a 0xae608c81568567 0xace15983611581 0xc04159834f1581) (w 0x1c42159c15d05ee 0xd7c5538361032e 0x9bc00f82b3116a 0x1c3a0aec15d0a0a))))) (q (q (q (q (w 0x1b8a159c19b0356 0xace15986e7032e 0x49e09382fd02b9 0x57639381a30e91) (w 0x19f21afc4c307e1 0x1bca1b6c051024e 0x1084214880d0b6a 0x1d4c2868a8d1016)) (q (w 0x18ac44989170d46 0x1ff409f84c303fa 0x1ffc27b84fd1002 0x1d643a688110fc6) (w 0x7f6282826f003e 0x49c0fe836d1499 0x13fc03d41fd80a2 0x1414028812703fa))) (q (q (w 0x7f61af881080f7 0x9d413c82130395 0xd64199863f0456 0x1ce4096813d0bf6) (w 0x275c0bd80d301fa 0x1abc328863302fa 0x20043fd877d0a16 0x7c38c874d03fa)) (q (w 0x144093826f0a0a 0x5ec34d87528397 0xe9c405812d0427 0x203437983430b6a) (w 0x143454684210852 0x19dc21184108687 0x3f409e86031256 0x244c0be817b01a6)))) (q (q (q (w 0xd0c35786a30c66 0x29040e584810906 0x20043ff84fd0ffa 0xdb452681fd0bd6) (w 0x7c38c87590e9a 0x1fec3be850504de 0x1ec0288127100a 0x72e0a18a0880f7)) (q (w 0x144093855f00f5 0x146028812706ca 0xf203dc57d00c1 0x4fc42c403d837a) (w 0x6f436d41278ff2 0xd0e1cc84aa83fb 0x28ca1afc36f00a1 0x109c06a436d811a))) (q (q (w 0x2c56940d5811a 0x27cc2d043f1801e 0xa543d543f38826 0x80c11185388817) (w 0xb663a182d888cb 0xad615a867506f5 0x31406583d10089 0x8a611483d4808b)) (q (w 0x6ea1e8c26f1119 0xd7418e41bb828e 0xf601e801a863b 0x2b22080c1b10201) (w 0x6ec04e40e181c2 0x1ce15b8072813b 0xfd20d8c397143d 0x7d41df43d58a4a)))))) (q (q (q (q (w 0x95e0ee8256877f 0x46a1fac1f513fd 0xd64039411b8326 0x6c61e681b080e7) (w 0x1efa1e6c2b707e9 0x64434943f5834e 0x141617e8b068957 0x1142290c4290821)) (q (w 0x4240e94451872a 0x1314372410d821a 0x97c30f45558df6 0x17ae09a89868abf) (w 0x217a2fdc60b0641 0xb2c190463f8ae2 0x1a4e0c986e48ceb 0x1a4a0c6c18d0e1d))) (q (q (w 0x2962349c18d0316 0x2c007801103a2 0x1a9e16b81d483a3 0x2b022abc2070aad) (w 0x25a457e46db85fa 0x1b7e17e8005055e 0x1d021b0c36111fd 0x8ac19147018316)) (q (w 0x4be09783208647 0xbfc39447438682 0x1cb40cf86e68ef7 0x290a0c6c693031a) (w 0x23bc3a9419f85fa 0x1a4e09a84c5151a 0x1e4c3bec2370c3d 0xb5c1778aa30506)))) (q (q (q (w 0xa1412e80448f1b 0x1d343a787588f27 0x1efe0d586f28f57 0x1f8e26188d516a9) (w 0x39617a80e513f9 0x1fa6199835b08dd 0x11be3f4823b08dd 0xcc411583371285)) (q (w 0xb5c0e947e9866a 0xdd23fcc3330662 0x1bb42d04801912e 0x1efe3df87188ddb) (w 0x2a32258c4b10eb1 0x6743964805898a 0x1d9a258c4b1034e 0x1fe2429c809033a))) (q (q (w 0x24c4c9488d86ba 0xaac0ff8282912f 0x1ef63de87f8915b 0xfa2172c2e5133d) (w 0x6b437144198832 0x67440348b9835e 0x199c1b948d58eca 0xa2410f877c91b3)) (q (w 0x14b42d5477d850e 0xa4c2ce48e38a56 0x23d6115856a91e3 0xe7a47bc28b15fd) (w 0x122e246848b10e6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,472924145463132199),(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(13,14362869946),(15,15033811097),(19,109962371203209),(20,109412682498185),(22,127008760782983),(25,8560329705972183711912),(26,2914887322415409610766),(29,9335079425928473149594),(30,117660227707025),(34,435805674616520401644369838214),(37,1085496716571312273),(40,100611824025647),(46,129757607059595),(48,8707921672960638042284),(56,9334975834338937225364),(57,8892389092256384262289),(61,76473450479738993033724076),(66,71335294308875746952953994),(69,8855419025868774957083),(71,626468692314013048385370931338),(78,9335110965419515945117),(84,927837191354318991),(85,562999986770894877),(96,1589806405744066577),(104,517249969260297448407461202620828797698114),(106,279803768576604364068803043350),(107,2031775),(108,127242468005662085500534803),(109,15503999145),(112,103366643605651),(114,950361788238839958),(118,8117409665079062012051),(122,544757697290793403921059741836),(123,121508719665298),(127,7017961338679986557122570189225990),(128,716158662683549838),(134,824252750724522122),(135,100615985488010),(137,9187564043225575653527),(141,1072082975572320985181528924174),(143,12214550558),(144,8670816494189987397805),(146,564566551271195428713596698780),(147,9298140900131283918875),(151,11584825526706189361181),(153,34155733486838174628306976),(155,16980476085),(157,1441220604597805088),(160,846779546028187787),(169,981886983952621703),(172,626470506330030850226552897681),(173,14429896794),(174,8855139800492855271457),(182,1040428282691272873),(192,963853892805468193),(198,711654513233231905),(207,68915892985504014513070252),(210,1139543208487010334),(216,138555176919241),(219,14429896734),(220,869298093987979409),(221,102815948316811),(224,981883686357368922),(226,2031706),(229,842273747780231325),(232,571997215260455925765106925736),(233,94018043199622),(234,98416089710726),(235,124804368777350),(244,14905419600110310195234),(245,95117554827398),(252,1917155),(254,106114483200145),(262,1022419931495760042),(263,32342344752912628957028366),(264,9187564044322335940742),(265,264946977058585738679398121486),(266,197919140020263),(269,102266662445202),(274,13355909257),(276,128103306305670),(278,127558852329543),(281,10994736874783114616842),(282,10994736881380184383498),(287,68915671624575129729958038),(292,6752296548333794738314),(293,8633923006042299809964),(294,1053944578930204810),(299,1657522582549143597),(312,1059696320886729280101571313679),(339,68915892971992665942253714),(342,869298093920878737),(345,711652313672720417),(346,1085495066498539680),(348,5760432135305116150217077826986007),(349,1085473625283657905),(352,7084346957107501006992),(353,4868293345967603203088656224075916),(354,1080969475564880016),(355,8855491110951476633678),(362,846779546430816403),(364,810742502202245148),(365,1117027413601517748),(369,9298023808193931911324),(370,139102986346675),(373,1044962120432017583),(374,1139543212648267957),(398,1139514620849135674),(399,1080962878159519856),(401,1414224295265525786),(406,6936818042713054355603),(415,594245071879327059109264850984),(417,9150593986187239162008),(418,1026919682966642856),(419,123617277192009961460531234),(422,68915893012529460567990440),(427,86446092020557442795700250),(431,106115153797167),(432,869290946961080477),(434,105565398573120),(438,279803768576604378913216659487),(456,8523328107792261324935),(465,8892393620597372199057),(466,179225227747334),(467,130304678666394),(477,963873135131844742),(478,1139543212648169648),(479,9335174030107950293146),(481,5050916748228279694518374927654944),(483,8560329705974532849870),(484,127008761258150),(485,1121528813870252208),(486,1121528812594897041),(487,1139547610761617589),(488,1080969473349263407),(489,1117024664621359272),(490,307042076882487431396084695084),(495,6493907013966452818001),(496,12175328513094859710474),(498,127008761110697),(499,1062978719373934731),(503,76472675437228434505547921),(504,1026919682631073959),(505,7464753747913861870053116304818190),(506,563003285641371677),(509,129207784546474),(510,62871706699349633019265160),(511,9298239962829606625341),(517,34155991763778151293124625),(524,8043721780623295242378),(526,14429896782),(538,1085492868750647503),(545,1085492869623087313),(546,1026944424327389329),(551,1080987069898670224),(552,1008923428546789520),(554,111225787599529900205940815),(556,564565645462391544464620978314),(559,9298140884736309698590),(560,96723363809133160428855328),(562,1040455771018895529),(563,1058470169796780186),(567,76472970648196653763477643),(568,1040432130981970062),(572,136904432869548),(578,6899861494274374975636),(581,1013429227600117964),(583,1013431426757107740),(584,1058456975657246874),(586,1085463728604979342),(587,1026944424662892697),(588,66498483964537087903039633),(589,1121521666642092236),(590,104576031414278396255133725),(591,123709622501529),(592,53199119357155448965939336),(595,1117015867454570648),(596,100067639132328),(597,3579078221848289452046),(600,864778000343506977),(605,9335137989216303423643),(611,94904624852840169098043423),(612,1058458625931436205),(614,7600761188634916823101),(618,1139536064883155144),(621,1139536065151606984),(622,1026944424931295389),(624,6936818045462236225706),(626,1139536064882999453),(629,1135030266232520860),(630,34156139337730741036646417),(642,136352395354284),(644,114860719424487787185266717),(654,16711860396),(655,1884387),(656,12322861933837510909966),(666,15235342503),(672,1044962122311327951),(673,197919140020264),(675,9335115476167445512380),(681,623997044287575777868986876104),(682,8043483056850581823504),(683,74962256293718160435437736),(685,8707655931444491026493),(687,1067478468093370536),(688,8670811983992216232071),(697,1121528813870096557),(698,13577366650333038387277),(700,932341341542989959),(701,136904835514480),(707,1080977169931051089),(712,1135039063399416012),(713,1080994218401956012),(714,1135037413930401964),(715,9298240006267967250602),(721,9187577559523492823249),(723,1085496718383227025),(729,1121523314097201318),(730,1085496716772614289),(735,1121528812326428817),(739,788225053955334286),(742,626472924366164552817562976456),(743,9335156008563756302517),(744,842269349196734606),(745,138554908500148),(746,1080959577744744497),(747,76473745654662473696542925),(754,927841589400035343),(755,62871559003799853940744332),(757,29319808829438023770046493),(762,127558851551271),(763,14351864145614343323654),(764,12765583798204147130397),(765,1950091627960090650),(766,824254950418817166),(767,8265136760399987286172),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,3023169),(772,3514655),(773,3547451),(774,29319698112943135964528654),(775,3219725),(776,3350797),(777,100617059377294),(778,3481873),(779,3547409),(780,14499591248083033849922),(781,3350805),(782,8892357563211104788625),(783,1026919682631098536),(784,3449113),(785,3416349),(786,139101979648157),(787,3547421),(788,3023135),(792,119311441510553),(793,3547423),(794,9335174030110903369933),(795,3187015),(796,1491103),(797,846779546028261515),(798,3186987),(799,8634085101539662078048),(800,1288114707726852110),(801,194068164771872),(803,3350827),(804,12482887738),(806,3481903),(808,3547439),(809,3350833),(810,3383611),(811,3416379),(812,104576031436796394391986205),(813,1080994218401956011),(814,3350845),(815,80273610948675),(820,4169432579004432777248),(821,3318091),(822,3579082725450198679584),(823,14942313105852063088706),(824,80273610948709),(825,810742502202261534),(826,1414228693312036890),(827,15052993570294320398402),(828,1080944184179867760),(830,105565398671424),(831,132506722107561),(832,13825163342),(833,136349240868998),(834,3579064710499651502097),(835,3023183),(837,3481935),(838,3514703),(841,279806791223248854758038175773),(842,30226429389155004641198104),(843,76472638611309126447677608),(844,3383643),(845,2842911),(846,3514715),(848,98967590600782),(851,842273747645841542),(853,34156139369260889183739936),(854,1630397080533745738),(856,1008911880251637793),(859,3383659),(860,3416427),(861,68915671611059932532818076),(862,1058448728514674830),(863,7600896314764337471503),(864,1026919683100868776),(866,6862977020473640075402),(867,136900741677086),(868,138548934877277),(869,29319698112943136233275424),(871,1562766664964194318),(872,24181431311140196295327758),(873,23879015370781403396653070),(874,75264524642109967228846280),(875,129207784136843),(876,3416445),(877,1116998822742360236),(879,8892199938872944361518),(880,1441187618040840209),(885,2535566147130843000300927109513230),(886,34155991763778153507848224),(895,71032435610616092207415434),(896,8264843959342521901081),(901,2031823),(904,810742502202212376),(905,1040455772629557383),(920,5050916748228279694518374927663136),(921,1044962121035997319),(927,869297544030847121),(929,11585118260681968443421),(934,864774697848676383),(935,711652310518341665),(936,1012662457632960654842441908230),(937,12765628834750780792858),(948,1085492868750647441),(952,1121523315976560841),(953,1139547611097555113),(955,62871485144761566481203340),(957,136352395354136),(958,8412557569709665730702),(959,864771402066083904),(960,9335110961021469434012),(962,927821796849270862),(964,117659825176744),(966,463044889690613699734521839750),(967,1008886590141939808),(968,100067437764751),(969,3570137421548684402711922130141318),(971,1139540462862344379),(973,1878069771875614780),(975,279805884528888647386187292704),(977,1139531665762648237),(979,1135006073687965820),(981,864778000075071521),(986,76171514199764864455123160),(987,1139547609687883957),(988,72846340947973834312122568),(989,6973711533054597242971),(990,6936818045462168944774),(991,7084234350619175419937),(992,1058448728716075162),(993,14362878135),(994,770207355635908746),(1009,37783211944481459865616416),(1012,463043377573595008880301309966),(1020,6936818045460759527558),(1024,19647258394225192691089440),(1026,106389641527147222668673053),(1065,1035933478015475745),(1090,9298212923638247186507),(1094,76471457997153916479946886),(1095,12322934001327489499206),(1096,125359158403281),(1097,3383583),(1098,2629919),(1099,1085463728873414795),(1100,10551947470165694996502),(1101,3547457),(1102,238048629882912),(1103,157784281055264),(1104,3383599),(1105,12986944725439260139551),(1106,29319698112917294823981078),(1107,76472970648195005167239307),(1108,1026940026280878283),(1109,1508768004556062768),(1110,1085468127255675049),(1111,103366643761179),(1112,1441214007527989280),(1113,8855419025868775497821),(1114,711654513232846881),(1115,10551947470165694996494),(1116,684626314707607585),(1117,131952738099312),(1118,11142315338119512449038),(1119,869294795721678993),(1120,139104596893867),(1121,2398346977998832664602),(1122,54104042550657984898613279),(1123,1139543212648366288),(1124,1950094375933706257),(1125,1044962122311065775),(1126,9187564043226314105007),(1127,1017919076418715694),(1128,1139543212648317130),(1129,19647258394216945615552526),(1130,1031429878388105249),(1131,1715924790516776992),(1132,235299850911776),(1133,117657543196806),(1134,3514721),(1135,2892097),(1136,1445708812874547232),(1137,16175112400),(1138,2744623),(1139,1292586425543950368),(1140,3121473),(1141,1445681871819456526),(1142,29319845722916825407553568),(1143,2892123),(1144,13577312604388730609711),(1145,3121499),(1146,129758144315435),(1147,96218407903275),(1148,1040432131049119914),(1149,7822338331537795268742),(1150,16980418780),(1152,1040432131183337622),(1153,103915594293390),(1154,14315123807345938333762),(1155,16980418748),(1156,6936818045462169100422),(1157,103366643826827),(1158,1139516821147566234),(1160,1062978718233223343),(1161,3383631),(1162,29319698112943136232964110),(1163,3416411),(1165,122407096840658888262115334),(1166,24181431293125797785845774),(1167,136904835776624),(1168,1085494517078286505),(1169,1139540462862180509),(1170,2398292919958622093326),(1171,8265123215508995563547),(1172,842269899086880907),(1174,132505715417264),(1175,3481969),(1177,1135030266030686301),(1178,129206173802669),(1179,2398292928205429145614),(1180,1441187618846318624),(1181,864788446912544912),(1182,122105197422654854925770786),(1183,12550840474),(1184,1135044010866049236),(1186,102816485294234),(1188,96218677321870),(1189,1139544860908806301),(1190,139102985756733),(1191,1085497268072161446),(1192,1139539913509036205),(1196,1080969475564880044),(1197,14020088508102268911676),(1198,13577366650333239574576),(1199,8855301946026721869968),(1200,7084401006900703273116),(1201,8265082710607321956496),(1202,6936818041062713122950),(1203,8486326530506415587462),(1204,106115020226720),(1205,869297544030929050),(1207,136905573990569),(1208,8892375597952793968813),(1209,846779546095444138),(1210,1360184397399375886),(1211,139104597278893),(1213,13356005721448725102666),(1215,29319698112917294823981070),(1218,1562802403186245664),(1220,102815746965565),(1221,842272647530389658),(1222,13577312604388730871887),(1223,1085494518957400233),(1224,792729752825897095),(1226,37782916796576828725092377),(1227,1585381974309830688),(1228,1058449279075868826),(1230,1085463729074946190),(1232,111225344855148633803726895),(1234,136904701657257),(1235,1139541010403442861),(1237,8560329705974331457736),(1238,1044962122311000233),(1239,1121530463808970968),(1240,29319845736440270149992480),(1241,129758143275051),(1243,12765561280205473407007),(1245,16108036313),(1246,240188175867049786649616834577),(1248,1121528814205984976),(1249,10551893412126692425745),(1253,12765709898993713274909),(1254,8670987648019868237962),(1255,869298644146520221),(1256,103366643761299),(1257,1085497266528559277),(1258,869294795721638041),(1259,10551947455322220896270),(1260,564555066033151200969620537478),(1261,1085494518957662409),(1262,1085473625686147217),(1263,1121523315976626377),(1265,132506990485680),(1267,1044962120432017577),(1268,1085495065357689003),(1269,37783211944482009621430304),(1271,1139539910891774106),(1272,1040455773166624934),(1274,1139543211641364653),(1276,194068164870176),(1278,837770147146154130),(1280,1121521666105204940),(1281,1062978720112394410),(1282,1135044011470029001),(1283,15369691343),(1284,842273747780214938),(1285,76171182131347188388020378),(1287,1085496714558021774),(1288,1441220604597854240),(1289,1139539913106366621),(1291,1139539913106481325),(1292,1139547609687875765),(1293,104576695564622343550132250),(1294,846779546498138282),(1296,1121528813870399654),(1297,842273746773524627),(1298,968376736504135827),(1300,584376614251204040031361687691),(1301,4178636939804741314811721683304474),(1302,711647911263723535),(1303,927828394320977935),(1304,13577312602188029493265),(1305,34155733468823776722681870),(1306,36558191914892600202963949795669016714),(1307,968374537145409671),(1308,12987070831177165439005),(1309,1085496717980573866),(1310,12322934001327489499150),(1311,911186135677808726171221499951),(1313,8412526042313250930856),(1314,846779545692659851),(1315,846779546095444141),(1316,465521978694990563564387024926),(1317,1139547061005811892),(1318,864790096045736000),(1319,7084337941660231131200),(1320,623997044324487282614945054891),(1321,8043645166094993940544),(1322,102816283992218),(1324,8523413693231168536710),(1325,12550840490),(1326,11745444009),(1327,9334894774494990540970),(1328,842269349196808334),(1330,6863013050369096958087),(1331,9298140877039728304144),(1332,1794230),(1333,12322906976431257542726),(1334,12322906976431257542670),(1335,9335151509361906786461),(1336,9335151511563211866284),(1337,435806883542358030672054009992),(1338,623994626140594960057253593259),(1339,127008760971369),(1340,71032730812578761746538634),(1341,1058470170803527855),(1342,1040457423172321486),(1343,127008962691278),(1344,118208103972894),(1345,1040455770549117063),(1346,96768768532615),(1347,1121528814205984944),(1348,1085496717980590253),(1349,130303873360038),(1350,12987016787981905813536),(1355,1121523315976298665),(1356,226503757791264),(1357,166580374077472),(1358,139104060145757),(1359,9298280541963685331113),(1360,1080981022584717456),(1361,96768768655499),(1362,614091105678746976315996758189),(1365,1121522216330772632),(1368,8744810635517526139046),(1369,68915892985501815422681256),(1370,981899631557959818),(1371,129207985979598),(1372,16175112368),(1373,124806315221163),(1374,8265069165717538734161),(1376,136351522848936),(1377,13355924648408021327914),(1378,1058442681200779430),(1383,124806650757288),(1384,8412557571359201657000),(1386,65893947393870761792094364),(1387,61057653792573688533360749),(1388,1058449279075877039),(1389,1012654900665982928595003260938),(1390,68915671624569631903293594),(1392,124806852108455),(1393,626465670110198494160244326538),(1394,842270998598623371),(1395,824254950485901447),(1396,851276548451647627),(1397,846779546028318867),(1400,927840490828922958),(1401,981870484633411611),(1403,75264524642109965081100456),(1404,139104932995265),(1405,1008905284121591904),(1408,711654509138894875),(1409,100953939941889617062133774),(1410,1008885483583037465),(1412,126455918198952),(1413,24181431311148993462222862),(1415,9187442432838879813744),(1416,11806425149670160719904),(1417,8265069139324829949967),(1418,16711983320),(1419,1085463728873529489),(1421,1067480117562171565),(1423,963857184830136335),(1424,963869288183488657),(1425,1062978718233125037),(1426,963857186977865743),(1428,12766061180315008196639),(1429,127558517178534),(1432,8523413693231168536719),(1433,224305204486150),(1434,21763284487978060213207046),(1438,824255500577259655),(1439,1085485170021507247),(1440,13577312602188029632529),(1441,96768768655375),(1445,9335174030111171993776),(1448,963883577539043409),(1450,14020088509750865256508),(1451,76473745672688417816322255),(1453,122406174417886809864421391),(1454,129206173704365),(1455,136903560454316),(1456,1085485170021507217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2050604,get4 s2050604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2050604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fe38381a90e4d 0x2a7a1e3c545078d 0x2bdc2a28539042e 0x243e09f84b4842f) (w 0x1d8a34dc8990d36 0xace1598721160a 0x20a43fe81af0ded 0x1c640c587589233)) (q (w 0x65438647198e72 0x24ae03f8b0a8e73 0x1bf22fac5f504ed 0x22e645c87210352) (w 0x24c621488e71385 0x250e15e82b70381 0x23ce4ad88f30ea5 0x218239cc18f0e71))) (q (q (w 0x183c359463f8c7e 0x209c21388548c1f 0x6744c289b6928f 0x1d040c7876292a7) (w 0x278a258c4b11006 0xe4c2ff47418afa 0x1d74213876a8bff 0x17ee2fd86ae92ab)) (q (w 0x1efe45c87bf1005 0x181e4588607147d 0x1cb24abc1bd0559 0x1c6439c870f0342) (w 0x133626688368343 0x1c3e39d89cb0eb9 0x1c6639d89d70eb9 0x1bcc1ed842b1255)))) (q (q (q (w 0x1ce61e8880b101a 0x1baa495c8e91621 0x1bae440876b0116 0x26424b6c4291379) (w 0x5140eb49798412 0x2606213888092fb 0x14f22d9c2010b65 0x25f24c1c3af0412)) (q (w 0xf6c4c0497d828e 0x21924c0c4150826 0x5143c2463f8c7e 0x24ac4ad4785828e) (w 0x256e0dd800e9257 0x25ca4b6c19b12d9 0x26161b9828b066e 0x261e20283f91221))) (q (q (w 0x1afe14986bf04e9 0x1db24c2c98506ed 0x1d524c8c863033a 0x74a4c9c7d3033a) (w 0x266e17a8a370216 0x81c17a82cb1185 0x267e52d823e9187 0xac57349a394ba)) (q (w 0x18ee574863a9353 0xa140c2878d0669 0x7fe141820503fe 0x123c6c77d0009) (w 0xf6c42149b5850a 0x26e658f86f8936f 0x174a4dec07d02f9 0x19da4dfc9af05d2))))) (q (q (q (q (w 0xc5a33bc4810906 0x225450849c585d2 0x2aec52c49c7916e 0x272615189790506) (w 0x278621184c10a19 0xcb24f1c0fb0c05 0x52456e432d85ae 0x1c006811493cb)) (q (w 0x274e2c589d293db 0xf2a4f9c5c9135d 0x2a1a4fbc9c104ca 0x7ec49b49fb8b02) (w 0x2836200856a93ff 0x146a306c4270c19 0x10620dfc1bf092e 0x130c259441987ee))) (q (q (w 0x287e10286bc942b 0x7562bc80a103a9 0x289e16b80df0669 0x18ec51fc2ef15c9) (w 0x295e088877e9483 0x3a196c3590659 0x25261208a611292 0x200a530c2070a79)) (q (w 0x2343c64a6380a2 0xb9c2f8478d80ee 0x33a548c5cb151f 0x1db2549c26104ce) (w 0x28643c446c78d8e 0xfe41f44a958036 0x3c00589d887d3 0x2672507ca0f13b3)))) (q (q (q (w 0x19fa4f4c2a513d2 0x14bc221467f8aa2 0x162c4914a9f9382 0x26943b981f89247) (w 0x26bc4f98a9e8ee7 0x237454e850c953f 0xa943d886e10cce 0x108437b88291232)) (q (w 0xf342b98a9f150e 0x1ff4578858b13ee 0x26bc2e5877313e6 0x16243b888fa8f63) (w 0x2b3c008800f0016 0x1ec421a89f71382 0x27cc3b9852f0b96 0x172c5844435935e))) (q (q (w 0x16ac2ef858b0cfe 0x15442c58b088f63 0x154458448fb8f62 0x17642f745518f62) (w 0x1ec447d855113a6 0x1ec617d87d88aa3 0x21722a8c4350aa2 0xdcc33388dd0a1a)) (q (w 0x108419b86b11012 0x10d42a8843b0872 0x7d42c585468873 0x154421c8b09086e) (w 0xc143ec4437886a 0x1ec421a84370873 0x14bc5ab4437886a 0x10ec2d185ec8877)))))) (q (q (q (q (q (w 0x10de2a88437097a 0x10da21dc57d0a8d 0xa9452344378a02 0x10d421b882e8a5f) (w 0x10de1498668886b 0x14da2a8c2431309 0x146a1e2c9ab078a 0x33c021812909ba)) (q (w 0x13c4412412980da 0x8e42e345a389e6 0xf4449b87388b8f 0x32c0d08005145a) (w 0x97405683070602 0x144c28a822b04b2 0x17cc4e88aeb1496 0x168c27a835b134e))) (q (q (w 0x514006800909e6 0x295406f82f503f6 0x212228ac4f11092 0x2b8c2f945ed89e2) (w 0x17b41ad88a7134e 0x7d427a84ef0a2a 0x13c4277883914aa 0xf2617783c88a2b)) (q (w 0x7d4278884109b6 0x7cc2f0851503f2 0x26dc20844db83da 0xf261e488408a2b) (w 0x163c27885cd108d 0x17b61ad85f303ea 0x210239cc35112ad 0x22743ff47b194b2)))) (q (q (q (w 0x2a6c47a827491f7 0x167c2b789110f66 0x10ac3ff88fb0d9a 0xf6c42183d70036) (w 0x23ee27a883a91eb 0x6640d789118ebe 0xf1247ac7ff11ea 0x2c3c2c0891983f2)) (q (w 0x211c54389f70a8a 0x1249bc8451082 0x3322a8c6e10aa2 0xb52066c097007e) (w 0x50406688db0776 0x89c30f40cd8562 0x20fc4b980cd0a5e 0x3360c482b10b62))) (q (q (w 0xb560d3818f1221 0x1ffc06686e18e7a 0xd32066c189055a 0x90c2ca42ad861e) (w 0x8740678283080e 0xd541ae87890082 0xab43ff82d50e7a 0x62441f80cd04d2)) (q (w 0x33615885b10b5e 0x6c10ec2ff0f9d 0xac415689dc84d3 0xa1c3e28186855b) (w 0x2c5c04d89290202 0x67439e875f0286 0x20ec15687ff034e 0x20fc13480cd0892))))) (q (q (q (q (w 0x2442066c2b10312 0x29d2156c1ad032a 0xd3c1a98a5d044e 0xab43ff89dd069a) (w 0x1c741588189107e 0xc0455240cd819a 0x6c3e789dd0dbe 0x20fc13782b1019a)) (q (w 0x1f0c3e740cd8312 0x24422cac01b069b 0xc3c38e81a30316 0x25a41a887890e7a) (w 0x62415f873f13ba 0xab43ff42bf8b2a 0x13d400f42ad857e 0x33c0b081be861f))) (q (q (w 0xeec125803f0096 0x1e2449f82e705c2 0x112409485b1044e 0x3340c4883f003e) (w 0x1b84156871d0b2a 0x1ffa025c2bf0ffe 0x92e15f812985aa 0x10402c898b0f11)) (q (w 0x10603380cf0196 0xac0b985110255 0x24fa05cc03f0172 0x32e03781bf02c2) (w 0xd5401f80b9018e 0x32c0b440b981de 0x1c7407780b90776 0x20fc27a875f032a)))) (q (q (q (w 0xd5415f87ff0312 0x11242ca804b16c2 0x1c74187875e8097 0x12c41d81ad033a) (w 0x12e15f87ff019a 0x12e025824b0e79 0x1f3c0c582ff0e39 0x9a438e40b98e7a)) (q (w 0x23ec01e873d0346 0xf601e80b90ebe 0x211a05cc30b108d 0x1cfc05c87890622) (w 0x4a401ec189007a 0x5a405b812a8173 0xc5442340b792ca 0x2dc1aa80cb8f12))) (q (q (w 0x1cf401e801b0312 0x126424b40b78172 0x2dc05640cd8a22 0x1c7446d80eb090a) (w 0x2e439e8189032a 0xf400d87ff0ebe 0x144c59085e6816f 0x5a40b5835509ba)) (q (w 0x25940954129907e 0x5a626e81670086 0x1e245908219050d 0x1214094816901da) (w 0x20fc06680b70036 0x1c7446d80eb09e6 0x1ffc27a875f032a 0x62405c873d007a))))))) (q (q (q (q (q (q (w 0x32e07680ca82d3 0x59c02180e10255 0x6c24280cb09ba 0x1c7446d80eb019a) (w 0x62405c873d032a 0x1ffc27a875f107e 0x144c1614043807a 0x2dc0b4804302d6)) (q (w 0x236c0758485019a 0x1cf400d8189107e 0x1c74279804b0172 0x1ffc27a875f032a) (w 0x25640204043807a 0x6240b581290a26 0x19c0ca871d0096 0x6c05c873d0376))) (q (q (w 0xf43ff84f50ebe 0x32e24f851a816f 0x31c02c833302ca 0x11143c480410442) (w 0x6ec05b80f101de 0x62441f804300ce 0x1c7405c873d0036 0x1ffc27a875f032a)) (q (w 0x48c28d4041807a 0x65438e80f1088a 0xf43ff84f50ebe 0x62441f80b90e7a) (w 0xccc12c89588087 0x33c04b804301ee 0x6c0258189018e 0x1114020803f0012)))) (q (q (q (w 0x1d7c0ca871d01e2 0x1cf401e87ff09ea 0x6fa021c83f0172 0x1114021806f02c6) (w 0x2e439e883f01e2 0x13d43af81950e3a 0x1f3a021c03d0ffe 0x10c066812b020a)) (q (w 0x65438e8041007e 0x62441f84f50ebe 0x2e439e803d0ffe 0x8ac2b589b68083) (w 0x167c13a84110ade 0x18bc497864d0d16 0x10e149808d02fe 0x1df4061835502e5))) (q (q (w 0xac0218005150a 0x2ad409580f90062 0x62441f84210a2e 0x20e40a3812d108a) (w 0x13cc02585a30292 0x1d7c0ca871d007e 0x1041dd87ff0286 0xf400d80b90e7a)) (q (w 0x25c1ac89588087 0x1bc06380cf02e6 0x62441f8043037e 0x65438e803f0096) (w 0xeec3ff81430ebe 0x6c05c873d0082 0xac0634043807a 0x123c28981610256))))) (q (q (q (q (w 0x1c7401f81890086 0x1ffc0a1875f032a 0x2e439e80410776 0x32a015c03d0036) (w 0xac078815f088a 0x50c3af81950e3a 0x6c0c4883f0082 0x2e439e803d0ffe)) (q (w 0x25941aa89488057 0x61c080810311b6 0x1d7c18781430136 0x20ec0d6819d0e3a) (w 0x1ffc05c873d0056 0x62441f803d0036 0xae10e87fe8037 0x1be441d81af0302))) (q (q (w 0x664015403d8036 0x6c37c84f50ebe 0xd343ff402b807a 0x1be4015871d0352) (w 0x130c285401b8036 0xf61ed896c8057 0x25ca01fc5490b61 0x10611b834f0542)) (q (w 0x23aa021c9c50bbd 0x12e14988b1011a 0x19e2d184f51649 0x143a05bc4310a19) (w 0x131425b40b9884e 0x20e4402883a8197 0x140427d84f5104a 0x172c53840cd8036)))) (q (q (q (w 0xd5452140eb83e6 0x4d406540ed86b2 0x203439c801e8197 0x67438387490e4e) (w 0x21840cd8191032e 0x3c6103887a81df 0x3de0a281470cf1 0xa0c52e8261063d)) (q (w 0x904078810185ce 0xa2402b87bc8207 0x3c41208103000e 0xa9c020819e8207) (w 0x41643782d105ae 0x21ec091c02d08e1 0xc1418f823703f2 0xb5c33c82d1110e))) (q (q (w 0x22544e141298206 0x23fc3b5812d0aa2 0x28c08089990e0e 0x20cc09486bd0ac2) (w 0xc1418f82370af2 0x4144068887060e 0x3c416b82d10cf2 0x3c607882f50206)) (q (w 0x2a8c14480930591 0xc1418f41038482 0xcba082c88705f6 0xbc408282370202) (w 0x19e2078c0f105e6 0x1fd2080c10b0222 0x200a082c855027e 0xa4c13941298e9a)))))) (q (q (q (q (q (w 0x516155816c8257 0xa8411b834f09c1 0xe0c2ae881c8293 0xfdc1fe415f86fe) (w 0xef411188c682c3 0x5961158b0a82c7 0x10620b3c0570665 0x91c522416980b6)) (q (w 0x5fe046841482d7 0x9b42b5805507d1 0x15611e8585142e 0xa0c0c0c2a50d81) (w 0x21020c8c2d1115a 0x27d42f6419f8a76 0x1bac42a41a9942e 0x87629e8840837f))) (q (q (w 0x1c843b181950251 0x13940a841298f56 0x54650b89ef09aa 0x8861ba88e916a9) (w 0x1e8a125c29312b9 0x2832134c4df06b6 0x9040c842a187ee 0x218431f88f0854f)) (q (w 0xd2449542ad9006 0x210c3ff88490e7a 0x83c3a242bf923e 0x83e43c88510ece) (w 0x14f2161c23b04d9 0x1d6216aca5908f6 0x1dac3ae87630f3e 0x21021a7c76308be)))) (q (q (q (w 0x117c3b1435589e2 0x209c149822087fb 0x20cc41b88290ffa 0x106646a885a8443) (w 0x10c62c38abd10c1 0x51e0a781471265 0x31420b8b5d057d 0x12c449981c3018e)) (q (w 0x1534360895b00d2 0x7c11484f909fa 0xafe002800709e6 0x105e12386d71415) (w 0x13f416882bf1081 0x13f400f8aab0602 0x26e44eb42bf89e6 0x224c3af873d1072))) (q (q (w 0xddc4ad84458cc2 0x1453183d1044e 0x2aac27c82b30602 0xace27984fd003e) (w 0xb441598095057d 0xccc02e8b2a8567 0x8ec27e826104ca 0x12160348044857f)) (q (w 0x11141bb448f800e 0x12c427c84fd07a2 0x254242444589e6 0x70c53182bf088a) (w 0xbbc360895b000a 0x2aac1598301060a 0x13f400382d1003e 0xbbc144409589e6))))) (q (q (q (q (w 0x254159c2410142 0x14ec20d89f6812b 0x1b0417788410a8a 0x2aac18284fd05a2) (w 0x13f404a82b3003e 0x13dc107409589e6 0x1124417884110ba 0xe9c2b989350b5e)) (q (w 0xc14360895b0c3a 0x2a402d807705a2 0x16402b8333012a 0x2ae405f88e28567) (w 0x2a604a80a90566 0x7d429585391611 0x84c42840bf8a52 0x51c41788790ece))) (q (q (w 0xd540a3c14f025a 0x17436b85390427 0x9942d48a2f0666 0x68411d82b704c2) (w 0x11d42ec819e8567 0x13bc28983b108ba 0x10f4221849b09e2 0xca4161419f800e)) (q (w 0x258c2c6806b00c6 0x67c0e1848f0896 0x8ec05481b10566 0x2fc4ad80f30d82) (w 0x2541778301000a 0xb44182830705ae 0xd54517814680c7 0x8a41d3826b0192)))) (q (q (q (w 0x68400385b10b5e 0x147c51d83070602 0xcca035c23b13ee 0xadc1308a2f0426) (w 0x27dc28f8a3b00d6 0x256c11d81a100c6 0x1405480bf0d82 0x25418382ef0602)) (q (w 0x112a031c2d1060a 0xe6c58a88e30a2e 0x83c42e406b872e 0x1ac17782a68153) (w 0x2540318241112e 0xc04177810280c7 0x90452089a303e2 0x14e4434406b85e2))) (q (q (w 0xc1423c86c10a56 0x298a05fc2ef05a2 0x1ec2064c7ff09e2 0x2a4c0b340f383f2) (w 0x10842c38069018e 0x24bc46e82ad0a1a 0x24cc23086650cce 0x13c427b80c90386)) (q (w 0x1c29f822901e6 0x1a60dd81a10476 0x13c427b878d0151 0x14e4420882f0ece) (w 0x6ec0fa81f900d2 0x68423080c880d3 0x53c1d383e68153 0xf7c51640f38476)))))))) (q (q (q (q (q (q (q (w 0xf5c02d8415081e 0x40e13382e3126a 0x1d7c06284f10385 0x2a020a3c78d145a) (w 0x104c3b5875f084e 0x14c5ae814702f6 0xccc56a812d00ae 0x8ec0fa82d10206)) (q (w 0xe8407981bb0342 0x16dc3874053844a 0x20dc26686810442 0x2a3449341038b46) (w 0x24cc3c6817b0116 0x19c4eb4147869e 0x13c439e875f1072 0x14c29d853f028e))) (q (q (w 0x237407980c90206 0x199c44989130d32 0x105c28f80a90cc2 0xc040d0800500d2) (w 0x7d40dd82ef060e 0x254031806b017e 0x33449b405385a2 0x118433388dd0e7a)) (q (w 0x15cc0c381890392 0x119c2b5851f00b6 0xe9c0dd84f509fe 0x18e0a5823b0666) (w 0x210c2b9892b1089 0x19e19b88411092 0x62445c80910089 0x18c0334069800e)))) (q (q (q (w 0xc3c0028a6300d2 0x24cc13382e303fe 0x7b411d81bb0666 0x13fc0a582f105a2) (w 0x18e02984fb09ea 0x19e16883050d81 0x18a034c3071555 0x1a4033823b12d6)) (q (w 0x14c0a584ff09ea 0x18e099884480a7 0x141af830110c5 0x159a035c14900cf) (w 0xb4436d40918486 0x21ca035c30100d6 0xde419740958602 0xbdc0a48ab30c3e))) (q (q (w 0x1ac04a806705fa 0x1ae58d887c80cf 0xd8c03581f31495 0xd84560406b8a0a) (w 0x20d204ac2f705fa 0x1db409f89310e16 0x6240de81b50e12 0x1fdc0e284c3012a)) (q (w 0x256035888b00ce 0x130c2f585bb13d5 0x46439440bf8682 0x1a7c313815705fe) (w 0x2ac09a85f90d36 0x222c1a084c30eda 0x35c03387f70e96 0x28e405f85fa8157))))) (q (q (q (q (w 0x4d444583410156 0x19e03387f70e96 0x1d2c03381a30ef5 0x1403581c5012a) (w 0x1ae5a8884480cf 0x25642f83db0da1 0x6fa01ec4c30079 0x22243a4876b011a)) (q (w 0x10ac20940ab9066 0xed41dc859a817f 0x289c12d80e08193 0x35e0f98a5e819b) (w 0x157a070c65b0b26 0x121c24540f38a5a 0x46657c84348207 0x151a0a3c1ed091d))) (q (q (w 0x58c0ac4149920e 0x5660cd893082af 0x16420b1c01b06ad 0xdbc30340e181c2) (w 0x52e0a5894882cf 0x1e4a0c3cb150aa5 0x7d40a8419f83da 0x16b4299856882a3)) (q (w 0x16044ce805b1406 0x6d615282390506 0x67a0a5c09f0295 0x234002419f8546) (w 0x6fe46e80b88377 0x19a0e2c28b1685 0x2b0a033c86306be 0x211a0e4c4b90b86)))) (q (q (q (w 0x19e03381ff89e2 0xbd2107c5151071 0xfc400586c1022a 0x2adc00741158022) (w 0xc0403342138dfe 0x44408581ea80cf 0x22d438087208443 0x8a617286c0844b)) (q (w 0xa942d78ab50ad5 0x6d62c08239036a 0x5c211dc6cf0969 0xc423e417180da) (w 0x5b2018c3af0a7a 0x17ca111c9ad0446 0x1f9a135c35b134e 0xa9e3ae8827027e))) (q (q (w 0xab6004800d014d 0x1daa159c88510b1 0x264440740ef81de 0x212c04a8828857f) (w 0x28f455e40958ec6 0x28443f542c38822 0xb96589876285c7 0x20ca17bc4c3106d)) (q (w 0x209a17ec76b011a 0xaac0c042f785ee 0x7560ea82888303 0xbfe2b280f30ad9) (w 0xc0623588910f71 0x17ca187c0670ea9 0x2092194c26104ca 0x15ac421875309e6)))))) (q (q (q (q (q (w 0x198434c84b707ae 0x19c3ff801b06ee 0x20e4199812d0f9e 0x12f412c828b0b2a) (w 0xca4132826109a6 0xbe43e7432989e2 0xd5e02d83e8869f 0x1cf21afc4f10b29)) (q (w 0x2c0439b437993ae 0x13c41a643b18262 0x2bcc1d887ea876b 0xca402a84da8763) (w 0xd6c423884113ee 0xd7c41f87cf0d76 0x13d428984f109e6 0xde202ac4ef09c6))) (q (q (w 0xc143e74329811a 0x154278884706f3 0xf7e27887ce80ab 0x13c41ef82fb108d) (w 0xcec3fe405580aa 0x2344da43e78e76 0x89c29d43e980ee 0x187c18e832e8837)) (q (w 0xc6c47e81250452 0xc762788378824b 0x13bc27a8a19024a 0x4960ff835f00aa) (w 0x6a602a835f0352 0x285c4fa826901c1 0x49402a835b0be6 0x7e41e440e186be)))) (q (q (q (w 0x285c13580e10352 0x13c402a835f024a 0x38644d88b080ab 0xf2a092c2e9151d) (w 0x1d620d4ca870802 0xc4c38a4269861e 0x115c59a426b80ce 0x1d4c259801d0092)) (q (w 0x244c34c8a6d081e 0x1404094401d87b6 0x19c3ff404980ce 0xc4e0528a1e861f) (w 0x2102114c8fd0451 0x1ac21e4c1f90e26 0x2b42200c0670a02 0x103e29582f5044e))) (q (q (w 0x2b74449812d02c5 0x8f41bb84450cc2 0xc142a284790baa 0x1ccc389852b108e) (w 0x1004280830f00ce 0x13cc1e48313000a 0xe4442041639082 0x13cc024431382c6)) (q (w 0x19dc09c87508093 0x130c01583d7096e 0x1c74424841f0aea 0x20543c388391076) (w 0x1a6449788dd107a 0x1994333875f0842 0xa4c45886690cc2 0x14040fc8151108a))))) (q (q (q (q (w 0x14fc2a2847909e6 0xeb439987130a96 0xc3c00a80491082 0x26427c80070012) (w 0x14189884702c6 0xa1c17d8b208093 0x2644238049040a 0x12627e859502c6)) (q (w 0x156a04cc00914c9 0x58e1bb83730516 0xa0a189c2930dd9 0x8161028237054a) (w 0x160411e805d0109 0x1d7c194883880bb 0x2a43308893010b 0xc1c0d084f10b46))) (q (q (w 0x257a1c8c067000a 0x16042b543ad83de 0x22c446f80b88793 0x107e27884308803) (w 0xa542d0821504ed 0xfc45678a20842b 0x9fc1168412886b 0x1a1c518422d80ee)) (q (w 0x73c5618798888b 0x9ec15041cd839a 0x73e2bf81a91382 0xf1213dc7410875) (w 0x2402150c9f70a8a 0x278c33b443b85c2 0x11862a28a5088bb 0xef2235c2071445)))) (q (q (q (w 0x8242b0427b84f6 0x836130820c8413 0x5141528a5b1499 0x516103828300ce) (w 0x81c141820d065d 0x104429f88aa841b 0x1bcc017842b0a76 0x2d74151890907ae)) (q (w 0x201c10f8ad104c2 0xa0c14586bd00ee 0x81c16b81d50ffa 0x19c1218145101a) (w 0x26a436b877e828b 0x24043e0820d01be 0x37e0338243028a 0xbe4175847b13d9))) (q (q (w 0x2d741648a4d0b4a 0xa0c48080670ad6 0x16c0498a5d040e 0x14fc116405b88e2) (w 0x293c02d877e828b 0x1ffa02dc06708e2 0x19c02d810b8216 0x266c3ff405b9202)) (q (w 0x81c02d824503ab 0x28dc3ff405b80ce 0x1b0202dc06700b6 0x19c02d880705c2) (w 0x14c44dd847c841b 0x13f427f80a6845b 0xa8c10d8009001a 0x16c238820d03e6))))))) (q (q (q (q (q (q (w 0x27f2106c0df043e 0x9141a282d314ae 0x19c403821f041a 0x37e02d80df040e) (w 0xb8411c83650d81 0x16c18780df0506 0x19c3d68207100e 0x105427b8a5280b7)) (q (w 0x202c10387fd14b2 0x1eb453083a100b6 0x115440840df80ce 0x244c2f788030d86) (w 0x233c3fe80df09e2 0x203c3ff85d913e2 0xb4558824d04b6 0x81c03b827d00b2))) (q (q (w 0x7e4465853f1016 0x16603387ad00b6 0x26f206fc9f10ffd 0x19f41a2420d8326) (w 0x201c1f28059050e 0x1eb402d81f9040e 0x1194542405980ce 0xcac568840f12ca)) (q (w 0x201c02c8237064e 0x16c0fc88cb040e 0x203a02cc0670f5a 0x2a8c0ea421b80ce) (w 0x81c40382fb068a 0x16c0fc805907ca 0x16610d80670f5a 0x2fa085c0670215)))) (q (q (q (w 0x1ff437980bf888a 0x42c3bf80a10126 0xe84465853f119e 0x16c0fc812314c2) (w 0xa0c145847100ee 0x19c3d6820700b2 0x2fc06f87fc8217 0x604151880d0de6)) (q (w 0x42c48082e1149a 0xa0c11180770516 0x14fc1d0805908e2 0x201c0fc88cb14c2) (w 0x19c02d87ad040e 0x12fc260890480b3 0x1d3c27f871c80b7 0x1f43e640bf8e42))) (q (q (w 0x8dc06b40df8dde 0x159c1eb816481af 0x11c443e410b8aca 0x59605087df0247) (w 0x2941038a250d05 0x1f7c091884710fa 0x11c43ef412382ca 0x19a202bc87d00ae)) (q (w 0x13c444384310332 0x1db40c887090a7e 0x28c51b80970a76 0x211c5128683005e) (w 0x81c02c82830516 0x21f4137887308e2 0xbe3ef812300ae 0x87c56882611331))))) (q (q (q (q (w 0x1a0c4c18a3703f2 0x81c4238283144a 0xbc439887d0fbe 0x2b04130890880af) (w 0xcd400382d1043e 0x15c01782070506 0x90c017c87d0fbe 0x424480887c80af)) (q (w 0x27c051868305ae 0x24c34141098fbe 0x9f45414093812e 0xbc43e824103a6) (w 0x2bc156805703f2 0x28943ef40578212 0xbc04bc281108e 0xbe02b87090126))) (q (q (w 0x29434180970245 0x2022017c02f0142 0x276202bca6300b2 0xf7a049c2a90546) (w 0x2c542214097860e 0xbfc10740a18a2e 0x13c4277807702d2 0x17c0b740a58842)) (q (w 0x13cc5ae8263156a 0x17e28c851309de 0x13c427a8115062d 0xf1402e81f88213) (w 0x295451189670422 0x13cc00482d7019a 0x17621e84f109de 0x1b54543858103f1)))) (q (q (q (w 0x3d208ac841019b 0x19a43ff412386b2 0x14fc091818d0156 0x25041fb84030992) (w 0x13cc550844d07a2 0x145c289842109e2 0x6c427780970a32 0x2ae27a8055000a)) (q (w 0x177c02984731469 0x9842d48333065e 0x454050834504c6 0x13bc27980ab00ba) (w 0x146428984f509e2 0x1540d88517162a 0xa0c51f80a680bb 0x13d410282a5133a))) (q (q (w 0x2cc2050c23709e6 0x81c23880ab83f2 0x11340c383f70992 0x13cc11b80a11542) (w 0x1540d8851709e2 0xc7418b810900ba 0x25c28b8b1506be 0x51a02ec4f1069a)) (q (w 0x292050cab502d2 0x2960f685a30d1a 0x199c3ff801b06e5 0x9c10e4115866e) (w 0x45405280c50052 0x1464278826704c2 0x67a014c1f903da 0xcbc2ca40a5967a)))))) (q (q (q (q (q (w 0x9c17780c504ba 0x212062c51909e2 0x54a042c0050342 0x11401282f50656) (w 0x1b4250816f04da 0x146428984ef09ea 0x2254042402583da 0x31401280858152)) (q (w 0x13c427780a5000a 0x16442d1851909ea 0x96224843f00aa 0x13d4056802d1081) (w 0xb627981f909e2 0x13c401682370b29 0x9405d8a2904da 0x7b418b8517162a))) (q (q (w 0xa4224843f0b22 0x1540d8805d076a 0x10dc4224025812e 0x177c29f87ff0036) (w 0x13c407a817308e6 0x146428b85130842 0x14042802d812e 0xa401280c30546)) (q (w 0x6c427a84f109de 0x17422485a300aa 0x25c1da81ed062e 0x17c56a8594804b) (w 0x13bc1a2826116ba 0x145c58a84f509e2 0x1b4016402983da 0x13d402a80050722)))) (q (q (q (w 0x28449a83170892 0x146404b83b50052 0x7b401284f309de 0x8e447c402d80ba) (w 0x28417f851f005a 0x7b418b80250052 0x25c28c84ef09e6 0x422012c3b500ba)) (q (w 0x13c41da802506f2 0x9604b8517162a 0x13c4014c2fb0f9d 0x2b12012c1ff004a) (w 0x239c4de402d854a 0x14ac29c405d8852 0x217202fc6c1159e 0xf6c0e4406d840e))) (q (q (w 0x741dc8a6a810b 0x15c435186ab1226 0x1f743ed87e10a1a 0x1dd43e987cd0fa2) (w 0x16242e740978f96 0x2860fb85f30be2 0x1d9a052c2170fbd 0x2fa054c74513ae)) (q (w 0x109c36540bb835a 0x30e13587de817f 0x31624684f709d5 0x1a643ed849d036d) (w 0x1f3423f850b0d46 0x4cc18887c88213 0x261c26480050952 0x13f43ee87cd0212))))) (q (q (q (q (w 0xf3c3e887d91382 0x1f4c0d180c509ae 0x123438a840507f2 0x224425e84931402) (w 0x3163ef87350fae 0x11dc2d980d70951 0x272c0ad40d79432 0x27ac35185b70d32)) (q (w 0x1f841a484d11472 0x1cd423f87d901ae 0x1d542498225018a 0x1f7c24687d309fe) (w 0x35e06b87d8822b 0x286418880f31439 0x12a2091c3530f2e 0x1f24188830b0082))) (q (q (w 0x1f7208ac7df022a 0x23b4588828b0352 0x226c19b83530f92 0x4220a9c50b0d5e) (w 0x54c2f9858309fa 0x13dc3e884c50fb2 0x45400280c508fe 0x1f4c0d187d71402)) (q (w 0x1cd42498715091a 0x1d542f289d6818b 0x56c00284ff09fa 0x1f8451c86af0c66) (w 0x1c543e981a3018a 0x1cd423f8493091a 0x1f7a062c7df022a 0x4563e98109891a)))) (q (q (q (w 0x54e39a84c502b5 0x69c0a989f90a15 0x1f1c39a833b08fe 0xd0a08ac115018a) (w 0xabc10b41538726 0x15020b2caf90352 0x1f4434987cd1376 0x7e40b287dd09ee)) (q (w 0x68c06287c70fb6 0x280439a81090fa6 0x4543e487df0fae 0x26cc06541158fb2) (w 0x1a8c3058699064a 0x13142e0850b0d5e 0x160c0ad81350bd6 0x68c06287c708fe))) (q (q (w 0x280439a81090fa6 0x32e08a87d70fbe 0x16e42848743023d 0x27ac30586990db2) (w 0x134435786a30d4a 0x32c3f083411472 0x1f1c39a847f0346 0x31608487d3018a)) (q (w 0x1f3c06286310e29 0x1f7c24687ce818b 0x42631887ce8197 0x17cc50c840701e9) (w 0xd74500848909ce 0x2c4456b800481eb 0x1cc44d887dd07ae 0x1f8c2f487c90b6e))))))))) (q (q (q (q (q (q (q (q (w 0x1f64261833706a2 0x1b64357889b0fbe 0x6e208ac02b0d4a 0x1d543e48311139e) (w 0xa1a08fc197035a 0x4d610082a90136 0x1d520b2c30b0fbd 0x13d43e9416989ea)) (q (w 0x68c061416f8eaa 0x5ce27a87d30e6a 0x1d5439a818b0185 0x63c0b440c382e6) (w 0x30c3e481a70fa6 0xd844ea40c38e6a 0x5a606181890612 0x5a43e486391325))) (q (q (w 0x12a20b9c3df003e 0x1f2437781fd0622 0x13d43aa81950326 0x5cc38a80c30fbe) (w 0x22fc08f87de8303 0x6b40d587c90dde 0x1c5406181810fa6 0x6b40b740c382e6)) (q (w 0x47e0b98715032a 0x30c08f81650f91 0x153c22383a28187 0x47c2728922823f) (w 0x29208fc58b03ea 0x2960fc87dd0bc2 0x1f5c3ef8a010f9d 0x109c2eb87dc82cb)))) (q (q (q (w 0x179409f897f0842 0x13f427f87cd0eaa 0x1f443ef80c308fe 0x32c3e987c714d2) (w 0x3143f084e70f52 0x252a0b7c7cf02ca 0x314273816f0bb6 0x5be3ef81650fc2)) (q (w 0x194448985f50825 0x1bbc35786a300fe 0x270421084410a1e 0x6a42bf87cd0516) (w 0x1f742bd80a509fa 0x32c3e980c308fe 0x1f7c0b787a902ca 0x1792052c7cf0fb2))) (q (q (w 0x7ec13b817389fe 0xa2c376853f0a76 0x194421384090f52 0x60606180b90d5e) (w 0x26ea0b9c40902e5 0x6f41bd41878b32 0xa4c3e48311139e 0x5cc29d81fb04ee)) (q (w 0x1abc32887a90302 0x61c23b80c30172 0x1f3c3ec80c5089e 0x1f4c20485990fbe) (w 0x5ce23f80a50196 0x1ddc06380270a75 0x1e4401380ce818f 0x1dc30683a10a76))))) (q (q (q (q (w 0x3843e440c7818e 0x1bc0c380c7037a 0x30c05c86af0726 0x183c10a406f88fe) (w 0xf042bb804700ca 0x1fc05980b50a42 0x1bbc205829509da 0x244c497817300de)) (q (w 0x1a8c35486510c2e 0x11fc21380b90d5e 0x1f4c06281550186 0x1ea40b283eb0196) (w 0x1f7c3e7849302de 0x1f3a023c7d9014a 0x11c3e6406f89fa 0x139c091404780de))) (q (q (w 0x4b44cc87da80df 0x1f44342803d014b 0x1f8427e84f70f9a 0x6f41a886ef00de) (w 0x8244be406f8fa6 0x15ea059ca791332 0x7e429b853f08aa 0x50449780b30fb6)) (q (w 0xac3ec81150d52 0x2ce3e887cd0186 0x2cc3f084e701ad 0x11fc27e84f708ee) (w 0x59406587d3018a 0xac40d440b3808e 0x1bc05981c6818f 0x31423f8153094a)))) (q (q (q (w 0x5941cc83930196 0x1be0848755008e 0x1a1401e81150149 0x1f843e687d10dde) (w 0x3d427e84f70166 0x30c23f87cf0926 0x32c3e980c50fae 0xf60378755008e)) (q (w 0x594065810902a5 0x2534190403d807a 0x12e405f85c10192 0x1a8c34c86af0c16) (w 0x1be05c86a9125e 0x17cc2b583370645 0xf5c1ed87db0b06 0x130c02d87e100de))) (q (q (w 0x1f1c3e587d5097a 0x30c05c86af0c16 0xc94128823280df 0x243c3a985c10642) (w 0x17dc300864500de 0x1a8c07d860b0d32 0x109c05c88a50d5e 0x22404180c70fba)) (q (w 0x1dd427e87cd01be 0x1f6409f80c30f96 0x1f1c3e784930e2a 0x5941378755007a) (w 0x11c23f80cb0fa6 0x1f74213841c808f 0x1a8c01587e10c6a 0x22dc4bf88930842)))))) (q (q (q (q (q (w 0x11fc09f87d9008e 0x59406587d30186 0x1f3c01e87c70eaa 0x18e43ef87cf02b6) (w 0x11e27f834c807b 0x151413d89190795 0xa0c55d8b3080df 0x15cc21a40a5850e)) (q (w 0x290a037cab900de 0x1652052c207014a 0x90c0fc40b389fe 0x2fe10f80db02da) (w 0x11c2062c4ff069d 0x6143e789010656 0x13d400f84ff0306 0x23e4130805e818f))) (q (q (w 0xcd41998639040e 0x31427a801f017e 0x29f430f40c7818e 0x3140638237159e) (w 0x140427f801f017e 0x2ad41e440c589ea 0x15cc0fc816b047a 0x13fc27d89f70542)) (q (w 0x31438e40c78a02 0x2962059c4ff0166 0x28c04f827f03ae 0xe7a04fc50109fe) (w 0x2ca051c4a30352 0x1bc4a040b3822e 0x15141e582fb08a2 0x298c02c406f860a)))) (q (q (q (w 0x29653f80a4818b 0x2a8c170810d05e9 0x1eca065c20711f2 0x177c17480a51162) (w 0x1bc4228b410a7e 0x211c41286f9060a 0x1abc354889b125e 0x209426284290a1a)) (q (w 0x1cf441c883b0df2 0x13fc27d8639018a 0x11c05987bf0a02 0x2fc05240cf89ea) (w 0x1a3c47a82c281af 0x211c037889d108a 0x35c3d9807f0522 0x165437c88250396))) (q (q (w 0x140427f84fb1072 0x31406780b30f7e 0x292037c4f5008e 0x29628084ff0196) (w 0xa0c14382430155 0x13fc03787ce8157 0x10841e5843080df 0xf2c22880a28197)) (q (w 0xc1405240a3925a 0x1fc47a8520814b 0x1ecc41c86f9104a 0x143c3518913108a) (w 0x32c23f87bf09f6 0x129c05180a50baa 0x140453f806f0166 0x11c31c80c509fe))))) (q (q (q (q (w 0x13d427f883b09ea 0x211c063893a80df 0x9bc16284ff0b2a 0x10d203fc06f008e) (w 0xaac15289af05d2 0x43c235809e8147 0x1654103814b0efa 0x13fc2808a7f0f9e)) (q (w 0x11c1d6807f000a 0x242c086409f80de 0x2b4452d82e71202 0xa943e78595167e) (w 0x1fc002809f0556 0x1bc27f850114fe 0x1fe1ab85f280df 0x29cc03a8393004d))) (q (q (w 0x25e4143819f008a 0x27dc17d8434808b 0x2a52035c42100d6 0x21240d9814307de) (w 0x12f426284c30e7a 0x2d7c31c40758b2a 0x1d4031409f89fe 0x209404f81ed018e)) (q (w 0x20e441d801b0b2a 0x1bc31c80c5108e 0x13fc28084f5008e 0xbec57d404789f6) (w 0xbec23c81d080c7 0x272403aca7f060a 0x18e410384ff0a02 0x92421d409f80de)))) (q (q (q (w 0x27c2ab81f9048a 0x272424a828913b2 0x29fc103809b026a 0x18e403784ff0a02) (w 0x1bc023800480df 0x1b541e38a04808f 0xe542a5894080df 0x21cc0818b148137)) (q (w 0x7dc0f887890736 0x7dc584409f83ea 0x1f5a052c1f503e2 0x14ac29480a51196) (w 0x23427f8764814b 0x14a404880050216 0x13641b540918a5a 0x21cc27b80688167))) (q (q (w 0xaa034c7d7013e 0x11fc05d828b0c86 0x21a44a08307150e 0x14ac1ce87d710e6) (w 0x27c42d8a4d0a5a 0x7dc0fa81f10f4e 0x200205dc069109e 0x14e439181fb035a)) (q (w 0x1f5c4398869060e 0x21ac1178ab90516 0x14ac294800500f6 0x7d40fb81f1149a) (w 0xc6c05d809f10b6 0x112c503883e80f7 0x1ec2d58ab90562 0x14b4295839b072e))))))) (q (q (q (q (q (q (w 0xcdc483407b813e 0x13a203dc0bb00f6 0x241c1ae88fd00d2 0xe741cd807b0fde) (w 0x23f2034c0bb013e 0x7d40fb89070166 0x4ac4728a6a80f7 0x20b40fd83a1084e)) (q (w 0x21a450385390a6e 0x29342958529109e 0x216c0fa81f703e2 0x8bc034886f013e) (w 0x21ac03d883f000a 0x14b429480a500c2 0x6fa030c7ef03ea 0x1c8c4168667035a))) (q (q (w 0xc1c2a0847f06e2 0x21cc41f88691282 0x14a400282930fae 0x27c42d852b073a) (w 0x1e9c19e806910de 0x7dc0f88a4d00c2 0x18605287ef03ea 0x1ee04f84ff0831)) (q (w 0x92c19b890710ed 0x1aa444d892f1622 0x2c5423f80b90d5e 0x109c048886b00f6) (w 0x20fc4348541105a 0x216c295852910e6 0x29341498061013e 0x21bc0fa81f703e2)))) (q (q (q (w 0x186052800500d2 0x18603080670fad 0xe7a034c4f1003d 0x184454407b80c2) (w 0x27e03084588123 0x3a008c0610021 0x184005400f80c2 0x29603087b48017)) (q (w 0x1732059c0611401 0x18444840bb80c2 0x32e03084e4818f 0x290a067c0610d81) (w 0x18456840d780c2 0x3860308adc81b7 0xea07ac061047d 0x1840ab403b80c2))) (q (q (w 0x426030861e8207 0x11ba085c061114d 0x1843be410d80c2 0x456030895a821f) (w 0x1e32091c061141d 0x1843b4412b80c2 0x506030899e826b 0x3b20a1c06113c9)) (q (w 0x1841a240ed80c2 0x54e03083f08297 0x10d20aac0610601 0x184049415780c2) (w 0x28e03080a28127 0x2c42030c06100d5 0x1f9448687fb1312 0x4b42b1822b045e))))) (q (q (q (q (w 0x19844bd817b1046 0x193c45086b90c12 0x1ae1c1837f0c96 0xd6c06783051041) (w 0x1f2c1998335128a 0x1f2c024881282b7 0x205c0a6814f0cbe 0xd41c0837f0972)) (q (w 0x4b40bd862b122e 0x56c03588bd0fca 0x9d411588bd0fca 0xc2ce403580d6) (w 0x15c44bd86b70d86 0x1ac13b80351046 0xe141c3838306fe 0xdfc50a40038712))) (q (q (w 0x160459140358702 0x56e27f881480d7 0x2052097c33b025d 0x13dc40a416589fa) (w 0x207c5a5882282d7 0x245c1458293006a 0x1a3c3448821113a 0x6741bf837d02fe)) (q (w 0x19c3fd815b0eb6 0x205c3e5881b1032 0x594409403582d6 0xa4c0014035806a) (w 0x1fec0ad875b033a 0xe40c87cb00ce 0x15bc0fd8975150d 0x1ae440f815f1442)))) (q (q (q (w 0x1a2400188210ca2 0x204c0bf808d0d1e 0xd440e81f902ca 0x56c3ad837f06fa) (w 0x23dc2d040039036 0x244c35c86c30ac6 0x204c44784270d12 0x205451083ab103e)) (q (w 0xe0c1bf837d1042 0x14fc53082071032 0x1f2c2ac81f91196 0xd640d80030f5e) (w 0x18cc1bb81c502f9 0x125437a415f9136 0x223c03e8077103e 0x205427e8813082a))) (q (q (w 0x20641bf837d0d1e 0x1f2c103815b0eb6 0x59640d80030f5e 0x5ae143828b06ed) (w 0x1fec3ad819d00ee 0x206c10381651136 0x56c40c80030f5e 0x2b120b6c7cb00ce)) (q (w 0xc141bb80cf0516 0x5f407c890105c2 0x1d6c0ce882102da 0x206403387fb02b6) (w 0xc3d787cb040e 0x226c01a881d1036 0x205427881650c66 0xd602b87c88007)))))) (q (q (q (q (q (w 0x15e041813d02f5 0x56e00180fb15b5 0x1dc1f489450125 0xee40278b3482cb) (w 0x18344bf80d30042 0x109c046836d01aa 0xc1400540218006 0x34e44f817a809f)) (q (w 0x34a06ac0f10fe9 0x1af414180770516 0x81c13780590486 0x5b636c85e280b3) (w 0x2de0d78643016d 0xd2027c2fb009d 0x58e347889b02c6 0xb65448ae10059))) (q (q (w 0xaf40b7ca9102ad 0x21f20b9c9f70796 0xcc412f82290872 0x21fc1ae83330be6) (w 0x5fe42884bd0986 0x5942e885fd0211 0x59603b808d000a 0x108c4f0801d0d45)) (q (w 0x1e5433b848302fe 0x5fe001885110ce 0x28cc21085af10f5 0x1c94301817f122a) (w 0x21e400f801507b6 0x295423382370d4e 0x38408a814b074e 0x214428f87951612)))) (q (q (q (w 0x560018a0910ba 0x38400a82370375 0x1d1450483051612 0x4c409e81390fe2) (w 0x214442e8853027e 0x13dc27880670ece 0x210443e87d909fe 0xd640904015825a)) (q (w 0xcb40e181608243 0x245433c80ad083e 0x54c26483d707c6 0x14ec17d80271176) (w 0x3bc23f84770bba 0x19c27888611066 0x3c400282fd00d2 0xe4c27f84fd0fba))) (q (q (w 0x19e2013c3fb0a3e 0x50451184c907c6 0x9c23e83050a6a 0x42013c7dd07f6) (w 0x91c33c830505f6 0x14d44e64069847a 0x14a056c00d1446 0xbd42ef807b0b92)) (q (w 0x147c29a85310752 0xc1408640f18166 0x19e407884170dae 0x9c059847d015a) (w 0x13dc27e87dd00d2 0x8ec0968490804f 0x22241cc84c3013e 0x8b40a8845308b6))))) (q (q (q (q (w 0xbd402f812b0a96 0xc1417d853d0a76 0x1f741d7820b0222 0x21543b5886110f6) (w 0x13fc27880ef1066 0x2400384fd09ee 0x18ac2db879a800f 0x3dc0bd823b07fe)) (q (w 0x1a9a004c889025a 0x2419a805380a6 0xea004c8890986 0x42a01dc333060a) (w 0x404178830505f6 0x22cc11d8453004e 0x2401d812d01ee 0x215443087dd00d2))) (q (q (w 0x13dc278800705fa 0x1e002876b09fa 0x264198a6d1101 0x9e459815d0a15) (w 0xee26188e11421 0x180a02fc0030c01 0xc33740698006 0x2b60018904813f)) (q (w 0x17da077c0030c31 0xc48d40f18006 0x4060018b5a81ef 0x342085c00307a9) (w 0xc33b40d18006 0x50600186948223 0x16a00ec0030039 0xc22e405b8006)))) (q (q (q (w 0x54603382ba8007 0x298a0aec3bb0b29 0x5d41d8416180ce 0x31603380c482ff) (w 0x48202ec19b00b9 0x1304088412183e6 0x1b4a0c0c8a30a1a 0xc3a093c2b3024e)) (q (w 0x38439e418389e2 0x34c115812d0262 0x27dc42282930096 0x20e40468305009e) (w 0x1d7c423801b104a 0x13cc01284f509de 0x6160c1835f09e2 0x4ac13088af01a5))) (q (q (w 0x2fc17d804f0296 0x1d7c423801b104a 0x13e10580ab0516 0x13cc27a8185000a) (w 0xd540c1835f09e2 0x60e2cb82828157 0x1a4403c80830865 0x130402d80ef01e2)) (q (w 0x2b3c17f4079897e 0x61e4928034830b 0x62625e85f307f9 0x143421089f712a9) (w 0x19cc13082650312 0x1d9c3b688dd05f6 0x1d643b183770cce 0x1d620c5c28b00ce)))))))) (q (q (q (q (q (q (w 0xa2c27f806706ee 0x13fc357889b0eaa 0xaf40c58754831b 0x143421489550dce) (w 0x13f43ae84f7031a 0x62e27884ff0ec6 0x1d543b383770189 0x6220c6c6af1136)) (q (w 0x19ca0c7c26104ca 0x64e1b38191843e 0x1db20c8c4ff0321 0x63c0c981910f6e) (w 0x1d8c3b084c50e5a 0x13dc0c583fd097a 0x1db20c5c4f109fe 0x63e27f875505f6))) (q (q (w 0x64627f83050ed9 0x13fc0c786730eaa 0x6241b4872c831f 0x167c546856f098a) (w 0x1994333892f11ba 0x2ea0c4c7630ec2 0xdda0c9c1f913be 0x6943b589550312)) (q (w 0x13f43ae84f7031e 0x9a427884ff0ec6 0x176429c418989fe 0x19cc11c88c103f2) (w 0x23e4103830505f6 0x143aa87670eda 0x624134876b0526 0x1b1a0c4c4ff0316)))) (q (q (q (w 0x62627f8189034a 0x9140c7c2e11335 0x63a0cac8f9040e 0x1d9c47c82071546) (w 0x1db20c7c4ff0316 0xb40fc8767119a 0x65c0c78672832f 0x19ca0c7c4ff0322)) (q (w 0x235c2f1419185f6 0x15bc21085c5032f 0x1d9c54383cb135e 0xc140c883cd0912) (w 0x1414886e70eda 0x13dc22f818b031e 0x6243b784f10ec6 0x63e27f80670eb2))) (q (q (w 0xcf417d8a490ead 0x1db41b98305066e 0x2a3400286af1136 0x1d640c7876b0526) (w 0x62c27e875d00ce 0x13c43b184f708be 0x63e27f81890ede 0x6460d480b3135d)) (q (w 0x63e27f818f0ea9 0x17142b7816d0cc5 0x3140c88a8706ee 0x117c0c587550ece) (w 0x1dbc278876309ee 0x5b60c784ff0312 0x5b43b5818d1519 0x117c3b6818f0eba))))) (q (q (q (q (w 0x13c427b87630312 0x6420b6c4ff09fa 0x984199418985d2 0x73c0fc418b84b2) (w 0x11dc059853b0a6e 0x10ea0c6c5450146 0x34a0c7c20705aa 0xa2c0a5847100ee)) (q (w 0x36c4cd4199843e 0x23e410382370482 0xc1417d80d681b7 0x20bc41a87cd031a) (w 0x13f427b81b509fa 0xd9c06580a081af 0x20d446687cc8143 0x13f406b81f9105e))) (q (q (w 0x23e41ad896081af 0x19c4608a6f0bde 0x1a9a0cdc2071516 0xb1c4ca86490c76) (w 0x1c6c0cd883705ee 0x1a8448083070bb2 0x2a5c465818f05aa 0x20a40fc898313be)) (q (w 0x1f340628207106a 0x13c427b84fd105e 0x254411c8182833b 0x260c54b818f0426) (w 0x60e10384f709fa 0x17cc37b82f7016d 0xd5c14582610546 0x2a2c23888f90ad6)))) (q (q (q (w 0x13f441484f70472 0x11e427880c5040e 0x20d43e6819d0306 0x35c27e8833105e) (w 0x20c4115808e816f 0x131c19286a100e2 0xb8400680e301ba 0x1a0417a89fd0596)) (q (w 0x12f459440718fce 0x54c2c28a130ad6 0x8ac117883105f6 0x1a6403881fb04e6) (w 0xddc33088a10caa 0xce441b893d060a 0x1e0c41583e7067a 0x1f340288067106a))) (q (q (w 0x5b434087e7054e 0x2dc00284ff09ee 0x23e27884fd1052 0x20cc487842f00b5) (w 0x54c19089f70b82 0xdd433082fb0caa 0x80c21088351056 0x20ca06bc7cd105e)) (q (w 0x37614582930796 0x198417a86550ce9 0x108406e837501ae 0x236434e88dd0302) (w 0x56c08080f1011e 0x1e0c41580f901f6 0x1f340288835105e 0x7c38d87e7054e)))))) (q (q (q (q (w 0x20a427f84f70d02 0x20404384f109fa 0x35e05b800502da 0x1c408988b11065) (w 0x224c330862b0cae 0x20dc182806707ce 0x5e43048271067a 0x20d43e6805101ae)) (q (w 0x7c3f382a7105e 0x5b441480b7000a 0x13c427f84f709fa 0x131c26083e080e3) (w 0x115c167890f0972 0xbcc047866b0202 0x195c48b827100e2 0x35c0bc862b0c12))) (q (q (w 0x1f3402887830102 0x5b434087e7054e 0x2dc00284ff09ee 0x1c627884fd1052) (w 0x37430284210301 0x1e0c415828f051a 0x1a8c49c8377011f 0x1c445b88930cc2)) (q (w 0x20bc41a87cd00a2 0x20a4340816d0fce 0x2dc00f871b000a 0x142038c4fd09e2) (w 0x20a405b800506ee 0x1e1206bc4f109fa 0x1cec23e80e1075e 0x11a4236830501e6)))) (q (q (w 0x62454381910956 0x20cc21081350226 0xa4414980dd0dee 0x20a402886810516) (w 0x382071c4f109fa 0x9d4096822b060a 0x224c450817b0e32 0x13fc07180d70cc2)) (w 0x1427e868102da 0x1c427880b7003e 0x1af 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16617317561419300461217300369379508230),(2,1425454),(3,41377089729007188071831754383733301280),(4,827016490425814930981164548110),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,810742502202146832),(10,15435685915),(13,1753121),(14,1022570814610009579511515512866),(15,15033811097),(16,2292172281940586796185709946601503),(18,1843409),(19,871582331249567652529100824664),(20,16711860405),(21,12987070831177367224352),(22,1085496715094909101),(23,136351992635535),(24,8523413694331284504711),(25,8560329705972183711912),(26,15033958464),(29,37782510941179012280967200),(30,1777846),(31,1085494517749383337),(32,106115422871725),(33,75264192533143952200892568),(34,38385028515709483062059702923394400394),(35,1892511),(36,13893034119),(37,34155069282436737415774239),(39,4685766519046929627381391422447681),(40,100611824025647),(41,9298280512273448853638),(42,2072801),(43,10551947481160811274251),(44,581901640830118012546023940122),(45,14315123814493904920648),(46,3579082724898160951313),(47,1823976541990764550),(48,616563962926336427422118584401),(49,9187487455640745738336),(51,1581239),(52,1841990940500246534),(53,1085496716369977517),(54,1008906933590351968),(55,76171514199764864320848078),(56,118209982873632),(57,8892389092256384262289),(58,9187518997882849386668),(60,1248977860183259209626200691690060969461014534),(61,14228750536),(63,76473265935726068297597071),(66,896373164474025087224644976666),(69,8855419025868774957083),(71,263420418281572088926370607582268171993760015346556953),(72,119311240405195),(73,810745251450986638),(74,38884462676264129894350790795062362126),(75,41875550224953372672536315348048805920),(76,837770147750133895),(77,1135044010798940361),(78,9335110965419515945117),(79,1824012830304206920),(80,1139543210299138205),(81,9187564043225642967215),(82,9298280541963484373208),(84,86446682316374401523908622),(85,15100993671),(86,1747451636638908488),(89,136903762043084),(91,14429839438),(92,12987016787981637378080),(93,76473745650166570851860680),(95,127006143799465),(96,1589806405744066577),(97,1490977),(98,127008626892864),(99,14832836817),(100,1657386792527667271),(101,139103053611165),(102,616566985868110803944730919085),(103,98968060395688),(104,63140865388219903370051416335550390344),(105,2398292919958622126094),(106,1080964527627829306),(107,75264155635147250371657742),(108,127242468005662085500534803),(109,69823399024970277391294632),(110,616563962704975440806330900527),(111,927841588460380175),(112,6899906535768945041562),(114,950361788238839958),(117,9335174029561348718773),(118,6973711529761297465501),(119,1769969634775760968),(120,1751918947952836614),(121,130304208887976),(122,6899906541266771706006),(123,14942272545964605792262),(127,7017961338679986557122570189225990),(129,9335137998013805789329),(130,8855419042361449373723),(132,98967590625448),(133,37480722275694266527842348),(134,9334894775043940892811),(135,842272098110193806),(136,15052993577442018426905),(137,9187564043225575653527),(138,842272097640358027),(140,1139547611097399374),(141,1072082975572320985181528924174),(143,9335174030107010637969),(144,1058448728984494237),(145,8892389088408227872910),(146,16980345013),(147,41875428490870181241535359303859560462),(148,1008911880251703329),(149,6899893022765065953295),(151,11584848044704326213661),(153,34155733486838174628306976),(154,132505379938449),(155,16980476085),(157,1441220604597805088),(160,3689749681293335527448),(161,8080516178031825715357),(162,827013768239652379117553844303),(163,53199119357152700186869899),(164,1139540462124204220),(165,98967926169768),(168,132504104632497),(170,1085495068377948360),(171,9187564043223227007144),(172,3579082724898160984081),(173,15089589791725851959306),(174,117658281533574),(175,130872677081342680924151830),(176,123157583757359),(177,829491161209568178573220610080),(178,463044889690501092694963773455),(179,510065452324945934145810718752),(180,869294795385937953),(181,11806704428377897967648),(182,14428667934),(183,76473745654668521211527336),(184,66497856833785376934101137),(185,76473745654668521211822225),(191,981886983817388059),(192,67797767440828522571952844365665394713),(194,1058456975187476648),(195,67706929664333914631749646),(196,9187564043225575891120),(197,102816216883354),(198,9187564043225575858351),(200,9187577559523090161840),(201,626472924366164554466830508236),(202,71032915266496055173578927),(203,37783211994024354570174496),(204,4685689758906107135338505235062810),(205,626471412876695494075295850669),(218,8892389109301029232813),(224,981883686357368922),(230,1630431714076123171),(233,94018043199622),(244,14905419600110310195234),(245,95117554827398),(252,1917155),(258,8892172917275381571719),(262,10551893411576533925905),(265,8670951612624034693288),(272,968374536809668746),(278,72544146400072422055886998),(282,10994736881380184383498),(299,1657522582549143597),(346,1085495066498539680),(348,5760432135305116150217077826986007),(351,1117015865776390177),(352,7084346957107501006992),(364,810742502202245148),(365,1117027413601517748),(369,96722109187324727548977184),(370,8265069173412978876431),(373,1044962120432017583),(374,1139543212648267957),(379,9298140911124588765262),(393,279805884528870633537433624608),(399,1080962878159519856),(404,708166385758380921900480331807),(415,594245071879327059109264850984),(419,123617277192009961460531234),(422,1753281),(466,179225227747334),(467,130304678666394),(479,9335174030107950293146),(481,5050916748228279694518374927654944),(485,1121528813870252208),(489,1117024664621359272),(500,792726998207422479),(505,7464753747913861870053116304818190),(506,563003285641371677),(512,34155733468823776118824992),(525,127006881947814),(539,4169432579004432769056),(541,1040432131384664214),(552,1008923428546789520),(560,76171514199766513923522731),(568,1040432130981970062),(572,136904432869548),(584,1058456975657246874),(596,100067639132328),(597,3579078221848289452046),(605,9335137989216303423643),(614,9298086840439994327101),(654,16711860396),(655,1884387),(656,12322861933837510909966),(663,1085470876840091821),(673,197919140020264),(682,8043483056850581823504),(697,1121528813870096557),(701,136904835514480),(714,1753274),(723,1085496718383227025),(730,1085496716772614289),(735,1121528812326428817),(739,1058442131310518414),(745,138554908500148),(767,1008927827197239452),(770,15089887040847405711394),(773,3547451),(776,3350797),(777,100617059377294),(778,3481873),(781,3350805),(784,3449113),(785,3416349),(786,139101979648157),(788,3023135),(793,3547423),(795,3187015),(798,3186987),(800,1288114707726852110),(801,194068164771872),(803,3350827),(806,3481903),(808,3547439),(809,3350833),(811,3416379),(812,104576031436796394391986205),(814,3350845),(820,4169432579004432777248),(822,3579082725450198679584),(824,80273610948709),(831,136905372598441),(832,13825163342),(834,3579064710499651502097),(837,3481935),(841,279806791223248854758038175773),(843,76472638611309126447677608),(844,3383643),(848,98967590600782),(851,842273747645841542),(853,34156139369260889183739936),(854,1630397080533745738),(859,3383659),(863,6125797787819870336855373083172906),(866,6862977020473640075402),(868,138548934877277),(876,3416445),(904,810742502202212376),(920,5050916748228279694518374927663136),(937,12765628834750780792858),(952,1121523315976560841),(953,1139547611097522345),(960,9335110961021469434012),(962,7600900817820719300686),(964,117659825176744),(967,1008886590141939808),(989,6973711533054597242971),(1012,463043377573595008880301309966),(1020,6936818045460759527558),(1094,76471457997153916479946886),(1097,3383583),(1100,10551947470165694996502),(1101,3547457),(1102,238048629882912),(1103,157784281055264),(1104,3383599),(1112,1441214007527989280),(1115,10551947470165694996494),(1121,4685689757393953241241532473016346),(1122,54104042550657984898613279),(1124,1950094375933706257),(1125,1044962122311065775),(1128,1139543212648317130),(1129,19647258394216945615552526),(1133,117657543196806),(1134,3514721),(1143,2892123),(1145,309519165923766794971609792538),(1148,1040432131049119914),(1152,1040432131183337622),(1153,103915594293390),(1156,6936818045462169100422),(1161,3383631),(1162,29319698112943136232964110),(1163,3416411),(1166,24181431293125797785845774),(1168,1085494517078286505),(1169,1139543211641249949),(1170,2398292919958622093326),(1171,8265123215508995563547),(1175,3481969),(1180,1441187618846318624),(1182,122105197422654854925770786),(1184,1135044010866049236),(1185,8892312527214696603738),(1187,8855419053355559501905),(1191,1085497268072161446),(1193,240188176272918688670088126495),(1201,8265082710607321956496),(1207,136905573990569),(1208,8892375597952793968813),(1211,139104597278893),(1215,29319698112917294823981070),(1216,827016490425324027076103684110),(1217,1040455773166362759),(1218,11806758476523107786784),(1222,13577312604388730871887),(1223,1085494518957400233),(1227,1585381974309830688),(1229,64986515114354248252702858),(1232,111225344855148633803726895),(1234,136904701657257),(1239,1121530463808970968),(1240,29319845736440270149992480),(1247,9298280541963484332243),(1249,10551893412126692425745),(1251,37782289463144990367801358),(1259,10551947455322220896270),(1261,1085494518957662409),(1263,1121523315976626377),(1264,12986944727088460570656),(1267,1044962120432017577),(1268,1085495065290580110),(1271,1139539910891774106),(1273,9335174030110903435477),(1274,1139543211641364653),(1275,1121528813870252205),(1277,9187564045425672847533),(1278,837770147146154130),(1279,6161505280986202767374),(1284,842273747780214938),(1288,1441220604597854240),(1289,1139539913106366621),(1293,104576695564622343550132250),(1296,1121528813870399654),(1298,968376736504135827),(1301,4178636939804741314811721683304474),(1303,927828394320977935),(1305,34155733468823776722681870),(1315,846779546095444141),(1322,102816283992218),(1328,1040455772025577647),(1331,9298140877039728304144),(1333,12322906976431257542726),(1334,12322906976431257542670),(1339,127008760971369),(1341,1058470170803527855),(1347,1121528814205984944),(1350,12987016787981905813536),(1352,139104932823221),(1356,226503757791264),(1361,96768768655499),(1376,136351522848936),(1383,124806650757288),(1388,1058449279075877039),(1404,139104932995265),(1405,1008905284121591904),(1409,100953939941889617062133774),(1412,126455918198952),(1421,1067480117562171565),(1433,224305204486150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2050604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x27422982f70969 0x14ec0fc8545045a 0x1e1417783af0a7a 0x13dc070832f025a) (w 0xd6427888290d02 0x1a8427e81150442 0x74a071c2fb060a 0x7ec29e8a25075e)) (q (w 0x8ac11e827303f2 0x2284002811501c6 0xbec18286a10d32 0x5e41f680028203) (w 0x4c4285850d096e 0x198434c8893098a 0x38a0a9c66711ba 0xb74543830501e6))) (q (q (w 0xa2c149808f1066 0x23740a9873b0202 0x1a0433086670d32 0x7c38d87831056) (w 0x13f4414805100e2 0x35c040808709e2 0x23e05b800502da 0x11b41d380310f09)) (q (w 0x2a1c0c881f90ba6 0x20cc039811f026a 0x22c4350828b01ba 0x1c418282fb06ee) (w 0x28bc278882900a2 0x2dc00284fd01ae 0x2a1a018c08f09fe 0xa2c26688330b16)))) (q (q (q (w 0xddc1b988b10d42 0x23c018830505f6 0x20a405b800500a2 0x13f441784f109fa) (w 0x13f43e684fd106a 0x14609c80f08063 0x248c2df81251611 0x276a038c1730e8a)) (q (w 0x1ce17680a103f2 0xfe56082bd007d 0x1d2c43e892300e6 0xbec0ab407180e2) (w 0x21fc44589f70b7e 0x18940c9407180e2 0x49418f408f9426 0x9c444808f060a))) (q (q (w 0x9e27b888710f6 0x248c182807302ad 0x1c242aa8a670e06 0x12f4262802700e2) (w 0x13dc08b850b0056 0xbec10f8156804f 0x3fa015c3cb13ee 0x5e404480fb00f2)) (q (w 0x1e5400a807382f6 0x13140384079884a 0x3fa038c4bd0986 0x4c44eb80a18112) (w 0x16f435680e0816f 0x254c4d8812d0fee 0x220c4c783db0ea6 0x28243fb40d783f2))))) (q (q (q (q (w 0x5ea06ec12d027e 0x37401f40a18142 0x1d2c06b85b50142 0x1e843848071016e) (w 0xd4018816d0056 0x2cca01fc4f100ce 0x5f44c080fd02b6 0x3545048165000e)) (q (w 0xd4096813f020a 0x5b4018805700ce 0x13fc27b88870f3a 0x1094039407189e2) (w 0x1c6038808a80e7 0xfc3ce870700e6 0x244c34c86b700f2 0x9c35786a30c66))) (q (q (w 0x5b427b8421084a 0x1c00440278062 0x41406a8a0902ca 0x13fc27e812d027e) (w 0x1e018816d09ee 0x81c21d8093050d 0x1dc04680f9000a 0x1abc319897f02f2)) (q (w 0x1c04540098a1e 0x221c383887b0012 0xd427b803102da 0x1a8c48984f100ce) (w 0x15cc0b840078a1e 0x27cc052815708e6 0xbec2448305135e 0x279a01fc02b026a)))) (q (q (q (w 0x220c24881850a92 0x104453683a107ae 0x3743fb81650826 0x4fc0968031007e) (w 0x8f4230407382da 0x55c070818b077e 0x1c243788a09060a 0x4b409f801500e6)) (q (w 0x55a03cc03102da 0x1c0c2a282fb13d2 0x286c43f408b8e12 0x2c24091811f10f2) (w 0x22c004887d05f6 0x1dc04680050c26 0xc40b6807912fe 0x143c35186991226))) (q (q (w 0x29ec09787f08117 0x21e400285c107ae 0x196404684b5096e 0x543a280a9098a) (w 0xe9c54340a58a3e 0xbec18280f5056e 0x4c40bf874b0226 0x29408b8009025a)) (q (w 0x18cc30586a30d32 0x19c01a850f0d5e 0x13c427b816d0062 0x1ac00240a989fe) (w 0x1c14182801312c6 0x196417d83b3011a 0x1b9401580b713ae 0x2a438486e90aaa)))))) (q (q (q (q (q (w 0x1a64003808b014a 0x1abc35186330c16 0x13dc27e80270a1e 0xd4018816d09fe) (w 0x28aa003c4f100ce 0x10340028059025e 0x12dc04687050b82 0x275c32c8009096a)) (q (w 0x18cc21384c50262 0x1a8c34c86af0c16 0x29b43a340138172 0xc140848165047a) (w 0x5fc198833305a2 0xdcc0048337025a 0x226c213874b0dca 0x2e435189130d5e))) (q (q (w 0x82c19b87f8804f 0x14f41b98a09022a 0x7e444187f3060a 0x3d4101841a80d7) (w 0x11e2045ca090922 0x142b2856b0472 0x8d406486bf0ade 0x1ad432283a504ae)) (q (w 0x56c07b83730cf6 0x1ac04587790fee 0x3e407e83d70742 0x5f4519841314da) (w 0x19c01a84ff09fa 0x194444d842709e2 0x1aa449786a31226 0x2e4357863300ae)))) (q (q (q (w 0x5b409f812d0062 0x14103815e80d7 0x24035808d02ee 0x13c4033803502da) (w 0xc405c86af084e 0xc140a580da8013 0x2345048333000a 0x4b409f806b0de2)) (q (w 0x241b983370e12 0x13f40b68013004e 0x19c01a84f709fe 0x2e4357889b09e2) (w 0x52c14340098062 0x10ec309820708e2 0x1dc04680f9000a 0x5b4004897f02f2))) (q (q (w 0x2e43578633084e 0x21419240098062 0xfa43f888790456 0x24c4818a470b8e) (w 0x23400280771612 0x234002861305f6 0x1c0c00a897f00ee 0x1a6435b800910fa)) (q (w 0x109c35786a30c16 0xc40b680070172 0xbac2a28318800f 0x1406a89210876) (w 0xe841bb8291053a 0x244c02e841301f2 0x1abc35184af1136 0x143c48a813f002a))))) (q (q (q (q (w 0x1c214807d0d0a 0xd408b803102da 0x2b3a003c4f100ce 0x260c04c82051242) (w 0xa1c55180a7075e 0x1406a82070876 0xa2c148801501f2 0x46c4e1820d116e)) (q (w 0xd427f84fd0c66 0x1f405784f100ce 0x192004c16d0062 0x185405a80b1052e) (w 0x270c1d2862f006e 0x2b425786110c6e 0x2784286818107ba 0x1a3c35785210826))) (q (q (w 0x4e214807d0956 0x4c08d829d0011 0xc40b6842900fa 0x12042788067006a) (w 0xd2a004c0070906 0x444001865d03b6 0x4e07e84c30982 0xe941ec86370159)) (q (w 0x1a8c48984130822 0xdcc14c80130a1a 0x22dc0be80fd06ee 0x120444d863300ae) (w 0x4e21384ab0906 0xa642a1810b1319 0x5ec4498a990536 0x3bc26184af0d66)))) (q (q (q (w 0x104453689e10a1a 0x4c34786af0d9a 0x4e21384830902 0x1b34535810b0b3d) (w 0x5e2013c89d0d1e 0x150c09c85a10c52 0x7640ee815b00d2 0x18dc35983a5004e)) (q (w 0x130402d811101de 0x109c24184810986 0x19b400980890106 0x23bc07f4027884e) (w 0x36431640378a1a 0x5e422b82cd01ce 0x44400180f10c0a 0x5401b84c100b6))) (q (q (w 0xa6414382070f2a 0x14013828b0536 0x1dc04680830112 0x4e24184270026) (w 0x21ec43f88d110f1 0x81c0b540278a3e 0x12e453583d7004e 0x224c48b868b0cc2)) (q (w 0x5e422b862b0c5e 0x20c002800301e2 0x13042618077011a 0xde48e848300b6) (w 0xe9401b813d00a1 0xde241805b0c6e 0x7e411c81950309 0xbac53088f9044e))))))) (q (q (q (q (q (q (w 0x24f449c823480a3 0x144002828d04f2 0x12bc01380d30516 0x29b41d0802307ae) (w 0x1a2c33084130822 0x5f431788930c9a 0xdc000808901fa 0xc403380350026)) (q (w 0x27c26184f102da 0x120c260805b0c7a 0x5ba000c0070902 0x1e543d08305023e) (w 0x1e943ce86e90e5e 0x12f426184c50002 0xd400380130012 0x13c40b6803100ce))) (q (q (w 0x13dc03887068003 0x244c357863302da 0x169c16c40238d46 0x1d1c2a2830505f6) (w 0x8c03c86e50e96 0x120c00e80a1016e 0xd400380130012 0x13c40b6803100ce)) (q (w 0x1a6448986af0c66 0x76000850d0d46 0xc1417d85a702ad 0x1ba43d081cd0a8a) (w 0x4c004801d0f3a 0xc40338035000e 0x1a8c35b84f102da 0x28200ec0010a1a)))) (q (q (q (w 0x1a6400e8795002a 0x143435786a30c66 0x120c018816d0002 0x56c0bc4001800e) (w 0x344013401d80ae 0x1d4c25b85b707ae 0x18ac48b86d9096a 0x40a00ac015003a)) (q (w 0x220c445857d026e 0x1fd2011c02b0e12 0x15ac115823d064a 0xc1417d82130b0a) (w 0x8c44388811112 0x16dc2e083d701a2 0x1b6425a8753096e 0x743158657122e))) (q (q (w 0x44400a84210012 0x4c00085070846 0x12042418067006a 0x13f40b68031000e) (w 0xa7a00ac4f109ee 0x77c11a837704f2 0x9542f4402383c6 0x4ec1a381e911a6)) (q (w 0x18ac36c88930cc2 0xe408e402782fa 0x186c09d80e9004e 0x224c330862d0c42) (w 0xf6c011402782fa 0x47400c8017082a 0xdcc129834b05be 0x1a2c330802706ee))))) (q (q (q (q (w 0x18bc44986210c9a 0x1a4044817d0c5a 0x4f409c813102b6 0x4c0048015027e) (w 0x13c40b68067006a 0x120c240809f0a0e 0x44432e86530c8e 0x1c01880010846)) (q (w 0x1e5401587a08013 0x421080090f3a 0x19c01a80070026 0x6278803102da) (w 0x1f842b784c3032d 0x19fc3b98a870842 0x26bc02185c5043e 0x1f1a003c7dd0af6))) (q (q (w 0x1784508809715b2 0xdcc19b83770516 0x2fc07584a88013 0x1f7c3ec8a4715b2) (w 0x22407d805e8027 0x24e445b889903d2 0x243f080130f8e 0xa2c14d8299066e)) (q (w 0x22c41bb8373000a 0x18cc02b85990eea 0x109c28686af1136 0x237400e81808013) (w 0x1984333813f1126 0xcdc3dd83730f8e 0xea403d85830be6 0x8640fc85c90a76)))) (q (q (q (w 0xc5c2a689a512de 0x1dd40b684bd1522 0xf41b78007084e 0x45c00087d90fbe) (w 0x2426187e10062 0xdbc003803102da 0x43ec87df007a 0x45c27884f709fa)) (q (w 0x1cd409087c6800f 0x12004c4ab116e 0x1dc04680df0b8e 0x2635786330012) (w 0x16642138a8d012e 0xca009c7e10986 0x97c0fc80bd050a 0x250454389fb08a2))) (q (q (w 0x15ec0a889f7056a 0xc2c25480130fba 0x1f7c188816d0062 0x13dc27e87d9007a) (w 0x32c39a401589e2 0x2342ec84ab12ee 0x23a00bc0050066 0x1f1c34987350196)) (q (w 0x1f6c4ef80170082 0x5b418584a903f2 0x2be43ee84270622 0x2454640178062) (w 0x5c2c285f3097a 0x2be41b187dd084e 0xc4418584a9002a 0x1f643ef8007006a)))))) (q (q (q (q (q (w 0x13f4018816d0002 0x120c085400189e2 0x2e428689a10902 0xa4c44e86af0d9a) (w 0x98403f4007884e 0x8e447c84710ad6 0x15642c28007000a 0x66a004c24f0bc2)) (q (w 0x277c0f988cb0bb2 0x1a3c36683f2802b 0x140468293113a 0x5b400481f9002a) (w 0x1f4442880c510ae 0x13dc27884fd0002 0x702004c031084e 0x1f44182800905f6))) (q (q (w 0x2627b800110ae 0x143437d80c10009 0x12f406389430146 0x15cc2c585f3150e) (w 0xac21082fb0382 0x215c182800910aa 0x43e88851018a 0xb8a004c4f709e2)) (q (w 0x1a3c177889b065e 0x7e423084131442 0x11f42d389430742 0xc44a089bf08a2) (w 0x13dc27e8859018a 0x10842b981f309e2 0xb042b581f8802f 0x2444b885370b1a)))) (q (q (q (w 0x122423b80b3026a 0x19c0158113002e 0xc4002808d03da 0x3f4001401782da) (w 0x61c01084cf009a 0x10dc099804b01a6 0x5c42a89470526 0x19c42b878b022e)) (q (w 0x13f43e88851018a 0x13dc004885909e2 0xc4002808d0002 0x251c21b401782da) (w 0x5c29f854510aa 0x21440628857000a 0x13c427e80010fa2 0x23143f5401789ee))) (q (q (w 0x36c551822b1336 0x13c406284f711f2 0x5143344019840e 0x21544a3847102c6) (w 0xa2c0c6814b04c6 0x7b400b8b1b0032 0x215c018816d03e6 0x1f4442880c500ce)) (q (w 0x2442c84f109fa 0x702004c00109ee 0x2427b82fb060a 0x13dc00087d110ae) (w 0x3c00586708003 0x21c2004c3050022 0x2e00087d505f6 0x52414589ff129d))))) (q (q (q (q (w 0xac2b9858b150e 0x5b40468167067e 0xe3429285230062 0xe2c0f381e103ca) (w 0x2c00480c5071e 0x43ea886710e2 0x19a2007c4f109fa 0x21b447c84270516)) (q (w 0x540fc81b50472 0x148c018800f000a 0x21c40058009018a 0x13f400087d510ce) (w 0xaa004c4f109ee 0x1b7419f88dd132e 0x21d426185e30d56 0x213443388710012))) (q (q (w 0x79c1c5838f0faa 0x14941c681e503c2 0x13dc00085270a46 0xa2c33640018062) (w 0x10842f98a87097a 0x31401585730b16 0xc1417d871109e2 0x12004c3070002)) (q (w 0x4cc1d4854b05d6 0xc404784bd0196 0xbec38884f1018a 0x40048727060a) (w 0x51c022400b860e 0x1dc00286e30126 0x4c4255813302b2 0x2c0e1870d098a)))) (q (q (q (w 0x13fc0048727084e 0x314033803102da 0x1c4427b871f09e2 0xc1c000830505f6) (w 0x226c11b89848013 0xec35780050e2e 0x130c2138a8d0266 0x5ec03986e28017)) (q (w 0x18cc4648913011a 0x1c3435786a3000a 0x1c5c1a4850d0a5e 0x15cc1e187310842) (w 0x130c00587270056 0xc1438880090e56 0x314183871f05f6 0xc40b684f109ee))) (q (q (w 0xc1c39240098002 0x21f4004c0010012 0xb6c2f781268017 0x23e419b833d0472) (w 0x1b140cc88c300ee 0x11f4006813f0742 0x5b407289fd0fee 0x2c6c10380c50062)) (q (w 0x10ec1818901019e 0x13c442b801f020e 0xbc087400d89ee 0x2c103843b001a) (w 0x41c278801f0012 0xf4c01681f88017 0x10ec1758a61019e 0x2c23b887d1202)))))))) (q (q (q (q (q (q (w 0x13c400f81070606 0x400487290012 0x12a450987da8013 0x1cd41db830d14d6) (w 0x130c26281410fc2 0x143c4f084bd08c6 0x224c34586a30a1a 0x23a005c7d50c5e)) (q (w 0xc34254800d9246 0x130c26287e10e6a 0x1f6418a87d1097a 0x1f6a007c4f70fbe) (w 0x196403b80df0b8e 0x2743e340118956 0x277c05081f9027e 0x1cd400680cb0766))) (q (q (w 0x7c18684a90022 0xc5400587d50eea 0x245c3ef87d10fb2 0x1c54007850d0d4a) (w 0x13c40b680310002 0x2e00484fd09ee 0x27a40da80771605 0x1f7c00987dd0af6)) (q (w 0xc34254400d8fa2 0x1a8c489800b001a 0x1f7c18a800f0a1a 0x40048715003e) (w 0x13f427b816d0062 0xf2c3ec400b89e2 0x7c15887df0fba 0x1bbc27880010e2a)))) (q (q (q (w 0x109c3ee84210852 0x600480310016 0xa8c57d82fb10c5 0x427887d3043e) (w 0x8e40fc80148013 0x1dc4e38afb10ca 0x23e4182828705f6 0x200c42e8863040e)) (q (w 0x5b442587d300ce 0x2e278800109ee 0x2437e807d01a5 0x200c09f800b0516) (w 0x212c3f687d300ce 0x427b816d0062 0x34c401400989e2 0x1417287d300ce))) (q (q (w 0x212c3f6813f0012 0x13fc27b84fd02da 0x252005c4f10002 0x108418280630b4e) (w 0x218437e802b0a8a 0x218c00582930522 0x2400282e510ba 0x4fc3e980671006)) (q (w 0x5b427f84fd0fda 0x13c427b80011096 0x27ec21080948013 0x1414988610056) (w 0x2418280db15f6 0x217443180671006 0x13c427f84f709fa 0xa4c002400b8002))))) (q (q (q (q (w 0x7bc0c480db10c2 0x24431885d0016 0x13c400080671006 0x1bf401f885c8017) (w 0x200c149829110c2 0x5b4493812d00ce 0x3627884f70002 0xc140768a4715f5)) (q (w 0x249c504800d000a 0x13dc000816d09e2 0x2e004800b025a 0x3657d823701c1) (w 0x13c4000800b10c5 0x82c1d7853c8017 0x45411e878f03f2 0x21741828afb01c2))) (q (q (w 0x200c3f482d710c6 0x13c44938a0900ce 0x4b427b800102da 0xc14431400f8012) (w 0x28240078005001a 0x5b427b812d124e 0x2c27880010012 0x200c0b6800b01a6)) (q (w 0x2e278800100ce 0x234002806d050d 0xc40b6800b00ee 0x13c43e984f10002) (w 0x3c069400b8002 0x1417287d302c2 0x40b684ff09fa 0x36005828b09e2)))) (q (q (q (w 0x200c005828b113d 0x3e278800100ce 0x2bec09586410315 0x2174103821f05f6) (w 0x2c004803102da 0x3c2788001001a 0x1f4c278800110c6 0x30a000c4f10002)) (q (w 0x5a2004c12900ce 0x30a005c01f00ce 0x13fc00582bf060e 0x4004800109e2) (w 0x6c000c4ff09e2 0x2e00080288013 0x1f3a006c0010e39 0x3e00085951212))) (q (q (w 0x16544f7815d0f01 0x45444640118002 0x5e439e812d0027 0x204043889302a6) (w 0x1e1c45889250cc2 0xa4c3af8839107a 0x16541ad800f000a 0x2c3c480670ffe)) (q (w 0x210402385030092 0x9d200ac0010f9e 0x10b400182310102 0x199c45088dd0a1a) (w 0x5407e88b10cc2 0xa4c3af883d0f0e 0x16541ad800f000a 0x46442280670ffe)))))) (q (q (q (q (q (w 0x12400888430812 0x210402385030f9e 0x11fc423800b0f12 0x2ea001c001001a) (w 0xc25e85f30b1e 0x46400881f90ee2 0x11c28184090092 0x16541ad87cf1082)) (q (w 0x11fc423800b0f12 0x57400940038002 0x4600085950f9e 0xe00080031091) (w 0x224c31182b902f1 0xd241b986610cc6 0x2954096815d0e7a 0x140c3af804900a6))) (q (q (w 0x16544238841008e 0x17843e780670ffe 0x3400088390986 0x211c00587890006) (w 0x12ec1df40038002 0x560a7810c8027 0x156421b81f914ed 0x13c1058005000e)) (q (w 0x19c3ff884100c2 0x13e42568681049e 0x236c009884509f6 0xd6c34b82d7002a) (w 0xc14001800b0f12 0x1f3c2ca8849108e 0x7aa003c001001a 0x14c52a814d029e)))) (q (q (q (w 0x227414580cc801b 0x143409986af108a 0x13c00280610136 0x12b434080670ffe) (w 0x178400684fb09f2 0xc143c48003000e 0x211c420847f0016 0x5e00087cf0b2a)) (q (w 0x96402584611089 0x1b240a1822b047a 0x21040278005002e 0x12b434080670ffe) (w 0x3427d875f09f2 0x1e2400180070bc2 0x1f3c2ca800b060a 0x441d8001108e))) (q (q (w 0x211a001c0010036 0xca400240078002 0x210c33080591126 0x27dc42288f306e6) (w 0x1cf41a484cb0b2a 0x5e00080670ffe 0x2954096815d1082 0x212418280530f12)) (q (w 0x2c41c88250ebe 0x15401280010b2a 0x1c27784f309ea 0x43e780030156) (w 0x1cf2001c0010036 0x1d41fa823d0286 0x13e418285950006 0x20ec3e78841000e))))) (q (q (q (q (w 0x552005c00109de 0x1e2400889f50bfe 0x165408c854505f6 0x43e7830500aa) (w 0xa4c321850a8033 0x211439e8005098a 0x12400c8011001e 0xc41c85030812)) (q (w 0x1f3c18281f302ea 0xd6c02a883b000e 0xc4a007c0010b2a 0x109c02780050042) (w 0x1a5c41288450d4e 0x3c27c80150026 0x154182883b06b6 0x16543e781750006))) (q (q (w 0x210428e81f30f0e 0x5a007c001000e 0x14c52a812d02ba 0x140c41280250156) (w 0x16543e78175000e 0x4600088391092 0x29540ae83f50e79 0x13cc024883b00a6)) (q (w 0x16543e780070006 0x2112009c0011092 0x2c20081f900de 0x3441d804f000a) (w 0x4c412801109de 0x165428e800f1092 0x442087ff0f9e 0xe0ba80070006)))) (q (w 0xc00080470ebd 0xd3400480011082 0x1f3c00383070002 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h92 h95 h97 h111 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u121 := (R u57 Z2912 57)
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
  have u60 := (R u63 (R u59 (R u57 Z3019 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3029 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3030 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3031 57) 59) 63)
  have good : Claims4 f s2050604 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4069,(R u1 Z8 1),(R u1 Z8 1)⟩,Z950,(R u98 Z1943 98),Z3325⟩,⟨⟨Z314,Z4158,Z314,Z314⟩,Z1167,Z2236,Z3665⟩,⟨Z539,(R u92 Z1427 92),(R u127 (R u111 Z2428 111) 127),Z3911⟩,⟨(R u111 Z754 111),(R u34 (R u1 Z1668 1) 34),Z2783,Z3991⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4099 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1008 82),Z2011,Z3434⟩,⟨Z342,Z1210,Z2269,Z3756⟩,⟨(R u92 Z603 92),(R (R Z1470 u31 31) u61 61),(R (R Z2539 u97 97) u121 121),Z3931⟩,⟨Z789,Z1746,(R (R Z2884 u55 55) u64 64),(R Z4013 u60 60)⟩⟩,⟨⟨⟨Z184,(R (R Z4118 u43 43) u51 51),Z184,Z184⟩,Z1063,Z2053,Z3517⟩,⟨Z394,Z1229,Z2331,Z3823⟩,⟨Z645,Z1510,Z2666,Z3952⟩,⟨Z825,(R u34 Z1815 34),(R u59 (R u57 Z2928 57) 59),Z4030⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4137,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),(R u34 Z2119 34),Z3614⟩,⟨(R u65 Z446 65),(R u92 (R u82 Z1316 82) 92),Z2370,Z3881⟩,⟨Z706,Z1540,(R (R Z2724 u55 55) u61 61),Z3971⟩,⟨(R u18 Z893 18),Z1875,Z3177,(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4073 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,Z1958,Z3337⟩,⟨⟨Z318,Z4164,Z318,Z318⟩,(R (R Z1181 u95 95) u119 119),Z2252,Z3682⟩,⟨Z550,(R u92 Z1432 92),(R (R Z2456 u47 47) u64 64),(R Z3916 u60 60)⟩,⟨Z777,(R u34 Z1716 34),Z2793,(R Z3996 u43 43)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4105,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),Z2020,Z3460⟩,⟨Z350,Z1214,Z2274,Z3761⟩,⟨(R u92 Z611 92),Z1479,(R u98 (R u82 Z2577 82) 98),(R Z3938 u60 60)⟩,⟨Z794,Z1780,Z2904,(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4123 u43 43),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,Z2057,Z3536⟩,⟨Z402,Z1234,Z2337,Z3830⟩,⟨Z654,Z1516,Z2680,Z3957⟩,⟨Z829,(R u98 Z1828 98),Z3003,(R Z4035 u27 27)⟩⟩,⟨⟨⟨Z276,(R Z4142 u51 51),Z276,Z276⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3619⟩,⟨(R Z484 u2 2),(R u92 (R u82 Z1329 82) 92),Z2377,Z3898⟩,⟨Z718,Z1546,(R Z2749 u119 119),Z3976⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1900 u97 97),(R (R Z3201 u61 61) u64 64),(R Z4054 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,(R (R Z1982 u47 47) u55 55),Z3380⟩,⟨Z328,Z1190,Z2257,Z3690⟩,⟨Z558,(R u92 Z1438 92),(R u111 Z2462 111),Z3921⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),Z2800,Z4003⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4109,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1039,Z2031,Z3465⟩,⟨Z375,Z1218,Z2294,Z3793⟩,⟨Z622,(R (R Z1496 u95 95) u125 125),Z2623,Z3942⟩,⟨Z804,(R Z1794 u97 97),(R (R Z2910 u119 119) u128 128),Z4022⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4127 u51 51),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1081 18),Z2062,Z3543⟩,⟨(R u1 Z408 1),Z1262,Z2345,Z3861⟩,⟨Z666,Z1529,Z2691,Z3962⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),(R Z3013 u121 121),(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z293,(R Z4149 u60 60),Z293,Z293⟩,Z1132,(R u98 Z2161 98),Z3635⟩,⟨Z498,(R u92 Z1370 92),(R u127 (R u111 Z2414 111) 127),Z3902⟩,⟨Z722,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2755,Z3981⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),(R (R Z3226 u125 125) u128 128),(R Z4059 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4085,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 (R u82 Z998 82) 92),Z1988,Z3405⟩,⟨Z333,Z1197,Z2265,Z3733⟩,⟨Z569,(R u92 Z1446 92),(R u111 Z2470 111),Z3925⟩,⟨Z785,(R u98 Z1739 98),Z2859,Z4007⟩⟩,⟨⟨⟨Z149,(R Z4114 u43 43),Z149,Z149⟩,Z1053,Z2045,Z3495⟩,⟨Z382,Z1225,(R (R Z2302 u47 47) u61 61),Z3803⟩,⟨Z631,Z1501,(R (R Z2642 u119 119) u123 123),Z3946⟩,⟨Z811,(R u34 Z1802 34),(R u59 (R u57 Z2916 57) 59),Z4026⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4132,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),Z2091,Z3595⟩,⟨Z429,(R Z1285 u121 121),Z2365,Z3874⟩,⟨Z695,Z1534,Z2700,Z3966⟩,⟨(R u18 Z886 18),Z1854,(R u92 Z3112 92),(R (R Z4044 u27 27) u51 51)⟩⟩,⟨⟨⟨Z302,(R Z4153 u51 51),Z302,Z302⟩,(R (R Z1155 u31 31) u55 55),(R u111 Z2203 111),Z3642⟩,⟨Z512,(R u92 Z1423 92),(R u127 (R u111 Z2422 111) 127),(R Z3907 u43 43)⟩,⟨(R (R Z747 u31 31) u47 47),(R u92 Z1643 92),Z2776,Z3985⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),Z3318,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4070,(R u1 Z11 1),(R u1 Z11 1)⟩,Z952,(R u98 Z1944 98),Z3327⟩,⟨⟨Z315,(R Z4160 u60 60),Z315,Z315⟩,(R (R Z1177 u95 95) u119 119),Z2241,Z3668⟩,⟨Z543,(R u92 Z1428 92),(R u111 Z2430 111),(R Z3912 u51 51)⟩,⟨(R u111 Z763 111),(R u34 (R u1 Z1669 1) 34),Z2787,Z3993⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4101,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1009 82),Z2013,Z3452⟩,⟨Z343,Z1211,Z2270,Z3758⟩,⟨(R u92 Z607 92),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨Z790,Z1753,Z2897,(R Z4014 u60 60)⟩⟩,⟨⟨⟨Z185,(R Z4119 u43 43),Z185,Z185⟩,Z1064,Z2054,Z3521⟩,⟨Z395,Z1230,Z2332,Z3826⟩,⟨Z647,Z1512,(R (R Z2671 u51 51) u60 60),Z3954⟩,⟨Z826,Z1824,(R u57 Z2932 57),(R Z4032 u60 60)⟩⟩,⟨⟨⟨Z244,(R Z4139 u60 60),Z244,Z244⟩,(R u82 Z1114 82),(R u34 Z2128 34),Z3615⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),Z2371,Z3895⟩,⟨Z715,Z1541,(R (R Z2726 u55 55) u61 61),Z3972⟩,⟨(R u18 Z894 18),Z1888,(R (R Z3198 u61 61) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,Z1962,Z3339⟩,⟨⟨Z319,(R Z4167 u60 60),Z319,Z319⟩,Z1182,Z2254,Z3684⟩,⟨Z554,(R u92 Z1433 92),(R (R Z2458 u47 47) u64 64),Z3917⟩,⟨Z778,(R u34 Z1721 34),Z2794,Z3997⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4106,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,Z2021,Z3462⟩,⟨Z351,Z1215,Z2275,Z3762⟩,⟨Z613,Z1490,(R u98 (R u82 Z2583 82) 98),Z3939⟩,⟨Z795,Z1789,(R (R Z2906 u119 119) u128 128),Z4018⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4124,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1072,Z2059,Z3538⟩,⟨Z403,Z1235,Z2339,Z3831⟩,⟨Z658,Z1525,Z2681,(R Z3959 u60 60)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),Z3004,(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z283,Z4144,Z283,Z283⟩,(R u82 Z1121 82),(R u98 Z2154 98),Z3620⟩,⟨Z486,(R u82 Z1331 82),Z2378,Z3899⟩,⟨Z719,Z1547,(R (R Z2750 u119 119) u125 125),Z3977⟩,⟨(R u82 Z902 82),Z1905,Z3220,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4079,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),(R (R Z1983 u47 47) u55 55),Z3385⟩,⟨Z329,Z1191,Z2259,Z3725⟩,⟨Z559,(R u92 Z1439 92),(R u111 Z2463 111),Z3922⟩,⟨Z782,(R u98 Z1735 98),Z2802,Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4110,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,Z2034,Z3467⟩,⟨Z377,Z1222,(R (R Z2297 u47 47) u61 61),Z3794⟩,⟨Z625,(R (R Z1497 u95 95) u125 125),Z2624,Z3943⟩,⟨Z805,Z1799,(R Z2911 u128 128),(R Z4023 u43 43)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4128,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1087 18),Z2064,Z3551⟩,⟨(R u1 Z417 1),Z1264,Z2358,Z3866⟩,⟨Z670,Z1530,Z2696,Z3963⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R Z3015 u121 121),(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4150 u60 60),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3637⟩,⟨(R Z506 u66 66),(R u92 Z1375 92),(R u127 (R u111 Z2416 111) 127),Z3903⟩,⟨Z723,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2756,Z3982⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),(R (R Z3227 u125 125) u128 128),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4091 u51 51),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R u111 Z1989 111),Z3420⟩,⟨Z334,Z1200,Z2266,Z3735⟩,⟨Z574,Z1447,(R Z2487 u128 128),Z3928⟩,⟨Z786,(R u98 Z1740 98),(R (R Z2880 u55 55) u64 64),Z4008⟩⟩,⟨⟨⟨Z150,(R Z4115 u43 43),Z150,Z150⟩,Z1057,Z2047,Z3496⟩,⟨Z383,Z1226,(R u111 Z2306 111),Z3809⟩,⟨Z632,Z1503,(R (R Z2645 u119 119) u123 123),Z3949⟩,⟨Z814,(R u34 Z1810 34),(R u57 Z2922 57),Z4027⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4134,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),(R (R Z2115 u97 97) u121 121),Z3596⟩,⟨(R u65 Z437 65),(R Z1286 u121 121),Z2367,Z3875⟩,⟨Z700,Z1535,Z2710,Z3967⟩,⟨(R u18 Z887 18),Z1866,(R u92 Z3113 92),(R Z4045 u27 27)⟩⟩,⟨⟨⟨Z308,(R Z4154 u51 51),Z308,Z308⟩,Z1156,(R u111 Z2214 111),Z3651⟩,⟨Z513,(R u92 Z1424 92),(R u127 (R u111 Z2424 111) 127),Z3908⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1656 u95 95) u128 128),Z2778,Z3986⟩,⟨Z917,(R u98 Z1937 98),Z3319,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4071,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z960,(R u98 Z1948 98),Z3328⟩,⟨⟨Z316,Z4161,Z316,Z316⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2247 u43 43) u60 60),Z3670⟩,⟨Z546,(R u92 Z1429 92),Z2435,Z3913⟩,⟨(R u111 Z765 111),(R u34 Z1714 34),Z2788,Z3994⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4103 u43 43),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 (R u82 Z1010 82) 92),Z2016,Z3456⟩,⟨Z345,Z1212,Z2271,Z3759⟩,⟨(R u92 Z608 92),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),(R Z3934 u51 51)⟩,⟨Z791,(R (R Z1770 u43 43) u51 51),Z2898,Z4015⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4120 u43 43),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1065,Z2055,Z3524⟩,⟨Z400,Z1232,Z2333,Z3827⟩,⟨Z650,Z1513,Z2678,(R Z3955 u51 51)⟩,⟨Z827,(R u98 Z1826 98),Z2965,Z4033⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4140,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3617⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),Z2374,Z3896⟩,⟨Z716,Z1542,(R (R Z2747 u119 119) u125 125),Z3974⟩,⟨(R u18 Z896 18),Z1892,(R (R Z3199 u61 61) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4075,(R u65 Z28 65),(R u65 Z28 65)⟩,Z964,Z1971,Z3341⟩,⟨Z320,Z1184,Z2255,Z3686⟩,⟨Z555,(R u92 Z1436 92),(R (R Z2459 u47 47) u64 64),Z3918⟩,⟨Z779,(R u34 Z1724 34),Z2795,Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4107,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1037,Z2025,Z3463⟩,⟨Z352,Z1216,Z2276,Z3763⟩,⟨Z618,(R Z1494 u95 95),(R u98 (R u82 Z2586 82) 98),Z3940⟩,⟨Z796,Z1791,(R (R Z2907 u119 119) u128 128),Z4019⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4125,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1074,Z2060,Z3540⟩,⟨Z404,(R u57 Z1245 57),Z2341,Z3832⟩,⟨Z663,Z1527,Z2682,Z3960⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),Z3007,(R Z4038 u27 27)⟩⟩,⟨⟨⟨Z287,Z4145,Z287,Z287⟩,Z1126,(R u98 Z2157 98),Z3632⟩,⟨Z491,(R u82 Z1332 82),Z2379,Z3900⟩,⟨Z720,Z1552,(R (R Z2752 u119 119) u125 125),(R Z3979 u60 60)⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R (R Z3224 u125 125) u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4081 u43 43),Z88,Z88⟩,(R u18 Z974 18),(R (R Z1984 u47 47) u55 55),Z3395⟩,⟨Z330,Z1192,Z2261,Z3726⟩,⟨Z560,(R u92 Z1440 92),(R u111 Z2465 111),(R Z3923 u27 27)⟩,⟨Z783,(R u98 Z1736 98),Z2804,(R Z4005 u51 51)⟩⟩,⟨⟨⟨Z139,(R Z4112 u60 60),Z139,Z139⟩,Z1048,Z2040,Z3488⟩,⟨Z378,Z1223,(R (R Z2299 u47 47) u61 61),Z3800⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),Z2636,(R Z3944 u27 27)⟩,⟨Z806,(R u34 Z1800 34),(R u59 (R u57 Z2914 57) 59),Z4024⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4129,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1089 18),(R u57 Z2070 57),Z3589⟩,⟨(R u1 Z420 1),Z1267,Z2361,Z3868⟩,⟨Z671,Z1532,Z2697,(R Z3964 u27 27)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),(R Z3016 u121 121),(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4151,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2166,Z3639⟩,⟨(R Z509 u66 66),(R (R Z1393 u95 95) u123 123),(R u127 (R u111 Z2418 111) 127),Z3904⟩,⟨Z724,(R (R Z1630 u31 31) u64 64),Z2767,(R Z3983 u27 27)⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),(R Z3229 u128 128),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),(R u111 Z1999 111),Z3424⟩,⟨Z336,Z1202,Z2267,Z3739⟩,⟨(R Z586 u28 28),Z1455,Z2488,(R Z3929 u43 43)⟩,⟨Z787,(R u98 Z1742 98),(R (R Z2881 u55 55) u64 64),Z4009⟩⟩,⟨⟨⟨Z159,(R Z4116 u43 43),Z159,Z159⟩,Z1058,Z2051,Z3498⟩,⟨Z388,Z1227,Z2329,Z3813⟩,⟨Z633,Z1504,(R (R Z2646 u119 119) u123 123),(R Z3950 u43 43)⟩,⟨Z817,(R u34 Z1811 34),(R u59 (R u57 Z2926 57) 59),(R Z4028 u51 51)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4135 u51 51),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1108 82),(R (R Z2116 u97 97) u121 121),Z3604⟩,⟨(R u65 Z440 65),Z1288,Z2368,Z3878⟩,⟨Z701,Z1536,(R (R Z2721 u55 55) u61 61),Z3969⟩,⟨(R u18 Z890 18),Z1867,(R u92 Z3117 92),(R Z4046 u27 27)⟩⟩,⟨⟨⟨Z309,(R (R Z4156 u51 51) u60 60),Z309,Z309⟩,Z1158,(R Z2220 u123 123),Z3654⟩,⟨Z517,(R u92 Z1425 92),(R u127 (R u111 Z2425 111) 127),Z3909⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2781,Z3987⟩,⟨(R (R Z941 u27 27) u51 51),(R u98 Z1938 98),Z3321,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4072,(R u65 Z24 65),(R u65 Z24 65)⟩,Z961,(R u98 Z1950 98),Z3335⟩,⟨⟨Z317,(R Z4163 u60 60),Z317,Z317⟩,(R (R Z1180 u95 95) u119 119),Z2250,Z3680⟩,⟨Z548,(R u92 Z1430 92),Z2446,Z3914⟩,⟨(R Z771 u95 95),(R u34 Z1715 34),Z2789,(R Z3995 u43 43)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 (R u82 Z1011 82) 92),Z2019,Z3458⟩,⟨Z348,Z1213,Z2272,Z3760⟩,⟨(R u92 Z610 92),Z1478,(R u34 (R u18 Z2561 18) 34),Z3936⟩,⟨Z793,Z1778,Z2901,Z4016⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4122 u43 43) u60 60),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1069,Z2056,Z3525⟩,⟨Z401,Z1233,Z2335,Z3829⟩,⟨Z652,Z1515,Z2679,Z3956⟩,⟨Z828,(R u98 Z1827 98),(R u57 Z2972 57),(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z275,(R Z4141 u51 51),Z275,Z275⟩,(R u82 Z1119 82),(R u34 Z2132 34),Z3618⟩,⟨Z462,(R u92 (R u82 Z1325 82) 92),Z2375,Z3897⟩,⟨Z717,Z1545,(R (R Z2748 u119 119) u125 125),(R Z3975 u51 51)⟩,⟨(R u18 Z898 18),Z1898,(R (R Z3200 u61 61) u64 64),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4077 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,Z965,(R (R Z1979 u47 47) u55 55),Z3373⟩,⟨Z322,Z1187,Z2256,Z3688⟩,⟨Z557,(R u92 Z1437 92),(R (R Z2460 u47 47) u64 64),Z3919⟩,⟨Z780,(R u34 Z1726 34),Z2799,Z4000⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4108 u51 51),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,Z2028,Z3464⟩,⟨Z353,Z1217,Z2285,Z3764⟩,⟨Z621,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3941⟩,⟨Z797,Z1792,(R (R Z2909 u119 119) u128 128),Z4020⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4126,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1076,Z2061,Z3542⟩,⟨Z405,(R u57 Z1254 57),Z2343,Z3854⟩,⟨Z664,Z1528,Z2690,Z3961⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),Z3010,(R (R Z4039 u27 27) u43 43)⟩⟩,⟨⟨⟨Z288,Z4146,Z288,Z288⟩,Z1129,(R u98 Z2160 98),Z3633⟩,⟨Z497,(R u92 Z1369 92),(R u127 (R u111 Z2411 111) 127),(R Z3901 u27 27)⟩,⟨Z721,Z1606,Z2753,Z3980⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R (R Z3225 u125 125) u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z997 82),(R u111 Z1986 111),Z3399⟩,⟨Z332,Z1196,Z2262,Z3729⟩,⟨Z565,(R u92 Z1441 92),(R u111 Z2466 111),Z3924⟩,⟨Z784,(R u98 Z1737 98),Z2805,(R Z4006 u51 51)⟩⟩,⟨⟨⟨Z146,Z4113,Z146,Z146⟩,Z1051,Z2043,Z3491⟩,⟨Z380,Z1224,(R (R Z2300 u47 47) u61 61),Z3801⟩,⟨Z630,Z1500,(R (R Z2641 u119 119) u123 123),Z3945⟩,⟨Z808,(R u34 Z1801 34),(R u59 (R u57 Z2915 57) 59),Z4025⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4131 u60 60),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1094 18),(R u57 Z2083 57),Z3591⟩,⟨(R u1 Z423 1),Z1273,Z2363,Z3873⟩,⟨Z694,Z1533,Z2699,Z3965⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z3111,(R Z4043 u27 27)⟩⟩,⟨⟨⟨Z300,Z4152,Z300,Z300⟩,(R (R Z1154 u31 31) u55 55),(R u111 Z2201 111),Z3641⟩,⟨(R Z510 u66 66),(R u92 Z1421 92),(R u127 (R u111 Z2420 111) 127),Z3906⟩,⟨Z735,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2768,(R Z3984 u27 27)⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),Z3317,(R Z4063 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 (R u82 Z1007 82) 92),(R Z2007 u119 119),Z3427⟩,⟨Z340,Z1205,Z2268,Z3741⟩,⟨(R u92 Z597 92),(R (R Z1469 u31 31) u61 61),(R (R Z2538 u97 97) u121 121),Z3930⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2883 u55 55) u64 64),Z4010⟩⟩,⟨⟨⟨Z172,(R Z4117 u43 43),Z172,Z172⟩,Z1059,Z2052,Z3500⟩,⟨Z389,Z1228,Z2330,Z3816⟩,⟨Z634,Z1507,Z2647,Z3951⟩,⟨Z821,(R u34 Z1813 34),(R u59 (R u57 Z2927 57) 59),Z4029⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4136,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),Z2117,Z3613⟩,⟨(R u65 Z443 65),(R u18 Z1305 18),Z2369,Z3879⟩,⟨Z704,Z1538,(R (R Z2722 u55 55) u61 61),(R Z3970 u43 43)⟩,⟨(R u18 Z891 18),Z1874,(R (R Z3118 u123 123) u128 128),(R (R Z4048 u27 27) u60 60)⟩⟩,⟨⟨⟨Z310,(R Z4157 u51 51),Z310,Z310⟩,Z1161,Z2223,Z3661⟩,⟨(R (R Z536 u27 27) u43 43),(R u92 Z1426 92),(R u127 (R u111 Z2427 111) 127),Z3910⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2782,Z3988⟩,⟨Z948,(R u98 Z1942 98),Z3323,(R Z4068 u43 43)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
