import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 160532187676712) (lf 14027432139) (lf 16712130743)) (node (lf 10671480967) (lf 11879637135) (lf 1540279456911376406) (lf 3309863)) (node (lf 7896026202252887867526) (lf 1107986675685179542) (lf 1810525) (lf 3342709)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 135255501324454) (lf 123157516910646))) (node (node (lf 13355786375) (lf 1384489) (lf 581647) (lf 1121531563521933528)) (node (lf 3422740499) (lf 106114751733905) (lf 53332287348821) (lf 3522875)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 123709890977949) (lf 86871082516496)) (node (lf 999887088878043278) (lf 1441187618913386528) (lf 15839543466) (lf 1572928))) (node (node (lf 900812294652502150) (lf 15637749897) (lf 133605092925651) (lf 1139544861982818492)) (node (lf 86321931657363) (lf 1089973376620331187) (lf 119311441666201) (lf 3408215)) (node (lf 120407060603027) (lf 9150449853405433594024) (lf 15101321435) (lf 117657945423896)) (node (lf 53328528777241) (lf 4899528711) (lf 135806129692883) (lf 138553498501216))) (node (node (lf 86321394720907) (lf 4094042157) (lf 5973385237) (lf 3391773)) (node (lf 47832446984199) (lf 12685058197) (lf 1558296054712647706) (lf 3539297)) (node (lf 1286173) (lf 102816283967642) (lf 123710025179345) (lf 136349911810076)) (node (lf 123705863954577) (lf 15638143177) (lf 136905641320661) (lf 123705863954577)))) (node (node (node (lf 9799024774) (lf 12081004712) (lf 14832771277) (lf 2023639)) (node (lf 114908697059465) (lf 11812520078) (lf 119311441748119) (lf 3211569)) (node (lf 48932092846101) (lf 66524279136309) (lf 53332555816989) (lf 3449251)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 1908841) (lf 138550679928886))) (node (node (lf 11208417415) (lf 3288670217) (lf 6510223377) (lf 1121530463204868280)) (node (lf 10134659219) (lf 11289920813158069854226) (lf 53332287348761) (lf 3440961)) (node (lf 32437539397643) (lf 136902151184567) (lf 121510733389981) (lf 117657408552976)) (node (lf 18144022470681) (lf 106115288670369) (lf 200118431744044) (lf 119861129461846))) (node (node (lf 5033287691) (lf 11611234443) (lf 133605361377491) (lf 3187075)) (node (lf 117108525703317) (lf 7852171315) (lf 136903762026649) (lf 3359067)) (node (lf 102815008776339) (lf 9150449853405299277976) (lf 14967070879) (lf 133051108442136)) (node (lf 35736342700049) (lf 14430036103) (lf 133605898215603) (lf 136355683172466))) (node (node (lf 918828892453707914) (lf 11879686315) (lf 16443416787) (lf 3408159)) (node (lf 87421443301511) (lf 1499191) (lf 122610379350219) (lf 3211625)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 1013431976714764496) (lf 105563719991326)) (node (lf 123705863938201) (lf 6107537483) (lf 134706483601589) (lf 123705863938201)))) (node (node (node (lf 1543626759) (lf 11342766215) (lf 14832738445) (lf 66528305946681)) (node (lf 7674566190327676371080) (lf 35737416572945) (lf 122609976631495) (lf 3408183)) (node (lf 84122774184073) (lf 66524279136297) (lf 53332555767837) (lf 3219847)) (node (lf 88521357615247) (lf 139100905906333) (lf 15638012073) (lf 123157785346106))) (node (node (lf 110510650499207) (lf 12416524455) (lf 114912656949392) (lf 1711436585126035516)) (node (lf 10403111059) (lf 102816485367955) (lf 66526963769369) (lf 3178821)) (node (lf 32437673615371) (lf 106115288703129) (lf 139103322218701) (lf 133050571571216)) (node (lf 18144022437905) (lf 106115221553312) (lf 139104127393965) (lf 123159932829786))) (node (node (lf 10403029131) (lf 12550758539) (lf 1089990970954121427) (lf 3350935)) (node (lf 17044108140563) (lf 4094074901) (lf 136903761928345) (lf 3539291)) (node (lf 120409073901723) (lf 1414163272302936090) (lf 53332555800609) (lf 100066027552796)) (node (lf 88521357631641) (lf 5436416009) (lf 1099011914909499570) (lf 88521357631641))) (node (node (lf 2080497675) (lf 12685025453) (lf 14564368533) (lf 3178789)) (node (lf 118209782161559) (lf 1396146124410372118) (lf 122610245066955) (lf 3309933)) (node (lf 121506572230797) (lf 68723839311901) (lf 1013430876934635680) (lf 1294366)) (node (lf 106113677861009) (lf 14698504331) (lf 139104664330421) (lf 106113677861009)))) (node (node (node (lf 4765048839) (lf 12282290311) (lf 5436399631) (lf 1693419987324829752)) (node (lf 1204243) (lf 12953460905) (lf 9076798002144061571222) (lf 3359035)) (node (lf 7969714099905612644488) (lf 35737953443865) (lf 105181121531399715324264476) (lf 3539325)) (node (lf 122606218076303) (lf 9298023808193998979228) (lf 15906660523) (lf 138550948364346))) (node (node (lf 110511187435657) (lf 11879653513) (lf 63228026216531) (lf 139104597410012)) (node (lf 14161240211) (lf 133603213631667) (lf 123709622509769) (lf 3342661)) (node (lf 87421711769739) (lf 136902151184553) (lf 139103053652125) (lf 86871619387416)) (node (lf 53328528793617) (lf 1745101) (lf 1666395641519816786) (lf 138553095848026))) (node (node (lf 13624270987) (lf 1417261) (lf 1089990970954113170) (lf 3383707)) (node (lf 30238650327059) (lf 16443154611) (lf 9150562459341049888920) (lf 3408225)) (node (lf 8043618172539944263826) (lf 846779546229620890) (lf 1585320401054597152) (lf 119857237147676)) (node (lf 88521357598865) (lf 13490512009) (lf 66528306159669) (lf 88521357598865))) (node (node (lf 87420906365063) (lf 15906349229) (lf 9003002018649834406036) (lf 3309861)) (node (lf 100615985488007) (lf 100617327796375) (lf 999920078253867162) (lf 3424627)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 15638225063) (lf 102266795671606)) (node (lf 7084274890716363292816) (lf 7315497035) (lf 1135043461982617780) (lf 7084274890716363292816))))) (node (node (node (node (lf 1138823) (lf 1417385) (lf 14832738507) (lf 2023667)) (node (lf 711647915559436422) (lf 11476983951) (lf 1540278906820018198) (lf 3326247)) (node (lf 7896026205551422750854) (lf 1107986125593821334) (lf 53332555817045) (lf 3252619)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 127558517047462) (lf 1490998))) (node (node (lf 10134610055) (lf 3288670247) (lf 1504246260973486094) (lf 1121531563521933496)) (node (lf 5570224147) (lf 864788446778294416) (lf 48934106603545) (lf 3350935)) (node (lf 1269787) (lf 136901614297269) (lf 139103053766869) (lf 100065222246416)) (node (lf 999887088878010510) (lf 1441187618644951072) (lf 15839346858) (lf 133053792796736))) (node (node (lf 1138699) (lf 1400875) (lf 118211795902611) (lf 2023647)) (node (lf 99516071190675) (lf 1089971177462849682) (lf 136903762043033) (lf 3424599)) (node (lf 102814874558603) (lf 9150449853405433594008) (lf 15101321431) (lf 119856968712216)) (node (lf 35736342732817) (lf 5839052807) (lf 135806129692851) (lf 1982578))) (node (node (lf 95118293082253) (lf 3288702989) (lf 7852433429) (lf 3490077)) (node (lf 87421443301523) (lf 16443220149) (lf 1558296054712582170) (lf 3162467)) (node (lf 33537319477275) (lf 1548349) (lf 123710025179297) (lf 138548935098396)) (node (lf 123708011454623) (lf 14564270217) (lf 136905641320629) (lf 123708011454623)))) (node (node (node (lf 1105927) (lf 1368103) (lf 15906513101) (lf 2023607)) (node (lf 97316510998665) (lf 11409866894) (lf 122610110881991) (lf 3162419)) (node (lf 48932092911641) (lf 35737953558569) (lf 68725718605901) (lf 3506553)) (node (lf 1288047087694594062) (lf 139101174472877) (lf 197919140020264) (lf 105565599039546))) (node (node (lf 13355901063) (lf 7046832169) (lf 123709085556881) (lf 2072701)) (node (lf 10403094675) (lf 102816619602099) (lf 48934106505241) (lf 3506497)) (node (lf 50029725442059) (lf 101717107875993) (lf 139103053766813) (lf 119856431841296)) (node (lf 18144022470673) (lf 106115490054320) (lf 16980484301) (lf 123159664394326))) (node (node (lf 2885902347) (lf 1417387) (lf 120410953375891) (lf 3195139)) (node (lf 954862087250813074) (lf 4094107701) (lf 136904298930377) (lf 3391835)) (node (lf 120407194820755) (lf 1531963) (lf 14967038111) (lf 136349643374616)) (node (lf 53328528744465) (lf 117661167575174) (lf 1108019665061036242) (lf 138555109113976))) (node (node (lf 1171471) (lf 12684992683) (lf 14295916693) (lf 3440927)) (node (lf 100615985504407) (lf 1396146674501828646) (lf 122610379350171) (lf 3309929)) (node (lf 121506840682651) (lf 68723839311931) (lf 1013431976714764448) (lf 117658348077086)) (node (lf 106113677893777) (lf 6107521035) (lf 139104933028053) (lf 106113677893777)))) (node (node (node (lf 2617368583) (lf 1384615) (lf 15906480269) (lf 1693419988130267224)) (node (lf 7674638256168252850316) (lf 1369121227708629008) (lf 122609976631447) (lf 3424567)) (node (lf 119307817394327) (lf 66524279136281) (lf 68725987057741) (lf 3375485)) (node (lf 122606352326807) (lf 7084401006900703232156) (lf 136904835670185) (lf 1523770))) (node (node (lf 92919001325703) (lf 11342766217) (lf 1728595) (lf 139104664527069)) (node (lf 12013723795) (lf 133603213615283) (lf 123709622509781) (lf 3227973)) (node (lf 50029859659787) (lf 136902151184565) (lf 123709890863261) (lf 136349106503696)) (node (lf 35736342749209) (lf 178126521466952) (lf 138554371571884) (lf 1785946))) (node (node (lf 13624254603) (lf 1532075) (lf 981902380739747986) (lf 3449251)) (node (lf 30238650343447) (lf 12416622771) (lf 9150593986187843240136) (lf 3244381)) (node (lf 120409073868947) (lf 1414162721943142426) (lf 1585320401323098192) (lf 102265050841116)) (node (lf 88521357631633) (lf 14027399367) (lf 1108019114164240562) (lf 88521357631633))) (node (node (lf 2080497671) (lf 11879686285) (lf 16443482325) (lf 3195173)) (node (lf 100615985488019) (lf 101717107957927) (lf 122610245066907) (lf 3285391)) (node (lf 121508719763613) (lf 106115557187765) (lf 1859683) (lf 133051511095326)) (node (lf 123705863905425) (lf 119860459298954) (lf 1135043461982863540) (lf 123705863905425)))) (node (node (node (lf 9597689991) (lf 1499303) (lf 663567) (lf 136905641238745)) (node (lf 1543675923) (lf 11879653521) (lf 9076798002144061472918) (lf 3391803)) (node (lf 7969822190145161576596) (lf 66524816023593) (lf 123709890978005) (lf 3383707)) (node (lf 122606218043535) (lf 1581121) (lf 15906463915) (lf 117660629778496))) (node (node (lf 110512261177481) (lf 15637815465) (lf 50033618214931) (lf 139104597409980)) (node (lf 14161436819) (lf 133602945163411) (lf 136904298930391) (lf 3359055)) (node (lf 102815008792731) (lf 136902151184537) (lf 9298167940976811344076) (lf 100065759117336)) (node (lf 53330676293663) (lf 14228750536) (lf 1666395641519816754) (lf 1835104))) (node (node (lf 11476885643) (lf 3288703019) (lf 5973385299) (lf 3277077)) (node (lf 47832446984211) (lf 12685090997) (lf 9150593986187843141784) (lf 3440993)) (node (lf 8043618172539944263818) (lf 103366643826858) (lf 123710025212121) (lf 123155772080156)) (node (lf 106113677910169) (lf 14564335817) (lf 13724918087124272185396) (lf 106113677910169))) (node (node (lf 9731956871) (lf 15906218125) (lf 1761367) (lf 3326245)) (node (lf 118208171532423) (lf 828762948696850582) (lf 999920078253801626) (lf 3506547)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 15637995687) (lf 105565330604086)) (node (lf 8264866511433774596240) (lf 6241787981) (lf 16712130803) (lf 8264866511433774596240))))) (node (node (node (node (lf 1204359) (lf 1482921) (lf 15906480331) (lf 16577880279)) (node (lf 114908697059469) (lf 11812552870) (lf 122610110882003) (lf 3244331)) (node (lf 1253401) (lf 1515577) (lf 53332555817037) (lf 3375481)) (node (lf 1302559) (lf 106115557138589) (lf 135255501095078) (lf 133053121708086))) (node (node (lf 11208351879) (lf 3825541159) (lf 6510223437) (lf 1121531563521802424)) (node (lf 3422773267) (lf 1466419) (lf 53332287348809) (lf 3375425)) (node (lf 32437673631771) (lf 106115288719529) (lf 121510733455517) (lf 102264245534736)) (node (lf 999886538786652302) (lf 11806208974138999439392) (lf 129757540335786) (lf 136352327729216))) (node (node (lf 1006739467) (lf 163830185680906) (lf 133605361361107) (lf 2015454)) (node (lf 99516339626131) (lf 1089973376486105234) (lf 136904298930389) (lf 3490135)) (node (lf 120407060603019) (lf 9150418326558640242840) (lf 15101321375) (lf 123155503644696)) (node (lf 53328528777233) (lf 14430052551) (lf 134706483716275) (lf 2031736))) (node (node (lf 112710479126669) (lf 7315267629) (lf 14564368595) (lf 3522845)) (node (lf 100615582834835) (lf 16443154581) (lf 1558295504352788506) (lf 3309923)) (node (lf 51129505521691) (lf 35738222026805) (lf 123710025113761) (lf 100066161770526)) (node (lf 88521223381137) (lf 15638012041) (lf 139104664576213) (lf 88521223381137)))) (node (node (node (lf 1006706695) (lf 161630893957126) (lf 14027432077) (lf 16577650871)) (node (lf 114908697043081) (lf 1450033) (lf 122610110881943) (lf 3326259)) (node (lf 84628054252200188107210772) (lf 35737953558553) (lf 68725718605853) (lf 3539321)) (node (lf 1288047087694561294) (lf 139101174472861) (lf 16712016073) (lf 117660227125306))) (node (node (lf 13356032135) (lf 7046766601) (lf 123709085524113) (lf 1711436585663037500)) (node (lf 12013707411) (lf 100617462112403) (lf 66526426882073) (lf 3522881)) (node (lf 50031738724379) (lf 136901614297257) (lf 139103322218709) (lf 123154966773776)) (node (lf 35736342749213) (lf 106115490054304) (lf 16980484269) (lf 1753174))) (node (node (lf 5033517067) (lf 102815948431499) (lf 133605092909203) (lf 3293443)) (node (lf 954862087519248530) (lf 3825639445) (lf 123709622395033) (lf 3440987)) (node (lf 102815008776331) (lf 1414163272303001642) (lf 1008928926708973726) (lf 138548666662936)) (node (lf 53330676293657) (lf 1646665) (lf 1108019665061036210) (lf 53330676293657))) (node (node (lf 17043571204107) (lf 11611234445) (lf 14832836821) (lf 3490079)) (node (lf 118208171548823) (lf 1396146674501828630) (lf 121510733439131) (lf 3342697)) (node (lf 103914386186389) (lf 68723570860061) (lf 1013431976714698912) (lf 119857371365406)) (node (lf 123705863938193) (lf 14698520779) (lf 139104933028021) (lf 123705863938193)))) (node (node (node (lf 4764852231) (lf 12282306727) (lf 663627) (lf 1693419988130267192)) (node (lf 7674638256168252850312) (lf 12953460909) (lf 122609976533143) (lf 3506487)) (node (lf 119309428007049) (lf 35737953542169) (lf 53332555702301) (lf 3391869)) (node (lf 122606352326799) (lf 9298023808194401697964) (lf 136355079848104) (lf 133053390143546))) (node (node (lf 110511187370119) (lf 15637749927) (lf 50033618231379) (lf 139104664395965)) (node (lf 14161207443) (lf 133602810945683) (lf 136903762043093) (lf 3260741)) (node (lf 50031738740763) (lf 136901614280857) (lf 139103322218653) (lf 138548129792016)) (node (lf 53328528793625) (lf 1679561) (lf 1990771) (lf 133055537627226))) (node (node (lf 10403045515) (lf 1400971) (lf 1089988771796639890) (lf 3514795)) (node (lf 47830836387863) (lf 12685058227) (lf 8265118743802991411352) (lf 3318163)) (node (lf 120409073868939) (lf 103916399648939) (lf 1585320401323098144) (lf 105563585773596)) (node (lf 106113677910173) (lf 14564270279) (lf 2007157) (lf 106113677910173))) (node (node (lf 87420906365067) (lf 15906250925) (lf 14832803989) (lf 3227941)) (node (lf 118208171532435) (lf 101717107957911) (lf 122610245001371) (lf 3359091)) (node (lf 121506572181645) (lf 106115557187757) (lf 2900067) (lf 136350046027806)) (node (lf 123708011454617) (lf 1679437) (lf 1117027414004367540) (lf 123708011454617)))) (node (node (node (lf 10134560903) (lf 1368199) (lf 614471) (lf 136905641238713)) (node (lf 1812111379) (lf 12953460881) (lf 9076798001593970114710) (lf 3440955)) (node (lf 7969822186296669536392) (lf 66524816023577) (lf 123709890977997) (lf 83572547584016)) (node (lf 720663361889681550) (lf 1441187618913452080) (lf 15235375275) (lf 119859653066816))) (node (node (lf 110512261243017) (lf 12416524425) (lf 63227757748243) (lf 139104597278908)) (node (lf 7748434236364146507923) (lf 133603213598867) (lf 123709622509721) (lf 3342675)) (node (lf 120407194837147) (lf 136901614182553) (lf 8265136760400524181660) (lf 102264782405656)) (node (lf 18143888220177) (lf 1630279) (lf 1666395641519685682) (lf 133055940280416))) (node (node (lf 13624369291) (lf 4094009387) (lf 7852433491) (lf 3490073)) (node (lf 30238650327047) (lf 12416622741) (lf 1794139) (lf 3490145)) (node (lf 8043618171440365453450) (lf 103366643826842) (lf 123710025212113) (lf 1277980)) (node (lf 123705863954585) (lf 15638077641) (lf 13724936103172250435636) (lf 123705863954585))) (node (node (lf 10671497359) (lf 11879669927) (lf 1540279456911474758) (lf 3162407)) (node (lf 118209782145159) (lf 1107986675685277862) (lf 990912328639266970) (lf 3539315)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 16577749159) (lf 117659958689846)) (node (lf 8265006124671490523280) (lf 5436448781) (lf 2040055) (lf 8265006124671490523280))))) (node (node (node (node (lf 1204363) (lf 1482925) (lf 13758980237) (lf 16577880247)) (node (lf 88520417992841) (lf 11812552846) (lf 119311441748167) (lf 3178801)) (node (lf 31338296188951) (lf 35737953558581) (lf 68725987057755) (lf 3424633)) (node (lf 10551681742394114621454) (lf 139101174472885) (lf 135255098441894) (lf 136351656640566))) (node (node (lf 13355835527) (lf 3825606697) (lf 6510223433) (lf 1121531562716496056)) (node (lf 5570453523) (lf 63225878470707) (lf 66526963769431) (lf 3408193)) (node (lf 50029859676187) (lf 106115288719513) (lf 139103053766861) (lf 105562780467216)) (node (lf 1318945) (lf 106115557171377) (lf 15168258218) (lf 138551351017536))) (node (node (lf 1812062219) (lf 12550774955) (lf 120410819158163) (lf 3162371)) (node (lf 99516339658901) (lf 1482805) (lf 123709622493337) (lf 3539287)) (node (lf 120409073885339) (lf 9150449853405433495704) (lf 14967070935) (lf 1245208)) (node (lf 53330676293661) (lf 118210990497927) (lf 134706483585203) (lf 2064508))) (node (node (lf 918828891648401546) (lf 7315234829) (lf 14832804051) (lf 3359007)) (node (lf 118207768879251) (lf 9002857885867424759956) (lf 122610379350227) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 123709890961617) (lf 102265185058846)) (node (lf 106113677893785) (lf 1663051) (lf 139104664576181) (lf 106113677893785)))) (node (node (node (lf 2617319431) (lf 12282306727) (lf 15906611405) (lf 2039929)) (node (lf 6493974569610265067656) (lf 35737416605713) (lf 119311441649815) (lf 3359031)) (node (lf 84628054252200188107210760) (lf 66524816023607) (lf 68725987057749) (lf 3187075)) (node (lf 1288046537603203086) (lf 139100905971869) (lf 16712016041) (lf 119859250413626))) (node (node (lf 84122371432583) (lf 11879653543) (lf 123159329734856) (lf 1711436585662906428)) (node (lf 14161191059) (lf 133602945179827) (lf 66526963769417) (lf 3547567)) (node (lf 32437673615379) (lf 136901614297241) (lf 123709890928797) (lf 1179664)) (node (lf 53328528793629) (lf 106115489988768) (lf 15906480301) (lf 136353804124246))) (node (node (lf 9597722763) (lf 12550774955) (lf 133605361344659) (lf 3326211)) (node (lf 1237015) (lf 7852204085) (lf 136904298930329) (lf 3490139)) (node (lf 120407194820747) (lf 1414163272303001626) (lf 1843297) (lf 86871887822876)) (node (lf 53330676293649) (lf 5973352521) (lf 1108019665060905138) (lf 53330676293649))) (node (node (lf 2080514063) (lf 15906218155) (lf 16443449557) (lf 3522847)) (node (lf 100615582834823) (lf 1396146674501730326) (lf 121510733373595) (lf 3244397)) (node (lf 121506572230805) (lf 68723839311925) (lf 1013431976446263456) (lf 123155906297886)) (node (lf 123708011454621) (lf 13758980235) (lf 136905641074869) (lf 123708011454621)))) (node (node (node (lf 2617434119) (lf 11342766215) (lf 663623) (lf 1693419988130136120)) (node (lf 7674638256168252833928) (lf 11879686289) (lf 9076798002144061571270) (lf 3522871)) (node (lf 6789122479188201341064) (lf 66524816023605) (lf 68725987057693) (lf 3416479)) (node (lf 122606218076311) (lf 9298010295745849426076) (lf 15906660555) (lf 136351925076026))) (node (node (lf 92919001391241) (lf 12416589993) (lf 63227757764691) (lf 139104127525053)) (node (lf 12013756563) (lf 102816619585683) (lf 119311441764505) (lf 3293509)) (node (lf 87421711769747) (lf 106115288604825) (lf 139103053717661) (lf 85772107743256)) (node (lf 35736342749201) (lf 1745097) (lf 64329148424243) (lf 136354072559706))) (node (node (lf 11476787339) (lf 12550758539) (lf 1089990970819895442) (lf 3547567)) (node (lf 47832447000599) (lf 12148170901) (lf 9150593986187843240088) (lf 3375457)) (node (lf 8043492070650799079562) (lf 102816351084699) (lf 1585320401323032608) (lf 117658213859356)) (node (lf 123705863954589) (lf 15638012103) (lf 68727597867123) (lf 123705863954589))) (node (node (lf 9731956875) (lf 12684992653) (lf 16443416725) (lf 3260709)) (node (lf 118209782145171) (lf 101717107859607) (lf 999920078253867210) (lf 3391859)) (node (lf 121508719730837) (lf 106115557187741) (lf 1990883) (lf 138549069316126)) (node (lf 123708011454609) (lf 6241755211) (lf 1135041812513849524) (lf 123708011454609)))) (node (node (node (lf 11208302727) (lf 12282290311) (lf 614415) (lf 136904835801273)) (node (lf 5570207763) (lf 106114751766673) (lf 1777753) (lf 3506491)) (node (lf 7969822190145161576584) (lf 106115288719541) (lf 139103322218715) (lf 85771570872336)) (node (lf 999887088878043286) (lf 1441187618913452064) (lf 15839543498) (lf 123158187999296))) (node (node (lf 900812294115631238) (lf 15637881001) (lf 12470512453668838203410) (lf 139104060407996)) (node (lf 10182981059645284720658) (lf 837769598330101906) (lf 136903762043081) (lf 3359063)) (node (lf 102814874558611) (lf 7084382990303170461848) (lf 9298154428528259072156) (lf 105563317338136)) (node (lf 35736342732825) (lf 5839069255) (lf 1666395090623021106) (lf 136354475212896))) (node (node (lf 13624500363) (lf 7315234859) (lf 7852466261) (lf 3522841)) (node (lf 47832447049751) (lf 16443187381) (lf 1558296054712647754) (lf 3514795)) (node (lf 8043618172539877081226) (lf 103366643761306) (lf 123710025212065) (lf 133051376877596)) (node (lf 106113677910161) (lf 14027399305) (lf 139104933028083) (lf 106113677910161))) (node (node (lf 10671480971) (lf 11879669903) (lf 1540279456911474710) (lf 3211559)) (node (lf 7895918115861830975622) (lf 1107986675685277846) (lf 999919527894007962) (lf 3277173)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 135255501324486) (lf 119858981978166)) (node (lf 434217) (lf 7315496973) (lf 16712130775) (lf 434217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x199a3e6c3db0775 0x1f4635287cf8e36 0x12c43a347d38312 0x6223eac7c50f76) (w 0x195c35647d7826a 0xe8c32a86aa8d5b 0x1c2438347d98cda 0x15fa3eec6a90fb7)) (q (w 0x13041dd47df8aee 0x1f8638486da8983 0x185c2ac87078e0e 0x1f960dd85588fc7) (w 0x6343f3c7cf0dad 0x1fae38d87048fd3 0x1a623f6c71b0dad 0x8c417f46998e36))) (q (q (w 0x1fac34747ef8606 0x1fc618282fe8fd7 0x1f323f9c2350b29 0x195438547f58802) (w 0x19be32b866e8e17 0xc023fbc2530515 0x1d723fcc0ef0432 0x1d723fdc7b30a12)) (q (w 0xda43ac47fd86d2 0x39417f47ff873e 0x200e09a818a9003 0x20160dd81b70e59) (w 0x68a403c2bd0011 0x1c3c345480983c2 0x1a2e10082a90ce2 0xe72405c30f05d5)))) (q (q (q (w 0xb7c2fc480d86d6 0x204600f8040901f 0x204e14380590b45 0x20560da80d30319) (w 0x18ea40bc2d3057d 0x1a9240cc26b04de 0x20761a6881b8d32 0x207e0dd836b073e)) (q (w 0x20862a281e30345 0x1e743cf851f0f4d 0x15b423287f49047 0x150427d84f90ad6) (w 0x1b4c38186b2904b 0x86c2c046b38766 0x209e26186268da7 0x632414c5df0b9d))) (q (q (w 0x822415c3a10fa2 0x13342b7482d8662 0x1c5438b86d8905f 0x20ce30486449063) (w 0x1b7241ac6590e25 0x20de35586dd8dbe 0x194c34948398aae 0x199e41a86668ca7)) (q (w 0x1a9a349c7e70aad 0x1b2241dc7150e2e 0x20f636b86c98e36 0x1a6a41fc6550d3d) (w 0x2106334869b8e2e 0x1c4a41fc83f0d9d 0x20e41d048438d92 0x196c37986769073))))) (q (q (q (q (w 0xe5a05fc0bf0402 0x196e1d683b104e2 0xecc33bc6510d71 0x14b41dd48458cf6) (w 0x9d41d748478a62 0x212e1c5863f1093 0x1302426c3371059 0x86c14244c1896e)) (q (w 0x56c0038158909f 0x56e38d868e82b3 0x185a385c70b0c2d 0x56c35248518fba) (w 0xbfa42ac2ef10a7 0x195434a48578c1a 0x216e33682ef10b3 0x19ac42ec7090d85))) (q (q (w 0x1afa430c48110bf 0x218e38286bf8e36 0xbc2432c6530cd5 0xa9c433c66d10b2) (w 0x21ae058810290d3 0xa1a385c70b0d89 0xa541d7486d8492 0xc0a438c38b10df)) (q (w 0x149c1dd48738436 0x1df4253878690eb 0x1afc36b48778f02 0x1c5638b871490f3) (w 0x82232ac6550cd9 0x21ee1b9866d8532 0xeca43ec2950411 0xcdc104487f8d62)))) (q (q (q (w 0x220e1c583ae9103 0x194610086510cf5 0xa2a303c6070c89 0x2dc179800900aa) (w 0x19ee123835f06b6 0x682442c0b509f1 0x38c0cf488780fe 0x1892445c1491113)) (q (w 0x150c322488d8bbe 0x21f614c887c911f 0x22461ae805b06b5 0x22449c8370741) (w 0x225e0a688958292 0x69244cc2530509 0x22760a6889b80fe 0x1a4244fc2530b45))) (q (q (w 0x15dc2d048a18d36 0x1aee38d86ba9147 0x1b04452c7170d95 0x22a621c84e0914f) (w 0x22ae2fd85df0c41 0x220e104887d1105 0xb8423a81770199 0x22b616a82fc82ef)) (q (w 0x5da457c8610319 0x22b443e41778152 0x86c2c248ad8436 0x22ce10d828a9163) (w 0x22d61b583690ec5 0x22de3af83690f29 0x33245cc7d90319 0x5be055847502de)))))) (q (q (q (q (q (w 0x126245dc2d70199 0x1ec2221c4b70886 0x22f63ad87c10a1a 0x22fe13582790b45) (w 0xd0a460c40b0b65 0xd121a1c347040a 0x1be21a3c203040e 0x1c2634e86f98e12)) (q (w 0x67a38dc71b0de9 0x81c1a048c383a2 0x20ec1cf48c58406 0x232641d862e918f) (w 0x1bdc465c7170d21 0x233e152835a919b 0x20d631788350de9 0x1f0a1cbc2db072d))) (q (q (w 0xd72468c7ad0c0a 0xd3a469c2d305b6 0x191a46ac39f1036 0x433888d78e1e) (w 0x175c3ba48d98402 0x1bde38b86f691b7 0x1eba46ec3e3007d 0x1dda46fc5fd0c12)) (q (w 0xa9417d48db91b6 0x1924323800085f7 0x19260a580088c8f 0x1fae17787eb0c31) (w 0x2386186830f0e95 0x1a82471c15109f1 0x1a6438946578cae 0xa9c1b087908d43)))) (q (q (q (w 0x1742d348e5854a 0x1642d348e780b6 0x90c14548e980ae 0x94c14348eb8416) (w 0x17541b1863c91db 0x228645082ea91df 0x21d2478c30f0ed1 0x11bc2fa45238a46)) (q (w 0x23ce0a984f890eb 0x23d631f82e30c71 0x23de1358271050d 0xd3a47cc22f050d) (w 0x11a422a48fb854e 0x23fe239863e91fb 0x1862480c1e3033d 0xde431e49038b12))) (q (q (w 0x241e18987a4920b 0x1d52484c51d0775 0x11b41dd490b86da 0x243e10382a2921b) (w 0x244625984b90775 0x1b2a489c4cb0775 0x80c1a448cb9196 0x196437a85b88693)) (q (w 0x189c16f85f68cb3 0x146c48446f58c42 0x245625686168a37 0x189a41ac8350b79) (w 0x95414549178476 0x230413c88489233 0xec416d83ae9093 0x446b86b09237))))) (q (q (q (q (w 0xb8c2fc46b18766 0xddc29f48d78c6a 0x119c2b5453f86f2 0x8dc1a2491d8932) (w 0x68248fc3af075a 0x10242b5407580ea 0xed41dc84d90ade 0x68405888209243)) (q (w 0x24961ba835e9247 0xeb2422c8450401 0x15aa493c3b104e2 0x18e2494c56d07b6) (w 0x195c1a7492b88de 0xee01d83ba925b 0x1552497c3d50795 0xfb427d48939126))) (q (q (w 0x11cc2e545278a4e 0x22362fd888c9263 0x24ce2a281dd1115 0x189249ac51f0c79) (w 0x13e249bc621047e 0x62249cc4ff0806 0xab417f493b81aa 0x24fe38b8668927b)) (q (w 0x6dc1a788410315 0x10ac2b6494186d6 0x232c176494383ee 0x232e21c82a709c2) (w 0x25161f483eb0d61 0x251e1ee83d30b09 0x24ec4a4c84106a1 0x12ec24c494b824a)))) (q (q (q (w 0xbb4432818c929b 0x25461b8839e929f 0x10c2428c851073d 0xedc2b4856b03da) (w 0x175430949538772 0xf6402049558b12 0x21e42ac49578042 0x24fc36549598902)) (q (w 0x4d427187d70d97 0x256e2fe8622927f 0x257626684c70775 0x822489c4c51225) (w 0x87410980090492 0xb64171835a92bf 0x258e3f3855892c3 0x1bc21489658316))) (q (q (w 0x25a6092818892cf 0x25ae38e81ab0e6d 0x155247cc8f90515 0x68a4b6c4e1107a) (w 0x4f40d0496f83b2 0x25ce0ec819c92e3 0xbb442cc8590d89 0x219643282ec92eb)) (q (w 0x1f842aa49778312 0x217c0c646c38d86 0x258c0c447e188fe 0x2186430818892c7) (w 0x109c2ac497981be 0x25f61c683ac92f7 0xeca4bfc32b0601 0x1fb434746b98d72))))))) (q (q (q (q (q (q (w 0x1fb641d86308d1f 0x15ba362c6df0d89 0x1abc34b483b83e6 0x26061b6834e8d2f) (w 0xeb24c1c1dd033d 0x1a5c178498583ea 0x155c3f3818a930f 0x262e19686269313)) (q (w 0x6224c6c4bb0ad1 0x8dc180498f81be 0x264e42e847e9323 0xc0a4cac3e70b4d) (w 0x189a4cbc5870056 0x26662c785810462 0x266e2f182af0b99 0xb62c0802d0795))) (q (q (w 0x1fcc2c3499d8afe 0x177c31c47f38afe 0xfb428e84f6933f 0x178c15785ce9343) (w 0x269609a84e29347 0x269e24088790aa5 0x17e235bc6b70765 0x26a62e585d305b2)) (q (w 0x19de1d986770d05 0x1b3a341c7070c25 0x37c17646cf8dbe 0x167c02f83f29357) (w 0x1f741cf405f8b42 0x26b61b183aa8fbb 0x26be2b6846d0add 0x19124d8c8470c71)))) (q (q (q (w 0x1540d149b38c06 0x1bc0c549b5833e 0xbfc01482fc936f 0x26ee19486249373) (w 0x22ea119c2331021 0x182c4584811815a 0x22ee23988d69163 0x110a46bc5431319)) (q (w 0x1fc48c444381ce 0x26662fe8998931b 0x254a1d3c3a71159 0x193400048ad8a5e) (w 0x193e32780008c9b 0x802000c64b0001 0x19cc100464b8ce2 0x19ce33a82008ce3))) (q (q (w 0xeca100c6790401 0x1c5c33043b38d6a 0x197636f865c8cc3 0x197a331c6df0cc5) (w 0x1abc332465f8d5e 0x19d638786e28ccb 0x233cc70f0cf9 0x1c4433840018e22)) (q (w 0x19ce38186728ce3 0x19321d9c6f30765 0x1b5435b464d8daa 0x1a36351868c8cfb) (w 0xe9a327c6a30c9d 0x6a44a543a78c16 0x1abe0dc89668d47 0xe7a35ac12d1301))))) (q (q (q (q (w 0x1b2c0c546b786d2 0x185c431847e8dab 0x1b8e037818c8dbf 0x24c2379c127131d) (w 0x11a42e9470388ce 0x3cc00444698b9a 0xe241d7470f81f2 0x199e33386308e23)) (q (w 0x114a38bc0b508a5 0xb8406549318176 0x67c0bd817f0152 0x254e32786e69297) (w 0x14cc21581ed0ad9 0xa9421985ce92cf 0x26f6002815c9303 0xbf24dfc1271275))) (q (q (w 0x1fc24e0c6230af2 0x12b44c947f1854a 0xc144d649938cd6 0x270e42184e0935b) (w 0x138236fc0d70dbd 0x270c31749c58d96 0x61a4e1c36d025a 0xa9c4bb418790be)) (q (w 0x169c13785b2938f 0x264e06a89929393 0x224e5c0d708fd 0xc4c36f49cd804a) (w 0x273e1df89448dbf 0x12b406a81b10fc1 0x274e06a847e93a3 0x1c141cf88ef0c2d)))) (q (q (q (w 0x275636386bf0d5a 0x1bc24ebc60b0c89 0x162a4ecc5a90cfa 0x15d2374c6710dd2) (w 0x1434464495392a6 0x10c42b448c992a2 0x1e603c81a293b7 0x270a4eec1b11275)) (q (w 0x143427049c38a1a 0xb8c2fa49df824e 0x278e37c86cc93c3 0x18fa4f2c0270939) (w 0x154a4f0c63913c2 0x1b6423e89e7882e 0x1b6636688a510ba 0x10742a9887908f9))) (q (q (w 0x10e436c84df082a 0x152c07684988db3 0x14dc29c83ba93d3 0x25fe10a897e93d7) (w 0x24ae4f0846d1255 0x126c24b80b508ad 0x1bbe37785a893db 0x26a24f7c3c50afd)) (q (w 0x167a4d4c6030aee 0x11042e549f18aee 0x17324f9c6050bca 0x151c32249f58bce) (w 0x8224fcc60913ef 0x20c42aa49fb870a 0x16024fec62f1063 0x172a4ffc58707ae)))))) (q (q (q (q (q (w 0x100c02f4a018c66 0x126a501c57713e2 0xb0a502c6090792 0xd841af8a0785aa) (w 0x95c0a1835e9413 0x13ec05c84549417 0x14741f689a1141b 0x1f7a28ec5410772)) (q (w 0x5dc09047df8c06 0xd7a0bbc3ad023e 0x27b24d0c375049e 0x283e1db8609078a) (w 0x284633488a513bd 0x47c09080a90199 0x28562fe86449427 0xeea50bc5490c89))) (q (q (w 0x912292c5290a4a 0xb12122c6730d0a 0x1a16181830105a6 0xc141d14a19843e) (w 0x12fc25a83ba9437 0x17f42c689ee896b 0x15fc1ea899c93df 0x134426483ba943b)) (q (w 0x288619d83b0943f 0x1f3623684090f99 0x18fa506ca0d09ed 0xeea511c5ad117e) (w 0xdac1cf4a258b56 0x28a61b583a0944f 0x28ae2d683810c7d 0x28b62f6837d0c79)))) (q (q (q (w 0xd6c1af80b70585 0xedc1ee86f4945f 0x28ce2ff86449463 0x17da51ac2b70605) (w 0xe4431f4a3785c6 0x163c4c54a398b5a 0xac497498b8bfa 0x231e463862e9477)) (q (w 0x173251ec0d30311 0xeaa498c5cb1262 0x15dc4f74a3f86ea 0xa4c338868893df) (w 0x16fc16485dc8d13 0x16b431d4a418b72 0x272e25489ca9487 0xfa522c0b306b9))) (q (q (w 0x16ac4f04a478472 0x15cc32c4a498776 0x292e2eb862e8cb3 0x14f2383c7070aa9) (w 0x16dc1764a4d876e 0x294606f818c949f 0x172a529c3290759 0xee42694a558bc2)) (q (w 0x37c3eb44d3876a 0x203c17183ac94af 0xaf41b0480f8bf2 0x29662538558857b) (w 0x115a52dc44709f1 0x1a0c2ac4a5d88ca 0x297e36286fa8d07 0x163c530c33d0c4d))))) (q (q (q (q (w 0x10e423f4a638bfa 0x11f621c847c94cb 0x1f82428c5d710a1 0x67a533c0d50872) (w 0x20fc1a84a6981e6 0x29264238a4894d7 0x18f2536c5ed0c49 0x132c4234a6f8bda)) (q (w 0x18e2538c56f0ada 0x1bc5334a738b56 0x29de069894e94eb 0x232a53cc5e70c79) (w 0xce43134a7b81ae 0xeb42398a3694fb 0x11bc2fb4a7f8c4a 0x2a0e30086449503))) (q (q (w 0x2a1628b81c513f9 0x2a1e1f0823b0b29 0x189a544c12d09c1 0x15dc3f94a8b8c02) (w 0x2a3e128835e951b 0x1184166809f017d 0x138411382630212 0xe7c1d0816902ce)) (q (w 0x1b5c35686650d92 0x2204fc3690dc2 0xc743c340bf826e 0x98e12983608213) (w 0xa22166c5770b4d 0x10d44e74461853a 0x10a42ab443b8876 0x2fe09c80be8ccb)))) (q (q (q (w 0xd823f6c7ed1451 0x4c432749cf84ae 0xb3c3174a91825e 0xeea167c36f073e) (w 0xe7a1b7c5330a5e 0x13fa549c365062a 0xb541b0415182a2 0x1bc3f44a9586be)) (q (w 0x25b23f4c55901aa 0x141c36c4a978a12 0x2a6620e84de8db3 0x2a6e35f86c908fa) (w 0x2a7623784650b95 0x1aba54fc07b0511 0x94c1af4aa1826a 0x2a962bb8a9c9547))) (q (q (w 0x2a92553c2d50c79 0x141c2a94aa58c06 0x242623689089553 0x1602457c0d5115d) (w 0x119438b4aab8426 0x155441e84de8e2f 0x168420283f2907b 0xedc26d4aad8b4e)) (q (w 0xcdc1d844d789ae 0xcc41d644db8542 0x1c42558c385155f 0xe141d64711853e) (w 0x24c11c89569567 0xe244fd49578122 0x5fc0558182956b 0x9c413a863e956f)))))))) (q (q (q (q (q (q (q (w 0x27c42bb89c89573 0x2aee0ef83b09393 0xd6a55ec2130509 0x19a55fc35f016e) (w 0x2b060bd817d04ee 0x1d3a561c1270315 0x148c27c4ac5838a 0x162410587ea958f)) (q (w 0x13e23f5c57f0b0e 0xe62564c3bb08da 0x2b361388acb85aa 0x126a42ac8550745) (w 0x2cc0044a5d94ba 0x172c16c82be959f 0x9445044ad18ba6 0x2b2649c8ac895a7))) (q (q (w 0x215256ac21b0601 0x7343a14855861a 0xda40e183a095af 0x2286450834e95b3) (w 0x161256dc0f5033d 0xa9c2de4add87c2 0x2b8615382ea95bf 0x161a51bc635146d)) (q (w 0x2b22571c025004e 0x2b2624e8499078a 0x2b9600180070201 0xc0417e80f9159d) (w 0x2ba6233845495cf 0xafa2d8c5b10c7d 0x100c16a85a506aa 0x16962d586390c76)))) (q (q (q (w 0x18f2575c4f10c89 0x169c1aa864509ce 0x24c4311881715d6 0x16941dd84b507c2) (w 0x177c2e685cb0176 0x18ea2d2c5fb153a 0xb4c10485ad0702 0x16943128937102e)) (q (w 0x177c2e685cb0176 0x10142d345a58bf6 0x37c23f44058b42 0x1da40dc872695db) (w 0x4943ae4aef8f3e 0x1552578c7930ee2 0x217c4c74af38a2e 0x2bc43d6877115da))) (q (q (w 0x8408b81a70f06 0x2410e85870056 0xacc16b818104aa 0x163c26a820905aa) (w 0x104c2d783b50c3e 0x27c44e485a7143a 0x13cc27385410a92 0x26cc242893109e2)) (q (w 0x172c05d84330b4a 0x17ec54e849f0b9a 0xd7c02e83f28043 0x168413c85a7090b) (w 0x93c20283bb088a 0x205c49b82d30412 0x842e680bb0c4a 0x253a222c5fb0b96))))) (q (q (q (q (w 0x2bac498461f81be 0x11242424a9d8b96 0x9e422283b7153a 0x93c20285a70b42) (w 0x18941698209102e 0x172c05d8021126e 0x68a010c5fb0b9a 0x112607484458102)) (q (w 0x1bea242c14b1111 0x1540414a9d8dba 0xa1402a89cc95d7 0x5341af49cd850e) (w 0xd7c55f89cc95eb 0x17d257cc24715ef 0x2257dc63b08e6 0x185a57ec07f0102))) (q (q (w 0xbcc1a047078e0e 0xf2a57fc23105a6 0x15dc2c34b0193fe 0x2c162bb85809607) (w 0xa12583c2db06b5 0x28aa584c2370462 0x2bee1c085ad15f6 0x28ba585c3bd0b0d)) (q (w 0x119c2294b0d8702 0x23fe47f85f4961f 0x1682588c24b0515 0x2c561258b138b5a) (w 0x2c5e12388f706bd 0x17ca583c2d3160d 0x14243b145f391fe 0x12c43a148ff8a0e)))) (q (q (q (w 0x14243a94b198f6e 0x18143224b1b8f22 0x2b6e09b8ada963b 0xc0a58fc0810349) (w 0x1ee2590c60d0432 0x23fe47f87590a2e 0x18ea591c4290e65 0x1b0c5324b258bbe)) (q (w 0x25420680688d87 0xdcc1d64b27811e 0x2cae1298b069653 0x45a269c4d30235) (w 0x10440334b2d8472 0x2ab2208c17902fa 0x94c2d34b2f84a6 0x2cce206856c9663))) (q (q (w 0x2c2245ec8ff1179 0xce41d848ff84a6 0xdcc59583ac966b 0x8461088a9e966f) (w 0xeea59cc0770011 0xa2259dc42b085a 0x82259ec0230052 0x2cf45674b3f84de)) (q (w 0x190c18082fd1683 0x211c291853c9687 0x2d1623989eb0812 0x2be613c827515f1) (w 0x2d1e1f8814509f5 0xb8c4b0805b06b9 0x9d41424b4985b2 0xe408c426f84de)))))) (q (q (q (q (q (w 0x18ec5a2863e9697 0x17b41be863a968b 0x2d3e0a384f8969b 0x16525a8c38f0c79) (w 0xf543ef4b5387c2 0x84c1044b5587c2 0x2d662c7858096af 0x822564c5471591)) (q (w 0x142294b5b8496 0xfc40044b5d8796 0x1b7e25686de96bf 0x16344ff82f30c4d) (w 0x2d8e10e800896c3 0xbf25b2c58d0775 0x12b439d4b678652 0x10e45444b698f0e))) (q (q (w 0x2db61ee859496d7 0x2dbe25384ad0e89 0x2dbc3a584a90f7d 0x1eac258874096df) (w 0xa6419283b096e3 0xedc1dc843096e7 0x2dbc5b887ae96eb 0x2dc616c82fc96df)) (q (w 0x2dde14a838b0755 0xb125bcc0570509 0x2dee18082fd0166 0xa22409c2551025) (w 0x104c0334b7996f2 0x5f40c1863f00a2 0x2dfe199820896fb 0x297c2df4b818672)))) (q (q (q (w 0xa2252fc43914ca 0x174a5c1c23b046a 0x6a451e4b858bf6 0x2e2619d8984970f) (w 0x201439081cf0edd 0x2e2e0298068900b 0x2e3614f82a10411 0x15ba5c7c5211049)) (q (w 0x7401f4b919222 0x2e4e0638120803b 0x20e61b481c71071 0x1c5a25cc4b91211) (w 0x11cc51b44898912 0x1c5e4028aee88e7 0x136a402c1e71561 0x18044d144db83e2))) (q (q (w 0x25c62a489709213 0x12124d1c6011375 0x3f459044858a92 0x26fe0d489be9377) (w 0x2a3251bc20715f5 0x1c5694a8d8c06 0x27e096809e9563 0x1d8e3e081af0ec5)) (q (w 0x2b4e23485f90b99 0x231a4f2c02313c9 0x175c3854aef86e2 0x1514491470b88fa) (w 0x31409b84109247 0xb2062c007070a 0xb63ef86030aee 0xeaa208c0031379))))) (q (q (q (q (w 0xe1c1d549bd868e 0x10a439a4afb863e 0x2e56214871e9643 0xbfa5cbc40107e5) (w 0xaec1814b9985aa 0x7043aa4b9b81e6 0x2e7e02d89cc973b 0x2e862c089ff0b29)) (q (w 0x682480c5451201 0x2e9603f8ba38272 0x1fc143805b0339 0xee423389da974f) (w 0x3ac0cf49db876e 0x25f60ea897c9753 0x2022559c1d51565 0x182c56a480980fa))) (q (q (w 0x2eae1b68a4a95ab 0x2eb62d084050b65 0x2ebe2808b6b1045 0x1eaa580cb010b0d) (w 0x1eae3de87b114ca 0xa123dec0b102ad 0x210c3174bb18496 0x104c034484393be)) (q (w 0xdd41b982089767 0x215e0788856976b 0x8225dbc5331221 0x175c3e14bb98556) (w 0xa641d54bbb8f8e 0xd7c02e8156977b 0x94c57b4bbf957e 0x2f0e03d828a9783)))) (q (q (q (w 0x18ea15cc2b906b5 0xf544864bc58be6 0x299224ec499093a 0xe041044bc7895a) (w 0x189a5e5c2db1793 0xa2a5e6c3dd07b6 0x2c417f4bcf8432 0x2f4e47487f697a3)) (q (w 0x2f565d682750b41 0x182c5ebc21b05f9 0x2f6e14c8abc97b3 0x27da5eec1531399) (w 0x2a0431349f78c0a 0xce42fe858f12b6 0x15ac11c817697bf 0x2f6a5f0c1f50762))) (q (q (w 0x7d41d84be384a6 0xa9c1764be5866e 0x2c1c584820897cf 0xc8c196820897d3) (w 0x25fe321897e97d7 0x8225f6c247157d 0xab417e4bef864a 0x2fce092875897e3)) (q (w 0x188a5fac6f90cd5 0x2fca5fbc5fb0bbe 0xde41ad4bf3826a 0x82c121828497f3) (w 0x37c069874097f7 0x7140e0871c8e83 0x28f609a8a3c97fb 0x2ffe09681350e9d))))))) (q (q (q (q (q (q (w 0x1e32600c1270ea5 0x1e3639e876701aa 0x1d0439d80d50ef9 0x6c40da872c8efb) (w 0x301625885529807 0xbba603c3870759 0x77c1d74c0981be 0x27d615989f49817)) (q (w 0xa12589c24f1625 0x8c0cf4c0d84e2 0xc340d9839e981f 0x104e20985b29823) (w 0x2f5a53ec58f14f9 0x19429d4bd78c86 0x2b7a609c17d02f2 0x1a343804adf8872))) (q (q (w 0xaa616482a90bb6 0xeba164c007057d 0x143442145db853a 0xa7c1d7468d86e2) (w 0x20be0ee882e9087 0x138a1a4c2070691 0x86c1374a6b94d6 0x9ec13a8092982b)) (q (w 0x15140f181a0982f 0x16a637885a89833 0x22287c50f0cf9 0xfc42d3467d8272) (w 0x25ee257897a8de3 0x2dea287c5130a1d 0x88c1064c1b8b6a 0x15fc1e9899c983b)))) (q (q (q (w 0x5e00b820c983f 0x30862c08b831741 0xc2618883090ca1 0xeea611c13f0011) (w 0x4dc4444c2593fe 0x309e03e81a09113 0xa1a614c6790419 0x2b8c1e54c2b84aa)) (q (w 0x1d2616c9ff0b0e 0x133c31240758272 0x30c61ef83ba985f 0x2d662bb821316b1) (w 0x2cea339c6730ddd 0x14be2b7856b0a5e 0x672377c96712ba 0x114a619c0e3026e))) (q (q (w 0xbc261ac5d308d2 0xe244404c378416 0x79c40283af0762 0x30e628782009103) (w 0x21f261dc4150aad 0x22064408c3d900a 0x2aca61fc841031d 0x3743234c418666)) (q (w 0x441e786b081bb 0xff402284630136 0x6242aa85570c5e 0x1c4c0b481670316) (w 0x1a6433186550dba 0x49428b834f0d3e 0x102c4ae404586da 0x59e2848a888137))))) (q (q (q (q (w 0xd321e7c45d0bb9 0x150427c43fd97f6 0x177649686e088c7 0x2cea331cb3b0ae1) (w 0x1ac62b5856d098e 0x18f21fec3fd15c1 0x1a6447d4c438bbe 0xcc44c24c458d4a)) (q (w 0x1b8433789b68663 0xe2c10449858aae 0x37606c80dc988f 0x16fa624c3330759) (w 0x1c042ba85bb079e 0x192c3288675079f 0x16962bb85a48e03 0xafa623c387188d))) (q (q (w 0x1b9c1e742bf8176 0x15dc2f28c24879f 0x1df43b545e58c06 0x15ac04d892a984b) (w 0x15aa04dc51f0ada 0xcec617492b908e 0x31362bb8b009897 0x168a4cdc6011335)) (q (w 0x2d02627c26904ea 0x86c56a82fd16f2 0xb7c16d863a9683 0x2d0e5bc8b4298a3) (w 0x1792629c0390239 0xb6c17e45e58b56 0x83c5bd4c5585aa 0x1ac60f986b098af)))) (q (q (q (w 0xe7a62cc059189d 0x9c41cc4c5b861e 0x317e21c85bc98bb 0x1202630c6430ff1) (w 0x1afc5288c638842 0x319637086d70cde 0xe8a633c45509f9 0x21944c74c698522)) (q (w 0x141c3174c6b81be 0x16be2d785a298db 0x1562637c4391389 0x94c5e14c718836) (w 0x171c2e480209787 0x1d3c2a487588b8f 0x129421389588b93 0x194c61b4c73877e))) (q (q (w 0x10a43974c378cd6 0x1554253873298eb 0x2e5452c46658cca 0x2c8452c4b958ec2) (w 0x19945ca85170f96 0x2e561f2803e8ccb 0x249651f82691249 0x161251fcb490411)) (q (w 0xf8426a4b498b1e 0x11b6312862308da 0x91c63bc297050d 0x2384084873a98f3) (w 0x2384483873e8213 0x1df406b873891c3 0x83c144490788f6 0x26441444c7b8536)))))) (q (q (q (q (q (w 0x26e24c8c643041e 0xcd431249b98c86 0x31fe3218c7d8bda 0x822640c5df1261) (w 0x2942641c32b0642 0xfc42d14c8590be 0x2ac23b80cc990f 0x322e23b88109913)) (q (w 0x32363ae83710f8d 0x1eca647c05502ad 0x1ae2648c75d024e 0x144632785150a22) (w 0xd7a28ac9870d8d 0x50c6114987849a 0x324e031817e9847 0x3256001800502ad))) (q (q (w 0x2f224c3c37f130d 0xb641044bc986fa 0xc002815e992f 0x326e032817a9933) (w 0x324a64ec5eb0c49 0x2dc4004c938722 0x3240bd48018c86 0x32860638116993f)) (q (w 0x16c61c885390b61 0x215e19082af10ad 0x168a651c5731615 0x93c2d68ca587e6) (w 0x1602653c5470b62 0x32a6321823f0462 0x1c7a616c6431859 0x1862655c1c7039e)))) (q (q (q (w 0x822656c30f094e 0x5ea657c37f06f6 0x32408d47cd8f9a 0x10e42df44c98992) (w 0x9dc0bd4cb1854e 0x2ec40b4277872a 0x205e32185cb0b9a 0x190c2e582bf0b99)) (q (w 0x32ce13c85a0857f 0x2c2a546c3b51519 0x13a431f4b0b8416 0x32de0d78754996b) (w 0x1d4a65cc2690411 0x6e438f4cbb835e 0xb8c2e64cbd835e 0x1dda65fc64305aa))) (q (q (w 0xdcc55747638ec6 0x2abe1c38aae9983 0x2b1665e8ac50e41 0xeba65ec1af12d1) (w 0x6ac3ad4cc383ce 0xd744488156998b 0x1d1c0e687a082af 0x6ec0da873e9123)) (q (w 0x6ec0e68738998f 0x6d40d787369993 0x1ce40e0874e9997 0x12c438e4ccb9996) (w 0x15542ab84290e66 0x302e14f8c0a999b 0x2ff439b81cb0e3d 0x1d3425887ca97fb))))) (q (q (q (q (w 0x2dbc2a38b188963 0x141c5904b198a9e 0x1d72667c5590aaa 0x12c2668c7c70a2e) (w 0x822258cccd0a0e 0x12c46674ccd853e 0xa840f58b348963 0x153c3ea8554999f)) (q (w 0x6e40e5873899a7 0x1c840da871c99ab 0x7043ae4cd599aa 0x4ec1af4cd78e8e) (w 0x2dee62a8b7a99b3 0x5e40bf84750195 0x299442f87d68197 0x8143058c5699b7))) (q (q (w 0x1e6409a87b899bb 0x1c460f5871099bf 0x338607b80fd0011 0x17cc521c38b1485) (w 0x1e3a671c38b0b5a 0x123c4974b1b9636 0x2014104448f8056 0x24f6072893c99cb)) (q (w 0x339e4b487d70eb1 0x33a63a384a90f59 0x102675c14b14d1 0x106047809307be) (w 0x104a047c27b1765 0xb94644441384f6 0x2d9e3008b669767 0x241a53ec5fd14f9)))) (q (q (q (w 0x50c4c3490785d2 0x20be2a2882e930f 0x30ca413c5ff104d 0x17f45ac4c3383a2) (w 0x32261038ce296b3 0x31203ac1d300e9 0x8145ef40c5840e 0x2f8619b8be097bf)) (q (w 0x276a4c3c987194d 0x794377446588ca 0x276e3048ac88ddf 0x26a022c1af0089) (w 0x180c2e5409b8a82 0x78c4914ac98aee 0x20262a288089247 0x312369c60b0da5))) (q (q (w 0x182c5a040c583aa 0x28c61ed8a309683 0x1f143d68bbb1229 0xdd46054ca78e8e) (w 0x27940138a5c9817 0x2a5e0968a9694bb 0x338e39281cb0e79 0x25a2603c31f180d)) (q (w 0x26bc26c4ced81aa 0x136649084310ade 0x1db439581b10e85 0x33be0d8871e935f) (w 0x1ce2678c1ab1585 0x6a43ae496b92d6 0x6a44b44cf38ee2 0x33de4ae856e99eb))))))))) (q (q (q (q (q (q (q (q (w 0x33be4b581a919dd 0x61a67cc2791759 0xadc0044187824e 0x182c10d8ba099f7) (w 0x1dc4676875c99fb 0xc7c1d64cff8e8e 0xa5414c8209074e 0x1cb4662876e9a03)) (q (w 0xe245f74cc5958a 0x340448d83af0762 0x1eb467f87929a03 0x340e283855499ff) (w 0x21ba682c91b0411 0x33cc3a3486f8712 0x34260d4875a9a0f 0x2a22685c24b050d))) (q (q (w 0x1a64364834f1302 0x315e1028c569303 0xd3a686c32519b9 0x34461b68d0f824a) (w 0x344e3a481a90ebd 0x10ac59d89111239 0x2eae2868baa923b 0x82268ac3270761)) (q (w 0x6f43904a439486 0x25ae677896b0e9e 0xa741d54ccd999a 0x1eb425387ba99df) (w 0x61c5e34d178f8a 0x346614c83b0830f 0x346e5ff8bf30ed9 0x822421c38b1085)))) (q (q (q (w 0x1dc6154d1d848e 0xa1c13680409a3f 0x331c66487689a43 0x348e0e587269993) (w 0x31b24b7c07d12dd 0xd72418c5071062 0x348c39f4c6d99f6 0x32de65b87689a4b)) (q (w 0x5e2378c2550de1 0x6ec3a74d2783ca 0x13e265bccb7038e 0xe0c6364d298a56) (w 0x46c46e81169a57 0x34b60e88ba891bb 0x10e42aa8a9b0dad 0xc6e18d8c689537))) (q (q (w 0x2452201c40307e5 0x2a3c6364c69863a 0x31b62eb89fc951f 0x2a9a41ac5d71069) (w 0xdb46364aa785b2 0x2dc05c85d298db 0x32961258ca49a5f 0x34c60e781cd0e39)) (q (w 0x1c9a699c7030a75 0x32ae6558755038a 0x1a7c1cf87f1069d 0x8dc68e47f18d56) (w 0x297269ac2890516 0x16ac4d84a5d800a 0x52c52d49b1876a 0x1c2638488fa94b7))))) (q (q (q (q (w 0x1c72612c9071849 0x3ec03c4d378386 0x3b6076896e80f3 0x34e60df81c90e3d) (w 0x1d1a69bcd370e6d 0x231a69dc72f0392 0x1a269ec3710bae 0x24404a8d3f84e6)) (q (w 0x350e0ee856a9a83 0x20826a2c1e30ad5 0xe5a410c9230202 0xd1e1d883af068e) (w 0x3321cbc8e90341 0x248e08c811f05ba 0x1dea69bcd391a6d 0x6b438f4d3991c2))) (q (q (w 0x4d42704d47836e 0x352e3eb86cb1a93 0x33543a28c030edd 0x33561c28c489807) (w 0x35363b681ad0eb1 0x1d5439f81a90ed1 0x35460d987369a9f 0x1faa56bcad70f39)) (q (w 0x18144474d538626 0x304406987d2911f 0xed41db853a9823 0x1d140e4872c8a77) (w 0x103c6994d319a62 0x2612699ca030aee 0x335410449858852 0x3556216856e99ab)))) (q (q (q (w 0x223e302888f1a65 0x245e19c89171669 0x3542699c4db19c9 0xcdc68c4d51835a) (w 0x21bc6abc2091a33 0x10b441d4d59900a 0x1d6c0d6876e9077 0x18ea65bccb70f3e)) (q (w 0x171460a8819181a 0x86c67e82090606 0x181442b80f112fe 0x215e42d81889033) (w 0x216e06080e70231 0x15dc20789f30a79 0x27ce447853d9406 0x2c74606c5430f75))) (q (q (w 0x29361da8a4c9ab7 0x1eca6aec54f13e5 0x334c36b86c91a92 0x124c10482d7023a) (w 0x8d457f83e50866 0x27fc3ef8ac90b9a 0x1dc41e285ad0c66 0x18142808a030aee)) (q (w 0x14e429b83bb0a96 0x223c6ad8b1d1aba 0x205c5c982be8927 0x280c2bb88190c66) (w 0xeec6ad8cc90072 0x1c5c65b85390a6e 0x69c58e85430a96 0x124e447834b0926)))))) (q (q (q (q (q (w 0x205e6988d250f3d 0x27aa29ec5430a79 0x188458e853d0b1a 0x223c30284930bbe) (w 0x14f60fb8d548927 0x206658e854313e5 0x300a57fc6330b9d 0x334c65bc1a70bb6)) (q (w 0x15dc2198a0099a7 0x1b243b88d491406 0x14043dd8cd30dae 0x150c440888f0c0a) (w 0x1ecc447838d0a96 0x280658e84931032 0x176a669cbff069d 0xccc5214d2583d6))) (q (q (w 0x28042ef888d126e 0x124e44786050926 0x27ca3fec7fd0f41 0x27ce58e84930ab6) (w 0x27aa500c1090745 0x124c44789f316aa 0x260609689808927 0x354439c81bf0e9d)) (q (w 0x49c5c349f39a9e 0x1d843ba87871487 0x152c0764d4f8e96 0x2a7e10e8a9e81db) (w 0x2d226a8c37f0411 0x8742c34b498426 0x9440044d558792 0xa341b18af69ab7)))) (q (q (q (w 0x124c3c94d5d873e 0x10b40f0856e8927 0x35862a188329abf 0x358e3a781c30e41) (w 0x1eea6aecd5d0745 0x8226b2c75d038e 0x15dc3ef89f50b22 0x27ac4c38605078a)) (q (w 0x223c2498819163a 0x2bdc159887c8927 0x16461bc825317f2 0x2fe457b82b30cd9) (w 0x358a40cc37904a6 0x1a8435a488f9a8e 0x2edc50749879756 0x1a845254bab86de))) (q (q (w 0x10544c446a1869e 0x106c2ab4989883e 0x1b2433786d70316 0x26264c484e30da2) (w 0xc0c4dd80f70011 0xa9446a40f78c1a 0x86c56a8303060a 0x24011828a91ab)) (q (w 0x2f3a4ddc2b705f2 0x1ac1434bcf8046 0x351e2a28a8297f3 0x1df63be8c250ec9) (w 0x17ec49885e30411 0x217e42f8482984b 0x18926b1c83f1511 0x30026b3c6430ac6))))) (q (q (q (q (w 0x169a600c1890fae 0x29725dfc253177e 0x14845d54a5d8046 0x35a616f833e9757) (w 0x35ae40187d1144d 0x2dc61918b710c49 0x62a6b6c2971761 0x35be0928ad90fa2)) (q (w 0x6026b8c2951761 0x4940c54d7384f6 0x35de11b8c569aeb 0x35e6001800701fd) (w 0x344086809d0311 0x3460b88090813b 0x5be2b5816f0231 0x168a0b8c14d139d))) (q (q (w 0x9e40c14d7b8816 0x2e7a6bec5b30826 0x4e40bd4b9f800e 0x94c47c406180c2) (w 0x36064ae85709aff 0x76c0cf4d8383e6 0x313c1388cb49b0b 0x29943ce4cb58b5a)) (q (w 0xadc05883609b0f 0x362e5e780fe9b13 0x24526c6c60b0b0d 0x218e5e385d710c6) (w 0x8226c7c6030b0d 0x36461288b1711f2 0x24526c9c21b1b19 0x54c2a64d958bae)))) (q (q (q (w 0x282c5df4d978292 0x282e2a08545165e 0x265e321821f132d 0x21741788b0b0905) (w 0x31aa585c6430ca6 0x36661538bbf824a 0x13926cdc8590901 0xb6c31e4d9d8872)) (q (w 0x190c2f686251b3f 0x17b462886249b43 0x1c2456f4da38c86 0x1b2e36584e48e13) (w 0x1e4a6d2cb07145d 0x1acc28c4da7854e 0x1b2c37944ab8956 0x35c3bd4519824e))) (q (q (w 0x42469c46b38e7e 0x32062fd8c808213 0x2b7a450c2a71141 0x24aa5d7cbaf13c6) (w 0x462495c1e11abe 0x75c2b54d39819a 0x1c1f94da98a6a 0x16f44f184e09b57)) (q (w 0x19422dec2a50246 0x17fc4f64651851e 0x27b6291863c93c7 0x296e1dd852314b5) (w 0x339e6738c010f1d 0x36b62cf840100bd 0x215606981b310a9 0x24aa6d7cb070c49))))))) (q (q (q (q (q (q (w 0x6cc608492b8a8a 0xcb41078b429823 0x35761298d5c9b63 0x4546d9c36f0ae1) (w 0x18e03180970072 0x24c208ac1f70761 0x190c501852d0c66 0x36d62bb85430a82)) (q (w 0x2d5a4e9c4ad13a5 0x1645e988f7197e 0x15dc1668aad1416 0x1602505c2530a82) (w 0x190c5d08c2d1706 0x2d5e1258c768b03 0x24ea08ac2a10229 0x29cc4894bd38366))) (q (q (w 0x29ce32186250ab6 0x31de29a81ef1095 0x32ca5b0c64316c1 0xc945de4cb38496) (w 0x258440c8a2e977b 0x24141bc8a2b04a6 0x1cdc06a86e29033 0x7dc0fa871f1b6f)) (q (w 0x7d44934db9834e 0xddc69249278a9a 0x36ee10e8bc29a4b 0x28ee1808a3b0c4d) (w 0xd7a6dec5331935 0x2143e64dbf9972 0x3706060817a8f9b 0x34e223ac4750199)))) (q (q (q (w 0x2bda1edc3b707b6 0x2bde1238375052a 0x34e63108d690c4d 0x11a405c84f308a5) (w 0xacc65f835d0ba6 0xb0e05d82c28567 0x211c279c4cd1075 0x2c946d2483b8d62)) (q (w 0x227a6b4c26904ea 0x138a6e1c5ab07da 0x13bc2014dc58a12 0x1ba611586e889df) (w 0x114a314ca1f0c51 0x13b623384ed0172 0x2e7c4e681490105 0x184456f4dc7850e))) (q (q (w 0x1a5c06f8aed17ce 0x1b3437c885d0da2 0x1ffc3ce4dc98872 0x128425286b88fff) (w 0x373611b8cb89b97 0x29926e7c3af075a 0x3746254855910f2 0x1fda6e2c12d1b89)) (q (w 0x10e44e14dd3843a 0x20f620e883c9bab 0x3413082d111b1 0xe8c04e810d0452) (w 0x2ab2006c18d021e 0x34943d0409d8aee 0x6bc0dd872f0eba 0x21ca086c7bb0372))))) (q (q (q (q (w 0x6b435b42298c16 0x21ce138820885a3 0x236616d82851612 0x349656a82510436) (w 0xc1458055151d 0x94610d82511a4a 0x275c5a18af717dd 0x2a3e10d82ab10fa)) (q (w 0x1f3c4db812306bd 0x236414683a30d4a 0x1dc40db8305050a 0x34d403d872f0102) (w 0x2456a82ab0436 0x2a3c3d08251056e 0xe7a03dc22904a6 0x225c4e7400d801a))) (q (q (w 0x1ec07980f90012 0xa2c03b82a281f3 0x1f4c1cf425196f2 0x2f3c02a8008939f) (w 0xe82547c07b0516 0xdcc3d081ad0fa6 0x23dc4e68209051a 0x1d74091877106c6)) (q (w 0x8640048c2300aa 0x3e41b08a8f041e 0x3e603d8d89019e 0x1e843b881b71055) (w 0xa3443e807f0e5e 0xa144dd806b00ee 0x3e415582f90516 0x1de03d80cf06c6)))) (q (q (q (w 0xbe414580551375 0x1ec03b835b06be 0xb8c104407784a6 0x3e621c899280f7) (w 0x1e72155c36b14d5 0x1f4e3c787ff1a9a 0x1ffe10483730661 0x26ee3d981350f25)) (q (w 0x13e2535ccc70f3d 0x170c2e0835d1176 0x7ea2e0c5fb0c86 0x18dc319852b126a) (w 0x185c2db847e8b87 0x2e1c33587db10ba 0x22ee25680d318d6 0x344249aca111485))) (q (q (w 0x180c5824a119082 0x216642c8be69487 0x2c1606b8a8f8902 0x49461f4bcf895a) (w 0x214c5134bef9a22 0x116c21f4c3f97ce 0x1a221fc4810906 0x116e04a8097009e)) (q (w 0x2d2a522c0b11489 0x22b42174b4b83ca 0x34960eb8928998f 0x7544be88d31b9d) (w 0x34d609d838306be 0x22e618680d31171 0x353629a81e90ad9 0x362631e8961145d)))))) (q (q (q (q (q (w 0x2af266cc38319b1 0x37661298dd78536 0x29da647c0b7191d 0x24326edc30d0366) (w 0x243608b811b07c6 0x21e08e80870235 0x29226eec059172d 0x2bd2263c4c7099a)) (q (w 0x5ac068425784ae 0x17b42d5862881a3 0x2942314c335169a 0x189a57ac0df10be) (w 0x36b25a6c9130b1a 0x6cc53548c19182 0x29ae66487450ede 0x2e2a664c4a90e39))) (q (q (w 0x361c3cd4407880e 0x35ee2008d7a9717 0x1eea471c54911c5 0x32341d04d8799d2) (w 0xfbc2d14ddf8f42 0x13162628c9c87df 0x168264ecc750f75 0xb645eb4de184a6)) (q (w 0x8226f1c63b18a2 0x27dc2494de596ee 0xc142ea87068927 0x69c44149f79bca) (w 0xc9c2498b6f13ee 0x14046f185f31bca 0x17ce5de863b0c7e 0x1c0c2e584e71261)))) (q (q (q (w 0xc945a144e78c86 0x311c107c299041e 0x8222f9c5f3064b 0x1a4c0c6420f841e) (w 0x1c0e48c806b18ea 0x170c4fbc6c30f65 0x33840778d170f5a 0x1f0c3b887030012)) (q (w 0x2fc457d829d034e 0x301c1808193019e 0x2a9c28085f3055e 0x86c18f864305fa) (w 0x30541928bbd0412 0x2bca192c7c50be6 0x1d2c58c8ced0fce 0x1dd40d785470f5e))) (q (q (w 0x34522e1c7b70a92 0x1ccc14e85c303e2 0x145c09281af130a 0x170e3db85490eea) (w 0x1d2c58c84290fd1 0x69c0f581e70e66 0x1ebc2e187611a02 0x1edc2a485470eea)) (q (w 0x1dd409a89848b87 0x69c0f581d50e66 0x1e5c2e185071a02 0x7ae19287cb00ee) (w 0x1d8409685071309 0xc943e585c303d6 0x1ccc0d380770f2e 0x17544c087c88be7))))) (q (q (q (q (w 0x2a5c54286d70872 0x76c3d78b6f0962 0x1ccc2f987750a96 0xdb42e185070c86) (w 0x1dc3cb81eb0ec2 0x12c60d383250f96 0x29c22e85b70551 0xdb42838a9713fa)) (q (w 0x11764c48774814f 0x141c0d384b103be 0x170c0f58761025a 0x1dc3cb83250f96) (w 0x1f2c283845c83bf 0x1dc3cb8761025a 0xeb45cc865a88bb 0x152c5b7832701d6))) (q (q (w 0x117603b864308ba 0x117457980a70bb9 0x4b43e5836d05d2 0x29e03b87970ec2) (w 0x1dd4193829d1575 0x7140d7874b0e66 0x1d840ef80a70382 0x1e5c3e585c303d6)) (q (w 0x2622053c32500ee 0x92c42741df826a 0x2462193c29503d7 0xc7c56a445d8436) (w 0xee42078c668963 0x1642a685a30b66 0x117402a832504fe 0x3c4089800916e2)))) (q (q (q (w 0x64c3dd832718c2 0x190c5a08bf10962 0xc7c5eb82af0436 0x31d45dd86828227) (w 0x16243dd80a716de 0x195c1a98792814f 0x31d409185590dc2 0x13541dc80670302)) (q (w 0x268c236858d093e 0x36342cc863b014e 0x362c01582431162 0xc9c03b80ff1af2) (w 0xa945f883a70f76 0x2f5c15782d705b2 0x12c40c9811303f6 0x190c5a0829d034e))) (q (q (w 0x602053c31f0436 0x117402a853b009e 0x2dc400483250b2a 0x125424680fd1162) (w 0x44c0fd80a70a8e 0xe9c5f8829d05ae 0x64c10d8b4117ae 0x8143dd86430962)) (q (w 0xe9c1d640a7863e 0x29e18f80a70762 0x29e0538327041d 0x2a2a07ec06f0e45) (w 0x2c4207fc32f099e 0x44e10d8b0115c6 0x83e0fb829d0761 0x12a4192c0d70901)))))))) (q (q (q (q (q (q (q (w 0xe9e5c083aa864f 0x11761438bb5048e 0x33c236ca1112d1 0x18045b38301054a) (w 0x31541d643018652 0x1f645e9431f863e 0x12c61038b0c891b 0x298226ac21d13fd)) (q (w 0x129c2aa45938b26 0x170e2a0883a8b6f 0x148a2eeca450349 0xb7c48f45238b1a) (w 0x1da40d587268be7 0x33aa32dc88f0eaa 0x17f45a446838a92 0x1ebe3048d548e07))) (q (q (w 0x33b2273c49309cd 0xc8449e47cb8352 0x1fa62a588328fcf 0x182447c5451abd) (w 0x744444406183a6 0x24f62a28d249113 0x5424c0c1ed1b79 0x33344f941518a92)) (q (w 0x27f63008b709347 0x22e2159c6430565 0x2be46f048b98366 0x29866838cfe9423) (w 0x2e424c2c1b91309 0x6b46b74a858a86 0x2be61898bce9577 0x35a21edc3df07b5)))) (q (q (q (w 0x133c2634afb84e2 0x44e3058112898f 0x61a48ec5431239 0x5346c8418781aa) (w 0x2c661db8cc6961b 0x28ea5a4c2031a41 0x15146d44a3b8c02 0x61e0d4818696cf)) (q (w 0x296a586c07f1619 0xee458c4a5b8a92 0x2d2614b8b489633 0x2352031c1e500c5) (w 0x17042e848d58c16 0x3a458f45c18ba6 0x152409e88c28ba3 0x27564ea847e963f))) (q (q (w 0x173a414c5fb1051 0xd7448284ed0c06 0x23c43b244ed86f2 0x20de41b85b68ecb) (w 0x23c640281e71b9d 0x275a5b8c12d0eb5 0x15044eb40a7814e 0x78c3b84b91814e)) (q (w 0x36e43ab4b99814e 0x69c561854303de 0x1eb40c387c28eaf 0x2e443d987470eba) (w 0x150c5cc81ef03ea 0x61e3e280a713ae 0xef456489550fbd 0x19ac45784330fb6))))) (q (q (q (q (w 0x1cbc3ab84ad13a2 0x7d40d387b30e8e 0x1f140c387ad03ee 0x29c2a18b991722) (w 0xe1c53c418793ae 0x255621088608eaf 0x150c39484ad01aa 0x1c7439981a713ae)) (q (w 0x7bc38f812703ea 0x2e640c3806f0e56 0x61e05381f71722 0x1ca614a88f7075d) (w 0x822065c04f0195 0x2dcc10d831f1ae2 0x61e4eb8643030e 0xca42c78bf71a19))) (q (q (w 0x301c1048a79830e 0x82410d831e9723 0xca41d882710c02 0xc7e5b9818714a6) (w 0x1f1c3b8821b0601 0x69c0c3875d0f26 0xc0618f81ef03c6 0xc0218fc28d1681)) (q (w 0x359c50a430180ee 0x2ddc5c882090bda 0x61c194807714f2 0x1d12053c0a70602) (w 0x26220c3cccb1a12 0x92c2024301824e 0x15dc5ac83bb0412 0xca62f085e313de)))) (q (q (q (w 0x8224f7c8e91afd 0x9d45ea8a53954e 0x95447488a3050e 0x1ebc6c780090426) (w 0x15dc22684910b9a 0x124e30284931592 0x2eb24f7c9ef165d 0x26a4226800904aa)) (q (w 0x1ebc10385e90bce 0xc4c53b444d8aee 0x21c1528747036a 0x2404185d3015a) (w 0x1e0c24a848b0922 0x2d0c2c38b7900d6 0x84c654823b1706 0x152c3b886051556))) (q (q (w 0xb2456944918f5e 0x92c5088b15013a 0xb262bb820919fa 0x1f1416484910f75) (w 0x18142498577089a 0x124a226c5430a8e 0x1382194c44d0652 0x16cc02f444d8daa)) (q (w 0x23a45ea82868923 0x69c0be89f28927 0x5640288182892b 0x9dc0be415982be) (w 0x1cf418e879682bf 0x18160f3886e84ef 0x1b56555823b1579 0x2ab2474c24b0139)))))) (q (q (q (q (q (w 0x1c04144938926 0x4343b84a79800a 0x2aae078897e821b 0x1f123b2c7650ee9) (w 0x1e0c3d08ad3861e 0x11be23785f89687 0x267a5b9c1a710dd 0x289a4cfcc4304f2)) (q (w 0xa5c68f4b77861e 0x2e6614d82109723 0x2ef6381848b0c4d 0x2f3e00f801b0511) (w 0x22d43a983710f31 0x1e662f38b5086e3 0x13fa0acc15902f9 0x331245ac4fb15d2))) (q (q (w 0x3682574cc03100a 0x190c2f686210a46 0x1fb61b587ec8a47 0x169e2cf8b3f0b4d) (w 0xa9c272883f06a5 0xa941144b518872 0x225ebc5730b7e 0x190c19087e718c2)) (q (w 0x301e01e8a1297e3 0x1d6c3cf81c30e59 0x244c31341c39956 0x319e261849898c3) (w 0x32ae2bb89990b4d 0x331e2f1899b0041 0x333601781d90231 0x942675ccc70b4d)))) (q (q (q (w 0xc743ba425184aa 0xda46694ced8e72 0x7d404d4cfd8e9e 0xa5c14d820899ff) (w 0x34261c18bc09a03 0x343668c8bb5075d 0x2268ac21d0515 0x2c6459d4d219b76)) (q (w 0x259e4b38a851222 0x23ea58ccbff1195 0x3496544883f907e 0x1b7a4c3c2a7130d) (w 0xcbc6174d558872 0x2f342b84d5f8c02 0x21c46ab4d698996 0x176c6b8c3871adf))) (q (q (w 0x2cec11e845a9b17 0x83c43883870412 0x14b429a85db053a 0xe1c1984d8f8a62) (w 0x257460388469b23 0x14b429a8205066e 0x14b45b243378a62 0x1f0a5b2cab90a62)) (q (w 0x301e1388275164a 0x36a63bf8d990ed9 0x15ba6dcc5fd1a71 0x189c50986431862) (w 0x1ecc56f87829863 0x36f61ce86a50e36 0x81c1468c31060a 0x147c298852d0a6a))))) (q (q (q (q (w 0x36a2618cb651572 0x1b24313830516d6 0x7741d086a50bfa 0xa341b48c31034e) (w 0x2d9455c851f0a02 0x1dec5d7882296d7 0x1754315854f16d6 0x9d45b28db90c76)) (q (w 0x1d741018ab904e2 0x352a5b5cab90a6a 0x1cdc4d1874f01aa 0x81c3ac84391a8e) (w 0x147c29a85010406 0x2d945b580ff1572 0x19bc6a38a608e6f 0x140421c8a890da2))) (q (q (w 0x2ebe07f834b0a6a 0x1f3c6a387cb0ed9 0x1e740df86b70d4a 0xc1439b8baf0e86) (w 0xa545b580ff1516 0x2ae428f8c0716ca 0x1e74246876c8e6f 0xd7c0df81231a8e)) (q (w 0xa343c787430f3a 0x9c455c851f04d2 0x2a2c18280a701fe 0xd7c3b3448d96ca) (w 0x1e2a3e5c123024e 0x1be41d18c5f119e 0x138436886cd0d5a 0x10e46a389a30f96)))) (q (q (q (w 0x80c103828d091a 0x175429a850104d2 0x9c413a8ab90c76 0x2a2c18280a701fe) (w 0x10e42de40ff96ca 0x1d4c3ac835f06b6 0x14d4280826901fe 0x2ae431d85d50a3e)) (q (w 0x12c207fc27104ea 0x9c413a8b2504d2 0x301c39b80ff0f26 0xf1442340ff8f5a) (w 0x2c9407f854313c6 0x147c296827104ea 0x15146a140ff9572 0x16f60fa884a891b))) (q (q (w 0x48440880c302ad 0x15043d947379426 0x47c16e81188f97 0x90c57f85a2919f) (w 0xd4415283e70ee6 0x33f427184330872 0x1da4544812d06d2 0x1a64280874f0ece)) (q (w 0x14d43ae47738d92 0x138c20f8ac29347 0x1b243e78127035a 0x55a4f1c5011346) (w 0x15143b84a8b948a 0x23c13685a295ff 0x1504027840300d2 0x36fa047c5310a6a))))))) (q (q (q (q (q (q (w 0x2ffc3a988d31792 0x2c9611b8123024e 0x2d961af8c8f06b5 0x1f0a5b5c2970411) (w 0x173c45284e10872 0x40c0c780b50cd2 0xb7c06780230f5a 0x190c467832105a6)) (q (w 0x156c2af85010a86 0x1ac57f87cb0a8a 0x301e0d683a2975f 0x2daa02cc0590805) (w 0x25c11b8b25175e 0x157c2ae8535011e 0x23e57f87cb0a8a 0x82449183210205))) (q (q (w 0x9cc69f8003000e 0x23c0488095046e 0x14b429a85430a8a 0x156c2af855d0a62) (w 0xc5ec8102811f 0x256103809100d2 0x30c04a80231671 0x48408f8a131022)) (q (w 0x14b429a8543011e 0x156c2af855d0a62 0x1cdc3c9408f8a8a 0xe84182836306d2) (w 0x2b0c3e786a5180e 0x254037872e812b 0xa342ad855f0a5a 0x15143e585350cb6)))) (q (q (q (w 0x1d743d0808f0a82 0x1a9456c40958a6a 0x1da43a787670ee6 0x284c1708736812f) (w 0x2bec1a042e18242 0x8dc16982f50412 0xbd611b8bcb1516 0x233c4918cb9157d)) (q (w 0xb8411b8bcb05ea 0x2543b58721012e 0x150c2a28643051a 0x157c29685350a82) (w 0x25604787cb0ab6 0x30c59e8b410205 0x14b4090811f1426 0x14d42a2855b0abe))) (q (q (w 0x2d6a04bc543012a 0xb7414482870462 0x1dec35b877885c3 0x82c17b8c090ea2) (w 0x194c3528289060a 0x33c600866b0f9e 0x1eb404b82e10232 0x1f2c2ad855f0a86)) (q (w 0x14d42a2808f0cb6 0x2544768aff012a 0x320c6278284812b 0x20c02b809705ee) (w 0x16449180230206 0x150c047809514f2 0x157c29685350a82 0x1ada02bc5450ab6))))) (q (q (q (q (w 0x1d9c3b9808f8d4a 0x22c204ac74f0ed2 0x25e42383d907ca 0xb860938bff0ea5) (w 0x37c35686b70ef5 0xbd65448d4b0da2 0x211c1f283d90fbd 0x1bc21c844c85ef)) (q (w 0x23a1ecc7250f2a 0xbd421c87a313c6 0x37c58c408f8a02 0xf6404787510ebe) (w 0x196c04a82e105ee 0x151429a85010c86 0x23e18285430f5a 0x23c04ac039108d))) (q (q (w 0x15c04b80570f96 0xc6c18b8650811f 0x1f1435b8abb0d72 0x10d44d283e90eba) (w 0x1f3c22688a50d4a 0xf344db806f0cd2 0x10e46da8730812f 0x15145ff8501089a)) (q (w 0x1fc439142f58a6a 0x24fc36780cf01be 0xbd420f864309c6 0x140404b871f06d2) (w 0x14d42a287cb17fe 0x189c3b880570072 0x156c2a2864307ca 0x23c2a187ad00ae)))) (q (q (q (w 0x23e3d088470f26 0x25629a80950cb5 0x24104838117d9 0x23c423803d006a) (w 0x25e2a28057012a 0x278c17ac6a51ab9 0x30c522811b060a 0x157c004809706fa)) (q (w 0x25404787cb0ab6 0x15c42380350a8a 0xb4c081890c812f 0xdf40ab88111772) (w 0xae451b40c3840e 0x190c48686270206 0xe0423a83e50ab6 0x1c0618209049a))) (q (q (w 0x14b4298855f006a 0x14d401e85410a86 0x15c04a808f108e 0xd433d41578a8a) (w 0x211c01e82090702 0x15c2a28095011e 0x12c445583408573 0x82412681570572)) (q (w 0x150c04b80070186 0x14c429685350a82 0x254047855b0abe 0xd41f2803d0a8a) (w 0x1e8457f8057108e 0xcdc6c8888280af 0x213202bc0570abe 0xb843c7408f90e2)))))) (q (q (q (q (q (w 0x3fc48f409597e6 0x29c103838b075e 0x6246c7896a812f 0x140427086d10cde) (w 0x15c3b880a70efa 0x15142a185350abe 0xf0c21d84e28187 0x12b43348979114a)) (q (w 0x344c3c28749131e 0x1eb428080c30872 0x14d402b8771014e 0x353a0abc5450a86) (w 0x14040ab87c918de 0x2c9419980a70f5a 0x15c3b88387075a 0x14d42af891b0a86))) (q (q (w 0x6a46a5424d8a8a 0xae63b0874b0f2e 0x9342e784330185 0x14d43b88643164a) (w 0xb7c169891b0a8a 0x30e2af8387075a 0x13b4219899319cd 0x22ea126c7ad0b9e)) (q (w 0x36a43c7835d0246 0x1d0c0d4824d0f6a 0x30c3ac877f0f6e 0xc1419982d305be) (w 0x1eb43218387075a 0x15c3b880a70efa 0x150c2a085350abe 0xa9412640c38a8a)))) (q (q (q (w 0x1e3c6d48bbf0f6a 0x1edc31a853f0626 0x1d0c48b81a9123e 0x1eb43ac877f0412) (w 0x26aa17bc0a70efa 0x194c66987790626 0x19a433582a50d36 0x29c3d68ce7049a)) (q (w 0xa8401d845a849b 0x1df412687468077 0xec3e2896b014e 0x247c1b186350a7e) (w 0xbdc0538209122e 0x25c2ae87710186 0x14c42af855b00ae 0x150c2a085350a5a))) (q (q (w 0xae201dc6430a8a 0xb840ab87c90872 0x140448b891f0a7e 0xbdc053877d0f5a) (w 0x15c04b87710186 0x14b4298855f0ab6 0x15142a185410a6a 0x30c104803b0c86)) (q (w 0x15c2ad855f012e 0x25e4e281888077 0x25a061c0d50e8d 0x1d1c3e180d50872) (w 0x150c4d181270f5a 0x151401d89f30a02 0x1dc43e5853500ae 0x177c49b403b8a8a))))) (q (q (q (q (w 0xee6da803a80af 0x1a2c4dc80990011 0x334c12d8d79054a 0xda435187f10742) (w 0x9dc3db8761024f 0x1a6c32a86430212 0x24ec3e786a50cd2 0xc144f980950f5a)) (q (w 0xc7418c8315061a 0x1954321812682af 0x1f3c35286690d36 0x3152093c7ad1276) (w 0x2fdc64083930af2 0x1e54126c99f1886 0x131401d85410a86 0x9343af42778c86))) (q (q (w 0x25401d8277024e 0xc6418a830d13e6 0x150c2a08157098a 0x49e18286430a8a) (w 0x1fc41c984891211 0xda44cf8c43111a 0x9dc09387590f6a 0xc1418681570f06)) (q (w 0x24ec32a803b0c86 0x150404a85430f5a 0x1e5a093c54513e6 0x175448a876105a2) (w 0xd8c45b863d1886 0x1f6c01d8127073e 0x24ec3e786a50cd6 0x150404a85430f5a)))) (q (q (q (w 0x120a093c54513e6 0x9362728157883a 0xc7c3bf42778872 0xda4182830d0742) (w 0x9dc3ac878f0fa6 0x19a445280d5024e 0x1f3c352866b10ba 0x2542a187ad1276)) (q (w 0x49e2a289f30a82 0x19a445280d504ed 0x1eb449d866b10ba 0x49c3d042a18a86) (w 0xcac66e41278e8e 0x1ecc3e187090f06 0x150c3d685410412 0xae601d863d0baa))) (q (q (w 0x1f0c3848bd90f05 0xae455382df0f66 0x17542a187ad0a82 0x2543fe803b0c7a) (w 0x1e4c2a281270a82 0x49e01d863f0b5a 0x2dec1c9824b11b1 0xae6321821b18aa)) (q (w 0x1e0c47d88410de5 0x1ecc3e181ad0572 0x2542a187ad0eba 0x49c1b185450a82) (w 0xe4a093c7a10f26 0x49c2bb8cbf162a 0xb8659d8d828573 0xec15c85ad0c7d)))))))))) (q (q (q (q (q (q (w 0xc5e10985e485ef 0xbdc31f85e70412 0x49c01d82b90c7a 0x9d44de412795fe) (w 0xec31f80a70b7a 0x82418b863e8573 0x49c3ab85df0572 0x84c2c042b98076)) (q (w 0xe2c10482f78aee 0x1d5c2a185df0572 0xafa15cc03b024e 0x15a18bc0a70aee) (w 0xc5a02bc6431226 0xec09387570572 0x2f9c4d688fa8573 0x19ac32986690d36))) (q (q (w 0x1dfc5e38786862f 0x19ac42e80a7062e 0x1d4c0d482a08637 0x25439e878f0f2a) (w 0x151415c854115fe 0x29f2150c12717ca 0x298218fcb350ac6 0x2543d6831f0636)) (q (w 0x29c5f2877d0a82 0x1f0c3a385430a8a 0x2bfc0938be50542 0xa8609382990572) (w 0xec6c885bd0411 0x82218dc2a1024e 0x127c5b48a231b42 0x2174272847f07ce)))) (q (q (q (w 0x10e4334866b114a 0x1e143bf8751137e 0x23bc56f431f8e76 0xd7637b869b11f6) (w 0x11821ecc6690f86 0x339c0c7896b00d6 0x17b410443e5812a 0x18f43db85ad086b)) (q (w 0x2f9c1b183130c7e 0xf643a187b511f6 0x2543d6803b063e 0x19a434d82a10572) (w 0x1df41f2866b0ca6 0x2bfc18d8543014e 0x10ee2a28541024e 0x36841f38a230411))) (q (q (w 0x10e43cb849f0a32 0x1de40d48bc714ca 0x1cf43c787950ea6 0xf94335885d0876) (w 0xae457f87ad0076 0x29c3be82a10a82 0xc6c2a18545024e 0x29cc511843487cb)) (q (w 0xc1418983e70f2e 0x6a421c88570a32 0x1e3c3ca87530ef2 0x2bfc04a803b0e7a) (w 0xa843d682b90a82 0x151409380a70efa 0xf94105831b0a86 0xd7434882f0886b))))) (q (q (q (q (w 0xf6467a443b854e 0xec21d87490ebe 0xae42a08aff012a 0x49c053877d0f5a) (w 0x82c18d85430a8a 0x33d21ecc43507ca 0x1d643a187b510d2 0xae457f854107b2)) (q (w 0x49c053831b0efa 0xf9410585430a8a 0xc6c3be831f086a 0x2bfc04a82b90542) (w 0xec2a08127014e 0x49e2a285430f5a 0x1f0c13bc2770f65 0x22942a187ad0a82))) (q (q (w 0x26ec335885d0cd2 0xb940be42a18a82 0x324c104838f0c7a 0x1cac03581ed18f6) (w 0x1e740d986e3031a 0x48c09a877f014e 0xae6093803b0a82 0x5640be8bd10ef5)) (q (w 0x18f416f82e5075a 0xc6e5298209071e 0x1ac3bd8c7b0e4d 0xebc5c68722863f) (w 0x81418f80a7071a 0x27740d38a390636 0xae45e98189031e 0xec2a086430542)))) (q (q (q (w 0x49c2a285430f5a 0x564058817c8543 0x18f416f82e505fe 0xae61048a53071e) (w 0xae46498c991691 0x6dc035871d18f6 0x4d43eb818f034e 0xae6053873f0e86)) (q (w 0x19ac452885d0499 0x4d421c82b90cd2 0xa843a1873b0e92 0x49c2a2803b0c86) (w 0x30c2a187ad0a82 0x15143b885430f5a 0x29c1c6891e8187 0xa8632187ee849b))) (q (q (w 0x177c10489b100ad 0x1e6417b803b133e 0x15e2a1803b024e 0x15c15cca390411) (w 0x30c18dc79905ef 0xc6a061c1270076 0x1e8218dc1270076 0xd74348431f8366)) (q (w 0x1d0c3a4813517ce 0x108457c87b686bb 0xa9c6358a77026a 0xd742a0831f0f86) (w 0x241c18d88e10076 0x150406185430f5a 0xc6e2a287710a8a 0x7bc1d685f30c79)))))) (q (q (q (w 0x49c01d831b071a 0x2dfa18dc0c305d2 0x7bc1d783ad046e 0x30b218fcc77071a) (w 0x8dc58482890b32 0xd76174833f0462 0x18fc18d85eb1449 0xc343ce43d98076)) (q (w 0xed45a643e58e86 0x190c31f835d07b2 0xc7c06185430076 0xd7618d85ed024e) (w 0x1e843a389bb1821 0xd8c2a085450ee2 0xc7c061835d07b3 0x18f21aec1270636))) (q (w 0xc7c01d835d07b2 0x1e4c06181270636 0x190c02b82c88187 0xdc10440578a82) (w 0x2c413d80670232 0x5640be8183000e 0x17d443a83b90192 0x637)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(6,435608955238943130092068502454892681674762),(11,161630893957143),(14,900812294585450633),(16,1121530463943147702),(22,133606233784520),(29,139103322235101),(32,435805674616520401644369838214),(34,4612122900030191558685),(43,76473708770184274713723060),(44,121510666264719),(47,129757540466892),(48,8117283551094550700171),(49,557135888647129120346935074961),(58,999886538987937931),(59,1532087),(60,8191322730618527293575),(61,134702859387048),(67,65288783350142316842197135),(71,1139516821013266585),(74,8043618172539943247899),(75,27808651527870649867649046),(77,76473708765680674817704089),(78,133605293899914),(79,874013476387037888069861900317),(83,1581239),(95,87421711769734),(97,1139534415749660824),(98,7121258451406152687760),(101,3813538712263482532463274011779211),(104,66800826086393288456257672),(110,1751930493697449994),(118,118208171548817),(123,968374537145335946),(124,86744892187379471762055193),(126,819734300642762767),(127,9335174021313803460781),(132,1116998272919207993),(134,123157852962849),(137,124259176734893),(138,1013416031379857553),(147,1139534415749660828),(168,986403780672577695),(171,1540278906820059158),(172,4462669911486872350414054800654482),(173,3383607),(175,5111711971772808855189187672096916),(179,12765583798204147130397),(183,4564091871487704361947860422541448),(184,102816283877515),(187,66801121396443998319747208),(195,8264852999535111446559),(225,1008911880117420065),(239,3579082731497109848095),(245,12282364077),(256,222104838832168),(263,123708011643025),(264,96768365830279),(276,12282380438),(281,109962371203209),(290,234211372765085706),(294,76473708544979550105477272),(296,864785697730773131),(299,103366643671179),(305,12550815898),(311,15906218150),(315,104584701951459787469438998),(336,1004403334164324502),(340,36272091640008663909163026),(341,309512818472836928721450778650),(345,8966135555948537143477),(348,1139531664084762781),(350,1094477525197996179),(351,73753441132048326315131060),(353,1089987120515678387),(356,9150693079673564725416),(358,16309108906),(359,114859759342597481028821024),(360,11806208973589243486237),(368,8302025741649243742353),(378,1855585855176376352),(379,626471110423983264666284884125),(381,828762947891413043),(384,3579082731495297900573),(388,1842038771873669164),(395,710635919714376543991970873366),(397,22656007549348529255005425284744621994210797789337),(402,12617969311017995788313),(403,12618009843414642122777),(404,16309280983),(408,1013416031648391321),(411,76472860120860096462061721),(417,1116998273120780440),(419,5111781296717240300404234865836184),(420,1116998273120706712),(439,123709890822301),(440,1135009371148263485),(459,8338928208405595373707),(467,1121502422705242284),(473,220457719136328),(487,123324084749819053097779250),(493,517519691585273118271856623762),(498,8043645190834743615543),(503,129756130787467),(510,6369444191567960533318928238567474),(513,121510666264714),(514,15168282794),(515,111611974221965),(520,981886983818403975),(521,16913375373),(543,846853145309220564801958363154),(545,9076798001594171072659),(546,999887088878010503),(548,999887088878035079),(558,9187347846251588944014),(560,106114013339790),(561,1013430877135978650),(562,1013431976244961424),(564,1108019114164265138),(566,37781108803955435071840278),(567,1135043461982658740),(569,134706416558269),(574,12618090910408166268998),(578,986376289995923603),(582,1013430876934234265),(583,14564253847),(584,1135031365542707372),(585,138553633489066),(586,544751652661596248284513599521),(590,74357129256082150528745622),(597,2515256503451159143926840573526041),(600,9335142475223409205418),(602,136903762043084),(604,1013431426891849943),(608,119311441690777),(611,1139543761732968601),(612,75263491412736369298186390),(617,5030592243528309458705257524805780),(618,135255098466439),(619,1117015867454570648),(620,614086269754220188250242482320),(621,106114214731921),(627,1099011914909606109),(631,121509659238538),(633,1013431975439179921),(647,1824026575072108616),(648,29319882544327584760545286),(650,1544764912113598486),(652,225331384312115152915699851293),(653,123709890977992),(654,1089994819580379341),(657,9335174020214493479093),(658,121510733349021),(659,1139532766213939354),(663,8302034751044568981649),(669,1135030266232520905),(670,8302034751047320739985),(704,1117016967368851622),(712,139104529948859),(713,9187586552976435912857),(722,139104933011638),(723,124258371403944),(724,222108664299564),(727,112713499254954),(728,139101979648157),(731,12987052816778924843040),(736,73450582456313818746601626),(737,1139534415480955025),(739,1121529912039489715),(740,1004388484850630684),(744,999886538786676871),(749,106115489857681),(750,67102319806644185816260750),(770,106114483200153),(771,16309272759),(783,26296202859679909463449614),(788,9335174025160148033689),(803,213856219643910),(804,986375739971551366),(805,213308745809960),(806,222652312666118),(807,224851335921670),(809,3449143),(810,3514655),(811,3547451),(812,1860111448459337810),(813,864778000343892001),(814,3514649),(815,3547417),(816,3416349),(817,8302025743848803926161),(818,871585959133831136440144814112),(819,1292601819780579388),(822,106114953126060),(823,3547423),(824,216057524879400),(825,490934144315260968),(826,3187043),(827,162183602864200),(828,3186983),(830,716158662817759366),(833,986388934446801043),(834,74357866968201516813566098),(836,234214121611264016),(838,37783211917454912755327005),(839,2892087),(841,1292586425543950368),(843,3547447),(844,3383611),(845,3416379),(848,309521584070553912365539541018),(854,3547457),(855,436897544447148049),(856,1013431976714248337),(857,7084369463005371957271),(858,11585118278274758623261),(859,11806208973589243494429),(861,3383631),(863,3383639),(865,284755528881373903497283764246),(866,3514711),(868,3383643),(869,1292583126337929242),(871,3514715),(873,15571108023),(874,135255098212521),(876,4612203985716957085783),(878,3514721),(879,4464634531228745654297),(881,1288047087694561297),(884,472917546782564396),(887,1013431972486389905),(888,15168397451),(890,76171514222288910174322900),(891,3416435),(892,3449203),(896,916113110199325977167865937960),(897,16711729321),(899,36574286124867380446691360),(900,287236849089221411937397956634),(901,309521584070549424160954171448),(903,100615985488010),(904,106114483200145),(906,3416445),(907,1008911880251637793),(909,3383667),(916,106114483224718),(928,963853886832238615),(945,9298167906338033598497),(946,9150449851754554531870),(958,963870386419859479),(966,7896044219949998620695),(981,846824135148410040490903928854),(983,15168364679),(990,8043492070650799120522),(997,15101321306),(998,537329149327595157081480634511),(999,3383583),(1000,2629919),(1002,136354475475033),(1003,10551947470165694996502),(1004,1292568830941724704),(1005,3449209),(1006,1697892797673570336),(1007,16309354694),(1008,26599578134303431016497166),(1009,36574286124865180886564896),(1010,12986944725439260139551),(1011,1107986125795041427),(1012,1761439),(1013,609134810942670958924904456214),(1014,37782916774043986778521632),(1017,1117027962686341318),(1018,119311240405195),(1019,12550717582),(1020,1107986675685073031),(1021,119857237205085),(1022,105563585749051),(1023,8301904130713262031001),(1024,8228076619821613260947),(1025,10551947470165694996494),(1026,106115020071065),(1027,1094477525801844870),(1028,123705729663121),(1029,11437526296992653131814),(1030,11806479192865622130736),(1031,9298276040561604960416),(1033,15839133835),(1034,10551974489564368805902),(1035,1008911879848984609),(1036,1139531664957333686),(1037,2629947),(1038,1445688469694595114),(1039,309514328670813196232205615135),(1040,557137702331033461370897154182),(1041,8154325639884241059904),(1042,1013430877135569050),(1043,1121523864993988761),(1044,1139547611231568050),(1045,19647258394216945615552526),(1046,869296444452176025),(1047,1013424278857834649),(1048,37783211944481459865616416),(1049,1818839),(1050,37783396492987539606962226),(1051,11843354684208932642848),(1052,29319845686888028321480733),(1053,1139534415682281617),(1054,29319845736440270149967904),(1055,12802558334100885135386),(1056,2580767),(1057,1139516820207960209),(1058,3099395317540793450536),(1059,139103322218696),(1060,1135037412252590240),(1061,1139531664957218976),(1062,106115288629401),(1063,12282364074),(1064,309521584070535900715876286496),(1065,2629943),(1066,2398324453952576544793),(1067,16926990787607296603275286),(1068,12654984380961251581974),(1069,65289927079803932852248712),(1070,3449175),(1071,1292580927314640918),(1072,26599578080260235488083990),(1073,309521584070549423609117614102),(1074,1292563883072307222),(1075,1292563332980850710),(1077,7896026205551691227270),(1078,96768634241163),(1079,106114483224733),(1080,139101174341792),(1081,103915929870504),(1083,9150593984536427307062),(1084,2892119),(1085,869298644482138284),(1086,12953485489),(1087,213310893555784),(1088,12953297049),(1089,1139516820677787808),(1090,8191345281051921670291),(1091,999887088878043275),(1092,999886538988003475),(1093,8191196629828960985235),(1095,1013428676904345745),(1096,105563317608481),(1097,29319845722916825407553568),(1098,842260551895695494),(1099,102815008776326),(1100,12550799526),(1101,999886538786652299),(1102,999901932284985483),(1103,15839346875),(1104,34758831188952601950732314),(1105,16309387434),(1106,3416411),(1107,2842967),(1108,12765664863547799822362),(1110,1013431976446304413),(1111,26599578080260235488075790),(1112,15570878647),(1113,12282314894),(1114,73148203427459771806204050),(1116,2398324453952106733582),(1118,1135030266030686301),(1119,13557538989),(1120,1135031365542748332),(1121,8191070527389791625366),(1122,1116998273120780461),(1123,37783211921949166198521888),(1124,309520072027714081350872203293),(1125,2332704912893443004169322554933270),(1126,3039543),(1127,7969808679346279465096),(1128,16576823382),(1129,102816753819802),(1130,55313890563358362695893018),(1131,1121520017039089872),(1133,9298275992726473170974),(1134,455612715245090992391564951686),(1135,16576872534),(1137,990912328639144095),(1138,67706118485021866007650355),(1139,15167873163),(1140,133605293924490),(1141,9529810983),(1142,12550799502),(1144,869298093652418713),(1145,8191345281055680061587),(1146,139104060407989),(1147,12684992654),(1148,11409891470),(1149,11585073225236054728730),(1150,1103514963975757970),(1151,12550873257),(1152,1013416029702013078),(1153,1693481561116835896),(1154,1139544860908855483),(1157,7084252354570109820987),(1158,66800678634040638034854036),(1159,864790646137094288),(1160,123709622509772),(1161,136904298930380),(1163,9187586552975899041952),(1164,11141234827),(1165,106115020226720),(1166,74357239909521693131063441),(1167,74960522106096258303393944),(1168,74961702850856956909060248),(1169,534854175943384603354314457224),(1170,869297544769151130),(1171,552187151874524359337482371225),(1172,1013431976714641568),(1173,1139534415279677585),(1174,1950091627960090650),(1175,119311374540934),(1176,74357941011906633402073300),(1177,1013412731167121555),(1178,37782289539703984942719001),(1180,999919527894032538),(1181,10551929440923711389721),(1182,1013430875927601309),(1184,309504657042854804172140847118),(1185,8302034753246612430993),(1186,3357685765020355543046),(1187,135253957615782),(1188,1292566082363932698),(1189,4503239689706928515274841466798220),(1190,75264709082526907604025494),(1191,16926990841650492131688462),(1192,11806479192865420607517),(1193,54427033616390),(1194,26599577909122899556614159),(1195,62871485144761566481203340),(1196,29319698144468883111936022),(1197,136905574121656),(1198,123709622419609),(1199,98967523483794),(1200,134702725243050),(1201,29319698112917294823981078),(1202,29319698112917294823981070),(1203,8302034750494813167761),(1204,10551803340134145040406),(1205,711654513233231905),(1206,29319845736440270149648410),(1207,999886538719543441),(1208,986376289995956366),(1209,5866758253904959512718),(1210,1544765462205054998),(1211,16926990841650492131721238),(1213,1585333595798052896),(1214,1139516820946149533),(1215,1004403333560213654),(1216,8301958157414907936913),(1217,8302034719708084904086),(1218,436899743470403601),(1219,37783396492986988307603485),(1220,3579082731495297900570),(1221,136903694672041),(1222,11141374091),(1223,10551929453568162258970),(1224,1004403333560189070),(1226,15167995979),(1227,1017936123614609543),(1228,136904366031017),(1229,1121529913046130869),(1230,1108013066850320584),(1232,106115422855322),(1234,12765561280205473407007),(1235,29319845722928921377816598),(1236,1135043461848400082),(1237,11437373169657520209951),(1239,8043492068451037167649),(1241,1990878),(1242,999887088878010507),(1243,1288047087694594065),(1244,1004403884255756423),(1245,119859249930267),(1248,75264709168098047222538418),(1249,4612208486017445355549),(1251,284744042757759830836367278102),(1252,138554774225098),(1253,12618009843415447429145),(1254,96768433021074),(1255,19647258430245742634549270),(1256,36573216146123571549315086),(1257,12618117929806504124441),(1258,42041297796418856933272514776873041942),(1259,1818807),(1260,490938543972614188),(1261,986406529988247702),(1263,12765709898993713274909),(1264,9335169527061367455956),(1266,9076798001593969664135),(1267,1585320401323098183),(1268,9076770979996205572249),(1269,139103053611165),(1270,1139544860841803964),(1271,124259445203113),(1272,16309387466),(1273,864778000343957537),(1274,9335160520411197169845),(1275,539776617324822450294512418838),(1276,1794263),(1277,869298643475431581),(1278,1121515066753458342),(1279,135255098466470),(1280,96723215973969593341706272),(1281,133606502277338),(1282,999917878961684615),(1283,1089975025887764626),(1284,8929066404872709161106),(1285,133605764096187),(1286,73148203431966121018425546),(1287,8929224050653963935945),(1288,15168135341),(1289,534854176828936409132123234440),(1290,2040030),(1291,16510574751),(1292,74357866968201515739791495),(1293,1441253589946597408),(1294,1108013066850345174),(1295,136903761952921),(1296,1121502421899804825),(1299,11806479192865622130720),(1300,11806479192865622065184),(1301,139102986395821),(1302,1139547609687875765),(1303,8929070911221921120426),(1304,9298280544713001541833),(1305,16711925975),(1306,9076640358011872919699),(1308,139102986281117),(1309,75264192524140601371189414),(1310,86441553675610017862246425),(1311,1103484724587069579),(1312,921139219441970303187357958226),(1313,16309354662),(1314,103366643605651),(1315,900817241917956230),(1316,9335169527060629192904),(1317,14020088512500852293692),(1318,1008927827197239452),(1319,93696068076206599713513494),(1320,10551929453568162258958),(1322,9187586567821520969938),(1323,86441553801713007995387935),(1324,12987052816778589241376),(1325,9335038901779036364947),(1326,74357867130350348140667015),(1327,34760233285634986286137366),(1329,136903694557337),(1330,12618090910408166268950),(1331,284753715345052483775252078606),(1332,8191178615430451511443),(1333,1008911880251703329),(1334,9335174032858675609781),(1335,1139547609687883957),(1336,9335174021314206367904),(1338,284753715345052483775252078609),(1339,16926990841650492131713038),(1340,86871284777103),(1341,2332704912893443004169322554933273),(1343,5111783788617652192057254613549216),(1344,1135041812513890484),(1345,16711925943),(1346,1013428127618662560),(1347,136355079987377),(1348,12765561280206010277917),(1350,136355750977734),(1351,284752808613717738307371589654),(1352,1842004685268148230),(1353,11806208973589042167833),(1354,102816485294234),(1355,29319808829438023770046493),(1356,1558296054712647751),(1357,34760196396652087829258272),(1358,3039585),(1359,11812348039),(1360,3579078226248215027729),(1361,12617998490),(1362,16309231829),(1364,12987070831177367224400),(1365,1004420926685913241),(1366,124259445063818),(1367,1139516820744831129),(1368,1089973926375932043),(1369,869295895300268189),(1370,106115557032093),(1371,8117414157133615882380),(1372,139102986313901),(1373,19647221500728248306376718),(1374,11812552873),(1375,103366643761299),(1376,544755278406032920444406988938),(1378,711654512695975969),(1379,9335052420824927109274),(1380,16376553682),(1381,9298023808193931870364),(1382,9298023808193931911324),(1383,98416425255046),(1384,74357904041848494076903570),(1385,136343804387383),(1386,12349530262),(1387,8043645190835213647905),(1388,11806208973588706598929),(1389,8191322730618527391891),(1390,1108004818835259558),(1391,111829918476942290041921591),(1392,11437499272096421175334),(1393,135255097991303),(1394,963870386017198219),(1395,9076626847212990881930),(1396,8265010639266368323617),(1397,711653962940539014),(1398,12617969311018801094687),(1399,37783211921949165929889821),(1400,102265185861659),(1401,12987070831177165439005),(1402,26297162157928485549760526),(1403,12953542829),(1404,36574249186331140179812377),(1406,10671505551),(1407,15101321246),(1408,1108009767509737606),(1409,135256239292582),(1410,284752808613717738307371589657),(1411,102816753819818),(1412,12416532649),(1413,1042413825614738133139142885398),(1414,102816418095243),(1415,995415378779332754),(1416,11611193486),(1417,139103389049005),(1418,16980394157),(1419,102815948292238),(1421,8265123232005697019962),(1422,16309272791),(1423,986375740105891990),(1424,1134986279256858705),(1425,1116971880478941265),(1427,435806883542358030672054009992),(1428,869297544769216672),(1429,12550873269),(1430,55617118610871343442477204),(1431,124259445203082),(1432,15168258235),(1433,8302034753246612160653),(1434,1121502421899878560),(1435,106115422920864),(1437,123709286916241),(1438,11812397191),(1439,130304208887976),(1440,12349530288),(1441,136352328237113),(1442,1139540462124204220),(1443,999920078253432971),(1444,6383294109016499798150),(1445,65289410557456870878118033),(1447,8191345281055680061597),(1448,284753715308100463677694885914),(1449,136355079987368),(1450,16309231817),(1451,11611021454),(1452,16712097961),(1453,12080996520),(1454,8043744303020015943879),(1455,120410147537030),(1456,75263971203753460492591283),(1457,11208376458),(1458,65893393987035604224016527),(1459,1139534415279677597),(1462,136355079921832),(1463,1117015867252736089),(1464,8264843959346414444571),(1465,106114483200033),(1466,14295900304),(1467,96718677800160054364004384),(1468,11812520075),(1470,626464157735231702525732356240),(1471,1121502422503882920),(1472,136902151184556),(1473,15637749902),(1474,1121529913046352050),(1475,10551785325185745502233),(1476,1121520015226929305),(1477,846816881224440323224990384150),(1478,106114953126033),(1479,1013430323420307610),(1480,11611021451),(1481,65288783476248604570755208),(1482,1049431081818857606),(1483,119860794843274),(1484,11342585991),(1485,9076892559591005741203),(1486,7084252339176946802713),(1487,11812429963),(1488,1117027962686079142),(1489,8191075032089131860107),(1490,999887088878067851),(1491,792721506018967691),(1492,8191178615430451511449),(1493,8929237563652204847261),(1494,138553633112234),(1496,11812577446),(1497,134700644655253),(1498,106115557187752),(1499,1013431426757615773),(1501,138554706436213),(1502,75264709114052654751219881),(1504,12617998512),(1505,102815478456455),(1506,9335169527061367193780),(1507,103367622207080622914215958),(1508,139100906021032),(1510,1121531561172869304),(1511,11812282503),(1513,10551929459065653248025),(1514,138553633153194),(1515,13651613032275862511698),(1516,12349530290),(1517,12953403561),(1518,986391134543888539),(1519,1135044011536949417),(1520,8302034751046783672473),(1521,12953542825),(1523,11437499272096421175318),(1524,102816753746090),(1525,136901614297260),(1526,103366643785875),(1527,37781108803954885181751310),(1528,1004403334365520010),(1530,3039519),(1532,11812552719),(1533,11811512359),(1534,702645114417979425),(1537,1008893188151312417),(1538,12987052816778924785689),(1541,869297544030838929),(1542,14967038048),(1543,8191075032088930541703),(1544,2398346975798534291481),(1545,41875225666782005104206695762565955729),(1546,15906300077),(1547,8744693534779314937998),(1548,1013416029702013070),(1549,74355800923858063028699251),(1550,161631497936902),(1551,1108013066850320593),(1552,1117027962686062734),(1553,102814874558598),(1554,616567590146571189319584022696),(1555,999887088878043281),(1556,213857696276486),(1557,11812323467),(1558,1017936125694886031),(1559,9187586568371209437337),(1561,716158662683549838),(1562,74357904041852894002430098),(1563,1292624905967648790),(1564,37782510950181812616658984),(1565,1585320401322991648),(1566,106114751635609),(1567,309519768837001462063827255318),(1568,1121502422235340957),(1570,11843327642267988451354),(1571,139101174472872),(1572,1121502422705283232),(1573,9187586568371209511065),(1574,1108019113358573702),(1575,13557440685),(1576,139104060121269),(1577,65289410679054060817121425),(1578,1107989424464371878),(1579,9076888057641853968553),(1580,97318390063243),(1581,11806461178467179749408),(1582,9298023808193999020188),(1583,13651113095329869389874),(1584,9187586561774139834552),(1585,1540279456910983183),(1586,106690950599791403847639062),(1587,75264709069012260095205526),(1588,13872496542762008059929),(1589,26296202859679909463449626),(1590,2535600816706162261670368614023197),(1592,1585320401054203919),(1593,436896997509955606),(1594,9664471121),(1596,102815948218510),(1598,9335174032858675585177),(1599,9335174020214291865753),(1601,101717107900569),(1602,12654858277971051143182),(1603,129757070311563),(1604,1139547061408506029),(1605,134702188167317),(1606,138548934615101),(1608,119857236664347),(1610,981871590655615111),(1611,134702188298408),(1612,981886983952621703),(1613,66498483964537087903039633),(1614,15033565265),(1615,66498779112442267255906444),(1616,55617266144289887205113992),(1617,135251071098951),(1618,1062969372518490250),(1619,113648325319814054893781048),(1620,124259780731049),(1621,1121529912375197876),(1622,113643491624268673533354039),(1623,103916399558813),(1624,111829881506892948957519927),(1625,15168151725),(1626,1139533315969523885),(1627,8265010643114659086369),(1628,98967926169768),(1629,6862891410292029530143),(1630,10551974491763392094230),(1631,1094498969231794357),(1632,869297544567718041),(1633,869298093987963033),(1634,1008893188419747873),(1635,136905506963637),(1636,5608458770086332391440),(1637,711654513232846881),(1638,65287861012938631364616327),(1639,1121502421430018193),(1640,138548934877277),(1642,9187347838004714799261),(1643,85772108308513),(1644,1139513521471742109),(1645,284753715345052498618726211606),(1646,1089973376754573481),(1647,9298140900131283918875),(1648,118209782145162),(1649,6862873421734660751393),(1650,869289297358069913),(1651,86446239720617418101612566),(1652,117657945514073),(1653,1121529913046286504),(1654,9150296712868308394014),(1655,106115490054289),(1656,10551947454772330766350),(1657,86871887847449),(1659,8302034746649475285145),(1660,1135037413393408170),(1661,842273747645841542),(1663,76473708765680674817974425),(1664,12081045649),(1665,12987070831177367224352),(1666,869291496649851040),(1667,86871888822305),(1668,139100771713181),(1669,11812577422),(1670,869297544232173721),(1671,11584825526706189361181),(1672,11585118260681968443421),(1674,11409670279),(1675,136354475982937),(1676,106114214789273),(1677,981871590654828571),(1678,102816418193576),(1679,11812348043),(1680,102814136279178),(1681,7084198295981418356761),(1682,2332704912893258541233834354253850),(1683,56825306493165181198278796),(1684,9335052420824926757018),(1685,76471457997153916479946886),(1686,8191178614880561479833),(1687,1108019114163789971),(1688,1008889889078911009),(1689,869289296619839633),(1690,1139516821147476125),(1691,702645114417717281),(1692,616568497062287809880083726488),(1693,83572547919905),(1694,309521584070553915114117136413),(1696,515044717463179285298995609736),(1698,8302034753247350628511),(1700,12765561280206010277919),(1701,27808651527885493341773846),(1702,9335065933272942092441),(1704,851283145991192733),(1705,609134810942670958924837101590),(1706,36574286205931623916429337),(1707,869293695673041049),(1708,106113610784921),(1709,102815814008966),(1710,1441254689458290720),(1711,1121530462734835865),(1712,1843415),(1713,11621863147636018077725),(1714,123155771826209),(1715,9187577550726460014753),(1716,75264709082525807152660640),(1717,309512515282083774287235506190),(1718,11611193489),(1719,1139516820677722265),(1720,1139516821281702041),(1721,71636972226331059042861204),(1722,10551803340134145040398),(1723,9076888057641786810537),(1725,14027432106),(1726,76171071383316655280201876),(1727,12550742158),(1728,8302025739450220544153),(1730,8191223650876633850006),(1731,123159664853081),(1732,76473487305652255388516522),(1733,1139516819335487633),(1734,124258102993062),(1736,1139534413736353945),(1737,15168225463),(1738,113643639274792352479641625),(1739,8265145765399077544083),(1740,284752505349182113926925770781),(1741,1400667868462891030),(1742,12765664862997775466522),(1743,1139544860908789941),(1745,9335174027361587495093),(1746,8929070911222122463402),(1747,102262299353139),(1749,119860459298963),(1750,129757540466897),(1751,75264709168092000109895850),(1752,1121518915044114601),(1753,8302007725051442626717),(1755,708148856186404516949664170001),(1757,12550545543),(1758,36225154570923671082194280948292845616),(1760,66496823744058005826723980),(1761,139102919434427),(1762,12765583798203610259485),(1763,6899875010570680926342),(1764,859166961513258265664530341919),(1765,1837521980254511180),(1766,101716906614955),(1767,869298094256513184),(1768,284755528844462396549617623062),(1769,12550520967),(1770,37783212025546253091168285),(1771,11409891473),(1772,12550742161),(1773,2398324455051618361358),(1774,119860794843279),(1775,11807051219843796041760),(1776,15839543483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c5be806505c1 0x49c06181e90076 0x18fc17b831a85c3 0x150409380c303d2) (w 0xbde01d863d0a8a 0x4841e5823f0b09 0x3245ba80371732 0x84c2b889471492)) (q (w 0x150c3218209098e 0xe4406181e90076 0x15e02b812705ee 0x31c31e85f105c1) (w 0x30c01d8207071e 0xcf410442e1824e 0x102c32183bb1ad2 0x7a426785710c7e))) (q (q (w 0x18f42f581270186 0x28e417080570076 0x82217bc1270076 0xb8402b84cf14c6) (w 0x49c17b83910186 0x1ac20e8af480af 0x1d746bf81ad0a32 0x36241be83830412)) (q (w 0x94c21c87830f42 0x1ecc3e180771032 0x150c2a287710f5a 0x30e2a080570076) (w 0x49e0028c951411 0x1e743db8c690e85 0x282c02b42e18f52 0x6b43ae40c38186)))) (q (q (q (w 0x28ac06141ad8ee2 0x1fe201dc03b00ae 0x367a02bc32f0c16 0x105c3f240c385be) (w 0x1b5c335885d0902 0x229c54442f78f9e 0x1cca18dc43914ca 0x2ca218fc7bf039e)) (q (w 0x293c23f435d8666 0x34ba1bec6bf02b6 0x6fc3ad43918aee 0x10d63018b0287b3) (w 0x98a21dc3291639 0x13cc28d444d900e 0x9061208b9488b7 0x1e8439781b70ee1))) (q (q (w 0x1226060811888eb 0x131621c8dc91a91 0x13b65528b550775 0x4f42a48c0f12e1) (w 0x10e409a84e489e7 0x14fe3568d5c8a33 0x1dc44dd8bd30e8d 0x158e0028a188abf)) (q (w 0x1d343bb8cdf1275 0x173e01d883a8b7b 0x17961318acb1545 0x30822f8c205121d) (w 0x158a2f9cae3043a 0x33e42d040ef81de 0x15fc2478d388c6b 0x15fe18e8862891f))))) (q (q (q (q (w 0x19460eb85450341 0x2ea20f0c1e1184d 0x10440ce467b83ba 0x572345c08101d2) (w 0x15dc301839111ce 0x1ae62a58ada8d47 0x68c0d281d50821 0x1ae207dc54b01f6)) (q (w 0x180c50b46f383aa 0x1cde0f689668e63 0x94c31a8bd51781 0x2e1c18988648c6b) (w 0x23c41ac473b81a6 0x250c489435986ee 0x31246e747498ad6 0x1d5e16e81788e97))) (q (q (w 0x15f457288e71135 0x263405386451066 0xa401187f68ebf 0xbbe18982ee8ed7) (w 0x94c58389610c45 0x21046ba47738c86 0x12b419247859a22 0x1e1e1298960864b)) (q (w 0xbfe197860105fd 0x22ca300c5ef08f1 0xb4c11447958496 0x1e8e0758ad48f33) (w 0x28d23d4c4771ae5 0x2a8a3dac21b0c16 0x16123e4c37b0276 0x10fa117c23b045e)))) (q (q (q (w 0x7d467b443f8d7a 0x48c15282628d7b 0x1fbe05387a08fa7 0x9423f8cc4f0545) (w 0x6c437147f9840e 0x32e06581a09023 0x58e0b281631495 0xff20b2c65317cd)) (q (w 0xff615386970cae 0x1f0a40cc37b1489 0x141c1554435886a 0x140c282887e8557) (w 0x1e435c80089077 0x1c4466a407980ea 0x29c3c146b9999e 0x239c2778b3090cb))) (q (q (w 0x13be48283791546 0x15f4322803b0a99 0x15448c8155029a 0x2592434c3791546) (w 0x1dc443ac7bb093e 0x147c0fd8c9d023a 0x1ac0c8801b024e 0x243b5821d0fee)) (q (w 0x2afc16b84ef10d2 0x94c091816b06b6 0xde405389051546 0xea40d3829d0b22) (w 0x1e1c14c8209166e 0x3692093c2990412 0x29c09383ab04a6 0x12c2093c59106f2)))))) (q (q (q (q (q (w 0x29c2c88127048e 0x5ae07483da824f 0x6463a380d70f05 0x7ee3a280d70f55) (w 0x1eec0c887fb13ed 0xea64d987c286f3 0x1f0a277c51f08c5 0xc5c0c445918ba6)) (q (w 0x174e5c287c2862f 0x1eae096836d1a49 0x1eb2434ca030f85 0x2fd40c7487f81be) (w 0x223606f81351962 0x2942414c8290f85 0x35843a0486790ce 0x12ec53287ac8e83))) (q (q (w 0x12d4536489b893e 0x53c44344b58bfe 0x35fc58b8208914f 0x1f0a455c253152a) (w 0x6b43d042bd857a 0x80c5b68c1e916f 0x22ee02f8491182e 0x265a46cc0df18c9)) (q (w 0x30b45c18209055e 0x86c3698113189a 0x1b4e2bb83290c86 0x30d456885c70be5) (w 0x15dc1948643000a 0x24c41db87f291c3 0x84c2bb82c905b2 0xca43218c4d0af6)))) (q (q (q (w 0x23be12584928fe7 0x15dc3f98021192e 0xca43218c4d0426 0xb6459f849291e3) (w 0xed41db805f1262 0x84c2bb88f1005a 0x23c61948643189a 0xca401683b50921)) (q (w 0x24162bb85410076 0x241e2bb8a8d0921 0x23a461289050af6 0x23c42348c35000e) (w 0x190c4708c4d0426 0x15dc2a0803b0652 0x29422bdc6d31416 0x37c0358c2d186e))) (q (q (w 0x1ca459a82088da7 0x1ae460148f190fa 0x1ae62a781a71996 0x11fa482c29d1441) (w 0x17464f4909893e 0x10ac1f980531676 0x190c2bd86f480a7 0x243e5ba85610076)) (q (w 0x8ec19a8cb90b45 0xf7421884010816 0x8ec3f84915921e 0x1fc61ee84310802) (w 0x1fc45c4892700f5 0x15042a28643185e 0x2454487823b0a86 0x100420589f08fe3))))) (q (q (q (q (w 0x243e3218bcd0862 0xb9408d801d0241 0x2f34531890f0bee 0x158401d8643185e) (w 0x2ec200ecb750aca 0xcd43f88209043a 0xfba487c01d067a 0x20c68542498492)) (q (w 0x243c2a282090492 0x190c51884310816 0xcf419a87f10076 0x15dc4984249803a) (w 0x1504321861d07df 0x15dc60f461d8a86 0x2dd432182490c3a 0x2d5a00ec01d0a86))) (q (q (w 0x6b442b42498112 0x1dc404a87a10f06 0x2b3c042817b06c2 0x347c5ab886b0416) (w 0xa5c1258b3d1ada 0x8241248119019e 0x15942ae85450a82 0xc142b08a63003a)) (q (w 0x150c197833b066a 0x2e5c13a8d1e810b 0x150410485a71b5a 0x2542bc8d6c812b) (w 0x21423b86210412 0x10b432183350776 0x1584531801d0856 0x298c5ab8208810b)))) (q (q (q (w 0x17dc23b81210112 0x15843218c2f0076 0x2262b2801d010a 0x30bc04485ef1675) (w 0x15ec00e8643010a 0x2162af87a0803b 0x1004104824b0b5d 0x158437a823f0862)) (q (w 0x15ec01d86431462 0x9ac3a5408996ea 0x22fc6ee88f0812b 0xa7c1d785650a82) (w 0x15842b289170412 0x7aa124c0890c86 0x74101833f052e 0xf2a0f5c2490112))) (q (q (w 0x150c3218585153e 0x82411f8231046e 0x15ec518808903d6 0x1d72044c03b0c86) (w 0x1d1c3d98783126a 0x5f40f5c7710f8e 0x11e421984590172 0xec2a0857b1676)) (q (w 0xb6c16e85650aba 0x151400e85430646 0x9262b0808905be 0x1e843d98d6b0f25) (w 0xa2403587710f8e 0x23046bd857904a6 0x10c4206818312d6 0x157401d85410be2))))))) (q (q (q (q (q (q (w 0xccc10383050aca 0x151400e82db05ba 0x22416f862107ba 0x22612485610c86) (w 0xec2a08a111181 0x377445f8a2e8493 0x1e1c3fb82530412 0x9242c785790a82)) (q (w 0x224312862700ee 0x19ca124c6430ac2 0xe84549831904ca 0x1a94285839f0c5a) (w 0x1f3c04b836b0e2a 0x3540d984390cd2 0x1ecc04289bb0f26 0x1dc43e387a10e8e))) (q (q (w 0xec2a182490f5a 0x18942ea801d0a8a 0x1f0c32185610112 0x9c403d401d8a82) (w 0x741d88917075a 0x158404486250aca 0x1c7200ec57b0c86 0x1ce203dc7210366)) (q (w 0x1ee03d81c9036e 0xa941828bd91685 0x26ec3c989411ad6 0x1cbc03781b70f8e) (w 0xec00e85410f66 0x2262a287710f42 0xfba0dbc38503d5 0x203c2a185410c86)))) (q (q (q (w 0xec2b2801d0112 0x15cc037888c8393 0x1ecc3c9872f0f06 0x150c3d685411b5a) (w 0x15940448849014e 0x1dc40e487c30076 0x3672044cb750a8a 0x19ac452885d02ae)) (q (w 0xa941ac41578cd2 0xbc423a875d0246 0x82c5288cf1031e 0x1bf44a3866f0d2e) (w 0x2eec6bd85b90862 0x282c06f85730f86 0x94c3c186350e8e 0x1eb44e886430112))) (q (q (w 0x151401d872f0a86 0x1f0a0e4c72f00de 0x72421c82499416 0x1f142a187ad0112) (w 0x93c51741c9803a 0x1f2a14fc207117e 0x1dc0e4caff0392 0x1f3c17a40898112)) (q (w 0xc8e53c800885eb 0xec2a088ef1181 0x26ec1b5835086b3 0x168c44f82430f26) (w 0x3244408d7d0f42 0x277c3a3875d00a6 0x195c36286cf13a6 0x10e42dc86fd0df6))))) (q (q (q (q (w 0x1f1c3e287c31776 0x2cec2bb87ad0f66 0x10ac57f83590ae6 0x15742b2801d0112) (w 0x7601d85430a82 0x14e4d485e91591 0x634210841b12b1 0x22606a84a905ee)) (q (w 0xd6621486930dc5 0x331a1c2c8a30f85 0x16d416243dd8aee 0xfbe2fd87c2858b) (w 0x1f0a157c2af0f85 0x178c3e142b5856a 0x10ae2f387c28803 0x1f0a22cc5cd0f85))) (q (q (w 0x15dc3e144798b96 0x15762da85f48a17 0x1f0a2afc5b50bed 0x17143e14561900e) (w 0x115e2da84568acb 0x1f0a2bbc5df0f85 0x16d422844418882 0x11562da845488a3)) (q (w 0x1f0a227c44f0f85 0x16d416045af8c06 0x16e62f087c28583 0x23f215dc2bb0f85) (w 0x16d437a45c58b6a 0x173630387c28b97 0x27822efc9a90f85 0x1f7c3e145e18b6a)))) (q (q (q (w 0x11a623487c28bc7 0x28322f3c5b5141d 0x24c43e145e98b6a 0x14762da851c8beb) (w 0x29fa2fbc5b51491 0x16d434245fb8b6a 0x8601087c28c07 0x2ac2303c9c90f85)) (q (w 0x16d4239461d8b6a 0xb601687c288e7 0x2f12316c5b51775 0x16d45ef46858b6a) (w 0x1bd656887c28d27 0x2a023a5c9f50f85 0x16d404d47cb8b6a 0x1f7e4cd87c28137))) (q (q (w 0x1f0a3f8cc350f85 0xb343e145a58b4a 0x201e5ac87c2859b 0x1f0a15fc2bf0f85) (w 0x16d4653480f997e 0x21ae2da8c889093 0x3372446cac90f85 0x16d462b48a38b6a)) (q (w 0x23f62da8a5c91e3 0x1f0a487c5b5140d 0x16d46bb45c78b8e 0x24662da8da4922b) (w 0x1f0a493c5b5145d 0x2743e142b38566 0x24c62da8d88813b 0x1f0a49aca430f85)))))) (q (q (q (q (q (w 0x16d450444e789ce 0x131e2da84c6926f 0x12c22e0c5c10f85 0x29543e144b18b6a) (w 0x22d62da88b4927f 0x1f0a4a0c5b519fd 0x32ac3e148e991d2 0xb2616487c29287)) (q (w 0x1f0a194c3290f85 0x10ec3e1496199d6 0xe461c887c28877 0x1f0a276c4ed0f85) (w 0x16d42b146a38d46 0x1cc639887c28ac7 0x1f0a077c5b501dd 0x16d4161444d889a))) (q (q (w 0x25965cd87c28587 0x1f0a4b3c5b51755 0x16d40fd4979989a 0x238647087c283f7) (w 0x1f0a3f9c7f30f85 0x15ec3e14907920e 0xa7e2da829e8af7 0x1f0a029c0530f85)) (q (w 0x116c35843dd87ba 0x15ac0e4857088b7 0x16d612d83a08393 0x190c16f8c9705f9) (w 0x180a358c207040a 0x9bc1c2864300ee 0x1ec23e1c21b0496 0x1b742df85570872)))) (q (q (q (w 0xe9435286ab0e36 0x5e41b881c3117a 0x15240ca87ad193a 0x2dc05687e90a8a) (w 0x15cc3e18bed14f2 0xa3414b827104e6 0xe1414582850b42 0x86c053826f0496)) (q (w 0x2b5418282a50fde 0xd343328790874b 0x1a9435586990dba 0x14ec5608371073e) (w 0x1eb41e58d31076a 0x29e43f48545032a 0x1ff43c9453b8486 0x13462688c528ccb))) (q (q (w 0x32923e1c1cd1a45 0x8222d8c5b10b5a 0x2a5457b899397c6 0x34f24cbc253112e) (w 0x112c4ed499b861e 0x358c35a499f8296 0x1a940ad8be68d6b 0x26a62bc898c9347)) (q (w 0x155a4d6c95f050d 0x1d842848a97013e 0x27e3cb87bf0f4a 0x16dc43cc87908f9) (w 0x1d1a4d8c509094e 0x3e449d49b3839a 0x26f612384b081f3 0x85e1e482170b09))))) (q (q (q (q (w 0xee41da84bb0bed 0xeec206894a937f 0x2b943e68ac09297 0x252c1dc84b308e2) (w 0x24f42b68651033e 0x75c2a2813d0a42 0xa6c03e828888e3 0x1ca410446518426)) (q (w 0x1f3614e807d1236 0x26044ae493d89b6 0x3240ba86629297 0x1940468d8082eb) (w 0x2ad2046c03906de 0x3562331c3ad1a32 0x26b41444981834e 0x5d408c49ad9a02))) (q (q (w 0x14ba0bac06512ba 0x102c31f452f83da 0x271601d83831a9a 0xea24e4c50b0c69) (w 0xc7c3d249d18076 0x274e29883ba863f 0x1e2c3a981c70f21 0x27865b887b093bb)) (q (w 0x185618787dd0c29 0x5e176801705d5 0x2b7238bcae90e2d 0x13143b043d587aa) (w 0x1d0a3a9c7590ea6 0x1d4c0d4873d0636 0x10b429e8a71093e 0x1d0401d896b034e)))) (q (q (q (w 0x1eb40c380a70f06 0x211c0c289f3024e 0x6140c3851f0a02 0x10b60c281871ac2) (w 0x14d4535838d196d 0x25d2216c185085a 0x25f41538a65060a 0x1dc43c987b31b0e)) (q (w 0x338c3c8473d824e 0x1cf606b873c8ea7 0x1f763d680a70f06 0x10b429a852b0e8e) (w 0x14d44d987ba92d7 0x25d4448879e92eb 0x1e24b5c53512d6 0x1d1c3cf87c30a96))) (q (q (w 0x25ac29a81a714d6 0x3ee07d80088f87 0x3ec30489e50011 0x1bcc22b854b1a6a) (w 0x3ee4b5852b0a6e 0x2e8c02787570195 0x1bcc4be80fb0272 0xe344b581a70a96)) (q (w 0x1e2027c42d0ee2 0x1f0c698854b034e 0x14d44b5804f14d6 0x1e60e683d8809f) (w 0x1d1c03c8b9d0f3d 0xbb43e984e080f3 0x1b043c58697114a 0x4245c5831b0d8e)))))))) (q (q (q (q (q (q (q (w 0x10e44eb87830d66 0x127c48989110f5a 0x208c0de8727111e 0x18ac3aa873f108e) (w 0xec2a789f30a02 0x13c03c851f0a62 0x1f45728d408197 0x1440d040fb9012)) (q (w 0x69c03e8d410122 0x24ac1f18b3b0076 0x211c69b807913e6 0x1e429685310196) (w 0x244407d4051809e 0x211c4958b3b07c6 0x144053804f034e 0xc6a028c5310a5a))) (q (q (w 0x4b406b8a7b0216 0x32e0de872e8123 0x144065804f0eb9 0x14621687710e8e) (w 0x335a065cccb0edd 0x13e02887bb009e 0x1cb43a281bd0eb5 0x35c41d6405197fa)) (q (w 0x23c0e1804f034e 0x23e02781a70386 0x13c0478d911add 0x53430e40fb834e) (w 0x20bc0b580088637 0xf6629681a713a6 0x5be071816f033d 0x284c118898d07b2)))) (q (q (q (w 0x8244e984cd007a 0x14b401d804f034e 0x2bf4615403d811e 0x2410282a307b3) (w 0xf661ec800887c7 0x233c07480e307c5 0x274c266882f07be 0x23c01e852d01f6)) (q (w 0x2201ec1a7009e 0x5aa0b7c20702de 0x1fc436416b800a 0xf6c07588c501fe) (w 0x284c0b5816f000e 0x274c266882f07be 0x69c07d803d040e 0x23c296803b009e))) (q (q (w 0x196c0d38870807b 0x20b40bb40fb807a 0x13c0d3833707be 0x159c07d803d0cb6) (w 0x196c42386bd011e 0x23c01d8531007a 0x2ecc08d403d809e 0x3ee31b88f2811f)) (q (w 0x322c06680af0b21 0x822057c47705ca 0xb5416040cd9706 0x46c0cb8c1281ff) (w 0x31c53685ef05c6 0x190c31285450a92 0x5ae03e8c33135a 0x38c2af80af0235))))) (q (q (q (q (w 0x10bc1dc895f168a 0x189431385450af2 0x23c4b9416f8c86 0xb94509408f83b2) (w 0x24a088c4770222 0xa241368b3f02de 0x82468088f7050e 0x48401c86271706)) (q (w 0x189403e808f0222 0x2302088c1d90c86 0x104c2cf41218a92 0x9f40908093080e) (w 0x189c2bc8bad00fa 0x26a400440938c86 0x81c53680931602 0x23c07180e90222))) (q (q (w 0x1f42a586270c4a 0x822047c64303b2 0x33a41bc4093812a 0x4463dd80958f5a) (w 0x69c090c54b014e 0x15142a481d503b6 0x5de254874682df 0x1442a485450241)) (q (w 0xd7410440518a8a 0x1b7a090c16f0d26 0x4843df81d58bae 0x10e404887911816) (w 0x1ec43ad87c10e8a 0x151445e854b0f5a 0x29c3c180510a92 0x29c04a409199ae)))) (q (q (q (w 0x2442a485450a96 0x25660581208123 0x1efc04a87ab0f21 0x1f043a2843903aa) (w 0x2443d887810eb6 0x152c05387ad00a2 0x1462a48545117a 0x34646608af70411)) (q (w 0x2c840e285568123 0x1e0a04ac7c10e6a 0x1b5c04a836d11f6 0x4b436886c90cae) (w 0x1d7404ac4391512 0x24f43c987b3014e 0x151445e80510122 0x15240b7854b0f5a))) (q (q (w 0x1e0c0c88a8e80a3 0x8fc2c283bd0f26 0xa645b783b1060a 0x190c3498be30426) (w 0x1eb40b780511ab2 0x2462a2854b014e 0x1a543628a650f65 0x1e0c3a380d717ce)) (q (w 0x1f245b783050f26 0x2441048c411566 0x5bc0288d5910de 0x15142a580a70f5a) (w 0x34643a340518a92 0x82455787468123 0x1440b788710122 0x1e0c39e83788123)))))) (q (q (q (q (q (w 0xccc0618b6f009e 0x29c3d68387075a 0xce44414121820a 0xcde4be824d04db) (w 0xef458286510ea5 0x8fc2c2878306f2 0x9b41a28b6f0462 0x49c05387ad060a)) (q (w 0x151409083370c86 0x4140c285490a96 0x9b60b780510122 0xeb41d8838b0cd9) (w 0x15240c2812104da 0x152c028816f0a8a 0x35c5f340518122 0x11f2048c7810f22))) (q (q (w 0x1b2442e86d713ce 0x21e455441218d9a 0x48426f8415083a 0x30cc004416f8872) (w 0xa3403e8a9f1a3e 0x9b6513880d063e 0x137c06d80e11289 0x10e40ad86c917ce)) (q (w 0x1ad43b0826d0d4a 0x12942508877054e 0x1442a5816f094e 0x5ba136c4390a8a) (w 0x14413687a5094e 0xa9c1b5883482df 0x5bc3c0879f0f7e 0x1442a28321066a)))) (q (q (q (w 0x822136c439060a 0xcac0758229074a 0x15140b787ba81d7 0x100c0bf875c82df) (w 0x9c41398199032a 0xa1414585a3012a 0x15144c6826f1ada 0x32c204ac5490496)) (q (w 0x1e0c0bfcae1119a 0x124c2b980950416 0x1eb42a482090496 0x3ac0b7833d0a96) (w 0x152c3d6830504da 0x25428387ba812b 0x15243d987c70a8a 0x16c204ac7930e8e))) (q (q (w 0x82433285ad1026 0x5fa075c0510a92 0x1e0c58a816f8ae6 0x152c3d685490f66) (w 0xa2c02c8c4e82ff 0x9d431f817f0416 0xcbc0758cb90a92 0xd8c19e8335060a)) (q (w 0x3ae19e83350412 0x18ec2ea8dbd0f41 0xa34104827504e2 0x5ba0bfc0510a92) (w 0x1e0c5d88b150416 0x3ac0bf82090f66 0x152c3d683050a92 0x1d1c19e8335065e))))) (q (q (q (q (w 0x269a075c0950f26 0x105420e819d019e 0x48427084df0246 0x1eec3d98d170872) (w 0x5be2a485450a96 0x17c428081d900fa 0x9c4342417f8186 0x5fc1a08209182a)) (q (w 0x8220bfc051046e 0xcac136c21b1762 0x2af42cc868484df 0x9ce13783411952) (w 0x66c004892f0911 0xa245bc85850102 0x8c411f823d03a2 0x190c46283410726))) (q (q (w 0x144139826f0a96 0xa142cc85808463 0x9d6233845084e7 0x29342cc85951339) (w 0x2f40cc8137050e 0x15142a585490c86 0x9cc10e83d901c6 0xb7413a82050a96)) (q (w 0x8c406182d318a2 0x152c3d6854902fe 0x25604a80eb0e8e 0x3ae11483571165) (w 0x94c1438c5d1231 0x8c64de820882ff 0x65c0cc80eb02fe 0x2cac47f80510276)))) (q (q (q (w 0x1a946ae87a081d7 0x82c3c182eb02b6 0xe6403e8bb10386 0xc145e4817f159a) (w 0x23fc1b082a506be 0x3ac2a280511656 0xd7c59588ff1aa2 0x21cc427417f81d6)) (q (w 0x2cac47f835f02fe 0x23fc5958d1d01d6 0x15d45204095812a 0x20ec1d986750dfe) (w 0x1afc38d847d077e 0x141c3d684390c1e 0x3272075c5050a06 0x28b42a282090ca2))) (q (q (w 0x3ac36b85590f8e 0x1eb454d85010a0e 0x1b643e340eb8a96 0x3ac12384b102ff) (w 0x1ecc2a587a30f5a 0x3ae2a285490f76 0x23e0ec816b011d 0x124a0b5c5ed0461)) (q (w 0x155c36b82530cb2 0x17540b587c70a0e 0x151464e87b30872 0x1eec2a4854b0f5a) (w 0x127c3128a63011e 0x151432187a301d6 0x24bc0408d7e81d7 0x5ae2a58a630e06))))))) (q (q (q (q (q (q (w 0xa8a118c0811ba5 0x1f40ca8271165a 0x9ce12987f7050a 0x2c5c1f9819509a5) (w 0x9cc1098209117e 0x2afc54a8361015a 0x94c0048d9701c6 0x9ce2a2854b0a92)) (q (w 0xc6c02880eb0462 0x5ac6a840eb8f46 0x9cc0e185f11546 0xa14040807d0332) (w 0x94c07580510fee 0x3ae2a287a30636 0x189c3b98bc90f95 0x241398abf0c46))) (q (q (w 0x3ac1098579043a 0x15243218253165e 0x1d1c3d1831b00a2 0x48427040eb812a) (w 0x36c4a941218872 0x1be42418cb101c2 0x1a741f5841d0d8a 0x10e41a98b510d3e)) (q (w 0x2a7465840db854e 0x8c62a487b282d7 0x9ce3c98a970eb9 0x1e443c089e101b5) (w 0xa9c1b4877a84eb 0x1b4432b835306a2 0x1d743c9812d02ce 0x9d412187ad0872)))) (q (q (q (w 0x1e8c2a48243063f 0x8c402880950a8a 0x152c08280eb0f5a 0x124a19bc1d10657) (w 0x189c1518579162a 0x129c41e43398c86 0xcf628484391362 0x2a6a1a2cb23013d)) (q (w 0xcf41a28339093e 0x1d7428482870872 0x14404a8549067b 0x152c08280eb0f5a) (w 0xa2c0e881a70462 0x15140ca833711f2 0xda46228ad8868b 0x1e04396875b13c2))) (q (q (w 0xa341a2879f0f22 0x6540e88337050e 0x1e8c07580510a92 0xcde08280950a8a) (w 0xce21a2c5450f75 0x1a543628a65093e 0x67419cc0cf05e2 0x82c10e80090272)) (q (w 0x152414588f91866 0x4143d68051012a 0xd4619b82310a96 0x11421abc5f10581) (w 0x38c06080bd0992 0xce205ec54b0a92 0xa2c47c819d0416 0x1eb42a480bd15fa))))) (q (q (q (q (w 0xd5c19b82310a96 0x41404a80eb0f46 0x6641a840bd80a2 0x23e419e40bd817a) (w 0x152c3d685490516 0x8c408280eb012a 0x1442a281c3068a 0x1b3c0b3875c8673)) (q (w 0x2c042b98cb10df6 0x190c34583390502 0x1eb411884390a92 0xcdc2a5810501d6) (w 0xf545234339868a 0x2bf4060811b022e 0x190c040819b0502 0xd4625387c4867b))) (q (q (w 0xbc434a86c514ca 0x87405f819d019e 0x2f419e828b0416 0x8c404a82a70672) (w 0xcdc2a581050f5a 0x1e8c3c140bd868a 0x1e4c05e8105012a 0x2205ec10501d6)) (q (w 0x3ac3c9433984aa 0xcc65c433d820a 0xce08d811f018e 0x1bf423e8ca30b7d) (w 0xa9c1a986570d8e 0xd1621c849f0f06 0x2ac0ae80330671 0x48c02d83450236)))) (q (q (q (w 0x1e8c2a48643033a 0x41407587ad012a 0x9f412182310a96 0x3a419c403384fe) (w 0xcf4019827f81c6 0x1452019c337017a 0x127c3c18a65054e 0x47c5e78240817b)) (q (w 0x23c31383370066 0xce608280950c86 0xcc0ec802f023d 0x254040821d0512) (w 0x2fc0ae433d820a 0x25cc08d805b0156 0xd162a481d900fa 0x2e9c00480c1063d))) (q (q (w 0x152419b80330236 0x14404a85450f46 0x152c08280eb0f5a 0x9fc19e82430462) (w 0x254075833d068a 0x25b218fc27f020a 0x9d406d89dd1636 0x48c02d8009026e)) (q (w 0x161202dc2430872 0x1f414181170482 0x190c0e88c330182 0x277458d8a9a84eb) (w 0x1f44b9433d8f22 0x2e9c13a8008868b 0xd1419b80330656 0x1442a4892f00b6)))))) (q (q (q (q (q (w 0x8c42a580eb0f5a 0xc7c3c1849f04fe 0x41404a85450f46 0xbc650868a80b7) (w 0xa240198d0103b2 0x9fc02d8081043a 0x41407580950a92 0x9d60408d1480b7)) (q (w 0x59a13fcc330cf9 0x1d743c18665107e 0xc7e21c81678f26 0x48c13f81670f75) (w 0x1d7213fc43912e6 0x1eb418f8793025a 0xc7e2a287bb0a96 0x5ba195c0bd0f25))) (q (q (w 0x2e4c045817b0a02 0x152c3d6832b011e 0xa1c0ec828b0416 0x33c0cb831f018e) (w 0xa1c0198d0104fe 0x8c402880950f46 0x152c08280eb0f5a 0x22e2a2805b04ea)) (q (w 0x237403f80c10011 0x23e03e81950336 0x5be3ae8a970f75 0x1eb421c849f067a) (w 0x1e4c253816e832b 0xce464e809f0f76 0x2af404781c3032a 0x22c03e819b0066)))) (q (q (q (w 0x8c421c805b04ea 0x41404a80eb0f5a 0x152c02885490a8a 0x16e40b81108067) (w 0x7ec186853f0d8d 0x1eb440b879f0f02 0x15242a5805a8117 0x16e2a2803300a2)) (q (w 0xc0a047ccc90e59 0x2d045bc82d30e1e 0x14ea04ac6430436 0x2b445883930d0a) (w 0x166411f88ff054a 0x25410482a10012 0x1c3c0408199185a 0x2de41448bb1060a))) (q (q (w 0x152410d8b41109e 0x1443f780330a96 0x27f4136409f80b6 0x16c04f898b0436) (w 0x27e2a587ac80b7 0x1eca04ac09504d9 0x1c3c5eb80eb8872 0x152c10d8b790b02)) (q (w 0x156436b871b0a92 0x1440198817193a 0x5be2a287bb0a8a 0x361c0b7898b0129) (w 0x1514019854b013e 0x84c6578aa282df 0x16e02d813b1132 0xa9c36d81911615))))) (q (q (q (q (w 0x32743c987830ab2 0x190c1098d390af2 0x5ac2ac4195902e 0x15cc64e87930f06) (w 0x10e40ca8289185a 0x15620b5c7ad102e 0x35c2148be70d1e 0x1d0c1f2878f0e56)) (q (w 0x152402d816b0efe 0x1eb42a28033102e 0x16e028816f0a96 0x1dfc17080d706f9) (w 0x1f6c36b81090f5a 0x6446e8416b8db6 0x1eb4214855902d6 0x1b0c28089d482d7))) (q (q (w 0x10e436c80d70e6a 0x1cac39987230e4e 0x4243d6874702d6 0x205c2a48ce900b6) (w 0x5bc2a585450066 0x1a5c048405b80a2 0xc340fd86c70116 0x1d143d687810f3e)) (q (w 0x152402d8d870117 0x5bc2a280510066 0x35743c7405b8a96 0x37445c583e517ce) (w 0x1b8434b86ad01ae 0x1d1c2ac86d70d7e 0x15243d687830116 0x327424f8051102e)))) (q (q (q (w 0x1514019854b00b6 0x2d0419680948123 0x152c02d84d70122 0x361a02dc5450066) (w 0x246019854b0a8a 0x6443568a1b15a9 0x15646e886e1019e 0x1eec3d987470f42)) (q (w 0x205c2a48c9d013e 0xa342a280510066 0x1caa02dc09100b6 0x1564214841708fa) (w 0x1a9435586bf0dba 0x74c08840918746 0x15142a58549034e 0x1e603c8110812b))) (q (q (w 0x27ac4a3803101a1 0x9d42f9859911ea 0x190c6808009043a 0x1e409b813900fa) (w 0x1514028803300b6 0x9d2018c5490a96 0x27aa04fc0090b32 0x27c556827d13fe)) (q (w 0xc42f68a6f0c76 0x1e41c78139026e 0x15142a48095033a 0x152c680803300a2) (w 0xc602d807d0c86 0x9f403289570b0d 0x190c5ea88c10922 0x35c0b24095852e))))))))) (q (q (q (q (q (q (q (q (w 0xa9c1a987470d3a 0x1a7437c8cb0813f 0xa9c04f835307ca 0x2413a82430f06) (w 0xcc02885490ae6 0x1e4c04a854b0f5a 0x48c09d8139026e 0xcc2a481d3033a)) (q (w 0x1e4018805b00fa 0xcc02885450a92 0x152403c40318a96 0x27e2a2854b00f3) (w 0x1f40e980bf0339 0x1440188a9f013e 0x8ca018c05b0066 0x1045938069076a))) (q (q (w 0x1a654f82891692 0x152c028854500f1 0x297c3d940798066 0x127c04fc783054e) (w 0x2dbc04f40d18f5a 0x1ee204fc7930f5a 0x1e7456b83e5187e 0x4440bb8a5e8223)) (q (w 0x368c3dd8783054e 0x15cc2cc80d1013e 0x15142a487930f5a 0x27ac53741118a96) (w 0x2544ff838f0273 0xa2c3e481110b02 0x64c06780510a92 0x340403c80330062)))) (q (q (q (w 0x16c03e86430a96 0x3460688d388277 0x27ac556858d0ae6 0x190c1c785ed0c7a) (w 0x15cc2bc80d082cb 0x33c0b280950c86 0x25613e8d0115ca 0x27c068c5731559)) (q (w 0x9f454a8793012a 0x15242a28d010276 0x16c328807d00a2 0x2b940cb8193019e) (w 0x1e4019854b0062 0x5f431982e6812b 0x44445d859f071e 0x2cc0548197019e))) (q (q (w 0x1524020806507e6 0x190c32882091032 0x2a7c5a4810100f2 0x1f404a82870326) (w 0x152c0188ae500b6 0x27e02880330686 0x123c1c7858d0271 0x2064088809f0922)) (q (w 0x2d24020820900ca 0x25454f82870202 0xc4067819300f2 0x1442a4807d0ca2) (w 0x16c01986430a96 0x2b9c38787988063 0x35b4145820904aa 0x190c10d807d0ca2))))) (q (q (q (q (w 0x275c020c03100b6 0x16e020864480a3 0x52455f82830bb9 0x52454a820880f3) (w 0x84c10e82530012 0x378204ac0510636 0x16fa04fc9ef01f6 0x3ae352871b01d6)) (q (w 0x5443d0830f073a 0x1641dc85e081f7 0x15543dd405987e6 0x1e82080c6ab0dba) (w 0x47424f81010742 0x23cc277850103fa 0x15cc07d859700b2 0xa8c11b8239013e))) (q (q (w 0x2b405d819f034e 0x98c1b182a5159e 0xa3418d8149157e 0x1f1403e825319b2) (w 0x94c3fb82750012 0x17f418d80411132 0x1eb404a80510f06 0x221a02cc05b024e)) (q (w 0x22740a68ae503b6 0x27e13a8008812b 0x94c3fb807980f2 0x29c020809510f6) (w 0x2044cb409591da 0x5245514095812a 0x3ee03f80810012 0x13e404580910f41)))) (q (q (q (w 0x7440b98b6f0212 0x2cc0cf81a703ae 0xd8449b83990586 0x225c3d6828d152a) (w 0xa1402d860b0bfa 0x20404a80590082 0x16e12980fb00fa 0x1792045c2811781)) (q (w 0xa040458caf1b8e 0x1f402d82130506 0x16e04a80590102 0x5c42f282751129) (w 0x22e1bd82d504a6 0x22e0458d7f0411 0x94c3fb825700f1 0x25402d80410116))) (q (q (w 0x16342e5405980b2 0x2fc0344079876e 0x1f43288a9f1a3e 0x242c3d34069853a) (w 0x20dc62d408b86e2 0x25625e89e88123 0x3ee2a08521169d 0x1b2a080c377075d)) (q (w 0x1e82088c7d7026a 0xdc43c541398376 0x1814104408b8116 0xee41f685e88277) (w 0x59606b82ee82a3 0x2f020b5c833024d 0x5040be416f995e 0x2ed45e041718a4a)))))) (q (q (q (q (q (w 0x2c4c36a820882ef 0x16bc4e482530e96 0x14042a941938a16 0x65e1b48d0e832b) (w 0x173c4e284310ad9 0x66629a803b1252 0x15a20cdc21d0869 0x171c3f941c38af6)) (q (w 0x16bc28586f50fe2 0x8241ee890683f7 0x9240fd800711d2 0x8d421d83a90076) (w 0x86c0cd84350bc6 0x16b42ef419b886a 0x8541798c9718c2 0x10141dd89ff070a))) (q (q (w 0x15a20fdc50b0b5e 0x1bd431a803b0c66 0x1c3f8845303f6 0xf5c1e283f30bea) (w 0xe142d783bb07a6 0x142c20284ed059a 0x15ec2e641fb8336 0x7ec234893f0b8e)) (q (w 0xb2118c50b0b5e 0x8ce2d982030b2a 0x11041f980030795 0xedc0cd8405059a) (w 0x1bd211ac50b03f6 0x12645d082f90c6a 0x16cc11982030652 0xedc20284ed070a)))) (q (q (q (w 0x142c2d781fb08d2 0xb346d582350462 0x19120fdc50b080a 0x16bc0fd82318076) (w 0x8ce2438b5c83f7 0x177c46b861b0059 0x142c2d7823308f2 0xb60e189d10336)) (q (w 0x36b402f8869076a 0xee402f419b8a16 0x181a02fc50b0336 0x17c2cd89d10772) (w 0x102c016419b83f6 0x66c02f83bb081e 0x27441da8606805b 0xb40fd805f0b36))) (q (q (w 0x294327843e805b 0x37c210807100e6 0x1dc44c78a511356 0x28425082a880bf) (w 0x2bcc28b8aef12d2 0x1de43c08751008a 0x1b743b8805f0f12 0x1aac3e7815b0d7e)) (q (w 0x1e8445b839f0d4a 0x33202fc7ad0116 0xa24134893507ba 0x20a43d340a18516) (w 0x12a44e58d030866 0xa9415383290f36 0x194c42e86d705e2 0x215c33587cf0212))))) (q (q (q (q (w 0x1cfc3bd80d3147a 0x4d40c28a6b0f3e 0x2963c5879d0fde 0x1c603881330315) (w 0x66e5fc8a951a01 0x15320e1c5430e6d 0x1f640c541fb8652 0x8d603b87928467)) (q (w 0x186430b85d90dd1 0x9262f783ba8473 0x219a12bcb630fed 0x2ec4143820b00d6) (w 0x252467342698496 0x62213ec34b1a36 0x28744cc427f9292 0x15143b642818a16))) (q (q (w 0x1d0c56b81b30f62 0x6c43b442a18f3a 0x1ee03d873f0e4e 0xcb410a8a3b0b09) (w 0x9fa10ac58f0c86 0x27bc10442a9826a 0xb0e19482b31422 0x1ada166c13d171d)) (q (w 0x142c3d742d5837e 0x1f145bb879285c3 0xb9e3e387a10f06 0x14e029842b1119) (w 0x142c1ee88ef0411 0xbbe2a488070b4a 0x2b42d08d7300bd 0x241258cb3060a)))) (q (q (q (w 0x135464b86270ac2 0x16e41dd85d30b1a 0xfb427484f109ea 0x142c4a180210de2) (w 0x8619486430b4a 0x9ba02fc5410f75 0x81432188f1122a 0x2bc4357872e84df)) (q (w 0x15242a387711a2e 0xc8a17cc54100be 0x321c1428287043a 0x82412585ad196a) (w 0x33442a48c7f14c6 0x32742ac8557093e 0x17c2a08549198a 0x15243b8431f85f2))) (q (q (w 0x1c9c15281968647 0x33c07e80a705fe 0x49465e8d75131e 0xbfe39287210e3e) (w 0x1de4195c32f15a9 0x1b8c5288d75019e 0x195c17f832300de 0xbe418f86e10cde)) (q (w 0x1eb42a08cc500be 0x1d42191c5490a8e 0x1b8c52880cf0656 0xbfc19185c900de) (w 0xc7c370866f0cae 0x1eb426e805f05f2 0x15042a48cc50a8e 0xbe66db85c880bf))))))) (q (q (q (q (q (q (w 0x1bc3718d750f19 0x1eb426e82f90ee2 0x150402f8cc50a8e 0x12a42ac42f98a92) (w 0xc7e3d687bb05ff 0x1b5c18f84290f75 0x33a42ac431f8f9e 0x1b5c18f87450852)) (q (w 0x331402f82f90f9e 0xbe62a485410a8e 0x31b218fc41710c1 0xc7c3d643238a2e) (w 0x1c7c09280d512c6 0x23c38e87250e42 0x331402f82f90e5a 0x151c3d685410a92))) (q (q (w 0x217420b8326811f 0x23643b841258cd6 0x7c448242f98ab2 0x1c406e883a863f) (w 0x2cbc473861c8657 0x1ac09188aa865b 0x1eea19bca51131e 0xce6280851f0b6e)) (q (w 0x37641af8a951aa1 0xcf61298dbb1846 0x46a1a1cd5b126d 0x12f40f4885b047a) (w 0x93c493423d8182 0x15e44ad424f86fe 0x35fc3fb8be9147e 0x239c02e8055053e)))) (q (q (q (w 0x1e8214fc3430012 0x199c0c54343853a 0x1f1c3b881ad191a 0xb3c1ff867286af) (w 0x1984646835702d2 0x254411386690e2a 0x1a946ef875d0f8e 0xe6c3b8818b0f9e)) (q (w 0x1a946ef835704ca 0x1dc41cd818b0f9e 0x99c32685a8844f 0x28c00883f90092) (w 0x277c27181690c62 0x1b2433087150312 0x143435286a70f9e 0x377c14688ec8147))) (q (q (w 0x1434113806b0146 0x1dc41cd87c7191a 0xe42051c7b30eba 0x170c39741698b5e) (w 0x341c0d781ab0f76 0x3042113c75d0ee2 0x23a132c7a10cca 0x17f418b8645053a)) (q (w 0x34c132873b0f8a 0xa9c3ae877119e6 0x17c32242658f26 0x3412133c5fd063e) (w 0x7c426d829d1096 0x3272167c08f09d6 0x37c18b8963053a 0xb3c41987ad1a2e))))) (q (q (q (q (w 0x89c13389410f76 0x9943a387930ee2 0x6ac4db42cf8246 0x150432a845b0e5e) (w 0x11468887bb0d3e 0x1d743b882cf0f8e 0x9943a38793054e 0x48c0a581530282)) (q (w 0x237c2a38c66859f 0xb4462d87ad1686 0x1a6432a86a5131e 0x19940d681970d3e) (w 0x9943a382cf0f42 0x1dc405c80b10246 0xa9c0a0875d0296 0x5063c181530f26))) (q (q (w 0x1cbc0a5c54108b5 0x341c0d781ab0f76 0x5020a9c75d0ee2 0x5a405b80b10452) (w 0xc4c0da87068283 0x12fc25c87c50f76 0x1f1a167c501093e 0x34a433242d19a52)) (q (w 0x1e0c3d082e70122 0x1f142db86e10d5a 0x158428585c085cf 0x113c0a08007000a) (w 0x113c2858590862f 0x16821abc3a90c86 0x92c274818104f6 0x201c10489611966)))) (q (q (q (w 0x15dc3e380450eba 0x15043dd81410aca 0x1e4c1d485490ee2 0x2b415a82a5062e) (w 0x142c23c418186ae 0xea4321844f0302 0xc44376858a8303 0x185c3098309077e)) (q (w 0x1b1438282590902 0x84c34a815b0412 0x2c042ea820b05e2 0x1f1468b850b057e) (w 0xad43c180df0302 0x141ab82a50576 0x151c3d685410c86 0xc5c1d485490ee2))) (q (q (w 0x3fc677808e8303 0xac4492899284f7 0x6040a0888104f6 0xc145a183130e8e) (w 0x5f213dc7c505d2 0x89c28087a1188e 0x154c3f28213034e 0x1614210841714a2)) (q (w 0x18641de862d0b12 0x1b7438284810c2e 0x1a540ad86550d8a 0x1f1468b827b1356) (w 0x2b415281810282 0x37c2a087bb0c86 0x151c3d685490ee2 0xc9c20c82fe844f)))))) (q (q (q (q (q (w 0x1dc43a386b9102a 0x9ee36e86c50caa 0x22ac1e7881f0f25 0x90c343829303fe) (w 0x1cc5fc86470c9e 0xa34130804700d6 0x31ac30f86e3073e 0x50404c81bb0746)) (q (w 0x37c2a087bb0302 0x1a4437b86950caa 0x1dc44d5815b0d4a 0x11e2a387ad0a92) (w 0xc7c39781b90dc5 0x195402387a104f6 0x15043dd89ab0d2a 0x1eb42a4877101be))) (q (q (w 0x3fa023c60f0a8e 0xa745c183ab08ba 0x1b8c528872f00d6 0x8320ffc0df05d2) (w 0xf0c21b83fb0cee 0x2bb42aa8559044a 0x217436b82f10902 0x7fc33587cf0ca6)) (q (w 0xc1406f82a518e6 0x54c07f817083ff 0x2b40c081a7021a 0x1eb213dc5490a82) (w 0x15e436941ff83fe 0x163c1048c791ada 0x1eb415882f9193a 0x15043dd85490ee2)))) (q (q (q (w 0xa4e15282270a8e 0x1143ae80651a4d 0xbe44f68c9d0f8e 0x287c149879301fe) (w 0x7fc3d0830d0e8e 0x188c24f83e104f6 0x89c02383050c4a 0xa940c0814105d2)) (q (w 0x151c3d68643015a 0x15243b885410f76 0x1eb40448746808b 0x2c42044c7bb0376) (w 0x9b410d829714f2 0x2244bf820903ff 0x1e0c05382ad0f42 0x15042a48771008a))) (q (q (w 0x140038acf0a8e 0x199457888d4808b 0x29c3d0879302a6 0xbcc6b68c82844f) (w 0x7940af8529121a 0x140038acf015a 0x50469482ad014e 0x320c451427b8176)) (q (w 0x9ec53c87950412 0x140038acf044e 0xa1213dc2ad0302 0x86c580828d0b3a) (w 0x13e428088390c16 0x1d743dd8c9d09fe 0x1a0c696867b03b2 0x50405387a104f6))))) (q (q (q (q (w 0x9ee3c980bb000a 0x13e42808a1505cd 0x69c6c281dd0f76 0x1eec28089848527) (w 0x1e143e384ef09f2 0xa4c3b88af100de 0x69c39787930eba 0xa3c1488c388527)) (q (w 0xdac4158c7306b2 0x1e843dd80df00de 0x79c0f487710f8e 0x69c14981d11a52) (w 0x504002872f11ba 0x1d72147c7830f26 0xa4e0d381e508da 0xab63ae815308d9))) (q (q (w 0xa4c08b803902e2 0x1c56780ad054a 0xb9a01cc771000a 0x1eec280890d03e2) (w 0x24e427c84d102a6 0x1f1c5638d290b9e 0x25bc3b880df0072 0x2b41528141051e)) (q (w 0x2ec0028007159e 0x81407f87830f26 0x60416082d3058e 0x1eea01cc7ad04f6) (w 0x1c14602884909de 0x105c34a815b0dba 0x1f141898af905da 0x1e4c27c8501142a)))) (q (q (q (w 0x1e0c0c887470f5a 0x60405d82a50282 0x3fe02280390f5a 0x3fe07f804513ad) (w 0x140038acf13b5 0x9ee0a081718176 0x3fe0a0817101fd 0x1eea147c2ad0ee1)) (q (w 0x1dc40a981bb01f6 0x264a149c1a7033e 0xab60a082b11342 0x266c15dca150f89) (w 0x1f1c3c185010eba 0x2243b842e78f42 0x5cc5f4805b121a 0x2a8c17380fb049e))) (q (q (w 0x1e8414989391156 0xac447980ad0302 0x3fc13d82ad056e 0x1c56780bb008a) (w 0x3fc1298141000a 0xd8c04882ba80b7 0x1eec3d081c71546 0x34a427781270eba)) (q (w 0x1e0c479850100b6 0x1140a080bb056e 0x11613d87ad01fe 0x9042b9820b0b05) (w 0x194c08e85bf05e2 0x19ac1de849f0dee 0x294457a87e10cd2 0x18b43e2405b81be)))))))) (q (q (q (q (q (q (w 0x3fc16c82c08123 0x79c33140ad8302 0x49e073849c81f7 0x98a0b9c1411545) (w 0x66c39742938282 0x15cc36942ad80de 0x19a437b88ab0b76 0x1eb43b882ad14a2)) (q (w 0x13e423188e3021a 0x175423981710f06 0x2ec0228cfb06aa 0x140b98293054a) (w 0x1160c08141000e 0x2244bf81ff192d 0x1c56787710a82 0x9ec07f82d9000a))) (q (q (w 0x11405680a70f42 0x157c3e588ac821b 0xe404482271a52 0x29c13d87a1021a) (w 0x2ec07f82d9015a 0x5040038005159e 0xe63b88181008a 0x5d2056c0e50451)) (q (w 0x2ccc560408d811a 0x7a4290817b011a 0x1e8207fc0070182 0x1a6c412819703ea) (w 0x25a43e386690a3e 0x1dc43ae8153051e 0x148444280fe821b 0x1143c98141021a)))) (q (q (q (w 0x1cbc0378dda81ff 0x2e3c0f781ed0f42 0x992086c783054e 0x1d1c086817195e2) (w 0x1e0c15380df01fe 0x1143c9814113ae 0x3fe3d687710302 0xbe4092841b1029)) (q (w 0x6d43d080a70f06 0x1dc43a380891b0e 0xeea044c7bb0f5a 0x149427c8151088e) (w 0x49629582b8821b 0x189c2e5862105be 0x50408683b70b1a 0x65a086c5fd0302))) (q (q (w 0x4320a8ccbd1082 0x285468b410d94c6 0x63420d82f882e7 0x5d606f82f70376) (w 0x105c20d8c850901 0x65e06f82f902f7 0x21340a981e70761 0x1cbc14e82850496)) (q (w 0x5d43d081970372 0x1eb43b8820b02e6 0x5ce07f80890f76 0x10cc20b819509f1) (w 0x345a0cac47f0902 0x1d740ca849f021a 0x195436286dd197a 0x37c0b982f10d2a))))) (q (q (q (q (w 0x1dc43c98141054e 0x3fc04487bb0f5a 0x1e0a086c181008a 0x22408680ad815a) (w 0xb3a07fc03901fe 0xf1424b84bf0122 0x1e0c0b88d290a4a 0x276c0938ce10e8e)) (q (w 0x112c30484f91272 0x6040a0800701fe 0x1e8207fc771008a 0x1dc40ba81971302) (w 0x150404487bb0f5a 0x1e2086c0ff0a8e 0x143c1ac40798c86 0x79412c872f0402))) (q (q (w 0xeec300815f0412 0x1e429284fd07da 0x1e840dd8a630f8e 0x492093c5410f76) (w 0x79412041258a46 0x49c05a811d0236 0x1e841858307024a 0x11c18280fb0c4e)) (q (w 0x127c68b8a63094a 0x50400280c1021a 0x150404487bb0c86 0x6040228793054e) (w 0x3fc2a387ad01be 0x99c68b40478ee2 0x54c0a881970f42 0xa9c06f80470eba)))) (q (q (q (w 0x1eec3d687710f26 0x1142a385410112 0xe405680ff0302 0x3fc2a385410112) (w 0x6444cf87ac8073 0x1f52023c039019e 0x9841e6823903ae 0x1f145008a5b073e)) (q (w 0x30fc3e38a150a4e 0xe42a48141034e 0x1a9416a875d0e0a 0x4140238be702b6) (w 0x1e4c3c1830d0302 0x30fc16840ad808a 0x309c0cf8d3b016a 0x1a9416a875d015a))) (q (q (w 0xc340238be702b6 0x1e4c0c08141020a 0x1e0c01c8549008a 0x3fe4d186b6815b) (w 0x1442086ca151685 0x15642ab8129094a 0x38434c86dd11f6 0x1adc07f86a50d56)) (q (w 0x1eb43dd8c9d021a 0x69c0ee875d0cca 0x12141a28b1f133e 0x1e0c056874701c6) (w 0x1143c981410132 0x1e8401c85490302 0xe42a489d6815b 0x361c0ca87ac821b)))))) (q (q (w 0x504480899f0f76 0x2f9c34a86dd0d8a 0xc4c0228793008e 0x2b450a87c50e8e) (w 0x1e0c0c080390a92 0x13c19c4129821a 0x3d427c87ad1092 0x1b743828129016a)) (q (w 0xc4c5f3869502b6 0x6040a08747008e 0x1f143c180450f26 0xe42a4810d142a) (w 0x8b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242899462),(6,435608955238943130092068502454892681674762),(11,11438305414780385902632),(14,15101321425),(16,22747117217992675385674317067557357279233839087706),(22,15101280370),(24,122607761612915),(25,122606218059891),(28,14698135699),(29,16980386015),(30,9335047882586253582369),(32,14966579315),(34,14698086547),(40,12282224755),(41,136353536188530),(43,136901479833735),(44,963873136138510451),(45,137699123531834039857124046410178862221519258470572046),(47,8228234247457905778832),(48,8117283551094550700171),(49,557135888647129120346935074961),(52,7121163875813843730577),(56,1288079523354763275),(58,999886538987937931),(59,1532087),(60,9298280532066872926323),(61,864778000075456545),(66,86446239747655516996960343),(67,65288783350142316842197135),(68,123159664902296),(69,1135012671697158205),(70,68007981018575742337949837),(71,1004423125910388880),(72,138555109056627),(73,9187347842402962702496),(74,9076811512392851906713),(75,27808651527870649867649046),(77,76473708689116178658041971),(78,119858177065074),(79,93469159866506),(80,136900338892914),(81,623987673156794593913946243098),(82,4543811938369037011041481656680479),(83,1581239),(86,120409409634451),(87,9076901590429089308786),(94,537320987417808517285672173590),(95,87421711769734),(97,139102986379445),(98,7121258451406152687760),(101,8264852999535111446558),(102,128105185640590),(104,119858177065059),(109,34759975013187610776780826),(110,1751930493697449994),(117,11843791543268794884146),(118,118208171548817),(119,9076635854411373011059),(123,968374537145335946),(124,299616249482075199291347124249),(125,106115221397657),(126,819734300642762767),(127,284745856257174233466464870422),(128,869297544232173725),(132,1116998272919207993),(134,14698340499),(136,27506087995559712257204246),(137,124259176734893),(138,1013416031379857553),(144,34760196396652087829258266),(146,76473745573597130580623517),(147,849340763873630522281345549209621664222389181546276368521493261574166),(156,105559626096671),(157,869293695404581017),(160,14698111123),(165,123709756219537),(168,29318849468124207614500886),(169,120407127719969),(171,86744670718361996831703062),(172,4462669911486872350414054800654482),(173,3383607),(177,114852565094406978030247963),(178,11437526309087280939033),(179,3894683212607615577444049119494170),(180,10403078258),(181,139103120662715),(183,102816149733533),(187,106115422879912),(189,26599578129812475840028694),(191,9297676980439183196247),(195,8264852999535111446559),(200,100065759387671),(201,1532018),(203,47756148939492751709569055),(204,9335065914028267380889),(205,842266599142596623),(214,86871888109601),(219,5111707020314993858054931820511314),(225,123709487816849),(228,8302025743846790660240),(234,37783396492984790827851801),(239,3579082731497109848095),(240,1013431972620615825),(245,76170370235879779441246290),(253,1008928926708514930),(263,123708011643025),(264,96768365830279),(266,1121518917124546729),(267,1108013066111754375),(276,12282380438),(279,135253219221673),(280,16980558049),(281,19647110820264355939172366),(282,1499194),(286,68010010214469245141696659),(290,234211372765085706),(292,1121531011081502901),(294,76473708544979550105477272),(295,6899902037667211354227),(296,864785697730773131),(299,102814136254602),(305,12550815898),(308,435807183080133383771203559446),(310,100617394978984),(311,8228085627021807526003),(313,56220806433130451544195104),(314,11409809543),(315,104584701951459787469438998),(318,4421956529798799172582221770121238),(319,18136064199188913963876374),(320,9187586561773401350258),(327,66194518497658504839839766),(335,75262532173042833966547059),(336,8228229747156544340001),(340,27505276271257128777539606),(341,309514329630111447007919161370),(343,100617462112370),(345,8338932741693915963506),(346,99517816004722),(349,1818744),(350,842266599142613106),(351,73752813929218680074698866),(353,1017936125963493490),(354,837768498751094899),(356,9150693065927119143026),(358,1013430323420323997),(368,14429511794),(375,1121518914976866418),(378,1292635901755064352),(379,86744006622064543264923670),(381,828762947891413043),(383,12986944724889504055321),(384,3579082731495297900573),(397,842273196547858547),(399,136902150922385),(401,309521584070576445756839034909),(402,12618117929805699014681),(403,12618009843414642122777),(404,14967038066),(405,5801009335122882042773199636389911),(406,1017933375104008307),(408,1013416031648391321),(411,10552379831124628865055),(414,12550643857),(417,11879456832),(418,716157013416132753),(419,5111781296717240300404234865836184),(420,1116998273120706712),(424,136345952133207),(439,123709890822301),(444,4543799548086983461991036320669728),(446,1022573837773095336522956595222),(459,8338928208405595373707),(467,1121502422705242284),(468,1818738),(487,123324084749819053097779250),(494,16711590002),(503,16712130674),(510,130872713745144500380434487),(512,136905640812658),(520,981886983818403975),(533,139104664068210),(541,1761394),(545,9076798001594171072659),(546,999887088878010503),(548,999887088878035079),(550,842257801975742578),(551,120410684416114),(554,963886882650996851),(555,981901281160478835),(556,1108019663919792242),(560,106114013339790),(562,1013431976244961424),(567,1135043461982658740),(568,68010158004608361229951128),(570,105563720646689),(574,12618090910408166268998),(578,986376289995923603),(582,1013430876934234265),(584,1135031365542707372),(586,544751652661596248284513599521),(597,2515256503451159143926840573526041),(600,9334894774494520754291),(602,9335174015815440072885),(608,119311441690777),(610,299616249518986732075724759071),(611,1139534415346737267),(620,614086269754220188250242482320),(627,1099002568859426930),(630,14564294770),(633,986376289995956359),(645,1859698),(647,1824026575072108616),(652,104576326557677776622018591),(653,123709890977992),(654,1013430327044579443),(663,1013431976445845649),(670,8302034751047320739985),(686,1117027411990839411),(687,1135041810500321395),(689,9076635854411171684467),(701,15101321330),(703,309521584070549423609721593878),(704,1117016967368851622),(712,1108009767241400434),(713,9187586552976435912857),(723,124258371403944),(727,2023538),(730,11806208974138261200928),(731,12987052816778924843040),(734,5801393134317497642352485331558432),(738,1103499570611110003),(743,139103321661585),(744,999886538786676871),(749,106115489857681),(752,9335169523761758765171),(755,8191336272207493537907),(760,105565264421008),(761,136355952476295),(763,9335169517713907843187),(765,5111783788616877406275515687633011),(769,74355800919345115539062899),(770,106114483200153),(778,36574286156377732552253472),(782,842273196212314227),(788,9335174025160148033689),(790,138546586230899),(794,16913285307),(804,986375739971551366),(805,213308745809960),(806,222652312666118),(807,224851335921670),(808,11342700689),(809,3449143),(810,3514655),(811,3547451),(814,3514649),(815,3547417),(818,105565599793213),(822,106114953126060),(823,3547423),(824,216057524879400),(828,3186983),(829,8302034732902559989913),(836,234214121611264016),(838,37783211917454912755327005),(841,1135044008248418419),(843,3547447),(844,3383611),(845,3416379),(848,309521584070553912365539541018),(849,981886983818403954),(854,3547457),(855,436897544447148049),(856,1103504516534673574),(858,37782326473739374294351901),(861,3383631),(862,8302034746649475555481),(863,3383639),(865,284755528881373903497283764246),(866,3514711),(868,3383643),(871,3514715),(878,3514721),(884,472917546782564396),(887,1013431972486389905),(888,15168397451),(890,74357276780479199505956978),(891,3416435),(892,3449203),(896,916113110199325977167865937960),(900,287236849089221411937397956634),(901,309521584070549424160954171448),(904,106114483200145),(906,3416445),(907,1008905832937685025),(909,3383667),(916,106114483224718),(920,14698143858),(928,1013393482733314071),(932,75263934305763911932313745),(943,999905230819885195),(945,9298167906338033598497),(946,9150449851754554531870),(949,12550594695),(953,1121523865530884277),(958,963870386419859479),(963,16443203765),(972,101717107974294),(977,101167351980185),(980,606662256222175263997708968090),(986,102816619348115),(990,8043492070650799120522),(996,102816485204125),(997,1135041810835865715),(998,869287097797959825),(999,3383583),(1000,2629919),(1002,136354475475033),(1005,3449209),(1006,42041379166255724235683406146504474649),(1007,1121520564311597170),(1008,26599578134303431016497166),(1009,36574286124865180886564896),(1011,1107986125795041427),(1012,1761439),(1013,609134810942670958924904456214),(1014,37782916774043986778521632),(1015,1499200),(1018,119311240405195),(1019,12550717582),(1020,864790645533098123),(1021,119857237205085),(1022,105563585749051),(1023,8301904130713262031001),(1024,8228076619821613260947),(1025,10551947470165694996494),(1026,106115020071065),(1027,16711491698),(1028,123705729663121),(1029,11437526296992653131814),(1031,1017936124017287282),(1032,1288046537536094225),(1033,15839133835),(1037,2629947),(1038,1445688469694595114),(1040,557137702331033461370897154182),(1042,1013430877135569050),(1043,1121523864993988761),(1045,19647258394216945615552526),(1048,37783211944481459865616416),(1049,1818839),(1053,1747449987975569480),(1057,1139516820207960209),(1058,3099395317540793450536),(1063,12282364074),(1064,309521584070535900715876286496),(1065,2629943),(1066,2398324453952576544793),(1068,12654984380961251581974),(1069,65289927079803932852248712),(1070,3449175),(1071,1292580927314640918),(1073,309521584070549423609117614102),(1074,1581110),(1077,1139547058120007795),(1079,106114483224733),(1080,139101174341792),(1082,67707852145652788185219086),(1086,12953485489),(1087,117651435413527),(1088,12953297049),(1092,999886538988003475),(1093,8191196629828960985235),(1096,105563317608481),(1097,29319845722916825407553568),(1099,102815008776326),(1100,12550799526),(1101,103372345069028722682322966),(1103,15839346875),(1104,34758831188952601950732314),(1106,3416411),(1107,999919524538212491),(1108,12765664863547799822362),(1109,12550619278),(1111,26599578080260235488075790),(1113,12282314894),(1114,67103463626397585247453299),(1115,105563720744993),(1116,2398324453952106733582),(1119,13557538989),(1121,8191070527389791625366),(1122,1116998273120780461),(1123,37783211921949166198521888),(1124,309520072027714081350872203293),(1125,2332704912893443004169322554933270),(1128,16576823382),(1129,102816753819802),(1130,55313890563358362695893018),(1132,13023797680638599102495),(1133,9298275992726473170974),(1136,8228229743860023091314),(1138,67706118485021866007650355),(1139,15167873163),(1140,119858378391666),(1141,9529810983),(1146,139104060407989),(1147,12684992654),(1149,11585073225236054728730),(1150,74357129242571347149774963),(1151,12550873257),(1152,1013416029702013078),(1153,1693481561116835896),(1155,9298276025717258289266),(1156,1540350375411466262),(1159,851280397144834163),(1160,123709622509772),(1162,9076635854412983902323),(1163,9187586552975899041952),(1165,106115020226720),(1166,74357239909521693131063441),(1167,74960522106096258303393944),(1168,74961702850856956909060248),(1169,534854175943384603354314457224),(1171,6936818044912748806259),(1172,1013431976714641568),(1174,1950091627960090650),(1176,76472675504797274000932979),(1177,1013412731167121555),(1178,15570616434),(1179,6899902032168378056819),(1181,10551929440923711389721),(1183,9187586558474799693938),(1184,76473708689116180872634483),(1189,68010083947400695183999121),(1190,75264709082526907604025494),(1191,16926990841650492131688462),(1194,26599577909122899556614159),(1196,29319698144468883111936022),(1198,123709622419609),(1202,9076622334267044814962),(1203,8302034753797039038579),(1207,999886538719543441),(1208,986376289995956366),(1211,16926990841650492131721238),(1212,1108003167218483314),(1213,1585333595798052896),(1214,1139516820946149533),(1217,8302034719708084904086),(1219,37783396492986988307603485),(1220,3579082731495297900570),(1222,11141374091),(1223,10551929453568162258970),(1224,1004403333560189070),(1226,15167995979),(1234,12765561280205473407007),(1237,11437373169657520209951),(1239,8043492068451037167649),(1242,999887088878010507),(1243,1288047087694594065),(1244,1004403884255756423),(1245,119859249930267),(1247,9335065930524633178227),(1248,75264709168098047222538418),(1249,4612208486017445355549),(1251,284744042757759830836367278102),(1254,96768433021074),(1255,19647258430245742634549270),(1259,1818807),(1260,490938543972614188),(1263,12765709898993713274909),(1276,1794263),(1277,869298643475431581),(1278,1121515066753458342),(1282,999917878961684615),(1288,15168135341),(1290,2040030),(1295,136903761952921),(1300,11806479192865622065184),(1305,16711925975),(1308,139102986281117),(1320,10551929453568162258958),(1323,86441553801713007995387935),(1324,12987052816778589241376),(1327,34760233285634986286137366),(1329,136903694557337),(1330,12618090910408166268950),(1331,284753715345052483775252078606),(1332,8191178615430451511443),(1333,1008911880251703329),(1335,1139547609687883957),(1338,284753715345052483775252078609),(1339,16926990841650492131713038),(1340,86871284777103),(1341,2332704912893443004169322554933273),(1345,16711925943),(1346,1013428127618662560),(1347,136355079987377),(1352,1842004685268148230),(1354,102816485294234),(1356,1558296054712647751),(1359,11812348039),(1360,3579078226248215027729),(1361,12617998490),(1365,1004420926685913241),(1367,1139516820744831129),(1370,106115557032093),(1371,8117414157133615882380),(1372,139102986313901),(1373,19647221500728248306376718),(1374,11812552873),(1375,103366643761299),(1376,544755278406032920444406988938),(1378,711654512695975969),(1383,98416425255046),(1385,136343804387383),(1386,12349530262),(1391,111829918476942290041921591),(1392,11437499272096421175334),(1394,963870386017198219),(1397,711653962940539014),(1398,12617969311018801094687),(1400,102265185861659),(1403,12953542829),(1404,36574249186331140179812377),(1407,15101321246),(1408,1108009767509737606),(1410,284752808613717738307371589657),(1412,12416532649),(1414,102816418095243),(1415,995415378779332754),(1416,11611193486),(1418,16980394157),(1431,124259445203082),(1438,11812397191),(1440,12349530288),(1441,136352328237113),(1443,999920078253432971),(1445,65289410557456870878118033),(1449,136355079987368),(1451,11611021454),(1453,12080996520),(1455,120410147537030),(1456,75263971203753460492591283),(1458,65893393987035604224016527),(1459,1139534415279677597),(1463,1117015867252736089),(1465,106114483200033),(1466,14295900304),(1468,11812520075),(1471,1121502422503882920),(1472,136902151184556),(1478,106114953126033),(1480,11611021451),(1484,11342585991),(1487,11812429963),(1490,999887088878067851),(1498,106115557187752),(1499,1013431426757615773),(1502,75264709114052654751219881),(1504,12617998512),(1505,102815478456455),(1507,103367622207080622914215958),(1508,139100906021032),(1515,13651613032275862511698),(1516,12349530290),(1517,12953403561),(1518,986391134543888539),(1520,8302034751046783672473),(1521,12953542825),(1523,11437499272096421175318),(1524,102816753746090),(1525,136901614297260),(1526,103366643785875),(1527,37781108803954885181751310),(1528,1004403334365520010),(1533,11811512359),(1542,14967038048),(1546,15906300077),(1548,1013416029702013070),(1549,74355800923858063028699251),(1550,161631497936902),(1553,102814874558598),(1555,999887088878043281),(1556,213857696276486),(1561,716158662683549838),(1565,1585320401322991648),(1566,106114751635609),(1567,309519768837001462063827255318),(1570,11843327642267988451354),(1573,9187586568371209511065),(1575,13557440685),(1578,1107989424464371878),(1580,97318390063243),(1581,11806461178467179749408),(1583,13651113095329869389874),(1585,1540279456910983183),(1589,26296202859679909463449626),(1592,1585320401054203919),(1594,9664471121),(1598,9335174032858675585177),(1603,129757070311563),(1606,138548934615101),(1608,119857236664347),(1610,981871590655615111),(1612,981886983952621703),(1613,66498483964537087903039633),(1614,15033565265),(1622,113643491624268673533354039),(1625,15168151725),(1627,8265010643114659086369),(1628,98967926169768),(1629,6862891410292029530143),(1633,869298093987963033),(1634,1008893188419747873),(1638,65287861012938631364616327),(1643,85772108308513),(1645,284753715345052498618726211606),(1648,118209782145162),(1650,869289297358069913),(1652,117657945514073),(1654,9150296712868308394014),(1664,12081045649),(1667,86871888822305),(1668,139100771713181),(1670,869297544232173721),(1675,136354475982937),(1676,106114214789273),(1677,981871590654828571),(1679,11812348043),(1680,102814136279178),(1684,9335052420824926757018),(1685,76471457997153916479946886),(1686,8191178614880561479833),(1689,869289296619839633),(1691,702645114417717281),(1698,8302034753247350628511),(1701,27808651527885493341773846),(1702,9335065933272942092441),(1705,609134810942670958924837101590),(1706,36574286205931623916429337),(1707,869293695673041049),(1708,106113610784921),(1710,1441254689458290720),(1711,1121530462734835865),(1712,1843415),(1714,123155771826209),(1715,9187577550726460014753),(1727,12550742158),(1730,8191223650876633850006),(1731,123159664853081),(1733,1139516819335487633),(1734,124258102993062),(1736,1139534413736353945),(1737,15168225463),(1738,113643639274792352479641625),(1740,284752505349182113926925770781),(1741,1400667868462891030),(1742,12765664862997775466522),(1747,102262299353139),(1751,75264709168092000109895850),(1752,1121518915044114601),(1753,8302007725051442626717),(1757,12550545543),(1760,66496823744058005826723980),(1761,139102919434427),(1762,12765583798203610259485),(1765,1837521980254511180),(1766,101716906614955),(1768,284755528844462396549617623062),(1770,37783212025546253091168285),(1771,11409891473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b402280e31b09 0x50401c8549021a 0x1eec0968166808b 0xd2c0e881dd0eba) (w 0x10e40718d85033e 0x11e02287b30f5a 0x71c2ab896f18e9 0x1d746c287a10ff6)) (q (w 0x13c4c187ba809f 0x38c46180e3008a 0xa0c4ca8dc4809f 0x113428589790f26) (w 0x7743ae87bb0b5e 0x140cf81a503a2 0x38c02287b3000e 0x2a62056c6d70d92))) (q (q (w 0x24cc0e887bb0ff6 0x11c24187931116 0x1afc36480ad0872 0x1143d9804f0dae) (w 0x372c23e40478f5a 0x4ac20e83e90c9e 0x1b2421c88a909be 0x155c36b80ad0d7e)) (q (w 0x1d743dd8c9d0ff6 0x67c0d381d103ba 0x1eb402380e112de 0x38c02287b30132) (w 0x24b2023c7e90f06 0x1b84332812d054a 0x155c03b82350452 0x1eec3ae87fb193a)))) (q (q (q (w 0x19ec69681a703b2 0x1ecc6c2804714d2 0x8a2023c0e3008a 0x13e0718047016e) (w 0x7742b584c702d1 0x14343fd87c70f76 0x1d7402287b30a02 0x16fa04cc047026e)) (q (w 0x90c36686f901a2 0x1ecc06d88a90872 0x182404a40ad854e 0x1c0b480ad0f5a) (w 0x225c3c980b90246 0x1e0c0238045000a 0x46a04ac099009e 0x2b624f8d170676))) (q (q (w 0x11ec05681210d45 0x2b63dd81230f66 0x2b4068c8330f59 0x225c05580e303b6) (w 0x11c09b8045000a 0x3712055c0950132 0x1a7c36786dd1876 0x19946b286a311f6)) (q (w 0x2543dd80ab0f42 0x1d7402787830132 0x48c44b81370f26 0x1143d98005008e) (w 0x4dc02086a2808f 0x11c0228005112e 0x25610d8964809f 0x30cc21981a704e5))))) (q (q (q (q (w 0xa0c68b8053033a 0x27417782130412 0x2544bc844d11d2 0x15143dd804f0082) (w 0x38c02386430a96 0x1143d98007000a 0x1eb46748958808f 0xbbc6a987c4809f)) (q (w 0x1d1c02783a9077a 0x64428587830b5e 0x176c397404f8f5a 0x224466b81cb156a) (w 0x2c04109804f034e 0x142c21d87bb1b0e 0x1d1c0228005005a 0x13e2d78095008e))) (q (q (w 0x1a5c20081650f89 0xc9c15a86c708b2 0x19443d6820b0412 0x10ec580807d16ae) (w 0x142858c9d082e 0x2543c180470e8e 0x13e2a7804f0b5e 0x13c04ac02d0f75)) (q (w 0x1f740bf404f808a 0x1d1c0c287b31122 0x266674854f0f5a 0x64204ec1d3184d) (w 0x27464e8dd100a2 0x1eb4020854f0e8e 0x1ecc02780470132 0x2b0204cc137008a)))) (q (q (q (w 0x75449087c70a6a 0xaec3a387ad0c1e 0x1e0c003819f0152 0x4dc2a281d714d2) (w 0x1ecc21c80990f76 0x11c02787ad008a 0x2643dd854503c2 0x15140f04099826e)) (q (w 0x2a405888088153 0xde406787b48157 0x1fec66b86c304e6 0x11c05587bb1b0e) (w 0x1ecc02787ad0872 0x29a2055c099008a 0xde40a480a703fa 0x1eec6c3804104e6))) (q (q (w 0x1143d987ad0872 0x11c3a3872f037a 0x4b446a40ad8eba 0x1e843da87930cca) (w 0x1143d980a701e6 0x11c3a3872f037a 0x36e04c80ab0eba 0x722070c30d01fd)) (q (w 0x1a5428086c51212 0x3ce21c8be714f6 0x226c27085011a89 0x23ec34f86c50d9e) (w 0xc4c1d687c506c6 0x1e840f180f3060a 0x1cbc0de812d01c2 0x38621c87830a8a)))))) (q (q (q (q (q (w 0x1e4c48080b304c5 0x2b406d819101c2 0x1eb404c875d0156 0x1ecc0238747009e) (w 0xa9407540f3808a 0x2cbc1318d5d0ae6 0x1e8418681bd000e 0x1d74070879301e6)) (q (w 0x2b406d87830322 0x1eb4055872f0132 0x1ecc0238747009e 0x35c07040db808a) (w 0x8a43c140e185d2 0x2dc44b879301c2 0x2ac05680db0162 0x143d680990eba))) (q (q (w 0x11c3a380450f66 0x2942023c7e9009e 0xb2027cc5b0fa2 0x338446a4099808a) (w 0x26ec05387a1000e 0x1e4c02280470ee2 0x1dc44dd88d48157 0x1e4c1b58045008e)) (q (w 0x912056c0a70f42 0xc6418a86a50b6a 0x4443a387cf009a 0x3940c482a9139e) (w 0x1eb421c80ad019e 0x26ec1b580990156 0x1e843c980470ee2 0x1dc02287b3014e)))) (q (q (q (w 0x1409f8d2a809b 0x183411840ab800e 0x12aa056c04d0f8e 0x21741fb847f0946) (w 0x3543358d4b0222 0x1dc43d98439010a 0x1eb2042c7470f26 0x11c0228085015a)) (q (w 0x29c04c81610a9e 0x21602687c70156 0x2140f484c70ad5 0x1343e385350076) (w 0x1bbc23a404d8132 0x1dc402681b30e8e 0x21605387a1008e 0x2ae2b88b4b06dd))) (q (q (w 0x20041ca827100c5 0x156c4a58ab71846 0x190c00e87e70156 0x3942e7808d010a) (w 0x11d40d987470182 0x29c3d0804d034e 0x1360238771000a 0x1e4c031c6f715bd)) (q (w 0x1f1461186c10c5a 0x127c267894b15da 0x1e0c0238771000a 0x10e42e780c1009a) (w 0x21602287b30132 0x1f1426282630f25 0xdbc05980b100f2 0x2142b880ab0a02))))) (q (q (q (q (w 0x1ecc2a1801d0f5a 0x1e0c02280470ee2 0x7a40608099009a 0x63a042c6ef0b9e) (w 0x23606f89bb00de 0x18b41bb8b430c2d 0x23409f819902fa 0x1b1c35f866f0e0a)) (q (w 0x1f14299843915da 0x12f4267895d0f5a 0x1dc402287b3093e 0x2640268783008e) (w 0x21439781e90182 0x11c53c88aa811b 0x2b6042813f0157 0x232c23a830501f5))) (q (q (w 0x10e404285011a96 0x1e0c06f87b30132 0x2b44dd8793009a 0x72402280470ee2) (w 0x23404281e9009a 0xed41ef8a84815b 0x39c42d823d007e 0x21404680ad0f5a)) (q (w 0x1e4a01fc00503d2 0x1bc53b82a7113e 0x15b418987f50816 0x24442598bb70f8a) (w 0x2162a181b10976 0x150c04289670391 0x1cbc02687830132 0x11c3b8803f0e8e)))) (q (q (q (w 0x1e4c09180aa810b 0x1d042808d4b012e 0x1cbc0d8804d0f06 0x11c3b8803f0e8e) (w 0x26404287ad0872 0x29d2046c0450f66 0x1eb404681c9093e 0x1ecc39781b1010a)) (q (w 0xfc3a38099008a 0x21602680470ee2 0x26ec046c3370ee1 0x2e32055c7711276) (w 0xddc08083ad11a6 0x1dc402281231376 0x107c6ce40ad808e 0x6cc3d080ad031e))) (q (q (w 0x1b0433788a50156 0x1d0424f8a650d8e 0x1e0c04280470ee2 0x26401f8747009a) (w 0x1f12055c0450f66 0x1f1c1b781d500f2 0x14bc00e803b0ae2 0x1143d984390156)) (q (w 0x1d1c02687830132 0x1eb2055c085007e 0x21604280ab0386 0x2ae3c989bb138d) (w 0xc3405582f51021 0x7bc3d081ed0e5e 0x1e0c3a08085034e 0x11c3b88099009a))))))) (q (q (q (q (q (q (w 0xfe01f8747008a 0x217433488a504ed 0xfc64881890cd6 0x1360238771008a) (w 0x1eb2042c5431465 0x1e4a026c04d1ac2 0xc7c68687c5130e 0x1cbc2e787c7053a)) (q (w 0x6b468381ab0f42 0x1d743d9804d034e 0x1140238771007e 0x15bc304891c809b) (w 0x33c0f984bd0a86 0x13406f87ad0e82 0x17da056c0470ee2 0x10cc4ef87c7010a))) (q (q (w 0x182445284430932 0x6ac4db86690bce 0x1d743d980ad0e5e 0x33c022803f1922) (w 0x37c3d684bd0a86 0x11c3b8804d0e82 0x1dc464888d4809b 0x1e846468047035a)) (q (w 0x1c6708045014e 0x1e0c01f80770f26 0x357c3e24085809a 0x3542ea862d0e8e) (w 0x1eb421c80970d1a 0x1ecc3e3850d010a 0x1143b88c910eba 0x1e0c05387a1035a)))) (q (q (q (w 0x216023803f009a 0x6b43c9866511a9 0x1343c180a70f42 0x33c022803f1922) (w 0x1e0c03b80470ee2 0x55c0c44097809a 0x32443d98439012e 0x1e840d680450ee2)) (q (w 0xfc0268783014e 0x26fc488403f808e 0x25e01f87ad010a 0x338424c80bb0451) (w 0xfc3d6860d000e 0x21401d804d0f06 0xcaa01fc099012e 0x3244051408592f6))) (q (q (w 0x150c4a640978ee2 0xca415940998bfe 0x2b601d8d4c8147 0x61a05bc03b1251) (w 0x351205dc0cb030a 0xfbc49f40cb8a8a 0x386053891e81b7 0x25e2072c1af0601)) (q (w 0x29c41040eb8b5e 0x3d602082ee81e7 0x16207dc207049d 0x29c1a341018fd2) (w 0x4862d782c8821b 0x4a6305821f0c05 0x1e4c3ae8abb0e5d 0x217c4c7412b8f42))))) (q (q (q (q (w 0x2dcc699413781be 0x1d8c39a874d0f4e 0x1ddc0dc81b50376 0x1e4124415f8f82) (w 0x17f450f83350c4a 0x94301857a82c3 0x8e32180050046 0x3bc067857f0e8d)) (q (w 0xb43e387c50252 0x150401d8643000a 0x1ecc3f785430f5a 0x59e02b81298a82) (w 0x158c18182af0411 0x190c10c8b111322 0x22c13e41718046 0x56424a878f0eda))) (q (q (w 0x156c15282d714be 0x27f44dc8d67093e 0xb45f58c550d62 0xa2c58880cd0486) (w 0x29c6c685850ae6 0x326401d8643000a 0x150c3d685450a82 0x33c0b381290046)) (q (w 0x1dc0b880290056 0xa623284548047 0xe7c1a7830505f5 0x19a43e7869b0d4a) (w 0x12c1a7402b8316 0x1bbc3a3404b869a 0x11d40dd81b30f76 0x22e3d08771035a)))) (q (q (q (w 0x17ac10485930775 0x22066c5ff18fa 0x46c08f80c1005e 0x234424d402f83ca) (w 0xeec2ae83c70652 0x216c08c80090192 0xbc0618341006e 0x884104403783ca)) (q (w 0x56406e80c70c96 0x79401b80070086 0x1d1c31e80cd019e 0x1e0c06f87ad01a6) (w 0x151c5a340378ee2 0xd941b38244819b 0x19a434d88fb06a6 0x2de208cc2a70316))) (q (q (w 0x33443f411b8426 0x16cc1b585291056 0x16a08fc7830f8e 0x40c21984550192) (w 0x14ac06684fd0f5a 0x22e40a28747023e 0x2d7c2d1806f0256 0x80c3d080070006)) (q (w 0xa9c23a872f0ee2 0x462001c7930f06 0x1e0c00189bb00de 0x1c3c982c517b2) (w 0x8143d082550086 0x8dc14687710442 0x263414d84750e5e 0x84c08d823b126a)))))) (q (q (q (q (q (w 0x1dc02a89368007 0x8ec49a80030fee 0x95400382130236 0x202c42983a28007) (w 0x1d1c31487c51686 0x15e41ad8855054a 0x313c5e482090416 0x6b404b87f7051a)) (q (w 0x1545cf88e70ee2 0xc6c0a1815500ba 0x1dc3c18193126e 0xc3d08255000e) (w 0x16e62283a080ab 0x1e843328af1035a 0x34c055405d8f26 0x2643dd40cd861a))) (q (q (w 0x13941e784330556 0xa9c038841f0c9e 0x364067818b0022 0x1b3c3d9825b0312) (w 0x1eb462d869d0df2 0xe6c1748b43131e 0x1a64352839f060e 0x16c47d869f0caa)) (q (w 0x372008c9bb0f26 0x44325868900da 0x6241cf830b060e 0x1a6432a86a50316) (w 0x1e4c47d805b0d3e 0xbc39740119376 0x374261804300da 0x263c0c487ad019e)))) (q (q (q (w 0x1bdc380402f8316 0xc3c325802f0cd2 0xba4182830b1686 0x3343a389bb054e) (w 0xe6c332836706ca 0xbe3c9801106d6 0x14a021c1cb0e5d 0x68405a80f50062)) (q (w 0x2a7c05f8009033a 0xc603e87ef1a3e 0xa1c018821316b5 0x10c03e81cd034e) (w 0x7340e083430eba 0xd0c14440318086 0x72c018872f00fa 0xc60da8771039a))) (q (q (w 0xa1c109824b19c9 0x10e3a38c3d0512 0x31401988e91aad 0x2040048889090a) (w 0x69c021874700fe 0x6e4397406d8062 0x1d72036c06d0ee2 0x1b6036872f038a)) (q (w 0x1b43d081cf0e5d 0xd14019816880e3 0x24d203fc0e312de 0x333401980a1150e) (w 0x3a4224821d153e 0x142c37a409980fa 0x86c3218033161e 0x241288ba500c2))))) (q (q (q (q (w 0x25c43e480c70132 0x194403f82091aca 0x1e8403e80ed16ae 0xc43a38071034e) (w 0x4e43b840338a9e 0x1fe12a8c8680c3 0xc4c31680310fc5 0x1e0c3e287470f76)) (q (w 0x1e4c20b8af88133 0x26630781050132 0x1dc2050cda70f05 0x14e425a40b58a96) (w 0x3da05fc38f14de 0x86c5a0825505a6 0xdac05240c5909e 0x20c41d587930416))) (q (q (w 0x1f2c17187870b0a 0x209c24f848b0baa 0x18ac05a86270c46 0x150c2a5854703f6) (w 0x77c3c940a58c86 0x226206ecbc101b3 0x364071c32d0af2 0x151c0fd8b41014a)) (q (w 0x1ecc05a85430a96 0x34244dd40a58a8e 0x3944c487c70eba 0x151c3d980a5016a) (w 0x34e0698976814b 0x26ea06ec2db01b9 0x3944c4875d02de 0x362076c7b30406)))) (q (q (q (w 0x374076820911fe 0x2d42a380a50f66 0x1a6c0508352814b 0x36c403588030cd2) (w 0x2af410982430512 0x4d42a1854b03f6 0x2d42a387b30f26 0x1fec06180be81b3)) (q (w 0x1ecc28385010f8e 0x94c06c40bf8a8e 0x29405f8209157a 0x1ecc28387c681b3) (w 0x37451c875c81bb 0x140406c87b30a12 0x2ef2052c547014a 0x36632182370476))) (q (q (w 0x2fc06e8ab90411 0x2fe06c85470a02 0x138c3c981231545 0x155c36b86c9134a) (w 0xa5c6278c7507ce 0x48c4c440ed84e2 0x77c3c98253152a 0x36405f80ed0412)) (q (w 0x29405a85470f66 0x34a052c5430f76 0x1e6456a40bf8626 0x202c475835281a7) (w 0x20143ea86ae81b3 0x3b64c487fb0e5e 0xd9c2d584c1006d 0x444bb88f50e8e)))))))) (q (q (q (q (q (q (q (w 0x140406e838f019a 0x1e0c05083431686 0x7ec14e89890ff6 0x81c3d981350696) (w 0x2d40528c0d058e 0x462a585470a86 0x442f880ed0f65 0x4d460680a50a86)) (q (w 0x4605a85470f66 0x1e845a1806f0465 0x4443e8d010e5e 0x1ecc09a828d014a) (w 0x8ca008c0b50a8e 0x32e418288b300d6 0x86c48a828d1836 0x34c1288ce0806f))) (q (q (w 0x86c3f78037040e 0x4d400880a7122a 0x151c0fd86430f66 0xd2c05a85430a96) (w 0xde15380be8023 0x2aac42780d316b5 0x1a2205fc01101e2 0x1f541b283671542)) (q (w 0x2b3c01582330f66 0x1ac110823f042e 0x954144820901ee 0x1fbc06283050692) (w 0x2fc5a0884f0436 0x29460680110c86 0x29c2a38543016a 0x2fe09a87b28057)))) (q (q (q (w 0xae2a380b50056 0x31647d881b18b5 0x3743fd838d1985 0x212069c7a10e8e) (w 0xd4a042c6550dba 0x1a5434f880b17f6 0x34c1878977010a 0x1ecc4c482a7006e)) (q (w 0x7ec05a8011017e 0x30342a385430a96 0x29401587830f8a 0xc1410582ea8023) (w 0xd8c12183ab050a 0x1a5434f88fb06a6 0x29e4487402b854e 0x98c4558aa3067a))) (q (q (w 0x150c2a581fb0eba 0x3942a380110f26 0x303405a89890246 0x151c3d98011046a) (w 0x94c1c18930806f 0x7ec06e87fb046a 0x443c985430a96 0xdc2808547181a)) (q (w 0x1e7409a878a8023 0xa744408ac4806f 0x1840d383af014b 0x2d60088c0d0a96) (w 0x228205fccbb0ecd 0xa1410580bf1a36 0x824182838904d6 0xd8c686891b0762))))) (q (q (q (q (w 0x29c3c181a71a32 0x303405a8061014a 0x442a1854703f6 0x6d43a340a58a96) (w 0x2d600880a5181a 0x29405a80310e71 0x462a58011181a 0xb82052c0c30499)) (q (w 0x2d6008860911fa 0xa2a05fc0111065 0x115a061c2891b9a 0xee4204840d1b82) (w 0x34c05c845681a7 0xeec05c8c9a81a7 0x39c06084430932 0xfc00440b98022))) (q (q (w 0x433f820c8183 0x39636e82fe81bb 0x39e57b8bb5074d 0xbfc20b841b115d) (w 0x30a441d40ed91b2 0x18641e8800f045a 0x1c1408781650b6e 0x1afc32f86970dae)) (q (w 0x35c19289590d8e 0x19e400b400f8626 0x5e57082230c96 0x1eb2078c2a705e1) (w 0x442a640f78022 0x4160088d868207 0x4d4088841d026d 0x1f12087c7b70872)))) (q (q (q (w 0x12b43a34111895a 0x9fa08cc0f70f8a 0x55c49d411b84b6 0x150421c80d51376) (w 0x1dc08fc5410f66 0x4a607b810515fe 0x190c12987871b5d 0x82407d81ea8257)) (q (w 0x151401d85410b1e 0x82414a80e681f7 0x3ec31388ff067e 0x4ac32187b30872) (w 0x15042a28771023e 0x41408c80f70252 0x1e4a073c747093e 0x3ee28089bb14f6))) (q (q (w 0x1ecc07d8375124d 0x1e0c19980930412 0x1e8405389170bf6 0x42c08887710366) (w 0x151401d85410c86 0x69c2b880110f5a 0x41424f801d01ce 0x15ec08240938e8e)) (q (w 0x10408140938126 0x1524008808881cf 0xdc07c40e781ce 0x216453240378f3a) (w 0x3b6076878281f3 0x2f9c20b80e50d29 0x17cc00440e5960a 0x44285858081f7)))))) (q (q (q (q (q (w 0x39c085c21b020b 0x46628587ea8223 0x142c6a983bd001d 0x443d686430f06) (w 0x24c00887ad0322 0x1f1408880e70f66 0x4663218118801f 0x3aa08fc50b0585)) (q (w 0x1a5c0b288e10416 0x4641de83250d8e 0xc4c00887ad01ae 0x3c3df811f0f02) (w 0x3e08880e70126 0x1eb404980ed0ee1 0x444008800f0a92 0x3e3dd80310f76))) (q (q (w 0x42201bc0370ed1 0x1ee2073c31d0fde 0x1b1c3868a651b2a 0x426431878e81db) (w 0xdc1cf85bd06d6 0xdc6ae87ee806f 0x39c07686ad0cde 0x151407b87c50076)) (q (w 0x29c049800f0a82 0x1ab46ae8766806f 0x3654428870d06d6 0x3543bb876919da) (w 0x1f143c180a7006e 0x3c07b85450076 0x3c2a0802d0126 0x23408485bc806f)))) (q (q (q (w 0x3b4337869717ce 0xec2a087c50626 0x3dc01b80d70a8a 0x15040168093001e) (w 0x6cc3bb4037801e 0x39c431408d8f4e 0x1c6c5eb8d9281af 0x36543858705077a)) (q (w 0x23406b80cf020e 0x24c05382a10872 0x443d685450076 0x2363e2800f0a82) (w 0x1e0c0488d550f65 0xec2a087c5011a 0xb400887ad001e 0x3e0078541006e))) (q (q (w 0x7bc1d6811513f5 0x31c40c640378e22 0x1d1a046c2f711b2 0x614081400f801e) (w 0x1f7c15789c081af 0x190c5f582090802 0x3b65b083ba81cf 0x44321858f0501)) (q (w 0x1ecc66d8234820f 0x443d680d50126 0x44601680d68213 0x4cc00641098212) (w 0x19bc32f830d1276 0x1b1c3bc878b0d5a 0x45606a8a6519b6 0x197432a86a50019))))) (q (q (q (q (w 0x25dc34a815b0262 0x1e3c18682a717ce 0x35408a879d0efe 0x443d681090222) (w 0x35603b800d8126 0x1342f88bc3053d 0xcb43b980e30af2 0x822026c78304a6)) (q (w 0x299c0358d7f11ee 0x94c02687b3124e 0x3543d6800d0126 0x44400780d70022) (w 0x15040c28088801b 0x82006c011001a 0x13b406d859101da 0x142c2d383ed09e2))) (q (q (w 0x13743078643020e 0x1043b840218a82 0x44a06ac00d009b 0x142c40380e70022) (w 0x3c3b880f5001e 0x1eea006c0d5001a 0x342a287ef039a 0x340078a6b01ea)) (q (w 0x1e840d9877081ab 0x3600680d50a8a 0x29c00780f50205 0x152404440d5801a) (w 0x1cba044c01101aa 0x1ecc533806f041e 0x4400687ad0126 0x24e044854115fe)))) (q (q (q (w 0x8243c18af70155 0x2bfc04983050666 0xec2a0800f0d26 0x4404485450efa) (w 0x1504016800d014e 0x2dfc01b40938112 0x1db40d487590e22 0x24c006800f135e)) (q (w 0xeb201bc5450a82 0x340538333036e 0xec2a08093034e 0x1cba06ac00f0a8a) (w 0x35410481eb0e22 0xdc21c8aff0362 0x1eb4049800f0d26 0x1504008800d014e))) (q (q (w 0xb404485450076 0x363a380890a82 0xcdc091819b01f9 0x3e1298189031a) (w 0x34103825117e1 0x1fc04140378436 0x8240618c15052e 0x3bc01b8c1b04da)) (q (w 0x34321834b04de 0x8d401bc21b0082 0x1e0c02080110a9a 0x1eb406f808c80ff) (w 0x441a887ac8113 0x23640bd8a588127 0x37c04980890f4a 0x1fe00887ad00fe))))))) (q (q (q (q (q (q (w 0x443d682f5001d 0x1fe03f87ba801f 0x1dc60d87f9159d 0x15c10a8ad517b2) (w 0x44321832f0436 0x273449b4057801a 0x824493803904e2 0x298c020812b04a6)) (q (w 0x127c0cb4089801a 0x1eb43c987830112 0x15e020801100ae 0x10400880370a99) (w 0x211408d805a806f 0x58409383f50246 0xc1c1b5834b018e 0xc1431285c50616))) (q (q (w 0x298c09287c7187e 0x1e843d680df001a 0x10401c80110c86 0x313c27a81268113) (w 0x8242af82690192 0xc2c31285c50112 0x1f1c61f8305060e 0xe40a8875d024a)) (q (w 0xd2c02086430f42 0x1eb406f800d14c6 0x1e0c02b82a70022 0x1eb424f84a1094a) (w 0x2343d040898022 0x1eb4044878301be 0x153402b80370022 0x1eec03f80410022)))) (q (q (q (w 0x10403080410ee2 0x37c07840378f76 0x15e137800c8083 0x36ca030c0df19b5) (w 0x7400684cf00f2 0x3164128401d8076 0xc10d88b3109e 0xdc01180c104aa)) (q (w 0x37c08787968007 0x150400780aa80f3 0xdc3c180df0f42 0x7a400e400f81ee) (w 0x3c5a1802f012e 0x3400187a10f06 0xdc2a2803b0a82 0x3e01d87c68007))) (q (q (w 0x3045c8805704a1 0x151410d847500ee 0x8e01b80230006 0x1c22017c0551a41) (w 0xbc4dd879306d6 0x1e840d6801d0122 0xec2a0803f08ea 0x1e0c0d380f70a8a)) (q (w 0xdc001800f0046 0x1dc401b85410f66 0x1e4a001c0370a8a 0xc143ae87831b32) (w 0x17c14e81f10762 0xc05387ad001a 0x2204006400f8022 0x6c43a811c803b))))) (q (q (q (q (w 0xb5c12b876b00d6 0x48c0aa8c9d0012 0x2a5414e8abf06b6 0x8245f4817706e6) (w 0x3c1298af717c6 0xc00680d7003a 0x1c5c09d8cc4801f 0x8e00681a71a32)) (q (w 0x6bc3c888e517dd 0x57c3ae806b09ea 0x210c1258b57117e 0x343448d82090c0a) (w 0x8c14e85db0206 0x69c3c18d1901be 0x29c3d6800d001e 0x3e0c280110006))) (q (q (w 0x1d743e38dd50f25 0xb8c62587b30122 0x443d686430662 0x1504001800d0076) (w 0x9e440980c08047 0x1ca414283af004a 0x8c104824b052a 0x340fa8d19003a)) (q (w 0x1ffa011c00f0006 0x340fa8d1915ee 0x134001800f0046 0xc8415782fc8007) (w 0xc00686430436 0x10ac273863c801f 0xf2a011c003101e 0x8c4838491076a)))) (q (q (q (w 0xc008850b11c2 0x42a007c00f040e 0x84c07540238006 0xc008812111c2) (w 0x1e8a007c00f0046 0x40c00680f5065e 0xc0c9400f801e 0x3ea007c00f0047)) (q (w 0x142c02986f1089e 0x9600780030c86 0x21a017c00307ba 0x11bc00485910166) (w 0x2d5c4628b15015e 0xafc37885f309e2 0x142c2d382090226 0x17c00180110c86))) (q (q (w 0x3aa01bc00f001a 0xc00882131732 0x3c006805f006e 0xc0178021005e) (w 0x17e201bc00f0a92 0x168427a84e90f52 0x44c15f8cb3162a 0x4428585a70496)) (q (w 0xdc00782090006 0xc0178021005e 0x412008c00f0a92 0x44010c2130006) (w 0x460018011020e 0x8450880a30411 0x42017c0030a16 0x32cc10440118046)))))) (q (q (q (q (q (w 0xa740f88025075e 0x142c010802f00be 0x3c006801d0006 0x64c04740218022) (w 0xc00e8021063e 0x36008800f001a 0x342a080030059 0xe8a006c9d70007)) (q (w 0x2143558695002e 0x3144bb836706ca 0x141c3c482a7061e 0x312007c1351312) (w 0x1f043c0801186d6 0x1912007c135001e 0xa4442240178006 0x1bc3578233095e))) (q (q (w 0x115c2358158803b 0x182424c85e70172 0x1572010c00303ca 0x194320818305ca) (w 0x8426084b70b56 0x141400e872f03ca 0x1eb44c485010a06 0x1ff41b38365019e)) (q (w 0x2ac635874706c6 0x2d0c05080cd018a 0x1f1409a81850f06 0x343c987c5001e) (w 0x34a007c7b30f76 0x179c24c843116ea 0x131c0f485cf0c12 0x1f1c06787ad015a)))) (q (q (q (w 0x2ac63587470ffa 0x28406680c50022 0x1e4c09a87831686 0x1f14001800f001a) (w 0x614045400f8f66 0x3e001800f0023 0x31ac334861100c5 0x1e8200ec06114ae)) (q (w 0xc1d4400f801e 0x155a007c00f0043 0x1baa011c4250a26 0x12bc115858b0a1e) (w 0x175c42888c70c2a 0x109c1e08422804b 0x1b94326850f00e6 0x10cc1f385bf0aea))) (q (q (w 0xc28084f909f6 0x97c21389d8805b 0x18bc3f6855708be 0xd34011802d1126) (w 0x1aec38d87150dba 0x48c098812f0d32 0x16c35286a70d56 0x8e1b582a71452)) (q (w 0xf2424f89030b09 0x33c3d68a050c12 0x1f6c10e8be71356 0x1a94354800902b6) (w 0x1741d1852b168e 0xb60018045030a 0x1bf434b8c1d1015 0x1b9c34085750b7e))))) (q (q (q (q (w 0x240058a910c9a 0x34a42958b470866 0x48c098812f15e2 0x2e0018045030a) (w 0x2d4c35782110e5d 0xf245028585093e 0x2d1c3048009043a 0x1ff43d680cf0a56)) (q (w 0x2c0628c6b12ee 0x1e0c5a1802d051a 0x1f1400780450142 0xbe3c9800d0006) (w 0x1f1c011836b0049 0x343e287831686 0x1eec0178793001e 0x1f1a011c7a10042))) (q (q (w 0x35840114025987e 0x31ac005802c8047 0x1e4c3c1830f054e 0x343e280230f5a) (w 0xc3c012400b801e 0x1e4c005878301be 0x343e280230f5a 0xc00887a10042)) (q (w 0x3e2db87c48017 0x460ad869901b1 0x2852011c95d0239 0xc54140258006) (w 0xbe11280dc805b 0x7dc2b5853d0a35 0x2abc10440378006 0xee0f88d1910e2)))) (q (q (q (w 0x2f9c097802f05e1 0x366c178402f854e 0x65a009c013002a 0x1eb44328351030a) (w 0xb2c12e8670802b 0x4098804b06a6 0x64112820d0cfe 0x194c42e80410902)) (q (w 0x19a4335843d0d36 0x37c52887e1129e 0x1b146314001854e 0x4c098802f0d2a) (w 0x37c4aa80df054e 0x148414740018002 0x7d44a0856b0f8e 0x127c3e284ad0e8e))) (q (q (w 0x40c287bb0006 0x1eb443280df054e 0x8405f80150f26 0x4e16e83ac8003) (w 0x4d4153801d00f1 0x1e0c00087b301a2 0x843c98003014e 0x1ad2000c003142a)) (q (w 0x1c5c10440158a1a 0xec414c829d052a 0x9741224019834e 0x146402482250596) (w 0x63c5f388fb06a6 0x19bc34b8657114a 0x2f453286c70d82 0x2fc3d680df093e))))))))) (q (q (q (q (q (q (q (w 0x7609a8783054e 0x2a7c68f80390011 0x6143dd806d053a 0x1544532402f8002) (w 0xac18286c51196 0x1e0c05f87ad0032 0x37c0c28135014e 0x2fc3d680a70f06)) (q (w 0x1eec036829d0f66 0xae000802f0f26 0xdc3a484cb0a35 0x347c060402f8006) (w 0x10c201bc29d153e 0xe6001856d1252 0xdc01c852102a5 0x2fc0d381850a3a))) (q (q (w 0x1f1201bc0010056 0x742b58501098a 0x1eb40d380370f66 0xac0538783017e) (w 0xc50a80030002 0x600183a90f26 0x52c017829d0219 0xc4738396803b)) (q (w 0xbe03e84608057 0x1dc201bc0031369 0x1114324403f8002 0xde001819f006e) (w 0xeb41d883870cd9 0x1a2020cbe7060a 0x10cc64e84f90076 0x140468b847f0ab2)))) (q (q (q (w 0x1a5436286dd001e 0x1e4c01b80cf0082 0xfc419886b0f5a 0x1d32007c003142a) (w 0x13cc224875d0646 0x1f1404c80450012 0xde00187ad1a2e 0xdc01dc003114d)) (q (w 0xfc007879313f2 0x1eec0018a15014e 0x53c1f888b4801f 0x10a003c003000e) (w 0x33c64e815d1ba2 0x204222802f0342 0xc3d98009043a 0xac2be898c805f))) (q (q (w 0x43b88047005e 0xc41987ad0c8a 0xc1d4800f0f76 0xc4c072400f90ca) (w 0x2dbc3e287470322 0x1e4c50a88330f5a 0x3c01f81db014e 0x3e01087bb0006)) (q (w 0x68a015c00309ed 0xc0d2402f8006 0x10600181a0806f 0x1122021c0031241) (w 0xc5f040498006 0x13600184d88097 0x2222029c00300e9 0xc2e840558006))))) (q (q (q (q (w 0x16e0018ba480af 0x1af202ec0030ebd 0xc0b5405f8006 0x18e001809c80c3) (w 0x292001c0030051 0xa60f1897d0a6a 0xec24280490011 0x148423880ca8077)) (q (w 0x10440794065814e 0x1a401c406d9832 0x78c28f809b104a 0x1a601080bf0a3a) (w 0x13cc07480351245 0x17c0048b750862 0x78c242814b12ba 0x17e04080c0806b))) (q (q (w 0xa9c35081230082 0x14043e3836d0f8a 0x1d743c9801d0072 0x1c034803500ca) (w 0x840f180bf0a3a 0x36440258208803b 0x17402f4035898e 0x21ac01a802900da)) (q (w 0xa600e8021017e 0x1a8201ac0bf0f59 0x1ddc38c81630a2e 0x22046c583fd0e9e) (w 0xa742ed873906c6 0xa9c0d380710062 0x2ec1c48cb68063 0xc43ba833b1702)))) (q (q (q (w 0x1d9c3b78019060a 0x6010800f0002 0x2200cc6510f99 0xc6024805500b6) (w 0x400c80710f75 0x6432800f034e 0x3e012803f0052 0xd8c0bc801301c1)) (q (w 0x1404270862f0246 0x3564021803900ce 0x1c4c3ae886f00b6 0x1bec38d80150d9e) (w 0x1fa43d68c5f0872 0x1f1c04887b30032 0xfc00081e3003a 0x3e3c982a7001e))) (q (q (w 0x42a787310129 0x4012800e8003 0x60538783007e 0x74c63a87d50ab1) (w 0xa3459e802f03a2 0x3e35286d70746 0x1dc2009c1dd0075 0x31200ac0010016)) (q (w 0x15c0c84019825a 0x1b5c022837d0012 0xc3c2538a590fc6 0x18c64e87bb0f8a) (w 0xba43d08771027a 0xda00ec0010016 0x3fc0408123019e 0x1ff43ae8009018a)))))) (q (q (q (q (q (w 0x743e2830f008a 0x1eb43d08771000e 0x76000800b0f26 0x240918011001d) (w 0x1eec03e805300c6 0x3e02387c5061e 0x32b41b383bf0dd1 0x1f6c62d83a308fa)) (q (w 0x1b6c2ec86ad0d7e 0x29643f186e10dae 0xc3c253800f193a 0x1dc415387bb0f8a) (w 0x1eb43d0801d0f66 0x2e000800b0f26 0x1eec3e284a704e5 0x743d984390016))) (q (q (w 0xb32005c0bf0f5a 0x90c40e400f83ae 0x3043fe827518b6 0xa9c003800f0f8a) (w 0x64442c8bc6800f 0x1f143d980310e8e 0x1d72008c2e903ae 0x1f143d987fd0032)) (q (w 0x1e840038ad30022 0x2c00080150f26 0x1eea003c0bf0f5a 0x1c00a80010066) (w 0x3e406788088017 0x14d405b849f009a 0x35543a3401196ce 0x3c3d980110122)))) (q (q (q (w 0x1d1a007c7c50062 0x463ae8013037e 0x131c2e7803d0919 0x2b94058815c8027) (w 0x2fc69b88090152 0x1f1c4e1875c8033 0x10e400c80130122 0xc3c00780110f66)) (q (w 0x2c3c987a10f8a 0x69c1748001002a 0x840038035017e 0xb43c14001804a) (w 0x1e0a003c001002a 0x8400380510002 0x2003c3730003 0x94c000400b86f6))) (q (q (w 0x460aa8000801f 0x2009c1470001 0x50c0004015829a 0x760a480008033) (w 0x2014c3770001 0xd6c000402d827e 0xc61c18000805f 0x2019c2470001)) (q (w 0xdfc00040358702 0xee15e8000806f 0x201ec61d0001 0x1fdc000403f965e) (w 0x10e5f680008083 0x2022cbe90001 0x308c000404797ba 0x12e49380008093))))) (q (q (q (q (w 0x2026caa30001 0x35fc0004053961a 0x15e57b800080ab 0x202dcdc30001) (w 0x24dc000405d9792 0x18e258800080bf 0x2032cb650001 0x1dac00040678c6a)) (q (w 0x1b66dd800080d3 0x2037ca950001 0x40400040719a42 0x16602c800080e7) (w 0x2030c0610001 0x263c3b440019156 0x1ab433783a10ef6 0xfe473803e80eb))) (q (q (w 0x1de3de80690091 0xd610480350085 0x3f2021c5f10731 0x10203cc18b131e) (w 0x1ea00dc01b003e 0x11410481170536 0x69c005816d006e 0x2af414d8a788017)) (q (w 0x17c0378001006a 0x15f400b401f801e 0xd61388285002f 0x19c037804d0412) (w 0x20c6eb800f003e 0x401e805f000a 0x1d3a000c021001e 0x1db43bb88db1192)))) (q (q (q (w 0x2200fc7690eca 0x4600080110282 0x1e043b7804f0f3d 0x8a01bcc9d14b2) (w 0x7e431c85e108ee 0xc01580390b2e 0x1d437080370a3e 0x160c30483630f5a)) (q (w 0x2c2411d822f0096 0x18c02d82a30be2 0x504009812300c2 0x1b40008047051a) (w 0x1f14035801b00d2 0x3c10e828b004e 0x1c43e40038022 0x16ea011c2710086))) (q (q (w 0x1e433486f70122 0xbc15287710f5a 0x19c2b980bf0046 0x11c008806d0006) (w 0x3c00081230026 0xa6c57580548007 0x5c0204011957a 0xfc02e802380ca)) (q (w 0x3c00880490006 0x1c10440278002 0x316c3d0400780ae 0x62c3e786a50f06) (w 0x5c145806b0f8a 0x48c1b18007003e 0x440248003007e 0x8c0138001001e))))))) (q (q (q (w 0xc01f800f0092 0x17c402540118002 0x1e8200bc0610062 0xa43c18771009e) (w 0x1bdc62f401f86c6 0x62c33487b30122 0x7c01782a50ee2 0x1f1405a87ad002e)) (q (w 0x32544e6828b00d6 0x44002806d043a 0x3c00081230006 0x11400383ac8007) (w 0x160d38bdb00ae 0x6c2f8800b0095 0x1244e6807100ee 0x14009802d0032))) (q (q (w 0x3c0008005116e 0x9400680210006 0xe03980208003 0x18c03380350095) (w 0x400787e900b2 0xec0298008800b 0x40078275000a 0x141038002800b)) (q (w 0xcc04f40058002 0xc000801d002a 0x2001c001000a 0x10800300a2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h95 h120 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u87 := (R (R (R Z4030 u23 23) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u115 := (R (R (R Z4154 u51 51) u56 56) u120 120)
  have u117 := (R (R (R Z4158 u53 53) u56 56) u120 120)
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1932 98),(R u127 Z3051 127)⟩,⟨(R u87 Z343 87),(R u87 Z1161 87),(R (R Z2195 u47 47) u59 59),Z3505⟩,⟨Z562,(R Z1392 u95 95),Z2329,Z3849⟩,⟨Z722,Z1535,(R (R u115 Z2642 115) u119 119),Z4041⟩⟩,⟨⟨(R u65 Z118 65),Z970,(R u55 (R u39 Z1977 39) 55),(R Z3118 u128 128)⟩,⟨(R u1 Z420 1),Z1225,Z2224,Z3596⟩,⟨Z617,Z1423,Z2359,Z3897⟩,⟨(R Z774 u95 95),(R (R Z1630 u31 31) u64 64),(R (R (R u117 Z2748 117) u119 119) u125 125),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1012 82),Z2093,(R Z3228 u125 125)⟩,⟨Z486,(R Z1283 u81 81),Z2258,Z3718⟩,⟨Z651,Z1442,(R u127 Z2411 127),Z3929⟩,⟨Z790,(R u39 Z1753 39),Z2941,Z4140⟩⟩,⟨⟨Z275,(R u18 Z1087 18),(R u34 Z2132 34),Z3452⟩,⟨Z532,(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3764⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),Z2466,Z3959⟩,⟨Z812,(R u98 Z1839 98),Z2994,Z812⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1942 98),(R u127 (R u115 Z3061 115) 127)⟩,⟨Z386,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2200,Z3546⟩,⟨Z581,Z1398,Z2333,Z3861⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,Z2647,Z4049⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z982 18),(R u39 Z2020 39),(R Z3123 u128 128)⟩,⟨(R u65 Z434 65),(R Z1259 u17 17),Z2230,Z3616⟩,⟨Z626,Z1427,Z2364,Z3907⟩,⟨Z778,Z1649,(R (R (R Z2776 u50 50) u53 53) u56 56),Z4114⟩⟩,⟨⟨(R u1 Z207 1),(R u87 Z1052 87),Z2102,Z3318⟩,⟨Z498,(R u18 Z1297 18),Z2265,Z3733⟩,⟨Z656,Z1446,(R u127 Z2424 127),Z3937⟩,⟨Z794,(R u115 Z1792 115),Z2958,Z4165⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1103 82),(R u98 Z2151 98),Z3462⟩,⟨Z543,Z1341,Z2304,Z3794⟩,⟨Z695,Z1503,(R Z2482 u128 128),Z3966⟩,⟨Z816,(R u39 Z1854 39),Z3001,Z816⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u87 Z949 87),(R u98 Z1949 98),Z3087⟩,⟨Z401,Z1199,Z2207,Z3574⟩,⟨Z593,Z1403,Z2342,Z3868⟩,⟨Z752,Z1546,(R u115 Z2683 115),Z4056⟩⟩,⟨⟨Z174,(R u82 Z998 82),(R (R Z2060 u103 103) u120 120),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u65 Z443 65),Z1267,Z2242,Z3632⟩,⟨Z632,Z1432,Z2369,Z3915⟩,⟨Z782,(R (R Z1657 u95 95) u128 128),Z2799,Z4124⟩⟩,⟨⟨(R u65 Z225 65),(R u87 Z1063 87),(R Z2111 u97 97),Z3328⟩,⟨Z513,(R u18 Z1305 18),Z2269,Z3741⟩,⟨Z660,(R (R Z1471 u31 31) u61 61),Z2448,Z3944⟩,⟨Z804,(R u34 Z1812 34),(R Z2963 u125 125),Z804⟩⟩,⟨⟨(R u39 Z315 39),(R u82 Z1113 82),(R u98 Z2158 98),Z3488⟩,⟨Z548,(R (R Z1367 u31 31) u59 59),Z2313,Z3816⟩,⟨Z706,Z1516,(R Z2487 u128 128),(R (R Z3977 u56 56) u120 120)⟩,⟨Z820,(R u117 Z1898 117),Z3010,Z820⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u87 Z960 87),(R u39 Z1965 39),(R (R Z3096 u59 59) u64 64)⟩,⟨Z406,(R u87 Z1213 87),Z2219,Z3589⟩,⟨Z613,Z1411,Z2355,Z3879⟩,⟨Z765,Z1552,(R u117 Z2733 117),Z4064⟩⟩,⟨⟨Z185,(R u82 Z1008 82),Z2076,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z450 65),Z1274,Z2254,Z3641⟩,⟨Z646,Z1438,Z2375,Z3919⟩,⟨Z786,(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z4132⟩⟩,⟨⟨(R u65 Z233 65),Z1076,(R Z2116 u97 97),Z3341⟩,⟨Z524,(R u82 Z1323 82),Z2273,Z3759⟩,⟨Z667,(R Z1494 u95 95),(R (R Z2460 u47 47) u64 64),Z3951⟩,⟨Z808,(R u98 Z1829 98),Z2969,Z808⟩⟩,⟨⟨Z331,(R u82 Z1120 82),Z2166,Z3495⟩,⟨Z555,Z1381,(R Z2325 u125 125),Z3837⟩,⟨Z718,Z1530,(R u115 Z2624 115),Z4034⟩,⟨Z824,(R u34 Z1911 34),(R Z3017 u114 114),Z824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z906 82),(R u98 Z1936 98),(R u127 (R u115 Z3055 115) 127)⟩,⟨(R Z348 u103 103),(R u87 Z1167 87),(R (R Z2196 u47 47) u59 59),Z3506⟩,⟨Z564,(R Z1393 u95 95),Z2330,Z3854⟩,⟨Z723,Z1536,(R (R u115 Z2643 115) u119 119),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z971 18),(R (R u39 Z1980 39) u47 47),(R Z3119 u128 128)⟩,⟨(R u1 Z421 1),(R Z1234 u120 120),Z2227,Z3613⟩,⟨Z618,Z1424,Z2361,Z3901⟩,⟨(R Z775 u95 95),(R (R Z1631 u31 31) u64 64),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4076⟩⟩,⟨⟨Z194,Z1023,Z2094,(R u127 Z3258 127)⟩,⟨Z488,(R Z1285 u81 81),Z2259,Z3719⟩,⟨Z652,Z1443,(R u127 Z2414 127),Z3930⟩,⟨Z791,(R u39 Z1764 39),Z2942,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨Z287,(R u18 Z1088 18),(R u34 Z2137 34),Z3456⟩,⟨Z539,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3765⟩,⟨Z674,Z1500,Z2468,Z3960⟩,⟨Z813,(R u98 Z1840 98),Z2995,Z813⟩⟩⟩,⟨⟨⟨Z88,Z917,(R u98 Z1943 98),(R u127 (R u115 Z3062 115) 127)⟩,⟨Z391,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2201,Z3553⟩,⟨Z584,Z1399,Z2337,Z3863⟩,⟨(R (R Z748 u31 31) u47 47),Z1541,(R (R (R Z2670 u50 50) u51 51) u56 56),Z4050⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z983 18),Z2052,Z3177⟩,⟨(R u65 Z437 65),Z1262,Z2232,Z3618⟩,⟨Z627,Z1428,Z2365,Z3908⟩,⟨Z779,(R (R Z1654 u95 95) u128 128),(R u117 Z2787 117),Z4115⟩⟩,⟨⟨(R u1 Z211 1),(R u117 (R u87 Z1053 87) 117),Z2103,Z3319⟩,⟨(R Z509 u66 66),(R u18 Z1299 18),Z2266,Z3735⟩,⟨Z657,Z1447,(R u127 Z2427 127),Z3938⟩,⟨Z795,(R (R Z1794 u97 97) u103 103),(R Z2959 u125 125),Z4167⟩⟩,⟨⟨Z300,(R u82 Z1107 82),(R u98 Z2152 98),Z3463⟩,⟨Z544,(R (R Z1363 u31 31) u59 59),Z2306,Z3799⟩,⟨Z701,Z1504,(R Z2484 u128 128),Z3970⟩,⟨Z817,(R u39 Z1867 39),Z3003,Z817⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u115 (R u87 Z950 87) 115),(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64)⟩,⟨Z403,(R (R Z1205 u23 23) u56 56),Z2209,Z3575⟩,⟨Z598,Z1404,Z2343,Z3873⟩,⟨Z757,Z1547,Z2693,(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨Z175,(R u82 Z999 82),Z2064,Z3220⟩,⟨(R u65 Z446 65),Z1268,Z2250,Z3635⟩,⟨Z633,Z1433,Z2370,Z3916⟩,⟨Z783,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2805 u114 114) u120 120),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R u117 (R u87 Z1064 87) 117),(R Z2112 u97 97),Z3333⟩,⟨Z518,(R u82 Z1316 82),Z2270,Z3745⟩,⟨Z663,(R (R Z1473 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3945⟩,⟨Z805,(R u98 Z1826 98),(R Z2964 u125 125),Z805⟩⟩,⟨⟨(R u39 Z318 39),(R u82 Z1114 82),(R u98 Z2160 98),Z3489⟩,⟨Z550,Z1369,Z2315,Z3823⟩,⟨Z713,Z1527,Z2488,Z3978⟩,⟨Z821,(R (R Z1900 u97 97) u103 103),(R Z3013 u114 114),Z821⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u115 (R u87 Z961 87) 115),(R u55 (R u39 Z1968 39) 55),Z3111⟩,⟨(R u1 Z408 1),(R u87 Z1214 87),Z2221,Z3591⟩,⟨Z614,Z1412,Z2356,Z3881⟩,⟨Z768,Z1606,(R u117 Z2736 117),Z4068⟩⟩,⟨⟨Z186,(R u82 Z1009 82),Z2077,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1277,Z2255,Z3680⟩,⟨Z647,Z1439,Z2376,Z3923⟩,⟨Z787,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2934 u59 59) u61 61),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1077 18),(R u34 Z2119 34),Z3417⟩,⟨Z528,(R u82 Z1325 82),Z2274,Z3760⟩,⟨Z668,(R (R Z1495 u95 95) u125 125),Z2462,Z3952⟩,⟨Z809,(R u98 Z1836 98),(R Z2989 u50 50),Z809⟩⟩,⟨⟨(R u87 Z332 87),(R u82 Z1121 82),Z2170,Z3496⟩,⟨Z556,(R Z1388 u95 95),(R Z2326 u125 125),Z3840⟩,⟨Z719,Z1532,(R u115 Z2630 115),Z4035⟩,⟨Z825,(R u34 Z1916 34),(R u127 Z3045 127),Z825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z907 82),(R u98 Z1937 98),(R u127 Z3056 127)⟩,⟨Z383,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2197,Z3521⟩,⟨Z565,Z1394,Z2331,Z3858⟩,⟨Z724,Z1538,(R (R u115 Z2645 115) u119 119),Z4047⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z972 18),(R u39 Z2013 39),(R Z3120 u128 128)⟩,⟨(R u1 Z423 1),Z1235,Z2228,Z3614⟩,⟨Z621,Z1425,Z2362,Z3902⟩,⟨(R Z776 u95 95),(R Z1632 u64 64),(R (R u117 Z2751 117) u125 125),Z4077⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z1046 u17 17) u23 23) u53 53),Z2096,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z491,(R Z1286 u81 81),Z2261,Z3722⟩,⟨Z653,Z1444,(R u127 Z2418 127),Z3931⟩,⟨Z792,(R u115 Z1780 115),Z2947,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z288,(R u18 Z1089 18),(R u98 Z2145 98),Z3458⟩,⟨Z541,(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3773⟩,⟨Z675,Z1501,Z2470,Z3964⟩,⟨Z814,(R u98 Z1841 98),Z2997,Z814⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z940 u17 17) u23 23) u51 51),(R u98 Z1944 98),(R u127 Z3063 127)⟩,⟨Z392,Z1182,Z2203,Z3561⟩,⟨Z588,Z1400,Z2339,Z3864⟩,⟨(R (R Z749 u31 31) u47 47),Z1542,(R u115 Z2681 115),Z4054⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z986 18),Z2055,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u65 Z440 65),Z1264,Z2233,Z3619⟩,⟨Z628,Z1429,Z2367,Z3909⟩,⟨Z780,(R (R Z1655 u95 95) u128 128),(R u117 Z2788 117),(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z1057,Z2106,Z3325⟩,⟨(R Z510 u66 66),(R u18 Z1302 18),Z2267,Z3737⟩,⟨Z658,(R (R Z1469 u31 31) u61 61),(R Z2430 u103 103),Z3939⟩,⟨Z796,Z1799,(R Z2960 u125 125),Z796⟩⟩,⟨⟨Z302,(R u82 Z1108 82),(R u98 Z2154 98),Z3465⟩,⟨Z545,(R (R Z1364 u31 31) u59 59),Z2309,Z3800⟩,⟨Z703,Z1510,(R Z2485 u128 128),Z3971⟩,⟨Z818,(R u117 Z1886 117),Z3004,Z818⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u115 Z952 115),(R u55 (R u39 Z1961 39) 55),(R (R Z3093 u59 59) u64 64)⟩,⟨Z404,(R u87 Z1210 87),Z2214,Z3578⟩,⟨Z611,Z1406,Z2344,Z3874⟩,⟨Z759,Z1548,(R (R Z2699 u114 114) u120 120),Z4062⟩⟩,⟨⟨Z176,(R u82 Z1000 82),Z2065,Z3222⟩,⟨(R u65 Z447 65),Z1271,Z2252,Z3637⟩,⟨Z634,Z1436,Z2371,Z3917⟩,⟨Z784,(R u98 Z1735 98),Z2912,Z4130⟩⟩,⟨⟨(R u65 Z231 65),(R u117 (R u87 Z1065 87) 117),(R Z2114 u97 97),Z3337⟩,⟨Z519,(R u82 Z1319 82),Z2271,Z3756⟩,⟨Z664,Z1478,(R (R Z2458 u47 47) u64 64),Z3946⟩,⟨Z806,(R u98 Z1827 98),Z2965,Z806⟩⟩,⟨⟨Z328,(R u82 Z1115 82),(R u98 Z2161 98),Z3491⟩,⟨Z551,Z1370,Z2317,Z3833⟩,⟨Z715,Z1528,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z3979⟩,⟨Z822,Z1905,(R Z3015 u114 114),Z822⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u115 (R u87 Z962 87) 115),(R u55 (R u39 Z1970 39) 55),Z3112⟩,⟨(R u1 Z411 1),(R u87 Z1216 87),Z2222,Z3593⟩,⟨Z615,Z1413,Z2357,Z3895⟩,⟨(R Z771 u95 95),(R (R Z1628 u31 31) u64 64),(R u117 Z2745 117),Z4069⟩⟩,⟨⟨Z187,(R u82 Z1010 82),Z2080,(R (R Z3226 u125 125) u128 128)⟩,⟨Z455,Z1280,Z2256,Z3706⟩,⟨Z648,Z1440,Z2377,Z3924⟩,⟨Z788,Z1746,(R (R Z2935 u59 59) u61 61),Z4138⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1081 18),(R u34 Z2125 34),Z3437⟩,⟨Z529,(R u82 Z1328 82),Z2276,Z3762⟩,⟨Z669,(R (R Z1496 u95 95) u125 125),Z2463,(R (R Z3957 u56 56) u120 120)⟩,⟨Z810,(R u98 Z1837 98),(R Z2991 u50 50),Z810⟩⟩,⟨⟨(R u87 Z334 87),(R u87 Z1156 87),(R (R Z2191 u47 47) u59 59),Z3498⟩,⟨Z558,(R Z1389 u95 95),(R Z2327 u125 125),Z3841⟩,⟨Z720,Z1533,(R u115 Z2635 115),Z4039⟩,⟨Z829,(R u34 Z1918 34),(R u127 (R u115 Z3049 115) 127),Z829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z910 82),(R u98 Z1938 98),(R u127 Z3057 127)⟩,⟨Z384,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2198,Z3545⟩,⟨Z571,Z1395,Z2332,Z3860⟩,⟨(R Z746 u47 47),Z1539,(R (R u115 Z2646 115) u119 119),Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z981 18),(R u39 Z2016 39),(R Z3122 u128 128)⟩,⟨(R u1 Z426 1),Z1248,Z2229,Z3615⟩,⟨Z622,Z1426,Z2363,Z3903⟩,⟨Z777,Z1643,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4078⟩⟩,⟨⟨(R u1 Z205 1),(R u87 Z1051 87),Z2097,Z3317⟩,⟨Z497,Z1288,Z2262,Z3724⟩,⟨Z654,Z1445,(R u127 Z2420 127),(R (R Z3936 u56 56) u120 120)⟩,⟨Z793,Z1781,Z2948,(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1095 18),(R u98 Z2148 98),Z3460⟩,⟨Z542,Z1337,Z2303,Z3774⟩,⟨Z694,Z1502,Z2472,Z3965⟩,⟨Z815,Z1852,Z2998,Z815⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u87 Z948 87),(R u98 Z1948 98),Z3071⟩,⟨Z400,Z1196,Z2205,Z3572⟩,⟨Z590,Z1401,Z2341,Z3866⟩,⟨(R (R Z750 u31 31) u47 47),Z1545,(R u115 Z2682 115),Z4055⟩⟩,⟨⟨Z172,(R u82 Z997 82),(R (R Z2058 u103 103) u120 120),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u65 Z441 65),Z1265,Z2240,Z3620⟩,⟨Z630,Z1430,Z2368,(R (R Z3914 u56 56) u120 120)⟩,⟨Z781,(R (R Z1656 u95 95) u128 128),(R u117 Z2789 117),Z4122⟩⟩,⟨⟨(R u65 Z221 65),(R u117 Z1058 117),Z2109,Z3327⟩,⟨Z512,(R u18 Z1303 18),Z2268,Z3739⟩,⟨Z659,(R (R Z1470 u31 31) u61 61),Z2435,Z3940⟩,⟨Z797,(R u34 Z1810 34),(R Z2961 u125 125),Z797⟩⟩,⟨⟨(R u39 Z309 39),(R u82 Z1109 82),(R u98 Z2157 98),Z3467⟩,⟨Z546,(R (R Z1366 u31 31) u59 59),Z2311,Z3813⟩,⟨Z704,Z1513,(R Z2486 u128 128),Z3972⟩,⟨Z819,(R u117 Z1888 117),Z3007,Z819⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u115 Z953 115),(R u55 (R u39 Z1964 39) 55),(R (R Z3094 u59 59) u64 64)⟩,⟨Z405,(R u87 Z1211 87),Z2217,Z3579⟩,⟨Z612,Z1407,Z2345,Z3875⟩,⟨Z763,Z1551,(R u117 Z2732 117),Z4063⟩⟩,⟨⟨Z184,(R u82 Z1007 82),Z2067,Z3223⟩,⟨(R u65 Z449 65),Z1273,Z2253,Z3639⟩,⟨Z645,Z1437,Z2374,Z3918⟩,⟨Z785,(R u98 Z1736 98),Z2922,Z4131⟩⟩,⟨⟨(R u65 Z232 65),(R u117 Z1069 117),(R Z2115 u97 97),Z3339⟩,⟨Z522,(R u82 Z1322 82),Z2272,Z3758⟩,⟨Z666,Z1490,(R (R Z2459 u47 47) u64 64),Z3950⟩,⟨Z807,(R u98 Z1828 98),Z2966,Z807⟩⟩,⟨⟨(R u87 Z329 87),(R u82 Z1119 82),(R u98 Z2163 98),Z3493⟩,⟨Z554,Z1375,(R Z2323 u125 125),Z3835⟩,⟨Z716,Z1529,(R u117 (R u115 Z2525 115) 117),Z3980⟩,⟨Z823,(R u34 Z1910 34),(R Z3016 u114 114),Z823⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u115 Z963 115),(R u55 (R u39 Z1974 39) 55),Z3117⟩,⟨(R u1 Z415 1),Z1222,Z2223,Z3595⟩,⟨Z616,Z1421,Z2358,Z3896⟩,⟨(R Z773 u95 95),(R (R Z1629 u31 31) u64 64),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4070⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1011 82),(R Z2089 u33 33),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z483 u2 2),(R Z1282 u81 81),Z2257,Z3716⟩,⟨Z650,Z1441,Z2380,Z3925⟩,⟨Z789,(R u39 Z1751 39),(R (R Z2938 u59 59) u61 61),Z4139⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1083 18),(R u34 Z2131 34),Z3439⟩,⟨Z531,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3763⟩,⟨Z670,(R (R Z1497 u95 95) u125 125),Z2465,Z3958⟩,⟨Z811,(R u98 Z1838 98),Z2992,Z811⟩⟩,⟨⟨(R u87 Z340 87),(R u87 Z1158 87),(R (R Z2193 u47 47) u59 59),Z3500⟩,⟨Z560,(R Z1390 u95 95),(R Z2328 u125 125),Z3847⟩,⟨Z721,Z1534,(R (R u115 Z2641 115) u119 119),Z4040⟩,⟨(R u18 Z891 18),(R u34 Z1924 34),(R u127 Z3050 127),(R u18 Z891 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
