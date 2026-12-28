import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s390224 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1646787) (lf 16980484285) (lf 9518817198302440800262)) (node (lf 100615985488019) (lf 102157552558725185994768402) (lf 3539325) (lf 100615985488019)) (node (lf 1466531) (lf 68725718556701) (lf 1491118) (lf 1466531)) (node (lf 12148170901) (lf 68727060930637) (lf 136353804124246) (lf 12148170901))) (node (node (lf 13355901063) (lf 127007486173319) (lf 3457359) (lf 13355901063)) (node (lf 972878685320454294) (lf 14564368533) (lf 133051108442136) (lf 972878685320454294)) (node (lf 8486285992611741450374) (lf 1859683) (lf 1573046) (lf 8486285992611741450374)) (node (lf 1515577) (lf 1666395641519816786) (lf 131956831289446) (lf 1515577))) (node (node (lf 96217938911371) (lf 129207314800843) (lf 3440993) (lf 96217938911371)) (node (lf 10478164998020038606868) (lf 1777753) (lf 1335454) (lf 10478164998020038606868)) (node (lf 1417261) (lf 128108608413863) (lf 14362869846) (lf 1417261)) (node (lf 9150418326558640242840) (lf 9150688575524852891828) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 12013756563) (lf 183623744045126) (lf 3441009) (lf 12013756563)) (node (lf 87971601760398) (lf 1794139) (lf 16644292728) (lf 87971601760398)) (node (lf 106114751783085) (lf 9150634525732254580904) (lf 16107724912) (lf 106114751783085)) (node (lf 1135011022027194524) (lf 136905573990584) (lf 1135011022027194524) (lf 1135011022027194524)))) (node (node (node (lf 1597575) (lf 1876169) (lf 3449251) (lf 1597575)) (node (lf 118208171532423) (lf 133605361377491) (lf 10939990040) (lf 118208171532423)) (node (lf 1417385) (lf 123709890977949) (lf 13825851470) (lf 1417385)) (node (lf 12685058197) (lf 132507057873069) (lf 138553095848026) (lf 12685058197))) (node (node (lf 335897) (lf 8486466154191170060422) (lf 3408215) (lf 335897)) (node (lf 6107144219) (lf 1761367) (lf 10940022812) (lf 6107144219)) (node (lf 12416524455) (lf 8929278099347788546210) (lf 14362787926) (lf 12416524455)) (node (lf 101717107974297) (lf 16443662563) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 113810124955783) (lf 8634004080183119200394) (lf 3359079) (lf 113810124955783)) (node (lf 121506840682651) (lf 66526963769429) (lf 1294403) (lf 121506840682651)) (node (lf 15906218155) (lf 127558852591782) (lf 1876160) (lf 15906218155)) (node (lf 352283) (lf 66528306077785) (lf 352283) (lf 352283))) (node (node (lf 1220629) (lf 13893157006) (lf 3506547) (lf 1220629)) (node (lf 123705863954589) (lf 1558295504352788506) (lf 1490979) (lf 123705863954589)) (node (lf 132504104607919) (lf 1630362445917470762) (lf 123159127523406) (lf 132504104607919)) (node (lf 106115288670369) (lf 2072795) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 1335443) (lf 1630279) (lf 3326245) (lf 1335443)) (node (lf 31337759301653) (lf 8929206032956583854226) (lf 13087473688) (lf 31337759301653)) (node (lf 1368103) (lf 139103322218653) (lf 1425509) (lf 1368103)) (node (lf 101717107957911) (lf 9298226494919463764140) (lf 131956428636256) (lf 101717107957911))) (node (node (lf 10403045515) (lf 15638143177) (lf 3539287) (lf 10403045515)) (node (lf 120407060603019) (lf 1540278906820018198) (lf 13087506460) (lf 120407060603019)) (node (lf 15637881001) (lf 1941733) (lf 1876150) (lf 15637881001)) (node (lf 136902151184567) (lf 1099011914909499570) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 927837190347636870) (lf 7315628109) (lf 3539303) (lf 927837190347636870)) (node (lf 8117414157133615939724) (lf 123709622509781) (lf 14631026778) (lf 8117414157133615939724)) (node (lf 97318524510375) (lf 66527500754985) (lf 16241918066) (lf 97318524510375)) (node (lf 68723570745373) (lf 1693419988130136120) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 954862087250813074) (lf 925775) (lf 3449251) (lf 954862087250813074)) (node (lf 106113677893785) (lf 14832853147) (lf 1597603) (lf 106113677893785)) (node (lf 1080969475564863656) (lf 130307900137643) (lf 136353267253326) (lf 1080969475564863656)) (node (lf 106115489988768) (lf 138554707362010) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 10134610055) (lf 127007486189767) (lf 3195205) (lf 10134610055)) (node (lf 119309428072601) (lf 14832804051) (lf 123155503644696) (lf 119309428072601)) (node (lf 127005875314855) (lf 15101296856) (lf 16107552880) (lf 127005875314855)) (node (lf 101167352135846) (lf 132506990739632) (lf 15436914790) (lf 101167352135846))) (node (node (lf 13624369291) (lf 58829979607051) (lf 3473755) (lf 13624369291)) (node (lf 981871590655615114) (lf 118761685926086) (lf 123155772080156) (lf 981871590655615114)) (node (lf 129204361732267) (lf 1612345848116297766) (lf 16912924796) (lf 129204361732267)) (node (lf 106115288703129) (lf 68727597867061) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 12013707411) (lf 15906480269) (lf 3457387) (lf 12013707411)) (node (lf 88521357582479) (lf 136904298930377) (lf 15436333158) (lf 88521357582479)) (node (lf 96768768688294) (lf 136905372803273) (lf 14362894422) (lf 96768768688294)) (node (lf 139101174472877) (lf 136905641107641) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 100615582834835) (lf 50033618231379) (lf 3375485) (lf 100615582834835)) (node (lf 1008911880453062808) (lf 68725987057755) (lf 1876131) (lf 1008911880453062808)) (node (lf 133602945163411) (lf 1062978719843958954) (lf 126458199326806) (lf 133602945163411)) (node (lf 1663171) (lf 1711436585662906428) (lf 1663171) (lf 1663171))))) (node (node (node (node (lf 1138823) (lf 1745091) (lf 1139544861982818492) (lf 1138823)) (node (lf 118208171532435) (lf 102158438002440724053245970) (lf 3383707) (lf 118208171532435)) (node (lf 1859747) (lf 123709890978005) (lf 1573038) (lf 1859747)) (node (lf 16443154611) (lf 68727060930605) (lf 138552827412566) (lf 16443154611))) (node (node (lf 13356032135) (lf 127008023044231) (lf 3490127) (lf 13356032135)) (node (lf 972878685320454292) (lf 16443482325) (lf 136349643374616) (lf 972878685320454292)) (node (lf 8486322021408760414342) (lf 63229100089443) (lf 1491011) (lf 8486322021408760414342)) (node (lf 66524279119897) (lf 1666395641519816754) (lf 133057014022256) (lf 66524279119897))) (node (node (lf 113810124955787) (lf 120410416439435) (lf 3490145) (lf 113810124955787)) (node (lf 1279072875734867994) (lf 66526963769431) (lf 1425566) (lf 1279072875734867994)) (node (lf 11879686315) (lf 127008828350631) (lf 14631305306) (lf 11879686315)) (node (lf 9150449853405299277976) (lf 9298262528114529304756) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 14161240211) (lf 13893189830) (lf 3482023) (lf 14161240211)) (node (lf 87421510402190) (lf 1558296054712647754) (lf 16912728188) (lf 87421510402190)) (node (lf 132503030849709) (lf 9150666052578913616040) (lf 16913031292) (lf 132503030849709)) (node (lf 106115557171377) (lf 136904768684216) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 1204363) (lf 1745101) (lf 3482023) (lf 1204363)) (node (lf 118209782210711) (lf 120410953375891) (lf 11678187544) (lf 118209782210711)) (node (lf 1482921) (lf 139103322218709) (lf 14362722390) (lf 1482921)) (node (lf 16443220149) (lf 139104396091565) (lf 15369764960) (lf 16443220149))) (node (node (lf 1138699) (lf 8486466157489704943750) (lf 3424599) (lf 1138699)) (node (lf 87421711769747) (lf 1540279456911474758) (lf 11678220316) (lf 87421711769747)) (node (lf 15637749927) (lf 893029) (lf 14631223386) (lf 15637749927)) (node (lf 136901614297269) (lf 16443662515) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 113811198697607) (lf 8634058123378647646346) (lf 3408231) (lf 113811198697607)) (node (lf 103914386186389) (lf 53332287332377) (lf 1597598) (lf 103914386186389)) (node (lf 12685025453) (lf 127008761233574) (lf 15436611686) (lf 12685025453)) (node (lf 1548349) (lf 66528306077753) (lf 1548349) (lf 1548349))) (node (node (lf 15944596496403) (lf 113813011087502) (lf 3375481) (lf 15944596496403)) (node (lf 106113677910169) (lf 14832853203) (lf 1491107) (lf 106113677910169)) (node (lf 132504104607917) (lf 1630361895557480490) (lf 15369617486) (lf 132504104607917)) (node (lf 869298094524989600) (lf 1990891) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 1597587) (lf 56630687948871) (lf 3211559) (lf 1597587)) (node (lf 10330573028832560988180) (lf 8929206034056095482002) (lf 113259898847256) (lf 10330573028832560988180)) (node (lf 1324080283297005574) (lf 9298154428528259072156) (lf 1876142) (lf 1324080283297005574)) (node (lf 101717107859607) (lf 1974385) (lf 133055940280416) (lf 101717107859607))) (node (node (lf 11476787339) (lf 1663051) (lf 3359067) (lf 11476787339)) (node (lf 120407194820755) (lf 119311441748119) (lf 113260167282716) (lf 120407194820755)) (node (lf 1044936280432255142) (lf 2007269) (lf 16107618416) (lf 1044936280432255142)) (node (lf 101717107875993) (lf 2007157) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 5570453523) (lf 14832738507) (lf 3359083) (lf 5570453523)) (node (lf 8117414155484147122316) (lf 123709622509769) (lf 15033679968) (lf 8117414155484147122316)) (node (lf 97318524477583) (lf 66528037642281) (lf 16644571256) (lf 97318524477583)) (node (lf 106115557138589) (lf 1693419987324829752) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 954862087519248530) (lf 794701) (lf 3506553) (lf 954862087519248530)) (node (lf 123708011454621) (lf 14698569883) (lf 13825761358) (lf 123708011454621)) (node (lf 1466419) (lf 15772442827) (lf 138552290541646) (lf 1466419)) (node (lf 106115221553312) (lf 2072701) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 11208351879) (lf 113812943986823) (lf 3260741) (lf 11208351879)) (node (lf 828750302635278484) (lf 14295916693) (lf 126454038577176) (lf 828750302635278484)) (node (lf 100617059360903) (lf 123709823844512) (lf 16241770610) (lf 100617059360903)) (node (lf 101167352135830) (lf 16175169712) (lf 16107044965) (lf 101167352135830))) (node (node (lf 13624500363) (lf 129206509478091) (lf 3490139) (lf 13624500363)) (node (lf 981870491076804746) (lf 118761685926038) (lf 131951865233436) (lf 981870491076804746)) (node (lf 129204361715851) (lf 1612345848116068390) (lf 1572931) (lf 129204361715851)) (node (lf 136902151184565) (lf 139104933028083) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 10403111059) (lf 1062970472097464460) (lf 3285391) (lf 10403111059)) (node (lf 87421577519247) (lf 8265118743802991411352) (lf 15704768618) (lf 87421577519247)) (node (lf 96768768688270) (lf 136905372803241) (lf 15033983072) (lf 96768768688270)) (node (lf 1135012671898681516) (lf 136904835801273) (lf 1135012671898681516) (lf 1135012671898681516))) (node (node (lf 100615985504407) (lf 63227757764691) (lf 3391869) (lf 100615985504407)) (node (lf 319523) (lf 53332555816989) (lf 16107044899) (lf 319523)) (node (lf 1089970077883973778) (lf 1941613) (lf 128657222615126) (lf 1089970077883973778)) (node (lf 1728707) (lf 1711436585126035516) (lf 1728707) (lf 1728707))))) (node (node (node (node (lf 1204359) (lf 1679561) (lf 3162371) (lf 1204359)) (node (lf 118209782145171) (lf 133605092925651) (lf 85772107743256) (lf 118209782145171)) (node (lf 10773348927599370633250) (lf 123709890977997) (lf 1425475) (lf 10773348927599370633250)) (node (lf 12685090997) (lf 139104396091627) (lf 123159932829786) (lf 12685090997))) (node (node (lf 891803995751956615) (lf 7896134315035445444742) (lf 3277139) (lf 891803995751956615)) (node (lf 1269787) (lf 14832803989) (lf 138548666662936) (lf 1269787)) (node (lf 335911) (lf 8634112179769926238370) (lf 1597622) (lf 335911)) (node (lf 66524279021593) (lf 1666395641519685682) (lf 136355548954736) (lf 66524279021593))) (node (node (lf 113811198697611) (lf 129206509461643) (lf 3514795) (lf 113811198697611)) (node (lf 1279072875734867988) (lf 53332287348761) (lf 1491102) (lf 1279072875734867988)) (node (lf 12684992683) (lf 127558852821190) (lf 15033958496) (lf 12684992683)) (node (lf 499763) (lf 9298276040562678857908) (lf 499763) (lf 499763))) (node (node (lf 14161436819) (lf 113813011087502) (lf 3359091) (lf 14161436819)) (node (lf 88521357631641) (lf 1558296054712647706) (lf 1425443) (lf 88521357631641)) (node (lf 106114751783081) (lf 1925227) (lf 117661569302606) (lf 106114751783081)) (node (lf 106115557171361) (lf 2072819) (lf 106115557171361) (lf 106115557171361)))) (node (node (node (lf 1335435) (lf 1876181) (lf 3522841) (lf 1335435)) (node (lf 118209782145159) (lf 133605092909203) (lf 12215058456) (lf 118209782145159)) (node (lf 1482925) (lf 139103322218701) (lf 14631157850) (lf 1482925)) (node (lf 9002857885867424759956) (lf 132507057627309) (lf 126458870415456) (lf 9002857885867424759956))) (node (node (lf 9597722763) (lf 14564270279) (lf 3473751) (lf 9597722763)) (node (lf 87421711769739) (lf 1540279456911474710) (lf 12215091228) (lf 87421711769739)) (node (lf 12416589993) (lf 1876195) (lf 15033876576) (lf 12416589993)) (node (lf 106115288719529) (lf 134706483585203) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 113811198828687) (lf 7315497035) (lf 3457383) (lf 113811198828687)) (node (lf 121508719730837) (lf 66526426865689) (lf 13825720398) (lf 121508719730837)) (node (lf 15906250925) (lf 1908841) (lf 15705047146) (lf 15906250925)) (node (lf 8389107741) (lf 1693419988130267224) (lf 8389107741) (lf 8389107741))) (node (node (lf 46731190542357) (lf 7584096335) (lf 3408249) (lf 46731190542357)) (node (lf 123705863954585) (lf 121510733439131) (lf 1572899) (lf 123705863954585)) (node (lf 132504104607913) (lf 15906726091) (lf 126457662455886) (lf 132504104607913)) (node (lf 106115490054320) (lf 1990875) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 873787397950750854) (lf 56630687883271) (lf 3547567) (lf 873787397950750854)) (node (lf 101715631349911) (lf 7852433491) (lf 117657945423896) (lf 101715631349911)) (node (lf 100617059377319) (lf 193520556802136) (lf 15436464230) (lf 100617059377319)) (node (lf 100617327796375) (lf 202317723697256) (lf 136354475212896) (lf 100617327796375))) (node (node (lf 13624270987) (lf 58829979623499) (lf 3391835) (lf 13624270987)) (node (lf 120407194820747) (lf 119311441649815) (lf 117658213859356) (lf 120407194820747)) (node (lf 1400875) (lf 1892455) (lf 16241836146) (lf 1400875)) (node (lf 136901614297257) (lf 68727597867123) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 10134659219) (lf 15906480331) (lf 3391851) (lf 10134659219)) (node (lf 88521357615255) (lf 136904298930391) (lf 1294437) (lf 88521357615255)) (node (lf 96218744414351) (lf 136905372803303) (lf 16913006716) (lf 96218744414351)) (node (lf 139101174472885) (lf 136905641238745) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1237015) (lf 925793) (lf 3187075) (lf 1237015)) (node (lf 123708011454617) (lf 990912328639266970) (lf 14362632278) (lf 123708011454617)) (node (lf 100617462112403) (lf 15772442795) (lf 123159664394326) (lf 100617462112403)) (node (lf 680003) (lf 1711436585663037532) (lf 680003) (lf 680003)))) (node (node (node (lf 13355835527) (lf 127008023109831) (lf 3342661) (lf 13355835527)) (node (lf 972865490711134356) (lf 14832836821) (lf 128653061865496) (lf 972865490711134356)) (node (lf 127005875364007) (lf 15101296800) (lf 16644423800) (lf 127005875364007)) (node (lf 101167352037526) (lf 16175136944) (lf 16108003440) (lf 101167352037526))) (node (node (lf 7453250302387237781643) (lf 113813212455051) (lf 3375457) (lf 7453250302387237781643)) (node (lf 981871590588432522) (lf 118761685827734) (lf 138548935098396) (lf 981871590588432522)) (node (lf 783720904639398026) (lf 1612345298024710182) (lf 1597632) (lf 783720904639398026)) (node (lf 106115288604825) (lf 136905641320629) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 12013723795) (lf 1695823) (lf 3375473) (lf 12013723795)) (node (lf 87971601793174) (lf 9150562459341049888920) (lf 16107421808) (lf 87971601793174)) (node (lf 96768768655502) (lf 9150666052579048063176) (lf 1876163) (lf 96768768655502)) (node (lf 1135012671898681500) (lf 136905574121688) (lf 1135012671898681500) (lf 1135012671898681500))) (node (node (lf 118208171548823) (lf 63228026216531) (lf 3416479) (lf 118208171548823)) (node (lf 1368227) (lf 68725718605853) (lf 16107462768) (lf 1368227)) (node (lf 12416622771) (lf 68727060930667) (lf 131955757547606) (lf 12416622771)) (node (lf 1859779) (lf 16980549853) (lf 1859779) (lf 1859779))))) (node (node (node (node (lf 1335431) (lf 1745097) (lf 3350935) (lf 1335431)) (node (lf 100615985488007) (lf 118211795902611) (lf 10604445720) (lf 100615985488007)) (node (lf 1482915) (lf 139103322218715) (lf 1597614) (lf 1482915)) (node (lf 16443187381) (lf 132507057873101) (lf 131956025983066) (lf 16443187381))) (node (node (lf 204807) (lf 8486430125394151096454) (lf 3359063) (lf 204807)) (node (lf 50029725442067) (lf 16443416725) (lf 10604478492) (lf 50029725442067)) (node (lf 11879653543) (lf 8929260084949279064226) (lf 13825917006) (lf 11879653543)) (node (lf 106115288719541) (lf 1666395090623021106) (lf 138554572243056) (lf 106115288719541))) (node (node (lf 96217938911367) (lf 8634058124478226456770) (lf 3539297) (lf 96217938911367)) (node (lf 103914654638235) (lf 66526426882073) (lf 1573022) (lf 103914654638235)) (node (lf 11611234445) (lf 127558852821158) (lf 1572965) (lf 11611234445)) (node (lf 417835) (lf 2039929) (lf 417835) (lf 417835))) (node (node (lf 7748434236364146507923) (lf 13893189774) (lf 3391859) (lf 7748434236364146507923)) (node (lf 106113677910173) (lf 1558296054712582170) (lf 1425571) (lf 106113677910173)) (node (lf 132503030849705) (lf 1630362445917470794) (lf 119860592590926) (lf 132503030849705)) (node (lf 106115557105825) (lf 2072811) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 1597579) (lf 1026937276964864194) (lf 3522845) (lf 1597579)) (node (lf 7895918115861830975622) (lf 8043744303020015894674) (lf 12886147096) (lf 7895918115861830975622)) (node (lf 1026919682631073954) (lf 123709890863261) (lf 15033811040) (lf 1026919682631073954)) (node (lf 101717107957927) (lf 8855504637150434525356) (lf 128657893703776) (lf 101717107957927))) (node (node (lf 10403029131) (lf 15638012103) (lf 3490135) (lf 10403029131)) (node (lf 120407194837147) (lf 1540279456911376406) (lf 12886179868) (lf 120407194837147)) (node (lf 15637815465) (lf 1908965) (lf 1491045) (lf 15637815465)) (node (lf 106115288719513) (lf 16309182643) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 927828394254614662) (lf 761933) (lf 3506535) (lf 927828394254614662)) (node (lf 8117288054694580748428) (lf 66526963769369) (lf 14362591318) (lf 8117288054694580748428)) (node (lf 15906349229) (lf 66528037642343) (lf 16107700336) (lf 15906349229)) (node (lf 68723570810909) (lf 1693419988130267192) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 954848893111279762) (lf 794703) (lf 3424633) (lf 954848893111279762)) (node (lf 123708011454623) (lf 14832853195) (lf 1573027) (lf 123708011454623)) (node (lf 1080961229026328744) (lf 15906726059) (lf 131955220676686) (lf 1080961229026328744)) (node (lf 106115490054304) (lf 1925339) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 4765048839) (lf 118211393167559) (lf 3178821) (lf 4765048839)) (node (lf 101715631349909) (lf 14564368595) (lf 119856968712216) (lf 101715631349909)) (node (lf 127005338443943) (lf 123709890961569) (lf 15704899690) (lf 127005338443943)) (node (lf 828762948696850582) (lf 16175169768) (lf 138553498501216) (lf 828762948696850582))) (node (node (lf 11476885643) (lf 58829979639883) (lf 3440987) (lf 11476885643)) (node (lf 981871590655615122) (lf 118211661586583) (lf 119857237147676) (lf 981871590655615122)) (node (lf 96218878664843) (lf 1612345848116297798) (lf 16644489336) (lf 96218878664843)) (node (lf 136901614297241) (lf 68727597867093) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 10403094675) (lf 15906611405) (lf 3441003) (lf 10403094675)) (node (lf 88521357615247) (lf 136904298930389) (lf 1876126) (lf 88521357615247)) (node (lf 792729753094504590) (lf 132506789404873) (lf 13826023502) (lf 792729753094504590)) (node (lf 106115557073053) (lf 136905641238713) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 87421443301523) (lf 1728595) (lf 3219847) (lf 87421443301523)) (node (lf 1008894837821505688) (lf 1810525) (lf 15033720928) (lf 1008894837821505688)) (node (lf 133602945179827) (lf 15772246187) (lf 15369683030) (lf 133602945179827)) (node (lf 1630403) (lf 1711436585663037500) (lf 1630403) (lf 1630403)))) (node (node (node (lf 11208417415) (lf 118211393151111) (lf 3408207) (lf 11208417415)) (node (lf 972878684850667668) (lf 16443449557) (lf 131951596797976) (lf 972878684850667668)) (node (lf 127005875298439) (lf 15101264032) (lf 16912859260) (lf 127005875298439)) (node (lf 100617260679318) (lf 64329148555347) (lf 16644874360) (lf 100617260679318))) (node (node (lf 112161730035853) (lf 120410282221707) (lf 3408225) (lf 112161730035853)) (node (lf 1286173) (lf 118211594469526) (lf 1294371) (lf 1286173)) (node (lf 1053936882281627786) (lf 128108608643239) (lf 13825998926) (lf 1053936882281627786)) (node (lf 136902151184553) (lf 139104933028021) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 14161207443) (lf 5302214727) (lf 3408241) (lf 14161207443)) (node (lf 87971601793166) (lf 9150593986187708924056) (lf 16241639538) (lf 87971601793166)) (node (lf 96218677297294) (lf 8855486620552901755048) (lf 16107044931) (lf 96218677297294)) (node (lf 1135012671898615964) (lf 136905574121656) (lf 1135012671898615964) (lf 1135012671898615964))) (node (node (lf 118209782161559) (lf 50033618214931) (lf 3441021) (lf 118209782161559)) (node (lf 1400995) (lf 68725987057693) (lf 16912769148) (lf 1400995)) (node (lf 12685058227) (lf 68726792478797) (lf 133055269191766) (lf 12685058227)) (node (lf 1459221260487196738) (lf 16980549821) (lf 1459221260487196738) (lf 1459221260487196738))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1652224c4830891 0x127a2d4c58d069e 0x16ae2d28591059e 0x11822d6c47108dd) (w 0x1102230c46f08e2 0xf322d7c46f08e2 0x11bc1e843cd869e 0x112423545b18812)) (q (w 0x16d613a84dc8b67 0xcf4205c40b0899 0x16de1088262889b 0xd8a2dcc21d04c5) (w 0xc413345bb8256 0x16fe13a85948b7b 0x38a2e0c2750a9d 0xd041b045c38116))) (q (q (w 0x61c1e245c5845e 0x118623083948b8f 0x17261be834f07a6 0x3822e5c1630731) (w 0x11f421f45cd81de 0x13d400a45cf88f6 0x13429344f58ab2 0x10400a45598a02)) (q (w 0x174e29284eb0ba3 0x174428f45d58a02 0x110a27fc4ff0ac6 0x11142114443888a) (w 0x10ce24184328847 0x10cc23c4563887a 0x14f427780148ba3 0x13dc2ad801489df)))) (q (q (q (w 0x7fc203841c89ef 0xc2c107455b8822 0x1342b3430d861a 0xc1c18e45d78a1a) (w 0x15a4026850e8bb3 0x2e400580b68bb7 0x2e627c8014816f 0x109a215c4710855)) (q (w 0x13ac00a44278906 0x1ec04d44718a4a 0x11f423d409b835e 0x13e6095810e89d7) (w 0xb9427780b50a85 0x43a2eec27700c6 0x7640f845df82c2 0x41420384108bc3))) (q (q (w 0x104603b80dc880f 0x13e22efc1650bbd 0xf841f18333077a 0x10428444f981fa) (w 0x4040cf45e38086 0x7ec15f45e581fa 0x13407145e783ee 0x17ae0b481ec8bd3)) (q (w 0x10a421ac47d0869 0x9a22f7c2e50bdb 0x5a42d345f1843a 0x102c21645f38a3e) (w 0x17de157833b0beb 0x17e607e81010331 0x62415280cd00e5 0xa960fb8228819b))))) (q (q (q (q (w 0x3322fdc17f0331 0x28c050831b00aa 0x4742fd85de819b 0x32c039431b8bf2) (w 0x374150818900ae 0x7bc03d809b019a 0xd2204dc1af01ea 0x4740af40cb823a)) (q (w 0x99c114803b019b 0x1542150c04504d2 0xd2a2fcc54304fa 0x5622fec1f703fa) (w 0x17fe0b1839b0292 0x17e61f783eb0bf1 0x52300c34f0675 0x52273c4e70a0e))) (q (q (w 0x522f2c5e70bca 0x136a279c55709e6 0x1ca2abc4df0646 0x58c1ce40738302) (w 0x48607e81208c07 0x18160c183ab02f5 0x181e08a816502b9 0x1826197833307bd)) (q (w 0x1612305c2310739 0x183625c859705fa 0x9a2229c48308a5 0x4340e042218442) (w 0x120c232460f8212 0xfe4204847e88cb 0xcc41c8440988de 0x120e010826888df)))) (q (q (q (w 0x1012308c4eb08d9 0xed4270440588ea 0x184e23e846688eb 0xe5a30ac46508d5) (w 0x11f4225461786f6 0x11d4271446788ce 0x11fe2d8847e88eb 0x13da22fc4eb08bd)) (q (w 0x50c09f45b18166 0x186e0f081ec8c33 0x187617f81cd07f1 0x99a30fc07501c5) (w 0xcb41934621809a 0x12407043278206 0x189613885908c47 0xf02313c2750add))) (q (q (w 0x5a426e43c1853e 0x116623184588c53 0x18ae0a2814b02b5 0x57a316c12702b5) (w 0x11f422a462f806e 0x18c61ab839688ab 0x139a319c0ef01b9 0xf4a024c049009a)) (q (w 0xdf41fd4635869a 0x85c168820e8c6f 0xfc231cc2bf0576 0x85c15e463b8762) (w 0xa6418c463d85a6 0x18f431c820f052e 0x18fe138854e8c7b 0x66a175c2eb0631)))))) (q (q (q (q (q (w 0x9aa320c1210252 0xc141074643843a 0x191e18183188c8b 0x192600f8023057d) (w 0x1132325c29d041d 0x191c107464d8646 0x193e134853e8c8f 0xe5c1cd812f06c1)) (q (w 0xb44169820e8ca3 0x87e10f82be85a3 0xe92169c2d9041d 0x61c1e146158c2a) (w 0x1912329c3dd07c6 0x5140ab46558606 0x4b409783e28caf 0x5740af813702e2))) (q (q (w 0x196e09d815e8cb3 0x67a32ec04d04d5 0x122400a46418c82 0x6140f844898922) (w 0x101420b449183e6 0x9c000c1ff0002 0x9e049806d00d6 0xc7a036c2710b0d)) (q (w 0x814105840585ba 0x37c02d85cc882f 0x4162ad81048cbf 0x98a192c32d0649) (w 0x69c2ef455b8482 0x198e0ba819a8cc3 0xd8a2efc5df0cc2 0xd2c11781310362)))) (q (q (q (w 0x198608e83470332 0x21c8c2570721 0xb4a000c27f04f2 0x5341c8427985ae) (w 0x83a13fc39d072e 0xb4e3058399071a 0xb5e1f783eb0521 0x57a1c8c21d057d)) (q (w 0xe42de462d8c5a 0xb942b183148b7b 0xe8422284688ccb 0x2bc06f44698876) (w 0x19a6137850e8ccf 0x142220ec41d03fd 0x49c090466b84de 0x11f421f83148cdb))) (q (q (w 0x19a4284466f88f6 0xcdc2d983d28cd3 0x9d428c4671869e 0x10be222842e8ce7) (w 0x98233ac0ed063d 0xaea210c4630842 0x1422231c2b90042 0x7413146778426)) (q (w 0x11841e6467984ce 0x11ec1fd4461869e 0x89c15c447b88fa 0x19e4114447d88c6) (w 0x3bc281422984c6 0x9d428746798986 0xc6233ec5190cf7 0x117c1fa425784ae))))) (q (q (q (q (w 0xd142dd834a8cff 0x1a06095835e8b77 0x10ea341c0ef063d 0xb0418f443b888a) (w 0x1a160888338888b 0x1a1e26186830a05 0xc9a344c1b107c1 0x164039432783fa)) (q (w 0x1ce081832480b3 0xa3a0bdc10102f5 0xccc1e1428f83f6 0x40e0818328864b) (w 0x892115c1f70455 0x7ec148422583ee 0x4f607f813c8523 0xa4a09fc0ff027d))) (q (q (w 0x3f4091429383f6 0xca619785c48247 0x171a113c1f7044d 0xccc1e243c38666) (w 0x92e0fc824a878b 0x922198c331071d 0x7e4123424983f2 0xd76197835c848f)) (q (w 0xd8a1afc32f06bd 0xcbc1b04363865e 0xe3e080860486c3 0xf02024c0430091) (w 0x3fc30c43338666 0xb5e0fd82d68783 0xa0207dc0fb0225 0x7d4141411383ea)))) (q (q (q (w 0xa0e020865a8503 0x177a0f1c1e30635 0x3c150431b8022 0x17162f386388543) (w 0x18f2000c1f50001 0x10432c41f58bce 0x106620c81fe8b8f 0x10320ffc41b03fd)) (q (w 0x1054207440d882a 0x105623b8418881f 0x520ffc45b03fd 0x41c00a40fd81fa) (w 0x3fe07f8014820f 0x52080c1010029 0x13f400a44198982 0x5625480148837))) (q (q (w 0x43a003c007021d 0x44087400d801a 0x43e278810e8023 0x1ca05cc55d0171) (w 0xcb4081445b83fa 0xca609583288207 0x1062087c55d021d 0x158420d44198996)) (q (w 0x5625880148837 0x1772150c0030541 0x10d420f4477814a 0x12a614e8686883f) (w 0xe72258c6790639 0x11bc0a6810906c2 0x12a425844c18ca2 0x141c289820f0953))))))) (q (q (q (q (q (q (w 0x140c0d885008963 0x130c045850089e3 0x12400e822689fb 0xb7427e80e1057e) (w 0x140c28081790136 0xec434386790986 0x82c1f5850700e6 0x374261455d8962)) (q (w 0x158602f80630cf2 0x1404273801b033d 0x130c07080dd0062 0xa3c15983af0cf2) (w 0x1a1c105855d0ac2 0x1c08042b38962 0x4bc0a5855d801a 0x7cc1ef817702f2))) (q (q (w 0x140c278850103de 0x144c28383b10cf2 0x17742b0828e8bbb 0x1cc34382b305aa) (w 0x12c410583eb0a0e 0x158617b831c8567 0x1776240840f0185 0x7bc28145df87f2)) (q (w 0xf141e1818b0cf2 0xacc258820b07ca 0x664043866c8c0b 0x140c28081f30336) (w 0x1a1c1ec86790986 0xace15986050756 0xaca132c04904c9 0x108421c42b387da)))) (q (q (q (w 0x98c01a824a8843 0x534237460584d2 0xb9a30cc397073a 0x2a41fd86398ba2) (w 0x33a31ec1cd05fa 0x196605680df005a 0x1c232dc2770721 0x33c06880550312)) (q (w 0x117c1fb40cf81ba 0x107e20f82e881a3 0x8cc11b85b90a11 0x4400384e688bf) (w 0x26c20b45b9801a 0xacc1f5851708be 0x22c03d841688bf 0x68431a827e8cdb))) (q (q (w 0x10dc0cd85190b5a 0x18f4173817906fa 0xc3c22f84ab0176 0x145c170851305ee) (w 0x14741f2851f07d6 0xc418f82c10a06 0x19b406e80a501c2 0x130c33c84b10a02)) (q (w 0x66a22fc679063a 0x19b60bc86358102 0xec41ef833f0331 0xc3c0f083bd02fe) (w 0x52c336828f063a 0xb540d881ef03e6 0x130c18f85030a02 0x19b2187c20b0cf2))))) (q (q (q (q (w 0xd5413f433f8362 0xf94187845e84ff 0xace25882b305c2 0xace15983ed0a19) (w 0x112a111c223057d 0x1744172430f89d6 0xb942f682ac88bf 0x2a422f83f88ba3)) (q (w 0xa94134445f839a 0x1a2e1c4839a8d0f 0x1a36043808109cd 0xf42347c01b01f9) (w 0x116421644098812 0x84c19182ab06ce 0x117a348c27d046e 0xe04082445f85fa))) (q (q (w 0x11a417143818706 0x11a613e845e8707 0xaea2dcc5130b71 0x110c18a407d80fa) (w 0xfd61be83f48d27 0xaf415c805f0521 0xa0621282808d2b 0x44a34bc1d30b71)) (q (w 0x14e1d183a100a6 0xaf2089c08d0445 0x19bc1fc42238422 0xfd61da83f48cdf) (w 0x1a661a5822f068d 0x186234dc0610335 0x7b21abc20506ae 0x173c1fd469d8362)))) (q (q (q (w 0x6740be817a8b9f 0x21c08f869f833e 0x1a861518652823f 0xc92351c1ab07c1) (w 0x6d41f146a58316 0xc542b182e68d4f 0x1a8e1de86a28ac7 0xaac17182330b6d)) (q (w 0xd122dbc4270866 0x8b411446a9843a 0xfa428646ab84c6 0x1abe12182628d5b) (w 0x1ac610382170d29 0xc52359c3b507f1 0x7542dc45af8b5e 0x9f42db46b583b2))) (q (q (w 0x94e129864a8b6f 0xaea35bc24504cd 0xe5a146c28d010a 0x5b42dc46b984aa) (w 0x9ac01c80de8d77 0x1814117861884d7 0x1af610283ed07d6 0xe42051c1890145)) (q (w 0x16ea0c4c06300b6 0x9a22ddc3450462 0x9f4155421b8436 0x1b061f6851a8d7f) (w 0xac2361c08101b9 0xb92171c2e30bda 0x1ad40f746c58152 0xc7416c830c8d8f)))))) (q (q (q (q (q (w 0x5ac35d46c9863e 0xbfc2e783148d77 0x1b2e14f83248b9f 0x5ba337c2ff0cdd) (w 0x1022366c10b021a 0xedc1c046cf876a 0x17c07e46d18772 0x9bc29346d3803e)) (q (w 0x14b236bc52d0dab 0x9d429946d984ea 0xc405584708db7 0x1b7e13885328dbb) (w 0x14b2370c2710a4d 0x9bc2ac46e384de 0xe02373c52d0dcb 0x114133435386a6))) (q (q (w 0x4400684708dd3 0xdb41cb46eb8a62 0x1bb61f6860486db 0x1baa377c2fb0cc9) (w 0x1dc07146eb800e 0x48c0af40778166 0x9f42f7462d8c5a 0xa7432245ef8d7e)) (q (w 0x5741e0815e8c8b 0x1bce09f81588de3 0x9a237ac36f0735 0xe6429946f7809a) (w 0xba42f682aa8df3 0x17b629886ea8557 0xcea375c1d303dd 0xd3c2d9c3d30b66)))) (q (q (q (w 0x1bf609581228df7 0x56236cc0ef0db1 0x9fc16e4117822e 0x11c213fc29d06ae) (w 0x17b21abc05b0b7a 0x134a37fc1b9037a 0x734253470184ea 0x1a8635083dc8e07)) (q (w 0x119e19e84670741 0x1b4e15c86d30579 0x1c1602e80190201 0x176a383c1630735) (w 0x174080470984e2 0x48c084813e8e17 0x3e2316c6f10c5a 0x1bc2386c2df0362))) (q (q (w 0x3e2387c15f006e 0x1882388c1e90132 0x89a389c15f0076 0xafc15d8715845a) (w 0x1c6608d86f08e2f 0x1c6e07f80fd02bd 0x7de0fb81f90cb9 0x66c10580990e19)) (q (w 0x85c1bb862d0496 0x48c10e865c8c5b 0x5740ad81290076 0x10c135470d809a) (w 0x194412a82668087 0x16c605a85b084d7 0x67c0ce81a702f5 0x34606883948ca3))))) (q (q (q (q (w 0xdaa2cfc6090b3d 0x8bc15e471d8466 0x1154225471f8462 0x1c52390c33d06d6) (w 0x7615f82bb003a 0x13d2391c2750835 0x1c2a392c0870102 0x1c9e0ce8199010e)) (q (w 0x186a308c61107ed 0x4840858109024e 0x186e0cd8199010e 0x1ca61da82cf0811) (w 0xfd21b9c3730495 0x8bc15243f588fe 0x29c03580c088ff 0x29e137859080d7))) (q (q (w 0xc4a395c26d0a9d 0x32618c831f0192 0x1cb60b28161000d 0x1cbe0b281610ab9) (w 0x3400380ff02b1 0x3400380fd021e 0x6bc2f64731821e 0x10420dcc1bd0372)) (q (w 0x6bc28041bd8166 0x9c41cd85328823 0x5140ad8559029e 0x13140f88411035e) (w 0x6e60dc80f5035e 0x1a3a399c2c30cc9 0x1a3e0ad81590062 0x56a39ac27d0cc9)))) (q (q (q (w 0x51429684c50dca 0x131407581f10dfe 0x6e60d781b90822 0x6bc37f81610a01) (w 0x104613884f2835f 0x1cc20d7c1af0371 0x9c426641b98022 0xbb414c82908dff)) (q (w 0x1c00684188533 0xbb626b801109ae 0x18e611b86390c6d 0x1372308c611079d) (w 0x4427747318dfe 0x1ce6138853e8e6f 0x1524003800d0e6d 0xdf41a78610800f))) (q (q (w 0x1cde0d784c68c23 0x151239dc04709dd 0x1cfe076873d84de 0x153a3a0c1af0a41) (w 0x11ac1e7834f0bfe 0xed419183a308ca 0x6840b981790aa2 0x6cc0d480070a96)) (q (w 0x6bc3a081b70aa6 0x1cdc03d8503033e 0x117a2ffc1af0e82 0x1d0e2a8827d076a) (w 0x3fa39dc0410e75 0x5640ae8137008e 0x1cec071474582c6 0x1d26137853e8e8f)))))))) (q (q (q (q (q (q (q (w 0x17023a5c73f01b9 0x1d3629e85030e8a 0x15123a7c73b0a05 0x1d3c3a680e101da) (w 0x6cc03d80070bfe 0x6bc39b87410352 0x384031873a8367 0x88c19d45ff81ba)) (q (w 0xb0c1e4840b0a82 0x2a417286650872 0x264257854505fa 0x140c2ff80e501da) (w 0xec41f682770a86 0x44439b807b031e 0x6bc1da85510766 0xf2639f853e8447))) (q (q (w 0x6bc2a582230a41 0x88e0d9836508b6 0x119e109827d08cd 0xbe42a280ed0639) (w 0x1f21c1c38305ee 0xafc32487158e2a 0x119c2a0838304ee 0x974088854b0646)) (q (w 0x1c5415f4383846e 0xf0c14f809c88cf 0x17fc39d83b100ae 0x140c39f80dd01c2) (w 0x1ec1e383830aa2 0x6cc3a0818f0e6e 0x6bc1b2845b0446 0x16bc1e8405787e6)))) (q (q (q (w 0x1f417e85410586 0x3b404c84af0a8a 0x1cdc0d781a101ca 0xe0e0268120813b) (w 0xe0a1e1c0e10c46 0x73c08243838036 0xf3c1fc835104e6 0x10cc16485ad08f2)) (q (w 0x2941728665086e 0x9dc17e838301c6 0x3b404e84af0a8a 0x15c29f83c301ca) (w 0x13b42a3853b0342 0x1c0a0873700f6 0x6cc3a081290352 0x15e0d7854b0446))) (q (q (w 0x2d4277811b0a05 0x1de03d807701c6 0x19bc04ec2c30a81 0x151403381cd0516) (w 0x3940768097095e 0x48439d80b3037a 0x15c2a180770036 0x88c3a0807b031e)) (q (w 0x6cc09481af0e6e 0x154c0db852080af 0x140a02bc1af00ae 0x25e2908077823a) (w 0x15c0d780770e81 0x14fc026850280af 0x16f4378850280ef 0xd9429f807701c6))))) (q (q (q (q (w 0x3b404a854504de 0x25602b8737035e 0x1b0a082c6990449 0x1cec0a0c19f00c2) (w 0x15c04a85210a06 0x148202bc1af0e6e 0x6bc02b81b380f6 0x6cc07040578e6e)) (q (w 0x1cdc0d7809500ae 0x2560d7850280af 0x14fc39b81af0e95 0x6bc04a8737009a) (w 0x14820dec73701c6 0x4b4111c0070352 0x6bc0af815d0272 0x6bc09c822284e7))) (q (q (w 0x1c0b185c08447 0x3b42a285210352 0x4a4111815b01c2 0x153404a873704e6) (w 0x1d0a0d4c1af00ae 0xcd400e854107d6 0x88c04b854a8447 0x14840db8553033e)) (q (w 0x18c05984af0a86 0x13439d80610156 0x1cdc04a81bd0352 0x6cc0d780570a9a) (w 0x56202bc737035e 0xf9c2aa40958252 0x6ce0d780570353 0x6f619184490671)))) (q (q (q (w 0x88e39d870f0e8d 0x107a139c04d0e71 0x9f43618261014a 0x1cca164c73f046e) (w 0x113421c435184fa 0xaf423b8211079f 0xbec1a8854100fa 0x26405284af0a8a)) (q (w 0x38407180e501da 0x6cc2a683230e6e 0x84c1644099835e 0x1cfc2ff84670a82) (w 0x264026873b0a7e 0x44408e811b0a96 0x1cdc03d81b30a9a 0x6bc28181b70aa6))) (q (q (w 0x37402683c88133 0x67c00580610de2 0x150c28180990446 0x1ec1f283e90aa2) (w 0x6cc02b85550e6e 0x15e0d78521035e 0x2660af81390de1 0x16920d7c26f0ae5)) (q (w 0x1c1a0d9c57104e2 0x11c07141b78716 0x4b409481568447 0xd4613786268593) (w 0xf2617c82fb0979 0x7220fc0ed01c1 0x62402841138226 0x1840cf81550c82)))))) (q (q (q (q (q (w 0x19f20c4c08b0bca 0x25c1a085cd0732 0x4f432081430292 0x67c0c48063057e) (w 0x4f604585e500c2 0x3842e6862d0c41 0x22c0cf811d044e 0xb540e14143845a)) (q (w 0x4a40a1843781f2 0x434045819f01c2 0x171411d86208287 0x8ee04580f90a92) (w 0x17340dc820d05bd 0x4fc11d81b1034e 0x4740a882270286 0x8b405980ab027a))) (q (q (w 0x38403182bf0576 0x1840cf81290312 0x4f604580570bca 0x89c388826b0b89) (w 0x50e15f82bb045a 0x154c0a186fb0a9d 0x152c2a480070356 0x4a408880ab0342)) (q (w 0xafc10882bb0582 0x1840cf811d00c6 0x50e04580e103d2 0x7a40a1810d086d) (w 0x4a4055805702b6 0x18c15d8061033e 0x22c070813d0bca 0x50e1ce867c827b)))) (q (q (q (w 0x25c1a085cd03d2 0x67c070813d0c82 0x179403182bf00c2 0x474028413d8116) (w 0xe441c14189803a 0x67c09e81290312 0x22c2f2806300c2 0x22c04b8640827b)) (q (w 0x155411b863c8313 0xdec16b83e50a9a 0xa5c257831704b6 0xa44377854505a2) (w 0x22c2f382c1052e 0x150c257854904ee 0x3261f280c8841b 0x3e211dc1ab000d))) (q (q (w 0x81410382910192 0x14fc10682bd044e 0xe400580a500ae 0x38405a802f015a) (w 0x47438b813d0062 0x16f4045818f0312 0x9b4259402f827a 0x9b42c340c98976)) (q (w 0x62606486ef0ace 0x143c28686ef0955 0x2b405282c102b6 0xc401b8277016a) (w 0xca42e68142841b 0x8340ad808b057a 0x7a42e681b1006e 0x4f401880e1005e))))) (q (q (q (q (w 0x188438b420d8116 0xca40a1808b023a 0x17340f4820d057e 0x38401c802f0362) (w 0xbe045813d0062 0x140c2e685bd0cd1 0x57c045813d0062 0x4f40188037005e)) (q (w 0xf741fe8652805f 0xaf4113871f0632 0x3e60e180f9086e 0x189209ec71f06c1) (w 0x8361378143873a 0x8342ed839d06a1 0x54c113871f0b86 0xaf4032819f023a))) (q (q (w 0x1042f2804d0576 0x1bba106c08b0b86 0xbd41f8425b8152 0x52409c84030492) (w 0x440ac820b053a 0x7a40f2833305be 0x14fc2b581b1035a 0x19415f822d04de)) (q (w 0x4740cf817d02f2 0x1b42eb41e580ae 0xe740c480c90152 0x182c2a7406d81ce) (w 0x4f4036853f04e2 0xb0406e805705be 0x4a4143828b04ee 0x170c00e8065033e)))) (q (q (q (w 0xb4c395406d8116 0xf6c2a4853f000e 0x54c03681b10356 0xa1c032819f0252) (w 0x3742f381e5003a 0x170c020804d0116 0x15a409e814280db 0xd8a064c1ad0362)) (q (w 0x40c11683470736 0x1940a48139057e 0x4740cf815902f2 0x6b40f480110192) (w 0x162c2a281b1034e 0x3742f3820d00da 0x170c02085e5009a 0x4fa036c08b005e))) (q (q (w 0x4c408b834706ea 0x5f40e18109025a 0x18fa064c11d033e 0x4a40a9813d073a) (w 0x32400e8065033e 0x14fc020805705aa 0x37407785c3009a 0x102c19d401d8116)) (q (w 0x153c172834f0872 0x2a418c839d05ee 0x154c0d580f88193 0x152c113871f0192) (w 0x444094811d02a6 0x1941088543033e 0xa3413b828b050e 0x12bc00e82bb057a))))))) (q (q (q (q (q (q (w 0x1b407480ef0a92 0x15c02680410bca 0x22c01780dd0b86 0x143c167825a803b) (w 0x147428684ab0916 0x1b2064c28900db 0x1241c8828b04ee 0x4f41ce867280db)) (q (w 0x15c287866900da 0x7a40d681b10116 0x7428180e701de 0x22c01785c301ba) (w 0x46c0be819e803b 0xbe02b85030386 0x140c036c04702b9 0x3e60d6812d0252))) (q (q (w 0x19aa064c2770191 0x1b428780c9043e 0x15c07380ef03d2 0x22c07c802f0ca2) (w 0x44a036c01d000a 0x1b431180e1075e 0xbc002819f0ca2 0x1b6045801d01f2)) (q (w 0xb7c287821b0cd5 0x192436985cd052e 0x1b408d80230036 0x22c2f38057005e) (w 0x1b600e80f90006 0x46c0238099000d 0x1b40d881ab0a06 0x7600e800301f2)))) (q (q (q (w 0x1b6020862f01c5 0x572064c0470ba5 0x32429080e103d2 0x4dc2388089003a) (w 0x3242f6816102ae 0x7429081bb037e 0x426005809881f3 0x3bc084804d0dad)) (q (w 0x14840b0814503e2 0x5840ac80f9003a 0x14840dd81bf0bda 0x3bc37340f9803a) (w 0xb5437141098a42 0x42406e80630576 0x44e041815b0ab2 0x32608980c902b5))) (q (q (w 0x6ec0df85ed02c2 0x2ea089c01d0a42 0x7c32480e305e6 0x17c436a411781fe) (w 0x14b408b80050246 0x5140f880e701de 0x584089813702aa 0x6ec0df85250bda)) (q (w 0x13c407c801d0a42 0x48c32186e081f3 0x56c0b4815f0a66 0x11c401b80390592) (w 0x38406f80830112 0x44e00e85010a42 0x7c408bc1690dbd 0x44c2ac8521030a))))) (q (q (q (q (w 0xe62091c01d0a02 0x25409f86df070a 0x59409881f103c2 0x37436e81230382) (w 0x175402085590106 0x183c2908113008e 0x7428080f900ae 0x7a4084815a8107)) (q (w 0x7428080830a42 0x73417f8728812b 0xfa41f685390a6a 0xdec1a986f88213) (w 0x148c0e683b907f6 0x44e1a684e90a5e 0x4fc001870d0da9 0xa54089853907ce))) (q (q (w 0x13ac2d683d307a2 0x1bbc18a843f0882 0x42429580a905f6 0x39c25681e90c1e) (w 0x1484077852d059e 0x3e429b85010106 0x68400e8057091a 0x2241114083812a)) (q (w 0x12dc17f85888113 0xdfc01340958792 0x42621082e681f3 0xc4a089c2710ad5) (w 0x1832091c205040e 0x48c18e4095812a 0xb0417b83f4825b 0x4f61da831f063a)))) (q (q (q (w 0x50e1bc83eb064d 0xf7c1f082310d01 0x81c34083e282ab 0x6160aa8325053e) (w 0x13120c4c27d099d 0x131a0e0c35b0d4e 0xbb41df83e10376 0x7542f541c18382)) (q (w 0xbb40f2c4c3098e 0x7060e0835b07b6 0x83626281a703c9 0x72c20083fb09c5) (w 0x12c385421b86f6 0x5740cc819d008a 0x92609183188447 0x21407b82290d56))) (q (q (w 0x10640bc806700f2 0x9dc13384cb008a 0x10cc06086c500d2 0x2a42408479081e) (w 0x46c05f82e1016e 0x1e61cd84dc80cf 0x88c033821b0c6e 0x7341198237099a)) (q (w 0xfcc17083f105fa 0x7b426184cb06ca 0x19e26381b103e6 0x18f41bd837d00f1) (w 0x34c381406780ce 0x30613884dc80f3 0x101a069c19b0989 0x12fc0e881cf0052)))))) (q (q (q (q (q (w 0xc0420e80f5090e 0x93c26480f3094e 0x34417b831d09aa 0xb0c1f184e081a3) (w 0x4340ef41cf8582 0xfbc26d41d183ba 0x6620eec37d09a2 0x3f400384710362)) (q (w 0xb8a0efc10f0202 0x52c2f6422384fa 0x7bc0f9818b025e 0x14a404183e107c6) (w 0xb0418f852d058a 0x5a436d424f898a 0x78212dc0ef0a5a 0x20c1f0818b07fe))) (q (q (w 0x322135c4c50a52 0x96c0f6826b028a 0x14b416285290106 0xb0412780e701de) (w 0x32626285010a42 0x14dc16786830a59 0x148424684c50192 0x54c0f940c98582)) (q (w 0x22c00e80e1033a 0x7cc0c98156849f 0x96e0a7839a82af 0x37a0abc13702ad) (w 0x66409182f102a6 0x7bc0bf81d303aa 0x6c41f1426b834e 0x21c08d8024850f)))) (q (q (q (w 0x17840964025808e 0x4405580b302c2 0x55a104c2090d86 0x10400685cd02c2) (w 0x4407e872682af 0x1cb4176810f001a 0x7bc0f9818b0296 0xa560d8860907c2)) (q (w 0xa7e16182c70931 0xa7c25182c50b29 0x13841278580853f 0x15d416784948593) (w 0x134c167848685a3 0xa7c16482d1049e 0x3241608445052a 0x5940d681f2852b))) (q (q (w 0x151214ac0c9052a 0xb262a082c5063e 0xaea0a0c0810281 0x123c164808b0bfe) (w 0x3241608295098e 0xeb4032817a852b 0x17e42a642c98306 0x184c1d183a50646)) (q (w 0x14fc109833b0896 0x1842a880e3009a 0x4742a5838f0cda 0x66c0ce81730222) (w 0x57a169c3b3098e 0x2042778137032a 0x193a16bc4c7010e 0x11e4224833b0426))))) (q (q (q (q (w 0x73418c82f707f2 0x3a425783bb0aaa 0x4441a683b3098e 0xff419242df8a96) (w 0xb7c18c83e10546 0xb5c0cc811d08fe 0xb4c04380d9000e 0x15041f083e3069a)) (q (w 0x1adc29f42d7898e 0xcec19182130a9a 0xfe423c84490672 0x4742a5831905ee) (w 0x15540cc81cd0222 0x1a8c1df81830aa2 0x21c06c84ef05ae 0x12bc2a082d30102))) (q (q (w 0xf841d984c701d2 0x1c9a169c3e3069a 0xb4c08a835b0b8e 0xb4e263853d07c6) (w 0x21c27787450b8d 0x1c29e82d78102 0x13ba16fc1b50356 0xd7c117802500da)) (q (w 0x67c07180610e8a 0x6ac003853d05be 0xd6432a4025836a 0x8dc18c854f0a86) (w 0x113c211826104e2 0x14f42a48323066e 0x8cc084406d869a 0x53417e80a90286)))) (q (q (q (w 0xfbc0ac85550a86 0x1b42a6813907ce 0x67c10981790aa2 0x1cec02680d90a7e) (w 0x12bc2a0854b004a 0x6ac00384c701d2 0x1da012c2d3036a 0x153c04c806d84e2)) (q (w 0x131c01283550b8e 0xb4c0da81ab000e 0x155422f8542804b 0x1de1f385f907de) (w 0x14f41a383a90206 0xff418c40998766 0x153a0a6c3f10213 0xfdc1bd837d0b96))) (q (q (w 0x5341f48555039a 0xecc1d0846508f2 0xc620a6c54d0aa2 0x150c1f482618d42) (w 0xc8c2a4814d04fa 0x15441d980770a9a 0x12bc1ee80990a96 0x15042a284c701d2)) (q (w 0xeac16b819e80ef 0x14f401283dd00ee 0x6d40d58007098e 0x1882012c54505a6) (w 0x18e431e853f0466 0x153405482fd06fa 0x131c1f683eb0a86 0x15242a78261039a))))))))) (q (q (q (q (q (q (q (q (w 0x42403bc6030aaa 0x197429f409987ae 0xba41198237029b 0x9f419c844f0876) (w 0x150c2a883230152 0xf9c1f483e50a9a 0x2940614261898e 0xe6c31f40c385ee)) (q (w 0xdec06180e302a6 0x13ac18c82f707f6 0xcec228844b081e 0x73437b853f0426) (w 0xd3423f82610aaa 0x154c2a0809907ba 0x44426380e9095e 0x2d407e40998a96))) (q (q (w 0x46c04c40c38166 0x1c012811d0326 0x151416981b50356 0x150416382c50aa6) (w 0x123c14a80c90582 0xebc14c8318804b 0x154c2e182cf0a8a 0xb2403283e10e76)) (q (w 0x22c00e82bb0336 0xb04263848f004a 0x39c05e40258192 0x18c34780370176) (w 0xb442c040bd83f6 0xa660d881fb853e 0xdc05d80610336 0x35c06a815b0576)))) (q (q (q (w 0x2f416080e701de 0xb3c0d884e0817b 0x3cc06384d303da 0x2f605e8487016e) (w 0x2dc26e80f30e01 0x81c3108226816f 0xaec15e83af0522 0xa7c2d585bf05a2)) (q (w 0x2ec1c780390d12 0x66c08e811b00c2 0x39c07780d5033a 0x7a40b482c1016e) (w 0x940648295017a 0x124c1628564816f 0xaec164819a817b 0xb462f284f4818f))) (q (q (w 0x67404181b10b01 0x2cc05a82d10236 0x2c407b42d181aa 0x31c04680850832) (w 0x138426781b10d12 0xb0416782c505a2 0x6c414f84948163 0x122408d819d0106)) (q (w 0x121c06a80b3016a 0x6c414f857481ef 0x16c408d819d0106 0x3dc05884d301aa) (w 0x2c417883188163 0xa5406482c1016e 0x21420c40b1804a 0x194205bc2bb08c6))))) (q (q (q (q (w 0xa2c20c811b011a 0xbd205bc0b70512 0x1cc207bc305047e 0x8fe11782170c32) (w 0xbd401d803502bd 0xfbc11f820f0606 0x3dc26b84cb07d2 0xc0c12182f4806b)) (q (w 0xfbc11f820f08fa 0x3dc01a811d07d2 0x134c05b82eb0572 0x138416382cf099e) (w 0x2c401280c90582 0xd624384d70996 0xae407b822f0c8d 0x132c05b82eb050e))) (q (q (w 0x46c04740b789ae 0xb240cd819900be 0xfbc1f6855681ef 0x1c7417a422f8672) (w 0xe8c17b81c7047f 0x136c2ab81cd07f2 0xfb41f784e309be 0x115430984eb07d2)) (q (w 0x47426c822f0896 0x1741c742898222 0x3dc144819d0332 0x6c407984a7016e) (w 0xa1c1a686890766 0xfe412881fe816f 0x71c0e2842506d2 0x184c27583a300a6)))) (q (q (q (w 0x155c19c844b08aa 0x664088811d09b2 0xe3c27184df09b6 0x2141f483ed07de) (w 0xb1416584cf018e 0xecc1a680b709a6 0xd40d88689050e 0xb0426484d5090e)) (q (w 0x2c401282950192 0xa2c07e403585c2 0x22415d819d0082 0x22c00e85e70b86) (w 0x14e1cd8184803b 0xfe405bc30f0671 0x15fc17f81cd0646 0x12d42bd85790b06))) (q (q (w 0xb1424e40f78aea 0x187425242518b1e 0x8fa144c2c5090a 0xe8c1d081c704ee) (w 0x7341fc82f70646 0xa2425c85970b26 0x8fe22a861309d6 0xa2e25082c50b25)) (q (w 0xa2424d81bd08f1 0x112c19c41bd858a 0x6f42c6823f0646 0xfbc07b82510516) (w 0x1a241d983e907da 0x3240fd8287069a 0xd442ba40f78582 0x44408e80f6837b)))))) (q (q (q (q (q (w 0x324058801d01ce 0xa5401a80ef0582 0x2041c740f7804a 0x1a2407b819d0332) (w 0x3bc058801d03f6 0x3240128295006a 0x740fd81b10582 0x324160803501de)) (q (w 0x760588025052a 0x179201ac0830531 0xaec0cd804100ca 0x22604585c30112) (w 0xffc1d5814f00a5 0x4740c181ed0372 0x6740cd8153022a 0x14e344860901c6))) (q (q (w 0x3de0f3865703c1 0x5940b0810f0e5d 0x5ec1dd80f703da 0x7b207bc1950306) (w 0x8fe27c81610c56 0x5a42f5862b0371 0x88a128c609030a 0x2f424b849b0426)) (q (w 0x11a42cb40bd858a 0xa2c05e85850972 0xf411981bd012a 0x81407e803f04d2) (w 0x7b434081510402 0x944086818b0bd6 0x11fc08a80750766 0x47411f8087050e)))) (q (q (q (w 0x39c30480f70332 0x1a24029808101b2 0xd4058808903f6 0x74064829501de) (w 0x77a05ec2c1004a 0xffc0f68161001a 0x45405e83bf0c12 0x21c06c80f70332)) (q (w 0x182407380530102 0xd404481fb0d12 0x9414a80ef0162 0x7b201ac2c10192) (w 0x16d2044c16103b2 0x53c0dc40b18bd6 0x13741ad839b017b 0x2c40f3818b04ea))) (q (q (w 0xcc0ac40b189ae 0x6c405884d28067 0xb3c2708689050e 0x2c624382c109a6) (w 0x2a417e81cd0bbd 0x17aa07bc3b3094e 0x5ea0dec1c103b2 0x7060ce819900ba)) (q (w 0x70408a808905d9 0x3dc27183bb077e 0x3cc26882c10d12 0x94064801d0162) (w 0xbb207bc035052a 0x2241f281c1022a 0xc2c198840283bf 0x85c37f41fb8416))))) (q (q (q (q (w 0x7ec34a8319061a 0xf9c26e84d70996 0x77c0f281d507ca 0x1aca084c0890212) (w 0x77e27184e10bba 0x1bc22d82850761 0xfac0cc818d023a 0x77c26f828d02ee)) (q (w 0xb1c26784a70582 0x1ba20f2c48709c2 0x18e431e84cd0466 0x137c1f584db06fa) (w 0x138c17e81cd03be 0x177410d41fb8152 0x3f40fd84dd0736 0x66c0cc808d010a))) (q (q (w 0x132c0f281e702fe 0x42427182fd039a 0x3cc25380a90582 0x138416384cf09a2) (w 0xd4058848701ee 0x32414a8025003a 0x2341d985de811b 0x42427181cd05fa)) (q (w 0x121c27082c7099e 0xb0426880a901ee 0x7405880f3094e 0xd401282950192) (w 0x1ac14086c4811b 0x8d4207843303fe 0x18dc31e848108f2 0x137c1f584db06fa)))) (q (q (q (w 0x73417e84d50992 0xb1c05481df00d7 0x73417e84e1059a 0x96c0f041df89c6) (w 0x13740b485eb03cb 0x133c084808d03be 0xb0407b84e1058e 0x2c407984a7090e)) (q (w 0x134401282950192 0x1332046c01d006a 0xa3400d80fd008a 0x18f40ad8159046e) (w 0xdec0a484db07e2 0x77c26e87070d16 0x129c26582c109c6 0xbb40f484d101e6))) (q (q (w 0xb1c26781a7035a 0x121c04681b109c2 0x9400e80350162 0x1bfa00dc0c9052a) (w 0x132c18c830d0d62 0x6dc26e83e509ae 0xbb416384cf0036 0x6c40d381ad09c2)) (q (w 0xd424380b1011a 0xb0414a8025003a 0xb04341401b8192 0x1a2404580c6803b) (w 0xb1428e850b09e2 0x122c00e850f059e 0x32400d85030986 0x1ec050401b8582))))))) (q (q (q (q (q (q (w 0x140c28080eb003b 0x154a012c0570582 0xa9c03e83e1013a 0x39404f80590536) (w 0x28403d819b0582 0xb04290854500f6 0x28c2f6403580ae 0x58400e80570582)) (q (w 0x3ac0f781f302ca 0x15c1608025006a 0x6c16086750036 0x58405182ec803b) (w 0x960f781f302ca 0x9201ac05701ea 0x133a012c2c100ae 0x1a2427082c30576))) (q (q (w 0x27c02c829b054e 0x79202cc2c10336 0x5a42f581bd0316 0x73c27086890b6a) (w 0x16403f84cf0586 0xd4269802501e2 0x131400d80570582 0x6e00e84c3098e)) (q (w 0x760eb81d305d9 0xbb2012c03302b9 0xaaa019c1bf0376 0x134413b80a9046e) (w 0x34a02cc3ed0762 0x113c21782af00ea 0x84c02c8557066e 0xf5412a8229099a)))) (q (q (q (w 0xe741cd84a7069a 0xb04019816901e6 0x133c26b827905b2 0x136c265807305aa) (w 0x572019c4c709b2 0x9a202cc12f0256 0x92c133407388fe 0xf3c174407d840a)) (q (w 0xac203fc2370646 0xc8c13e833d0bea 0x2760fe8102811b 0x94a04fc08b0e49) (w 0x442ae40a183f2 0x2c6002811e8147 0xe02063c60902a9 0xcac36840c98656))) (q (q (w 0x28e08780a281a7 0x17b2064c3010191 0x62c0dc40e58c56 0x6c054873481e3) (w 0xec1bb83c081ef 0x40e133815d02be 0x40c293811702b9 0x1b8a081c5010a42)) (q (w 0x1642f6849101de 0xe6c1ce815b0292 0x148408b82710a66 0x1bf2084c4c50a02) (w 0x39208fc0230682 0x7cc0f884910252 0x14841ce85330db2 0x149c2808269023e))))) (q (q (q (q (w 0x39608184c50212 0x1b64070835701bd 0x8c07281690a66 0x40c084852704d2) (w 0x8e28084c50a42 0xe6c1ce81310179 0x14cc0f981f10922 0x45c296827101de)) (q (w 0x14c401185590dca 0x8e29084c50a02 0xcbc0a781b90b71 0x12440d6839d0736) (w 0x2f601181f303e2 0x147c23982ff0d25 0x16e428e838b07a6 0x6840d681b1034e))) (q (q (w 0x147a072c0230036 0x7b40e585cf0802 0x6c28784ab01ca 0xdec1ce834d01ce) (w 0x39605e80ef0736 0x181c08a80410de5 0x69c0ea81ec8207 0xe2c1c281030372)) (q (w 0x42613784b28207 0x42408bc1cd0b9d 0x4fa084c01b035e 0xdc401d811f8292) (w 0x4ae026862102b6 0xd842e182db0d11 0x4fc102820b006e 0x13da098c14908de)))) (q (q (q (w 0x5fc098813b0c6a 0x6e40d381ed0316 0x16408e811b0292 0xcbc011815d02b6) (w 0x11e4224833a80b3 0x18f41fd858d04be 0x161404a8111023a 0x8c37a83ef02b2)) (q (w 0xdec2cb84b9039a 0x4c61ce834d0736 0x164c2ba80830cd9 0xce419d83230426) (w 0xe9c13b82f4827f 0xda41b381c70466 0x2541f685930646 0x184c27583fb05ee))) (q (q (w 0x163409f844b08aa 0x7340118111023a 0x56204ac5970972 0x4c42c78095023e) (w 0x35c023804109ee 0x4ac084856900b2 0xcbc1bd80e50206 0x39c1ce839b069a)) (q (w 0x2f401180eb01de 0x25600d811680b3 0x3960ac8025023d 0xbe4081c3ed09a1) (w 0x110c19c83150aae 0xf4c23584730892 0x7b40d081b109c2 0x47408a84d9003a)))))) (q (q (q (q (q (w 0x8c00d80e50222 0x254253834d0986 0x7b2084c37b09c6 0x135c00e81b9034e) (w 0x47e1b78158822f 0x4241c48117022a 0xe740118095094e 0x138c261839b06f6)) (q (w 0x17ec0f0409580b2 0x69c0dc410983da 0x9e43444117835a 0x4fe2ad82488263) (w 0x4fc027836f02b5 0x4c419483610462 0x62c1c384190026 0x46c0f681e10216))) (q (q (w 0x135c08b8109023a 0x8c1ce839b0712 0xfbc091404f8986 0xd841188319027f) (w 0x474027800f0262 0x7840c5810b0212 0xe241c3811703da 0xe6c1ce84d70046)) (q (w 0xcc1b0404f8986 0x5fc237820504ae 0x11ea019c14f03c2 0xf4c18c846d05ee) (w 0x6c41b084e10462 0x6c01981ed0342 0x129c0e6837b069a 0x47408a84e301e6)))) (q (q (q (w 0x13c01184c301ca 0x2f404a84d301e6 0xce02c839b073a 0x83407281150371) (w 0xe6c019838b070a 0x8c02c84c309ae 0x3c00984ee8067 0x15443488540809f)) (q (w 0x6c0cd83e50106 0x150a02cc4c70046 0x2040ba805907d2 0x14fc2a6802309de) (w 0x9842a04059898e 0x56c01b85c30456 0x46c08884c70082 0x140c011811d0a96))) (q (q (w 0xc7c3058360812b 0x12ba05ec39d0d92 0x2f40748059012a 0x131c095837b0a92) (w 0x4742a5839d069a 0x13c1c58115000e 0x8c1cd80e50236 0x14fc39e80330a06)) (q (w 0x140c263839b0256 0x7440c640598066 0x6541b0806f07aa 0x95c07680e90326) (w 0x37c07182050416 0x52401b846f000e 0x474005804102b6 0x66a037c0e5022a))))) (q (q (q (q (w 0x8140ba83610356 0xb4a04ac46f000e 0x9e4369831f0132 0x15241b08227078e) (w 0x2040278115023a 0x131c281811b09de 0x2dc35940bd8046 0x12bc2a881cd0646)) (q (w 0x70c07482f70cda 0x19d418f83190aa6 0xe3405e823106b2 0x13bc0408095021a) (w 0x152c137854500de 0x44408e81150236 0xd3409580e50a7e 0x131c011839d0736))) (q (q (w 0x1642aa854d0a06 0x1bdc3a440598066 0x1343a4406f8652 0xe6a037c06f02ba) (w 0xcc02c8503023e 0xc64074813e812b 0x4541b0860b063e 0xe6c1c28095023a)) (q (w 0x131c011806f0a8a 0x1be01980590a06 0x13ba04ac0810cc5 0x5740ad811b0276) (w 0x1a2c05140b78e76 0x254393819b022a 0x2f6040800b0026 0xe6c05e83890475)))) (q (q (q (w 0x2dc1ce806f06b6 0x131c2a4850300b2 0x38a019c0230066 0x1c5a02cc3b100c6) (w 0x20c0cd85e500ca 0x6c41e9851c80df 0x69c2dc40bd8342 0x7c40eb80e5835a)) (q (w 0x672076c0e703e6 0x17420c41098032 0x940ce81990212 0x19c268411f82ba) (w 0x138c1f583ed09b6 0x31c00e83bb094e 0x7b408f811d022a 0xcc26184c70362))) (q (q (w 0x19bc27b40678046 0x18ac023804109fe 0xcfc0f980ef0cfa 0x2fc0f081d10362) (w 0x19c01980230036 0x62c1dd83b30396 0x11c0208014817f 0x39c33e81e10c56)) (q (w 0x6c419f81f301de 0x76c139862a802b 0x2fc00a854f0a06 0xcc01183bb0316) (w 0x6d4008401580ce 0x1c9c39d81450356 0x17f40ae8159004a 0x31a05fc549023a)))))))) (q (q (q (q (q (q (w 0x4ae0ae80e10326 0x4ac39d80ab0d85 0x6ac063412b81d2 0x1340ae862b03b6) (w 0x4ac2a2826d0a7e 0x140c05f83e503a2 0x19c01180330a9e 0x47406340bf802a)) (q (w 0x57406c819c818f 0x3bc33e812b818e 0x5405f81b103e6 0x5603380230066) (w 0x13bc1de8137000d 0x56c08a811b018e 0x2fe336873b02ba 0x15140748077095d))) (q (q (w 0x153c070850304ea 0xeec0da81ab000e 0x2fc0c983d907ae 0x19c00a869d0a06) (w 0x153c13980230066 0x19c00a869d0a06 0x67a03bc0230066 0x57439d808102f2)) (q (w 0x116c02c84ee827f 0x1b40ad8139026e 0x1c0c7819300ee 0x153c05f81ab036a) (w 0x4fc08e811b0066 0x5434e850300ce 0x9cc26340158046 0x16628180330a9e)))) (q (q (q (w 0x15340d58139000d 0x18413e807f0336 0xdc06184ef0a86 0x44426380e3014a) (w 0x84c08d804f022a 0x140c011811d0a96 0x10b4326854c80cf 0x1d404082af016e)) (q (w 0x131c00d821300ce 0x4440ad80150aa2 0x1640ae811d0a96 0x1ba033c5030046) (w 0x150404585c3006e 0x56c263825d00ce 0x1640ae811b023a 0xa92033c5030046))) (q (q (w 0x4e4036c6f700fa 0x66c04181ab000e 0xdc06184ef00c2 0x45408e84c701c6) (w 0x140c011811b009e 0x13bc01d826680ef 0x19c29f80770102 0x57408d815b098e)) (q (w 0x166281802300b2 0x31c303862b01e1 0x1a7401984c3023e 0x8c02c81b10b3e) (w 0x3c40954067878e 0x167c34e86070c56 0x19f40d881f3078e 0x7cc019806701de))))) (q (q (q (q (w 0x19e02c80230362 0x1b2a03bc6790cf9 0x4ac029818b07fe 0x7cc34e80d701b2) (w 0x76417640538362 0x47408a818b030a 0x1dc029811f018e 0x1a742cf81f300ce)) (q (w 0xcc00a80590362 0x3da00ac023078e 0x142c286805385f6 0x166255850f0a36) (w 0x46c34780370bc9 0x179c0cd819d00c2 0x13c08040678106 0x5740ad811b006e))) (q (q (w 0x14fa03fc0610e76 0xcec10882130dee 0xd3c1e9846b0892 0x44404b81a10a96) (w 0x154c00d819f0336 0x153c033854100fe 0x131c28180150066 0xdc347407f8046)) (q (w 0x21c040804f09de 0x140c263802300fe 0x844109814c80ff 0xec2a5834f0bee) (w 0x5740ad8111023a 0x2042a0873b09de 0x6c03a80870116 0x154c28184c70046)))) (q (q (q (w 0x25e00a80330a9e 0x1fc04b85e90e71 0xcc2a784c70a06 0xd1c34c836280ff) (w 0x11c0258730812f 0x2740bc80ff016f 0x25c19681170272 0xcc0ce819f035a)) (q (w 0x8c2fe807f002a 0x2fe0ae802502b2 0xabc1a682110195 0x115c2d6842b07a6) (w 0xf94271837d06d2 0x4e4190809d09b6 0x138417684cf012e 0x6840d681a709ba))) (q (q (w 0x3fc0cc8081010a 0x2fc03a80190e16 0x5740ac8025026a 0xcc011801b0bfa) (w 0x66204bc07f002a 0x4e408b819d0e0a 0x5740fe832d08b6 0x28a05fc02502b2)) (q (w 0xd740f58133028a 0x106405c820101b2 0x6402e81770e16 0x5640ae819d0332) (w 0x11c05c40a3804a 0x69c0d6811705da 0x2de01980b68173 0x106420d81f70821)))))) (q (q (q (q (q (w 0x2de01980b701fe 0xf1430882a300f1 0xf941d984db09c6 0xec409c8145028e) (w 0x137427082ed09b2 0x20402d805f00aa 0x69c05b8179033e 0xcc05181a1035a)) (q (w 0x940ac815d002a 0x8c03f8097017e 0xab413d841480b7 0x21407d84cf0826) (w 0x1d400c8419024a 0x135426480230036 0x6242684017802e 0x1941d383e9057e))) (q (q (w 0x5c0cf869f02e6 0xda4126837d09c6 0x114c232833906d6 0x84423584270892) (w 0x136c1a7867107a6 0x138426c84df0aae 0xcc011801b09ba 0x1c2200bc1a1002a)) (q (w 0x5ec030863304ea 0x1fc01181a70322 0xabc10984f280bf 0x67c03a8081013e) (w 0xf4c235842700be 0x684011801b069e 0x17c138856c80bf 0x17c138857080bf)))) (q (q (q (w 0x18cc053405f802a 0x15bc040819f00c2 0x11c026805f0836 0xcc0118139002e) (w 0x574012809700fe 0x5e02d8159026a 0x9d403086330b15 0x2e42ce8081033e)) (q (w 0x69c00b811705da 0x1fc0198023035a 0x7aa00bc02502ba 0x1740bf841901b2) (w 0x6740cc81c10032 0x1fc011805b002e 0x163200bc02502ba 0x3bc053401984da))) (q (q (w 0x16e01980c0804b 0x764177812d0141 0xc74131831f003a 0x133438084d703e2) (w 0x1fc0d382ed00b6 0x112419d8211022a 0x44400d83d308d6 0x137400a84e1069e)) (q (w 0x5c08e84d90066 0x7603f81f30046 0x1fc00e81a103e5 0x16e04a8010803b) (w 0x176040869b0d85 0x37407080310e45 0x804101840480bf 0x38401884f701fa))))) (q (q (q (w 0xc7a018c05f01ba 0x82420b831d0c96 0x15bc05380138026 0x4c2b4405f8b3a) (w 0x4c2ba40658ad6 0x9d403282130aee 0xc402f834f0b66 0x68408d81110036)) (q (w 0xf0c0d98083034e 0x7cc0c9811d022a 0x1fc00e8023002e 0x62032c033002a) (w 0x17c2cc856d0026 0xf0c02b803100ca 0x7cc0d381930106 0x1fc00a8033003a))) (q (q (w 0x5c08e811b022a 0x1afc2c240138046 0x17a403380b30aea 0x19b4040842f0b26) (w 0xcec07e81a1089e 0x56c108803b0b66 0x176c0fb86f70c42 0x16a42c682710ad2)) (w 0x44400a801b0b2a 0x8c00b811d0236 0x9d4009807f01de 0x33)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,247615514129579597171806781446),(3,105565197271208),(6,1026919682631073931),(8,1026919682631073939),(9,11812593824),(10,2039984),(11,11812593830),(12,96768768598129),(13,89),(17,182),(18,8855306438630024544335),(19,381132868086438622484051445136945460723722),(23,74960485199097860952604807),(25,1974448),(26,8302007716803427680409),(33,932353985255563403),(36,113810124980367),(39,13087801478),(41,517967289569173533),(43,1515673),(44,8929233057853084123292),(45,68915560944106289157628051),(46,828762947488833683),(51,64986515105347048192565398),(53,3204930236845340505104831050129433),(54,38884584370724171464149310769110007942),(55,569517405434962017293123534982),(57,8597218683924583137414),(59,16107552929),(62,8634058125027780444298),(63,1573040),(65,14429921439),(68,1139516820946280621),(70,284758551601751309140934049814),(74,828762948898119827),(76,21011595164506089907540205783102324886907032486008),(77,1013416031312666777),(78,16242262243),(83,131956428636239),(88,1089998115698892935),(94,113646148320254142364581976),(97,8080547694432385982598),(99,75264635363083714307678375),(100,2535581007851997275098053993578525),(101,1044962120432017583),(102,1040432130981970062),(103,544757696257681158551681302668),(104,4564020053433972085450208820658269),(105,309521584144435491191057088546),(114,869296445190422700),(118,7121267467952397213853),(124,25577672598246601662942481636181892065331287080970),(126,873790146729820294),(129,16308748378),(130,69823804974949734867583110),(131,873797843311214726),(132,828762947891355783),(135,107214464712872),(137,15369617521),(139,68915892994512863035252908),(144,1035923583082487942),(145,1135028616763613340),(150,9298172442926029996188),(152,616567892451844588970341572791),(158,557121379323436726083396657208),(160,824250002012627091),(161,1062978720112394410),(171,37887561899931094165624133585277804683),(212,15772156028),(224,1089972277175812262),(238,711637468185469018),(241,69823878667341090608521391),(250,8412728725739107090582),(251,113812541137055),(271,968389382498336903),(272,127007485706375),(274,963883583378350214),(275,1035941177416278150),(279,13208855131962831855654),(291,1053962173398221003),(295,7932969247040249004191),(306,932356186828955794),(309,4482910232640235006548538436092063),(319,5111763977949840370287294874828952),(321,1058442130840871051),(323,1121523865061171383),(327,981902380739747986),(328,1089990970819895442),(329,1089990970954113170),(336,7896138818633998917771),(338,1035945575462789254),(341,27506309415048039130251290),(345,133605763907758),(374,98967590600862),(397,68915892985502365178314899),(424,16107815009),(431,1080992019110232232),(438,132506923630795),(441,1022436975872401546),(486,13872496542763753201752),(516,37783396497491139636985912),(517,3481959),(518,3547417),(519,3547421),(523,9150598488137598763160),(524,86871217619078),(525,1080944184179867760),(527,1013397337601654926),(537,3383643),(538,3416411),(548,3383655),(553,3383659),(556,3481963),(557,15705358563),(560,4464634545524142039128),(570,1135043456143368307),(571,104579868787443079075381340),(577,113809588076679),(596,15101239470),(600,123708749971630),(608,623996742093032377857938653384),(627,95667310641286),(629,3416445),(631,105562915291270),(633,927821796849270862),(638,14429831319),(683,1089999763288154211),(685,129207314800838),(688,15100805213),(689,3579082731499056349210),(724,9150621011627119288416),(729,36573843430029008950460454),(731,124829228345221518832894039),(732,98967724851368),(733,74962256293719262833090758),(734,13892804747),(737,968374535870169230),(740,37783396483988588098945080),(742,1013416029701980302),(743,4612172460519363936285),(744,27808651554922487624187926),(748,139103322202272),(749,1008893737302753358),(753,87420772114510),(755,14430003350),(756,932341340804694166),(759,34760011924706101771681818),(761,1135013220848730224),(763,31435871735624143372337174),(764,129205501878355),(766,15503745190),(768,13208413754460270542886),(770,1053962173465329862),(776,309521584107542001946609549368),(778,1697920838911279154),(779,16175136877),(780,1135039612953886924),(781,5111736730875752244242743737704604),(783,87421510336535),(784,113813010899103),(788,869292046606909552),(792,132506990731465),(795,14020088508102268911676),(797,76171329700796180517765298),(798,563009333156724765),(802,68917073748282960992862402),(812,8117288055794293702795),(813,1040449725315334227),(815,8301904115868982468750),(816,594281042735798494028914639023),(818,3579082731499056414746),(819,986376289995956366),(820,15034073262),(822,1094475876803010707),(823,4612208489316382900253),(825,16107552865),(827,927837187662864455),(828,15100919969),(829,15033811057),(830,16107962542),(831,1661896989761962076),(834,1612380482799722594),(835,8486466158039527440518),(838,824254399991963786),(843,7121294488450515665053),(844,127008761258150),(845,828762947153215635),(850,1135041812513849533),(852,1044962122311327951),(854,16979968090),(855,120410416398475),(857,14020088512500852293692),(858,1139516821281816744),(860,132506722083019),(861,1085473625149415598),(862,1135040712935071945),(864,14698266738),(865,824246703410593939),(866,1558296054712647709),(867,9334921797191863697568),(870,131953543487662),(871,37783396492987540009615416),(885,869295895300276381),(886,1094503366204686534),(888,1053938531213361290),(891,113812742463647),(896,15033679985),(901,873796744135131270),(905,7637740267720680784011),(907,8486470663288824971398),(908,8633900481444676976775),(909,7158124910807975280774),(912,32342566145363964701524006),(915,7158165463547197513866),(918,8412584591307564245127),(920,16107815070),(925,864787346394071183),(926,15033958479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s390224,get4 s390224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s390224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4e42d181170cd9 0x15f42c3807d00a6 0x17a403380b3054a 0x56c01d841b0102) (w 0xd4402686f70c42 0x642ce84bb0b22 0x5c08e811b0066 0x1fc07380ef0046)) (q (w 0x2c03740198026 0xed4337401d8102 0x170a018c01b039a 0xa5c02082910186) (w 0x179c38b82bd00de 0x14e08e811b0116 0x7b402fc1d505d9 0xf9c23a40658112))) (q (q (w 0x17a033c4df0aae 0x64398405f8112 0x40c26f40798066 0xf34062847505fa) (w 0x1124048840f08d6 0x6c30085f708a2 0x1f627184e1069e 0x11ac1e680d30729)) (q (w 0x1b12044c34f08ba 0x18f411a82390002 0xfac26884db05fa 0x11d406984df045e) (w 0xd3c26a84bf0992 0xfe2000c4e309c2 0x11b427583f70192 0x10cc2248001079a)))) (q (q (q (w 0x138c03e82150112 0x68c0f681cb00be 0x44400d81a1034a 0x137425f84c9022a) (w 0x136400a84e10066 0x121c0118017023a 0x1fc07984a701ea 0x134202fc0190026)) (q (w 0x102426d82fd0ab6 0x138c00081cd0c22 0x10cc2d982150422 0x6c1e9846b0892) (w 0x155a000c4e1069e 0x47426c83e707ca 0x1f4014800080fb 0xf4c23584490672))) (q (q (w 0x3cc24384a700be 0x44403f801b01ea 0x54270834f0026 0x8c00b811d09b2) (w 0x1e4019801909ba 0xcc00c84dd0e02 0xfb403584d08003 0x423a83b700ce)) (q (w 0x3cc25380f5090e 0x194271827509a6 0x8c08e84d9022a 0xcc26e801509c2) (w 0x1fc00c80170026 0xbf40ee40018342 0x11b427583f907ee 0x18da014c01b079a))))) (q (q (q (q (w 0x1344275805f85fa 0xfac1f6844b09b6 0x11d400084df0672 0x7b425381cb0052) (w 0x138c13a84d301e6 0x44403f81a100ca 0x13841a78013022a 0x5c08e84d9002a)) (q (w 0x64011803309ba 0x136c02f84d08003 0xa403383eb07da 0x129c03e84e3039a) (w 0x112427580f30672 0x9d4235846d09a6 0x13641a7800107a6 0x4c00c84dd09c2))) (q (q (w 0x6c00b8111023a 0x1fc00a80330046 0x146c1f585168003 0x4019867c8027) (w 0xbdc36786c0802f 0x105c258812d063a 0x3b402b80830396 0x5c07781f303e2)) (q (w 0x1fc011801b07e6 0x54000851d0986 0x7c40ec80e4802b 0x19e433d401783e6) (w 0x8c00a851f002e 0x4019851900fe 0x19f407781f2802b 0x130c01980150342)))) (q (q (q (w 0x1852000c07f0002 0x14341e881c504fa 0x146c1f783b50d9e 0x14740d0801b07d6) (w 0x20c18e82f70a16 0x140c07780230362 0x1bb428d40158986 0xc7c09e8509045a)) (q (w 0x68400a851704e2 0x20c20b84b10a3a 0x3bc01181b100ae 0xd1200bc4c30a06) (w 0x17bc10883e7013a 0x143405483e50a36 0x147c18883070956 0x142c18e82f7002e))) (q (q (w 0x6c0a581ef0106 0x140c077834d0002 0x5e13a850f0986 0x6609383e50381) (w 0x8c00086b503aa 0x140c26180ef03de 0x4b408c86968053 0xacc11683ed0692)) (q (w 0x3bc18f80e503de 0xfc411686448067 0x139c007809d068a 0xc7c18e80330162) (w 0x130c077805d0a26 0x8c28180e50052 0x66c27e850a8067 0x784362817f04fa)))))) (q (q (q (q (q (w 0x8c28180e50956 0x16e409381c080bf 0x11e4219805f03a6 0xf7c286851d0d66) (w 0xfac28d86a507de 0x72c25480010066 0x147c26180ef03de 0x8c28180e50052)) (q (w 0x3bc00b85610067 0x140c26182750a1e 0xfbc1894017869a 0x1ec20b831d0c32) (w 0x74c1ef819b09fa 0x1b1c0f7818b02fe 0xd3426180ef0952 0x5b42dc802301ca))) (q (q (w 0x140c00b851902d6 0x3e428b40658002 0x146c22383eb081a 0x122c1e583150b9e) (w 0xbfc33780310056 0x147403a868d00f6 0x74c1ef819b0956 0x17cc0e5818b02fe)) (q (w 0x130c00d86c703de 0xd34282851109ca 0x5b42dc802301ca 0x140c00b851902d6) (w 0x19e032850f0002 0x14740bb86b30a35 0x10fc1ef818d09d6 0xbfc33783150766)))) (q (q (q (w 0x3941a6801b039a 0x5ac0b685b90046 0x19428780170a32 0x39c255800103ce) (w 0x19a2035c5030986 0xf9404e80590d52 0x1941a683e707d2 0x140c261806701ce)) (q (w 0x1d41e5809280f3 0xf7c0cd840d0a3a 0xecc0348181088e 0xbfc337806b062a) (w 0x122c03c85f3039a 0x19c07380eb0956 0x3941a684c30036 0x5ac0b685b90046))) (q (q (w 0x428180170a32 0x1baa00bc0650a1e 0x1ab42f9406581ce 0xc54033c2ff05f6) (w 0x428183930036 0x9f405485d080d3 0xfac1f7851b0a1a 0xc7418f82f704fe)) (q (w 0x1d427e807b0a16 0x1b1c0f7817f0336 0x6c034850f01de 0x8c28985030986) (w 0x42c086816f0216 0x782035c43d0002 0x3bc0f7814b0052 0xa628184c30002))))) (q (q (q (q (w 0x10f413a80690a31 0x8c00d80bc80d3 0x1ac01440798a06 0x11ac034850f00f2) (w 0x19ca00bc4ab002e 0x4014850f0d76 0xe4c03340298a06 0x22c32d866880cf)) (q (w 0x143402c80a90cca 0x19c00d83e907ca 0x8c255850f0ce6 0x1a600084c30a06) (w 0x19a40cc834304c9 0xa404a81770762 0x8cc00d866504ee 0x5c21980a905ce))) (q (q (w 0x143c33980670a1a 0x130c28180230956 0xd041ef406b8002 0x22c15f851d033a) (w 0x1ac28d80590062 0x1434054866504ee 0xecc261802300ce 0x143c33981cd0cde)) (q (w 0x6c00085030956 0x14741aa83de80cf 0x19c1f6851b0062 0x6c0e6866f0766) (w 0x19e255850f0ce6 0xe4c03380690be5 0x140c000850f0ce6 0x146c02f850c80cf)))) (q (q (q (w 0x10cc13f83eb07de 0x1ec27e86c7002e 0x66c18e82f7063e 0x144c01181ef02fe) (w 0x3bc014810b021a 0x5bc261850300ce 0x4014810b021a 0x16ec1778372802f)) (q (w 0xc74116804304c6 0x142420b84b1063e 0x146433982710a1e 0x6c4072808302d6) (w 0x400b805703d2 0x8c28985030986 0xbdc32c868c802f 0x26c019819d00e2))) (q (q (w 0x52c2dc812f024e 0x4032805d03de 0x140c00b80e70046 0xa633e84a90986) (w 0x86428f80150c09 0xc7428483110612 0x20c20b84b104e2 0x19f401480570362)) (q (w 0x5c07380230a32 0x16e200ac5030986 0x5ac0b680e500ca 0x40118017002a) (w 0x186a00ac5030986 0x3bc36381ef02fe 0x5b42dc8065002a 0x8c000816b01ca))))))) (q (q (q (q (q (q (w 0x65a00bc4c30a06 0x4840ce402982ea 0xf9402c808b043e 0x2a4332866904ee) (w 0x6c1f4850d05f6 0x12ac00b850f002a 0x3940b685b900ca 0x130c000802302d6)) (q (w 0x1a140ce40338a06 0x2a4332808b073e 0x130c011850d00b2 0x112425580150a2a) (w 0x143c00d8315087a 0x19dc28540438a36 0x67439384fd0d5e 0xce419b81110422))) (q (q (w 0x10c1f785170646 0xc428e83df069a 0x10f40bb84490a36 0x19bc18a861b0766) (w 0xcc28f81cd05fe 0x141c00a85150036 0x19425580170a1e 0x5ac072816d0b72)) (q (w 0x428184c30046 0x5c3668018802f 0xacc09680230002 0x70413a850f01de) (w 0x5c3668519024e 0x8c00084c30a06 0x52c03b81ee8033 0x5c36680190b72)))) (q (q (q (w 0x178a00cc0010a06 0x1c9c05680df04e2 0x7bc0a585b9024e 0x1464283801901ce) (w 0x130c28180170d9a 0x146a00cc0230002 0x181400d83eb0b6e 0xbdc284831f045a)) (q (w 0x11ac258831d04e2 0xd3c33e8079082e 0x6c4041851d0a16 0x8c00c805703d2) (w 0x145428184c30002 0x143400b8519002a 0xc600b867c8033 0x124084802d00a1))) (q (q (w 0x199c04d86c3019e 0x7840938309015e 0x1b340a580ef0b72 0xb607781ef0bb2) (w 0x73436785c90025 0xc2418384ab0a3e 0x6c428e831d05ee 0x3bc254802d0342)) (q (w 0x5c28c80190062 0x130c00080230036 0x4e00a85150a06 0x56393811b01f9) (w 0x57a00bc2fb0ac5 0x16f401d85e90326 0x21c01740198c42 0x1c6a016c4c70046))))) (q (q (q (q (w 0x1734017c081010e 0x502018c04d03ee 0x176c0a984f301de 0x13ca019c047009a) (w 0xc42e6865f010e 0x16c00a403181de 0x7dc01780e103d2 0xcc018858b0ad2)) (q (w 0x1bc2018c16102ca 0x13bc05d811b0482 0x70c1e380988067 0x5c4152810d045a) (w 0x67c0948083023a 0xcc00280610336 0x3842f4841f01d2 0x7dc37b8621005e))) (q (q (w 0xc429f8545009a 0x4c000802304e2 0x154a002c2750726 0x8b42fb834f07c6) (w 0xa842a580730222 0x3340af80750a82 0x84401d85e90b86 0x1bdc31080190b7a)) (q (w 0x8c00d82710a7e 0x6600980410006 0xd7c16e818b07bd 0x5940d3826b03de) (w 0x44c0ab4031853a 0xdc31080cd0062 0x93c06f807b0072 0x3bc2e6831f063a)))) (q (q (q (w 0x59402083930046 0x400980050032 0x17dc14385a88063 0x1cc2c68111045a) (w 0x57c03a85750542 0xec2f485c3019a 0x1bdc31085bd0422 0x6401882710ad2)) (q (w 0x6c00280030082 0x1613a80130046 0xaaa00cc1a7032d 0x1c6420c403184fa) (w 0xce13382430482 0xe602580450831 0x6c270847508c1 0x34433f83948087))) (q (q (w 0x136c1f484e306fa 0x131c13a84d307de 0x54c3434049800a 0xb640cd8199003e) (w 0x69c1ef82870306 0x8141d98130803f 0xd341af80490402 0x8c19a8043003e)) (q (w 0x58417684d70726 0xdf41f684df02ca 0xfbc26d83e909c6 0x9c4266827509a6) (w 0x140098001098e 0xa84010870a803f 0x1a641a585fd033a 0x7c26c811d0cc2)))))) (q (q (q (q (q (w 0xe4c1f783ed013a 0x58417681a709ae 0x9c4266802302ca 0x140098001098e) (w 0x23c01c8220803f 0x6740f7817501ea 0x135c08e81e30332 0x5940b082ed034e)) (q (w 0x10e02584828043 0x5d402a83fd0319 0x23c0f380f30246 0x8b401a831f0632) (w 0x58417681a7054a 0x8c000801302ca 0x1c2c0cc4035898e 0x98c0a9804503f2))) (q (q (w 0x69c021803504d2 0x840b2816105da 0x8c0008013098e 0x155c0e48720806b) (w 0x844119803109b6 0x9a413384df048a 0x54c08d81770832 0x6740cd831b0222)) (q (w 0x134401084d9006a 0x135c00d82a9003e 0x5940b082ed034e 0x131c13884cd0046) (w 0x1426980130002 0x8f40fa401f84ea 0x54c08d841904ce 0x69c26b819d0636)))) (q (q (q (w 0x860b2816105da 0xc2c15181950c75 0x116c107815f0632 0xadc10b821d056a) (w 0x3c122823d0076 0x106413482670066 0x8404280430072 0x9c4266801f099e)) (q (w 0x1426384d709a6 0x4c000802304ea 0x34008871a800b 0x5840b2810f0e5a) (w 0x7e0d38010801f 0x1a6a010c1050695 0x5401785e90102 0x82019c1f7009a))) (q (q (w 0x5dc04e80218c42 0xec01b81990b86 0xa0c006815f034e 0xd608e80030082) (w 0x106c00a81a70e59 0x1c9a00ac1690b3a 0x167401a8015003e 0x17f40b4816102ca)) (q (w 0x2040834015823a 0x5f40d5819f005a 0x58c00380230e4e 0x4c002854f02ce) (w 0x104389401f8002 0x40028015003e 0x4c011811d0bfa 0xda41bd8630805b))))) (q (q (q (q (w 0x894157842d08b2 0x142a7801b0422 0xd601185c30a82 0x150c229823706d5) (w 0xd341e983ed08d6 0x153400d80350196 0x8419081350506 0x6ac2a981a10076)) (q (w 0x67c016853f00ea 0x59c0b1800702fa 0x1040af80370b86 0x4742fe801f0006) (w 0x4c00280150a9e 0x5dc0cc80230002 0xdc2e18021013a 0x104141815f0076))) (q (q (w 0x59c003801f0006 0x17f400a854f02c6 0x4c0008023023a 0x96430c4015800a) (w 0xd341f283eb072e 0x54403a85f7007a 0x13bc0cc819b0222 0x1c00d866d02ee)) (q (w 0x84c000816702c6 0x153c00986210a7e 0x150400a854b000a 0x1cf2010c0230b86) (w 0xe1c01f80df01d2 0x153c0b180150286 0xb60008013000a 0x4ec38d802f0051)))) (q (q (q (w 0xb401e402982a2 0x1c01480e3005e 0x13c000816702c6 0x4c01186210a7e) (w 0xda2014c0050a9e 0xd340af81350c2e 0x116419e83370222 0x6c157842d0816)) (q (w 0x84c00980050a9e 0xc8c01185c30a82 0x187c016c0150a96 0x842a880290a9a) (w 0x8600986210a7e 0xa3c103820b0981 0x15441d883e507da 0x38c03a8081005a))) (q (q (w 0x14fc2a4854d08b6 0x5f42e180150c42 0x8c01081ab030e 0x153c0b38163000e) (w 0xa60008013000a 0x38c01781930505 0x13c00980210052 0xd341b640218046)) (q (w 0x44429f82130bee 0x153c00d8283048a 0x170c2a08013000a 0x152c07180750046) (w 0x1ae41234029802a 0x17dc2a8834d07da 0x6c12e8213005a 0x170c2a080050a9e)))))))) (q (q (q (q (q (w 0x444014854d00ea 0x13c017803b02be 0x152c01080e30026 0xa82016c023002a) (w 0x2342a883e50d7a 0x4c002854f0046 0x1bda01ac5430a82 0x14fc12180350422)) (q (w 0x15340af8111005a 0x1d401780290076 0x8c2e1802101c6 0x13c00980150a96) (w 0xa637b80128043 0xaaa016c0830335 0xb42a0806d0bf2 0x8cc0ba80b30a86))) (q (q (w 0x16f4310871b005e 0x6c29f80290422 0x58c00380150046 0x4c002854f02ce) (w 0x84052804f0002 0xfac22d83b08053 0xd60ba866d030e 0x8dc17e81a90a99)) (q (w 0xc600d80310bde 0xc42a880630069 0x15042a184af0426 0x1c6c03780b30156) (w 0x1c00a854b0046 0x142a7816702c6 0x29402780010026 0xd6014825d0042)))) (q (q (q (w 0x8dc1d882770555 0x84c1f5854d08b6 0x66c01681870a82 0x152c011801b02ee) (w 0x59c0b18007002a 0x400980050a9e 0x14c1038226805b 0x4c01182930522)) (q (w 0xee10980308073 0xe401d87170a81 0x150c257802d0aa2 0xdc05a80ad02be) (w 0x152c00980350016 0x97401080a5002a 0xecc1d8400b8052 0x73417e83f908ee))) (q (q (w 0xcf419083e50aaa 0x1544205843509d6 0x10b42148111032a 0x57c2a184af0062) (w 0x2d40568213055e 0x22c0178541006e 0x294014800b00ea 0x152c011801b0042)) (q (w 0x2e0278013002a 0x54c0408175033d 0x1c011800b0e76 0x142a7816702c6) (w 0x7a003c0010026 0x1c00180090236 0xca001c0130046 0x1674026800f034e))))) (q (q (q (q (w 0x4009800502d2 0x1e2de80030046 0x90c2c380a9002d 0x99c2c884bb0466) (w 0x37c01780ef01ce 0x1340fb800701c6 0x5a400280230036 0x1e00080130006)) (q (w 0x1c2b7802501bd 0x4009800302d2 0x4c0208009800a 0x440ba80188017) (w 0x54c20d80810023 0x8c0058009008e 0x5a42ce816502c2 0x1400080130006))) (q (q (w 0x36c008841a8013 0x5940b0804702a6 0x17ba005c1690b3a 0x168c2c8821305f6) (w 0x17342be85870976 0x7405980ab0cda 0x168400d841b0102 0x294003856f002a)) (q (w 0x24005800f034e 0x4c00281690b3a 0x3e00180230002 0x21c008c5cd014d) (w 0x15bc011800b001e 0x4c0018169000e 0x2e00480050002 0x10400380110add)))) (q (q (q (w 0x4c00181690016 0x9a007c0050002 0xfec17383cb049a 0x169c2d282fd07f2) (w 0x72c0c581d5018e 0x103421a84eb03de 0xabc2fb84310852 0x35424f857d0426)) (q (w 0x3c03a807b0116 0x57c2c384bb0222 0xdc05a80ad034e 0x2c0158041001a) (w 0x1c2b78009014a 0x157c2ce859b0b42 0x5a40b0816509f6 0x8c00d80150006))) (q (w 0xe00280130002 0x140018629098d 0x10026 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h29 h31 h55 h59 h95 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have good : Claims4 f s390224 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1730 98),(R u125 Z3212 125),(R (R u1 Z18 1) u2 2)⟩,⟨Z550,Z2086,Z3879,Z550⟩,⟨(R u82 (R u65 Z864 65) 82),Z2348,(R (R Z4017 u23 23) u27 27),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1322 82),Z2767,Z4122,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1791,Z3684,(R u65 Z129 65)⟩,⟨(R Z616 u68 68),(R u98 Z2158 98),Z3937,(R Z616 u68 68)⟩,⟨Z966,Z2488,(R (R Z4035 u27 27) u32 32),Z966⟩,⟨Z1394,(R (R Z2933 u59 59) u61 61),Z4154,Z1394⟩⟩,⟨⟨Z340,Z1892,Z3760,Z340⟩,⟨(R Z694 u16 16),Z2223,(R Z3962 u15 15),(R Z694 u16 16)⟩,⟨Z1076,Z2630,(R Z4068 u32 32),Z1076⟩,⟨Z1444,Z3015,Z1444,Z1444⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z1984 u7 7) u47 47) u55 55),Z3828,(R u65 Z449 65)⟩,⟨(R (R Z775 u95 95) u111 111),Z2276,(R Z3979 u15 15),(R (R Z775 u95 95) u111 111)⟩,⟨Z1210,Z2697,Z4096,Z1210⟩,⟨(R Z1551 u93 93),(R (R Z3120 u123 123) u128 128),(R Z1551 u93 93),(R Z1551 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1737 98),Z3333,(R u65 Z27 65)⟩,⟨Z556,Z2102,Z3921,Z556⟩,⟨(R u82 Z906 82),Z2359,(R Z4022 u23 23),(R u82 Z906 82)⟩,⟨(R u82 Z1331 82),Z2783,Z4132,(R u82 Z1331 82)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1796,Z3718,(R u8 (R u4 Z158 4) 8)⟩,⟨(R u29 Z628 29),Z2170,Z3942,(R u29 Z628 29)⟩,⟨(R u82 Z998 82),Z2539,(R Z4039 u27 27),(R u82 Z998 82)⟩,⟨Z1423,(R u125 Z2943 125),Z1423,Z1423⟩⟩,⟨⟨Z344,Z1901,Z3784,Z344⟩,⟨Z701,Z2235,(R Z3967 u15 15),Z701⟩,⟨(R u82 Z1109 82),(R (R Z2645 u119 119) u123 123),(R Z4072 u32 32),(R u82 Z1109 82)⟩,⟨(R u31 (R u29 Z1461 29) 31),Z3085,(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩⟩,⟨⟨Z459,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3840,Z459⟩,⟨Z807,(R (R Z2302 u47 47) u61 61),(R Z3983 u27 27),Z807⟩,⟨Z1217,(R (R Z2722 u55 55) u61 61),Z4105,Z1217⟩,⟨Z1649,(R u127 (R u125 Z3153 125) 127),Z1649,Z1649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1746,Z3496,(R u65 Z31 65)⟩,⟨Z568,Z2115,Z3927,Z568⟩,⟨Z917,Z2371,(R Z4026 u23 23),Z917⟩,⟨Z1370,Z2804,Z4137,Z1370⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1839 98),Z3724,(R u65 Z231 65)⟩,⟨Z653,(R (R Z2196 u47 47) u59 59),Z3948,Z653⟩,⟨(R u82 Z1011 82),(R u98 (R u82 Z2586 82) 98),(R Z4043 u27 27),(R u82 Z1011 82)⟩,⟨Z1427,(R Z2962 u123 123),Z1427,Z1427⟩⟩,⟨⟨(R Z349 u72 72),(R u34 Z1922 34),Z3792,(R Z349 u72 72)⟩,⟨Z721,Z2250,(R Z3971 u15 15),Z721⟩,⟨Z1156,Z2656,(R Z4076 u32 32),Z1156⟩,⟨Z1520,(R (R Z3094 u59 59) u64 64),Z1520,Z1520⟩⟩,⟨⟨(R Z509 u66 66),(R u40 (R u8 Z2021 8) 40),Z3861,(R Z509 u66 66)⟩,⟨Z815,(R u125 Z2312 125),Z3992,Z815⟩,⟨(R Z1234 u72 72),Z2736,Z4112,(R Z1234 u72 72)⟩,⟨(R (R Z1656 u95 95) u128 128),(R u125 (R Z3175 u93 93) 125),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1778,Z3633,(R u65 Z125 65)⟩,⟨Z610,(R u98 Z2148 98),Z3931,Z610⟩,⟨Z952,(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z4030 u23 23),Z952⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2907 u119 119) u128 128),Z4142,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),Z1872,Z3738,(R u65 Z238 65)⟩,⟨(R Z668 u93 93),(R (R Z2217 u111 111) u123 123),Z3952,(R Z668 u93 93)⟩,⟨Z1053,(R (R Z2616 u55 55) u59 59),(R Z4049 u27 27),Z1053⟩,⟨Z1432,Z2978,Z1432,Z1432⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1950 98),Z3806,(R u65 Z440 65)⟩,⟨Z755,Z2266,(R Z3975 u15 15),Z755⟩,⟨(R (R Z1177 u95 95) u119 119),Z2690,Z4082,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1541,Z3113,Z1541,Z1541⟩⟩,⟨⟨Z541,Z2065,Z3873,Z541⟩,⟨(R Z829 u72 72),Z2332,Z4004,(R Z829 u72 72)⟩,⟨Z1277,(R Z2749 u119 119),Z4118,Z1277⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z3200 u61 61) u64 64),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1732 98),(R Z3229 u128 128),(R u65 Z24 65)⟩,⟨Z551,Z2088,Z3881,Z551⟩,⟨(R u82 (R u65 Z866 65) 82),Z2356,(R (R Z4019 u23 23) u32 32),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1323 82),Z2768,Z4123,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1792,Z3686,(R u65 Z130 65)⟩,⟨(R Z617 u68 68),(R u98 Z2160 98),Z3938,(R Z617 u68 68)⟩,⟨Z967,Z2499,(R Z4036 u27 27),Z967⟩,⟨Z1410,(R (R Z2934 u59 59) u61 61),Z4162,Z1410⟩⟩,⟨⟨Z341,Z1893,Z3762,Z341⟩,⟨(R (R Z695 u6 6) u16 16),Z2229,(R (R Z3963 u15 15) u23 23),(R (R Z695 u6 6) u16 16)⟩,⟨(R u82 Z1103 82),Z2636,(R Z4069 u32 32),(R u82 Z1103 82)⟩,⟨Z1446,Z3016,Z1446,Z1446⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3830,(R u65 Z450 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2297 u47 47) u61 61),(R Z3980 u15 15),(R (R Z776 u95 95) u111 111)⟩,⟨Z1212,Z2699,Z4102,Z1212⟩,⟨Z1643,(R (R Z3122 u123 123) u128 128),Z1643,Z1643⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1739 98),Z3335,(R u65 Z28 65)⟩,⟨Z557,Z2103,(R Z3922 u23 23),Z557⟩,⟨(R u82 Z907 82),Z2367,(R Z4023 u23 23),(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),Z2794,Z4134,(R u82 Z1332 82)⟩⟩,⟨⟨Z194,Z1798,Z3719,Z194⟩,⟨Z645,(R (R Z2191 u47 47) u59 59),(R Z3943 u23 23),Z645⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2560 18) 34),(R Z4040 u27 27),(R u82 Z1000 82)⟩,⟨Z1424,(R u125 Z2945 125),Z1424,Z1424⟩⟩,⟨⟨Z345,Z1903,Z3786,Z345⟩,⟨Z703,Z2236,(R Z3968 u15 15),Z703⟩,⟨(R u82 Z1113 82),(R (R Z2646 u119 119) u123 123),(R Z4073 u32 32),(R u82 Z1113 82)⟩,⟨Z1500,Z3086,Z1500,Z1500⟩⟩,⟨⟨Z460,(R (R Z2010 u111 111) u119 119),Z3858,Z460⟩,⟨Z809,(R u125 Z2308 125),(R Z3984 u27 27),Z809⟩,⟨Z1223,(R (R Z2726 u55 55) u61 61),Z4107,Z1223⟩,⟨(R Z1653 u95 95),(R u127 (R u125 Z3161 125) 127),(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1763,Z3500,(R u65 Z32 65)⟩,⟨(R Z588 u16 16),Z2116,Z3928,(R Z588 u16 16)⟩,⟨(R (R Z938 u23 23) u27 27),Z2380,(R Z4027 u23 23),(R (R Z938 u23 23) u27 27)⟩,⟨Z1375,Z2859,Z4138,Z1375⟩⟩,⟨⟨(R u65 Z232 65),Z1852,Z3733,(R u65 Z232 65)⟩,⟨Z657,Z2200,Z3949,Z657⟩,⟨(R Z1021 u68 68),(R u98 (R u82 Z2587 82) 98),(R Z4046 u27 27),(R Z1021 u68 68)⟩,⟨Z1428,Z2965,Z1428,Z1428⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1936 98),Z3801,(R u1 Z426 1)⟩,⟨Z722,Z2254,(R Z3972 u15 15),Z722⟩,⟨Z1161,Z2665,(R Z4077 u32 32),Z1161⟩,⟨Z1538,(R (R Z3096 u59 59) u64 64),Z1538,Z1538⟩⟩,⟨⟨(R Z510 u66 66),(R u40 (R u8 Z2026 8) 40),Z3863,(R Z510 u66 66)⟩,⟨Z819,(R u125 Z2321 125),Z3994,Z819⟩,⟨Z1235,(R u125 Z2743 125),Z4113,Z1235⟩,⟨(R (R Z1657 u95 95) u128 128),Z3177,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1779,Z3637,(R u65 Z126 65)⟩,⟨(R Z612 u68 68),(R u98 Z2152 98),Z3934,(R Z612 u68 68)⟩,⟨Z960,(R (R Z2484 u111 111) u128 128),(R Z4031 u23 23),Z960⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4145,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),Z1881,Z3739,(R u65 Z239 65)⟩,⟨(R Z669 u93 93),(R (R Z2219 u111 111) u123 123),Z3957,(R Z669 u93 93)⟩,⟨Z1065,(R (R Z2619 u55 55) u59 59),(R Z4065 u32 32),Z1065⟩,⟨Z1433,Z2992,Z1433,Z1433⟩⟩,⟨⟨(R u65 Z443 65),(R Z1955 u104 104),Z3823,(R u65 Z443 65)⟩,⟨Z761,Z2271,(R Z3976 u15 15),Z761⟩,⟨(R (R Z1179 u95 95) u119 119),Z2691,Z4086,(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1548 u93 93),Z3117,(R Z1548 u93 93),(R Z1548 u93 93)⟩⟩,⟨⟨Z544,Z2067,Z3874,Z544⟩,⟨(R u18 (R u1 Z833 1) 18),Z2333,Z4009,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1286 u93 93),Z2753,Z4119,(R Z1286 u93 93)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z3201 u61 61) u64 64),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1735 98),Z3317,(R u65 Z25 65)⟩,⟨Z554,Z2093,Z3918,Z554⟩,⟨(R u18 (R Z900 u2 2) 18),Z2357,(R Z4020 u23 23),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1325 82),Z2781,Z4124,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z139 u68 68),Z1794,Z3703,(R Z139 u68 68)⟩,⟨Z618,(R u98 Z2161 98),Z3939,Z618⟩,⟨(R u18 (R u4 Z973 4) 18),Z2537,(R Z4037 u27 27),(R u18 (R u4 Z973 4) 18)⟩,⟨Z1414,(R (R Z2935 u59 59) u61 61),Z4163,Z1414⟩⟩,⟨⟨Z342,Z1894,Z3763,Z342⟩,⟨(R (R Z697 u6 6) u16 16),Z2230,(R (R Z3964 u15 15) u27 27),(R (R Z697 u6 6) u16 16)⟩,⟨(R u82 Z1107 82),(R (R Z2641 u119 119) u123 123),(R Z4070 u32 32),(R u82 Z1107 82)⟩,⟨(R u31 (R u29 Z1448 29) 31),Z3017,(R u31 (R u29 Z1448 29) 31),(R u31 (R u29 Z1448 29) 31)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2006 u104 104) u111 111),Z3833,(R u65 Z452 65)⟩,⟨Z804,(R (R Z2299 u47 47) u61 61),(R Z3981 u23 23),Z804⟩,⟨Z1213,Z2700,Z4103,Z1213⟩,⟨Z1644,(R u127 (R u125 Z3151 125) 127),Z1644,Z1644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1742 98),Z3439,(R u65 Z29 65)⟩,⟨Z558,Z2106,(R Z3923 u27 27),Z558⟩,⟨(R u82 Z910 82),Z2369,(R Z4024 u23 23),(R u82 Z910 82)⟩,⟨Z1337,Z2795,Z4135,Z1337⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1827 98),Z3721,(R u65 Z221 65)⟩,⟨Z646,(R (R Z2193 u47 47) u59 59),(R Z3944 u27 27),Z646⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2577 82) 98),(R Z4041 u27 27),(R u82 Z1007 82)⟩,⟨Z1425,Z2948,Z1425,Z1425⟩⟩,⟨⟨Z346,(R u34 Z1911 34),Z3789,Z346⟩,⟨Z716,Z2239,(R Z3969 u15 15),Z716⟩,⟨(R u82 Z1115 82),Z2647,(R Z4074 u32 32),(R u82 Z1115 82)⟩,⟨(R u29 Z1510 29),(R (R Z3092 u59 59) u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨Z472,(R u40 Z2019 40),Z3859,Z472⟩,⟨Z810,Z2309,(R Z3987 u32 32),Z810⟩,⟨Z1226,(R u125 Z2734 125),Z4108,Z1226⟩,⟨(R (R Z1654 u95 95) u128 128),(R u127 (R u125 Z3162 125) 127),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1766,Z3620,(R (R u65 Z34 65) u66 66)⟩,⟨Z597,(R u34 Z2125 34),Z3929,Z597⟩,⟨Z948,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4028 u23 23),Z948⟩,⟨Z1381,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4139,Z1381⟩⟩,⟨⟨(R u65 Z233 65),Z1860,Z3735,(R u65 Z233 65)⟩,⟨Z659,Z2205,Z3950,Z659⟩,⟨Z1023,Z2594,(R Z4047 u27 27),Z1023⟩,⟨Z1429,Z2966,Z1429,Z1429⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1937 98),Z3803,(R u65 Z434 65)⟩,⟨Z751,Z2255,(R Z3973 u15 15),Z751⟩,⟨Z1167,Z2678,(R Z4078 u32 32),Z1167⟩,⟨Z1539,Z3111,Z1539,Z1539⟩⟩,⟨⟨Z512,(R u40 (R u8 Z2031 8) 40),Z3866,Z512⟩,⟨Z822,(R Z2324 u111 111),Z3996,Z822⟩,⟨Z1264,(R u125 Z2744 125),Z4115,Z1264⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3198 u61 61) u64 64),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1789,Z3641,(R u65 Z127 65)⟩,⟨(R Z613 u68 68),(R u98 Z2154 98),Z3935,(R Z613 u68 68)⟩,⟨Z961,(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z4032 u23 23),Z961⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4146,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z244,Z1882,Z3758,Z244⟩,⟨(R Z670 u93 93),(R (R Z2221 u111 111) u123 123),Z3960,(R Z670 u93 93)⟩,⟨(R Z1070 u93 93),(R (R Z2620 u55 55) u59 59),(R Z4066 u32 32),(R Z1070 u93 93)⟩,⟨Z1437,Z2995,Z1437,Z1437⟩⟩,⟨⟨(R u65 Z446 65),Z1958,Z3826,(R u65 Z446 65)⟩,⟨(R (R Z773 u95 95) u111 111),Z2273,(R Z3977 u15 15),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2694,Z4090,(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1549 u93 93),(R (R Z3118 u123 123) u128 128),(R Z1549 u93 93),(R Z1549 u93 93)⟩⟩,⟨⟨Z545,Z2076,Z3875,Z545⟩,⟨(R u82 (R u65 Z859 65) 82),Z2339,Z4010,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1316 82),Z2755,Z4120,(R u82 Z1316 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u125 Z3209 125),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1736 98),Z3328,(R u65 Z26 65)⟩,⟨Z555,Z2094,(R Z3919 u15 15),Z555⟩,⟨(R u82 Z903 82),Z2358,(R Z4021 u23 23),(R u82 Z903 82)⟩,⟨(R u82 Z1329 82),Z2782,Z4129,(R u82 Z1329 82)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1795,Z3716,(R u8 (R u4 Z146 4) 8)⟩,⟨Z625,(R u98 Z2163 98),(R Z3940 u15 15),Z625⟩,⟨(R u82 Z997 82),Z2538,(R Z4038 u27 27),(R u82 Z997 82)⟩,⟨Z1421,(R (R Z2938 u59 59) u61 61),Z4164,Z1421⟩⟩,⟨⟨Z343,Z1899,Z3764,Z343⟩,⟨Z700,Z2233,(R (R Z3966 u15 15) u32 32),Z700⟩,⟨(R u82 Z1108 82),(R (R Z2642 u119 119) u123 123),(R Z4071 u32 32),(R u82 Z1108 82)⟩,⟨(R u31 (R u29 Z1458 29) 31),Z3071,(R u31 (R u29 Z1458 29) 31),(R u31 (R u29 Z1458 29) 31)⟩⟩,⟨⟨Z455,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3835,Z455⟩,⟨Z806,(R (R Z2300 u47 47) u61 61),(R Z3982 u23 23),Z806⟩,⟨Z1215,(R (R Z2721 u55 55) u61 61),Z4104,Z1215⟩,⟨Z1646,(R u127 (R u125 Z3152 125) 127),Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 (R Z1745 u66 66) 98),Z3458,(R u65 Z30 65)⟩,⟨Z560,Z2112,(R Z3925 u32 32),Z560⟩,⟨(R u82 (R Z916 u66 66) 82),Z2370,(R Z4025 u23 23),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1369,Z2802,Z4136,Z1369⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1828 98),Z3722,(R u65 Z225 65)⟩,⟨Z648,(R (R Z2195 u47 47) u59 59),(R Z3946 u32 32),Z648⟩,⟨(R u82 Z1009 82),(R u98 (R u82 Z2583 82) 98),(R Z4042 u27 27),(R u82 Z1009 82)⟩,⟨Z1426,(R u125 Z2957 125),Z1426,Z1426⟩⟩,⟨⟨(R Z348 u72 72),(R u40 (R u34 Z1916 34) 40),Z3791,(R Z348 u72 72)⟩,⟨Z719,Z2242,(R Z3970 u15 15),Z719⟩,⟨(R u82 Z1120 82),Z2652,(R Z4075 u32 32),(R u82 Z1120 82)⟩,⟨Z1519,(R (R Z3093 u59 59) u64 64),Z1519,Z1519⟩⟩,⟨⟨(R Z507 u66 66),(R u40 (R u8 Z2020 8) 40),Z3860,(R Z507 u66 66)⟩,⟨Z813,(R u125 Z2310 125),(R Z3988 u32 32),Z813⟩,⟨(R Z1231 u72 72),(R u125 Z2735 125),Z4110,(R Z1231 u72 72)⟩,⟨(R (R Z1655 u95 95) u128 128),(R u127 (R u125 Z3164 125) 127),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1777,Z3632,(R u1 Z104 1)⟩,⟨Z603,(R u98 Z2145 98),Z3930,Z603⟩,⟨Z950,Z2474,(R Z4029 u23 23),Z950⟩,⟨(R Z1388 u95 95),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4140,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z1866,Z3737,(R u65 Z237 65)⟩,⟨(R Z667 u93 93),Z2211,Z3951,(R Z667 u93 93)⟩,⟨Z1052,(R (R Z2615 u55 55) u59 59),(R Z4048 u27 27),Z1052⟩,⟨Z1430,Z2977,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1948 98),Z3805,(R u65 Z437 65)⟩,⟨Z752,Z2261,(R Z3974 u15 15),Z752⟩,⟨(R Z1176 u95 95),Z2679,Z4080,(R Z1176 u95 95)⟩,⟨Z1540,Z3112,Z1540,Z1540⟩⟩,⟨⟨Z539,Z2064,Z3868,Z539⟩,⟨(R Z825 u72 72),Z2329,Z4000,(R Z825 u72 72)⟩,⟨Z1265,(R u125 Z2746 125),Z4117,Z1265⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z3199 u61 61) u64 64),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1790,Z3682,(R u65 Z128 65)⟩,⟨(R Z615 u68 68),(R u98 Z2157 98),Z3936,(R Z615 u68 68)⟩,⟨Z963,(R (R (R Z2486 u104 104) u111 111) u128 128),(R Z4033 u23 23),Z963⟩,⟨(R (R Z1393 u95 95) u123 123),Z2920,Z4150,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1887,Z3759,(R (R Z299 u66 66) u72 72)⟩,⟨Z671,(R (R Z2222 u111 111) u123 123),(R Z3961 u15 15),Z671⟩,⟨(R Z1074 u93 93),Z2624,(R Z4067 u32 32),(R Z1074 u93 93)⟩,⟨Z1438,Z3004,Z1438,Z1438⟩⟩,⟨⟨(R u65 Z447 65),(R u40 Z1959 40),Z3827,(R u65 Z447 65)⟩,⟨(R (R Z774 u95 95) u111 111),Z2275,(R Z3978 u15 15),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2696,Z4095,(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1550 u93 93),(R (R Z3119 u123 123) u128 128),(R Z1550 u93 93),(R Z1550 u93 93)⟩⟩,⟨⟨Z548,Z2077,Z3876,Z548⟩,⟨(R u82 (R u65 Z862 65) 82),Z2345,Z4016,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1319 82),Z2761,Z4121,(R u82 Z1319 82)⟩,⟨(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u125 Z3210 125),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R u34 (R Z1729 u2 2) 34) u36 36)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
