import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 63225475784723) (lf 6510338135) (lf 131951059927056)) (node (lf 1187857) (lf 4228309039) (lf 68726792478797) (lf 16912449590)) (node (lf 14698373275) (lf 7315497035) (lf 139104597278908) (lf 138554572243056)) (node (lf 15637815465) (lf 14832836821) (lf 3408215) (lf 15637815465))) (node (node (lf 10134610055) (lf 16443187381) (lf 123709823844560) (lf 138548666662936)) (node (lf 1812127763) (lf 1745101) (lf 62129722695761) (lf 119860592590926)) (node (lf 120958896783508) (lf 12322848423588720623630) (lf 3449251) (lf 120958896783508)) (node (lf 129205167055019) (lf 53332287348821) (lf 3342691) (lf 129205167055019))) (node (node (lf 5033287691) (lf 12416524441) (lf 1941733) (lf 15704809578)) (node (lf 954862087250813074) (lf 7047094345) (lf 63228563054643) (lf 933974)) (node (lf 1368227) (lf 62128917192777) (lf 3440943) (lf 1368227)) (node (lf 12684992653) (lf 12765570287955625000986) (lf 3482023) (lf 12684992653))) (node (node (lf 43431850270727) (lf 12685107381) (lf 1080992018976014504) (lf 128654538260526)) (node (lf 828746454143238280) (lf 50033081278475) (lf 16443580633) (lf 138553498501216)) (node (lf 30239724199943) (lf 50033618231379) (lf 3178821) (lf 30239724199943)) (node (lf 11879702701) (lf 123709890978005) (lf 3441023) (lf 11879702701)))) (node (node (node (lf 1204363) (lf 63225878437907) (lf 6376054863) (lf 95667712540696)) (node (lf 97316511015053) (lf 1540280) (lf 110016824881924623227781164) (lf 119859250413626)) (node (lf 14698111115) (lf 14027432139) (lf 778303) (lf 14698111115)) (node (lf 1400875) (lf 48934106587207) (lf 3539287) (lf 1400875))) (node (node (lf 13355901063) (lf 11437260579666835947542) (lf 123709823844560) (lf 1335350)) (node (lf 10134659219) (lf 1630279) (lf 13577380161132188794928) (lf 13825261646)) (node (lf 10335993998) (lf 114363102478534) (lf 3383707) (lf 10335993998)) (node (lf 8633913990596238000266) (lf 12691792317210304249880) (lf 3539303) (lf 8633913990596238000266))) (node (node (lf 11476787339) (lf 11584834534455804051482) (lf 57731273252903) (lf 1335410)) (node (lf 47832447000599) (lf 15638012103) (lf 1666395090623021106) (lf 15369715802)) (node (lf 10773348927599370633250) (lf 123709085573321) (lf 3408183) (lf 10773348927599370633250)) (node (lf 11142112670088899674150) (lf 120410684874907) (lf 3277173) (lf 11142112670088899674150))) (node (node (lf 9961593089371192508422) (lf 12685107381) (lf 1630362445917470762) (lf 12482723894)) (node (lf 972878684850651272) (lf 99740291233316286277107722) (lf 70926889558125) (lf 16108003440)) (node (lf 96218610196615) (lf 50033618214931) (lf 3293509) (lf 96218610196615)) (node (lf 11879702673) (lf 139103053766869) (lf 83572547584016) (lf 11879702673)))) (node (node (node (lf 1543626759) (lf 1482805) (lf 53332287299617) (lf 10201251864)) (node (lf 114910844559501) (lf 581699) (lf 139104127639757) (lf 12483084346)) (node (lf 14832328853) (lf 15906513101) (lf 8657969249) (lf 14832328853)) (node (lf 32438747488267) (lf 52232641470487) (lf 3490139) (lf 32438747488267))) (node (node (lf 84122371432583) (lf 31339772813337) (lf 106994141370980030466244642) (lf 13825761358)) (node (lf 14161207443) (lf 47834057990151) (lf 132507057660081) (lf 138552290541646)) (node (lf 1228942) (lf 113813011087502) (lf 3244321) (lf 1228942)) (node (lf 7315267629) (lf 15101272265) (lf 3457387) (lf 7315267629))) (node (node (lf 13624500363) (lf 103916399583387) (lf 1612345298024710182) (lf 11677491246)) (node (lf 10268893319) (lf 14027399305) (lf 13724936101521842143284) (lf 14630666330)) (node (lf 1482925) (lf 132505178595473) (lf 3522871) (lf 1482925)) (node (lf 97318524510351) (lf 120960977551514) (lf 3187075) (lf 97318524510351))) (node (node (lf 13892722831) (lf 16980091061) (lf 129758144512170) (lf 14630469686)) (node (lf 1269907) (lf 129207314800843) (lf 14020102025498824900700) (lf 15704342630)) (node (lf 7046766631) (lf 14228807826) (lf 3162443) (lf 7046766631)) (node (lf 11879653521) (lf 139103322218709) (lf 102264245534736) (lf 11879653521)))) (node (node (node (lf 4764917767) (lf 7852236853) (lf 106390194929471084095471648) (lf 10201382936)) (node (lf 936845489248256140) (lf 11953940565911115726914) (lf 8855504637150434525356) (lf 138550948364346)) (node (lf 14832607381) (lf 1695823) (lf 3293443) (lf 14832607381)) (node (lf 102816082665643) (lf 12617996333166656897046) (lf 3490145) (lf 102816082665643))) (node (node (lf 900812294652502150) (lf 1515701) (lf 893029) (lf 15033172003)) (node (lf 10268876947) (lf 13423403142) (lf 132506990543024) (lf 1876054)) (node (lf 319523) (lf 62128917192783) (lf 3309861) (lf 319523)) (node (lf 15906218155) (lf 1008925627771322520) (lf 3342701) (lf 15906218155))) (node (node (lf 918828891648401546) (lf 103366643761306) (lf 13282128667113555558440) (lf 123156980039726)) (node (lf 84122774184073) (lf 50033081294923) (lf 2007225) (lf 15033221216)) (node (lf 1368103) (lf 123709085524113) (lf 3473723) (lf 1368103)) (node (lf 96218677297294) (lf 53332555817045) (lf 3416479) (lf 96218677297294))) (node (node (lf 11745222791) (lf 16980091061) (lf 1941613) (lf 835638)) (node (lf 12550627475) (lf 1053955576194228362) (lf 139104664395965) (lf 131957099724906)) (node (lf 12416524455) (lf 7852466261) (lf 3457359) (lf 12416524455)) (node (lf 1466419) (lf 16980386013) (lf 123154966773776) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 6510338127) (lf 9664610320)) (node (lf 26940249612303) (lf 12685090993) (lf 68726792478765) (lf 12482797626)) (node (lf 12550627475) (lf 6241787981) (lf 139104060407996) (lf 16912449650)) (node (lf 12416524425) (lf 16443449557) (lf 3424599) (lf 12416524425))) (node (node (lf 11208351879) (lf 12685058197) (lf 15101296856) (lf 11677319203)) (node (lf 3422740499) (lf 1876173) (lf 62129722695729) (lf 123159127523406)) (node (lf 120958896783500) (lf 12322848423588720590862) (lf 3482023) (lf 120958896783500)) (node (lf 129204361715851) (lf 48934106603545) (lf 3408231) (lf 129204361715851))) (node (node (lf 5033385995) (lf 1531963) (lf 2007269) (lf 16107044899)) (node (lf 1237015) (lf 7047159881) (lf 1666395641519816786) (lf 16912449622)) (node (lf 1400995) (lf 62128917192721) (lf 3457327) (lf 1400995)) (node (lf 15906349229) (lf 12765570287955624935450) (lf 3391859) (lf 15906349229))) (node (node (lf 43433863553039) (lf 12685107373) (lf 1925227) (lf 131953073193006)) (node (lf 972861642219094152) (lf 58829174300683) (lf 16443449529) (lf 1876070)) (node (lf 56628540203047) (lf 63227757764691) (lf 3195205) (lf 56628540203047)) (node (lf 97318524526737) (lf 123709890977997) (lf 3473791) (lf 97318524526737)))) (node (node (node (lf 1335435) (lf 837768498751226002) (lf 1843297) (lf 10200989720)) (node (lf 114908697059469) (lf 1540272) (lf 139104396091627) (lf 123157785346106)) (node (lf 14698373275) (lf 14832738507) (lf 210015311609918) (lf 14698373275)) (node (lf 32438747504683) (lf 48934106587159) (lf 3178841) (lf 32438747504683))) (node (node (lf 13356032135) (lf 11437260579666835849238) (lf 63229100089443) (lf 12482723875)) (node (lf 10403094675) (lf 47834058006599) (lf 13577380161131920359472) (lf 128656685744206)) (node (lf 10335993998) (lf 936862535504150670) (lf 3522823) (lf 10335993998)) (node (lf 4094009387) (lf 15101272277) (lf 3228009) (lf 4094009387))) (node (node (lf 13624270987) (lf 11584834534455803985946) (lf 1612345848116297798) (lf 16912769148)) (node (lf 47832446984211) (lf 13490512009) (lf 2007157) (lf 14630568026)) (node (lf 1417379) (lf 132505178595529) (lf 3424567) (lf 1417379)) (node (lf 11142112670088899674126) (lf 120960977617098) (lf 3309941) (lf 11142112670088899674126))) (node (node (lf 9731956875) (lf 139100906021037) (lf 1630362445917274154) (lf 548918)) (node (lf 1269787) (lf 120410416455883) (lf 68727329366109) (lf 933989)) (node (lf 92370185240710) (lf 63227757748243) (lf 3342661) (lf 92370185240710)) (node (lf 16174686383) (lf 14832853205) (lf 10939924496) (lf 16174686383)))) (node (node (node (lf 2617368583) (lf 7852171315) (lf 106390194929471084095537232) (lf 119856968712216)) (node (lf 114910844559497) (lf 614467) (lf 139104127639725) (lf 128655343566906)) (node (lf 12684845197) (lf 14027432077) (lf 3162371) (lf 12684845197)) (node (lf 58827831894059) (lf 47834326425623) (lf 3318163) (lf 58827831894059))) (node (node (lf 92919001391241) (lf 31339772715033) (lf 15302680738) (lf 704547)) (node (lf 12013756563) (lf 56630687883271) (lf 132506789224625) (lf 14630469718)) (node (lf 10335993998) (lf 1712209) (lf 3178789) (lf 10335993998)) (node (lf 7315365933) (lf 123709622395033) (lf 3178861) (lf 7315365933))) (node (node (lf 9731940491) (lf 846779546229620890) (lf 1908841) (lf 113261375242286)) (node (lf 83573018345606) (lf 15638143177) (lf 16980549845) (lf 138553095848026)) (node (lf 1876141) (lf 132506252353741) (lf 3277113) (lf 1876141)) (node (lf 96768768688294) (lf 990912328639266970) (lf 3219847) (lf 96768768688294))) (node (node (lf 113811198713999) (lf 1548461) (lf 129758144315562) (lf 15033172022)) (node (lf 1269899) (lf 129206509461643) (lf 14020102025498824769596) (lf 16107044966)) (node (lf 7046832169) (lf 1744981) (lf 3244363) (lf 7046832169)) (node (lf 16174686377) (lf 15101305045) (lf 113259361976336) (lf 16174686377)))) (node (node (node (lf 79187223900077411688054791) (lf 12416622771) (lf 106390194929471083827036192) (lf 128653061865496)) (node (lf 936845489248256136) (lf 1679561) (lf 9298226494919463764140) (lf 704579)) (node (lf 14832607373) (lf 44535523139655) (lf 3326211) (lf 14832607373)) (node (lf 96218878664843) (lf 12617996333166656798742) (lf 3514795) (lf 96218878664843))) (node (node (lf 1138699) (lf 12416524441) (lf 958565) (lf 15033720928)) (node (lf 12147925139) (lf 1646665) (lf 132506722107568) (lf 835670)) (node (lf 352291) (lf 53331750412305) (lf 3326245) (lf 352291)) (node (lf 12685025453) (lf 1794139) (lf 3285391) (lf 12685025453))) (node (node (lf 1171471) (lf 102816283967642) (lf 13282160193960214593576) (lf 11677769774)) (node (lf 101715094462613) (lf 58829174317131) (lf 1908953) (lf 128657893703776)) (node (lf 30239724216359) (lf 132506252353681) (lf 3522875) (lf 30239724216359)) (node (lf 1450033) (lf 53332555817037) (lf 3359103) (lf 1450033))) (node (node (lf 13892706439) (lf 16980091053) (lf 68727060930667) (lf 15704342582)) (node (lf 14698111123) (lf 1053962173263995018) (lf 139104127525053) (lf 15704408170)) (node (lf 15637749927) (lf 14564368595) (lf 3490127) (lf 15637749927)) (node (lf 32439284441139) (lf 16980353237) (lf 15369109520) (lf 32439284441139))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 6376087639) (lf 138548129792016)) (node (lf 82209907429036952849072136) (lf 12617973936) (lf 110016382146554406048989228) (lf 113262180548666)) (node (lf 14698111123) (lf 7315529805) (lf 1056863) (lf 14698111123)) (node (lf 15637881001) (lf 14564368533) (lf 3473751) (lf 15637881001))) (node (node (lf 13355835527) (lf 16443220149) (lf 15101296848) (lf 11678277678)) (node (lf 5570256915) (lf 1876181) (lf 13577380161132188991568) (lf 13825253454)) (node (lf 120958896734348) (lf 12322848423038629232654) (lf 3514795) (lf 120958896734348)) (node (lf 6862972516324592599178) (lf 53332287348809) (lf 3424615) (lf 6862972516324592599178))) (node (node (lf 9597722763) (lf 32439015923739) (lf 57731273482311) (lf 16107462768)) (node (lf 30238247673875) (lf 14027399367) (lf 1666395641519816754) (lf 123159932829786)) (node (lf 1466531) (lf 123709085573325) (lf 3506479) (lf 1466531)) (node (lf 8707709976289488486540) (lf 12765570287405265141786) (lf 3424627) (lf 8707709976289488486540))) (node (node (lf 43433863536651) (lf 1548475) (lf 58830516477995) (lf 11677876270)) (node (lf 972878684850667668) (lf 58829979607051) (lf 134155989614776) (lf 15705350250)) (node (lf 56628003266567) (lf 63227623530515) (lf 3227973) (lf 56628003266567)) (node (lf 11879702697) (lf 139103322218715) (lf 3506559) (lf 11879702697)))) (node (node (node (lf 1335443) (lf 102266662445218) (lf 53332555800657) (lf 102264782405656)) (node (lf 97316511015049) (lf 1507504) (lf 132507057873101) (lf 12483076154)) (node (lf 120409073868947) (lf 15906480331) (lf 8658067569) (lf 120409073868947)) (node (lf 58827026571307) (lf 48934106488855) (lf 3359067) (lf 58827026571307))) (node (node (lf 7305658333200028598407) (lf 11437260579116744491030) (lf 106993846205060452603936802) (lf 12483584058)) (node (lf 10403111059) (lf 56630687899719) (lf 132507057856721) (lf 131955220676686)) (node (lf 1261718) (lf 114363102478478) (lf 3211535) (lf 1261718)) (node (lf 7315234859) (lf 123709622493337) (lf 3309929) (lf 7315234859))) (node (node (lf 11476885643) (lf 11584834533905444192282) (lf 1612345848116297766) (lf 11677384750)) (node (lf 47832446984199) (lf 14564335817) (lf 68727329415221) (lf 128657491050586)) (node (lf 1417385) (lf 132506252353743) (lf 3473719) (lf 1417385)) (node (lf 11142112670088899641358) (lf 990912328639266970) (lf 3252619) (lf 11142112670088899641358))) (node (node (lf 9731956871) (lf 16980091067) (lf 1630361895557480490) (lf 13825065014)) (node (lf 50031738707987) (lf 129206509478091) (lf 68727329235005) (lf 1876082)) (node (lf 1384489) (lf 63228026183699) (lf 3162439) (lf 1384489)) (node (lf 11879686289) (lf 139103053766861) (lf 95667175669776) (lf 11879686289)))) (node (node (node (lf 4764852231) (lf 4094107701) (lf 106389051217826615441096736) (lf 123155503644696)) (node (lf 792713258540826760) (lf 680003) (lf 139104396091597) (lf 131953878499386)) (node (lf 14832607387) (lf 15906611405) (lf 3187075) (lf 14832607387)) (node (lf 58827026554891) (lf 52232641372183) (lf 3375457) (lf 58827026554891))) (node (node (lf 110511187435657) (lf 1405154423310975000) (lf 827491) (lf 1335382)) (node (lf 14161240211) (lf 98530627489893313900199942) (lf 132506990739664) (lf 15033172054)) (node (lf 53328528744465) (lf 53331750412365) (lf 3227941) (lf 53328528744465)) (node (lf 11879686315) (lf 15101272217) (lf 3244397) (lf 11879686315))) (node (node (lf 11611021453) (lf 103366643826858) (lf 62129454243913) (lf 11677646894)) (node (lf 31338296188951) (lf 15638012041) (lf 16980549813) (lf 15033213024)) (node (lf 1876149) (lf 123709085556881) (lf 3391803) (lf 1876149)) (node (lf 96768768688270) (lf 120410617757850) (lf 3375485) (lf 96768768688270))) (node (node (lf 11745222795) (lf 16980091053) (lf 1062978719843958954) (lf 827446)) (node (lf 1532059) (lf 129207314768011) (lf 14020102025498287898684) (lf 933990)) (node (lf 7046897705) (lf 7852433491) (lf 3408207) (lf 7046897705)) (node (lf 16174686353) (lf 139103322218701) (lf 9664380944) (lf 16174686353)))) (node (node (node (lf 9597689991) (lf 12685058227) (lf 106390194929469984315408416) (lf 131951596797976)) (node (lf 936845489248239752) (lf 1745097) (lf 9298240007367613317292) (lf 933955)) (node (lf 103364428988556) (lf 44535523106831) (lf 3350935) (lf 103364428988556)) (node (lf 129204361732267) (lf 12617996332616565440534) (lf 3162467) (lf 129204361732267))) (node (node (lf 1812062219) (lf 1515689) (lf 1876195) (lf 835619)) (node (lf 12147957909) (lf 7047028807) (lf 1085497268139327664) (lf 15704342614)) (node (lf 417827) (lf 62127843434513) (lf 3359023) (lf 417827)) (node (lf 11879686285) (lf 50033349713947) (lf 3375473) (lf 11879686285))) (node (node (lf 25839664226315) (lf 1548349) (lf 16175145161) (lf 15369355310)) (node (lf 119307280507029) (lf 58829979623499) (lf 1908921) (lf 131956428636256)) (node (lf 56628003282983) (lf 8855378520966094717072) (lf 3350935) (lf 56628003282983)) (node (lf 62125695688749) (lf 68725987057755) (lf 3383707) (lf 62125695688749))) (node (node (lf 13892968591) (lf 4228341815) (lf 62129722712141) (lf 16107044918)) (node (lf 12550627467) (lf 1679437) (lf 139104597410012) (lf 138554169589866)) (node (lf 12416589993) (lf 14832804051) (lf 3162451) (lf 12416589993)) (node (lf 63225610018867) (lf 16980353229) (lf 9664512016) (lf 63225610018867))))) (node (node (node (node (lf 1335431) (lf 63225610002451) (lf 6376087631) (lf 10939990040)) (node (lf 79724190736521) (lf 12617973936) (lf 110016824868412175078228012) (lf 12482953274)) (node (lf 12550627467) (lf 7315628109) (lf 1056831) (lf 12550627467)) (node (lf 15637749897) (lf 16443482325) (lf 3490135) (lf 15637749897))) (node (node (lf 11208417415) (lf 11437260579666835947558) (lf 15101264080) (lf 442403)) (node (lf 5570453523) (lf 125358554317000) (lf 13577380161132188991536) (lf 15369617486)) (node (lf 10403111055) (lf 114912858300559) (lf 3547567) (lf 10403111055)) (node (lf 8633859947400709554314) (lf 53332287348761) (lf 3457383) (lf 8633859947400709554314))) (node (node (lf 10403045515) (lf 11584834534455804051498) (lf 57731273482279) (lf 933923)) (node (lf 47830433718291) (lf 14564270279) (lf 1666395641519685682) (lf 14630559834)) (node (lf 1859747) (lf 132505178595533) (lf 3522863) (lf 1859747)) (node (lf 1433647) (lf 121510733373595) (lf 3506547) (lf 1433647))) (node (node (lf 43433863536647) (lf 16980091067) (lf 1630362445917470794) (lf 138550143057966)) (node (lf 972878684850667656) (lf 99739700883462732043010058) (lf 2072701) (lf 16107044965)) (node (lf 56628540137479) (lf 63228026216531) (lf 3260741) (lf 56628540137479)) (node (lf 132503030849705) (lf 15101305051) (lf 3539327) (lf 132503030849705)))) (node (node (node (lf 89070240874630) (lf 98968060313746) (lf 53332555800609) (lf 113259898847256)) (node (lf 114908697059465) (lf 12617973936) (lf 132507057873069) (lf 15369453626)) (node (lf 12684845205) (lf 14832771277) (lf 8658067553) (lf 12684845205)) (node (lf 58827831877675) (lf 52232641470535) (lf 3391835) (lf 58827831877675))) (node (node (lf 13745036271623) (lf 1515577) (lf 106994141352965631956762658) (lf 13825064995)) (node (lf 12013723795) (lf 56630687948871) (lf 132507057856689) (lf 13825359950)) (node (lf 1261710) (lf 114363102445710) (lf 3490065) (lf 1261710)) (node (lf 4094042157) (lf 14564368537) (lf 3391851) (lf 4094042157))) (node (node (lf 13624369291) (lf 103916399648939) (lf 1612345848116068390) (lf 102266258800686)) (node (lf 10268893331) (lf 15638077641) (lf 13724904574675183108148) (lf 131956025983066)) (node (lf 1876137) (lf 123709085573265) (lf 3506487) (lf 1876137)) (node (lf 11142112669538808283150) (lf 120960977617050) (lf 3449251) (lf 11142112669538808283150))) (node (node (lf 11745239183) (lf 1548469) (lf 129758144512202) (lf 704566)) (node (lf 50031738707979) (lf 129207314784459) (lf 68726792364093) (lf 16913309820)) (node (lf 3825541159) (lf 102157552558725185994768402) (lf 3211591) (lf 3825541159)) (node (lf 16174686381) (lf 16980353243) (lf 9664118800) (lf 16174686381)))) (node (node (node (lf 2617434119) (lf 7852204085) (lf 106390194929471084095537184) (lf 15369175064)) (node (lf 936828446616682632) (lf 811075) (lf 139104396091565) (lf 12483182650)) (node (lf 12684796045) (lf 14832738445) (lf 3195139) (lf 12684796045)) (node (lf 58827831861259) (lf 12617996333166656897094) (lf 3408225) (lf 58827831861259))) (node (node (lf 900812294115631238) (lf 12416622745) (lf 860261) (lf 14631067738)) (node (lf 14161436819) (lf 113812943986823) (lf 132506990739632) (lf 827478)) (node (lf 158336117121040) (lf 53331750412361) (lf 3260709) (lf 158336117121040)) (node (lf 12684992683) (lf 14564270233) (lf 3309933) (lf 12684992683))) (node (node (lf 13758734477) (lf 103366643826842) (lf 62129454243881) (lf 119858445107246)) (node (lf 31337759301641) (lf 1663051) (lf 1135041811574325428) (lf 15369764960)) (node (lf 1026919682631073954) (lf 132506252353737) (lf 3440955) (lf 1026919682631073954)) (node (lf 96768768655502) (lf 1810525) (lf 3391869) (lf 96768768655502))) (node (node (lf 13892706443) (lf 2072765) (lf 129207784521898) (lf 1876022)) (node (lf 1794203) (lf 981897982156300426) (lf 139104664527037) (lf 16912449638)) (node (lf 11879653543) (lf 6241853525) (lf 3440975) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 15101305037) (lf 119856431841296) (lf 8855234388183685070992)))) (node (node (node (lf 10134560903) (lf 12685090997) (lf 123709890961617) (lf 10201481240)) (node (lf 1204243) (lf 1876169) (lf 1974385) (lf 13825130574)) (node (lf 120956615032972) (lf 12322848423588720623686) (lf 3416479) (lf 120956615032972)) (node (lf 129205167038635) (lf 1777753) (lf 3309923) (lf 129205167038635))) (node (node (lf 2885804043) (lf 1515673) (lf 1908965) (lf 1335398)) (node (lf 14295441557) (lf 5973352521) (lf 64329148555347) (lf 16107044950)) (node (lf 811043) (lf 62128917192781) (lf 3408175) (lf 811043)) (node (lf 15906250925) (lf 12765570287955625001034) (lf 3457393) (lf 15906250925))) (node (node (lf 25839664226311) (lf 68723570860085) (lf 16175145129) (lf 11677777966)) (node (lf 119307280507017) (lf 58829979639883) (lf 1777849) (lf 15033319520)) (node (lf 56628540153895) (lf 1728595) (lf 3547567) (lf 56628540153895)) (node (lf 62125695688721) (lf 68725987057749) (lf 3408255) (lf 62125695688721))) (node (node (lf 7600842263877932630150) (lf 4228341807) (lf 62129722712109) (lf 933942)) (node (lf 14698111115) (lf 6241755211) (lf 139104597409980) (lf 16107061360)) (node (lf 11879653513) (lf 16443416787) (lf 3359063) (lf 11879653513)) (node (lf 63225878454323) (lf 6510338139) (lf 128652524994576) (lf 63225878454323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c162fc81df0cb1 0xc7a383c439090d 0xa9a384c3390806 0x173c2a0470b859a) (w 0x142a387c5a50e1b 0x1652388c5290bb6 0x17742ed47138bba 0x106c38ac50b0b2a)) (q (w 0x1c6629185a68e2f 0xbc41e5471b88a2 0x1c7e184870a8e3b 0x1c862ed85dd0b79) (w 0xb619382d10059 0x121c2b285cd0b69 0x166c29744878532 0x1c8e0b181c88a5f))) (q (q (w 0xcc2392c5e50a15 0x2b409747278552 0x34409847298262 0xffc20086b28e57) (w 0x1ad420286c48e5b 0x64c0e5472d8e5a 0x82e10d820a8e5f 0x1c7a398c48b0969)) (q (w 0xf3c211842506f6 0x8dc0ab473387a2 0x1cde1a684268e6b 0x3a39cc07d025d) (w 0x1f4336473b8c6a 0x166c2cc473d8c9a 0x15e62e085788b33 0x15ea39fc357084d)))) (q (q (q (w 0x1d062a2857b8b36 0x3a3a1c5210a95 0x3a07dc0fb01fe 0x163207cc0f901fa) (w 0x17642aa40fd8bba 0x18de31b800e8b1b 0x3a3a2c63b001d 0x1d2607987478c5a)) (q (w 0x14ec14c851d0ad5 0xfc41a482a68e97 0x1d36211842707ea 0x10922f0c5e10a15) (w 0xfc4153474f868a 0x6fc14543f587ea 0x1d4e13a85030ea3 0x1a8239ac23b0e69))) (q (q (w 0x1aca3aac65700fa 0x1a823abc4070812 0x150a3acc63700ee 0x1dc351475b8a46) (w 0x1dc007475d8e8a 0x1d7420086350d3e 0x100c20486b48ebb 0x33c3aec75d0ebf)) (q (w 0x19623b0c12f025a 0x8aa3b1c6a300fa 0x1f432a4765845e 0x1d8e3b184010d3e) (w 0x19c23b3c345054d 0x1b223b4c66f080a 0x153a3b5c6b9080a 0x110c27e45258a4a))))) (q (q (q (q (w 0x173c2c1476d8882 0x15fe2ee857e8b07 0x178a2eec629001d 0x150e28585430b82) (w 0x149c2a34629839a 0x1dbe2c185768a8f 0xa2a0cdc19b03a9 0x1dce13a877183c2)) (q (w 0x16521f6c3ed054d 0x1dde1cd87758afe 0x4ba2ebc5d90bad 0x7840ab477980ee) (w 0xa040f0864e8ef7 0x18b434786690e6a 0x1ae431a81568c5b 0x1df62b082988e6b))) (q (q (w 0x1dfe220844309fd 0x192e377864b02ad 0x14ea377c2750515 0x4ba28ec1490a3a) (w 0x33c096453b80ea 0x1dee0f2877a8f03 0x1e0e34584010d0d 0x4b23c2c58d0a91)) (q (w 0x100420c4787820a 0x163e2ec858e8f13 0x19640ab877b0ddd 0x1bbe31d86d70dc2) (w 0x152a3bdc7190b09 0x1c360e6854b8e1a 0x3a3c5c1ef0515 0x18c4007478d8c4a)))) (q (q (q (w 0x1e3e21586da8c63 0x12ea2f2c59b0bc9 0x16fa3c8c2cd05a6 0x70c23945bf8a46) (w 0xc4424e4793836e 0x3dc09747958882 0x83a3ccc72d0f2f 0x1e6e12a82590166)) (q (w 0xbea2e2c5cf0b89 0xc4424d479d8612 0x53c0c284bb096e 0xf5418582f88f3f) (w 0x58c36547a1879e 0x17642a447a38ce2 0x3c409647a58b86 0x1ea6220849a8f4f))) (q (q (w 0x1eae25d84b7068e 0x1eb610d821f04ad 0x1ebe0e7854b044d 0x1e6c12b818903f2) (w 0x73a3cdc50904c6 0x64c3d747b18a96 0x1e6c3c187af840a 0x41411c823d02ae)) (q (w 0x58c03b807b001e 0x18d435e869f0cde 0x142435d86c10d72 0x1d8c02d872d045e) (w 0x14243d747838ebe 0x13241c784508f37 0x147c29185c30b4e 0x89c1c7c5490a9a)))))) (q (q (q (q (q (w 0x6dc0d347af8a12 0x7e412dc25704b6 0x4143cd868b0f5e 0x58c03b807b0e8a) (w 0x1b6436f86a30856 0x100431d86db0ce6 0x16c3b181c70f06 0x8bc3af872d0f32)) (q (w 0x42c03b825a8f07 0x18ec204872d0d46 0x1ec07c825a8c77 0x174428940f980ee) (w 0x524000853304b7 0x6360c681950f37 0x170a0cac1db0519 0x18ec34547af8bb2))) (q (q (w 0x3e231dc1f9040a 0x18d434f868700fa 0x81407cc4010806 0x1ed6061812c8f67) (w 0x8b23dbc193039d 0x1e9628484c50f4a 0x1d8c0e3863b0d69 0x18ee36f86730ebe)) (q (w 0x11442e185d90b45 0xe461c883950992 0xe3e1c8838f0459 0x10ac31d867302c6) (w 0x1d8c35a86db0a12 0xe4636c86df0ebe 0x1e921cac0210259 0x1cec06180af0f66)))) (q (q (q (w 0x100c34f807700f6 0x1cec082812d0802 0x1d8c03d807702c6 0x10ac201872d0d3e) (w 0x168e1c884010d76 0x12ec0f7849b0969 0xd0c19486bf05d6 0x13941cf841d0666)) (q (w 0x114422682a908a6 0x14a429085950b4a 0x1aec282853d0a82 0x1004201869f0d72) (w 0x55c22f87aa883b 0x3e4343821d04c6 0x77c0c982870d7e 0x14240e681cf03b6))) (q (q (w 0x18d435c805b0f06 0x1a7c03885f50ec6 0x3e61c884010806 0x16bc1e882d708cd) (w 0x107428f83d709d6 0x184409a80f90a7e 0x1b0c26587830ec2 0x1cec08280710bea)) (q (w 0x100c34f807700f6 0x58c39683910802 0x168c35d87630856 0xe4420184010d7a) (w 0x19bc1c884010d82 0x207cc3910802 0xae21c8c5150a26 0xa4197441d858a))))) (q (q (q (q (w 0x141608287448937 0x3e639680f90f2d 0x1076198841d0659 0x14fa289c1b50351) (w 0x14862aa85158bb2 0x144e0ec851303ad 0x14a60a0814303b1 0x42c1e745138a26)) (q (w 0x168e12e82888a7b 0x1d8628482050499 0x156a3c1c163039d 0x3dc39645278a4e) (w 0x1e960b186ba8ab7 0x100c2848763039e 0x147c29f81890802 0x15563cc805b0aaa))) (q (q (w 0x4b43d5c0b106e1 0x1ece1ea83d106fa 0x3ac396869f05e2 0x100c07c85550ec2) (w 0x4b22aac1890802 0x42c3d947618162 0x1cb434f868705e2 0x1ece200840301f2)) (q (w 0x1eca3dcc0c30265 0x1b04200866f0aaa 0x10cc23b45558802 0x58c22847b385e2) (w 0x18d43d9869e8f77 0x100420180f90d72 0x10f421945558aaa 0x1ec09847b3828e)))) (q (q (q (w 0x15562aa872c8f7b 0x11da291c5230a99 0x11c23dfc04d009e 0xbc419847c188f2) (w 0x12402584768f87 0x1f1e3b083d48f8b 0x1a8c03d82f10eba 0x1cb42aa80f90ebe)) (q (w 0x1eac09947c98ab6 0xf541e8837d0f92 0x1a8a099c72d0ab6 0x1cb409982f10ebe) (w 0x1a7a07cc0f90aaa 0xbc4099c6a30802 0x11c22aac75f0e5a 0x132c27e455b8916))) (q (q (w 0x132c12e85008f57 0x1e163c282268f93 0x13923e5c48b09f9 0x81426447cd85aa) (w 0x134024812e8f9f 0xfa61f483ec8fa3 0x1e0a099c75f0265 0x10043a243ed8a12)) (q (w 0x4ca3c1c0290e76 0x42408287830662 0x1cb42aa812f0262 0x1d7408287c68f07) (w 0x1cb42aa813300f6 0x14542e145558f06 0x130c23c87aa8a2b 0x16c62e085b08b87))))))) (q (q (q (q (q (q (w 0x6ec0ea45c18ab2 0x5dc0ea475d836e 0x5dc013816a8f07 0x7620bbc1d503b2) (w 0x169a3d5c513009a 0x81412445238a46 0x1f1e0c9846a8b4f 0x15242ecc5d90b5d)) (q (w 0x1f5601381308fa7 0x2523ebc37f06e1 0x12c424c47d983e2 0x1aec21586c08fb7) (w 0x1f7e29382468fbb 0x41407c83ef07a1 0x18d403d800f0e5a 0x1f863cc813300ee))) (q (q (w 0x64c343826d04b1 0x1d7c3b180f90312 0x3c08285550d7a 0x4cc03b863500f6) (w 0x1af207cc72d0f32 0x19ba099c5550fba 0x16bc28f853f07da 0xb5c07c813308da)) (q (w 0x1af402d86bb0fc2 0x1e643af87630aaa 0x4ce2e8857c81f3 0x18ec36f842b071d) (w 0x1e643b1850902c6 0x3e420086db0812 0x17442b8438f8aaa 0x10041c786728a3f)))) (q (q (q (w 0x3e420086d901f2 0x1ec03e878c81f3 0x194c03c8630871f 0x11c3aa8105071e) (w 0x1caa2aac131025a 0x76c254457180f6 0x16be23d84f48afb 0x169231ac47b0951)) (q (w 0xf8c15345a58b9e 0x18ee03e832c8b9f 0xa9a2a5c54b0391 0xf842e7472d8762) (w 0x170e2e184668b9f 0x1d9a291c5230455 0x3dc096475f8692 0x1e540e187508ec7))) (q (q (w 0x1d9e03e83308ea3 0x1cea3cac34d0651 0x3a3ccc637080a 0x87c14546078c0e) (w 0x96c2b047dd851a 0x109212dc2990002 0x80c3cd456187ee 0x3cc09747e183f6)) (q (w 0x1f961ab82a68fc7 0x108a3f3c06b025d 0x1a7a3f4c427061e 0x1fae3ab86a1080a) (w 0x108c3f6c3f30ebd 0x2b409847ef884e 0x1ae420486a68fe3 0x1d2e3a581488fe7))))) (q (q (q (q (w 0x1fd614681bb0511 0x108a3fbc3e70e65 0x13f23fcc425059a 0x3dc39947fb8706) (w 0x1fd40c081f68e67 0x1a1c20286888ffb 0x20061a1841a8fff 0x105a401c3550849)) (q (w 0x163c2ef48058e2a 0x202628583bf100f 0x202e1ff850f07ba 0x203616c82e104b5) (w 0xf3c1e5804f05f1 0x11b412284c8901f 0x204e0f984b69023 0x106a40ac47b08cd))) (q (q (w 0x96a3bac39b0eea 0xa9a40bc36906c2 0x1cb240cc3b3075a 0xd4c3f2472d8756) (w 0x26400e803886a7 0x7f43a54039813a 0xf741e1409986c6 0x1e0e3c181d88e97)) (q (w 0x13e02780470659 0x4a23f2c0710261 0x14942c3481b80d6 0x5fc14645258452) (w 0xce4252481d806e 0x20860f8828c903f 0x161a411c2770511 0x142a2f2c50b0bca)))) (q (q (q (w 0x9b433345df8bbe 0xf74402482587ba 0x20a61328288904f 0x10822b5c56b0531) (w 0x1c4c20944218666 0x166c2c345db8bb6 0x1c4e29385e68b0f 0x108a415c50b049a)) (q (w 0x189407d482d87e6 0x1896025812e81f7 0x20be0ed822f0519 0x179c2a8c55f0aa1) (w 0xca2418c50b0452 0xa2a012c32d004a 0x614146483384ba 0x3d412c48358976))) (q (q (w 0x20e62a8822c906f 0x20ee19480250571 0xa32390c7210a15 0x159414c483d8962) (w 0xe9c11f86088acb 0x21061328258907f 0x16c421c0c30261 0x1d7c176883a908b)) (q (w 0xf8c1e54847854e 0x15a414c484985de 0x212e0d884868ad3 0x112c228817108b5) (w 0x176e2ed850a909b 0x1642427c2770a05 0x1c4c28545918b36 0x1c4e139828a8b37)))))) (q (q (q (q (q (w 0x11c4237805105ed 0x214e059812c90a3 0xf022cdc59b0491 0x178c285485581d6) (w 0x142c40383c08bc7 0x215e132828a900f 0x3d442cc26504ad 0x2176157831e90b7)) (q (w 0x4c2384c2af0e11 0x135a42fc12d008e 0x51410744d78886 0x6960a181a4841f) (w 0x69a0d4c1430351 0x5040b541a78286 0x8360a2820c82d7 0x118224cc4410931))) (q (q (w 0x110424e4461887e 0x82e0a2820a893b 0x10ca1c7c077071d 0xa4c1744433828e) (w 0xb9e14982e685d3 0x116a22cc43708b1 0x10ec268445b886e 0x133e21d84ce89a3)) (q (w 0x1212244c4390911 0xa541b744858872 0xad614882b486df 0x10b2217c13f085d) (w 0x4fc218442d827e 0x1f6e22087da8863 0xb23a5c3ff0e95 0x14a40bb402d856e)))) (q (q (q (w 0x14a6288880082ef 0x1dd209dc13b0319 0xa4c406418d8802 0x20061ff88268eeb) (w 0x262406c295102d 0x14640004099852a 0x146e28d80008a33 0x6a000c5170001)) (q (w 0x14cc0a4401b8a56 0x14ae29a81488a2f 0x522299c5370291 0x158c14c41498a72) (w 0xa662b382988a6b 0x6a285c5e70a15 0x17442ce401b8abe 0x14e62e8856c8a6f))) (q (q (w 0x14d2000c5d30001 0x17342d545358ba6 0x14ae2e6852a8abf 0x14ca2b1c5cd0ac9) (w 0x16ec14c45338b76 0x14662c985188533 0x146a2b2c5930ad1 0x504007451b8aba)) (q (w 0x51e0a3800e8283 0x3a0a1c143001d 0x52c0074145828a 0x157631f800e8297) (w 0x3a2b3c649001d 0x190400745698c8a 0x3e2f5800e8adb 0x55a003c00702ad))))) (q (q (q (q (w 0x340ab400b8016 0x55e14b842e801b 0x10c2216c2970859 0x10d40ab442f852e) (w 0x10b621a842c82af 0x1f6a217c435085d 0x143c40044318622 0x26609e80988b27)) (q (w 0x21722cec2a90651 0x163c2ba45ab85be 0x2c00381448aeb 0x69e02681a68b77) (w 0x20ea2e6c7210951 0xfcc15345d185d6 0x14022f3c65d0ba7 0x3ac09745eb84ee))) (q (q (w 0xbea320c05b0c7f 0xbee19783290096 0x12d425d81bf0f51 0x20542d885e28c8b) (w 0x1262324c6610cc6 0x47a3edc5010386 0x2006079812f008a 0x48c05482230181)) (q (w 0x200a40bc12d023e 0x1c3c6480387ee 0x7bc413c00b001a 0xa24145823b046e) (w 0x3ac3dc485d8cba 0x213e188884e8f73 0x10922e6c47b0b99 0x76c419486187c6)))) (q (q (q (w 0x218e061839c9067 0x197411c823d104d 0x179e2f3842290cb 0x12722bec4790af9) (w 0x11bc23b88678372 0x21ae117828690d3 0x502436c0c90731 0xaac3ba486f8046)) (q (w 0x130a439c2b110e3 0x15942d648758996 0x21e6245885090ef 0xe5c23385b10b09) (w 0xd9c16f82af0856 0x21f6036813090f7 0x35c14681db0109 0x943c64085845e))) (q (q (w 0x7da06bc3c9009e 0xf2614682890376 0xa2a43fc0eb0f69 0x1292440c1ef04c6) (w 0xeac2f347218e42 0x13f22f3c65d054e 0x13f23edc4d30fb6 0xbc4434488389a6)) (q (w 0x221624784b690d3 0xa2a443c2250a05 0x2ac060488983b6 0x2022055c1250246) (w 0xf5c2f5480985be 0x2236185846e9117 0x140a413c65d104d 0x104a412c3d7104a)))))))) (q (q (q (q (q (q (q (w 0x16641cb83bf0636 0x177c39285830b1e 0xce42ed431b8bc2 0xc6e1b3831a8bb7) (w 0xff61fd83fd054d 0x1fea28ec51d0b71 0x20441e245b98702 0x204613b828a8ff7)) (q (w 0x6cc242488f83b6 0xa2a242c4f109e6 0x17b413b84f183ea 0xb3c25b4891826a) (w 0x7d425d48938972 0x225e13b828e912b 0xc7a2d1c22f0b45 0x146a181c30305fe))) (q (q (w 0xc8c18f80410022 0x3fc17a83d09133 0x225e0ed88969137 0xdba44ec22f1045) (w 0x29e26284c3014e 0xa321b7c59f0859 0x104174489f83ea 0x212a174c323063e)) (q (w 0x129625284ab060e 0x212e18382ff08cd 0x12122afc55f0b69 0x1e32242c5650b6e) (w 0x18941e845b78042 0xb3416987308c4b 0xf4405a83709143 0xf8c17788491147)))) (q (q (q (w 0xd4c21242ef8542 0x229615783969093 0x69a453c2af0735 0x3a20d3c257036a) (w 0xf42454c2890232 0x2405a88ab85f2 0x229a456c80f06e2 0xfe43fc48a78186)) (q (w 0x1e262cc8788915f 0xf3c096835f10c5 0xabc2f0858301ee 0x1b407d48638cbe) (w 0xe74061812d0262 0x17b42d6884d097e 0xcd419d8565090a 0x16641d083a50832))) (q (q (w 0x20142c185a50bae 0xabc2f085df0e4a 0x194432d849f0cbe 0x1e24392448588c6) (w 0x121624286630672 0x30c19184110735 0x3dc097812d00b6 0x17842f185830af2)) (q (w 0xf5c242865f055e 0x219a242c6650cce 0x12fe2378477062a 0x121632c848510c5) (w 0x195238ac7150831 0x147c3be4485890a 0x219441142e985d2 0x8fc454451f8ea6))))) (q (q (q (q (w 0x12141f7851e8f13 0x13ac23344858cae 0xf441af82d70986 0x1952275c0f7079e) (w 0x16b4426851f855e 0x194432d83df0aca 0xf7e19a8339066e 0x33c32a83a70c11)) (q (w 0x4bc010806b0f1a 0x199c1ef8805025a 0xcec2f685e10b4a 0x2c402585b687bf) (w 0x1d8c1e783d1025e 0x16c19145b781ee 0x219e02d812e90c7 0x170a2dbc5b70cad))) (q (q (w 0xf3c1e8835f05ae 0x106407b83de8b87 0x4b21efc7250b32 0x104407b8655114e) (w 0x4bc15788628823 0xf7c20880f70caa 0x17842f185830af2 0xf5c330865f0856)) (q (w 0x199424285b707de 0xa321efc6570cb2 0xc3c3854411847e 0x123425a44858702) (w 0x1c2e0be88268b6f 0x140a431c8a30795 0xa223c9c4930f26 0x2cc10748a3847e)))) (q (q (q (w 0xf7a453c25504b2 0xf7c32b83e70846 0x22ce1f284229163 0xeac431871f0849) (w 0x195c32e872d07c6 0xe721efc3df1162 0x197c15787b58f6a 0x161c2c883c101d6)) (q (w 0xf7c1ee83670e4a 0x195432c86670cca 0x22d611284d69163 0x22de249827b0a05) (w 0x15ac44c80cb0c99 0xe5c1ce840d074a 0x194432d8367055e 0x19541ec83db0c46))) (q (q (w 0x1c942c3857b0cb2 0x22e632f866507be 0x113c33184530e61 0x226400b83330672) (w 0x28416c856b0eea 0xefc1ce83a50742 0xd9c157831b0782 0x15ec31186510cb6)) (q (w 0x169439285910b0e 0x5e33283df0bc2 0x1952050c4d5104d 0x22c432f88b9002e) (w 0xa842f340178cb2 0xf5c42a431b853a 0xe740618423025a 0xabc39285870b22)))))) (q (q (q (q (q (w 0x19941ef83670cbe 0x195200bc655002e 0x202640485e786ce 0xf7c1ee86610cca) (w 0x215600b86590cce 0x9e613c827b104d 0x1fec0cb836d0a35 0xf64412856b0c9e)) (q (w 0x188c328865b07b6 0xdb6233847908da 0x209432785e70ff5 0x197c215846708f2) (w 0x177c2c885c50bb2 0xb7c33287250bc2 0x19641ef80170cc2 0x1984332880910aa))) (q (q (w 0x12d22f3c3df002e 0x11e428f844b08a6 0x16942ec835308ce 0x10ac2f085df0c92) (w 0x199432e86670cbe 0xf7c00b866105be 0x12222f3c5e70636 0x12840d6884d0abe)) (q (w 0x119c23682c1060a 0x16942ec831f0896 0x1c942f085df0af6 0x139c32f842b0a3e) (w 0x5c33082df0bce 0x5e33283df0cb6 0xf5c160c2790a01 0x157e1eb88b68a3f)))) (q (q (q (w 0x22922f3c05b0f71 0x161c32a87b986ce 0xf7c1cf865f0e4a 0x16da00bc0170cca) (w 0x17943dc43df86a6 0x124c13d84fe8b6f 0x179618782a684f7 0x1c2a147c1db051d)) (q (w 0x1c2e25a84bb091e 0x145a3dcc0fb07a9 0xb5c2ce45378a6e 0x16761b3880b072e) (w 0x3ac3fdc071025d 0xe6443f83c09013 0xd9c39285870b22 0x1672452c65510ab))) (q (q (w 0x16542c384130666 0x1fea2cec7110e4a 0x4d42f688b181ee 0x5c2ce8652916f) (w 0xa9a2cec655073e 0xccc1db83af0ba2 0x165445b84130c12 0x194c32e8711100a)) (q (w 0x20ea2e8c39f002e 0x195a45cc329058e 0x1964333859d0ba2 0x2294332459d8cca) (w 0xbac43145d1873e 0xebc1f482a7114b 0x22dc40243af876e 0x18241cf80170ca6))))) (q (q (q (q (w 0x19742e88657075e 0x167432c80170ca6 0x16761af87b8875f 0x18222e8c1b90349) (w 0xaa43da47b98822 0x13423dac0eb0652 0x84e26184c90426 0x1c72268c4d3054d)) (q (w 0x21b21bfc38706fe 0x1f6c153486d874e 0xfa444182a68fb7 0x22ee13c84fe9107) (w 0xf0241fc83f1009 0x163c1df82d70f6a 0x194c2f085df0b06 0x13923dac367002e))) (q (q (w 0x1ed432a48bd8996 0x11bc2be828c8f6b 0xefc30482d7047e 0x21542c785bf074e) (w 0xd9c33185df0bc6 0x97427a86668afb 0x11bc42e84790916 0x21b41df860905ae)) (q (w 0x165c2bf80fd0bae 0x3a207ec4190b2a 0x2fc2b8823f103a 0x10cc07e81350c12) (w 0x17b432a864d0cba 0xd441a3834b054e 0x194c3da83330afa 0xd9c32e8433002e)))) (q (q (q (w 0x3341ce40fd8caa 0xb943be83910566 0x13241df820705ba 0x17142c783a50742) (w 0x17842ef88550b06 0xd9c07e86610856 0x197c31186510cb6 0x139207ec6550c9a)) (q (w 0x21a4134870b09ae 0xf5405b825709f6 0x1e3443181a5021a 0xa6c14e82c90092) (w 0x20ec194832d004a 0xbc423b846f0372 0x76c1d387b8816f 0x16fc2ca84a90826))) (q (q (w 0xccc32a85e30e22 0xbc423784790cc6 0x197421980170ca6 0xdfc43284e4821b) (w 0x4341a584ad054e 0x11dc0dc80b70622 0x5c32982f108de 0x3f432b865d0866)) (q (w 0x2de32c8665075e 0x20fc2ce887509c9 0x194c01285e10b8a 0x1e243044025802e) (w 0xb2c4318025116e 0x20ec194829d0592 0x195433280170ca6 0xe242e48212804b))))))) (q (q (q (q (q (q (w 0x12841d0844b0532 0x208a086c419082e 0xa663048269847e 0x220c15d810d116e) (w 0x119c333847908fa 0x9416b82eb0c92 0x194c328865b0cba 0x16942158655002e)) (q (w 0x177c2ec85e10b8a 0x198432f87110b2a 0x1912012c6630cca 0xa7422e886307de) (w 0x1312086c83b0536 0x15940a484cd03fa 0xab41b986670902 0x112c153888302be))) (q (q (w 0x12d4229845d089a 0x119c2368479035a 0x9408682d705d6 0x188c328865b0cba) (w 0x10ac32a80170ca6 0x17642f085c50b4a 0x1994330865f0bbe 0x436067838e804b)) (q (w 0xe9c30485550f2e 0x165401283330826 0x3f432b80b70e22 0x194c1d7864d0caa) (w 0x963328659002e 0xf4405bc0b501ad 0x1c9a06bc2f10e3a 0xd7c05a8397071e)))) (q (q (q (w 0x3f6178871d07a2 0x952164c5350add 0x172c26742cb84ce 0x1c419742dd8aca) (w 0xcb21bfc2a906a3 0xc3425a43af85e6 0x22842dc82a6882f 0x105c32244cf8916)) (q (w 0x14d60468036882f 0x106c2ca857f01f9 0xf5c06b83330cb2 0x35e00b8653004a) (w 0x13aa07ec19708d9 0x10ac2ef85d90f5e 0x3dc1e882f10cc2 0x941ee865707ae))) (q (q (w 0x197c00b86530cb2 0x692275c6670cca 0x2094237847105e6 0x171a2b7c48b0abe) (w 0xdfc2f6457d8b0e 0x106c29483970666 0x1c4439285950b0e 0x194c3d9856f0cc6)) (q (w 0x196401284eb002e 0x195c332865506ce 0xdb4172851a86ff 0x6415680a30ad6) (w 0x1ebc1cc83970992 0x177c2c385910bb2 0x198432f842b0e4a 0x188c328865b06fe))))) (q (q (q (q (w 0x941ec83db09d6 0x199432a83670cb2 0x28428f40a38cae 0x2e43c642ad8abe) (w 0x146c01d80e50ae2 0xe7406580c3019a 0x129410984450c9a 0x177c2de85870f5e)) (q (w 0x90433187110e4a 0x188c23182ad0ade 0xd9c27380170ca6 0x15942e5856b09d6) (w 0xf6c1ec86510cb6 0xee32f80250cb2 0x10ac2ef87af0425 0x197c3d9803b0cc2))) (q (q (w 0xe9c2b286090b96 0x28c1cf840d074a 0xf6c1ec865506ce 0x1964328865b0cae) (w 0x199427584e7004a 0x28e082838e8077 0x114c25084b50cc5 0xcbc23c82a90896)) (q (w 0x106c05184670666 0x17842ca85d90b4a 0x198421587110bbe 0xf2c1e7871d05ae) (w 0x194c01283d70cb2 0x199432f803b002e 0x170c19980b68483 0x16542ec87af0836)))) (q (q (q (w 0x198421587110bbe 0xec06b8654816f 0xf5c32c8241016e 0x194c01d84eb004a) (w 0x2de332865f002e 0x69412887d70a01 0xf4423b87bf016a 0xf5c38e82f10f26)) (q (w 0x13ac01d80170ca6 0x193206bc0250f66 0x130c26280a70132 0x13f43be84cb0266) (w 0x6b423c82c302e2 0x11b4233844b08a2 0xcb419782d70552 0x5c32986510cb6))) (q (q (w 0x177c3d785d90856 0x26632f85e10b4a 0x127c068802d0fb5 0x213407d82eb02b2) (w 0xd7c1c483cb08a2 0x18242d685cb0426 0x19541d283a70aca 0x212c2e180a30132)) (q (w 0x17842ec87af0b4a 0x35c330842b0bbe 0x1964328865b0cba 0x194c1dd84e707ae) (w 0x197c275803b002e 0x9405b83770cca 0x1e5c086812c805b 0xee45b860901ee)))))) (q (q (q (q (q (w 0x210a04cc3670731 0x19541b3839900e2 0x29e1b383968147 0xb4012840f0145) (w 0x161c00b86530cb2 0x9632b86650e4a 0x942f681350531 0xec32c84eb005a)) (q (w 0xb432c80170ca6 0xc6c3af8424804b 0x197400b8653004a 0xee137811c805b) (w 0xfdc051c72d084d 0xc6c3af802d016f 0x197400b8653004a 0x1cb41f18862802f))) (q (q (w 0xec41fa8424804b 0x35e16382fa805b 0xa6c16388a105f5 0xa6c26780d681f7) (w 0x4361f2842481af 0x122c22f84e11175 0x138416041338e62 0x1354280417188be)) (q (w 0x7cc41382790427 0x5c425a84bb092e 0x9e418a84fe82e3 0xb4c22f84e1054e) (w 0x197a120c3810cba 0x12d423c865510f6 0x4cc33081710482 0x199c2888663073e)))) (q (q (q (w 0x125426841338a1e 0x117c13c85030a02 0x1392128c65d08ba 0x7cc432882709aa) (w 0xa6625a84bb092e 0x12e427f81ef0141 0x219414340a184f2 0x9e40508497095e)) (q (w 0x1992050c29908be 0x144433180a10266 0x9e2099c50f0cce 0x199214cc5031026) (w 0x198432a865f10f6 0x94414c84790916 0x198c32e839f090a 0x4cc28786670a22))) (q (q (w 0x13fc1c382a6855b 0x117c1288279061e 0x94632e82cf095a 0x9e441384d509fd) (w 0xb0625b881303de 0x219427284f7050d 0x94416084b1092e 0x198c3298133055a)) (q (w 0x196428786670a22 0x158439641338cae 0x5c09984270cba 0xd4c1d5882c855b) (w 0x198c09982ad0cba 0xb4e00b86670a1a 0x213a016c02d084d 0xbae32e872d090a))))) (q (q (q (q (w 0xbac17dc3f90845 0xb4c00b8133055a 0xab61fc84248267 0x12d2169c5270495) (w 0x904175c2a7062a 0x5c41c0865d01ae 0x1444331850f0cce 0xa9c26985ea81af)) (q (w 0x35c1a3834b090a 0x198c28786670cba 0x8f413c40d78a22 0x9e6128850109ca) (w 0xd2c15384d307f6 0x199c06b80a1068e 0x1974288850f0cc6 0x22e206bc133002e))) (q (q (w 0x197439684250616 0x5c2868663069a 0x109c06b86590266 0x4cc2868663069a) (w 0x35c32c80170cce 0x1cb41fa874e861f 0x4cc32e831b8762 0x1d3418780d70cb2)) (q (w 0x4cc06b8659061e 0x3243bb40d78cba 0x197c3268415055e 0xe7c44a85ed0676) (w 0xedc30488910caa 0x1444331850f0cce 0x5c41eb83e90482 0x199c28886630cba)))) (q (q (q (w 0xdec40741338a1e 0xb0424a848b054e 0x4cc166848504a2 0x144428786630cce) (w 0x194c06b80170cba 0xeac1f188488267 0x143433182418e5a 0x43433342c18cba)) (q (w 0x5c09986590582 0xc24431430f81ae 0xf94187872d0756 0x4cc32c82c10cce) (w 0x4ce06b80170cba 0x143c32c88610e59 0xfbc0b842c18cba 0x5c633385110cc6))) (q (q (w 0x1cb41d583e51149 0xb0433381710cb2 0x4cc06b80170cba 0xb061a2872c82e3) (w 0x81423385c10491 0x193c332864d0856 0x99c16b80eb0cbe 0x14041e583cf04ba)) (q (w 0x11e4330838306f6 0xd1c44184cf054e 0x144428786630cce 0xb3424282c10cb2) (w 0x35c00b865d02e2 0x28433341338266 0x286288850f0cc6 0x2840b8c4270cb1))))))))) (q (q (q (q (q (q (q (q (w 0x108a187c133002e 0x198c1a9836d87c2 0x199c287850d0cb2 0x4cc06b80170cba) (w 0x122c456437b861e 0x9e42698299092a 0xdec09983ef04a2 0x1444331830f01ae)) (q (w 0xdea128c659002e 0x94409980d71166 0xa9c269827884a3 0x199c1a3834b07d2) (w 0x144428780a10cc6 0x5c60b880a18cba 0x19640b8836d0ebd 0x4cc128865d0142))) (q (q (w 0x1c2200bc01701ae 0x3c42ee40a185ae 0x4ce08780e081af 0x35a0b8c1e903ad) (w 0xe9c33740d781e6 0x9e6067860b04a3 0x177214cc3f70ba5 0xc3e33b800d0016)) (q (w 0xc3a1a3c1eb03a5 0x5ac0ec430f800e 0x2d41e5434b8f06 0xf7c39640b587a2) (w 0x1f4197436d8756 0x11c418682f686f7 0x19dc18742f788ee 0xdfe11d828c861f)))) (q (q (q (w 0x8dc144438383e2 0x1c4a1c7c26f0713 0xa42ee43b783da 0x4c4197804f015a) (w 0xa221edc071025e 0x9bc18743df84de 0xb5401c43e384e6 0x34a01cc09d030e)) (q (w 0x5ec0b541878052 0x98c130830e82f7 0x964059825485ab 0x19f419e85ee8167) (w 0x8dc11d830e87d3 0x10363e9822a87f7 0x105605780210289 0x51224ac5470395))) (q (q (w 0xdf42f244a1815e 0x4ba252c3d507a2 0x1e7419744ad8212 0x6ac3cd44af8ece) (w 0x50c0a081d88357 0x133e0c986da8963 0x1a2a268c1090a09 0x1e1412444cf899e)) (q (w 0x72c290824689a7 0x7dc0be828889c3 0x11dc2e8846e89d7 0xcb416284a489ef) (w 0x5743cd42c58662 0x77c2f8432d82ca 0x141610284c68663 0xa4614882c90569))))) (q (q (q (q (w 0x722164c7af098d 0x81411344c78a8e 0x13e627c88b48a3f 0x1bfa270c50909c1) (w 0x24069455f8686 0xdf41b845618006 0x15fe0b186d88adf 0x1e622cbc7ed084d)) (q (w 0x4bc1978029015a 0x12722cec7eb0262 0x69423884f705da 0x13840c986cd0866) (w 0x7cc36881c7040a 0x16c03d8759001a 0x10143f5876b0eae 0x108a176c7ff03b6))) (q (q (w 0x167408a84338582 0xf7c13b82ed025e 0x1fac3b580f904ca 0xa2414681bb04ba) (w 0xc6c3a641158ed2 0x3e426f842285db 0xc6c26f85968637 0x4543b587eb01f2)) (q (w 0xc6e1608424822b 0xae2270c0f90846 0x1dc3f142b9858e 0x4563f58115058f) (w 0x1dac3af83f309c1 0x18da2cbc7eb01f2 0x165c197804f0052 0x1d54098812f015a)))) (q (q (q (w 0x1fac08a8757080a 0x11c41868476809f 0xc362bf8672822b 0xc822bfc48f08e1) (w 0xabc19245978672 0x207a2cec6ad0de6 0x1f7c28545b98a22 0x170e0f486028b83)) (q (w 0x1bb400580070acd 0x7940f080068b93 0x2c00387468b97 0x9f43a345d18d1e) (w 0x179603c81308ba7 0x174c2ee45eb81a2 0x1a2413e86708ba7 0x182608287808bdb))) (q (q (w 0x74a2bac5750641 0x2c00381430282 0x74c023886e8c47 0x8ec1f1464583aa) (w 0x342e846498516 0x9f434787130ca3 0x8ec11b88570c92 0xfec0f0864c8c93)) (q (w 0x2ca329c27d04fe 0x33c081812903a2 0x1d40a282528253 0x4a42f5812f03a2) (w 0x194c316828301ea 0x6d441b41298c92 0xfea129c827028b 0x4a41298281028a)))))) (q (q (q (q (q (w 0x192414186530c5a 0x1e9a094c23b046e 0x2cc3224145819e 0x94e00686228167) (w 0x1ea2059c0b304b1 0x188e25b84bb0622 0x74a316c21f04a9 0x229a322c17d02f2)) (q (w 0x674289426b84d6 0x124c238451383b2 0x86c3164649833a 0xcec1a186ac8c5b) (w 0x195e1a984ba8ca7 0x174e03c80750ba5 0x17462e8827d061d 0x34187827d0d1d))) (q (q (w 0x197616f831e8cb7 0xfdc21283130249 0x1986078811c8cbf 0x198e11c823d000d) (w 0x8e4187828110c9 0x12412c4667847a 0x1eb2083c107025e 0x105412b425981ea)) (q (w 0x158407a8257825e 0x10ac33c44158252 0x4b413284148e17 0x41c12b441581ea) (w 0x95e20a8828820f 0x203220ac0630bdd 0x1262170c2e105b2 0x13fc0d08499862a)))) (q (q (q (w 0x18b6110862d0a02 0x474090831700b1 0x243b087a0862f 0x7460e8828a8e3b) (w 0x1402393c23d0519 0xa2224cc4ff0932 0xa9a316c2610c5a 0x75a1aac35506b2)) (q (w 0x1062398c021004e 0x1240d4474f8672 0x5e40a6864503ae 0x221c3e5475582fa) (w 0xff428147578916 0xf0e16f83c287fb 0x1c86286847b0e41 0x7323acc19308d1))) (q (q (w 0x1c6c2f147618e82 0xf8c144471b8856 0x144c0eb866303ca 0x158405684b1004e) (w 0x1da633b8131025e 0xe741b383e70bd9 0x15dc2c184230186 0x9fc39e805b0646)) (q (w 0x1424199824304fa 0x174c39e82af0f4e 0x19fc33984270ed2 0x19bc33c860b04a2) (w 0x9fc121839f0c9a 0xa841ae425184fa 0x4240a04769853a 0xb7c37e4777820a))))) (q (q (q (q (w 0x183c1d3869e8efb 0x1b6c1d3861a8c1f 0x187c1d386de8f03 0x78413a82868f07) (w 0x1e260e182528f0b 0x89407487cd006d 0x4a41cf830f0446 0x7940f081e90bd6)) (q (w 0x9fc3268289051a 0x946128812904fa 0x1cfa3c6c2d1006d 0x13223c9c29b1032) (w 0x15f61b380990afa 0x198c005800d0ad9 0x1e6611e82390dca 0xc3a3cdc23f1051))) (q (q (w 0x19b23cec1f303de 0xc3a3d4c67d0672 0x17723d6c1ed03e2 0x10c23dac0cf01a2) (w 0xe1c27c4431837e 0x1ee6015816a89f3 0x16ea31ac50d0c69 0x14342d745bb801a)) (q (w 0x26620280988b5f 0x17423e5c0d110f9 0x101c2d545d18cb6 0x3ee16680fa8b57) (w 0xb72166c5110e9d 0x101c2db42dd8876 0x18b60a8862c8b6f 0x176a32dc1050e39)))) (q (q (q (w 0x4e419645db8a22 0x961d58024865b 0x21b2042c0d50109 0x101405340d58802) (w 0x165e2018596814f 0x176a166c4030599 0x18c19144038806 0x100620082af0676)) (q (w 0x19fa2edc68f0ca1 0x30c3c3465184fa 0x160c053839b0bda 0xabc28483230aee) (w 0x944328866f0cf2 0x19342e9873d00b6 0x29e121827d04fe 0x1744128c23907bd))) (q (q (w 0x9fc32681e103ca 0x34a121c24304fa 0xa340eb8129004e 0x9f413f864d0486) (w 0x4a6098812f015a 0x8e414440a7814e 0x15de15786788487 0x9bc05d80f1062d)) (q (w 0x198c14440bb8012 0xf3e1eb83ce862f 0xfa2226c42b0899 0x1e221f4c1e903d6) (w 0x1f7425c84bb030a 0xcf433e828d0516 0x1cf403783e90bde 0x19dc05383330252))))))) (q (q (q (q (q (q (w 0x29e13e827f0c9a 0x113a094c271050d 0x1104428427d855e 0x12da13fc43d0546) (w 0x1bda1f4c43f0882 0x1f8a2f6c6b1055e 0x9cc39a465180ea 0x11bc02881a48e3b)) (q (w 0xa0c27f405188e2 0x17e419e86a289ff 0x11c408a849c8e7b 0x1d3e00684b0893b) (w 0x7840f285cb0016 0xc179841c8f13 0x107603a84ac85e7 0x130a3e6c2df08d9))) (q (q (w 0x340a344c386ce 0x1f4e21e80070016 0x1f5e301833d0d5d 0xa1e11e81e5050d) (w 0x11c23edc1a10165 0xf3a3efc49d037e 0x5fc45443cf86be 0x8a23f6c28d0846)) (q (w 0xf9c07c47ff840a 0x2c0068606901f 0x181e30b80070c2e 0x3400580070ad9) (w 0x1c0a1481d8dca 0x1c318481f801a 0x2096353800d0016 0x20b635481630cd9)))) (q (q (q (w 0x193e00b80a70c9d 0x145626285150391 0x114411683930991 0x155c38c87430b8a) (w 0x64c0b182470ab2 0x20742158347104e 0x5040a1855d0ab6 0x81405387d304ba)) (q (w 0x9c413382750bb6 0x116e43b845a8fa7 0x209e35182df0d89 0x20fe05382810cd1) (w 0x1032425c1f30e4d 0x199c2ed875902c6 0xd1c215825510ca 0x15740a187d30192))) (q (q (w 0x181c2e487350282 0x34003881d061e 0x122c24b800b0b76 0x8e4117844108f2) (w 0x506411823d047e 0x13640a084ff096d 0x1e2a0a0c82309ba 0x18c357425584ea)) (q (w 0x19a40c9867a868f 0x340038744881b 0x29c28f44978016 0x3e005800e89ff) (w 0x157224bc6d7092d 0x1b8c005800d000e 0x172600685c88a3f 0x199e0e587410641))))) (q (q (q (q (w 0x1322263c4c70a15 0x14342f140a5814a 0xfc0d54741814e 0x166a0d5c1cd0392) (w 0x152c113459b814e 0x80c116454b82c6 0x5bc10b81488fa7 0xd9c282416f8876)) (q (w 0xb440478036842f 0xabc16f86f0811f 0x1bc2282c3230642 0x734397867b02c6) (w 0x213e23d8758909b 0xa2a42ac1e90515 0xabc191485783da 0x1ec15b832e90bb))) (q (q (w 0xcf42e642b78ebe 0x41c09648618a1a 0x2ce0e180b2820f 0x1c1a17ac2f508ed) (w 0x12ac253833f035a 0x1c1e029811c88ef 0x13be25484ef0831 0x121a432c06f025d)) (q (w 0x16c42344487860e 0x21be1ee841890db 0x41a43ac0f30fcd 0x21de132810781ea) (w 0x142a43dc35b0971 0xd3c21342d385a6 0x108c1f98354869f 0x1c9c38e487d884e)))) (q (q (q (w 0x13ba38ec28b0fba 0x1c941a185bf0b32 0x29c07c86b50e82 0xd0c43744ef8a1a) (w 0x94439a486f8a1a 0x1c740f281e11107 0x5ee011817a910f 0x108a22ec45d0cad)) (q (w 0x49232bc8490756 0x29c2d34891870a 0x22861fc85008b4f 0xb12109c2710425) (w 0xbc427b81090f8a 0x1e4418a82a6858b 0x55c3ac47918972 0xd4c1f087ea914b))) (q (q (w 0x5840ad87e087c3 0x220a456c18b0322 0x1c7638e81f303de 0x64c2e048838d7e) (w 0x20e428545c1814e 0x4b406186bb02c6 0x1b0410280a701d6 0x166c07c86b50a1e)) (q (w 0x81435a850f01f2 0x4d427748398d82 0x1cd430881ed0bea 0x76c11c823f047a) (w 0x1c7414582890d7e 0x1a1c35a883904ba 0x1b0c44386550cde 0x734417822a89df)))))) (q (q (q (q (q (w 0x4bc096805b0186 0x134e05384d28c23 0x4c414680c30ec9 0x1d960e4805b03b6) (w 0x73a1f6c16307da 0x1ef439d47658eca 0x11c07b80f10fd6 0x8ac061812d0262)) (q (w 0x15043ad87430bc6 0x1634075824a8e77 0x1d9402d8549025e 0x1d960c980a7039e) (w 0xfcc1fb875f0145 0x1cb2270c4e11073 0x2dc21248b387ee 0x1d0c1f685de816f))) (q (q (w 0x15642ab858d0eb6 0x18421f6c0a7048e 0x142c2cd855101d6 0x8b2308c163014e) (w 0x16343a185a710fe 0x184245ac53f0a82 0xf82308c0a70a86 0x108c2138751069a)) (q (w 0x1ae423881150e5a 0x81405388b487c3 0x18440c483e0916b 0x58c3b286bd07da) (w 0xf84286888287c3 0x1b0c0b187b3116a 0x195433786c1040a 0x1aec44384ef0d0e)))) (q (q (q (w 0x18c270869e87c3 0x1cec2a881cd0a16 0x1e9405386b909fe 0x1afc0f6850d0bea) (w 0x8e411e871d0e6a 0xa2c14481db045e 0x13bc36083e104ba 0x195433786870d86)) (q (w 0x225c0e643e1910e 0x89c116822f0bce 0xfb644781cc844f 0x1b0410282270b4d) (w 0x142c2c685470aa2 0x19bc05381630bbe 0x1aec0a086bf0a22 0x221c32a80f90d0e))) (q (q (w 0x722113c6b507c2 0x6be05381af0316 0x151c41585e7039d 0xad2277c0a70a16) (w 0xce41a085b30a72 0x144422784ab08ee 0x154c0628234856b 0xad422b85330356)) (q (w 0x8540b181cd0022 0x8bc2778193051e 0x16f40d784ff045a 0x1c442a385510b4a) (w 0x1afc288850b0bc2 0x58c36082050282 0x29c31986b70d36 0x221c32a866f0d0e))))) (q (q (q (q (w 0x1ad407c83e109ce 0x4635d822704ba 0x1e42062c35b0849 0x16c1f641ab8702) (w 0x6be05380eb025e 0x6ba10ac34d0975 0x6be33784d3116a 0x89e28084e30845)) (q (w 0x19bc10287a5035d 0x1c3427f41af8d82 0x1a7c03187a5014e 0xfd40f683490bea) (w 0x8e411e82270e6a 0x974145828903b6 0x19bc35c802d035e 0x1954343889d0d82))) (q (q (w 0x4600883e1110e 0x13220d7c193048d 0x147424442358856 0xad616f87c6851f) (w 0xfd21a0c72d0845 0x148412543e186b2 0x25a1f6c1930e5e 0x66431140df81be)) (q (w 0x11de1ee84f2889f 0x632269c2af0f75 0x63615583a5066e 0x194c2f983390c01) (w 0x1476157882489df 0x752290c50d0db9 0x2c40f41e383c6 0x14e60b186288a67)))) (q (q (q (w 0x154e0b182af0e35 0x17da2e4c6ed0b91 0x21722f3c60507ba 0x3a2f9c1630ec2) (w 0x47a007c007001a 0x166a1f5c3eb017e 0x58c13e45f5840a 0x1846157845084fb)) (q (w 0x18a6355847b0d59 0x15a2319c0f31035 0x194e0058007001a 0x195610283670991) (w 0x1b3234dc0f30ad9 0x146235ac6fd07ba 0x2032386c0ed01de 0xf5c1e94335866a))) (q (q (w 0xd8c12d43d385ae 0xd8e0da853284b7 0x58c226471d8302 0x1bf40a086f88e77) (w 0x1d9620085f08ec3 0x1c02389c1ef0e25 0x1be23c8c5110a1e 0xe223d2c6950326)) (q (w 0xcc434a438984e2 0x95c41f864e8663 0x2c00386368f8f 0x1ba43294637801a) (w 0x206e15786f28ca7 0xb2a31bc6c90c6d 0x17ec007481f8a66 0x20fe13a8856801f)))))))) (q (q (q (q (q (q (q (w 0x220e31083a70d85 0x1862443c1f10e4d 0xf74310488f874e 0x225e2f381350c26) (w 0x14244ec1ed0509 0x1f1417948b58916 0x22e619c8716916f 0xf3244ec2731139)) (q (w 0xcec30140ff81fe 0x64c37e43cd8d5e 0x9cc40e48bb8d32 0xe9c35f48bf871e) (w 0x1e0435e48c18c3a 0x18341d386868f03 0x6963e881a48d0f 0x180a256c06b0959))) (q (q (w 0x740474347868e 0x5be09c816e811f 0x92a124c0a70491 0x29c126424b814e) (w 0x91e0538246849b 0x2172397c0a70e5d 0x101c32e47d18812 0x2ee0a880ba8cbb)) (q (w 0x21ba3f6c23b0fd9 0x29c1f643ff87fe 0x117614e845c87db 0x22b2243c439090d) (w 0xa0429c485d827a 0xa3e21c828e8a73 0x2132415c0a71055 0x1014282484d814e)))) (q (q (q (w 0x1f8609e87e08a0b 0x154a169c0a705a5 0xa7415b44098812 0x142628487c6856f) (w 0x1ffa2a9c29f0f25 0x143c23b4793814e 0xf0e20383c288ef 0x15f20d7c0a7035d)) (q (w 0x14342e64405880a 0x6ae1f481aa880f 0x17ca204c2810811 0xcec190457d8502) (w 0xdf415088aa8b9b 0xa321bec7a106e2 0x6e429945f38ffa 0x16ee2dd881e8373))) (q (q (w 0x1e862f881350c19 0x1f423e3c47b0db5 0x77c2ff47fd8af2 0x108a3ffc1930f4a) (w 0x212240fc3f31122 0x1b2a424c423075a 0xcf43e8486f855e 0x22ae13985da9123)) (q (w 0x3a2456c1c30939 0x1dc23c6c4270f1a 0x1c1436e477184e6 0x179e1a185e68e0b) (w 0xa32461c3b70bb5 0x10c428148c583ca 0xfe413b84250516 0x23260a1849c918f))))) (q (q (q (q (w 0xbd2465c3390fa1 0x4fc26442f58346 0xd9c11a48cd827a 0x156c0db88b4846b) (w 0x96e1b5825a919f 0x12c2468c1090ef1 0x66c00544b180fa 0x110425a419b8f12)) (q (w 0x1dc1d748d3887e 0x18960848624875f 0x2356061822f0f25 0x232246bc2990849) (w 0xa320a5c1470296 0x1dac41c48c982f2 0xf9c07c84250fd6 0x3e241cc0f9084a))) (q (q (w 0xa6421148d98846 0x1dac27080f891b7 0x3dc09144e18fd6 0x203e40784e08ed7) (w 0xf44312830905f1 0x138407b84e11072 0xc9c3cb42f9901e 0x203c21183ab10c6)) (q (w 0x3e4270883905f2 0x3e41f387ea85f3 0xbbc39688d8864f 0x1fac3f980f905f2) (w 0x1f140974327864e 0x423dfc7bf0c4b 0x1ecc434404f809e 0xd341a282f9009e)))) (q (q (q (w 0x13e41c80f9064e 0xbc4434843d0949 0xd2402784e10216 0x3e41938345069a) (w 0x38a027c2f91072 0x1db439940e38222 0x138407c804f07ca 0x18d441985ae809f)) (q (w 0x42e39f829881f3 0x13c0b18543039d 0xbe6035856c8223 0x82a193c8750ad9) (w 0x6dc0d240af815e 0x12963e386dc868b 0x2092270c1e50e4d 0x11ec15a4543876e))) (q (q (w 0x221c1db851e8e67 0x1f1e2fe87c584a2 0x20523f5c23b1189 0xd6421347f385be) (w 0x20e62458892901f 0x17ba449c2770efd 0x11a246cc5fd02c6 0x18a635886ab0c52)) (q (w 0x19f2252c4a50dc1 0x1b8246ec6f302c6 0x201a290c7910a42 0x15d41df4791809e) (w 0xe5a2bac04f05be 0x13c20d4397809e 0xf0602783c08837 0x10621dfc04f077d)))))) (q (q (q (q (q (w 0x13c2094419809e 0xe6e027839a8827 0xe621cec04f0739 0x13c1e24399809e) (w 0xc860278320878b 0xc7a191c04f0645 0x13c192431f809e 0x20160278804864b)) (q (w 0x20c2294c04f0a51 0x13c3884807809e 0x142e027850a8e23 0x177a2f0c04f0bc1) (w 0x13c39245df809e 0x178e02785e28e4b 0x20aa418c04f1131 0x13c181482b809e))) (q (q (w 0xba602782e88607 0x167200bc04f002d 0x13c38b459d809e 0x1c8602787208e2f) (w 0x1c5238dc04f0e35 0x13c3334715809e 0x193e027864e8ccf 0x21822cdc04f0b35)) (q (w 0x13c3a04861809e 0x170602785c08e83 0x131a203c04f080d 0x13c29c44c7809e) (w 0x15f6027857c8a73 0x17d2169c04f05a5 0x13c2e645f5809e 0x13e02788b88b9b)))) (q (q (q (w 0x143c37f81410e05 0x1bb414c48998a22 0x9442e448b9884a 0x2386425871311bf) (w 0xe62471c5870735 0x1392292c5070a4a 0x195c21384f90966 0x9061208289051a)) (q (w 0x173a011c02302d5 0x90426f86570e7e 0x1a9c031857c8483 0xccc1a685fb002e) (w 0x19dc0ed81f503d6 0x1b8c1f488d30d72 0x1f422fdc5070482 0x8e4129473f80b6))) (q (q (w 0x5ec0ea48e5847a 0x141435e417b83a6 0x1434325450585be 0x8f411c88e78ca6) (w 0xb7c0c9866691d3 0x106418384a891d7 0xc1e19f85950b7a 0x1f2c09680f10acd)) (q (w 0x1ac2b3433f8c66 0x1c442ca463380da 0x88428048ed8826 0xdc61f5837091df) (w 0x10440ed85390de9 0x199430f867f1132 0x180c02d8075026a 0x159a1f5c8750fc6))))) (q (q (q (q (w 0x237a067c0d1019e 0x172246fc88710ae 0x9cc13781130fb2 0x159c097801f11be) (w 0x187c09a86030c66 0xa2a00fc3eb019e 0x1722089c11d0112 0x44c139826f110e)) (q (w 0x7c05480ad025e 0x33c30f81350c06 0x7c42e4401f87d6 0x8ec11b85c88227) (w 0x1f6600f812c87d7 0xe7c28783dd11d9 0x8fc41180e70e06 0x1ec00e80a7079a))) (q (q (w 0xcfc2b386970da2 0x11c07880f501ee 0x11e00f87d90262 0x4b407886330261) (w 0x187c09a860301cf 0xa3200fc01f008e 0x11e1db83df0226 0x22604482830239)) (q (w 0x14ac42e81dd0395 0x1d6c2a881fb0456 0x14343a0850b100e 0x46c04e41138502) (w 0x1a5a062c35b018a 0x31413286ff0226 0x1724381816d0306 0x22414587dd04ee)))) (q (q (q (w 0x18cc33280a90cfe 0x1bac02d812700de 0x30c1db86470d3a 0x159a044c047045e) (w 0x11c04487290cc6 0x21d429883b701ce 0x7c36f86ed026e 0x24409240478102)) (q (w 0x1b7c37680b68113 0x13842e440a9803e 0x1bea062c77104a2 0xfb40d280e788e6) (w 0x1a5c32f825d04e6 0x3ac07880f50182 0xc441898347102e 0x1cb41d582c10612))) (q (q (w 0x121400f86df04a2 0x19940ef86ed0152 0x2a60238603018a 0x2a4060c8e10dfd) (w 0xb5c0c484728153 0x77c1a383210396 0x5a089c6af0c06 0x3e437d8113018a)) (q (w 0x15ec2a385bd0baa 0xf5c392850b0e22 0x1b7c1fc87030a1a 0x95c34b40c5803e) (w 0x1bfc0628113814e 0x42c19987510692 0x108c21383f90532 0x1b7c37680470152))))))) (q (q (q (q (q (q (w 0x154c45c4047803e 0x2a6023801f0dbe 0x31607280d10f19 0x2a41a983ad11b5) (w 0x7c36f86ed0aa6 0x38c21140a9808e 0x1fd411f804681c7 0x3741fb880081cb)) (q (w 0x14ec0fb87ed1032 0xa3437680f30fce 0x7c36f80e507d6 0x2a602380cf0152) (w 0x22a408c80930189 0x24e21184270fda 0x109c3f6808f1151 0x7429a40c58846))) (q (q (w 0x3762e4822301c2 0xecc06e817f0265 0x2a4098812d018a 0x3941f5828d0512) (w 0x7e023801f0dbe 0x20aa023c26d020d 0xfe428140a98326 0x3761b38790818b)) (q (w 0x1402072c3670789 0x70404e4107843e 0x1c3a7409d8376 0x81434a410b8016) (w 0x58c10285148233 0x6b4125411b8a0e 0x81429241278366 0xf601e83908267)))) (q (q (q (w 0x213434885390cd1 0x5b61b383c0826f 0xff20bfc3670739 0xc2442841838916) (w 0x16fc2f141ad88de 0x77628686b08367 0xe720f1c19d03c5 0x141419042238b0e)) (q (w 0xa0e16485de84db 0xa22164c2f107a9 0x20da12cc26104b2 0x4435c823906c6) (w 0x994145828902fa 0xa6442440118022 0x16c42f143098aa6 0x75401181d28623))) (q (q (w 0xc4e1ee82cc8047 0x126219fc3430831 0x188a1adc15109aa 0xa32059c4b70166) (w 0xeb60f580230c8a 0x21621d9c57b0e49 0x113c05941018202 0x29c12b86688167)) (q (w 0x73c3ff83308783 0xe942b543eb839a 0xecc2d543ed8742 0xa240be836287ef) (w 0x9442e5444f8516 0x4c433b846f8e62 0x1f409780d700fa 0x13564718724896f))))) (q (q (q (q (w 0x13841874505855e 0x177443287710176 0x2ee09780790a76 0x14561b385770739) (w 0x149c125825d062d 0x62433f85150b12 0x9c00881d90a26 0x1e433881310186)) (q (w 0x3ac07980d701ee 0x19b433b86690176 0x1e5a013c877096e 0xc5e3e880bb80b6) (w 0x1b7419986e9016d 0xc46188846c896f 0x20aa289c8450455 0x14340604515840a))) (q (q (w 0x5f411085c88183 0x140a292c28b0512 0x13ac14543ef87de 0x11c2275c3f106aa) (w 0x86c22745318f66 0x12140d545358512 0x14ee19c84068357 0x1aac35482350d3d)) (q (w 0x1b622a9c6a10d5e 0xe9c2f445778f1e 0x20141e783988b57 0xd021e7c5e10b06) (w 0x17a614c83419006 0x1b720bfc2af02fd 0x1cf436e46239182 0x7bc14644ef89de)))) (q (q (q (w 0x19b43af80b68c8b 0x1a7e0f4828c8cbf 0x1ae61d380c90735 0x1d0603e87f10e71) (w 0x1c0a0eec1dd0d59 0x3ec1fa40c18182 0x234c3a6810d084a 0x1cc19740fb869a)) (q (w 0x1d3e1a688d28e9b 0x6e2135c15104d5 0x8ec14241b98882 0x12b42b6478d83e2) (w 0x117614f845c8f1f 0xcfa391c2810e45 0x1444183433f8a22 0x6ae1f481aa860f))) (q (q (w 0x23aa1fec77f07f9 0xa5412d47d9814e 0x197e33b865e84b7 0xada15cc0290571) (w 0xa0408842b7853e 0x13e288804e8223 0x1e11d8237000d 0x9b4191886f0d65)) (q (w 0x7843ae828a8477 0x99c3bf85ba84db 0x22443b7839a8503 0x1b0c37b80630bda) (w 0x16ee18c850d0c0a 0x184a359c3b31121 0x10641d3888307ba 0x1c7425a44198836)))))) (q (q (q (q (q (w 0x45424681ad0972 0x12360ce8022822b 0x21e225ac77d0da5 0x165c39e4115822a) (w 0xf7435845978642 0x15bc1ea46138d42 0x206c35643d187a2 0x7a411c812887ab)) (q (w 0xe0424282ea8253 0xe063bd839c85d7 0x1a522b7c35f0731 0x79c41a46a18672) (w 0xbfc14982e883cf 0x1bca174c31f0527 0x17a217fc6ad0afa 0x15f22f4c0b706b2))) (q (q (w 0x1182361c06303be 0x12ba167c2cf0966 0x6fc28144af8006 0x39a259c3f90376) (w 0xc82073c2d705be 0x12cc145471d85be 0x64c169473d84ea 0x169c3e482168ebb)) (q (w 0x1bca3bdc7af0b1a 0x1bfc36786f9046a 0x884083477d8d7e 0xacc0b38450820f) (w 0x64403281108443 0x64606587d280cb 0x1dfe1d583b1108d 0x1f26349842b0d21)))) (q (q (q (w 0x12ba385c70b0cf5 0x1f40ec834b0056 0x7660c987228057 0x134a257c57b0649) (w 0x4442f084650b4a 0x119615783b3064a 0x122e245888d10f1 0x166e2cd885d05a5)) (q (w 0x1f4e19d81350e2d 0xe5607b83950f2d 0x1ada0d9c1b30955 0x10d436386eb0986) (w 0x8424d44c38876 0x71418a81228937 0x2b4164405780ae 0x143c3b040b18162))) (q (q (w 0x71645684708247 0x17fa099c3670265 0x32164c6ab00c6 0x1b62006c26f04e6) (w 0x23240b546b7911e 0x140f4806f03ae 0x4bc394874882d7 0x1a3c23780a704ae)) (q (w 0x142405382570262 0x1b1e12885da88df 0x323a4c1e503c2 0x174c3a4828b0e4e) (w 0x29c12b868f08de 0xf7c2ed446f8a12 0x22040c282528ba7 0x2cc1f4828d0fba))))) (q (q (q (q (w 0x7143ef87da8167 0x21020d0c7b30342 0xf7a081c20f0206 0x14d2081c1030436) (w 0x216c3768103049e 0x716121844e8207 0x143436f82ed0e05 0x142a107c6ed1132)) (q (w 0x1494280424f8226 0x30413b871307f2 0x1722280c8990dbe 0xa2411e85258472) (w 0x1fb2062c0c50926 0x9dc0624535876a 0x1d2613b80c0818b 0xd1c3eb81db0fb1))) (q (q (w 0x83c145883f0d5e 0xa2411e82390b92 0x1bfc06286fb0e92 0x226436f80c10a02) (w 0x1b4408186970cca 0x49c2cf88a4818b 0x20ac10187e10a32 0x16c02e812f01d6)) (q (w 0x7640e5816102b6 0x1bac34e8647098e 0x149c2a381930cfe 0x44c2f185b1049e) (w 0x741da80e280bb 0x187c07880f30ace 0x30c064812d0262 0x168c40340e38cfe)))) (q (q (q (w 0x72c0e6885d0b36 0x8aa127c50b0a8e 0xa3412e822f0b36 0x93c0ed85018516) (w 0xbda127c50b0aa2 0x38c360459b8312 0x19fc375869d049e 0xa6421940e38226)) (q (w 0x1f8c2b382b70936 0x16c1a387290262 0x38e34b86ed01c6 0x201c38682310291) (w 0x62c122816102b6 0x142c2a381cb039a 0x340c282148397 0x77c145828d0dfe))) (q (q (w 0x159c30f81cb03b6 0x1a7432382c7019e 0x19fc08986ed0dd6 0x4b401080c300b6) (w 0x39a067c63f01d6 0x1f5c254832108f2 0x158418486ff03be 0x12435786030dda)) (q (w 0x16c01080cf00fe 0x38c075863f025a 0x1c942f1857b0b7e 0x31430186d10226) (w 0x33e33281030d2e 0x38e28585510a01 0x33e06786ed0bd1 0x1b7c29482690f05)))))))))) (q (q (q (w 0x72e138824281cf 0x3ac07181f10b92 0x20fc098812f0186 0x1bfc073860300e2) (w 0x1a7439285990282 0x19fc33281130dd6 0x33c06281030d2e 0x1722038c6af003e)) (q (w 0x139416e81810422 0x11dc27a84cb060a 0x8fc144825d0376 0xe943c183a10822) (w 0x164c38a85d7073e 0xf74089869d0bbe 0x1c438180e38dbe 0x7c06780c50da2))) (w 0xe3 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026922431410020487),(5,1026919682631073931),(6,125357010518163),(7,810742502202146832),(8,86),(11,11677450286),(13,130868802688602808906743815),(15,933921),(17,96768768688296),(18,1026944424797216970),(19,1433654),(21,1053962173465092266),(22,139103523578064),(28,8597119583838369095820),(29,99516138291340),(30,117570471080877648846643206),(35,2072763),(39,4169401058206027333664),(40,8707921672960638042284),(43,7564011843719496286362),(46,38689832567234538311639057),(50,38689426612764127604891659),(56,981880383929507918),(66,82209907469565501607387150),(68,8117508748120295637137),(71,114910240563337),(73,8302007714605008560281),(76,12618090910408166268950),(78,936852637952909448),(80,100952795824878851417890895),(81,125359426765004),(82,13651108582381641228307),(83,516155),(84,4722848400468722704410),(85,8117522258919379107980),(87,102266997989527),(88,1058466322848080019),(89,9298244509315221553327),(90,120960977551507),(91,15302664400),(93,1794063),(96,16912490610),(98,119858445426802),(103,123709689282674),(106,12618009843415447429145),(107,10402971702),(110,38689869393186286123597850),(111,65591900248762061748813964),(113,67704568827914735120474144),(114,12765664862997775466522),(124,114861530230040104836759632),(125,139104395993295),(126,13355924648406880313355),(127,990912328639266955),(128,14698373298),(129,1532018),(131,139102986379445),(133,8412526041763293757582),(134,139103322202320),(136,4722830383870988599310),(137,933951),(138,626470506330030860124707995828),(140,8855274888140710928435),(141,21436154476303134535663187721095340074),(145,1053913238821748833),(147,1414190210337841178),(148,139100369051793),(153,2616715592586410537187815752917014),(155,91282533294870901417173006),(157,2170465435547780508135207559380998),(160,2072817),(161,94018043199622),(162,1253523),(163,124804368777350),(164,14905419600110310195234),(165,9298240006262598221958),(171,194621209362531),(181,11745255569),(182,12765664863547799822362),(183,1819518574713471015),(184,96218408689806),(187,96218677174414),(189,128104917229738),(191,103367400792108542871592982),(193,9335137998015148130492),(195,109411608748178),(198,38689205287875036433350678),(200,93694961032858202682998803),(202,1507377),(205,8412526041763025109131),(208,1135039063264813231),(210,102266259734699),(211,70729097265498520244568235),(212,1053944578930204810),(213,132505983983792),(214,8707921672962785812686),(215,11585037196439035723823),(217,4722875446807511941168),(220,130304208887976),(226,15302361259),(229,2072757),(232,103365838463119),(236,91277847448039477437923375),(238,1135039061318180942),(241,1058442131310518414),(243,132505111224489),(261,102266997989522),(262,12483723443),(263,113808111452273),(265,16980345013),(267,111829918476942290041921591),(272,13208332681419566800903),(273,1932092074401251350),(275,1139534415548350649),(282,111829881547431942942285874),(285,12323479003402921959438),(288,132506453811419),(291,1414163272303001642),(292,1414163272303001626),(293,1414163272302936090),(294,1414162721943142426),(295,21269676336945844846341055246007189518),(296,181),(297,8412526042313250930856),(298,16980517037),(299,1531967),(300,1532085),(301,2332724718724998253256490438705158),(308,2072729),(309,139100771688618),(310,11745468558),(316,680124364347875382),(317,139104597401773),(318,108202698242195238399959087),(319,129207985979598),(320,1139513522142937256),(321,4722888963653842223154),(323,12617900201),(327,307042983687456028022492430370),(328,247614002861602096447494873094),(329,454634856505789181738788928763192979030086),(332,125359426871496),(342,16980386000),(346,109411771653779054783848495),(348,14564253847),(352,1026944424662933711),(354,71032804635591001771557038),(355,1695883),(356,8634004047191259602959),(357,139100771729578),(358,12987016787981905813536),(359,128107131838632),(361,576493741612023834),(362,103916399558710),(368,2028466291749516073564784185065478),(371,12175256455500821782538),(372,55497419007054343473973257905663180870),(373,8892375604000712237256),(374,139103523578063),(375,129207717552333),(377,129206508961931),(378,1058470171944280203),(379,8670987648019868237962),(380,8633733831765856927850),(381,16980386008),(383,4868288370025719521417251082592270),(385,1504253408134668358),(387,15200626076826045120544),(390,123151745146919),(391,98967590600758),(392,4722848421910810181674),(393,106390084321065885076414496),(395,12323411386187062575183),(397,1026944424864325839),(399,1504246261309063238),(400,1504246261309063182),(401,1504246261309030414),(402,1504245711217672206),(403,1053922586885406826),(406,2089335797133173826439968242941962),(408,8855274904080005603375),(410,136129065503738978077645951747797083570182),(415,12987016787981905428497),(416,125359426863249),(418,103916332499115),(421,96218677100678),(423,123709555335313),(424,114363102445713),(425,1085492869623087313),(426,1026944424327389329),(429,1139542662825083061),(433,1026919682966642856),(438,8892389116999087431897),(439,222108463186019),(440,8080624248478822973580),(445,114363102445743),(446,8634062628074497917066),(447,11812544665),(448,1616840100485316630),(449,11342651537),(452,16980025497),(455,1482905),(456,14351864145614343323654),(458,1794183),(459,1540279456911474758),(460,1540279456911474710),(461,1540279456911376406),(462,1540278906820018198),(470,16174669994),(471,129206576603275),(473,22482518078),(475,1417361),(479,1558296054712647754),(480,516150),(481,12765628834750780792858),(482,1558295504352788506),(484,1080965077316993168),(486,927820695726727249),(487,4442229027421021012352150330933270),(488,120410080493714),(489,986403777450582091),(490,1080977167783485511),(493,114363102011446),(495,1507509),(496,9335079445721964486801),(497,12684951606),(500,16175112368),(501,6125881982250684735367682497757198),(502,123314123386405015691821122),(503,139104060399804),(506,1139536065151606984),(507,316944992623171196288982704190),(509,101716369547318),(510,139104060244156),(511,106390084321065885076029457),(512,100949106403997718168330257),(513,4169401060405654708286),(514,34760233285634986286137366),(515,4612194984014522073136),(516,316947410622438421332469669935),(518,1053944571010342955),(520,1441945),(521,12987084341976316444752),(522,648561780674912271),(523,9298244509318241714379),(524,7140032168157253376597763792961568),(525,12987084341976047943712),(526,14698274955),(528,123709823844433),(534,194620672491619),(535,194621209395299),(536,130307833077937),(550,13208386729564038815782),(551,125356943507627),(556,1621353597059530792),(557,277330306792417224490123542568),(558,132506252288176),(560,131957033337000),(562,2596413379568870830008062401961998),(567,63),(578,125359158403281),(579,307042076882487431396084695084),(580,13429788193594314162220),(581,76473450479738995382894798),(582,1058442681200779432),(586,15975159617400802197518),(587,1008905284121591904),(588,9335151511563211866284),(590,9298240006267967209642),(592,98416425255046),(594,9298240005718076661856),(598,14698029195),(599,1932087675817869326),(600,932341339932147846),(601,139103321858221),(602,9298212975317508284491),(603,131948912312401),(607,9298240006267967611082),(609,24832065637),(611,4722645732437975711782),(615,8634085135073625366571),(616,1008926723457204320),(617,108202661326189092844003375),(618,4722762847470307754006),(619,138554908508340),(624,1433769),(629,5132043909859803348068067643343020),(631,1080987069696835665),(632,16174776465),(635,8670987639222433071242),(636,16443482301),(639,11437499272096421175334),(642,38689426653311919024750614),(644,1425471),(645,28992077886),(649,11437260579666835849231),(650,4722884429266077171738),(651,14315123789751604543522),(652,14942159955973048975366),(653,15089733908562725388294),(654,62266321312731439733334087),(655,98967590600806),(656,138554573062273),(657,13245041498890371907606),(658,101716369670258),(659,3547451),(660,12987016787981636993041),(661,14647165183078376472610),(663,3514641),(664,15839617194),(665,1026919682631098536),(666,15100879001),(667,13097638680886774136866),(668,4722830383871055749134),(669,37783101309056311812931632),(670,120960977617083),(673,927840490560299086),(675,3547439),(677,255034388509275425107414999082),(680,3547447),(681,13651644576718465384498),(682,82469412519982),(685,1139543212648317098),(686,80273610948710),(687,1080926589241925649),(688,10201784459),(689,14647165200672710262850),(690,14942313105852063088706),(691,80273610948722),(692,1080944184179867760),(693,15052993570294320398402),(694,1053922586415644778),(695,1540347076943732758),(696,13892788359),(698,32342160285473544417697806),(699,1053965465825337440),(700,3481935),(701,3514703),(702,255041945181199821217651351566),(703,1085496717980573866),(705,3449175),(707,3514711),(710,3416379),(711,3416411),(712,3514715),(713,4612122917624927993888),(715,827011653689239581708784320526),(716,3514721),(717,8670987648019867975723),(718,100954161302780018401296398),(721,499769),(722,3449191),(723,11585073225236054728730),(725,5608458770086332391440),(727,14020088508102268911676),(728,3481963),(731,316947410474810426097557692478),(732,13577312604388730871887),(733,623965305889106711358218821654),(736,4722848401019082522671),(737,97318524043280),(738,3449203),(740,98967590600818),(741,1026919682966675591),(742,12322861933837510909966),(743,1026944424931451080),(744,837768498281513023),(745,837770697304768570),(747,3416445),(748,3416427),(749,837768498281513018),(750,80273610948662),(751,27918336062),(752,28186771518),(753,28455206974),(754,11745280135),(755,76170370064718250629636177),(756,15302664337),(757,11745304711),(758,1135020364117237831),(761,1080992016023011472),(762,4722884429816101527578),(765,132506252435585),(771,810742502202212376),(772,14698094739),(775,927825092632322126),(776,13208332681419566997542),(777,9298140911124588765262),(785,1080987066072694873),(786,129207784128651),(788,896344759624742151614636867626),(790,1139542659670909103),(792,927821796849270862),(793,80274080784498),(794,13577366650333239574576),(795,981883686357368922),(797,114363102478511),(800,221199),(802,16174743725),(804,1139539913509036205),(805,1135006073687965820),(807,12483674158),(808,1433739),(809,1080962878159519856),(810,111829881506892948957519927),(811,132506453811420),(813,128657558978707),(814,12322906976431257542726),(815,123709285842998),(816,103364026327180),(817,125356742115463),(819,198094285300995605387404460046),(835,837753100084912186),(845,1053927534754840682),(847,12349464721),(848,8855274878243026100282),(857,316946806011882599434980302862),(858,9298212975316300472413),(859,1008889886260535383),(860,12618009843414642122777),(865,279805581928444819058503049233),(867,102266125484090),(887,8264952085322104832046),(898,8855446057364291846193),(899,846761402274291851),(900,100949475365906288218857546),(901,128650578780214),(902,122407096840672632358789126),(903,2941231),(904,27717009470),(905,1974445),(906,4722803382616404246560),(907,4722803380417380991008),(908,3481959),(909,38689869460746876463071270),(910,12322906976431257542670),(911,1026940026280878283),(912,4612194984016132833342),(913,11142297321521979711530),(914,28723642430),(915,1441961),(917,10268819591),(918,125359426838732),(919,11142315338119512449038),(920,96768768532615),(921,896306371543924372040243961903),(922,98967590600790),(923,132506252411087),(924,13892968602),(925,108203104088588605979025455),(926,16980385965),(927,12323069112615382417487),(928,13892968595),(929,3449143),(930,1008886590141939808),(931,837749804301860922),(933,12765709902292852490266),(934,936862535235526801),(935,132506520920271),(936,138554573168849),(937,16980345005),(938,1053944579802652841),(939,1139543212648267957),(940,13355929156955920621615),(941,3481903),(942,4722848401019082498074),(943,1026944424327389391),(945,1794198),(946,6774785364839402055363476773617711),(947,113813011087535),(948,1080981022584717456),(949,120960977436812),(950,16980418780),(951,2810191),(952,1433773),(953,16979976365),(954,2028466290842674116885172300431366),(955,120407731691654),(956,13892796555),(957,8458391268877788209022059355234330),(958,13651671607113128214578),(959,1058471271858905295),(960,1053965468308422745),(961,1008889887065841751),(962,139100570378413),(963,14698070163),(964,1026919682966675598),(965,16174776493),(966,103365435662481),(967,8634062595088545005674),(968,4722780864068645797914),(969,11437499272096421175318),(970,1085491219147604166),(971,1794190),(972,128655276998762),(973,1532057),(974,132503232192566),(975,76171219020309195453202601),(976,6862873421734660751393),(977,119852807610407),(978,8855491099955487432747),(979,1228947),(980,1080977166776803382),(981,8633913992245169840270),(982,98967925956662),(983,3416435),(984,11474154062865580212238),(985,227),(986,84122774093878),(987,91277847263391892178780174),(988,13356040359),(989,13208332681418425950255),(990,13892763783),(991,15772434571),(992,129207784259693),(993,1058466322848465038),(994,1187942),(995,835600),(996,1053944575104409658),(997,10268844167),(998,13355924648408021327914),(999,13651108582383788974135),(1000,12322888959833724805134),(1001,38689205292378635322466321),(1002,11208343687),(1006,1482928),(1007,9298240006267967250602),(1009,1163403),(1010,13892763793),(1012,15101264077),(1013,11745435801),(1015,125359426830543),(1017,109412398870107956041179215),(1018,1507501),(1019,125359426855066),(1020,15101296841),(1021,13892796561),(1022,15680196381248863199246),(1026,4722803382616941117472),(1027,4722645736836559159318),(1028,13892722715),(1029,4612122917624525439038),(1030,2028466291749516060052333485178886),(1031,123709555286161),(1032,2072752),(1033,132506990739625),(1034,13356005721448725102666),(1038,1053941280395296874),(1039,123709353853068),(1040,12349415569),(1041,2072760),(1042,927840490828922958),(1043,8265123242997524987979),(1044,1532088),(1046,113254932537383),(1047,466993),(1048,8296332496021207130562548075782162),(1049,499761),(1051,12617998506),(1052,1139543212648112304),(1053,114363102478536),(1054,132507057660088),(1055,16979959953),(1057,1163287),(1059,8670996659067816632520),(1061,1974441),(1062,11142887295272188502030),(1063,109412398870107956040917039),(1064,8707921672962785788108),(1065,12013715603),(1066,12617900177),(1067,12617883793),(1068,12550815898),(1071,1228939),(1072,37783101309046415067316241),(1073,120960977633482),(1074,11745312913),(1075,1261583),(1076,76171182131347190535807180),(1077,12617908281),(1078,1914089222441812010),(1080,16617195862012337906097615151594356742),(1081,2028466291749552967052931537059858),(1083,187),(1085,1085497267669303441),(1086,125359426830481),(1087,221207),(1088,16174768301),(1090,1085496718383251629),(1091,1384593),(1092,1540145),(1093,16980541533),(1096,100949475365900790123339790),(1097,2072805),(1098,132506722107537),(1099,76170370100764090078830625),(1100,8657977441),(1101,129207382007947),(1102,12349448337),(1103,16174743697),(1104,139104597319868),(1105,1540249),(1107,103366643843242),(1108,995414277253963912),(1109,851282596235378746),(1111,16980385993),(1112,14698537105),(1113,125359426871513),(1114,76473450479738993033724076),(1115,129207784562827),(1116,123709018407026),(1117,9298212957725321977899),(1118,127557845844085),(1119,1053946227929063530),(1121,837768498012889146),(1122,12349464745),(1123,16980459745),(1125,100949475365906288218857486),(1126,203417369329699),(1127,76473450479738993235148974),(1128,14698537099),(1129,16175112400),(1130,11437814574651831443511),(1131,125359426765000),(1132,79167991635984),(1133,125359426830536),(1134,131948911910951),(1136,1974386),(1138,1026922431678636204),(1139,9298239976027773534337),(1140,1135039059909247105),(1143,1139531664621772981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404417,get4 s2404417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b02073c1450acd 0x3bc19a407180e2 0x1c942bd824f0642 0x634158831d05c2) (w 0x32435c80d50e2e 0x1a74323861f0f06 0x1c942c3867f0dd6 0x9a436f86c10226)) (q (w 0x1b0400f80e30e06 0x1b4406280cf00e2 0x1c608186970cca 0x12c022837101fd) (w 0x3dc1ca863300fe 0xf5c03886090f2e 0x33e3c186c0818b 0xc6438a8717018a))) (q (q (w 0x44c44c801f0816 0x70401c84bc818b 0x61444a40398386 0x159a071c1f5051a) (w 0x27401c80310c12 0x13c43ee80e30b92 0xf3437f84ad03ea 0x1c406283330672)) (q (w 0x3dc3fb40398632 0xe436f86ed013b 0x2c4096403980e2 0x1ecc16240b1820a) (w 0xe435781030dda 0x83c02e40c580e2 0x38e37d869703be 0x226437a80bb0221)))) (q (q (q (w 0x1bec0c9867f0dbe 0x76c02e40bb8d2e 0x3ec21281ab0182 0x1bfc05d834d084e) (w 0x31437d869701c6 0x1abc03881030cca 0x22c4038405d8072 0x17430180390d5e)) (q (w 0x5d4161845a8073 0x68c001834a80bb 0x1944073400380ea 0xdea038c0390bd6) (w 0xb4a05dc3330552 0x1492062c4e70182 0xa2c14481e103ca 0x31601c80c504ba))) (q (q (w 0x157a071c8390305 0x39e01c85c303d6 0x1c5c038840b019d 0x7e44c801f0226) (w 0xd0c357874d0c05 0x1c619980390672 0x12e40bd87dd0371 0xe4067c4bb03ce)) (q (w 0x75c44387b881f7 0xce403886af00e6 0xe430180fb0dfe 0x1c600f80e70666) (w 0x1c41a180cf0dfd 0x7c07383330072 0xc8419988d6803f 0x203407780c5007e))))) (q (q (q (q (w 0xaac1b083690eea 0x32426a83990562 0x1b7c37686eb0c8e 0x160c38186d1003e) (w 0x44c2f185790bc2 0x9c41fe403f8182 0x1bfc2e484070e06 0x10c40f581e503c2)) (q (w 0x1bec01c811303b6 0x1c9c2e440718666 0x31601c87dd0ee6 0x1b0435780c90a09) (w 0xe7c20882c10c3e 0x1b7c37a81130dda 0x31446d80c1003e 0x1c400f86df0dda))) (q (q (w 0x7c45c86de80e3 0x7ac22e407180e2 0x1c414d80a2818b 0x33e376801f0dbe) (w 0xb5c43183d701f1 0xabc1fb831f0da2 0xccc1a486af0d82 0x1c0c06286ff019e)) (q (w 0x1bd400f86df0072 0x16f4038829d0df6 0x1c942bd87110baa 0x7c36f88c70226) (w 0x31445780c0818b 0x1c600f86df00e2 0xbdc42884fb0389 0x30400187f907ca)))) (q (q (q (w 0xa6c01c87b30dda 0x30600f86df0692 0x4bc17080eb0f21 0x15ec02d8061063e) (w 0x1b0439282af0d66 0x44c37586470da2 0x1aca030c2bb0dea 0x12fc36083c710ce)) (q (w 0x1bd4089806107ca 0xd5c37f83330f66 0xd6430183490d5e 0x1b7c3fc83d70182) (w 0xa6c0518071003e 0x18600f86df0dda 0x20440f282130b91 0xe4376864907ea))) (q (q (w 0x30600f86df0f66 0xbbc30f803f0d5d 0x1cb41da877f05fa 0x89436084e5073e) (w 0x172434b82390512 0x7940f081a108c2 0x1c401c86ed03d6 0x7e00f86df00c2)) (q (w 0xa34011819d11c9 0x7c39380390dda 0x19fc03080710182 0x8041b284c8803f) (w 0x16cc2da83910ac6 0x5cc2518489051e 0xaf402080150362 0x151c22681cf098e)))))) (q (q (q (q (q (w 0x1ebc2f187190a16 0x10ac18883010bbe 0xfe1d9865c8073 0x7ac0f2862d0501) (w 0x9aa030c2670516 0x19ca030c0610332 0x1b12038c67d0a22 0x1a8a060c6cf0a22)) (q (w 0x19cc2fc86dd0d86 0x31627786590db2 0x33e30e80c90cf9 0x5043d28511099d) (w 0x144409140e78c9e 0xfcc1a980b681f7 0x1b6c37286570207 0x8b2089c6f901f6))) (q (q (w 0x81428384ff010a 0x15042a2852f0e86 0x7c378884d02c6 0x20740f885ff00c6) (w 0xa343fa828904e2 0xbb4355867b032a 0x1bf4372802d0666 0x21607d86db0a1a)) (q (w 0x186c042873d0f31 0x143437e80470d26 0x21607d86db0226 0x1bf404283b505f5) (w 0x3ec36d81130a1a 0x1a2c28788ba810b 0x2140c981c701ce 0x1584010807e81cf)))) (q (q (q (w 0x15d203fc12d025e 0x18c00f801106ce 0xfc434483550be2 0xccc34783d707ca) (w 0x1c743b780988247 0x32400f88630d12 0x1c7c03180110c1a 0x17c43b4839f076a)) (q (w 0xccc09183410846 0x504176802d0d0a 0x2140c9840d0d1e 0x137c4144123808e) (w 0x5ee18d81dc82e7 0x19f4300806305fd 0x32431041838632 0x4428685bb0d02))) (q (q (w 0x61425b8182830b 0x1e7c14641838022 0x148c269418583e6 0x181c21581630192) (w 0x8e411f830f0a3e 0x109a0c6c507045e 0xa3427c84e5059e 0x10842be41958512)) (q (w 0x3c28f8063032a 0x227c0ed826105aa 0x22040c6828d0512 0x964412400f91c2) (w 0x48c0428185001e 0x440b987371102 0x54413188a6801f 0x13e40c084e4830b))))) (q (q (q (q (w 0x23a41468289032a 0x14343004185830a 0x143433e41998c0a 0x614211419d8d02) (w 0x48c0b9800f0312 0x1a141cf8736801f 0x1c642c384d30132 0x16a20b9c54d0a9e)) (q (w 0xbc11082b30036 0x227c09d85f100be 0x8bc1188233040e 0x3240b9822b045a) (w 0x64c341868d0a0e 0xccc2be401b82c6 0x17c4342842900c6 0x227c0ed8737032a))) (q (q (w 0x1834208823f076a 0x904344884b0036 0x64c34888e10d1e 0x1a5447087c90022) (w 0x3c20688bb0a1a 0x3e04281930246 0x6e24b850f0c95 0x22040a0884b04b2)) (q (w 0x99c1ad88a6805f 0x3c073802f0a42 0x143c37b400f8312 0x98400d402f8db2) (w 0x3ec36d405f84c6 0x1c8c387873a810b 0x19cc287868081cf 0x11441c9801081f7)))) (q (q (q (w 0x14fc3d7842b0992 0x15043a1822d0b4a 0x48e0b185070e46 0x86c3ce854b0a3d) (w 0x7e40078507045e 0xa240f781f303b6 0x686286862082e7 0x2be05788530415)) (q (w 0xa2447481b5106e 0x11c057417382e6 0x2be14581730512 0x5ce37b850d0de5) (w 0x2bc132821d0419 0x1a2c2878698815f 0x1c8c41784fe8347 0x15642ab875b0e86))) (q (q (w 0x6c60b18205048e 0x1d6c3a18513039d 0x73628385590aae 0x30c02d87b10455) (w 0x92c075812d025e 0x141c146822f039a 0x212c02f81a302c6 0x3ee00780fb04ba)) (q (w 0x3ec0dd826f0035 0x6a017c02f1096 0x944017884b0f16 0x8f40d883e2805f) (w 0x3ee12e800f11c2 0x87c07d823d1155 0x6ac32b40fb851a 0x99407d41a387d2))))))) (q (q (q (q (q (q (w 0x984425851e81f7 0x68c39b41ab84c6 0x12f422f851e8347 0x1c7423c833304e6) (w 0x68c3548063056a 0x15642bc85b10fba 0x90410286cb048e 0x17f434886790de2)) (q (w 0x97400788e10dc6 0x3ee01780fb0356 0xa34412818d0021 0xbc40e88e10346) (w 0x6340e1887a831b 0x212c01780fb0fba 0x94428f40fb8516 0x3ec0f781f3031b))) (q (q (w 0x58c128879c8347 0x19b20d5c0fb0346 0xb5c16f82a90f2a 0x90423684510ce2) (w 0x19dc33d86790e16 0x1f3431b41b191c2 0x70e2fd8259104a 0x13941d882eb0cad)) (q (w 0x8e40aa8289044a 0x176c274811a839b 0x1e540e181cd0c96 0x114422982d70552) (w 0x10ac073846d08d2 0x169429f85d911c2 0x68c28381c90a82 0x17642d281b10226)))) (q (q (q (w 0x6ac0e4853f0a82 0x7bc0f9849f0a0e 0x3c07d802f03b6 0x69c165402f8282) (w 0x1a54288868a81cf 0x44e474828881f7 0x46e37e850d0df1 0x984474882111cd)) (q (w 0x143436741a384c6 0x46c16f84b5034f 0x6ae260801e8237 0x67406780c90341) (w 0x194c28884968343 0x48e10281228363 0x48c36c85110de5 0x71c05780e701f6))) (q (q (w 0xbc00781db003e 0x5f425981f68387 0x70c0e6c2890393 0x147a0e1c1c7005e) (w 0xa2411c85db0246 0x39c0e181ed03e2 0x3c0e381db003e 0x212057c28b015e)) (q (w 0x722073c0af07f2 0x39c14582890682 0x71c05786e5010a 0xf841a04085805e) (w 0x73414540af805a 0x21433b8071015e 0x21613b802f038e 0x39e0f681a30225))))) (q (q (q (q (w 0x44e47483df11cd 0x135a091c88703da 0x60421184e507e6 0x46a0e1c28d0347) (w 0x1fc031866701ee 0x70c20f82c102f6 0x76c05b83330a6a 0x141c1e4828d029e)) (q (w 0x204290800f038e 0x726017808504a2 0x199c08d83e70ed5 0x207c3af81dd00c6) (w 0xa2c19981db037a 0x23a40a98273016e 0x148400785070392 0x239a007c02f010a))) (q (q (w 0x46e0aa814f02a6 0x148400781990bd2 0x1a62007c085005e 0x1b4a017c6950a1a) (w 0x14640b74085834e 0x58407780ed0316 0x8b41248247042e 0x154429387af04ba)) (q (w 0x160409f82970512 0x264202822f0b12 0x3b610285070266 0x48c13781c303ed) (w 0x71c144828d0fea 0x3be0ce80ed073e 0x62414581bf08e5 0x394126825d05ae)))) (q (q (q (w 0x1fa091c2050b4e 0x48c07583b70fde 0x153c2a485910b1a 0x3bc11788e90452) (w 0x141c10280ed073e 0x46c0ce800f038e 0x3b6042801f0342 0x3be157838104f9)) (q (w 0x7741a784dd0be5 0x6740e3845301de 0xe1c47484e481df 0x109c0c2875f033e) (w 0x108a091c11b0846 0x8bc14484e509f2 0xe742c485510456 0x3bc09181dd055e))) (q (q (w 0x58c00780110a0e 0x39c0c140ef833a 0x8ac117828d03b6 0x211c2c481dd0aa2) (w 0xe7c1d583b10132 0x141c0b9816301de 0xd9c0d0819d0816 0x3c08d8011003e)) (q (w 0x44076802f010a 0x108c27d84ea805f 0x6b424984910e5a 0x1ecc0e3802d05da) (w 0x1db2016c02f001e 0xb6017802d07f2 0x110408d83e509f9 0x1c7c012402f8886)))))) (q (q (q (q (q (w 0x2bc17684230ed2 0x9601783e5021a 0xe6c03187fd0b09 0xe7c19982af0332) (w 0x108c212817b0682 0x5cc00881a107ce 0x96016802f004a 0x123c0dc800b05ed)) (q (w 0x1fa40ca88510472 0x1ecc2fd884b0e6e 0xb426d836c805b 0xd3413f402d8cae) (w 0x942fd802d11a6 0xf5c3bd4025801e 0xbe0f9837e805b 0xed445180930821))) (q (q (w 0x6c2012c025047e 0x7bc44240858472 0x8f411c801a8127 0x14402f828881cf) (w 0x39c3d981c71026 0x20f400780250282 0x146012814101ce 0x7cc00dc2510035)) (q (w 0x940a080510976 0x14422f801a80a3 0x191400dc0250282 0x3c26e809280a3) (w 0x21200dc0510036 0x124c1f74051847a 0x6c290800f04ea 0x6d4239405f804a)))) (q (q (q (w 0x16441df82d70516 0x3041b382170b8e 0x140c00f83d700be 0x9d413d84930996) (w 0x3ec008800f00e2 0x6c0128521008e 0x3c0288822801f 0x3e012801b0a42)) (q (w 0x6c200dc14106b5 0xa1c128828b03c2 0x504283800f002e 0xbec27188a0804b) (w 0x9613b80250512 0x7ac0f281e10225 0x94283800f002e 0xa343b888e8808f))) (q (q (w 0x94283800f002e 0x212c0114051808e 0x3c00b8051008e 0x6dc47240238a0e) (w 0xfa4011828d0516 0x141c007801703d6 0xa340db88e8801f 0x8c012800f0516)) (q (w 0x1eb420a400f808e 0xcf436140238cda 0x16bc1e98814804b 0x1460f48410808f) (w 0x2aa02fc00f0365 0xc82038c1bd0376 0x18c416408590e6 0x944412409391b2))))) (q (q (q (q (w 0x306007841a8157 0x129a073c00f0951 0x3c20940ed801e 0x3ee00784f281df) (w 0x2012086c00f0955 0x3c4034113801e 0x48e00787108237 0x1782099c00f0a15)) (q (w 0x3c2ef416f801e 0x5ee007872482e7 0x16da0c1c00f0bc5 0x3c38b4185801e) (w 0x666007871a832b 0x17020cec00f0e29 0x3c263419f801e 0x69e00785388343))) (q (q (w 0x17d20d8c00f0811 0x3c08841b3801e 0x37600780dc8223 0x145209bc00f026d) (w 0x3c28241b9801e 0x72600783108387 0x13520e6c00f079d 0x3c20c41cf801e)) (q (w 0x79e007828283bb 0x2a2100c00f0d65 0x3c03240a9801e 0x82e007875c80cb) (w 0x93a106c00f08c9 0x3c3e9420f801e 0xe600780388423 0x2ca007c00f007d)))) (q (q (q (w 0x5343cf403f83d6 0x60c215886c8167 0x1a4c0cc86908427 0x6bc10c81e6842b) (w 0x866099852703fe 0x1a4c348873b0cd1 0x1a2c02786848437 0x814054421d8d2a)) (q (w 0x8a6027867c8443 0x704022808b00b1 0x16608f81210256 0x39443887bd0cd9) (w 0x31c02c80eb01ae 0xe5c1cc80190186 0x5ec1b385870b22 0xa841b983850022))) (q (q (w 0xf041cf86270cea 0xed404e86710c16 0x5ba00cc4250cee 0x19e202cc0990b06) (w 0x1d7c3368011030a 0x27433884250032 0x22cc1cf83c10cee 0xf8c14540198cee)) (q (w 0x9443d6408b910e 0x4d42f782770516 0x31c1fc8672818f 0x1eb2063c2690c16) (w 0x9dc411828b11de 0x9dc11340e5818e 0x182c3a983fa823f 0x4d408f86728243)))))))) (q (q (q (q (q (q (q (w 0x3942f780c70242 0x23c39540c79046 0x109c45482d1006e 0xde29a83b5047e) (w 0x1eb2047c7b501c1 0x14c04780e5817a 0xa1204bc0970136 0x244029808f022e)) (q (w 0x22413787ac80a7 0x39433b80e9090a 0x14e04b8053012a 0x2e4035806d0bb9) (w 0x14c035808e80db 0xc3a029c05300da 0xedc1fd406b82fa 0x12402b405380a6))) (q (q (w 0x2fc05c82a70bba 0x1261f18677023a 0x12418780bd0075 0xcc018803501ae) (w 0xd60298087011a 0xce029803307c5 0x4ac06c87070f69 0xd4029803101ae)) (q (w 0x1de42ee40338066 0x51401ac57101ae 0x12610086788077 0xdfc029c1f30cfa) (w 0x16c022811d07c6 0xf0407987e30cde 0xcc2f7803b0cda 0x7411f80e08077)))) (q (q (q (w 0xec3da85dd0262 0x43c451401d828a 0xee3da812d003a 0xa24146805307c5) (w 0x18c096866f01b6 0xec32880f30c9a 0x7401985ef0782 0x7405c80350cda)) (q (w 0xce33b85e8803b 0xd6145872707c5 0x79432680230091 0x44038865f061e) (w 0x2dc1d582c10532 0xd43ce867d0762 0xf0433b80330bde 0x5f40d14023803a))) (q (q (w 0x19dc1b185308077 0x8c01d830f037e 0x218432f4045818e 0x1a041e080450cf6) (w 0x6f40dd881f03b6 0x17bc063803b061e 0xee011867710fa 0x108c01d81030cf9)) (q (w 0x8e01a80230cee 0x4d42f787ad0115 0x7430580230ce6 0x18c100401d84a2) (w 0x197c33e86790c9a 0xfcc081866f004e 0x17bc00f80190846 0x6633b80330782))))) (q (q (q (q (w 0x8e05b82c10fdd 0x69a019c3dd0339 0x3ac0d9403b80c6 0x12602d81a6808b) (w 0x3a2029c1d90db1 0x1a2a003c0070062 0x9c424b40318f42 0x19b4114867280af)) (q (w 0x3243c9406d803a 0x5ba038c6730d16 0x16ac2fc40878b8a 0x22e28480168113) (w 0x23608281090e8d 0x6cc06e84ed03cd 0x1a3a047c20506ce 0x7e410280eb10b2))) (q (q (w 0xf5c237811b01ba 0x1a3a048c6c90cee 0x46c0fc82050202 0x185c064801f045e) (w 0x110c21f84e5047e 0x3240488422812b 0x4411f80950c2e 0x10fc272822f0cee)) (q (w 0x1742048c01f0886 0x54c0a7815504ae 0x1b22048c091012f 0xf943b6409b80b2) (w 0xf2c20f883a817f 0x11ec215846705ae 0x21a41af86e90dca 0x176435383990e9e)))) (q (q (q (w 0x5bc0b981c30b06 0x32404d80bf0c96 0x2441cf83b50c2e 0x147c0088677012e) (w 0xa7c21e8155003e 0x2461518153029e 0x1ba205fc47b0425 0x1b241af81eb008e)) (q (w 0x76411a84c9002e 0x62423886e50856 0x8140d9824701d6 0x76c12e879b0d1e) (w 0x10f411f84110512 0x1cd428f864b0882 0x4cc29385470cee 0x175c2ec816f0b8a))) (q (q (w 0x554449801f02e6 0x26a023c153029e 0xee406483a7012a 0x1cd433b80470c2e) (w 0x53c14f8155003e 0x24436b82a502a6 0x88c0bd4047812e 0x4cc04984948123)) (q (w 0x11c3af40938342 0x2e023800a812b 0x172a04bc0470909 0x11c331409b808e) (w 0x3660238252818f 0x2da06dc0470f11 0x11c29940b7808e 0x396023819a81c3)))))) (q (q (q (q (q (w 0x42a074c0470b9d 0x11c47240f3808e 0x43e023844e8217 0x17a208bc04705d9) (w 0x11c08a411f808e 0x36023800c822b 0x712090c0470589 0x11c1a0412b808e)) (q (w 0x54e0238656829f 0x28a057c047015d 0x11c07140a3808e 0x40e023810281c7) (w 0x8a04ec0470139 0x11c0034023808e 0x64c18681a0800f 0x1b6c0ed81eb002e))) (q (q (w 0x82a023c68b014e 0x125a0aac25d01d6 0x1f7414682770166 0x362059c28b0e26) (w 0x66e3ee828d0eaa 0x11c05941a38e26 0x2ce32d8826808f 0x1e403785970e8a)) (q (w 0x5ec2bd805b00ea 0x1a8c34580a70db6 0x75413681a8834f 0x564421822a8353) (w 0x29c0b787430f56 0x69a0ddc6730d16 0x11c0dd86dd00fa 0x69c36e40f581ea)))) (q (q (q (w 0x69e07a8739008e 0x1b742bd80b30b2d 0x95c030803f02f6 0x1e40378745034e) (w 0x1a8c36d805b00ea 0x3d409780f50e72 0x1d616b863a80c3 0xa3414481e500ad)) (q (w 0x18411780578f0a 0x1e401f804680f3 0x29c12b868a807f 0x139415c81308167) (w 0x114c03e822506f6 0x3b427784970666 0x7940f481e1080e 0x16f4146828903b6))) (q (q (w 0x1b7425280b30246 0x8bc03c86e1007e 0xc8a01fc6db00c2 0xa5c3e74061810a) (w 0x7c0538087052a 0x1e633588770d06 0x382042c0950359 0x5342464087836e)) (q (w 0x44c2f38700812b 0x48c2ca80c10b26 0x188c1a18088814f 0x48c2ca80a703ba) (w 0x29e24587568113 0xc941e2803d0b15 0xf603c87750752 0x4e409f86110c79))))) (q (q (q (q (w 0x38635b86ba8167 0x452060c3a70181 0x12843c340a7814e 0x1608080050012) (w 0x187436e86230421 0x3b612e82468013 0x8bc14488c50019 0x41409680c30236)) (q (w 0x1434a867d040a 0x8b207ac46f003e 0x41409680c311ba 0x19f4102816f0e86) (w 0x5c00f80050d2a 0x172002c46f01ea 0x70c11582d90742 0x1bcc46e859d04fa))) (q (q (w 0x5ec2bd86ad0dce 0x5bc3a181830e32 0x17623780790cfa 0x11bc0bd857b00c1) (w 0x19f446e822a80c3 0x3d623781330aa2 0x8c36e81350111 0x5c07a822f1046)) (q (w 0x18743fd86010e82 0x2b435f80050d9e 0x11bc0a287a70186 0x33c02e86dc8113) (w 0x16c00b811f0d7e 0x3c4044812f10ca 0x11bc0a280050d9e 0x262378008802f)))) (q (q (q (w 0x5ec2c383d50735 0xccc05b405d88de 0x16c02e83a300c2 0x5c3008009025e) (w 0x190c04f86bf019e 0x1b3c0a2861d0dce 0x3c404486ad000a 0x5e237822a8013)) (q (w 0x4ea02ec46f0459 0x11bc089406180f2 0x27e237880a8113 0x46a067c46f0b25) (w 0x11bc09140f588de 0x44e23784028203 0x5ba08ac46f0265 0x11bc0b9411b88de))) (q (q (w 0x4ce237817a8247 0x159209cc0790a35 0x1e42b5413b80f2 0x5be03c8390829b) (w 0x20c2000c0790001 0x11bc0c2417380f2 0x60e237819482f7 0x1c820c2c0790659)) (q (w 0x11bc0cc419588de 0x676237819c8333 0x6820d3c079090d 0x1e438641a188de) (w 0x13e237804e836f 0xfaa06ec46f01b9 0x11bc0e141bb88de 0x6fe03c83ec837b))))))) (q (q (q (q (q (q (w 0x7320e0c46f0391 0x11bc0e741c388de 0x72623781e6838b 0x8320c8c46f0321) (w 0x11bc02f41cd88de 0x1e4237820e80bf 0x756237853a839f 0xe603c846f0071)) (q (w 0x24a007c46f001d 0x11bc05f407988de 0x24623780908127 0x87202cc46f00b1) (w 0x11bc01940bf88de 0x79e23782128067 0x8520f9c46f0f6d 0x11bc10c41f988de))) (q (q (w 0x1b6237806c8403 0x6a047c46f011d 0x40c0a9401b84e2 0x54e10480a88207) (w 0x19f4339833f0bdd 0x5cc18181be841b 0x16b20b9c0cb071a 0x5d423e84590276)) (q (w 0x74a09dc10d01ce 0xb8c07e41758fbe 0x17f409a861881fb 0x5be0b78516837f) (w 0x5c20e9c7d50961 0xe40f3417180de 0x8461d08774841f 0x84e15784af0265)))) (q (q (q (w 0x91c097825d03a1 0x6240dc820501d6 0x46608c867c8373 0x3d20e8c69f0115) (w 0x6ce10281b30b46 0xc3408a855100b9 0x43e1a2810e842b 0xbe210cc3950f1d)) (q (w 0xe0c40e40218042 0x207210ec27304de 0x1e3402a8223871e 0x8406f4055843a) (w 0x1c34d40218fca 0x44c3554007913a 0x1c1cf80970042 0x1be408e812507ae))) (q (q (w 0xa1440e81f5017a 0x15410e878d113a 0x8dc42b881c800f 0x1e10e878d000e) (w 0x15400380b90cc1 0x6f43784007843a 0x3c43fd86ab0043 0x44064840b0f02)) (q (w 0x156003861b0cf6 0x8643668059003d 0x4433d80c900aa 0x1c30d840b0f02) (w 0x12c2b780fe800f 0xe543b1856d0186 0x3bc1eb86b50f2e 0x207401786f90686))))) (q (q (q (q (w 0x44144826f04e6 0x208c09985990b0e 0x17fc09a861b028a 0x22f407d4055800e) (w 0xa2445f825d0302 0x1541cf840f0822 0x4d430d88230dfa 0x1c2ff81230bae)) (q (w 0x17fc09a861b047e 0x5141934007800e 0x95440e40558f96 0x15b204bc02f0712) (w 0x25c35a860911a2 0xd0c35586f90ae2 0x1c0c180890676 0xa2a04bc0550bfe))) (q (q (w 0x88a05cc02f117e 0xbe01780b903de 0x1bc4262844700b9 0x139400f84cb040a) (w 0x10440ed810d08a6 0xe7c33d838b047e 0xbc37c8343012e 0x4042de80550bfe)) (q (w 0x4542a881230f5e 0x114c45e40b98d7a 0x76c102810d0392 0xd0c11f8411003e) (w 0x16f41cf802f0df2 0x19ec05c8101012e 0x1a4a017c0550bfe 0x22a017c02f10ee)))) (q (q (q (w 0x102c3c0405180a2 0x2ec0c14055805e 0x32402a8007038a 0x1aac33d802f0c36) (w 0x1af406486f1037a 0x154017861b0cf6 0x4dc006888880ab 0x105c35a845f0a7a)) (q (w 0x15b41a186f90282 0x12c02d807b0bfe 0xd7c194832f06a2 0xf5c35c80d50552) (w 0x2242c385470666 0x1c09981150306 0x154045861b0cf6 0x102c01787810d7a))) (q (q (w 0x360c581a6800f 0x1af43c080c90041 0xbc30d867b0816 0x662003c0070d56) (w 0x181a00ac013002a 0x6ac02e4021874e 0x46a017c16309a6 0x78404a404b8b06)) (q (w 0x11612e804480ab 0xce41d083a50525 0x2fc38482af059a 0x1a5434886850d1a) (w 0x1aa402786f28113 0x1ebc08c877c812b 0x11540a640978246 0x2ee12d80908173)))))) (q (q (q (q (q (w 0x2f621781390b41 0x35621b84390b71 0x11a206fc24500b9 0x209207dc18f0906) (w 0x3fe40e8637001e 0x43634480330d31 0x38a089c6a10d09 0x233c2ad88b5036a)) (q (w 0x108c40780e881c7 0x47601f808a8233 0x4640a783b101d1 0x10943fc835c81d3) (w 0x1e00386da8233 0x58c0ed886b002d 0x1fac28f412583b2 0x4de1c78771026b))) (q (q (w 0x83205ec13f0179 0x37c088413f87ae 0x97c0cf40df82c6 0x24c107411183fe) (w 0x24c15980608127 0x7e422b820703fa 0x1a340b1821b00ba 0x1a4c33486910c56)) (q (w 0x18608d85a50e86 0x1a44344817f0d09 0x17c2025c04b0127 0x963488685004a) (w 0x603480010a59 0x1a603981e90351 0x3ca0a6c3d70339 0x78c0e887dd02f2)))) (q (q (q (w 0x71c03981e903ae 0x7c40f685d2829f 0x5e00b822f051a 0x30c0c0c69102c6) (w 0x62e0a7808b0fca 0x7a0c7c1150aa2 0x30c404818f0366 0x87c072418f8fca)) (q (w 0x1cc03488550eaa 0x602034c08b03a2 0x30c03481150aa2 0x49c29b40738fca) (w 0x704235843502ae 0x4c000815b0082 0x4940ed872f0342 0x7ec101825d0516))) (q (q (w 0x64c054820b027a 0x1f9406180730442 0x15442a3831900d2 0x48c2ec81150a4e) (w 0x63c00388090102 0x61c06884b08003 0x22c2aa87410ece 0x61c3e140138632)) (q (w 0x51c2b887bd00f6 0x4c0e381210162 0x4e46883bb05e2 0x1f43a081d30f55) (w 0xccc19740698e72 0xa430680110182 0x2342b887bd00f6 0x11c382805280e7))))) (q (q (q (q (w 0x70c00840478d16 0x1ec3a386090d0e 0x1cc096812f0186 0x14e46881330b32) (w 0x97409688d50511 0x81411081af01d6 0x1cc029868a80e7 0x1c08a85270aa2)) (q (w 0x234400980690116 0xe43dd4053803e 0x1cc40e5809a8073 0x1f40bb80030286) (w 0xccc03a874a8103 0x1d6344810d0d32 0x1d404082c700d1 0x4c406181b30d16))) (q (q (w 0x1ce403e874101d6 0x39a03ac1330b22 0x1c8c1a181890f82 0x1a4407183310d2a) (w 0x151c2f8808b0f66 0x20608085bd022a 0x1c8c07383a50019 0xcfc0ef852906ee)) (q (w 0x1b2c2fb86cf0686 0xefc265888a801b 0xb5c0068367042e 0x38c00888b709ee) (w 0x4cc2cc85910f66 0x4042de81150a8e 0x118c045811b0b8a 0x3603a808109ce)))) (q (q (q (w 0x30c38280490261 0x1ecc36c821501c6 0x12634582050116 0x27a006c075001a) (w 0x13dc16b801106ce 0x43434c8333075e 0x1bda040c7b30d12 0x58c46c88dd07fe)) (q (w 0xa24022812c8137 0x13fc02e822f0186 0x1c4c0c6405d840a 0x58c3d1809b1096) (w 0x4cc2cc808100ba 0x1d404581150aa2 0x2060008053001a 0x23c32a81b706dd))) (q (q (w 0x1740b181610022 0x1a2c31c86c50dc2 0x1544231800d0102 0x408d85c5022a) (w 0x3602980750116 0x4c414880c300c1 0xc1c02d801507b2 0xcc434a81bb067e)) (q (w 0x1eec22482bd0282 0xc643e4821b0d22 0x151c09985990202 0x1a24346811b0b4a) (w 0x149c04580730be2 0x1cc34581150aa2 0x149c03a808b000e 0xca2040c1150aa2))))))))) (q (q (q (q (q (q (q (w 0x1eec22982a9082e 0x1a543e4821b0d22 0x20408683330686 0x1c039868b0be2) (w 0x154403a808b001a 0x46c2d281150a4e 0x600f80530002 0x1ce4015804d00d1)) (q (w 0x22c0238006801b 0x4bc0aa828a8057 0x7cc0d0805b03b6 0x11e0c981150a8e) (w 0x4fa026c2770255 0x14e08280b50ff6 0xcac00883330181 0x1ef403d80290c16))) (q (q (w 0x19cc02985dd0ae2 0x1c2c00f402991a2 0x166401482d70382 0x22c20680070266) (w 0xa600988d100d2 0x10410588331099 0x12042b982e70086 0x79c07d846d0a56)) (q (w 0x189c33a870b0222 0x48c2ec81150a8e 0x504340801f0cf2 0xeec18c867902ba) (w 0x1a40458047081a 0xa4009866911a2 0xa60008013000e 0x1fec0be827b03ed)))) (q (q (q (w 0x9dc06b828b09b2 0x262013c0271046 0x4430580c3074e 0x19c401385710f7a) (w 0xf6a013c673003e 0xf74019820d0666 0x19c433980270d02 0x9e09985990b0e)) (q (w 0x7fc10083bd0499 0x54a020c1150a4e 0x1040a48185036e 0x79c236847f05ca) (w 0x176431386750e16 0x19e40b2815d0246 0x22c2068047003e 0x19a40138007001a))) (q (q (w 0xc3a013c67d0ce2 0x10638982511096 0x60008029004e 0x16642bd80890021) (w 0x182430740278266 0x35417440298c62 0xe8419c82cd055e 0x3440144043874a)) (q (w 0x14e1dd85550c1e 0x142b485eb0c39 0x18242f5855c800b 0x14c00280430c32) (w 0x10e0e383bb074e 0x1bc094888701e5 0x44021818309de 0x1ecc23182f50ee6))))) (q (q (q (q (w 0x16f409985990af6 0x382021c0010202 0x23740b1804f04d2 0x174021808b105a) (w 0x118c08a8551004e 0x1342013c0010776 0x3d4061812d0bca 0xc340458057045e)) (q (w 0x81408a855100ba 0x3b2013c0270d16 0x224021c12b040a 0x15424e81890022) (w 0x15ec1dd87b308c6 0x45429381330b32 0x172029c001004e 0x1d62ae874702c6))) (q (q (w 0x13bc0a6407b872a 0x1ea040c4ad1136 0x58c04a80e10c12 0x22c008808900ba) (w 0x15ec1dd846300a6 0x4542a881330b32 0x4aa029c0010102 0x22c0ba818901da)) (q (w 0x1ecc02e8159061a 0x81408a85270aa2 0x9e01380530d16 0xa32029c1090c49) (w 0x1ee02a81eb0216 0x70c014821301c1 0x4b409780c300b6 0xe5403a8609020a)))) (q (q (q (w 0xb5c00881150aa2 0x14c03d808b09ee 0x1ec04540298f66 0x154402e830d00a7) (w 0x9c014868b022a 0x5440d240278002 0x44c0864029821e 0x1ecc02682f68113)) (q (w 0x1a243d1805c809b 0x1d204ac1150aa2 0x208c0788753018e 0x1644075816d07ae) (w 0x25408a85510266 0x1ecc3df804c8133 0xe3c39f80da8137 0x7742088613026e))) (q (q (w 0x5640b884ef033a 0x4cc2cc857b00ba 0x22400881150aa2 0x2c600080270136) (w 0x20b446e83130ded 0x166402e809502c6 0x22408a85510266 0x224058808a8113)) (q (w 0x22600080270136 0x16c01e82bf0fa1 0x33406480cb0262 0xabc0bd83790186) (w 0x441b3821702fe 0x18e436286d90d46 0x171404486d50d16 0x46c2bd85870b22)))))) (q (q (q (q (q (w 0xf601380010266 0x27c06680cb0421 0x1a640498337019e 0x4cc2c38685021a) (w 0x46c2e28367119a 0x1f1c19d80328113 0x1740b1882d0dee 0x22c26180950112)) (q (w 0x46c03d85510b8a 0x1ecc0538011022a 0x23c43f809080f7 0x1a8c3708367055e) (w 0x1ec34586c50db2 0x9c01e80a70022 0xdf2013c7b30002 0x1dcc24c865b008a))) (q (q (w 0x65c0b7403d883a 0x1ac431480fb099a 0x1324265836b007a 0x59c2a9808b098a) (w 0x1cc02e842b02be 0x1aa4352862f040a 0x45429385510d0a 0x48c2ec811b0b8a)) (q (w 0x5405d403d8022 0xe940b9830305c6 0xabc38488cb059a 0x1a4434a80bf0226) (w 0x4cc2cc857b0d1a 0x5608d85a50166 0x76c02d87d10275 0x8bc075828d025e)))) (q (q (q (w 0xe940b987930366 0xce406a82cd06ee 0x4cc2cc857b009e 0x4042de81150aa2) (w 0x1ae420e8004808b 0x22c02283d5012e 0xf4059801500e6 0x4cc2c380070022)) (q (w 0x169408a85270aa2 0x5601380010236 0x64c42780390eb1 0x1b642bb808b061a) (w 0x1a2c31c86dd007e 0x46c2d280070daa 0x9c00a81230bb2 0x1f74043828a802b))) (q (q (w 0x4201cc1eb075a 0x22c34286910362 0x22c039884b0072 0x1544293884b0072) (w 0x66a01fc007022a 0x401f404583d6 0x1bba00ac015004e 0xe2409a40278fd6)) (q (w 0x9e0e38026807f 0x31441f8383092d 0x242013c389004e 0x64405e80cd005e) (w 0x58c15784d300ca 0x169408a855108c6 0x5400f402f8236 0x13e0ed8078802b))))) (q (q (q (q (w 0x11a03cc163008d 0xa2a03dc685105a 0x208c13b810700d6 0x1ea40ce83d70ea6) (w 0x1ae00a80010ce6 0x3dc2ee82790259 0x19cc0368081072a 0x1b4019867080db)) (q (w 0x19cc3d4806b0d02 0x540208001002a 0x19bc200808a8067 0x1c9c44381e50bde) (w 0x19b433c801b061e 0xf5c3a981330af6 0x50433987a9033a 0x6e00080150066))) (q (q (w 0x19b40ea81db0069 0xcc00386730cfa 0x5400d86810002 0x82405280a8806b) (w 0x3f40238111030a 0x19e4385808b01f6 0x171433a884b0072 0xd409185d90236)) (q (w 0x19b4334801b0d02 0x400a8033000e 0x1dcc01f4001803e 0x11c16481ba802b) (w 0x37200dc1150a8e 0xbbc08c402d805a 0x108a019c0e907ca 0x21201ac3b5006e)))) (q (q (q (w 0xde3b481190922 0x6b417b84fb0255 0x3ac06e403f8006 0x22c03f80950083) (w 0x1ecc01b83d7007e 0xab408b80110066 0xce00f80af006a 0xde30680c90125)) (q (w 0x52a019c033118d 0x1824045841d0bd6 0x11e19e8194807f 0x22a00dc1630035) (w 0x11c2f8406b83d2 0x3a023c6990d0a 0x1ac42f686d3067a 0x19442b4400f8c0a))) (q (q (w 0x4dc04540098012 0x17c4198803a80db 0xee0b1805d0d0a 0x11d2040c75108e1) (w 0x28c21283150616 0x4401b81b90102 0x4cc2c3811f006a 0x27401181150a4e)) (q (w 0x9400840378f66 0x58c02e8695023e 0x4542a880370116 0x23a012c01f0046) (w 0xd4008807f01d6 0x1a440118037023e 0x9437b809d0d96 0xf43554025803e))))))) (q (q (q (q (q (q (w 0x111419e831e806b 0x11c2f882df0fe6 0x1a6434486850d26 0xccc07f40378d2a) (w 0x138412880b70ee2 0x94427087710a3a 0x3e0078700807b 0x4400d803d0115)) (q (w 0x4cc2bd811f006e 0x27401281230bb2 0x138428f401b8046 0x1ccc04582510ee2) (w 0x1b2c35486f10dee 0x8c00d86910de6 0x9409185d9013a 0xf0c32081cc8037))) (q (q (w 0x22a011c6890d26 0x7ac045402582d2 0xf6037808a806f 0x13da023c07d0115) (w 0x17ac045406f838e 0x1fe06c808a80fb 0x22a040c7710115 0x215404540858ee6)) (q (w 0x226432808a810f 0x22a048c0f30115 0x71c062409382d6 0xe001808a8137) (w 0x22a04ec1a30115 0x154045405780ae 0x1260e3804880ab 0xaa014c1c70051)))) (q (q (q (w 0x5c4045402b838e 0x1a6034808a813f 0x22a002c0050115 0x53c045400d801a) (w 0xe601c808a8147 0x22a052c41d0115 0x240454015802a 0x29e270808a8013)) (q (w 0x1d1a022c0450115 0x22e2b88145058e 0x1fa03bc07705e5 0x1ac3bb802504e2) (w 0x96044809f010e 0x52a00ac015037d 0x24c04f803d0faa 0x5e4137809080d7))) (q (q (w 0x27c01e808703a2 0x37c0e7407f80aa 0x10d405e80cd00ce 0x46c2d2806509a6) (w 0x4542a881630322 0x19e001806a80cb 0x4434580650d45 0x3ac016809480d7)) (q (w 0x48c3fd80a30316 0x4c00f81150aa2 0x944048402d8022 0x11e0238055014e) (w 0x4b420780c300b1 0xd9c16b8099077e 0x11c04a806f0092 0x1ecc091858f005a))))) (q (q (q (q (w 0x4403b8013003e 0x20fc012402d8002 0x1a540508684804b 0x7c3d9805d00de) (w 0x4cc2bd81150aa2 0xba024c14102c6 0x12434586a300ba 0xb408a855102c6)) (q (w 0x94017c7c50022 0x29c0554025895a 0x16600883170093 0x9c30a822f00e1) (w 0x9e273801100ae 0x7c01380590029 0x560a084ef00aa 0x9e08a85510075))) (q (q (w 0x7c0138269037d 0x9400a80278136 0x4cc2bd81150aa2 0x40088141005a) (w 0x96001804c802b 0x217c2b083890015 0x9441f8887005e 0x94013802d002a)) (q (w 0x440a0802d002a 0x624021400b8002 0x45424e80310a4e 0x19c00f87b3007e) (w 0x4005805500a6 0x1834068808c802b 0x16c35c812f0262 0x1a5434288cb055e)))) (q (q (q (w 0x9442a140258d16 0x1544012805d00ca 0x15ec08d8583022a 0x58c44380110266) (w 0x1742bf85da804f 0x7d400f87b30fba 0x4c2318163004e 0x221c08a85510052)) (q (w 0x1a12013c0150f8a 0x7c02e868b0eca 0x15ec08a855102c6 0x4400980150266) (w 0x3dc1e84029804e 0x18c30485cd05ae 0x1b6435485fd037e 0x4cc2bd80270052))) (q (q (w 0x4e0008013002a 0xa2412e859b048d 0x81408a8527047e 0x3bc1288020802b) (w 0x16543638015112e 0x17a00ac0110202 0x444488083088e 0x1a8c02e86550db2)) (q (w 0x1a2c36e85f90d8a 0x15442e2857b002a 0x1ecc08a811b0266 0x1fc023801f09de) (w 0xc02a8053014e 0x4c00580010022 0x6cc12888c28007 0x1f9444380eb0186)))))) (q (q (q (q (q (w 0x1d200ac01f0ff6 0xc0188571028a 0x154400a801f00ee 0x23a00ac001022a) (w 0x10b437b859f036e 0x17432a816302c2 0xd9c46680150043 0x46c04a85510b8a)) (q (w 0x2c2318011022a 0x5600f80030026 0x30c1ee80410259 0x2334010804b0d32) (w 0x4542a8809506ce 0x8600f811b0b8a 0x1b64186805d00d5 0x4542a884630d16))) (q (q (w 0x540108003002a 0x118c00580130006 0x234403440038022 0x94348400b801a) (w 0x4e01b809c801b 0x2e200ac0f70111 0xdac00282db0272 0x1ae418f843b06ea)) (q (w 0x3f426284c90896 0x29421582af02ce 0x46c2e285a50b06 0x4cc2bd81230bb2) (w 0x1b40df4005840a 0x17405980048043 0x169408a8551006a 0x8400f800b0236)))) (q (q (q (w 0x15ec006801509de 0x46c09980390b06 0x4740038011014e 0x1600180010016) (w 0x3ac06181b30095 0x8ec02d812f0262 0x7c02480970672 0x15ec08e8085008a)) (q (w 0x2c00880050266 0xedc063400d8006 0x74409880ad01a6 0x560288089007a) (w 0x1f40ed86350011 0x20432940098822 0x2444b80f904a2 0x29c00a800f09de))) (q (q (w 0x16f408e80070026 0x2c00281010baa 0x3400080110006 0x6c40398690800b) (w 0x2608a85270aa2 0x15ec20080790be1 0xf74011400b8266 0x163c03c86890d32)) (q (w 0x16c0dd400d8246 0x18406181310fca 0x1a4434a868502c6 0x50400f80730012) (w 0x45429385510a8e 0x1ec004801e801f 0xc00380051162 0x1e400b40098022))))) (q (q (q (w 0x1408a855102c6 0x1a12009c003000e 0x1a2c061800d0fca 0x243e280790026) (w 0xc0038005001e 0x13c20840098022 0x2c34881bf0326 0xc2005c01100f6)) (q (w 0xb1c2ae400d8116 0x1e40df8571028a 0x24015800b001a 0x1400081150a8e) (w 0x2001c003000e 0xcc000c003003a 0xc00d80008007 0x400c80010206))) (w 0x10ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h61 h78 h79 h96 h97 h111 h123 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1245,(R u63 Z2388 63),Z3914⟩,⟨Z353,(R u63 Z1571 63),Z2761,(R Z4049 u91 91)⟩,⟨(R u78 Z654 78),(R u34 Z1911 34),(R (R Z3226 u125 125) u128 128),Z4164⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3718,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1329 82),(R (R Z2482 u111 111) u128 128),Z3939⟩,⟨(R u1 Z417 1),(R u98 Z1739 98),Z2871,Z4104⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1982 u55 55),Z3333,(R (R u78 Z720 78) u80 80)⟩,⟨Z1064,Z2224,Z3774,Z1064⟩⟩,⟨⟨(R u1 Z207 1),(R u124 Z1440 124),(R u98 (R u82 Z2586 82) 98),Z4008⟩,⟨(R Z509 u66 66),(R u34 Z1811 34),Z2932,(R (R Z4121 u107 107) u121 121)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2028,Z3539,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1119 82),(R Z2299 u61 61),Z3830,(R u82 Z1119 82)⟩⟩,⟨⟨Z307,(R u96 Z1527 96),(R Z2696 u115 115),Z4029⟩,⟨(R Z612 u80 80),Z1867,(R u124 Z3111 124),Z4140⟩,⟨Z934,Z2065,Z3632,Z934⟩,⟨(R u96 Z1210 96),Z2356,Z3883,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1254,(R u63 Z2399 63),Z3922⟩,⟨Z382,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2779,Z4055⟩,⟨(R u79 Z659 79),(R u98 Z1932 98),(R u63 Z3246 63),(R u79 Z659 79)⟩,⟨Z1023,Z2172,Z3724,Z1023⟩⟩,⟨⟨(R u65 Z129 65),(R Z1364 u59 59),(R (R Z2487 u80 80) u128 128),(R Z3984 u91 91)⟩,⟨(R u65 Z434 65),Z1746,(R Z2883 u55 55),(R Z4108 u115 115)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z2005 u111 111) u119 119),Z3341,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1074,(R Z2249 u60 60),Z3792,Z1074⟩⟩,⟨⟨(R u65 Z232 65),(R Z1470 u61 61),Z2604,(R Z4012 u121 121)⟩,⟨Z522,(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),Z4126⟩,⟨(R u18 (R Z900 u2 2) 18),Z2042,Z3574,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1151 u55 55),Z2320,Z3847,(R Z1151 u55 55)⟩⟩,⟨⟨(R Z322 u15 15),(R u78 Z1532 78),(R (R Z2722 u55 55) u61 61),(R Z4034 u91 91)⟩,⟨(R Z617 u80 80),Z1877,Z3188,Z4146⟩,⟨Z949,Z2077,Z3639,Z949⟩,⟨(R u96 Z1216 96),Z2361,Z3895,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1288,Z2453,(R Z3929 u107 107)⟩,⟨Z395,(R u34 (R u1 Z1663 1) 34),Z2787,(R Z4059 u115 115)⟩,⟨(R u78 Z704 78),(R u98 Z1943 98),(R u63 Z3272 63),(R u78 Z704 78)⟩,⟨Z1037,Z2183,Z3739,Z1037⟩⟩,⟨⟨Z172,Z1397,Z2513,Z3994⟩,⟨(R u65 Z447 65),Z1764,Z2901,Z4113⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3471,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1089 18),(R u124 Z2266 124),Z3806,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1481,(R (R Z2620 u55 55) u59 59),Z4020⟩,⟨(R u79 Z543 79),(R u98 Z1838 98),(R Z2991 u60 60),(R Z4130 u121 121)⟩,⟨(R u82 Z910 82),Z2047,Z3579,(R u82 Z910 82)⟩,⟨Z1158,(R (R Z2326 u111 111) u125 125),Z3866,Z1158⟩⟩,⟨⟨(R u79 Z335 79),(R u96 Z1539 96),(R (R Z2748 u119 119) u125 125),(R Z4040 u91 91)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1892,(R Z3198 u61 61),(R Z4153 u115 115)⟩,⟨(R u18 Z974 18),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3661,(R u18 Z974 18)⟩,⟨(R u96 Z1225 96),Z2367,Z3902,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1306 18),Z2459,(R Z3934 u115 115)⟩,⟨(R Z403 u80 80),(R u34 (R Z1729 u2 2) 34),Z2802,Z4064⟩,⟨(R u78 Z716 78),Z1958,Z3325,(R u78 Z716 78)⟩,⟨Z1051,(R Z2193 u59 59),Z3762,Z1051⟩⟩,⟨⟨(R Z191 u66 66),(R u124 (R u96 Z1433 96) 124),(R u34 (R u18 Z2560 18) 34),Z3999⟩,⟨(R u78 Z486 78),(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R Z2909 u119 119) u128 128),(R Z4117 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2019,Z3495,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1109 82),(R Z2271 u107 107),Z3817,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1497 u95 95) u125 125),(R Z2671 u60 60),Z4025⟩,⟨Z593,Z1854,(R u124 (R u123 Z3101 123) 124),(R Z4135 u115 115)⟩,⟨Z917,Z2055,Z3594,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),Z2330,Z3875,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z343 79),(R u78 Z1545 78),Z2753,(R (R Z4044 u91 91) u115 115)⟩,⟨(R u78 Z650 78),(R Z1901 u97 97),Z3222,Z4158⟩,⟨(R u82 Z998 82),(R u34 Z2131 34),Z3684,(R u82 Z998 82)⟩,⟨Z1235,(R u78 Z2371 78),Z3909,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,(R u63 Z2390 63),(R Z3915 u121 121)⟩,⟨Z361,(R u96 Z1643 96),Z2762,Z4051⟩,⟨(R u79 Z656 79),(R u34 Z1916 34),(R (R Z3227 u125 125) u128 128),(R Z4166 u121 121)⟩,⟨(R u82 Z1010 82),(R u98 Z2157 98),Z3719,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1331 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3981⟩,⟨(R u1 Z420 1),(R u98 Z1740 98),Z2872,Z4105⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1983 u55 55),Z3335,(R (R u78 Z721 78) u80 80)⟩,⟨Z1065,Z2227,Z3786,Z1065⟩⟩,⟨⟨(R u1 Z212 1),Z1447,(R u98 (R u82 Z2587 82) 98),Z4009⟩,⟨Z512,(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),(R Z4123 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2031,Z3540,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1120 82),(R Z2300 u61 61),Z3835,(R u82 Z1120 82)⟩⟩,⟨⟨Z310,(R u96 Z1528 96),Z2700,Z4030⟩,⟨(R Z613 u80 80),Z1868,(R u124 Z3113 124),(R Z4142 u115 115)⟩,⟨Z935,Z2067,Z3633,Z935⟩,⟨Z1211,Z2357,Z3884,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1282 u91 91),Z2435,(R Z3923 u91 91)⟩,⟨Z383,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2781,Z4056⟩,⟨(R u79 Z660 79),(R u98 Z1936 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u79 Z660 79)⟩,⟨Z1025,Z2174,Z3725,Z1025⟩⟩,⟨⟨(R u65 Z130 65),(R Z1366 u59 59),Z2499,Z3985⟩,⟨(R u65 Z437 65),Z1751,(R Z2884 u55 55),Z4109⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z2006 u111 111),Z3349,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u18 Z1081 18),(R u124 Z2261 124),Z3795,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1471 u61 61),(R (R Z2615 u55 55) u59 59),Z4016⟩,⟨Z528,(R u98 Z1829 98),Z2965,(R Z4127 u115 115)⟩,⟨(R u82 Z902 82),Z2043,Z3575,(R u82 Z902 82)⟩,⟨(R Z1153 u55 55),(R (R Z2323 u111 111) u125 125),Z3848,(R Z1153 u55 55)⟩⟩,⟨⟨(R u79 Z328 79),Z1535,(R (R Z2724 u55 55) u61 61),(R Z4036 u91 91)⟩,⟨Z618,Z1880,Z3194,(R Z4147 u121 121)⟩,⟨(R (R Z967 u91 91) u115 115),Z2080,Z3641,(R (R Z967 u91 91) u115 115)⟩,⟨(R u96 Z1217 96),(R u78 Z2362 78),Z3899,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1297 18),Z2456,Z3930⟩,⟨Z398,(R u34 (R u1 Z1666 1) 34),Z2788,Z4060⟩,⟨(R u78 Z705 78),(R u98 Z1944 98),Z3317,(R u78 Z705 78)⟩,⟨Z1038,Z2185,Z3756,Z1038⟩⟩,⟨⟨Z184,Z1402,(R (R (R Z2538 u97 97) u115 115) u121 121),(R Z3995 u107 107)⟩,⟨(R u65 Z449 65),Z1766,Z2904,(R Z4114 u107 107)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2011,Z3488,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u18 Z1094 18),Z2267,Z3810,(R u18 Z1094 18)⟩⟩,⟨⟨(R u78 Z275 78),(R Z1494 u95 95),Z2647,Z4022⟩,⟨(R (R Z562 u91 91) u107 107),(R u98 Z1839 98),(R u124 Z3003 124),Z4132⟩,⟨(R u82 Z912 82),Z2051,Z3585,(R u82 Z912 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2327 u125 125),Z3868,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R u96 (R u78 Z1540 78) 96),(R (R Z2750 u119 119) u125 125),(R Z4041 u91 91)⟩,⟨(R u79 (R u78 Z646 78) 79),Z1894,(R Z3200 u61 61),(R Z4154 u115 115)⟩,⟨(R u18 Z983 18),Z2117,Z3665,(R u18 Z983 18)⟩,⟨(R u96 Z1226 96),(R u78 Z2368 78),Z3906,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨Z113,(R u82 Z1316 82),Z2460,Z3935⟩,⟨(R Z404 u80 80),(R u98 Z1735 98),Z2804,(R Z4081 u107 107)⟩,⟨(R u78 Z717 78),Z1959,Z3327,(R u78 Z717 78)⟩,⟨Z1052,(R Z2195 u59 59),Z3763,Z1052⟩⟩,⟨⟨Z194,(R u96 Z1437 96),(R u34 (R u18 Z2561 18) 34),Z4000⟩,⟨(R u78 Z491 78),Z1799,(R (R Z2910 u119 119) u128 128),(R (R Z4118 u107 107) u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,Z3496,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),Z2276,Z3823,(R u82 Z1113 82)⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),(R Z2673 u60 60),Z4026⟩,⟨Z594,Z1855,(R u124 (R u123 Z3105 123) 124),Z4136⟩,⟨Z922,Z2057,Z3596,Z922⟩,⟨Z1182,Z2331,Z3880,Z1182⟩⟩,⟨⟨(R u79 Z344 79),(R u78 Z1546 78),Z2755,(R Z4045 u91 91)⟩,⟨(R u78 Z651 78),(R Z1903 u97 97),Z3223,(R Z4159 u121 121)⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3686,(R u82 Z1000 82)⟩,⟨Z1236,(R u78 Z2374 78),Z3911,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,(R u63 Z2394 63),Z3917⟩,⟨Z378,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2776,Z4053⟩,⟨(R u79 Z657 79),(R u34 Z1917 34),(R u63 Z3235 63),(R u79 Z657 79)⟩,⟨(R u82 Z1011 82),(R u98 Z2158 98),Z3721,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1332 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3982⟩,⟨(R u1 Z424 1),(R u98 Z1742 98),(R Z2880 u55 55),Z4106⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1984 u55 55),Z3337,(R (R u78 Z723 78) u80 80)⟩,⟨Z1070,Z2228,Z3787,Z1070⟩⟩,⟨⟨(R u65 Z221 65),Z1464,Z2597,Z4010⟩,⟨Z515,(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z4124⟩,⟨(R u82 (R u65 Z864 65) 82),Z2039,Z3542,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1126,(R Z2302 u61 61),Z3837,Z1126⟩⟩,⟨⟨Z316,(R u96 (R u78 Z1529 78) 96),Z2719,(R Z4031 u121 121)⟩,⟨(R Z614 u80 80),Z1872,(R (R u124 Z3123 124) u128 128),Z4144⟩,⟨Z936,Z2074,Z3635,Z936⟩,⟨(R u96 Z1213 96),Z2358,Z3885,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1283 u91 91) u121 121),Z2446,Z3924⟩,⟨Z385,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2782,Z4057⟩,⟨Z663,(R u98 Z1937 98),(R u63 Z3266 63),Z663⟩,⟨Z1027,Z2179,Z3733,Z1027⟩⟩,⟨⟨Z139,(R Z1367 u59 59),Z2511,Z3986⟩,⟨(R u65 Z443 65),Z1754,Z2897,Z4110⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z2008 u111 111) u119 119),Z3384,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1083 18),Z2262,Z3799,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1473 u61 61),(R (R Z2616 u55 55) u59 59),(R Z4017 u91 91)⟩,⟨Z532,(R u98 Z1836 98),Z2972,Z4128⟩,⟨(R u82 Z906 82),Z2045,Z3577,(R u82 Z906 82)⟩,⟨(R Z1154 u55 55),(R Z2324 u111 111),Z3854,(R Z1154 u55 55)⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1536 78),(R (R Z2726 u55 55) u61 61),(R Z4038 u91 91)⟩,⟨Z637,Z1881,Z3196,(R Z4148 u121 121)⟩,⟨Z970,Z2083,Z3642,Z970⟩,⟨(R u96 Z1222 96),Z2363,Z3900,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1299 18),Z2457,Z3931⟩,⟨(R Z400 u80 80),(R u34 (R u1 Z1668 1) 34),Z2793,Z4061⟩,⟨(R u78 Z707 78),(R u98 Z1948 98),Z3318,(R u78 Z707 78)⟩,⟨Z1039,Z2188,Z3758,Z1039⟩⟩,⟨⟨Z185,(R (R Z1420 u32 32) u60 60),(R u34 (R u18 Z2551 18) 34),(R Z3996 u107 107)⟩,⟨(R u65 Z450 65),Z1768,(R (R Z2906 u119 119) u128 128),(R Z4115 u107 107)⟩,⟨Z795,Z2013,Z3491,Z795⟩,⟨(R u82 Z1103 82),(R u124 Z2268 124),Z3813,(R u82 Z1103 82)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1495 u95 95) u125 125),Z2653,(R Z4023 u107 107)⟩,⟨Z571,(R u98 Z1841 98),(R u124 Z3004 124),Z4133⟩,⟨(R u82 Z914 82),Z2052,Z3591,(R u82 Z914 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3873,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z340 79),(R u96 Z1541 96),(R Z2751 u125 125),(R Z4042 u91 91)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1898,(R Z3201 u61 61),(R (R Z4155 u115 115) u121 121)⟩,⟨(R u18 Z985 18),(R u34 Z2125 34),Z3682,(R u18 Z985 18)⟩,⟨(R u96 Z1228 96),Z2369,(R Z3907 u107 107),(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1319 82),Z2461,Z3936⟩,⟨(R Z405 u80 80),(R u98 Z1736 98),Z2805,(R Z4097 u121 121)⟩,⟨(R (R u78 Z718 78) u80 80),Z1965,Z3328,(R (R u78 Z718 78) u80 80)⟩,⟨Z1053,(R Z2196 u59 59),Z3765,Z1053⟩⟩,⟨⟨(R u1 Z205 1),(R u124 (R u96 Z1438 96) 124),(R u98 (R u82 Z2577 82) 98),(R Z4005 u115 115)⟩,⟨(R u78 Z497 78),(R u34 Z1802 34),(R Z2911 u128 128),(R Z4119 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2021,Z3536,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1114 82),Z2294,Z3826,(R u82 Z1114 82)⟩⟩,⟨⟨Z303,Z1500,(R u124 Z2690 124),Z4027⟩,⟨Z595,Z1860,(R u124 (R u123 Z3106 123) 124),Z4137⟩,⟨Z924,Z2060,Z3613,Z924⟩,⟨Z1186,Z2332,Z3881,Z1186⟩⟩,⟨⟨(R u79 Z346 79),(R u63 Z1566 63),Z2756,(R Z4046 u91 91)⟩,⟨(R u78 Z652 78),Z1905,(R (R Z3224 u125 125) u128 128),Z4161⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3697,(R u82 Z1007 82)⟩,⟨Z1239,(R u78 Z2375 78),(R Z3912 u115 115),Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1251,(R u63 Z2396 63),Z3921⟩,⟨Z380,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2778,(R Z4054 u107 107)⟩,⟨(R u79 Z658 79),(R u34 Z1922 34),(R u63 Z3236 63),(R u79 Z658 79)⟩,⟨(R u82 Z1012 82),(R u98 Z2160 98),Z3722,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1363 u59 59),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3983 u91 91)⟩,⟨(R u1 Z426 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2881 u55 55),Z4107⟩,⟨(R u79 Z761 79),Z1988,Z3339,(R u79 Z761 79)⟩,⟨Z1072,Z2230,Z3789,Z1072⟩⟩,⟨⟨(R u65 Z231 65),(R Z1469 u61 61),Z2598,(R Z4011 u121 121)⟩,⟨Z516,(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61),Z4125⟩,⟨(R u82 (R u65 Z866 65) 82),Z2040,Z3543,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1129,Z2311,Z3840,Z1129⟩⟩,⟨⟨Z319,(R u96 Z1530 96),(R (R Z2721 u55 55) u61 61),Z4033⟩,⟨(R Z616 u80 80),Z1874,Z3177,Z4145⟩,⟨Z937,Z2076,Z3637,Z937⟩,⟨Z1215,(R u78 Z2359 78),Z3886,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1285 u91 91) u121 121),Z2448,Z3928⟩,⟨Z386,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2783,Z4058⟩,⟨(R u78 Z703 78),(R u98 Z1942 98),(R u63 Z3267 63),(R u78 Z703 78)⟩,⟨Z1032,Z2181,Z3735,Z1032⟩⟩,⟨⟨Z146,Z1394,Z2512,Z3993⟩,⟨(R u65 Z446 65),Z1763,Z2898,(R Z4111 u121 121)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z2009 u111 111) u119 119),Z3397,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R u124 Z2265 124),Z3803,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1478,(R (R Z2619 u55 55) u59 59),Z4018⟩,⟨(R u79 Z539 79),(R u98 Z1837 98),(R Z2989 u60 60),Z4129⟩,⟨(R u82 Z909 82),Z2046,Z3578,(R u82 Z909 82)⟩,⟨(R Z1155 u55 55),(R (R Z2325 u111 111) u125 125),Z3861,(R Z1155 u55 55)⟩⟩,⟨⟨(R u79 Z334 79),(R u96 (R u78 Z1538 78) 96),(R (R Z2747 u119 119) u125 125),(R (R Z4039 u91 91) u107 107)⟩,⟨Z638,Z1886,Z3197,Z4152⟩,⟨(R u18 Z972 18),Z2086,Z3644,(R u18 Z972 18)⟩,⟨(R u96 Z1223 96),(R u78 Z2365 78),(R Z3901 u91 91),(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1303 18),Z2458,Z3933⟩,⟨(R Z401 u80 80),(R u34 (R u1 Z1669 1) 34),Z2794,(R Z4062 u121 121)⟩,⟨(R u78 Z714 78),(R u98 Z1949 98),Z3319,(R u78 Z714 78)⟩,⟨Z1043,(R Z2191 u59 59),Z3759,Z1043⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1432 96),(R u34 (R u18 Z2557 18) 34),Z3998⟩,⟨(R u65 Z452 65),Z1779,(R (R Z2907 u119 119) u128 128),(R Z4116 u107 107)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2016,Z3493,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u82 Z1107 82),(R u124 Z2269 124),Z3816,(R u82 Z1107 82)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1496 u95 95) u125 125),Z2654,Z4024⟩,⟨Z573,Z1852,(R Z3016 u121 121),Z4134⟩,⟨(R u82 (R Z916 u66 66) 82),Z2054,Z3593,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2329,Z3874,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z341 79),(R u96 (R u78 Z1542 78) 96),(R (R Z2752 u119 119) u125 125),(R Z4043 u91 91)⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1900 u97 97),Z3221,(R Z4157 u115 115)⟩,⟨(R u82 Z997 82),(R u34 Z2128 34),Z3683,(R u82 Z997 82)⟩,⟨Z1231,(R u78 Z2370 78),Z3908,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1325 82),Z2472,(R Z3937 u121 121)⟩,⟨Z406,(R u98 Z1737 98),Z2859,(R Z4103 u107 107)⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1979 u55 55),Z3331,(R (R u78 Z719 78) u80 80)⟩,⟨Z1058,Z2223,Z3773,Z1058⟩⟩,⟨⟨(R u1 Z206 1),(R u124 (R u96 Z1439 96) 124),(R u98 (R u82 Z2583 82) 98),(R Z4006 u115 115)⟩,⟨(R u78 Z498 78),(R u34 Z1810 34),Z2920,(R Z4120 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2025,Z3538,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1115 82),(R Z2297 u61 61),Z3829,(R u82 Z1115 82)⟩⟩,⟨⟨Z306,Z1507,(R u124 Z2691 124),(R Z4028 u115 115)⟩,⟨Z600,Z1866,(R u124 (R u123 Z3107 123) 124),(R Z4138 u121 121)⟩,⟨Z926,Z2064,Z3620,Z926⟩,⟨Z1192,Z2341,Z3882,Z1192⟩⟩,⟨⟨Z349,(R u63 Z1568 63),Z2757,(R (R Z4047 u91 91) u121 121)⟩,⟨(R u78 Z653 78),(R u34 Z1910 34),(R (R Z3225 u125 125) u128 128),(R Z4162 u121 121)⟩,⟨(R u82 Z1008 82),(R u98 Z2151 98),Z3716,(R u82 Z1008 82)⟩,⟨Z1242,(R u63 Z2385 63),Z3913,Z1242⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
