import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2457737 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 12885450816) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 15906218155) (lf 132506252353743) (lf 8389566525)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 1396146674501828646) (lf 123709622509769) (lf 3178821)) (node (lf 86322065875085) (lf 68723839311901) (lf 15101272225) (lf 3506557)) (node (lf 123705863938193) (lf 14564335817) (lf 1080994218402152652) (lf 119857371365406))) (node (node (node (lf 11342651529) (lf 15033172035) (lf 11342651529) (lf 11342651529)) (lf 35737416572945) (lf 133605361377491) (lf 3187075)) (node (lf 47832447049751) (lf 35737953558569) (lf 6241869899) (lf 3277139)) (node (lf 1302559) (lf 1441187618644951072) (lf 2007269) (lf 131951059927056)) (node (lf 1482925) (lf 128656686547147) (lf 1085497268139327664) (lf 15704342563))) (node (node (node (lf 43432789811215) (lf 123159664394326) (lf 43432789811215) (lf 43432789811215)) (lf 8855301943827497320616) (lf 14832836821) (lf 3424537)) (node (lf 119307280507029) (lf 106115288703129) (lf 68725987057755) (lf 3539297)) (node (lf 35736342749213) (lf 1679561) (lf 62129454243881) (lf 126454038577176)) (node (lf 15503646887) (lf 15906513101) (lf 136905641320661) (lf 16241770610))) (node (node (node (lf 97316511015053) (lf 14630748250) (lf 97316511015053) (lf 97316511015053)) (lf 7852204085) (lf 118761685827734) (lf 3309863)) (node (lf 32437673615379) (lf 103916399583387) (lf 1008927827197329612) (lf 3482023)) (node (lf 53330676293657) (lf 127008023109831) (lf 1925227) (lf 123155772080156)) (node (lf 15637749897) (lf 53331750412365) (lf 16712016089) (lf 136351656640566)))) (node (node (node (node (lf 1630345) (lf 123158187999296) (lf 1630345) (lf 1630345)) (lf 12684992653) (lf 132505178579089) (lf 68727329366077)) (node (node (lf 10182981059645553156114) (lf 133056611369066) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101717107957927) (lf 119311441666201) (lf 3342661)) (node (lf 121506572230797) (lf 103916399665309) (lf 106994141370980030466244642) (lf 86871082516496)) (node (lf 123708011454617) (lf 14564270217) (lf 62129454063665) (lf 126454441230366))) (node (node (node (lf 1812062219) (lf 16241279043) (lf 1812062219) (lf 1812062219)) (lf 97318524526737) (lf 133055538446547) (lf 3285391)) (node (lf 12282175639) (lf 66524279136281) (lf 6107521051) (lf 3424599)) (node (lf 1288047087694561294) (lf 12953559201) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 1368103) (lf 5436448843) (lf 134706483716275) (lf 12483674170))) (node (node (node (lf 10671497359) (lf 131955757547606) (lf 10671497359) (lf 10671497359)) (lf 102816619602099) (lf 14832803989) (lf 3522845)) (node (lf 119309428007061) (lf 136901614182553) (lf 68725987057749) (lf 3342691)) (node (lf 53328528793625) (lf 125358554317000) (lf 66528037642281) (lf 136349643374616)) (node (lf 3825606697) (lf 15906480269) (lf 1117027414004498612) (lf 105565330604086))) (node (node (node (lf 114910844559501) (lf 131956428636256) (lf 114910844559501) (lf 114910844559501)) (lf 12685058227) (lf 66526426882133) (lf 3359031)) (node (lf 85232590957988797898440714) (lf 103366643761306) (lf 1008927826794610844) (lf 3252619)) (node (lf 106113677910173) (lf 1035945575865450695) (lf 129758144512202) (lf 128653330300956)) (node (lf 129205167038635) (lf 62128917192783) (lf 1024107) (lf 113262180548666)))) (node (node (node (node (lf 1368215) (lf 128655746220096) (lf 1368215) (lf 1368215)) (lf 97318524477583) (lf 8855446076609906933904) (lf 2040049)) (node (node (lf 116560313385109) (lf 136355548954736) (lf 116560313385109) (lf 116560313385109)) (lf 828762948696850582) (lf 136904298930377) (lf 3342667)) (node (lf 121506572181645) (lf 864795044787683500) (lf 133056612303075) (lf 105562780467216)) (node (lf 8265006124671490523280) (lf 50032947060747) (lf 1657386792259289136) (lf 136350046027806))) (node (node (node (lf 112710479126669) (lf 119860592590926) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 7852433491) (lf 3449251)) (node (lf 118209782210711) (lf 101717107974297) (lf 120410684874907) (lf 3391835)) (node (lf 720663361889681550) (lf 869298094524989600) (lf 128108608413863) (lf 102264782405656)) (node (lf 11745435815) (lf 7315529805) (lf 134156727894194) (lf 14362722390))) (node (node (node (lf 113810124972175) (lf 123159932829786) (lf 113810124972175) (lf 113810124972175)) (lf 102266796671155) (lf 48934106587159) (lf 3490079)) (node (lf 7969822190145161576596) (lf 9150449853405299277976) (lf 68725987057693) (lf 3506535)) (node (lf 18143888220177) (lf 56630687948871) (lf 132506789404873) (lf 11678220316)) (node (lf 11879653543) (lf 1504246261309063182) (lf 66528305946681) (lf 119858981978166))) (node (node (node (lf 7674638247921714299016) (lf 15705350250) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416622741) (lf 66526426882121) (lf 3522871)) (node (lf 120409073901723) (lf 35738222026797) (lf 1585320401323098192) (lf 3506553)) (node (lf 123705863954585) (lf 7047028807) (lf 1941613) (lf 10469998620)) (node (lf 128655344107691) (lf 62128917192777) (lf 942171) (lf 12483076154)))) (node (node (node (node (lf 22541666230281) (lf 12885917760) (lf 22541666230281) (lf 22541666230281)) (lf 96768768655502) (lf 102158438020455122562727954) (lf 1974465)) (node (node (lf 30238650343447) (lf 16644014200) (lf 30238650343447) (lf 30238650343447)) (lf 100617260679318) (lf 8265118743802991411352) (lf 3457359)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 958565) (lf 119856431841296)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 16175177905) (lf 12482723875))) (node (node (node (lf 112161729937549) (lf 133054732320846) (lf 112161729937549) (lf 112161729937549)) (lf 106114751766673) (lf 14564368595) (lf 3244303)) (node (lf 84628054252200188107210772) (lf 136902151184567) (lf 120410617757850) (lf 3440993)) (node (lf 87421510402190) (lf 811075) (lf 127008761233574) (lf 117657945423896)) (node (lf 15503532199) (lf 14832738507) (lf 68727597867123) (lf 1876142))) (node (node (node (lf 13892968591) (lf 128657491050586) (lf 13892968591) (lf 13892968591)) (lf 1482805) (lf 1540278906820018198) (lf 3260709)) (node (lf 1269787) (lf 4094124059) (lf 121510733455517) (lf 3285391)) (node (lf 53328528777233) (lf 13893181639) (lf 9150666052579048063144) (lf 10469531676)) (node (lf 11879653513) (lf 114363102478478) (lf 1693419987324829752) (lf 126456051843126))) (node (node (node (lf 1543675923) (lf 16242221170) (lf 1543675923) (lf 1543675923)) (lf 16443154581) (lf 66526963769369) (lf 3473729)) (node (lf 1286173) (lf 35738221977629) (lf 15101305049) (lf 3219847)) (node (lf 88521223381137) (lf 7047159881) (lf 68726792233005) (lf 105563719991326)) (node (lf 7315365933) (lf 114912858316945) (lf 745531) (lf 131953878499386))))) (node (node (node (node (node (lf 1171593) (lf 113262583201856) (lf 1171593) (lf 1171593)) (lf 12685025453) (lf 123709085573265) (lf 8389501021)) (node (node (lf 3422773267) (lf 136354877866086) (lf 3422773267) (lf 3422773267)) (lf 1396146674501828630) (lf 136904298930391) (lf 3227973)) (node (lf 103914386186389) (lf 106115557187765) (lf 15101206689) (lf 3383707)) (node (lf 123708011454621) (lf 15638077641) (lf 1080994218402152620) (lf 123155906297886))) (node (node (node (lf 13490135177) (lf 15435874371) (lf 13490135177) (lf 13490135177)) (lf 62126769446953) (lf 119861130461395) (lf 3195139)) (node (lf 10671562903) (lf 35737953558553) (lf 6241869851) (lf 3342675)) (node (lf 17044242358287) (lf 11806208974138999439392) (lf 1892455) (lf 133050571571216)) (node (lf 1876141) (lf 128657491853515) (lf 1990771) (lf 16107044899))) (node (node (node (lf 43432789794827) (lf 15369683030) (lf 43432789794827) (lf 43432789794827)) (lf 8855301943827363070096) (lf 16443449557) (lf 3522841)) (node (lf 119309428007063) (lf 136901614280857) (lf 53332555816989) (lf 3162467)) (node (lf 53328528793629) (lf 1745097) (lf 66527500755017) (lf 128653061865496)) (node (lf 1384489) (lf 14027432077) (lf 136905641320629) (lf 16644423800))) (node (node (node (lf 114908697059469) (lf 15369764960) (lf 114908697059469) (lf 114908697059469)) (lf 4094074901) (lf 118211594469526) (lf 3326247)) (node (lf 32437673615371) (lf 102816351084699) (lf 1008927827197329564) (lf 3506545)) (node (lf 53330676293649) (lf 14430101703) (lf 130307900334283) (lf 10469810204)) (node (lf 8560118009301034123400) (lf 62127843434573) (lf 16712016057) (lf 12214829110)))) (node (node (node (node (lf 1237135) (lf 12885729344) (lf 1237135) (lf 1237135)) (lf 15906349229) (lf 123709085524113) (lf 68727329235005)) (node (node (lf 99516339658901) (lf 136355146301546) (lf 99516339658901) (lf 99516339658901)) (lf 101717107957911) (lf 136903762043033) (lf 3211591)) (node (lf 121508719730843) (lf 103916399599773) (lf 133606435250403) (lf 11678122000)) (node (lf 123708011454609) (lf 15638012041) (lf 1657386792527921232) (lf 128653464518686))) (node (node (node (lf 5033287691) (lf 16643981379) (lf 5033287691) (lf 5033287691)) (lf 132503030849709) (lf 1744981) (lf 3293443)) (node (lf 14429659287) (lf 66524816023577) (lf 12765561280206010400794) (lf 3473751)) (node (lf 1288046537603203086) (lf 12953526449) (lf 1612345848116068390) (lf 86871619387416)) (node (lf 1324087979945549858) (lf 6241755211) (lf 134706483585203) (lf 12886327360))) (node (node (node (lf 11745239183) (lf 133055269191766) (lf 11745239183) (lf 11745239183)) (lf 133602945179827) (lf 16443416725) (lf 3359007)) (node (lf 119309428007049) (lf 7084382990303170461848) (lf 53332555767837) (lf 3359079)) (node (lf 35736342749201) (lf 1630279) (lf 108807456308923179341512744) (lf 10201563160)) (node (lf 3288670217) (lf 8707854109071898132620) (lf 1117027413064843444) (lf 12214362166))) (node (node (node (lf 114910844690577) (lf 133055940280416) (lf 114910844690577) (lf 114910844690577)) (lf 12148170901) (lf 53332287348809) (lf 3424567)) (node (lf 102815008792731) (lf 102816283967642) (lf 1843297) (lf 3375481)) (node (lf 123705863954589) (lf 1646665) (lf 129758144512170) (lf 131951865233436)) (node (lf 129205167055019) (lf 53331750412305) (lf 1024091) (lf 117660227125306)))) (node (node (node (node (lf 1630359) (lf 131954281152576) (lf 1630359) (lf 1630359)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 2040033)) (node (node (lf 116560313417877) (lf 16107143280) (lf 116560313417877) (lf 116560313417877)) (lf 101167352135846) (lf 123709622395033) (lf 3391821)) (node (lf 121508719730837) (lf 851282596235411612) (lf 827491) (lf 9664225296)) (node (lf 319523) (lf 58829979639883) (lf 16175177961) (lf 10604216350))) (node (node (node (lf 112711552868493) (lf 123159127523406) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783057) (lf 5704933397) (lf 3482023)) (node (lf 14429905047) (lf 136901614297269) (lf 120960977617098) (lf 3318163)) (node (lf 87971601793174) (lf 581699) (lf 127558852821190) (lf 105563317338136)) (node (lf 127005338443943) (lf 7315628109) (lf 134156727763122) (lf 14631157850))) (node (node (node (lf 113811198713999) (lf 14630559834) (lf 113811198713999) (lf 113811198713999)) (lf 133053122248883) (lf 1540279456911474758) (lf 3522847)) (node (lf 7969822186296669536392) (lf 1531963) (lf 123709890978005) (lf 3539303)) (node (lf 35736342732825) (lf 12027736546106405347394) (lf 132506789404841) (lf 100066027552796)) (node (lf 12416524455) (lf 1504246261309030414) (lf 1693419988130267224) (lf 123157516910646))) (node (node (node (lf 7674638256168252850316) (lf 16107044965) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16443187381) (lf 66526426882073) (lf 3350935)) (node (lf 102265185861787) (lf 35738222026781) (lf 1585320401323098144) (lf 3539321)) (node (lf 106113677910161) (lf 4899528713) (lf 68727060930667) (lf 11678236702)) (node (lf 1417261) (lf 62128917192721) (lf 942139) (lf 15369453626)))) (node (node (node (node (lf 10268844169) (lf 13825065027) (lf 10268844169) (lf 10268844169)) (lf 96218677297294) (lf 120410953392339) (lf 1843393)) (node (lf 47830836387863) (lf 1515577) (lf 9150593986187708924056) (lf 3490127)) (node (lf 8117414157133615939724) (lf 1441187618913452080) (lf 1876195) (lf 123154966773776)) (node (lf 1417385) (lf 129207314784459) (lf 16175145169) (lf 12885426211))) (node (node (node (lf 112161730035853) (lf 136353267253326) (lf 112161730035853) (lf 112161730035853)) (lf 132503030833297) (lf 14832804051) (lf 3293455)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 1810525) (lf 3473761)) (node (lf 1318945) (lf 696393) (lf 1908841) (lf 119856968712216)) (node (lf 12282355879) (lf 15906480331) (lf 68727597867093) (lf 15436464230))) (node (node (node (lf 113811198828687) (lf 131956025983066) (lf 113811198828687) (lf 113811198828687)) (lf 3825639475) (lf 118211661586583) (lf 3309861)) (node (lf 17044376608787) (lf 3959840795) (lf 121510733389981) (lf 3375473)) (node (lf 53330676293661) (lf 127008023060679) (lf 8855486620552901755048) (lf 113260167282716)) (node (lf 15637815465) (lf 114363102445710) (lf 16712114409) (lf 128655075131446))) (node (node (node (lf 1812111379) (lf 16644874360) (lf 1812111379) (lf 1812111379)) (lf 9002857885867424759956) (lf 123709622509781) (lf 3506497)) (node (lf 51131384569877) (lf 68723839311925) (lf 15101305041) (lf 3375485)) (node (lf 106113677893785) (lf 14027399367) (lf 132507057873101) (lf 10603749406)) (node (lf 11879686315) (lf 123709085573321) (lf 13946297028757492023354) (lf 133053390143546))))) (node (node (node (node (node (lf 1237129) (lf 117660629778496) (lf 1237129) (lf 1237129)) (lf 11879686285) (lf 132505178595473) (lf 8389500989)) (node (node (lf 5570256915) (lf 15436054630) (lf 5570256915) (lf 5570256915)) (lf 1396146674501730326) (lf 123709622509721) (lf 3260741)) (node (lf 121506572230805) (lf 106115557187757) (lf 1013430876934635680) (lf 83572547584016)) (node (lf 106113677861009) (lf 14027399305) (lf 1080994217999302828) (lf 10604027934))) (node (node (node (lf 92919001391241) (lf 15704342595) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 133055269994707) (lf 3227907)) (node (lf 100615985504407) (lf 66524816023607) (lf 6107586635) (lf 3359063)) (node (lf 1288047087694594070) (lf 12953559225) (lf 57731273252903) (lf 136349106503696)) (node (lf 1876149) (lf 128657491869899) (lf 7852679219) (lf 1015843))) (node (node (node (lf 1215988393138315274) (lf 126458199326806) (lf 1215988393138315274) (lf 1215988393138315274)) (lf 1466419) (lf 14564368533) (lf 3244315)) (node (lf 101715094446217) (lf 106115288604825) (lf 68725718605901) (lf 3228003)) (node (lf 18144022437905) (lf 1876169) (lf 66527500754985) (lf 131951596797976)) (node (lf 3288670247) (lf 15906611405) (lf 134706483601589) (lf 1425532))) (node (node (node (lf 97316510998665) (lf 126458870415456) (lf 97316510998665) (lf 97316510998665)) (lf 7852171285) (lf 1777753) (lf 3277107)) (node (lf 50029859659787) (lf 103366643826858) (lf 1008927827197264028) (lf 3277173)) (node (lf 88521357631641) (lf 15503843527) (lf 130307900137643) (lf 15369207836)) (node (lf 102816082665643) (lf 53331750412361) (lf 1121530463204868280) (lf 105565599039546)))) (node (node (node (node (lf 1368207) (lf 15369502784) (lf 1368207) (lf 1368207)) (lf 15906218125) (lf 132505178546321) (lf 68726792364093)) (node (node (lf 117108525703317) (lf 15704490090) (lf 117108525703317) (lf 117108525703317)) (lf 101717107859607) (lf 123709622493337) (lf 3162443)) (node (lf 121506840682645) (lf 106115557138589) (lf 128658297356515) (lf 100065222246416)) (node (lf 8265006124671624773784) (lf 8560262142083443769480) (lf 1657386792527921200) (lf 131951999451166))) (node (node (node (lf 42332338626571) (lf 1015875) (lf 42332338626571) (lf 42332338626571)) (lf 106114751783081) (lf 5973385299) (lf 3326211)) (node (lf 12282224791) (lf 66524279021593) (lf 121510733439179) (lf 3490135)) (node (lf 88521357615255) (lf 12953526433) (lf 1612345298024710182) (lf 11678187544)) (node (lf 1324114368224616482) (lf 7315497035) (lf 133605898215603) (lf 1425475))) (node (node (node (lf 13892722831) (lf 136353804124246) (lf 13892722831) (lf 13892722831)) (lf 133603213615283) (lf 9003002018649834406036) (lf 3440927)) (node (lf 6789122479188201341064) (lf 9150449853405433594024) (lf 68725987057741) (lf 3424615)) (node (lf 53328528793617) (lf 47834058006599) (lf 108807751456828358694338600) (lf 86871887822876)) (node (lf 7046832169) (lf 1695823) (lf 2039929) (lf 113261912113206))) (node (node (node (lf 6493974569610265067656) (lf 136354475212896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443154611) (lf 66526963769431) (lf 3473719)) (node (lf 120407194837147) (lf 1548349) (lf 53332555800657) (lf 3424633)) (node (lf 88521357598865) (lf 5436416071) (lf 129758144315562) (lf 133051376877596)) (node (lf 102266259734699) (lf 62127843434513) (lf 1024059) (lf 119859250413626)))) (node (node (node (node (lf 1630375) (lf 133053792796736) (lf 1630375) (lf 1630375)) (lf 96768768688294) (lf 1728595) (lf 2040001)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 101167352135830) (lf 136904298930329) (lf 3359055)) (node (lf 6936696433977169445004) (lf 864795044384964764) (lf 860261) (lf 113259361976336)) (node (lf 417827) (lf 99740291233316286277107722) (lf 132507057856689) (lf 1425443))) (node (node (node (lf 112711552966797) (lf 128656685744206) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607919) (lf 6241853525) (lf 3514795)) (node (lf 963870386419859607) (lf 106115288719529) (lf 120960977617050) (lf 3375457)) (node (lf 87971601793166) (lf 614467) (lf 127558852821158) (lf 10201096216)) (node (lf 12282306727) (lf 100344827939109294114947084) (lf 133605831098546) (lf 15033811040))) (node (node (node (lf 11745353871) (lf 15369715802) (lf 11745353871) (lf 11745353871)) (lf 133053390684339) (lf 1540279456911474710) (lf 3178789)) (node (lf 7969822190145161576584) (lf 33539064487963) (lf 123709890977997) (lf 3211625)) (node (lf 53328528777241) (lf 118211393167559) (lf 136904835915977) (lf 102265050841116)) (node (lf 15637749927) (lf 1504245711217672206) (lf 1693419988130267192) (lf 12214640694))) (node (node (node (lf 7674638256168252850312) (lf 16108003440) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058197) (lf 66526963769429) (lf 3375425)) (node (lf 119857371906203) (lf 68723839311931) (lf 1585320401323032608) (lf 3162491)) (node (lf 123705863954577) (lf 5973352521) (lf 68727060930637) (lf 100066161770526)) (node (lf 4094042157) (lf 123709085573325) (lf 876635) (lf 126456320278586)))) (node (node (node (node (lf 11342585993) (lf 14362001475) (lf 11342585993) (lf 11342585993)) (lf 1450033) (lf 133605092925651) (lf 136355549806784)) (node (lf 47832447000599) (lf 35737953558581) (lf 1794139) (lf 3539279)) (node (lf 8117414155484147122316) (lf 1441187618913452064) (lf 1908965) (lf 126453501706256)) (node (lf 1482921) (lf 129207314800843) (lf 16175145137) (lf 14630469667))) (node (node (node (lf 1171471) (lf 13825441870) (lf 1171471) (lf 1171471)) (lf 106114751733905) (lf 16443416787) (lf 3178773)) (node (lf 84122774184073) (lf 136901614297257) (lf 53332555817045) (lf 3490145)) (node (lf 18144022470681) (lf 696397) (lf 66528037642343) (lf 123155503644696)) (node (lf 127005875364007) (lf 13758980237) (lf 68727597867061) (lf 15704899690))) (node (node (node (lf 1187857) (lf 133055537627226) (lf 1187857) (lf 1187857)) (lf 7852171315) (lf 118761685926086) (lf 3326245)) (node (lf 17044376608779) (lf 103916399648939) (lf 123709890928797) (lf 3441009)) (node (lf 35736342700049) (lf 14430052551) (lf 9150634525732254580904) (lf 117658213859356)) (node (lf 12416524425) (lf 113813011087502) (lf 16712114393) (lf 131953610063926))) (node (node (node (lf 3422724115) (lf 1015909) (lf 3422724115) (lf 3422724115)) (lf 1499191) (lf 136903762043093) (lf 3522881)) (node (lf 85837127663781805736280084) (lf 35738221912093) (lf 15101304993) (lf 3391869)) (node (lf 123705863938201) (lf 14564270279) (lf 132507057873069) (lf 113260301500446)) (node (lf 12684992683) (lf 132505178595529) (lf 8389566573) (lf 136351925076026))))) (node (node (node (node (node (lf 1368201) (lf 119859653066816) (lf 1368201) (lf 1368201)) (lf 15906250925) (lf 123709085556881) (lf 8389369917)) (node (node (lf 5570453523) (lf 131957099724906) (lf 5570453523) (lf 5570453523)) (lf 1396146124410372118) (lf 136903762043081) (lf 3293509)) (node (lf 103914386186381) (lf 106115557187741) (lf 1859683) (lf 85771570872336)) (node (lf 123705863905425) (lf 15638143177) (lf 1974385) (lf 15369224222))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783085) (lf 133055538430163) (lf 3260675)) (node (lf 118208171548823) (lf 66524279136297) (lf 6107586587) (lf 3408215)) (node (lf 1288047087694594062) (lf 12953559217) (lf 1612345848116297798) (lf 9664692240)) (node (lf 125356406571176) (lf 1679437) (lf 134706483716307) (lf 12215238710))) (node (node (node (lf 1216014781417381898) (lf 128657222615126) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 92487031319405306755432466) (lf 16443482325) (lf 3326235)) (node (lf 119307280490633) (lf 136902151184537) (lf 68725718605853) (lf 3309923)) (node (lf 35736342749209) (lf 1745101) (lf 66528037642313) (lf 133051108442136)) (node (lf 3825541159) (lf 14832738445) (lf 1117027414004498644) (lf 102266795671606))) (node (node (node (lf 114908697043081) (lf 128657893703776) (lf 114908697043081) (lf 114908697043081)) (lf 12416622771) (lf 53332287348821) (lf 3309875)) (node (lf 50031738740763) (lf 103366643826842) (lf 995415378645057692) (lf 3309941)) (node (lf 88521357631633) (lf 15503909063) (lf 129207851638955) (lf 126454307012636)) (node (lf 129204361732267) (lf 62127843434569) (lf 1024115) (lf 12482797626)))) (node (node (node (node (lf 1630351) (lf 126456722931776) (lf 1630351) (lf 1630351)) (lf 97318524510375) (lf 8855446076609906966672) (lf 14020088509751603462204)) (node (node (lf 117110136316053) (lf 133057014022256) (lf 117110136316053) (lf 117110136316053)) (lf 100617327796375) (lf 136903762026649) (lf 3244363)) (node (lf 103914386137229) (lf 106115557073053) (lf 133056343867619) (lf 102264245534736)) (node (lf 8265006124671624773776) (lf 1663051) (lf 1657386792527724592) (lf 133051511095326))) (node (node (node (lf 95118293082253) (lf 117661569302606) (lf 95118293082253) (lf 95118293082253)) (lf 97318524493969) (lf 6241820755) (lf 3350935)) (node (lf 14429708439) (lf 106115288719541) (lf 121510733439131) (lf 3539287)) (node (lf 720663361889681550) (lf 12953460897) (lf 128108608643239) (lf 100065759117336)) (node (lf 100617059377319) (lf 6241787981) (lf 134156727894226) (lf 13825851470))) (node (node (node (lf 96217938927759) (lf 14362312790) (lf 96217938927759) (lf 96217938927759)) (lf 133603213631667) (lf 1761367) (lf 3473695)) (node (lf 7969714099905612644488) (lf 9150418326558640242840) (lf 53332555702301) (lf 3457383)) (node (lf 53330676293663) (lf 56630151028807) (lf 136905372803303) (lf 10469269532)) (node (lf 7046897705) (lf 1504246261309063238) (lf 66528306077753) (lf 117659958689846))) (node (node (node (lf 7674566190327676371080) (lf 15033401440) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685090997) (lf 53332287348761) (lf 3506487)) (node (lf 120409073885339) (lf 35738222026805) (lf 53332555800609) (lf 3449251)) (node (lf 106113677910169) (lf 5973286983) (lf 129207784521898) (lf 136349911810076)) (node (lf 128654538801323) (lf 62128917192781) (lf 942187) (lf 123157785346106)))) (node (node (node (node (lf 891803995751956616) (lf 136352327729216) (lf 891803995751956616) (lf 891803995751956616)) (lf 96768768688270) (lf 47834460741651) (lf 1974497)) (node (node (lf 17044108140563) (lf 16241361010) (lf 17044108140563) (lf 17044108140563)) (lf 101167352037526) (lf 136903761928345) (lf 3440975)) (node (lf 8117288054694580748428) (lf 1581121) (lf 893029) (lf 117657408552976)) (node (lf 811043) (lf 120410416455883) (lf 16175177937) (lf 12214255651))) (node (node (node (lf 94568470151309) (lf 131955220676686) (lf 94568470151309) (lf 94568470151309)) (lf 132503030849681) (lf 7852466261) (lf 3547567)) (node (lf 1253401) (lf 106115288719513) (lf 120960977551514) (lf 3408225)) (node (lf 87971601760398) (lf 680003) (lf 127558852591782) (lf 113259898847256)) (node (lf 127005875314855) (lf 14027432139) (lf 2007157) (lf 1425509))) (node (node (node (lf 13892837519) (lf 126458467762266) (lf 13892837519) (lf 13892837519)) (lf 133053390700723) (lf 1540279456911376406) (lf 3195173)) (node (lf 7969822190145161560200) (lf 4094124083) (lf 123709890977949) (lf 3309929)) (node (lf 35736342732817) (lf 127007486189767) (lf 136904835915945) (lf 105563585773596)) (node (lf 12416589993) (lf 114363102478534) (lf 1693419988130136120) (lf 15369420854))) (node (node (node (lf 7674638256168252833928) (lf 16241279077) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443220149) (lf 66526963769417) (lf 3440961)) (node (lf 119859250970779) (lf 68723570860061) (lf 1585320401054597152) (lf 3187075)) (node (lf 123708011454623) (lf 7047094345) (lf 68727060930605) (lf 102265185058846)) (node (lf 7315267629) (lf 132505178595533) (lf 876603) (lf 128655343566906)))) (node (node (node (node (lf 13490069641) (lf 14630469699) (lf 13490069641) (lf 13490069641)) (lf 62126769446957) (lf 133605361361107) (lf 3162371)) (node (lf 30238650327059) (lf 66524279136309) (lf 6241869907) (lf 3162451)) (node (lf 8117414157133615890572) (lf 1441187618913386528) (lf 1941733) (lf 128652524994576)) (node (lf 1876137) (lf 119860593524939) (lf 16174948529) (lf 15435874339))) (node (node (node (lf 17043571204107) (lf 119861129461846) (lf 17043571204107) (lf 17043571204107)) (lf 132503030800529) (lf 14295916693) (lf 3277077)) (node (lf 101715094462613) (lf 136901614297241) (lf 53332555817037) (lf 3514795)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 62129454243913) (lf 15369175064)) (node (lf 15503581351) (lf 14832771277) (lf 112434676543674628493180980) (lf 16107552880))) (node (node (node (lf 26940249612303) (lf 136354072559706) (lf 26940249612303) (lf 26940249612303)) (lf 3825639445) (lf 118761685926038) (lf 3211559)) (node (lf 32437673631771) (lf 103916399648923) (lf 123709890863261) (lf 3457393)) (node (lf 53328528744465) (lf 15503794375) (lf 9150666052578913616040) (lf 119857237147676)) (node (lf 15637881001) (lf 1712209) (lf 16712114361) (lf 133053121708086))) (node (node (node (lf 5570207763) (lf 1876092) (lf 5570207763) (lf 5570207763)) (lf 31339772698647) (lf 119311441764505) (lf 3547567)) (node (lf 88521223397525) (lf 68723839311917) (lf 15101272273) (lf 3416479)) (node (lf 106113677893777) (lf 15638012103) (lf 130307900154029) (lf 117658348077086)) (node (lf 11611234445) (lf 114912858284177) (lf 8389566557) (lf 12483264570))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eaa44dc42108b9 0xf3a44ec70b044a 0xe041a4489f87d2 0xf741bd83d89143) (w 0x229644e85909147 0x19d4453c7030d95 0x192e381864a9153 0x22b609288ab8cea)) (q (w 0x22be432853d10d9 0x492458c7030ce9 0xfe41ec40e781ce 0x18dc33e48b380a6) (w 0x19ea45ac3210cfb 0x22de32883210c6a 0x19dc45cc6ef0dd9 0x1bb437786dc9177))) (q (q (w 0x22fe2858532917b 0x1ae2460c4890691 0x231637688c38dde 0x23262eb88c789ee) (w 0x174a465c14f09ed 0x192c35a48cd8a7a 0x1ff2468c129119f 0x1baa469c85f0bf2)) (q (w 0x22e446648d58e06 0x236638186b491af 0x196a46dc8a70dd5 0xcfc0cc86870d66) (w 0x237e31986ce91bb 0x157a470c39d0965 0x108425948e383aa 0x239e00583da91cb)))) (q (q (q (w 0xf6c474c3b71141 0x23b638186da91d7 0x23be1fc83ff0691 0x86a31bc6370ca5) (w 0x1640dd88f183d6 0x23d60dd87b491e7 0xb9247bc0d905d1 0xd2c1ee48f9849e)) (q (w 0x39e05080e691f7 0x23f63b981eb0eed 0x118247fc5f910a1 0x17dc3f649018156) (w 0x23ac1ee49038bea 0x14dc0ef829291d7 0x14f44524905836e 0x53c0a5871a914b))) (q (q (w 0x24260df8536920f 0x4da485c40307b5 0xa94140490d82ea 0x244617a831a921f) (w 0x1182489c2730b95 0x1b2a48ac37b0702 0x1632365c58b11da 0x2640944917917a)) (q (w 0x99c12849198292 0x24760bb81369237 0x1d7c3ad839d0ed1 0x23a621c88e8923f) (w 0x4a2490c1bd0a69 0x1ffa491c31f1156 0x4da492c819060e 0x16c09a4927814e))))) (q (q (q (q (w 0x24ae35f86bc9253 0x24be27a892d8cf6 0x1a6a498c6e10d31 0x18c433549338d7e) (w 0x19ae46784f48c63 0x24d63f685eb0ffd 0x1a22497c92f063d 0x24de32e833f0c5e)) (q (w 0x24e626a83fb0691 0xd22460c47f1181 0x1c0c334493b87ea 0x22ee45d85d6927b) (w 0xa1449fc93d0ce9 0x250e31a866e9283 0x1aa24a2c651050a 0x252632689478dde))) (q (q (w 0x1c0c352494b88ae 0x19324a7c6eb129b 0x250c14349518c62 0x251c34b49438ca2) (w 0x1f3c152884c92a7 0x6f414c4955900a 0x1f3c23687e092af 0x253435a49598fa6)) (q (w 0x1bf637f86fc92b7 0x1a9231ac6350ca1 0xa9443646519162 0x69a458c7d31012) (w 0x21fc3e2895d844e 0x91c314866492bf 0x8b43e246298cb2 0x210c0d3495f92be)))) (q (q (q (w 0x2586340833e9087 0x19724b1c87f034d 0x16c2317c1990c5e 0x259628d865d8a42) (w 0x4e24b3c92d063d 0x7ac10a496981e2 0x25b60f5856c92d7 0x15aa4b7c05b0271)) (q (w 0x1c0c34a49718a16 0xf4c4bac6b512e7 0x1ac637f86b092ef 0x224a4bcc50b0b69) (w 0x193a4bdc8850a9e 0x25fe1e9897d9262 0x26060d985530a6d 0x24a4c1c8df0d55))) (q (q (w 0x44e13a84490226 0x1dcc3d7897f0251 0x261e4a58128930b 0x240c3fb85f910b1) (w 0x262637786969207 0x86a4c5c1bd0a6d 0x93c3bb498d837a 0x1e4c2f385ed0f1e)) (q (w 0xbd41798770931f 0x205c29e88129323 0x1f124c9c6130c2e 0x4a24cac7510602) (w 0x4140494997916e 0x9ac04949998892 0x146c29085ae9337 0x267e31986de933b)))))) (q (q (q (q (q (w 0x26863d8846d0f85 0x1d8443784c710a1 0x268e2a8838c898f 0x26960fe820b0ad9) (w 0x269e1a183470825 0x12e24d4c36507b5 0xe8a4d5c38f082a 0x59409949ad876e)) (q (w 0x66c0d082cc935f 0x12e41dc83a09363 0x77c1c649b3896a 0x26de37585d8936b) (w 0xb9a4dcc3df07b5 0x187a4ddc26704de 0x66400086550dee 0x11162228092937b))) (q (q (w 0x26fe44582a51021 0x187e310861f0001 0x7c2310c01307b5 0x10ec27449c183f6) (w 0x2716176831c9387 0x271e15182a50e91 0x27263d382a50f55 0xd224e5c0f10969)) (q (w 0xaa42eb49cd87fa 0x143e28d850e939f 0x19b24e8c057026d 0x5bc39e49d38c66) (w 0x21b413e88b10552 0x275e1ce83dc93ab 0x1a524ecc53d0bb1 0x18cc33c48ed91da)))) (q (q (q (w 0x276e0f582168c67 0x1de2319c6330dbd 0x24fc14146df854a 0x80c10b49dd863a) (w 0x74410b49df83fa 0x274e4e986ce93c3 0x10924f1c41f0965 0x8f403649e5887a)) (q (w 0x27a6117807093cf 0x1a0434fc6f70d3d 0x27b62db85d693d7 0x24e2346c6f70d19) (w 0x14ec2ec493989a6 0x27164e282e693df 0xf724f8c89d0f7d 0x140c1ed49f380ae))) (q (q (w 0x27de154881693eb 0x11824fcc0110271 0x341ed49fb86aa 0x27fe21084b893fb) (w 0x1b32500c5730b1d 0xd841ee4a038dde 0x281e26a84b6940b 0x12ca504c4d50691)) (q (w 0xbdc3ab4a0b89aa 0x4400a846285ef 0x283e2208348941b 0x24561df891508be) (w 0x117a508c05b07b1 0x235434a4a1386fa 0x28561dc84b491ab 0x118250bc1a10485))))) (q (q (q (q (w 0x23a42304a1988f6 0x11ec240834891d3 0x28761b184629437 0x1eaa50fc4b108bd) (w 0x134c5044a2180aa 0x289612182189447 0x1752513c24505d5 0xfec49d4a298b6e)) (q (w 0x24ee02d83dc87f7 0x16c2515c2770b95 0x93c14c4a2d8a0e 0x28c612782ea945f) (w 0x13ca286c51b0a19 0xd1c272496792ce 0xfcc27b44e389c6 0x28ce35f86e289cb))) (q (q (w 0x240251ac42108bd 0x111c2d74a379182 0xf5a51cc41f096a 0x1ebc1fd8a3b873a) (w 0x1ee428587bb06a2 0x135c25a4a3d8696 0xc74092899501b2 0x13ca51fc6770c9a)) (q (w 0x284c2314a4188de 0x24fe49f83209427 0x1eac3e189c90506 0x18a40cc4a438f4e) (w 0x4944a484548c53 0x49446784f2948b 0x27fc25980d90976 0x285425c4a478842)))) (q (q (q (w 0x292604d8124942b 0x2ea525c24f0b69 0x14da00cc019055a 0x12ca156c38306f6) (w 0x25440944a4d8742 0xc0418e4a4f8506 0x22ee45d831c94a3 0xbaa529c0f105cd)) (q (w 0x295607884b90ace 0x13da52bc97509e1 0x296e22b8a5992b6 0x14b429385410355) (w 0x124c246834894bb 0x9b413b82e4891b 0x298646784f694bf 0x1041f58a63824e))) (q (q (w 0x231e46385d894cb 0x252a533c53d08f2 0x29a6524809b08de 0x29ae03b800300e5) (w 0x86a536c36108c5 0x186c18a49e193c2 0x29c644e832094df 0x1af2539c16d026d)) (q (w 0x93c2d84a339466 0x14fc1f8858a94eb 0x59c075813494ef 0x73c1904a7980a2) (w 0x19d43d582230b1a 0x10dc49b4a7b8db6 0x1eb453d84f30332 0xfbc35a87b70f2a))))))) (q (q (q (q (q (q (w 0x119c3d8493787e2 0xe74077833f13fe 0x1f043d487b30d0e 0x17ac4ca86b30f7a) (w 0x196c2f485e70bda 0x29ec49b81990c1e 0x1edc3ca87ad0f8a 0xfc41f786fb0f56)) (q (w 0xfa43d786b509e6 0x183c130831c87e3 0x1bee37d867505f6 0x59c49bc0ed0269) (w 0x13d437d83f094f7 0xfc635a87ab0f8a 0x17ac3e084210f65 0x15f42af46fb8bce))) (q (q (w 0x29f62e285c1034e 0x13dc53fc975079d 0x2a0e17682e89503 0x13ca542c9510505) (w 0x1152461c6a91186 0x194c3528125094e 0x1b0435a867f0e06 0x11544a48128894f)) (q (w 0x29865308124950f 0x492544c3e90b15 0x2a2e050894b9296 0x14d2546c5eb0f89) (w 0xf9427b4a8f8aa6 0x2a4e1f5870a9523 0x1cb254ac1430ea1 0xaec14b4a978292)))) (q (q (q (w 0x23c0694a99836a 0x1a26344833e811f 0x49254dc5ed0f89 0x2a7606c80ef152a) (w 0x12ec26c8a9509e5 0x16140dc8a8e952b 0x5429a4a8f834e 0x29f4550c533153f)) (q (w 0x16bc2e28a8f0336 0x156a53ec3470a16 0x246c0ce85e50c22 0x23643344aa384a2) (w 0x27240a7828309e6 0x1eca46cc7a70f56 0x1b2c2934aa5951a 0x2a9e30884128d97))) (q (q (w 0x2aa604e816114b5 0x1b2a555c6130f69 0x1ab2556c53d07d2 0x17b43d44aaf8d7e) (w 0x2ace2f587b29563 0x233445ec8bd0b15 0x2ad63dd87bf0a7a 0x2ade360867d14a1)) (q (w 0x13cc3d589c90ea2 0x4cc09d816f02ca 0x19c633f86709573 0x2aee22e801308bd) (w 0xf5a55ec6150f55 0xf7255fc3d9001e 0x2b0650e83630016 0x1b2a561caa90e59))))) (q (q (q (q (w 0x104c02683dd0696 0x2b1629e8abf07be 0xa6c55bcab709e5 0x156c3d585e502b6) (w 0x1ee42c2819b0c2a 0x2b1e30887c50ea2 0x2b143d783511559 0xc72556c7b50f7e)) (q (w 0x1c04293860f0b9e 0x1af435f867b0da2 0x56c3d784f306a2 0x165c3d58abf132a) (w 0x1d442b88aad0c32 0x2b1c3e187b50f8a 0x1dca2e7c7b50f76 0xa0c07887018142))) (q (q (w 0xafc33487a71546 0xfc42f287030536 0x66c0f9815b0ab6 0x18543df85850f56) (w 0x1d442b887b90c22 0x2684237872d048a 0x16cc3d885070b9e 0x111c3da8abb0b5e)) (q (w 0x12ec26c84d30882 0x2a941a384b90966 0x1efc1f48ab487e3 0x26540a788ba8b9f) (w 0x94407880ef0ee6 0x1ea2334c7ab1392 0x19a41278aa39536 0x1f0c4d085cf0c32)))) (q (q (q (w 0x15c42db85c50b82 0x2840a08a3e8b9f 0x1bb43b987510dde 0x9442ea80f101de) (w 0x1bb63d587a71392 0x14f4376824f1561 0x1ed430b861b0f7e 0x1f0c3e287b10b9e)) (q (w 0x171422185c11576 0x16d451c87af0b6e 0xfc42b1839d0b5e 0x13c21f8c7bb154a) (w 0x2ae22e7c58b1466 0x4c09c46ed8146 0x2ab62008abe947f 0x12d255ac2e303d9))) (q (q (w 0x1ad43268a95153a 0x1a9435487030dde 0x115a54ac0a108ae 0x1cb404e81551186) (w 0x12ec26c86ed0ea2 0x2a543b980f1096a 0x29f41f848c38f4e 0x1cc38543f18f72)) (q (w 0xf402f813b043a 0x1c2c028877280bf 0x54009829694fb 0x2ae60088294952b) (w 0x12cc3d94ac58526 0xd241e283bb151a 0xf4a1f8c7b907e2 0x1a5c27b858f00be)))))) (q (q (q (q (q (w 0x1c0c37786b50db6 0xfa422986a50d52 0x1aa6050812480bf 0x19fc368865314ba) (w 0x13d435e86c10d7e 0x1dcc3a884d10286 0x17b43d480f101de 0x1acc36386610a12)) (q (w 0x11ac233833f0d0e 0x1ebc1f4835100be 0x1edc3ca87ad157e 0x10542b885610b46) (w 0xe9c21087b10f76 0x15ec3df83c90782 0xf141dd84b701b2 0x1ecc20f83490f8a))) (q (q (w 0x1ed43dc83f1151a 0x1cb2329c61300bf 0x1bdc3404a5d830e 0x1424340c33f0d86) (w 0x233429383e70b76 0x1b6c37586d10b16 0x1a9435687030d7e 0xf9e1a8853d08a6)) (q (w 0xfb436385090d95 0x61c343870b0d66 0x11cc282833f0e5a 0xf9c232847108d2) (w 0x1ec455f87af06a2 0xf141e087c50df6 0x1e543d683a70776 0x15c42b085a30f6e)))) (q (q (q (w 0x14f402f83f1082a 0x1eec32987c30f7e 0xd2420f8aa487cf 0xfc41f387b90ca7) (w 0x1b9a02fc05f0c2e 0xcfc2df86870d66 0x1ab629e852687cf 0xf3a563c1870e15)) (q (w 0x75c14b4ac9871e 0x1ae44a384549597 0xd242bf81a6959b 0x15ba567c43d0b86) (w 0x2ad425b4ad183da 0xeec1e2857f0ade 0x2ad6285841f0692 0x14d2341c683067d))) (q (q (w 0x2b3c0dcc5570372 0x2a343d98ab50b62 0x17c28583f10f72 0x14cc4718538959f) (w 0x6742af8a9e91c7 0x107c55a85b10b96 0x2b3c4718a8d0f66 0x17c28583f10f72)) (q (w 0xd944fe8538956b 0xe7c56849fd8a16 0x2a842a981a7049a 0x165c4fe4acf8a16) (w 0x107c21e85b1159e 0x2ad42be857b0692 0x17c28583f10f72 0xfc615c829680bf))))) (q (q (q (q (w 0x2af22cbca970ee5 0x28bc3d349fd82c6 0x1dcc52380950132 0x17b450687a901e2) (w 0x1cb40aa8abb08ca 0x1d443e28abb0916 0x28541cd84b309b6 0x1ee41a48a8d0f66)) (q (w 0x6c0374a479556 0x2a740a1866a952f 0x1ea407887730142 0x2afc3d783e90bda) (w 0x12ec26d83bf0ea2 0x1ecc50a839b0966 0x1efc3dc83490bd6 0x2afa55ac7a70f62))) (q (q (w 0xd241fd8acf8732 0x291c55a8aaa95a3 0x282e1cd8a0a956b 0x2ad43e24ad38f66) (w 0x2b560ea855a956b 0x1cb415f80a90529 0x3c43b9814314d2 0x1ec42f687a9049e)) (q (w 0x1ee41a48a1501b2 0x1d4455f87af06a2 0xe6c25984db077e 0x1ee41a485eb0f66) (w 0x2ad43dd8a470f62 0x13c2523c7c51556 0x2b02534c45712b6 0x2aae3dc83490732)))) (q (q (q (w 0xd3c343c687067d 0x141c32d85270d66 0x16f40e485af0332 0x17642c885b70b76) (w 0x1bc436886e3119a 0x13c42bb86bd0d7e 0x7261f4853d0b9e 0x1ecc1a7c39b0965)) (q (w 0x11940e484bb0982 0x1ed455587af1576 0x1eec3db87950f5a 0x1efc3dc8349074e) (w 0x172a378ca470f86 0x2aae2d785b504da 0xd2437885eb15a5 0x26840e446f18f72))) (q (q (w 0x135455f87b50f5e 0xe6c25984bb077e 0x1eb437885eb0f66 0xe9c3dd87b70f2a) (w 0x1f0c3df87b90692 0x54c18e41c9948e 0x7243e246f18556 0x291e46285d28393)) (q (w 0x19ec51789c90639 0x2b4e0a184f2956b 0x29f60a7816314f9 0x25d61e8897509e9) (w 0x1af43d486bf1569 0x126c27980ab0bda 0x1f0c55d8a0d08ca 0x1f1418084bb0c22)))))))) (q (q (q (q (q (q (q (w 0x1ed426d875102b6 0x18643d584b309aa 0xd2454687b30736 0xcfa24dc1c90f72) (w 0x1e4219841913d6 0x3f422984570a86 0x1b4432486a50a4e 0x1ad435f867f0e06)) (q (w 0x13cc1a886bd0d82 0x1ec455f89a10f5e 0x1eac180815b0936 0x1f1430c87510f6a) (w 0x12ec26d83bf09aa 0x1eb450a84b301b2 0x141c1d385a30f6e 0x18443e1839b0ad2))) (q (q (w 0xd240e48a8d0f66 0x7263dd805f0f72 0x227a24dc97709ed 0x2aea2a1c7030d2a) (w 0xb8c55846a588fa 0x25de2b684b90d7b 0x27ae232848f1585 0x4cc25d813b09e9)) (q (w 0x2843b980f1096a 0x179414d8283012a 0x1ea412787a713d6 0x1b4429385ed0a76) (w 0x1b8435f86b50cda 0x1a5434c869b0e06 0x1ebc1a883e9113e 0x141c4bb838f073a)))) (q (q (q (w 0x16cc3e282450b5e 0x1eac35287b10b82 0x184430a87b50f7e 0x17c54687b30c26) (w 0x227a34cc1c90f76 0x28414146a594ae 0x1ea412787a713d7 0x233252bc2450bda)) (q (w 0x113246ac89f11aa 0x11ec55d444d811a 0x2b0e1cf8568956b 0x1efa56bc1a90525) (w 0x1dca56cc7bb0d5a 0x3c433689c914ae 0x1b3c3d486e1049e 0x1ebc1a88ad90bda))) (q (q (w 0x134c3e284b511c2 0x16cc3dd86170c36 0x25da367c5af0a0e 0x230a370c7af073a) (w 0xd442f687a9049e 0x1f1437088c38f66 0x16cc36787b51342 0x1a643e181c900be)) (q (w 0x1ec454687b30f76 0xfb456385048dc3 0x292c5584a5787be 0x175456c89c90a0e) (w 0x1c0c35f86eb0da2 0x14f41e786950d36 0x22ea34dc7bb0f7e 0x60423982ab132a))))) (q (q (q (q (w 0x1414385872d0276 0x1a6c1ef83ed14ae 0x185c30d87bf0f56 0x1a6e3dd83510f8a) (w 0x15742d083df1501 0x1dcc0cd8203029e 0xb9452a80ef062a 0x16d42f685670f52)) (q (w 0x72402f87b91186 0xe3c3e286990f86 0x18643d587bb06a2 0x23543df8a8d0f66) (w 0xd4434d87b51342 0x12d4470838f0f5e 0x16dc2e284470966 0x1a643e181c90dc2))) (q (q (w 0x1ec454687b30f76 0x1a6e4c486cc8abb 0x1afe3df8ad9113e 0x1ed43d788c30f89) (w 0x11042d986cf11c2 0x1ec42ae84650886 0x1a643e181c90f76 0x29822aeca8d0f66)) (q (w 0x25405787730292 0x36435f834b08c6 0x12cc25a872d071e 0xfa423284411182) (w 0xd1c3dc87af1576 0x2ad43da86990f86 0x72454687b30aba 0x1b363df85af0a0e)))) (q (q (q (w 0x1b341ce89770f89 0x16cc54687b300be 0x2642ff88d88d9b 0x3c43d386690ee6) (w 0x17b43d4824d049e 0x110446084b50e5a 0xd1c3dc8abb08ca 0x1b3430c87c5048a)) (q (w 0x1ed434c87c30b66 0x2a343d9855d156a 0x110c55d46698392 0x7242ae86690d33) (w 0x15761ef85908393 0xb9a334c4d311c1 0xfa435246cd860e 0xe7425d87af06a2))) (q (q (w 0x1a9625c84b5071e 0x2a82367c351113d 0xb8c0f6819b0abe 0x238c1b2839f096a) (w 0x16bc1a384470b82 0x1b863dc86170b6a 0x1ee437086131555 0x7244b8850b0ad2)) (q (w 0x14ec2e946e180be 0x230e3e18aa11342 0x1f142da86bd1471 0x117235ec347073e) (w 0xe7455948d586c2 0x25c43e286bd12ef 0x72402f850b0ad2 0x1bac1b388c28d7b)))))) (q (q (q (q (q (w 0xd2c44f86950e06 0x1ebc3df87b911c6 0x1a542ed8aa08d2b 0x2aaa34ac5af0b6e) (w 0xd241cc86950c22 0x1ee437087b50d7a 0x7242858569071e 0x10409341c980be)) (q (w 0x1af61a583d28d2b 0x1b86020897f024d 0x17222e3c5210b8d 0x148448945c98a42) (w 0x172e29085ca8e07 0x156a2acc51d0ab1 0x14742af455b8a3a 0x161628f85848abf))) (q (q (w 0x160a2c0c51f0b01 0x186c4c945838a3e 0x244e18b89f09187 0x152a4bfc4471455) (w 0x14642df454b8a2a 0xe5619a83948a33 0x91a2a6c5150a99 0x64c0d54247832a)) (q (w 0x106619b84188357 0xd4a0d6c1930359 0x65c28443538666 0x16fe0548a988a13) (w 0x24c4c46f1551 0x18b4000462b8c56 0x188e31180008c5b 0x2312c6250001)))) (q (q (q (w 0x19540cc40018c4e 0x195632b81988c4f 0x66232bc6590331 0x1a1419f41998cb6) (w 0xed634983b4867f 0xed22fdc6f50bf5 0x1bbc32043b58dfe 0x190e33f86428c83)) (q (w 0x1b0a324c67f0c91 0x1bdc2fd46598dee 0x188e37c86228bf7 0x1b1232ac6f90ca9) (w 0x1ba4312465b8dd2 0x19fe37486828c4b 0x195a000c6d90001 0x1b6419f46578db2))) (q (q (w 0x18ee359863a867f 0x1a1a315c6b30c55 0x19cc32346838d66 0x198e33986628c8f) (w 0x1422316c6730c59 0x1442284c5130672 0x14844bf45118a36 0x19ce0a68a648a27)) (q (w 0x149a342c51f151d 0x194c0e446879306 0x11a434146538f72 0x101c452469388e2) (w 0x61c01b46b387be 0x11cc1e585050e5a 0x7a422986b308ca 0x1ea455786dd01de))))) (q (q (q (q (w 0x2b642f686d11406 0x185c30987bf0f86 0x135425b87bb0c36 0xe6c2b485070ada) (w 0x1ec42b48a3d0f8a 0x17c55284210736 0x194c1a381c9082a 0xd9430988e2806f)) (q (w 0xd2420f839f0c2e 0x1ace1b384228ca7 0xe6c30b861311c6 0x7243dc8653068e) (w 0xdc02f850b0ad2 0x194e2f487c4806f 0xc82361c2f30639 0x7f40f746c58556))) (q (q (w 0x163a36cc2eb05ce 0x199a374c31f0c66 0xe5c55f46678c56 0x194e32987bc8ddf) (w 0x254c1ea4037806e 0x25401e84570deb 0x16c421e85b48def 0x1be64be8126887b)) (q (w 0x49c3b946ff87aa 0x260e17f862e92ff 0x264e44e8995063d 0xa5a4f8c013026d) (w 0x16dc53a4a2b8382 0x1be637c83d0947b 0x28b252ac04107da 0x3bc3d44a2d848a)))) (q (q (q (w 0x294418e875105ea 0x299604d8a4494af 0x1612547c36708c5 0x2aa62b78a998402) (w 0x27422a4ac78ad2 0x1b5e34186d695b7 0x11cc04d8145150d 0x195436a854a950f)) (q (w 0x2b7602481368a97 0x2afa56fc0f1096d 0x179c3e24ae18962 0xdc572c7c115c7) (w 0x1dcc0208a8695cf 0x2a1e0c481770e5a 0x2ba62bb857511b9 0x2bae1c780d9096d))) (q (q (w 0x2bb620a838f0965 0x1642563c39d158d 0x1cb2577c3210c66 0x5f43d5889d0d8a) (w 0x1b160c0813b0306 0x118a578c091023d 0x1ee40d34af3801e 0x2bde0b0831c95eb)) (q (w 0x240257cc2b10529 0x142c555490186ce 0x2bf6285856895f7 0x174c2ec82610a31) (w 0x2bfe1ad853684c3 0x18b20d5c1ab0a59 0x2c061e983cf0056 0x114c22b80810831))))))) (q (q (q (q (q (q (w 0x106458086a29607 0x20622984570102 0x2c1602f8551117d 0x1a840e4836b067d) (w 0x1edc2298b03082a 0x722583c7c10f5a 0x2c263dc8349083e 0x15a2585c35f117d)) (q (w 0xe52586c57b0736 0x2c3e1e983cf0056 0x165a588c3bd00dd 0x2a3a2cbc0af0156) (w 0x108455d4b138166 0x2c5e1cd8b08962b 0x22fc582855115fa 0x2bf41af805e8aa3))) (q (q (w 0x13ca58dc4ad1633 0x72258ec31d125a 0x2c7e3dc8afb0686 0xd6c45f838708b9) (w 0x940f14b218392 0x2c0658086909647 0x12dc01e838f07a1 0x2843b980f10272)) (q (w 0x2a743b94b25812a 0x115420a84b501e2 0x18dc4b9894d164a 0x2c2254ec6c10d6a) (w 0x154458c839b06be 0x8041a085848aa3 0x142c57e856f00be 0x11544a785d29633)))) (q (q (q (w 0x1dcc27880a10bfe 0x443d38139153a 0x14e429d81c1001a 0x12c4584835f117e) (w 0x10543d48b190736 0x1f0c3e28b1f0bda 0xfa428589a10f62 0x154657285510f7e)) (q (w 0x70454ec35f0a71 0x14e400689f8964b 0xe6c2588b0906be 0x2c1458c49f98a16) (w 0x2c7c2568b1b15fa 0xb9a2a8cae50aa2 0x2b342794b058b56 0x15462a88652959b))) (q (q (w 0x297c0e483430b95 0x292c2d9850d0ace 0x2a2c3d34a4b849e 0x1d443b981431496) (w 0x12cc06c80ef01e2 0x2a8c3dd8351096a 0x1ec44d08ae50aa2 0x114c21888cc9497)) (q (w 0x25cc4a688b90102 0xfa427886b50d72 0x3bc1734aa386a2 0xd0c2d984e90a26) (w 0x1ea40e4824f0682 0x1f142f485ed0f7a 0x4ca593c4eb1637 0x2a0237bc1350dee))))) (q (q (q (q (w 0x1bdc09d81671526 0x28412288d88def 0x1bdc2b3877305d6 0x12e41c786191556) (w 0xd041a184e901de 0x17b43de87a90392 0x13ac3dc87c50bd2 0x1efc59387a706a2)) (q (w 0x168c3dd84bb1546 0x1e543e187b1093a 0x2b942a88a4b0f5a 0x9dc2e546f79342) (w 0xbac2b385b111b3 0x292e12784b705ce 0x1d443b984d115a5 0x1d2549c0ef01e2))) (q (q (w 0xc7418d813b043a 0x1eac4e485d70c02 0x253437586af0cfa 0xfac385801f0c32) (w 0x2c243df803d07be 0xe6c36783d5079e 0x1f0c25b8a4b071e 0x1aac4988ae5083e)) (q (w 0x1ea454985e90f7a 0x251c35c87c50bda 0xd4437b841508a6 0x26843d885510f76) (w 0x1dcc056813295a7 0x4ec30c87ab029e 0x1dcc376872c964f 0x18643d5814f02c2)))) (q (q (q (w 0x12ec27987c5164e 0x2a8c3df89470d72 0x114c56984bb095e 0x1eec1a886f7082a) (w 0x127457285a30aa2 0x1ec43e187950f5a 0x11822a8caa51342 0x9a412946ed86ce)) (q (w 0x118237bc2eb05d2 0x1ad454949a186ba 0x25409287c50c96 0x11940e4837d08c6) (w 0x1d440a180d9162a 0x12d4078877301de 0x2a6c3d486530842 0x492329c55115ca))) (q (q (w 0x9141414a938cd6 0x289c5214aa38ce2 0x165c2d0821d0c32 0x118c1c08387012a) (w 0x159c2b1835d08ba 0x2aac27480ef13fe 0x1ef40e483410686 0x1ee43e28b1b0bd2)) (q (w 0x299a513c42109d6 0x165c3968a438552 0xd2c22e84630912 0x3bc4ff838f0d7e) (w 0x1eec55584e90a0e 0x72459083410686 0x2c6c2f487a70f7a 0x13ac3e187b90f8a)))))) (q (q (q (q (q (w 0x289c3df83e90842 0x194c54d87a915ca 0x282a2a8caa50aa2 0x1ed22cbc347084a) (w 0x114a329c5510c2e 0x264c3d546bf882a 0x1d444ca86f09327 0x1eac0ab89928de3)) (q (w 0x29724c9c70b0ea2 0x289e3d589930de2 0x1eea2b9c5730f79 0x22fc2b94a5d917e) (w 0x229444e87bb0b1e 0xf7c205838306f6 0x7a42c24573806e 0x1b163628a269537))) (q (q (w 0x1ee458c84ad15f5 0x1bcc33e86f0944f 0x119424985d90e5a 0x264c31988a4954b) (w 0x1412319c3df0816 0x1afa452c3870706 0x3bc37584b5129a 0x1cb41558aa50bb2)) (q (w 0x2b2235fc4650926 0x3bc36d84b712e6 0x14141ef86330ae6 0x1eec1a8853d0d7e) (w 0x1ec43e188a51616 0x1efc01b85ed0f52 0x17a43de86530f56 0x17ac3d985e70f82)))) (q (q (q (w 0x15ce2a887b50f8a 0x2724319c0a901a9 0x12403a46bf8536 0xc6c0a0821d0ee6) (w 0x1cb401386bf14a2 0xdc3e286f11326 0x26543a884fb09f2 0x15a235fc7ab09ae)) (q (w 0x2aac256856f1536 0x19d44538ad90a0e 0x289c3dd83510d7e 0x1ec43e187b90ae6) (w 0x17a43de85eb0f66 0xd0c1a085ed0f52 0x1f142f387c1006e 0x194c3df85510f6a))) (q (q (w 0x15ce2a887b50c36 0x27244fc87010509 0x12c40d48a4b0f4e 0x2c6457d850b153a) (w 0x1bc61a187c30f72 0x1c061f185750b15 0x1b1c20a84530d26 0x2b6428385091556)) (q (w 0x1bc43dd83510a7a 0x1ec43d687b70f72 0x17b43d485e90f7a 0xdc1a185eb0f66) (w 0x24f43e285e70f82 0x267c33a88a7129a 0x1efc2b986c50cf2 0x1f0c2a887b50ca6))))) (q (q (q (q (w 0x2c1c2dd88cc8de3 0x142436387010d26 0x1eec1a8853d15b2 0x22e44cf86f1144e) (w 0x19dc33c894d114e 0x1eb43db86c50cea 0x17ac3d987b10f86 0xdc1a185e90f7a)) (q (w 0x1ed43e285e70f82 0x15cc32987bf0aa2 0xd4458f87ba8d8b 0xfb45438985082a) (w 0x1cb4385809b0082 0x5dc0c4818b0ee6 0x1efc2b9813b0d8a 0x17a43e087bd0ca6))) (q (q (w 0x1f0c1e687b10bce 0x6263e285510f6a 0x12043e28b151565 0x1ed40c48ae5006e) (w 0x93c14941898aa2 0x136c26c83488317 0x15bc1e28a988aa3 0x1a344b045738ad2)) (q (w 0xeac346cb0f0ca7 0x1b3c23583510d8b 0x153221ac43507d2 0x2c09a46d78dae) (w 0x18443df46f18266 0xa5c1338254914b 0x15ec2b442558532 0x121c23e8348930b)))) (q (q (q (w 0x15bc2bf81ec9327 0x119c27849c98ad2 0x123c1a449f98992 0xefc4504a27892e) (w 0xbd418e48a18882 0xde40e686d69497 0xc7a36bc58b0b1e 0x94c1724a8785ea)) (q (w 0x52404d8a5a9533 0x2a9631686909537 0x1dca564c041132d 0xd0c5734ad38de2) (w 0x29c653887aa95cf 0x117258dc50b1541 0xb9258fc1c906fe 0x2c7a590c24f03d2))) (q (q (w 0x2c5c58c4b1f8842 0x2640924b178aaa 0xf141dd84b2964f 0x28ae0548a2a9653) (w 0xb9a595c3bf0691 0x17a43de4b2d849e 0x108424381c9165f 0x2b942f587b30312)) (q (w 0x149c28385689663 0xd4422986ab11be 0x10541cd8afd0f76 0x1ecc0e4805f1612) (w 0x119429d8387165e 0x2cc43d88ae50bd6 0x1dcc07886a480bf 0x72424b872d1536))))))))) (q (q (q (q (q (q (q (q (w 0x29dc32941c988ca 0x27e41d58603161e 0x267c35c86cf09e2 0x114c35589471262) (w 0x17b43d481c9082a 0x1ed43d687b707d2 0x15842f587b308ca 0x17c58d87bb06a2)) (q (w 0x2cc43d88ae50312 0x170c12685b280bf 0x62402f88a48393 0x194e4fc808080bf) (w 0x17e3e2805f165d 0x1dcc4fcc0ed0de1 0x1eac0ad814f0ea2 0x2b4a598c13b0c2a))) (q (q (w 0xd4452e4ad381de 0x11ac33f4a5d8696 0x29745878b070d1e 0x168c3d687b70ac2) (w 0x2ccc2768b069667 0x2c02276c5a314ba 0x2c1c5878453082e 0x1ad42ba8973129a)) (q (w 0x1e543d684f10b9e 0x112599c3e90f7a 0x13d431d8163029e 0x1b8c284892b0d8e) (w 0x1a342ba87010d96 0x1edc36783d30056 0x119c23583e90f5a 0x1422022c3511666)))) (q (q (q (w 0x1b6c29387010d02 0x18ee34b89731406 0x119c31d80451579 0x1eec1a88b3308d6) (w 0x1eb43db8587162e 0x1ec429d87c50b46 0x1163de87b3163e 0x253449584350ca5)) (q (w 0x162c36d86e312e6 0x1143dd860306a2 0x18443df8b1707d2 0x1edc29d8b1f0f62) (w 0x1ecc2d187950f5a 0x1163e285e90f7a 0xcf420b8aa50729 0xf4c04084530056))) (q (q (w 0x1ad44b9894d113e 0xba2015c3e909e2 0x2bd452b81e9134a 0xa6c16182c90f56) (w 0x1f142f28b310c2a 0x18ee017806c886b 0x12dc25c85a70ae5 0x2cc43d5831914ae)) (q (w 0x10d42db860f0c2a 0x19f44cf86fd0b1e 0x1f1436086bb0d6e 0x3bc09a43198b0e) (w 0x56c0a787510ee6 0xc6427a46538276 0xe3c01e85750ca6 0x1edc44f83d30d1a))))) (q (q (q (q (w 0x1eac233846b07d2 0xac237872d0c2a 0x1eb43ca85a314ba 0x17b43d48b150f62) (w 0x1ecc3e285e90f7a 0x17c3da8a8d008a 0x1d42015c18915ca 0x4ec0ad814f15a6)) (q (w 0xac49886bb09ea 0x1ea41f486150f56 0x2a343e287b30bda 0x62445281890f6a) (w 0x29dc58c87ba8057 0x267c44f868d071e 0x1ef43d687b71262 0x1e9a18cc3e90b0e))) (q (q (w 0x18bc14d829d0316 0x14b410f831d0352 0x1b5c28487ab0a82 0x1b1c30a858b0b1e) (w 0x1a243418a030db6 0x11ac277869712e6 0x19e43558b0709da 0x1eb43db83e90632)) (q (w 0x1ea42d185cd0f2a 0x132430186070bda 0x2c543d88a5d099a 0x17a43de87b30056) (w 0x17c54680450f8a 0x229457281890f6a 0x93c562402b8312 0x624309802a808b)))) (q (q (q (w 0x1440b381348057 0x62621c88e080bf 0xc6601e805712fd 0x1182276c20103d9) (w 0x2b6a277c36311ce 0x29f4329454188de 0x62622081888ca7 0x12da340c3991309)) (q (w 0x1b5e1ce88e115c2 0x364229831911f5 0xe7447084b7082a 0x1b8e46284f28633) (w 0x2b02452c0a10251 0xa6c53846fb8df6 0x1a942d385e50c2a 0xe0c1ff84e901de))) (q (q (w 0xefc4508b090686 0x1ee418c8abf0ae6 0x2c643dd87bf0f6a 0xc6601587af073a) (w 0xc64352c6531579 0x1ecc1ce86fb0f62 0x25342f685eb0f52 0x1b0435a867d0c6e)) (q (w 0xac3d787c50f6a 0x1a943d9431995ca 0x13cc2f685eb0f52 0x1ed401587af0632) (w 0x1f0c3e28b2f0f8a 0x1a961dc8a0e8633 0x1ecc597839d1631 0xac3d786fb951a)))))) (q (q (q (q (q (w 0x2b02462cae50f8a 0x2cbc473c421073a 0xac3d785eb0f66 0x2c1a47dcae50f8a) (w 0xf7c1f783d70696 0x23342fe85bb0b9e 0x1ad435c894d1172 0x25fe3d9839d0a7a)) (q (w 0xfcc1ec804d0e15 0xe744bf84f107be 0x1efc2d1802b0f5e 0x17ac59787b30f76) (w 0x1f1446288fb0f62 0xc6618c8ae50f6a 0x11237dc6fb0f89 0xa840cc47bb857e))) (q (q (w 0x15d418e8683053a 0x12e22bac6050aee 0xbb44ca80ef160a 0x15de3e285b70c1e) (w 0x162c307c3df157d 0x15d42bb84350a76 0x1eac32987bb0f4e 0x119c237872d0c2a)) (q (w 0x239c1ce87b108d6 0x17ac3de87a90f66 0x267c37e85e90bda 0x1b0435d86b70cfa) (w 0x1ebc3ca87ad0f6e 0x1f0c23287bf0056 0x1ed457283190f8a 0x15d62e085ae886b)))) (q (q (q (w 0x1ebc3d888e71565 0x15de3e28ae50056 0xffc329c35907b5 0xfe458443ff809a) (w 0xe7402683ff07b2 0xfcc4fe84f487f3 0x17ac3d983f90e16 0x1f1421a87c30f7e)) (q (w 0xac3d787b515ca 0x15da1fcc7c5165e 0x1ed418c83f908da 0x273218cc7c5165e) (w 0x22d436043f987ee 0x15de4bb8abe886b 0x15dc1fb8b091565 0x9421fbc02b0f5e))) (q (q (w 0xfdc597457784d2 0x25dc1eb43f78f8a 0xd643e2802b0f5e 0x2cbc01587af07fa) (w 0xc6457283f70f8a 0x162c51984f68633 0x1bf623684f687ef 0xf72385c34b1371)) (q (w 0x3bc558479586ca 0x12dc1ce8b2e8f53 0x1ea401587af0f8a 0x130426887b30ea2) (w 0xc6425d87b50f8a 0x1ea621c84268633 0x1ede299838711c5 0xd223ddca4709ed))))) (q (q (q (q (w 0x28cc2c848b58782 0x239e1f984e5118b 0x226a47dc30d0229 0x22a456c497786aa) (w 0xf5c28386bf0696 0x1b5c1ce8ac709fa 0x17ac37d87bd0f66 0x184c3df87c30bd2)) (q (w 0xdc1a0861b0c2e 0x2b9c1fd8ae30f82 0x1ee401587af0632 0x76c2af402b8f8a) (w 0x16ec5744319870e 0xef401c43d78b7a 0x1afe28588e289fb 0x7ac10c81bf0a19))) (q (q (w 0x1bee05781388daf 0x11823d7c4d10fc5 0xe743ed47b386c6 0x1ee62f585e90fa2) (w 0x8743dec2190f4d 0x59c3d787528f87 0x1f8a3d7c3eb0e1a 0x179c3f148a98bd2)) (q (w 0x10d621a84f691c7 0x17ac3e380f10fa1 0x1214230497f8bda 0x265602a87a6930b) (w 0x1f6a4d2c4d1156d 0x17b43e349b983d6 0x27f615587e0939b 0x1f8a519c1eb05d5)))) (q (q (q (w 0x17ac3f1497f92fe 0x15ba52bc7d1148f 0x8cc10c4a5d8a16 0x29de1ed87cc94e3) (w 0x23aa3e1c9950f85 0x28741b184610872 0x151c2a48ae894fb 0x15264ec87d88a8f)) (q (w 0x4e419780110f79 0x1ef64ca897f026a 0x2a1c50089b90f8d 0x267c3d3821b0fc6) (w 0x139436086bb0cfa 0x4d409d822507e6 0x11bc00887bd0f92 0x2bc3e780a30e5e))) (q (q (w 0x13964ca897f0272 0xe4401685790769 0xcfc32b8419098a 0x18f431f869f0c3e) (w 0x10cc03f85b90112 0x11542eb837304ca 0x22e400c80bb0172 0x1adc35c8643129a)) (q (w 0x13dc52d86c10d6a 0xfac53b401988de 0x1f84155801907be 0x13943ee86110fc6) (w 0x1f2c02e819101f2 0x4ec04a87d50f2e 0x4c3de87c9026a 0x28c39780af0f9e))))))) (q (q (q (q (q (q (w 0x13ac4ca897f0272 0xc0415583228033 0x1b043f187e10cfa 0x1ebc3ee84f30c22) (w 0xf7c1ed87cd07d2 0x4c3de87c90276 0x1f0c051872f08de 0x4e400880af0f9e)) (q (w 0x6438681670ea6 0xb64ca897f026a 0x1f2403fc301063d 0x1d4c00887c30f7a) (w 0x19f400c870d02ce 0x11bc01684f70d82 0x4d409d80a30e5e 0x25fc09c80af0f9e))) (q (q (w 0x151a00cc7e3132a 0x17642c785bb0b7a 0x19e445c899f0bae 0x1f3419183ed0cee) (w 0xc0423982ab044a 0x1f7438683db0ea6 0x140c0b587e30fc2 0x1f4c309861702ea)) (q (w 0x4c3e7872f0032 0x1e5c3e580af0146 0x4d409d81390faa 0x1ef43e4899512fe) (w 0x11e41558b1c8033 0x384071862c805b 0x137c26e83488113 0x9961cc88b282eb)))) (q (q (q (w 0xc8e174826905d5 0x16ba1b9c0ef05d1 0x8621c8c4430872 0x48c52d43b58096) (w 0x10ce11b82168247 0x15ba262c1eb05d1 0x142c1c844e58a1e 0x16e621c84228af3)) (q (w 0x28222ddc0150435 0x270410d463d8882 0x26c4c3463f8432 0x1ade11b82188d3f) (w 0x1dd23cbc1b30a69 0x5ac09a47af8032 0x16c1ed416b81d6 0x1f0e4a689b68f7b))) (q (q (w 0xe7a3eac24d05c9 0x25fe2b7856b0776 0x1e9a4c3c7d7034d 0xc344c349958466) (w 0x236c29549b7861e 0x17f446b48db8bb2 0x14f427885cf0d72 0x2bf42858aa88b9f)) (q (w 0x2a841c383489373 0x16c22bcc50b0af2 0x8524e0c24d0b86 0x3410a49d98366) (w 0x82401c4a09842e 0x261a53bc1170232 0x162a543c2c1058a 0x24cc1f183cf075a))))) (q (q (q (q (w 0xeb645386db0da2 0x179c3f7824f10d5 0x5643a643e38bda 0xd8c02683da951b) (w 0x2aa62b8858e954b 0x12d2558c01108c1 0xdf450a83490882 0xc52559c46308be)) (q (w 0x2af61018ab784d2 0x2caa4a0c9410641 0x2b1625c84b70876 0x9b41284ad386f6) (w 0xa5256cc5b50b5e 0x26b41ed4adb857e 0xf6a570c93b135b 0x287449d88e991d2))) (q (q (w 0x10842da4ae386c6 0x16bc13685b495cb 0x9442da4ae78842 0xa5a57ac42115ce) (w 0x2bc5714b05837a 0xa8c4a04ae380b6 0x2c1e05781369283 0x13b62b784ed0ad1)) (q (w 0x2b4e1ee8ad307b1 0x29b21adc35b0691 0x23a61b08a0511d2 0x28161c3837f08c1) (w 0x14e2536c20b0b09 0x14e2584c00d001e 0x2b414b4b178026 0x86c17182989633)))) (q (q (q (w 0x15ac1dd856e963b 0x2c7e1f685908777 0x248a1fbc3e907ed 0x28422a4b2b8142) (w 0x2cc60188076965f 0x20243bc814d0e21 0x281e1cd8a069667 0x15aa59ac4d109e5)) (q (w 0x284527457d8afa 0x2ce61f483d0966f 0xeec2b784b1073d 0x29b41744b3b85c6) (w 0x1792536c3bb0ad6 0x29b259ec3810706 0x2cee2d885af1676 0x2cfe39182331029))) (q (q (w 0x25725a0c879034d 0x89c5a0495d845a 0x1fcc0d34b43845a 0x2d1e07882ea968b) (w 0x2d260518055026d 0x69c5a5c1e51411 0x1e1c0d34b4d8f0e 0x2d4640681a6969f)) (q (w 0x1c0e2d8843d0e05 0x175a5a9c05513bd 0x142c29c46e38dc6 0x203c1a8880496ab) (w 0x2d66285853496af 0x8525adc26f05c9 0x2b725aec1d703a6 0x10ec211416d82da)))))) (q (q (q (q (q (w 0x2d8601180ce96bf 0x2d8e10d81e70c7d 0xba25b2c0550271 0x2d6a5b3c1e513be) (w 0x74c1094b5b84ce 0xfcc41b4b6983ae 0x130c3b84b6b87d6 0x6ec10d4b6d8982)) (q (w 0x2dc60b8813696df 0x2dce3b784790e51 0xa625bac3f314cd 0x57c5ba4b7784ce) (w 0x2de60578b6496eb 0x6ec14c4b7b81e2 0x2dfe07882e896fb 0x2e064dd825305cd))) (q (q (w 0x2db43af84d110c1 0x2e0e1a887cc96db 0x1b403a83c30075 0x35422280cc970b) (w 0x25fa222c0a30042 0x4409b497f83d6 0x2e260f5856e970f 0x139a5c5c46f14d1)) (q (w 0x131a5c6c3410686 0x6fc10c44c796da 0xed25c8cb09171f 0x7945a78b938362) (w 0x2e540258216972b 0x2e5e0258212972b 0xd225ccc22f0362 0x8625cdc4070816)))) (q (q (q (w 0x2d325cec00b0022 0x2e7e103819b0342 0x10425d0c1e70af9 0x13d2207c40f0682) (w 0x7c45ae441187d2 0x14f42c641f18336 0x114c4a983ce9747 0x2e96206834892a7)) (q (w 0x1dca5d3c0ef0969 0x155c29a4ba983ce 0x2eb62f587809757 0x2ebe3c085eb0f25) (w 0x2aaa5d8c1df052d 0x1e1c1cf83470d66 0x2d3a5d9c50b06ca 0x17141288bb11752))) (q (q (w 0xe6c1a4841f0b5e 0x540098aa11766 0x2ea6285878706be 0x2ea65d482d311f9) (w 0xd7c1a4839b0845 0x2ea42da843d06ce 0x157a5d4c50b0f0e 0x1a14550819b0afa)) (q (w 0x15ac20f85af0b8a 0x2ea41dd835f0692 0x15f65d7850b0f0e 0x2ea628584231555) (w 0x1654126821903d9 0x2bf410089b90d0a 0x10f41a38b090ade 0x2a842988ba90a16))))) (q (q (q (q (w 0x15f4285878706ce 0x16bc2e286848a63 0x19fa2cac347083e 0x114c347846908e2) (w 0x1b6c4b9894d161e 0x1c438483ed0b16 0x157c55581db082a 0x2c341e483c10f1a)) (q (w 0x242ca8349074e 0x1dfc550853b1612 0x15843c2877b0f0e 0x1e441b2877d0696) (w 0x15bc57e82010ae2 0x14c424e850b0afa 0x2a7a234c35f06ce 0x2bf41008b4f0aae))) (q (q (w 0x2eb2298c4690a16 0xd241dd85310736 0x11a42e185c10f0e 0x18442c245318a16) (w 0x16562f687768afb 0x14c63c9835f0a61 0x165628589c10b29 0x16c412885e3052d)) (q (w 0x2cea342c50b1542 0x16545a7868503d2 0x4c55085570a9e 0x142c3c98531002a) (w 0x23f2234c46906ca 0x942298c7930bda 0x1dcc0d081bd173e 0xd0c2e585b10b2b)))) (q (q (q (w 0x22fc29c81d50abe 0xeec2c281a108d2 0x1a1628585310ad6 0x15541a485950879) (w 0x22fc3c385850d0a 0xeec2b584690a72 0x22fc2c9850b0a62 0x142c298856b08d2)) (q (w 0x14c61ce83d888d3 0x164e201805307b1 0x16563bb85ed0f25 0x1cf2342c3830abd) (w 0x21b23b9c46d08e6 0x1d263b9874908de 0x213442084790e71 0xe4c44647498e92))) (q (q (w 0x219c23787428727 0x1e4423c87828ee7 0x1de439586150c36 0x2a7e23688168f0b) (w 0x2a8601080ab01a9 0x86259dc4690f1d 0x228a0eac1db03aa 0x2c9a5cfc3410746)) (q (w 0xd4452d4b27827a 0x14340d981a69753 0x12d42634bad8a36 0x58c3c14bb18976) (w 0x297a483c9070e12 0xef408d4a5f83d6 0x8e411e89869767 0x2ede04580d6976b)))))))) (q (q (q (q (q (q (q (w 0xbce179815b125d 0x24be51382c3176d 0x2b52240c4810c79 0xadc543463d8a3a) (w 0x2b564838b32950f 0x2df20b6c0a302d9 0x26745554b338166 0x2a6e2378a9a933b)) (q (w 0x1112555c00b15e5 0x6944974445833a 0x2ba628b8ae8925f 0xf5a2a3c5150a8d) (w 0x58401643d78a2e 0x2b8602d8ae0805b 0x11e3128639008d 0x18e643781430ee1))) (q (q (w 0x2df621e85cb0b61 0x12d25dcc39d0b25 0xe745694bbb8976 0x20f41f58726977b) (w 0x1c1c1f5875a977f 0xad415781a69783 0x2f1628f8ac29787 0x2f1e41e83511109)) (q (w 0x1d5a5e4c00b052d 0x2a742af4bcb82aa 0x186c3c14a9d8a6a 0x221429e8898979b) (w 0x2f460f6856a979f 0x20ca5e9c1bb1631 0x24325eac71b07da 0xeec2c2490d809e)))) (q (q (q (w 0x14f44454bd78ad6 0x21ec0d34bd99102 0x2aa64cf8aa897b7 0x21a25eec3eb1751) (w 0x7ac5044bdf8c36 0x2f8e0f3821497c3 0x1c0a5f2c3c90075 0x228425a4be7849e)) (q (w 0x2fae26f8a1a97d3 0x69a5e1c51b1785 0x9240d34bed8a36 0x1c8c1f6883897df) (w 0x2fce29e85d497e3 0x28223cac0590f29 0x10842d74bf5865e 0x37406d862c97ef))) (q (q (w 0x2fee07784b697f3 0xbac174830b17dd 0x2ffe025821a97fb 0xa52600cab90315) (w 0x300e00881b517de 0x117c231837d141d 0x301e29d8b1e980b 0x8525e4c00d1791)) (q (w 0x81c2b54c098406 0x6f41494c0b97ae 0x2eee20a8bba981b 0x1e3a607c53d0a51) (w 0x8b44ec4c118bce 0x30561a8877c9827 0x2afa040c3510101 0x30661ef8c17873a))))) (q (q (q (q (w 0x17ac2e7878b0f02 0x1e343c98c1b8bd2 0x1e1260ec46d0f12 0x1dfc60d84651542) (w 0xc0c5a78317183a 0xc943c4878d060a 0x134430a87910652 0x306e3c983070e9a)) (q (w 0x1e142368aa10efd 0x1df41f485cf08ca 0x185419487911836 0x2d3c18b8789064a) (w 0x1e0c26883050606 0x1e34183874d0f26 0x11a43c543298c32 0xca42f385e90f1e))) (q (q (w 0x7ac60943298f26 0x151c23885d288d3 0x2d745f6454795d2 0xaf45f6478596b6) (w 0x1cfc0d34aa18566 0x306e43881a695d3 0xae415a8bed16f9 0x307e0d88214983b)) (q (w 0x308605080990e71 0x308e0ac81550e09 0x1faa612c039023d 0x309e39887770136) (w 0x3084397809b0f9d 0x5140a4871a8f9f 0x30ae43181a69853 0x226a559c4211565)))) (q (q (q (w 0x226a616c37f070e 0x2c521bdc37b0702 0x12d44ff8c2d0d4a 0x2841424c2f8842) (w 0x1aa405089429863 0x30ce2f6886e9287 0xaa61ac21b0055 0x17a44374c3780b2)) (q (w 0x17ac4374c3990ce 0x7446154c3b90a2 0x9a410b821b16ce 0x28b261ec2eb05d2) (w 0x175448785290b6e 0x28b645c86311406 0x30fe5f385df14e9 0x2c00888f10f69))) (q (q (w 0x1fbc43785e910ce 0x23d414c4c419866 0xf8e43783e31882 0x14a247ac8ab0d51) (w 0x30243c249d393a6 0x241c10e8b2a9813 0x15417682150f06 0xba401e800d0096)) (q (w 0x23d418f4b2b987a 0x1e0c10e83010282 0x3bc0788a090ec2 0x23c2595cb2b01b2) (w 0x30f62108aab141a 0x2cae0f58b2b1082 0x1ed2620c00b0265 0x30cc3f788091656)))))) (q (q (q (q (q (w 0x179c43585eb10a2 0x1f4c43785e910ce 0xc9c50443e387c6 0x2822595c1eb05ca) (w 0x7ac595824d12ba 0x1fbc43183e30f6a 0x219c2f3886b1866 0xc721f1c86f0bd2)) (q (w 0x302a3dac2a3028e 0x1612431c56b0b32 0xc42704b2b8792 0x902619c119022a) (w 0xa2410a4c4383ae 0x93c2d94c4585ca 0x31261a883d2988f 0x1ce106820700e5))) (q (q (w 0x1faa625c1b10431 0x313642785ed17c2 0x1faa57bc2ab15ed 0xbec4c14c4f8bda) (w 0x1fac0f588629307 0x1dfa628c5ed189a 0x1ce409d814f1692 0x3ac378473982c2)) (q (w 0x181448b85d498a7 0x314442749178c02 0x31564b98b3898a3 0x315e0f588631411) (w 0x108a62cc5e9109d 0x213a62dc2e701e2 0x13243444c5d8bda 0x11dc54844cd899a)))) (q (q (q (w 0x211c2838c5688ef 0x2a462f487b1189e 0x213a3cbc5530f2d 0x75454e4a919522) (w 0xa7c3174c4f8a6a 0x17a44234c5f854e 0x31464278c5118c3 0x14e454e800f03a9)) (q (w 0x1632490c921037a 0x1ec2304c5d50c12 0x1e140224c6398a2 0x212c47c8a090406) (w 0x31743f581eb0bce 0x31963d88847109e 0x267c2c7860309e9 0x319e33d892b0cf2))) (q (q (w 0x20bc38b80530a61 0x1c5e1ef83e907e6 0xc0417480ef0eb9 0x1c5c633831f05da) (w 0x210439c85eb107e 0x17f42c6473983d6 0x19e445c899f0baa 0x14f448b831b0cee)) (q (w 0x179c425850b108a 0x1ce4309884d12aa 0x20144278c5d0fd6 0x318c3d88c6518c6) (w 0x26a239cc5e9108e 0x1ce44274917809a 0x25562f3884a8e73 0x8746264c638a16))))) (q (q (q (q (w 0x211c39c87b1189b 0x319602781348e73 0x1ce2631cc63109d 0x318c628473998b2) (w 0x210a62cc84f18c2 0x8b411382e5049a 0x14a40d48215064e 0x1c5c2c886db114e)) (q (w 0x17ac3f5883f03d6 0x1434287853d0bda 0x2a446288c59108a 0x2134427861b1082) (w 0x318462687390c2a 0xe3c59c4327909e 0xc9e19387b08e2f 0x297c2d984b11465))) (q (q (w 0x8ac421856d049a 0x28240f582310b32 0x212442785eb107e 0x31743f581eb064e) (w 0xc9e3d8884f12aa 0x318239cc0590c7d 0x862193c84f064e 0x2ab23d8cbc90376)) (q (w 0x6cc5d54841873a 0x15b2422c50b1087 0x15b24aac57b0732 0x12d22bdc57b0736) (w 0xf7c5084a5f883e 0x16d421e84229523 0x1bbe1fa86ee955b 0x243a5d5c1a90425)))) (q (q (q (w 0xfd42464c4d8352 0x192c16d812487eb 0x299e1f48a6698a3 0x1dfa04fc09f0c3d) (w 0x81c2b6477f8f9e 0x10245d24c5983f6 0x2e965ce8b048813 0x17542ec84370a31)) (q (w 0x9a41378292886f 0x31761588bb68a33 0x21662f485eb10b1 0x318640c85eb100d) (w 0x2172631c2a50ea5 0x199c1234c698bce 0xc7430585d68ccf 0x31b633a8c6b8dd6))) (q (q (w 0x20ea637c8a50f91 0x13cc27a846d07d6 0xbac0fe831498e3 0x19140744c7385ce) (w 0x16410c46258c4a 0x3a432386a28c8b 0x1162074c0850832 0xaa323c333066e)) (q (w 0xf40d48c758432 0x20c3334c77843a 0x1645c74195832a 0xa8411083208ccf) (w 0x28454286a88443 0x127e24f8a44971f 0x31a263cc57f0ad9 0x179c4444c698bd6))))))) (q (q (q (q (q (q (w 0xc043ad4c7b8bd2 0x31fe285876898fb 0x2ffa640c5390ecd 0xf9452d4bff83d6) (w 0x31e21a6c34d08d6 0x16410d41e983d2 0x25ee4bd853687cb 0x31c4279846d0e49)) (q (w 0x1dbc5e086fc98e3 0x22645df86fc98f3 0x31c66388c7909a2 0x2dac38a83e90e41) (w 0x21842f8889698f3 0x155c29b4c6998d2 0x79411482168aaf 0x271c4fe872e9907))) (q (q (w 0x271c4fb873293fb 0x1f3c04e872a93ef 0x6bc10c4c85889e 0x8fc0d34c87845e) (w 0x9740ca4c898476 0x1c94152870c9917 0x323e2f7888e991b 0x1042648c44b0125)) (q (w 0x224a462c3e9118a 0x1a22649c76b0602 0x294264ac4cf0996 0x17b44304c979156) (w 0x20fc05087d09933 0x127e251849e907f 0x326e30385ff1175 0x127e253849f09e5)))) (q (q (q (w 0x1b2253c02f0235 0x13443b64c9d804a 0x9b613681a6993f 0x328644985ed0ff1) (w 0x45a651c031022d 0x332652c4d9011a 0x17e464c4ca78116 0xf1e1e3806e9933)) (q (w 0x32a60ad81630e0d 0x202655c1c10a19 0x221a040c973129a 0x2232656c8930bd2) (w 0x17d642c88610bea 0x2166152846d0bb1 0xb9a657c3510a59 0x17ac42d4cb1849a))) (q (q (w 0x1240974cb39126 0xc245a7412f8146 0x24b42084cb58616 0x318e631876e996f) (w 0x32e63e682a51075 0x237265dc08d01ad 0x1e76429879d103e 0x1d5a429c245050d)) (q (w 0x7ec0d348dd8286 0x32fe2f7888c997b 0x1ff2660c3070ed1 0x330e3fa87f917e6) (w 0x33163fe85f71115 0x331e0a1814d0e0d 0x1fda664c011019d 0x17a43ff47f78bda))))) (q (q (q (q (w 0x18e43c94ccb8bee 0x1f1c2fb87da8c73 0x1e2c2f48792999b 0x331c5468708999f) (w 0x24d664c8934951b 0x32665a285ed12c5 0x331e2f985ed112d 0x331c3ff85e70ff5)) (q (w 0x334e2f5871899a3 0x1c9a66ac5eb10ad 0x4fc3b04cd399a6 0x1d140b0881299af) (w 0x17c42fc87fa99b3 0x53c0a4873299b7 0x1fb42f9885c99bb 0x58439547ed99b6))) (q (q (w 0x17e43984cdb829e 0x11bc24f4cdf8e76 0x8e4574449f8136 0x33860a681490e0a) (w 0x338e0a481430e51 0x338c39581550e99 0x339643a81a699c7 0x1c1a673c4790ff9)) (q (w 0x308e611872902be 0x297652e820115f9 0x33a63a584791131 0x213a673cce70e61) (w 0x1caa675c74b08de 0x1c12676c14d02be 0x33b667687090292 0x69c57481550ec9)))) (q (q (q (w 0x46c224809095d3 0x8e41984cef822a 0xc345a04cf182fe 0x1fde66587f699e7) (w 0x28ba67ac39d09d9 0x32fc44b4cf78016 0x16b42b94c7b98f6 0x223265fc4b70972)) (q (w 0x267267ccccb0fee 0xc3c6784cfb8722 0x30761578c1c99e3 0x33f641c83eb0e45) (w 0x1ff467fc5ed1131 0x340e34283da9a03 0xcc2682c51d0a65 0x11820bfc30702fe))) (q (q (w 0x2dd43874d0786c2 0x2dd63fe87f50ff2 0x3426590850d17cd 0x69a500c3f31401) (w 0x5ec1984d0b8eca 0xfcc3b54d0d860e 0xf6c63c4d0f8e0e 0x1dcc4234d1187be)) (q (w 0x1cc423787ea8ee7 0x16041e080729a27 0x2dd439840738b06 0x160e1068be48b03) (w 0x3242106c20d1655 0x1474617427984f2 0x2dd613e8c849657 0x16ba5f2cce119b9)))))) (q (q (q (q (q (w 0x5a449b4c2f8a16 0x26960ad89a4990b 0x1e22648c1fb03dd 0xd443f44c15982a) (w 0x17a438f4ce18fea 0x345e4988c489a2b 0x1dc268cc0ad13a1 0x2f6a68dc793027a)) (q (w 0x2d0268ec3050606 0xdca68fc3050606 0xc341984373860e 0x348e1f68c489a43) (w 0x3072692c6471039 0x11cc3a14d27860a 0x6bc4b54d29908e 0x34b60de8a9c9a57))) (q (q (w 0x1fae3f5846d0fdd 0x2f5e18281eb17ad 0x20f45e380410d3d 0x213c3c987270e96) (w 0x235e23688d68d3f 0x2a3438d8cd70f05 0x21bc236884e951b 0x34be2f3889299af)) (q (w 0x2254698c5e71131 0x2d142f6895e9a67 0x34de5b987609a6b 0x10845058a1b1575) (w 0x34ee1f48a5a9a73 0x217a69ec7eb0ff9 0x17dc43344c38986 0x15c43654d3f8fde)))) (q (q (q (w 0x350e11e83309a83 0xcb6197832d0f61 0x2f5c0f58c0b0661 0xac287832d18f6) (w 0x7940d3432d8c32 0x2f5e5f08c7a865f 0xcb6015832d0656 0x1141928d091839)) (q (w 0x2572196c32d049e 0x6f41498ba50492 0x2f0c0f28c44983b 0x146c60e832b064a) (w 0xac30c832d1242 0x34d260eccd1065b 0x311611682270496 0x307462281bb0525))) (q (q (w 0xac3d8802b065a 0x31162f5874a983b 0x17b43f74d358e76 0x17b434f4d4590de) (w 0x24d234fcced0e92 0x186c34f8aab0842 0x16402a8b9d04aa 0x6ec10c804b0b02)) (q (w 0xa6c196802b0656 0x160660e82b70c32 0x14ec5898749118d 0x33b463c898b0b5a) (w 0x15402c800f0532 0xa6c30d8b9d0096 0x79c2888219056e 0xcac0de82151786))))) (q (q (q (w 0xad401585811a5a 0xcb46808619183a 0xcb630d832d1a8a 0x160666e8cdb0ef1) (w 0x1cc234fc15f0e21 0x29ca463c7e502c2 0x2aa42b64a73809e 0x2f0e2f788869553)) (q (w 0x12dc20a84bb1599 0x1a7c3994acd8972 0x11b422f83268d3f 0x23743bc4c1d88ca) (w 0x1f942fc880691bb 0x56c0a7874c9a5b 0x9c03748dd91ba 0x35262f588989a8f))) (q (q (w 0x352e44585e91131 0x8526a4cd4910bd 0x200a6a6c231035e 0x17b46704d4f96ae) (w 0x13443ab4ce1978e 0x12ec2594d519032 0x17b441e4d53882a 0x58c0b087049aab)) (q (w 0x1d5c0ac87109aaf 0x14c2194d599952 0x357613782909ab7 0xcba6afcbe70089) (w 0x358610c821b03ae 0x1b6c37586090635 0x182636988a70cfa 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(12,12215115830),(21,174),(22,4464548965583463874585),(27,133605763907758),(34,133603213639863),(35,23576488605835282576695306),(47,932332544577454225),(57,8855504637145870639246),(63,11806479192864883736605),(64,562165413741641321675455296180960576946210),(68,15089733922307694649371),(71,65289853400927223210492040),(79,117570471175457090184601610),(115,86441553801713007995387935),(116,282277532887434866873424109578),(137,14832607381),(145,1967611635298214628990811881299983),(151,720663361889706129),(181,1013412731167154318),(182,10671562897),(186,1026944424931295389),(191,7121285486749087408273),(196,1058466323519676623),(197,1094477526137757862),(202,34456821090472030252523530),(204,14905419600110310195234),(213,108209708004949294739537960),(214,161635054714919),(220,136904701657257),(228,1121529911972421813),(234,128104850071694),(244,1058458625931436205),(248,1053944579802652841),(262,16108069005),(272,11806208971389213605905),(291,11289920815357093109778),(298,1089973376687325334),(304,931043344219167655751412547668),(306,1058459725644292241),(310,1103507265045233832),(316,16442949781),(342,127007620407462),(377,29319845686888028321480733),(379,7084252354570109820987),(396,1117024664621359281),(401,102816485294234),(403,1753174),(404,8265010643666361106462),(406,16644579511),(407,8412557569709665771688),(415,14794739153262386675778),(422,3579060206902842753046),(423,1058466873409683661),(425,1468229558850879559),(429,8523422700980582056135),(441,986394433816969373),(445,1094495120404390089),(456,133605831155925),(457,1053910488633172043),(458,12175328519691929477130),(470,13245271208861257801798),(474,96768768655505),(477,129207784546474),(483,66800826302568819349110920),(491,2535600817311215543840439949131810),(497,1835104),(498,113811198918822),(499,2515308503280075497729613917339700),(504,1121502422369616022),(506,8412728726838752960665),(507,34156139369260888915304480),(508,1085492868750647503),(509,1026944424327389391),(511,13893181585),(516,1085492868750647441),(519,1080987069898670224),(520,12987016787981905813536),(524,12470512453668838203410),(537,1085463728873414798),(538,29319698112935438443741216),(539,931043344219167655751412285492),(542,133605831123122),(546,6789163015433742418073),(550,73752592536779443454320793),(564,8671010152272834715817),(571,12987052816778052313120),(576,8412728729038447386839),(582,1026944424662892697),(589,29319698112943135964528654),(591,3579078225696647274521),(595,66497856833787026402918545),(609,9150566911255912357917),(610,1058449279075868826),(611,123159933321309),(614,123315045737123898500644930),(625,123160135155868),(626,1090000317876617386),(630,1058470170803519662),(631,118761685909711),(638,111611974123661),(644,194621209395299),(646,15705358563),(647,16242229475),(648,16242262243),(649,136355885326525),(652,103916131229862),(664,1058466322915647630),(672,12618009843415447429145),(673,15237519564973598654534),(675,4192710258614144095408718211193115768867061794),(676,931000429492393648415188647990),(677,2271889873848535090615370251567138),(678,13282196222757367775272),(680,1026942225773822109),(683,1121523314097201318),(684,1117024664621465768),(685,1080992019110232232),(686,1657439569421598768),(687,1117024664621220008),(697,1080993118353596618),(698,1121529913046376658),(699,103916332564659),(700,8966176092744169758924),(701,1085496717511073962),(702,136905104130220),(704,864778000075071521),(705,15906078861),(706,131957301805228),(713,1013423729169260689),(714,12483543070),(715,8929282601297611768013),(732,119861331804371),(733,109413152407694),(735,12282306713),(739,136355885498580),(740,136355885498548),(741,136355885252788),(743,309521583996816496009782427728),(762,1917146),(765,14352125398379102158906),(772,888878731603387024313852297264),(775,13893189713),(783,1751936541212688394),(784,114363102060686),(785,1769950939722170378),(786,222849156487367541195838472202),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(789,1823994135250616330),(790,1842008533760098314),(791,15089887040847405711394),(792,3449143),(793,7969822202790015082632),(794,3514655),(795,3547423),(796,1008893188419584033),(797,53199119357155448965939336),(798,1080992019110232231),(799,1053944579131490446),(800,3449113),(801,3547417),(802,113811266068646),(803,188022327369750),(804,3547421),(805,3383583),(808,2810177),(809,114363102470286),(810,14499591230488700059682),(811,14794739135668052885538),(812,3187043),(813,3252579),(814,133606032556210),(817,3350823),(819,127007485984943),(820,8670983144970466771151),(821,1292586425543950368),(824,3547447),(825,3579064710499651502097),(830,3547457),(831,14647165200672710262850),(832,1085496717980852429),(833,14942313105852063088706),(834,1117024664621293736),(835,1544791853705740358),(836,15052993570294320398402),(838,454634856505781752285016908601761049657410),(841,122408203798455938494070850),(842,10551893412126692425745),(844,134704604553426),(845,2941263),(847,7084234350619175419937),(850,1026942225639629000),(852,10551929453568162258970),(854,13208413754460270772294),(856,3416411),(857,1040451374918820039),(859,1085463728604979342),(862,1504311682318065678),(863,614091710584585833374241325254),(865,11806208973589243494429),(866,3724368744495424976804158904428076884214464578),(869,34156139369264188121284678),(870,869297544366366874),(871,100949475365906288218857546),(875,8375664079363223412878),(876,1053945129088696474),(879,7084261359569871495198),(880,24181431293125797785845777),(881,36574286124867380446691360),(884,34156139261156903793066016),(886,127008090284182),(887,123709756661965),(888,10738720922),(890,1544778107864006670),(891,1089973926376063130),(892,24181431311140196295327758),(893,118208171557006),(894,12987052816778589241376),(895,23879015370781403396653070),(896,13577366650333038239821),(897,1117026313418776754),(901,113808983597127),(907,12323339334091253866510),(924,1053956124741853350),(932,1117015867252736089),(953,8634085150470546735193),(959,7896026205551489368087),(962,8375664084311025746090),(970,127007486197935),(971,1085494518957334697),(974,539769061058762446553242501160),(980,133055538471123),(983,12214255646),(984,101167352119471),(985,118761685901462),(986,11806208974138932191257),(987,74962256293719262833090758),(988,932356735510749238),(989,36574286156395326617550880),(990,936862535235526815),(993,1544801199621603384),(999,963870386016215063),(1002,1094478076094881962),(1013,8265105217604838694970),(1014,16242131130),(1019,15704998013),(1055,8043744286519219970071),(1056,1085496717913841871),(1057,1121523315976298665),(1058,9187573052624927580329),(1065,1396214294466838550),(1068,113643491624268673533354039),(1073,129207784317098),(1101,1094495120471548102),(1102,864786795631353905),(1103,12322934001327489499206),(1104,125359158403281),(1105,113813011112078),(1106,10551929453568162258958),(1107,3383655),(1108,12214689846),(1109,2629919),(1110,1445673074652561430),(1111,9150621011627119288416),(1112,9150593972441799458873),(1113,932357836364963985),(1114,1067478470241165512),(1115,1292568830941724704),(1116,3449209),(1117,36574286084320138514333728),(1118,1697919189174255696),(1119,1094503917638443206),(1120,1026940026482163865),(1121,123702105399360),(1122,34155991763780352463994912),(1123,7084387477404552478753),(1124,36574286124865180886564896),(1125,12986944725439260139551),(1126,13872496542763753201752),(1127,2892063),(1128,1589788262728384526),(1129,136354073100408),(1130,1040450275608510671),(1131,127243907148985244444270679),(1132,136355885252797),(1133,36573843430029008950460454),(1134,864778000343506977),(1135,3481959),(1136,1058466873409683663),(1137,12214755382),(1138,1094495670428688586),(1139,34155991763778151360233489),(1140,8523422700980246069390),(1141,8412692695292820635790),(1142,3023183),(1143,1026937277300465809),(1144,1058448728514674830),(1145,1058459724436398255),(1146,11843201538727830872090),(1147,103366643761179),(1148,1094478076094898346),(1149,58337349238422802915295372),(1150,1058439931279917086),(1151,123159932829755),(1152,127008090284185),(1153,15705260218),(1154,1040440377856114857),(1155,1008893187613794337),(1156,127558852591791),(1157,1013423728900579470),(1158,1013406134097330321),(1159,11437526296992653131814),(1160,11806479192865622130736),(1161,1080959577744744497),(1162,8412710711340798976150),(1163,127007553347729),(1164,10551974489564368805902),(1165,102266998014131),(1166,1013416029701980302),(1167,7490080713748104462364),(1168,9150666051479267631279),(1169,19647258394216945615552526),(1170,851266649557827642),(1171,968361891486441614),(1172,932341340871843994),(1173,3514721),(1174,2892097),(1175,75263159357832243644145800),(1176,3481935),(1177,3514703),(1178,1786042),(1179,986376289995956366),(1180,8412728729038447321295),(1181,932356186829086879),(1182,3383607),(1183,1400655221998616608),(1184,19647073926779507122053142),(1185,26296165943667166837727258),(1186,1292563883072208918),(1187,3449175),(1188,2810143),(1189,26599578080260235488083990),(1190,3383639),(1191,3088727),(1192,2547999),(1193,26599578134329822517215302),(1194,1085496716705767594),(1195,1040432131183337622),(1196,9150593984536427307062),(1197,2892119),(1198,1026926829993599151),(1199,106114953126012),(1200,14315123807345938333762),(1201,98967590600828),(1202,16309330098),(1203,29319845722916825407553568),(1204,986391133402873998),(1205,1058448728581857446),(1206,1062978718233223343),(1207,932341340804694166),(1208,1094504467595583658),(1209,3383631),(1210,29319845686895725909377038),(1211,8966104026902922125513),(1212,1094503917571162290),(1213,75264155558576713945186406),(1214,2744607),(1215,8670987648019868377263),(1216,1085494517078286505),(1217,123617277192009961460531234),(1218,1013428126947156118),(1219,819754099772031030),(1220,29319661219450040407744537),(1221,1044962120432017583),(1222,1040432130981970062),(1223,100617327722526),(1224,85766269542459),(1225,1121521666105204940),(1226,869294795520090166),(1227,19647110820264355939139598),(1228,121508115734677),(1229,116560246309013),(1230,1117026313418997970),(1231,3481969),(1232,118761685852310),(1233,72846304000435343800713352),(1234,4612122915974116999197),(1235,1080987070167130256),(1236,127007553347726),(1237,120406858686539),(1238,8634058125027915120782),(1239,716158662750707862),(1240,1116998273120780461),(1241,1053962723422486682),(1242,65289669010057027776749704),(1243,7121294492848293650486),(1244,8966198612941531087050),(1245,102816753819802),(1246,247607957051759260403119570954),(1247,9150639008432972570679),(1248,1121529913046163637),(1249,1008927826727501980),(1250,96720965453179301778620448),(1251,1116976274834137143),(1252,8670987640872774353070),(1253,990912328639144095),(1254,102266796220470),(1255,13872496542762075086873),(1256,113810192195734),(1257,1400676665629884454),(1258,74961665682618988334882871),(1259,1058466322848465038),(1260,1040428282691272873),(1261,1058448728581857422),(1262,19647258430258388293386262),(1263,103915594293390),(1264,96218677321870),(1265,1094495670428672202),(1266,134706416500947),(1267,58336906516558436010918024),(1268,62870599741574576577020040),(1269,11437373169657520209951),(1270,1693488158186602552),(1271,1693481561116835896),(1272,109412145684622),(1273,113813011087519),(1274,1013423728900710542),(1275,1116998270905163831),(1276,120407261962397),(1277,972895730905194646),(1278,1116992773347090489),(1279,1094495120404332698),(1280,111225787599529899735777297),(1281,3449191),(1282,128107534688406),(1283,1058469622188712090),(1284,11812593834),(1285,1058469622188753101),(1286,14430126247),(1287,1026942225639637192),(1288,936862535503962271),(1289,118211594494102),(1290,120410617782426),(1291,8855301946026721869968),(1292,1013428127954157718),(1293,1026944424662982860),(1294,118211594543254),(1295,8080646800015419990166),(1296,105563787747392),(1297,1026944424931451080),(1298,594269253753459171456334299278),(1299,1121521666105114777),(1300,1693488158186733624),(1301,127005942538393),(1302,8539496118570289373311757392994342),(1303,1094477526070509718),(1304,1094477526070542490),(1305,1058448728716075162),(1306,1094495120471548054),(1307,1026938926232289433),(1308,1094498968963555482),(1309,1058466322915647686),(1310,1094498966815826037),(1311,109412078534798),(1312,12986944727638752886809),(1313,299615645461932312131952443417),(1314,26599578134303431016529942),(1315,12214558774),(1316,10551929440923711389721),(1317,11806479192865622130720),(1318,8634067138824709456076),(1319,16926990841650492131688462),(1320,11806479192865420607517),(1321,986391685037965471),(1322,34155069322960886986653713),(1323,14631223350),(1324,1544788004408262688),(1325,29319698144468883111936022),(1326,1094503917571096749),(1327,1094495670428672154),(1328,29319698112917294823981078),(1329,29319698112917294823981070),(1330,26599578134303431016529945),(1331,299615645461932311582263738393),(1332,29319845722928921377816598),(1333,936845490254913676),(1334,8855495625550381531290),(1335,1013413832088191132),(1336,869290946491195534),(1337,788217356233130129),(1338,1099011914909311159),(1339,66498447071048940483936400),(1340,932347937874485393),(1341,986375740105826446),(1342,1026938926433222798),(1343,1589814654229102662),(1344,29319698112943136233275424),(1345,102815746965565),(1346,1292563883072307222),(1347,869296444452053046),(1348,13577312604388730871887),(1349,26599578080272879938953242),(1350,1008893188419747873),(1351,127008023134358),(1352,932356185285451857),(1353,29319845686869884500394006),(1354,13356171447),(1355,7674566194725924225164),(1356,8929070911221921120426),(1357,3579060207452397232153),(1358,9150666051479267508390),(1359,9150449805020680085568),(1360,1121521114201645228),(1361,1950157048700657686),(1362,118211460325521),(1363,9187487469936544645264),(1364,128457039213589584102948912),(1365,14430126223),(1366,1094498968896454834),(1367,3514711),(1368,118761685827751),(1369,8966144560948835467414),(1370,123709488275666),(1371,864795044317855900),(1372,101167352135847),(1373,14497276114),(1374,864795044317896860),(1375,13960339658),(1376,118211594543306),(1377,8707921672962785788108),(1378,8412701700842472407194),(1379,8855495625552529318092),(1380,195614173317910347790000766993),(1381,824256049930616982),(1382,542278793642921171429886263318),(1383,129206576603341),(1384,8670996659067816632520),(1385,8412701699742960402574),(1386,1008911880251637793),(1387,101167352135719),(1388,1094498968359354550),(1389,1121496924475826326),(1390,87971601760401),(1391,990912328102273183),(1392,8634058125027579388063),(1393,1026938926433427615),(1394,1094498968963571890),(1395,1094498968963571893),(1396,54408008319310178454085665),(1397,120960976511003),(1398,120960976576587),(1399,34155991687204313848217632),(1400,544757697290793403921059741836),(1401,118211594076303),(1402,8966135553749580988598),(1403,11806461196059701379097),(1404,824258249557745814),(1405,74962366992199753001500882),(1406,1094504467595583690),(1407,1044962121573015718),(1408,827043987806042008848248881170),(1409,846853145309220565352855535686),(1410,1040432681274695830),(1411,118208238706830),(1412,15503999119),(1413,1094503917638443209),(1414,1085496717980950733),(1415,827043686533867342118183862342),(1416,62871706699349633019265160),(1417,127008023134391),(1418,133605361385687),(1419,127008760971415),(1420,101167352037535),(1421,133606435258599),(1422,56524034363536096271450254),(1423,13577312602188029493265),(1424,8966176069101918019757),(1425,70124486732194071539032209),(1426,127008761258167),(1427,10551785325185745502233),(1428,130306826453197),(1429,1094502817254269082),(1430,1094478076094898330),(1431,12617969311018801094687),(1432,62871706577752443885592712),(1433,118209782366383),(1434,12987070831177165439005),(1435,26296202859679909463449614),(1436,12322934001327489499150),(1437,1058472916629209118),(1438,1121530461661241528),(1439,8929021365024385925136),(1440,1089970077414260850),(1441,8929093425371431690354),(1442,837768498281513018),(1443,986391134678106271),(1444,96218006151321),(1445,102816149790893),(1446,56523923687580202316316702),(1447,810742502202261534),(1448,864790096045736000),(1449,103915594293407),(1450,1094503917571063974),(1451,8486466149785069477952),(1452,1094503917638443174),(1453,102816753819818),(1454,101716571013289),(1455,121510666354899),(1456,7969898751338826875028),(1457,837765749569536142),(1458,96217939001494),(1459,842269349196808334),(1460,833262149740863630),(1461,1080977166776803345),(1462,119857237205085),(1463,100617059385486),(1464,1013397337601654926),(1465,9150287705671201398812),(1466,711652309847171095),(1467,833266548525547670),(1468,118209245339802),(1469,986406528444915871),(1470,1117026313418735794),(1471,986391685037899935),(1472,8929070911222122463386),(1473,7600878270131204579382),(1474,53199082463666751791022216),(1475,91819959640206),(1476,1058470170803527855),(1477,29319845718421472788291606),(1478,121510666248348),(1479,26296202859679909463449626),(1480,127008761053359),(1481,96768768680081),(1482,56523923687580201645121566),(1483,792729753094504593),(1484,96218677321873),(1485,1026944424327389329),(1486,11812593815),(1487,1053962173465305230),(1488,1085496717980590253),(1489,13577348635934797389872),(1490,1040432681274704047),(1491,990912328639144093),(1492,255044967790932805512935505942),(1493,792729753094307879),(1494,8634098642579275219111),(1495,14631026718),(1496,1008921775722152029),(1497,66498484158208914712928410),(1498,7121262966551994310710),(1499,65288783476248604570755208),(1500,8670983144970063831185),(1501,120406858768467),(1502,8670996655768945770638),(1503,927820696397815889),(1504,7600761199081552486428),(1505,131957099749488),(1506,8671001163217602461900),(1507,1035941172315086919),(1508,12349530255),(1509,7084252339176946802713),(1510,106113476067358),(1511,1117019159747502185),(1512,8707921672960638042284),(1513,101167352111263),(1514,8265069165717538734161),(1515,133053457760431),(1516,9150639029324163661929),(1517,1116991675178483832),(1518,255044967790932804960025493521),(1519,131954348261472),(1520,129205167063215),(1521,1058442681200779430),(1522,54408192786748712834834463),(1523,9150679559526753444023),(1524,8412701705241055862938),(1525,8412728729038313152669),(1526,124806650757288),(1527,8412557571359201657000),(1528,8929151952371149840465),(1529,13872496542763753201720),(1530,106114617524385),(1531,1099011914909573335),(1532,15089733908563597959195),(1533,990912328102273181),(1534,68915671624569631903293594),(1535,1058448728514674833),(1536,1094477526137757874),(1537,8412557571909225906343),(1538,8412710711340798935190),(1539,13577853039091116277777),(1540,68613513974664914764382374),(1541,1080993118353236138),(1542,1040432681274720431),(1543,13208413754460270772262),(1544,133051511185438),(1545,1040437628540108969),(1546,8486430102296889712670),(1547,129207314809039),(1548,129207314800721),(1549,1053941280395296874),(1550,945838393240854617),(1551,96768768688297),(1552,963853886832238615),(1553,702645114417979425),(1554,544755279439118145865691332752),(1555,7896044219949998620695),(1556,1008885483583037465),(1557,1008905284121591904),(1558,1094502817254269129),(1559,1099011915513651410),(1560,11437373169657520111647),(1561,4543799557155107736773363735101585),(1562,11409866894),(1563,1695887),(1564,15705309280),(1565,15034171488),(1566,8966176086146227331247),(1567,1094498966815842487),(1568,87971601793167),(1569,8855301948225745174700),(1570,10201292824),(1571,1099011913835569335),(1572,12322888959833724805134),(1573,96768768680078),(1574,11437733493362508881970),(1575,74962256293718159898493070),(1576,15237276345301798739990),(1577,102815075917981),(1578,15237519564973598654478),(1579,129207784399023),(1580,129206173704365),(1581,64685353719232801715667103),(1582,65288746582760457151651976),(1583,123617129618052973334986786),(1584,14631305280),(1585,9150404801458388541468),(1586,788217906391629969),(1587,97020909219052508233990176),(1588,1982682),(1589,8357145076113027251948350610014240),(1590,1020100375767547252664519032864),(1591,708159737625585710627062800398),(1592,871584748658485019619367772192),(1593,7084391996402779259034),(1594,11812520078),(1595,3288653839),(1596,1080977169931051089),(1597,1982698),(1598,7600761188634916823101),(1599,8966158076141804273692),(1600,8338820125312871612444),(1601,842269349196734606),(1602,986394431937814670),(1603,824254950418817166),(1604,1085492866602901649),(1605,35365286378646173804355594),(1606,9150404794861318774800),(1607,133057014005867),(1608,128654740144299),(1609,1080949679992610877),(1610,123314123386407213708361757),(1611,10588994084000590200861),(1612,102266662387880),(1613,37783396393906147640672288),(1614,53198971783200660266270860),(1615,8928926761944420720733),(1616,16107651184),(1617,66498483964537087903039633),(1618,66196547657538609962229900),(1619,55617266144289887205113992),(1620,702640713217089569),(1621,128658095661223),(1622,16108044400),(1623,13208332681419566997542),(1624,1094478076094881946),(1625,16107913328),(1626,6973711525362110013470),(1627,11843318655411913613344),(1628,9150512902143969075257),(1629,65289853400915678606860424),(1630,1026919682966642856),(1631,73451099037210425460940954),(1632,8633945525140551712796),(1633,931005871798895159290219675704),(1634,136355146842232),(1635,1982523),(1636,7969745628951496261768),(1637,1523819),(1638,128655344189494),(1639,15704768542),(1640,1982650),(1641,14630912016),(1642,126458467950694),(1643,1008923972597653593),(1644,8855301930079440609313),(1645,711652310518341665),(1646,864774697848676383),(1647,119859250921496),(1648,1035941176475836487),(1649,711654513232846881),(1650,1080962878159519856),(1651,9150422813660022513722),(1652,1116976278793887833),(1653,963853891463290969),(1654,711652313672720417),(1655,56826155070416369027842188),(1656,869295894763380881),(1657,73147133381172415805235314),(1658,8670987648569691291822),(1659,1094477526070509711),(1660,1917114),(1661,1117026313419038930),(1662,8929151952371149709393),(1663,16643981371),(1664,16644522104),(1665,74962256302714915336290446),(1666,127008962789574),(1667,1040450275608486038),(1668,614091710215439258525422248109),(1669,810742502202245148),(1670,7121285486749087408281),(1671,8855139796093801996316),(1672,8855328947281171587153),(1673,7896044216647773003834),(1674,128652525150224),(1675,15680196381248863199246),(1676,113811735707807),(1677,711654511353274393),(1678,9150454359204419666040),(1679,8929093430319905046642),(1680,7121271974300937879709),(1681,100949475365900790123339790),(1682,188030850195478),(1683,73449364836084320577183922),(1684,8634040080387332194393),(1685,8670811988390934077609),(1686,119859653853248),(1687,16107069552),(1688,16643981427),(1689,16644980856),(1690,14630977560),(1691,9150593952648576835612),(1692,8966176091094701007063),(1693,279803768576640410460558196758),(1694,9150593984536695742522),(1695,128657894359136),(1696,71633024244758429632692294),(1697,7121289990348245041297),(1698,15033909344),(1699,62871558931738411075223692),(1700,16644784248),(1701,16644915320),(1702,1085468127255675049),(1703,8486466157489234174016),(1704,864776896872423488),(1705,120410079993939),(1706,13825065019),(1707,684626314707607585),(1708,864776900026572833),(1709,1085481321395208337),(1710,6973693518111768363158),(1711,1117026313418793143),(1712,68915671633582329186009230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457737,get4 s2457737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eda6b1c43f019d 0x2dd43bf47b79a0a 0x341607886f08eff 0x2b726b2c1570e09) (w 0x107c5264d67815e 0x5743834a4d868e 0x35943944d6982a6 0x1d4102803a9acb)) (q (w 0xd6c44d4d6b80de 0x35b6112870e86b7 0x15a26b7ca231499 0x24a6b8c51b0a3e) (w 0x35ce06780d504e2 0x8746bac2170055 0x35966b48d649aef 0x11826b4c9f70f91))) (q (q (w 0x20626bcc00f0016 0x5043834d7b8bda 0x1043934d7d8296 0x2641518ac89aff) (w 0x1f94398870f044a 0x4ec0c1817d0302 0x1cf461487828307 0x53c4084ac999da)) (q (w 0x53c4034c2990ce 0x360e0b1871e9b03 0x1e2a6c0cd810f01 0x5043af4d859852) (w 0x4f43bc4d878f02 0x1ca26c4c7570e66 0x5843a14d8b828e 0x59c6b64d8d9022)))) (q (q (q (w 0x1ed404c88ac9adb 0x2f1628d8bc49b1f 0x1c6a6c1cd8310cd 0x355e6ab873d02ba) (w 0x1a526c0cd8110a1 0x2a5a335c3eb0cd6 0x5046c54d919af2 0x20c41f4885a9b17)) (q (w 0x1df40a587149b27 0xd7451b4d959006 0x36366c68866946f 0x20243b081410f05) (w 0x251409248dd91ba 0x268605989a0928b 0x1a7e6ab869f1011 0x2eda6cbc6ad0f11))) (q (q (w 0xc826ccc2511236 0xfa466c4d9b93fa 0x1cac0a9874c99b3 0x20f26c4cd891b16) (w 0x10ec55a4c7d98fa 0x24d44b68036956b 0x2ad427383c50772 0xde5c684e30bea)) (q (w 0x138e3b881411031 0xba4173824d065d 0xed60df83b4865f 0x28ba273c02f03dd) (w 0x314a55ac1c10166 0xd9c484416982d2 0x314e1858bec971b 0x14e22abc1b30aad))))) (q (q (q (q (w 0x36761b38d8b837e 0x2de254bc04b152d 0xb146864d9f81d6 0x368e10e8a089b43) (w 0xb9455d85ad12fd 0x16b455d4da583d6 0x36940858a6d05d6 0x137c30b8bc51436)) (q (w 0xde2fa81eb006e 0x42e1e283b912d9 0x138421d84411575 0x24d42fa80370216) (w 0x11061528a2c806f 0x1a5201bc0370055 0x2fc08a44e18296 0x1041128996945b))) (q (q (w 0x29c579813694db 0x1d340ab8708814f 0x36966d18320978b 0x369e3e9814f0ee9) (w 0x2f126d4c96d0055 0x2c10d4bc59afa 0x2c5b74d7d851e 0x1f3c3bf877496df)) (q (w 0x1a1e34384528eff 0x11623e7c41508b1 0xd4422c49499292 0x36b602081289b57) (w 0x8944914daf8c6e 0x1543e04db18082 0x13d41d9858e9b67 0x36d61f786b50db6)))) (q (q (q (w 0x36de1f084bf09e9 0x13ca6dcc97d1671 0x37c0934dbb9256 0x36fe0778bfc9b7b) (w 0x2c8a6e0c92b09ed 0x6de0db85530576 0x4922a9c60d112d 0x1ee04b80b900f6)) (q (w 0x1d1c0b1816d0e45 0x18360a7878f02c2 0x4d407589370fd9 0x41c4f38b408fdb) (w 0x1f024f3c30f061a 0x1243f64b238466 0x1d1c0af87230276 0x28c3a347ed8146))) (q (q (w 0x1fb63f6876d02aa 0x1b4678823d1681 0x2f605e80bf0116 0x35c6e1c2c11681) (w 0x47c4508239047a 0x21e405e806f00da 0x371e24e8c689b8b 0x95c13d84430b8d)) (q (w 0x35c6e3885d01de 0x8f45a082c1125e 0x404018802f13ce 0xb146e142578eda) (w 0xbc12b833104f7 0x2a400289e71b8a 0x1c8c3a388150016 0x5fc66842578eda)))))) (q (q (q (q (q (w 0x2c8c017817f84f6 0x8f464e44438eda 0x454187830d1682 0x2f63b68443017a) (w 0x8f45a0808b11f5 0x33c2030c17f00c2 0x184017830f145a 0x1c8c3b68257017a)) (q (w 0x5240a681430e8e 0x205409d87ed0f1e 0xb9c66840618c1a 0xc3c67882b704a6) (w 0x368466840bd8342 0x2f40458b41047a 0x4540128cf282ff 0x2f413d817f019a))) (q (q (w 0x5fe6a18b40822b 0x95e13d808b021e 0x940328d211681 0x9ec08a8257019a) (w 0x50c391876d017a 0x4ec099878f029a 0x2f6030860d102a 0x40419880650199)) (q (w 0x15446344065820e 0x2d04186811f022b 0x21e40668025004e 0x22c0bf425784f6) (w 0x9ec03282570206 0x1b402587c080cb 0x228403b417f818a 0x9c08a4257819e)))) (q (q (q (w 0x33c40bf811f04ae 0x19411c802f061e 0x50c391876d10f2 0x183440a813b029a) (w 0x4da032c0bd00c2 0x29cc3e040bd9b66 0x19405e878e822b 0x1c8a032c0610276)) (q (w 0x5240af878f15ba 0x4ec03080650e8e 0x196034811e80c3 0x2f6030861b10d5) (w 0x15b20bfcb490f81 0x135c634427b8782 0x21ac0ab82b78eda 0x1c8c05e881500c2))) (q (q (w 0x110c05181148887 0x1e3c0a082b6822b 0x2054030886b022a 0x165c6344115817a) (w 0x1414242848d18f6 0x21ac43c81150276 0x17a444442b780c2 0x2b0c0778cd08887)) (q (w 0x14dc0ef86848b2f 0x4400985970a1e 0x23400d80d7019e 0x74c47887c08b2f) (w 0x35c1378b410622 0x45c104806300ce 0x47a031c08d0232 0x165c2c2820d0416))))) (q (q (q (q (w 0x1db4444808d00c6 0x5b43c781410bd2 0x13fc2038b9b0806 0x2f440a813b056e) (w 0x45444b86170c26 0x18e030886b10f2 0x31e08b80c700ed 0x1e3a08ac13b0de1)) (q (w 0x18c391814b02fe 0x18e05e88150276 0x1e3c668804902d5 0x1db40ae8723028e) (w 0x2054031874702a6 0x186030886b017a 0xac031c1eb13c1 0x45e1f4849a817b))) (q (q (w 0x5fe344837704c1 0x2582104c4ad0ae5 0xdf451d420b8bf6 0x7144c142618702) (w 0x358215bc321063a 0x1141bbcc4704e6 0x101e4a6845486fb 0xa5a24dc9ad07b9)) (q (w 0x237c35645978376 0x17ee47683d08b8f 0x4aa306c1bd0a71 0x85401546859292) (w 0x21760f5802a8fdb 0xaa444c7bd0055 0x2e7409c48fb80b6 0xb2416181a6925f)))) (q (q (q (w 0x26b60de802a9307 0xaa4f3c96f0055 0x282401541f183e2 0x2c8e11b802a945b) (w 0x35a264ec1330efd 0x262c01549fd93fa 0x33ce478802a9317 0x33a690cdaf0d39)) (q (w 0x25f434a4d438126 0x277c015497d87a2 0x36be25d84f49ad3 0x36ce04c81471281) (w 0x22126c7c1471b1d 0x7ac6d24cd599aa 0x15660ed85589b87 0x163a65cccb91005))) (q (q (w 0x51c5244dc5844a 0x37260a0875a9b8f 0x12e26e5cdc30055 0x137c6514dcd873a) (w 0x373e26084f29947 0x13da45bc8b7024d 0x1ad42ec83210b12 0x193432588b90cea)) (q (w 0xd0c1c08d428b13 0x374618382e89a87 0x374e0f282271411 0x14da6eac64b0d29) (w 0x86c0ed803d0d7a 0x139235ec1b313b2 0xfcc27a44e58b46 0x37661f484f69baf))))))) (q (q (q (q (q (q (w 0x28026edc1bf07c9 0x7342a54a01844a 0x152e1228c4c839b 0x203a6eec1ef05c9) (w 0x11ac3444ddf8d5a 0x1044be468988ce 0x15262a487e092fb 0x2c1a6f0c46f09ed)) (q (w 0x2c045874de380aa 0x204229833d082e 0x17e42fb8973129a 0xcf61a884f70d6a) (w 0x72c0fa82631379 0x2ec190807b0172 0x2ee284852680f7 0x8545ae820319c9))) (q (q (w 0xae419641cb84de 0xae630a832c84c7 0xcb60dd83f10659 0x19d432588f70d29) (w 0x8540e5821d0642 0x52c02c88370536 0x12c39080550f1a 0x165c12481bb1ac2)) (q (w 0xcb6196881310ea 0x223c19681eb1785 0x1a52196c1bb145e 0xaec67243f19156) (w 0xcb414c44178562 0x1ec18e432d8376 0xcb40eb8b9c80f7 0x2c19648f799ca)))) (q (q (q (w 0x2c0620a8a64937b 0x26ec44780d906fa 0x1e3423981470bde 0x221c59980ad1092) (w 0xabc40989bd11e2 0xa3443a889111ee 0x105c3a2832d0516 0xacc15e8ce486fb)) (q (w 0x22b418e437d86fa 0x7940e582e4882f 0xcb4146828b06fa 0x35f40dd82930397) (w 0x440c5437d865a 0xcb40e58c8f0bdf 0x72e1be81eb110e 0x9c5db89bb1269))) (q (q (w 0x9c01d806e865b 0x241ed437d8772 0x361c403487580a6 0x23de1cc85f4915b) (w 0x26f63b481411021 0x1f925dbc48d0a09 0x12325e1c7fd054a 0x351c0ba48f791ee)) (q (w 0x14c28280f50212 0x4262c988f70806 0x1ba47bc8f70b25 0xee4029803b10ea) (w 0x21d4196817490eb 0x42447b8505034e 0x8bc11484030b26 0x135c1be8a228213))))) (q (q (q (q (w 0x100c1cb848d0a0a 0xcb40b68108865b 0xac2c980530452 0x205c0a0876e8213) (w 0x1e3c03088a4865b 0x3374404437d8fbe 0x21d6519802a8b27 0x104a47bcc77050d)) (q (w 0x10b420c4c8f8702 0x49266ec45708b2 0x36420a834b1292 0x339625b84b307ba) (w 0x163a6a3c043013d 0xedc58845fb8bf6 0x361e52c84549623 0x228a6f2c02301a5))) (q (q (w 0x2644cb4de7873a 0x24fc48749978546 0x24ac27a493f854a 0x3441c48a0e9bd3) (w 0x1ac03240d1819a 0x264151828480cb 0x283e10e8c748713 0x22926f5c18500ed)) (q (w 0x12e26f6c0a11292 0xc7a4e1c4b71386 0x36c26f7c2ed044a 0x8ac0d34db18296) (w 0x9246a682151be3 0x1e0c0a385929be7 0x1d1a2c0c5810e7a 0x31ea2c9c74b0bce)))) (q (q (q (w 0xa3c127802b11e2 0x1a22145c28b1792 0xef401d428f8c5a 0x1efe0e587be8077) (w 0xc7a13dc3b704f5 0x1634649c8131926 0x193c325899f0cea 0x31e45ea88689beb)) (q (w 0x15ae0f5856a97ab 0x1ffc3b88dbd0f25 0x1fd42f6888498f3 0x37de0f3802a9b7b) (w 0xf4a6fcc1e50055 0x26ec0d34dfb87da 0x27422b4dfd83a6 0x156a700c46f1bff))) (q (q (w 0x7ac5fa4e0383aa 0xfec3298ad097eb 0xf741db83da95a3 0x381e0d7802a9c0b) (w 0x3422704c28b052d 0x2fb40e0875b0616 0xa6c1588299134a 0x16fc0228d5f0152)) (q (w 0x20f415c8803049e 0x185c419882f08da 0xaa684c6111076 0x75c5178e0b973a) (w 0x20c2706c045036a 0xb444dd80ef0bd6 0x26943ad80451c1a 0x11b468487370556)))))) (q (q (q (q (q (w 0x200c30b8833105e 0x184441d883d0572 0x93c599802a9a13 0x166c4d44d099a12) (w 0xd9451785370016 0x4c517459b8382 0x6ec0154e0d802a 0x28bc0058cf29c1f)) (q (w 0x166c6af850d1c1e 0x157a2cdc6111a12 0x241429b82ad0bc6 0x1142868c3e9a13) (w 0xc2c550861c9c23 0x159c47c82eb01ea 0x342470889d7155a 0x2b400583db07ba))) (q (q (w 0x11412780110166 0x383c14c4aa19c1a 0x2a865508e13849e 0x27440da8c5301e9) (w 0xaa629c24f0532 0xbac5ad8c5316de 0x93c4eb856711f2 0x3422629c0451c1a)) (q (w 0x140c6298e110382 0x383412783db07ba 0x2a860228aa1187e 0x2912629c00d19ed) (w 0x26ec62380d9082a 0x20ec168847304e6 0x143448285370bc6 0x28bc04a824f187e)))) (q (q (q (w 0xae44018147105e 0x2b43be8cf30e6e 0x383451780a90166 0x2a847078c53008a) (w 0xb462cd82b918a6 0x19722cdc5eb1031 0x7f46fe865d97da 0x9bc0e9824f1462)) (q (w 0x93c14a8299165a 0xafc5138de4905f 0x2a861708a08920b 0xf7261fc46d1199) (w 0x33de02c8363072e 0xaa684c46d09e5 0x38241494dfd9242 0x15405681389c13))) (q (q (w 0xaf47044e1181e2 0x12c01541b5836a 0x1e2c0a38a649c2b 0x255c1938d29015a) (w 0x311c2868415156a 0x2044445874314ea 0xabc15982b104e6 0x2cb46ee80d91802)) (q (w 0x29d2157c1a118f6 0xabc13b85191956 0x34a422a42af98f6 0x11463d4a65908e) (w 0x84c1018c1a956b 0x2ad462981bb16d2 0xac1578c7b05c2 0x311c20a8a648427))))) (q (q (q (q (w 0x22ec33a85b7129a 0x1d0c0a38d29063a 0x1e2c59988111116 0xa6c15a82bd0576) (w 0x7942f78c1b015a 0x84c4178a31012a 0xabc63d82ed0056 0x51c58083768427)) (q (w 0x211c694878b18a6 0x2ccc4458743015a 0xaf415d8811145e 0x300460d82b5035e) (w 0x23e4157887103ca 0x31ec1098b2d01b2 0xabe07785f48427 0x2062109c2130055))) (q (q (w 0x192c33a831d1a4e 0x213c3a5813d1492 0x17a463d8ccf0ee2 0xbb455a829b0426) (w 0x2cc05480ad055e 0x31ec47c8a3101b2 0x7bc6258962827b 0xc8410e8df918a6)) (q (w 0x346c63d829b1032 0x8640f742af8e96 0xabc19081a1043a 0x192c33a82631032) (w 0x1d2c0778d1b1492 0x17a42fa8ccf109e 0x2ad4146829b0426 0x2cc63d8c53027a)))) (q (q (q (w 0x84e06c80ad0152 0x8640eb865d1ac1 0x2cb44dd86d903fa 0xa3463d8c530426) (w 0x19d209ec13d156a 0x4f47094213880e 0x17dc408413d98f6 0x26b414942638fca)) (q (w 0xabe57583d4851b 0xcc209ec13d19f1 0x1c4215ac23d058a 0x2f143ab8779027e) (w 0x8b42f48c1a85c3 0x50c433437792be 0x333c31c85e90ed2 0x4ec1738d0501de))) (q (q (w 0x101e30d8cf90bea 0x50c3a18445199d 0x4ec3b4886702aa 0x17a46828638888b) (w 0xc945be8bed088a 0x101c1818305060e 0x4ec63d861b0c2a 0x1c9a192c5f519f2)) (q (w 0x55c3c9874b02da 0x24da203c14102a6 0x8bc1da44459882 0x184c5be86d90a1a) (w 0x52c43787270bdf 0x258c2228ccf029e 0x1dc407783090616 0x4ec63d8819080e)))))))) (q (q (q (q (q (q (q (w 0x101e19285f519f2 0x30a40a585ef0e3d 0xc2c60d8445199e 0x4ec63d80ef0612) (w 0x17a440885f519f2 0x1c7a222c325080e 0x55c667874302da 0x11143b4814102a6)) (q (w 0xc9420385e91022 0x20640a7886e880f 0xad2222cc290bd2 0x8fc0db42b5830a) (w 0x8fe0c08ca2836f 0x4222f7c341146d 0x51c4cb4109830e 0x19ae0a6866a8cbb))) (q (q (w 0x350a0e6c5150399 0xb8c6be4385870a 0x127e0a4849e92bf 0x17ba15bc193056d) (w 0x52c5364345868a 0x241605489048bdf 0x265e67c840705cd 0x3bc27185e91379)) (q (w 0x17d45298ccf132e 0xc9667c8325080e 0x1432203c4851629 0x1084572846306ce) (w 0x1aa40928327012a 0x2c524cbc32518f6 0xed438f49bd8916 0x184465682250056)))) (q (q (q (w 0x1646724a37843a 0x20d455ac02b14db 0x12c4257845906a2 0x143444085b5082a) (w 0x26f419380a1146e 0xc7c18e82a51116 0x193432589470cea 0xc046c78743132e)) (q (w 0x204444687690fb6 0x364192813d18f6 0x28de2fa8cf901de 0x11645e38a6d0f89) (w 0x16d420a84b1095e 0x251c1928c7b0a1a 0x17d406c89970c9a 0x17a4536c7e30142))) (q (q (w 0x25ea580c13d146e 0x1c9c10c8225001e 0x148c10e81bf076a 0x17a440c8b010056) (w 0xde4581497b946e 0xde62a6833b06e2 0x1a242a6c61310dd 0xa1c1238087165e)) (q (w 0x16446fa83b1035a 0x148c3088cad06f2 0x12741698c7b0b46 0x19344a38631105a) (w 0x2842e6864f133e 0x195c35086650c5e 0xbe432a86d50cbe 0x3bc3b8831f05fa))))) (q (q (q (q (w 0x1e9443e85f519f2 0x192c33a83210542 0x29b217ec5e91032 0xc9c4bd82fd027a) (w 0x1f8c4cb8325137a 0x36409e8a370bd2 0x2e217ecc7b0bea 0x2c54123846500fa)) (q (w 0x25ec32b83270cca 0xc840fa82f9038a 0x1ed41c480990506 0x168c17e874b0546) (w 0x2064169832518f6 0x21f43d280ef0ee2 0x19d432686310c82 0x17a43f189970c96))) (q (q (w 0x36467c813d146e 0x11944f6407d8bea 0xbf62108b150b66 0x11641bcc5250359) (w 0x197c1238437010e 0x195c32a86650dca 0x2846188b8f038a 0x7d417c82fd064e)) (q (w 0x22641528321063a 0x18c44a3867500fa 0x265c326864b1172 0x1dc43f187a510fa) (w 0x4f451b85e91032 0xb4c1928c7b0b46 0x17d467c80ef01b2 0x113c30d8cd680fb)))) (q (q (q (w 0xde414341c59132 0x198c3508419010e 0x133c2178c95067e 0x21ba043c37109e6) (w 0x73c04381f58c36 0x16cc2db85d30bae 0x71422a894b082a 0xc9463d85a31132)) (q (w 0x18c445c807d093a 0x251c692864b0d6a 0x28406c89970c9a 0x33e40778771089e) (w 0x1f430a887d0bea 0x71630a807c810f 0x91e16282c1034d 0x11b417ec61b10cd))) (q (q (w 0x2cd417e433f9116 0x17a43b481c5067e 0x265c32586b5010e 0x17d407780d9064a) (w 0x1f6a043ccf900fa 0x144c25a41c59152 0x33e463d85b305ce 0x96463942fd8bea)) (q (w 0xa4312819501f2 0x192c35488a50106 0xbb418e89dd0cea 0xb4c40c82a505ce) (w 0x186c3d2882d0142 0x113c5978cd7093a 0x206415289c4867f 0x113c66b83798c36)))))) (q (q (q (q (q (w 0x1abc33e83788713 0x226417e8415067e 0x31ec2d18cf9010e 0x17d4192813d038a) (w 0x27ac64585d686f3 0x1b9c0bf43b18052 0x36c265862b0c5a 0xa9440c86cd0ee2)) (q (w 0x13cc27b83af0762 0xa41c4837910de 0x1ad437586a9114a 0x253433e86370ce2) (w 0xbf420a833f0d5e 0xc9463d85a31132 0x21c67c82d30bea 0x1e94416813d038a))) (q (q (w 0xe3c44f417f90fa 0xa740ca88f685fb 0x206219fc819063e 0x185419f43798c2a) (w 0x20b405082d30b46 0xbb435488a50052 0xc94338833f85ce 0x21c63d85e902fe)) (q (w 0xe2667c813d038a 0x7f44b18c4b0f89 0xebe10e82eb05ce 0x1794286852f18e9) (w 0x8741d785c31382 0x119430a8819063e 0xa6c1c486af165e 0x229401e85e902fe)))) (q (q (q (w 0xbb463d8415064a 0x4f40e2808705ce 0xc741bc438999f2 0xc942f4817f0712) (w 0x71404382e705da 0x22921c4ccf9027a 0x192c1d8c6250052 0xc744ee86750106)) (q (w 0x15741ed442f8142 0x14dc4428bc70a4a 0x6a463b834b133e 0xcfc14384590cf2) (w 0xf4050893d129a 0xebc18f433f914a 0x3a40ca833f0cea 0x168c452803d0052))) (q (q (w 0xbb4416849d05a6 0x170c63980f908ce 0x7f443f89830bca 0x206414e82eb05ce) (w 0x11942278ceb0c2a 0x945ce80d481d3 0x8743e2872702f2 0xcfe176831f1bde)) (q (w 0x192c35480e9085d 0x31cc07c833f0cea 0x18442e18cad12c6 0x260c30a85e51032) (w 0x1274169832519d6 0x21fc416844f0bea 0x119463d817f0f4a 0xbac17381fd05da))))) (q (q (q (q (w 0x33e409e81c5010e 0x1b62074c17f0a9a 0x21c19fccf9076a 0x8621d7c13d038a) (w 0x210c5d68557001e 0x20f221bc9630056 0x32b46d887c50cce 0x10dc18186111032)) (q (w 0x5fc05083af0e4e 0xbac17381fd05da 0x33e409e81c5010e 0x11c64a8410875f) (w 0xa406d8bf908d6 0x253449586a9165e 0x19ec309886f0c96 0xc7c491805d0cea))) (q (q (w 0x10543b88cad0486 0x72418486111032 0x33e463d819d0606 0x21f43d2882d0142) (w 0x11e10e81fd05da 0xd946568db11079 0x155c11888190e4e 0x11c4b1822d045e)) (q (w 0x11e0fe82ed0142 0xaa21bc3570aad 0x5fc19283af008e 0x71404382eb05ce) (w 0xe22023ccf9027a 0x7521c4c67d0c6e 0x2cbc5e380e900b2 0xac1c486af08b2)))) (q (q (q (w 0x16d44e0841512c6 0x223405080470a1a 0xb9c0fe8c7b02fe 0x4f40e2808705d6) (w 0x1844445404799f2 0x19d4656831d054a 0x4a4491864b044a 0x5fe32586a881d3)) (q (w 0x29444ee8675032a 0xc244458769054a 0x31ec2d182591382 0x17a441280a105a6) (w 0x14942c8438985da 0x25344cf828708b2 0xfcc33a8679127a 0x184c1f18cad063e))) (q (q (w 0x222c6258611043a 0x18941528083010a 0x1e8424e82d3085e 0x69c2fa803d104a) (w 0xbb4074803f0712 0xb9c0fe83250142 0x714043802b05d6 0x17a44388cf9027a)) (q (w 0x184465643af808e 0xc7c15282251116 0x1aa43258675063a 0xe2463980f9075e) (w 0x3a401f850d1102 0x21c17382ed1022 0x4f40e280a119f2 0xfe02385e9064a))))))) (q (q (q (q (q (q (w 0xd5c1a4855114bd 0x7540d98c730a6e 0xd5e5698397033a 0xd240df82ad1351) (w 0x306c13b85b3083e 0x2b4c1cb803f06ae 0x3a401e8041106a 0x2842fa832518f6)) (q (w 0xb9c0fe82ed10e2 0x4f40e2808705d6 0x17a4408802b19f2 0xa840d6403f808e) (w 0x18ac4ee82870cc2 0x1aa401480db032a 0xc7c33a864b127a 0x1da419f821d1246))) (q (q (w 0xc942d182590612 0x20943d080a105a6 0x71404382e705da 0x1c7c4088cf9027a) (w 0x148c02385e9007e 0x8bc19f40e998f6 0x7f443880e9034e 0x71404382eb05ce)) (q (w 0x1c7c0158cf9027a 0x3a602385e9007e 0x6b6025822f1895 0x222c35482a5192d) (w 0xe244e0876901ba 0x14340d68c1b0612 0x204401f871f01d2 0x11c2f4832518f6)))) (q (q (q (w 0x21c17582e703fa 0xac67c813d038a 0x3a61bb8b92807f 0x6b61a880411bd9) (w 0x1c7a12cc0591895 0x96441a81ad01d2 0x143444085b5082a 0x21c40d3832518f6)) (q (w 0xc0c1bb80470bd2 0x21c17582e703fa 0xac67c813d038a 0x185444540e9807e) (w 0x2cd41abc46d067f 0x192c35a861b10ce 0x6cc10c803d0252 0x1da40d3837701d2))) (q (q (w 0x7f401f86cd0606 0x21c401582e705d6 0x21c05080470bd2 0x4f40e28cf9064a) (w 0x2e3418c8218807f 0x18540df8aab162a 0x2b9428684210c32 0x11e0158c7b0bea)) (q (w 0x219a043c03f064e 0x286c44589f70dc6 0xd6c23288c11326 0x285425a84bb088e) (w 0x714192808700fa 0x16dc572850d12ca 0xc9c2fa84210b66 0x21e63d813d007e))))) (q (q (q (q (w 0x22644fb86e310dd 0x119446089931436 0x12d425d844706b6 0x714192807d142a) (w 0x16dc572850d12ca 0xc9c2fa84210b66 0x17a463d813d007e 0xfc1938047010e)) (q (w 0x3c45bd86d8807f 0x33e42fa803f199e 0xa8c109831c808f 0x1f63a5809d1032) (w 0x3c4043c0a316c9 0x84e67c85f501d3 0xd6e01f8ccf0056 0x14341a48437034d))) (q (q (w 0x28540e489b3088e 0x25944e585b50b66 0x294c0fe81ef18f6 0xfc66780f105d6) (w 0x1f20e4ccf90bea 0x1494473438999d6 0x22043b989411312 0x17a43a188110e3e)) (q (w 0xa8c4d243af8712 0x1d0c40887690ee6 0xc2461c83890bd2 0x155c30a8613034e) (w 0x4c0fe82ed0a1a 0x33e407880550272 0xeba1c4cccf0bea 0x8741178cad1a22)))) (q (q (q (w 0x25430a8b9d0c22 0x3c402a81390026 0x30e466785f519f2 0x44009853905da) (w 0x27040d380550272 0x7bc0e484150712 0x714023832706b6 0x294c0fe8325027a)) (q (w 0xfc66780f105d6 0x31ec4b28cf90bea 0x5dc0b58c72875f 0x4d41c489c1075e) (w 0x7bc0e4841500aa 0xc9463d896506b6 0xbac52981fd038a 0x17d401f8ccf01e2))) (q (q (w 0x4f4023832719f2 0x1f4239889882d7 0x1944532407d8e96 0x2044445809d063a) (w 0x27dc03e85e90e86 0x272c28985b280fb 0x333c67c8a5318f6 0x7260b585f5007e)) (q (w 0xfc66780f10db1 0x24ba1adccf90bea 0x1f402a830306ee 0x72420a835b0426) (w 0x7f4023832702d6 0x3c452982eb05da 0x17d40e2803f199e 0xfe192813d19f2)))))) (q (q (q (q (q (w 0xaa023c0ed135d 0x17dc3f3407d9692 0x8b4015416b904a 0x7f623686e28393) (w 0x199c0ed80591a05 0x24a109c3651212 0x36e4094432581fe 0x84e109802a86b7)) (q (w 0x34221c4c6df0ee9 0x2846d543af925a 0xbe40148194885f 0xc7445286a913d6) (w 0x10de33e86370ce2 0x352289cc771861 0x3fc069452f831e 0x153615486e281ff))) (q (q (w 0x157645188b507b1 0x4f609e824f1205 0x149a2dacd7f0f25 0x2a022e6c8a719c2) (w 0x130439d45d388de 0x13dc27a846f19d6 0x231c3f74625889e 0x85e60582168c5b)) (q (w 0x194639d80990fa1 0x282232acc830055 0x744565465783ce 0x198e46288028cbf) (w 0xf401581e50435 0xe4e1c988608ccb 0x1f1a0cac25b0329 0xa94448425b9786)))) (q (q (q (w 0x292a333c7dd1026 0x89438446d5854a 0x375a36cc7790f1a 0x1ba433d86031256) (w 0x62a36fc225063e 0x6be0d78d2b03ae 0x1ffa372c2a914cd 0x1b9e4c887550602)) (q (w 0x37c23b9c0f70231 0xd4422947b58462 0x22a615289dc8f8b 0xe741fd893913c5) (w 0x17a440c48b59476 0x35ec3f248c79022 0x231a47bc0f111cf 0x16c4b7801313ae))) (q (q (w 0x5447848f791ee 0x248e00a82189207 0x269c211492d80b6 0x1f640508788925f) (w 0x25be04e8b8a92cb 0x25ee3f285f31029 0x1a1a4c8c9cd0fc5 0x1fca343cdbd19c2)) (q (w 0x13c242ac8550bf2 0x1d024cbc4f319b2 0x1f1422a87d9013a 0x1f662108c048e83) (w 0x1d8440481570e35 0x8242d741579ab2 0x25406a8c9c8413 0x2f540b3877e9353))))) (q (q (q (q (w 0x4ec08684f501a6 0x116404a82951352 0x12ec20a84af0b5a 0x1d2c2f68d12821b) (w 0x29042798bd502f2 0x12be193813b09ea 0x26a63a585ed0e61 0x380452081610f91)) (q (w 0x26bc6cc89a8935f 0x11bc4cb8802935f 0x18cc4d48a4102c2 0x4342d984af135e) (w 0x173436886b5155e 0x13a410485070a4e 0x12ec30a861307c6 0x14ec1a183410c22))) (q (q (w 0x33846de838b070e 0xdfc67c83831476 0x24d46688c2d064e 0x17b43f8410d8aaa) (w 0x176c086420990fa 0x142c2938dbc821b 0x35ea1bfccf90a0e 0xe0e4d4862d02c2)) (q (w 0x338419384871135 0x24d4668834b117e 0x35543f4438799f2 0x16540518046895f) (w 0x13d41c185cd829e 0xfa41e989730d6a 0x351449a88931032 0x13d42e6862c8c67)))) (q (q (q (w 0xfa41e989730d6a 0x18cc2f687f90fca 0x16522e6cd45126a 0x24d409d814f126e) (w 0xc7c302858e8c67 0x15cc283852d18ee 0x229c4cf889f071e 0x1ad435d867d12e6)) (q (w 0xfa431984110d82 0x12ec3ff87f90fca 0x4923f8c03d19f2 0x3b4190859504fe) (w 0x14b425c8c7701b2 0xe3c2b985070b4e 0x18dc4b988a7113e 0x104436086b50cfa))) (q (q (w 0x17b444988190c66 0x33e449a84bb0fe2 0x2c2c6de49af807a 0x351427485cd135e) (w 0x33442f286150c26 0xd0467c86110976 0x12bc08683870686 0x25bc1f48ca0935f)) (q (w 0x121c4d48d45064e 0x12ec4d784970922 0x12bc08683870c22 0xe3c01e83d48923) (w 0x165407684b90272 0x114c04a809b082a 0x1ad44b9894d08ae 0x121c4cb89a9064e))))))))) (q (q (q (q (q (q (q (q (w 0xae449a8465092e 0x16a456b852c92df 0x227c1c785730a0e 0x13d435a8973114e) (w 0x224c40c83e90c66 0x12ec66887f10bda 0xf415c8cf90c22 0x36f42858b248fe3)) (q (w 0x25bc2f285cd0fe2 0x12ec6688d4509d2 0xd0c1a08cf90c22 0xae4257810d070e) (w 0x2a4a248c4911322 0x264456a8de516ea 0x2f241ff800b07be 0x26640768595157e))) (q (q (w 0x18542e18dcd01b2 0x228c2f285a7064e 0xe741308ac712ee 0x184c6a284e90922) (w 0x33441a08343021a 0x33e449a86110976 0x94458c80f2821b 0x16cc2ad863d033a)) (q (w 0x270c20f84470bca 0x146c2a8850b0692 0x2b3a1ffc39d0ae6 0x2afa1ffc3ff077e) (w 0x15cc28d83ff1142 0x24d43088cd1073a 0x114a1ffc10d19f2 0x189a223c4f112b6)))) (q (q (q (w 0x3f403c861f04be 0x31e406f81250086 0x1e9441682090b2a 0x264203cc5ed0ee2) (w 0x5b44d482a317a6 0x192418e807901fb 0x1b04393867d0c6e 0x10441128223043e)) (q (w 0x56c37382f30056 0x15443b886151032 0x24d425d85ed10fe 0x184465083e9021a) (w 0x1e61ff84af1a8a 0x1b7c01580fd0e1d 0x1ffc65086150fca 0x1f9207ecca107d2))) (q (q (w 0xbce528825f8c2a 0x19f43aa87ff01fa 0x3f665084110d82 0x3f607e86e704bd) (w 0x37606e80db0c55 0x3745498d47024d 0x37614e81990c4e 0xac06e87b11321)) (q (w 0xc7410e8223043e 0x18543f286e7063e 0x19f431b80fd0b2a 0xfa410484110d82) (w 0x1e642578d451942 0x97a06ec7550fce 0x15443aa80dd02b6 0x35141ff80790fe6))))) (q (q (q (q (w 0x43449a86110976 0x13d460c883c80f3 0xc7433d892b0822 0x185440c815b0dce) (w 0x18446508cf90976 0xa6c6a285510ee2 0x21fc49a8a2300f2 0x3f616389a881bb)) (q (w 0x11a06ec5ed01b9 0x3194015421f817e 0x58c2ca872701da 0x4ec30a8819029e) (w 0x165212fcd45126a 0xffe01e804f024e 0x264404b82bf1351 0x2a4c021809f0c56))) (q (q (w 0x29ec2ca4097824e 0x189c39383ff012e 0xbc411282230332 0xc8401582d905de) (w 0x20b41048935063a 0xfa414d85ed0f4a 0x104436086370cfa 0x17b4650825f06f2)) (q (w 0x184425d84e91a8a 0x37408683430682 0xc9a04bc613095e 0x24d41a58ce11136) (w 0x38c1f7828e85df 0x49c27a84f301c2 0x19d433d864b1256 0x8940298726851f)))) (q (q (q (w 0x1ad2178c3210056 0x1dfc59b8a4118a2 0xae416389911352 0x48414782f11032) (w 0x17b43d2882d0412 0xa3e193803d0536 0x97c14780570b29 0x25dc3098d4509d2)) (q (w 0x25c1ce82611146 0x3741a08343021a 0x24d425d8cd10bda 0x25e3088ca119f2) (w 0xf4c193848705dd 0x104435a89731892 0xf402b84af07d2 0x3762918ca119a2))) (q (q (w 0x19f41908d6d126d 0x32143f284110d82 0x4346f387e8821b 0xe1c1c78542821b) (w 0x10442aa89b90d6a 0x15c06e84af1b7a 0x334426d8551021a 0x328467c89350976)) (q (w 0x351404b87f30c22 0xbca06ec0790536 0x1044086c6c10cfa 0x15c12fc7ff095e) (w 0x43427a428f9942 0x24d425d853107be 0x351404b87ff19f2 0xa3c12f80790536)))))) (q (q (q (q (q (w 0x328425d80dd0eaa 0xa6c6a280970c22 0x3f43f240dd80f2 0x97e0ad815501fb) (w 0x9c10f80a3019d 0xe0c0b184970e1e 0x1d542a886150fca 0x24d406e813b04be)) (q (w 0x1e46a280970fe6 0x53c0a480fc81bb 0x309c4688a4081fb 0x2c5449a421f864e) (w 0x12ec10f848719a2 0x1e406e859501fa 0x25c3f985511a8a 0x2c5210fc9a9126a))) (q (q (w 0x1fcc2a88cd1090e 0x1ea12fc935012e 0x18dc3218a490052 0x344c52086c10cfa) (w 0x87c12f8327184e 0x1f9c3cc82091352 0x35142ca80fd0536 0x1e406e86150fca)) (q (w 0x18a210fc0970976 0xa0c17d82230106 0x19f4338831d0642 0x1fa41ef85308107) (w 0x492111c41109ea 0x88c36086370106 0xf412f83270142 0x82467c8cd10b46)))) (q (q (q (w 0x3f414d87ff0f32 0x18543f28d450b2a 0x184465080dd126a 0xafc4c880970976) (w 0xb0c1648c9903e6 0x1f62041c079043e 0x22940948327012a 0x1fa4029870e83e7)) (q (w 0x10446eb82230056 0x20c0f9864b0d6a 0x136c10f82bf1322 0x33e449a84bb19a2) (w 0x3f43f986111942 0x351403c80dd0b2a 0x19d41794083812e 0x165407e829b0ffe))) (q (q (w 0x1d546a2807901ba 0x27fa10fc0970106 0x22940f983270736 0x309a0f9c12701b2) (w 0x7cc5598991057e 0x49c09480d9012a 0x1fcc67c893519a2 0x1e406e859501fa)) (q (w 0x87c32580971a8a 0xf4086822283e7 0x3f4041875503e6 0x1e414d80dd0b2a) (w 0x33e449a84bb1a8a 0x25c3ff86111942 0xfa43fc40798c26 0x67c0d18c988107))))) (q (q (q (q (w 0x53c6bd4097834a 0x26440508a4501fa 0x1c9a06ec2c7057e 0x3f640c863919e2) (w 0x1f943aa8cf10e1d 0x53c0a680fd0bda 0x3f60908d450286 0x114c1a589d719c1)) (q (w 0x13dc01e86b5129a 0x43667c893514c6 0xf7c1e5803501e5 0x48406e80fd021a) (w 0x15fc6688a5d1a8a 0x12dc06c84b3082a 0x24d467c839b00f2 0x7fc2bd8bd4806b))) (q (q (w 0xf7c56783cb0066 0x3382019c57f0736 0x1f206ec34b13e6 0x253435a84f70276) (w 0x165401980dd08a6 0x1e42598415006a 0x3514245832708ca 0xe6c6688a5d092a)) (q (w 0x33e449a8097144e 0x25741178ad48067 0x1424343853b03c6 0x1a3c09d865b1692) (w 0x24c435a8b0f09ee 0x33843e286ab129a 0x24d424e8ccb095e 0x6c46de8d45012e)))) (q (q (q (w 0x257456a40358042 0x14ec09d81e31692 0x237c35a837f09ee 0xd2c22986ab129a) (w 0x22cc1e083dd0ad2 0x168c01a8c1700b2 0xb241d38d45012e 0x1e41cd84b3082a)) (q (w 0x33e46688845126a 0x328201ac0210362 0x12bc1f480dd8c22 0xd407ec3df182e) (w 0x33e464c8d45064e 0x15b467c4035926a 0xd4015410d83da 0x125424584650066))) (q (q (w 0x2062019c097144e 0x19fc2ca84c91196 0x103c347853f02da 0x1ad43088b0f1942) (w 0x253419a86151262 0x1f144a984470d56 0x332c2578ce10d0e 0x351449a849d0412)) (q (w 0x289201acdbd07be 0x22cc1ee80150c2a 0x105401a805907f2 0xe9c04b80790966) (w 0x141c6688afd033a 0x6841e0810d0ad2 0xd667c89350736 0x132440c86330ee1))))))) (q (q (q (q (q (q (w 0x1a1c29f868d0996 0xf4347865b0a12 0x111c6248b0f066a 0x32841f486cf1bb2) (w 0x24c435a86150c22 0x33843e286ab129a 0x82466585a31b7a 0x105466883a7093a)) (q (w 0x1e467c839b0966 0x2c6a086c4af126a 0x12546a2810d0bc2 0x1194245832719a2) (w 0x2afc67c8097144e 0xc9c1cd8033006a 0x122c2478495144e 0x119404b8cf9126a))) (q (q (w 0x1b3c57687c48067 0xd458d8dbc806b 0x376435a8973129a 0x24d403c8cd1095e) (w 0x32842f0846519f2 0x18546a283830c22 0x1262086c0330c26 0x184c08682610312)) (q (w 0x113c0198cf9126a 0x1c3c2f687268067 0x23941cd8992821b 0x1e46688033064e) (w 0xce04b8cf9126a 0x2c0c4c5671869 0x3520f9ccf90022 0x379410fc023064a)))) (q (q (q (w 0x1a5c4a38e011352 0xa546a289910d9e 0x2c5419386130bbe 0x1e425a84af071e) (w 0xe7428582ef1b7a 0x17041a485c30066 0x33e41cd8cd10b66 0x3740f98097126a)) (q (w 0x26a41c185d281bb 0x351415f83e903e7 0x1854309891b1942 0x2c5419385e50c22) (w 0x12bc1c78cd10066 0x88e49a8cf9073a 0x184c650889f1a89 0xe74257838f0c22))) (q (q (w 0x24cc12fc93519f2 0x88c29d837f0da2 0x142c17780dd0b52 0x33e41ce803319a2) (w 0xe3c0f940dd926a 0x24d467c839d095e 0xafc10f41f39a8a 0xe1a10fc9050152)) (q (w 0x2c541938ce10aaa 0x98666889350066 0x32846a283e903e5 0x98430881f38c26) (w 0xd242e182b9043e 0x3742ba85af15b2 0xcc58a8327012e 0xe74257839b19a2))))) (q (q (q (q (w 0x24d403c84b519f2 0x184430a81f281bb 0x12bc0198b15064e 0x37420f834904c2) (w 0xe7404b839b19a2 0xe320f9c93519f2 0x43444e800f180e 0x5b409c8087081e)) (q (w 0x8e0118ca1095e 0x16ac295853b0445 0xa5c14a8dbd0352 0x2844c882bf1456) (w 0x116404a80230b2a 0x25cc4a38a030db6 0x1854309825f0d2e 0xcc58a83270c22))) (q (q (w 0xd2413084b1082a 0xe6c66880dd083e 0x24d467c839d012e 0x17b43b8402383e6) (w 0x29620f9c75501bb 0x10540f9845302aa 0x165425b84b301da 0x3f423789351536)) (q (w 0xcc58a83271a8a 0x334403c893519f2 0x3f630989a90046 0x153c4dc8d8b1391) (w 0x165210fc50b117e 0xf402b8ac914c6 0x28ec1ee83df11de 0x36420f821f05de)))) (q (q (q (w 0x8c04b84b70966 0x184c6a2846f0696 0xcc58a832701fa 0x334403c893519f2) (w 0x30dc1ee40fd9352 0xd2c10f82ef0447 0x8c6688cf90066 0x2b540508ab484bf)) (q (w 0x1792130c9350b2a 0x2d8c4c1824303aa 0x2644130802b125a 0x169c2d686150532) (w 0xfec477855d0ad2 0x2afc00780150026 0x88c07e8327012e 0x107c67c8033162a))) (q (q (w 0x8c03c89350966 0x16c2111c61119a2 0x34c64c85c304d6 0x260c42180090026) (w 0x142c52e821f09da 0xcc04b8cf919a2 0x15f210fc02301fa 0xd042b482618402)) (q (w 0x33e40198b1506d2 0x88c49a8cd10046 0x170c2f2428f843e 0xcc6688c990ab6) (w 0x28c02a8016852b 0x1044f4810c85df 0x3fc06a42f1807a 0xbc4342809501ff)))))) (q (q (q (q (q (w 0x84177859501e6 0x2c341e482950362 0x9844c183410782 0xa3c2b484ed0402) (w 0xcc58a8327012e 0x97c07e8cd119f2 0x12cc20a84b701b2 0x12bc49a80790046)) (q (w 0xf4a100c21f0446 0xfa41bf803d0d36 0x17946a2853b03aa 0xb240f68ca10c26) (w 0xcc668819b0c22 0x227a0f6c25f01fa 0x119c499868d066a 0x1a1c1b586d1075a))) (q (q (w 0x156c65083e906fe 0x17943088d450a76 0x12741048ccb0c26 0x97c0198b15064e) (w 0x87c11184af082a 0x8c25985a70a0e 0x986668893500f2 0x7b41308df71305)) (q (w 0x33e404b82010b4e 0x8c25980fd19a2 0x88c257893500f2 0xeac19a868c83db) (w 0x31645044201879e 0x9841618c990056 0x98601180fd19f2 0x14ec2b683e91a81)))) (q (q (q (w 0x328430985e51a8a 0x169c13086110592 0xcc67c8cd10a0e 0x8c259825f01fa) (w 0x88c257893500f2 0x7b42b7821f1b7a 0x18b2011c02319f2 0x34b466f816111fe)) (q (w 0x2cbc5c189648067 0x114c60a845508a6 0x37644ad87c480f3 0x7b601188d281fb) (w 0x11942368b15064d 0x8a41178b4e843f 0x165412fcb950447 0x186c19482b484c3))) (q (q (w 0x16041838ce2851f 0xc2412f42958f06 0x97e14a861b1b12 0x31a2130c19d04c1) (w 0x88c07782e5049a 0x333c47e8be1098a 0x97e12f829585a6 0x97c6c48ce31799)) (q (w 0xcc41608b4c84bf 0xc0c1828b4e85df 0xa3e119828f05de 0xb4c66788fd1411) (w 0xb941268c1085df 0xb4c3c98ccf11fa 0x6fc10d42f18446 0x2e6c1068a9685e7))))) (q (q (q (q (w 0x1e04258841f12da 0x179c3c785eb0b66 0x333c51987930f0e 0x88c178826904ee) (w 0xa3c46e82ef046e 0xa52111c13b04be 0x97e1118261196a 0x986025801b0c75)) (q (w 0xaa111c2230055 0x9c406742698ad6 0x1314015427781aa 0xa5601e8654851f) (w 0xaa177c245007d 0x52c38642f18c7e 0x52c38c42fb8f92 0x1afc6a74325900e))) (q (q (w 0x30546cb43698696 0x1daa1b5c78d0f22 0x1d5a1bcc78d0282 0xaa415587530572) (w 0xe0e633832086ff 0xfa1bfc37f0e51 0x14a21c3cc7b049a 0x117a0e3c1cf038e)) (q (w 0x1cca0e7c41d08fe 0x56e394873d02b6 0x193a1d6c1530ec1 0x36b41f580411a2e) (w 0xfbe00a849a87a7 0xaa1ffc05b0436 0x154015440f809e 0x119444d88048923)))) (q (q (q (w 0x193c4988a631892 0x10845554495824e 0xfac70a8710892f 0x28843bc803d092a) (w 0x2d546308803101e 0x125661b800d001e 0x1a241ca86f50f89 0x8c54f43958d22)) (q (w 0x312434b89470f8a 0x224071839507c2 0x37b43e48a2f0fca 0xe563cd88011016) (w 0x1ad4094845109e5 0xf5434e89730c6e 0x12e425a838f0976 0x125406c8395082a))) (q (q (w 0x1de40058561007a 0x203c402849d1442 0x318424b8d4f1006 0x30dc006800f16aa) (w 0x18dc6298c6e872b 0xf542f6869d0fca 0xf425c838f1032 0x239a24ac497100a)) (q (w 0x37b424cc7c9145e 0x28bc26b80f28993 0x2a2c1c787c90966 0x105424a80d90dfe) (w 0x34005803d0992 0x202424b88050ef2 0x14ec32c80ba8a57 0xdd4511838d12c2)))))))) (q (q (q (q (q (q (w 0x312425983df0752 0x1bfc5018931071e 0x4a406c864d0c9e 0x1054228842d092a) (w 0x20342b085a3007a 0x1de400188011016 0x1194404880f100a 0x125c6a783950a56)) (q (w 0x28846308c371006 0x1324006800f16aa 0x2c01e8c371a9e 0x125c4028a210ef2) (w 0x340078b5518c2 0x36242498d728177 0x203426984d71446 0x1a4c46643758276))) (q (q (w 0x162c28485fd0d8e 0x280c36d85270e02 0x312434b89731172 0xf7c40c88171026) (w 0x141430986171186 0x4aa1cac8011016 0x1aac31b8931055e 0x1262157c4570d5e)) (q (w 0xe5423282af0142 0x22d44018d4f06ea 0x1de440685610b46 0x4ec5aa880f100a) (w 0xabc70a8ad4855f 0x288463084970176 0x2c0068003001e 0x14c01540bb807a)))) (q (q (q (w 0xdd61818cb0855f 0x1e321cac3030fa9 0xea640987210296 0x1eda17dc2fb0ee9) (w 0xaa216c5330bc2 0x6c66444519212 0xe1c5c981a6892b 0x46a24cc9db1906)) (q (w 0x1adc01544c984ea 0x14fe47b802a8a57 0x107c079855111c1 0x239a2a1c343177a) (w 0x23cc015454f8572 0xb4463d45558a9e 0x153e1e6854f0aaa 0xf3416888f318f5))) (q (q (w 0x10e406745558056 0x157614d8a948ab7 0x114a2b5c5e31c11 0x346456a456f88da) (w 0x1e022bec2b90276 0x19140154325864a 0x4f609e8c688aff 0xa5c14c81df17dd)) (q (w 0x8342b441df8a3a 0xfcc36f420d89fa 0x162e2aa80228a3b 0xee61df83b9157d) (w 0x329a2d3c00b0c41 0x10fc2ad42b18562 0x31ec1688cf88ab7 0x157418e45a9879a))))) (q (q (q (q (w 0x1b0402b867d13ae 0x136427a80f30dce 0x334420f88e10976 0x2b142aa854f1a8a) (w 0xff42be8d7107f2 0xe7455f83df080a 0xb4449a43fd9082 0x16a41e683fd18d2)) (q (w 0x153e0598a1c87fb 0x162c61b8ad10c39 0x15762d483fd0572 0x157420f86690c39) (w 0xae42aa8cd1126a 0xff62d483fd0b16 0xe746348a7510a9 0xff428d85211ae2))) (q (q (w 0x8ac10a43fd8b52 0x1d920f2c1bb03ca 0x157640687870282 0x13400d810900e9) (w 0x17a43b441098806 0x16a62f5875e8afb 0x1b9c015821d1695 0x1db22e1c31d0642)) (q (w 0x1dc412785cd8bce 0x174e0f98e091572 0x56a2efc3db0eb5 0x5840ab85e382da) (w 0x2adc262461f91ba 0x17ac3b846219466 0x10842e646278ebe 0x18a63b885eb0ebe)))) (q (q (q (w 0xfa46878aa50eb5 0x1732316c76b07be 0x1d6a2e6c1bf16aa 0xf7c1f48d0f122e) (w 0x17a448f46338ed6 0x173401546498bd6 0x178a2e6c5e90ed2 0x1dc22f1c8dd02c2)) (q (w 0x17a436245cd8b9a 0x24c435a83cf09ea 0x28422c86ab129a 0x1d3423584670bd6) (w 0x1d8c2f1816d01fa 0x1ca420a87710eb2 0x1dac1f483511312 0x1d4c30a87570c22))) (q (q (w 0x1d7430987610ba6 0x16b421440fd8c52 0x7ac078886305ca 0x1d343b484c517c2) (w 0x6b42f482ed0056 0x3f40ab87070a3a 0x1d5c3b886130ec2 0x3743aa87530c2a)) (q (w 0x18a43ae84150ba6 0x24ba07ec6110ed6 0x184430983db13ae 0x15c001852e8bc7) (w 0xa8c39485e30016 0x8942f483830ed2 0x1d840ab87071a1e 0x18543ab87710c26)))))) (q (q (q (w 0x1dac31485d30ea6 0x1d9c07e875b0c22 0x19241ee452f8b9a 0x1d6c297804d0bc7) (w 0x1dc42e6876701fa 0x14be5ff802a81fb 0x1d543b885e90ed2 0x173607e801501ba)) (q (w 0x24c4cd827518b5 0x354069818f087e 0x173468789890e52 0x3f41a580130012) (w 0x1d5c30987610c22 0x1d542e987530c2a 0x3f6314875d01ba 0x1da41ef8c170eb5))) (q (w 0x1ad42f484f71bb2 0x1dac1a58453129a 0x1d5c30f87710c22 0x105430986150ec2) (w 0x3f42dc84650eba 0x5cd8c52 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(12,12215115830),(17,2039994),(21,174),(22,4464548965583463874585),(25,8265123235306245652513),(26,56831271689372583368178656864042147919),(27,1094496220117393614),(29,111611974221965),(31,1917106),(34,133603213639863),(35,986375740105891990),(47,932332544577454225),(48,16241279009),(49,1058448728514699406),(50,66498631664601462463430801),(57,8855504637145870639246),(60,846820507706706249576388157522),(61,239478555724302879372056982676053456799775627191435274),(62,10738720921),(63,11806479192864883736605),(64,562165413741641321675455296180960576946210),(65,8855274878243026100282),(67,96217939001497),(68,15089733922307694649371),(71,65289853400927223210492040),(75,1876154),(79,117570471175457090184601610),(83,968389379344294041),(93,1094503914953367616),(94,129205167005838),(99,36558171682005433899783182154179158156),(104,564567458592767445992035500180),(110,10469466140),(115,86441553801713007995387935),(116,986391134476689561),(126,9187451442237694771228),(127,65288783368159464466333832),(132,8412728721337906045073),(133,1058467422225785007),(134,12483428368),(137,14832607381),(138,10671570977),(139,34155733468823776454246414),(145,1967611635298214628990811881299983),(151,720663361889706129),(158,15705260215),(171,1008911880117420065),(173,8265006121922442043416),(180,106115422740637),(181,15704997955),(182,10671562897),(186,1026944424931295389),(191,15237402448290388369434),(193,4564002723181297032928555589623839),(196,1058470720626278542),(197,1094477526137757862),(202,34456821090474779031592970),(204,14905419600110310195234),(213,108209708004949294739537960),(214,255041945254986797511415685137),(215,8966176068551893704873),(218,136901748514985),(219,8892371075658583056529),(220,136904701657257),(226,15704965174),(227,1612345298024603689),(228,12953460905),(229,1080966727188471920),(230,277330306866150144393750085666),(231,1094492921246458006),(234,128104850071694),(239,8597025012095827361942),(242,1085470326815842477),(244,1058458625931436205),(246,14631256184),(248,128655344214185),(249,12483526684),(250,12953026656),(254,36574286124867380379582496),(256,55497419007054343473973257905663180870),(260,1523813),(261,20605346391834527115220600851666583610),(262,8855495625549374685325),(265,136355549864143),(267,8855495625549576224910),(271,1094495114095239257),(272,11806208971389213605905),(273,6899793938080134864926),(287,8301958157414907936913),(291,1026926830329102489),(298,1089973376687325334),(299,37887480728195765903539943364824760456),(300,113811266068649),(301,9150449853955188408377),(303,6899870500373311791134),(304,53199193202680189032800401),(305,128655746875456),(306,1058459725644292241),(308,129758144512187),(310,1103507265045233832),(315,7969808679346279465096),(316,16442949781),(317,129206643695786),(325,102816619585687),(326,127005942538418),(327,129205234262170),(330,102815948218383),(342,127007620407462),(343,13892722831),(344,55315034689386229911437448),(346,869298093518168209),(347,1012731670813146649329471381536),(348,1581239),(360,133603213631566),(368,864778000343892001),(375,1916979),(376,128655344058510),(377,127005338452110),(379,7084252354570109820987),(381,7084369466307731963937),(382,12323339334091253866566),(396,1117024664621359281),(401,102816485294234),(402,8043645194136902647841),(403,1753174),(404,8265010643666361106462),(406,9150449837458353037343),(407,73450656103665879947215002),(414,155185875094005305429377127046689518272544),(415,128655813443690),(418,14430052505),(422,3579060206902842753046),(423,1058466873409683661),(425,1468229558850879559),(427,8633945479504779223127),(429,279803768244540444497489870862),(436,337600488154303128186839946537210911187008),(437,7261716728910819167369514036420638),(441,986394433816969373),(442,1094480824873951386),(443,8633945520192078864556),(444,8855148809891133005857),(445,1094495120404390089),(446,86447125146319662665621518),(447,702645112874147868),(449,309519165554777856006695551008),(450,63173790476717909945294998),(451,15705006261),(452,7084369466306188484638),(456,133605831155925),(457,1053962167894270027),(458,1094480824873951402),(468,8855301933380123099169),(470,8264843959344669401113),(471,11843354684208932642848),(472,3189129079498663883898924197570815715130433554),(474,127005405601937),(476,14832754893),(477,129207784546474),(483,66800826302568819349110920),(489,255044967754003262176997064721),(491,2535600817311215543840439949131810),(497,1835104),(498,113811198918822),(499,2515308503280075497729613917339700),(503,1053962173465026702),(504,11843165497286361038865),(506,8412728726838752960665),(507,34156139369260888915304480),(508,1085492868750647503),(509,1026944424327389391),(510,1695927),(511,8634058125026035843231),(515,1094498419207757977),(516,1085492868750647441),(519,10671497359),(520,12987016787981905813536),(523,19647258430245742634549270),(524,12470512453668838203410),(534,1080990919330308294),(535,103366957998188231465033759),(537,1085463728873414798),(538,29319698112935438443741216),(539,589388002770738417019819339684221330645021),(542,133605831123122),(544,1042418959786412277015595376678),(545,133056611459186),(546,1053965470992179231),(547,29319845722928921512116294),(550,73752592536779443454320793),(552,15571148998),(564,8671010152272834715817),(571,12987052816778052313120),(576,8412728729038447386839),(582,1026944424662892697),(584,1302671),(586,7969745628951496261777),(587,133605361377423),(588,8412557567510642303118),(589,1053962173465280654),(591,436899197472727065),(595,66497856833787026402918545),(599,13825949774),(609,9150566911255912357917),(610,1058449279075868826),(611,123159933321309),(612,66497598520821549844570252),(614,123315045737123898500644930),(624,10551893430268634284049),(625,864776898683871263),(626,1058472369826644083),(627,8633859946850014077069),(630,1058470170803519662),(631,118761685909711),(638,111611974123661),(644,194621209395299),(646,15705358563),(647,16242229475),(648,16242262243),(649,93694961005834405492809743),(652,103916131229862),(654,37783101264002722077868049),(661,132502292406414),(663,129205166981265),(664,1058466322915647630),(671,986402130733817920),(672,12618009843415447429145),(673,4929207434422672393067064959680654),(675,4192710258614144095408718211193115768867061794),(676,931005871429744064899861381174),(677,11437787561850562945079),(678,299616551934913580619228512281),(679,118211594543287),(680,1026942225773822109),(681,1089933789302071357),(682,13893066935),(683,1121523314097250473),(684,1117024664621465777),(685,7859263322892843270280),(686,1031429878388588577),(687,1117024664621220008),(693,1121524412870746278),(695,12618117935304398225478),(697,1080993118353596618),(698,1121529913046376658),(699,103916332564659),(700,8966176092744169758924),(701,1085496717511073962),(702,128653330456604),(703,13892976806),(704,1008911880251703329),(705,15906078861),(706,131957301805228),(708,710614156725252678529719926816),(709,16711803063),(713,16241590296),(714,12483543070),(715,101167352111254),(717,12885647424),(723,13960339607),(724,119857237434396),(730,711647914283884559),(732,119861331804371),(733,109413152407694),(735,12282306713),(737,11806695415675917631520),(739,15680277460337350688838),(740,136355885498548),(741,136355885252788),(742,9187428917642488152092),(743,309521583996816496009782427728),(745,101167351955484),(751,7674737333160829894684),(753,62569216778349864358101020),(759,34155069282441684479819793),(762,1917146),(765,34156139261164601313984526),(772,888878731603387024313852297264),(774,1040455772025577647),(775,13893189713),(783,8265006121918751318049),(784,71031476294353117611524250),(785,1769950939722170378),(786,106393515591103980252037152),(787,14631010332),(788,118211661234204),(789,1823994135250616330),(790,8855405515068886622236),(791,15089887040847405711394),(792,3449143),(793,8855477572662924550172),(794,3514655),(795,3547423),(796,1008893188419584033),(797,53199119357155448965939336),(798,1080992019110232231),(799,1053944579131490446),(800,3449113),(801,3547417),(802,113811266068646),(803,188022327369750),(804,914316494652424220),(805,3383583),(808,8043600154838469697559),(809,114363102470286),(810,102815948218510),(811,129204428857517),(814,2398324453952106733582),(815,100617193595030),(817,4178651781483321457139046485983264),(818,102815948390415),(819,9150666030035837517881),(821,3579082724898160984081),(824,3547447),(825,3579064710499651502097),(830,3547457),(832,1085496717980852429),(833,14942313105852063088706),(835,569514684613642303519270297682),(842,10551893412126692425745),(844,134704604553426),(847,1008911879848984609),(850,1026942225639629000),(852,10551929453568162258970),(854,13208413754460270772294),(856,3416411),(857,1040451374918820039),(859,1085463728604979342),(862,100953829121806994521063503),(865,11806208973589243494429),(869,34156139369264188121284678),(870,869297544366366874),(871,100949475365906288218857546),(874,96718677800160054364004384),(875,8375664079363223412878),(876,8855301933380122583070),(880,24181431293125797785845777),(881,36574286124867380446691360),(882,299615645461932311582196629529),(883,102265050898493),(884,34156139261156903793066016),(886,127008090284182),(887,123709756661965),(888,10738720922),(891,1089973926376063130),(892,24181431311140196295327758),(893,118208171557006),(894,12987052816778589241376),(895,23879015370781403396653070),(897,1117026313418776754),(901,113808983597127),(907,12323339334091253866510),(924,1053956124741853350),(928,846820506821127387566534443087),(932,1117015867252736089),(953,544759510679549847462653173908),(959,963870386419859479),(962,8375664084311025746090),(970,127007486197935),(971,1085494518957334697),(974,539769061058762446553242501160),(980,133055538471123),(983,12214255646),(985,118761685901462),(986,1085492866602901679),(988,932356735510749238),(989,36574286156395326617550880),(990,936862535235526815),(991,131953946189936),(993,1544801199621603384),(994,12618036865563303231567),(999,1540347076876484630),(1013,8265105217604838694970),(1014,11812552870),(1019,15704998013),(1047,1094477526070411414),(1055,8043744286519219970071),(1065,1396214294466838550),(1068,113643491624268673533354039),(1070,15772115115),(1073,129207784317098),(1082,129205167079578),(1092,114363102445727),(1101,1094495120471548102),(1103,12322934001327489499206),(1104,125359158403281),(1106,10551929453568162258958),(1107,3383655),(1108,36572404390318332344270870),(1109,2629919),(1110,8043645194137707954209),(1111,9150621011627119288416),(1112,9150593972441799458873),(1114,73450914538247790649794758),(1115,19647110820264355939172366),(1116,3449209),(1117,36574286084320138514333728),(1118,1697919189174255696),(1119,1094503917638443206),(1120,1026940026482163865),(1121,123702105399360),(1122,34155991763780352463994912),(1123,15705047104),(1124,36574286124865180886564896),(1125,12986944725439260139551),(1126,13872496542763753201752),(1127,2892063),(1130,1040450275608510671),(1131,127243907148985244444270679),(1132,136355885252797),(1133,36573843430029008950460454),(1134,1008911880251736097),(1135,3481959),(1136,1058466873409683663),(1137,12214755382),(1138,1094495670428688586),(1139,12886425664),(1140,8523422700980246069390),(1141,8412692695292820635790),(1142,3023183),(1143,1026937277300465809),(1144,1058448728514674830),(1146,11843201538727830872090),(1148,1094478076094898346),(1149,13892837519),(1150,1058439931279917086),(1152,127008090284185),(1153,1058455326389821582),(1155,1008893187613794337),(1157,1013423728900579470),(1158,1013406134097330321),(1159,11437526296992653131814),(1160,11806479192865622130736),(1161,1080959577744744497),(1162,8412710711340798976150),(1164,10551974489564368805902),(1165,102266998014131),(1166,1013416029701980302),(1167,7490080713748104462364),(1168,9150666051479267631279),(1169,109413219557518),(1170,851266649557827642),(1171,968361891486441614),(1172,932341340871843994),(1173,3514721),(1176,3481935),(1177,3514703),(1178,1786042),(1180,8412728729038447321295),(1181,932356186829086879),(1182,3383607),(1183,36572404367797585294180384),(1184,19647073926779507122053142),(1185,26296165943667166837727258),(1186,16926990787607296603275286),(1187,3449175),(1188,1292580927314640918),(1189,26599578080260235488083990),(1190,3383639),(1191,3088727),(1192,2547999),(1193,26599578134329822517215302),(1194,1085496716705767594),(1195,1040432131183337622),(1196,9150593984536427307062),(1197,2892119),(1198,1026926829993599151),(1199,6899906540717217112215),(1200,14315123807345938333762),(1201,98967590600828),(1202,8486322015906839584791),(1203,29319845722916825407553568),(1204,986391133402873998),(1205,1058448728581857446),(1206,1062978718233223343),(1208,1094504467595583658),(1209,3383631),(1210,29319845686895725909377038),(1212,1094503917571162290),(1213,133053793386560),(1214,24181431311140196295327761),(1215,8670987648019868377263),(1216,1085494517078286505),(1217,1121521663957368985),(1218,1013428126947156118),(1219,819754099772031030),(1221,127558852591799),(1222,1040432130981970062),(1223,100617327722526),(1224,12483739702),(1225,1121521666105204940),(1226,869294795520090166),(1229,116560246309013),(1230,1117026313418997970),(1231,3481969),(1232,118761685852343),(1233,72846304000435343800713352),(1234,4612122915974116999197),(1235,1080987070167130256),(1236,12483493912),(1237,120406858686539),(1238,15503646887),(1240,1116998273120780461),(1241,1053962723422486682),(1242,65289669010057027776749704),(1243,7121294492848293650486),(1244,8966198612941531087050),(1245,102816753819802),(1246,1121529912576630937),(1247,9150639008432972570679),(1248,1121529913046163637),(1251,1116976274834137143),(1252,8670987640872774353070),(1253,990912328639144095),(1255,13872496542762075086873),(1256,113810192195734),(1257,1400676665629884454),(1258,74961665682618988334882871),(1259,1058466322848465038),(1260,1040428282691272873),(1261,1058448728581857422),(1262,19647258430258388293386262),(1263,103915594293390),(1264,96218677321870),(1266,134706416500947),(1267,113810125045910),(1269,11437373169657520209951),(1271,1693481561116835896),(1272,109412145684622),(1273,113813011087519),(1274,1013423728900710542),(1276,120407261962397),(1277,972895730905194646),(1278,1116998272919207993),(1279,1094495120404332698),(1280,111225787599529899735916561),(1281,3449191),(1282,128107534688406),(1283,1058469622188712090),(1284,11812593834),(1285,1058469622188753101),(1286,14430126247),(1287,11141234737),(1288,936862535503962271),(1289,118211594494102),(1290,120410617782426),(1291,8855301946026721869968),(1292,1013428127954157718),(1293,1026944424662982860),(1294,118211594543254),(1295,8080646800015419990166),(1297,1026944424931451080),(1299,1121521666105114777),(1300,1693488158186733624),(1302,1441962),(1303,1094477526070509718),(1304,1094477526070542490),(1305,1058448728716075162),(1306,1094495120471548054),(1308,1094498968963555482),(1309,1058466322915647686),(1310,1094498966815826037),(1311,109412078534798),(1313,299615645461932312131952443417),(1315,12214558774),(1317,11806479192865622130720),(1318,8966171583096624423118),(1319,16926990841650492131688462),(1322,34155069322960886986653713),(1323,14631223350),(1324,1544788004408262688),(1325,29319698144468883111936022),(1328,29319698112917294823981078),(1332,29319845722928921377816598),(1333,936845490254913676),(1335,1013413832088191132),(1336,869290946491195534),(1337,788217356233130129),(1339,66498447071048940483936400),(1340,932347937874485393),(1342,1026938926433222798),(1343,1589814654229102662),(1344,29319698112943136233275424),(1345,102815746965565),(1346,1292563883072307222),(1347,869296444452053046),(1348,13577312604388730871887),(1349,26599578080272879938953242),(1350,1008893188419747873),(1351,127008023134358),(1352,932356185285451857),(1353,29319845686869884500394006),(1354,13356171447),(1356,8929070911221921120426),(1357,3579060207452397232153),(1358,9150666051479267508390),(1360,851283145722814619),(1361,1950157048700657686),(1362,118211460325521),(1363,9187487469936544645264),(1364,128457039213589584102948912),(1365,14430126223),(1366,1094498968896454834),(1367,3514711),(1368,118761685827751),(1369,8966144560948835467414),(1373,14497276114),(1374,864795044317896860),(1375,13960339658),(1376,118211594543306),(1377,8707921672962785788108),(1378,8412701700842472407194),(1379,8855495625552529318092),(1380,1008893188151312417),(1382,542278793642921171429886263318),(1384,8670996659067816632462),(1385,8412701699742960402574),(1386,1008911880251637793),(1388,1094498968359354550),(1389,1121496924475826326),(1390,87971601760401),(1391,990912328102273183),(1392,8634058125027579388063),(1393,1026938926433427615),(1394,1094498968963571890),(1395,1094498968963571893),(1396,54408008319310178454085665),(1397,120960976511003),(1399,34155991687204313848217632),(1400,544757697290793403921059741836),(1401,118211594076303),(1402,8966135553749580988598),(1403,11806461196059701379097),(1404,824258249557745814),(1405,74962366992199753001500882),(1406,1094504467595583690),(1407,1044962121573015718),(1410,1040432681274695830),(1411,118208238706830),(1412,15503999119),(1414,1085496717980950733),(1415,827043686533867342118183862342),(1416,7564079388915934544008),(1417,127008023134391),(1418,133605361385687),(1419,127008760971415),(1422,56524034363536096271450254),(1423,13577312602188029493265),(1424,8966176069101918019757),(1425,16174686353),(1427,10551785325185745502233),(1428,130306826453197),(1429,1094502817254269082),(1431,12617969311018801094687),(1432,62871706577752443885592712),(1433,118209782366383),(1434,12987070831177165439005),(1435,26296202859679909463449614),(1436,12322934001327489499150),(1437,1058472916629209118),(1438,1121530461661241528),(1439,8929021365024385925136),(1440,1089970077414260850),(1441,8929093425371431690354),(1442,837768498281513018),(1443,986391134678106271),(1444,96218006151321),(1445,102816149790893),(1446,56523923687580202316316702),(1447,810742502202261534),(1448,864790096045736000),(1449,103915594293407),(1450,1094503917571063974),(1451,8486466149785069477952),(1452,1094503917638443174),(1453,102816753819818),(1454,101716571013289),(1455,121510666354899),(1456,7969898751338826875028),(1457,837765749569536142),(1459,842269349196808334),(1461,1080977166776803345),(1462,119857237205085),(1463,100617059385495),(1464,1013397337601654926),(1465,9150287705671201398812),(1467,833266548525547670),(1468,118209245339802),(1470,1117026313418735794),(1471,986391685037899935),(1472,8929070911222122463386),(1474,53199082463666751791022216),(1475,91819959640206),(1476,1058470170803527855),(1478,127558852731055),(1479,26296202859679909463449626),(1480,127008761053359),(1481,96768768680081),(1483,792729753094504593),(1484,96218677321873),(1485,1026944424327389329),(1486,11812593815),(1487,1053962173465305230),(1488,1085496717980590253),(1489,13577348635934797389872),(1490,1040432681274704047),(1491,990912328639144093),(1492,255044967790932805512935505942),(1493,792729753094307879),(1495,14631026718),(1496,1008921775722152029),(1497,66498484158208914712928410),(1498,7121262966551994310710),(1499,68917073743773313178796185),(1500,8670983144970063831185),(1501,120406858768467),(1502,8670996655768945770638),(1503,927820696397815889),(1504,7600761199081552486428),(1507,1035941172315086919),(1508,12349530255),(1509,7084252339176946802713),(1511,1117019159747502185),(1512,8707921672960638042284),(1513,101167352111263),(1514,1080987069696835665),(1515,133053457760431),(1516,9150639029324163661929),(1517,1116991675178483832),(1518,255044967790932804960025493521),(1519,131954348261472),(1520,129205167063215),(1521,1058442681200779430),(1522,54408192786748712834834463),(1523,9150679559526753444023),(1524,8412701705241055862938),(1525,8412728729038313152669),(1526,124806650757288),(1527,8412557571359201657000),(1528,8929151952371149840465),(1529,13872496542763753201720),(1530,1058452027854938273),(1531,1099011914909573335),(1532,15089733908563597959195),(1533,990912328102273181),(1534,68915671624569631903293594),(1535,1058448728514674833),(1537,8412557571909225906343),(1538,8412710711340798935190),(1540,68613513974664914764382374),(1541,1080993118353236138),(1542,1040432681274720431),(1543,13208413754460270772262),(1545,1040437628540108969),(1547,129207314809039),(1548,129207314800721),(1549,1053941280395296874),(1550,945838393240854617),(1551,96768768688297),(1552,963853886832238615),(1553,702645114417979425),(1554,544755279439118145865691332752),(1555,7896044219949998620695),(1557,1008905284121591904),(1558,1094502817254269129),(1559,1099011915513651410),(1560,11437373169657520111647),(1561,4543799557155107736773363735101585),(1562,11409866894),(1563,1695887),(1564,15705309280),(1565,15034171488),(1566,8966176086146227331247),(1567,113643491678320666228826199),(1569,8855301948225745174700),(1570,10201292824),(1572,12322888959833724805134),(1573,96768768680078),(1574,11437733493362508881970),(1575,74962256293718159898493070),(1576,15237276345301798739990),(1577,133603213631631),(1578,15237519564973598654478),(1579,129207784399023),(1580,129206173704365),(1582,65288746582760457151651976),(1583,123617129618052973334986786),(1584,14631305280),(1585,9150404801458388541468),(1586,788217906391629969),(1588,1982682),(1589,8357145076113027251948350610014240),(1590,1020100375767547252664519032864),(1592,871584748658485019619367772192),(1593,7084391996402779259034),(1594,11812520078),(1595,3288653839),(1597,1982698),(1598,927827290380312637),(1599,8966158076141804273692),(1600,8338820125312871612444),(1601,842269349196734606),(1603,824254950418817166),(1604,1085492866602901649),(1606,9150404794861318774800),(1607,8855446081008154804368),(1608,128654740144299),(1609,96722920871102612439957536),(1610,123314123386407213708361757),(1612,102266662387880),(1613,37783396393906147640672288),(1615,8928926761944420720733),(1616,16107651184),(1618,66196547657538609962229900),(1619,55617266144289887205113992),(1620,702640713217089569),(1622,16108044400),(1623,13208332681419566997542),(1625,16107913328),(1627,11843318655411913613344),(1628,9150512907648506642489),(1629,65289853400915678606860424),(1630,1026919682966642856),(1631,73451099037210425460940954),(1632,8633945525140551712796),(1633,931005871798895159290219675704),(1634,136355146842232),(1635,1982523),(1638,128655344189494),(1639,15704768542),(1640,1982650),(1641,14630912016),(1642,15436824678),(1643,1008923972597653593),(1645,711652310518341665),(1646,846853145309220564801958363154),(1648,1035941176475836487),(1649,711654513232846881),(1651,9150422813660022513722),(1652,1116976278793887833),(1653,963853891463290969),(1654,711652313672720417),(1655,56826155070416369027842188),(1657,129205166981262),(1658,8670987648569691291822),(1659,986406529787338927),(1660,1917114),(1661,1117026313419038930),(1662,8929151952371149709393),(1663,16643981371),(1664,16644522104),(1666,120409073909919),(1667,1040450275608486038),(1668,12987052816778924843040),(1669,810742502202245148),(1670,7121285486749087408281),(1671,8855139796093801996316),(1672,8855328947281171587153),(1674,128652525150224),(1678,9150454359204419666040),(1679,8929093430319905046642),(1680,12359674331350228451345),(1681,100949475365900790123339790),(1682,188030850195478),(1687,16107069552),(1688,16643981427),(1689,16644980856),(1690,14630977560),(1691,9150593952648576835612),(1692,8966176091094701007063),(1693,279803768576640410460558196758),(1694,9150593984536695742522),(1695,128657894359136),(1698,15033909344),(1700,16644784248),(1701,16644915320),(1702,1085468127255675049),(1703,8486466157489234174016),(1704,864776896872423488),(1705,120410079993939),(1707,1008889889078911009),(1709,1085481321395208337),(1710,6973693518111768363158),(1711,1117026313418793143),(1712,68915671633582329186009230),(1713,65289853522512868277403784),(1714,702645114417717281),(1715,118208238706833),(1716,12684992654),(1717,62871669612204502599975048),(1719,601709589665870997346227699912),(1721,65289816399338940839149704),(1722,11812552846),(1723,11409670193),(1724,14497276047),(1725,12885426235),(1728,8265123235304366096417),(1729,8634085111984552419361),(1730,8634085138376321482785),(1731,29319698144469983294652438),(1732,864778000343957537),(1734,8634085138375918829601),(1735,2398346975798534291481),(1736,65289927295978364233457804),(1737,8855419053355559501905),(1738,7600923336367873310753),(1740,534846318737317434148089176200),(1741,96723215973969593341706272),(1742,127008761372847),(1743,968376735967207581),(1744,7121285482350571135129),(1745,11745443889),(1746,11806704430571753766944),(1747,8264961087019841667105),(1748,129758144315579),(1751,1585388571379499040),(1753,2398324453952576544793),(1754,15200626076826045120544),(1755,12986944727088460570656),(1757,1932097572630626336),(1758,15436562534),(1759,68916852234211894783967389),(1760,1932097572362125344),(1761,96722736381154319414001696),(1762,13577312604387119996945),(1763,10551929459065653248025),(1764,7600761162795520892959),(1765,11806974655895244832800),(1766,1058466323049865370),(1767,12987070831177367224352),(1768,869297543829495962),(1769,106115422871725),(1770,15237366406848918536209),(1772,12987016787981637378080),(1773,127007485976746),(1775,886434588447054839993682411584),(1776,12986944724889504055321),(1777,118209245347999),(1778,7969898764532966408340),(1779,1058466322848489614),(1780,1932097572630560800),(1781,62871263855890825760309384),(1782,26297162157928485549760526),(1785,596756014607177867081553363110),(1788,12550774955),(1789,12322933991431280402446),(1790,1117024664487215287),(1791,12617969311017995788313),(1793,8855486620551022502030),(1794,113813212414094),(1795,12282306727),(1796,102816686727334),(1797,1441943),(1798,133604018970807),(1799,1499303),(1800,986391135013691551),(1802,1187983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x343c3ad804d11d5 0x184c3b0876507d2 0xaa32cc6110ed6 0x1d34078865b810e) (w 0x25342a08b2f0e52 0x173432c84f70d6a 0x3f423284390b72 0x1d4c20a86290eba)) (q (w 0x187c2e980dd0eaa 0x184c30a87610eae 0x1d6c02b874c81fb 0x1d743b38c49114a) (w 0xf40068aab0a6e 0xa140d48a0e8b73 0x1d74151809d0642 0x1d4c247847d0e52))) (q (q (w 0x1d843ab861f0ba6 0x13a223ec6130c2a 0xd4085c02b0216 0xc9c61e802a806b) (w 0x1da46178767006a 0x179c2f4875f0eda 0x11f4475875b0bd6 0x19c44b9894d0b72)) (q (w 0x1b0435a867d0c6e 0x11942f085dd09ee 0x1dc4308876b0eca 0x174c06e87550ea6) (w 0x18543b087570c3e 0x12ca01ac0fd0c26 0x1d84367838f0216 0x1d7c308876b0c26)))) (q (q (q (w 0x1dc42f487690bd6 0x22fc2ed8c2e8217 0x1db43b4810b0ece 0x42e3b885e70bd2) (w 0x36423ec6a90e99 0x2db4247cbb11396 0x180c36545b98976 0x1d9c5078351118a)) (q (w 0x30bc283853b0c7a 0xd0c2e085750bca 0x18543b087570c3e 0x1da42f3876d0c26) (w 0x1d74308876b0bd2 0x17363b880fd1576 0x1ad427a84bb091d 0x42c34e89730c6e))) (q (q (w 0x1dc42f5875f0b9a 0x3743aa85d30ea6 0x18543b087570c3e 0xd455d875d0c26) (w 0x16e427a410b81fa 0x1a744b986370d6a 0x1d6a247c6130ec2 0x42e3b8810b0bc6)) (q (w 0x244c32e80d50e51 0x13402c874d031e 0x2c01e875700ae 0x31fc3b645b98006) (w 0x1d9c2f385e91612 0xf42dc875b1892 0x2aec3ae848f0216 0x1d4c3b88611006a))))) (q (q (q (q (w 0x187c06e87550ba6 0x184c30a87610eae 0x33cc3b4403581fa 0xd400a800f0bd2) (w 0xd606e87550ee2 0x1d6c026864907b1 0xd41ef83e91a1e 0x18443b586130ec2)) (q (w 0x10845d840358ee2 0x2a443ad40dd96da 0x19ec495841109ea 0x1dac30987610b86) (w 0xa6c30a87570c22 0x15464140fd806a 0x185430980fd02ae 0x74c02a8d6081fb))) (q (q (w 0x42e01a87651a16 0x2d6c13381eb007d 0xd407e810b02af 0x55e0ab803481fb) (w 0x2e4c3ad85ef0e0d 0xb2c04c81d704b2 0x1d5c308876b0ea6 0x1ca401a829b0c2a)) (q (w 0x1d6c65b85c28597 0x1d8415e858b1a16 0x1d5c308876b0c26 0x123e01a829b0c2a) (w 0x104427a860f0eb5 0x342c2e1867b1256 0x1d8424782cb0592 0xa6c3ab86110ed6)))) (q (q (q (w 0x184c46e8157006a 0xac07e874d0c2a 0x343c15783d881fb 0x104427a875b07be) (w 0x1d8418e867b1256 0xa6c308876b0c26 0x18543ab86e7006a 0x184c3b0861f01fa)) (q (w 0x1d5a07ec6150eae 0x184c3b086150c3e 0x2db456f81f2855f 0x3f425d86130ec2) (w 0x192c14a81268593 0xaf40d385c30cea 0x18543ab87650566 0xabc06c80350536))) (q (q (w 0x12dc16480f30e9a 0x12ec309876116da 0x5fc3ae429581fa 0x1db418e88e50cea) (w 0xa543a985e70c0e 0x1d5c3b882c90e9a 0x36401a829b0c2a 0x184c3b08b6d096e)) (q (w 0x3f615780fd0976 0x1c1c68782250705 0x184c3b082af01fa 0x1d5c3b886110ed6) (w 0x3f601a829b0c2a 0x5fe07e86490ee1 0x320c6b081d31a15 0x1c1c01e802b02ae)))))) (q (q (q (q (q (w 0x1d940bf8a550df2 0xe3c01a86110ed6 0x19220abc0fd0e9a 0x184c3b0815707d2) (w 0x3f43b886110ed6 0x144500870682af 0xf459c875b123e 0xa0c3a94051871e)) (q (w 0x14409c80950516 0x1d7c0788c73048a 0x24f44b9899f0bd6 0x184c3b086750cf2) (w 0x1d5c3b886110ed6 0x3f401a829b0c2a 0x170c085802a80a3 0xa6c30a875700a2))) (q (q (w 0x16a2028c157006a 0x55c02889bb01e2 0x1d82028c0350ee2 0x1545b341578c3e) (w 0x14406c89bb0216 0x42e0158035055e 0x2ce20bfcb670055 0x19d43ad89730cca)) (q (w 0xa2468585c30b16 0x1dac3098761057a 0xe3c14d87570c22 0x3644dd8c7301fa) (w 0x185401a82af00a2 0x18b406e84f481fb 0x24ac4f5832704a6 0x184433a867b127a)))) (q (q (q (w 0x91414d86130ec2 0x14406c89bb18e6 0x1d3430a8035055e 0x14607e87530216) (w 0x8740158be10af9 0x1dc415780510642 0xd414d86150eae 0x67450b403583e6)) (q (w 0x37655d832680a3 0x86407ec59d0a69 0x1332085c1bf1612 0x114c487836d056e) (w 0x2ec41738415048a 0x11b43b887590ec6 0x94e01a876f0ec2 0x94c06c80f108f9))) (q (q (w 0x19f431b8671129a 0x232437986eb05da 0x318c0fe85d71176 0x1d5c30f8d5f0ea6) (w 0x185c3b0846d0c32 0x94e31380350ede 0xa260548e0f052d 0x22ec14d837f18c6)) (q (w 0x1d5c30f82530dce 0x185c3b0846d0c32 0xdfa129c0350ede 0xd43b7829b0512) (w 0x14941a58c808513 0x243c22988590352 0x19dc49e894d1172 0x11b430c87570cea))))) (q (q (q (q (w 0xd43b786170ec2 0x14941b881cc8517 0x22e4487845310b2 0x1ad435c8671129a) (w 0xbfc30584f30d82 0x318c145831d0642 0x10540f98d5f0ea6 0x16f42d885af048a)) (q (w 0x1d3c23682530b6e 0x1dc42c380350ede 0x18643ab87610c3e 0x33ec55d41cd8c2e) (w 0xa2e21085a884a7 0xc9c01a829584a6 0x318a0e6c771039a 0x1d7a144c0350512))) (q (q (w 0x14f42ec85f9043e 0x7343b580350ede 0x187c18e86771172 0x1d5414483170ec2) (w 0xade01a8dfc855f 0x1d9c5f98a3d055d 0x1dac01a876f056e 0xc7433b88b9039a)) (q (w 0xa2418b87610c3e 0xb2647885f4856f 0xc9c5fb87511af2 0x21642db81a908ca) (w 0x2fcc15784410bb2 0x7343b5876f0a7a 0x187c18e86771172 0x1d4c14483170ec2)))) (q (q (q (w 0xc9a157c035056e 0x119469b846d1202 0xabc3b3863309ee 0x187c18e867b1256) (w 0x73401a876f0ec2 0x14e2157c289062e 0xade37683670022 0x1632165c011162d)) (q (w 0x14ec0e185d507ae 0x1d3c29a8a9d141e 0x1dac01a876f0eb2 0x267c33b88b91612) (w 0x30c43a941c38cf2 0x1d340e181a90382 0x11cc238872916e2 0x1dbc23282b70eba))) (q (q (w 0x2c243b881cd006a 0x70e33a893d0596 0x1dbc00a89ef0a65 0x27bc29a42b7806a) (w 0x19dc45c81c3056e 0x1d420e1c0350ede 0x70c18d8a0f037e 0x70e15782891612)) (q (w 0x1c1c03681ff1709 0x4ec10e82251aee 0x1d4a157c31d0636 0x19dc22081f31abe) (w 0x6a40068007055e 0x7343b5853d0512 0xd43b781c30ece 0xdc610e896a856f))))))) (q (q (q (q (q (q (w 0x1da42fe8ba30ea2 0x267c2f481f317e6 0x1dc433b86791172 0xd43b781cd0ed6) (w 0x1c1c025875086ff 0xc6c5078383844a 0x70c3b382b706fe 0x70e14481cd0ed6)) (q (w 0x1b9a144c22515dd 0xade0e180351abe 0xdfe58481bf189d 0x2f821ebc8f10af9) (w 0x18143b48ba3043a 0xd43b786dd0bd2 0x1d321ecc7710ed6 0x154122875d13d6))) (q (q (w 0x11941eb85b11af2 0x2fcc2ec81a90b6e 0xf6445c86310882 0x1b9c1bf87670a7a) (w 0xadc3a98c630ee2 0x7343b580350ede 0x1d420e1c02b0386 0xade01a81cd06fe)) (q (w 0xf660f988f10ea1 0x11063b885e90ed2 0x110214ac295064d 0x177a238c00f002a) (w 0x16a223ec3df07d2 0x123e2208771092e 0x17fc30188bd187d 0x1dac3b3853d0b9e)))) (q (q (q (w 0x133601a876f08da 0xfa4687804d0eb5 0x1104247875d099a 0x1d843b881cd0ed6) (w 0xadc0e187570c36 0x123e2668770809b 0x11f414a861b0ec2 0xadc238804d001a)) (q (w 0x1dc40e6876b006a 0x70c3ab861b0ec2 0x141458462809b 0xe2c0f0855e8387) (w 0x1dc400481c2839b 0x242c0ec82428387 0x1d6c1eb8b630432 0x182435683510ea2))) (q (q (w 0x1d5c0018c63141e 0x1d9c29e87710c36 0x2400381cd0a6e 0xd43b786170ed6) (w 0xa5651781f283c3 0x1d74026850703c2 0x78600280070386 0x123a15bc2190ea1)) (q (w 0x161c23e81cd0a6e 0x1d7400380030012 0xf6428641cd806a 0x1c02680030a46) (w 0x14dc2ce82b68717 0x7343b5838b0ece 0xc00381e10ec2 0x22920e1c1c30012))))) (q (q (q (q (w 0x18dc33883210a26 0x108456041cd8cfa 0x2afc1ef84cd064e 0x142c2f586490ebe) (w 0x1343ad85e90ed2 0x30f43a841e18b0e 0xc9c0f985eb0ebe 0xfa4026850b099a)) (q (w 0x7862be858703c2 0x108444d8a0b1435 0x22d43ad8351064e 0x142c3b387650696) (w 0x180415742b7809a 0xabe01a876f17e6 0xe2e14d804518c5 0xe2c3048383055d))) (q (q (w 0x1b4c453867d0dd6 0x1d9c29e82b70d5a 0x17ac3b4875f0a16 0x186c3ab81f30bd2) (w 0xd43b781e10ec2 0x7860e1804d0a0e 0x1dc2157c1bb0ea1 0xabc14a41e183c2)) (q (w 0x440058440852b 0x185c0ab4295852a 0x7843b586190eae 0x1b8c30388ba82af) (w 0x1dc430b87610ede 0x1d5c01a829518c6 0x16dc0f0876b0c32 0x11b406e42af8b66)))) (q (q (q (w 0x1d843b782af08ca 0x7843b580350c2e 0xade3578b2e81bb 0x10843a6875d039a) (w 0x318c3a9862701e2 0x18643ab8035052a 0xe0e20a81e10ed6 0xa2e236828b064d)) (q (w 0x1dbc06e81f30706 0x1dac3b886170ec2 0xe2e0ab803503c2 0x185c3b0828b0edd) (w 0x7843b580350ee2 0x24ac2ff84f28517 0xbb418e88bb0cf6 0x185c3b0876f05ce))) (q (q (w 0xd414a8c630ee2 0x7843b586190eae 0xe2c0ab828b03e6 0x1d4206ec15701ba) (w 0x7343a6813900aa 0x1d4c5d884f30d82 0x18643ab829518c6 0x3742d68c1d02ae)) (q (w 0x1dac30b8761009a 0xa2e01a876f03c2 0x1b0433e86010639 0x7ca1c5c4f30dc6) (w 0x1d341c584c701e2 0x1dc414580d9171e 0x1d5c14a8c630ea6 0x307412281570c32)))))) (q (q (q (q (q (w 0x1d8402680dd0b5a 0x1dbc0f0876b0c2e 0x322403a428b806a 0x3c41ef8bc1031a) (w 0x7cc54088c1049a 0xd9c3ad850d0736 0x12cc1c78aab143a 0x1d9425d84c71762)) (q (w 0x30740ab86190386 0x7843b586170ec2 0xd2c22f80350ede 0x16b4145832708c6) (w 0x30741c5804d01ba 0x1dbc0ab80dd0b5a 0x1dc430b8761009a 0x1d5c01a829518c6))) (q (q (w 0x1360f0876b0c32 0x187c49e8c6d0715 0x1d843b782450506 0x318c3a987710c2e) (w 0x18643ab8035052a 0x13404a81e10ed6 0x253433e8c6a81bb 0xe0c157418d8d5e)) (q (w 0x1d5c17686e705ce 0x3740f0876b0c32 0x108422a875c8387 0x1dc430b84c7031a) (w 0x16cc20a804d012a 0x1dbc0e188bb0b6e 0x1d5c01a829518c6 0x3740f0876b0c32)))) (q (q (q (w 0xc7433d892b09e6 0x318c30b87610386 0x18643ab8035052a 0xc9a06ec1e10ed6) (w 0x3742368b730156 0x185c3b0804d02ae 0xd43b781e10ed6 0x1db42f38770806b)) (q (w 0x2c7409c4035806a 0x29f2026c0550376 0x99c65e40dd8022 0x83c5e982990cbe) (w 0x85c1ca850e82af 0x7ac4ed823512ba 0x7864768b1e8387 0xc7a10bc479067d))) (q (q (w 0xc0441c872307e2 0x376c0df8bff0282 0x2dfc077878f0eda 0x364287889718d2) (w 0x2aa2133c1eb05d2 0x1a544be864f071e 0x376c09f883917e2 0x2dfc077878f0eda)) (q (w 0x7ac17480d918d2 0x2f8410e8233167e 0x223c18b84691a3e 0x13209fcc570a1e) (w 0x11b459a428b815a 0x2c9c1548a84852b 0x3bc36642af8132 0xe0e00989d6867f))))) (q (q (q (q (w 0x31a1c5c11101ad 0x11b422b40c782f2 0x12ec4ba43d786a2 0xf6625c84b5071e) (w 0xe3c35a8daf0965 0x36409386f90c96 0x132c10543f187b2 0x158443b882909a2)) (q (w 0x82e634849d18f6 0x110636d85530b1d 0x223a234c31f1029 0x2c4784471846e) (w 0x1f0463d847d8022 0x132e30b886a891f 0x1fea266c2a90509 0x19f43614513998e))) (q (q (w 0x8d423445338d82 0x11cc6ff4469843a 0x11a623487c08aa7 0x1ad418f844109e9) (w 0x8bc5a044418cea 0x1fea2bec7c10452 0x1843e08dc31496 0x2f84668458b854a)) (q (w 0x1f022d4c7c118f6 0xfa423845b997ae 0x11c61e687c119fa 0x225c33d86031bd1) (w 0x2cfc447831f0dd2 0x1843e0805d046e 0x16f617685a9043a 0x80c0ce83030485)))) (q (q (q (w 0x25cc38b896c8b87 0xf437484410ae2 0x2d041168063102a 0x1843e085870b86) (w 0x80c176821d18f6 0x161e2d484710b7a 0xc2444b8c9f09e9 0x8c433d8b411256)) (q (w 0x11c42c3888f08d2 0x80c17680610f82 0x376c28744698b52 0x11a441c839d1712) (w 0x1f0463d81eb18d2 0x20e46ea844088d3 0x1554447881516d6 0x1ed454c8b430e46))) (q (q (w 0x87403088790afa 0x1e3c26280d90b52 0x31ec0f5846916fe 0x82a220cc690f82) (w 0xf44335834d0756 0xf4391883919fa 0x6a44788bff07ca 0x193c3188931050e)) (q (w 0x1f7c05086a90c9a 0xb4c03084410492 0x1e3c172824501b2 0x3bc3b681eb16fe) (w 0x1f0463d8469098a 0xdbc105434d98d2 0x19ac3708673099e 0x1e3c06c82d300c2)))))))) (q (q (q (q (q (q (q (w 0x3bc3b681eb16fe 0x1f0463d8469098a 0x82e2d4847118d2 0x1d1c44a848b01a5) (w 0x6a40038db3127e 0x1f043918b3f17fe 0x123c10e8c7b00c2 0xd8c02c83dc86df)) (q (w 0xdbc3ef43ab873a 0x15f41248b5b04d6 0xeac41c820b0e46 0x9143c7834d1096) (w 0x7ac23482e516fe 0x16a46348c7b0f82 0x178418c420b99a2 0x115c38584f68493))) (q (q (w 0x193432589470d6a 0xdbe10584ca869b 0x7460ed81d10a6d 0x225c3e0813f0885) (w 0x110e0df8bfe8883 0x1af412144698f82 0x19d44b9846917e2 0x99c1768203063e)) (q (w 0x20e463d8c5703d6 0x223c10e80610f82 0xdbc2898441102a 0x120c18c853680c3) (w 0xd844748d070422 0x21e4289848f00c2 0x212c3e0820b10d6 0x18666885b906de)))) (q (q (q (w 0x1f0401e805506f9 0x30c4486878e8633 0x18c4ef81a90486 0x24f418c89db11e2) (w 0x162c15286750c96 0x21ac3ef8613112a 0x225c24780610416 0x33443e0813f102a)) (q (w 0xc66101878480c3 0x1840de8c091609 0x334462b81eb091e 0x87413340618f82) (w 0x315c40a806117c2 0x185c3e08cd1027e 0x18663d820b10d6 0x1f0463d8c5719a1))) (q (q (w 0xb92030c0610a1e 0x6f410a8c0d0632 0x1842f38818827f 0x255a105c2b9049e) (w 0x82e0f5820b16de 0x255c0098b5512f5 0x99e10581bd0572 0x32f45a8820712e1)) (q (w 0x142c1258b9103b6 0x6f415c880d16b2 0x1eac105897b04ce 0x7846fd41db8572) (w 0x81e0ed8c7a83c3 0x76c0058a2f04c5 0xae43d581bd040e 0x2e9412587b48417))))) (q (q (q (q (w 0x62c1314267981a 0x81c0ed824303ae 0x82c10c898d03f6 0x62e15c87ab037a) (w 0x2d4412581db007d 0x26340fd818b0462 0x81c0de820b0432 0xfa0c5c2b90f56)) (q (w 0x8a41178b510496 0x81c15c81db0f56 0x1eac0c583b50316 0xec4092418b8572) (w 0x1d2c2f4874283b7 0x164c69c8d3483f7 0x132103c1fb0e7e 0x18c4429404d8162))) (q (q (w 0x98e2f3874a8417 0x2aea18cc47d0055 0x2c342bc4361884e 0x2d54030436f8a16) (w 0x12f425f896086fb 0xed653f84f08763 0x1106396804f160d 0x1cec0768c650e59)) (q (w 0x355c66d815b188a 0x56e39e813b062e 0xcc2234cae500c1 0xae409d8be5059e) (w 0xcc4119872c859f 0x108434c447184e6 0x11c42e485cb091f 0x56c399813b0c2a)))) (q (q (q (w 0x236424785c888e3 0x1ccc238830d0c2a 0x9344d4447182b6 0x11c42c984210b66) (w 0x132e5d3891a891f 0x132c450849700e9 0x1cfc21085b31576 0x8f419881dd0b26)) (q (w 0xae42478615059e 0x1ccc09d84410e56 0x776238873d02b6 0x1ccc0ee83071351) (w 0x27e456441dd82b6 0x308a0eec13b03ba 0x77467182cf9ace 0x1f320eec73d0276))) (q (q (w 0x20ea220c70d0082 0x9b2238c7250082 0x264103426d8a42 0xdc6168a22840f) (w 0x81e1038c20891f 0xfa265c0411a45 0xf92267c1eb05c6 0x16443d84cf01ba)) (q (w 0x275c57180f681bb 0x33141b1805910f6 0x186c43640dd81ba 0x133e3b7832d0286) (w 0x1aa4326820b007d 0x3bc3c884cf0142 0x82e06c849b01e2 0x1f8410589d71a91)))))) (q (q (q (q (q (w 0x37442681a90aaa 0x3761f2801500b2 0x277a105c05913c1 0xc8c1748bdb00b2) (w 0x347206ec0dd0416 0x352a105c95d183e 0x133e10a800d13b6 0xf4455984a910bd)) (q (w 0x49c1f68095109a 0x11c43928129114a 0x19d45cc864b12e6 0x80c18f889117b6) (w 0x21ec267821d0f6a 0x1e4417680dd1076 0x28c419182e90fc2 0x1c945cc8bda88e3))) (q (q (w 0x11c4196814b0616 0x1e441748323102e 0xba4191887b0416 0x2d4c4f08bda8417) (w 0xc8c174820b00aa 0x11c60f5820b9a66 0x2042267c2dd007d 0x141c6ef44f18bd2)) (q (w 0x107c21e836912f2 0x2e6c201840b1ade 0x237221ec8171026 0x372440145138c26) (w 0x155620185308a43 0xb4451781c116ad 0x114c22a87c9012a 0xc9c2828465165e)))) (q (q (q (w 0x105420f84211736 0xda4526457d8276 0xf7c5cd840b079e 0x17442a3858e8b0f) (w 0xa1c14f82a718ee 0x2844f5812b08ae 0x10f4122824f0f92 0x22e44a38a030db6)) (q (w 0x1a5c4b986370ce2 0xe3c06c85870d3a 0x107c1b484b3096a 0xf7c5cd840b0856) (w 0x204c400879b0a0a 0x35aa095c0bb0aaa 0x13ec26a8a23004e 0x203c28385c6853f))) (q (q (w 0x15f457e85690d56 0x1bc505839b0b06 0x124c27f848d06d2 0x6c20383270256) (w 0x2ec2aa8521053e 0x17a42f58811115a 0x138c6bd88130fca 0x157409d832d0282)) (q (w 0x237401a8d8905c2 0x88c2ca412b8a26 0x237430b812b05c2 0x20f42f488348257) (w 0x2f1c2f488808447 0x1cca14fc22306a2 0x24443bb42a782b6 0x17ba196c7790f26))))) (q (q (q (q (w 0x80c578409b8136 0x51c3824205840a 0x52c39543698e12 0x221a1b4c36902ba) (w 0x377c409440b97b2 0x1fe435687f4887b 0x144e1158be289ab 0x182290c97100c1)) (q (w 0x92c03044218842 0x93612680608497 0x1822a3c5c500c1 0x16bc03045558b62) (w 0x15f62d980608abb 0x1442285c50b00c1 0x16b403045118b46 0x109e2d184268b0f))) (q (q (w 0x18220ec41d00c1 0x168c212441f883e 0x10a62d18428884b 0x1822c5c5ab00c1) (w 0x1704030424f849e 0x16a64ff80608b27 0x143a2d5c5a313c9 0x28e4030450f8b46)) (q (w 0x16be4ce80608b5b 0x1822d8ca2f00c1 0x226c03045b395f6 0xe461c880608b73) (w 0x1822decaf500c1 0x168c12a45c195ce 0x170e4dc806084ab 0x1822e2c9c100c1)))) (q (q (q (w 0x168c5c045798af2 0x172638180608b8f 0x1822e5cbe700c1 0x2c5403045cd96fa) (w 0x17465fb80608b9f 0x182022c04500c1 0x2b6403045d391f2 0x176e61e80608bab)) (q (w 0x1822efcb2100c1 0x2cac03045e3946a 0xdee1bd80608c07 0x182303cab300c1) (w 0x30bc030460b955a 0x187e2d18cd08c1f 0x182313cd3900c1 0xdc0304629997e))) (q (q (w 0x18b64728060806f 0x182197c32f00c1 0x168c54c46339462 0x19264bc80608c7b) (w 0x18232ccb5900c1 0x20bc03042d185a2 0x19962d186f68cbb 0x31a2334c5a30f51)) (q (w 0x168c63d466b8b46 0x19fe4de80608cf3 0x182342cc5300c1 0x15d403046899c1a) (w 0x87e10f80608aeb 0x1820d7c1af00c1 0xe54030437586ea 0x2ee05d8060872b))))))) (q (q (q (q (q (q (w 0x182203c40700c1 0x94c03041cf839e 0x150e2a1806084a7 0x18224bc49700c1) (w 0x168c1b0426784ce 0xdbe1b7806086c3 0x182247c48f00c1 0x323438840618256)) (q (w 0x168e2f588508257 0x2de407880550591 0x1a3e2c382e48d1b 0x259c2fa82ed12fe) (w 0x1ac3de83e318c2 0x83e09d821d041e 0x282428682e30aa9 0x19a40c8820f13b6))) (q (q (w 0x2834232848b0bba 0x1a340df80151562 0x3c46cf8613098e 0x154057813716f2) (w 0x3742c3897e841f 0x369417682a505ca 0x1b0433e81eb12ce 0x276c10e8c6109e6)) (q (w 0x83c09d83e30bea 0x1404232804d0032 0x19a402a80af026e 0x2ac45bc80f1141a) (w 0x2ac428084c7002a 0x2de40788d9f002a 0x13602a80af026e 0xb22107c4c310d9)))) (q (q (q (w 0x1545bc80f1009a 0x2de407885f4809b 0x2bc09b804d17ea 0x33a4437404d80aa) (w 0x130e21089b28593 0x1e2a280c3e91501 0x1f22334c7690286 0x5c44fe468d8c36)) (q (w 0x5243d7417782ee 0x1f4c0a687ae8d27 0x4c605181308d33 0x1dd234dca730f4d) (w 0x186c00c87d30286 0x112406846bd8ea6 0x5043d740d1868e 0x11263a986bd0f92))) (q (q (w 0xe2e246838b0a09 0x28c6d389950f91 0x1f2235ec13b019a 0x4045da81311b4e) (w 0xc41c586bd0116 0x4ec3eb806f00ea 0x4bc6d341318892 0x43c08083310f92)) (q (w 0x2fa21c5c4490276 0x1f243e88331020e 0xd246d385eb0872 0x35c06683810146) (w 0x1f8c09d87d70716 0x41e03484490786 0x41c2468cbb1735 0x112409d87d70786))))) (q (q (q (q (w 0x2e6c27f8cba820f 0xe2e1868bb48703 0x1f2421cc0a31b4d 0x33445080650716) (w 0x112409d87d701ae 0x1f240b68da68717 0xe041c5808b176a 0x1f5c098810700da)) (q (w 0x1f42083c4490276 0x12c3d341318bd6 0x95c08f4107820e 0xb041628bb5136e) (w 0x30c224813b0fae 0x102462142578192 0x261a1c0c06d00de 0x1dc08f81d704de))) (q (q (w 0x184c5cd84df1362 0xd1c224813b0fae 0x228410180648717 0x124036806f0702) (w 0xd1c1c58da714e6 0x30c224813b0fae 0xe063e481070192 0xe042468add1b4d)) (q (w 0x41c061813b0fae 0x1a6c6d343818f92 0x1f241c08031091a 0x41c06184490fae) (w 0x2a1c01782568187 0x30e08384490186 0x28c0678101025d 0x40622480c30276)))) (q (q (q (w 0x2340888b9b0a09 0x141426b8130825f 0x1f5c22487e31736 0x2e743d341318276) (w 0x4c426e850500d2 0x4046d3812f019e 0x1f5c0178a870f92 0x30c08384490276)) (q (w 0x406005806c80d3 0x47c137898703ae 0x4ec30984dd1362 0x1a418b84390892) (w 0x402098c107017e 0x40609d82c1176a 0x2c0378b9b0871 0x1f5c08087c90262))) (q (q (w 0x40603481070276 0x1bc5cd81371b4d 0x33c04680690fae 0x1124061813b0202) (w 0xb340eb80768263 0x1246d386131736 0x41c3eb83170262 0x33c046827700d2)) (q (w 0x1124061813b0202 0x2a1c13087a68093 0x1243e48bb5020e 0x30c09d810104ee) (w 0xb32024c01b0892 0x19c5db406984de 0x19e01381750062 0x124386861b0d31)))))) (q (q (q (q (q (w 0x30c00c82fa8187 0x4bc06740498092 0x1a32061c031091a 0x1cbc00c8775028e) (w 0x1a4c3e941018092 0x126024872f0202 0x110434a8aeb07a1 0x643ba80490e1a)) (q (w 0x24cc31a84d70f9a 0x41e26b8a568203 0x17ac3dc8bfb0fa1 0x17ec302831e825f) (w 0x2fec080838f0cf6 0x26440248a470fa2 0x1dd402083cd00ba 0x186c3e4822507da))) (q (q (w 0x185c3ee87e30032 0x4c61cd8bfa8203 0x315a080c1070201 0x4bc3f142578a16) (w 0x264408381010f9a 0x1d044a785488203 0x1194249857913fa 0xc9c5cd83490a0a)) (q (w 0x1054210841f0f9a 0x2fec5d3839b0f72 0x41c2f581c50fa2 0x1f74080870d0302) (w 0x186c30b86130fc6 0x4063eb88e31322 0x1da083c20f0edd 0xeb2097c23b005e)))) (q (q (q (w 0x2f2c404420f82c2 0x1d82107c2a7041e 0x10c43e2415182a2 0x2064a683e90102) (w 0xe4421084830b5d 0x2efc0ac84f48477 0x3320acc86f0e4e 0x15417940218042)) (q (w 0x9be152831c84c3 0xac33c81eb04c1 0x1b9c17b8818854f 0x17a4134887085e7) (w 0xbee026802a85ef 0x9ba1c0c9290055 0x135c5d3438b875e 0x258c17b8096875b))) (q (q (w 0x6940cf851f0a36 0xfcc6e240978346 0x68e04a890c833f 0xd220d2c7c308a9) (w 0x381428882ad083e 0x2c29c89d70b4e 0x1442bf42f7812e 0x69c2e381f0875f)) (q (w 0x29dc4d883af14de 0x10fc20f850301ae 0xfec20084b10c36 0x381449c83f50806) (w 0x4405a85a707ba 0x2c00989d7000a 0x7c6309809707fa 0x169c2128343154d))))) (q (q (q (q (w 0x4c0058e0503e2 0x1ce41618d60875f 0xac04b8e030bca 0x16ac1a183af080a) (w 0x169c4eb8011084a 0x2c70280b5144e 0xb0e04b83fd0026 0xe1c2c58d611679)) (q (w 0xd24015803f19f2 0x275c00882c3083e 0x2c00985a71c0a 0x335c44c42c3812e) (w 0x107c1fc861c875f 0x25c0f882c30b4e 0x10e62cf8b9c87eb 0xbce17986e70fc9))) (q (q (w 0x269c01584390b4d 0x7c42d383f5084a 0x219c2368d8687eb 0x7c461c44399116) (w 0x10fe005801313ae 0x115421f846d1a95 0x275c16186b5129a 0x1054193800b0026)) (q (w 0x17a41d7443f812a 0x112427b8c388893 0x105404a8439087e 0xf7c0f889d7064e) (w 0xb0c00580130b4e 0x10fe6cc85cc8873 0x3744686895d1921 0x304212843f012e)))) (q (q (q (w 0x29dc045808d017e 0xfd421c813b151a 0x38140f88005016a 0x14341ee84ad0962) (w 0xff4005801313ae 0x19e420f40b58586 0x169c4eb80b511de 0xbdc04b800b0026)) (q (w 0x24d205ac0130022 0xf741d180bf8632 0x108c1a3800b0026 0x2c4eb40b5816a) (w 0x2fe05a845b017e 0x2fc05a86790841 0x107205ac0bf0bea 0x2bc05a40bf8cd6))) (q (q (w 0x12c400983dc8183 0x30421485031252 0x17320f8c0b500b6 0x1442b381eb04a2) (w 0x191410d893b0936 0x2d402d80110026 0x1004201861b0c26 0x25c1fd81f1083e)) (q (w 0x2d405685a70056 0xec02f84fc83e3 0x17e2568b5e8077 0x30e2128c1f110dd) (w 0x9442d181f1073a 0xf7c52c425183e2 0xc9c3a485a708aa 0xb0e0f88415012a))))))))) (q (q (q (q (q (q (q (q (w 0x2d405782510c22 0x244267811c87eb 0x14401d89a70322 0x24a43228b6700d6) (w 0xf6c01587390436 0x15c008805f03e2 0x12c41fa8013016a 0x108a01dc0c10746)) (q (w 0x1cea048c347072e 0x11542a08ceb0bd6 0x189400c86b5129a 0xec1ce83db07be) (w 0xc9c02b80130122 0x105404a82510182 0x69201dc3fd016a 0x21b445780c18552))) (q (q (w 0x1d243e9873d10d2 0x105404a86150586 0x18641fe832703e2 0xec1ce842906fa) (w 0xa0a08ec0130022 0xb0c3e989d505de 0x1d2422a86af0ce2 0x7c405a8415012a)) (q (w 0x4d430a83fd064e 0x15c08e83a30962 0x2bc05a803b0122 0x27cc05a80a3016a) (w 0xe8a01dc013016a 0xbdc29c84290a16 0x38141ee80af0022 0x24605a80570026)))) (q (q (q (w 0x4761ee81890a19 0x216c42f853d0181 0xa0c122860a8183 0x3ac08384aa8313) (w 0x3040c482a903da 0x1ac4357867101b2 0x1d2466a84550d4e 0x30669a84050c2a)) (q (w 0x334c075815f02a1 0x4d469a80c1126a 0x29e401940c18276 0x10a4060869f041e) (w 0x1240f88415012a 0xc9c05180570076 0x2d4057838f07fa 0xcc25883808067))) (q (q (w 0x169c1ee8091023a 0x2d400880570026 0xda019c03b0276 0x264c55d403b884e) (w 0xe1c67c4091812e 0x2d604b83488147 0x2452060c0971181 0x25c1fd4107812e)) (q (w 0x4d604b8a1a823b 0x12320a8c09711d5 0x25c2d94189812e 0x69e04b81a6834b) (w 0x22820f6c0971325 0x25c2a841f1812e 0x94604b8a7c841f 0x2b4a161c0971589))))) (q (q (q (q (w 0x25c4ae42ef812e 0xd2604b857885ef 0xfe21c0c0971735 0x25c35243a3812e) (w 0xfe604b8bee87eb 0x300a1fdc09717f9 0x25c6024401812e 0x101604b86068807)) (q (w 0xcba20ec0970c4d 0x25c644432f812e 0x10a604b8a22884b 0x5d221cc09717d5) (w 0x25c4c14175812e 0x102604b8408887f 0x32f2224c0971b7d 0x25c477445b812e))) (q (q (w 0x124e04b8df2891b 0x91a255c09715a1 0x25c3da4247812e 0x133e04b8bbc895b) (w 0x4220abc09702ad 0x25c0e14109812e 0x137e04b85428387 0x123a24cc0970931)) (q (w 0x25c133448f812e 0xdbe04b836e84cf 0x19a068c09701a1 0x25c0614067812e) (w 0x25e04b84808187 0xe52240c09d0999 0x17a43c588fd0bce 0x89c5a787770f26)))) (q (q (q (w 0x97c48344cd845a 0xacc2008e0884bf 0x28469244018342 0xcc683451b903a) (w 0x1844415451f91aa 0x150e2f4882c8a73 0x53c35482d50639 0x20044f586171042)) (q (w 0xb54152853885ab 0x1abc33e86370ce2 0x207a16ac0a10c8e 0x1e5c13645498bf2) (w 0x142c30786491742 0x17ac40f426d8842 0x209441685e704da 0x1864400426d8a86))) (q (q (w 0x1b5429c4551829e 0x1f9c30c882d1002 0x19f4389823713b6 0x37b4357803d0082) (w 0x9b440e80a10c8e 0xccc30b88210aa2 0x8de2a18825066e 0x200428f82d51039)) (q (w 0x142c340834884db 0x9b6169826d0c3e 0x8dc40d8543104a 0xb545f087e685ab) (w 0xb5630c8543104a 0x166441685e70a41 0xb542a1882503d6 0x147c13687e68a3f)))))) (q (q (q (q (q (w 0x8dc40d82d5046a 0x8de3d68543104a 0x16dc32c854b0aa9 0x1bac42c85d70a76) (w 0x114c357894d0ce2 0x20ac41082a508da 0x186430886171002 0x209428583370666)) (q (w 0x1eb2136c81d0a86 0x8dc3bd826d009a 0x142c2de8548846f 0x1f9c13e8543104a) (w 0x20b211bc26d046e 0x8de11b826d8bce 0x207a16ac5ed0fcd 0x20b423285eb0b9e))) (q (q (w 0x10941f587128a3f 0x206c19185a1076a 0xdec2d785670ac6 0x136430185a91b9a) (w 0x2e9c07784bb041e 0xb5421083350666 0x26943ac85eb103e 0x2004308851f105a)) (q (w 0xb5630b88210c32 0x207c1dac42104a5 0x184416a850d0bd6 0xdc43d644d9905a) (w 0x18040d487e70636 0xce4199852d0bda 0x1bac2eb85e9104a 0x1aac4a6867d11be)))) (q (q (q (w 0x207423684530d5e 0x20b415285e709b2 0x185c400882b1042 0xcdc19986190c22) (w 0x207a11bc2371046 0x23c426787e701ce 0x37b4092803d01b2 0xdc605083370666)) (q (w 0x13663f385ed1059 0x14b40d4803d11e2 0x1aac49888df07aa 0x147e19c83350666) (w 0x41e08380951525 0x28a229cc0231055 0x184c41045498a76 0x152e400877b029e))) (q (q (w 0x154619b83330add 0x1eb426c847d0f65 0xd8c2e7849a8ac7 0x5422b1c5631af2) (w 0x14341c8805906c6 0x9420a8c5630f5a 0x1eb423e839180b2 0x17e41d5881e88fb)) (q (w 0x1eb40a8847d0fce 0x207c2f5882c82a3 0x150e2a1882488fb 0x11f43d6805b099e) (w 0x16c07884d880b7 0x17a4412405b88fa 0x152c41683710ac7 0x6a43bd87ad0c2a))))) (q (q (q (q (w 0x237c356852d1056 0x146c35786ab0c6e 0x54440e805b0ef6 0x209c41183390666) (w 0xe745c4405b846e 0x5463d686790cd6 0x143c0a885f30fcd 0x68c3bd405b80b6)) (q (w 0x5463d6851b1a4a 0xeb433e80611b85 0x1ab440f86d30842 0x200441585eb054a) (w 0xccc30d8613105a 0x13411b88270672 0x68e41185430f5a 0xdc62878c570cf1))) (q (q (w 0x370a0d1c7ad0346 0x20042a5835b04fe 0x1eb44788615007a 0x227c34e867d0ef6) (w 0xccc11b8827066a 0x14b441585430352 0x227c34b8a030d5a 0xccc02681a31042)) (q (w 0x208c3d68339066a 0x16c40d8237104e 0x544389404d89b2 0x227c1e7882107da) (w 0xcd41998933155e 0x16c40d8237104e 0x1543bd4151809a 0xf5434b89470a36)))) (q (q (q (w 0x1eb419a88f1007a 0x13426c805b1036 0x544368852d0352 0x209441183330672) (w 0x1362026c82d0bd2 0x9b42a187ad04ae 0x95c2de404d809a 0x142c2b1405b8a16)) (q (w 0x185c309882d1242 0x54602687cb0f5a 0xbb410e8061063d 0x174c5048449168e) (w 0x1f9c0f5824f035e 0x1ab4369867d0bda 0x150c309882b105a 0xce41998617104e))) (q (q (w 0x1343e582b91002 0xfa0a8c1511046 0x5443d641a3849e 0x20ac04a8ada82a3) (w 0x11bc2368d250e6a 0xfa434b8953128e 0xcdc19a8333113e 0xb4440e804d0f96)) (q (w 0x208402687cb049e 0x11b429c41af82a2 0xcd419983e912a6 0xff440d4237866e) (w 0x1343e581af046e 0x6be40e81511042 0x209a11bc41f0ae9 0x58428041af835e))))))) (q (q (q (q (q (q (w 0x173c33f84650e6a 0xae440083350666 0x544410804d0f96 0x208a13fc827035e) (w 0x9fc41586ad1626 0xccc44f86971406 0x1343e58339066a 0x108441381511042)) (q (w 0xf7c083427f835e 0x153c40d41078976 0x1f2c0d7842104fe 0xaac16a41af809a) (w 0x7b4060882b0e6a 0x20040d785cf0736 0x18b402687cb0572 0x1c4c212807084ff))) (q (q (w 0x19cc00483b7077a 0x118c40d83a10b82 0x2cc2a7850d08ca 0x1f2c24b8b130b9e) (w 0x1dec0a88821009a 0x12d406c862d035e 0x3ca13fc27f0842 0x10142d8840309b6)) (q (w 0x1343e58a0d0166 0x20b213fc27f0842 0x2a543ac829b134a 0x178c23180ed08ca) (w 0x108413f80b1080a 0x1343e582b91002 0x1972058c1511042 0xa543ac427f81e2)))) (q (q (q (w 0x1cd40b680471952 0x9fc3f382f515ee 0x253433e86b5015a 0x20ac41685510d5e) (w 0x208415c88010c22 0x207402687cb02a2 0x3422023c1af0162 0x6ba13fc55112b6)) (q (w 0x63441642958c22 0x1343e582b91002 0x6362a8827f08da 0x208c28f8c171035) (w 0x9fc0d1816a84ff 0x6bc0c6829b04ce 0x1ad446583df029e 0x20742368551129a))) (q (q (w 0x2084023877b0162 0x1f2c15c880102a2 0x20aa023c7ad009a 0x862023c047052a) (w 0x1e142e5404d8462 0x11e023847c8163 0x11a0a8c50b1241 0x6d40d3404784da)) (q (w 0xaa0c6c40102d7 0x6d61be81af837e 0x16140cd80151539 0x148430b81bf8a16) (w 0x184c28581b50776 0x184c35981a484cf 0xd94561426d836a 0x6d4285826d068e))))) (q (q (q (q (w 0xd1c30b85c2836b 0x9b413381b50aca 0x10c0728126836b 0x1360d9804c8087) (w 0x2f2072c85d0279 0xc2418581a70d0a 0x19ac09e80e50ba6 0x2c401540e581de)) (q (w 0xc24185804502d6 0x8a45cb41b38ba6 0x72e0e587f884cf 0xa5c18f895f1505) (w 0x192c14d86750526 0xf410e8127116e 0x62c0f588f1042a 0xdc430f41bd837a))) (q (q (w 0x9fe6ae82e484db 0x19e413681bd0c3d 0x135c282426d8056 0x187c18c86ec852b) (w 0x19e2168c4650cf2 0x2e2216ac61f0632 0x187c16a802b143e 0x143c335867908ca)) (q (w 0xf8427a42d185a2 0x19e40f5866485ab 0xb44199c02b05eb 0xaec16442d18c3e) (w 0x281c0f481a702d6 0x2a5405a89bb0736 0x268455d84610836 0x187c2f386790166)))) (q (q (q (w 0x5ae335846505a2 0x1dc43c9814104d9 0x39606c80e501e2 0xb4415c881902d6) (w 0x5ae2f3861f0cd6 0x206430f80e50cd5 0x90a072c5e70572 0x124c10a8b5d0406)) (q (w 0x2cc0dd8bff0b2e 0xac0f58a33098a 0x187c33c82b901ca 0x39417a861e81cb) (w 0x2aac67941e98056 0x22e44e7426d941a 0x9b215dc64d0b4a 0x19ac30f86790962))) (q (q (w 0xc6423041e983d2 0x2aec20d80b506ba 0x9b6335861f0cf2 0x1e4c59382bb055d) (w 0x36407780f10ee2 0xabe30f85e70cd6 0x7b41318d310666 0x1f8c0b5826d0182)) (q (w 0x98e30f85e701ca 0x267c2c78da30055 0x18e46ec83e90d76 0x1bb4272426d90de) (w 0xabc3a584850156 0x20f413686131a62 0x4c425b8adf182e 0x15ec13d83c51a5e)))))) (q (q (q (q (q (w 0x179c07287e302d6 0x7a433c856d0ae2 0x396131866b0c3e 0x392098c0f10df5) (w 0x39633c861f10ba 0x51c0b5c61b1031 0x98e07984b683d3 0x18c5b38323034d)) (q (w 0xe742d4406383d6 0x30c4014819484db 0x19c435488a5050e 0x1de20cac0470c6e) (w 0xda43998711028a 0x34d424f886e828b 0x12f41f3427b8bd6 0x562157c047097e))) (q (q (w 0x5663b884eb16da 0x54c15dc16b10dd 0x4ca164c77102aa 0x24d409d80eb015e) (w 0x5240a382ba8267 0xb2409982bb8f26 0x87418d88188267 0x224c10a82ed0c32)) (q (w 0xac5e781eb05ca 0xa0c2ec81a9048a 0x19f433886eb0902 0x154c04e86af129a) (w 0x4cc4278bc708e6 0x226415489350bea 0x1dc44fc87928593 0xb4609d8153028e)))) (q (q (q (w 0x27e43c9814903e9 0xbd616888190276 0xbd43b8815503e9 0xb220fac2d11032) (w 0x1dc4669861314f2 0x186c40c815302ba 0x17d449a866b036a 0x5a440c415383ea)) (q (w 0x21bc0aa81610ee2 0x54e0fa893502a6 0x54c3c981e904f5 0x7d44308133109e) (w 0x15242aa40b7816e 0x6a401f850b0cb2 0x22e41418285048a 0x108454741538c62))) (q (q (w 0x3674015415d8bea 0x161c23141b58a16 0x7d63768367085a 0x2d213dc0950f9d) (w 0x32bc3cf4285874e 0x18a0cbc193032e 0x2294354803d01b2 0xa0c4a881248593)) (q (w 0xbd65028afe85a3 0xde40a18bdf1025 0x1b8a18dc76b0f1a 0x224443482a90292) (w 0x12ec2328487012e 0x52426b88688667 0x30a19ac78d0636 0x22ac452406780ce))))) (q (q (q (q (w 0x97415740c384de 0x1ad42eb84f31b9e 0x1934325836d1172 0x1aa45458a61171e) (w 0x11c000425d8142 0xabe023862a8003 0x258219bc0470d05 0x11c3114339808e)) (q (w 0x2260238088868f 0x27a1adc04717f1 0x11c64a409f808e 0x1ee023807a86d3) (w 0x10da19ec0470679 0x11c0ed436d808e 0xdc602383b083b7 0xf1a023c0470101))) (q (q (w 0x614588862d077e 0x30443486730e42 0x173c2328497080e 0x118c0048a1d106e) (w 0x2cd444940818842 0xde62e78465030b 0x21a420e850d0475 0x2c9c32586b506f2)) (q (w 0x118c1b380810e8a 0x173c21082b90fba 0x186c0c288688103 0x254092864b0d6a) (w 0x173c18d84650102 0x48406c876b01ea 0x2040778cb28103 0x1e340788cb28103)))) (q (q (q (w 0x2a8c2be40818102 0xccc27985b70d82 0x21a444883350552 0x25c04887450f1a) (w 0x2ac05784bb07ea 0x12d450a8465012a 0x10842e784b9080a 0xae43ee80811966)) (q (w 0x246401481248103 0x19f431b864300f6 0x1d1427989c70d82 0x2ac25d80910fba) (w 0x12d450a80950166 0x10843d18873080a 0x1ee0a785cf08ca 0x1ad405c80fb09e5))) (q (q (w 0x2c9c326864b0c82 0x53c15180991b1e 0x93c05982988123 0x199c4d288928173) (w 0x1dac04887450cfe 0x204c03d80d901de 0x173c23288690102 0x108450680b90fba)) (q (w 0x1ec098878c80f7 0x25c2e7407b892e 0x108403d8091896a 0x271c0a9850c8173) (w 0x120c3ee841d1122 0x101c059864d0476 0x2e406c81250b9e 0x1dac04088130282)))))))) (q (q (q (q (q (q (w 0x254210807b075a 0x204057878c8103 0xd9c20e850c8103 0x2042f184630476) (w 0x1ee659842100f6 0x81201dc03b16bd 0x185c56a40818342 0x2844a486a88173)) (q (w 0x16540a68d4481f7 0x108425a4131821a 0x81600d8b10830b 0x53410787270c5a) (w 0x304242886f0c72 0x108424b85e31426 0xaec3a587930276 0x258c1238ca68477))) (q (q (w 0xc4036823d0472 0x53c39388190036 0x4ec4378639029a 0xe04393431b8f26) (w 0xec40c85050296 0x261455d83630c36 0xd1405a831b090a 0x1d2c0e787930276)) (q (w 0x1c9a11dc23b0576 0x1214437814d1c2a 0xaec3a5823b1af2 0xaa11dc0e50f26) (w 0x52c0b5431b8466 0x23400d80ce82d7 0x186c3c9813b09c6 0x5ac39343338312)))) (q (q (q (w 0xcce3c9833302d7 0x24d20b5c16b0f25 0x75c22d82cd07f6 0x354033810500ee) (w 0x184c28280cf04ee 0xe0401384e3052a 0x4ec05a816b0c36 0x9e19981890f26)) (q (w 0x1e4c01381e90e95 0x19e4ed802a804f 0x2a82082c1a30ffd 0xb9451980b10406) (w 0x1ffc127802b03d6 0x1a1403340b1820a 0x258c01f85df0406 0x11405882b3057a))) (q (q (w 0xa12022c24f05a6 0x164c13c83371bca 0xa6c14e85e50332 0xc8418f81f90a76) (w 0x8941f9819f0b22 0x119c1d786111126 0x1e9443e846508d6 0x2c6110844f10de)) (q (w 0x4164278ceb17b9 0x5ae427874b013a 0x8c1d7419f80fa 0x25cc35a84f70347) (w 0x4b405841e989d6 0x111c33e899f00c6 0x1b0435d85f1126a 0xe4c0ac84c7094a))))) (q (q (q (q (w 0x17427583cd10c2 0x2064015816506a2 0x68a058c3eb02de 0x1ffc2f9833d09d6) (w 0x1e941e780b101d2 0x5ac0cf802b06a2 0x272a058c84f07d6 0x56425d896904f6)) (q (w 0x7a44a386b509ea 0xf34058869712e6 0x213c1a883eb00ba 0x1540b5819f02ca) (w 0x2841e940b18056 0x2c642780b10f26 0x19e4074cc570055 0x3640f4865d0a1e))) (q (q (w 0xf4c3708c49012a 0xfac02e87930b6a 0x1f8c42783510a46 0xafc5e441598162) (w 0x19ac3a583af12d2 0x25cc35a8de109ee 0x5ae02284eb109e 0xe3c4b48b890725)) (q (w 0x31241e7802b007a 0xfac022850f02d6 0x1f8c42783510a46 0x862022c1590162) (w 0xf40dd821b02ae 0x1140f48c490056 0x1f8c42783eb012a 0x8a0abc1590162)))) (q (q (q (w 0x2f7405283af008a 0x1f8c0ac8157020a 0x116275884f0162 0x1745df81630869) (w 0x1de4265871080bb 0xcb2052c80f1026 0x12c35b40b18db2 0x157c1a0839e820b)) (q (w 0x197c0ef861318b2 0x85428785370c2e 0x6ec4bf81eb0d0a 0x24d402c800b001e) (w 0x72c61385ee82af 0x1d2a0acc7e90e1e 0x20f439388930136 0xa6c19381590bda))) (q (q (w 0x19d44b983d48137 0xc841c78ce1095e 0x79c10a821d18b2 0x16fc04d898e82b3) (w 0xc9c0dd8159034e 0x1384387409b8536 0x19f431b85ed0162 0x14141ef83d10d3a)) (q (w 0xe6c06c80270312 0x31642c384b5071e 0x69c0f382151816 0x365417085bf09ae) (w 0x92c04d813b028a 0x185c5e482990536 0xae424b80bb06fa 0x2c007803d0376)))))) (q (q (w 0x55c02c80550096 0x9e00581bb04aa 0x3534249827f034d 0x263a02cc1bb03ca) (w 0xba428780d9037a 0x80c1708c570532 0x1545ae81a70892 0x55c02c80510d0a)) (q (w 0x85402582b90016 0x2f240dd802703d6 0xa5c0eb81a6804f 0x6ec5b18b770432) (w 0x6ec01388f1052e 0xb3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217930),(12,12215115830),(16,6789163015433339715732),(17,2039994),(19,1058469619772547215),(21,174),(22,4464548965583463874585),(25,14161666199),(26,1277980),(27,995415378846400626),(29,995415378645115086),(31,1917106),(33,10551947481160811274251),(34,64682106605837034050551825),(35,562165912425303196434723922727003249827874),(36,12214255649),(38,1085494515534733454),(40,1080969475833340048),(44,1058469619772547222),(45,71032915284528045936205938),(46,510068776465049429567603081233),(47,121510397894859),(48,864778000343646241),(49,1058448728514576526),(50,66498631664601462463430801),(51,129205167063182),(52,9150449855604658192552),(57,8855504637145870639246),(60,846820507706706249576388157522),(61,1080982120619196528),(62,10738720921),(63,11806479192864883736605),(64,66498742295524109997809816),(65,8855274878243026100282),(67,96217939001497),(68,1842004685469507611),(71,65289853400927223210492040),(72,8302021239699286474866),(75,1013431426891849943),(79,14351814606019314769930),(81,1917109),(82,6774919088358833793343727323439168),(83,968389379344294041),(90,14228750536),(91,68173412179993),(92,1085473073916936225),(93,1058451475145834560),(94,129205167005838),(95,119861197578451),(96,119311441690777),(97,299607786041985620508739362830),(99,4462667441651053929332178511077516),(104,8154420248466060157078),(110,9150517408498885935224),(114,1761395),(115,86441553801713007995387935),(116,15772434619),(125,26297162157928485549760538),(126,1085494518957351078),(127,65288783368159464466333832),(128,123707273224246),(130,132502896558225),(131,547234484875516184432147161114),(132,1013423726350508177),(133,132506655146159),(134,12483428368),(137,14832607381),(138,10671570977),(139,34155733468823776454246414),(142,123709286916303),(145,1967611635298214628990811881299983),(149,9150449851753615007760),(151,72845455256526777952116872),(152,1008908581716754465),(153,981902924588523545),(154,123709622509772),(158,15705260215),(159,69823841746828046554751146),(162,864778000075456545),(168,74962256311735307723989106),(169,127247965455200005283831830),(173,1008889883777048600),(174,1053969320827338866),(180,106115422740637),(182,10671562897),(186,123709890822301),(187,9150598470542459920441),(191,102815948292238),(193,4564002723181297032928555589623839),(194,990912328974418034),(196,123709622419609),(197,15503646784),(198,136901748514988),(202,8782565635006407006921444039057430),(203,1612415116274950179),(204,14905419600110310195234),(210,9150643533480191475826),(211,12081004712),(213,108209708004949294739537960),(214,255041945254986797511415685137),(215,1892519),(217,842273747042017394),(218,129208120172658),(219,8892371075658583056529),(220,136904701657257),(223,614090803779540657958492364914),(225,8671005648673207345294),(226,15704965174),(227,1612345298024603689),(228,12953460905),(230,130869429999517199419834399),(231,968391028141899890),(232,127006882013353),(234,128104850071694),(237,389297983337219435691907692157065935110162),(238,8265127751547974066200),(239,8597025012095827361942),(240,34155991682703462462791694),(246,136903762043084),(248,14832836817),(249,12483526684),(250,8855477605104021061746),(253,15704719384),(254,36574286124867380379582496),(256,55497419007054343473973257905663180870),(258,7564079388916471439502),(259,1013393482733314071),(260,1523813),(261,9150427329908933083256),(262,8855495625549374685325),(263,121510733349021),(265,136355549864143),(267,8633945479504779223065),(271,986354846498824281),(273,15705161806),(283,1121520566727778418),(285,968360791370596385),(287,8301958157414907936913),(291,106115288629401),(292,131957033476273),(293,100617462112370),(294,102816485367922),(295,102816619585650),(296,118211392749710),(297,1117016966831947890),(299,1058472918575865970),(300,113811266068649),(301,9150449853955188408377),(302,1349350269887736214376939605601358411091664922),(303,67706745768919601726627870),(304,127005338452127),(305,8117553791813754798236),(306,1058459725644292241),(307,788225053955506321),(308,129758144512187),(310,8670956121173276180594),(311,11806461178467179749408),(315,7969808679346279465096),(324,34155991687204313848086545),(325,102816619552927),(326,127005942538418),(327,129205234262170),(330,8302021240248908120221),(335,1053968770467029063),(339,127006143668339),(342,127007620407462),(343,222653386473482),(344,55315034689386229911437448),(346,869298093518168209),(347,15938383244286520385567),(348,1581239),(349,86869740363801),(353,986403230916870298),(356,708172733763010338040922243103),(357,15503999127),(359,64985666478548018057191457),(360,16926990841650492131721238),(362,12986944727638216384544),(368,864778000343892001),(375,986402131404865678),(376,128655344058510),(377,105565599793213),(378,1040449724912812182),(379,106114953126063),(381,14429937823),(382,12323339334091253866566),(396,15772115095),(397,12953460881),(401,102816485294234),(402,8043645194136902647841),(403,1753174),(404,8265010643666361106462),(406,96721149956651034312310814),(407,6936818041063652671602),(411,1824012830304206920),(412,1747451636638908488),(414,18943588268311194510422012578471624736),(415,986394433817034909),(418,14430052505),(419,216056316706826),(420,1058472920589369458),(422,710640149700285549333606301718),(423,1058466873409683661),(425,1468229558850879559),(427,8633945479504779223127),(429,1841990941372817435),(432,981903480452710515),(436,15052993577442286829597),(437,7261716728910819167369514036420638),(438,71946777681974601931646337049015083037),(439,8892389116448727572594),(440,14315123814493904920648),(441,986394433816969373),(442,869297544567668850),(443,8633945520192078864556),(445,986406529921523826),(446,1058472919313989746),(447,1117024664487215279),(448,123709286916241),(449,1058466322848080014),(450,63173790476717909945294998),(451,15705006261),(452,7084369466306188484638),(453,299610809352780439751368302624),(456,118211392954518),(458,869297544567799922),(465,132505379938511),(468,8855301933380123099169),(469,1058466323385409711),(470,1013430326775996573),(471,1117015867252506713),(474,1117016967100424306),(476,14832754893),(491,103367622153040725921095702),(492,542281211494560396289652293646),(497,1835104),(498,113811198918822),(503,1053962173465026702),(504,542281209391555010140188172302),(507,34156139369260888915304480),(508,842273747646120104),(510,1695927),(511,8634058125026035843231),(514,986406526230118514),(516,132505379938449),(517,9150666053128802877545),(519,10671497359),(520,12987016787981905813536),(523,19647258430245742634549270),(524,12470512453668838203410),(526,1058469622188793970),(527,120410819158130),(528,120410953375858),(530,132503232192657),(531,119860996235379),(532,123709890977992),(535,103366957998188231465033759),(537,1085463728873414798),(540,1013431426757615773),(542,886437612163876186140134916160),(543,136901614207129),(544,7600878292668978028559),(545,1058472918575866001),(546,1053965470992179231),(548,8080516178031825715357),(550,73752592536779443454320793),(552,15571148998),(557,98967926169768),(564,1017933926738837618),(568,9150643509288452178040),(571,12987052816778052313120),(582,116562259992721),(583,8597196169775274377330),(584,1302671),(585,72844680538322124993282214),(586,7969745628951496261777),(587,120410952818802),(588,842269899086766222),(589,1053962173465280654),(591,436899197472727065),(595,66497856833787026402918545),(597,1058469621718966414),(598,132503232192687),(599,13825949774),(609,8634062633025789968498),(611,123159933321309),(612,66497598520821549844570252),(613,100949475365900790123454481),(614,7121240445803802607646),(615,1058466322848104590),(618,886437612163849164542370693178),(623,581898015011997952938223976562),(625,864776898683871263),(627,8633859946850014077069),(630,1058470170803519662),(631,118761685909711),(632,128655746375744),(638,111611974123661),(640,34155733468823776722993184),(644,194621209395299),(645,129208120270962),(646,15705358563),(647,15436898419),(648,15705333875),(649,1085496714558021798),(652,103916131229862),(654,37783101264002722077868049),(661,132502292406414),(663,129205166981265),(664,1058466322915647630),(665,13023694082454073901085),(671,986402130733817920),(672,12618009843415447429145),(675,134704470073458),(678,299616551934913580619228512281),(681,12618117929805699014681),(682,134155586650226),(683,1121523314097250473),(684,1117024664621465777),(685,7859263322892843270280),(686,134155586912370),(687,1117024664621220008),(693,1121524412870746278),(697,1080993118353596618),(699,103916332564659),(702,134154512908402),(703,13892976806),(704,1008911880251703329),(705,15906078861),(706,131957301805228),(707,124808731189362),(708,710614156725252678529719926816),(709,134704335839346),(714,12483543070),(715,101167352111254),(717,12885647424),(723,13960339607),(726,1017933926604423282),(727,1117016966630621298),(728,842273746773524594),(730,711647914283884559),(732,986407080079966322),(733,109413152407694),(734,8338914727845095194738),(735,12282306713),(738,1121520564580032626),(740,1117016964818419826),(742,1117016964482875506),(743,120411020517490),(744,1099002568590942322),(745,846779546565165170),(746,1017928976990388338),(749,8670956121171934175346),(753,986407080079573106),(759,34155069282441684479819793),(762,1917146),(772,888878731603387024313852297264),(773,1017933376915914866),(774,1040455772025577647),(783,1523827),(784,71031476294353117611524250),(788,72544220132991775053922418),(790,990912328974811250),(791,15089887040847405711394),(793,842273747041992818),(794,3514655),(795,3547423),(796,1008893188419584033),(797,53199119357155448965939336),(798,6936818044912748806259),(799,1053944579131490446),(805,3383583),(808,8043600154838469697559),(809,114363102470286),(810,102815948218510),(811,129204428857517),(813,10671571097),(817,4178651781483321457139046485983264),(818,842273197286178931),(819,9150666030035837517881),(820,8633787881006215995425),(821,1785971),(824,3547447),(828,1917043),(830,3547457),(835,569514684613642303519270297682),(836,109413957820530),(839,8375772172352155369586),(852,10551929453568162258970),(854,13208413754460270772294),(859,1085463728604979342),(871,100949475365906288218857546),(875,8375664079363223412878),(881,36574286124867380446691360),(882,299615645461932311582196629529),(883,102265050898493),(884,34156139261156903793066016),(887,123709756661965),(888,10738720922),(894,12987052816778589241376),(895,23879015370781403396653070),(928,846820506821127387566534443087),(932,1117015867252736089),(953,544759510679549847462653173908),(959,963870386419859479),(962,8375664084311025746090),(970,127007486197935),(974,539769061058762446553242501160),(983,12214255646),(989,36574286156395326617550880),(991,131953946189936),(993,1544801199621603384),(994,12618036865563303231567),(1013,8265105217604838694970),(1014,11812552870),(1019,15704998013),(1055,8043744286519219970071),(1070,15772115115),(1073,129207784317098),(1082,129205167079578),(1092,114363102445727),(1103,12322934001327489499206),(1106,10551929453568162258958),(1107,3383655),(1108,36572404390318332344270870),(1109,2629919),(1112,9150593972441799458873),(1115,19647110820264355939172366),(1116,3449209),(1121,123702105399360),(1123,15705047104),(1126,13872496542763753201752),(1127,2892063),(1131,127243907148985244444270679),(1132,136355885252797),(1133,36573843430029008950460454),(1134,1008911880251736097),(1135,3481959),(1136,1058466873409683663),(1139,12886425664),(1144,1058448728514674830),(1146,11843201538727830872090),(1149,13892837519),(1153,1058455326389821582),(1157,1013423728900579470),(1158,1013406134097330321),(1165,102266998014131),(1166,1013416029701980302),(1169,109413219557518),(1170,851266649557827642),(1171,968361891486441614),(1173,3514721),(1176,3481935),(1178,1786042),(1182,3383607),(1184,19647073926779507122053142),(1185,26296165943667166837727258),(1186,16926990787607296603275286),(1187,3449175),(1189,26599578080260235488083990),(1190,3383639),(1194,1085496716705767594),(1196,9150593984536427307062),(1199,6899906540717217112215),(1201,98967590600828),(1202,8486322015906839584791),(1203,29319845722916825407553568),(1204,986391133402873998),(1206,1062978718233223343),(1209,3383631),(1215,8670987648019868377263),(1216,1085494517078286505),(1218,1013428126947156118),(1221,127558852591799),(1223,100617327722526),(1224,12483739702),(1229,116560246309013),(1231,3481969),(1233,72846304000435343800713352),(1234,4612122915974116999197),(1235,1080987070167130256),(1236,12483493912),(1237,120406858686539),(1238,15503646887),(1240,1116998273120780461),(1241,1053962723422486682),(1242,65289669010057027776749704),(1247,9150639008432972570679),(1252,8670987640872774353070),(1255,13872496542762075086873),(1256,113810192195734),(1257,1400676665629884454),(1259,1058466322848465038),(1260,1040428282691272873),(1262,19647258430258388293386262),(1264,96218677321870),(1267,113810125045910),(1272,109412145684622),(1274,1013423728900710542),(1276,120407261962397),(1277,972895730905194646),(1278,1116998272919207993),(1280,111225787599529899735916561),(1281,3449191),(1284,11812593834),(1285,1058469622188753101),(1286,14430126247),(1288,936862535503962271),(1289,118211594494102),(1292,1013428127954157718),(1294,118211594543254),(1302,1441962),(1309,1058466322915647686),(1311,109412078534798),(1313,299615645461932312131952443417),(1319,16926990841650492131688462),(1322,34155069322960886986653713),(1323,14631223350),(1325,29319698144468883111936022),(1328,29319698112917294823981078),(1332,29319845722928921377816598),(1333,936845490254913676),(1336,869290946491195534),(1348,13577312604388730871887),(1349,26599578080272879938953242),(1350,1008893188419747873),(1353,29319845686869884500394006),(1357,3579060207452397232153),(1358,9150666051479267508390),(1360,851283145722814619),(1362,118211460325521),(1365,14430126223),(1373,14497276114),(1374,864795044317896860),(1379,8855495625552529318092),(1380,1008893188151312417),(1382,542278793642921171429886263318),(1386,1008911880251637793),(1392,8634058125027579388063),(1396,54408008319310178454085665),(1399,34155991687204313848217632),(1401,118211594076303),(1404,824258249557745814),(1412,15503999119),(1414,1085496717980950733),(1415,827043686533867342118183862342),(1425,16174686353),(1428,130306826453197),(1432,62871706577752443885592712),(1433,118209782366383),(1435,26296202859679909463449614),(1437,1058472916629209118),(1442,837768498281513018),(1444,96218006151321),(1445,102816149790893),(1446,56523923687580202316316702),(1447,810742502202261534),(1453,102816753819818),(1456,7969898751338826875028),(1457,837765749569536142),(1461,1080977166776803345),(1464,1013397337601654926),(1468,118209245339802),(1475,91819959640206),(1478,127558852731055),(1479,26296202859679909463449626),(1481,96768768680081),(1484,96218677321873),(1486,11812593815),(1487,1053962173465305230),(1491,990912328639144093),(1492,255044967790932805512935505942),(1493,792729753094307879),(1495,14631026718),(1497,66498484158208914712928410),(1500,8670983144970063831185),(1501,120406858768467),(1507,1035941172315086919),(1508,12349530255),(1511,1117019159747502185),(1512,8707921672960638042284),(1513,101167352111263),(1514,1080987069696835665),(1520,129205167063215),(1526,124806650757288),(1533,990912328102273181),(1543,13208413754460270772262),(1545,1040437628540108969),(1548,129207314800721),(1549,1053941280395296874),(1550,945838393240854617),(1553,702645114417979425),(1554,544755279439118145865691332752),(1557,1008905284121591904),(1561,4543799557155107736773363735101585),(1562,11409866894),(1563,1695887),(1564,15705309280),(1565,15034171488),(1567,113643491678320666228826199),(1573,96768768680078),(1574,11437733493362508881970),(1576,15237276345301798739990),(1578,15237519564973598654478),(1580,129206173704365),(1582,65288746582760457151651976),(1583,123617129618052973334986786),(1584,14631305280),(1592,871584748658485019619367772192),(1594,11812520078),(1595,3288653839),(1598,927827290380312637),(1603,824254950418817166),(1607,8855446081008154804368),(1608,128654740144299),(1609,96722920871102612439957536),(1612,102266662387880),(1613,37783396393906147640672288),(1616,16107651184),(1618,66196547657538609962229900),(1622,16108044400),(1625,16107913328),(1628,9150512907648506642489),(1632,8633945525140551712796),(1633,931005871798895159290219675704),(1634,136355146842232),(1638,128655344189494),(1639,15704768542),(1641,14630912016),(1642,15436824678),(1646,846853145309220564801958363154),(1648,1035941176475836487),(1649,711654513232846881),(1651,9150422813660022513722),(1654,711652313672720417),(1655,56826155070416369027842188),(1657,129205166981262),(1658,8670987648569691291822),(1659,986406529787338927),(1660,1917114),(1663,16643981371),(1664,16644522104),(1666,120409073909919),(1668,12987052816778924843040),(1669,810742502202245148),(1670,7121285486749087408281),(1672,8855328947281171587153),(1674,128652525150224),(1680,12359674331350228451345),(1690,14630977560),(1693,279803768576640410460558196758),(1694,9150593984536695742522),(1695,128657894359136),(1698,15033909344),(1700,16644784248),(1701,16644915320),(1702,1085468127255675049),(1703,8486466157489234174016),(1704,864776896872423488),(1705,120410079993939),(1709,1085481321395208337),(1713,65289853522512868277403784),(1714,702645114417717281),(1716,12684992654),(1721,65289816399338940839149704),(1722,11812552846),(1723,11409670193),(1724,14497276047),(1728,8265123235304366096417),(1729,8634085111984552419361),(1730,8634085138376321482785),(1732,864778000343957537),(1734,8634085138375918829601),(1736,65289927295978364233457804),(1737,8855419053355559501905),(1738,7600923336367873310753),(1741,96723215973969593341706272),(1744,7121285482350571135129),(1746,11806704430571753766944),(1748,129758144315579),(1754,15200626076826045120544),(1755,12986944727088460570656),(1757,1932097572630626336),(1758,15436562534),(1760,1932097572362125344),(1761,96722736381154319414001696),(1763,10551929459065653248025),(1765,11806974655895244832800),(1769,106115422871725),(1772,12987016787981637378080),(1773,127007485976746),(1777,118209245347999),(1778,7969898764532966408340),(1779,1058466322848489614),(1781,62871263855890825760309384),(1782,26297162157928485549760526),(1788,12550774955),(1790,1117024664487215287),(1794,113813212414094),(1795,12282306727),(1796,102816686727334),(1797,1441943),(1799,1499303),(1800,986391135013691551),(1802,1187983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457737 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ec01388f10c3d 0xe41888cee8137 0x38144fa80f700a2 0x132a01cc9d71216) (w 0x263c6de810d1a42 0x321c0a284af1942 0x2d8c15c81a70b9a 0x185c30983270376)) (q (w 0x92c2e482928163 0x2c630981bb0162 0x26a43438dc71185 0x19f431b832d1b7a) (w 0x141423284550d5e 0x105425b806501b2 0x9c449a857d09ae 0x604149829b04e6))) (q (q (w 0x87415c80510496 0x24d426b84b280cb 0x8640eb82930b0e 0x146403241578376) (w 0x141c2b38157034e 0x86c15c80390162 0x2b404a8b630432 0x9c47883270152)) (q (w 0x4c04d837d0c2e 0xe602c80b30376 0x13ec27c838d0851 0x2c42b3893504c6) (w 0x1404a821b11e2 0x185c2ac80b30152 0xdf430980270432 0x2b401c81bb0026)))) (q (q (q (w 0x9e1fe809b00b2 0x2eec27940398056 0x19ec4a6892b08aa 0x15467640598cea) (w 0x142c2ea40559726 0x1e4c0a7881880cb 0x2c61f483f08137 0x55e154809905a1)) (q (w 0x10c23b809f06e1 0x1e9443e86351256 0x153439841598982 0xce20b1c7fd19ce) (w 0x89c56a416b88ea 0x6c13b41818452 0x179c15d419f8156 0x18a42b382528347))) (q (q (w 0xcfc07782e90842 0x18642ca8baf199e 0x68e0a481a319c6 0x338c0d183070b29) (w 0x27e416741a38292 0x5a43af41bd8276 0x6f409989350bd6 0x4ce30a81a302aa)) (q (w 0x34d20d1c31b0661 0x4ce275813303ba 0x30ca0dec2350055 0x186c1f141cb81ee) (w 0xb0c49a41338266 0x31c24480c1076e 0x40c06a8113021e 0xb146d080ab019a))))) (q (q (q (q (w 0x4cc11e82b5004a 0x3246bc40c78276 0x3262087c02f023e 0x44e063830d061e) (w 0xcc416080c7034d 0x776099813b0226 0xd1431d820f021d 0xcc409981dd0036)) (q (w 0x72a087c13b0226 0x44e3b9845f0876 0x30406581f11661 0x1da065c7730226) (w 0x1de088803b091a 0x173407b84a717d9 0x31422f842700ee 0xb1c065808d0192))) (q (q (w 0xae419882c11236 0x4ec099861b0156 0x173203bc10f018e 0x2d145f685f30c2a) (w 0x1dc186830f0aee 0xaa03bc0c70572 0x343416081a71696 0xc6c063813300ee)) (q (w 0x2d3c0a18c2a80ef 0x358c22f40c59a16 0x50c1f140c79ae6 0x32e03b80350c36) (w 0x8e40158b4d0b29 0x4cc15a80c50196 0x1652065c61b00ee 0xc4a087c0cb060a)))) (q (q (q (w 0x1dc30d810f0652 0x19a4433410f8196 0x72e0a180348227 0x8cc61c86570625) (w 0x32c30d80770056 0x43e08780770396 0x2ac0e780930199 0x4ec09982c5004a)) (q (w 0x1dc0878305018a 0x9607280cb0c36 0x7cc6a281430b29 0x68a03bc61b00ee) (w 0x9416080770606 0x118a012c1330276 0x344107803b0012 0x2ac1a28391019a))) (q (q (w 0x30e40a6871e8077 0xb4c4b684cd0bd2 0x13f4055823b0662 0xec612811f0792) (w 0x4cc04582c10056 0x2a34186813b0342 0x83203bc61b004a 0x3dc31f862d0a1e)) (q (w 0xc5c684fd00ee 0x157c08c811f000e 0x2ac1a2803b019a 0xc3401586190c2a) (w 0x6740d082c10116 0x9454681330276 0x7fc504403b8c36 0x47c17b8331048e)))))) (q (q (q (q (q (w 0x69a03bca8d0276 0xc3c05582470042 0x2a34099813b00ee 0xac01d861b004a) (w 0x12240558b608043 0x4cc09d820f00ef 0x8430d8025151a 0x3160c0802a8117)) (q (w 0x1182065c2f70055 0x2ac1b183b90182 0x344335803681a3 0x8609980210116) (w 0xcc201bc0ab0265 0x4ec0d3830f018a 0x186c0128a8d0076 0x8b468681308077))) (q (q (w 0x2a34099803b0056 0x862012c61b004a 0x84064802b1af2 0x54012832b0266) (w 0x94064803708c2 0x249a010c1330042 0x4cc010813b0922 0x1d41e1806c8043)) (q (w 0xde0da815c804b 0x2bc248813b026d 0x22e24881368077 0x283424b841d05e1) (w 0xec0108061174e 0x81406040c98842 0x18b4064858115aa 0x173c01d80210276)))) (q (q (q (w 0x12242c040c9892e 0x173c0648439041e 0x32601d802100c2 0x3460188e1500dd) (w 0x8fa087c145026a 0x32208fc0310992 0xd744da40c981ca 0xc401780b5034e)) (q (w 0x3966bc806e805f 0x5d2099c13b1b21 0x4cc56a8505068a 0x4ce01d80210276) (w 0x14140ba801f01c9 0x4ec0998581028a 0x123a072c03b0042 0x7c1c684ef06c2))) (q (q (w 0x141426e817506ba 0x8409d8581028a 0x1da099c0c90076 0x1de28281750222) (w 0x354067808d005d 0x1dc56a801b033e 0x4ec07281330156 0x31a017c03b0042)) (q (w 0x362417080ab0036 0xec010813b005e 0x2b5400d80d0805f 0x4ec24280c111ba) (w 0x1de017803b0042 0x4ec2c0810f005d 0xec01080771b12 0xe9403983ca818f))))) (q (q (q (q (w 0x69c08f80f711e2 0xc53580810482 0x2a94063801d000e 0x4d421c80310c2e) (w 0x16046c4814508f6 0x4ec064802f00ee 0x2b5200ec03b0042 0xec0108145130a)) (q (w 0xe02017c0050012 0xbc00d85811432 0xec0108009000a 0x7540154005803a) (w 0x2aec20d80be8013 0x840a2838108f6 0x116a017c01d0076 0x1ce10c821b03ae))) (q (q (w 0x35e400a80778056 0x2ac13b80d5130a 0xbc002813b090a 0x2065c9802a805f) (w 0x3540eb80c5034d 0xd1405a8025033e 0x2ac067808d1af2 0x2b5446e8581000a)) (q (w 0xec017813b0042 0x96117802a800b 0x11fc204848b0c39 0xbc2c0800515aa) (w 0x1600e80210076 0xaa00ec09b10dd 0x138c3c94021921a 0xee019845c805f)))) (q (q (q (w 0x21a04dcd5b0055 0x3684198866905be 0xfc6e98c1b05ee 0x21e09d8cf9070e) (w 0x1d0c19881551981 0x33e41c3808705ee 0x15462540878276 0xcac6e98c1b058a)) (q (w 0x1560438cf90146 0x1546c28b491b19 0x360a02ac13b09d6 0x20446c28d8d02da) (w 0xab414f408789d6 0x12ec107800d14d2 0x46c03683df091a 0x6c6488ca51bd6))) (q (q (w 0x3bc38f82e909ce 0x44c050814d060e 0x15409d84eb0f16 0x222c23682b90fb6) (w 0x17d400283270c2a 0x4ec682808719f2 0x1da202ac5f519f2 0x5240aa878b02d2)) (q (w 0x21c67c80550e86 0x4ec2ad842280ab 0x5bc03e406d800a 0x10840558a1c810f) (w 0x1eec2328aba817f 0x2fc2db883507d2 0x1542fa84210ba2 0x221c28686791116))))))) (q (q (q (q (q (q (w 0x2fe30a86190816 0x19e405f80ab006d 0x7bc1168da0806f 0xba408d81ff1836) (w 0xcfc18380ef049a 0x13443b48cf902f6 0x223425d86790bea 0xe8c4668886817f)) (q (w 0x20d430a83db1116 0x26ca062c34b06a2 0x22e40628353079a 0x105406c803d0d72) (w 0xcec21583470d16 0x435084190862 0x115c45287a10052 0x18dc35480850cf2))) (q (q (w 0x11542fa849d0d82 0x15427986b5129a 0xae43ed80a1017e 0xdc42380870f16) (w 0x601b884706ae 0xa600082170e85 0x1bac68485ff139d 0xa0c337893d1256)) (q (w 0x154423809d111a 0x1f6c00087430552 0x601f82450572 0x222c014850d076a) (w 0x7d201bc6790c2a 0x28c17b8001173a 0xfc33c80370c32 0x17d401486151116)))) (q (q (q (w 0xa633882828003 0xaa000c0010055 0x8ac01540378462 0x2fe6e9802a810f) (w 0xaa062c32f0055 0x11c401540c78aae 0x3461bf802a8193 0x326c016860103f9)) (q (w 0x54c35c40e58556 0xa601486ae81ef 0x43e3388c510505 0xaa088c2c90055) (w 0x22ac16441139b4a 0x1ad208dc02b1b86 0xaa087c6c1021e 0x95c015406380c6))) (q (q (w 0x4ce1518282823f 0x195a09acbd30055 0x2d2a0a1c02b044e 0x39c3ff41498456) (w 0x1f8c16488610fc6 0x556306802a81cf 0x195a0aec2a504b9 0x2844c841698452)) (q (w 0xa6c122828082f7 0x17ac0a588188303 0x142c085419d99a6 0x2840da83268217) (w 0x68630b886e833f 0xebc437815d0fc5 0x1aba0aec89910fa 0xaa0d1c459039a))))) (q (q (q (q (w 0x145c2c641b582a2 0xb6413741cb8a2a 0x16240a981250cee 0x42e085802a83ab) (w 0x3dc37e41d78c3e 0x1f1c12d8327033e 0xfa4015815100b6 0x1ff43f781d70ff2)) (q (w 0x1aa202dc61f126a 0x19dc326826f05b2 0x796152815303bb 0x79e0eb861f0369) (w 0x3284152810f1bb1 0x5ec67f846d1322 0x75c0f385bd064e 0x16c30f850b126a))) (q (q (w 0x54c0ee8326821f 0x1f4c45885bd033e 0x43c43681d7036a 0x187c285893500b6) (w 0xc9c23681d480b7 0x1f3465c85bd033e 0x20cc085883703ce 0x142c02d87e91076)) (q (w 0xaa02dc9350c3e 0x16c087c39d0f2a 0x185c02dc8e7126a 0x15cc02f81a4833f) (w 0x2f4202fc50b09a6 0xdf454e81bf0336 0x142c276839b0382 0x24d40cf815182a2)))) (q (q (q (w 0x107c032419b8c3e 0x9bc0a9867680cb 0x73423282b682a7 0x54c17981830a0a) (w 0x96c2f7870f0702 0x1fa43fe87f90f8e 0x264415281528307 0x4020a9ccff05e6)) (q (w 0x60c67f815303ca 0x185c0d2841500be 0x16f4193817b00ca 0x24d430f819b0a16) (w 0x239c49a810f00b6 0x30ac212863a80b7 0x2c2400d81b718ba 0xd7c4d1405f8a16))) (q (q (w 0x17c03280b50812 0x6c285836f161a 0x160409d89350c3a 0x53c0908ad511ba) (w 0x43202fc61f00b6 0x2722087c05b0296 0x14141a4837f0736 0x544032810f0702)) (q (w 0xd426b86170276 0x24d402d814100be 0x16e473861f0a16 0x17e28a85171511) (w 0x33e2032c405064d 0xda416a405b80b6 0xbe40cc862f066e 0x5065d5802a821f)))))) (q (q (q (q (q (w 0x45a0a8c0450e4d 0x45e23683e90246 0x258a091c0b30809 0xa6c29d81a903c6) (w 0x149c296812f0562 0x229c0548179063a 0x1ad410e874b0cfa 0xb4206801f0d82)) (q (w 0x12ec1078d0912ce 0x151446f81aa803f 0x10543e286870d56 0x1984284801f096a) (w 0xabc670810d0d92 0x87c19380450112 0x38c2fb80d90246 0x221413e82d901c2))) (q (q (w 0x12bc06f87710f4a 0x7e44c81a107fa 0x22601580270c39 0x187c02d801f19f2) (w 0x19200fc7ff126a 0xa944ee80950142 0xb6400f88991322 0x36449a87ff05b6)) (q (w 0x92c039401f8c3e 0x2cc0dd8b33052e 0xe4401540658056 0x165c0dd807281bf) (w 0x1cc125829880e7 0x92c57c40738376 0x105c16b82d081c3 0x1ce039802a81c7)))) (q (q (q (w 0xe3c37f412f807a 0x118c107834b0c5a 0x48c05980f31426 0x12bc059c4210242) (w 0x354c3e240f387fa 0x6840a9c21f1a12 0xc9c1a886ff071e 0x192c4a386b501e6)) (q (w 0x12bc44281270c9a 0x6ec35b40f387fa 0x3cc01e85b50056 0x2241fe84af0242) (w 0x187c02d889919f2 0x173a044c935003e 0x5e66ec80f388ca 0xc9a0bdcc190df9))) (q (q (w 0x16f412282a5171e 0x1434662803f199a 0x13cc29981f28307 0xe6c31684bb09b6) (w 0x119424280c110de 0x264193874b0bc6 0xa9407180950142 0x60c3ff88990fc6)) (q (w 0x16c00f89350112 0xf4032401f8c3e 0x16fc2898c9880cb 0x22605481bb01c2) (w 0x1ad41ea838f02a5 0x193c32589471262 0x22401540a98c9a 0x45c07287f91352))))) (q (q (q (q (w 0x1fa43fe8d451a7a 0x364091832719c2 0x1fda044c3fd0fee 0x224013c02b004e) (w 0x1fa403280b28113 0x7c49a808907fa 0x49a032c05b0c3e 0x252c04a812f0152)) (q (w 0x1fd43fe8d451a7a 0xff41938ce10fd2 0x16c0448065004e 0x17b449a861f003e) (w 0x18040164027803e 0x1fbc05589a902c6 0xb625d87c70ffa 0x19d4453861709a9))) (q (q (w 0xbcc2dc826f0696 0x141c01684d7012e 0x16c2de8405030a 0x1ff430f8935003e) (w 0xb606c80270f8e 0x326c37186010715 0x1ff43f78d3d00cb 0x33840d14089864e)) (q (w 0x12d425b8415073a 0x1a8a04bc0a109ae 0x133c6708cdd06b6 0x36c1b6803d0d5e) (w 0x25c17987550186 0xc9c05080890fee 0x127400f80d9005a 0x1ff43cc861f126a)))) (q (q (q (w 0x9c12d87c700b6 0x22e407985d6805b 0x49420b864d0c02 0xb412d87fd003e) (w 0x25e49a80270c3e 0x269431684db0ea9 0x121406087ef0736 0x2642f1873108ca)) (q (w 0x16f42868097012a 0x24d400f861f00b6 0x25e013825b0f8e 0x180445c86171985) (w 0x28435484170c9a 0xb404b83270112 0x9c00f87c704b6 0x7e00f85ed00b6))) (q (q (w 0x2d2013c15d064d 0x2b32016c0c113f6 0x239a044c12501b2 0x10cc015401f803e) (w 0x7c0a783e2812f 0x12c28389c88153 0xc420a806f0d0e 0x11940c48a0b0736)) (q (w 0xc600d8cf9052a 0x35c2a3800b00ed 0x2342268495019e 0xc427f8381083e) (w 0x328400d8d010a7a 0xc9c09d810d1352 0x18426b8617000a 0x24d40548dbd0c3e)))))))) (q (q (q (q (q (q (q (w 0x7c0a581470242 0x424086401b80b6 0x4ec054801b1352 0x6e00f81470296) (w 0x1b6c36e804711ad 0x6c473401f88da 0xc604187e88037 0x186467c850b06fd)) (q (w 0x60008d3e8097 0x185430f804b0055 0x16e2688a928097 0x5ec23688cf0111) (w 0x91c198406f873a 0x15602a88668107 0xf72000c5f70001 0x2ac4d440898b76))) (q (q (w 0x36f46508d010dca 0x12c1368405107a 0x140441e408d8046 0x2b34037838f178e) (w 0xc9c01183af1a02 0x28444980d90096 0x24d406c808d064e 0x26442f685f30002)) (q (w 0x36ea046c2b91a8a 0x149c1a786d10976 0x30744d4834b0182 0x25404c85e308c6) (w 0x2a60118d010842 0x12bc51d810711c1 0x1ad435681790696 0x494326864b1406)))) (q (q (q (w 0x32845e78d010152 0x16f421085071b7a 0x2ae011804b0572 0x34041eb806f095d) (w 0x12c19380231b7a 0x284354864d128e 0xf8c49a80ab064e 0x17cc2f6808d1322)) (q (w 0x275a046c0010572 0x3402055c0531246 0x317c34840b38046 0x1bac0fb8b0f0bb2) (w 0x164453483b31262 0xfa454486ab129a 0x33842578457003e 0x2ac1048dbd08da))) (q (q (w 0x328443087a5179e 0x48409882330166 0x1419380a10ac2 0x12c01182b90092) (w 0x137c05a401f87c6 0x7c01540ab9bce 0x17cc2fc85ed003f 0x630c8001011a)) (q (w 0x24d42de85070151 0x23605083270c3e 0xae43e3804b0fea 0xc9a054c0010fde) (w 0x2a449a806f0756 0x401187fd0fde 0xae404687c680df 0x1fd43fc853d0fde))))) (q (q (q (q (w 0x401187fd0096 0x14a463b8590811b 0x141c05888a7133e 0x16f421086b50d76) (w 0x1fbc15c893502f2 0x1fd429e806f0fd2 0x401187fd0096 0xc9c69e8ba88153)) (q (w 0xc4046861f0152 0x14f43f7806f0fd2 0x1ff402587f50ff2 0x1be67c80010046) (w 0xd54060803b0059 0x1bc015402d816a 0x99405589348077 0x187c0a6870f00a6))) (q (q (w 0xac00081210fde 0x128400f40538076 0x2a243678c3f0bfa 0x29a44cf89310dd6) (w 0xf5c1a886ab129a 0x14f402987e90062 0x1ff402587f50ff2 0xc9c05080231a7a)) (q (w 0x187c15c87c7000a 0x33e400087ef0076 0x216a000c61b0c32 0x7e42b885f181e) (w 0x33e44e880570705 0xc60008595126a 0x10441a8805f0401 0xee235846707d2)))) (q (q (q (w 0xaa025c04f14e1 0x42ca404f9bc6 0x15e21080a680a7 0x1ad42fe87a5008d) (w 0x11b437e83f70f76 0x1b944d48057064e 0x36f424e83e90a7a 0x12bc49a8d011942)) (q (w 0xf8c029861f0062 0x2c2409b40318c2a 0x187c018850b0596 0x1ebc67c861900a6) (w 0x2842018c0010572 0x33d42b48ac70782 0x28440154047873a 0x340452189a880af))) (q (q (w 0xfcc086405f9b7a 0x5bc0b98ca100be 0x3da02fc03100a6 0x2dac19384f7013a) (w 0x11c2de84790552 0x24d468089a9021a 0x2cec285816f02e6 0x187c01882b900be)) (q (w 0x33e46a286150002 0x15043a087368003 0x630c80008063 0xaa023c1b10055) (w 0x8a4015405f8422 0x2364f0802a80df 0xaa053c9810055 0x2b8401540a98dae)))))) (q (q (q (q (q (w 0x2c64ec802a8157 0xaa059cb990055 0x312c01540c192fe 0x35e2ed802a819f) (w 0xaa06dc7850055 0xf9401540e19772 0x3966a6802a81c7 0xaa079cbe10055)) (q (w 0x376c01540f792be 0x426708802a820f 0xaa090caa10055 0x33dc01541238926) (w 0x4c61bb802a825f 0xaa0a3c2590055 0x240c015414b895a 0x53e1ff802a829b))) (q (q (w 0xaa0a9c1c30055 0xa2c015415d8c42 0x5be24c802a82c7 0xaa0b9cb790055) (w 0x4fc01541798886 0x5ee105802a827f 0xaa06ec0dd0055 0x98401541498292)) (q (w 0x616266802a8307 0xaa0ccc25f0055 0x99c015404d809a 0x67e609802a8337) (w 0xaa073c0e70055 0x12c0154105820a 0x226044802a8097 0xc9a015c1690055)))) (q (q (q (w 0x103c5c34169800a 0x14c000813b0096 0x26a40af810c8097 0x12c09d807d1a8a) (w 0x308a000c0530002 0x2642025c13b00fa 0x630d80010572 0x400dc01b0b29)) (q (w 0x58403e815a80a7 0x430e415b8276 0xb60e7802c82bf 0x133a0b0c00111cd) (w 0x37020d0c8fb01da 0xf7c137867b043e 0xe740d080570dce 0xc9c3f5806480af))) (q (q (w 0x187c02b893480cb 0x7ca02bc16100a6 0x4b40768c1d134a 0x187c027842102e6) (w 0x192027c7ff126a 0x14c3ff804f054a 0x432027c161054a 0x31d4082821d00ba)) (q (w 0x118c60e8af3002a 0x24d430f80af0842 0x59c2c185a080bb 0x236c03a80710a76) (w 0x103c29581a9000e 0xcf408683df1646 0xc9c1d78045178e 0x36f4257861f00ba))))) (q (q (q (q (w 0x15c02785ed0f4a 0x584152815f00a6 0x56c0b040459a8a 0x34046a2804500a6) (w 0x13e0b8807c808b 0x15e2a984730f85 0x14c408683df0511 0x58449a88fb01c2)) (q (w 0x15e1a8805680bb 0x12bc02b841d064d 0x13c29e89a900ba 0xa9449a861f1942) (w 0x1146de861702c2 0x3846b2404f80a6 0x15c257405d8342 0xa9429e89a900ba))) (q (q (w 0x24d40b08ca100fa 0x5a409d80451b7a 0x11430b8053009e 0x1d2a022c0231a02) (w 0x59403e404f805a 0x142c08580d080a7 0x11630f804500af 0x9dc4d881d3034d)) (q (w 0x8c022405d81aa 0xcc0f6845c808b 0x19606f8363025e 0x1dc2022c04519f1) (w 0x62029c01d00a6 0x12440394045808a 0x8c00d4071815a 0x1c402280018002)))) (q (q (q (w 0x2212000c0010c3e 0xb4c000401b82a2 0x428780e88047 0x1c602387ec808b) (w 0xe54039cbed0392 0x4074885d017e 0x35444eb866280eb 0x3bc00a821d11ba)) (q (w 0x14f40318c351aea 0x205c404880f0176 0x217402280751026 0x30dc04440ad8002) (w 0x2be000885d073a 0x1e34333811b1091 0x418b87dd00f6 0x2b418b861c81c3))) (q (q (w 0xc9c0508a92815b 0x3bc06b88dd1aa2 0x202403183e901b2 0x200c3e488130ef2) (w 0x3b600080af0176 0x3854176851d0e29 0x4160008063051e 0x35c18f88f5064d)) (q (w 0x28b4077821d18fa 0x20cc41e810501b2 0x21743e688370efa 0x2bc056861501da) (w 0xf8a082c001008a 0x38542c38bd507b2 0x2bc0318875007a 0x7e4087410b8002))))))) (q (q (q (q (q (q (w 0x71c0cb858f0396 0x1ad436d8dcb063e 0x119c235867d1406 0x140434e869712e6) (w 0x41a883e9113e 0x2ca4176868e821b 0x31642b885850dd2 0x874074885d1b52)) (q (w 0x259402d410f8002 0xe3c0868789110a 0x3a428383e9021e 0x324a02dc001043a) (w 0x16c3ee878d11ea 0xd406b832707c6 0x36451680ef043a 0x3a442e81050216))) (q (q (w 0x114056861501da 0x3854031405b8002 0x16c0308ad501de 0x405680450c2a) (w 0x484101818c80b7 0x3a428785d30c66 0x442e80ad00b6 0x2b61b9800080b7)) (q (w 0x2076c6650001 0xc0c0004105849a 0x43618480008217 0x2087c85d0001) (w 0x3c400040ef81de 0x4be171800081e3 0x20a8c2df0001 0xb9400040eb81d6)))) (q (q (q (w 0x57e174800082b7 0x20b0c2e70001 0x93c000416585d6 0x5ce6fc800082cf) (w 0x20cbc2dd0001 0x8c49241a18616 0x6962d880008347 0x20d5cda90001)) (q (w 0x171400040a98152 0x30606080008363 0x20daccf30001 0x2d6c000417f82fe) (w 0x6ee1fc8000836f 0x20dfc5d30001 0x36c00040d781ae 0x706297800081b7))) (q (q (w 0x20e1c6550001 0x2fec00040c5818a 0x72e3198000838f 0x20e6c63d0001) (w 0x21d400041cf851e 0x756224800083a7 0x20ebc7bf0001 0x3cc00041dd84d2)) (q (w 0x2f605e800081e7 0x20f1cdcb0001 0x3dc00040bf817e 0x426084800081ef) (w 0x2090c1210001 0x3824000406780ce 0x48e091800083cb 0x20f3c6890001))))) (q (q (q (q (w 0xdd4000414d829a 0x7ae1ca800083d3 0x20efc1df0001 0x54c00040e981d2) (w 0x5760ae800082a7 0x20f6c56b0001 0x5bc000416382c6 0x7be18c800082df)) (q (w 0x20bcc1790001 0x8c0ed40c98192 0x4fe09f800083b7 0x20bdc17b0001) (w 0x37400041f18646 0x5260a4800081bb 0x20f9c3ad0001 0xa9c00041f585f6))) (q (q (w 0x616011818483ef 0x20ccc1990001 0x634000411f823e 0x6ce0d98000831b) (w 0x20fcc9690001 0x8c0ca406380c6 0x44608880008047 0x203dc07b0001)) (q (w 0x2340d340018236 0x7c40cac17f0237 0x229406c803d03fb 0x16c33c41ff8d52) (w 0x69c0e481468403 0x20620e4c17303d2 0x18720f4c5e9054a 0x16c01f812f0392)))) (q (q (q (w 0x280438e42058402 0x14944078881110a 0x16440ed808508b2 0x8c4a6899f0326) (w 0x1b0435a86bb0c6e 0x13a427a8a9301f2 0x344401984b50976 0xe5c05a8359002e)) (q (w 0xfc050812f05de 0x7146568c39199e 0xc9c10e81d9004a 0x30dc0328147008e) (w 0x18540d88237034e 0x16c286849d040a 0x130a00bc1730402 0x202011c469025e))) (q (q (w 0x45c5454065804a 0x333c6a5829f08da 0x7146568c390446 0x5c0118081864e) (w 0x21602d850d0402 0x37b42f2803d0011 0x119420a858b087e 0x2a6c52d89b303f6)) (q (w 0xa7c1f480a1025e 0x30e41118ccf007e 0x6c40d381c5195a 0x5c0118327010a) (w 0x80402d850d02e6 0x7ec237834c8013 0xc9c1c281ff0142 0x104c077837b031e)))))) (q (q (q (q (q (w 0xf6c0bf81c3017e 0x54008811b1c0a 0x30e466780e3186e 0x80402d80a3038a) (w 0xf40a040178012 0xed42ee85ce810b 0x80402d850d0ba2 0x22940428286822f)) (q (w 0x21633886370142 0x2af418f84f10345 0x19f404282ed043a 0x26ac22c4085848a) (w 0x21434e86af113e 0x12ca042c0a102be 0x105425d893105fa 0x1aa407d8a930c9e))) (q (q (w 0x28430a808501b2 0x333c01f829f07d2 0x7146568c390446 0x5c08b83270102) (w 0x1d2a004c05b0012 0x2dc09881970106 0x4ec051803f0bd2 0x5cc02d80550092)) (q (w 0x17a400e40178012 0x2402d8055002e 0x2b42f48638802f 0x17a4029408180aa) (w 0x204030858101f2 0x16c02a8201002e 0x59c01f40098012 0x16c00480178cf2)))) (q (q (q (w 0xaf470381e48013 0xde01b814680a7 0x1e44441842f1075 0xc9c03c895908da) (w 0x16e087803e80ab 0x333a040c10f0cf1 0x1abc31b81c5114a 0x20cc0d6871a8107)) (q (w 0x1543e9878310ca 0xf420a83270106 0xdc06789b30046 0x414062814b00ca) (w 0x16c09781970102 0x8e004810f0a1a 0x143c0ee85991459 0x1de201bc0230012))) (q (q (w 0x18dc18f87c90d52 0x440440558cfa 0x31c43e987831162 0x35c19380550d82) (w 0x48410e81bd1646 0x59417680d901de 0x52c516405b82b6 0x2bc01b805b020a)) (q (w 0x19e401bc0230012 0x52c03881a680b7 0xdc02d803f020a 0x8e00481490046) (w 0x2b5401bce15012d 0x2c8c70a816e80b7 0x24011861915aa 0x21bc00d883c8047))))) (q (q (q (q (w 0x8c30880088037 0x7bc70782908047 0x6ec0ad8315036e 0x3940ea8a2d010e) (w 0x2400b82b9021e 0xfbc2bf40098046 0x243354023986e 0x20e070881280e3)) (q (w 0x2160f88c370329 0xfba04bc12f007d 0x54a056c0e3186e 0x2430e85f5186e) (w 0x33e0a8803e816f 0x43c0f5814300e5 0x2dc004861d0182 0x1c600485f500e2))) (q (q (w 0x43c0f781b70199 0xc7c17f879c80e7 0x35dc23584671b6a 0xa7433a8c37069a) (w 0x1aa4000864b0542 0x1f44430883f100e 0x2de19380d9021e 0x3d4003846501fd)) (q (w 0xa6c61b81b5069a 0x206469a80a10002 0x17ac24f87e301ce 0x2ebc06f8327016e) (w 0x43c04281ef1966 0x17d403886150012 0x315435a40b78012 0x128c03184f5007a)))) (q (q (q (w 0x37e1f480d90952 0x3866bc814d08c1 0x122c53080991a69 0x7bc07040e588ca) (w 0xfa406f80e581ca 0x1ee03d8861107a 0x18c0e985871555 0x36407240df81d2)) (q (w 0x1ec2f58d9301be 0x2405b866b14ae 0xec6ec407b80e2 0x1284367403b9062) (w 0xec2f5883d0822 0x24c435a8cb319aa 0x444327864b133e 0x2452b807b064e))) (q (q (w 0x18a01dc561016e 0x49409480d9007a 0x2ebc01d85f480f7 0x17ac00e403b8012) (w 0x1c400486151b02 0x18543bc401d8076 0x7461d403b8332 0xb4328401d8012)) (q (w 0xc9c325807b012a 0xa940f180010cea 0x25543e88619100e 0x264027402d821e) (w 0x19d4325807b012a 0x9c40c82a503c6 0x17ac3f186191032 0x19ac042802d01b2))))))))) (q (q (q (q (q (q (q (w 0x374004801d12aa 0x18440048baf021e 0x26c56a4027803a 0x43c00e80270c32) (w 0x27c0b584f2804f 0x10c23b8db702b2 0x19ec325892b00f6 0x206415281e30cea)) (q (w 0x218443e883d1132 0x13ca016c7e30f4a 0x25407084651936 0xc9c325892b00f6) (w 0x78c00086750cf6 0x1f4442f8807054a 0x18645d7802d0bd6 0x30ec004801d004e))) (q (q (w 0x16c00e80090c22 0x600e810f0c32 0x914071893d1899 0xa94089815b0cea) (w 0x2400085f4803b 0x143c1fe80c08003 0x3d2013c0010012 0x43c01381cb0366)) (q (w 0x2409e80010012 0x5cc0c640018002 0x3c408780ec8013 0x2aa013c0010cf2) (w 0x19aa016c8fb13e2 0x12440314027804e 0x366c02c8c388087 0x382c32d821d0e92)))) (q (q (q (w 0x279c0e480950a7e 0x10c0fa8327010a 0x13e000802701e2 0x3c40fa865b0e91) (w 0xc404a802880b3 0x124432d81f913fa 0x7d419389b3082a 0x186412280f10086)) (q (w 0x253435a8dd9195a 0x71414f841508a6 0xfc02c82230b5e 0x14340fa83270b5a) (w 0x401380f10086 0x3c40218c39009e 0x407881150002 0xa9433e8112804f))) (q (q (w 0x35246848c610d82 0x131c0a98c3b021e 0x6402180eb0922 0x9c00081f5064e) (w 0x13e097860a8063 0xc601380310be9 0x9c02cc0430be9 0x7bc016405b8002)) (q (w 0x4dc0f785f4805b 0x16c075804b081e 0x4018813b004e 0x23ec01681368063) (w 0x9c0188c3a805b 0x9c0b18000804f 0x14fc09981fa804f 0x25401f8615048a))))) (q (q (q (q (w 0x1b0433880f113ce 0x196c2d383df09ea 0x6401984b50976 0x3c401380af13ce) (w 0x3c402140318002 0x11bc69d40338002 0xa7c11181fb195a 0x196c0fc8611012a)) (q (w 0x9c01880330922 0x407881f5064e 0x4c055403187c6 0xce47d89e700c6) (w 0x10e01880590001 0x3794338818102b5 0x14404986c11ad2 0x269c27a82430322))) (q (q (w 0xf7c0358413191e 0x19c4448e050352 0x43c0a681b5017a 0x184430a85f5098e) (w 0x23ec016812d0032 0x10c0758031004e 0xc0428e40598002 0x250200dccd30036)) (q (w 0x6c0b68d35013a 0x124410e81b50352 0x18545168c61006a 0x17d46598a57021e) (w 0x10c07580590c22 0x40fa8327004e 0x1bc200dc3e30062 0x4ec000803181e2)))) (q (q (q (w 0x45400d40358036 0x66c57440438002 0x4bc059807d0022 0x7bc28681b10c16) (w 0x7d4025840f026e 0x6c01a866b0276 0x402180eb004e 0x28b2008c0351876)) (q (w 0x6fc0d3801b8406 0x4d400482b30cd6 0x9c008810900a6 0x20407640018002) (w 0x47432980b48013 0x134c20f84b48023 0x1bbc61b8010804f 0x242008c001004e))) (q (q (w 0x7ca01ac0010842 0x80c0ae80e90b0e 0x7c400687ed0196 0x43c03181d3039e) (w 0x24c405240438002 0x14e46c85548097 0x10c286802702c2 0x16d202cc0090002)) (q (w 0x7146f680411a2a 0x1946678223053e 0x105402c8105034e 0xc9c02181731366) (w 0x1060048011006a 0x71405088a9118d 0x914176861b199e 0x1040bd816502be)))))) (q (q (q (q (q (w 0x2401a83270086 0x186c00040358002 0x16601a866a8083 0x4043a9807f0fc5) (w 0x65c029405b8f92 0x34c0be899a80a7 0x43c01a85f480cb 0x18c00687ec80cf)) (q (w 0x12c65c400d80ce 0x44459b80c30c9e 0x945558327175e 0x2af40d380e30202) (w 0x186c006820300be 0x18c01e80e90b0e 0x7c40bd80350002 0x57c1768165048a))) (q (q (w 0xd42fa805900ce 0x28b2006c0010c2e 0x20433c850f10c6 0xe640c4808e806b) (w 0x1c25581a700d2 0x6d40a98d690efe 0xf4128808d0112 0x364000807b024e)) (q (w 0x12e00681ef021e 0x38a02cc0510629 0x32cc29e85290352 0x12c3268a0319aa) (w 0x141c08780dd015e 0x140c06a404b81d2 0xf6c00e873309fe 0x4040ab80cb059a)))) (q (q (q (w 0x30dc00a8047000e 0x3d4122810501c6 0x402580f302b6 0x43c06e803501b2) (w 0x2ebc057800d03de 0x760008617015e 0x11e00e80970019 0x6a466789430389)) (q (w 0x33c0ad824501c6 0x3406c83b5064e 0x74023850d006a 0x1f2200ec01d0bea) (w 0x1dfc4fe8417128a 0x11c0c38072808f 0x9d40e081a9000e 0xbb4101831500a2))) (q (q (w 0xac01281a6808f 0x32e452a812a8057 0x2ec1c788b70097 0x161405e81ab007a) (w 0x110202fc105034e 0x10f2033c1270d52 0x1b4c18f88171a9e 0x2e3a02ac32700aa)) (q (w 0x192c33a805b0096 0x17c62c838f00ce 0x4142c38a0b0056 0x43c023815b048a) (w 0xc9c04180e9043a 0x14f4304404781ae 0xdac1c487790f26 0x11c025c7890f22))))) (q (q (q (q (w 0x141c06b8083064e 0x28b410e80e900ea 0x3406c800101de 0x11e00e810f006a) (w 0x19d40da8d9b0175 0x1ec4a2864b0352 0x12145d789fd040e 0x3d40f780e10202)) (q (w 0x430d80f3043a 0x11c01a800d01b2 0x334c2658cb880b7 0x914082802b171e) (w 0x335402a82ed02b6 0x193c32589310cea 0x20c193810f0222 0x3cc52b8baf043a))) (q (q (w 0x304283805b0082 0xd400680d9008e 0x1c0da401d803a 0x185c00e40078006) (w 0x3404b801d8002 0x2e3c0f489be808f 0x56c1228d4b038a 0x10419380d9019e)) (q (w 0x7428683b5008e 0x74667800d006a 0x32a006c01d0bea 0x3bc516806103d6) (w 0x43c00680450086 0x11e4e98286803b 0x3654669835103c1 0x6a43f6821d0056)))) (q (q (q (w 0x3354659853d008e 0x914087804902d2 0x11c0508bae808f 0x304283861b0c2e) (w 0x74c0f88085007a 0x5a400080c900c6 0x74087800d0092 0x13fc02e8144808f)) (q (w 0x1c00a83db1216 0x7bc30d8c3701c6 0x43c006813b0002 0x3340128144802b) (w 0x40c0d080db17da 0x12a024c13b021a 0x141c0b483a9033a 0xac0a583250182))) (q (q (w 0x874024815b020a 0x1840f78007145a 0x11c00a80c10c36 0x4087801d008a) (w 0x7633c8015801a 0x4642ae844b0b5d 0x4c0ba814500da 0x126c5cf81d9004a)) (q (w 0x65c61b8023034e 0x186c030860b020a 0x4ec042801102e6 0x3400a850d000a) (w 0x2b2011c01d0002 0x184077860b025e 0x1400e80230082 0x1600a850d001a))))))) (q (q (q (q (q (q (w 0x8e0298bb30741 0x1aac498829f07a9 0x3654282846500f2 0xe8401e8e15076e) (w 0x10541c7802303fa 0x9c26b81f3038e 0x14340b4813b0002 0x54002804100c2)) (q (w 0x542fa800d003a 0x18407785f4800b 0x5400e80050082 0x160008613001a) (w 0x3604a849103f1 0x7ec12280290aa5 0x3401f8d4b053e 0x64018817102ee))) (q (q (w 0x407880110086 0xd400281f5064e 0x5342818888801b 0x13c0a7401191f6) (w 0xb401980110a1a 0xd400281f50002 0x78c2cd4011801a 0x24f446f8675003e)) (q (w 0x56c12282810cda 0x2f408782431ad2 0x27f430b81b50352 0x7bc010891d16e2) (w 0x3042838a2d0922 0x14000810f0032 0x17d2008c011001a 0xfa006c011001a)))) (q (q (q (w 0x1bc4002401183a6 0x22a00ac00d0276 0x5407885f503de 0x184c002800d0276) (w 0xe400040058002 0x60028017000a 0x16012806f0375 0x3442c389b30be9)) (q (w 0x43c00080810426 0x56076800d8022 0x66006801b02bd 0x69c058800f03a1) (w 0x7f400881050032 0x36000800d002a 0x46026800f014d 0xfc0008197018a))) (q (q (w 0x260068009021e 0x7c40a581af0fd9 0x26000800d0012 0x2006c10f012e) (w 0x660068015820e 0xbd422881d10abd 0x32a00dc1ef035e 0x7610180590216)) (q (w 0x1ad463885e710dd 0x186c0c280670c96 0xc9c00e81cd00a2 0x6bc61a800f0036) (w 0x40778a2d02f2 0x64006800901b2 0x2fc0858bec8037 0x19e400d866a803b))))) (q (q (q (q (w 0x7e2ce84508037 0x28b40d78c35001e 0x4006801b0043 0x2b2400380728037) (w 0x56c18d826b0c36 0x2fb406d801d0662 0x40cf80bf01d2 0x1240e6401d8276)) (q (w 0x5e40f7800700a2 0x407780c1145a 0x179c0174007803a 0x34004801d000e) (w 0x1e33c80190036 0x1c30c80370171 0x69a003c00d0036 0x40cf81eb017e))) (q (q (w 0x333c52781c48013 0x6601e89fd0efe 0x187400c806501a9 0x35e41a1815b048a) (w 0xb34124855f0406 0x1440e8853717da 0x3854005800f0006 0x6bc0688a2d186a)) (q (w 0x1c08f800d0012 0x92406a40198002 0x1440e88537059a 0x2c0078003028a) (w 0x28b40d78c351c2a 0x2400080190276 0x2001c00d000e 0xe00680030042)))) (q (q (q (w 0x57c10180db1791 0x14440da810f0fda 0x400189ad1bfa 0x14dc29d8aee800f) (w 0x3c14d8ad517aa 0x1c07b82970072 0x4fc10e800501c6 0x144408781b50fda)) (q (w 0x75c4d6818b0572 0x1600080031bfa 0x37f4002850b002d 0x77a002c0010006) (w 0x144429a81550026 0xc4d6810f02e6 0x36c07e40078002 0x1fb40918087051a))) (q (q (w 0xc00289ad000e 0x7c70540078002 0x1400381a503ce 0xe0008003135a) (w 0x90c02882030399 0x385400780c70c2a 0x2040d78c350fda 0xfa002c0010006)) (q (w 0xd942fa89b30b0e 0x5cc0d381b9018e 0x4002811f0006 0x31c1018bec800f) (w 0x6bc0078b090fda 0xc003815f03fa 0x47c04b40078002 0x260038001000a)))))) (q (q (q (q (w 0x1644649400b802a 0x193c325899f0cea 0x340338cce801b 0x35e419385f501de) (w 0x11445ea853b0bc2 0x30d410e800f1c2a 0x2400581af145a 0x1854309800701b2)) (q (w 0x4002811f0006 0x1c222803a800f 0x47c00186150c26 0x47c0518001000a) (w 0xc3088001000a 0x3c0f6898a800b 0xc0f282b300ee 0xe0008005135a))) (q (q (w 0x4e4054801303a1 0x5cc0d3849101a2 0x40c180030002 0x47c05140058006) (w 0xc000800503ee 0x47c04b8182800b 0x4002800783ee 0x7dc00040058006)) (q (w 0x124451f40098006 0x400281a7018e 0x47c05181730006 0x40c180010012) (w 0x400180070006 0x5cc00881a6800b 0xc0c180050002 0x184402b80a30002)))) (w 0x80050012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h23 h59 h61 h67 h69 h95 h97 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457737 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4065,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u82 Z1109 82),Z2045,(R u61 Z3184 61)⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1363 u31 31) u59 59),Z2254,Z3632⟩,⟨Z702,Z1516,(R u128 Z2480 128),Z3878⟩,⟨Z818,(R u98 Z1836 98),(R Z2800 u126 126),Z3971⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4085,(R u67 Z175 67),(R u67 Z175 67)⟩,Z1199,Z2102,Z3318⟩,⟨Z531,Z1399,(R u61 Z2284 61),Z3703⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3914⟩,⟨(R u82 Z910 82),(R (R Z1901 u69 69) u97 97),(R Z2908 u119 119),Z4007⟩⟩,⟨⟨⟨Z309,Z4115,Z309,Z309⟩,Z1230,(R u98 Z2154 98),Z3434⟩,⟨Z595,Z1432,Z2332,Z3764⟩,⟨Z780,(R u98 Z1735 98),Z2654,Z3934⟩,⟨(R u67 Z963 67),(R u98 Z1943 98),Z2994,(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z382,(R Z4132 u126 126),Z382,Z382⟩,(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨Z630,Z1481,(R Z2376 u126 126),Z3830⟩,⟨Z796,Z1789,Z2700,Z3952⟩,⟨(R u82 Z1012 82),Z2013,(R u128 Z3114 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4070,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1119 82),Z2053,Z3195⟩,⟨⟨(R Z484 u2 2),Z4159,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1369,Z2258,Z3641⟩,⟨Z706,Z1532,Z2513,Z3897⟩,⟨Z822,(R u98 Z1840 98),Z2878,Z3975⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4097,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1211,(R (R Z2116 u73 73) u97 97),Z3324⟩,⟨(R u67 Z546 67),Z1404,(R u61 Z2296 61),Z3719⟩,⟨(R (R Z749 u31 31) u47 47),(R u128 Z1648 128),(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨Z917,(R u34 Z1906 34),Z2947,(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4120,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1262,(R u98 Z2161 98),Z3458⟩,⟨Z607,Z1440,Z2341,Z3774⟩,⟨Z784,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2665,Z3938⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R Z3013 u126 126),Z4035⟩⟩,⟨⟨⟨Z395,Z4137,Z395,Z395⟩,(R u82 Z1319 82),Z2226,Z3572⟩,⟨Z643,(R (R Z1497 u95 95) u125 125),(R Z2381 u126 126),Z3854⟩,⟨Z806,(R Z1793 u97 97),(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨Z1058,Z2019,(R u63 (R u61 Z3126 61) 63),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4074,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1161,Z2062,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4163,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R Z1388 u95 95),Z2266,Z3670⟩,⟨Z715,(R Z1548 u126 126),(R (R Z2539 u81 81) u97 97),Z3903⟩,⟨Z829,Z1861,(R (R Z2884 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨Z288,Z4104,Z288,Z288⟩,Z1215,(R u34 Z2125 34),Z3333⟩,⟨Z557,Z1423,Z2320,Z3735⟩,⟨(R Z772 u111 111),(R Z1653 u95 95),Z2630,Z3924⟩,⟨(R u67 Z949 67),(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),(R Z4023 u23 23)⟩⟩,⟨⟨⟨Z335,Z4124,Z335,Z335⟩,(R (R Z1282 u73 73) u81 81),Z2174,Z3465⟩,⟨Z614,Z1446,Z2345,Z3791⟩,⟨Z788,Z1763,Z2679,(R Z3943 u23 23)⟩,⟨(R u82 Z997 82),(R (R Z1982 u47 47) u55 55),Z3087,Z4040⟩⟩,⟨⟨⟨Z402,Z4144,Z402,Z402⟩,(R u82 Z1328 82),Z2231,Z3579⟩,⟨Z660,Z1502,(R (R Z2456 u47 47) u64 64),Z3863⟩,⟨Z810,(R u34 Z1802 34),Z2753,(R Z3960 u126 126)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2028,(R u63 (R u61 Z3136 61) 63),Z4057⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4078 u126 126),Z158,Z158⟩,(R (R Z1180 u95 95) u119 119),Z2089,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z518,(R Z4167 u126 126),Z518,Z518⟩,(R (R Z1393 u95 95) u123 123),Z2271,Z3684⟩,⟨Z720,Z1617,(R u34 (R u18 Z2561 18) 34),Z3908⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,(R u128 Z2900 128),Z3985⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4111,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1222,(R u98 Z2145 98),Z3385⟩,⟨Z588,Z1427,(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨(R u67 Z953 67),(R u98 Z1936 98),Z2966,(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4128,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1288,(R (R Z2196 u47 47) u59 59),Z3493⟩,⟨Z618,(R u61 Z1457 61),Z2362,Z3823⟩,⟨Z792,(R u67 Z1779 67),Z2695,Z3947⟩,⟨(R u82 Z1008 82),(R (R Z2008 u111 111) u119 119),(R (R Z3096 u59 59) u64 64),Z4044⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4148,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1334 82),Z2242,Z3617⟩,⟨Z671,Z1512,(R u128 Z2473 128),Z3868⟩,⟨Z814,(R u34 Z1813 34),Z2773,Z3966⟩,⟨(R u18 Z1094 18),Z2041,(R u63 (R u61 Z3140 61) 63),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4067,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u82 Z1113 82),Z2046,(R u61 Z3185 61)⟩,⟨⟨(R u1 Z423 1),Z4156,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1364 u31 31) u59 59),Z2255,Z3635⟩,⟨Z703,Z1527,(R u128 Z2481 128),Z3881⟩,⟨Z819,(R u98 Z1837 98),(R Z2801 u126 126),Z3972⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4091,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1200,(R (R Z2112 u73 73) u97 97),Z3319⟩,⟨(R u67 Z543 67),Z1400,(R u61 Z2286 61),Z3706⟩,⟨Z735,(R Z1632 u64 64),Z2594,Z3915⟩,⟨(R u82 Z912 82),(R (R Z1903 u69 69) u97 97),Z2912,Z4009⟩⟩,⟨⟨⟨Z315,Z4117,Z315,Z315⟩,Z1234,(R u98 Z2157 98),Z3439⟩,⟨Z601,Z1436,Z2333,Z3765⟩,⟨Z781,(R u98 Z1736 98),Z2655,Z3935⟩,⟨Z970,(R u98 Z1944 98),Z2995,(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z383,Z4134,Z383,Z383⟩,(R u18 Z1305 18),(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨Z632,Z1490,(R Z2378 u126 126),Z3831⟩,⟨Z797,(R u67 Z1790 67),Z2732,Z3953⟩,⟨Z1021,Z2014,(R u128 Z3115 128),(R Z4049 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4071,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u82 Z1120 82),Z2055,Z3196⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,Z1370,Z2259,Z3644⟩,⟨Z707,Z1534,Z2525,(R Z3900 u23 23)⟩,⟨Z823,(R u98 Z1841 98),(R (R Z2880 u55 55) u64 64),Z3976⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4099,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1212,Z2117,Z3325⟩,⟨(R u67 Z547 67),Z1413,(R Z2298 u47 47),Z3721⟩,⟨(R (R Z750 u31 31) u47 47),(R u128 Z1650 128),(R (R Z2619 u55 55) u59 59),Z3919⟩,⟨(R (R Z938 u3 3) u23 23),(R u34 Z1910 34),Z2948,(R Z4019 u23 23)⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4121,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1265,(R u98 Z2163 98),Z3460⟩,⟨Z611,Z1441,Z2342,Z3784⟩,⟨Z785,Z1746,Z2670,(R Z3939 u126 126)⟩,⟨(R u18 Z982 18),Z1955,(R Z3017 u126 126),Z4036⟩⟩,⟨⟨⟨Z399,Z4138,Z399,Z399⟩,(R u82 Z1322 82),Z2228,Z3575⟩,⟨Z647,(R (R Z1499 u95 95) u125 125),Z2435,Z3858⟩,⟨Z807,Z1799,(R (R Z2748 u119 119) u125 125),Z3957⟩,⟨Z1064,Z2020,(R u63 (R u61 Z3127 61) 63),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4075,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R Z1176 u95 95),Z2063,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4164 u126 126),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1389 u95 95) u123 123),Z2267,Z3672⟩,⟨Z716,(R Z1551 u126 126),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,(R u128 Z2896 128),(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z289,Z4105,Z289,Z289⟩,Z1216,(R u34 Z2126 34),Z3335⟩,⟨(R u67 Z558 67),Z1424,(R (R Z2323 u111 111) u125 125),Z3756⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3925⟩,⟨Z950,(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),(R Z4024 u23 23)⟩⟩,⟨⟨⟨Z336,Z4125,Z336,Z336⟩,(R (R Z1285 u73 73) u81 81),(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨Z615,Z1447,Z2356,Z3792⟩,⟨Z789,(R Z1769 u3 3),Z2680,Z3944⟩,⟨(R u82 Z998 82),(R (R Z1983 u47 47) u55 55),(R (R Z3092 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨Z403,Z4145,Z403,Z403⟩,(R u82 Z1329 82),Z2233,Z3613⟩,⟨(R (R Z665 u69 69) u73 73),Z1503,(R (R Z2458 u47 47) u64 64),Z3864⟩,⟨Z811,(R u34 Z1803 34),Z2755,(R Z3963 u23 23)⟩,⟨Z1076,Z2031,(R u63 (R u61 Z3137 61) 63),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4079,(R u67 Z172 67),(R u67 Z172 67)⟩,(R (R Z1181 u95 95) u119 119),Z2091,(R u128 (R u127 Z3300 127) 128)⟩,⟨Z519,Z1394,Z2275,Z3686⟩,⟨Z721,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3909⟩,⟨(R u82 Z906 82),Z1886,(R u128 Z2902 128),Z3987⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4112,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1224,(R u98 Z2148 98),Z3388⟩,⟨Z590,Z1428,Z2329,Z3761⟩,⟨Z777,(R u34 Z1720 34),Z2647,Z3930⟩,⟨(R u67 Z960 67),(R u98 Z1937 98),Z2977,(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z346,Z4129,Z346,Z346⟩,(R u18 Z1290 18),Z2211,Z3495⟩,⟨Z619,(R u61 Z1466 61),Z2364,Z3826⟩,⟨Z793,Z1780,Z2696,Z3949⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),(R u128 Z3108 128),Z4045⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4150,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1337,Z2250,Z3618⟩,⟨Z690,Z1513,(R u128 Z2475 128),Z3873⟩,⟨Z815,(R u98 Z1826 98),Z2782,Z3967⟩,⟨(R u82 Z1103 82),Z2042,(R u61 Z3149 61),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4068,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1114 82),Z2047,(R u61 Z3186 61)⟩,⟨⟨(R u1 Z424 1),(R Z4157 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1366 u31 31) u59 59),Z2256,Z3637⟩,⟨Z704,Z1528,(R Z2483 u111 111),Z3895⟩,⟨Z820,(R u98 Z1838 98),(R Z2805 u126 126),Z3973⟩⟩,⟨⟨⟨Z184,Z4093,Z184,Z184⟩,Z1202,(R (R Z2114 u73 73) u97 97),Z3321⟩,⟨Z544,Z1401,(R u61 Z2293 61),Z3716⟩,⟨(R (R Z747 u31 31) u47 47),(R u128 Z1645 128),Z2604,Z3916⟩,⟨(R u82 Z914 82),(R (R Z1904 u69 69) u97 97),(R u61 Z2919 61),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u23 23),Z4118,(R (R Z321 u3 3) u23 23),(R (R Z321 u3 3) u23 23)⟩,Z1235,(R u98 Z2158 98),Z3445⟩,⟨Z605,Z1437,Z2337,Z3769⟩,⟨Z782,(R u98 Z1737 98),Z2656,Z3936⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),Z3001,(R (R Z4033 u23 23) u126 126)⟩⟩,⟨⟨⟨Z391,Z4135,Z391,Z391⟩,(R u18 Z1308 18),Z2223,Z3559⟩,⟨Z633,(R (R Z1495 u95 95) u125 125),(R Z2379 u126 126),Z3847⟩,⟨Z804,(R u67 Z1791 67),Z2736,Z3954⟩,⟨Z1051,Z2016,(R Z3121 u123 123),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4072,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u82 Z1121 82),Z2056,Z3197⟩,⟨⟨Z498,(R Z4161 u126 126),Z498,Z498⟩,Z1375,Z2262,Z3661⟩,⟨Z710,Z1538,(R (R Z2537 u81 81) u97 97),Z3901⟩,⟨Z826,Z1850,(R (R Z2881 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨Z251,(R Z4101 u126 126),Z251,Z251⟩,Z1213,(R u34 Z2119 34),Z3327⟩,⟨(R u67 Z555 67),Z1414,Z2307,Z3722⟩,⟨Z751,(R u128 Z1651 128),(R (R Z2620 u55 55) u59 59),(R Z3922 u23 23)⟩,⟨(R (R Z940 u3 3) u23 23),(R u34 Z1911 34),Z2958,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4122,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1268,Z2166,Z3463⟩,⟨Z612,Z1442,Z2343,Z3787⟩,⟨Z786,Z1751,Z2671,Z3940⟩,⟨(R u18 Z983 18),Z1958,Z3071,Z4038⟩⟩,⟨⟨⟨Z400,Z4139,Z400,Z400⟩,(R u82 Z1323 82),Z2229,Z3577⟩,⟨Z648,Z1500,Z2446,Z3860⟩,⟨Z808,(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),Z3958⟩,⟨(R (R Z1070 u69 69) u81 81),Z2021,(R u63 (R u61 Z3128 61) 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4076,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R (R Z1177 u95 95) u119 119),Z2064,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R (R Z1390 u95 95) u123 123),Z2268,Z3680⟩,⟨Z718,(R Z1552 u126 126),(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,Z2898,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z293,Z4109,Z293,Z293⟩,Z1217,(R u34 Z2128 34),Z3337⟩,⟨(R Z561 u73 73),Z1425,(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3926⟩,⟨(R u67 Z951 67),Z1929,(R (R Z2964 u123 123) u125 125),(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4126,(R u67 Z343 67),(R u67 Z343 67)⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨Z616,Z1453,Z2357,Z3794⟩,⟨Z790,Z1777,Z2681,Z3945⟩,⟨(R u82 Z1000 82),(R (R Z1984 u47 47) u55 55),(R (R Z3093 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨Z404,Z4146,Z404,Z404⟩,(R u82 Z1331 82),Z2235,Z3614⟩,⟨(R (R Z666 u69 69) u73 73),Z1504,(R (R Z2459 u47 47) u64 64),Z3865⟩,⟨Z812,(R u34 Z1810 34),Z2767,Z3964⟩,⟨(R u18 Z1087 18),Z2039,(R u63 (R u61 Z3138 61) 63),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4081,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1182,Z2093,(R u128 (R Z3316 u126 126) 128)⟩,⟨Z522,Z1395,Z2276,Z3688⟩,⟨Z722,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨(R u82 Z907 82),Z1892,(R u128 Z2903 128),Z3997⟩⟩,⟨⟨⟨Z300,(R Z4113 u126 126),Z300,Z300⟩,Z1225,(R u98 Z2151 98),Z3412⟩,⟨Z593,Z1429,Z2330,Z3762⟩,⟨Z778,(R u34 Z1723 34),Z2652,Z3931⟩,⟨Z961,(R u98 Z1938 98),Z2978,(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z353,Z4130,Z353,Z353⟩,(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3496⟩,⟨Z620,Z1478,Z2368,Z3828⟩,⟨Z794,(R u67 Z1781 67),Z2697,Z3950⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),(R u128 Z3109 128),Z4046⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4151 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1341,Z2252,Z3619⟩,⟨Z694,Z1514,(R u128 Z2477 128),Z3874⟩,⟨Z816,(R u98 Z1827 98),Z2783,Z3969⟩,⟨(R u82 Z1107 82),Z2043,(R u61 Z3182 61),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4069,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1115 82),Z2052,(R u61 Z3187 61)⟩,⟨⟨(R u1 Z426 1),Z4158,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1367 u31 31) u59 59),Z2257,Z3639⟩,⟨Z705,Z1529,Z2488,Z3896⟩,⟨Z821,(R u98 Z1839 98),Z2859,Z3974⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,Z1210,(R (R Z2115 u73 73) u97 97),Z3323⟩,⟨Z545,Z1403,(R u61 Z2295 61),Z3718⟩,⟨(R (R Z748 u31 31) u47 47),(R u128 Z1647 128),(R (R Z2615 u55 55) u59 59),(R Z3917 u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1905,Z2946,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u23 23),Z4119,(R (R Z323 u3 3) u23 23),(R (R Z323 u3 3) u23 23)⟩,Z1260,(R u98 Z2160 98),Z3449⟩,⟨Z606,Z1439,Z2339,Z3773⟩,⟨Z783,(R u98 Z1739 98),Z2664,Z3937⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),(R Z3012 u126 126),Z4034⟩⟩,⟨⟨⟨Z392,Z4136,Z392,Z392⟩,(R u82 Z1316 82),Z2224,Z3560⟩,⟨Z634,(R (R Z1496 u95 95) u125 125),(R Z2380 u126 126),Z3848⟩,⟨Z805,(R u67 Z1792 67),Z2745,Z3955⟩,⟨Z1053,Z2017,(R u63 (R u61 Z3125 61) 63),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4073,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1156,Z2061,(R Z3203 u64 64)⟩,⟨⟨Z501,Z4162,Z501,Z501⟩,Z1381,Z2265,Z3665⟩,⟨Z714,Z1540,(R (R Z2538 u81 81) u97 97),Z3902⟩,⟨Z827,Z1852,(R (R Z2883 u55 55) u64 64),Z3978⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,Z1214,(R u34 Z2122 34),Z3328⟩,⟨(R u67 Z556 67),Z1421,Z2309,Z3724⟩,⟨(R Z771 u95 95),(R u128 Z1652 128),Z2624,Z3923⟩,⟨Z948,(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),(R Z4022 u23 23)⟩⟩,⟨⟨⟨Z334,(R Z4123 u126 126),Z334,Z334⟩,Z1274,Z2170,Z3464⟩,⟨Z613,Z1444,Z2344,Z3789⟩,⟨Z787,Z1752,Z2678,Z3941⟩,⟨(R u18 Z985 18),(R (R Z1979 u47 47) u55 55),Z3086,Z4039⟩⟩,⟨⟨⟨Z401,(R Z4140 u126 126),Z401,Z401⟩,(R u82 Z1325 82),Z2230,Z3578⟩,⟨Z654,Z1501,Z2448,Z3861⟩,⟨Z809,(R u34 Z1801 34),(R (R Z2752 u119 119) u125 125),Z3959⟩,⟨(R (R Z1072 u69 69) u81 81),Z2025,(R u63 (R u61 Z3135 61) 63),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4077,(R u67 Z139 67),(R u67 Z139 67)⟩,(R (R Z1179 u95 95) u119 119),Z2068,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z513,(R Z4166 u126 126),Z513,Z513⟩,(R (R Z1392 u95 95) u123 123),Z2269,Z3683⟩,⟨Z719,Z1606,(R u34 (R u18 Z2560 18) 34),Z3907⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,(R u128 Z2899 128),Z3983⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4110,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1218,(R u34 Z2131 34),Z3339⟩,⟨Z565,Z1426,(R (R Z2326 u111 111) u125 125),Z3759⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨Z952,(R u98 Z1932 98),Z2965,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4127,(R u67 Z344 67),(R u67 Z344 67)⟩,(R (R Z1287 u73 73) u81 81),(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨Z617,(R u61 Z1454 61),Z2359,Z3799⟩,⟨Z791,Z1778,Z2682,Z3946⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),(R (R Z3094 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨Z405,Z4147,Z405,Z405⟩,(R u82 Z1332 82),Z2240,Z3616⟩,⟨(R (R Z670 u69 69) u73 73),Z1510,(R (R Z2460 u47 47) u64 64),Z3866⟩,⟨Z813,(R u34 Z1811 34),Z2768,Z3965⟩,⟨(R u18 Z1089 18),Z2040,(R u63 (R u61 Z3139 61) 63),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z4083,(R u67 Z174 67),(R u67 Z174 67)⟩,Z1197,Z2096,Z3317⟩,⟨Z524,Z1398,(R u61 Z2282 61),Z3697⟩,⟨Z723,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨(R u82 Z909 82),(R (R Z1900 u69 69) u97 97),(R u128 Z2905 128),Z4005⟩⟩,⟨⟨⟨Z302,Z4114,Z302,Z302⟩,Z1227,(R u98 Z2152 98),Z3417⟩,⟨Z594,Z1430,Z2331,Z3763⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),Z2653,Z3933⟩,⟨(R u67 Z962 67),(R u98 Z1942 98),Z2990,(R Z4030 u23 23)⟩⟩,⟨⟨⟨Z361,Z4131,Z361,Z361⟩,(R u18 Z1302 18),(R (R Z2219 u111 111) u123 123),Z3500⟩,⟨Z621,Z1479,Z2370,Z3829⟩,⟨Z795,(R u67 Z1782 67),Z2699,Z3951⟩,⟨(R u82 Z1011 82),Z2011,(R u128 Z3110 128),Z4047⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z4152 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1349,Z2253,Z3620⟩,⟨Z698,Z1515,(R u128 Z2478 128),Z3875⟩,⟨Z817,(R u98 Z1828 98),Z2789,Z3970⟩,⟨(R u82 Z1108 82),Z2044,(R u61 Z3183 61),(R Z4064 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
