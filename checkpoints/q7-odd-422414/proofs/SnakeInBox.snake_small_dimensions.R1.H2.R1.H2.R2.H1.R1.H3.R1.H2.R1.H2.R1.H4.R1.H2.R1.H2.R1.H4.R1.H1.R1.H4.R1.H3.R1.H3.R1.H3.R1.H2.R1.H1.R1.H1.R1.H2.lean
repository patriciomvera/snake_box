import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3506547) (lf 141838208024582) (lf 141838208024582)) (lf 123705863954589) (lf 50033081294923) (lf 132506789404841)) (node (node (lf 43433863536647) (lf 113260301500446) (lf 43433863536647) (lf 43433863536647)) (lf 102815948431499) (lf 44535523123217) (lf 203417436569682)) (node (lf 954862087250813074) (lf 3959840787) (lf 14430134471) (lf 3514795)) (node (lf 102814874558603) (lf 33539064438813) (lf 139103322218709) (lf 3162443))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (lf 12081004712) (lf 129207314800843) (lf 129207851638955)) (node (node (lf 113811198697607) (lf 126456051843126) (lf 113811198697607) (lf 113811198697607)) (lf 12684992683) (lf 132505178595473) (lf 138555110105268)) (node (lf 87421443301523) (lf 12148170901) (lf 16711852185) (lf 3293473)) (node (lf 33537319477275) (lf 1499311) (lf 6376087583) (lf 3359067))) (node (node (node (lf 2885902347) (lf 123154966773776) (lf 2885902347) (lf 2885902347)) (lf 127005875298439) (lf 14832738507) (lf 139104396091627)) (node (node (lf 97316510998665) (lf 1785946) (lf 97316510998665) (lf 97316510998665)) (lf 1360112928808026126) (lf 5704933395) (lf 68726792364093)) (node (lf 1253401) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3506479)) (node (lf 18144022454295) (lf 56630151012359) (lf 1859683) (lf 3539297))) (node (node (node (lf 95118293082253) (lf 136349643374616) (lf 95118293082253) (lf 95118293082253)) (lf 12416589993) (lf 12322848423588720590862) (lf 13577380161132188991568)) (node (node (lf 5570256915) (lf 128657491050586) (lf 5570256915) (lf 5570256915)) (lf 132503030849709) (lf 7852499029) (lf 8658067569)) (node (lf 50029725442059) (lf 33539064487979) (lf 51133398294557) (lf 3473723)) (node (lf 720663361889681550) (lf 1035945575462789254) (lf 127558852821158) (lf 3441003)))) (node (node (node (node (lf 9799024774) (lf 3277173) (lf 9799024774) (lf 9799024774)) (lf 88521223381137) (lf 50033081278475) (lf 136905372803241)) (node (node (lf 96216999387275) (lf 126454441230366) (lf 96216999387275) (lf 96216999387275)) (lf 1053944579064430763) (lf 62128917192781) (lf 2007157)) (node (lf 17044108140551) (lf 102816619585683) (lf 118211594469526) (lf 3522833)) (node (lf 120407194820755) (lf 103916399665309) (lf 139103322218653) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540153895) (lf 981897982156300426) (lf 1062978719843958954)) (node (node (lf 7600842271574514024582) (lf 138550679928886) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 15906250925) (lf 132506252353737) (lf 1693423836756607080)) (node (lf 118208171548823) (lf 12685058197) (lf 16711753881) (lf 3260709)) (node (lf 51131384602653) (lf 630857) (lf 1843297) (lf 3490139))) (node (node (node (lf 10403029131) (lf 136349106503696) (lf 10403029131) (lf 10403029131)) (lf 1035927981531652230) (lf 15906513101) (lf 139104127639725)) (node (node (lf 6493974569610265067656) (lf 1966192) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524477583) (lf 6107586579) (lf 14020102025498287898684)) (node (lf 10268893333) (lf 66524279136297) (lf 120410684874907) (lf 3359031)) (node (lf 10551960966121102983190) (lf 12027736550504451858438) (lf 1917155) (lf 3342691))) (node (node (node (lf 774704907479523466) (lf 102265050841116) (lf 774704907479523466) (lf 774704907479523466)) (lf 8560118009301034123400) (lf 114912858267791) (lf 132507057856721)) (node (node (lf 14161191059) (lf 128657893703776) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 16443416787) (lf 8657969249)) (node (lf 32437673615371) (lf 1414163272303001642) (lf 68725987057693) (lf 3244349)) (node (lf 53328528793629) (lf 7047094345) (lf 1908841) (lf 3178861)))) (node (node (node (node (lf 4764852231) (lf 3375481) (lf 4764852231) (lf 4764852231)) (lf 725166411895472272) (lf 12175328513094859710474) (lf 1925227)) (node (node (lf 113809185431687) (lf 138549069316126) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 123709085573325) (lf 8389566549)) (node (lf 47832447000599) (lf 1482805) (lf 15101255881) (lf 3359007)) (node (lf 120409073868947) (lf 139100906021021) (lf 8265136760400524181660) (lf 3293523))) (node (node (node (lf 92919001391241) (lf 83572547584016) (lf 92919001391241) (lf 92919001391241)) (lf 56628540137479) (lf 1679437) (lf 62129722712141)) (node (node (lf 44533509398543) (lf 119859250413626) (lf 44533509398543) (lf 44533509398543)) (lf 8707709976289488486540) (lf 8855446076609906966728) (lf 16712114409)) (node (lf 100615985488019) (lf 31339772796951) (lf 1117015867118911640) (lf 3211559)) (node (lf 121508719730843) (lf 1745097) (lf 12986944728738600452128) (lf 3293533))) (node (node (node (lf 13624270987) (lf 100065759117336) (lf 13624270987) (lf 13624270987)) (lf 7046766631) (lf 15906480269) (lf 132507057627309)) (node (node (lf 7674638256168252850312) (lf 123159127523406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 792729753094504590) (lf 120410819158163) (lf 139104597409980)) (node (lf 10805780617) (lf 101717107974297) (lf 120960977551514) (lf 3506487)) (node (lf 88521357615255) (lf 127008023060679) (lf 57731273252903) (lf 3457383))) (node (node (node (lf 25840603766799) (lf 126454307012636) (lf 25840603766799) (lf 25840603766799)) (lf 58827831877675) (lf 114363102478478) (lf 132506990739664)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 1745045) (lf 3227907)) (node (lf 50031738707979) (lf 12685107379) (lf 123709890977997) (lf 3178821)) (node (lf 18143888220177) (lf 15638012103) (lf 66527500755017) (lf 3285391)))) (node (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (lf 160532187676712) (lf 113813212455051) (lf 1630362445917274154)) (node (node (lf 113810124955787) (lf 113261912113206) (lf 113810124955787) (lf 113810124955787)) (lf 4094042157) (lf 132505178595529) (lf 13724936103172250435636)) (node (lf 30238650327047) (lf 4094107701) (lf 14430052505) (lf 3490079)) (node (lf 8043618172539944263818) (lf 1135011022429913260) (lf 6510338127) (lf 3424599))) (node (node (node (lf 1138699) (lf 102264245534736) (lf 1138699) (lf 1138699)) (lf 100616656707719) (lf 6241787981) (lf 68726792233005)) (node (node (lf 97316511015053) (lf 131953878499386) (lf 97316511015053) (lf 97316511015053)) (lf 25841409253391) (lf 8855446076609906933904) (lf 2072701)) (node (lf 118208171532423) (lf 1396146674501828630) (lf 50033349713947) (lf 3359023)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 15101305041) (lf 3408225))) (node (node (node (lf 7453250302387237781643) (lf 119856968712216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653543) (lf 44535523106831) (lf 1974385)) (node (node (lf 1812127763) (lf 138552290541646) (lf 1812127763) (lf 1812127763)) (lf 62125695688721) (lf 119860996235410) (lf 1139544861982818492)) (node (lf 50029859676187) (lf 136901614297241) (lf 53332555817045) (lf 3309881)) (node (lf 87421577519247) (lf 127007486173319) (lf 1612345298024710182) (lf 3309929))) (node (node (node (lf 43432789794827) (lf 138548935098396) (lf 43432789794827) (lf 43432789794827)) (lf 58827831861259) (lf 53331750412365) (lf 1085497268139327664)) (node (lf 99516339626131) (lf 3557187603) (lf 1540282755446358086) (lf 3350935)) (node (lf 87421711769739) (lf 846779546229620890) (lf 121510733455517) (lf 3293509)) (node (lf 10625473221738958618640) (lf 1908937) (lf 13282196222757367775272) (lf 3539313))))) (node (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (lf 88521357598865) (lf 58829174317131) (lf 136904835915977)) (node (node (lf 43433863667727) (lf 117658348077086) (lf 43433863667727) (lf 43433863667727)) (lf 129205167038635) (lf 62128917192783) (lf 203417436569650)) (node (lf 1237015) (lf 11289668611578937106450) (lf 14430134423) (lf 3547567)) (node (lf 120407060603019) (lf 68723570860077) (lf 123709890928797) (lf 3342667))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 120410416439435) (lf 129758144512202)) (node (node (lf 113811198828687) (lf 128655075131446) (lf 113811198828687) (lf 113811198828687)) (lf 15906218155) (lf 132506252353741) (lf 136355885252788)) (node (lf 100615582834835) (lf 16443154611) (lf 16711950537) (lf 3178789)) (node (lf 51129505521691) (lf 1499295) (lf 6376054863) (lf 3391835))) (node (node (node (lf 5033385995) (lf 126453501706256) (lf 5033385995) (lf 5033385995)) (lf 819750800968704134) (lf 15906480331) (lf 132507057873101)) (node (node (lf 114908697043081) (lf 1835104) (lf 114908697043081) (lf 114908697043081)) (lf 11879702699) (lf 6107619411) (lf 14020102025498824900700)) (node (lf 31338296188951) (lf 1515577) (lf 121510733439179) (lf 3522863)) (node (lf 18144022454287) (lf 56630687883271) (lf 7181492323) (lf 3162467))) (node (node (node (lf 112710479126669) (lf 138548666662936) (lf 112710479126669) (lf 112710479126669)) (lf 11879653513) (lf 12322848423038629232654) (lf 13577380161132188991536)) (node (node (lf 5570453523) (lf 131956025983066) (lf 5570453523) (lf 5570453523)) (lf 97318524493969) (lf 6241820693) (lf 8658067553)) (node (lf 50031738724379) (lf 33539064487963) (lf 68725718605853) (lf 3506491)) (node (lf 1318945) (lf 1646665) (lf 1044962122311188646) (lf 3457387)))) (node (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (lf 123705863938201) (lf 58829174300683) (lf 1080992019110232232)) (node (node (lf 113809185431691) (lf 128653464518686) (lf 113809185431691) (lf 113809185431691)) (lf 1053937981860438154) (lf 53331750395921) (lf 8389599349)) (node (lf 30238650343447) (lf 102266796671155) (lf 15101255893) (lf 3375385)) (node (lf 102815008776331) (lf 139100906021045) (lf 139103053717661) (lf 3490127))) (node (node (node (lf 84122371432583) (lf 3473791) (lf 84122371432583) (lf 84122371432583)) (lf 30239724199943) (lf 1053955576194228362) (lf 129207784521898)) (node (node (lf 1187857) (lf 1523770) (lf 1187857) (lf 1187857)) (lf 12684992653) (lf 123709085524113) (lf 13872528070710125199416)) (node (lf 100615582834823) (lf 16443220149) (lf 1117015867253227720) (lf 3309861)) (node (lf 103914654638235) (lf 696393) (lf 70925010313297) (lf 3539291))) (node (node (node (lf 13624254603) (lf 138548129792016) (lf 13624254603) (lf 13624254603)) (lf 1384489) (lf 14027432077) (lf 130307900154029)) (node (node (lf 7674566190327676371080) (lf 2031736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702671) (lf 12470404365078758055954) (lf 139104664527069)) (node (lf 10268893321) (lf 66524279136281) (lf 120960977617098) (lf 3408183)) (node (lf 10551960966121102983182) (lf 118211393167559) (lf 1892455) (lf 3359079))) (node (node (node (lf 918828891648401546) (lf 1277980) (lf 918828891648401546) (lf 918828891648401546)) (lf 1400875) (lf 113813078204559) (lf 132507057856689)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 14295916693) (lf 3162371)) (node (lf 50029859659787) (lf 1414163272303001626) (lf 105180088500219139439820828) (lf 3309885)) (node (lf 18144022437905) (lf 5436416009) (lf 66528037642343) (lf 3244397)))) (node (node (node (node (lf 2617434119) (lf 3424633) (lf 2617434119) (lf 2617434119)) (lf 1008894837821472912) (lf 12175328519691929477130) (lf 59930564976683)) (node (node (lf 96217938927759) (lf 1425454) (lf 96217938927759) (lf 96217938927759)) (lf 3288703019) (lf 132505178595533) (lf 8389566517)) (node (lf 30238650327059) (lf 3825639475) (lf 16711950551) (lf 3408159)) (node (lf 120409073868939) (lf 139100905971869) (lf 9298167940976408625308) (lf 3342675))) (node (node (node (lf 110511187435657) (lf 85771570872336) (lf 110511187435657) (lf 110511187435657)) (lf 10847144907794660253702) (lf 5436448843) (lf 62129722712109)) (node (node (lf 44533509529617) (lf 123157785346106) (lf 44533509529617) (lf 44533509529617)) (lf 1433647) (lf 8265082710607389065360) (lf 16712114361)) (node (lf 118208171532435) (lf 31339772698647) (lf 1794139) (lf 3309863)) (node (lf 6936696433977169445004) (lf 1745101) (lf 12987084341976450695200) (lf 3342685))) (node (node (node (lf 11476885643) (lf 102264782405656) (lf 11476885643) (lf 11476885643)) (lf 3825606697) (lf 8707854109071898132620) (lf 1080994218401956012)) (node (node (lf 7674638256168252833928) (lf 126457662455886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 120410953375891) (lf 139104597278908)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 990912328639266970) (lf 3522871)) (node (lf 88521357615247) (lf 118210990497927) (lf 1612345848116297798) (lf 3506535))) (node (node (node (lf 43432789811215) (lf 128653330300956) (lf 43432789811215) (lf 43432789811215)) (lf 32438747488267) (lf 114363102445710) (lf 132506990739632)) (node (node (lf 14161436819) (lf 131957099724906) (lf 14161436819) (lf 14161436819)) (lf 32439284441139) (lf 16443482325) (lf 3260675)) (node (lf 85231410240267290920763402) (lf 12685107371) (lf 139103322218715) (lf 3195205)) (node (lf 53328528777241) (lf 13490512009) (lf 66527500754985) (lf 3375473)))) (node (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (lf 1417385) (lf 129207314784459) (lf 1630361895557480490)) (node (node (lf 113811198697611) (lf 117659958689846) (lf 113811198697611) (lf 113811198697611)) (lf 7315267629) (lf 114912858284177) (lf 139104933028053)) (node (lf 47830836371463) (lf 7852204085) (lf 16711868569) (lf 3522847)) (node (lf 8043618171440365453450) (lf 1532087) (lf 6510338079) (lf 3473751))) (node (node (node (lf 1812062219) (lf 1179664) (lf 1812062219) (lf 1812062219)) (lf 127005875314855) (lf 7315529805) (lf 13429734148749316948012)) (node (node (lf 114908697059469) (lf 138550948364346) (lf 114908697059469) (lf 114908697059469)) (lf 1360113478899417126) (lf 1728595) (lf 68727329366109)) (node (lf 118209782210711) (lf 1396146674501730326) (lf 12765570287955625001034) (lf 3408175)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 15101304993) (lf 3440993))) (node (node (node (lf 86321394720907) (lf 123155503644696) (lf 86321394720907) (lf 86321394720907)) (lf 12416524455) (lf 43435743043599) (lf 70926084186217)) (node (node (lf 3422740499) (lf 119861129461846) (lf 3422740499) (lf 3422740499)) (lf 11215841098488869093392) (lf 1744981) (lf 1056863)) (node (lf 32437539397651) (lf 136901614280857) (lf 53332555817037) (lf 3359035)) (node (lf 10671579287) (lf 127008023044231) (lf 128108608643239) (lf 3342697))) (node (node (node (lf 43433863536651) (lf 100066161770526) (lf 43433863536651) (lf 43433863536651)) (lf 10994520702001000833034) (lf 62127843434573) (lf 7852548147)) (node (lf 117108525670547) (lf 32439284424723) (lf 1540282755446358038) (lf 3416479)) (node (lf 120407194837147) (lf 1548349) (lf 139103053766861) (lf 3342661)) (node (lf 10625756950164750401552) (lf 1646729) (lf 13282196226605859799080) (lf 3391859))))) (node (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 58829979623499) (lf 136904835915945)) (node (node (lf 81605370651179753903570950) (lf 119857371365406) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 129204361715851) (lf 53331750412305) (lf 203417436438578)) (node (lf 17044108140563) (lf 100617462112403) (lf 14430036119) (lf 3383707)) (node (lf 120409073885339) (lf 68723570860061) (lf 139103322218701) (lf 3408207))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (lf 30239724216359) (lf 129206509461643) (lf 129758144512170)) (node (node (lf 6420178585566483398790) (lf 131953610063926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12685025453) (lf 123709085556881) (lf 138554908508340)) (node (lf 118207768879251) (lf 12685090997) (lf 15101141145) (lf 3195173)) (node (lf 51129237069837) (lf 1433759) (lf 6376054815) (lf 3440987))) (node (node (node (lf 5033517067) (lf 128652524994576) (lf 5033517067) (lf 5033517067)) (lf 1035923583082487942) (lf 13758980237) (lf 132507057873069)) (node (node (lf 114910844559501) (lf 1884262) (lf 114910844559501) (lf 114910844559501)) (lf 97318524510351) (lf 50033618214931) (lf 14020102025498824900668)) (node (lf 10330428900450345598996) (lf 31339772813337) (lf 121510733439131) (lf 3244337)) (node (lf 18144022421519) (lf 12027664488512367419398) (lf 194620672491619) (lf 3228003))) (node (node (node (lf 112711552868493) (lf 86871887822876) (lf 112711552868493) (lf 112711552868493)) (lf 15637815465) (lf 114912858300615) (lf 13577380161132188794928)) (node (node (lf 10403094675) (lf 136354072559706) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 1745107) (lf 8658034801)) (node (lf 32437673615379) (lf 33539064422427) (lf 68725987057749) (lf 3522875)) (node (lf 18144022470681) (lf 5436416071) (lf 127558852591782) (lf 3506539)))) (node (node (node (node (lf 1543626759) (lf 3342709) (lf 1543626759) (lf 1543626759)) (lf 123705863938193) (lf 58829979607051) (lf 1117020816129196200)) (node (node (lf 87420906365063) (lf 131951999451166) (lf 87420906365063) (lf 87420906365063)) (lf 1053944578930204810) (lf 62128917192777) (lf 8121131093)) (node (lf 47830836387863) (lf 100067639189650) (lf 16711868629) (lf 3522841)) (node (lf 120407194820747) (lf 103916399599773) (lf 139103053652125) (lf 3539279))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 92918464454791) (lf 92918464454791)) (lf 56628540203047) (lf 1053962173263995018) (lf 1941613)) (node (node (lf 26939175854089) (lf 113262180548666) (lf 26939175854089) (lf 26939175854089)) (lf 15906349229) (lf 132505178546321) (lf 1693423836756607032)) (node (lf 118207768879239) (lf 16443154581) (lf 1008923978503880856) (lf 3326245)) (node (lf 121506840682651) (lf 178126521466952) (lf 53332555735073) (lf 3178845))) (node (node (node (lf 10403045515) (lf 85772107743256) (lf 10403045515) (lf 10403045515)) (lf 3288670247) (lf 15906611405) (lf 139104396091597)) (node (node (lf 7674638247921714299016) (lf 2064508) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745452199) (lf 120410953392339) (lf 139104127525053)) (node (lf 10268876937) (lf 11511025036863824265240) (lf 990912328639266970) (lf 3424567)) (node (lf 10551960966121102950414) (lf 127007486189767) (lf 57731273482311) (lf 3408231))) (node (node (node (lf 918828892453707914) (lf 119857237147676) (lf 918828892453707914) (lf 918828892453707914)) (lf 32438747504683) (lf 114363102478534) (lf 132507057660081)) (node (node (lf 14161207443) (lf 136354475212896) (lf 14161207443) (lf 14161207443)) (lf 797232803100295312) (lf 1810645) (lf 3187075)) (node (lf 50031738740763) (lf 1414163272302936090) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 53328528793625) (lf 14027399367) (lf 62129454243913) (lf 3309933)))) (node (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (lf 1008894837687255184) (lf 120410416455883) (lf 1630362445917470794)) (node (node (lf 113810124972175) (lf 102266795671606) (lf 113810124972175) (lf 113810124972175)) (lf 4094009387) (lf 114912858316945) (lf 68727597867093)) (node (lf 47830836371475) (lf 4094074931) (lf 15101255833) (lf 3440927)) (node (lf 6862900449933387776138) (lf 139100905906333) (lf 6510338139) (lf 3359063))) (node (node (node (lf 900812294652502150) (lf 86871082516496) (lf 900812294652502150) (lf 900812294652502150)) (lf 10847144912192706764806) (lf 6241755211) (lf 68726792478797)) (node (node (lf 82209907429036952849072140) (lf 126456320278586) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 26941189349391) (lf 8855378520966094717072) (lf 16712016057)) (node (lf 118209782145171) (lf 30239992635415) (lf 51133398278171) (lf 3326247)) (node (lf 8117288054694580748428) (lf 14228750536) (lf 106390194929471084095471648) (lf 3318163))) (node (node (node (lf 13624369291) (lf 1245208) (lf 13624369291) (lf 13624369291)) (lf 7046832169) (lf 1695823) (lf 1135037413930401964)) (node (node (lf 1204243) (lf 128656685744206) (lf 1204243) (lf 1204243)) (lf 62125695688749) (lf 119861130461395) (lf 139104060407996)) (node (lf 1269787) (lf 101717107875993) (lf 120410617757850) (lf 3211577)) (node (lf 10805829787) (lf 127008023109831) (lf 1612345848116297766) (lf 3178857))) (node (node (node (lf 43433863553039) (lf 131951865233436) (lf 43433863553039) (lf 43433863553039)) (lf 58827831894059) (lf 113813011087502) (lf 132506990543024)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 1761367) (lf 3293443)) (node (lf 85232590957988797898440714) (lf 12685107355) (lf 123709890977949) (lf 3227973)) (node (lf 53328528777233) (lf 1712329) (lf 66528037642281) (lf 3457393)))) (node (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (lf 1482921) (lf 120410282221707) (lf 130307900334283)) (node (node (lf 96217938911367) (lf 119858981978166) (lf 96217938911367) (lf 96217938911367)) (lf 7315365933) (lf 132506252353743) (lf 139104933028021)) (node (lf 47832447049751) (lf 7852236853) (lf 16711950549) (lf 3211553)) (node (lf 8043618172539877081226) (lf 1532079) (lf 6376087639) (lf 3490135))) (node (node (node (lf 2885804043) (lf 113259361976336) (lf 2885804043) (lf 2885804043)) (lf 127005875364007) (lf 7315628109) (lf 13429788191944845393964)) (node (node (lf 114908697059465) (lf 1687630) (lf 114908697059465) (lf 114908697059465)) (lf 1360113478899417102) (lf 5839167571) (lf 68727329366077)) (node (lf 118209782145159) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3440943)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 15101206689) (lf 3490145))) (node (node (node (lf 95117487743115) (lf 126454038577176) (lf 95117487743115) (lf 95117487743115)) (lf 11342766217) (lf 12322848423588720623686) (lf 62129722695729)) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (lf 11216124826914660876304) (lf 6241820755) (lf 25636634718)) (node (lf 50029725442067) (lf 833265998702641304) (lf 68725987057755) (lf 3391803)) (node (lf 10671579279) (lf 963883583378350214) (lf 128108608413863) (lf 3359083))) (node (node (node (lf 25840603750407) (lf 102265185058846) (lf 25840603750407) (lf 25840603750407)) (lf 10994736881380184383498) (lf 53331750412361) (lf 7852417075)) (node (lf 99516339658901) (lf 3959873587) (lf 1540282755446259734) (lf 3449251)) (node (lf 102814874558611) (lf 33539064504349) (lf 121510733389981) (lf 3162439)) (node (lf 88521357631641) (lf 15638012041) (lf 136905372803303) (lf 3424627))))) (node (node (node (node (node (lf 1204363) (lf 3228021) (lf 1204363) (lf 1204363)) (lf 123705863954577) (lf 58829979639883) (lf 136905372803273)) (node (node (lf 87420906365067) (lf 123155906297886) (lf 87420906365067) (lf 87420906365067)) (lf 837765199746654346) (lf 62127843434513) (lf 203416228479026)) (node (lf 47830433718291) (lf 102816485367955) (lf 118211661586583) (lf 3211535)) (node (lf 102815008776339) (lf 11658900734476825231388) (lf 123709890863261) (lf 3440975))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (lf 56628003282983) (lf 129207314768011) (lf 129758144315562)) (node (node (lf 7600842263877932630150) (lf 136351656640566) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11879686285) (lf 132505178579089) (lf 2039929)) (node (lf 87421443301511) (lf 16443187381) (lf 16711950489) (lf 3227941)) (node (lf 51131384569883) (lf 102266796621982) (lf 6375989279) (lf 3473755))) (node (node (node (lf 9597722763) (lf 131951059927056) (lf 9597722763) (lf 9597722763)) (lf 1035927981128999046) (lf 14832771277) (lf 139104127639757)) (node (node (lf 114910844690577) (lf 1917034) (lf 114910844690577) (lf 114910844690577)) (lf 11879702695) (lf 5839151123) (lf 14020102025498824769596)) (node (lf 10330428900450345598984) (lf 66524279136309) (lf 121510733373595) (lf 3277107)) (node (lf 17044242358287) (lf 12027736546106405347334) (lf 1884387) (lf 3309923))) (node (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (lf 15637749897) (lf 114912858300559) (lf 13577380161131920359472)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 132503030849681) (lf 14832804051) (lf 8658034785)) (node (lf 50029859659795) (lf 32439015923739) (lf 68725987057741) (lf 3178813)) (node (lf 18144022470673) (lf 7047028807) (lf 127008761233574) (lf 3539307)))) (node (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (lf 123705863905425) (lf 12175256455500821782538) (lf 1117024664621220008)) (node (node (lf 96216999387271) (lf 136350046027806) (lf 96216999387271) (lf 96216999387271)) (lf 1053944579064422538) (lf 62128917192721) (lf 8121131061)) (node (lf 47830433718279) (lf 102266662445202) (lf 14430150809) (lf 3244315)) (node (lf 120409073901723) (lf 139100906021037) (lf 9298167940976811344076) (lf 3277139))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (lf 56628003266567) (lf 1053962173398212746) (lf 68727060930667)) (node (node (lf 44532435656719) (lf 117660227125306) (lf 44532435656719) (lf 44532435656719)) (lf 15906218125) (lf 132506252353681) (lf 1693423836756508728)) (node (lf 118209782161559) (lf 1499191) (lf 1117010369560772760) (lf 3162407)) (node (lf 121506572230797) (lf 1679561) (lf 12987084341976450695248) (lf 3244381))) (node (node (node (lf 11476787339) (lf 86871619387416) (lf 11476787339) (lf 11476787339)) (lf 3825541159) (lf 14832738445) (lf 139104396091565)) (node (node (lf 7674638256168252850316) (lf 119860592590926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 118211795902611) (lf 139104597410012)) (node (lf 12416393365) (lf 11511308765289616048152) (lf 120960977617050) (lf 3473719)) (node (lf 10551960965571011592206) (lf 113812943986823) (lf 57731273482279) (lf 3424615))) (node (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (lf 58827026571307) (lf 936862535504150670) (lf 132506789224625)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (lf 1080961229026328744) (lf 2007253) (lf 3195139)) (node (lf 50031738707987) (lf 1414162721943142426) (lf 123709890978005) (lf 3547567)) (node (lf 53328528793617) (lf 1646791) (lf 62129454243881) (lf 3342701)))) (node (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (lf 368681) (lf 129206509478091) (lf 1630362445917470762)) (node (node (lf 113811198713999) (lf 1490998) (lf 113811198713999) (lf 113811198713999)) (lf 7315234859) (lf 123709085573321) (lf 68727597867061)) (node (lf 47832446984211) (lf 7852171315) (lf 16711868617) (lf 3473695)) (node (lf 8043618172539944263826) (lf 851282596235411612) (lf 6510338135) (lf 3408215))) (node (node (node (lf 900812294652559497) (lf 100065222246416) (lf 900812294652559497) (lf 900812294652559497)) (lf 127005338443943) (lf 7315497035) (lf 68726792478765)) (node (node (lf 79724190736521) (lf 128655343566906) (lf 79724190736521) (lf 79724190736521)) (lf 26941189316623) (lf 8855446076609906966672) (lf 136905574121656)) (node (lf 100615985488007) (lf 1396146674501828646) (lf 51133398212635) (lf 3309867)) (node (lf 8117414157133615939732) (lf 1630279) (lf 12987084341976450596896) (lf 3375457))) (node (node (node (lf 13624500363) (lf 117657945423896) (lf 13624500363) (lf 13624500363)) (lf 7046897705) (lf 44535523139599) (lf 1135039063399170220)) (node (node (lf 1812111379) (lf 131955220676686) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 117661972979858) (lf 1139544861982818492)) (node (lf 32437673631771) (lf 136901614297257) (lf 1810525) (lf 3277113)) (node (lf 10805829775) (lf 118211393151111) (lf 1612345848116068390) (lf 3211625))) (node (node (node (lf 25840603750411) (lf 136349911810076) (lf 25840603750411) (lf 25840603750411)) (lf 58827026554891) (lf 1712209) (lf 132506722107568)) (node (lf 86321931657363) (lf 3959857203) (lf 47834326425623) (lf 3326211)) (node (lf 87421711769747) (lf 103916399648939) (lf 139103053766869) (lf 3260741)) (node (lf 53328528744465) (lf 15638077641) (lf 13282160193960348811304) (lf 3482023)))) (node (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (lf 1482925) (lf 129206375243915) (lf 130307900137643)) (node (node (lf 113810124955783) (lf 123157516910646) (lf 113810124955783) (lf 113810124955783)) (lf 11879686315) (lf 123709085573265) (lf 139104664330421)) (node (lf 47832446984199) (lf 12685058227) (lf 15101239449) (lf 3277089)) (node (lf 1286173) (lf 1532063) (lf 6376087631) (lf 3539287))) (node (node (node (lf 5033287691) (lf 119856431841296) (lf 5033287691) (lf 5033287691)) (lf 127005338427527) (lf 14027432139) (lf 13429788193594314162220)) (node (node (lf 97317584773263) (lf 1753174) (lf 97317584773263) (lf 97317584773263)) (lf 1360113478899384334) (lf 6107603027) (lf 68727329235005)) (node (lf 7896026202252887867526) (lf 12416639143) (lf 12765570287955624935450) (lf 3457327)) (node (lf 1302559) (lf 47834057990151) (lf 123709823778976) (lf 3514795))) (node (node (node (lf 112709673787531) (lf 131951596797976) (lf 112709673787531) (lf 112709673787531)) (lf 15637749927) (lf 12322848423588720623630) (lf 70926084186193)) (node (node (lf 3422773267) (lf 123159932829786) (lf 3422773267) (lf 3422773267)) (lf 97318524526737) (lf 7852433491) (lf 8658067577)) (node (lf 32437539397643) (lf 1531963) (lf 53332555816989) (lf 3440955)) (node (lf 10671546511) (lf 1035941177416278150) (lf 127558852821190) (lf 3391851))) (node (node (node (lf 43432789794823) (lf 1294366) (lf 43432789794823) (lf 43432789794823)) (lf 129204361732267) (lf 62127843434569) (lf 6644457523)) (node (lf 117108525703317) (lf 3691405331) (lf 12617996332616565440534) (lf 3482023)) (node (lf 120407060603027) (lf 68723570860085) (lf 139103053766813) (lf 3342663)) (node (lf 88521357631633) (lf 1663051) (lf 132506789404873) (lf 3473779))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23de41d82d91125 0x23e6241859908b9 0x11c247dc3f50769 0xfb423848fd88ee) (w 0x23dc33348ff88ea 0x240e03882bc9203 0x1cf2388c8250e21 0x5b40e44905902a)) (q (w 0x242602780a4920f 0x25c485c49508e1 0x204e40a8812921b 0x1eea487c5190769) (w 0x17ac3544911902a 0x245638887b69227 0x245e38288230db9 0x1eda48cc8251021))) (q (q (w 0x2094411491b904a 0x247e36e87b7123b 0x20943ad49218b6e 0x1f4637f87d09247) (w 0x247440849258bb2 0x1d22493c6dd123b 0x10842a549199232 0x24ae12f860e9253)) (q (w 0x11cc47dc43f11f5 0x24be41287f2925b 0x126c1da49319046 0x10641da4933892a) (w 0x24de381871a926b 0x1faa49cc26b0c49 0xeb431e8775101e 0x24ee11682ba8c7b)))) (q (q (q (w 0x20ba49ec82d0db9 0x1c6e38d86dd0e06 0x24fe39f87f70e2d 0x16da4a0c3b708e5) (w 0x72a4a1c48f03ee 0x24b423a494582da 0x24062f58900925b 0x1b124a3c2750579)) (q (w 0x252636f869706fe 0x252e0f6810b0399 0x23324a6c20b1185 0x253e46088c30ae6) (w 0x23ea4a8c6410ce1 0x153c2df895389ca 0x203c3ba49558aa2 0x255e2b583ad0f5e))) (q (q (w 0x23142fe823d0bc1 0x232c4648893112e 0x23341c888aa92b3 0x207c41087b892b7) (w 0x25761aa81528f73 0x1e223dec7bf0f79 0x1efc3c547898fee 0x1d323a0c7410f17)) (q (w 0x60c004495f8dfa 0x1e824b1c17f12c3 0x20843ae47a1904a 0x1dea4b3c71312cb) (w 0x25a639683ad0df2 0x11b24b5c4970769 0x15c44b5496d87aa 0x20a641486dc92d7))))) (q (q (q (q (w 0xed42c284910b7d 0xed24b7c5250a3e 0x22f24b8c5850b02 0x10542a849738846) (w 0x143c48749758af6 0x25e637f873e92ef 0x25ee4618597117d 0x65e0cc8007032d)) (q (w 0x22f40ccc4910769 0x21fc2d288be92fb 0x26060c6800892ff 0x1c043a849838312) (w 0x261e40a8798930b 0x262e27e89898e2a 0x1c523cac8250f29 0x1c0c3fc498d92be))) (q (q (w 0x1fdc41547f98cce 0xafc39fc6dd0e7e 0x26463818742931f 0x261c3c34993857e) (w 0x265e2bd83b4932b 0x207a4ccc2fd0679 0x1c0438c499b9042 0x1d5440d87248e03)) (q (w 0x15bc1da47198432 0x267e3b883ac933b 0x1be610c86f90e59 0x1cb637d87fb0d09) (w 0x108c2a849a18f2e 0x269628384749347 0x269e45e80990011 0xcf41b589650e95)))) (q (q (q (w 0x26ae17e836a9353 0x1e8a4d6c4a912e1 0x26c63cb89af9042 0x11ca4d9c6df1195) (w 0x1b9446549b58796 0x25c425185be936f 0x26e646688c9076a 0x232a38bc7890e2d)) (q (w 0x1d324ddc8c30dce 0x1440524905920a 0xed24dec47308da 0x26fe2df846d0882) (w 0x26fa4e0c98b0399 0x20543c349bf8922 0x2716211854a9387 0x175a4e3c4c31181))) (q (q (w 0x170c44549c98bd6 0x27362be81b49397 0x273e2c683950375 0x274612c825f0ced) (w 0x19d433983f70c19 0x22240ab887093a7 0x1efc4164871916a 0x1c6e38d81cc905b)) (q (w 0x27561fa83f90ced 0x17223fac6ff0fe9 0x189a4ebc0550c4e 0x1f724ecc2a1055a) (w 0x11ca412c811104a 0x9d41b649db87b2 0x20543fe49dd870a 0x10b23afc75f13bf)))))) (q (q (q (q (q (w 0x24bc3ee49e1887e 0x278e3168672925f 0x19dc33984490ca9 0x279e34586c693cb) (w 0xa24f4c26105d9 0x13341da49eb87ae 0x27be40886ae93db 0x24be332892f0c31)) (q (w 0x27c609c81330011 0xcda4f9c47708e5 0xbf413a82c1120a 0x27de40c86ea93eb) (w 0x27e610c80010e46 0x223a4fdc26f04ee 0x20843fd49fd8d16 0x27fe13a82c08ff7))) (q (q (w 0x24fec9fd1121 0xf82375c6ed0dd6 0x4c400446ed87da 0x1a2c3424131826e) (w 0x51c05682c0826f 0x1c1437e870b0e7a 0xd2c19d87490e9a 0x1bb423840ad8222)) (q (w 0x170c30d46ed88ea 0x1c2e410873a8dfb 0x153a39ec2fd0671 0x12641da474d831e) (w 0x7407580089403 0x1c0e38187649407 0x135a3b2c5c10c45 0x8b42ec4a0581da)))) (q (q (q (w 0x248e491881c940f 0x282602980550c55 0x18aa505c42108e9 0x199a506c04f00a2) (w 0x1aba507c48f05b2 0x19043124a118bd6 0x285634486ce9427 0x1a2450bc37b0da5)) (q (w 0x286e32086ce9433 0x152c4cbc577132d 0x287e27786a2943b 0x2852510c22d13e9) (w 0x1b4a511c6810c5a 0x6442a74a258d12 0x28a63fb87e2944f 0xcac3674a2b8ec2))) (q (q (w 0x9d430c4a2d8daa 0x1864515836c945f 0x28c641087de9457 0x13a426b4a338e96) (w 0x49c0908008946b 0x1ff440a87e08243 0xda2093c6810c2a 0x17fc33847fd8e06)) (q (w 0x1c2e38587de946f 0x1b5251cc61b057a 0x1a243564a3b89e6 0x1e0640c8780947b) (w 0x15524b5c56f12d5 0x28c4494a3f8842 0x1b6c5084a4192fe 0x154407889809423))))) (q (q (q (q (w 0xe8c12449818a96 0x125c1e684710146 0x26042b78571076a 0x290e4bf897b004e) (w 0x23042d188bd0842 0x2602522c8bf0b3a 0x27c24b8491133a 0x1084522847508da)) (q (w 0x168c45e897f12f6 0x267645f859d1182 0x15c41da849708d9 0x25fc4bd89810ade) (w 0x167446085a3117a 0x27c23a4a45917e 0x168c45e897f148a 0x19c44644a45917e))) (q (q (w 0x167452188c0948f 0x291445f85a3117a 0x29161a588ca9487 0xe1431686d51199) (w 0x29261b6861906f6 0x231434d89011195 0x170446685df0d9e 0x186c316862f0bd2)) (q (w 0x1fcc3ef86650cce 0x1ce439d87050df6 0x23242b788f70576 0x127c24e8275076a) (w 0x22ac4498477092e 0x9c1cf83a508e6 0x25fc4bd82230db6 0x10541ff899d118e)))) (q (q (q (w 0x22f42ce88c11486 0x177a39dc8bf0b46 0x13442e483b5079a 0x1f7e2118009082a) (w 0xed424b83cd08e5 0x97c3ef854f0ade 0xe8c1d282430492 0x25ec39d8983082a)) (q (w 0x22f4521899d12fe 0x22fc2ce88c10b46 0x170447b8a388e77 0x274413a85df1192) (w 0x92412188ab04be 0x119c23583a3073e 0x28c04f80951482 0x22f44bf873b00de))) (q (q (w 0x267446388bf0b46 0xed239dca4307fe 0x14241e587df8a16 0x105400484d31203) (w 0x21fc2d088c10846 0x168421188c0933b 0x4ec09a887f0012 0x4ec1d1899c8277)) (q (w 0xfbc1ef413b8e76 0x21fa4cec50907bf 0x290e2d38a398746 0x4ee09d8a4b917a) (w 0xed251cc59b1471 0x2936288890109ca 0x4ee51c813b1185 0x23ec52184731179))))))) (q (q (q (q (q (q (w 0x8c013850909ca 0x4ee39d813b003e 0x292c013801f08ea 0x292e31786649473) (w 0x11d240ac8150f9d 0x125c4be4a4f87aa 0x15c42a84a51917a 0x13341e583b514a7)) (q (w 0x1342384a5588da 0x245288a5514af 0x295645e84d3099a 0x11bc52cc3cb0769) (w 0x15544e2804d0ae2 0x29762b883b494b7 0x152a52fc56f0a95 0x298e4808a618ae2))) (q (q (w 0x297c52d8009026a 0x296c52f8a5094b7 0x168446188c114aa 0x22f41d1887f0b36) (w 0x1cec09d8a391486 0x28e61c2886a8277 0x2942521c3a50491 0x115439d8a5b8a16)) (q (w 0x8c013850894cb 0x29a627683b494cf 0x1552535c44707ea 0x230443f8a671306) (w 0x230c2ca859b14db 0x299639d8a6514df 0x11c2537ca6f0e75 0x29841da4a718146)))) (q (q (q (w 0xf2c2d088c114be 0x924538846d10fe 0x29944b68a6f0276 0x9c2374a5f8e76) (w 0x299452f8a6f803e 0x169c2cf8a6c94bf 0x297e39d8a5f117a 0x269a532c3cb08d9)) (q (w 0x1cea4d3c8bd013e 0x168443f4a6d8a16 0x295412488c114e2 0x22f4528896d14de) (w 0x29b452f813b0e76 0x29be28883b494ab 0x1a2c1bd86d31199 0x1d74356836b0d12))) (q (q (w 0x1d2c38286fb1022 0x22ac17e83370e92 0x15c42a88155031e 0x215446583b50696) (w 0x1b6c28a85130a22 0x29b409d88970446 0x167c46085a710fe 0x11d237dc73b14aa)) (q (w 0x134c4d388bd004e 0x23042cd887f0b32 0x297c37d88c30b2a 0x111c52c47498e76) (w 0x1d244c0847108ea 0x21fc26984cd134e 0x16642cd88c1117a 0x297c37d88c30b2a))))) (q (q (q (q (w 0x10543ef46fb8e76 0x168446188c10e93 0x9241d2887f0b36 0x4ec39d83d50796) (w 0x153a3aec0270df6 0x10741da4a558b76 0x295426984cd0012 0x7841d2824907a2)) (q (w 0x153a52cc0271306 0x290c1e883b50ade 0x296428389f1083a 0x21fc46188c11306) (w 0x22f42d385990b3e 0x1bec09d873b0eba 0x11ac1ef4507804e 0x11042a743df804e))) (q (q (w 0xf4428583b50ebb 0x23040c484d307be 0x16642cf887f1186 0x14445e80090b4e) (w 0x1cec013850708d6 0x1d2445e43df8df6 0x21fc2cd85a71186 0x1cec26985090266)) (q (w 0x177a283c3df0df6 0xed420b87498b92 0x90c284825f099e 0x22f443f80a313e2) (w 0x141c460859f0b42 0x14400483df0276 0x230a051c73b0df6 0x1cec2ca8a598a22)))) (q (q (q (w 0x21fc2cd88c294bf 0x134c28481330a22 0x1cec0518a5f1182 0x1bec028800907be) (w 0x28c16782488147 0x296c23940a38276 0x167c2ca88bd1186 0xf7c39d85071182)) (q (w 0x11ca124c0090146 0x166452c42cf87ea 0x92416788bd0a0f 0x92605183df0e76) (w 0x230a283c5070e75 0x108c24b88c10b2a 0x1bec28388bd08e6 0x28e12480a307be))) (q (q (w 0x16542cc89731181 0x97c1d282428a0f 0x21fc52185c90bbe 0x109421188c10b42) (w 0x1bec12483df0276 0x230420e87de92e7 0x230c051873b0b3e 0x28e37d82490a0e)) (q (w 0x28e05189731179 0x1bec39d895314cd 0x7c1ef84730146 0x1d44fa42498146) (w 0x20ec4558893118e 0xe7c1d2834b0836 0x21541da88cb040e 0x1454288851303c2)))))) (q (q (q (q (q (w 0x88c53384cd0a92 0x1bec09d88970e76 0x21fc0518023003e 0x23042cc88c30b4e) (w 0x28e12488bd0b3e 0x1abc50885e9148d 0x24ba09dc7051022 0xe5c36a88cd0c5e)) (q (w 0x86c10e88f70ca6 0x125c24e80371192 0x1b6c239802908ee 0x231c44982750146) (w 0x1f7452442499156 0x99430643df8eb6 0x232437dc6710cea 0x1f8c30c862d0c5e))) (q (q (w 0xe141b687610dfe 0x16fc0ea897e8e77 0x13bc1da475b9202 0x1d6c4bd83cb0fbb) (w 0xfec1da47df88ca 0x260c014890189de 0x1b4c3ef850912fe 0x1bfc3b0836d06f6)) (q (w 0x10b43f185490a8e 0x18b422186190856 0x1540aa83ff0146 0x260c4bf492f918e) (w 0x10b44808a4d0052 0x240602a80a30856 0x16740788509117d 0x1b3a4b9c8c10336)))) (q (q (q (w 0x10542a3897b1202 0x142445f85a3117a 0x240602a89730a92 0x15242a387df0d9d) (w 0x1f7e02a842b085a 0x25ce46181d50b7d 0x105446081970b2a 0x284621f844113eb)) (q (w 0x17a415286791191 0x1aa41cb88c51226 0xcac1ed88cb1022 0x260c28987050d12) (w 0x22fc1ef86cf0daa 0x16642d1887f1186 0x284445e842f0b4e 0x24043ef8441087e))) (q (q (w 0xffc36d88c7125e 0x21ac455805502aa 0x22f42cf88c08fbf 0x29ba480c4170836) (w 0x230c45f892f8a16 0x284645e85990b46 0x22fc521ca4d1185 0x1084460859d0b2a)) (q (w 0x290a508c9011422 0xe9443f897f0b36 0x290e50880550856 0x291e20a83a5032d) (w 0x169c524c3a510fd 0x224c5218a47117a 0x284446387df04ea 0x25cc43f47df9156))))) (q (q (q (q (w 0x110445e85a70b32 0x110421f89f5087e 0x1d6e24e875a92e7 0xf5c2cd898310fd) (w 0x1d6c4bd88c30a12 0x1f8c30c862f1192 0x9d41b687610dfe 0x290c2a485471126)) (q (w 0xe144b9842b085a 0xffc43587df119a 0x2844463805502aa 0xf5c28446ff9156) (w 0x5ec4b1897f0eb7 0x8042df47df8a92 0x230c4fac87f12e7 0x16542d08441087e))) (q (q (w 0x22f2521c8c1085a 0x5ec3ef887f0b4e 0x1f7e50880551486 0x10bc2d3818f10fd) (w 0x22521c055117a 0x63c0c8897f0eb6 0x21fa0c8c0550a92 0x64446085a1073e)) (q (w 0x28443ef86ff1486 0x28842f388c48323 0xd2c48088c70b92 0x144428088cb076a) (w 0x225c26680750a26 0x215452a88ab1126 0xe7c1d283a31076 0x22fc0f08207040a)))) (q (q (q (w 0x168c43f88c31182 0x28c2d385990b3e 0xfec4f546ff8322 0x133426983b50012) (w 0x153a3efc4150846 0xfbc480c3b509da 0x64405187df0a12 0x1f7e37f88bd082a)) (q (w 0x2b419d89050575 0xed2056c1110696 0x134400449058a46 0xffc2328a510492) (w 0x10842dd854f0846 0xe941008207040a 0x10544bd81e1073e 0x1f7c4bf86ff117a))) (q (q (w 0xfbc1da42498322 0x92423984e513d7 0x25fc0f085bb0a9e 0x64420a87df12f6) (w 0x28f2124c6ff117a 0x233438286cf1022 0x232c39d83df0696 0x231c28983d504ea)) (q (w 0x110c20b816308e6 0x21ac42a8441087e 0x29344558893112e 0xe941d18201040a) (w 0x21fc28881e1073e 0x16542d088bf1186 0x22f412488c10b3a 0xffc36d81910dfe)))))))) (q (q (q (q (q (q (q (w 0xecc0eb89be8323 0x168443f846b075e 0x167445f8a4d0322 0x8b405642499182) (w 0x22ac44b88c504ea 0xe7c1d181f10bca 0x149429188551196 0x290404a883b07f2)) (q (w 0xed449788bf12fe 0x28c2ba856f10d6 0x231c20a819108d6 0x25fa056c2490842) (w 0x2b42df892f03ae 0x6442338249082a 0x21fc26989a6815b 0x9262ca859b1182))) (q (q (w 0x2b44bd88c30a12 0x2b60c8845508d6 0x150c47d81d70b7d 0x21fc0c8850909ca) (w 0x23042cc88c30b4e 0x22f42d188bf0b3e 0x1d7449743df815a 0x844c1800909a6)) (q (w 0x21fc0c8805107be 0x23042cc88c30b4e 0x22f42d188bf0b3e 0x18ac46340ad815a) (w 0xa1c46285c71442 0x86c2f280750696 0xdc1338893112e 0xa445583a50746)))) (q (q (q (w 0x7840c68983031e 0x12942d3883b10fe 0x2b405185bd14a2 0x1542051c855075e) (w 0x169c43f80ad03aa 0x28c23785bf117a 0x22aa051c8cb015a 0x11b445e418f84ea)) (q (w 0x16fc0eb887f0b4e 0x2b428a85130146 0x15420c8c4cd125e 0x169c43f80ad03ba) (w 0x1454051819114a2 0x28e266892f0a26 0x14220c8c627118d 0x13444d340a38146))) (q (q (w 0x22f4236847514a2 0x25fc2d1854b07bf 0x28e05680a3117e 0x22f443f89a708e9) (w 0x14242cc859b09a6 0x2b4051897b1186 0x11ae528846c8147 0x230c23a89a7099e)) (q (w 0x2b42ce88bf0b2a 0x168443f859f117a 0x22fc28480a31182 0x28e05188c10b3a) (w 0x14241fa84e70769 0x22f423680a3088e 0x15c44974543815a 0x167c46188c10b77))))) (q (q (q (q (w 0x150e05185430b32 0x22f4460856f08d5 0x22fc4bd85a30b3a 0x28e05680a30a86) (w 0x244bf80f114c5 0x11c4010804d1306 0x11ae46080a3015a 0x230428080ad0a95)) (q (w 0x168c45f85438146 0x297237fc46b117a 0xf4c37f87058ade 0x168c43f88bf1306) (w 0x28c23588bd0b4e 0xe8c44b446b9182 0x15bc2b889ea8dff 0x11ac2a888c10146))) (q (q (w 0x11c2235c0ad1182 0x22f405685bf03ae 0x11ac2d0887f0b3e 0x170431288c68e77) (w 0xb042ec826b04ea 0xd2c09d87390f96 0x144c22688551196 0x1bc116892f0a2a)) (q (w 0xe8c23888ab112e 0x28c1db86db073e 0x168443f8a711126 0x167c45e896d118a) (w 0x2b4235859d117e 0x11ae52d813b8e76 0x230439cc4e50a95 0x294423588bf0b3a)))) (q (q (q (w 0x150a235c13b015a 0x11ac2d188bf0b3e 0x154209dc13b14d6 0x9242aa446b94d6) (w 0xf5c4c1846b08e2 0x2304056859b10fe 0x230c2cc88bd0b2a 0x28e09d897b0146)) (q (w 0x27c428380991349 0x166445e859b10fe 0x6342aa80a31186 0x166c43f89f10a0e) (w 0x231a056c0a31186 0x926462813b8b86 0x11ba235c5bb0159 0x142c497897d082a))) (q (q (w 0x3ac00480250a22 0x169c2a788bd1406 0x2b405189f110fe 0x11ac2a740ad88d6) (w 0x141c02a854a8a0f 0x1852056c46b015a 0x140c051446b9446 0x139c26c40ad815a)) (q (w 0x24bc20c846e8a07 0x165446188bd0a0a 0x4cc2cf89a713e2 0x2b446085a110fe) (w 0xe9444945078146 0x230c52d85068a87 0x2b4460859f0b2a 0x141e2138554815b)))))) (q (q (q (q (q (w 0x28c05681db12fd 0xfbc0ef847283b7 0xed4528897f0146 0x168c45e84150ade) (w 0x23040ed854f12f6 0x76e05688bf0b3a 0x25ec23984e514a1 0x3b409f8025134e)) (q (w 0x108c098812103b6 0x167446085a3117a 0x28c056897f117e 0x152c01283de81db) (w 0x167407688c11302 0x25ec4bf88bf0b46 0x28a090c0a3015a 0x2304090856f140a))) (q (q (w 0x2b445f897b0b3a 0x764012846e8263 0x4c42aa40259306 0x4842b78a51004a) (w 0x22f44bf897b0146 0x22fc2ce88c10b46 0x662012c0ed015a 0x25e415e40a3892e)) (q (w 0x3b624e846c815b 0x1dc2090c7f90e85 0x4c61d6800113ee 0x66617982fb13f1) (w 0x8620ecc4a90769 0xfd42df41db92d2 0xf7e27786ce83bf 0xf7224bc6e31199)))) (q (q (q (w 0x123c2db473b87de 0x78402a84748e87 0x106c2a847718132 0x108423647cb8af6) (w 0x1fe62b986d28fbf 0x15524b4c3ef0a11 0x4340e4475d8eba 0x2084389497b8b4a)) (q (w 0x1b7448e86ac92fb 0x16ca4bfc68b123b 0x26bc4134981923e 0x269e36e853b134b) (w 0x26fe2ca86e30aba 0x27de20084090261 0x10aa501c2ad0d9d 0x28162a7854b00aa))) (q (q (w 0x284619c898d0399 0x1a1a510c44d0ca9 0x1aa2511c61b06ce 0x185251ec5e90d12) (w 0xfcc01a4a418c5e 0x17f433b43f38036 0x1e8e4be87a29487 0x25f6292851f0769)) (q (w 0x762482c51d1209 0xaa451041d98946 0x1e9a510c6770ce2 0x186c29d87e30fee) (w 0x24542db47a7880e 0x1fde0ab81c88fc7 0x291e4bd810d1315 0x26f252ac3d50a11))))) (q (q (q (q (w 0x295a4dec473003e 0x1db43c14a5780aa 0x296600084110dee 0x105c52dc6470c45) (w 0x17b4246866094bb 0x26164c2879c94bf 0x263419c4a638672 0x1e6448885b2931b)) (q (w 0x13ec4c481cc8f33 0x1f8e3f181c89223 0x722533c4830cc1 0x29b608e898b9316) (w 0x29be11d86010bc1 0x912539c47d0b6d 0x20b43ce4a7584b2 0x29de27e882d8dba))) (q (q (w 0x260253cc8270db9 0x20844134a7b8aba 0x1b0c40fc6dd103e 0x1dee3bd83ac9043) (w 0x16ba413c81d0d89 0x1e72411c8231236 0x47453b479d8f7e 0x29de381882e9237)) (q (w 0x1d4a53ec6dd06de 0xce441787538ede 0x4441a58a7f8dba 0x2a0e10780a49503) (w 0x2a161db847708d9 0x2a1e238802108d9 0x16fa544c38506d5 0x1d4c19e4a8b83c6)))) (q (q (q (w 0x11b454383e0951b 0x249e4938912951f 0x1b72548c11d0391 0x17ac2e949319262) (w 0x1eec4c384fa9527 0x181411d85e08f77 0x1dd63ba83ac952b 0x177c2f0802707b9)) (q (w 0x2a661ec85e6952f 0x24ae2ef892b0bcd 0x2a3a54dc16d06dd 0xed40518a9d882e) (w 0x298620d8a60953f 0x14fa550c25f0c15 0x4bc2984aa382da 0x1de41d64aa58a12))) (q (q (w 0x18f614d863c8ef3 0x174c2ec82510bf5 0x208e41186dc954f 0x15523d4c7bf0f51) (w 0x29dc36e47bf8326 0x2aa608e833894ef 0x189431180570851 0x29de53b836a9557)) (q (w 0x188a3e7c9c30f9d 0x269429e49c387fe 0x13b42df49a58dba 0x15be2b78928955b) (w 0xa1a557c3bd11f1 0xdde1bb8ab18542 0x72a559c5fd0ce1 0x1b944894ab580e6))))))) (q (q (q (q (q (q (w 0x252e2cd894a9227 0x241a033c067139d 0x1ba44a149078b42 0x1d0e37487429287) (w 0x291a4e7c59514f5 0x166c3f14a478b36 0x1bd637a80008fc7 0x237bc6f70001)) (q (w 0x1bc400046ef8dde 0x637980008de3 0x862379c7230431 0x1c9c10c47238e4a) (w 0x1c9e39482188e4b 0xeb210cc72b0431 0x1ddc1d647298ee6 0x1cae41786dc875b))) (q (q (w 0x1c2236ec82b0db9 0x1dbc38647098ede 0x1dbe40c87c28e1b 0x1cba3b9c8190ef9) (w 0x206c377472f9032 0x1c8e40d87228ddf 0x1f12394c81b0e51 0x203c4034777901e)) (q (w 0x1bc640786f08efb 0x1dd2392c80f0e49 0x1fc40004775901e 0x1c9e3f887268003) (w 0x1c821d6c7f10759 0x1ed43c847218f6a 0x1ec63da87b08f23 0x1de237ac7b50de9)))) (q (q (q (w 0x1db439a47798f6a 0x1bde3b686f68e6b 0x275a3b6c5a51521 0x1b8c4e747b580a6) (w 0x1f160f68a468f87 0x11b23f8c5a51235 0x183433b4807876e 0x203e32a82a90436)) (q (w 0x91240cc1631511 0x113433a481b8032 0x17c42f981da9057 0x20be498866483b7) (w 0x1db248dc99508c5 0x193437d49cf82b2 0x118c38b81ca93af 0x291e028842c8e2f))) (q (q (w 0x195253dc47308da 0x195633886770552 0x1b4c544c2ad0ca5 0x46c08a86f69523) (w 0xee40984ab7839a 0x1bdc3e44ab9877e 0x2af610685be9577 0xa2a55fc587094a)) (q (w 0x40c0f04ac1809e 0x2b160ac897a9587 0x20ba563c5fd1441 0xa94176482f8c5e) (w 0x19c433a86d50c02 0x12ec2a74ac98c9a 0x722566c1551597 0x27da567c93d0e02))))) (q (q (q (q (w 0x207c3634ad18992 0x14f44d884fa95a7 0x11ca56ac4c3021a 0x2b5e028800307c2) (w 0x2b6e5478ad9885a 0x1b1c40c867d0a79 0x2b7e33e86c695bb 0x195a570c4e90da5)) (q (w 0x188c3158ae38546 0x2b9e08884fa95cb 0x27da531c2fd14c5 0x1f624fbc3bf0772) (w 0x19045554ae98ef2 0x18ec3bc87ec95d7 0x2aec2e24779853a 0x1854514879a9577))) (q (q (w 0x101c1de85c309f2 0x20945204aed8986 0x209634585c31226 0x22577c06f1281) (w 0x2bc62a48a57150e 0x1982579c1eb12f5 0xc941104af59262 0x2a4654886ce95ef)) (q (w 0x5542a74af98d36 0x2bf60aa855095f7 0x2b9257fc69b0d9d 0x58c56e4b018842) (w 0xcac36a4add8ac6 0x2c1619586a29607 0x1422583c9df0f49 0x13642844b098042)))) (q (q (q (w 0x2c362f486709617 0x2c3e3678b050da9 0x269a588c4410c45 0x120c41149a7880e) (w 0x2c4e12b85f69047 0x1dfa58ac5c30c29 0x16341da4b178dee 0x2c6e36a8b198b16)) (q (w 0x1fba58ec5c10d0d 0x13b41ef47ef8df2 0xbac174822087bf 0x2c861ef8b0e963f) (w 0x177a591c62f0d85 0x1bda592c3d10bfe 0x17043414b2780fe 0x2cae2e286829653))) (q (q (w 0x2cb61f883ed0ce1 0xfde33a83f70ce5 0x2c3a1e8c3d10bc9 0x1ab2597c6cf09d2) (w 0x2c3a589c6a91626 0xe4c1104b318c82 0x1dd43d7856c9667 0x2cd63e385c48f5f)) (q (w 0x2cde321841b0c45 0x152c2a884d312c1 0x2ce622280ca92c3 0x18f259dc4d30011) (w 0x17ac3308667087a 0x10f421a86148c7b 0x2cfe37c87da967b 0x1542591c68b1645)))))) (q (q (q (q (q (w 0x136c5874b41884e 0x2d1601882689687 0x2d1e2f383f10bc1 0x16ca5a4c3750da9) (w 0x2c342e947bb8f76 0xfd41fc89509697 0x4b40928008969b 0x154407884d6969f)) (q (w 0x15c420d8a6116a3 0x7642df4b538766 0x2d5e316867896ab 0x2d525acc3bd09f1) (w 0x17a45ab4b5b8a16 0xebc2ff865496af 0x2d7e1ff855096bb 0x15425b0c64d161d))) (q (q (w 0x135c00380f10856 0x15e41da4b63940a 0x11345714b658afa 0x16d2571c6230c56) (w 0x2ba42fc491f923e 0x16d43dc86c896cf 0x90a3dcc569070a 0x19343674b69804e)) (q (w 0x12ec1ff846a96d7 0x177a235c54f0aa2 0x19c25b4c5e116d2 0x152a5b6c643094e) (w 0x45427f4b6f8976 0x190c3114b71898e 0x2dd630383b496e7 0x2dde28b850d0769)))) (q (q (q (w 0x18ac3258053050d 0x180c2ef4b798c46 0x2df62b285ae96f7 0x2dfe2ef83ef152d) (w 0x2e0629485210769 0x152a5c1c6430ce1 0x276436a4b5196a2 0x191c1da49d98c92)) (q (w 0x2e1e0bf854e970b 0x2e2634e83530d6d 0x296a399c6f50e65 0xe2c3694a5b8836) (w 0x2d225c6c69d1717 0x18a25c7c7cb0c8e 0x277c34046298b8e 0x17a42eb4b919052))) (q (q (w 0x2e561ca86d49727 0x171c3114b978c92 0xe541104b998882 0x12fc5684b9b8726) (w 0x2e765cd86d295a3 0x2e0a5acc4c316b1 0x20b45ac4b8383b2 0x2e7e1748678905b)) (q (w 0x152a5d0c10b0391 0x1f925d1c44d0886 0x111c1da4ba58f7a 0x2ea603080c8974f) (w 0x201a5d5c64f0da1 0xe1456e480787fe 0x13e4403853a95bb 0x2d423d0c7950f42))))) (q (q (q (q (w 0x201e5808ae30766 0xed25d6c4e516a1 0xf542ef4baf8c86 0x11b41f78a8e9763) (w 0x2ed627289289767 0xa1a5dbc41516a1 0x170c2e94bb98546 0x225dec3b71777)) (q (w 0x2f060488bbf8116 0x10464cf87810821 0x1a0434383170d31 0x13cc2748928862f) (w 0x2be657c83b48f03 0x2be45e1c3b3176d 0x2bfc1da4bc5932e 0x10844034aff932e))) (q (q (w 0x2f1e5b28550900f 0x2f2634982f50d05 0x13ec27c8015078d 0x2f2e3238b0e878f) (w 0x13c2384bcd876a 0x2ed62768bb4979f 0x2dca5e8c3cd08d9 0x3c45784b73882e)) (q (w 0x2bc621089290aa2 0x17525e9c3b10b21 0x732114c5f30452 0x130c3d04bd5823a) (w 0x2f5e1ff84708f43 0x90a5ecc3b70ba5 0x11045344bdb803e 0x2f7e212847097bb)))) (q (q (q (w 0x19c2485c4171215 0x17f44b68be18886 0x105c2364be38926 0x28062498a0097cb) (w 0x2a72532c49914c9 0xf7c1da4a9d875e 0x2fa63208b4d17cf 0x11ca5f5c2610ced)) (q (w 0x291e1ea896d148e 0x2fb61d783b30a55 0x203a5f7c3f90a55 0x2f8432a480f8886) (w 0x203e40786fa97c3 0x1a1a181c7470605 0x17a432a474785e2 0xedc20a85d317e3))) (q (q (w 0x27ca5f9c47308e2 0xf6423a49f3876e 0x2fde13c861a97eb 0x13625fcc2411531) (w 0x3ac52a4bfb89ca 0xfe44954bfd81e2 0x1e744004bff8bbe 0x2d861d98b609803)) (q (w 0xe9a5bdc3cd16f5 0x9641214c038682 0x301e22483b4980b 0x1b4c36784491511) (w 0x30261d986529513 0x13ea605c3cf08e5 0x5dc0f04c0d8986 0x304626184f8981f))))))))) (q (q (q (q (q (q (q (q (w 0x2442609c5eb0ccd 0xbb2488c10d0986 0x15c45db4c1584b2 0x144c2b88b50976f) (w 0x25c45e64c17920a 0xfbc5a68a7a979b 0x13bc35b4c19875e 0x307653586ce9837)) (q (w 0x307e2df852312e1 0xdb2610c6b10d9d 0x11343384c238e06 0x30843384c25876a) (w 0x13945024c218c9a 0x12444824c27876a 0x202e37a880a9853 0x1a92615c2a90da1))) (q (q (w 0x9943074c2d89de 0x1114035460f87f2 0x30be0b1853c80d7 0x24b2618c3850d91) (w 0x30ce3ad83d709ca 0x1bda61ac68b114d 0x1bd261bc16502d2 0xed261cc16702d6)) (q (w 0x243261dc5870b06 0xb246024c3d882e 0x17f43a44c05803e 0x30fe22486268e93) (w 0x2962620c31f0da5 0x3c42a54c43807e 0x4344e04c458aa2 0x14745c189049383)))) (q (q (q (w 0x311e11b85e09707 0x246e1de891b16b1 0x26c62a089b109f1 0x312631284430851) (w 0xfca625c49f0b7d 0xfce06580cf04c6 0x3960dc80e50379 0x313615282a90da9)) (q (w 0x19d2627c25f048d 0x1e546064c51854a 0x72a3cac5b10f6e 0xed2629c1590b42) (w 0x315e4ba8c55879a 0x219262cc5c90bcd 0x2442374c5b83ea 0x1f445a54c5d87ae))) (q (q (w 0xf5c04884729697 0x31864cb854e98bf 0x318e09a813d0011 0x11d4535804d0a99) (w 0x1a2632c42308da 0xbf43414069854e 0xa9412382d098cf 0x274a123c3970436)) (q (w 0x1a02634c21b05c2 0x264415e4a15942a 0x48609082be98d7 0x2e9a636c43f0965) (w 0x2e9e2aa855109ce 0x11ca4f0c9e108e5 0x18dc362495392a6 0x31c614a89f898df))))) (q (q (q (q (w 0x90a480c75d1201 0x31ce2ef85e704be 0x1d6a63ac2fd066d 0x12844204c7789ca) (w 0x2b0e0378ac298f3 0x240626989691201 0x188a63dc44d0cad 0x18625dcc62b1772)) (q (w 0xfe42f2470b8e16 0x31fe1ea85e698fb 0x11d423883ed174d 0x320e1ea8c729903) (w 0x1422642c4bb0d0d 0x89c4fc4c8797f6 0x11342c84c89845e 0x1362645c6d30da2))) (q (q (w 0x32363ad8c77000a 0x1a123afc75f0d09 0x18b43134c8f85fa 0x264415d4c9187fe) (w 0x293c4a98a549927 0x1404496495387aa 0x6244804c9589ca 0x7c01085e69203)) (q (w 0x5ec2bf8550992f 0x154427384d69933 0x4fa3dfc7bf09cf 0x155209fc003000e) (w 0xfc423944e789ce 0x31821f8c4990caa 0x19561d8857715c2 0xda2570c5fd0bc1)))) (q (q (q (w 0x16fa64dc2f306fe 0x2f742df4c9d8b0e 0x2ebe4ea8bae993f 0x328637787310469) (w 0xf8209fc3a3027d 0x181c33843e187de 0x1894221862a9947 0x1d40418834994b)) (q (w 0x2204038883c994f 0x20c38d483d994e 0x32a608e84fa994f 0x230c43f81ef1075) (w 0x294e20d8a529957 0x1892656c5690b65 0x4745084caf8c8a 0x32c6241845e9423))) (q (q (w 0x235c47883bd08c5 0x32ce24188bc91af 0x1ba45334cb58cc2 0x1ff63fe872a94cf) (w 0x32de45e808310fd 0x9ec65cc6f50e6d 0x32ee3de880084f7 0x1a8a281c5450a05)) (q (w 0x151636a86d109e6 0x61e0c3818b0011 0xf7265ec3d90051 0xef445f4b47968e) (w 0xedc2f34cbf918a 0x28ee51d86a29983 0x9fc661c6490c49 0x1a8651d86a0998b)))))) (q (q (q (q (q (w 0x1782306c3f90c19 0x19043394a3b8b92 0x3326203845c998f 0x3032665c021190d) (w 0x170c45047998f32 0x1b4c2268652999b 0x12ac1da4ccf8da2 0x265c2c844ab894a)) (q (w 0x13cc58c844712e2 0x1adc1fc8aa089e7 0xebc25c4591985a 0xecc25944b7896e) (w 0x2a8624185b48973 0x882668c5eb0cc5 0x265422e4cd385d6 0x7645ae4cd589f2))) (q (q (w 0x2c0c50d4b5d8762 0x13cc36a4b038c82 0x17f433944f38da2 0x336602a819499af) (w 0x336e34e838b0da1 0x2faa66ec9df0d0d 0x19043684beb8c12 0x338634e86ce99bf)) (q (w 0xed2671c4070a7d 0x6142a74ce5895a 0x1f3e3e785d299cf 0x2bd6370862f15e9) (w 0x2212674c2750c2d 0x18142f04ceb8aba 0x33be3a082be99db 0x672678c5570da9)))) (q (q (q (w 0x10842384cf380aa 0x127c04b847099eb 0x125e24b88c299ef 0x157c56289150b61) (w 0x249436e45b18db6 0xecc25a46db8b86 0x1fcc33044b58762 0x15c420e854c922b)) (q (w 0x160432986d8924b 0xebc4be46538766 0x1274257883c99f3 0x1adc2778bae99f7) (w 0x30043434baf93ca 0xfc2600c4c3181a 0x18244f243f1875e 0x2e860f28ba093cb))) (q (q (w 0x1b525b3c3b916cd 0x15d44aa4cfd8c8e 0x30fe21f8c3e99ff 0xed244cc0831131) (w 0x11243ee4d018d3e 0xfd453584f30da6 0x341610385be9a07 0x1aa281c0f10a05)) (q (w 0x1684551406b8096 0x292e3708a4a9547 0x279a683c4991945 0x169465449e78dbe) (w 0x30362ce8c0c9953 0x2df255ac5a71569 0x16844a24b7d8b2e 0x2d662cf8b58928b))))) (q (q (q (q (w 0x2b125b8c5a516e1 0xfd460c4ac583ca 0x2f562d28bd49833 0x2b52550c6e91541) (w 0x167c4164ad58b3a 0x16c60f285b0905b 0x2d9a4f2c21b13c9 0x1b944934b67877a)) (q (w 0x25fe36f897e924f 0x208a3d3c59f0f4d 0x16744d848238dd2 0x24462d089109363) (w 0x270265ac6e91969 0x168c66a49c18b4a 0x2ade2d28ab699ab 0x297a60bc51d182d))) (q (q (w 0x1b8c5be4a5f8dd2 0x2b9e2cb8ae696fb 0x32c2608c59d1821 0x16645504cb18b32) (w 0x2c8e3728b229543 0x269a411c5991045 0x1b8c3dc49a78b3e 0x246e2d1891a8f73)) (q (w 0x2e3a576c5a315d9 0x16743d04b8f8af6 0x18f6372863c8f43 0xef4242807508c1) (w 0x745844d098b2e 0xc00281949613 0x34362ab854e9a17 0x3202687c5c30ba9)))) (q (q (q (w 0x17746274d118842 0xef42eb45dd804e 0x344e21f8428989f 0x26c268ac0570dd9) (w 0x345e23883b707fe 0xd3268cc1f310d5 0x239a68dc7230eaa 0x15c14348e78906)) (q (w 0x2caa68ec6250c46 0x1ada3b7c6f30ede 0x121c468432b8656 0xe144f34b2b9082) (w 0x189465286569a3f 0x2d1e5a385e69a43 0x348e1ff84070321 0x349600184250dd9))) (q (q (w 0x237646f8c0d11b9 0x186a693c4070a81 0xff401a4d29880e 0x1b6228806c87fb) (w 0x2eaa695c0970199 0x24ba696c64f0d42 0x16f45d94d2f8b0e 0x34c62f586aa8b7b)) (q (w 0x1bda5fac0a117e9 0x6142a84d338212 0x14241f78a689a6b 0x34de2438a4a94d3) (w 0x333c2a28c090d45 0x343625d8d0c9813 0x207e36f881f13cd 0x1ada69cc3bd1101))))))) (q (q (q (q (q (q (w 0x1e2c2314d3b985a 0x8b44c94d3d927a 0x280e50186d29327 0x55425d875f06dd) (w 0x21b23afc5510a96 0x1c2c4a3486d82ae 0x17f45b4470b84ea 0x28ae13a8a2a9a7f)) (q (w 0xcda436c16d10d9 0x170c1168ce91466 0x137c5744a3385fa 0xf9c12a85fb086e) (w 0x176430d86870d06 0x9d451982bb0baa 0x28a43e889790b86 0xcdc3a587fb0e9e))) (q (q (w 0x1e523a5c22d05fa 0x42c42b474f8222 0x9d44514795823a 0x1b9c48f4857912a) (w 0x7d40f988309467 0x20c6373892083e7 0x2ba60b1816d10c9 0x214c43e810d115d)) (q (w 0x2144086889a915f 0x24fc4a247958f2a 0x1d0422f4851857a 0xffc30c4741857a) (w 0x214603888509137 0x19da649cc930e55 0x169c38b4d418942 0x350e37086dc8e2f)))) (q (q (q (w 0x2e826a2c11d0675 0xa0c6614ba182ae 0x351e17d833c9987 0x3526127831b0431) (w 0x352e24b869d1375 0x163a468c08311a1 0x35360db81b300c6 0x323a6a7c79d11b9)) (q (w 0x23dc4644c8f8986 0x228c11688ee9aa3 0x25f26a9c2bf128e 0x98c1774d558b0e) (w 0x1182177c0cf0196 0xaa40674d57877a 0x1c40e54d59855e 0x9d44284d5b82da))) (q (q (w 0x3576345892690a3 0x1dea148c2911a41 0x2a626afc5670aca 0x4c1194a99847e) (w 0x358e13686f89ac3 0x35961a483470df1 0x8826b3c05b0365 0x1bc2394d6986aa)) (q (w 0x35b604889da9ad7 0x185a5ebc06f17ad 0x10846224d6f9452 0x35ce64b8b469ae3) (w 0x11c26bac421150d 0x1baa6bbc08b0846 0x17f435b4d7982d2 0x33b611b8cec9af7))))) (q (q (q (q (w 0x1caa6bec5e90bc1 0x17a44f14c239846 0x190c20d862693c7 0x360616584709aff) (w 0x360e36486130a7d 0x1baa5dbc3b3176d 0x9ac1684d858232 0x3626248897c9b0f)) (q (w 0xdac3b187bd0b65 0x166c1c281570ad2 0x1804663459b8dc6 0x331e1fb89968ec7) (w 0x30ba6c5c44912f9 0x137c34c4c2f8abe 0x363e39786f29b1b 0x286a6c8c51d16a9))) (q (q (w 0x13c40de4d938d12 0x16fc28f84aa9b2b 0x36661c086f29b2f 0x34c26cdc2fd14ed) (w 0xedc5c94d318dca 0x17641f385fa9b3b 0x11341da4d9f8baa 0x28fa6d0c67513aa)) (q (w 0x89419b4da38976 0x71c19e4da58692 0x5946bc4da78582 0x8946d4c6f31af3) (w 0x326c6d383830456 0x1d4c4c88a7d06d2 0x27e26d5c72b0e06 0x44c6c24dad8692)))) (q (q (q (w 0x1ff613a87fc9b0b 0x16fc2c3c5871209 0x36c634d8a009b5f 0x36363418d8d0d0d) (w 0x8642e2868f0d05 0x1dc37a4db38f8e 0xfa42fc4db580fa 0xa6414e86650cc6)) (q (w 0x36de32086748bf3 0x81c6dcc4af0b7d 0x36f62578abc9b77 0x220a6dfc5890da9) (w 0x13b46d048838f2a 0x16fc6c58b209b43 0x127433b4d8b8ae6 0x24fe49f82bc9b83))) (q (q (w 0x18ac50680531901 0x371617386749b87 0x371e14f82a90c4d 0x19d433b865116e9) (w 0x2dd62538ce48ca3 0x9d41b446518ca2 0xeec23e845c99cb 0x104e3c1877b0826)) (q (w 0xc9e19383250da1 0x1b626e4c5c30d0d 0x28da6e5c55706f6 0x1fbc31f4dcd895a) (w 0x17fc25686768fdf 0x37461f785e49b9f 0x2c6a6e9c69d199d 0x28c430d4b1b9b9a)))))) (q (q (q (q (q (w 0x367a6e6c5c314f2 0x15d455e4dd58fb6 0x375e0418944957b 0x376624f820d1b5d) (w 0x2b62517c407145d 0x2f5c30c4ddb9832 0x365e1078d969bbb 0x377e2c181d91b5d)) (q (w 0x23025d7cbaf0ce5 0x378e4668de18f86 0x239647a855d11c9 0x350247ac3b70bc9) (w 0x1c3c0ba4de58c02 0x26343b641758de2 0x192c313498d823a 0xab41528cd68c97))) (q (q (w 0x224c65b871a9bcf 0x18142f24de990fe 0x2b4e2ae8ad29bd7 0x128430482eb0ced) (w 0x226644c887a9bdb 0x213a522ca4510a9 0x213e27a87950222 0x4346f7c0830399)) (q (w 0x24c649886669be3 0x263a52cc43514b1 0x9645b4498f845a 0x37d62af89809be7) (w 0x13ea6fbc3b71821 0x2604567879d0a6a 0x109c3134df9927a 0x22f403a883a9bf7)))) (q (q (q (w 0x37fe17587629bfb 0x20fe425855d107d 0x1fa2675cceb1121 0x5b45674e018dd6) (w 0x8b46778d569c07 0x236c08e889c99df 0x314e3808c5291b7 0x1b0c363843b0ef1)) (q (w 0x26bc219853e8d87 0x1de62ad8a79123e 0x4ac04882411979 0x1840dc4cbd8056) (w 0xc002819c9c0b 0x382603181b49c0f 0x33ca702c3951c09 0x6d2679c45301ca))) (q (q (w 0x38362bc8e0b81fe 0x3792707c0fd02a5 0x5f40044de585d6 0x33cc0dc4e118302) (w 0x1bc4387817299e7 0x14fc568853c9c27 0x385e23e85ae9c2b 0x2aca627c22d189d)) (q (w 0x130c3434e198c86 0x1bc0674e1b85fa 0x1841584e1d85a6 0x38862ac877a9c3f) (w 0x6d240dc25d1035 0x1bd2711c3990556 0x21aa712c16f02e2 0x1c641a7495b92b6))))) (q (q (q (q (w 0x154e25d85528e33 0x21aa713c4bd0261 0x9d454d4e2983d2 0x38ae2af886a9537) (w 0x3862716c64d1565 0x38662908b811402 0x130c60681c10a79 0x99414f82209c5f)) (q (w 0x38ce1168d0e9c63 0x38d60f481ef1065 0x20d671a8c5b1069 0x32421f80330961) (w 0x79c43744b1819e 0x316e2e18ce890df 0x37e271ac1ed10a9 0x17d46504df9821a))) (q (q (w 0x17d616c8667057e 0x7cc42681f71065 0x20ce2108bb883e7 0x241a426c6411a39) (w 0x248271bcc0d1312 0xecc2984e398906 0x38f60c1854c9c77 0x2ffa71fc4650a99)) (q (w 0x245c4f74e4187aa 0x30ae6158cce93df 0x14c628483ef0a61 0x24b2667c5eb13dd) (w 0x1aec48a4e4387aa 0x17ac4938823122e 0x110c53d49158906 0x39161ea896d0cea)))) (q (q (q (w 0x346a723c2d50431 0x295c0044e4984ae 0x17d600985f49c97 0x912507c5eb141d) (w 0x17ac4984027804e 0x5a40b285f49263 0x123c38d81cb057e 0x1c040f7807105b2)) (q (w 0x1fcc4c88a0f127a 0x11aa2fac9170e56 0x9d437e446b8b86 0x2082726c3ff0dfb) (w 0x9942f04e4f8c5e 0x2b8c5a842658476 0xff2728c3b30836 0xabc036426784ce))) (q (q (w 0xff61598d5080db 0x355a427c32f109d 0x167c6644d518b46 0x30be2ca8c2e9993) (w 0x3342539c59914e5 0x1b9c70b4cd18dca 0x283e3728a0e9aaf 0x2842696c21f1a59)) (q (w 0x168c6f84a118b4a 0x16962d28a6c8b47 0x166a2cbc5970e9d 0x85c2fc459b83d2) (w 0x17e63718ad2842f 0x1e622d3c5a7194d 0x167c69e474f8b2a 0x29b62ce8e2e8f33)))))))) (q (q (q (q (q (q (q (w 0x2fca569c6e70b5d 0x16546fa4bf399ea 0x29ce3738a72994f 0x338a69ec5991aad) (w 0x16846ad4ce38b3e 0x16762ce8c008b43 0x1942417c6e1105d 0x16542fc465185d2)) (q (w 0x17e659b8e508b2b 0x104a2cfc59f1c29 0xec425c44138b32 0x166615182208973) (w 0x2222600c16310e5 0x19fc30d4d399a72 0x160e2c18d949aaf 0x356e44681e510e9))) (q (q (w 0x36562df88fb16a1 0x35426f8c51f16a9 0xab46904df5890e 0x385e2b985be9c2b) (w 0x221a181c0010605 0x20d641a884110de 0xf1242fcd5b10bd 0xb14238486f8efe)) (q (w 0x55c1b542c58c52 0x12944974d5b870a 0x347e2b18d1e894b 0x38be0aa8c6110d9) (w 0x35420f7c1ef0e85 0x38d443f4e518906 0x97612e82449ca7 0x20ea6aecd5d1199)))) (q (q (q (w 0x32dc16041f783ee 0x23146ae88c89cab 0x165634585949abb 0x2f1a72bc08b1a49) (w 0x38444354e598306 0x61e0c3887f03d2 0xed2708c62d0dad 0x268a72dc3cb12ea)) (q (w 0x1eea4d1c8bd0aae 0x15542a884bb0aae 0x1bdc2468e208f77 0x414710c5b70b66) (w 0x16c70282ee9cbb 0x155c2af886b0412 0x21542db85b308ee 0x2514037807d1cba))) (q (q (w 0x1de43db87011076 0x380c48b893d0bea 0x22ac43f88c102da 0x2f7a2fac0391126) (w 0x2c647024bdf8116 0x32c17780331cbb 0xe8c19785f49cbf 0x268a2facd5d0736)) (q (w 0x17d62fa89811c72 0x125458c8e0b0769 0x16c0458e5f0936 0x16bc2ac863c9347) (w 0x118465883bb080e 0x268c65b88bd0906 0x394c43f81e910d6 0x1e2c507883b0746))))) (q (q (q (q (w 0x245c49e87b70fe6 0x224c35c88c51182 0x7dc42a463d83c6 0x120c16989309c17) (w 0x154445e80510962 0x21ac2bf805b1346 0x394c655887f03d2 0x78c2d488c50746)) (q (w 0x12c66ae85f50c7a 0x251403e80771c41 0x24f43bc87b70e02 0x231a2fac16d122e) (w 0x15441ff84210dfa 0x245c3db85b30aae 0x22f231eca791462 0x17d4460863d1c72))) (q (q (w 0x22ac44983a310fe 0x6da31ec00901aa 0xcc58c8e051666 0xe540d946fd8062) (w 0xd441aa822100c2 0x21ac07b86fd02a6 0x32ac43f812303d2 0x18f40f183a31ca6)) (q (w 0x35742d488c50012 0x54a258c4b10736 0x231a31ec0f70412 0x22f45ef846f177a) (w 0x17ac4188e3908ee 0x283c41d8829102a 0x231444989170fe6 0x21aa237c055009a)))) (q (q (q (w 0x17d42af887f02ee 0x393446345f581aa 0x17d44608929188a 0x260471c8557117a) (w 0x2453c8a3101e2 0x2314455889308de 0xcc58c86d688df 0x33c06582ef054a)) (q (w 0x24c466884770c5a 0x346a2fac9170fe6 0x1a242fa82d705aa 0xcbc4f789270636) (w 0x283c41d81410bd6 0x231444989170fe6 0x21fc0f4886b03c6 0x12402683a31ca6))) (q (q (w 0x130c61745f588de 0x18f412e83408daf 0x3bc1d18e53032e 0x38a443f49a381d6) (w 0x2f7e0c4817f177b 0xd0c50789a31075 0x2f7c48b89ef0fe6 0x17ac23785f50012)) (q (w 0x332237c893118a 0x12c212eca7504ba 0x23246ae839b08de 0x8240d9446f8742) (w 0x17d671588c08963 0x78c1d18d671779 0x268e187831f0642 0x8825efc57f0a9d)))))) (q (q (q (q (q (w 0x349c45e4d5d9cba 0x232a693c8c71182 0x15c5e7446f88de 0x2f3e2618dc880af) (w 0x359e46286db118d 0x22f26e4c7c31199 0x375c4a2861b17ae 0x231c43f82750b86)) (q (w 0x2fec4ce4bd79156 0x275e4eb83b49baf 0x11dc50d8a3d12a1 0x260441888130aae) (w 0x2f5c46248139052 0x1edc2db84770746 0x28c449e8701122e 0x28f61cd889314f2))) (q (q (w 0x213450982a11a59 0xe6c2e38dc917af 0x1bea51ec46f147a 0x29ec23683af0886) (w 0xecc24989d69b93 0x28f61d08a3c9c0b 0x31a2710c3a11125 0x28f44604e298c8a)) (q (w 0x284c150884c947b 0x1aa45ab86c49c57 0x11ae23588c69c9b 0x204c2ab89df1462) (w 0x23144c0882914f2 0x331e3668cc69027 0x13e42138b3b117d 0x2e442e185cd118e)))) (q (q (q (w 0x155c2a785510976 0x204434589810d52 0x233449e879d122e 0x9122e6ca3d118a) (w 0xc8c620424593a2 0x17344098a3c8647 0x11ac46245cd88de 0x204e65f88bc88d7)) (q (w 0x21aa620ca0108d9 0x260465fc8cd0ad2 0x397272fc1831cbb 0x378c72f800902fe) (w 0xe4c36c4e5d8b9a 0x231441688bc9cbf 0x12ec40984f89cc3 0x2402a8a570a96))) (q (q (w 0x24f43ce8557117e 0x17344c0892108ee 0x9d46e64e63947a 0x224c46288ab118e) (w 0x155c62283ff0742 0xe6c51e8e631302 0x15402686ec9cc7 0x231462d88aa9ccb)) (q (w 0x28c44498c5b918e 0x1334587862d14f2 0x2d841d08e4b140a 0x1b4c19283969c97) (w 0x193c298834109de 0x5fc5908977048a 0x392c07780eb01e2 0x24842ab847716c2))))) (q (q (q (q (w 0xe6c2d485cd1302 0x397451e8e630742 0x5fc1cb4e4b88de 0x151c0048b030daa) (w 0x2f5c504862318d2 0xe6c51e8e4b0c82 0x173423785c71cba 0x28f673088c08b9b)) (q (w 0x2304466855d14d9 0x37261f08dc898d3 0x32ac45f8a3d0942 0x173423785a90746) (w 0x26bc634887e9c97 0x31a64148a79130e 0x392c45f839b17ae 0x17341d185c708de))) (q (q (w 0x16a458f8caa9c97 0xd444d183409cbb 0x33c12e8e5d0736 0x375c02d84a10116) (w 0x16a465581e30012 0xe8c729812f177a 0x23042ca88cc84bb 0x32ac0f18d4d06f6)) (q (w 0x35722cacbbd0b52 0x18f41a883550a32 0x165407b812f0dfa 0x392c12e80f70a1e) (w 0xe8c7298cab177a 0x17340f1846f0b52 0x12845eb8dc884bb 0x171c45f8a3d18d2)))) (q (q (q (w 0x61e0c385a91956 0x246eb84a114ad 0x394c09785a91956 0x183472e8d408b2b) (w 0x9141a0835106aa 0x3bc078899d0942 0x32ac0c3812f0b2a 0x16a412e83a31ca6)) (q (w 0x2f1a097c5cd08de 0x14644bb8187883a 0x1284211846c848b 0x207a12ec3b71026) (w 0x17c41a68d5f06fe 0x1a2c4bf86a904ae 0x23321a6c9171022 0x1bdc3aa834d17be))) (q (q (w 0x13f45b8811b0dde 0xe445f84d704ba 0x9144558829130e 0x504237832f10fe) (w 0x394c02d8e0d118a 0x241cd8bbd03c6 0x16a409783a31956 0x2f5c23542458b9a)) (q (w 0x393212ec5c70afe 0x6d41bd80c30182 0x18f40198b65036e 0x2334345897f0686) (w 0x20744ef8a3104ba 0x245c4148a791022 0x48c2d48cab03c6 0xe8c5de8e5301ee))))))) (q (q (q (q (q (q (w 0x173409782450736 0xe8c5de896308de 0x20ea060c5cd025e 0x302061c86b03ea) (w 0x131c71340c18742 0x7d606088ca825f 0x2412122c4a11aed 0x2e9c3ef425d882a)) (q (w 0xf642e3434d8842 0xc2108a0b1772 0x16560c281ba88df 0x11ca2e6c0051995) (w 0x64c3df460d80a2 0x110c5a846fd800e 0x14444eb47558766 0x1efe24e85130a16))) (q (q (w 0x268e50284270a95 0x144c49784491641 0x2dc66358802947b 0x24ba37ec4230df9) (w 0x190c4974c69882e 0x1444634896d0df6 0x142c2888bcc98d7 0x213e42788829997)) (q (w 0x291a441c39d1125 0x782523c96d0882 0x6345a04d4d8132 0x219c4ee88949683) (w 0x17f45bf49dd9146 0x178412c89e49abb 0x10aa4f2cd3f0bfa 0x2b2c09b442b887e)))) (q (q (q (w 0x35de1ec8a0a9597 0x225a6e4c4490c45 0x5b429e4a45948a 0x241c3d18dd7804a) (w 0x21540f2887e9c1b 0x1d43a041e590d6 0xebc1d8858e9c4f 0x8b439f82c09c97)) (q (w 0x111c415473f804a 0x39362208dc71057 0x238a72ec6e11191 0x2902467c8cf0906) (w 0x26dc46448e3880e 0x291453f8896936f 0x2ef44614e61804a 0x398e1738dce977b))) (q (q (w 0x2f4a733c64107ed 0x1ba44644bd3875e 0x382e70588c29cd3 0x2322735c51112e1) (w 0x2322736c8bd1046 0x26cc4664e6f8906 0x101c2438e269367 0xff446388c91076)) (q (w 0x8b441b4e27804a 0x1cfc44b48379086 0xa2a738ccb7118a 0x23ca739c05b00c2) (w 0x8dc6f548f38906 0xf6c11f85e6846f 0x118420388f2847f 0x2332479c02508c6))))) (q (q (q (q (w 0x17045dc4deb9cba 0x121c03a81209cbb 0x486464883b07fa 0x26923bbc7770fd5) (w 0x13cc37d49a5804a 0x18243384e758c82 0x347c49188189cef 0x72601281c89247)) (q (w 0x13e20e6c0250399 0x942db44f9804a 0x16ce01285b28b6f 0x73a0e5c0250395) (w 0x944a141cf804a 0x14fe012853e9287 0x14ea29ec0250a79 0x942da453b804a))) (q (q (w 0x16be01285ae8b6b 0x13fa27ec02509f9 0x9427d44ff804a 0x1506012854089f7) (w 0x118222fc02508bd 0x9422e4461804a 0x118e012846288bb 0x260238dc0250e35)) (q (w 0x943a14981804a 0x25fe012897e8e87 0x29fa3fbc0250fed 0x945404a7f804a) (w 0x245e01289169503 0x1caa48ec0251239 0x94414472b804a 0x29e60128a789053)))) (q (q (q (w 0x1b7249ec0251279 0x9453e46dd804a 0x2b3e0128ace94fb 0x1ee256ec02515b9) (w 0x941e347b9804a 0x235e01288d6878f 0x2bd2490c0251241 0x9436d4af5804a)) (q (w 0x2e460128b908db7 0x249a48fc025123d 0x943a04927804a 0x208601288208e83) (w 0x29da40fc025103d 0x945d04a77804a 0x20c601288309743 0x350a519c0251465))) (q (q (w 0x946c14d1f804a 0x1ff601287fc9a87 0x36aa417c025105d 0x945694d83804a) (w 0x36ae0128dcc95a7 0x263a649c0251925 0x94677498f804a 0x37360128de899df)) (q (w 0x308a3bcc0250ef1 0x946fc4c23804a 0x366e0128d9a9bd3 0x393a667c025199d) (w 0x9448a4df9804a 0x32b60128cac922b 0x3024f7c02513dd 0x946b340c1804a)))))) (q (q (q (q (q (w 0x349e0128d269acf 0x24c271cc0251c71 0x944c54931804a 0x380e0128e029317) (w 0x1eea6f7c0251bdd 0x940f747bb804a 0x9601281f483df 0x335c6bd864f1859)) (q (w 0x314e629893c83eb 0x2b62727c7a91279 0x127433a8a8f0886 0x262e086898a9cf3) (w 0x21ea73dc79d09f9 0x2eca3cac795109e 0x213e289849d04ba 0x118a73ec20110d5))) (q (q (w 0x33923e7c3bd0f9e 0x231c43588ab070a 0x262427f4e7f919a 0x3a0603981cc9313) (w 0x2dda741c41512d9 0x1732742c96d092a 0xb44449401d803a 0x3a1e02d81b48b9b)) (q (w 0x1d0620382750e81 0x11ca716c4a31c59 0x20c2304e898116 0x11e42ad85b49d17) (w 0x3a3e07481ba9d1b 0x732748c1570395 0x1edc2db493f927e 0x3840984e938e22)))) (q (q (q (w 0x93c15d4e9589ba 0x138c06b81309d2f 0x4c1278c7089c7 0xafc15e80d90082) (w 0x24dc4c881cd0396 0x134c52a4c718632 0x3a6e3278c509d33 0x8ec30083551689)) (q (w 0x2acc1548a42968b 0x3a7e3228cd69d3b 0x4140a280d70391 0x24f43de85ae81af) (w 0x29ac0da4ea18dce 0x3a9653580d29d47 0x6f20d7c1af0195 0x24dc39540c5818a))) (q (q (w 0x34a754c1cf1d4f 0x3aae03181b5029a 0x3ab602d81790369 0x189a757c9370399) (w 0xfec01a4eb18c8e 0x3ad613a8a7c9d67 0xed2758c4171d61 0x17845bd825b1836)) (q (w 0x124c5f44c1b8c0a 0x1f7a75bc6411566 0x240a75cc3f507de 0x3034460490385b2) (w 0x3af60f588549d77 0x11d275fc4871075 0x1cc41d49e193c2 0x1a1c58385409d83))))) (q (q (q (q (w 0x2fce24e8bf29d87 0x39f2762c68b1199 0x3b1e2ae88c30ac6 0x5840ae810f0261) (w 0x14ec2a08c0d0ac2 0x1e143c389af130e 0x26545ac41318986 0x127474e415d9aa2)) (q (w 0x158626189a482c3 0x2bfa3c3c989039d 0x26324cac4ad094e 0x1e74608498d85fa) (w 0x5b40ac895a9d93 0x3b2e039845e92b7 0x1502766c4c30a81 0x17f45c147a38f46))) (q (q (w 0x3b462e48b7e9d9f 0x11c41db806f1381 0x380431f4ed381da 0x834760887e9c03) (w 0x158c2df886b0402 0x128c48d853b0aae 0x2d643cb89af0986 0x148c28e8a9f117a)) (q (w 0x23345c185fd118a 0x24146f58b531182 0x125c4d98513117e 0x155c76385be953f) (w 0x171c4e18a9e9d83 0x24145c186430bfa 0x270e24b8deb1366 0x5845218c150bc1)))) (q (q (q (w 0x22f42de8a710bfa 0x81c28983ff080e 0x303408886fe94e3 0x144c45f852710aa) (w 0x2a3a54fc4971366 0x29c445e8b55158e 0x26bc29d83ff080e 0x148c7608a9f0f2e)) (q (w 0x231c48284a30a3a 0x130c4e185c9119a 0x26cc6f58513117e 0x2eec4624a71892e) (w 0x2f841db85e90bfa 0x1bc45e847108e6 0x78c41d89111d02 0x2b144358daf157e))) (q (q (w 0x1e7c3cd89370fa2 0x29c443f810d181a 0x149c42a8513117e 0x37ac4d989050946) (w 0x29c64e188c7092e 0x2a7e25184151da5 0x1cc4498dc51075 0x2acc40989c10106)) (q (w 0x16fc0f18a9f117a 0x230425185230e0a 0x22fc293885514e2 0x37ac4d989050a26) (w 0x2afc41d4a9f892e 0x144c3aa8a9e958f 0x148c53888c10e0a 0x2a7e24b89b3120a)))))))))) (q (q (q (q (q (q (w 0x21fc6dd8dfd0a85 0x29c44608705153e 0x125c4d98deb0a46 0x110c58687ce953f) (w 0x170c54f8c1707fe 0x231c28988bf118a 0x128c53888c11386 0x125c6f589b3120a)) (q (w 0x17242898d5d117a 0x125c4d98deb1386 0x241453888c1176e 0x125e24b89b30a26) (w 0x10a23e7c1d710fd 0xafc44949b38882 0x334025806c9387 0xb9c6954a7188e2))) (q (q (w 0x231c428887e953f 0x230a428ccab1076 0x1d2c44b4b0d9cd2 0x36023a5c8c5118e) (w 0x125c5b583a70882 0xbb25ddc35f161a 0x1b441d08c159d36 0x19c435886091776)) (q (w 0x125c5bb8a010cea 0x2eee2898b0d0a1a 0xe941768e9b1755 0x19c45dd86b10c12) (w 0x2ddc500864d0cea 0x144c586850d092e 0x1b441c782209757 0x22aa5ddc49719b6)))) (q (q (q (w 0x1ac43048bbb1756 0x2ddc500864d0ce2 0x125c289850d161a 0x31661648c589757) (w 0x87c74d8a1f0db1 0x180462c8d2b85da 0x31ac32686750ce2 0x25c41da83d51c86)) (q (w 0x1274285851113ae 0x125c5d589bb136e 0x2eae5288b0c93af 0xa34001809b1a29) (w 0x18245dd42898512 0x31ae1cf821098b3 0x28041da8ab31539 0x263444b4a9d9a0e))) (q (q (w 0x7cc2af8596931b 0x230c435889710aa 0x19343038ada83e7 0x36dc33a8a430cee) (w 0x125c74d8af68b2f 0x2bde0b6898c95b7 0x1b545168e9b0441 0xffc7664d15892e)) (q (w 0x36ee4b3876c9b03 0x1e8e0ac87a3139d 0x32ac43f87950399 0x26dc2918b0c9b8b) (w 0x24b40eb82109bd7 0xfd42df83ef0762 0x75e29284970ae6 0x1c2c45583910b29))))) (q (q (q (q (w 0x29410e80050202 0xb4c24b889305da 0x3a3c2a7459580de 0x8841c9800902fe) (w 0x231c2ca82e50142 0x15cc29281d712e6 0x18b41d8892d13aa 0x108c1ff83ef0fbe)) (q (w 0xfe4338864f00d6 0x1ae6f5849707ea 0xe7c1cd89371b89 0x1c2c30a88ab0fce) (w 0xb2c46288930b86 0xb4c4eb85c916f6 0xfe4338862d13aa 0xec46f5892d00de))) (q (q (w 0xfd43ef88c707fe 0x1ac4dd852907de 0x26ec5f58ada80d7 0x31040358c1883af) (w 0x125c1d883ef1bd6 0x28ac12d85cc80d7 0xa24110866d08ce 0xdd419281d71156)) (q (w 0x18b41ff89d70d6e 0x1b4c1bd83df0c9e 0x13943a48c6102aa 0x231c2778497132e) (w 0x1ac20a83b50a3a 0x72c43f42cb8842 0x11cc03781dd1956 0x5541ef82cb0cd2)))) (q (q (q (w 0x147424b84e518c2 0xb2e0358415076a 0xb2c3898a311629 0xffc3a488c7118a) (w 0xed41ef862d0842 0xb2e24b806b082a 0x11cc0d581d30421 0x26ec24e85bf12fa)) (q (w 0x265c27786d30596 0x10541da84e518c2 0x842165c49700d6 0x16fc4be81ab03aa) (w 0x125c27786d31376 0x22ac515854283ab 0x21521bac8c70e9a 0x32ac43f84679316))) (q (q (w 0x14745c088bf06ea 0xb2c1db846503aa 0x18b4630837b02aa 0x13bc1ef84e50da6) (w 0x1ac4eb8997076a 0x108420a83ff092e 0x26dc4828b0c83ab 0x28720eac41503aa)) (q (w 0x275c165c997175a 0x7560ea849700d6 0x25f445f89c110a9 0x26c04c8ac910fe) (w 0x16fc0f1806f13ae 0x1274035849712e2 0x1a433a43759376 0x14bc32684530416)))))) (q (q (w 0x1f3a034c971076a 0x22fc42a84659382 0x2a3c1ba80690a3e 0x1bc07683b713ae) (w 0x25c42df81e308e2 0x26ec24e806b092e 0x2a3c71683b480d3 0x28ea1bac49d0a3a)) (q (w 0x13bc6bd89e90592 0x2acc74e864d076a 0x11c42cb85fd1d6e 0x1ac03481d5151e) (w 0x2562164c49713ae 0x22ac69f8c750566 0x196424b8b8d06a6 0xd4e1a185cb0d4e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(14,119861197004935),(18,9150620989088540393569),(19,1035937327380496551),(43,114363102224523),(51,9334975834338937225364),(52,9150670541883144536193),(53,113812943536257),(54,130302598029450),(81,123709286916303),(86,1914056233065988110),(96,74961887142613322904313953),(97,85771571437601),(98,544756790596415182150296567953),(107,86448526531346436739768339),(114,8117414157133615882380),(118,1085491219147604166),(144,72540862415688911043289126),(147,4280131072690821414986),(151,3210107309380807507974),(152,829447332593676800080042237977),(155,1666400589724663858),(157,15704318051),(159,963857741633478795),(174,3800439154584383512590),(176,9187564043226247192749),(186,27202970889757340920266758),(195,8080597252170094690443),(199,102261762416683),(200,129755929460842),(203,981886983952629915),(204,17833685210871661313736710),(215,547232367410423296172934414472),(228,1288047087694594070),(229,1288047087694594062),(230,1288047087694561294),(231,1288046537603203086),(234,120410415956097),(235,8892339564206429249665),(236,132506252378321),(237,36573880323514957748928556),(239,123709823721632),(242,86871888822305),(247,1585329197751197713),(249,554652149480711606093942022224),(250,75264524642086875202715821),(251,79171347030041),(267,911232676960712175905661231149),(268,222104838832168),(276,13208413748962376736809),(283,1121523314097250473),(287,1040455773166362759),(290,1085487920612253835),(291,38219138714800128892264596842663231622),(292,15705358435),(302,1121520016971915467),(306,1040455771018895529),(307,128103306305670),(317,17531121683048928624328710),(324,70730646913613845308473515),(328,9298240006267967193133),(354,584378731421040985658298343599),(356,8892267506063507587201),(357,1139531116610928840),(359,113812943978638),(375,594274089419844137426158207116),(385,17531416866987303042629638),(395,112443752373287389384835154),(401,139102986346675),(403,139104060121269),(405,1121523863249158325),(422,8670956116774760267930),(425,421991512091965211291757270952863478063142),(442,626472924403017500870881919176),(443,851278747542053002),(470,220457719136328),(483,103375185313601849316196424),(488,1044962121573015718),(495,16980476117),(496,126458200121478),(504,9298244509316563935374),(505,62871485144761566481203340),(507,132506990485680),(510,131951059410991),(520,32039633624114613744893962),(521,67797402372312750923445173886997069834),(533,1053957225595887754),(558,1504246261309063238),(559,1504246261309063182),(560,1504246261309030414),(561,1504245711217672206),(562,48664540400145557849579534),(563,5608202050060339634202),(565,916185046192962997434103586970),(567,71032472508611137922777223),(587,2064513),(594,123709488242833),(597,123709286916241),(600,56825306493165181198278796),(602,1080981022584717456),(603,1080987069898670224),(604,1008923428546789520),(625,28110329535413350150782982),(627,986405979695562898),(633,1139540462124204220),(636,188022327492678),(637,188022327492630),(638,188022327394326),(639,1540278906820018198),(641,14832787611),(643,1058466323049431179),(664,74961665925842512922214550),(669,1558296054712647754),(670,1558296054712647706),(671,1558296054712582170),(672,1558295504352788506),(673,1302574),(674,1139547061005811892),(681,990912328102002771),(688,576511335945920538),(695,8670983144970466771151),(705,8301994203254759858316),(707,136904298963101),(712,76171514195260712118812839),(715,626472924402985975673557475504),(716,130304208887976),(717,4612122900030191558685),(718,441402797100253206),(719,104575478007445987801645062),(720,86441553675605619815735313),(721,86441406191725022686732313),(722,3210048751038095417370),(723,4722722293080878473238),(727,1585337444088905808),(728,319417849944453044246726025241),(729,1585337444088905760),(730,12987084341976316379168),(731,1585337444088807456),(733,123709890978007),(734,8486515701484189466785),(742,792727004046802990),(750,128106460790951),(762,119857237205085),(764,9298217483321558614221),(774,936862535571259531),(775,136355549880497),(788,1062978720112394410),(798,55616380669045303061651592),(805,1058458625931321514),(808,1121528812594897041),(809,626471413208890032881357258924),(810,1139531116543705242),(848,1117027413601517748),(865,63140926257732844179407098236942032968),(875,12765583798204482674717),(877,576519583088295974),(878,3473536),(885,213856219643910),(886,8486466158039661658246),(887,216055242899462),(888,218254266155014),(889,213308745809960),(890,222652312666118),(891,224851335921670),(892,224853617901608),(893,9150670557827942711496),(894,986405980031377547),(895,1302582),(896,3514655),(897,3547451),(898,123709890977992),(900,3547409),(901,32644945066125572801159182),(902,3547417),(904,3383583),(907,23879015370781403396653070),(908,4427475311459307946008),(909,576478346570022926),(912,3318049),(913,216057524879400),(914,218256548134952),(915,220455571390504),(916,216059672625224),(917,3539072),(918,229255959691314),(919,3186983),(921,162179173138438),(922,3350823),(924,120960977641674),(925,117661570228358),(926,1396148323836420118),(927,4722830383870988599310),(928,264946674421302480245042307086),(929,1585329197751205905),(931,203421664428114),(932,1121528814071767238),(933,579425458335341146192508026927),(934,990912328639144095),(935,38689205310399632579493910),(937,3547447),(938,1067474072664457421),(941,968389382498336903),(942,120410617782426),(943,66499000662499789755531306),(945,9335137998015349260457),(946,129758144315491),(950,10551929453568162258970),(951,916110691831119367050493263912),(952,7637843847213575487627),(953,3187015),(954,218258695880776),(955,2990435),(956,4722803382066446860314),(957,224306009833544),(958,3252597),(960,1103511116020621519),(963,26297162157915291007500302),(964,3481935),(965,3514703),(968,3318099),(970,963870386419859479),(972,4722776353871411855374),(974,3514711),(976,15237947467412210933847),(977,225331384312115152915699851293),(979,32342381650910976496230442),(980,3514715),(983,37480131907821365445066780),(984,3318109),(986,129757607059595),(988,37782916796570231252451357),(989,542278793643060787966137073686),(990,3514721),(991,9335137995266167857359),(993,68725987041312),(994,3579060201952221806617),(997,1139539913039519898),(1000,3481959),(1006,16443343048),(1007,1058466322915647686),(1009,38689205256323997699883030),(1015,37480832969660159670714408),(1016,576508585757302815),(1018,3481969),(1019,10551803340134145040406),(1020,1139544861244612796),(1021,3416435),(1022,4722848401019082522671),(1027,76171182131347190535864527),(1029,205060126621702),(1031,623996742093032377856596467912),(1033,126458200178759),(1034,3449191),(1036,11585118278274758623261),(1037,126455515504777),(1039,68727597662268),(1040,576529479565672540),(1041,62128917282895),(1042,4612231016111888195658),(1043,15200693646216236204092),(1044,3440768),(1045,132505983885488),(1046,576517383259873359),(1047,563012083009585200),(1048,66526963695648),(1049,71032730817082911062605962),(1050,1008893188419747873),(1051,8486322008206566809616),(1054,927828394320977935),(1055,9298140877039728304144),(1062,76473450479738993033724076),(1063,9187564042676491477199),(1064,579423644061276083556872224815),(1067,8633913996085943459883),(1071,8855148809893817745441),(1078,981870484633411611),(1079,15052930516600733884422),(1080,8486340030308973068315),(1089,1531950),(1100,7600878300365559554063),(1101,1630414672786972714),(1111,7896044219949998620695),(1127,8855419053355559501905),(1128,8265069139324829949967),(1131,827016490278240978391219650574),(1133,8043744286519219970071),(1134,12618581872594993807382),(1137,109412398870107956041179215),(1138,9298276025712023183453),(1139,8486511142352177471567),(1145,827016490425324027076103684110),(1146,127558852329543),(1147,95667176218673),(1148,12322934001327489499206),(1149,14228791499),(1150,113813010628689),(1151,113813011112078),(1152,986406526565662867),(1153,11142342353119804121105),(1154,16711950540),(1155,10551947470165694996502),(1156,6420237140058287759494),(1157,1058459725644046478),(1158,932357836364963985),(1159,118211728736409),(1160,3357699252176986251278),(1161,1693419988130340967),(1162,38690238458684245210308687),(1163,3383424),(1164,3088695),(1165,3800439154584316362766),(1166,70376865300536),(1167,576514084792041504),(1168,70375254392864),(1169,4612231004014038630429),(1170,8302021236950171861131),(1171,66528239034471),(1172,1058466873409683663),(1173,9150666051479267770566),(1174,116562125701262),(1175,15101255884),(1176,4722911480553876881456),(1177,116562259992721),(1178,954876934080757899),(1179,3547423),(1180,129758144512043),(1181,11142297321521979711530),(1182,3506304),(1183,14508844018487257410486286),(1184,114363101986887),(1185,1585329197751148561),(1186,10551947470165694996494),(1187,11142315338119512449038),(1188,14020088512500382261301),(1189,10551974489564368805902),(1190,88521223381088),(1191,121504357154906),(1192,1139543212648366288),(1193,1040449725315334286),(1194,1013430877135569050),(1195,29017651170518961222123548),(1197,851248505401106459),(1198,55314591967526261657600136),(1199,3449143),(1200,8117553798961654112390),(1201,120407060603014),(1202,3416379),(1203,2580767),(1204,118211594494102),(1205,1013431426891784399),(1206,1040449725382910154),(1207,1139534414675706009),(1208,139103322218696),(1209,1013430876397363357),(1210,1139531116141191322),(1211,14430077081),(1212,3481903),(1213,10551929440923711389721),(1214,15101165721),(1215,8389599288),(1216,70375254491168),(1217,120407194820742),(1218,2810167),(1219,3449175),(1220,1292580927314640918),(1221,3210048738393644548121),(1222,55009334791677619399286810),(1223,4722830383871055749134),(1224,3547439),(1225,15975344268833882234894),(1226,76473745654671269923790993),(1227,139103053766856),(1228,1396148323769171990),(1229,3416445),(1230,8486470663288824971398),(1231,213310893555784),(1232,188574029463602),(1233,8117553796213143863435),(1234,576511335945879578),(1235,4722848418613416312911),(1236,18136064257745605194104854),(1237,1414163272303042586),(1238,1139543211977187537),(1239,3416411),(1240,3357699279667662995482),(1241,995415378242396298),(1242,968388282987126926),(1243,16644964481),(1244,8301989706252201984112),(1245,16644833409),(1246,62871780463815627778539664),(1247,563003285842837578),(1249,1360182748199043086),(1250,990912328639307915),(1251,14630445139),(1252,13208413754460270542886),(1253,1053929181136314398),(1254,66196252509633430609363084),(1255,86441553801710807428620317),(1256,132505111175335),(1257,9150670557827942449320),(1258,16174882992),(1259,118211392700545),(1260,1139539913106604205),(1261,1040445877024571527),(1262,6369256027706776000641441565368346),(1263,3449203),(1264,8634058125027579117706),(1265,132502963200105),(1266,623997044324487282064853745838),(1267,1711436585998450748),(1269,14228750535),(1270,986406530055766216),(1271,70376865202232),(1272,118208171532426),(1273,113808983597127),(1274,1013430876397346846),(1275,27506272508047443628711954),(1276,1918659564040838266886),(1277,32340684347767820887670790),(1278,1135043456143368222),(1279,11142315338119445266446),(1280,132505379938511),(1281,139104597278893),(1282,8634067138824709456076),(1283,13208332681418425950255),(1284,129207784136843),(1285,1058466322848465038),(1286,129207784038539),(1287,111225640025575111036100625),(1288,26296202859679909463449614),(1289,1139543212648317098),(1290,13651730155007929761874),(1291,139104597278781),(1292,139102985822269),(1293,1139544862318485724),(1294,1139531116342493384),(1295,16645005492),(1296,9298244509318241820880),(1297,916185040805901156987932467227),(1298,139102986403957),(1299,990912328639144083),(1300,3481963),(1301,32644945066126123295170586),(1302,139104060407989),(1303,109411771653779054783848495),(1304,3416427),(1305,544988887400448032),(1306,134704537428114),(1307,1085497268072218825),(1308,85770296074299),(1310,1139534415548571857),(1311,1058466323049865370),(1312,13356005721448725102666),(1313,1121528813870252208),(1314,136351656902713),(1315,70730683838633239379574991),(1316,1433630),(1317,13577366650333239574576),(1318,1013428127551553686),(1319,1040449725315760270),(1320,123709286916174),(1321,1058469622188712090),(1322,1040449725517127830),(1323,114363102093451),(1324,32039965665507386935296006),(1325,1139539913509396685),(1326,1139539913509298381),(1327,13577312604388663763017),(1328,1058469622188753101),(1329,1544767111539646486),(1330,1085485721589465289),(1331,13577312604388730871887),(1332,995413729243398294),(1333,1810641),(1334,104584701383993040281280543),(1335,1085494518957400233),(1336,586846450401634976841080094856),(1337,12987052816778052313120),(1338,1035925232752582790),(1339,576493741612089370),(1340,3408000),(1341,8634058125577939419334),(1342,576493191252230170),(1343,576491542320398358),(1344,4722911466257004249113),(1345,557125611892137604671543001222),(1346,113813010128967),(1347,114363102478471),(1348,9335151511563212128465),(1349,123709823778849),(1350,1950088878576943126),(1351,8486466158589753508040),(1352,9335151511563212128460),(1353,13208413754460270772294),(1354,1121523315976364201),(1355,8560329705974331457736),(1356,1040455772629491847),(1357,94904624852840169098043423),(1358,75264524664632913168072911),(1359,72845455409657410814574728),(1360,12987016787981905813536),(1361,12765561280205473407007),(1362,614085967264501865862003212471),(1363,891425031574052344718489616454),(1364,11437373169657520209951),(1365,8707921672962785788108),(1366,123709354016928),(1367,100949475365906288218857546),(1368,851282595832750218),(1369,1121528814205984976),(1370,10551893412126692425745),(1371,123623216985036756824997898),(1372,26297235985448724523532298),(1373,3911169165215450349574),(1374,1013430326641533073),(1375,123708816728209),(1376,1053937981860438159),(1377,720663361888641039),(1378,10551947485558790660121),(1379,123708816728080),(1381,111833755868118620042108978),(1382,120960976576539),(1383,576478346570055702),(1384,3357681263619953197062),(1385,1585333595798208592),(1386,3394610784959484608537),(1387,69521130771167260804972683),(1388,4746653365566915466453483746058440),(1389,8892267496166762283137),(1390,940939013525417482114432458781),(1391,114852675792873177769017395),(1392,1121528813870399654),(1393,9298240006267967611082),(1394,9298240006267967471818),(1395,12618009843415447429145),(1396,711654509138894875),(1397,76473450479738995181469900),(1398,3984978661712348241999),(1399,114363101405199),(1400,1058466873409667279),(1401,10551929440373620023313),(1402,563012083009781840),(1403,55009482491732649520136223),(1404,76473745650166570851860680),(1405,120960977616923),(1406,120960977551387),(1407,9335174027361318961352),(1408,76171182131347190535807180),(1409,1139543212648267957),(1410,136355885252797),(1411,3039579),(1412,118211594018951),(1413,8043748806618770489490),(1414,16107962497),(1415,1139547061006074068),(1416,1062978719844114637),(1417,931039717589282765553613455432),(1419,179771359182854),(1420,139103053611165),(1421,76473450484245341574242449),(1422,203424885522482),(1423,132503232192657),(1424,139104865845468),(1425,14020088512500718198876),(1426,1085494518957662409),(1427,15089792453708613804042),(1428,203424885801010),(1429,8265069165717538734161),(1430,132506990485703),(1431,1139547061006074067),(1432,9335169526511544533204),(1433,1139514621117661341),(1434,222108463186019),(1435,1085496717980950733),(1436,62871706699349633019265160),(1437,986406530055225478),(1438,1630361895557636173),(1439,198465338834984),(1440,1058466873409265803),(1441,1139547061006073941),(1442,72846303851798961763590289),(1443,8523413693231168536710),(1444,1139540462862295195),(1445,128457260727661745998151750),(1446,139104396075209),(1447,118207768879242),(1448,990912328907784394),(1449,1058469622188785869),(1450,1085491220020101280),(1451,1085481871217631337),(1452,1540287703517159503),(1453,1085491220020125856),(1454,9298244509318174744777),(1455,120960977158219),(1456,1139547061341618381),(1457,70730278001254219290099916),(1458,121510733349021),(1459,297137346941367964621597106216),(1460,8560329705972183711912),(1461,1139544862318362829),(1462,1085496718383489169),(1463,120960977551443),(1464,1670861853187981326),(1465,1085496717980852429),(1466,132505379938449),(1467,16711868620),(1468,71032730754029767500349595),(1469,1121523315976560841),(1470,12987070831177098764368),(1471,1044962122311319758),(1472,16711778457),(1473,1121528814138884321),(1474,1139541013624946888),(1475,990912328638898323),(1476,1139547610493149365),(1477,1139544860908806325),(1478,1139547609687875765),(1479,1139539913039519931),(1480,70376529608786),(1481,1612416766616059942),(1482,1139540462862180509),(1483,1139539913106366621),(1484,1062978720112550093),(1485,139100905865373),(1486,1139544860908650653),(1487,8892393620597372199057),(1488,10551803352778528759833),(1489,130306826453197),(1490,2974049),(1491,986403230916870298),(1492,53199119357155448965939336),(1493,1080980472828272718),(1494,990912328907776202),(1495,76171514199765411257778348),(1496,1044962122311327951),(1497,1035945575999725770),(1498,129207314849999),(1499,1013430327044595917),(1500,8670987639222433071242),(1501,9187577556771357917313),(1502,123155906789409),(1503,932325396946477190),(1504,113809252556943),(1505,990912328907743437),(1506,626472924366164547869358022856),(1507,986399382491603098),(1508,1666400588180938805),(1509,9335169523212002951373),(1510,9335169523212338495688),(1511,13651072556336153288754),(1512,1040445877025063113),(1513,1008927827197239452),(1514,10551929453568162258958),(1515,76473708761182573218447534),(1516,1612398074985767010),(1517,819750800968704143),(1518,14832722120),(1519,1139531116342124698),(1520,9298244509318241714379),(1521,9187564043225576104141),(1522,1058460275534569670),(1523,139104060276936),(1524,139104396075212),(1526,136354475983053),(1527,1117020815726657748),(1528,9298244509316631068777),(1529,7261726632733180496448369571192930),(1530,1040445326933483655),(1531,13355924648406880313355),(1532,1040455772629557383),(1533,14631461010),(1534,1040449725315375251),(1535,1117024664487215302),(1536,8633778846318163615771),(1537,56221839815635784063762582),(1538,100067437764751),(1539,130306356682952),(1540,76473708756678421285077164),(1541,936862535436583047),(1542,188022595969046),(1543,5903674262249538740366),(1544,188022595969094),(1545,111225898316026437949849648),(1546,626470505333731012817936777360),(1547,136904298946762),(1548,1139543211507310793),(1549,9187519004479986434217),(1550,139104597410001),(1551,1139547610023592096),(1552,9335174030110165172429),(1553,576493741612023834),(1554,8892375600151817486536),(1555,8634067138824441004232),(1556,136904298864847),(1557,9335151511563211866289),(1558,16913440948),(1559,12765583798204147130397),(1560,114852675792881974466011165),(1561,968387729405624455),(1562,1116992771535577142),(1563,1842004685268148230),(1564,1824007878944710662),(1565,123709890822301),(1566,1058459725644292241),(1567,129206643695786),(1568,1085484072322023622),(1569,32039412254177976394047494),(1570,120960977551507),(1571,1044962122311000233),(1572,71032730812578762820239498),(1573,1013430876330262673),(1574,139102986313901),(1575,108202698242195238399959087),(1576,1085497266528559277),(1577,4722776328030002585614),(1578,1040448076048335047),(1579,76473081472792229632860314),(1580,75264635367615904592912513),(1581,13356496678134840393775),(1582,7933036814230610911367),(1583,968388282986668167),(1584,1139531116342476954),(1585,118209782145162),(1586,986403781008212107),(1587,1666395640378646583),(1588,1058469621920293067),(1589,842261651474546832),(1590,8265082710607321956496),(1591,114852675792886373519163437),(1592,1072074512243033464183229505550),(1593,8523413684433464967302),(1594,1396148323836420134),(1595,968391031765778567),(1596,8892339564757392293904),(1597,1135039063399309484),(1598,127007083511974),(1599,1040455773166624934),(1600,986402131404865678),(1601,69823804979453883109982342),(1602,203423811911730),(1603,981902929555538066),(1604,31131758528153741401669642),(1605,76473561110659443088392348),(1606,981902930159517831),(1607,13651113082135461191735),(1608,129204025663563),(1609,576487143736950822),(1610,118211661652110),(1611,127008760782983),(1612,1139531115805270173),(1613,11585118260682304167978),(1614,1013424279126278301),(1615,1013424278992388256),(1616,30829600828698431366184966),(1617,1121528814205796553),(1618,129207784546474),(1619,576514084724539421),(1620,1540278906819895327),(1621,123155906691105),(1622,12987084357369814319133),(1623,1085496717980573866),(1624,12322934001327489499150),(1625,113257281757265),(1626,13577731441903123890273),(1627,113260301246479),(1628,164378196393990),(1629,3039585),(1630,8523328107792261324935),(1631,138548934877277),(1632,127008760971335),(1633,1139539913509134509),(1634,1139539913509036205),(1635,9335137990317962666160),(1636,12322906976431257542726),(1637,1139547060939006167),(1638,1035927977034801206),(1639,576527280341049400),(1640,13577348635934797389872),(1641,1085466478122467473),(1642,3210102807980673679430),(1643,1121528814205984944),(1644,7490215850328657715346),(1645,1139547610761617589),(1646,231453774987314),(1647,1139544862318485692),(1648,1139547610761887925),(1649,12765628834750780792858),(1650,11585037196439035723823),(1651,990912328639144093),(1652,13355929156955920621615),(1653,9298140884736309698590),(1654,1121523315976298665),(1655,255041945181199821217651351566),(1656,139104060145757),(1657,321263112565330333312722423503567937839244),(1658,1058466322915647630),(1659,1013423729169260689),(1660,15101141145),(1661,8892344068353730928655),(1662,1139539913106628796),(1663,1013430323420307610),(1664,1139545409590984885),(1665,16980254908),(1666,1013430876397363345),(1667,1121528814205788361),(1668,100949106403997718168330257),(1669,837756402579759239),(1670,120406858768467),(1671,1612347497450889254),(1672,1058466322848104590),(1673,981899631557959818),(1674,8892393614000302391425),(1675,515045625596326953934933082138),(1676,85768416796697),(1677,2103172047373022330904),(1678,8707921672960638042284),(1679,28455182449),(1680,9298240006267967209642),(1681,1062942976655351883),(1682,8671005660219421343883),(1683,12766200861180406939674),(1684,13355924648408021327914),(1685,42041866001038103771262831295523520656),(1686,1139547061341356205),(1687,123709890945181),(1688,13872496542763753201720),(1689,15089576277628300705802),(1690,990912328102273181),(1691,111225787599529898527817745),(1692,8486430102296889712670),(1693,1135044010865787060),(1694,12987052816778924777545),(1695,75264524642109965081100456),(1696,1085495067438088337),(1697,63145347830456800377835441619514777626),(1698,11437373169657520111647),(1699,11437247068317056942099),(1700,1819518574713471015),(1701,134705208270977),(1702,7637672709877644050571),(1703,15828315341420455788566),(1704,12322888959833724805134),(1705,747786514375139103323181146126),(1706,123709890470041),(1707,13355924640160543039530),(1708,8744693534779314937998),(1709,11585118260681968443421),(1710,9187564043226314358990),(1711,1837537373954220104),(1712,10847144907794660253719),(1713,15089702393262884872232),(1714,1842038771873669164),(1715,1053968765232398374),(1716,833266548458487961),(1717,114363102445583),(1718,1040445877024596103),(1719,1914089222441812010),(1720,1058466873409659027),(1721,8523413693231168536719),(1722,1058466322915647623),(1723,8671010166567827783815),(1724,1751932692720738310),(1725,1121530463808970936),(1726,127008760971369),(1727,1085496717511073962),(1728,1558357077608030234),(1729,316950431165883833704062992415),(1730,1751930493697449994),(1731,792729752825872427),(1732,123709085573273),(1733,9335169517714377277593),(1734,112443752373287389384572978),(1735,162181455118376),(1736,1121528813467697312),(1737,1139543212648267893),(1738,8302025745498206011552),(1739,123709823328401),(1740,14314948153214964662301),(1741,576493741612130330),(1742,1612416773058781222),(1743,891425031574052344718489354278),(1744,132505983910064),(1745,1058466322848104531),(1746,11437526291494759424041),(1747,6288294709540321106910483858055195),(1748,17833574498879822037737478),(1749,576519583088328746),(1750,299598718729367594470465421318),(1751,1121520016233332893),(1752,9335174032310597722319),(1753,1000367381845491118793814278184),(1754,1823983689688825871),(1755,1139543212648169648),(1756,1085491220019675281),(1757,11621840609843316252698),(1758,1085491220019650705),(1759,1139540463197847709),(1760,1085495068646301872),(1761,8670987648569691422859),(1763,129206173704365),(1764,1058470171273437386),(1765,1139544861981777981),(1766,7600842271573506523158),(1767,1085494517279621265),(1768,127558852616358),(1769,76473745650166568704188588),(1770,1010267275345448851108805279782),(1771,12765561280206010277919),(1772,1121520016166199441),(1773,42041724006837904197085180219985854667),(1774,109415461452963107158966287),(1775,9187564039927443488925),(1776,119855156830240),(1777,138553095626784),(1778,1085494517682217105),(1779,1121528813870096557),(1780,38689205305893830237872153),(1781,16107774081),(1782,1121528812259319953),(1783,10551893420373096783894),(1784,1085491220019675289),(1785,70126220951324129169359015),(1786,100949475365900790123339790),(1787,188029843759191),(1788,4722929496602325114972),(1789,1062978719373934731),(1790,113259361722383),(1791,9335137998015349203089),(1792,307042983687456023622700843014),(1793,4722776342873476685846),(1794,76473708761179823164465352),(1795,981886983952621703),(1796,66498483964537087903039633),(1797,123155504037921),(1798,27808651527885493341773846),(1799,55617266144289887205113992),(1800,1139544860908814445),(1801,17530531315172179787726854),(1802,76171182140359338062487722),(1803,1139534415481405600),(1804,9187564045425673101465),(1805,13651032017342168522807),(1806,7674566190327541407759),(1807,71333560125763489681875089),(1808,1499182),(1809,5111711970866114490478215791067284),(1810,1824007880823758854),(1811,72544182901672625974927402),(1812,9150670557278186627245),(1813,76473450479738993235148974),(1814,9335174030110903509197),(1815,76472306623941944652587035),(1816,128105185681579),(1817,13208350699117684908079),(1818,83569393541151),(1819,3357699267020460384278),(1820,576522881220599840),(1821,1117015866649149592),(1822,8117553796212875042955),(1823,66499000698579723998519450),(1824,9150666051479267893455),(1825,1040449725651345550),(1826,596757829619378413292138127536),(1827,14905478146905801613352),(1828,3874072990348069928984),(1829,1135030266232520905),(1830,1085496717645291693),(1831,2842752),(1832,100949475365906288218857486),(1833,86871619936289),(1834,11142761248908380553254),(1835,8671005660219421368459),(1836,986399382491603083),(1837,76472638732920062094139546),(1838,8670879544034477555811),(1839,9335151509363249029277),(1840,9150404799263593086998),(1841,1085494517279613073),(1842,8486466158036507517062),(1843,1139543212648112304),(1845,139103322218711),(1846,131955220553820),(1847,131947905556559),(1848,69520835506141548071215146),(1849,8633859946850014077069),(1850,76473708761182573486997692),(1851,1121528814205796521),(1852,4888640139939974774716667598012592),(1853,235851083202582),(1854,123705863954460),(1855,94909975052706117683920943),(1857,8523382168583667310797),(1858,9187518998432672465041),(1859,66496823744058005491163275),(1860,936862535235281035),(1861,12322785372643577421855),(1862,106390194929469433955590176),(1864,10551803340134145040398),(1865,1292603468309725216),(1866,28110587807869520008265734),(1867,11142090152090762821673),(1868,8523382168583599734931),(1869,1139543210836074669),(1870,1121528813870252205),(1871,9187564045425672847533),(1872,66526963794000),(1873,7711459685072970612876),(1874,8154253602084701175944),(1875,2351232),(1876,576477796478664718),(1877,4462645157823652441288706662539409),(1878,66496823753066854013345931),(1879,1950076232918024206),(1880,1139539912234213546),(1881,92369178402950),(1882,4722848400468722704410),(1884,129207314800841),(1885,188031118794774),(1886,83565098557457),(1887,79172421165135),(1889,3615971711098106036250),(1890,16912425077),(1892,235851351777350),(1893,12322785372643845726225),(1894,1558295504688332826),(1895,1121528814138876129),(1896,1053969871657418958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8843278de70db1 0x88c3cf875306a6 0x172460d85e11822 0x17f46bd8749076e) (w 0x75446089d7117e 0x125c2498be914d6 0xf7a1a9ca0109de 0x202a2cac4970c9e)) (q (w 0xc5c0b78171002a 0x277c1b68c0d1822 0x1f9c3f08703130e 0x1ae44558c5b04ea) (w 0x170c45f84c3092e 0x882389c8c5118e 0x18243348749945a 0x7ca3e7c4970d6e))) (q (q (w 0x22fc24b87130722 0x2bdc45541f386f6 0xe941ce8cab10fe 0x19cc31681f31126) (w 0xc94110826106ae 0x1b4c1a188bf0d4e 0x23042ca87cf0d6a 0x2fa4535847703aa)) (q (w 0x13bc26d84931702 0xdd416483531402 0x1a424b89d700d6 0x7ce22a8baa80d3) (w 0x11c41db806f08c9 0x275c45f885508da 0x7cc60f81e30a4e 0x2c344db851d092e)))) (q (q (q (w 0xae405a406980d2 0x5470981a50baa 0x9d413b810d020e 0x150429d865f0cb6) (w 0x185430d8c0d1822 0x1f44514879d0f52 0x200c3ff88010e12 0x170c50a85c30986)) (q (w 0x215422181e30986 0x149c61489050b7e 0x125c58688c907fa 0x20ec4eb88bf07fe) (w 0x1a45ee81d51182 0x305436c40b580d6 0x165c33886b10c12 0x275c24b84930c9a))) (q (q (w 0x19b436741a583aa 0x7542168ad7092e 0x6941da84ef13ae 0x7ce034806b17ba) (w 0x7cc339862d0e25 0xe4c1ca82210c12 0x125c0dd837b0722 0x399402586a71182)) (q (w 0x754216800313ae 0x6941da84f109b6 0x1a40358bdd0566 0x21fc09f87708377) (w 0x6ec10a886b0b62 0x2b5c46183e108ee 0x10b448288550006 0x22fc05a81a51702))))) (q (q (q (q (w 0x23140ea88c113ae 0xacc035806917ba 0x127456c40b58c22 0x4fe4dd89b71c0a) (w 0x275c24b8611016a 0x2d603481d500d6 0xed44db851d1619 0x1ac24b841717d2)) (q (w 0x196c30a41a580d2 0x1f4451483b70ba6 0x13ec037879b13c2 0xe9443f810d1222) (w 0x2b5c0f184c30b86 0x149c61485bf10aa 0x22fc1ff8b0d1192 0x23140ea88c113ae))) (q (q (w 0x224c035806917ba 0x6ee0d288c7016a 0x88410886b11cbd 0xb8417283a50ce2) (w 0x24142df8e790c9a 0x275c24b849d0a4e 0x1ac0348bdd03aa 0x69446380b51126)) (q (w 0x308421641f38376 0x7544eb849715ae 0x694035806917ba 0x6d443542118376) (w 0x230c43f82130b62 0x12c73283a510aa 0x13c4290842d0006 0x84423b88fb0926)))) (q (q (q (w 0x275c45f81bb03e6 0x1a45ee81d51182 0x231c05a889300d6 0x125c0d2813f034a) (w 0x1a40ea806b13ae 0x4fe24e8baa816b 0x13bc6bd81d70da5 0x2acc5ee864d076a)) (q (w 0x125c4dd8b0d06a6 0x6ee05a806900d6 0x58c0b68e7d10fd 0x8461c88c6a83e7) (w 0x26c2109c4970da6 0x22fc45584c303e6 0x11cc55683b70426 0x26dc4608051093a))) (q (q (w 0x147428f81a5085a 0x275c1d984ef09da 0x6ec03483ff03aa 0x125c6958674842b) (w 0xb264db86710c02 0x180416482e10e91 0x2f7422186750ce2 0x26dc297849d12fa)) (q (w 0x1a403589d7092e 0xb2610a81bb016a 0xd4e4708ce51801 0xd5e26181631361) (w 0x26c4435816d13e9 0x4fa1abc4c306ae 0x4fe10a81bb08aa 0x84445f83571155)))))) (q (q (q (q (q (w 0x172435885df076e 0x110c46086cf0daa 0x2f742df81a5120a 0x6ec1648527027e) (w 0x75403483ff016a 0x1a624b89d700d6 0x564035c9751181 0x230205ac49702aa)) (q (w 0x24b420a806f1222 0x22fc4c583b708da 0x21ac43f8855016a 0x78c289851d120a) (w 0x16fc107820d040e 0x2fc721413f80d2 0xecc32686750a5e 0x28dc5f341a5875e))) (q (q (w 0x75605f892c8377 0x8461da8dcf07de 0xffc5158a9f1125 0x18b4122854b00da) (w 0x29ec1db846680db 0x22fc4558e2f00da 0x1394369837b0716 0x88410883b109de)) (q (w 0x2fa446381bb0c9e 0x379475981a5125e 0x35b409f89b710fe 0x83410381e3092e) (w 0x4fe03485bf041e 0x342c036821d1d65 0x83410388ab072e 0xf7c3278069041e)))) (q (q (q (w 0x13bc369837b118e 0x2b5c2168c6102aa 0x4fc2df87bf0b7a 0x13941d883b317d2) (w 0x29c20d2c9b7092e 0x884048802d05d6 0x694513838b0012 0x2fa4369864f085a)) (q (w 0x13bc27283df15ae 0x1a410683b10766 0x26dc24b87bf0b7a 0x2752016c13f0b7e) (w 0xb429783ef03aa 0x83c24b89b70f7e 0xb609f80690b7e 0x152a09fc9c7117d))) (q (q (w 0x13ec25d813f04ba 0x4344bd8715130e 0x21fc42a88bf016a 0x148c28e83b510d6) (w 0x834107802d0a26 0x1a42df81e3040e 0x25c17382d0805b 0x1b44498eb30032)) (q (w 0x18b42a781551456 0x2e2404a87948033 0x14b41db83f9125a 0x12ec27284f909f6) (w 0x1b400c8dda80db 0xffc30a87e1130e 0x2ddc45f8bb30512 0x22ac326862d1702))))) (q (q (q (q (w 0x170c1c9837b171a 0x35ec4628641118e 0x8846a586d303ae 0x37b424b8d150c9e) (w 0xb44dd8069161a 0x128424f8b0c8033 0xc1c1bc402d80d2 0x2b04004870b1156)) (q (w 0xffc2a3806f0122 0x3064620892d1d12 0x1b341da88c707de 0x125c316864d0c82) (w 0x13b4328822105a6 0xb9c44989bb1bda 0x1a401680191b42 0x254601406d961a))) (q (q (w 0x11b42388505004e 0x1b445ee831f1766 0x341c559832719b6 0xb9c1108d4b00da) (w 0x37b42768da10ca2 0x1a424b89bb161a 0x25c2013c02d0032 0x9c2b980699832)) (q (w 0x1b624b802d0032 0x16140368deb0769 0x125c00c80270b02 0x9e45e8019805a) (w 0x2d643168b4b0f35 0xb62e183bd15da 0x16ac3ba84811081 0xd9c671854109ba)))) (q (q (q (w 0x1df411083111b1a 0x224c3f582e705c2 0x34a413882750c7e 0x1ea451887fb1992) (w 0x174c3e987cd0f16 0x26ec35384970d72 0x9c2038b0d0cb2 0xc04761406d8b86)) (q (w 0x9c470040b58992 0x372c671413f84f2 0x1c0c3d481a586da 0x4fc69487e70fca) (w 0x6ee20386b9016a 0x1e9c4ef84e10d01 0x267c69484bf0fc2 0x5c40b786eb027e))) (q (q (w 0x1b41dd83c10376 0x2c3432c84970d72 0x49a036c5c3004e 0x277c29a831709c2) (w 0x692093c6150fc2 0x2d20d2c17104f2 0x49c29d40b582de 0x20343bd84bf0a82)) (q (w 0xeec0d280b50dee 0x1ea42ea85d3002e 0x1f843f28703102a 0x182403686150fce) (w 0x19d433885e90d62 0x22fc5bb84310c9a 0x125c35c85c3005a 0x101c4dd86a7161a))))))) (q (q (q (q (q (q (w 0x21aa016c8c1004e 0x32ac43f898d02ae 0x15fc44982e7074a 0x2e2445f86d30e96) (w 0x9841108b7715b6 0x1adc327864d0686 0x196435386710cee 0x2c3446288c7005a)) (q (w 0x309a036c4971376 0x1b205ac9971842 0x328c28b8b630d96 0x2d41d783b107f2) (w 0x6424b88c7005a 0xb64628b0d1376 0x2fa43208b991841 0x2c344dd8497005a))) (q (q (w 0x39dc3588bba805b 0x26ec24b864112a2 0x1ac462c406d961a 0x49e58689bb0ce2) (w 0x22fc0138aed1181 0x24dc0f28dee834b 0x13f4369879f0afe 0x98443f879515b6)) (q (w 0xe7435b839f1126 0x9c58689bb0736 0x2d8a0ddc8bf092e 0x27541fc81bb0d96) (w 0xef40d280b50762 0x19345c08b77117e 0x1b446381270c5a 0x125c462802d1156)))) (q (q (q (w 0x9c58689bb0032 0x19345bb8ed0805b 0xb42fe8ab312a2 0x2c344dd8019092e) (w 0x1b600c8dfc805b 0x13ca05ac39b1155 0x189c428412786e2 0x125c27983a306ee)) (q (w 0x230400c8c6d0566 0x1c07780f318c2 0x49c455830f0616 0x29ac3368ce105a6) (w 0xfd44dd8b0d092e 0x9d40c840f3805a 0xd04081893f04d6 0x21fc655822104b2))) (q (q (w 0x1b3c1d182a50d66 0x19b467082d309e6 0x31b4586849714d6 0x3cc00c802d07ea) (w 0x1e3205ac0b51376 0x178422f88c51326 0x189c46385c9080e 0x9642a883731182)) (q (w 0x13cc15282211692 0x33841698477004e 0x19bc24b8a6b0cda 0xfd463689bb161a) (w 0x2d444b8019005a 0x9ac5b8868281e7 0x231c42686270b82 0xe9c64c88c10e82))))) (q (q (q (q (w 0x1b3c1528689072e 0x3cc45582fd09e6 0x6463680b5112e 0xacc1fa8477004e) (w 0x2c343368ce105a6 0xb453584971376 0x125c3368ce1163e 0xb45358b0d1376)) (q (w 0x23140ae88c0816b 0x26ec24b8cd7132a 0x3ce23b8027161a 0x694093cd5d1189) (w 0x1e1451886150b82 0x64460840708be 0x2fa44638477004e 0x3cc3168497094e))) (q (q (w 0x26ec5ba850d117e 0x28140168b0d016a 0x2dd425384e517d2 0x29ac5868019092e) (w 0x1ac433940f3805a 0x3cc25984490d9e 0x26ec00c8497016a 0xb41fa8a6b161a)) (q (w 0x18b45768126816b 0x231c28688bf004e 0x129c5f48a051182 0x2dd4272801914d6) (w 0x125c4dd8b0d005a 0x125c0168b7507be 0x129c5f485c9161a 0x125c05a806d01e7)))) (q (q (q (w 0x125a036c02d161a 0x2d6586802d01e6 0xb841728ce10441 0x3ce58689bb092e) (w 0x3cc33986b116d5 0x224c05a84b30892 0xb453583f500da 0x6424b89bb161a)) (q (w 0x2bb45bf88c4805b 0x22fc00c862d0cd2 0x125c5f488c7004e 0x2304590802d0946) (w 0x14745f485c9140a 0x16e400c84970a16 0xb2036c02d0946 0x139403640b583b2))) (q (q (w 0x44444b406d816a 0xbac10940b590aa 0x88446286010cee 0x18b4327838b15da) (w 0x7cc4558b210da6 0x13bc3cb89af0a82 0x101c0368aad0a3e 0x22fc26188c7004e)) (q (w 0x2fa450288c10a16 0x6427683b309ca 0x3ce016851d092e 0xe6c45581f31455) (w 0x2c84369862d06f6 0x101c0368aad09de 0x179c11e8893118e 0x2d42e48c11076e)))))) (q (q (q (q (q (w 0x2d64462851f181a 0x142c45f802701e6 0x13945f48a051182 0x147424b801909da) (w 0xdb2079c3b3005a 0x2dfa093c29d052e 0x6461da892f07f2 0x14ea0d2c57316c5)) (q (w 0x18b44d78b210aae 0x2d6457684c30f2e 0x22fc0d288c1080e 0xb424b892f118a) (w 0x6964638019117a 0x6420ddc58516c1 0x6ec5f481a50b92 0xb40798019092e))) (q (q (w 0x646016890501e7 0x125c0c885851841 0x1b601680f300da 0x22fc5628b9d10d5) (w 0x161429388550a26 0x37ac4db851d076a 0x292424b802d00da 0x646768b7f0d62)) (q (w 0xb403689b70a26 0x644098cd481e7 0xb44db8513117e 0x9ea0c8c40700da) (w 0x288c14b800f01be 0x176401d859d0c36 0x235c2e183bd15da 0x28a43e8878911e2)))) (q (q (q (w 0x26bc2a087fb0f36 0x101c26184fb0f2e 0x197c57688c4834b 0x24dc0798191034a) (w 0xacc00c84fb0f3e 0x22fc26186110b92 0x1b401689b70a26 0x3cc0868a4881e7)) (q (w 0x149c42a8513117e 0x3ce036802d136e 0x64610384ab0b7d 0x26bc09881730a81) (w 0x335438787850772 0x9dc24386f108be 0x389c6fe883b04ea 0x184421880191192))) (q (q (w 0x130c0798893080e 0x21fc0c8810f020e 0x215428988bf021a 0xed424b85850a4e) (w 0x1b44db851d1bd6 0x256c3694107805a 0xe7c5bf887f0d62 0x161428980190d72)) (q (w 0xb46f5851d076a 0x22ac24b806d136e 0x1724079889304ea 0x1e5c4d785410c22) (w 0x22fc261810709f6 0x1b401689b70a26 0x64465b410f880e 0x6432f8e2708be))))) (q (q (q (q (w 0x26dc28e83b50b0a 0x125c016806d1bd6 0x28a408786191192 0x41c27d879b0f12) (w 0x26dc28988bf0986 0x101c308802d00da 0x246a083c0f31126 0x144c45f80191bfa)) (q (w 0x224c203802d136e 0x1b408388c501e6 0x32dc0ac8716821f 0x64443581e510fe) (w 0x149c00c810f157e 0x37ac28e83b50b0a 0x3cc4498407092e 0x22fc08388c5077a))) (q (q (w 0x1b401689b70a26 0x41e2ef881281e7 0x215400c898b076e 0x78c30885c90a4e) (w 0x1d5436786b11b2a 0xed42c280f31182 0x22fc24b8deb0a3a 0x1b401689b70a26)) (q (w 0xa41db845c821f 0x26a43b082230f12 0x86c17e89ab006e 0x2424380b5112e) (w 0x20ec1d188ab072e 0x7440e9874d0312 0x232445f85270322 0x28b45a8841d07fe)))) (q (q (q (w 0x1d740d5815506f6 0x144c3aa86d51b2a 0x26dc28e83b50b0a 0x125c016806d1bd6) (w 0xdc087887e806f 0x37ac1da875d02aa 0x26dc07988c10a3a 0x11aa01bc02d00da)) (q (w 0x1e5c51487fb0bbe 0x22fc08684fb0f36 0x1ac42e4852710aa 0x161428987550d9e) (w 0xb46f5851d076a 0x43e03689b7092e 0x20ec243810719a9 0x1cec087887f0322))) (q (q (w 0x12ec2a484d7000a 0xffc36786b1006e 0x642e48b510eaa 0xed42c28513117e) (w 0xb46f589b70a3a 0x125c07988c10c22 0x167201bc06d1192 0x2d444b85c105fa)) (q (w 0xe7c1d18b7f1156 0x37f4243815d118a 0xe940c888931076 0x232445f85270032) (w 0x2d4c46086cf0d62 0x144c24b85850c8e 0x37ac4db851d076a 0x1b40138037118e)))))))) (q (q (q (q (q (q (q (w 0x2b1c4354019805a 0x1e7c49b8ac515e6 0x21fc086895b181a 0x1b545a988c10032) (w 0x9c01b88c70c8e 0x22fc42a83b50b0a 0x37ac28985270a3a 0x1ae4016806d136e)) (q (w 0x130c27f4019892e 0xb67108896804f 0x29a01bc2fd1155 0x14f2036c1e1074a) (w 0x82c43540a7960e 0x41e1ce88aa81e7 0x230a087c64f1729 0x1c40e541319ca6))) (q (q (w 0x22d44c7889482bb 0x130c29e41739aa6 0x6964cb86d28313 0x13ca0d5c9170f6d) (w 0x10fc55541bb8c82 0xa8436a41d18c46 0x74e3278a131c9a 0x75634189df1051)) (q (w 0x75e54b83ed0bbd 0xf1a0f9c7f50db9 0x13ea103c7730986 0x1e7427f4211821a) (w 0x73c27b84628427 0x1cb453c42158f16 0x97604181ce847b 0x15040e7845b09fd)))) (q (q (q (w 0xa26250867484f7 0xb2667c8c3b1be1 0xbe017812b12b9 0x1c04183c0191279) (w 0x19da193c1c9062f 0x129c06943578c02 0x3dc0da437180c6 0xc96192832a86eb)) (q (w 0x209a195ca290db9 0xdde31786e1122e 0x25ba1e3c2ff0679 0x25467a43df840a) (w 0x11cc20a8c5487db 0x25c2216c93308e2 0x11966cb84318a4a 0x14fa233c4830b6d))) (q (q (w 0x19fc2a0446b8abe 0x125e10f8dd28903 0x24f2164c20b0591 0x29ac36a44c98f16) (w 0x171c30089510c82 0x301423944f78b92 0x254239451d8bc6 0x16064e38d268a8f)) (q (w 0x32a22cac4070a81 0x165e26187a5130e 0x27e22ceca931189 0xdb401e800d04e2) (w 0x24f43808acf0396 0x1dea2d5ca7912ca 0x247a23dc47f08f6 0x11aa23fc6e30ad2))))) (q (q (q (q (w 0x39ec49e446b82c6 0x20822dec3bd0b63 0xfbc5ee45e38d16 0x153a300c47108e6) (w 0x29e2304c54b19b2 0x25c300465b8032 0x197e24f85bf093e 0x2212195c32b0c35)) (q (w 0x19a660884fd11b6 0x19b624f8525193d 0x19be6cb85250e09 0x21fc40f8c7112fd) (w 0x6439588cd1196 0x26bc3ce8a6c8d63 0x29e449e88c1117e 0x149c28a80190d62))) (q (q (w 0x25443f88930aae 0x197c169896f00de 0x127c2388d970cde 0x38d4461465f8cda) (w 0x1ace546872a8d63 0x1ad610d864f13a5 0x356a365c2fd14f9 0x1b8449e46cd92ce)) (q (w 0x1c2653184fc8de3 0x187c146470b8222 0xa3616880570546 0x1892387c6431539) (w 0xa32150c6d50542 0xa2423884730bba 0xe8417380971a82 0x18bc44d42898942)))) (q (q (q (w 0x265c3c08a1a851b 0x370a24cc4991402 0x10fc59c45dd8842 0x1c560858e028e27) (w 0x25da38bc42111fd 0x82c2df472d875e 0x5f40d9473b8b12 0x147c2928bcc8e83)) (q (w 0x6b60d681ae8e97 0x27aa062c0c70189 0x118a063c6b70d36 0x26245ea41af8106) (w 0x29ac6d0474d823a 0x7562e181d48eab 0x13ea3aec483105d 0x343427d47619342))) (q (q (w 0x1dc641489871302 0x9a3b9cabf1209 0x3aec45f4027877a 0x1e0620f86268efb) (w 0x3a1a3c2cceb110d 0x78c5de8cab0302 0x78c0648caa8f1b 0x1e5e75389448f2b)) (q (w 0x14b23cdc48708c1 0x290c27789d503b2 0x44427e41d99af6 0x1e7e0018e648a5b) (w 0x1e9623a843f08e5 0x16fa366c6cd0fed 0x1a624e8e1700d2 0x13e23d3c09708e5)))))) (q (q (q (q (q (w 0x127c41d47bf8976 0x22fc5e788c08f9b 0x23123e7c8c7118a 0x75600c88c703aa) (w 0x11d23e9c57b1785 0x28605083d7082a 0xf5e1d8869b0349 0x1f861d884cd18c1)) (q (w 0x36523dfc3bd0f7d 0x1f9670b84ef147a 0x20ea3f3cbdf1779 0x1ffe435887f03ce) (w 0x32ba401c1410d61 0x1b8c65642838506 0x202e2bd8b608dc7 0x25ca406c2eb1689))) (q (q (w 0x7fc75648218b12 0x119e3748466904f 0x268a060c6e70181 0x83c32f482f938a) (w 0x17e652d85f88cbf 0x1d2a012c0190049 0x7b46f4474b8a4e 0x21463708df883db)) (q (w 0x3aaa44dc6e51261 0x13d433448d78412 0x238637489148cd3 0x302478c0191cc1) (w 0x1b9466740c18d4e 0x244600c8d668dcb 0x178a0fac21f03e9 0x1ba471c45e38dbe)))) (q (q (q (w 0x1ba62898cca8dbf 0x28f248ac0191b99 0x6473845b98b72 0x24c61ed8bfe9237) (w 0x11c249fc93318bd 0x31ba4a2c8ff180e 0x1d1416e49598706 0x2fa450242dd8e4a)) (q (w 0x385c5aa84a309ca 0x1340288ba68947 0x19d4718867092bb 0x746652864303a2) (w 0x227642c810b1139 0x6740cb80490379 0x25be71181b692cf 0x16524c5c34b1239))) (q (q (w 0x1340ce459582da 0x10be028842e931b 0x2ef23c2c785123d 0x2baa4c9c1e30372) (w 0x1c040e5499583a2 0x117c6588b2a9343 0x26a674981ca9347 0x221a4d8c1250c79)) (q (w 0x1cc3cb47858f0a 0x230445e883b1156 0x221a4dbc87f0032 0x640d548d191a2) (w 0x26ee09280f48357 0x13e24b3c967036d 0x108c72c49c1877a 0x1bee28886fa938b))))) (q (q (q (q (w 0x189a4e9c3a31955 0x29ac61249d79562 0x39bc2d749e189da 0x30e06188c293d3) (w 0x357a4f5ccb31191 0x27d62d985b708fa 0xf2c500860d14c9 0x47c08b89f88c1b)) (q (w 0xb8c1104a158692 0x61467f42e385be 0xdde3458376944f 0x33da4abc43d12ad) (w 0x3dc3a0466d8cda 0x28ae55f892e8e83 0x1f762c481df0fb9 0x248a51bc5fd13c1))) (q (q (w 0x155c40f492385fa 0x28f61528d2c9477 0x292603a82d919dd 0x23244628c131195) (w 0x101c22f4a638032 0x564574886894e3 0x16020acc86d1162 0x8522c0c0191c9e)) (q (w 0x9d461142158e02 0x26ac50c8c8e90db 0x1d8a50cc7fb12ca 0x168c42a476385ca) (w 0x28a430a45a3917a 0x230446384070dba 0xff469b4a7b8032 0x1cfa546c8c91076)))) (q (q (q (w 0x351a549c27300f6 0x10ec30a4a9d822e 0x93c2ea44338866 0x1924150443b84ae) (w 0x335c2248a428543 0x1c3e1d9870e953f 0x230a0e8cb3703a1 0x228a555c8551a32)) (q (w 0x9d449d4ab1999a 0x2b164058be89583 0x2b1e5da8eb90769 0x1cac49b8907020d) (w 0x42c2d488030032 0x5d2564c855112e 0xcec39e800f0076 0x1d4c4a581c901ae))) (q (q (w 0x1ab440b89370e1a 0x2544466868b0dc6 0x200c00c85b708ee 0x41a06bc10b0b52) (w 0x41e08587530e7a 0x33d441d8c451781 0x23244f589430842 0x11dc2ab85e901ae)) (q (w 0x205c2db85b30d5e 0x2b2446081070f82 0x291444b88cb0032 0x35e42a85a91006) (w 0x138a083c0190e55 0xcec007807707d6 0x252c0e48147028a 0x41c49b870d0ea6))))))) (q (q (q (q (q (q (w 0x642db85b30872 0x6ac08585a91006 0x225c42a80d71126 0x30ec4b940d7948a) (w 0x51e3c58462828b 0x2baa1f5c73704f9 0x34fa231c6411622 0x9665708cd704b2)) (q (w 0x3af2271c5eb1c65 0x2302371c83b0592 0x1c3603781551a22 0x4745ea81c9120e) (w 0x250e0dd8950902f 0x21fa40bc8171155 0xe1440f40d781ae 0x40419481b89297))) (q (q (w 0x16da080c00700b6 0x230c098861b174a 0x11dc24f83ff04ea 0x35b423a88ab1126) (w 0x170400c839b0742 0x2441ec82410bce 0x834556461b997a 0xaac1104973893e)) (q (w 0xbc0da896706a2 0xac10480ff02a6 0x1f8a0a9ce070256 0x394c08687c513e6) (w 0xaae43f801910aa 0x230c15584ed02a5 0x23040b6809112e6 0x26020a9c87f1156)))) (q (q (q (w 0x365c4618bbd0bea 0x43470142ab8032 0x21fc00c885503ca 0xaac2ab85608f8b) (w 0x55c00c88c10f8a 0x2312155c87f10d6 0xffc30d82751b56 0xaac68884e7118e)) (q (w 0x24445f80191a16 0xe8444988ab0746 0xffc39c42ab8736 0x186c13a88c51b56) (w 0x54c2378b65118e 0x24445f80190762 0xe8444988ab0746 0x36aa0a9c2ab0736))) (q (q (w 0xffc20b88c704ea 0x276c54383b5118a 0x224c0a989331816 0x2441cd83a11156) (w 0x2f620a9c0090032 0x19cc23a82ab8bd2 0xb4c1fe862d07fe 0x170c4a38ce91b56)) (q (w 0x150230dc01904ea 0xffc3e2c4c302da 0x11bc5dc89739182 0x22ac45f861b118e) (w 0x172c2e3883b00e2 0x1f444bc893d0f52 0x224c00c86dd1452 0x2ee421089728c37))))) (q (q (q (q (w 0x274c49049739156 0x19d407684771186 0xb4c1fe862d07fe 0x170c4a38ce91b56) (w 0x844b988c704ea 0x1ea44bc8a290c36 0x642e3893d0dba 0x1c41cd88ab117e)) (q (w 0x172c1d1887f1076 0x139a30dc3a11126 0x1e5c0e588c102aa 0x362442a49738032) (w 0x1c044b981eb13a6 0x224c0388019127a 0xe8c543887f1076 0x240a983a11156))) (q (q (w 0x393c2a049738736 0x108446084c302da 0x22fc00c897307fe 0xe8c43f839b1156) (w 0x9041ec85e70b92 0x54c004861b118a 0x23241fe8a4a87b3 0x7ce0f986668c37)) (q (w 0x22244428bcf1115 0x24f44908d4e910b 0xc00283d892e7 0x292e3ce84fa93b7) (w 0x276a556c3a30261 0x10545fd4ac98a26 0x4f43ad8a8716ee 0x2dda3adc00513b6)))) (q (q (q (w 0xc1ec875b0926 0x123c490475b800a 0x4f463b893f1076 0xc1ec88c91186) (w 0x1d6c5648019000a 0x2ab428d89da827b 0x317209ecac9027a 0x2444bb89330e26)) (q (w 0x4ac63b81e30056 0xd461a88e0e8eb7 0x24cc07f84ed0189 0x2ea403082a50196) (w 0x3fc1e7852a927f 0x88411c802f0052 0xe8c5de8351127e 0x274c048802b0eb6))) (q (q (w 0xa6095813d03c6 0x230c41d87431191 0xa60148aac879f 0x14ae5de851503c9) (w 0x14960f285251779 0xc2409b8159014d 0xe6c0cb40a785e2 0x130c0a680a701ea)) (q (w 0x135446588c101a6 0x147c2938705089e 0x22fc0f1852512fa 0x197c091849f0a56) (w 0x7945de8465119a 0x7946cb85570ffe 0x162053c7ff177a 0x295c20c805f00ae)))))) (q (q (q (q (q (w 0x12c23840578116 0x54c045865f019e 0x2ef40f1849f014e 0x16629587ff03ca) (w 0x17e1db806f0e99 0x16fa053ce150c49 0x21c0f041539b12 0x8c619419782f2)) (q (w 0x8e63f8c8317b6 0x241a184c7a50769 0x7fc0cb44198216 0xc261ea8308832f) (w 0x159c6af8a73081d 0x194a227c7830aba 0x12ac3ee858300c2 0x13562c485bf157e))) (q (q (w 0x149667c87051be1 0x160e6c885711209 0x3772329c5dd1065 0x1d3636e871b1452) (w 0x1d6e1c7864f0da9 0x24842ac847d0ef5 0x24f43de8e8d1302 0x20ce6d085be8fbb)) (q (w 0x59c56780dd0a81 0x13f2483c93d0f52 0xd2c19d493f877a 0x2a1e6638a1a93b7) (w 0x9ea0ddce670375 0x36da13dc4c5022a 0x12445f241bb8376 0x13160b681ce8923)))) (q (q (q (w 0x288a556c16310d5 0x13043434a2387fe 0x1fac375877505f2 0x197431f87ef0fd2) (w 0xfc008829b04aa 0x343c1608c9307ce 0x1b743e8872b1322 0xcac21b8a790ff6)) (q (w 0x17045ff42f98b86 0x1cae34588608983 0x3322306c3b10c19 0x170c47144c98992) (w 0x1b841c28a768fd3 0x366c29a823c8dc3 0x1fae34582fd103e 0x14fa430c2e71a81))) (q (q (w 0x267a22ec45d0b5a 0x209a2adc5590ab6 0x13c408045ad8202 0xfca080c179104e) (w 0xf2c2a343f380c6 0x386a413c933076a 0x9d46c148e38b82 0x8f2567c2fd1593)) (q (w 0x2b5e17e86cb159a 0x2b664478831110d 0x2372373c6e70b6d 0x2d6a46ec85b0222) (w 0x15cc2514adb9cd6 0x42c42a44a380d2 0x2bae2b9854e95d3 0x34a2576c49d08e1))))) (q (q (q (q (w 0x147433b4af38b86 0x2bde6f985e08a3b 0x2c361be82f706d5 0x131250cc5571431) (w 0x180c6e844c58106 0x2c560398df49623 0x24f2524c4871491 0xddc464493d9342)) (q (w 0x2b7a4d0c8cd118e 0x245c53b89a5103a 0x149446085630032 0xe1443f815703c6) (w 0x7943ff8465119a 0x25f256fc86b177a 0x149c46589a116a6 0x26bc56e852b1182))) (q (q (w 0x245c53c881d12ca 0x1194466838515be 0x21ac5de81e50ffe 0x20c49e4a798032) (w 0x29e4455493d8032 0x7ce00c81f294f3 0x64261868b1721 0x5ac204854095bf)) (q (w 0x9ee0b3827a8813 0x117a2cec59d1191 0x2d9471e49f793ee 0xae43594b2b8846) (w 0x1ace00c86cb05fa 0x16ca2dbc0190b6d 0x6435645b38032 0x1abe00c86ae8d5b)))) (q (q (q (w 0x1aaa354c0190d51 0x6433246ab8032 0x198600c86608ccb 0x198a364c0190d91) (w 0x6436246638032 0x16d600c85b48d8b 0x1b1a2d7c0190b5d 0x6433346c78032)) (q (w 0x1c6e00c871a8ccf 0x29fa4c0c0191301 0x645404a7f8032 0x1f8e00c87e29503) (w 0x245a3f8c0190fe1 0x6448e49178032 0x2c4e00c8b12923b 0x1b72414c0191051))) (q (q (w 0x644d346dd8032 0x29f600c8a7c934f 0x20b256ec01915b9 0x64490482d8032) (w 0x1b6e00c86da9243 0x247a59cc0191721 0x6453b491f8032 0x1e6600c879894ef)) (q (w 0x1ff25a2c0191a85 0x646c147fd8032 0x85e00c82169693 0x324a5a5c0191b55) (w 0x644c74b598032 0x1b0e00c86c2931f 0x1de22d3c0190b4d 0x6461147798032))))))))) (q (q (q (q (q (q (q (q (w 0x1d3e00c874e96c7 0x366a0f6c01903d9 0x644f74b718032 0x2dfe00c8c3093df) (w 0x1eea5c8c0191c05 0x6439f47bb8032 0x48600c81208e7f 0x15824d2c0191349)) (q (w 0x640b945618032 0x1b2e00c86ca82e7 0x1c522d5c0190b55 0x642de47158032) (w 0x2e5600c8c528b7b 0x329a195c0190655 0x643b84b998032 0x2e7600c8ea88ee3))) (q (q (w 0x8f22d8c0190b61 0x644ac423d8032 0x26a600c89a892b3 0x3ad24f4c01913d1) (w 0x644c54ba58032 0x1e5e00c87969317 0x1e124fac01913e9 0x6454947858032)) (q (w 0x21b600c886c9527 0x25ca3eec0190fb9 0x643a649738032 0x241e00c89068e9b) (w 0x132217cc01905f1 0x643f544c98032 0x2b2600c8ac88fd7 0x2b5a567c019159d)))) (q (q (q (w 0x23dc4e140198032 0x270e10489cc91ef 0x21fc4558a9b118d 0x27ac53149cd9182) (w 0x230457988bc94c7 0x2d141b64a9b918a 0x2b5e0b18563070a 0x2dc25a2c1550d95)) (q (w 0x19346804ba782aa 0x35ba5d5c6d50da6 0x1b125d9c6dd0b86 0x24844614bbb8cf6) (w 0x22dc36d88b49783 0x339418e823c9787 0x2f36083870305ee 0x676072819d0371))) (q (q (w 0x22dc45a8e331129 0x225c17e81d497b3 0x231c719889697b7 0x27ac2644be7918a) (w 0x7a44454beb917a 0xbf45d24bff90e6 0x73e03f81ce9803 0x1ea43de8d3d0b3d)) (q (w 0x16145f6459f860e 0x300e2ab898097db 0x38ea603c62d0d89 0x15a44a54c0b875e) (w 0x1ce639c8b509827 0x30561d9841b16a1 0xecc20d857b16a1 0x279c4ab86c496a3))))) (q (q (q (q (w 0x3a426b49578d16 0x30344c388289837 0x308e0a680ca9843 0x54a612c2a50731) (w 0x34d2613c20b1aaa 0x157448f4c318836 0x1aee35d891e98a7 0x155c2b985b31185)) (q (w 0x2e7a62ac9170f6e 0x30c62a4b9f895a 0x193c4cb8607173e 0x154a62ac57f0ae6) (w 0xbf45b8868502aa 0x1a2474d843f1156 0x181c57f882913be 0x1d6c32786d506f6))) (q (q (w 0xa943398c551406 0x154e3278c550daa 0x154c69682a50d69 0x128c1d28bbc8ce7) (w 0x36ec45f468583c6 0x28140aa8bfd1356 0xe9443f8c610c12 0x280c27488930d0a)) (q (w 0x231c66383b50ffa 0xe3c1bd880b05fa 0x193c33983f7072a 0x22ac2a98d2d054a) (w 0x18262a98d2d071e 0x13a44558ba718c1 0xfdc3048a87076a 0x34b41bd838f054a)))) (q (q (q (w 0x154e32785531016 0x34b2304c2fd0479 0x28f433c4673872a 0x13b45f683b507f2) (w 0x287c501864f14d6 0xe3c2a24685843e 0x1bc4c746b5843e 0x129c4bb8aaa8eb7)) (q (w 0xe5432780c318a2 0x1a1469681e315b6 0x33c01984f28d0b 0xba4043805d0192) (w 0x1b5c435405d8c9e 0x1ff41a944f39182 0x171c17e8b711c56 0x224c08387031156))) (q (q (w 0x379c1bd8553074a 0xd4e342838f072a 0x78c6c889ad183d 0x1b5c1a98bbc8daf) (w 0x22fa1a9c685072a 0x19446184f312ee 0xe7c455828f0562 0x2ef40f183a500ba)) (q (w 0x6ec555865b135e 0x154c1a980c305d2 0x181c5cf405d8c9e 0x19458c810e80cb) (w 0x2e942a140658c9e 0x2e02147c1b902aa 0x1940fb88550b1a 0x335a158c68500ba)))))) (q (q (q (q (q (w 0x231c5ed828f054e 0xac436c8b970d12 0x193c19788ab05fa 0x1740328cab073e) (w 0x230c0f1868506a6 0x36fa02ec6850dae 0x34fa032c3950c9e 0xa3e10d8cd705c2)) (q (w 0x20a44c0898711b9 0x16345bb8b81117e 0x154c032810f0aae 0x263a02ec67300ba) (w 0x74c5f4406580e2 0x17a4535867083a7 0x1b541ce889317ce 0xcbc0e988ab071e))) (q (q (w 0x20a440a85c70c9e 0x1b443448bda83a7 0x2dc4135837b1426 0xcbc46081630d96) (w 0x74c2e385530c9e 0xa3a0b1c05d10d6 0x1b4469686891652 0x2ab446041d38c9e)) (q (w 0x74c1bd89ab0563 0x58c02e832f05fa 0x20a44ef81070e06 0x12a45e941d38aa6) (w 0x379c2e489430daa 0x193c14785fd1566 0x1ad40e988aa85c3 0x193c197816305c2)))) (q (q (q (w 0x16d202ec05d0aa6 0x1edc2da41638f7a 0xb8631c86c883a7 0xcda1a9c4890b5d) (w 0x34a19cc3391ac2 0x29b2254c2e900c2 0x22fc183879d0f52 0x4c446083b50a32)) (q (w 0x16342bf858b0aae 0x31f2279c87f177a 0x1acc5ce455387de 0x18e661088c08c0f) (w 0x18e2338c753020d 0x1bfc45f832f016a 0x19ce2c481310afe 0x269c3438e5d118d))) (q (q (w 0x26cc4f889690976 0x277c45e88c10aae 0x32a342c3a51052 0x21c02d86b587f6) (w 0xfd444b82fd0d0a 0xe7c45588270746 0x215446183b503ee 0x162c2c481e30262)) (q (w 0x7de339858d0afe 0x22fc1d180b51841 0x79435c894f125e 0x7dc55585850b52) (w 0xafa218c43103ef 0x3614379822505ae 0x35243414673838a 0x8ac19e46858b8a))))) (q (q (q (q (w 0x10c62188bbc8daf 0x1e6c2e885e51189 0x26443c585e911ee 0xff4083830703e6) (w 0x20ec24388930cb2 0x1f9e57587e68dff 0x2ce246ecbf10d51 0x156a47bc4bd09c2)) (q (w 0x5544d44207840e 0x26ae1738a9e9287 0x1baa3cdc3b70f35 0x5c436549ad920e) (w 0x23042ae88cc9407 0xc2e18f830a947b 0x200254fc9df1051 0x2394476416382c6))) (q (q (w 0x23b6261823c91cb 0x18ea556c9a11195 0x233231dc5c50eee 0x1afc11e47779472) (w 0xbf42618b710ac2 0x2b6e3178bb29473 0x1b72594c29704f9 0xb640324b9f8f12)) (q (w 0xb665df8caa80cb 0x183630689351881 0x6d249ac4770cc9 0xc9a025c04b00aa) (w 0x84c1834afd95fa 0x2e9e1048e868427 0x2f023bbc7771155 0x20fc2da4bbf88ee)))) (q (q (q (w 0x11dc629483f9082 0x78c0258bbc9083 0x1414287892c8097 0x2f4e4c881068a0b) (w 0x15f61d9857d09b1 0x11820e8cb7303a1 0x30ec5aa4bed890a 0x36625f8c3b3075e)) (q (w 0x56c3fe86eb06fa 0x8ac60082fd02be 0x4444ed415f844a 0x27de4fb846093b7) (w 0x1d0a280c50107c1 0x2f8c5bb41ab8356 0x2d940bf81b68e87 0xf545da8c4097c7))) (q (q (w 0x1f4436e4bb58842 0x1246248892e983f 0xc9a2bbc57715f1 0x29ac4b64c4182aa) (w 0xf54285892c98a3 0x1e40b581ca925b 0x31560828d3282d7 0x72438d8167164d)) (q (w 0x4c43ee816b18aa 0x24dc43f88c310aa 0x9241954167820e 0x2dd433a41c98c22) (w 0x9d420381c88fbb 0x16062c088be964f 0x2c042108dc91ae9 0x154462281949603))))))) (q (q (q (q (q (q (w 0x315674a84fa832b 0x215441d81eb10fd 0xf543f888be83d7 0x4d474c4c59876e) (w 0x20403d86ea826b 0x3176081895298b7 0x7fc6074c5f917e 0xc5418e88ec981f)) (q (w 0x17c62f886a898d7 0x387a231c4631605 0x307c2ea4c6f872a 0x5ac6c2855a983f) (w 0x24844c0870108fa 0x118c4ca455b860e 0xf461fc83d088c7 0x211a4cacb9f1d15))) (q (q (w 0x7a40f388eb0cde 0x79e43a888d10be 0x211e2d884591241 0x1f7a42fc11d0e35) (w 0x251a02fcd1100be 0xb4c069487597a6 0x13441da48eb88ee 0x2e7e5b2854f182a)) (q (w 0x80e101809503c1 0x320c58ec4bb1639 0x276e11689da97a7 0x305649785850b7d) (w 0x562144c39d0511 0x6fc02c4159837e 0x31c66ef8d9080b3 0x2e624d1c4551345)))) (q (q (q (w 0x60c2734b9983d2 0x20ec0d588c298ef 0x21ac18b8e908357 0x31f643f83179156) (w 0x11c423b89d31781 0x274e122842315da 0x27fc1118c7f09cd 0x1c4e9806f009a)) (q (w 0xe8408389911126 0x22ac2e488c70846 0x18342728c6493a7 0x1bf44e9460d87aa) (w 0x1e7c27349d38c1a 0x3196211800709ea 0x1b8e65586e30ffd 0x28842f482490ba5))) (q (q (w 0x72c4e2855110e2 0x1c0440a887f0dc6 0x26423483071052 0x2994122806f009a) (w 0x108c4e98c65117e 0x30c5e04469876e 0x11dc50084cd1656 0x29941228aed08e2)) (q (w 0x108c4e98c65117e 0x11b416c8bbe90e3 0x21c404c846901da 0xe6c21180070006) (w 0x22ac3dc886a81db 0x11dc31688c3119a 0x295c3da87ff15da 0x1bf42738183009a))))) (q (q (q (q (w 0x17741d185c70c1a 0x108c003824501da 0x11dc15a866481db 0x189c67a8e910c5a) (w 0xc1c3fa88c70e02 0x21ac68f8b6310da 0x232445588cd10fe 0x3b421183a11126)) (q (w 0x13402981550eee 0x197c0674469831a 0x2ef43ff81e5093e 0x1240c6846903c6) (w 0xddc4474049809a 0x794448888b0a4e 0x34441d181e7177a 0x2643ff446980b2))) (q (q (w 0x3b607684690116 0x3b4037809918f9 0x2d8a076c7770092 0x108c640446982ae) (w 0x12602480ed0c1b 0xf2c076c3f508d9 0x1c2738423138a 0xe6c02481830846)) (q (w 0x265c72d80ec8093 0x1c27385510fc2 0xb3a076c0490846 0x2322167c9970796) (w 0x280449980a30356 0x152c266852b14ae 0x1241d18423059e 0x1ce4076804d0306)))) (q (q (q (w 0x23fc4cb41ab8846 0x108c076804d0356 0x91c36a40498092 0x265c2668945145a) (w 0x60c1ce88ff143a 0x108c527804900a6 0x225a076c09b0006 0x91e45581ab96e2)) (q (w 0x2ef43ff866d03c9 0x55412343cb83c6 0xe74076865f8eee 0x108c64081830092) (w 0x60c32f40ed8136 0x26243b6439d8326 0x1241ce466d823a 0x108c04d88ff0596))) (q (q (w 0x108c04d8c8101da 0x11b41fa895c8137 0x3144280860d0846 0x155421180030aa2) (w 0x1c440e940ed8846 0x17e02f8bd508ee 0x108c00380ed09cd 0x74e2e385dc81db)) (q (w 0x221c432847f1121 0x20dc36d88428597 0x1c04165815d108a 0x28042668a1d060e) (w 0x11c437683b708ee 0x11d4576883511fe 0x1242118003048a 0x634026818302aa)))))) (q (q (q (q (q (w 0x26c44981d301da 0x1e0c318840e873b 0x225437b8ce90656 0x2ac445188a510ae) (w 0x196c518811d022a 0xdec16786d4881f 0x33a41b688a90c5a 0x228c42b89dd112a)) (q (w 0x1340c181551562 0x196c51881070e06 0x74c02480ed0326 0x1b6a167c09b1126) (w 0x8b437b85ed10de 0x300445c88b517b2 0xb3c08988c706db 0x72c006840f117e))) (q (q (w 0x20a41938701102a 0xe42998455060e 0xe7404d889302aa 0x124076819303a6) (w 0x222c600887c859f 0x1e7c076440f90f6 0x8b41e3836c88ff 0x2e7445a88b700fa)) (q (w 0x205408387530c0e 0x2c3433945019052 0x5cc45b887305aa 0x44c08c81c506da) (w 0x205423f84f50a02 0x41c41489910e06 0x103c167889703ce 0xe422a81d3073a)))) (q (q (q (w 0x55404d88930092 0x3b40c681930306 0x7a424f88b28073 0x1acc03888691072) (w 0x2bb441a41d3973a 0x1340c18423048a 0x74a0f4c0ed031a 0x60c238819302aa)) (q (w 0x225c08e809b1126 0x108c01c8a4f117e 0x74e02480ed009a 0x22442e08c851439) (w 0x222c37089df0bba 0x21f460082fd1052 0x7a40f381d310ca 0x55404d8893112e))) (q (q (w 0x23fc0c681930306 0x124076804d0846 0x22443dc888683a7 0x1a1c25d8a1d0ade) (w 0x17043168945153e 0xbf444585dd0c4e 0x55404d88931802 0x11c423b88ff00a6)) (q (w 0x108c024887b03a6 0x21f40c18865009a 0x79e0768193031a 0x215c44a8a1716c5) (w 0x265c25d8a350cda 0x26c4498007143a 0x11d41db88ff02aa 0x293c45f81e703a6))))) (q (q (q (q (w 0x12402684230072 0x2d8a0f4c0ed0326 0x219c44a88a9070a 0xc9a122c89310ae) (w 0x26c0f48245023a 0x74c0c9818302aa 0xe452788bf03ce 0x124076804d0846)) (q (w 0xe461f8ac68073 0x3b4029804d08e2 0x35c400440398846 0x1e437b40498072) (w 0x3b650481e08137 0x29fc183867d1495 0x64e1a581111316 0x74e1f284391d29))) (q (q (w 0x1c6a0f3ca6b17c9 0x18042df41e9908e 0x62c0bc8776848b 0xb3e10285248317) (w 0x232443f8b151075 0x15cc581434b918a 0xe762058bf686db 0x103e1b4804106d5)) (q (w 0x108e1c181270d91 0x23220c7c18f118d 0xe540de447f85ce 0x13d62c5839580c2) (w 0x1d3a280c9d50769 0xbe45d9456f8aba 0x17760e28c0c8b17 0xef40a3c147060d)))) (q (q (q (w 0x18361428dfa8c0f 0x1a0a336cc0b158d 0x7d45d745cf8b9e 0x1ef42d941f58bfa) (w 0x2c645d5455f8abe 0x10d448f46738726 0xc1c3c5847908be 0xd5e17583568cfb)) (q (w 0x1182082c1050de9 0x22aa359c8f3119e 0x178a376c8c102da 0x42c2d346fd8aba) (w 0xb7e16f8caa8e23 0xcf2338c67118e9 0x50e17e8c750286 0x1d3e136827313f1))) (q (q (w 0x2d8c13682730331 0x666083870306d6 0xdae42581f110f1 0x1e0e43b81f11091) (w 0x2e723cfc92310d5 0xe5411047b59b0a 0x8b4338439581ee 0x1ee65ff88e88ce3)) (q (w 0x1ed23b7cda50edd 0x89411586f31af2 0xaf415f827304da 0x254a3dac1071322) (w 0x1a2c35445058a0a 0x23a443a88b28fc3 0x14f458381368feb 0x268c33a88c88a7b)))))))) (q (q (q (q (q (q (w 0x6e43c580fd184a 0x23ec1838b21036a 0x2f1c1ff8443088a 0x22f4061857d003a) (w 0x25dc58485150a1e 0x146c0ee839f0e5a 0x14037808d013e 0x37f45f6457d83c6)) (q (w 0x321c1db88c31076 0x1441ac3070f16 0xe944498c33117a 0x15f40f080c302f6) (w 0x298a41bc1e30272 0x2b0446386290c86 0x24ec13588c31156 0x41c4c889170fe6))) (q (q (w 0x322314c893112e 0x2312064c0d10896 0x32416987130c52 0xe9428d897703c6) (w 0x20dc015839f0746 0x4e42be8c330a2a 0xdec512877681a3 0x22ac17e8b71047a)) (q (w 0x12ec643850302f6 0x55406883db0a12 0xe8c0f08897073e 0x4e400281e30afa) (w 0x16e44bf836a81a3 0x6442df8a450f06 0x5ec55588550a26 0x13940f181e10a06)))) (q (q (q (w 0x29144f788ca8323 0x382c2f285130bd2 0x3440c8808d003e 0x4e41ed8c870a12) (w 0x720c8c3a3000a 0x16fa1b5c92f0ae2 0xff415e826b187e 0x41c4c8836b16b6)) (q (w 0x382c497806f03c6 0x1bc1d1817286d7 0xff41cf809d1126 0x2644288870516b6) (w 0x274449836b020e 0x3440468e0b03c6 0x231a04ec01d0322 0x16fa1b5c8ab1802))) (q (q (w 0x28ac252819b0b76 0x225a281c0050006 0x5541cf83a306d6 0x2741d2889303c2) (w 0x5121b5c1e30272 0x5ec6438d1307a6 0x51609c80050006 0xf4e41d81f110d5)) (q (w 0x3447058855028a 0xdac5dc8c3303c2 0xe940c885c70006 0x78c09c809d073e) (w 0x344c1f98428828b 0x140c555817b190e 0x30cc1b58bb9028a 0x2740f083a5073e))))) (q (q (q (q (w 0x1400181e30b8e 0x2760c880d10272 0x2ef4068c72d16c9 0x5162dd809d0262) (w 0x334447341919516 0x1524229862d0cca 0x8400f8b090bca 0xfce1a8822086d7)) (q (w 0x23245dc82eb02e6 0xc2f2836b0b8e 0x1fcc010801f025a 0x152422982a9122e) (w 0x22f408389911612 0x61428d88cb0122 0x1bc169808f1126 0x18c06981450196))) (q (q (w 0xac0f18bbd12ee 0x2740c88cab0262 0x5cc335860e82e7 0x514584854908a6) (w 0x18c06580d30a36 0xac0f18bbd12ee 0x2740c88cab0262 0x30c41c889a082e7)) (q (w 0xaa61bd809d177a 0x1fd41ff8cb11191 0xc1c3e5878b178e 0x88417582a9184a) (w 0x270c0dc80fd054a 0xb4c44988bd02e6 0x34c037808f0122 0x25dc46580630196)))) (q (q (q (w 0x5140f1851b0a32 0x4c4655802b177a 0x32c00e809d0322 0x25dc03181e30056) (w 0x27428a8cab177a 0x24651581ea811f 0x51609880d383ca 0x32aa047c09d011e)) (q (w 0x6460f581738a2a 0x28ac0f242a9813a 0xaa4015836b8262 0x27406942a9813a) (w 0xb4c44d45038a2a 0x841ed80c9118a 0x232c154847703c6 0x2dd446489770a36))) (q (q (w 0x140c65581310a1e 0x1422010c09d011e 0x2742818131025a 0xaa647088c28193) (w 0x22f428d88cb119a 0x143c5ba88c91266 0x23c2818cab0262 0x130459c4511813a)) (q (w 0x233428888c50d16 0x8406484bb0d9e 0x112428d88cb14d6 0x4c42878b7512ee) (w 0x274281808f1956 0x4c4287851b160a 0x2c2a010c09d0a06 0x233415488c507b6)))))) (q (q (q (q (q (w 0x4b400286d51a6a 0x112447d851b1196 0x24cc45e8b751192 0x29ac0108cab0a1e) (w 0x4c45de808f12ee 0x22aa096c09d0a06 0x90425d88970c12 0x17a41ed85e50192)) (q (w 0x1a2c15486a9118a 0x1b6448b88cd1022 0x6f407e812d143e 0x112445e88c90042) (w 0x232c5ba89330896 0x29ac28d850f12ee 0x140c0988bbd1956 0x860f1809d011e))) (q (q (w 0x23e269817f0a99 0x2765de802112c1 0x2ef404e80d10261 0x3263f388cc813b) (w 0x4b65de84d302fe 0x24154c41d12ed 0x2740988021025a 0x6e407e8c24825b)) (q (w 0x4c220ec05b174e 0xc7c4b742a98552 0x134c4dd80d1036e 0x78c154800901ee) (w 0x1ae45de81310042 0x2ef404e812d12c6 0x24428a809d8042 0x19bc3ff4091813a)))) (q (q (q (w 0x274048812d83ca 0x27609989008123 0x22154c5750a9d 0x274010892f124a) (w 0x260a260c0211306 0x16ec68244d38042 0x21540f8883b0956 0x134c67f886b0a2a)) (q (w 0x7c60f184c1099a 0x24404e80210011 0x14428c8bc68957 0x13060f1812903c2) (w 0x23142a98b650201 0x1d4c0a18223045a 0x224c42a8e0b020e 0xe8c44b81e3074a))) (q (q (w 0x7c425584c11156 0x21c00444ab8122 0x2aac061812903c2 0x78c04e80210956) (w 0x2444c1809103e2 0x23ac15f40918042 0x41c3c5899108c2 0xc443b741f1860e)) (q (w 0x232c64586890d46 0x2dc4136837b0eee 0x277c36582fd1802 0x172c08388290ea6) (w 0x22ac0488021133a 0x2aac287889702aa 0x1ddc5b844ab81e2 0x11c430084431642))))) (q (q (q (q (w 0xed428d84ab1266 0xe8c44b89690a1e 0xe9444988ab03ba 0x55455581290186) (w 0x66e048819b01e2 0x9ac31389691709 0x1ddc1ff84bb118e 0x11ac6178ce30d96)) (q (w 0x21ac2fa82b1048e 0x230428783070f52 0x80c44b88bd1186 0x22ac048819b0746) (w 0x66e55581290186 0x231c313864712ed 0x14c02a8b710316 0x11c2029c1551802))) (q (q (w 0x14c45540559266 0xe8c44b83a51126 0x30c0cd808703c2 0x14e0f18aab0252) (w 0x29a40c5c30b036d 0x5dc26780fb01ea 0x840f189f10012 0x66e1d980530746)) (q (w 0x225c17e8b7711e1 0x40c09488ab0766 0x14c1d1819b032e 0x65c60780088337) (w 0x209a101c0950042 0x80c4f8893300ae 0x33c13180348407 0x5e42d640358196)))) (w 0x392c223803484c7 0x16c13181f70b1e 0x78c09489f1010e 0x2638042))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(12,8117553744526231134250),(14,119861197004935),(16,14429511713),(17,69823804979453883109982376),(18,1117019163707097185),(19,12618036867212570648598),(20,1008920128266493985),(22,442414),(23,6752269527285920596103),(26,515043508537341656271311437958),(27,12482699315),(28,14698537099),(36,1058466873409659014),(37,67707963380129261694312481),(41,8265109721207016751137),(42,954876934013198478),(43,936862535705043083),(44,932345738648887327),(46,139104395567159),(47,2620635682577669083426277507141292302430101518),(50,4169428061659701960721),(51,9334975834338937225364),(52,1139543211977072800),(53,1139524518936789082),(54,510079659085119510680716787846),(71,8117553798961654112403),(72,120410953170977),(77,15089792453708613804038),(78,120410952949907),(80,8080642292017880490119),(81,123709286916303),(83,9298240006267967348906),(86,1914056233065988110),(90,100065759387671),(96,1035928528602734689),(97,123155772473377),(98,66498631664601462463430801),(99,9335174025161289031864),(100,8080619747078285787169),(104,995415928601813145),(105,1013428124262793249),(107,9150643506538532241505),(114,8117414157133615882380),(118,71032730551344142352498827),(121,123705863905308),(128,66496823753066854281781387),(130,14942002325038624227334),(131,432),(135,1139543211641249949),(144,8855085730906832756774),(147,1414190210337841178),(150,1013430323286081569),(151,3210107309380807507974),(152,123155906756641),(154,8523382168583600005267),(155,1666400589724663858),(157,15704318051),(158,136903090692231),(159,2515296122368783587787465577086982),(161,11437247068317057032217),(162,118208104431649),(163,43435675926542),(169,1013430876330262681),(172,981886983817388059),(174,10551749296938616569873),(175,3947868974391583105053),(176,9187564043226247192749),(177,1670888794243072032),(179,1008893188150878287),(181,10551947481160811274251),(185,968360791572086817),(186,27202970889757340920266758),(195,8080597252170094690443),(196,1558296054712688666),(197,544749839051600476347282178196),(199,128655343083563),(200,118208104366113),(201,66526292402201),(202,66499000662538279307149450),(203,716158662482206859),(204,18136064257743956060880902),(205,67707778957739914773536801),(206,4462669911486872350414054800588938),(210,1139544860841803964),(213,100059585142810),(214,66800826086393288456257672),(215,12322780866295170981919),(221,1139543212648005808),(228,126451018448938),(229,1288047087694594062),(230,1288047087694561294),(231,10551893411576601034759),(232,1085496717980836020),(233,28110587830386968389304326),(234,128658296438834),(235,8560329705974331482318),(236,75264524642103368145567896),(237,36573880323514957748928556),(239,123709823721632),(242,86871888822305),(243,1058467422360150214),(244,3579060206900091281430),(245,86871620321313),(246,436899197472727065),(247,1585329197751197713),(248,3245544581513081584834207688212494),(249,62129386946608),(250,9298280541963484070064),(251,139103053217825),(257,64987585156106115567722529),(259,846781818058687516173572620360),(264,1540278906819698713),(265,47834259308566),(266,1062178850905948235338357096462),(267,111234457600773039487164461),(268,222104838832168),(276,13208413748962376736809),(283,1121523314097250473),(286,7785300018),(287,1040455773166362759),(290,1013424279260496014),(291,102266795687962),(292,15705358435),(300,75264524664630714949877934),(302,10551893420373029634070),(305,4543799558062687540696273845887009),(306,1040455771018895529),(307,128103306305670),(317,856757880895007686586643243027),(321,1085496717980688557),(324,132505044115601),(326,13356357008817132494890),(327,75264524664630714949877933),(328,9298240006267967193133),(336,1139539913509404845),(340,1013430326775750810),(341,1612416773058781282),(344,119857236893723),(354,584378731421040985658298343599),(356,132506251927705),(357,76170591488721168286089246),(359,1085491219952558233),(364,67707483562114764608946209),(366,4132304886632550826000),(367,8264938578374802260001),(368,14020088496555383291949),(369,98967926202513),(375,594274089419844137426158207116),(380,307042076919425948391274004518),(385,17531416866987303042629638),(387,428),(388,8523364152535823220878),(389,103916332564659),(395,837755294745616398),(401,139102986346675),(402,136904768463029),(403,17594266632214),(405,58830449360938),(412,767611684168065468537604784168),(421,100954161410891702050938959),(422,8670956116774760267930),(424,55315034689386229911437448),(425,1585329197751697485),(427,1085494517749325969),(437,968360791504986145),(438,9335137998014946959541),(440,72845344589573134576918664),(442,66496823744058005826723980),(443,563016481458970684),(458,5131994377749018893908951772061841),(462,13355924648407215857675),(470,220457719136328),(483,1396146123604934675),(485,932341340737601569),(487,1585399025263312928),(488,127008023060646),(489,85771570913305),(491,1139547609620979900),(492,963884131992879242),(495,1139534414675697817),(496,126458200121478),(501,14905446625006609326090),(502,8670956117324985524369),(504,9298244509316563935374),(505,453138044387519280696312119432),(507,132506990485680),(510,131951059410991),(516,12765556771658379026443),(519,1414163272303001611),(520,32039633624114613744893962),(521,67797402372312750923445173886997069834),(524,86441553675610017862246425),(526,41875144457904848849307853798786605195),(529,114859537981668596111482906),(533,1053957225595887754),(534,8523382166934332252302),(535,1053962173398212751),(536,1139532212364083233),(537,1630361895557537869),(541,1612345298024603689),(551,8276094665860934852607303108263946),(558,7018540696129529389610611375349786),(559,1504246261309063182),(560,1504246261309030414),(561,9335137998015014060238),(562,139103321661585),(563,1585329197751590944),(564,270248416054075421),(567,71032472508611137922777223),(573,1837530776011939919),(575,97318524297328),(576,12765592805402864934938),(584,1058469621920293062),(587,9335174029561348718773),(588,9335137998014544224463),(593,1139543211977171104),(594,123709488242833),(596,72845455256526777952116872),(600,56825306493165181198278796),(602,1080981022584717456),(603,1080987069898670224),(604,1008923428546789520),(610,86441553765684210439544854),(612,481935193277063238),(618,626470204061668936626499461265),(625,108203325476540737525309487),(627,986405979695562898),(633,1139533865859399713),(634,76472417182811402571776145),(635,1139543212111134889),(636,188022327492678),(637,188022327492630),(638,188022327394326),(639,1540278906820018198),(640,132505379897520),(642,1040449725315358862),(643,1058466323049431179),(654,596757225156504630926211858614),(658,1085491219952566425),(661,118208104464417),(662,1540278906014588953),(664,74961665925842512922214550),(669,1558296054712647754),(670,37783396389404198421544986),(671,1558296054712582170),(672,1558295504352788506),(673,1302574),(674,1139547061005811892),(675,936862535235395729),(685,29319808788890781904789527),(687,1932097572563058717),(688,50583642497050),(695,4612122917624860639254),(699,626472924366164547869290889416),(704,1053962173935108122),(705,1121528813467689120),(707,136904298963101),(709,37480648475195075696345126),(712,76171514195260712118812839),(714,104576031409769848825667615),(715,1562799104315547679),(716,130304208887976),(717,4612122900030191558685),(718,13208949747138566045766),(719,36573585126074030986838022),(720,86441553675605619815735313),(721,86445796845599329597259807),(722,3210048751038095417370),(723,355810211233259542),(725,2170366398229017461856369264246802),(727,193520556802128),(728,5839044630),(729,193520556802080),(730,1585320401323032608),(731,193520556703776),(732,139103322169553),(734,56630687948822),(742,792727004046802990),(743,13651113089833116254247),(750,12617982821814394675215),(753,68727597793372),(760,1693419988130259017),(762,119857237205085),(764,1058470171944599757),(768,121509995208846),(771,463918595677175822),(774,1062978719373975691),(781,111230030490288337657135151),(796,14630445078),(797,33853944816855327812714540),(798,55616380669045303061651592),(805,1058458625931321514),(808,1121528812594897041),(809,8670987648569691291822),(810,1139531116543705242),(813,416),(815,1135009372893839515),(816,1657386792527921232),(817,1657386792527921200),(818,1657386792527724592),(819,1657386792259289136),(820,12618554831202262114374),(822,9150643529632370516120),(824,463903200970727471),(825,1139543210299138205),(830,436892599731879950),(834,8195009662498192237714924686901287),(848,1117027413601517748),(852,206716307144808),(853,1693419988130267192),(854,206716307144760),(855,206716307046456),(856,123155503128607),(857,6774919089568719059797132448415758),(858,7674750846158937112716),(861,4612212999513684181024),(865,7707625169460437423097580949741640),(866,1711436585663037500),(867,1711436585662906428),(868,1711436585126035516),(869,32439284351002),(870,37781108803955435071840278),(875,11437229051170372370439),(877,58830784872486),(878,424),(879,62128917176352),(880,4612194957624229470234),(881,1085454381278830623),(882,66528037625912),(883,1585333595798110240),(884,139103993340119),(885,213856219643910),(886,119859249930267),(887,216055242899462),(888,28723617905),(889,213308745809960),(890,222652312666118),(891,224851335921670),(892,224853617901608),(893,74962293209726507833549008),(894,563016481123344475),(895,59848248285538505636569102),(896,3514655),(897,3547451),(898,123709890977992),(900,3210048753238729482262),(901,3210048753238729482265),(902,1058459717925560335),(903,9187564045424532250829),(904,2914833287466285522969),(905,7564079388915934544008),(906,3357573164031870754841),(907,1058466322848489614),(908,4427475311459307946008),(909,17594266599438),(912,3318049),(913,216057524879400),(914,218256548134952),(915,220455571390504),(916,216059672625224),(917,1116976278861160472),(919,3186983),(921,162179173138438),(922,3350823),(924,120960977649866),(925,1139534414742790297),(926,1396148323836420118),(927,463901001343385614),(928,56826413324833400894414988),(929,1121528813870309583),(931,203421664428114),(932,1139540462862172328),(933,139103993340057),(934,515045622238861879591110434838),(935,17833574512392270791196678),(937,3547447),(938,16175046832),(941,644071375254192175),(942,4612194984015663063088),(943,66499000662499789755531306),(944,522465391034122262),(945,9335137998015349252265),(946,129758144315491),(950,10551929453568162258970),(951,503669413082284387587133374349276860506156),(952,8080367511959551344662),(953,136904298438801),(954,218258695880776),(955,138550948626493),(956,436899196801646618),(957,224306009833544),(958,188031119835158),(960,1062978718434410635),(962,76170591758938245439946782),(963,26297162157915291007500302),(964,3481935),(965,3514703),(966,67707963308071667656384545),(968,3318099),(970,67706339863979995392180257),(971,409860003831472142),(972,409871001766641678),(973,12323321319691535917070),(974,3514711),(975,5755947167477362286647),(976,15237947467412210933847),(977,225331384312115152915699851293),(978,113813212414094),(979,936862535235526801),(980,3514715),(983,37480131907821365445066780),(984,3318109),(986,17833685215377460434296846),(988,8634085119684489592865),(989,66196141802114400741752854),(990,3514721),(991,1540347077950365775),(993,68725987041312),(994,12765556774406822780959),(997,1139539913039519898),(998,123709085573136),(999,13651644583316341571634),(1000,3481959),(1001,1139531116610969805),(1006,1085497266796888209),(1007,1058466322915647686),(1008,206716575621224),(1009,3579028655864109285398),(1010,9335156006915562758304),(1012,109412398870107956376723535),(1013,4612231004014105813047),(1015,37480832969660159670714408),(1016,47833453879327),(1018,70730425426523139070091278),(1019,10551803340134145040406),(1020,1139544861244612796),(1021,3416435),(1022,481918149437308975),(1023,86871888756769),(1025,123147517157401),(1027,76171182131347190535864527),(1029,1139547061341610189),(1030,8892371075658583056529),(1031,623996742093032377856596467912),(1033,126458200178759),(1034,3449191),(1035,708172734500929640585205383199),(1036,11585118278274758623261),(1037,126455515504777),(1039,68727597662268),(1040,1139534414742806685),(1041,62128917282895),(1042,4612231016111888195658),(1044,420),(1045,132505983885488),(1046,56630956449871),(1047,990912328639283339),(1048,66526963695648),(1049,1085491219214500000),(1050,4543799558062466139228944900677679),(1054,927828394320977935),(1055,871585958248666644077842006032),(1056,941321048107474976),(1062,76473450479738993033724076),(1063,9187564042676491477199),(1064,563013732679901276),(1071,391843406298734606),(1072,1085495067438080145),(1078,481918149437284378),(1089,1531950),(1090,916146359718113004724490223646),(1100,7600878300365559554063),(1102,8043600154838469697559),(1111,7896044219949998620695),(1128,8265069173412978876431),(1131,544756488992145071750031548561),(1133,8043744286519219970071),(1134,931007080761626288565856968820),(1137,13651612981694099316791),(1138,9298276029017134923869),(1142,63777782030386),(1144,1116992773346967574),(1146,127558852329543),(1147,53882311598165),(1148,12322934001327489499206),(1149,14228791499),(1150,113813010628689),(1153,11142342353119804121105),(1154,16711950540),(1155,409868250168680467),(1156,6420237140058287759494),(1157,1058459725644046478),(1158,932357836364963985),(1159,118211728736409),(1160,128658296061990),(1161,1693419988130340967),(1162,927837191353401366),(1163,413),(1164,3088695),(1165,8486430115495793778730),(1166,8121122872),(1167,53332488618016),(1168,6510215200),(1169,4612231004014038671389),(1171,66528239034471),(1172,1058466873409683663),(1173,9150666051479267770566),(1174,1040455223410811022),(1175,15101255884),(1176,9150666051479267893383),(1177,116562259992721),(1178,1657439569421631536),(1179,3547423),(1180,129758144512043),(1181,11142297321521979711530),(1182,355810211233259546),(1183,1540287703248658454),(1184,114363101986887),(1185,5718927555996428787726),(1186,1067469673812541582),(1187,11142315338119512449038),(1188,14020088512500382261301),(1189,563016480049291293),(1190,88521223381088),(1191,121504357154906),(1192,1139543212648366288),(1193,1040449725315334286),(1194,1013430877135569050),(1195,7707625170971004329743515822555164),(1196,14020088509751536082989),(1197,851248505401106459),(1199,3449143),(1202,3416379),(1203,4462669911486872350414054800654482),(1204,118211594494102),(1205,1013431426891784399),(1206,1040449725382910154),(1207,623988277582909994478114914452),(1208,139103322218696),(1209,8265123247393759035414),(1210,1139531116141191322),(1211,14430077081),(1212,3481903),(1213,10551929440923711389721),(1214,15101165721),(1215,8389599288),(1216,6510313504),(1217,120407194820742),(1218,2810167),(1219,3449175),(1222,8043618172539877081231),(1223,463901001410535438),(1224,3547439),(1225,67707963312575267686416417),(1226,360331405596942367),(1227,139103053766856),(1228,1396148323769171990),(1229,3416445),(1230,8486470663288824971398),(1231,213310893555784),(1234,50583642456090),(1235,481935743771099215),(1236,3579028655864109285390),(1237,9187564043224904753297),(1238,117571393598228069070487558),(1239,3416411),(1240,64986551913254707258335368),(1241,995415378242396298),(1242,968388282987126926),(1243,8043708259925788590112),(1244,8301989706252201984112),(1245,64987511238522682488291475),(1246,62871780463815627778539664),(1247,563003285842837578),(1248,1540287703248683087),(1251,14630445139),(1252,13208413754460270542886),(1253,1053929181136314398),(1254,94909310897861870236352559),(1255,86441553801710807428620317),(1256,132505111175335),(1259,71335294236808805858263178),(1260,1139539913106604205),(1261,93696215596118192817561625),(1263,3449203),(1264,132506722214088),(1265,132502963200105),(1266,623997044324487282064853745838),(1267,1711436585998450748),(1268,1585399016740061263),(1269,131955220553809),(1270,986406530055766216),(1271,8121024568),(1273,113808983597127),(1274,15054128499941815476256),(1275,826971452515142071626267508750),(1276,1918659564040838266886),(1277,32340684347767820887670790),(1278,1135043456143368222),(1279,11142315338119445266446),(1280,132505379938511),(1281,409860005375066123),(1282,8634067138824709456076),(1283,13208332681418425950255),(1284,129207784136843),(1285,1058466322848465038),(1286,129207784038539),(1287,111225640025575111036100625),(1288,26296202859679909463449614),(1289,1139543212648317098),(1290,299607785746815195682787483658),(1292,1032518460753602047669952765978),(1293,1139544862318485724),(1294,1139531116342493384),(1295,16645005492),(1296,9298244509318241820880),(1297,916185044347716560333442605083),(1299,1013430325232271517),(1300,3481963),(1301,123709487816849),(1302,139104060407989),(1303,109411771653779054783848495),(1304,3416427),(1305,544988887400448032),(1307,1121528813870358728),(1308,4612095893826194300954),(1309,121504424468540),(1310,138553095626845),(1311,1058466323049865370),(1312,13356005721448725102666),(1313,1121528813870252208),(1314,136351656902713),(1315,70730683838633239379574991),(1316,34155954825249060334985233),(1318,1013428127551553686),(1319,1040449725315760270),(1320,123709286916174),(1321,1058469622188712090),(1322,1040449725517127830),(1324,32039965665507386935296006),(1325,1139539913509396685),(1326,1139539913509298381),(1327,13577312604388663763017),(1328,1058469622188753101),(1331,13577312604388730871887),(1333,1810641),(1334,104584701383993040281280543),(1335,1085494518957400233),(1336,12322906976431257542670),(1337,12987052816778052313120),(1338,1035925232752582790),(1339,32989308665882),(1340,102265185861665),(1341,1053962166820683855),(1342,32438948806682),(1343,30790016974870),(1344,544983387359035417),(1345,557125611892137604671543001222),(1346,113813010128967),(1347,76473561187229983072297136),(1348,9335151511563212128465),(1349,123709823778849),(1350,111230030490288337657126959),(1351,8486466158589753508040),(1352,9335151511563212128460),(1353,3800385095994014294027),(1354,1121523315976364201),(1355,8560329705974331457736),(1356,1040455772629491847),(1357,13356478657140603314218),(1358,11437373171306787553299),(1359,371),(1360,12987016787981905813536),(1361,12765561280205473407007),(1362,614085967264501865862003212471),(1363,891425031574052344718489616454),(1364,11437373169657520209951),(1365,123155772538913),(1366,1135043461647253564),(1367,100949475365906288218857546),(1368,1053968768856514614),(1369,1121528814205984976),(1370,10551893412126692425745),(1371,123623216985036756824997898),(1372,26297235985448724523532298),(1373,3911169165215450349574),(1374,1013430326641533073),(1375,123708816728209),(1376,91277847448039477437923375),(1377,720663361888641039),(1378,1139547061341741275),(1379,129207314800844),(1380,37782879731931553494065183),(1381,111833755868118620042108978),(1382,120960976576539),(1383,4612167936026800939039),(1384,3357681263619953197062),(1385,1585333595798208592),(1386,3394610784959484608537),(1387,940939013525403961419945697309),(1388,9150593953743256158238),(1389,563012083009773610),(1390,114860719424487787185266717),(1391,563016480452206679),(1392,1121528813870399654),(1393,9298240006267967611082),(1394,9298240006267967471818),(1395,12618009843415447429145),(1396,83566574952471),(1397,1139534415481421978),(1398,1085491219147604110),(1399,114363101405199),(1400,1058466873409667279),(1401,13355924651156800397354),(1402,563012083009781840),(1403,8560329705972183736494),(1404,76473745650166570851860680),(1405,120960977616923),(1406,8117553791803418992662),(1407,9335174027361318961352),(1408,76171182131347190535807111),(1409,1139543212648267957),(1415,1139547061006074068),(1416,136904701452454),(1417,113652309244507547402813512),(1419,179771359182854),(1420,139103053611165),(1421,76473450484245341574242449),(1422,203424886579250),(1423,132503232192657),(1424,139104865845468),(1425,14020088512500718198876),(1426,1085494518957662409),(1427,8485984209099603533871),(1428,10994750418568285085706),(1430,132506990485703),(1431,1139547061006074067),(1432,9335169526511544533204),(1433,1139514621117661341),(1434,222108463186019),(1435,1085496717980950733),(1436,7785431122),(1437,986406530055225478),(1438,1630361895557636173),(1439,198465338834984),(1440,1058466873409265803),(1441,1139547061006073941),(1442,85216111026218),(1443,8523413693231168536710),(1444,37781108826483329887191071),(1445,58830784905258),(1446,139104396075209),(1447,118207768879242),(1448,1139539913039593677),(1449,1058469622188785869),(1450,1085491220020101280),(1451,1085481871217631337),(1452,26391433527334),(1453,1085491220020125856),(1454,9298244509318174744777),(1455,120960977158219),(1456,1139547061341618381),(1457,32989308600346),(1458,121510733349021),(1459,297137346941367964621597106216),(1460,8560329705972183711912),(1461,1139544862318362829),(1462,1085496718383489169),(1463,120960977551443),(1464,32989308706842),(1465,1085496717980852429),(1466,132505379938449),(1467,16711868620),(1468,71032730754029767500349595),(1469,1121523315976560841),(1470,12987070831177098764368),(1471,14020088505352482938909),(1472,16711778457),(1473,1121528814138884321),(1475,990912328638898323),(1476,1139547610493149365),(1477,1139544860908806325),(1478,1139547609687875765),(1479,1139539913039519931),(1480,409860003831472150),(1481,1612416766616059942),(1482,409845160357371918),(1483,1139539913106366621),(1484,53332421107741),(1485,139100905865373),(1486,17044175241230),(1487,71032472540144030755012755),(1488,10551803352778528759833),(1489,130306826453197),(1490,481917599077490714),(1491,66496713050082214595928203),(1492,53199119357155448965939336),(1493,9335137989766931775669),(1494,990912328907776202),(1496,1044962122311327951),(1497,59380809392170),(1498,8892389116448727556303),(1499,1013430327044595917),(1500,8670987639222433071242),(1501,14020088505352952709171),(1502,123155906789409),(1503,15034097696),(1504,15033040928),(1505,8634112156669644849190),(1506,626472924366164547869358022856),(1507,986399382491603098),(1508,1666400588180938805),(1509,9335169523212002951373),(1510,481930244065239087),(1511,13651072556336153288754),(1512,1040445877025063113),(1513,7505063546636816165178100044316722),(1514,10551929453568162258958),(1515,76473708761182573218447534),(1517,1053968768856653883),(1518,14832722120),(1519,1139531116342124698),(1520,9298244509318241714379),(1521,66196068168295132548989075),(1522,1058460275534569670),(1523,13208922725544895512623),(1524,139104396075212),(1525,8855364955734205489222),(1527,1117020815726657748),(1528,1085491219013042333),(1529,7261726632733180496448369571192930),(1530,1040445326933483655),(1532,1040455772629557383),(1533,14631461010),(1534,1040449725315375251),(1536,481917599413035034),(1537,14831853600),(1538,100067437764751),(1539,1711498158918238268),(1540,76473708756678421285077164),(1543,5866771763054372855950),(1544,188022595969094),(1545,563016480384835613),(1546,1139534415212970144),(1547,136904298946762),(1548,1139543211507310793),(1549,117661972979861),(1550,139104597410001),(1551,57181517660198),(1552,6107619350),(1553,62870046267196970477142156),(1555,123708950945945),(1556,136904298864847),(1557,9335151511563211866289),(1558,16913440948),(1561,968387729405624455),(1562,1116992771535577142),(1563,1842004685268148230),(1564,1824007878944710662),(1565,123709890822301),(1566,1058459725644292241),(1567,129206643695786),(1568,85214298890262),(1569,32039412254177976394047494),(1570,120960977551507),(1571,1044962122311000233),(1572,71032730812578762820239498),(1573,1013430876330262673),(1574,139102986313901),(1575,108202698242195238399959087),(1576,1040453024387555530),(1577,563003285842821152),(1578,6936814367593119171712497632755718),(1579,76473081472792229632860314),(1580,1040445326731173919),(1581,1751943688910684175),(1582,1040449725315268631),(1583,1040445322906222615),(1584,1139531116342476954),(1585,118209782145162),(1587,1666395640378646583),(1588,1058469621920293067),(1589,50033618034741),(1590,8265082710607321956496),(1591,76473265746556739791331473),(1592,1121528813467205789),(1593,8523413684433464967302),(1594,1396148323836420134),(1595,8080637785666252587147),(1596,8892339564757392293904),(1597,1135039063399309484),(1598,837756402578751502),(1599,1040455773166624934),(1600,986402131404865678),(1601,69823804979453883109982342),(1602,203423811911730),(1603,981902929555538066),(1604,31131758528153741401669642),(1606,981902930159517831),(1607,13651113082135461191735),(1608,129204025663563),(1610,118211661652110),(1611,127008760782983),(1612,1139531115805270173),(1613,11585118260682304167978),(1614,1013424279126278301),(1616,30829600828698431366184966),(1618,129207784546474),(1620,1540278906819895327),(1621,123155906691105),(1624,12322934001327489499150),(1626,13577731441903123890273),(1627,113260301246479),(1628,164378196393990),(1629,3039585),(1631,138548934877277),(1632,127008760971335),(1633,1139539913509134509),(1634,1139539913509036205),(1637,1139547060939006167),(1640,13577348635934797389872),(1641,1085466478122467473),(1643,1121528814205984944),(1645,1139547610761617589),(1646,231453774987314),(1647,1139544862318485692),(1648,1139547610761887925),(1649,12765628834750780792858),(1650,11585037196439035723823),(1651,990912328639144093),(1652,13355929156955920621615),(1654,1121523315976298665),(1656,139104060145757),(1657,321263112565330333312722423503567937839244),(1658,1058466322915647630),(1660,15101141145),(1661,8892344068353730928655),(1662,1139539913106628796),(1663,1013430323420307610),(1665,16980254908),(1667,1121528814205788361),(1668,100949106403997718168330257),(1672,1058466322848104590),(1675,515045625596326953934933082138),(1677,2103172047373022330904),(1678,8707921672960638042284),(1679,28455182449),(1680,9298240006267967209642),(1681,1062942976655351883),(1682,8671005660219421343883),(1683,12766200861180406939674),(1686,1139547061341356205),(1687,123709890945181),(1688,13872496542763753201720),(1692,8486430102296889712670),(1693,1135044010865787060),(1695,75264524642109965081100456),(1696,1085495067438088337),(1698,11437373169657520111647),(1700,1819518574713471015),(1702,7637672709877644050571),(1704,12322888959833724805134),(1707,13355924640160543039530),(1708,8744693534779314937998),(1709,11585118260681968443421),(1710,9187564043226314358990),(1711,1837537373954220104),(1713,15089702393262884872232),(1714,1842038771873669164),(1716,833266548458487961),(1717,114363102445583),(1718,1040445877024596103),(1720,1058466873409659027),(1721,8523413693231168536719),(1723,8671010166567827783815),(1724,1751932692720738310),(1725,1121530463808970936),(1726,127008760971369),(1727,1085496717511073962),(1728,1558357077608030234),(1730,1751930493697449994),(1731,792729752825872427),(1733,9335169517714377277593),(1734,112443752373287389384572978),(1735,162181455118376),(1736,1121528813467697312),(1737,1139543212648267893),(1742,1612416773058781222),(1743,891425031574052344718489354278),(1745,1058466322848104531),(1746,11437526291494759424041),(1747,6288294709540321106910483858055195),(1748,17833574498879822037737478),(1750,299598718729367594470465421318),(1751,1121520016233332893),(1752,9335174032310597722319),(1753,1000367381845491118793814278184),(1754,1823983689688825871),(1756,1085491220019675281),(1758,1085491220019650705),(1760,1085495068646301872),(1763,129206173704365),(1770,1010267275345448851108805279782),(1771,12765561280206010277919),(1772,1121520016166199441),(1776,119855156830240),(1777,138553095626784),(1778,1085494517682217105),(1779,1121528813870096557),(1782,1121528812259319953),(1787,188029843759191),(1790,113259361722383),(1791,9335137998015349203089),(1796,66498483964537087903039633),(1797,123155504037921),(1798,27808651527885493341773846),(1800,1139544860908814445),(1803,1139534415481405600),(1804,9187564045425673101465),(1805,13651032017342168522807),(1806,7674566190327541407759),(1808,1499182),(1810,1824007880823758854),(1812,9150670557278186627245),(1813,76473450479738993235148974),(1814,9335174030110903509197),(1817,13208350699117684908079),(1819,3357699267020460384278),(1823,66499000698579723998519450),(1824,9150666051479267893455),(1826,596757829619378413292138127536),(1827,14905478146905801613352),(1828,3874072990348069928984),(1832,100949475365906288218857486),(1834,11142761248908380553254),(1835,8671005660219421368459),(1841,1085494517279613073),(1843,1139543212648112304),(1846,131955220553820),(1849,8633859946850014077069),(1850,76473708761182573486997692),(1855,94909975052706117683920943),(1857,8523382168583667310797),(1858,9187518998432672465041),(1864,10551803340134145040398),(1866,28110587807869520008265734),(1867,11142090152090762821673),(1868,8523382168583599734931),(1870,1121528813870252205),(1871,9187564045425672847533),(1872,66526963794000),(1873,7711459685072970612876),(1874,8154253602084701175944),(1879,1950076232918024206),(1880,1139539912234213546),(1884,129207314800841),(1887,79172421165135),(1890,16912425077),(1892,235851351777350),(1893,12322785372643845726225),(1894,1558295504688332826),(1895,1121528814138876129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110e2988ab313d1 0x269c3438765118d 0x8b446284430976 0x1edc3a989df0286) (w 0xbf448b81071052 0x21542ab89b3089a 0x51a0a1c8c1117a 0x231a0a3c06f07fe)) (q (w 0xe64323864d17d6 0xedc0a38453055a 0x6d419480e90a12 0x24c44981430372) (w 0xd400488bd03ba 0x840f188c11156 0x98c0cb83a3112e 0xebc048819b0406))) (q (q (w 0xdd2049c05300c6 0x78c004814382ee 0x51e03181970042 0x77617e87fd118d) (w 0x22b445889a7116d 0x26ec25d89d703ba 0x3dc258837b0616 0x26cc226800902ee)) (q (w 0xe9444981470aae 0xe8c44b80210126 0x66c1018263032e 0x24e02980630122) (w 0xdec4eb81dd1125 0x240f180e5074a 0x65c1d188970042 0x111c21f84491156)))) (q (q (q (w 0x66c13180630126 0x3372049c0530122 0x7745dc88290b82 0x3a417e81b706f6) (w 0xe944b488930976 0x225c0f18177076a 0x65c04884290746 0x51e4b483b481cb)) (q (w 0x80c072809109b2 0x2440cd82631156 0x7da072c09300a6 0x24c072858f12ee) (w 0x24e461819b0122 0x25da072c1791a99 0x320c1ea85c903ce 0x84197898f118a))) (q (q (w 0x14020cdc8931c16 0x66c16983fd1056 0x5dc0f0850f00de 0x3941d188970012) (w 0x840f183a51126 0x1b20cdce0b0252 0x2401081e302ee 0x1b670581290042)) (q (w 0x1c1d288351125 0x4a40cd88bd00da 0x1e2c359419b9c16 0x321c1db83070fea) (w 0xe64323864d07fa 0xe944498007055a 0x6e4194806f117a 0x4a40f08047036a))))) (q (q (q (q (w 0x5e4048819b1c16 0x14c0f1809300da 0x230c51e85ae83bb 0x114c23b89170f6e) (w 0x784023805103ba 0x382c09481e302f2 0x244029819b00da 0x146c50f41e78126)) (q (w 0x114c25b81e716d6 0x6e4194805103ba 0x4a40f08047036a 0x5e4048819b1c16) (w 0x14c0f1809300da 0x11e0498e0b12ee 0x1b6169867507f9 0x2314036875b08e1))) (q (q (w 0x1114228844b12da 0x225c4bb80090286 0xe9407288930746 0x382c094819b008e) (w 0x840f180530126 0x9ac69140478122 0x29446fe845f057a 0x1e2c4c884771182)) (q (w 0x11241fe8307020e 0xf4c64e8bf10146 0x78c1d9851510aa 0xe9444980470122) (w 0x2332029c047125e 0x22ac43588cb1296 0x2a2c2ab8d2f00db 0x129428981e3182a)))) (q (q (q (w 0x11e02980470127 0x7aa029c2b1048d 0x24e02380930a2a 0xedc12389951c41) (w 0x24437688bd08ee 0x29ac0de837b10fe 0x3dc0f189770896 0x11c0498bbd0262)) (q (w 0x28c55282468147 0x6f40da837b01e2 0x146c4bb8a6b0896 0x4c40f180f70a32) (w 0x21fc04886ed177a 0x1a8a051c0470126 0xdec4b386d901fa 0x2a942ae8247119a))) (q (q (w 0x2ef40f18bfb1046 0x24437688c31182 0x4c428d851910fe 0x22f45ba88c9008e) (w 0x11245358cab0146 0x11c049813112ee 0x224c1428c3e81cb 0xedc2648995118e)) (q (w 0x4c423b897701ca 0x21fc45e80911182 0x11c04980a30012 0x143c09840a38042) (w 0x28e04980a3008e 0x4c4655849512ed 0x1ffa072c0470146 0x39424f81eb184e)))))) (q (q (q (q (q (w 0x224a051c0470146 0xa2444940e5812e 0x8406088c28287 0x3292060c5151196) (w 0x1cfc2ec826b0b82 0x242c5f2806f076e 0x5e61168829102a 0x231c5608e1d13fd)) (q (w 0x30444b822d02f2 0x78c44981071322 0xed403188c51156 0x28c0c885190a1e) (w 0x3060238515177a 0xe4c46688251191 0xb9c16f819d0442 0x180446383ff0062))) (q (q (w 0x30f448680cb019e 0x78c02b80c1012e 0x18c46588c50122 0x64428c850f076a) (w 0x11c28a8bbd0146 0x306023819106d6 0x230a0bcc0470289 0xbf401641918dfa)) (q (w 0x170c579868304ea 0x196c3fd8a31118e 0x3472016c8cb0d16 0x232433c82e705d2) (w 0x28c35489270bd2 0x18b43458cab0b8e 0x23344658191005a 0x22f446289171022)))) (q (q (q (w 0x22ac04888c10182 0x33a016c0470126 0x114c1c9842f05c6 0x9d4316889319e6) (w 0x170c2038af30c2a 0x230445581e3118e 0x2ef46558063117a 0x14644bb8b191796)) (q (w 0x196c518802d0a1e 0x2440498bbd118a 0x5e406080a3008e 0x144c28d8130805b) (w 0x230a016c047005a 0xb9c3aa40939046 0x22f42ab80931192 0x1ed4724409398a2))) (q (q (w 0x204443f8cb70d52 0x245c169829d06fe 0x33c4bf85e3103e 0x1a2c04988930152) (w 0x1104628851b1196 0xed445588cd00c6 0x840f18c3b1632 0x1c0a080a3008e)) (q (w 0x3062ab802d0a1e 0x2a4466864d05dd 0x2dc444b83a10322 0x840f1862d055a) (w 0x1174468417986f6 0xc1c3cc878b0f52 0x224c1d081aa8337 0x5e422983ff0336))))) (q (q (q (q (w 0x232c28488bd076e 0x2ff41bd88ab1182 0x145428d815501e2 0x30403181b5037a) (w 0x2440f18519076a 0x49400380a3008e 0x5cc07b802d0a1e 0x306023852b008e)) (q (w 0x224a078c2e31125 0x2634611412585ce 0x2ef40f18993037a 0x11f436141739956) (w 0x21fc46189950906 0x2694203899b097e 0x554449819b0cb6 0x14240d98093076e))) (q (q (w 0x32ac0f1814b029a 0x2f7462888bd0aae 0x146458c88cd0d16 0x145428d88cb177a) (w 0x167c00981f08297 0x21fc46186ed04ba 0xc1c2848701076e 0x263444981b30292)) (q (w 0x52c065806f0112 0x2f7462888bd09b2 0x28c0f181730aae 0x230428c850f005a) (w 0x16c28d88cb0122 0x2ef401080c10012 0x52602385151956 0x155c58c89e71199)))) (q (q (q (w 0x28bc463414b977a 0x235c20e862d0c8e 0x28c44cd814b08a6 0x16c45581e30cb6) (w 0x52e4498cab177a 0x144044898d117a 0x24446080a305b2 0x232c2878519076a)) (q (w 0x8406080090a36 0xdec02385151956 0x18b40c840518292 0x16c02584528113) (w 0x52a025ccab177a 0x12c5ee81b10126 0x5345cd88cd0112 0xc2406588bd0062))) (q (q (w 0x16c0a4837b00a2 0x230400483b51196 0x146428d8bbd1956 0x78c06085150a1e) (w 0x28c02380910042 0xb60238145005a 0x11e07e83890365 0xe6c025c30d06f1)) (q (w 0x240c0828100a3 0x87c030838d0e82 0x4c4016802103c6 0x142030ccab177a) (w 0x1460f1802d008e 0x2302048c2eb06e1 0x231c0c387810112 0x232c04888c906ee))))))) (q (q (q (q (q (q (w 0x78c28c851b12ee 0x18411080310302 0x23341bd8cab0262 0x1445de802d0722) (w 0x2ef40c08047000e 0x1460f1802d0262 0xed422383731325 0x32c75180ff07ea)) (q (w 0x8840188051009e 0xb40f18181008e 0x1846558bbd0262 0x26c41308ea4809f) (w 0x11c0da82210062 0x13c004817d01ee 0x4c4016802103c6 0x860308cab177a))) (q (q (w 0x32ac010806312ed 0x34a010c131177a 0x2152023c0210282 0xe7c01080470a2a) (w 0x316c3794021805a 0x10a42f48b6c805b 0xa1c2e086270baa 0x8b402e884d0c82)) (q (w 0x378c49089eb1126 0x20a45938815118e 0x230c44b88bd1182 0xe7c1d180210b96) (w 0x5ec61983a51126 0x2340ff813903c2 0xf6c64340478012 0x4e40f0817b009f)))) (q (q (q (w 0x23ba028c08d03fe 0x55444980511802 0x4e404681ff03c2 0x31245dc4061874a) (w 0x13c36585c704d6 0x5540bd804700c2 0x23461981ff03c2 0xe7c1d280090272)) (q (w 0x18402888a080c3 0x11e00480470746 0x10a2027c139009d 0x6c5e18bb90e26) (w 0x8b464385c7076e 0x11c44a804f116a 0x4e461981e102f6 0xe8c0ff8009011a))) (q (q (w 0x11e1d28893073e 0x13e21489b31c11 0xed4031844d0369 0x2dd43ee867707f2) (w 0x230459388c680a3 0x22ac0278bb9117a 0x224c4ce85c701d2 0x5dc0ff809d000a)) (q (w 0x1860998c0f012a 0x230c044c6df1179 0x254046c8c90042 0x1fd2048c133181e) (w 0x155c22686271302 0xf440da8287076a 0xb4c60280b905d2 0x3a4027809100a2))))) (q (q (q (q (w 0x224c1d18021099e 0x1bc0bb81ff013a 0x1840998c0f012a 0x13e1cf83a5008e) (w 0x2c7c048c31f0365 0x1460a3805100c6 0x2dd4521865119a5 0x3dc07c80fb0a62)) (q (w 0x144276818a8127 0xe8c0ff809301ea 0x2340998177073e 0xe941cf8061009e) (w 0x11c0998c0f012a 0xd635a8034808f 0xd40ff8a6b0201 0x16c043800303fe))) (q (q (w 0xe02381970252 0xc1411080ef00cd 0x142201ac00901ce 0x3ac7514047992a) (w 0x2e42027c0f70c7a 0xb841d640518ab6 0xd3c38c87570706 0xc6418d86c680c3)) (q (w 0x1a443b0406180c2 0x1fc61b4067897a 0x3c00886da810f 0x104021832a811b) (w 0x28e1298e968127 0x230205cc2371125 0x32e37680c18ac2 0x3152069c0d71185)))) (q (q (q (w 0xf94008803b0872 0xc9c38d89810f3a 0x25cc46f83070b62 0x74c49040d79842) (w 0x1c6c01d80111302 0xc1c3ce84fb064e 0xfe41da40e78b62 0x22c42b788ba81d7)) (q (w 0x130c2ae8e0c81eb 0x43471b88aa81f3 0xf9410340fb9182 0x2604490879d1822) (w 0x11fc52140ff860e 0x1f0c43141019192 0x4ce39982328253 0x4e617e84c31161))) (q (q (w 0x1de47668c430395 0x51618387a90e02 0x1bbc03c81691739 0xcf41a482330e62) (w 0x41c3a982fd0e7a 0x5264c3877c828f 0x17a4357891918e9 0x5362fe88608297)) (q (w 0x24820b9c11d1331 0x1e6c37f4177891a 0xc1c3c588c91076 0x224c1fe82bf0446) (w 0x30820bcc1071322 0x115c29f417d823a 0x23042fa8181923e 0x26bc38081cb1186)))))) (q (q (q (q (q (w 0x6fc5de865b060e 0x874176418b82b2 0x6ec66f8b1b0d42 0x1d220cbc6411a5a) (w 0x16345f4419b821e 0x6ae32087630336 0x230c193855b112d 0x6c646083a10dda)) (q (w 0x64456f81270c75 0x231c20081ab119a 0x130c0b685950a82 0x22fc46088ab1196) (w 0x19642e581b10042 0x196c4d789650316 0x224c376893c8317 0x364c46641918316))) (q (q (w 0x1f242e28adf1672 0x46c2ab88c70dee 0x13146eb85950812 0x22ac46584c304f6) (w 0x172c0c88021117e 0x1e74380865b135e 0x23040c58893060e 0x267c20389ac8317)) (q (w 0xc1c380816b1146 0x6ae1358b628323 0x225c4db846515d1 0x2e4449e88930742) (w 0x5b40c58455037e 0x253441941b19156 0x11fc57484af0eee 0xe8444b89b7048e)))) (q (q (q (w 0x6c45c8893d1126 0x19640df88ab02da 0x6c60c585a908aa 0x26bc3ce855714d9) (w 0x12bc32d83070b7e 0x78c01088bf0dc6 0x23040c581bf0362 0x6c60378c5c8317)) (q (w 0x158408a8a591d99 0x1dc03e8953117e 0x1e5c3d4810300de 0x22ac0b683071722) (w 0x74e0c588bc8367 0xffc07f8c7908e1 0x1c44a988bf1d9a 0x1e5c4d7810300de))) (q (q (w 0x5b42e5865b1722 0x224c0c588ab03bb 0x26f20f3c1d30742 0x31fc1ea8e45017e) (w 0x2bb20f8c49d125a 0x7de0378ecd07fe 0x18441d081b31125 0x2d520d9c1d30316)) (q (w 0x127428581f1148e 0x5b40fb879683e3 0x22fc32d89af1156 0x17240f383a103e2) (w 0x6ce0df81d30366 0x22ac5c881b10f2d 0x130c65488968363 0x1e7445e81b1117e))))) (q (q (q (q (w 0x6c60c581b3060e 0x2c643698673143d 0x345c23941b3964a 0x25dc5008be483a7) (w 0x27fa0f3c8630a1e 0x179c239822300de 0x2ec4111814a83e3 0x6c4460414b98fe)) (q (w 0x66e320819a8363 0xdec1a880b70339 0x22c4368123072a 0x66c46381d305b2) (w 0x1a46f2813109e6 0x224c2508d6d03c6 0x8445f84c30742 0x108c72440699156))) (q (q (w 0xbdc38186ad0d52 0x14f43d58811103a 0x230c2ae81890f42 0x8445f84c31006) (w 0x155c56a408b8d16 0x22c16485bf10aa 0x22ac4658069119a 0x8445f81e30dda)) (q (w 0x6fc37184a11182 0x62c45e8059065e 0xedc3c340698362 0xffc238846d00de) (w 0x130c37685971d9a 0x62c45e84a11182 0x225c08e81bf0dc6 0x6c401088bf00d2)))) (q (q (q (w 0xe8449e889280d3 0x6266c286f28117 0x1bc4a980ff117d 0x1bc4d4418b8206) (w 0x293c2128c628363 0x62c5c841d392a6 0x62e22a85cb0f2e 0x22fa0fbc3d50921)) (q (w 0x1bc49684711b02 0x5b418387970f52 0x22fc28a88c283ff 0x106408e805110aa) (w 0x2e440458937112e 0x1bb446088bd020e 0x6c428240519156 0x23040c588c28363))) (q (q (w 0x80e02888ab0317 0x1e5c0ff80710f99 0x22fa0ffc8ab1c42 0x2e44037811d125a) (w 0x80c0ff88970f2e 0x14645588c100a2 0x120c2ee855913ed 0x27da101c021117e)) (q (w 0x7ec2e2848711ee 0x437a871f0f8e 0x102404184c50236 0x24dc13d82030986) (w 0x8445f87a9020e 0x7ee183878b0f3a 0x225c08e81cf028d 0x9ec10881fb1c42)))))))) (q (q (q (q (q (q (q (w 0x32c49b879d0f52 0x16043088107060e 0x22ac37685cb117a 0x230401088bf0986) (w 0x6fc0288a79033e 0xd446b4804e839f 0x2f405d80f709ea 0x11d423682d91266)) (q (w 0x157460888cd076e 0x78c65588c30052 0xffc0a98021117e 0x4342ab8ecd10aa) (w 0x32c3ce87a90206 0x78c37683071842 0x8445f81bf14f2 0x23240e788c100a2))) (q (q (w 0x22fa027c8cb00d2 0x225c08e80211842 0x14401088bf009e 0x3f45d3404f9182) (w 0x11e42b385b480a3 0x2a1c2748c6080d3 0x202c0dd8e67076a 0x1bc23b89428177)) (q (w 0x74c4b68519069a 0x2f6210866d07aa 0x2bc20a9c06f11f9 0x15420e7c499132e) (w 0x22f449e81551806 0x189c16183f683a7 0x21aa0fdc641132e 0x7ec466859b01a2)))) (q (q (q (w 0x346455889705fa 0x1d7c1358d7f121d 0x133459888cd0d16 0x232c02780d10a96) (w 0x346455889705fa 0x39e45f811d01cd 0x388444b80d301a2 0x13c0df81d31126)) (q (w 0x12f459c40d19186 0x1dec2e283c90d1a 0x5461b87c90efe 0x1edc3c58a73035e) (w 0x169c33e8917060e 0x22f40df8cb7127a 0x34c4bb80e683a7 0x106c0e98e21112e))) (q (q (w 0x172c0df80d107fe 0x232c4558611009e 0x1b7c46140d19186 0x22f406888c901cf) (w 0x74e1118e5481a3 0x2f41ec8c031ae1 0x13c06880391186 0x11dc0aa81b0817b)) (q (w 0xf544b68519069a 0x2a142d241b18842 0x4743dd81550fc6 0x225c06981b1117e) (w 0x108446181bf017a 0x2f4205ec04f01a2 0x2b1a068c70512d6 0x23320fdc1f7176e))))) (q (q (q (q (w 0x43434588550e76 0x1dfc2e283c91672 0xf9400a8c370f92 0xffc22f81af08ee) (w 0x1e2c2a785510976 0xc5c18381550aea 0x6fc65b85a7127a 0x2f402786110b96)) (q (w 0x6be45e88cb1156 0x15cc4a7877713cd 0x16a429985570aea 0x81e232883a8407) (w 0x20bc0bf823f0011 0x21ac2e08a610a9e 0x4dc6ad86830976 0x80c37488cd0d16))) (q (q (w 0x41c40e89df0e06 0x13c05e89171052 0x22ac44b82fd1196 0x59403f8146843b) (w 0x22fc08e83270e36 0x224c7108897043a 0x232c45585cb035e 0x47457e41af917a)) (q (w 0x311445f83d9112e 0x108401c81f701a2 0x2f602780bd035e 0x5542a784bb09f5) (w 0xc1c3ce870104ba 0xf3424d846c835f 0x2d945d68928843b 0x1b8a11bc421043a)))) (q (q (q (w 0x9860f181bf1b72 0x1b0c08184bd09f5 0x3a841a8881d0f3a 0x20341108917060e) (w 0x1b0a131c68b1046 0x1a2c48b8ea1103a 0x225c08e82fd00ce 0x232425684a904c6)) (q (w 0x208c1f18033119a 0x78c2ab8b650afe 0x230c0df8cab0262 0x19e45e8021117e) (w 0x2ce439c83ff0429 0x8561838a970b82 0xd4411084ad0951 0x40c0e082150066))) (q (q (w 0x1a2c35485e9035e 0x66c48b88cd1022 0x78c710880d196e 0x22f445f8cab0262) (w 0x232c0df8a7900ce 0x8402786111156 0x37fc110419b817a 0x51a087cb03021e)) (q (w 0x8f41df84c7035e 0x1a2c17e811d0fe2 0x66c44b810f119a 0x32ac01088bf0b96) (w 0x6fc53c8067117a 0x184405e88ab1196 0xffc39c410f809e 0x1e2c0df8cb708be)))))) (q (q (q (q (q (w 0x66e01088bd060e 0x32a41df84c7028d 0x388444b811d0fe2 0x27ac183879d0336) (w 0x172c45e8067021e 0x29e4455804f0c22 0x232c01088bf1186 0x13c11b80bd037e)) (q (w 0x2f46558a790042 0x25f442a4067837e 0x38840d7810d021f 0x29e42ba88bd16a6) (w 0x22fc0df804f00ce 0x23c2086c0bd0042 0x225c08e82fd12fa 0x2d4c45f88ab021a))) (q (q (w 0x19c02780bd0042 0x19e027806703f6 0x328205ec11d03d1 0x27d2009c24d0026) (w 0x27b4502410d956e 0x66e2e48b251016 0x27fa0d7c4851241 0x5a40b289470026)) (q (w 0x38840458cb70b4e 0x22f42e581bf065e 0x16ca009c1071322 0x12ec654408b8aae) (w 0x202c0cd8a05117e 0x31d412883388337 0x27d439a8d650d56 0xbf434589591592)))) (q (q (q (w 0x13c045819a83d3 0x7a446683070f3a 0x20a44af8013112e 0x245c3db8811103a) (w 0x22ac46588c7117a 0x23220f4c5cb00ce 0x22f446181e90dbe 0x6c5d483f283d3)) (q (w 0x179c5a38d730256 0x251c4ff82d30446 0x17247108a6f196e 0x41c4c888c71156) (w 0x2b240aa80c88037 0x131c1df81471802 0x47465487f10976 0xc1c3ce81bf05fa))) (q (q (w 0x363a064c021117e 0xefc0978235179a 0xb54201840b0772 0x32c44ff899505ae) (w 0x32dc46489eb128e 0x32444b8e210036 0x22fc0988bbd1956 0x26440f481e30042)) (q (w 0x22f418381070f16 0x22ac46588c71186 0x19c02785cb037e 0xe409a80088037) (w 0x136c3d740c997f2 0x17fc28e4135885a 0x134450083b518ae 0x2e920a3c17f17be))))) (q (q (q (q (w 0x28740aa83ff1aae 0x7a625d827518c2 0x12ec0f48b87197d 0x7c41db83cd09f2) (w 0x28c423b89810116 0x24844c887b70f3a 0x41c48b83070cb6 0x2fe40648009117e)) (q (w 0x22ac01c85c91c42 0x11dc741408b918e 0x52c522892112ee 0x11dc62c8d6a83d3) (w 0x7a445f8bc117aa 0x17240278107126e 0x232c455801b00ce 0x29120fdc8971186))) (q (q (w 0xe40a58e99169e 0x51a0a5c8971196 0x22c0fd41479016 0x230c033804f0036) (w 0x7ee1bd886c8117 0xf3427e8be30382 0x26443ce81f1076e 0x17247108107060e)) (q (w 0x70601088bf03c6 0x23341448ac91125 0x70444b814705fa 0x12846b6800901ee) (w 0x22c0988bbd1956 0x6c01c85c9037e 0x19c46388ab009e 0x1dc0b481ca8117)))) (q (q (q (w 0x13f427c811b025e 0x123424481f1076e 0x1e744618bc108ee 0x38fa08dce21060e) (w 0x24cc4958b6509a2 0x3dc0bf81c10936 0xf6408d8131177a 0x17247208039037e)) (q (w 0x20ec08389371322 0x232448b87b703de 0x179a08dc8c3118e 0x225c62c81730446) (w 0x22fc08387530236 0x6c455808b1c82 0x6e033804f0b92 0x1dc2045c1190399))) (q (q (w 0xc9a08dc32702aa 0x1bda043c71b010e 0x21e04381190226 0x19c4558013118d) (w 0x1f945448e16825f 0x1c120a3c5730946 0x10aa0e0c26116ba 0x16fc67f87390306)) (q (w 0x13c0df8a790aea 0x840f1801b00ce 0x18b4590412f825e 0x9d462283ff0c32) (w 0x28c445588c707b2 0x3241d088930cb6 0x13c01c801b0ae6 0x73609780670b92))))))) (q (q (q (q (q (q (w 0x10542978a8315d9 0x204446e80390766 0x233448b82b30d16 0x1c142df88cb1c42) (w 0x6fc24e8b5d0192 0x17245fc801b009e 0x7be0e6812f00ce 0x240c41d849f1579)) (q (w 0x231c55682750eee 0x224c08389911156 0x7340f783a11192 0x4bc033804f0036) (w 0x73657488f0825f 0x23346ad886b0592 0x13c10182fd0336 0x225c46588ab0036))) (q (q (w 0xc1c3ce8917103a 0x4bc03381070e06 0x2154107883a8337 0x7be0ab8ba1156a) (w 0x3ca0e6c1cd112d 0x3b2c16d40f383de 0x1d142b58665086a 0x359439287b308f6)) (q (w 0xe0c26e897f0692 0x2c8c6ad813706fe 0x23345568acf0c5e 0xbf40e680f3028e) (w 0x6c2d4804f0a66 0x22f446388cb1156 0x245c40e87f3112e 0x277c183878b0e02)))) (q (q (q (w 0x19c08387031052 0x3ce0cd88c9025e 0x2ba43848aef1421 0x24bc4be88bf148a) (w 0xbf4079849d1016 0x6c09788971156 0x1fdc435419b809e 0x73408e8701184e)) (q (w 0x66c72088bf060e 0x19c2e480f30036 0x4bc44b88ab05fa 0x21ac61381cc8337) (w 0x52c45f811d0d9a 0x2b244498a990012 0x172417e819b119a 0x13c07980390036))) (q (q (w 0x225c03388c71156 0xd945ce40f3825e 0x10d41198619001e 0x5cc379856b0e5e) (w 0x257c1a484dd0f66 0x214411e8a291aca 0xdfc1c1882914fe 0x1a2c5678d1f0c5e)) (q (w 0x232455682fd033e 0x232c4638a79119a 0x6fc0a381c11156 0x19c02785330b96) (w 0x4740f1801b0b52 0x3cc44b8021117e 0x312c0f5401b825e 0x62027c1e3184e))))) (q (q (q (q (w 0x241c09f40198d12 0x1e5c006832b0c2a 0x1854551843d1722 0x4be6c3889281e7) (w 0x5120a5c4bb1445 0xe843294145822a 0x18dc30b419b8b8e 0x297c6af41c184e2)) (q (w 0x7be5a68e74839b 0x19820f8c20d09a9 0x122107c4330c62 0x145445f42158aea) (w 0x284c16181ba846b 0x21ac1728b32846f 0x55437681570176 0x9ac11b837b16c6))) (q (q (w 0x171c5eb8a131c52 0x388211bc01b1156 0xa743f7426199d2 0x29144c08b3d04c2) (w 0x10ec32d8a311156 0x6c4628829102a 0x62468d42618632 0x1141b28295064e)) (q (w 0x205421d86151766 0x28ca131c3191052 0xa743f78433087a 0xc64130814104c6) (w 0x196c51888cb1156 0x231441488150876 0x2d7c37642618036 0x1bb213dc1c902aa)))) (q (q (q (w 0x91a140c1550aa2 0x155c14082858742 0x185444983ff1302 0x196c51888ab19d2) (w 0x49a144c8c70492 0x9ee455829704f6 0x1fbc34782f703a9 0x26042ab8b3d04f6)) (q (w 0x231c21d82610512 0x232c45582370492 0x205432c88cd118a 0x28c408387031052) (w 0x882130c01b0cb6 0x1bb41b680bb05ca 0x7bc1bd8b6302aa 0x2f5c5098e2904d6))) (q (q (w 0x2ee455801b0b8e 0xc9c10c81090209 0x98c0228365052a 0x205421d86151766) (w 0x1b52082c3191052 0x10dc55181ef929e 0x18b414e87ef087a 0x23341bd8319020a)) (q (w 0x196c51883070f52 0x98e41488150876 0xa5e37685730501 0x29dc06d82f70b55) (w 0x52c57542bd864e 0xb0e0aa86ed052e 0x231c21d8263057a 0x98446180bb0492)))))) (q (q (q (q (q (w 0x196446688c51156 0x28c441489df102a 0x1aba05dc01b0cb6 0x37437a82190be6) (w 0x754343800d0d1e 0xa541b083270396 0x18545d9804506ca 0x245c40888c51156)) (q (w 0x20a44ef83070e02 0x231c124865b1462 0x21ac2bf8b0e808b 0x55437681570caa) (w 0x33c44c042619156 0x23341bd80450c5a 0x55c2bf886a808b 0x22ac093827b0dda))) (q (q (w 0x55c5a1856c824f 0x155c46688ab02da 0x34180813e84c7 0xc9c5b18a770396) (w 0x18fc3f687b104c6 0x18b40938981167a 0x232c45580450512 0x1c0c18387010cb2)) (q (w 0x2ec32d8a31020e 0x8dc463801b0492 0x29ec45e4045919a 0x1bc3448aed0ff2) (w 0xd941b081cb03aa 0x231430a8bb307fe 0x196c51883070e02 0x2ee1bd88c70492)))) (q (q (q (w 0x2a6a093c1ef1199 0x3cc1ff861315da 0x72c03781270a66 0xdec05d862d04c2) (w 0x1ea438086591156 0x92432d8a31060e 0x233411b88c70036 0x22aa05dc0451186)) (q (w 0x28c441489df0586 0x21b471040f38cb6 0x230c05d80f3048e 0x8dc12488c7008a) (w 0x116466801b1156 0x1f7c03787971181 0x11dc41840bb88e6 0x232c2ce83b70176))) (q (q (w 0x22f44618829102a 0x344404b865281e7 0x1dd209fc1550dda 0x23043a28aa30ab2) (w 0x11c467a82db07fe 0x4fc0e5806f056e 0x20ec1db89c9049a 0x11dc244848f0176)) (q (w 0x297c66886610532 0x29f20f7c5eb1156 0x9ac46086ed0902 0x188c31283ff0842) (w 0x8de18387a91156 0x72c12382b51c41 0x123c41d813f16c6 0x18b4668866103de))))) (q (q (q (q (w 0x1b7c45e80f3046e 0x17ac45585c71186 0x1fcc46288cb1192 0xc1c3d48701122e) (w 0x6c0228829102a 0x20ec106831681e7 0x204c2438459182a 0x22ac1db80bb117a)) (q (w 0x114464801b119a 0x225a05dc47701e6 0x20ec23283a115d2 0x72c15b80b11126) (w 0x2c61838701064e 0x108455e8ebf1179 0x1bb40ab829710d6 0x11dc05d89c90162))) (q (q (w 0x17ac4558cd10cc2 0x1fcc46288cb1192 0x1144148815122e 0x2c646680f30036) (w 0x1bb45758573165d 0x2b4420840bb82aa 0xf8c25f803f086e 0x155c4b889a51546)) (q (w 0x1ea446681270daa 0x7be31685a9060e 0x7bc1bd893916c5 0x2ec19381cb001a) (w 0x184407980b10c5a 0x1c0446688ab0b8e 0xa02058c01b060e 0x21ac2bf8bdf0296)))) (q (q (q (w 0x22ac0aa86ed02ae 0x196c518882913be 0x3ce1ff84748177 0x75416886891855) (w 0x9ac13a83611126 0x52e1bd88c71156 0x3ce03780f30391 0x9d40a582851125)) (q (w 0xedc455808901e6 0x17ac2ea82230b3a 0x20a440a88c51192 0x231c05d81cb00de) (w 0xc1c38088cd0492 0x2ecc169812e8297 0x642097ccd119d2 0x119426e83a115d2))) (q (q (w 0x349c1dd8ce31126 0x1ea445e8cb7136e 0x6fc32d8a31041e 0x175400b89170fe6) (w 0x20a440a88c50bd6 0xc9c18387010396 0x230412488c70176 0x1e9452688be802f)) (q (w 0x5c07986130f8a 0x40c1db87a91182 0x72c037812f064e 0x88c18387010176) (w 0x20a440a85eb0baa 0x1fcc32d8a310492 0x231c45588c5122e 0xaf421d86aa802f))))))))) (q (q (q (q (q (q (q (q (w 0x49c367837b0d12 0x18b400b85330ae6 0x1bc0a588c3025e 0x175411180bb0396) (w 0x2c412488c70b3a 0x204438088151462 0x20a432d85eb0fe6 0x1144648917060e)) (q (w 0x231446588ab119a 0x28ec2a740178036 0x2ce434184bb06c6 0x55441489df0d16) (w 0x155c1b18aca808b 0x55434585e30d8a 0x2c01288968163 0x22f44fa86f7010e))) (q (q (w 0x114058862d046e 0x22ac2e3816902ca 0x20743db80171196 0x6c41489df122e) (w 0x22f404d89f4808b 0x37417e88970336 0x1a2c4558b390d06 0x20a44ef89170f6e)) (q (w 0x76c354409b801a 0x159c2b2838301e7 0x22ac2f186c51292 0x245c40e88110d16) (w 0x1e418086f6824f 0x9ac45e8a7d13ea 0x49c3168625046e 0xc9c0e5800d0136)))) (q (q (q (w 0x171c3e188c1008a 0x232c00b88c51156 0xc1c38089170f6e 0x11dc37d40458036) (w 0x84403988bf08be 0x108425d8855117a 0x82c316883b07fe 0x2c46de85510a9e)) (q (w 0x55c101895510d6 0x232c45581550dda 0x1e743c58917103a 0x6c41489df060e) (w 0x1274634847080e7 0x25ec45f8a2b136e 0x2b7443582c910aa 0x207445581bf1182))) (q (q (w 0x41c38187a9122e 0xc1c38081cb00de 0x19d43bb8c068137 0x20ec25782e71b7a) (w 0x22f465b8ab51126 0x2c60e586b9037e 0x80c058849d19e9 0x1cc0e5806f0136)) (q (w 0x5c34580451186 0x1c0448b881d1196 0x249c4644045860e 0x5c34588c5008a) (w 0x76a022c01b1196 0x18d42d986a90aca 0x20443db88c5024e 0x245c40e868b12b2))))) (q (q (q (q (w 0x255a039c8ab05ee 0x55c1b1881f09ba 0x1684449409b82da 0x22fc515883b0742) (w 0x230456b8adf10d6 0x3882058c8c71156 0x2fcc0e581bf196e 0x1c0c3d486b90162)) (q (w 0x72c03788c3020e 0x231c5ed80730136 0x20a440a88110be2 0x7541248b39118a) (w 0x245c40e868b008a 0x1c0445588cb002e 0x412039c01b060e 0x23245568d310c5e))) (q (q (w 0x11412488c700e6 0x245c32d88111462 0x1ae400d88c51156 0x5e46580170d16) (w 0xed2022ca0108e5 0x2872039c933136a 0x11dc578409b8836 0x2c62d986e70aae)) (q (w 0x12741f8880f15d9 0x49e0378d10820b 0x1e5c18387a90301 0x15d4435412f917a) (w 0x52e0aa81570a9e 0x60629f8c910d91 0x181c1ff87bf0a95 0x22fc1de84fd038a)))) (q (q (q (w 0x15d4183879d0042 0x8441688be8323 0x230c01480248337 0x52608e81488053) (w 0x66c45e8029112e 0x6c46288c11052 0x66e00b8021117e 0x8e42788bef04d1)) (q (w 0x88401782eb06aa 0x27ac01584a906a2 0x225c6a8802508ee 0x1fc43c58103038a) (w 0x23140f183070b7a 0x230c0df8cab0262 0x8440988bd117e 0x5c0df801b14f2))) (q (q (w 0x12842bf8a90804b 0x1e9c3d288cd1416 0x224c344868b012e 0x5cc2e8822d0d52) (w 0x32ac4628a791156 0x8445f88cb037e 0x6c00b8029112e 0x1fc4408895f076e)) (q (w 0x8445f89171052 0x9401488970336 0x2302012c01b002e 0x22f446288bf105a) (w 0xa600d80170042 0x22f401481911189 0x6fc00b8a790036 0x155c0274029804a)))))) (q (q (q (q (q (w 0x6fc53c88bf0196 0x5c0108029004a 0xbc2ba804e805f 0x5c53c80250052) (w 0x1a6c5ba4017837e 0x963208951183a 0x290c4e882c705d9 0x2e2469f40299d3a)) (q (w 0x290c1ab822105ce 0x75a017c5fd1d3a 0x17f40178b750a1a 0x25e58c8c4c805f) (w 0x28da03fc07f0115 0x106c5bb408b8a2e 0x1542045c08b0aa2 0x60c0c3419195c6))) (q (q (w 0x213414f81ba8307 0xba0c3ce2b1426 0xbe2fe80250b92 0x12ec28b809b16ed) (w 0x26e2e085c90d0e 0x1b3a0cdca5b16ed 0x1a2425d8a911746 0x4ca0e2c6830d0e)) (q (w 0x4a442d4133849e 0xcf2094c51b113a 0xbf439e81650266 0x75e28683088267) (w 0x3aba0f7c1690265 0x16dc0b687c1113a 0x1c3c56342039352 0x251c463420b976a)))) (q (q (q (w 0x28fc3a78b44841f 0x89425d84c70636 0x5cc34386830456 0x20a453f895f13be) (w 0x5ca108c11d05fa 0x15fc21842378ea6 0x98675c8b64849b 0x98e11185e911e9)) (q (w 0x9b437a87c90d09 0x103c1b48165186e 0x277c17e8b7119ca 0x8ac08387031052) (w 0x9a611681728457 0x132a13dc6f50ed5 0xa06343868309be 0x4a411488e51301))) (q (q (w 0x1a0c6c2831d0de6 0x1b2c2e1829504f2 0x277c40a8b7105fa 0x4a6193810b1052) (w 0x1e3c1c3855f0501 0x3614000831d0ece 0x170c14a82790d06 0x277c5b882fd0d96)) (q (w 0xc1c380876d1052 0x9e619381190226 0xa1617b837f0ff9 0x17a144c4dd1301) (w 0xf1202fc4bb0aae 0x47408c8113162e 0xbfc17a89fa852f 0x1c6c19e807d0533))))) (q (q (q (q (w 0xfaa15ec82912be 0x263c02082930dea 0x44c08c81c70e7e 0x72c0218cb08587) (w 0x47411a407980f2 0x1bbc383423595d2 0x386a042c00d010a 0x2f4a163c11f1576)) (q (w 0xb1c45f8a55191a 0xb4617e85cb0206 0x384216cc2f9140d 0x14dc11e86190d12) (w 0x196c51885570a6a 0x386c7128b34847b 0x2cb43ef42db9472 0x73e24c81cf0c82))) (q (q (w 0xbdc5e6853906dd 0x2d12170c1070e06 0x24c400442e384d6 0x109c273409d813a) (w 0x25fa0c6c007031a 0xe0c2e287c91aca 0x172c34587eb0d06 0xb9641489df05fa)) (q (w 0xb9e44086df1119 0x27fa16cc2d919d1 0xdf41c0815b005a 0xbf43fe8c0102be) (w 0x75a016c1071322 0x15a45bf415b8a2e 0xb4c4f142f98c5e 0x9d45608e331766)))) (q (q (q (w 0x31d42e786aa8613 0x652185c2fd0d16 0x1582186c4210072 0x27f463343179432) (w 0xc7643e88891396 0xaa625d817b0551 0x241218fcd2f16b5 0x34418643298e1e)) (q (w 0xacc12140d18842 0x9fe13f88928487 0x2422052c2b30149 0xacc143430d8566) (w 0xa2e159828a850f 0xe9a176c2b305d9 0xb3444943398566 0x2a615980a8859b))) (q (q (w 0x2de21a6c2b316d1 0x30f444943558566 0xd861598bb886af 0x320a1b1c2b318e5) (w 0xacc177436b8566 0xdb61598d3e85df 0x24521b7c2b31a39 0xb1444943718566)) (q (w 0xdd61598bd6858b 0x11ba1bbc2b30ca5 0xacc0c3437d8566 0xdfe1598a74830f) (w 0x27921c0c2b31035 0x33b4449438d8566 0x8fe11f8892872b 0x224a1ccc2b31ce5))))))) (q (q (q (q (q (q (w 0x331444943a19cc6 0xe9e6238892874b 0x962050c0a11125 0xacc01142598566) (w 0xeb61598af68047 0x224a1ddc9ab1125 0x53444943c98796 0x5e61598178829b)) (q (w 0x224a080c1011125 0xb7c44943cb8c1a 0xf4e15989d685bf 0x65a1f1c7631125) (w 0xacc16841978566 0xb465fa88928567 0xafa1f5c021117d 0x3492057c0b3015e))) (q (q (w 0x2c7449440998132 0x68c53b43f186ee 0xe0c1b441a38352 0x277c1a3876f04da) (w 0x20a44bf87530e06 0x1ff20d4c2fd020e 0x29c20d0cba50342 0x21fa03ac48700ea)) (q (w 0xddc2a143f3802e 0xedc4e443f78b8e 0x20ec2a18547045a 0x18b43308477091e) (w 0xcf21fcc5eb0c4a 0x8b4507873f010a 0x1b2c0b8816f0a86 0x1d4c40a83f904d6)))) (q (q (q (w 0x245c08388290fe6 0x230c46488c105fa 0xfcc00b88ab118a 0xfcc1fb84550b8e) (w 0xfc50a40859196 0xa6c557893f1ca2 0x1e7453383eb068e 0x7cc37287f30f16)) (q (w 0x245c18385eb0dbe 0x230c46489eb117a 0x2164658085118a 0x171c04283750a85) (w 0xddc460408587e6 0x150c2e387c303e7 0x21446688c307e6 0xdd62a183f28537))) (q (q (w 0x175c39f85f31ac5 0xbcc37b83c1001a 0x1d4c19b833b01b6 0x8b44148815020e) (w 0xbec37b42f39526 0xe0c39f83690102 0x2a4c1798d6504da 0x1edc38189f506ea)) (q (w 0xa6c45e8917020e 0x22ac46288c3119a 0x1bc39f4081810a 0xa6e0aa836703c2) (w 0x2b4c38e848b03f1 0xe1435f81db0e46 0x47c14d81990706 0x17cc34a86970206))))) (q (q (q (q (w 0x27bc48e833b066e 0x245c3db822d03c6 0xfac083875313b6 0x171c3f581f28333) (w 0x1afc07941db9156 0x2bc7508b7d0ace 0xe14391871d03f2 0x20443db83eb0706)) (q (w 0x2be0838991122e 0xcc44fc826d06d1 0x22f42de8a93023e 0xd241a380af03b6) (w 0x1c0c4ed8a9d0332 0x150c11681070ea6 0x5c45588c5119a 0x2041f5808507e6))) (q (q (w 0xc2a040c8cb1186 0x41c3fd88110ea6 0x22f2042c65b122e 0x29141ef84650242) (w 0x232411685eb0ce2 0x61a057c32f118a 0x20445580af0b8e 0x602057c37507e6)) (q (w 0x230415885630356 0xc1c3d48917103a 0x1a2c49340f390d6 0x2bc4628121919a) (w 0xb2405a88be8303 0x22aa0ccc201063e 0x21646688c5010a 0xb3c43589231181)))) (q (q (q (w 0x23340428a450592 0xfcc040832f1156 0x232c05781811192 0x2165bb88be8103) (w 0x171c057ca5d16ed 0x21fc40b88bf0303 0x2240408107126e 0x1c620d5c8c91186)) (q (w 0x91c36582950632 0x1cf40b9813f049e 0x22ac353832f0b8e 0x47404081070ea6) (w 0x4fc2de88bc827f 0xfac6558803023a 0x4fe43f88c50356 0x205c43f41ab8a86))) (q (q (w 0x7ce197833883b7 0x47c37588050d31 0x5c429d84e10636 0x323c19b833d153a) (w 0xbf411683170986 0x1ae445588c51182 0x1ea408387530cb6 0xffc41489df060e)) (q (w 0x2ddc45f809906c2 0x1a9c2e3837714ba 0x6ac09f826d8102 0xa6e04488c8827f) (w 0xbee09f82f39186 0xa5413e80db1971 0xcdc19d803d001a 0x8b44c7893b18ea)))))) (q (q (q (q (q (w 0x40c07683608617 0xcf41ff806f196e 0xbf41168aaf1ca2 0x231446188c9117a) (w 0x1e2c08387531156 0x6ac076c5c7060e 0x4fc17d83eb03c6 0x24dc2a181da827f)) (q (w 0x60445f81ab820e 0x12ec0a541818102 0x4743b682130dda 0x52e4558107126e) (w 0x52c17dc54310fd 0x144c45f88130297 0x6060c08081027e 0x5cc3b6800f1b51))) (q (q (w 0x2afc0f2431997aa 0xc7e293890503d6 0x4fc04081810a86 0x2d20f9c1f30303) (w 0x144c45f8a49040e 0x232445e822d067a 0x41c3a9832f118a 0x7cc13688ab05fa)) (q (w 0x4fe0408181027e 0x42c0c0c51b10a9 0x1cf455488bf03e7 0x1c34193420785fa) (w 0x22fc0f9871b1722 0x41c49b81db04db 0x104a198c87f0102 0x1e46298565010e)))) (q (q (q (w 0x22f44f580691542 0x2324466887f0662 0x4fc30888c51186 0x41c49b89170f6e) (w 0x1a645583070f16 0x10845808ae30091 0x1a62a1806886cf 0x378a198c3311155)) (q (w 0x171c09f838586ee 0x1a603488c30536 0x230451c816d10fd 0x2dba14dc8cd07d6) (w 0x4741ff821315c6 0x230c464887f11f2 0x22f41de83070f16 0xfac010829b100e))) (q (q (w 0x171c09f88c51156 0xfe62a183f780d2 0x130c4df83ff06c1 0x171c1bb80991182) (w 0x230c46680ed0133 0xfac01081e3027e 0x1a61fb83f900d2 0x144c45f87730695)) (q (w 0x356c4358331117a 0x22ac17e806910fe 0x233446486f10f16 0x2040838703027e) (w 0xd2c61388bc81db 0xfac53c877303d6 0x1bc43c5854301da 0x1a409f88c9119a))))) (q (q (q (q (w 0x161c02740ed8102 0x845a98904809f 0x8046148dae827f 0x22fc29380b483d7) (w 0x8b41a5c33d0a26 0xcbc45582fd118a 0x3b4083875300d2 0x9a443f40698102)) (q (w 0x1bc02f40ed918a 0x10846888a3f0aa2 0x9a662988c080bf 0x23321b0c8cd13d6) (w 0x9b443f40f381e6 0x76e083893703b6 0xcc42a181870709 0x9b62e380691186))) (q (q (w 0x280a1c2ca5d17d1 0x1874238427384e6 0x105c162867487ef 0x2302162c6430926) (w 0x21fc08e88c301f2 0xfe62a18caa81f3 0xa6c45544018286 0x8404c83ea880f)) (q (w 0xe141bb8407119a 0x1a413684010b8e 0xb1448240999186 0x9b604080690132) (w 0x2dc2162c0210651 0x7ac3bb88ab0562 0x171c1c283770662 0x1a404c82c504da)))) (q (q (q (w 0x2f443f40998102 0x22fc05ec8c3117a 0x2042e38b3716ee 0x21fa136c0690132) (w 0xef4162c3eb0fe2 0x9b41f588c5117a 0x1574097426d8132 0x21fc46086ed119a)) (q (w 0x9b423188ab1186 0x101c04c80690b8e 0x264034826d08c6 0x27d2097c5430b8e) (w 0x9b654e811f0dee 0x22fc5bb8b371bc5 0x8b4549833d04da 0x230c45e88cd05fa))) (q (q (w 0x245c3db88ab118a 0x20404c81070ea6 0x4bc03485c7030e 0xeac40c841284db) (w 0x1c7c2fd81f90752 0x47c37b80010fb6 0x31d419e8a9d04ae 0x342462781bf0a5a)) (q (w 0x204c17e822d1526 0x230c45e80ed119a 0x1c0c3a988ab118a 0xc1c3ce878b020e) (w 0xfac0108829102a 0x18442e3818704da 0x4bc03486590d4e 0x144c000c0810132)))))))) (q (q (q (q (w 0x52c000412f8102 0x2640978813117e 0xb3c3bb80f2825f 0x22fc07680b50332) (w 0x2314116833d0a26 0x1a40c38001065e 0x20408387530b8e 0x3b609788ab05fa)) (q (w 0x3ce46082b11471 0x4be466858318e2 0x22d4456882d1161 0x2642e38463025e) (w 0x3b40f1858307d6 0x604080690002 0x1a646180ff1181 0x206000806705f5))) (q (q (w 0xf3a04cc2611ae1 0x2c403440ed8006 0x230c46582f30dbe 0x17d44c040b19192) (w 0xfc44f58830825f 0x31d411183d1132e 0x277c083875305fa 0x21ac60988cd1052)) (q (w 0x245c3db80ed025e 0x189a0a5c0011186 0x191c3e5841b05c6 0x4bc0a58a4512ee) (w 0x3b44358c13119a 0x245c3db80b1117e 0x172c19788cb1186 0x4033808110fe)))) (q (q (w 0x16e441040b19156 0x17045a0809c81db 0x1a2c17286831182 0x184469780ed119a) (w 0x20a44ef88cb05fa 0x4033887f1156 0xaa4460409d8162 0x1d2c46682e5026e)) (w 0x27445f8a8110aa 0x2c417e887f0c22 0x22ac41489df1196 0x4ec00100ce)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129208052826167),(1,1008924524702572689),(9,69823066965520762815119391),(11,16644522015),(12,9039895508436184916010),(13,136354945515551),(14,119861197004935),(16,1761313),(17,69823804979453883109933103),(18,9335174030111172001937),(19,12618036867212570648598),(20,9187564043225106014352),(22,32341680525997594271612957),(23,9335174030110903353489),(26,626459624078972236524669714566),(27,12482699315),(28,14698537099),(34,1085484072321990798),(35,968387732626915470),(36,1058466873409659014),(37,56826413423925238221193362),(39,9187491972433573027873),(40,66497598507309101627875467),(41,8043618185734083018811),(42,954876934013198478),(43,936862535705043083),(44,932345738648887327),(46,139104395567159),(47,4766908537162942745316768503562271),(48,63140865398117378243453527212329074712),(50,4169428061659701960721),(51,1117021915707818015),(52,8265123185821578018848),(53,1139524518936789082),(54,1135043458022735964),(57,7933054828629254611086),(58,100949475383917387656323089),(60,827030388608137522873677111307),(63,10551893424771143294983),(64,1117021912686845998),(66,16711778390),(67,123615579906902095955222538),(68,113257281757216),(69,75264524660127114853015706),(70,58830784421895),(71,8117553798961654112403),(72,54710497992602620552970380),(73,58830448975883),(75,1139520668767199389),(76,1058466322848129171),(77,111834973488375612177047602),(78,74962256311710566966550560),(80,8080642292017880162350),(81,1360118426701742121),(82,5829819724262903169071),(83,9298240006267967348906),(84,7600770205733803311151),(86,1914056233065988110),(87,9335174026812032999631),(88,74962256311731459633635360),(90,100065759387671),(92,1121523314097201198),(93,9334890229658173038619),(94,8265069173412374962208),(96,119852942155802),(97,123155772473377),(98,66498631664601462463430801),(99,9335174025161289031864),(100,8523413695980551921847),(101,981886979522879519),(104,581901642232232709337057050780),(105,9150643529629887086744),(107,67707889642653522308882454),(114,113809185431598),(115,123152886259744),(117,15638102220),(120,98967925956654),(121,8043483046404549992503),(122,623987673119626348255636619286),(124,554663029886753485523184443424),(125,8043618133498958962713),(127,3763572690234221641760),(128,9187518994580220280878),(130,623996742093032377857737351310),(131,432),(134,58491832893197272268068753838761426954),(135,15101165592),(141,8080110801279542091798),(144,138546586198119),(146,132503030603822),(147,1058466322848104463),(148,23021148768185907040608446036304819378162302705690),(150,1013430323286081569),(152,123155906756641),(153,51509653788538611608340421009354080262),(154,314457298850149585800909224755894904487964),(155,1666400589724663858),(156,8043618133502381711411),(157,15704318051),(158,136903090692231),(159,1121525514932805665),(161,132505043869742),(162,17614238563213073692358602379220934662),(163,1139539363686473888),(164,15533140412435792322591),(166,9187564043225038725166),(169,113813010128911),(172,981886983817388059),(173,1121523315238363278),(174,10551749296938616569873),(175,3947868974391583105053),(176,9187564043226247192749),(177,1670888794243072032),(179,1008893188150878287),(181,10551947481160811274251),(185,11437373171306787553311),(186,27202970889757340920266758),(187,62128917127200),(188,1080943080708104206),(190,50033617985567),(192,16711868440),(193,986401031759044747),(195,9335137998015013797935),(196,16624648679265192862998538),(197,69823731205988378898333727),(198,1058466323317907595),(199,128655343083563),(200,76171182131347190535766170),(201,66526292402201),(202,66499000662538279307149450),(203,626472622171607642554435346479),(204,8892344053510391963671),(205,9335174026812033032407),(206,4462669911486872350414054800588938),(208,3947868971642803986461),(209,418867204294189085),(210,1139544860841803964),(212,309521584107510473997486055471),(213,71032029692123342906441760),(214,66800826086393288456257672),(215,53331615809553),(216,4766938251352914051496491885002783),(217,626472622171589625408958988445),(221,1139543212648005808),(224,13356005718149585920045),(226,916152102484763147375018262578),(228,126451018448938),(229,1288047087694594062),(230,1010270297844469834767580012637),(231,1139543212648259791),(232,1085496717980836020),(233,11142761253863632003114),(234,128658296438834),(235,9187518998432672448654),(236,75264524642103368145567896),(237,616565171593811539275601600544),(238,40047679164298737075769274345411837983),(239,123709823721632),(242,86871888822305),(243,623994626251401542333050617880),(244,2765606863079965477694527868339464663397228576),(245,1121520016166215837),(246,436899197472727065),(247,6287799534733717237346242798993414),(248,76473413581746696365514897),(249,1121514508406480919),(250,9298280541963484070064),(251,1058472921126330575),(253,851239157404917786),(255,571996307864988826552339005471),(257,4422015949713124204867180283813902),(259,11438102754446488821791),(261,9187564045425673199823),(263,11142887295272188502030),(264,4766908537160876664929123597410335),(265,47834259308566),(266,8670983144970063683718),(267,111234457600773039487164461),(268,222104838832168),(270,1040445326933696657),(276,13208413748962376736809),(277,252557904078484331633253343263),(282,123698749366295),(283,15975272213439337250847),(286,626454483339946423240492400667),(287,1040455773166034990),(289,819747502366441519),(290,1013424279260496014),(291,102266795687962),(292,15705358435),(294,1139532216457740321),(300,75264524664630714949877807),(302,10551893420373029634070),(305,127000640020519),(306,1040455771018895529),(307,128103306305670),(308,981853444753719328),(313,409860005375107083),(316,2515283741154632993117905206108186),(317,174273801043974),(319,129204227498030),(320,111838108754749273594544146),(321,1085496717980688557),(322,563008781253255215),(323,837764100167647279),(324,53332018880544),(325,1053936882281431087),(326,13356357008817132494890),(327,75264524664630714949877933),(328,9298240006267967193133),(331,23576710133417695275835402),(332,32340795046248860879224838),(333,9298140884733759250465),(336,1139539913509404845),(341,1612416773058781282),(344,119857236893723),(345,33799801396108181691543352628470456937493387427850),(350,2170354015201515107819704578990102),(353,262474420308425731350280232983),(354,86866116665377),(355,61478944993037620485479035281338417162),(356,132506251927705),(357,76170591488721168286089246),(358,11476983854),(360,1040445326933155886),(364,492788352769614011234948763533201547542566),(365,7504801070401237167383316441522182),(366,4132304886632550826000),(367,8264938577274283081761),(368,32342123319915156764745770),(371,8855364983771751514142),(374,797231703320035375),(375,594274089346003109689253003311),(377,131956429406240),(380,114852565058373787259985949),(381,376862),(385,17531416866987303042629638),(387,428),(388,886456350919525766647404486703),(389,6288294724956080724926911553601583),(390,6309498121124226056239),(395,126039851157201787302633498),(396,51513385821231534973635315593120055327),(398,7505115550092952816782716516622366),(399,136904298446881),(401,139102986346675),(402,136904768463029),(403,17594266632214),(405,58830449360938),(412,102266796490799),(421,93700938512092443804319782),(422,8560329705972183662639),(424,55315034689386229911437448),(425,1585329197751697485),(426,71032730754029767500193839),(427,1058459725644046382),(432,9298239996920775581728),(433,8523413684433464639535),(435,9298240006267967594703),(437,69823804979453883109654575),(438,75264524642109965081051183),(439,8707921672960638025775),(440,927828387811295254),(442,16644522030),(443,8670987648569691291695),(446,71032472508611135775236143),(447,1035925232282550319),(448,126455045496879),(450,1139543212648317135),(454,623997044324487282064853745711),(458,1121523315976249390),(460,8633846428353745231919),(462,13355924648407215857675),(464,1085494517279367214),(466,1139539913509019694),(467,1044962122310950958),(470,8560329705972183736367),(477,9187564043224904507438),(483,1396146123604934675),(484,932331994753646625),(485,1062978719373680686),(487,1585399025263312928),(489,71335294236808805857968175),(491,1139547609620979900),(492,963884131992879242),(495,1139534414675697817),(496,126458200121478),(497,9335137998015349202990),(501,704545),(502,8670956117324985524369),(504,916146661580637557451898896431),(505,16644522142),(507,8744815161659289624718),(508,123154966364193),(510,131951059410991),(536,1139532212364083233),(541,1612345298024603689),(551,8276094665860934852607303108263946),(560,1504246261309030414),(561,9335137998015014060238),(562,139103321661585),(563,1585329197751590944),(564,270248416054075421),(573,1837530776011939919),(587,9335174029561348718773),(602,1080981022584717456),(604,1008923428546789520),(610,86441553765684210439544854),(625,108203325476540737525309487),(627,986405979695562898),(633,1139533865859399713),(635,1139543212111134889),(637,188022327492630),(639,1540278906820018198),(642,1040449725315358862),(643,1058466323049431179),(658,1085491219952566425),(662,1540278906014588953),(669,1558296054712647754),(673,1302574),(674,1139547061005811892),(699,626472924366164547869290889416),(705,1121528813467689120),(709,37480648475195075696345126),(712,76171514195260712118812839),(716,130304208887976),(717,4612122900030191558685),(721,86445796845599329597259807),(722,3210048751038095417370),(729,193520556802080),(731,193520556703776),(742,792727004046802990),(750,12617982821814394675215),(760,1693419988130259017),(762,119857237205085),(764,1058470171944599757),(781,111230030490288337657135151),(796,14630445078),(798,55616380669045303061651592),(805,1058458625931321514),(813,416),(815,1135009372893839515),(816,1657386792527921232),(817,1657386792527921200),(818,1657386792527724592),(819,1657386792259289136),(820,12618554831202262114374),(830,436892599731879950),(852,206716307144808),(853,1693419988130267192),(854,206716307144760),(856,123155503128607),(861,4612212999513684181024),(866,1711436585663037500),(869,32439284351002),(875,11437229051170372370439),(877,58830784872486),(878,424),(879,62128917176352),(880,4612194957624229470234),(881,1085454381278830623),(885,213856219643910),(886,119859249930267),(889,213308745809960),(890,222652312666118),(891,224851335921670),(892,224853617901608),(896,3514655),(897,3547451),(898,123709890977992),(901,3210048753238729482265),(903,9187564045424532250829),(904,2914833287466285522969),(906,3357573164031870754841),(907,1058466322848489614),(908,4427475311459307946008),(909,17594266599438),(912,3318049),(914,218256548134952),(915,220455571390504),(916,216059672625224),(917,1116976278861160472),(922,3350823),(924,120960977649866),(926,1396148323836420118),(927,463901001343385614),(929,1121528813870309583),(931,203421664428114),(933,139103993340057),(934,515045622238861879591110434838),(937,3547447),(938,16175046832),(942,4612194984015663063088),(950,10551929453568162258970),(953,136904298438801),(955,138550948626493),(957,224306009833544),(958,188031119835158),(960,1062978718434410635),(962,76170591758938245439946782),(964,3481935),(965,3514703),(966,67707963308071667656384545),(968,3318099),(970,67706339863979995392180257),(971,409860003831472142),(974,3514711),(975,5755947167477362286647),(977,225331384312115152915699851293),(980,3514715),(988,8634085119684489592865),(990,3514721),(997,1139539913039519898),(999,13651644583316341571634),(1000,3481959),(1001,1139531116610969805),(1008,206716575621224),(1012,109412398870107956376723535),(1016,47833453879327),(1020,1139544861244612796),(1021,3416435),(1022,481918149437308975),(1033,126458200178759),(1034,3449191),(1036,11585118278274758623261),(1039,68727597662268),(1040,1139534414742806685),(1041,62128917282895),(1044,420),(1048,66526963695648),(1054,927828394320977935),(1055,871585958248666644077842006032),(1056,941321048107474976),(1063,9187564042676491477199),(1071,391843406298734606),(1078,481918149437284378),(1089,1531950),(1090,916146359718113004724490223646),(1100,7600878300365559554063),(1111,7896044219949998620695),(1133,8043744286519219970071),(1137,13651612981694099316791),(1142,63777782030386),(1144,1116992773346967574),(1148,12322934001327489499206),(1149,14228791499),(1153,11142342353119804121105),(1154,16711950540),(1155,409868250168680467),(1157,1058459725644046478),(1160,128658296061990),(1161,1693419988130340967),(1163,413),(1165,8486430115495793778730),(1168,6510215200),(1177,116562259992721),(1178,1657439569421631536),(1179,3547423),(1182,355810211233259546),(1184,114363101986887),(1186,1067469673812541582),(1189,563016480049291293),(1192,1139543212648366288),(1193,1040449725315334286),(1196,14020088509751536082989),(1197,851248505401106459),(1199,3449143),(1206,1040449725382910154),(1207,623988277582909994478114914452),(1208,139103322218696),(1210,1139531116141191322),(1211,14430077081),(1212,3481903),(1215,8389599288),(1216,6510313504),(1217,120407194820742),(1218,2810167),(1223,463901001410535438),(1224,3547439),(1226,360331405596942367),(1227,139103053766856),(1229,3416445),(1231,213310893555784),(1239,3416411),(1243,8043708259925788590112),(1244,8301989706252201984112),(1248,1540287703248683087),(1251,14630445139),(1252,13208413754460270542886),(1253,1053929181136314398),(1254,94909310897861870236352559),(1255,86441553801710807428620317),(1256,132505111175335),(1260,1139539913106604205),(1263,3449203),(1264,132506722214088),(1269,131955220553809),(1271,8121024568),(1273,113808983597127),(1274,15054128499941815476256),(1276,1918659564040838266886),(1277,32340684347767820887670790),(1278,1135043456143368222),(1279,11142315338119445266446),(1280,132505379938511),(1283,13208332681418425950255),(1284,129207784136843),(1286,129207784038539),(1289,1139543212648317098),(1293,1139544862318485724),(1294,1139531116342493384),(1296,9298244509318241820880),(1299,1013430325232271517),(1300,3481963),(1302,139104060407989),(1304,3416427),(1307,1121528813870358728),(1308,4612095893826194300954),(1312,13356005721448725102666),(1313,1121528813870252208),(1314,136351656902713),(1321,1058469622188712090),(1322,1040449725517127830),(1326,1139539913509298381),(1333,1810641),(1340,102265185861665),(1343,30790016974870),(1344,544983387359035417),(1350,111230030490288337657126959),(1351,8486466158589753508040),(1354,1121523315976364201),(1359,371),(1360,12987016787981905813536),(1363,891425031574052344718489616454),(1364,11437373169657520209951),(1365,123155772538913),(1366,1135043461647253564),(1368,1053968768856514614),(1369,1121528814205984976),(1371,123623216985036756824997898),(1372,26297235985448724523532298),(1376,91277847448039477437923375),(1377,720663361888641039),(1378,1139547061341741275),(1379,129207314800844),(1382,120960976576539),(1383,4612167936026800939039),(1388,9150593953743256158238),(1389,563012083009773610),(1390,114860719424487787185266717),(1392,1121528813870399654),(1393,9298240006267967611082),(1394,9298240006267967471818),(1395,12618009843415447429145),(1396,83566574952471),(1398,1085491219147604110),(1401,13355924651156800397354),(1402,563012083009781840),(1404,76473745650166570851860680),(1405,120960977616923),(1407,9335174027361318961352),(1409,1139543212648267957),(1416,136904701452454),(1417,113652309244507547402813512),(1420,139103053611165),(1423,132503232192657),(1425,14020088512500718198876),(1428,10994750418568285085706),(1435,1085496717980950733),(1436,7785431122),(1437,986406530055225478),(1439,198465338834984),(1440,1058466873409265803),(1443,8523413693231168536710),(1444,37781108826483329887191071),(1445,58830784905258),(1446,139104396075209),(1448,1139539913039593677),(1449,1058469622188785869),(1451,1085481871217631337),(1452,26391433527334),(1454,9298244509318174744777),(1456,1139547061341618381),(1458,121510733349021),(1459,297137346941367964621597106216),(1462,1085496718383489169),(1465,1085496717980852429),(1467,16711868620),(1469,1121523315976560841),(1470,12987070831177098764368),(1472,16711778457),(1473,1121528814138884321),(1476,1139547610493149365),(1477,1139544860908806325),(1478,1139547609687875765),(1479,1139539913039519931),(1481,1612416766616059942),(1482,409845160357371918),(1483,1139539913106366621),(1484,53332421107741),(1486,17044175241230),(1487,71032472540144030755012755),(1489,130306826453197),(1490,481917599077490714),(1493,9335137989766931775669),(1496,1044962122311327951),(1497,59380809392170),(1498,8892389116448727556303),(1499,1013430327044595917),(1501,14020088505352952709171),(1502,123155906789409),(1503,15034097696),(1506,626472924366164547869358022856),(1507,986399382491603098),(1508,1666400588180938805),(1511,13651072556336153288754),(1514,10551929453568162258958),(1517,1053968768856653883),(1518,14832722120),(1519,1139531116342124698),(1520,9298244509318241714379),(1522,1058460275534569670),(1523,13208922725544895512623),(1524,139104396075212),(1536,481917599413035034),(1538,100067437764751),(1540,76473708756678421285077164),(1544,188022595969094),(1545,563016480384835613),(1547,136904298946762),(1548,1139543211507310793),(1549,117661972979861),(1550,139104597410001),(1551,57181517660198),(1552,6107619350),(1555,123708950945945),(1558,16913440948),(1562,1116992771535577142),(1563,1842004685268148230),(1564,1824007878944710662),(1567,129206643695786),(1568,85214298890262),(1570,120960977551507),(1576,1040453024387555530),(1580,1040445326731173919),(1583,1040445322906222615),(1589,50033618034741),(1590,8265082710607321956496),(1591,76473265746556739791331473),(1594,1396148323836420134),(1595,8080637785666252587147),(1597,1135039063399309484),(1598,837756402578751502),(1599,1040455773166624934),(1600,986402131404865678),(1602,203423811911730),(1604,31131758528153741401669642),(1606,981902930159517831),(1607,13651113082135461191735),(1611,127008760782983),(1612,1139531115805270173),(1613,11585118260682304167978),(1618,129207784546474),(1620,1540278906819895327),(1621,123155906691105),(1624,12322934001327489499150),(1626,13577731441903123890273),(1627,113260301246479),(1628,164378196393990),(1629,3039585),(1631,138548934877277),(1632,127008760971335),(1633,1139539913509134509),(1637,1139547060939006167),(1640,13577348635934797389872),(1643,1121528814205984944),(1645,1139547610761617589),(1647,1139544862318485692),(1648,1139547610761887925),(1651,990912328639144093),(1652,13355929156955920621615),(1660,15101141145),(1661,8892344068353730928655),(1662,1139539913106628796),(1665,16980254908),(1667,1121528814205788361),(1672,1058466322848104590),(1680,9298240006267967209642),(1692,8486430102296889712670),(1693,1135044010865787060),(1696,1085495067438088337),(1698,11437373169657520111647),(1700,1819518574713471015),(1704,12322888959833724805134),(1708,8744693534779314937998),(1709,11585118260681968443421),(1710,9187564043226314358990),(1711,1837537373954220104),(1718,1040445877024596103),(1723,8671010166567827783815),(1724,1751932692720738310),(1725,1121530463808970936),(1726,127008760971369),(1727,1085496717511073962),(1730,1751930493697449994),(1733,9335169517714377277593),(1734,112443752373287389384572978),(1736,1121528813467697312),(1742,1612416773058781222),(1743,891425031574052344718489354278),(1745,1058466322848104531),(1746,11437526291494759424041),(1747,6288294709540321106910483858055195),(1750,299598718729367594470465421318),(1751,1121520016233332893),(1752,9335174032310597722319),(1753,1000367381845491118793814278184),(1754,1823983689688825871),(1760,1085495068646301872),(1763,129206173704365),(1770,1010267275345448851108805279782),(1771,12765561280206010277919),(1772,1121520016166199441),(1776,119855156830240),(1777,138553095626784),(1779,1121528813870096557),(1782,1121528812259319953),(1787,188029843759191),(1790,113259361722383),(1797,123155504037921),(1804,9187564045425673101465),(1805,13651032017342168522807),(1808,1499182),(1810,1824007880823758854),(1814,9335174030110903509197),(1817,13208350699117684908079),(1824,9150666051479267893455),(1827,14905478146905801613352),(1834,11142761248908380553254),(1835,8671005660219421368459),(1846,131955220553820),(1855,94909975052706117683920943),(1858,9187518998432672465041),(1864,10551803340134145040398),(1866,28110587807869520008265734),(1870,1121528813870252205),(1871,9187564045425672847533),(1872,66526963794000),(1880,1139539912234213546),(1890,16912425077),(1892,235851351777350),(1894,1558295504688332826),(1895,1121528814138876129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b842ab8acd1181 0x1b43cf80ed826e 0x2c417e8ccb119a 0x232441489df1196) (w 0x1b604e886b1156 0x23343cf80ed1295 0x22fc54088550e96 0x277c04e886b00da)) (q (w 0xbf446588c91052 0x32c2036c0b11156 0x12ec45e84fb1586 0x15fc2a783ff0842) (w 0xb1a04ec17b1932 0x23043be811704e6 0xfb2058c3eb0042 0x68c7508e6d08ee))) (q (q (w 0x3b6461886b0186 0x45e466868b0351 0x230c05880ed013a 0xbf446483eb0c22) (w 0x277c183879d0f16 0x45a076c1e31052 0x2a0442a80ed0e96 0x184445588cb05fa)) (q (w 0x19c040887f0b96 0x19e03683eb0002 0x2c644cb837b00a5 0x1a245a68a1b19be) (w 0x22ac0c385c10d06 0xcbc08b882913be 0xbf400085cb0c22 0x232c03380811156)))) (q (q (q (w 0x19e0bd8bc680a7 0x1b5a036c09f06f9 0x261419d4081823e 0x22fc07d8854813f) (w 0x29745bb8b81158e 0x3b602986df117a 0x3ee5a88ac70111 0xbf40298a9f0136)) (q (w 0x1c5442a41179156 0x22fa097c8c10a36 0x45c460812f02fa 0x22ac43f88c901da) (w 0x2ddc02940ed80a6 0x8841ed80b8822f 0x65404789d90012 0x15ec20d83cb145a))) (q (q (w 0x419c81170c8e 0x1b42047c32f00a6 0x1a741c98b810c8e 0x2e66fb80b8822f) (w 0x3072076c0ed1185 0xf8c4a882210d3a 0x3b42fe805d0c82 0x4029832f0672)) (q (w 0x3ec04d819a81db 0x232417e882913be 0xf4a04dc0531156 0x15ec20d86d51682) (w 0x5c415940fb8c8e 0x22fc18b8c2102de 0x277c36f88bd015e 0x232446088290cb6))))) (q (q (q (q (w 0x4308832f1156 0x96c06340af80a6 0x4be30285e10bbe 0x26c07680af0a85) (w 0xf3c00185f4815f 0x277c47188bf1302 0x230448b88290f6e 0x3b404d80af1156)) (q (w 0x2efc4a840039186 0x402980030bfa 0x26e5c081308007 0x32d446440af8a86) (w 0x245c57f87f30c5a 0xddc1a685e90c06 0x842fc812f015e 0x2ef408b8220815f))) (q (q (w 0x150c1ca83a50262 0x184405888aa81db 0xc1c3ce80010b96 0x2bc076882913be) (w 0xc0008053065e 0x845a88b80815f 0x192413f8c6e8163 0x20043ce80b90442)) (q (w 0x3c405888c111c6 0x32ac0988bbd022e 0x402985431156 0x2aaa058c00307d6) (w 0x78c4648b81013a 0xc1c3ce878b07d6 0xcbc05780b10672 0xc0108b5100a6)))) (q (q (q (w 0x22ac47188c0813b 0x2ce205cc3eb0163 0x20a44ef86830272 0x277c04e80b881db) (w 0x230c00180af1052 0x2e0407d80ec813b 0x36c42a18d5d0b82 0x30746558e0b0d12)) (q (w 0x17f43208951004a 0xc01083eb013a 0x25c2001c00100a6 0xe5411040258c06) (w 0x191c2c2836f145a 0x941a6409d920a 0x27410d83a50542 0x28b43238904804b))) (q (q (w 0x23c0bd8396813b 0x24145a98a5319fa 0x14c0018573013a 0x276420d8904811f) (w 0x14c0018573011e 0x14c4828002811f 0x14c2898002813b 0x170407688be815f)) (q (w 0x191c3678689011e 0x14c012809d0b0a 0x2bc001832f0002 0x230c47c88bc8007) (w 0xedc00183671192 0xffc2f383070f16 0x195c1b78623059a 0x9600080031a42)))))) (q (q (q (q (q (w 0x941058b771ab9 0x22012c00100a6 0x31145048355047e 0x106c2fc819115c6) (w 0xc0008025166e 0x55425d8554804b 0x277c17e86cb0d0e 0x9ac455808f9052)) (q (w 0x23a04ec4210c4e 0x23e2e0826b0c42 0xe421082870c4d 0x150c04d80bc815f) (w 0x22fc32b85c1013a 0x14c001802516ee 0x2ae42b388228137 0x22f465888f900f6))) (q (q (w 0x131c46188cd1192 0xbf4341868709be 0xa1c31383ff1156 0x26c19c80af031a) (w 0xc1c414878b13be 0x2ddc45f86570b82 0xcbc0298003004a 0xfd409284b280f7)) (q (w 0x2c4204dcab319ae 0x278453583a10052 0x17f404d861d0e72 0x197a014cb770416) (w 0x1394278854f018a 0x28dc1da8221064a 0x335c1fa84b305d6 0x82c2fe832f1566)))) (q (q (q (w 0x4029800300f6 0x6b400284e68137 0xbb460285930486 0x13b458883fb13a2) (w 0x1ce44f08a6b0eaa 0x2ddc014809b0c3a 0x14c197807b0bfa 0xa601280010006)) (q (w 0x94313808f1155 0x1a1a03dc0290836 0x12ec41489df006e 0x942e0807b1746) (w 0x150c14d40258052 0xde00181ab0053 0x130c5738b8110a5 0x1e7401b88b31162))) (q (q (w 0x2ddc45f8025060e 0x3e4466403780a6 0xc1b088c280f7 0xde01b8025011f) (w 0x22ac00180250051 0x378c4614029806e 0x9404dc003006f 0x1bc23b8202813b)) (q (w 0x56c4b688c30a36 0x2be0298001065e 0xd5c05cc3f90139 0x157406540298052) (w 0x31643f88c3017b 0x22ac2a180030535 0x94014808f811e 0x233416d88c08053))))) (q (q (q (q (w 0x1d4c4ef80810197 0xbf41f581071052 0x26c078c8ab01db 0xc00085cb0c22) (w 0xa601280290137 0xa4000814d0171 0x210408040b980a6 0x230c46688c1136e)) (q (w 0x9400180530002 0x150c05c80290cb2 0x4c41dd8b808173 0xa405c85431956) (w 0x230a05cc0530002 0xfdc55940f99bc2 0x35042508095075a 0x1c3c5c081311c16))) (q (q (w 0x2c207dc0210bfa 0xfac07d8d5d153e 0xa405c809d0042 0x14c000832f004a) (w 0x166c0bf886a804b 0x233417d82fd00be 0x2400188ab1186 0xe4000842105a2)) (q (w 0x10843258b77117e 0xa6012827f00a6 0x150c20b80af10fd 0x22ac014805316ee) (w 0x22fc2a1807a80bf 0xa400188ab00be 0xfc465d85b68053 0x10844b68c5108ee)))) (q (q (q (w 0x1b44c18da280bf 0x8444ef887f0d0e 0xbf41bb85c11052 0xbf402f88bf00db) (w 0xa404d88c31156 0x15740b140298002 0x230c46688c10162 0x1e4043405f917e)) (q (w 0xc1c3c58107126e 0x1ee01482f280f3 0x35ec1ae851b00bd 0x12cc25c8d7f0d4a) (w 0xfd414782e9053e 0x3a743228e9f08ee 0x14c197802900f6 0x86c10f80030002))) (q (q (w 0x2640044029804a 0x150c1688bbd00bf 0xa41f588ab00da 0x1b600084210072) (w 0x8cc03087351abd 0x2aa41df83b9049e 0x21fc162814102e6 0x230c1f585430262)) (q (w 0x245c40e82fd119a 0x8aa030c1070ea6 0x5cc5548b9d06ca 0x21fc65b811d1692) (w 0x1ee083875305fa 0x153c4b784eb1835 0x87c0bd88230aae 0x230c01081e3004a))))))) (q (q (q (q (q (q (w 0xc466807b117a 0xa41f5806d1156 0x39b204cc0010b96 0x2df40308099197e) (w 0x22f44f589170f6e 0x22ac46188cd1192 0xc02986a70b96 0x1b4000802907d6)) (q (w 0xba46368dc680c3 0x18474e8e9f07ea 0x94000805300da 0x1eac111823680c3) (w 0x21fc0728dd70b9a 0x15742618cab05be 0x230c46688c10a86 0xa41f580031156))) (q (q (w 0x26c012827f00c2 0x184047406d80c2 0x172c30880f100da 0x18401480030002) (w 0x1a940a78d7a80c3 0x382c06184b9037a 0xfd417482a7146e 0x18474e8e9f1bce)) (q (w 0x87c01481e300da 0xc0008053004a 0x144c5db8904804b 0x22ac0ed80528053) (w 0x7ac07988cc80c3 0x22fc00188ab00c2 0x14c01280290a26 0x1b60278a7880c3)))) (q (q (q (w 0x150a047c04f0791 0x184455806d01da 0xa400185cb0c22 0xa60008053004a) (w 0x1ec08e81ef0ed9 0x1d4c03f8513117e 0x22f443f8107126e 0x42e588ab119a)) (q (w 0xa4012800300a6 0x12d447d8c1680c3 0x308203dc7731b5e 0x1fe46080cb023e) (w 0x241204cc20100f5 0x91c0aa809b94a6 0x9419780990eee 0x26602980290006))) (q (q (w 0x199c15f826308c1 0x1dcc23b83fd1bfa 0x206443582011b5e 0x1e2c2a180991182) (w 0xc1c3f989910e06 0x22f417e8917020e 0x445588cd1192 0xa402980250006)) (q (w 0x144c45f402980c2 0x14c767800080c3 0x28e2014c0250052 0x233443f88c10dda) (w 0x14c01288ab027e 0x276001802907d6 0x26441489df00fd 0x22ac1f585cb0c22))))) (q (q (q (q (w 0x40018029013a 0x402980251d9e 0xe1d885768003 0x231c12480bb0ed9) (w 0x4083893710fe 0xa61738886804b 0x2872029c0a116ed 0x1fe5bb83af082a)) (q (w 0x21ac1ff817f0aa9 0x231c124859b1482 0x26646188cd05f6 0x2cec03f80091192) (w 0x28c402988ab05fa 0xe41f980010cb6 0x14c01288be80a7 0x9246428098804b))) (q (q (w 0x196c51880091192 0x20a44ef82fd0072 0x1a4c12786f280ff 0x1db40b98aa91af2) (w 0x231c1248bdb0382 0x24dc19788cd05f6 0x196c51881070ea6 0x2c03f409985fa)) (q (w 0x22fc45580250132 0x9e2005c00100a6 0x230c46382490176 0x9635c8001118a) (w 0x2a82014c8ab0052 0x231c3178079039a 0x233446488bd10fe 0x1fcc3db88c51186)))) (q (q (q (w 0x2c4558029122e 0x9443f400b8002 0x4a43e740299156 0x231446186ed118e) (w 0x441489df065e 0xa4455800b05fa 0x93c38c400b90fe 0x41c3a981731552)) (q (w 0x1a4c43f82fd07d6 0x196c518868b0382 0x20a44ef85c30d06 0x9340e2402985fa) (w 0x386c4608029119a 0x4c42e182fd0282 0xfac46388c51156 0x441489df0016))) (q (q (w 0x9240e2400b8a86 0x441489df0ae6 0xa645582fd0016 0x15d42a68ae91881) (w 0xffc43584bb184e 0x9245208d5b0d0e 0x233446482fb118e 0x20a44ef81070e06)) (q (w 0x2c000865b1462 0x14e01488ab05fa 0x1dec23d85ed15e9 0xe743488403010e) (w 0x231c1248bdb1482 0x233446488bd10fe 0x196c518832f118a 0x14c01488ab0002)))))) (q (q (q (q (q (w 0x2f3c03040298a86 0x21fc46088c7002e 0x441489df118a 0xbf4014800b0a86) (w 0xc7c00b40299156 0x22ac17e8543110a 0x277c0f1814707d6 0xa400580011052)) (q (w 0x23c00b831c80a7 0x27e2030c5430002 0x174c26382510462 0xe7434386930db6) (w 0x9245ed88130382 0x231446688bd118e 0x196c5188815065e 0x1e641489df05fa))) (q (q (w 0x20a44ef800b00c2 0x841f580531156 0x33a2005c0010052 0x9245f38ac10cba) (w 0xcbc46288c9118e 0x205408389911156 0x432d8a311052 0x2d4478400b8016)) (q (w 0xa672083df117e 0x6e005801b05f5 0x14e0eb80e5079d 0x1db40b4800f0265) (w 0xbec0b9811d17aa 0x2dec029800f917e 0x24dc48b87b70b96 0x22f2029c1070ea6)))) (q (q (q (w 0x230c029807f88ce 0x144c46489170f6e 0x172c2e4801b001e 0x1d4c49b88ab0016) (w 0x3082007c001020e 0x3304162401b8206 0x172443f81730446 0x4083875307d6)) (q (w 0x3c455800b00a7 0x64369400f8a86 0x23341bd886b0afe 0x30043fe8157139a) (w 0x21fc17e8acf04ea 0x41c38188ab118e 0x4d2043c001001e 0x10e40d38069012a))) (q (q (w 0x22fc41883cf01fe 0x172c22a8e411302 0x232c0bb89170f6e 0x172417988c91186) (w 0x1ff460080870016 0x22ac17e8001118e 0x25d457c4069801e 0x8f44c0408f932e)) (q (w 0x17245bd808f1182 0x1a403f8155118e 0x245c3db800b1186 0x300413a88c90d72) (w 0x446387fd06f6 0x1a600788ab05fa 0xb44358d031041 0x232c0148da5117a))))) (q (q (q (q (w 0x41c3a985c9065e 0xbf446387fd06f6 0x7ac04782b08053 0x1fe2047c15516f6) (w 0x20ea00cc5730032 0x2304158807503e2 0xa404788bd0032 0x30043fe837b00d2)) (q (w 0x172446488c704ea 0x3c183878b0016 0x22ac17e80870002 0xf5c26b8bde8033) (w 0x2c8c37c844e80d3 0x123c30d40759b4a 0x9a2047c8c91076 0x254238847700ce))) (q (q (w 0x232c047807f16f6 0x2c2e488c300ea 0x245c40e87f30f6e 0x1c0c73f80870ea6) (w 0x1ff41c18285020e 0x186402183ff05fa 0x232400c88cd0c5e 0x300432d8a3104ea)) (q (w 0x3c00088ab118e 0x12ec2a688c080cf 0x2c8c09b85570a6e 0x22f203ac3ff02aa) (w 0x1fe0f58773151a 0x186403380751196 0x39fc13a8c010c5e 0x1fcc46488c7119a)))) (q (q (q (w 0x41c3818917103a 0x196c518882913be 0xbf40438001001e 0x135a00cc0191156) (w 0x2f7c0db84eb01ee 0xf944cf40678afe 0x3a841a986eb0d1a 0x8f40b78c8f1822)) (q (w 0x215403388c102e2 0x1e7448b87b71502 0xbf441489df060e 0x85c1c3409982aa) (w 0x3894635876b0fb2 0x1a407481b6813b 0x274460857f17be 0xdec0aa86b91196))) (q (q (w 0xa4461406990d6 0x21ac03486a70132 0x1ff40d0808106f6 0x21c17e82751802) (w 0x172c45588c9118e 0x1d4c48b87f30016 0x78c000800f020e 0x2e00c83eb0042)) (q (w 0x7e2014c0951901 0x2d9c10c852d0e42 0x1d742018b7d04aa 0xfac45e89eb196a) (w 0x23c05588c90c5e 0x78400d88c080d3 0x23c03480950052 0x1e7448b87f30f6e)))))))) (q (q (q (q (q (q (q (w 0x6fc1f581e3060e 0x1fc461401b87fe 0x186403a88cb0036 0x18bc73f81550706) (w 0x30043fe81a1050a 0x21c46682fd04ea 0x1fcc45588c9118e 0x41c3818917103a)) (q (w 0x196c518882913be 0x2c00c8001001e 0x33e428f89b88017 0x3e35c8659040a) (w 0x21ac0f481fd00cd 0x260411e81a71182 0x232c1978309118a 0x264413a801710fe))) (q (q (w 0x17244148815020e 0x1ff41bd8c0102aa 0xdd4455800b05fa 0x230200cc001118e) (w 0x55403385b3047a 0x6cc18488c48037 0xb443581fd0036 0x5c43f8019117a)) (q (w 0x264418387bd04ea 0x36942e48829102a 0x300446581070ea6 0x2c17e87fd06f6) (w 0x446383751156 0xf94202877a8033 0x14ec3468ea10dee 0x8f40b781711822)))) (q (q (q (w 0x19c46084c3191e 0xfac0d0808110d6 0x232c00c81e30042 0xc1c3d4879d04ea) (w 0x20a44ef81070ea6 0x1ff41bd8c0102aa 0x231c1ba88ab05fa 0x35f446240198002)) (q (w 0x31d4111822d13de 0xcbc2e48019148a 0x41c3a988cb1156 0x66461800106ea) (w 0x31d40cc815f10d5 0x41c3a9832f0e7a 0x640078a450037 0x22ac463887f06ea))) (q (q (w 0x2c00b8001065e 0x6659f85fa801f 0x96c5c08b7703b1 0x9641b683ad0c9a) (w 0x1724014c5fd0bc2 0x22ac01282fa805b 0x31d41a18d7a804b 0x178411082230d3a)) (q (w 0x17f402e85c9072a 0x1d4c000802500d3 0x3c00588ab020e 0x9d411682d8804b) (w 0x205446388c50492 0x1d6414865b1462 0x9445586b90002 0x41978025005a))))) (q (q (q (q (w 0x14b2012c00f0016 0xb64298111013e 0x1c2c3a88ec910b1 0x2ddc45f802d00d2) (w 0x6944f08ce10c9a 0x35ec1f7834306b6 0xedc110869d064a 0xa42ef83a70446)) (q (w 0x419785c90bc2 0x2c00785fd00ba 0x150c11a887e805b 0x41c3a9873d004a) (w 0x1ae400080751156 0xa741b440699156 0x202439382711766 0x92418d8d8d0876))) (q (q (w 0x1c0c46381d5118a 0x20a44ef8815020e 0x22ac17e806900ff 0x3c35386b90002) (w 0x1a4716890480d3 0x96007800b004a 0x1ae400080750a85 0x22ac17e8aa910fe)) (q (w 0x941f581070ea6 0x1ae445582fd00fe 0xb4000800f0d4e 0x232c76281d4801f) (w 0x3c45582fd004b 0x60445f402d8002 0xc9c0b284ca80d3 0x86408587150f22)))) (q (q (q (w 0x81c21d87190632 0x1a4434981c10d0e 0x231412488cd10fe 0x1d4c49b88c703aa) (w 0x196c5188815020e 0x20a44ef82fd0d4e 0x3c455807f8a86 0x33a2016c02d0002)) (q (w 0x92403a87fd0d7a 0x196c51888c703aa 0x21e455807585fa 0x1e2016c001005a) (w 0x2c2a18cab0286 0x3c01683eb0042 0x22ac03a88ab0002 0x1e445f402d8002))) (q (q (w 0x18403f40758a26 0x22ac17e802500ea 0x3c41489df005a 0x404340258002) (w 0x2e4c5f04025804a 0x28040228471076e 0x1aa41f48b12805b 0x256437c87db1062)) (q (w 0x196417e868b1b4a 0x204401285cb0016 0x326c3a98917103a 0x22ac083870304ea) (w 0x39fa022c00f119a 0x6c17e8a450592 0x2c000800f065e 0x6e00b887f1156)))))) (q (q (q (q (q (w 0x1c0c46580451186 0xdd400088c7020e 0x1b040598ea0808b 0x1c8430c820f03f2) (w 0x27e410c80430076 0x1ff46d2808112b2 0x4dc609819301c2 0x5c60082fd0d16)) (q (w 0x1d4c4c88917103a 0x196c518882913be 0xdd446382751936 0x22ac00081070e06) (w 0x232c461800f119a 0x231c00d804507d6 0xdd400081070e06 0x2f844a288bc802f))) (q (q (w 0x20ec23b84851566 0x13bc0928c051242 0x31d41a18d7b03ea 0xcbc2e48ae10446) (w 0x5c08387530bfa 0x3c00588ab004a 0x14a00dc8c30002 0x6c45580250a86)) (q (w 0x2b84111834a8037 0x6c19785c905fa 0x41c3a98025002e 0x6e000800b1156) (w 0xcbc00d85c90719 0x94000800f0016 0x2e44b8001802e 0xecc001400f9c42)))) (q (q (q (w 0x5e24e82448007 0x6e00583a307e5 0x3a012c3a30015 0x51445f403b8672) (w 0xdc0068a5d16ee 0x230c46083270f2e 0x6c22a887f0dda 0x3c2e383770c22)) (q (w 0x874052400d9156 0x108402489970e2e 0x3a1418640458072 0x2ddc0ad84171d62) (w 0x22ac0c5887e80a7 0x155c4c088c280c3 0x6c01d813d0092 0x124030800c8093))) (q (q (w 0x12452e89048093 0x21aa03ac5c70036 0x26bc56e883b1bb2 0x196c40e870300e2) (w 0x230448b81070f2e 0x3c00d887f119a 0x171c1bb80751156 0x230203ac049001e)) (q (w 0x1e601d887f03fe 0x4f403c821501a1 0x1d4024801b0076 0x24cc5f283b48093) (w 0x18f4290803307c2 0x4f472b80090246 0xd646558bbd0042 0xe402f40338262))))) (q (q (q (q (w 0x6c01d8bbd027a 0x15c5cb828680bf 0x2e042c68eb1092a 0x233203ac01b001e) (w 0x4c41f58075018a 0x17c4608cab177a 0x6c024806d0092 0x20ec037805480bf)) (q (w 0x2ec48180030396 0x41c46683ff1322 0xc1c56d832b0e02 0x21fc463818f0492) (w 0x2324007805f118a 0x1f413d40038036 0x10343198301070e 0x2e941708b990f2e))) (q (q (w 0x23041958bb310da 0x63c46182490dda 0x2324462887f118e 0xc007805f1156) (w 0xc01b40758d72 0xb5c10c403780ea 0x32244ff82bb1b6a 0xffc5b28c4480eb)) (q (w 0x18bc17c861910d6 0xe45e283d9119a 0x17240308b7b0192 0x232445580370076) (w 0x28c4461818f118e 0x3c02f865b1336 0x45403a40378036 0xc9c17089910c66)))) (q (q (q (w 0x10340838bb3117e 0x231428986ed1182 0x6c01b80030392 0x17c0c788c71156) (w 0x2f1403c4003801e 0x6c00185130a46 0x21aa001c03700be 0x20ec6ec877708d2)) (q (w 0x2644455818f1206 0xc00d800f020e 0x21fc01b805f1192 0x1c9411382c08007) (w 0xe1c03a876900ee 0x2e94436830105ee 0x1ae408389910176 0x9d45d986330b86))) (q (q (w 0x1640cf88c5001e 0x17c45588c70076 0x67201bc0031192 0x230402b816d03f6) (w 0x2f1458c849500c6 0x6c01b8b7b1702 0x16401081e3001e 0x22ac65581310076)) (q (w 0xc02f85c9118e 0x9d456d88c8806f 0x3c02f88ab118e 0x2dc02a4057919a) (w 0x5fc290863d036a 0x2d94004812301ee 0x32ac0f1813d0072 0x230202ac13106b2))))))) (q (q (q (q (q (q (w 0xdc46683eb018a 0xa3446440618006 0x23145bd806100aa 0x28c401b88cd00ae) (w 0x16400d85c90cb6 0x17c46382750076 0x13c00188ab001e 0xc00d803b00b2)) (q (w 0x155c622400390fe 0x724004898107fe 0x3c463818f1186 0x3401d813d0072) (w 0x54c0e540378036 0x724376892107fe 0x1c04463818f1186 0xdc006800f060e))) (q (q (w 0x177c19f80c6801b 0x73c3e985c915c2 0x2fa201bc7430bfa 0x36c436c40398e1e) (w 0x8843278e9d1bce 0x278401c85c9152a 0x17f45c480371832 0x350441d40378e86)) (q (w 0x27fc5ac807105a6 0x264400788c7031e 0x17245708223020e 0xe600d85fd1156) (w 0x6c001800d0416 0x22cc45780f4809f 0x7744604055917e 0x13c70c805508aa)))) (q (q (q (w 0x1d0c01d800f006e 0xe400d8003001a 0x11c2006c003001a 0x3443f403997c2) (w 0x13e05f82ec801b 0x2f842e4826515da 0x5847678a43006e 0x12742c1884f0bfa)) (q (w 0x72c0378aec80ab 0x63c0e486ed07fe 0xc1c380800f118e 0xec001800d00aa) (w 0x12600780490036 0x994576804f1b21 0xdc5f08a210b92 0x17f40b08ecf1486))) (q (q (w 0x6c007803b0092 0x21fc001800d093a 0xffc6838a8e801b 0x9d45d98b4b0c5a) (w 0x844628033118e 0x6f2019ccab0942 0x8841968063064a 0x14a46bd89e11702)) (q (w 0x37b401985fd1d3a 0x32ac45583590942 0x3c01d8131177a 0x340f1801b0006) (w 0x9400d800d00da 0x232446180890007 0x20f40bc88bc801b 0x1dcc019c003001e))))) (q (q (q (q (w 0x21aa006c3f3001a 0x22ac43f8cb71d22 0xc1c380800d0006 0x2e00583a3001e) (w 0x361c0837f0f29 0x84c46084bb0a0d 0xc1c3ce83bd004e 0xc84048402787d6)) (q (w 0x9c0818341061e 0x78c5048a0d001a 0x23145de8003117a 0x444b813106b2) (w 0x31da006c0090b8e 0x2bcc5a588c107fe 0x16c00688c704ea 0xc45e80210012))) (q (q (w 0x1b7451488ab177a 0x25c3ca400d918a 0x7c11c85910442 0x14a45c0834100c6) (w 0x4ac0158351061e 0xd645de81e3001a 0x400588970262 0xc1469d400d8036)) (q (w 0xed41a0860b006a 0x18f429483810062 0x1400381230a42 0x4c41ac8bbd001a) (w 0x6c000800b112e 0x149c0f2400d801e 0x34013c773003f 0x139a006c00b0036)))) (q (q (q (w 0x32c4460815507fe 0x230c65b84c504ba 0xc45e802110fe 0x17043a340319156) (w 0x14201acb470682 0x31ec1778221009a 0x1e0461f864b0c8e 0x88c11d8e5504d6)) (q (w 0x60c46084c3006a 0x78c29083b5083e 0x25e400783590042 0xfac41489df0dba) (w 0x444b85290006 0x16c098801b001a 0xde019800b177a 0x2401b81030061))) (q (q (w 0x1c0436e8789001e 0x2600588c9060e 0x3bc2618b9f1181 0x840018341006a) (w 0x48c1f58359177a 0xc60988001112e 0xa946168bdd19f9 0x33c35b821f0c96)) (q (w 0x329461f85db05de 0xc41118e5504d6 0x2a429083b500c6 0x2ef40f18009000e) (w 0x1b744bc800f06b2 0x14a4001882913be 0x6c0068001112e 0x1e00581310066)))))) (q (q (q (q (q (w 0xac1a08351061d 0x78c00282410256 0x179a004c001112e 0x231c2e4827503a6) (w 0x14a400483dd000e 0x3401086dd12f2 0xc4558bbd0066 0x2c44b813106b2)) (q (w 0x9c007801b0002 0x94005801b0066 0x1dec14489c0800f 0x22fc6a88ab708fa) (w 0x1e243ce81690a36 0xc1c49e867d126e 0x32dc46281070dba 0xc45588bd1186))) (q (q (w 0xc65b8c7c8013 0xfcc00780090592 0x9243404009800e 0x3a5446684e1030e) (w 0x27d42e3856d08fa 0x1fec3d689211302 0x5a40ab8d79186e 0x196c33e87bd0212)) (q (w 0xc1c1b8893d02ce 0x230c45e88ab000e 0x2442a8003196e 0x144c1f9400b801e) (w 0xc2d1400b8016 0x24006c3070e02 0x21fc00588bf001e 0xc0d788bc8013)))) (q (q (q (w 0x230c003802f1076 0x2e1f980090006 0x231c045810d117d 0x5540b487010f7a) (w 0x24f418380131bc6 0x444b88bd000e 0x32dc00588cd0006 0x2400788ab1186)) (q (w 0x144c004c00307e6 0x3445f400b87e6 0x24293800f0016 0x2302004c87f07e6) (w 0x2e46183eb017a 0x33a41698b570ba5 0x1c463820f0b86 0x2cdc5c0400d9156))) (q (q (w 0x2334005800707e6 0x354423b800d030e 0x171c09888c5077a 0x196c51883070f16) (w 0x41c4c886dd0fa2 0x2445e808307d6 0x2e001800f000e 0x160c2ab81590181)) (q (w 0x1b8c0058d910ee6 0xfac0f183f3000e 0x6f2005c87f0012 0x2e0419280fd00c6) (w 0xd642948d3b146e 0x225c0f18131177a 0xbc2fe80010012 0xfcc003800b0006))))) (q (q (q (q (w 0xc6ae85c91706 0xfcc2fe80090042 0x21fa000c0070016 0x2400080070dc6) (w 0xe1af8001804a 0x1e4648cd11195 0x2004c38b0001 0x614000400b8712)) (q (w 0x3e1bc8000801b 0x9f2009c3910001 0xe6c000401b8006 0x9e4418000804b) (w 0x2015c39f0001 0xe3c000403186e6 0xd65c780008067 0x201bcb8d0001))) (q (q (w 0x339c000403b99b6 0x13600181748093 0x2027c78d0001 0xa0c00040519986) (w 0x15e513800080ab 0x2ca202cc0030605 0x2e2c000405b8006 0x6025800080bf)) (q (w 0x1a1a001c0030585 0x44c06d80dd1562 0x22a461a86808097 0x3b3446d40619562) (w 0x22fc18383270f52 0xa5c3ea8aa680c7 0xaac239406d9b0a 0x22fa03ac5c30072)))) (q (q (q (w 0x1e6183879d0cd2 0x225c48d81270e7d 0x151203fc027118a 0x1bc1db84750c3e) (w 0x246c116873f1392 0x9ac46288cb112e 0x9c01886dd0fa2 0xa8c60440819192)) (q (w 0x20604080310a8a 0x232446281211195 0x72a040c081010f 0x27cc33040038006) (w 0x17ac116806f0bae 0x231446588970e7e 0x1b743e889170fe6 0x1894044c62d1192))) (q (q (w 0xc38d408b9236 0x189431680068007 0x231444b8003056a 0xc1c380887f0c22) (w 0x22c003c9170fe6 0x20604080270b8e 0x232c44b84e3118d 0x232436e87d1118a)) (q (w 0x244a040c0270102 0x17ac19e8c1f0cf6 0x2314465811d045a 0x257c48b881110fe) (w 0xfac045c0271052 0x204047c8c9112e 0x246053800e8103 0xbd446181ed069d))))))))) (q (q (q (q (q (q (q (w 0xcf412587730eb2 0x3514110886b1872 0x1444e7876d023a 0x242c5bb88c1117e) (w 0x1bc65b807d1a22 0x1a9c2e386110006 0x257c18387010102 0x2314116887f1052)) (q (w 0x22fa028c027112e 0x47403440958a36 0x17bc2c582bd0216 0x1444638be71222) (w 0x225c032822d1076 0x1ae4040887f118a 0x232401386dd0fa2 0xd140c0806280a3))) (q (q (w 0x86417a83371b4e 0x25e45ac82d705aa 0x8b4414895f0dba 0x9ac148801a80c7) (w 0x241c6da873700c6 0x242c4608ae507fe 0x1bc65b807706ce 0x231403280031076)) (q (w 0xc1c38086110b8e 0x19643f889700c7 0x1fa417a87930501 0x47414b89fb0dee) (w 0x9dc15e804b0232 0x2b6c36d85ed0bde 0x231c5f38249045a 0x1b743e888c5119a)))) (q (q (q (w 0x1fec518889700d3 0x2324032887f0cb6 0x146040802700a2 0x3c13585dd0e7d) (w 0xfac08e833d05e2 0x20a44af83070f3a 0x19c46088c5045a 0x4c40108bbd0026)) (q (w 0x19643f831f03c6 0x36d47234097912e 0x25e439f8b590146 0x24204cc22d0dba) (w 0xbfc17a809904d6 0x8b46a2833d05e2 0x20a44af85c7118a 0x9c44b83eb023a))) (q (q (w 0xa62048c8c910fe 0x1b6c2f7833d0786 0x231c5f3822d15b6 0x26608e88c5119a) (w 0x1f4444b83eb004e 0x21fc414895f0dba 0x232401380970122 0x19a028c08100a2)) (q (w 0x2ef409880138026 0x19e01081e3063e 0x284c32080310a89 0x752040c0510b8e) (w 0x4644fd82f50d1e 0x1b6c2c582bd0096 0x231c5f3822d0be6 0x21fc46288cb112e))))) (q (q (q (q (w 0x20a44ef86dd0fa2 0x9c35c8081012f 0x118c135807e8103 0x1f5203fc3851426) (w 0xaf413b8d9f1b0a 0x281c110858b0496 0x231c124822d00ba 0x196443f88c5112e)) (q (w 0x27636e87d10d72 0x27204ac09510b9 0x9c04086a700fe 0xa03fc0510b8e) (w 0x3e2001c3070e02 0xedc2eb85e91b82 0x1b743e88103008e 0x2912023c06f045a))) (q (q (w 0xbac41d408192ee 0x3444040833b008e 0xc038806f16e6 0x20a44af822d0c22) (w 0x52445f4047804e 0x88465b8d11008e 0x20a42e3805100aa 0xc037807f119a)) (q (w 0x21fc46280270c22 0xd1c19b4047912e 0x8a410c408185ea 0x9dc13785c30dea) (w 0x1cfc001804b0232 0x277c36e87d10e36 0x20a44af822d0102 0x9dc37b8dd4813b)))) (q (q (q (w 0x1cfc025811904aa 0x20a44ef871b131e 0x1b743e8822d0baa 0x27e199897e8097) (w 0x27ec1a482550d55 0x27c04082bf0582 0x28e25089408143 0x32dc052c83b1222)) (q (w 0x8b404e806f00e2 0x27601388c51196 0x23431b803f13f1 0xfe39f8bb30656) (w 0x370433b847715b1 0xf044c7888105a6 0xbfc01f89fb0022 0x281c34180810bd2))) (q (q (w 0x272c1168e330452 0x27f4447888b1122 0x1b743e8809d1112 0x9c41489df12be) (w 0x1b1421e8e948103 0x38c02c8315103e 0x8bc00a86da811b 0x1c6c0e58093011a)) (q (w 0x1a0c40e83070e02 0x20442f8882913be 0x357c40f4015922e 0x16437b889f062a) (w 0x1f403b8899020a 0x17c4071801500de 0x229c61a88a30d06 0x21ec03088a91562)))))) (q (q (q (q (q (w 0x20444ef80811142 0x9c02389171052 0x21200ac07f00a2 0x8b419e8047823a) (w 0x166013882912be 0xf9c1e282571a89 0x8b450385d51b3e 0x33ec250883e80c3)) (q (w 0x84c042408d88ee 0x34440468472810b 0x32dc046c06f004e 0x18433f8085076e) (w 0x36d437b87d90efe 0x1dc03e86a70cb2 0x20c03883070f7a 0x16417f86110006))) (q (q (w 0x257c36e87d1008e 0x252049c0271052 0x1c0438d8bd50216 0x37b44214095860e) (w 0x276041807111a6 0x9c0498221012a 0x540e8805500fe 0x15643f85c700a2)) (q (w 0x12e00185c30095 0x19fc42280a30109 0x1f643bf80610b86 0x16417f8db50dee) (w 0x196401683b3008e 0x257c36e87d10d4e 0x1f4037822d1052 0x9c03880770106)))) (q (q (q (w 0xfe4fd803e808f 0xcf406f83130876 0xf9c03683270676 0x23642e18e330db6) (w 0x20c03b804711aa 0x1964116804b00fa 0x257c36e87d10d4e 0x254023c0271052)) (q (w 0x140a8826680db 0xabc6ac8001019a 0xe433a82ad0b32 0x210c11084a105d2) (w 0x20c038809d11a6 0x9c023806d00de 0x9541378018800b 0x2ce200cc98f0e7e))) (q (q (w 0x15e435d854f0976 0x1e1444382cb0c2a 0x11d423b8cfb07fe 0x28a43e8802d00ea) (w 0x224444580270dba 0xb603788891396 0x18b433c84a716ed 0x2c7c22d88bf0c2a)) (q (w 0xb441e88811a72 0xedc1f38bc90032 0x8b47198a070bd2 0x222444588911396) (w 0x1f4451489df000a 0x9c02a86dd1052 0x54353807f0cb2 0x128403a400580a2))))) (q (q (q (q (w 0x160028896802b 0x1cfc129829305b9 0xedc03c4019931e 0x22f42508d1108e6) (w 0x2ac00c806f0106 0xcec01086590dc6 0x20a44af833d05ea 0x9c11683eb023a)) (q (w 0x144002802d912e 0x2ac00c4039918a 0x22f200cc6590dc6 0x1bc0418071014a) (w 0xcec19e82f50032 0xfac44b811d045a 0x2314013882912be 0x21fc00280510072))) (q (q (w 0x1a7c04486d0800b 0xad448d8a5d00e6 0x1bc004802707fa 0x2d6413580068073) (w 0x8b400285c70072 0x1e01386110006 0x1c45f808b1191 0x3ac35b4007918a)) (q (w 0x22fc6a2834309da 0x20a44af822d16ee 0x231434e8037004e 0x14003803b0c8e) (w 0x2d6416b88c8800f 0x18c4644039844a 0x21fc0138007010e 0xf9c14b4007912e)))) (q (q (q (w 0x2424b80968077 0x28a403440478d72 0x232436e882913be 0x1c44b887f008e) (w 0x2d62003c005004e 0x2b436e4047845a 0x10465c801a80a3 0x1845dd88cc8037)) (q (w 0x1bdc1bd877f0fb6 0x16417882ff001e 0x9ac3128ca50c5a 0x245c40e85c7008e) (w 0x20a44af86dd0fa2 0xc03b808300fa 0x10635380270c22 0x20ec6a08d9d0119))) (q (q (w 0xb4c02ac027196e 0x8b400386590082 0x1b743e883070f7a 0x1844462800300e2) (w 0x241c6d64041804e 0x1b1446082950616 0x232c65b868b1a22 0x1b744bc8917103a)) (q (w 0x1f4037882912be 0x1844466800300ee 0x18b41ff8027008e 0x11c13586250c56) (w 0x8b402a4059804e 0x1b743e883070f7a 0x10402c82d300e2 0x171c0028311000e))))))) (q (q (q (q (q (q (w 0x9c30888c50006 0x10608983c68007 0x11a001c00310fd 0x284c0dd826b05a6) (w 0x9c46280030012 0x225c00380050b8e 0x9dc11281888007 0x14415f871b04de)) (q (w 0x18202ac6dd12f2 0x1bdc3bf87db0276 0x1964020807d0106 0x21fc01e86a7045a) (w 0x231c00a883a807b 0x12c038806f196e 0x21fc36e87d10cb2 0xc00380810d4e))) (q (q (w 0x25a00ac027118a 0x1f44023898f007a 0x1ae4414895f0dba 0xb4c3aa8036807b) (w 0x5435c803d012e 0xc0038005118a 0x2302001c897004e 0x22f41ff8d111d9a)) (q (w 0x70c04187a90c56 0x263c183826b00de 0x171c01388c5008e 0xc44b887f07d6) (w 0x2c03a87b8800f 0x22f400784a1048a 0x9ac037808305e2 0x8b4023898f067a)))) (q (q (q (w 0x78c08e86e3118a 0x257c36e87d107d6 0x1c43f80271052 0x1e0028003112e) (w 0x21fc001802d1189 0x64008803e8017 0x92448888c7119a 0x8b46a2804104a6)) (q (w 0x20a44af83eb118a 0x1c005887f004e 0xc44b80050622 0x13cc2c48430800f) (w 0x77c027828a8017 0x17c5d5800f065a 0x240058b030646 0x1410f8027000e))) (q (q (w 0xa003c00303c6 0xa005c0070122 0x9c0328007011e 0x2e001800b112e) (w 0x257c36e87d10131 0xc44b83eb1052 0x232443f80270016 0x125c0474011800e)) (q (w 0x1c00580110012 0x25da001c0050006 0x57441d88551216 0x72c03783270216) (w 0xc1c380876d117e 0x72c65b802702aa 0xc1c380800302aa 0x1644b887f004e))))) (q (q (q (q (w 0x231c719803b0db5 0x231411686dd0fa2 0xc9c49e81cb00ee 0x9c083893702aa) (w 0x225c002800310fe 0x22fc4a988bc800b 0x1bc193876d0206 0x1e08389370106)) (q (w 0x882005c15b1c81 0x3c12580090066 0xcf4178826b057a 0xaea004c1070ea6) (w 0xc4c00480391c8e 0x10419e833b1b6a 0x2608389910ea6 0x245c3f989350e99))) (q (q (w 0x23b40358b80801f 0xd1c6a488551196 0x27e417a8a7f068a 0x55403e80771b6a) (w 0x460138225038e 0x18cc00880e109f5 0x2415b82b9001e 0x55401383070f3a)) (q (w 0x2c45f88c9038e 0x14003806f0b92 0x20c45e4009804e 0x3c00488c6801f) (w 0x31642394009804e 0x1c4037883b0942 0x1db462f4011804e 0x560838937064e)))) (q (q (q (w 0x9c0048011001d 0x325c1b54009800a 0x39a005c0270016 0x2154464801188ca) (w 0x1c6c01383fd0216 0x41c4c882bf117a 0x1a3c3564019804e 0x204402a851b1196)) (q (w 0x215408e88bf122e 0xff2016c71b0216 0x2154464802d0022 0xccc013810b117a) (w 0x22fc005871b0032 0x231c2e4871b023a 0xafc199802c8023 0x6608389910e36))) (q (q (w 0xb4c4bb875516c1 0x9c01488550032 0x22fc08580110b92 0x24463871b023a) (w 0x2644b887f000a 0x65a008cd770089 0x2e5449e886b12b6 0x9c56288c1117a)) (q (w 0x2443f80050d72 0x30fa00cc027196e 0x13dc1fa83b50062 0xbc60e82ed0d36) (w 0x640148cd71566 0x24013805d0c82 0x1f2c4bb4019800a 0x36cc17a86f28053)))))) (q (q (q (q (q (w 0x11ea016c2d705aa 0xcd43328687097e 0xb402882bf00b6 0x1bdc3e387370b8a) (w 0x23040b58c391b0a 0x277c0aa88550052 0x264449b81130232 0x20a449e87110fe6)) (q (w 0x9c48b81070e36 0x22f443f86110b96 0x2446580191192 0x217c45f4019800a) (w 0x3c43f80190053 0x60200cc02710fe 0x22f401480270e22 0x32dc00c887f005b))) (q (q (w 0xd400e4019804e 0x9c0ad8b7700a6 0x1bc0088638805f 0x4608e80270e36) (w 0x14004802f117e 0xc32017c01910fe 0x747588be5092a 0x230c28289770362)) (q (w 0xbc43f802701a6 0x141ea800903ee 0x44004401d8032 0x7445f8019000a) (w 0x1c6a004c89710fe 0x6a008c02903e6 0x6615f82c10526 0x36408c809f1322)))) (q (q (q (w 0x22f449e8371020e 0x184401388cb119a 0x2e0200dc009005a 0x6c43f401d96da) (w 0x6e43f8027001e 0x460138cb70021 0x3f407b83990001 0x21ac10481b70372)) (q (w 0x2c8c1bd8557034e 0x232442a8a8d155a 0x23340aa88cb118e 0x245c40e87f30003) (w 0x1c040e5871b0216 0x3c45e8027060e 0x6c01380090022 0x231c34580a08023))) (q (q (w 0x245c40887531196 0x46408981071322 0x1c6c013838d119a 0x14008800f0b92) (w 0x21fc00d80270012 0x1a1c19a8018801f 0x2c52a85c10976 0x47408c81cb117e)) (q (w 0x26444ef81030226 0x41c414871b0e02 0x463088027060e 0x442e4800b0051) (w 0x56c28280d28023 0x1bc002800f03ee 0x6431c88be8033 0x1c0aa81c71a22))))) (q (q (q (q (w 0x3c008806f004e 0x95c331401b800a 0xae415a82bd0676 0x231c1ff862f0c32) (w 0x1d4c03786391902 0x28c448b87f3020e 0x71c46480270cb6 0x2c00388bf02aa)) (q (w 0x9c008801b0b92 0x14004800f119a 0x2e06b88be800f 0x2f9459c89770e55) (w 0x13941b58a010b82 0x295464681e70976 0x22fc5da83d50e86 0x1c6c081810b023a))) (q (q (w 0x240078007004e 0x271c27f4011800a 0x344400c83b7117e 0x1ef40aa81c7011a) (w 0x1c18380150f3a 0x1bc0028009001e 0x46013801100e2 0x130c3d1820d10d5)) (q (w 0x8a00ac8c11076 0x6663f8bb104be 0x22fc08e811b1185 0x6e01385c90032) (w 0xedc2728afb0b49 0x2edc2398705076a 0x1bc00d849d16ba 0x6445f811d0e36)))) (q (q (q (w 0x2a00dc0270b92 0x52005c8bf023a 0x2c576801707fe 0x1c6c03780710036) (w 0x22fc08e8009000e 0x3c00885c90032 0x225c43f8027000a 0x232c3f088cc800b)) (q (w 0x160128004800f 0xc7c033800d1779 0x139c06a804c8013 0x26541ff8043077e) (w 0x230c0cf84831962 0x14cc1f58021177a 0x1e2c04d800b82aa 0x9c5ce830702aa))) (q (q (w 0x18e400283eb023a 0x47401388bd196e 0x225c464800507d6 0x460068012801f) (w 0x78c6c5805703c9 0x2c12e4013800a 0x1c0445e8cb71192 0x474005c3070f16)) (q (w 0x9c00283eb112e 0x232c0c9810e802b 0x545a9800507d6 0x3c00288970042) (w 0x1f 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,517290347319413881518372546674930464546840),(1,126456052301978),(2,1294368),(3,206725099487336),(4,1139547609620529185),(5,4868332968210290146164392629362710),(6,14698127515),(7,72544220132993974278537247),(8,9335038907273910132889),(9,1139547060267868318),(14,9187564045425739767953),(15,1121520012877856801),(16,1761313),(18,183),(19,46),(21,159),(36,120960977617053),(43,123709756276893),(61,75264487721596373217575069),(150,1013430323286081569),(152,123155906756641),(164,15533140412435792322591),(201,66526292402201),(270,1040445326933696657),(302,10551893420373029634070),(387,428),(433,8523413684433464639535),(501,704545),(658,1085491219952566425),(705,1121528813467689120),(856,123155503128607),(881,1085454381278830623),(896,3514655),(916,216059672625224),(958,188031119835158),(974,3514711),(1016,47833453879327),(1044,420),(1163,413),(1215,8389599288),(1458,121510733349021),(1486,17044175241230),(1502,123155906789409),(1507,986399382491603098),(1620,1540278906819895327),(1621,123155906691105),(1627,113260301246479),(1710,9187564043226314358990),(1718,1040445877024596103),(1872,66526963794000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521676 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x8400781491051 0x3e00283eb112e 0x4c5de80110261 0x46002802103c6) (w 0x78c005807b003d 0x225c08e8027000a 0x2005c00507d6 0x232c008825d0326)) (q (w 0x1c0444b811d117a 0x245c40e87f3060e 0x2c013800507d6 0x843be4001801e) (w 0xc1c3ce8897023a 0x3e002800b87d6 0x2400840018002 0x742e44009800a))) (q (q (w 0x17f42c18d5d0d62 0x14371802103c6 0x1ca423c8ea08023 0x17dc2a787d70aae) (w 0xf9c1a484bb097a 0x1fc44bf8ca9000e 0x64c42a85251186 0x20440aa80111196)) (q (w 0xc1c48b8b9d0f3a 0x22f465b8009119a 0xfac08e81e3004e 0x2c32c85cb000a) (w 0x600288970002 0x225c08e8cb71739 0x554013800507d6 0x601280010006)))) (q (q (w 0x1e006821d178d 0x2d941da84e50091 0x17241b14009977a 0xf3424d8d6d004a) (w 0x1c21084150012 0x2ef46558001004e 0x940014001800a 0x145de800d0002)) (q (w 0x15c002812d0003 0x3c000800503c6 0x15887f004a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h95 h96 h97 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3840,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z807,Z1854,Z2680⟩,⟨⟨Z319,Z3969,Z319,Z319⟩,Z1057,Z2018,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨(R Z509 u66 66),(R u57 Z1254 57),(R u108 Z2198 108),Z3337⟩,⟨Z652,Z1508,Z2367,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1892,Z2745⟩,⟨⟨Z345,Z4044,Z345,Z345⟩,(R u82 Z1107 82),Z2047,(R (R Z3013 u114 114) u121 121)⟩,⟨Z539,(R u82 Z1322 82),(R u108 Z2265 108),Z3473⟩,⟨Z674,(R u127 (R u95 Z1597 95) 127),(R u63 Z2398 63),Z3733⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3909,(R u1 Z211 1),(R u1 Z211 1)⟩,Z963,(R u98 Z1936 98),Z2781⟩,⟨⟨Z391,(R (R Z4069 u32 32) u96 96),Z391,Z391⟩,(R (R Z1155 u31 31) u55 55),(R u57 Z2074 57),Z3197⟩,⟨Z565,(R Z1391 u123 123),(R Z2302 u61 61),Z3542⟩,⟨Z725,Z1765,Z2488,Z3764⟩⟩,⟨⟨⟨Z287,Z3938,Z287,Z287⟩,(R u82 Z1007 82),(R Z1983 u55 55),(R Z2880 u55 55)⟩,⟨⟨(R u1 Z424 1),Z4128,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1212,(R u34 Z2134 34),(R u63 Z3266 63)⟩,⟨Z627,Z1452,Z2336,Z3594⟩,⟨(R Z772 u111 111),(R Z1796 u97 97),(R (R Z2642 u119 119) u123 123),Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3847,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z814,Z1867,Z2691⟩,⟨⟨Z329,Z3975,Z329,Z329⟩,(R Z1071 u81 81),Z2025,Z2965⟩,⟨Z517,Z1273,(R (R Z2222 u111 111) u123 123),Z3399⟩,⟨Z657,Z1532,Z2371,Z3684⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,Z926,(R Z1900 u97 97),(R Z2751 u125 125)⟩,⟨⟨Z352,Z4049,Z352,Z352⟩,(R u82 Z1115 82),Z2054,(R (R Z3092 u44 44) u59 59)⟩,⟨Z545,(R u82 Z1331 82),(R u108 Z2269 108),Z3493⟩,⟨Z687,(R u34 Z1719 34),Z2435,Z3739⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3916,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z969 u81 81),(R u98 Z1943 98),Z2788⟩,⟨⟨Z400,(R (R Z4075 u32 32) u96 96),Z400,Z400⟩,Z1161,(R u57 Z2083 57),(R Z3201 u61 61)⟩,⟨(R u108 Z595 108),Z1403,Z2320,Z3572⟩,⟨(R Z747 u31 31),(R Z1770 u33 33),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3774⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3945,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1021,Z1991,Z2897⟩,⟨⟨(R u65 Z441 65),Z4136,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,(R u98 Z2151 98),(R u63 Z3272 63)⟩,⟨Z632,(R (R Z1469 u31 31) u61 61),Z2345,Z3601⟩,⟨Z781,(R u34 Z1811 34),Z2647,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3858,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z824 u96 96),(R Z1875 u33 33),Z2700⟩,⟨⟨Z333,Z3980,Z333,Z333⟩,Z1076,Z2039,(R u57 Z2971 57)⟩,⟨Z522,Z1288,(R u108 Z2254 108),Z3460⟩,⟨Z663,Z1536,Z2377,Z3704⟩⟩,⟨⟨⟨Z184,Z3895,Z184,Z184⟩,Z937,Z1905,Z2756⟩,⟨⟨Z363,Z4055,Z363,Z363⟩,Z1126,Z2058,(R u108 Z3111 108)⟩,⟨Z550,Z1344,(R u108 Z2275 108),Z3500⟩,⟨Z707,(R u98 Z1736 98),(R Z2457 u44 44),Z3747⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3923,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z974 18),(R u98 Z1950 98),Z2795⟩,⟨⟨Z404,Z4105,Z404,Z404⟩,(R Z1178 u119 119),Z2097,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u108 Z609 108),Z1423,(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨Z751,Z1780,Z2604,Z3789⟩⟩,⟨⟨⟨Z308,Z3955,Z308,Z308⟩,Z1032,(R (R Z2008 u111 111) u119 119),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,(R u108 (R u98 Z2158 98) 108),Z3321⟩,⟨Z638,(R u95 Z1474 95),Z2357,Z3632⟩,⟨Z788,(R u98 Z1828 98),Z2655,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1882,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z341,Z4038,Z341,Z341⟩,(R u18 Z1087 18),Z2043,(R Z2991 u50 50)⟩,⟨Z529,(R u18 Z1299 18),(R u108 Z2258 108),Z3465⟩,⟨Z668,(R Z1548 u96 96),(R u63 Z2390 63),Z3719⟩⟩,⟨⟨⟨Z194,Z3902,Z194,Z194⟩,Z951,(R u34 Z1916 34),Z2773⟩,⟨⟨Z382,Z4061,Z382,Z382⟩,Z1141,Z2062,Z3177⟩,⟨Z556,(R (R Z1364 u31 31) u59 59),Z2294,Z3536⟩,⟨Z721,Z1751,(R u108 Z2472 108),Z3759⟩⟩,⟨⟨⟨Z244,Z3930,Z244,Z244⟩,(R u82 Z997 82),Z1965,Z2859⟩,⟨⟨(R u1 Z417 1),Z4113,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1192,(R (R Z2115 u97 97) u121 121),(R Z3229 u128 128)⟩,⟨Z622,Z1430,Z2330,Z3586⟩,⟨Z761,Z1791,(R (R Z2620 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨Z315,Z3960,Z315,Z315⟩,Z1043,Z2013,(R Z2911 u128 128)⟩,⟨Z491,(R u57 Z1245 57),(R (R Z2191 u44 44) u59 59),Z3328⟩,⟨Z646,(R Z1498 u125 125),Z2362,Z3639⟩,⟨(R Z798 u32 32),(R u108 (R u98 Z1839 98) 108),(R Z2671 u50 50),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,Z808,Z1855,Z2681⟩,⟨⟨Z320,Z3970,Z320,Z320⟩,Z1058,Z2019,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨Z512,(R Z1256 u17 17),(R u108 Z2200 108),Z3339⟩,⟨Z653,Z1509,Z2368,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,Z917,Z1893,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z346,Z4045,Z346,Z346⟩,(R u82 Z1109 82),Z2051,(R (R Z3015 u114 114) u121 121)⟩,⟨Z541,(R u82 Z1323 82),(R u108 Z2266 108),Z3488⟩,⟨Z675,(R u127 (R u95 Z1598 95) 127),(R u63 Z2399 63),Z3735⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3912,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z964 u81 81),(R u98 Z1937 98),Z2782⟩,⟨⟨Z392,(R (R Z4070 u32 32) u96 96),Z392,Z392⟩,(R u95 Z1157 95),(R u57 Z2076 57),(R Z3198 u61 61)⟩,⟨Z571,Z1394,Z2307,Z3543⟩,⟨Z726,Z1766,(R u57 Z2499 57),Z3765⟩⟩,⟨⟨⟨Z288,Z3939,Z288,Z288⟩,(R u82 Z1008 82),(R Z1984 u55 55),(R Z2881 u55 55)⟩,⟨⟨(R u1 Z426 1),Z4129,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1214,(R u34 Z2135 34),(R u63 Z3267 63)⟩,⟨Z628,Z1453,Z2339,Z3595⟩,⟨Z777,Z1799,(R Z2643 u119 119),Z3806⟩⟩⟩,⟨⟨⟨⟨Z88,Z3848,Z88,Z88⟩,Z816,Z1868,(R Z2696 u114 114)⟩,⟨⟨Z330,Z3976,Z330,Z330⟩,(R Z1072 u81 81),Z2026,(R u57 Z2966 57)⟩,⟨Z518,(R (R Z1283 u81 81) u121 121),(R u108 Z2250 108),Z3432⟩,⟨Z658,Z1533,Z2374,Z3686⟩⟩,⟨⟨⟨Z172,Z3884,Z172,Z172⟩,Z934,(R Z1901 u97 97),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z353,(R (R Z4050 u32 32) u96 96),Z353,Z353⟩,(R u82 Z1119 82),Z2055,(R Z3093 u59 59)⟩,⟨Z546,(R u82 Z1332 82),(R u108 Z2270 108),Z3495⟩,⟨Z700,(R u34 Z1720 34),Z2449,Z3741⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3917,(R u65 Z227 65),(R u65 Z227 65)⟩,Z970,(R u98 Z1944 98),Z2789⟩,⟨⟨Z401,(R (R Z4077 u32 32) u96 96),Z401,Z401⟩,(R u95 Z1163 95),(R Z2086 u33 33),Z3220⟩,⟨(R u108 Z600 108),Z1404,(R (R Z2323 u111 111) u125 125),Z3574⟩,⟨(R Z748 u31 31),Z1777,Z2594,Z3784⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z3946 u32 32) u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1023,Z1997,Z2898⟩,⟨⟨(R u65 Z443 65),Z4137,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1227,(R u98 Z2152 98),Z3317⟩,⟨Z633,(R (R Z1470 u31 31) u61 61),Z2351,Z3603⟩,⟨Z782,(R u34 Z1812 34),Z2652,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3860,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z828 u96 96),(R Z1877 u33 33),Z2710⟩,⟨⟨Z334,(R (R Z4019 u32 32) u96 96),Z334,Z334⟩,(R u18 Z1077 18),Z2040,(R u57 Z2972 57)⟩,⟨Z524,(R u18 Z1290 18),(R u108 Z2255 108),Z3462⟩,⟨Z664,Z1545,Z2381,Z3706⟩⟩,⟨⟨⟨Z185,Z3896,Z185,Z185⟩,(R Z940 u17 17),(R u34 Z1906 34),Z2757⟩,⟨⟨Z373,Z4056,Z373,Z373⟩,Z1129,Z2059,(R u108 Z3113 108)⟩,⟨Z551,Z1349,Z2276,Z3505⟩,⟨Z718,(R u98 Z1739 98),(R Z2458 u44 44),Z3749⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3924,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z981 18),Z1955,(R Z2802 u114 114)⟩,⟨⟨Z405,Z4108,Z405,Z405⟩,Z1182,Z2103,(R (R Z3226 u125 125) u128 128)⟩,⟨Z612,Z1424,(R Z2327 u125 125),Z3579⟩,⟨Z752,Z1781,(R (R Z2615 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨Z309,Z3956,Z309,Z309⟩,Z1037,(R (R Z2009 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4158,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1236,(R u98 Z2160 98),Z3323⟩,⟨Z639,(R u95 Z1475 95),Z2358,Z3633⟩,⟨Z790,(R u98 Z1829 98),Z2656,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z906 82),Z1886,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z342,Z4039,Z342,Z342⟩,(R u18 Z1089 18),Z2044,Z3003⟩,⟨Z530,(R u18 Z1303 18),(R u108 Z2259 108),Z3467⟩,⟨Z669,(R u127 (R u95 Z1592 95) 127),(R u63 Z2392 63),Z3721⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3903 u32 32) u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,Z952,(R u34 Z1917 34),(R Z2776 u50 50)⟩,⟨⟨Z383,Z4064,Z383,Z383⟩,(R (R Z1151 u31 31) u55 55),Z2064,Z3194⟩,⟨Z557,(R (R Z1366 u31 31) u59 59),(R Z2297 u61 61),Z3538⟩,⟨Z722,Z1752,(R u108 Z2474 108),Z3760⟩⟩,⟨⟨⟨Z275,Z3931,Z275,Z275⟩,(R u82 Z998 82),Z1971,Z2870⟩,⟨⟨(R u1 Z420 1),Z4114,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1203 u32 32),Z2117,(R u63 Z3235 63)⟩,⟨Z624,Z1436,Z2331,Z3589⟩,⟨(R u95 Z762 95),Z1792,Z2624,Z3800⟩⟩,⟨⟨⟨Z316,Z3964,Z316,Z316⟩,(R Z1044 u17 17),Z2014,(R u57 Z2921 57)⟩,⟨Z492,Z1247,(R (R Z2193 u44 44) u59 59),Z3331⟩,⟨Z648,Z1500,Z2363,Z3641⟩,⟨(R Z803 u32 32),(R u108 (R u98 Z1840 98) 108),(R Z2673 u50 50),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,Z1860,Z2682⟩,⟨⟨Z322,Z3971,Z322,Z322⟩,Z1065,Z2020,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨Z513,Z1264,(R u108 Z2205 108),Z3341⟩,⟨Z654,Z1510,Z2369,Z3682⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,Z922,Z1894,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z347,Z4046,Z347,Z347⟩,(R u82 Z1113 82),Z2052,(R (R Z3016 u114 114) u121 121)⟩,⟨Z542,(R u82 Z1325 82),(R u108 Z2267 108),Z3489⟩,⟨Z680,(R u127 (R u95 Z1599 95) 127),(R u63 Z2401 63),Z3737⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3913,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z966 u81 81),(R u98 Z1938 98),Z2783⟩,⟨⟨Z395,(R (R Z4073 u32 32) u96 96),Z395,Z395⟩,Z1158,Z2077,(R Z3199 u61 61)⟩,⟨(R Z588 u44 44),Z1397,Z2309,Z3547⟩,⟨Z729,(R Z1768 u33 33),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3769⟩⟩,⟨⟨⟨Z289,Z3940,Z289,Z289⟩,(R u82 Z1009 82),Z1985,(R Z2883 u55 55)⟩,⟨⟨(R u65 Z437 65),Z4131,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,(R u108 (R u98 Z2145 98) 108),(R u63 Z3269 63)⟩,⟨Z630,Z1455,Z2341,Z3596⟩,⟨Z778,(R u34 Z1800 34),(R (R Z2645 u119 119) u123 123),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3849,(R u1 Z99 1),(R u1 Z99 1)⟩,Z818,Z1872,(R Z2697 u114 114)⟩,⟨⟨Z331,Z3977,Z331,Z331⟩,(R Z1074 u81 81),Z2028,(R u57 Z2968 57)⟩,⟨Z519,(R (R Z1285 u81 81) u121 121),(R u108 Z2252 108),Z3439⟩,⟨Z659,Z1534,Z2375,Z3688⟩⟩,⟨⟨⟨Z173,Z3885,Z173,Z173⟩,Z935,(R Z1903 u97 97),Z2753⟩,⟨⟨Z359,Z4053,Z359,Z359⟩,(R u82 Z1120 82),Z2056,(R (R Z3094 u44 44) u59 59)⟩,⟨Z547,(R u82 Z1334 82),(R u108 Z2271 108),Z3496⟩,⟨Z701,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2450,Z3742⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3918,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z971 18),(R u98 Z1948 98),Z2793⟩,⟨⟨Z402,(R (R Z4078 u32 32) u96 96),Z402,Z402⟩,(R u95 Z1166 95),Z2091,Z3223⟩,⟨(R u108 Z606 108),(R Z1415 u32 32),(R Z2324 u111 111),Z3575⟩,⟨(R Z749 u31 31),Z1778,Z2597,Z3786⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3951,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1025,(R (R Z2005 u111 111) u119 119),Z2901⟩,⟨⟨(R u65 Z447 65),Z4139,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1229 u96 96),(R u108 (R u98 Z2154 98) 108),Z3318⟩,⟨Z634,(R (R Z1471 u31 31) u61 61),Z2354,Z3613⟩,⟨Z784,(R u98 Z1826 98),Z2653,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z829 u96 96),Z1880,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z335,Z4034,Z335,Z335⟩,(R u18 Z1081 18),Z2041,Z2977⟩,⟨Z525,(R u18 Z1293 18),(R u108 Z2256 108),Z3463⟩,⟨Z665,Z1546,(R u63 Z2385 63),Z3716⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3897,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z941 u17 17),(R u34 Z1910 34),Z2761⟩,⟨⟨Z377,Z4059,Z377,Z377⟩,Z1132,Z2060,(R u108 Z3117 108)⟩,⟨Z554,Z1355,Z2283,Z3506⟩,⟨Z719,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2459,Z3756⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3925 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z983 18),Z1958,(R Z2804 u114 114)⟩,⟨⟨Z406,Z4109,Z406,Z406⟩,Z1186,(R (R Z2111 u97 97) u121 121),(R (R Z3227 u125 125) u128 128)⟩,⟨Z618,Z1428,(R (R Z2328 u111 111) u125 125),Z3582⟩,⟨(R u95 Z753 95),Z1789,(R (R Z2616 u55 55) u59 59),Z3793⟩⟩,⟨⟨⟨Z310,Z3957,Z310,Z310⟩,Z1038,(R (R Z2010 u111 111) u119 119),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,(R u57 Z1239 57),Z2170,Z3325⟩,⟨Z643,(R u95 Z1476 95),Z2359,Z3635⟩,⟨Z792,(R u108 (R u98 Z1836 98) 108),Z2665,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z907 82),Z1887,Z2732⟩,⟨⟨Z343,Z4040,Z343,Z343⟩,(R u18 Z1094 18),Z2045,Z3004⟩,⟨Z531,(R u18 Z1306 18),(R u108 Z2261 108),Z3470⟩,⟨Z670,(R u127 (R u95 Z1594 95) 127),(R u63 Z2394 63),Z3722⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3906,(R u1 Z206 1),(R u1 Z206 1)⟩,Z961,(R u34 Z1922 34),(R Z2778 u50 50)⟩,⟨⟨Z386,(R (R Z4067 u32 32) u96 96),Z386,Z386⟩,(R (R Z1153 u31 31) u55 55),(R u57 Z2067 57),Z3195⟩,⟨Z558,(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3539⟩,⟨Z723,Z1763,(R u108 Z2479 108),Z3762⟩⟩,⟨⟨⟨Z276,Z3934,Z276,Z276⟩,(R u82 Z999 82),(R Z1979 u55 55),Z2872⟩,⟨⟨(R u1 Z421 1),Z4115,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1208 u32 32),(R u34 Z2122 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z625,(R Z1441 u96 96),Z2332,Z3591⟩,⟨(R u95 Z764 95),(R Z1794 u97 97),Z2630,Z3801⟩⟩,⟨⟨⟨Z317,Z3965,Z317,Z317⟩,(R Z1048 u17 17),Z2016,(R u57 Z2922 57)⟩,⟨Z497,(R u57 Z1248 57),(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨Z650,Z1506,Z2364,Z3642⟩,⟨Z804,(R u98 Z1841 98),Z2678,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3845,(R u65 Z28 65),(R u65 Z28 65)⟩,Z812,Z1866,Z2690⟩,⟨⟨Z328,Z3972,Z328,Z328⟩,(R Z1070 u81 81),Z2021,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨Z516,Z1267,Z2211,Z3384⟩,⟨Z656,(R Z1526 u32 32),Z2370,Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,Z924,Z1898,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z349,Z4048,Z349,Z349⟩,(R u82 Z1114 82),Z2053,Z3071⟩,⟨Z543,(R u82 Z1329 82),(R u108 Z2268 108),Z3491⟩,⟨Z681,(R (R u95 Z1600 95) u96 96),(R u63 Z2402 63),Z3738⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3914,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z967 u81 81),(R u98 Z1942 98),Z2787⟩,⟨⟨Z399,(R (R Z4074 u32 32) u96 96),Z399,Z399⟩,(R u95 Z1160 95),(R u57 Z2080 57),(R Z3200 u61 61)⟩,⟨(R Z590 u44 44),Z1398,Z2311,Z3559⟩,⟨Z735,(R Z1769 u33 33),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3773⟩⟩,⟨⟨⟨Z293,Z3944,Z293,Z293⟩,(R u82 Z1012 82),Z1988,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z440 65),Z4135,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1218,(R u98 Z2148 98),(R u63 Z3270 63)⟩,⟨Z631,Z1464,Z2343,Z3598⟩,⟨Z779,(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,Z821,(R Z1874 u33 33),(R Z2699 u114 114)⟩,⟨⟨Z332,Z3979,Z332,Z332⟩,(R Z1075 u81 81),Z2031,(R u57 Z2969 57)⟩,⟨Z521,(R (R Z1286 u81 81) u121 121),(R u108 Z2253 108),Z3445⟩,⟨Z660,Z1535,Z2376,Z3703⟩⟩,⟨⟨⟨Z175,Z3886,Z175,Z175⟩,Z936,(R Z1904 u97 97),Z2755⟩,⟨⟨Z362,Z4054,Z362,Z362⟩,(R u82 Z1121 82),Z2057,(R (R Z3096 u44 44) u59 59)⟩,⟨Z548,Z1341,(R u108 Z2273 108),Z3498⟩,⟨Z706,(R u98 Z1735 98),(R Z2456 u44 44),Z3745⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3919,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z972 18),(R u98 Z1949 98),Z2794⟩,⟨⟨Z403,Z4104,Z403,Z403⟩,(R u95 Z1172 95),Z2094,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u108 Z607 108),(R Z1420 u32 32),(R (R Z2325 u111 111) u125 125),Z3577⟩,⟨(R Z750 u31 31),Z1779,Z2598,Z3787⟩⟩,⟨⟨⟨Z300,Z3952,Z300,Z300⟩,Z1027,(R Z2006 u111 111),Z2904⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1230 u96 96),(R u108 (R u98 Z2157 98) 108),Z3319⟩,⟨Z637,(R (R Z1473 u31 31) u61 61),Z2356,Z3620⟩,⟨Z786,(R u108 (R u98 Z1827 98) 108),Z2654,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z890 18),Z1881,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z336,(R (R Z4035 u32 32) u96 96),Z336,Z336⟩,(R u18 Z1083 18),Z2042,Z2978⟩,⟨Z528,(R u18 Z1297 18),(R u108 Z2257 108),Z3464⟩,⟨Z667,(R Z1547 u96 96),(R u63 Z2388 63),Z3718⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3901,(R Z193 u66 66),(R Z193 u66 66)⟩,Z950,(R u34 Z1911 34),Z2762⟩,⟨⟨Z380,Z4060,Z380,Z380⟩,Z1135,Z2061,(R (R Z3119 u123 123) u128 128)⟩,⟨Z555,(R (R Z1363 u31 31) u59 59),Z2285,Z3524⟩,⟨Z720,Z1746,(R Z2460 u44 44),Z3758⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3929,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z985 18),Z1962,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z411 1),Z4110,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1189,(R (R Z2114 u97 97) u121 121),(R Z3228 u125 125)⟩,⟨Z621,Z1429,Z2329,Z3585⟩,⟨(R u95 Z758 95),Z1790,(R (R Z2619 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨Z314,Z3959,Z314,Z314⟩,Z1039,Z2011,(R (R Z2910 u119 119) u128 128)⟩,⟨Z486,(R u57 Z1242 57),Z2185,Z3327⟩,⟨Z645,Z1478,Z2361,Z3637⟩,⟨Z795,(R u98 Z1837 98),(R Z2670 u50 50),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z910 82),Z1888,Z2736⟩,⟨⟨Z344,Z4041,Z344,Z344⟩,(R u82 Z1103 82),Z2046,Z3010⟩,⟨Z532,(R u82 Z1319 82),(R u108 Z2262 108),Z3472⟩,⟨Z671,(R u127 (R u95 Z1595 95) 127),(R u63 Z2396 63),Z3724⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3908,(R u1 Z207 1),(R u1 Z207 1)⟩,Z962,(R u98 Z1932 98),(R Z2779 u50 50)⟩,⟨⟨Z387,(R (R Z4068 u32 32) u96 96),Z387,Z387⟩,(R (R Z1154 u31 31) u55 55),(R u57 Z2070 57),Z3196⟩,⟨Z562,(R u95 Z1372 95),(R Z2300 u61 61),Z3540⟩,⟨Z724,Z1764,(R (R Z2485 u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨Z277,Z3936,Z277,Z277⟩,(R u82 Z1000 82),(R Z1982 u55 55),Z2873⟩,⟨⟨(R u1 Z423 1),Z4124,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1211,(R u34 Z2125 34),(R u63 Z3265 63)⟩,⟨Z626,Z1447,Z2333,Z3593⟩,⟨(R u95 Z767 95),(R Z1795 u97 97),(R (R Z2641 u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨Z318,(R (R Z3966 u32 32) u96 96),Z318,Z318⟩,Z1053,Z2017,(R u57 Z2932 57)⟩,⟨Z498,(R u57 Z1251 57),(R Z2196 u59 59),Z3335⟩,⟨Z651,Z1507,Z2365,Z3651⟩,⟨Z805,Z1852,Z2679,Z3839⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
