import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2526567 : Store4 := (node (node (node (node (node (lf 155655) (lf 3959775243) (lf 1513254010118275088) (lf 1711436585662906428)) (node (lf 122891) (lf 7852204085) (lf 999917878962077846) (lf 3522871)) (node (lf 963870385950048390) (lf 1414163272302936090) (lf 139103053766861) (lf 3252619)) (node (lf 157232310468622) (lf 1745097) (lf 15839592624) (lf 119859653066816))) (node (node (lf 10134560903) (lf 15906349229) (lf 1728595) (lf 3195139)) (node (lf 7674638256168252833928) (lf 1396146674501730326) (lf 123709622509721) (lf 3178821)) (node (lf 7969714099905612644488) (lf 33539064504349) (lf 15101321431) (lf 100065222246416)) (node (lf 53328528777233) (lf 7047094345) (lf 138005018599603) (lf 138553095848026))) (node (node (lf 92919001391241) (lf 35737416572945) (lf 1089990970819895442) (lf 3326229)) (node (lf 12013756563) (lf 66524279136281) (lf 1558296054712647754) (lf 3424599)) (node (lf 6107389979) (lf 103916399665309) (lf 1013430876934635680) (lf 123155503644696)) (node (lf 1008911880453062800) (lf 14698520779) (lf 136905641320629) (lf 1008911880453062800))) (node (node (lf 13624369291) (lf 11289920815357093109778) (lf 16443449557) (lf 3178789)) (node (lf 3691192343) (lf 106115288703129) (lf 53332555817037) (lf 3162467)) (node (lf 51131384569877) (lf 35738222010417) (lf 16712016041) (lf 117659958689846)) (node (lf 3825606697) (lf 14832771277) (lf 136905641238745) (lf 3825606697)))) (node (node (node (lf 1204363) (lf 7315234859) (lf 15101206729) (lf 139104664527037)) (node (lf 79174434898054) (lf 12416622771) (lf 53332287348809) (lf 3391803)) (node (lf 84628054252200188107210760) (lf 138001394393267) (lf 123709890928797) (lf 3506553)) (node (lf 2214830105) (lf 179225227747334) (lf 1990771) (lf 136352327729216))) (node (node (lf 11208351879) (lf 3288653839) (lf 63227757748243) (lf 3285391)) (node (lf 1812127763) (lf 828762948696850582) (lf 123709622493337) (lf 3293509)) (node (lf 7969822190145161560200) (lf 68723570860061) (lf 1827031) (lf 119856431841296)) (node (lf 53330676293649) (lf 14027399367) (lf 1126033512673722546) (lf 138553498501216))) (node (node (lf 1138699) (lf 106114751733905) (lf 6241820755) (lf 3522841)) (node (lf 15944596496403) (lf 66524279021593) (lf 122610379350227) (lf 3391835)) (node (lf 102814874558603) (lf 139100906021021) (lf 15638225063) (lf 100066027552796)) (node (lf 1482921) (lf 1679437) (lf 139104933028021) (lf 1482921))) (node (node (lf 86321394720907) (lf 102816485367955) (lf 16443416725) (lf 3326245)) (node (lf 5838659603) (lf 136902151184553) (lf 68725987057749) (lf 3244397)) (node (lf 103914654638235) (lf 1441187618644951072) (lf 1941613) (lf 133053121708086)) (node (lf 7046766601) (lf 14832738445) (lf 136904768684216) (lf 7046766601)))) (node (node (node (lf 2617319431) (lf 7315365933) (lf 15101206673) (lf 1139548161054703804)) (node (lf 82209907429036952849072140) (lf 12685090997) (lf 66526426882073) (lf 3309885)) (node (lf 119307280507017) (lf 1126003273486450842) (lf 139103053717661) (lf 3375485)) (node (lf 2214797329) (lf 14430052551) (lf 1666395090623021106) (lf 1753174))) (node (node (lf 13356032135) (lf 352271) (lf 133605361361107) (lf 3449251)) (node (lf 5570453523) (lf 100617260679318) (lf 136904298930329) (lf 3342663)) (node (lf 3959660571) (lf 68723839311901) (lf 1585320401054597152) (lf 136349106503696)) (node (lf 106113677893777) (lf 14564335817) (lf 68727329415253) (lf 136355683172466))) (node (node (lf 5033385995) (lf 864788446778294416) (lf 7852499029) (lf 3490077)) (node (lf 99516339658901) (lf 101717107974297) (lf 9224371956933029675210) (lf 3244381)) (node (lf 120409073868939) (lf 139101174472877) (lf 15570878630) (lf 119857237147676)) (node (lf 3691323431) (lf 7315529805) (lf 1117027414004367540) (lf 3691323431))) (node (node (lf 95118293082253) (lf 133603213631667) (lf 1540279456911474710) (lf 3162419)) (node (lf 100615582834835) (lf 9150449853405433594024) (lf 68725987057693) (lf 3482023)) (node (lf 6936696433977169445004) (lf 106115490054320) (lf 16980484269) (lf 117660227125306)) (node (lf 12416589993) (lf 122059750981830) (lf 16846315739) (lf 12416589993)))) (node (node (node (lf 4764852231) (lf 11611234445) (lf 15101206729) (lf 2056415)) (node (lf 7674566190327676371080) (lf 9002857885867424759956) (lf 123709622509781) (lf 3440961)) (node (lf 119307817394313) (lf 35738222026805) (lf 9298167940976811344028) (lf 3539325)) (node (lf 6509830161) (lf 14430036103) (lf 134706483716307) (lf 123159932829786))) (node (node (lf 40133852274697) (lf 4362477613) (lf 133605361344659) (lf 3244301)) (node (lf 14161191059) (lf 35737953558569) (lf 9150562459341049888920) (lf 3277139)) (node (lf 3959644179) (lf 106115557187765) (lf 8302034753247350751392) (lf 102264782405656)) (node (lf 123705863905425) (lf 14564270217) (lf 13724936101522781667380) (lf 123705863905425))) (node (node (lf 13624254603) (lf 32439284424723) (lf 14832804051) (lf 3440927)) (node (lf 954862087519248530) (lf 136902151184567) (lf 9224362949183415074970) (lf 3440993)) (node (lf 981886983751221386) (lf 9298023808194401697964) (lf 2040041) (lf 136349911810076)) (node (lf 12282290311) (lf 14027432139) (lf 1693419988130267224) (lf 12282290311))) (node (node (lf 1171471) (lf 1482805) (lf 119311441649815) (lf 3359031)) (node (lf 118209782145159) (lf 33539064487963) (lf 139103322218715) (lf 3506547)) (node (lf 8117414155484147122316) (lf 630857) (lf 15906709713) (lf 133053390143546)) (node (lf 15637749897) (lf 122059348295822) (lf 2072701) (lf 15637749897))))) (node (node (node (node (lf 141838208024582) (lf 102815948431499) (lf 15101206733) (lf 1711436585126035516)) (node (lf 122887) (lf 4094074901) (lf 999917328870719638) (lf 3211577)) (node (lf 1253401) (lf 1414162721943142426) (lf 121510733389981) (lf 3375481)) (node (lf 157232310435854) (lf 1745101) (lf 15839396016) (lf 123158187999296))) (node (node (lf 11208302727) (lf 15906218125) (lf 50033618231379) (lf 3219847)) (node (lf 1543675923) (lf 1396146124410372118) (lf 136903762043081) (lf 3195205)) (node (lf 7969822190145161576596) (lf 68723570860085) (lf 1843423) (lf 102264245534736)) (node (lf 53330676293661) (lf 5436416009) (lf 138005018468531) (lf 1835104))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 1089990970954113170) (lf 3375385)) (node (lf 14161240211) (lf 66524816023605) (lf 1558296054712647706) (lf 3490135)) (node (lf 85232590957988797898440714) (lf 139100906021045) (lf 2900067) (lf 1245208)) (node (lf 1008911880453030032) (lf 13758980235) (lf 139104664576213) (lf 1008911880453030032))) (node (node (lf 13624500363) (lf 102816619602099) (lf 14564368533) (lf 3195173)) (node (lf 5838675991) (lf 136902151184565) (lf 68725987057755) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 1441187618913452080) (lf 16712016073) (lf 119858981978166)) (node (lf 3288670217) (lf 15906513101) (lf 136905574121688) (lf 3288670217)))) (node (node (node (lf 9799024774) (lf 4094042157) (lf 1712329) (lf 139104664395965)) (node (lf 1187857) (lf 12685058227) (lf 66526963769431) (lf 3440955)) (node (lf 88520954929289) (lf 138001394393259) (lf 139103322218701) (lf 3539321)) (node (lf 2214830097) (lf 14430052551) (lf 64329148424243) (lf 138551351017536))) (node (node (lf 13355835527) (lf 401447) (lf 12470512453668838203410) (lf 3293443)) (node (lf 5570224147) (lf 101167352135846) (lf 136903762026649) (lf 3342661)) (node (lf 1269787) (lf 68723839311925) (lf 1843297) (lf 123154966773776)) (node (lf 88521223381137) (lf 14564270279) (lf 2007157) (lf 1982578))) (node (node (lf 1006739467) (lf 12953460905) (lf 7852433491) (lf 3244315)) (node (lf 10182981059645553156114) (lf 94300641405253634983526424) (lf 122610379350171) (lf 3440987)) (node (lf 120407060603019) (lf 106115557138589) (lf 15637995687) (lf 102265050841116)) (node (lf 1482925) (lf 5436448843) (lf 136905641074869) (lf 1482925))) (node (node (lf 95117487743115) (lf 133603213615283) (lf 1761367) (lf 3359023)) (node (lf 3691175943) (lf 136902151184537) (lf 53332555767837) (lf 3260781)) (node (lf 121506840682651) (lf 106115557171377) (lf 68726792233005) (lf 136351656640566)) (node (lf 11879653543) (lf 15906480269) (lf 16980599027) (lf 11879653543)))) (node (node (node (lf 4764803079) (lf 7315234829) (lf 1712273) (lf 1139548161054572732)) (node (lf 82209907429036952849072136) (lf 16443187381) (lf 66526963769429) (lf 3350935)) (node (lf 101715631349909) (lf 1126003273486385306) (lf 139103053652125) (lf 3391869)) (node (lf 4362346521) (lf 1761479) (lf 138005152948451) (lf 133055269191766))) (node (node (lf 7305658333200028598407) (lf 319503) (lf 120410819158163) (lf 3514795)) (node (lf 10134659219) (lf 1515577) (lf 136903761928345) (lf 3162443)) (node (lf 6107144219) (lf 68723570810909) (lf 123710025179345) (lf 138548129792016)) (node (lf 123705863938193) (lf 15638077641) (lf 68727597867093) (lf 138554706460786))) (node (node (lf 9597722763) (lf 1466419) (lf 6241820693) (lf 3522845)) (node (lf 117108525703317) (lf 136901614297269) (lf 8191345281055680184474) (lf 3318163)) (node (lf 981870491076804746) (lf 139101174472861) (lf 15168225446) (lf 123155772080156)) (node (lf 3691307015) (lf 5436448781) (lf 1135041812513849524) (lf 3691307015))) (node (node (lf 112710479126669) (lf 133602945163411) (lf 1540279456911376406) (lf 3277107)) (node (lf 100615582834823) (lf 9150418326558640242840) (lf 105181121517887267174711324) (lf 3359091)) (node (lf 8117288054694580748428) (lf 106115490054304) (lf 15906480301) (lf 119859250413626)) (node (lf 15637815465) (lf 114362766901390) (lf 16846315707) (lf 15637815465)))) (node (node (node (lf 4764917767) (lf 15906218155) (lf 123709085524113) (lf 2048222)) (node (lf 7674638247921714299016) (lf 1499191) (lf 136903762043093) (lf 3506497)) (node (lf 119309428072601) (lf 35738222026797) (lf 9298167940976811278492) (lf 3383707)) (node (lf 6510092321) (lf 1646665) (lf 134706483716275) (lf 1785946))) (node (node (lf 9740205152083657170950) (lf 4362477609) (lf 1089990970954121427) (lf 3457297)) (node (lf 10403111059) (lf 35737953558553) (lf 9150593986187708924056) (lf 3342675)) (node (lf 6107127827) (lf 106115557187757) (lf 1013431976714764448) (lf 105563317338136)) (node (lf 123708011454617) (lf 15638012041) (lf 13724936103172250435636) (lf 123708011454617))) (node (node (lf 10403045515) (lf 63225878470707) (lf 16443416787) (lf 3473695)) (node (lf 1237015) (lf 101717107875993) (lf 9224371956382669815962) (lf 3490145)) (node (lf 1286173) (lf 9298010295745849426076) (lf 1908937) (lf 138548935098396)) (node (lf 100066833784966) (lf 14832738507) (lf 1693419988130267192) (lf 100066833784966))) (node (node (lf 1140973579) (lf 3557187605) (lf 118211661586583) (lf 3408183)) (node (lf 963853893275631750) (lf 32439015923739) (lf 123709890977949) (lf 3539315)) (node (lf 8117414157133615890572) (lf 696393) (lf 15906709681) (lf 136351925076026)) (node (lf 8560118009301034123400) (lf 1712209) (lf 68727329235005) (lf 8560118009301034123400))))) (node (node (node (node (lf 1138823) (lf 11544125578) (lf 1712333) (lf 139105067180253)) (node (lf 9731956875) (lf 7852236853) (lf 1777753) (lf 3277113)) (node (lf 84628054144109948558278664) (lf 103916399648939) (lf 139103053766813) (lf 3424633)) (node (lf 157231907782670) (lf 14228750536) (lf 15570960560) (lf 1572928))) (node (node (lf 13355786375) (lf 3288686631) (lf 63227757764691) (lf 3227907)) (node (lf 1812111379) (lf 101717107859607) (lf 119311441666201) (lf 3227973)) (node (lf 7969822186296669536392) (lf 33539064438813) (lf 14967070935) (lf 105562780467216)) (node (lf 35736342700049) (lf 5973286921) (lf 1126034063570387122) (lf 133055940280416))) (node (node (lf 900812294115631238) (lf 12953460909) (lf 1744981) (lf 3424537)) (node (lf 14161436819) (lf 66524816023593) (lf 1558296054712582170) (lf 3539287)) (node (lf 102814874558611) (lf 103916399599773) (lf 1982691) (lf 136349643374616)) (node (lf 160532187676712) (lf 14698504331) (lf 139104664576181) (lf 160532187676712))) (node (node (lf 7453250302387237781643) (lf 100617462112403) (lf 16443482325) (lf 3227941)) (node (lf 47832447000599) (lf 136901614280857) (lf 53332555816989) (lf 3211625)) (node (lf 85837127663781805736280076) (lf 1441187618913452064) (lf 16712016041) (lf 123157516910646)) (node (lf 3825541129) (lf 14027432077) (lf 136905574121656) (lf 3825541129)))) (node (node (node (lf 1105927) (lf 7315267629) (lf 14027399313) (lf 139104127525053)) (node (lf 44533509398543) (lf 12148170901) (lf 53332287348761) (lf 3506491)) (node (lf 101715631349911) (lf 102816351084699) (lf 123709890863261) (lf 3187075)) (node (lf 4362346525) (lf 1646791) (lf 1666395641519816754) (lf 119861129461846))) (node (node (lf 11208417415) (lf 401423) (lf 120410953392339) (lf 3326211)) (node (lf 3422773267) (lf 101167352135830) (lf 136904298930377) (lf 3162439)) (node (lf 1946378259) (lf 35738221912093) (lf 1585320401323098144) (lf 1179664)) (node (lf 106113677893785) (lf 15638012103) (lf 68727597867123) (lf 2031736))) (node (node (lf 2885787659) (lf 11879653521) (lf 5704933397) (lf 3326235)) (node (lf 86321931657363) (lf 94300641436780481642561560) (lf 121510733439131) (lf 3490139)) (node (lf 120409073885339) (lf 139101174472885) (lf 15571108038) (lf 105563585773596)) (node (lf 12081004712) (lf 7315497035) (lf 139104664330421) (lf 12081004712))) (node (node (lf 112709673787531) (lf 133602810945683) (lf 48934106587159) (lf 3457327)) (node (lf 5838659591) (lf 136901614182553) (lf 68725987057741) (lf 3309933)) (node (lf 121506572230805) (lf 106115288670369) (lf 200118431744044) (lf 138550679928886)) (node (lf 12416524455) (lf 14027415751) (lf 16980599003) (lf 12416524455)))) (node (node (node (lf 1543626759) (lf 11879686315) (lf 123709085556881) (lf 1139548160517701820)) (node (lf 97317584773263) (lf 12685058197) (lf 66526963769417) (lf 3375425)) (node (lf 119307817394325) (lf 1126002723126591642) (lf 9298167940976811344076) (lf 3416479)) (node (lf 6509830169) (lf 14430036103) (lf 138005152948435) (lf 136353804124246))) (node (node (lf 13745036271623) (lf 1360113478563840014) (lf 133605361377491) (lf 3547567)) (node (lf 10403094675) (lf 35737953558581) (lf 9150593986187843240136) (lf 3342667)) (node (lf 50029725442067) (lf 68723570745373) (lf 123709890961617) (lf 85772107743256)) (node (lf 123708011454621) (lf 14027399305) (lf 68727597867061) (lf 138555109113976))) (node (node (lf 10403029131) (lf 32439284441139) (lf 7852433429) (lf 3359007)) (node (lf 117110136348821) (lf 106115288719529) (lf 9224371956933029675162) (lf 3375457)) (node (lf 981886983818403986) (lf 139100905971869) (lf 1908841) (lf 1277980)) (node (lf 100616656707719) (lf 6241755149) (lf 1135043461982617780) (lf 100616656707719))) (node (node (lf 918828891648401546) (lf 1089971177462849682) (lf 1540278906820018198) (lf 3309875)) (node (lf 118209782161559) (lf 9150449853405299277976) (lf 123709890978005) (lf 3391859)) (node (lf 8117414157133615939732) (lf 106115489988768) (lf 139104127393965) (lf 123157785346106)) (node (lf 12416524425) (lf 122059750981774) (lf 16846119099) (lf 12416524425)))) (node (node (node (lf 4765048839) (lf 12685025453) (lf 14027399313) (lf 3162371)) (node (lf 7674638256168252850316) (lf 1396146674501828646) (lf 119311441764505) (lf 3522881)) (node (lf 119309428007049) (lf 35738222026781) (lf 9298167940976408625308) (lf 83572547584016)) (node (lf 35736342732825) (lf 5436416071) (lf 134706483585203) (lf 133055537627226))) (node (node (lf 84122371432583) (lf 4362477585) (lf 981902380739747986) (lf 3178773)) (node (lf 12013723795) (lf 66524816023607) (lf 1794139) (lf 3359063)) (node (lf 3959644171) (lf 106115557187741) (lf 1013431976714698912) (lf 117657945423896)) (node (lf 123708011454609) (lf 1663051) (lf 139104933028083) (lf 123708011454609))) (node (node (lf 13624270987) (lf 63225610002451) (lf 14295916693) (lf 3490079)) (node (lf 1677910035) (lf 136901614297257) (lf 1810525) (lf 3514795)) (node (lf 51129237069845) (lf 9298023808193998979228) (lf 1908905) (lf 102266795671606)) (node (lf 1384489) (lf 15906480331) (lf 1693419988130136120) (lf 1384489))) (node (node (lf 1140973575) (lf 7852171315) (lf 999917878962176198) (lf 3424567)) (node (lf 963870386017198226) (lf 1414163272303001642) (lf 139103053766869) (lf 3309941)) (node (lf 1812127759) (lf 178126521466952) (lf 15638077617) (lf 138550948364346)) (node (lf 1400875) (lf 53331750395921) (lf 1711436585663037532) (lf 1400875))))) (node (node (node (node (lf 1204359) (lf 1417261) (lf 14027432081) (lf 139105067180221)) (node (lf 9731956871) (lf 7852171285) (lf 53332287348821) (lf 3359035)) (node (lf 84628054252200188107210772) (lf 103916399648923) (lf 139103322218709) (lf 3449251)) (node (lf 1318945) (lf 1630279) (lf 129757943038128) (lf 133053792796736))) (node (node (lf 10134610055) (lf 401451) (lf 63228026216531) (lf 3260675)) (node (lf 3422724115) (lf 100617327796375) (lf 136904298930389) (lf 3260741)) (node (lf 7969822190145161576584) (lf 68723570860077) (lf 1827035) (lf 117657408552976)) (node (lf 53330676293657) (lf 7047028745) (lf 1099011914909499570) (lf 136354475212896))) (node (node (lf 900812294652502150) (lf 11879686289) (lf 5973385299) (lf 3490073)) (node (lf 7748434236364146507923) (lf 66524816023577) (lf 1558295504352788506) (lf 3359067)) (node (lf 120407060603027) (lf 139100906021037) (lf 15638225095) (lf 138548666662936)) (node (lf 1417385) (lf 119860459298954) (lf 139104933028053) (lf 1417385))) (node (node (lf 9887797121270329483274) (lf 133602945179827) (lf 14832803989) (lf 3309861)) (node (lf 3691175955) (lf 106115288604825) (lf 68725718605853) (lf 3309929)) (node (lf 88521223397525) (lf 1441187618913386528) (lf 136904835670185) (lf 1490998)) (node (lf 7046897705) (lf 15906611405) (lf 136905573990584) (lf 7046897705)))) (node (node (node (lf 1006706695) (lf 4094009357) (lf 1843409) (lf 1139548161054703836)) (node (lf 82208726765350394861289480) (lf 16443154611) (lf 66526426882121) (lf 3522875)) (node (lf 119307817394327) (lf 1126003273486450858) (lf 139103322218653) (lf 3219847)) (node (lf 6509830173) (lf 13490512007) (lf 1666395641519685682) (lf 123159664394326))) (node (node (lf 13355901063) (lf 352295) (lf 133605092925651) (lf 3350935)) (node (lf 5570256915) (lf 101167352037526) (lf 123709622395033) (lf 3211591)) (node (lf 1946378251) (lf 68723839311917) (lf 1585320401323032608) (lf 133050571571216)) (node (lf 123705863938201) (lf 13490512009) (lf 66528306159701) (lf 2064508))) (node (node (lf 1812062219) (lf 12953460881) (lf 7852466261) (lf 3391773)) (node (lf 99516339626131) (lf 106115288719541) (lf 138003407855819) (lf 3539291)) (node (lf 120409073868947) (lf 106115557073053) (lf 15571108006) (lf 117658213859356)) (node (lf 1368103) (lf 6241787981) (lf 1135043461982863540) (lf 1368103))) (node (node (lf 95118293049483) (lf 102816619585683) (lf 1540279456911474758) (lf 3522863)) (node (lf 5838921751) (lf 7084382990303170461848) (lf 53332555702301) (lf 3285391)) (node (lf 121508719763613) (lf 869298094524989600) (lf 16980484301) (lf 105565599039546)) (node (lf 15637749927) (lf 14966988999) (lf 16980598971) (lf 15637749927)))) (node (node (node (lf 2617368583) (lf 12684992683) (lf 14027432081) (lf 1139544861982818492)) (node (lf 6493974569610265067656) (lf 16443220149) (lf 66526963769369) (lf 3408193)) (node (lf 119307280490633) (lf 1548349) (lf 8265136760400524181660) (lf 3506557)) (node (lf 4362346513) (lf 1630343) (lf 138005152948403) (lf 138552827412566))) (node (node (lf 22541666230281) (lf 1450033) (lf 120410953375891) (lf 3178761)) (node (lf 12013707411) (lf 66524279136309) (lf 8265118743802991411352) (lf 3244369)) (node (lf 50031738724379) (lf 95509714816837451367415836) (lf 1013431976714764496) (lf 100065759117336)) (node (lf 106113677861009) (lf 15638143177) (lf 13724918087124272185396) (lf 106113677861009))) (node (node (lf 11476770955) (lf 63225878454323) (lf 14564368595) (lf 3408159)) (node (lf 954862087250813074) (lf 106115288719513) (lf 9224371956933029609626) (lf 3408225)) (node (lf 981886983818403978) (lf 139100905906333) (lf 197919140020264) (lf 133051376877596)) (node (lf 12282306727) (lf 7315496973) (lf 2039929) (lf 12282306727))) (node (node (lf 918828892453707914) (lf 1089973376486105234) (lf 119311441748119) (lf 3326259)) (node (lf 118209782145171) (lf 1531963) (lf 123709890977997) (lf 3424627)) (node (lf 8117414157133615939724) (lf 106115221553312) (lf 138554371571884) (lf 1523770)) (node (lf 15637881001) (lf 122059750949006) (lf 1135045111048782010) (lf 15637881001)))) (node (node (node (lf 9597689991) (lf 15906250925) (lf 15101206673) (lf 3187075)) (node (lf 7674638256168252850312) (lf 1396146674501828630) (lf 123709622509769) (lf 3547567)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 15101321435) (lf 85771570872336)) (node (lf 35736342732817) (lf 5973352521) (lf 138005018599635) (lf 136354072559706))) (node (node (lf 110511187370119) (lf 35737416605713) (lf 1089988771796639890) (lf 3277077)) (node (lf 14161207443) (lf 66524279136297) (lf 51133398212635) (lf 3408215)) (node (lf 6107127819) (lf 139101174472891) (lf 1013431976446263456) (lf 119856968712216)) (node (lf 1008894837687255184) (lf 181424519471114) (lf 136905641320661) (lf 1008894837687255184))) (node (node (lf 11476885643) (lf 11289920813158069854226) (lf 14832836821) (lf 3522847)) (node (lf 1677910023) (lf 136901614297241) (lf 53332555817045) (lf 3539297)) (node (lf 51131384569883) (lf 1581121) (lf 16712016073) (lf 105565330604086)) (node (lf 3825541159) (lf 13758980237) (lf 1693419987324829752) (lf 3825541159))) (node (node (lf 139279) (lf 4094107701) (lf 999917878962176150) (lf 3506487)) (node (lf 963870386017198214) (lf 1414163272303001626) (lf 121510733455517) (lf 3342709)) (node (lf 157232310468630) (lf 1679561) (lf 15839592656) (lf 117660629778496)) (node (lf 3959791659) (lf 53331750363153) (lf 1711436585663037500) (lf 3959791659))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd23dbc3b10709 0x19523dcc3f90752 0x1eee34a86558e36 0x1efe0bf87bd86ce) (w 0x66c3e0c14102fd 0x1a723e1c79f0ef6 0x18cc34d469d8c6a 0xc423e2c65d06d2)) (q (w 0x1c1c38247c78256 0x176c3e5c6990f93 0x12941c247cd86d2 0x19ae38d866a894b) (w 0x1c143e7c7070db1 0x1f462ee85310e0b 0x1b523e9c19b0a61 0x1f5e0c187d58caa))) (q (q (w 0x1b523ecc71b0e05 0x1c6c34347db8e36 0x1f663ec86788d0f 0x1eda3eec05d0015) (w 0xe123efc3f707b2 0xe123f0c407081a 0x1c142ee47e38786 0x197e31a865e8fcb)) (q (w 0x19b633686f10cb5 0xfda3f3c0ef0f81 0x3c415647e9870e 0x1fb606d82ac8fd7) (w 0x66c3f7c1410301 0x1f7e3ef83f88fe3 0x1fce0cd81970e55 0x1202338c70d0ce1)))) (q (q (q (w 0x1f1a3fac3a90762 0x3840c147c7862e 0x86c30847f7832a 0x1a1c34a47f9842e) (w 0x1ff638086a48ff7 0x1ffe1b387bb0305 0x18a631486a706f9 0x1b5a353c2e10399)) (q (w 0x14fa400c7130e2a 0x17bc1884803881e 0x1b7436d48058692 0x14bc403c69b0db7) (w 0x202e12583769013 0x73220cc4190a7d 0x18c433e480d869a 0x19f63ea852e8c63))) (q (q (w 0x203e38987150d2d 0x52c005481186ce 0x5240054813828e 0x1c6c3634815828a) (w 0x1a3240bc6d50d8f 0x1c5434448198c66 0x1b3240dc6570d13 0x204c3b948199032)) (q (w 0x1b1c3884813902a 0xdf431786aa903b 0x10241c2481f8cd2 0x208e28585071043) (w 0xfc2412c53b0a7e 0x13dc41048278726 0x142c201853c9043 0x209425784a9070a))))) (q (q (q (q (w 0xe12415c5231053 0xdd2416c50b0a0e 0x20be1a88615043e 0x135a353c2e70d4d) (w 0x20c62f685010782 0xefa252c49d0949 0xdf4350861f0d66 0x20ce21a847c8d67)) (q (w 0x5560ab800902a9 0x20aa0abc4030709 0x12a40ab48358376 0x20de29d853d095e) (w 0x177241cc71b0cf1 0x20e434a483b8f96 0x20fe12982fe907b 0xa84420c6330cfd))) (q (q (w 0x1c1c36048438cba 0x11cc423c659108b 0x1af638d86bc9093 0x18c432c484b8e06) (w 0x213e05d8100909b 0xe12337c6350cdd 0x122c3b548518a02 0x1b52429c7650ec2)) (q (w 0x1c5438948558d7a 0x18ce319865c90af 0x73232ec1f30399 0xaf43d3485983de) (w 0x198a42dc7650f06 0x21760e286830e1e 0x19a242fc6a106f9 0x179a317c1c50c5e)))) (q (q (q (w 0x85418746698b7a 0x732430c33b06e2 0x198c0e248638672 0x217416646238c46) (w 0xc4402f830e8cc7 0x2196403836690bb 0x186a433c26f0015 0x148c30d48698bda)) (q (w 0x21b638a86c890d7 0xe4c1fb486f8d7e 0x21ce2de85e290e3 0x179c2f482970cb9) (w 0x9141ba465d843a 0x73443bc35110eb 0xddc258865c90f3 0x197616b81bb06e6))) (q (q (w 0xfdc1f8805d0111 0xfc41ed838490f7 0x21240c1487d8a7a 0x22061e284d090ff) (w 0x220e18f831d0eb5 0x3623e2c7c50305 0x5b605a846702da 0x1e62146c28d01b1)) (q (w 0xc3a233c7530266 0xab2442c33904c6 0x1612443c0f104de 0x1e62444c3b1076e) (w 0x222e3a987a909ce 0x22360e381cb05e5 0x9d2447c23d06d1 0xc3c448c3130182)))))) (q (q (q (q (q (w 0x1bde38386f69127 0xf641e348958d16 0x1bce38d86f2912f 0x16142c083e30aed) (w 0x71c0e582f087c7 0x22660f882508e37 0x226e37a87150cf5 0xc4244ec29106b5)) (q (w 0x81244fc2890522 0x22861888315042e 0x1984451c70d0c39 0x1772452c1c50006) (w 0x125c2ee45af8b5e 0x22a618b8310914f 0xa7a37ac7150de9 0xee4022489b9136))) (q (q (w 0x22b615e87849157 0x187400148af8f5a 0xbc1fb461d8c3e 0x22c62d6858e8c3f) (w 0x22ce15087d90bbd 0x22d615d82bd0e89 0xe123fdc7fb0601 0x18d434748b78816)) (q (w 0x1a3e16088a68c6b 0x184a453c2bd06d1 0x214245cc5ab062e 0x22ee268885189fa) (w 0x81245ec4610ba1 0x16ac30948bf8436 0x53c26a48c189ba 0x183c14b85d09187)))) (q (q (q (w 0x96c17f48c58c2a 0x232622d843e918f 0xfda465c2d506e1 0x156c2bf48cd8816) (w 0x23462328614919f 0x14fc410c4f51041 0x103c29b48d38a76 0x235e2aa85de91ab)) (q (w 0x1e2246cc33f0c25 0x10d426d48db8582 0xe4c1fc48dd8be2 0x238627b838491bf) (w 0xfc2471c45f0709 0x127c1c248e58716 0xe5424148e78932 0x23ae256838491d3))) (q (q (w 0xe12476c1c705e9 0xa4c2e948ef88b2 0x2382478c5e30bd2 0x1c5435f48f389ea) (w 0x23de24885dc91eb 0xfc20abc40902ad 0xa441ba48f9881e 0x228c35048fb86ee)) (q (w 0x2292350c37d0006 0x175212cc25504b2 0x14ea2eac60b052e 0xbca451c47f08b2) (w 0x23f61ba837303e2 0x14ea47fc2710561 0xe0c25c853f07c2 0x9c418a490186fe))))) (q (q (q (q (w 0x241619d83129207 0xdca40fc81f0389 0x14ea483c377043a 0x183a484c53d0762) (w 0xa5c1ae490b88c2 0x2194296460b8c16 0x14641c1851a90cb 0x146e03083f88a33)) (q (w 0x24362f181f70bcd 0x26a487c07f0e41 0x14b2488c3e107d2 0x24560bf89138faa) (w 0xc0248bc0e302fd 0x1c5432b49198652 0xbfc40d81809237 0x42248ec31f032e))) (q (q (w 0x154201bc0370592 0xc0248fc3b30752 0x21340c149219036 0xcc41b24923853e) (w 0xa3c2ce85d0924b 0x20ee41d83648b3b 0x1602493c3e70aed 0x148c47c49298496)) (q (w 0x941d7804691f3 0x15642c2402583ea 0x11cc42a853083eb 0x24b60d683729257) (w 0x1f04364c91b0d91 0x1ada48dc141098a 0xe123fec37d0ffa 0x1612497c4af0952)))) (q (q (q (w 0x177c498c2370aaa 0x24d6163893386d2 0x249a475c4a711d5 0x249e2c2857f043e) (w 0x24de1478297061d 0x60449cc7d50a61 0x24f6098817e9277 0x245c071848d1091)) (q (w 0x25062f9861a927f 0x250e38e818b0e69 0x11a4a2c5eb0c1d 0x7e050809d003e) (w 0x251e29483930905 0x21ea4a4c4e30989 0x14b24a5c3f70052 0x1ad240bc4c3102e))) (q (q (w 0xc1df862d0d26 0x1ad642086c2877f 0x14b2420c84d053d 0x60a360c6c10f9e) (w 0x253623887cf908e 0x5fa49cc93902fd 0x153a424c0ef1092 0x14b24a7c1d70aba)) (q (w 0xb6c1574951892e 0xcf4496495383aa 0x1aae355837c92ab 0x1c4e38988f508e5) (w 0x19e247ac3531259 0x19e614f852d0fb6 0x1b0a3edc80f0c05 0x1a7449246c38dba))))))) (q (q (q (q (q (q (w 0x1a7c340480f8dbe 0x2260dc80888d03 0xdca4abc32905fd 0x121429649598376) (w 0x2576077817e92b7 0x16e435486d30df9 0x2114238495f86fa 0x2fc15649618db2)) (q (w 0x153c0f685e892c7 0x75c2a749658ac2 0xdf24b4c56112cf 0xe5c2a946a58d4a) (w 0x25b62ac85e292d7 0x18024b7c5bd1289 0x99c2d249718b56 0x1aa41be49738b82))) (q (q (w 0x1b3636e86cc8d53 0xa7a4bac15109b5 0x13f44a2497781de 0x203e407852c92f3) (w 0x25ee2e185071289 0x14fa4bec12b0985 0xc424bfc53d08be 0x15542c04981867a)) (q (w 0x235629188d49307 0x15fa4c2c39308f9 0xb415549878ab2 0xb642f34989855a) (w 0x2de05b828c9317 0x2372146c5271061 0x14a441348318a4a 0x175623285d4904f)))) (q (q (q (w 0x23a2440c5271101 0x3cc4a948dd8a52 0x254e291882491d3 0xa43ec52310f9) (w 0x18b4001462b8c56 0x188631080028c5b 0xa312c6250005 0x19840e240038c4e)) (q (w 0x198633281c48c4f 0xdf20e2c6670389 0x1c54327437d8d46 0x191638386448c9f) (w 0x191a31dc6f10c75 0x1b7432846478dba 0x192634f86488ca3 0x1b82329c69f0ca5))) (q (q (w 0x1c3435646658e1a 0x188638786208ccf 0x18921bec70f06f9 0x1c0433046258e02) (w 0x1a7e38086a48cc3 0xa351c6ef0dd5 0x1b4c31540038dde 0x1a9636986a88c57)) (q (w 0x1932320c6930c81 0x1a4c33b464d8d26 0x18b6349862c8cef 0x24fa2cec45b0b39) (w 0x4dc4ab4693832a 0x1ab618e83648d53 0x812369c3e70b05 0x18ac33a46dd80be))))) (q (q (q (q (w 0x177442584708ceb 0x1bae3e485de8dc3 0xf1a377c13312b9 0xfdc1f886f180ba) (w 0x161410f85768e03 0x3a431647078afe 0x1c3e0c180ed0e1b 0xdd238ac5bf12d9)) (q (w 0x1f6c1b3493f869e 0x255e05f843c8fb7 0x10544c6c1b30a79 0x1f2c2ef498f8a1a) (w 0x15fc11b855506d2 0x9140e649918b06 0xdd417382e11327 0x10842d2499586e6))) (q (q (w 0x266616288a4932f 0x249a4cdc133122d 0x8dc3ed499d8ab2 0x15642bf85850ad2) (w 0x267e07787c48fb7 0x1b8238ac4a70e29 0xba40e646e181ca 0x1b2426149a185c6)) (q (w 0x180c2b485829347 0x1aa42c584c2934b 0x116c30949a78c02 0xcc440886009353) (w 0x184a408c5ad09ce 0x39423849ab8692 0x26be12987ec935b 0x732370c2c10dc1)))) (q (q (q (w 0xce41bb89b18496 0x26564ca82d70676 0x124407181911299 0xd9445c85dc9367) (w 0x1b1435e869d0e06 0x15b435286ec9173 0x1fa24dac2110ddb 0x3cc00547e980f2)) (q (w 0x1f2434a8934936f 0x7324dcc6590caa 0xcec1ba49bb8696 0x4ac0bf49bd848a) (w 0x27062e3860e937f 0x269e2738137134d 0x270e09984e70985 0x24b24e2c6f70d95))) (q (q (w 0x68c43249c785ae 0x272e0f385569393 0x273628885130709 0x117c48549cf8c2a) (w 0x93412381cc9217 0x242e48588c493a3 0x120423e80bf0881 0x1ba6374856c8883)) (q (w 0xe444e9c55b0a99 0x275e127837493ab 0x27661d683a90afd 0x276e2c183b30b01) (w 0x16e24eec32f0389 0x16e62ec85df0502 0x1c1a4efc1d7055d 0x10aa4f0c37f0ab6)))))) (q (q (q (q (q (w 0x2ae23784730156 0x272e2ec89cb0bb9 0x2a4f1c37d0dca 0x9240e649e5817e) (w 0x13ca4f4c34d13cf 0xd9a279c69f0da2 0x1a7e19785ff041a 0x1804368c8010a59)) (q (w 0xd94403852c93d7 0x27b605b8124900f 0x8124b0c9610a59 0xc744e4406380c6) (w 0xe661cc84809393 0x10fa4f7c67d02fd 0x14f24f8c4d70186 0x85436e49f382ae))) (q (q (w 0x27cc24c853a93eb 0x9c415549f78a42 0x4a405980d893f3 0xd1c0e640b3824e) (w 0x140c27f838493f7 0x140e127837689ff 0x180415985ab0bc9 0x1b5c34e885706ca)) (q (w 0x1f6c1fd852f0dbe 0xc40ed47db8ab2 0x9da018c54f0a9a 0x27f615882af0512) (w 0xe124ffc4850bcd 0x126c1c24a018ac6 0x157c2a644a38946 0xe6607c83989407)))) (q (q (q (w 0x281625984ab0709 0x15644b6846511e1 0x117c1f087b691e3 0x27c64f884d08f6f) (w 0xd92503c2eb0bd1 0x51c26a4a09863e 0x283618f83669417 0x283e2e482d30bc9)) (q (w 0x28462e483430c25 0x284e0ca80e31255 0xc4250ac2d30bcd 0x17a250bc34104c6) (w 0x17240e64a1983e2 0x41606581049437 0x285250ec3fb0b09 0x11dc1564a158b82))) (q (q (w 0x28861238586943f 0x2782511c31f0fb5 0x8843094a258762 0x28a6070817e944f) (w 0x28ae1f383dd09a1 0x179a516c3e10709 0x9c41884a2f85be 0x170413585a49463)) (q (w 0x28d62b886109467 0x269a51bc33b06e1 0xe4c2a649a78652 0x27c61e089f09473) (w 0xefc35883790711 0x6c02880a90c5a 0x11c423784c10986 0xde62a285528153))))) (q (q (q (q (w 0x21c51dc0850015 0x28fe2e38384947b 0x26b2520c2470b05 0x27041c249ad891a) (w 0xc424e0c5ed10a2 0x135a521c28f052e 0x6c1c44a4589fe 0x291e238846f0037)) (q (w 0x1802054c4270151 0x1c142964a498b5a 0xdcc12189e88e0b 0xd4440649e986ee) (w 0x29361c085169497 0x60a527c58b053d 0xa40ed4a5181de 0x29560d8837294a7))) (q (q (w 0x16da52bc2d906e5 0x238a52cc6a50dfa 0x15542a84a5b87b6 0xa142278a5894bb) (w 0x15fa142c6030bfa 0x1564413844f87ba 0x101445b4a5f880a 0x102c2b18706916f)) (q (w 0x102c4724a61870a 0x298e0f8858491cb 0xe4c41386f107ed 0xdfc1c184b48de3) (w 0x12d61db84b494cb 0x1c02533c42f116d 0x113c3834a698716 0x13143648184889f)))) (q (q (q (w 0xf6c47741858282 0x29ae1c3847291df 0x1b5435e86c70151 0x1a9437e40a98a5a) (w 0x29b624585308dfb 0x282a4b5c1d912d5 0x1542505c5f10872 0x2612537c1d9072e)) (q (w 0xe4c2948481017e 0x30c05d894694e3 0x1be636186f894e7 0x231253ac5ab0b1d) (w 0x17a2462c3830ade 0x280a53bc56105da 0x7ac0ed4a03871a 0x158416e85e494f3))) (q (q (w 0x29f61a781cc94f7 0x11ba53fc42708e1 0xeac3804a81884e 0x20ea542c37f1507) (w 0x109c4a64a878b5a 0x21bc23a4a8981c6 0xe1c47c4a8b8982 0x20641804a8d877a)) (q (w 0x2a3e07181829033 0x178a548c5ef0c35 0x20b22f1c60f0f6e 0x12b629f853d095a) (w 0x184a549c0e11245 0x9144d84a958b8a 0xe141f3857e952f 0x2a6e2b889a09533)))))))) (q (q (q (q (q (q (q (w 0x10fa54ec94b0aa5 0x100c4754a9f818a 0x2a8627c88d48807 0x15bc30785e10afd) (w 0x2a9623085d29547 0x6844f54aa78bca 0xf7c03a4aa989e2 0x2aae10a820487bf)) (q (w 0x12024f2c02d13c9 0x13c44074aad8942 0x2abe2d28768901f 0x2ac619884f110c9) (w 0x180a559c2c70ed5 0x115c3ef4ab58652 0xe5646e83950902 0x23762d585ad155d))) (q (q (w 0x201e24b82c7100d 0x2abe1a283410399 0x2ade09c813d0c59 0x2ae6161832b06c9) (w 0xd94140c2810c01 0x8ec3134abb8656 0x1fec5064abd8472 0x4fc3154abf863e)) (q (w 0x14241c24ac18276 0x13944e44ac38a1a 0x8e411d81c49393 0x2b1e0a68312958b) (w 0x176253cc02914f1 0x17c430d4ac98b5a 0x15642a685451597 0x2b3e22b843c959b)))) (q (q (q (w 0x1f4a568c28b0c25 0x117c4704ad390aa 0x230e2fa88c291c3 0x12e243fc0e310fd) (w 0x21bc23749099212 0x1bf42dc486f898e 0x1bf6208853c8b73 0x2b5612482e706ed)) (q (w 0x73256bc34f1375 0xb841b94ad98486 0x24fa56ec34b15b7 0x263c497493f8486) (w 0x5dc05a817a95bf 0x218e19d886295c3 0x2b8e18980c1061d 0x14b2572c21d0b05))) (q (q (w 0x4cc0c04ae78daa 0xa341c6838495d3 0x22ee2f688ba851b 0x2bae2f6885109a9) (w 0xfe43db805b09a5 0x1202576c3c507e2 0x22ca577c47d13ca 0x15342a98555039e)) (q (w 0x25d62fa89749167 0x28b23fdc7fb06cd 0x28b626d84d708b2 0x76a44bc89707ed) (w 0x76e2a6855303de 0x2bc618e819f06cd 0x154a579c3b70aa1 0xea45164af58726))))) (q (q (q (q (w 0xe12516c3f907ea 0xe4c0ed43918722 0x2be62f5861a95ef 0x163a57dc3e70a2d) (w 0x96c14e4afd84b6 0x2bfe1228a36853b 0x19a580c3930aa1 0x154a033c6250c72)) (q (w 0x29a2015c0290056 0x283231cc37f0fea 0x116426b47f5847a 0x10fa4bac975087e) (w 0xe3c4664a6988b2 0x13f44d48aea871f 0x15642a744fd8702 0x14fc2848156919b))) (q (q (w 0x296c29e49a98a76 0x2bce1c68af29607 0x1852582c32f103d 0x8840e645758aea) (w 0x2c261c6882c960f 0xf1a583cb070b05 0x16242a24b0b87b6 0x4d40648162961b)) (q (w 0x4d62b1857e8193 0x1c92587c0ef08e1 0x1792588c7830332 0x1fcc5884b1383e2) (w 0x248e07789229623 0x73258ac427102d 0x1c142ee4b178676 0xc5410b83108e0b)))) (q (q (q (w 0x2c6e1cb80329633 0x10f258ec291061d 0x23442e84b1f88b2 0x2c761448b1c91a3) (w 0x1d6a2e7c8d10b9d 0x732468c4e309ca 0x12ea590c2db05a2 0x125c39f4b2388ae)) (q (w 0x55c2c24b258f3e 0x2ca61a281cc964f 0xb54595c2cf0399 0x1d4427887a0965b) (w 0x16b43974b2f91a2 0x8540e64b318e66 0x16f43084b3383e2 0x1b063608a7e966b))) (q (q (w 0xdca59bc2051639 0x16ac4cb4b398672 0x2cee2d28786932f 0xdda445cb2f1115) (w 0x106c1c24b3d85d2 0x214428b4b3f882a 0x11944e683e1105a 0x24dc02f83109683)) (q (w 0x24de30c828f052e 0xdc2563c349158d 0x55c4f04b43867e 0x14845564b458702) (w 0x18445a08614955b 0x2d1e2ac85809683 0x17bc2e483430c21 0x2d2e36e889e9693)))))) (q (q (q (q (q (w 0x2d360a685f509a9 0x28da370c4910dc1 0xf6c3804b4f85b2 0x27341ab861696a3) (w 0x2d5616c85e896a7 0x2d5e24584910e81 0x2d5c3a2848d0f4d 0x1e3c24b873c96af)) (q (w 0x1d0a5abcb570f2a 0x1e445acc7a3091a 0xaac05e827696b7 0xfac03a4b5d855e) (w 0x5d40bd861500aa 0xdfc497841896bf 0x2d7418482aa8833 0x2d8e2b283e296c3))) (q (q (w 0xdca59ac5eb1669 0xe125b2c2eb067a 0x12640ab45cb8b96 0x239c29f44998a7a) (w 0x2da6068812896cf 0x2da22e6c5cd0709 0x23825b4ca0505ca 0xe0c25b4b6b893e)) (q (w 0x1641ef4b6d86fe 0x20ce292883287bf 0x237a508c5ef1421 0x6b456e48df8a52) (w 0x2b560db8ad495bb 0x26125b2c1ad16c9 0x170c4bc49858a52 0x239629488e492f3)))) (q (q (q (w 0x2b1a205c40b0269 0x6244cd4ac78bde 0x2a161d88a849337 0x284a378c5290de1) (w 0x14a431c4a13891a 0x2ac60d18ab08c73 0x28b25b7c1c716c5 0x1c07f4a2d8a4e)) (q (w 0x17b427e40fd81fa 0x13f60d3880681ff 0xe52403c52715d9 0x22341b843958a52) (w 0x2dc6167837095db 0xaba46bc7c911ad 0xef44374b73804e 0x2a025bac3f5070e))) (q (q (w 0x238c29f4b77908a 0x2aa2471c9010a7a 0xfda554c3290b5a 0xa5c2f24b798a4e) (w 0x179414782ac96f7 0x1e6453f878e96fb 0x16b43cb47a58f4a 0xfac38347938f26)) (q (w 0x116c23f4b7f8afe 0x2e0e05d81529703 0x20764e1881d0c01 0x6fa5c2c3bb008d) (w 0x1da5c3c413081e 0x514005407787d6 0x2d3e1228b4e9713 0x72c44286dd0621))))) (q (q (q (q (w 0x92c46548858672 0x2e2e07a82ac9197 0x18525c6c5f3061d 0x75c4fc4b8f8ae2) (w 0x15c42e78a349723 0x2e5610d830e9727 0x2ce60e68b2d1671 0x174a5cbc2630399)) (q (w 0x1840a94b9988b6 0x29fa5cdcae30626 0x4b43164b9d81c6 0x2e5c442412f825e) (w 0xce44f3462d839a 0x279e1b983770676 0xc541898345172d 0x90c1248b96973f))) (q (q (w 0x2e361388b8c9743 0x9c44fc802d0559 0x7545cb82ac9747 0x17bc3084ba5805a) (w 0x29fa2e7c5cf174f 0xa45b94ba98922 0xecc1d885e88053 0x1be637c858e8767)) (q (w 0x2dce13882630ba5 0x7325d5c5610399 0xa40054bad83ae 0x2ebe00482048053) (w 0xab415781d7172d 0x130c4cb86009763 0x2a9e5538b54932f 0x17a25d9c5250c35)))) (q (q (q (w 0x2ede2f28bb5954a 0xa7a174c2e90ac2 0xd0c1884bb984b6 0x29c40054bbb8bde) (w 0x2ef6243881e94e3 0xf5410781e5074a 0xd9c1b487d30a5e 0x1a5436a80910126)) (q (w 0x24632d86550c76 0x1d42049c24b06e1 0x6043f781e58262 0xf562ac85e4874b) (w 0xf525dfc5590061 0xdc412280931436 0x1d5250dca4b0127 0x18244944bc18262))) (q (q (w 0x286c04985650bca 0x18262de85e48127 0x24a0f2c14103c9 0x26840494a1b9536) (w 0x3bc070873c9343 0x26841228b469537 0xa4c0e649a19436 0x24a42c08617048a)) (q (w 0x2cac2a280309437 0x2f0e27287549657 0x153a5e2c4970f59 0x2cae2a28b2b03da) (w 0x1d2a514c1411451 0x38c3b84bc78266 0x38c3b04bc98e72 0x2caa3b0ca9b0e6e))))))) (q (q (q (q (q (q (w 0x286e2f58a1b0ae2 0xdac303c6070b01 0x6440ca872a9537 0x16041228b2c9657) (w 0xc454d8a1b0c0a 0x2a6c50d86051252 0xdc2494c5eb0a8a 0xdca303c9290c0e)) (q (w 0x1fc3964929869a 0x6442488a889437 0xe4c3a1879100fe 0x1cb43d6854d106a) (w 0x17ac2a289a10f56 0x17b43cd8607049e 0x2ddc32c4a9b8f46 0xe1c3c881810916))) (q (q (w 0x28e40a0807f0332 0x1eb4127872d0a9a 0x1e6c3bb85450f56 0x17b42f586071536) (w 0x1612303c9a10bde 0xedc4194a9b8826 0xec441943ad875a 0x3bc1504b2d8752)) (q (w 0xaec0c9836496ef 0x2e965d282ae9797 0xa825e6c2d90555 0x1a243188301045e) (w 0x14525e7c6570cb2 0x2f460ba817100e6 0x2f4e11e807f0f89 0x1bfa57ec42715f9)))) (q (q (q (w 0x9f412f85b70cee 0x14b42d589fe8cef 0x80c5c649ff8c02 0x139c40e4bd58676) (w 0x9c42d2481d8662 0x2f66121837497af 0x1312476c1cb11d9 0x191436c44c59032)) (q (w 0x88c10f809c9033 0x2f7626e817697b7 0x5045efc07f0301 0x2f8e27486a497c3) (w 0x2f9627684e90d55 0xaba5f1c4ed17c5 0x48a5f3c1d901e6 0xf141fa4be981e6))) (q (q (w 0x8343764beb810a 0x111c1e5839f17db 0x130c297852d0c06 0x1a1c36686db0e22) (w 0x2afc18084c50d1a 0x66c18f84e30282 0x1b3609e861c898b 0x14fa374c6610dd1)) (q (w 0x2b7c5f7c5230822 0x142459f4adf8a46 0x186a5f8c53f0a76 0x1c540ab4bf38a4e) (w 0x215c43689968e2b 0x2fd65f181c4932f 0x147c1c184f713e1 0x541cf86a093e3))))) (q (q (q (q (w 0xf4c02584550146 0x5fc296852f0c02 0x1c440b281630302 0x1a1c32886330db6) (w 0x4c427882ff0d1a 0x138c4f7404b8652 0x276c4e640a38282 0x22aa1cfc5710c2a)) (q (w 0xa54091811f0046 0x55c2c140238522 0x19464ed885087a7 0x17a2225c44b0b75) (w 0xbb42b78565140a 0x1a3628f84d48b77 0x129e4f984a70a75 0x14ec29e84a9167d))) (q (q (w 0x17ac2de86128e23 0x1a5434388c69157 0x2566170895893e7 0x2fde36f8635118d) (w 0x160c44483e70709 0x2fee1278a9a97f3 0x14f2366c1390d99 0x9625fec97f17f2)) (q (w 0x7fc10081d303a2 0x966291880283a3 0x14340ab88eb0a7d 0x143447545098a12) (w 0x150a401c53d0a7e 0x22da475c6270cca 0x112c2c84bff8b8e 0x199437f85430b1a)))) (q (q (q (w 0xae415a86270c5e 0x20c040862a8897 0x30062e186128ccb 0x2fe2601c41f1319) (w 0xb9c4c94bf988be 0x103c2c24c0586ea 0x138c0a08996980f 0x20fe0a0883f1813)) (q (w 0x160c2c285731401 0x2723f0c7e11403 0x1fc3934c0b80e2 0x1f044d782fe981b) (w 0xd9c34a86550d0e 0x11644ab49af8282 0x17142d282ad0992 0x276c5a0426784ce))) (q (q (w 0xedc4e644c98b06 0x255e33486091156 0x16124b3c1f712cd 0x17a2607c55b083a) (w 0x304616f855f0966 0x304e14582910555 0x1c424c6c4fb1319 0x3441ac47118372)) (q (w 0x72401182a8982b 0x244c5f040238516 0x84c03342a989c6 0x37406f83d7009a) (w 0x24f40b283010c06 0x197c329863510ae 0x4c419486df0dae 0x19e15e8364809b)))))) (q (q (q (q (q (w 0x1eb206fc2bd0e91 0x19d413042138916 0x1ed4271879e8ca7 0x305e293879e8ceb) (w 0x195436a852d09c6 0x30663da876b14a2 0x294460dc4e31225 0xae411f81c4983b)) (q (w 0x307e1b28367056a 0xcac31782410121 0x2f945f18c1f065e 0x195436a86950a5e) (w 0x19545284c1f94a2 0x8f44534c218d2a 0x308c60e87809847 0x1fc3b38c1d9842))) (q (q (w 0x1fc60e4c258a4e 0x1fc4cf4c1d8a4e 0x1db44cfc23d057a 0x3062612cc250f16) (w 0x2c1260ccc2500fe 0x1ffc1fe82b50572 0x2c160778c1f0f8a 0x1e243da823d00fe)) (q (w 0x122c244848710a6 0x30660c3846b1832 0x1d8a60fc4270b1d 0x73c11a4c258a4e) (w 0x36c18982af03fa 0x6040c183170256 0x1a74337865f06ce 0x6c3ff41fd8c32)))) (q (q (q (w 0x17642d685fb0156 0xdf42aa86b90d5e 0xfec1ff85850c52 0x14c427684e909c6) (w 0x1b1436f870b0a5a 0x1e1403f823d03fa 0x19be11e81fc8037 0x138c29686df00fe)) (q (w 0x6c3c485270f3e 0x199c2138a468037 0x1e8426f885f0b72 0xf3c2c285270aaa) (w 0x14b429883fb07fe 0x7f436286df0e16 0x1e2c3da807f047a 0xb144ee401b8036))) (q (q (w 0xda41b38ab913bb 0x12438786550d2a 0x2f945f18be70016 0x138c11b88870f3e) (w 0x94410a8b9e948f 0x149c5234c278c32 0x1b7c296853107fe 0x6c11b807f03fa)) (q (w 0x1ecc06d8a7e9853 0x309c0f589f9055e 0x1e845f3800b0292 0x1fc0fe86c50a4e) (w 0x6c11b88871852 0x60c13887ec8037 0x1b7c054865f0f0e 0x149c3c084e30a5a))))) (q (q (q (q (w 0x6e00d878b00fe 0x130426180510d65 0x160c2b48285084e 0x138c29783fb07fa) (w 0x122c24384890f3e 0x14638c86df0d9e 0x8f403f81fd0a4e 0x309c213897c8d67)) (q (w 0x1fb65d188e90f62 0x1a541b48abb0595 0x1c3c613865503ba 0x1fb400580490292) (w 0xff41be86ab0d06 0x40c3cf8a470a5e 0x1b7c36788870536 0x1fc11b81fd0e32))) (q (q (w 0xe1c2a842cb8f12 0x1acc29382ca8d07 0x121c3c487b50597 0x306400d848b0912) (w 0x14b2359c1870382 0x1fb62ee83650bf6 0x19543e486950daa 0x1c0c3f6497d8cb2)) (q (w 0x19fc41c86db0d2a 0x20ec2da82608fdb 0xc18b8673150e 0x5c12980ad0622) (w 0x2ddc14f812b009e 0x1fb40778a5112ba 0xbdc39082bd12fa 0x1c943998619030e)))) (q (q (q (w 0x1acc396483b8916 0x20ee41d87308d67 0x309c2c24a479832 0x14c4095855507f6) (w 0x1f2436d81810bbe 0x1a5434c869b0caa 0x122c11e807f06d2 0x30660e082b3030e)) (q (w 0x2e7e5cf821902f1 0x1a5432a81810256 0xd1411e807f06d2 0xacc30c8187039a) (w 0x18645cf4c278382 0x306c3c04b9f868a 0x2e7c095814d0302 0x1e240e6848b00fe))) (q (q (w 0x61c0e08c270f16 0x291c16882db0226 0x2a6a359c72d0d66 0x57c1b24a478aba) (w 0x1b6c34a895d0a5a 0x57e33f88390c66 0xd7260dc2bd0ecd 0x18641888315042e)) (q (w 0xc564988368842f 0xfec3e486951265 0x5fc49c86590caa 0x160c03b809a86bb) (w 0x269203bc413010e 0x8dc36b88570826 0x13c41988ab10a5a 0x50a499c48b0e92))))))))) (q (q (q (q (q (q (q (q (w 0x60a312c6250c96 0x25f43f68b770466 0x122c49982bd01de 0x4cc29387a08c97) (w 0x1d6c15e80ef06ba 0x192e245864b0eda 0x29444ae812d0cc9 0xad436f8ac50cbe)) (q (w 0x13c4558880f0a5a 0x24ce3778c168fdb 0x2b1435283d10c05 0xd9c2978925056a) (w 0x195442b86950daa 0x122424389330cae 0x1dac27883310fda 0x1e1432587b50eb2))) (q (q (w 0x1acc0d581870c97 0x25f606d89be8fdb 0x204041812d1149 0xab406d818302fe) (w 0x269413887aa934b 0x1b5c32f88571492 0x8ec11c82c30dbe 0xcc4558880f0a5a)) (q (w 0x8e6245875509e2 0x88411dc21b0625 0x8e611c87ae934b 0x9c43d08b150f65) (w 0x5fc06d82ad0a4e 0x26fe29686df0cbe 0x6ac11cc2390f59 0x108459d4ab1830e)))) (q (q (q (w 0xa5c18b84711492 0xab410b831101b6 0x23aa59dc78b0c32 0x176419a833303ce) (w 0x16b452485dd0b1a 0x1bcc12982710f0e 0x1f2436b88570daa 0xcce278852d0db2)) (q (w 0xccc156897d1675 0x1b5435e86df0cbe 0x122c29686d710ae 0x1e243c5874d09e2) (w 0x61c3f683339562 0x1d5219ac6b30356 0x1e1424582b3101e 0x1e1e44f82168b1b))) (q (q (w 0x1daa2c6c58d0f5d 0x15a452047ed9266 0x734475c3fb0c06 0x14bc3f682db05a2) (w 0x1a6c32a88570db6 0x13c419886950d2e 0x1e243da8759124a 0x6ac19a82b30b1a)) (q (w 0x73219ac1870d66 0x1eec0c046b3973e 0xcd619a87a28fdb 0x1d9c432822d14a1) (w 0x17a2499c5e7090a 0x14b44bec4851756 0x16ac30087170db6 0x193435d47179266))))) (q (q (q (q (w 0x50e057842b0286 0x193642f86670711 0x2c3c23a84890032 0x29444ae804f0286) (w 0x13a4271876701de 0x50e35e871709da 0x234499c5270e51 0x2362988c2514a2)) (q (w 0xd9c38b84e312fa 0x50e0a186950daa 0x1b5432b885713fd 0x8345fa49ff8caa) (w 0xe7452c820d8bfe 0x13a4276853108e6 0x2fb42ff4ab181de 0x121424485e70b56))) (q (q (w 0x1d9c15a8ab11677 0x7844ff84ed09d2 0x211434a86d506ce 0x195c32c865510ae) (w 0x18920a1c5d70286 0x11cc02780190852 0x3bc528895d161e 0xd9a558c6bd0ece)) (q (w 0x2ac434a86d5011a 0x50c38b84e312fa 0x199c00e8388811b 0x8342c5885f0546) (w 0x14c45878473073a 0x2cec07784e909da 0xd9c3b381e1056a 0x1a5436a84ed09d2)))) (q (q (q (w 0x27fc42b8631108a 0x23432b86590caa 0x2b4312401d8286 0x2ddc14f804f002e) (w 0x1d9c0778a5112ba 0x195441c871709c6 0x7600e83650d2a 0x24ca046c0ad0ca5)) (q (w 0xd1400e40ad80fe 0xbdc18883170682 0x13620a1c15b0c32 0x179c1ef84ab087e) (w 0xa3c13481790f3a 0x72c1a080d104d6 0x149c3cd41e18c32 0x194e2cd8bbe841b))) (q (q (w 0x45406985e70ba6 0xd14189821902f2 0x186417b801d038e 0x61c0d5814302b6) (w 0x174e53583f2803b 0x1ffc34a80790d7a 0x8dc2c1471786ce 0x24ce07787668f3b)) (q (w 0xfac1f2879d0e2e 0xf7c02b8075090a 0xa3c18981790bce 0x740e5834101a2) (w 0xcd40d581430c32 0x1214573401d830e 0x1c5e5288a770caa 0x1d435e83e50ba5)))))) (q (q (q (q (q (w 0x5e436a83df00ae 0x29dc24281150a5a 0x834271871700f2 0xcd40d58187039a) (w 0x174e07786190626 0x13a42718b050e51 0x11cc2968531073a 0x196432a88450daa)) (q (w 0x163a4bec0ef14a2 0x17ec0f086250852 0x2574296804f09c6 0x1af432f86f50daa) (w 0xe1c23986c50d7e 0x1e744be807907e6 0x10fc00584d9001a 0x121425583eb07ca))) (q (q (w 0x179c1ef805700ea 0x9ac147826902f2 0xbdc23585d301a2 0x6ac0ad8335030e) (w 0x186418b831304a6 0x194c13a41e181de 0x5e408a80cd0bce 0x7840e581c70432)) (q (w 0x61c19a81ab0286 0x186400e83170626 0xff4355401d8ece 0x1ca20a1c489090e) (w 0x27fc1b384e3047a 0x2f920f0c6550d2a 0x9a6296853107fe 0x77453b862f090a)))) (q (q (q (w 0xf7e0a68729039a 0x12141f2ca770399 0xf7e1ef84e30a5a 0xf7c10d8215168d) (w 0xc3c0f0832f0656 0x195436a814d0c32 0x17f20f0c12b12ba 0x2f94355852f07a2)) (q (w 0x16dc195c489090e 0x18bc37f8269090e 0x12245de43df8e52 0x2524296852f0796) (w 0xd9c19783df09c6 0x16240ef82b50456 0x94c13a82a3053e 0x5340a285d703c2))) (q (q (w 0x18c432b885710da 0x196432a86d50d2a 0x786077812b12ba 0xe1c03c80331025) (w 0x14b4239897d09c6 0x8ac242810f0232 0xa3c15185e7039e 0x5340d582f704a6)) (q (w 0x1964422863101de 0x4ac4ae86550daa 0x9041b44033830e 0x9a2214c2b907bf) (w 0x1ca4214862f0656 0x122424386ec8b1f 0x14b429785fd0796 0x1a7c2c784e31292))))) (q (q (q (q (w 0xcc14c85ab0797 0x5a40b3814d0356 0x1a5432b885710da 0x4ac4ae86550daa) (w 0x61c0f08279030e 0x743b381690356 0x21044ae401d866a 0x29641e5403381de)) (q (w 0x1b542618abb084e 0xff443688570d2a 0x25744f786570caa 0x138c243848901de) (w 0x2ddc115836882cf 0x1954318869502d3 0x4ac3b3895d0cb2 0x8640e641e1830e))) (q (q (w 0x1864594831302f2 0xb94176811303c2 0x1ebc19a801d0566 0x221c5f3800a803b) (w 0x7860958bde8227 0x44e0a482df0225 0xabc0f78b9f172d 0x179c2f2810f022a)) (q (w 0x23a4359411585be 0xc4c02b81788797 0x15945cb458f8c32 0x2c2c783450b6f) (w 0x2a9406985e90796 0x9c4131811516e6 0x17a208ac2df110e 0xd041a2810f10b2)))) (q (q (q (w 0x45418882ad0556 0xcd416f86190226 0x1fc3ff401d803a 0xf2e14783d4822b) (w 0x15142c7c1c7177d 0x194e2ac85e88ba7 0x1b1c0bf846d1385 0x203c49286950caa)) (q (w 0x2d1a34fc7490ec6 0x18bc19546b38436 0x195c42b89ff065e 0x14b424285e70b56) (w 0x2582195c6550daa 0x28cc2f38421090a 0x2d1a376c6190b82 0x294237fc221043a))) (q (q (w 0x1bdc53a479d9226 0x130c24286cb0bce 0x1d5c365c427102e 0xc3c5c6875104a6) (w 0x1f6c30c83170662 0x149c445815300be 0x1bde16f88870256 0x1f6a3abc3310ea9)) (q (w 0x204e0c385271116 0xab414b810f0bcd 0xb7c30c82170622 0x1d5e3ab88129083) (w 0x1f82409c0db0dd9 0x1d5c3d74859848e 0x1b2e09986ca92c3 0x7619a801d12c1))))))) (q (q (q (q (q (q (w 0x1e1219ac2e50dd9 0x24dc0e6401d803a 0x45611e81148ddb 0x2a5a00ec01d0f45) (w 0xf2c13a493784d6 0x3041838371126e 0x4cc38f493785d6 0x29440bf807f015a)) (q (w 0xc4c18b89ff0ece 0x26c24b0c2eb0c32 0xbac1828371042a 0xc144998960860b) (w 0xba40e6493384d6 0x186448283130672 0xba41e5830485d3 0x1ebc49b893305d6))) (q (q (w 0x6b40c385271116 0x122c3ce42e9836e 0x1bba182c79f015a 0x1ec21e5c48b1226) (w 0x7344e1826b084e 0x1b54296848b0eb2 0x24ce32b865510da 0x1bbc528807f0e3d)) (q (w 0x9141258932926f 0x1b54296865f00a2 0x122c39887b50caa 0x24dc32a86d50a5a) (w 0x2ba2028c88b060a 0x243c3b1852d0faa 0x144499c8530e92 0x14b2028c88b08d6)))) (q (q (q (w 0x61c02849618916 0x149c17481b7035a 0x15642428a0680a3 0xba632a86d50a5a) (w 0x281a4bec0ad14a2 0xba449b49b18ab2 0xba4574497d92fa 0x1d24487876305d3)) (q (w 0x243e293888b12fa 0x7324bec6ef0ea9 0x61c4874a598b82 0x2d8a487c1b7035a) (w 0x84c2964a6b8496 0x24dc32a86d514eb 0x11ac4458933060a 0x16cc21543058a4e))) (q (q (w 0x1aec18b8a490c02 0x4ac096812f0622 0x29444ae847100fa 0x1b5c32f86bd10ae) (w 0x122c29686df0daa 0x18643cf87510e52 0x26d44cb407d81de 0xff421387b1050a)) (q (w 0x1d6439881331386 0x14b42458489090e 0x21b442b86d50a5e 0x4b630c86570caa) (w 0x1f60c3807d12fa 0x79c10883cd0dd1 0x17642fe860104fe 0x10844a488dd0bba))))) (q (q (q (q (w 0x205c36388570f92 0x4cc36a86d70db2 0x1d243b587630a5a 0x61c235807d10a6) (w 0x1e8203ec88b0c32 0x1ed43ad876d0796 0x149c0c3888b00fa 0x6dc0d68051121e)) (q (w 0x281c5a785b680a3 0x1c7c365872e80fb 0x14b4242807c825f 0x28dc10a890483cf) (w 0x17940f78b97050b 0x1f40878aa5055e 0x79c36f865f03c2 0x9c4131879b025e))) (q (q (w 0x6b430c818704a6 0x2a03ec2d7036e 0x281c4c581ef0dda 0xaac430810f01e6) (w 0xb5c4438619055a 0x6b4445807d025f 0x1864142407d80a2 0x74293807c83c3)) (q (w 0x5403d870c80fb 0x1b3c32f818102fe 0x1aac09984271386 0x121c3ac87b10f3e) (w 0x14b41fe83ff0916 0x7845d840158a5e 0x60c0c080db0256 0x5436f865f00fe)))) (q (q (q (w 0x4cc58a401584e2 0x1ca4397848b03c3 0x540f3c7310e3e 0x5629382711116) (w 0x1d6c44581e10f41 0x543d741e18f66 0x4cc096817e802b 0x4b624587590f3e)) (q (w 0x79a142cb910399 0xc4419c828500fe 0x197c0c1817f0256 0x2184096852d0dbe) (w 0x222c15680db0c32 0x4cc48a412d802a 0x1ed43d0848b03cf 0x149c445812d0eb6))) (q (q (w 0x1f400a82ad01b6 0xb5c0db81ad030e 0x763d1801d00a2 0xf52028c61910b9) (w 0x2efc2a28bbf0b36 0x1d9a096c1c700fb 0x1d9a142c07f0e2e 0x179c1e5c4850f3a)) (q (w 0x1fc14281cd051e 0x61c39684dd025a 0xaf43d6412d803a 0x1fc365c923050b) (w 0x1b5e0c3812d04a6 0x3072114c22914a1 0x61c36b87890916 0x1a8236bc767025a)))))) (q (q (q (q (q (w 0xaf433c46ed87fa 0x1db43da80ef0916 0x122c60b46798f16 0x1b5c33c470d8a5a) (w 0x7426e8253025a 0x4b6096883b030e 0x6ac33cc5270a31 0x4b600e812d0daf)) (q (w 0x18640b7816b0621 0x8dc43287848e2f 0x197c52880791222 0x13740c3852d0dbe) (w 0x117c08c851d0ece 0xc5c0e085e7090a 0x72c30c83110c16 0x1c5c28c84cb042e))) (q (q (w 0x61c325801d025a 0x7409687170382 0x73410d85828233 0x14bc1b483fb046e) (w 0x19fc41c86db0d2a 0x1d9c12980ef053e 0x1e140b7816b0626 0x137430c81870382)) (q (w 0xbb417282b3003a 0x4b600e86d70232 0x1c5c10b84cb0a31 0x46400e82e5025a) (w 0x7c438d83e2825b 0x4b414482f103ee 0x16343d6412d8232 0x1464265878682df)))) (q (q (q (w 0x4b4144c6190e2e 0x2dca08cc01d0232 0x19bc3c2412d88ca 0x14b436f872d00fe) (w 0x61c16f85e7090a 0x6ac08c812d09ba 0x122c00d412d803a 0x121c16587308a3b)) (q (w 0x1cb2165c48b0912 0x6ac08c81870036 0x122c16587888037 0x61c08c81ab0036) (w 0x1ccc28e87b48037 0x6ac08c81870036 0x14b459887e48037 0x61c3d6848b1832))) (q (q (w 0xacc00e81ab09ba 0x4b4138801b05b6 0x1e1200dc7850232 0x4b600d87af0eae) (w 0x70408c81870665 0x14ba165c12d0036 0x1a6c42b86db11d6 0x1d6419889250d2e)) (q (w 0x16340e687890f6a 0x61c16582b305b6 0x70408c826309ba 0x6e096801d0036) (w 0x70426588410665 0x6c38b82890a32 0x6e08c801d030e 0x7400d81ad0cf1))))) (q (q (q (q (w 0xedc25b401b8f46 0x762f385e508be 0x161208cc4e30d81 0x4b62098565049a) (w 0xa2645a8ab30e6d 0xb2e45a88db0e75 0x60a199c0e50e85 0x1a7432f8369045a)) (q (w 0x7d228cc52d0dbe 0x1636209851d848e 0xf542f4846116e5 0x8b41b4460b8ab2) (w 0x284445582748c97 0x19be1a4814502d6 0x16f433cc545177d 0x18640e386d78ff2))) (q (q (w 0x1eaa1f2c3e50e37 0xb942f347378b7a 0x28d40e647578b92 0x30413a85bd121a) (w 0x6c3ab8619060e 0xf963ab83e48f0f 0x185413a821b175d 0xc4a3cec6191156)) (q (w 0xf9630c834907ca 0x2f409247e5890a 0x19a42e38275016e 0x1d5c02082ed121a) (w 0x210636b81cc9077 0x1f9242ec6190626 0x1e1c42e47e58cde 0x70441d81cd068e)))) (q (q (q (w 0x121400d87570fca 0xe1c42487668fcb 0x214502840707e6 0x1e1c0a981c11736) (w 0xc3418380c10cde 0x149c0c386190256 0x112427943078036 0x19be4e6879c861b)) (q (w 0x12cc33789cd1421 0x18641a4831307ca 0x1d5c41d81cc87cb 0x22ac57d8b348967) (w 0x1e1e5d782748cdf 0x1e1c5088afb1691 0x1e7609681cc8f0f 0x186441d86d70965))) (q (q (w 0x19bc2e987868967 0x186418984b30956 0x1822255c01b0a4e 0xd0c3ce44b38ac2) (w 0x70425585d3868e 0x1f94183801b07ca 0x1bbc2728912860f 0x14445f861487cb)) (q (w 0x18641a48717061e 0x10417681248957 0x54c05d80b51082 0x1864188830f00a2) (w 0x2d624287570a4e 0x4962de890d0399 0x2d41a387570f39 0x1c6c10240b5890a)))))))) (q (q (q (q (q (q (q (w 0x174c30c8051061e 0x6c18384ab0382 0x15c420589ce85db 0x16dc183c3490c32) (w 0x2ec2205c2df0bd2 0xb7c205810f060e 0x2a183c2ed0036 0x16de4c4840b80a2)) (q (w 0x221c00d8349060e 0x160a183c2ed05be 0x2e5c20982470ae2 0xc1c0e0801b025a) (w 0x27ec02841c185da 0x17a40f7800b060f 0xaac4c4810f0eae 0xb7c44381c1055a))) (q (q (w 0x18520e0c01b05da 0xbb64e683850ade 0x1e422e9c1eb0061 0x7060e0866f8a52) (w 0x2b40af81ab0ea1 0xaf40778923053e 0x1e7c3b187810916 0xa143e246d7830e)) (q (w 0x3bc396823d00fe 0x1c6e0c387178ece 0x108c1fe83ff0c99 0x11c4239853103a6) (w 0x18c442286d50546 0x3bc52886590caa 0x1c943af848b00fe 0x94c0c3871b0f12)))) (q (q (q (w 0x1774460852c8e37 0x1a6c3e486db0f0f 0x6ac38d47e58d32 0x149c0e082530dae) (w 0xda415e87588e37 0x20e431986950dde 0x8b411982a30cfe 0x1b2e12986cb01de)) (q (w 0xb14161832d0389 0x1b2c3b3483b86ce 0x210624583e48d97 0x1b2c3c4874d0ebe) (w 0x149c0c386d70e36 0x223a365c2530382 0x8f434e81fd0566 0x184c2d589e283fb))) (q (q (w 0x137427084df07fe 0x1b7c385852d0fa6 0x1864396807f03fa 0xd243cd87ad0916) (w 0x61c0d587850daf 0x1d5427280a88e37 0x1eb442ec48b0f56 0xe1c540486184e2)) (q (w 0x61c430820c917f 0x70400d86cb0e36 0x139428c46cb8a4e 0x1d9c3aa80ef057a) (w 0x8343c287ad0916 0x197c11483688e37 0xe1c52e42298d3a 0x1b1438584730bbe))))) (q (q (q (q (w 0x57c5bb81cf0452 0x1d44077848b057a 0x57e3cf87630f02 0x122c114c3e50ea9) (w 0x57c3d6876710c3 0x70429381870956 0x2e520afc6cb0036 0xab2460c619068e)) (q (w 0x13940f348db9642 0x2376245875503cf 0x23ae46088db01b6 0x18542d584dd0e09) (w 0xb444fd8619174e 0x36c15682b305b6 0x1eb4475848b11ba 0x57c10684ab030e))) (q (q (w 0x1e8c00d81c10d96 0x124c24a86ec82bf 0x604296852f027e 0x3ac07386550db6) (w 0x308c5e986950d36 0x57c3c840e780fe 0x86c44840eb8a52 0x8120afc6190396)) (q (w 0x70630c830f00a2 0x86e30c83470475 0x186411dc347171d 0x86c03184d88957) (w 0x184c18886150b3a 0x2b1c2828349029a 0x12142f440638c32 0xb7c0798ba489b3)))) (q (q (q (w 0x9c410d85ce8b3b 0xd1c30c8311039a 0x86e16d82d1039a 0x1b2e04d83fb13dd) (w 0x1bb639984e30e51 0x54a448c6191349 0xaf407348dd80b6 0x160c20b851681cf)) (q (w 0x15c412385c711d7 0xd1c30c84ab146a 0x12ac23288ea921f 0x91c30c8a350ae2) (w 0x244632f8ae891d7 0x1cca489cb9711b5 0x2b41188723098a 0x3bc08a491580fe))) (q (q (w 0x1ca43d08925863e 0x1eba4a4c7730ec6 0x195c34482ff063e 0x94c3bb81410fde) (w 0x280410f898692fb 0x10841fd85a50b7e 0x21b436a84c30a5e 0x5043f786570caa)) (q (w 0x25f630c897d0eee 0x26960e682e500f9 0x130c2108a590b49 0x5043f7865710da) (w 0x269630c8777134a 0x26924e7c5650bd1 0x25f61e58a7712fa 0x25f44d2c4e30f5d)))))) (q (q (q (q (q (w 0x25f648a85271292 0x1ecc0a081670551 0x25243bc872f0ed2 0x2f4c15985e882cf) (w 0x1d7439180ef0ab2 0x5044d187ee8e5f 0x112a397c3cb0e5e 0x2f4c08a86f50636)) (q (w 0x1fbc077825b0cae 0x1bb4271877d0eda 0x25f40b384270e5e 0x149c4a485d7122a) (w 0x1cac492877482cf 0x61c0b387a90eca 0xf2c4b6444b81d6 0x25b2397c5bd1436))) (q (q (w 0x13744b7856f140a 0xc0a397c5bd0e5e 0x96c117c2a3045e 0x1cbc3d5876701de) (w 0x195c32c86890c62 0x286c3bb81410fde 0x1e8c181c791041a 0x3ac3c8844b030e)) (q (w 0xc0411383668897 0x195c32a86890d2a 0x1da618e87548e5f 0x5043f387798e5e) (w 0x1e443bb820d0ece 0x61c22581ab0f67 0xaf45e9444b81d6 0x1dec4cf8722924b)))) (q (q (q (w 0x249439449498eba 0xaf40b449258f3e 0x1a5432c86310f5a 0x3bc49287e70caa) (w 0xffc40f41698a4e 0xb144bec4e109be 0x14b43e983190636 0x1a5436a8367111e)) (q (w 0x214c11e8be10caa 0x5a43b187210ed6 0x61c4a487a30a4e 0x5a607587910896) (w 0x119c3f3831d179d 0x216c3ba87530f32 0x119e29380ef0e36 0x1c6e397822d0301))) (q (q (w 0x1d8c0a089c9063a 0x1d943ae88530e92 0x6ac293879108ce 0x3ac0c3844b02d2) (w 0x3ac3bb41698f0a 0x1ebc48e86ec8897 0x1fbc32a86d50a5a 0xab4129820d0282)) (q (w 0x15642f48485021e 0x149c16f8187122a 0x247616f865288cf 0xfec26e8aa31409) (w 0x195436a87d30a5a 0x2474242820d0fde 0x1864233872d00fe 0x8f43964467830e))))) (q (q (q (q (w 0x5a407584669293 0x1cbc0c040eb8896 0x1da438d89ae88cf 0x6ac38dc20d0282) (w 0x5a416f818701d6 0x942075c7a30896 0x137c40f499f83e6 0xff4447852d058a)) (q (w 0x24434a86d507fe 0x1ccc24587ef0caa 0xc6418d87b50f42 0x131439449c9863e) (w 0x89e11e82270e66 0x1e8455b848b04d1 0x1fc40c0879f0e52 0x1a5434d86550db6))) (q (q (w 0x27243ff836701da 0x2d72113c915044e 0x25f43e944c583ae 0x1eb424582c50a5a) (w 0x195434a86d5111e 0xc6418d872d17c2 0x2f843964733935e 0xda434a8655122b)) (q (w 0x8344a487330566 0x3ac2258169030e 0x8c418040eb8f22 0x1a543f881698d0e) (w 0x5043b483670e5e 0x5043bc4733841a 0x1ccc11683a5041a 0x112c0c380eb0356)))) (q (q (q (w 0x8c455f40eb8a4e 0x50439787ef045a 0x3ac3d1444b863e 0x1cce0f5858081d7) (w 0x3ae29480eb0f09 0xa8c1b382531151 0x196432a86310d2a 0x138c19547698c32)) (q (w 0x22a61e586528657 0x256a4bec9a50336 0x15643cb85e909c6 0x60432a86d512fa) (w 0x12ac0e6495b8336 0x121426e8a770eae 0x1eac2138a7f0986 0x256c3c8895701de))) (q (q (w 0x1964422865710da 0x195434a888f0566 0xc5c3b3819b0302 0x255e50d820d0e5a) (w 0x1a544ab894906cd 0x286c0cd81810caa 0x23c1ff803a9293 0x18dc19b820f0122)) (q (w 0x2b0430e832b0d22 0x196c3b4863b03a6 0x4ac17b80ef14a2 0x10a411e813b027e) (w 0x66c447827f0566 0x29443c8403b8f22 0x40c01d86950caa 0x3bc3c8403b8336))))))) (q (q (q (q (q (q (w 0x8f40cd803b0ffe 0x286c4a487670e5a 0x102a01dc20d02b6 0xc42047c2711746) (w 0x1864089820f8c16 0x1a541b3831705be 0x66c03f81810caa 0x16ec1284113847a)) (q (w 0x13742c289870956 0x12143e9852d07f6 0x1b7c08985590bd2 0xb7c0cd807f03fa) (w 0x83e30c820e8227 0x36c5d8432b85be 0x66c18b83450ffe 0x1eac60f8790866f))) (q (q (w 0xc4412983d50b56 0x44c0958337011e 0x8f403f81fd0df6 0xec16f88870e5a) (w 0xee0cd8619041a 0x24943c680ef0ec5 0x1c5a089c19b0ec6 0x29d219bc7910336)) (q (w 0x1fc0fe86df09c6 0x1b5c3cd87af0336 0xcdc3c8819b0a4e 0x22a201dc72d0076) (w 0x1a7a19bc19b165e 0x3bc3a4876d0266 0x66c19b82b317a6 0x364091440b80fe)))) (q (q (q (w 0xeec02280070042 0x17a42f385c70166 0x1d9a010ca770eae 0x2ba2059c4850452) (w 0x3bc34a87490caa 0x1fc0cd8bd3111e 0xacc059802081b3 0x3ac106840b01b2)) (q (w 0x1cb401d85270336 0x139449940b38cde 0x18bc0a142298e92 0x1d64196809107ca) (w 0xaf415c82b5022a 0x66c06c80ef126e 0x39a048c07f047a 0x2443ca874f09ca))) (q (q (w 0x210438f40918336 0x8a404887270e62 0x66c29380b30226 0x121432940918076) (w 0x36659780b38a5a 0x842428bc30a59 0x83416f819b01b2 0x1fc0fe86df0a4e)) (q (w 0x139453a40218336 0x1fc0fe86df0eaa 0x366293879b0336 0x1a54352883b111d) (w 0x195424a849307fa 0x1394574852d0a5e 0x3643c687950e9e 0x1fc0fe86df0042))))) (q (q (q (q (w 0x1cb4293819b047a 0x86075803b0122 0x17f430083d11369 0x2460cd80b28077) (w 0x244172851d0399 0x14bc24283fb14ee 0x194a048c19b0a5a 0x109c04640b38566)) (q (w 0x2c3c077895d0546 0x9fc05984850ece 0x1a0435e836706d2 0x1b7c36a869d0cbe) (w 0x204041819b0122 0x24617b8233045a 0x732059c8c10399 0x185409680b302be))) (q (q (w 0x1ebc1a48a111156 0x2ce30c84dd09c6 0x1964115863116ed 0x66c0778a510f8a) (w 0x39e159876701b3 0x2cc04883cb0ca6 0x2dda048c19b041a 0x91c60540b3907a)) (q (w 0x7342b38a3e8227 0x57e13581c08287 0xcd2048c0910f21 0x2f6c3aa81cd09ca) (w 0x1e4209812d130e 0x19e20e0c19b041a 0x70607781c1025a 0x7020fecbbb0399)))) (q (q (q (w 0xcda0e0c76701d6 0x29dc03e42298a4e 0x13941f283cb016a 0x36415982290eaa) (w 0x2440e0820d0336 0x1f63c887670042 0x66c048c0b306d1 0x8b411982850167)) (q (w 0x2d414280d8816b 0x714560817e816b 0xb0c36f832f0cbe 0x14642968865058a) (w 0xda20e0c19b09c6 0x18ac55e886513ba 0x4fc09d80ed0c3a 0x197c55c81810306))) (q (q (w 0x138c29686df0d3a 0x2d43b3413b8336 0x2a03ec79100fa 0x52420981130b3a) (w 0x1e7205ac2df110e 0x2d41958341068a 0xa604280288293 0x104c0968113172d)) (q (w 0x2d40a483490622 0xb7c44386190052 0x52608981cc816b 0x1bdc2ac84d9137d) (w 0x8a616f819b0256 0x9c41568813042d 0xad60cd87da842f 0xad42ac84d903c1)))))) (q (q (q (q (q (w 0x8a410b820f062e 0xb7c293819b165e 0x734088875683c3 0x243c09680991226) (w 0x3ac0a980550826 0xb7c44380290a4e 0x4b45cb81fc8223 0x1e440f08111121e)) (q (w 0x8403e80b50a4e 0x36c3df40b581d6 0x9c404782ad062e 0x80c18941118336) (w 0x2c6a0f0c619068e 0xf4079808703b2 0x80e30c8a1683fb 0x7320a4c4130291))) (q (q (w 0x2a6c2c1855d1122 0x7f440a820313a2 0x1c0a941fd8826 0x5bc11c420f800a) (w 0x2d40fe87910336 0x25a0b7c02100fa 0xd0c11b83070082 0x25e138808f0222)) (q (w 0x18640e583471725 0x2e5c1a180508223 0x104c04c4217839a 0x25c08882170082) (w 0x54c02a80850256 0x9c408840418a4e 0xb6c1688217060e 0x10629381530082)))) (q (q (q (w 0x3c446d834711d5 0x149c0b7804104de 0x8403e80b503fa 0x221c005404181d6) (w 0x47c23180b6812f 0xf40798989024e 0x27e45dd8bac8223 0x1e6a08fc1e104e2)) (q (w 0x47c0a9c7ad10ba 0x444293866f012e 0x5bc10d81fd0336 0x8407580b50082) (w 0x66c0b3402180fa 0x1400381588083 0x1f62098112800f 0xe1c1f983dd130d))) (q (q (w 0x12143b38a051092 0x1f40e680d10246 0x4ac03c8413025a 0x2d62c681cc812f) (w 0xe74088c7fd0801 0x2c3c3e983c90892 0x1d9c1e58a051092 0x2d40688123090a)) (q (w 0x195442286d5025a 0x213c04b81810cb2 0x4ac0cd80eb000e 0x843c880410116) (w 0xb9403c8148812f 0x149c096809701ce 0x843c880eb0082 0x10c2e585e6812f))))) (q (q (q (w 0x5ca05acb69140a 0x34405a8073133a 0x4b4209851d039a 0x4b428e81cd05ca) (w 0x1e4407580410826 0x2a020c0970042 0x34c28a83db00ca 0x85410e817102ee)) (q (w 0x1c404c809d007a 0x2d42898aa280cb 0x18640e682e50eae 0xc0c209812d0a3a) (w 0x10401080eb0336 0x2d428986128083 0x186417285c906aa 0x39e2b381cc812f))) (q (q (w 0x44e2f481430bcd 0x17a208fc29702f5 0x50e50283850ac6 0x5260bb8c1502e5) (w 0xe0406980450251 0x261a0b3ca050286 0x59c0b7c4050ae6 0x149c00382df038e)) (w 0x28144e7816682e3 0x166c5ae417b85be 0x7ac0e489690556 0x7861ea81f504a2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(3,119859250946183),(10,188591443028348073291686322456930293479290347404845088),(13,76170591781472191932211287),(14,75264635291046463315312792),(15,515043509127709532471063355532),(16,554664543110365136222046396481),(17,467996952189899587335354499216),(18,109413823348873),(20,828762946549194895),(21,15167774855),(24,127558516916392),(25,3209985700644520198170),(27,693282995252667918627511648273),(29,114852565071876338932654152),(32,41376765180742666655304409959950458945),(37,4612122900030191566877),(38,874023450061808070775196033040),(40,1004406083547447435),(49,9335169516614865871005),(50,2810198824241301731408897188576313726915977358),(51,11806461178467179749408),(59,53199082445646305497776263),(62,779210707002597518),(68,8301759996831542100102),(70,34456525915544701768908806),(71,73450471636225143455801490),(72,26296534905579585715617824),(73,139104932602040),(75,626472923738736526143563964561),(81,37782510941179011878092822),(84,34760196396652087829258272),(85,846853145309220565352855535686),(86,122605210910735),(89,29319661151888348744646694),(90,616555801570136781616810500241),(91,116560246309013),(100,703177750965524787600633831443),(108,3579060199205120696334),(111,6715317470896962609180),(115,1121524413810245804),(117,1008928924963709081),(126,117659959230615),(127,9335052420825128337562),(130,381162111102365693441758055586132855504904),(136,378346904020910096),(137,76473745542063684704436396),(138,292766963275579409),(140,309519770017737215563647942678),(143,74054823834027973175050380),(146,9335174031209408135340),(150,16711491729),(151,616561544299848378675719577753),(154,136905037054153),(157,309521583406466637507410272270),(161,1121512869139513497),(164,41875144472762849846561920230465151116),(169,74962330022109171438772256),(170,119859250954395),(171,15101231313),(175,8966122025906389557420),(179,5050825126462080899658995169624198),(180,1860019635412484111),(182,121508115734677),(183,16711786669),(184,41376744806716130220338478301429571728),(189,616555801533148716227680665734),(194,3394610777814538043406),(224,2535600811265774694448609181745158),(226,222104838832168),(232,265742618007527463),(237,124258102984838),(240,616557010791126832619359404176),(242,119857236893723),(243,3579078226246403072022),(250,16711811248),(257,8228090130622240235674),(262,1826906),(263,119857237680263),(265,136345952133207),(275,343045836447692443254956263920666050781216),(279,94912114086816708076716054),(285,1139548159443689645),(300,15101264032),(307,5132068673193987092254878703476917),(308,123323420671523352985468945),(320,14020088496554242416693),(322,136343804387383),(324,1116992773347090489),(326,1139531116476686490),(334,11437499272096421175334),(340,37782510941183409924603921),(357,1116998270905163831),(372,5050797882409421775340037862563854),(374,9335178517765531599005),(386,41875712459471097540346423591941365792),(390,37480131907820815689252892),(394,11806853013625329090592),(409,83568722632727),(430,299610809205107403020208128022),(444,16241967270),(446,216059672625224),(455,122059280728199),(456,118211728736455),(458,118207567478919),(460,999917878961954951),(463,9335178504569781330077),(466,10552519480646496944142),(470,1094502817254269129),(473,136903225057464),(479,342314804574240774),(489,129757473308848),(490,16712106168),(495,11806208971938969419793),(497,138554035798188),(498,29319808829440772280680477),(513,136904298930385),(524,1013431975439237273),(544,73148203422957272563351750),(549,562999985562935328),(551,138554036060363),(563,2398346977997624655886),(588,8302034753247417917600),(593,136903762043084),(594,119311441690777),(595,1121520017173348512),(598,9335174021314206367904),(601,1139547611231355049),(602,9150634522432981614804),(610,8929061902373466046633),(612,1139548160517439664),(633,37480131907821365445066780),(638,4464548965583463874585),(639,121510733349021),(641,106115221422225),(644,9187491980684138119325),(653,999907979330437259),(698,9335178522163913654445),(711,136904365752493),(727,13872496542212319518776),(731,67404551261561588951695506),(732,7626493056676983223126425174900808),(742,1139545409590984885),(743,626473226892803394847127330996),(745,1044959370579157159),(746,136355885326525),(753,76473782584192613549408465),(771,139105067139265),(772,1139547611231748280),(782,213856219643910),(783,999913476620140679),(784,216055242899462),(785,216057524879400),(786,27202970889757340920266758),(787,213308745809960),(788,220457719136328),(789,222652312666118),(790,9224241334399477842088),(791,224853617901608),(792,3449143),(793,3514655),(794,3547451),(796,119861197480086),(800,3350805),(802,3449113),(803,3514649),(804,3547417),(805,1441187618644819983),(806,378344154973396998),(807,3416349),(808,1139540462929666224),(809,16711876792),(810,3383583),(814,1121520015226888345),(815,3547423),(816,218256548134952),(817,36270136028414079079350296),(818,27179237391),(819,3187015),(820,1139547611231617208),(821,3383599),(822,2482463),(823,1826902),(824,3186995),(826,9298276025712023183453),(827,36272091640008663909163026),(830,1292586425543950368),(832,3547447),(833,15570616391),(835,3383611),(836,3416379),(838,9224385467731911786650),(839,13872496542762679066649),(841,436896997308579865),(846,3547457),(848,3099395317538511470598),(849,3285357),(850,222656742391880),(851,106115288629401),(852,11585118278274758623261),(853,224306009833544),(854,11806208973589243494429),(857,136901010235563),(858,2810167),(862,3383639),(864,284755528881373903497283764246),(865,3514711),(867,3383643),(868,2842911),(869,29245957208277967274781025562605600790),(870,213858971246598),(872,1715924790516842528),(873,121509995192496),(877,3514721),(878,11544125595),(880,4464634531228745654297),(884,490934144315260968),(885,1896081970556502072),(886,9298140877039728304144),(887,10551947485560401297437),(888,119861197537484),(889,3383667),(890,3416435),(892,1544798451580682290),(894,1013431976714305681),(895,16711655597),(896,999918978003992774),(898,36574286124867380446691360),(899,138554036060364),(902,871584749285408577159705583648),(903,15090724729618744590346),(904,1013431976714248337),(905,1715919842378825750),(906,136905506955473),(909,67404403669579199683190816),(919,10588723865274370228250),(921,129757942718631),(923,139104933027954),(939,1139547609419391129),(944,117659959230487),(956,10589133695589240012826),(963,62480855836544756093117255289928089632),(969,9298249001915302977622),(978,846824135148410040490903928854),(985,67405510487748720896516128),(987,14832836817),(988,122059348320398),(989,2629919),(990,1292568831210160160),(992,1288079525166710806),(993,708176663915671775896394014742),(994,2398328957551801188366),(995,1126002723125698587),(996,3449209),(997,3088705),(998,36574286156377732283760672),(999,188568391827470),(1000,36574286124865180886564896),(1001,1585320401054597185),(1002,2892063),(1003,194065949966350),(1004,3088695),(1006,111610229284998),(1007,999918428516565134),(1008,1121512867260375185),(1009,116561857282187),(1010,6511279955996864855181091962028064),(1011,10551947485560669921312),(1012,122059749908495),(1013,828762948696744083),(1014,176473763954702),(1015,1288079525166710798),(1016,10551974509357860085774),(1017,123154966519841),(1018,11806479192865621934097),(1019,1288082823433101326),(1020,1139548161054187691),(1021,19647258443765338347929626),(1024,3121505),(1025,9187491980683265704093),(1026,1139513522008596634),(1027,986407629500235915),(1028,1445708812874547232),(1029,106115221495968),(1030,1139516821281800360),(1031,37782510927659966457446429),(1032,309521584070549411513952895005),(1035,29319845736440270149648410),(1036,2892057),(1037,2580767),(1038,4612208486017445404701),(1039,3099395317540793450536),(1040,123709890978001),(1041,139103322218705),(1042,1139534415682797728),(1043,14430109898),(1044,1139534415682338969),(1045,139103321718937),(1046,139103322218696),(1047,9335178522163108225184),(1048,1094495120404332698),(1049,1094495120471548102),(1050,139103321989273),(1051,1013431976714305689),(1052,3383607),(1054,2629943),(1055,8458542306634247192136072540160059),(1057,1292563883072208918),(1058,3449175),(1059,2810143),(1060,3247018808627060539418),(1061,3088727),(1062,2547999),(1064,139103053766856),(1065,9150593984536427307062),(1066,2892119),(1067,3416445),(1068,136903426154641),(1069,9150593972441799458873),(1071,213310893555784),(1072,47152571513935572997955616),(1073,106115557187752),(1074,29319845722916825407553568),(1075,842273747645841542),(1076,16980361435),(1077,2048225),(1078,3416411),(1079,27506309415048039130251290),(1080,122060220792974),(1081,1139547611231748312),(1082,106115489964192),(1083,139101174341792),(1084,1139516820677787808),(1085,999913479774273670),(1086,8301989710652933456032),(1087,3247018808625516978190),(1088,1126020867820241035),(1089,1134992872366907451),(1090,9224241334399477915826),(1091,842274297670213779),(1092,14564270256),(1093,1135030266030686301),(1094,1116994424628682904),(1097,75566792796825545340256426),(1098,3039547),(1099,8191336265059526623370),(1100,864792845160382608),(1101,1670866251771428886),(1102,9298010295746184970396),(1103,1126002723596443802),(1104,1126002723126460554),(1105,68010268680587349425651862),(1106,1918659564040838266886),(1107,11806461178466844147744),(1109,1139547611231649980),(1110,105561236906039),(1111,136352327213111),(1112,13651153631026661179442),(1113,68311614263863674535338006),(1114,1116976274834137143),(1115,1736913),(1116,6957492967278382196123699555794976),(1117,9335052420824927125704),(1118,1117027414004408500),(1119,12618469225971206258775),(1121,8191345281055680061587),(1122,9335178537559559733453),(1123,11585073225236054728730),(1124,1103514963975757970),(1125,106115490046121),(1126,16711958694),(1127,15839396041),(1128,1134992874514653275),(1129,1013431976647655584),(1130,15101296856),(1131,1896143544348508216),(1132,9335178535359059861691),(1134,981870491076804751),(1135,14430060686),(1136,1013431426891849928),(1137,614086269754220192650973413528),(1138,14430060745),(1139,123709622509772),(1140,100616656593031),(1142,1116998273120706712),(1143,121510196502728),(1144,1135044011537178840),(1145,123709890977992),(1146,1139516820946133145),(1147,13872496542762007986201),(1148,15101149382),(1149,106115020226720),(1150,74960522106096258303393944),(1151,1094477526070509718),(1152,74961702850856956909060248),(1153,9224466514380846350490),(1154,9224241334398806737050),(1155,106115221528736),(1156,5030594721826793219665755435696280),(1157,76473782579687914410311897),(1158,136905573990569),(1160,1950108668578209806),(1162,1288108664372551712),(1163,1288077324331466777),(1164,11585118260681431556122),(1165,3394610777814538125334),(1166,136903694672025),(1167,14027399334),(1168,1292566082363932698),(1169,3209985700644520198158),(1171,138554036166864),(1172,1139516820946329760),(1173,29319698144468883111936022),(1174,869298094524833945),(1175,123709622419609),(1176,13959503921),(1178,931027631282565655659077173273),(1180,3579064711049474424854),(1181,3579064711049474424846),(1182,1288061931168702486),(1183,869289846577012881),(1184,16309272763),(1185,702645114417455128),(1186,1139544862452711644),(1187,14430126230),(1189,999913479774462096),(1190,3247018815222586720270),(1191,15168102569),(1192,12987052816778924392473),(1193,139103322177696),(1194,869297544769020057),(1196,1013416031648391321),(1198,1288077325875019802),(1199,37481017459623294560436276),(1200,12987052816778924843040),(1201,950360688727310483),(1202,136904366031017),(1203,124257230577833),(1204,136904365760681),(1205,15168102535),(1206,16712106200),(1207,1139547611231781084),(1208,1711502556964552764),(1209,9224493566766748197045),(1210,41543283761114278759935602358188392587),(1211,1396163716999209010),(1212,1139544312226996437),(1213,1139544312227045589),(1215,1013431976244936864),(1216,9224241334399142174874),(1217,15839133801),(1218,14497276114),(1219,16712040656),(1220,101167352135815),(1221,1121530462130938039),(1222,8302034752697057648785),(1223,1013431975707648145),(1224,71334297747781722267123744),(1225,106114953126056),(1226,869297544701935769),(1227,8458383848191200402402953375744026),(1228,299601136654793800023653040134),(1229,1288079527045734425),(1230,138555177017552),(1231,1049444278173270160),(1232,16980582593),(1233,1292583676697788442),(1234,138544975421531),(1235,940939013525403965817992208413),(1236,1013431976445870237),(1237,9335178535359059812509),(1238,12618009843415447429145),(1240,136903694753945),(1241,4464503924086947323918),(1243,824242854582960266),(1244,86748101947868244244430873),(1245,869298643475431581),(1246,106115422855328),(1248,9335174027361318961352),(1249,1558314196654506013),(1250,3039579),(1251,869298094457725081),(1253,13873572905823675023432),(1254,139103053611165),(1257,15168250054),(1258,15168364745),(1259,106115489857681),(1260,15839338695),(1261,15839338672),(1263,101167352062102),(1264,16913137865),(1266,116009685147786),(1267,869297544769044625),(1268,1139516820946157713),(1269,37783211944482009621430304),(1270,534854176828931903333271257224),(1272,9224462031674356187341),(1273,11843327642267988451354),(1274,11879669915),(1275,123709823836320),(1276,1094477526137757862),(1278,8929061901822569136274),(1279,710652844971044110869247524896),(1281,16711958729),(1282,136903761952921),(1284,11806479192865622130720),(1285,8966117539901095518355),(1286,11806479192865622065184),(1287,1139547610493149365),(1289,436896997980028953),(1290,1121529912375042229),(1292,1121523865061040297),(1293,1179663),(1294,15570698321),(1295,8006855317920656318642),(1296,1062977069368320145),(1297,75260244393928839265738784),(1298,16913211593),(1299,9335178535360200933549),(1300,10551947470167238508569),(1301,9224439512026951860429),(1302,1126020316923117710),(1303,1121530462130856089),(1304,9224466514930870706330),(1305,9224493566766748229813),(1306,1139548161054310573),(1308,15571108055),(1309,80274080784518),(1310,9799082127),(1311,1139547611365736648),(1312,129756332138641),(1313,1126034609567867034),(1314,75566055066682432951656602),(1315,11812544657),(1316,14020088512500852293692),(1317,139101174472872),(1318,8265136760399987286172),(1319,93696068076206599713513494),(1320,1288077325875019790),(1321,100066833784975),(1322,869298094524833937),(1323,1121502422705299616),(1325,121510599155912),(1327,16711868621),(1328,138555176943820),(1329,127557308981417),(1330,1117015867454570701),(1331,133605092909265),(1332,1089992620221554834),(1333,1135044008248443049),(1334,12987052816778589241376),(1335,15570755719),(1336,118761685336198),(1337,14429675667),(1340,100067437764751),(1341,136905573720233),(1342,869298644012302493),(1343,12618090910408166268950),(1345,8191336272756779614409),(1346,122060422193353),(1347,309521584070535900715876286496),(1348,34759975017706602023297038),(1349,27808651550416138681237526),(1350,15100108871),(1351,1288077324331458574),(1352,16980361403),(1353,2066283061724913541134),(1354,9335178534809304006837),(1355,12953485489),(1356,1044956623813607624),(1357,15570698385),(1358,1017935575536681104),(1359,1089988771796639923),(1360,139103322202328),(1363,623997044361371742119478616244),(1364,309521584070576445756839010321),(1365,11879669898),(1366,1013428126947156118),(1367,103916399558813),(1370,14020088505352482938909),(1371,224854087524358),(1372,11806479223652350337056),(1374,213309618290737),(1375,37781330205425513064038426),(1377,123709890822301),(1378,222105711312945),(1380,13872514559911175979096),(1381,16309272795),(1382,136904097620166),(1383,981904030141407378),(1384,9335178535359059763379),(1385,1544788004408262721),(1386,106114214731921),(1387,106115557032093),(1388,869293696008650897),(1389,869298094323531929),(1390,106115020071065),(1391,1013397887625928849),(1392,8117414157133615882380),(1393,1126003273486385299),(1394,129756332269741),(1396,1288079523354746894),(1397,9335052420824927109274),(1398,74960522106096258035064984),(1399,8191327264457341853834),(1400,11806208973588706598929),(1401,14564270246),(1402,15168364710),(1403,124259243835526),(1404,16980533470),(1406,111829918476942290041921591),(1407,106115422945453),(1408,15571017894),(1409,68010268685087100091564192),(1411,936852638422925480),(1412,139103322218695),(1413,121510666264714),(1414,1859699),(1415,1540279456911474743),(1416,123158188392481),(1417,1121530463204548777),(1419,869298644482162856),(1420,1126002723126616218),(1422,1126002723596443818),(1423,995415378779332754),(1425,9150593986187641815192),(1426,9150566928848098377817),(1427,127558450053296),(1429,123154966257689),(1430,1094495120404390089),(1433,101716906614955),(1434,1139547611231781052),(1435,9224214311702067773578),(1436,7121285486199063249056),(1438,1121502421899878560),(1439,123709286916241),(1440,9335178530960275210428),(1441,1139516821147680944),(1442,16913277129),(1443,16712040624),(1445,9224214311702067773611),(1446,8191345281055680061597),(1447,1121502422638190765),(1448,8191349784105417531590),(1449,9335151509361906786461),(1450,1121523865061171383),(1451,1117015867252736089),(1452,123155503587415),(1453,123159664853081),(1455,5132068666241372136679530912972944),(1456,75869024256231153060970662),(1458,1121502422637977753),(1459,8302034750498034778272),(1461,1013431426891849943),(1462,1008925627905581208),(1463,138555176648873),(1464,869298094457921712),(1466,4503209975216312363331333216944154),(1467,1396163716999208998),(1468,120410483507342),(1469,1121523863249158325),(1470,9187523484988258820246),(1471,138554036060301),(1472,9039904513996642492566),(1473,981870491076845706),(1474,1049431082355728518),(1475,114909770907800),(1476,842259452384067718),(1477,968375087236792473),(1478,1094478076094898346),(1481,76473782579687911188758701),(1483,842273747646120104),(1484,1135041812513841332),(1486,12618090910408166268953),(1488,7121285486199533084817),(1489,1094477526137757831),(1491,1139544861982556347),(1492,103367622207080622914215958),(1496,842274297670369430),(1497,16779010263),(1498,76171514217785310546690228),(1499,9298280542513306992820),(1500,11437499272096421175318),(1503,136904365752488),(1504,10469466139),(1506,136345952133145),(1507,837755298705260571),(1508,963872585039691799),(1509,1441187618913443865),(1510,1121502422369714342),(1511,86742641432381656462999574),(1512,41875225666782005104206695762565955729),(1513,292764764252323857),(1514,8965986917367544127627),(1515,9224471048768611377335),(1516,869298093786661009),(1518,6936696433977169379421),(1520,1288079525166710801),(1521,1824026575072108616),(1522,1837537373954220104),(1524,65288783485255803557019783),(1525,999919527759323275),(1527,123709554950289),(1528,8302034751044568981649),(1529,2048219),(1531,13023919262985399754778),(1532,121510599196848),(1533,15570837649),(1534,8302034751597546176672),(1535,139104933028049),(1536,9335178534809304211644),(1537,1013431976714281105),(1538,7121289990898739052697),(1539,15571099824),(1540,8458383848191200402405702154813499),(1542,117657408552975),(1543,13490323601),(1544,136902688039065),(1545,103916131229862),(1549,100063678832697),(1551,13651113095329869389874),(1552,1445703312832987150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526567,get4 s2526567 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526567 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7820fec0c10fd5 0x1c0b8817b080a 0x1452003c52705be 0x47c1ea417188ca) (w 0x4b40e680d1133a 0x16c003807d0826 0x3ac0fe815900aa 0x149c02082df0042)) (q (w 0x59c0698be8800f 0x15616f8a050286 0x15203ec1c702de 0x15fa02ac17b11d2) (w 0x52208fc583133e 0x101408f83e707d6 0x28202ac07d00aa 0x8741c2840d0086))) (q (q (w 0x1c40b9817701a6 0x149c50285e702e2 0x149c01480648087 0x2f4410e87e08053) (w 0xe0c2038029019a 0xa629382df0086 0xe14069846502e9 0xd642f485e701ce)) (q (w 0x10e16f80b5140a 0x1cc0a483e7130d 0x1540148043080e 0x10401080eb000e) (w 0x171c6088384800f 0xa616f8a050bce 0xd5c30c85130ae9 0x1d5c08940298052)))) (q (q (q (w 0x1312021c2df140a 0xb7c0e680558966 0x3441aa8b5e80cb 0x10c28980650c32) (w 0x25c03240438052 0x3441aa817480cb 0x10c014806480e3 0x10401080eb000e)) (q (w 0x1c0cd87b2800f 0x1c6c3bb40298042 0x1c01482df0336 0x112c3da40078042) (w 0xa1432580d88053 0x66c3f386550d2a 0x1e443bb820d0ece 0x3a419789988083))) (q (q (w 0x7044328ab906d2 0x20c040822d0d3a 0x122c296813b0dbe 0x1df43b9877b09c6) (w 0xa43cf40438336 0x138420040298336 0x11cc29686b7073a 0x211436a831b0cc2)) (q (w 0x195439782c3058a 0x1f0449c835d0cb2 0x149c0cd879b0282 0x2afa032c48b0116) (w 0x2aa03ec23102fa 0x2f941ce83a11592 0x1f40c08ab70d76 0x1af43e486db0fa6))))) (q (q (q (q (w 0x1a6434d84e90caa 0xc7c50688650d2a 0x3b4245819b0f42 0x25e22587ae80fb) (w 0xa40cd806500fa 0x66c23340658a4e 0x19641b086ea80fb 0x1e6c0a087f100fa)) (q (w 0x8dc1168a9b0aaa 0x89c014848b00ca 0xa6293819b0086 0xe7416284e1103d) (w 0x11cc1b4852d0892 0x1b5418d831908e2 0x195439788450d2a 0x66c3e089390cb2))) (q (q (w 0xda2021c1410916 0x8d2032c6190fca 0x199410087f10cda 0x189c0e281cf0c3a) (w 0x19415982c5055e 0x66c18b831b0632 0x1f40b4869480cb 0x192055c19b06ce)) (q (w 0x10c06d80ed01d2 0x10e0a080ab0916 0x11241ce84e10221 0x1b5423884730a5a) (w 0x24e432c8655108a 0x1960a0848b0f82 0x1ddc3d680430419 0x1e4400380410052)))) (q (q (q (w 0x122c3c340418042 0xd843e486d50f5a 0x1f432c8655062e 0x8b410681410fe2) (w 0x186401487770082 0x8400387910336 0x15742c240078a52 0x1e00387a28043)) (q (w 0x277a014c24d148d 0x1a404c404185b6 0x1f630c88928087 0x2660d181a90e3d) (w 0x2ae15e848b0bbd 0x1e6a05ac0df0eb1 0x145a068c7af09c6 0x18544ed8465139a))) (q (q (w 0xf5206cc6190c22 0x1c3c240df8b82 0x39e2e085e4800f 0x1602075c18f0e99) (w 0xd445c941118442 0x47e09881808227 0x1ebc096c9a10f59 0x50e4c983748277)) (q (w 0x6b41a98c0511e9 0x2a5c1ba414995ba 0x5a648a877682cf 0x5be272867d15d1) (w 0x1c7a0b8c1990e59 0x2a5a0bdc18f0332 0x59a0afc24502be 0x2b6a0b3c33d15ba)))))) (q (q (q (q (q (w 0x84c3c8417d8672 0x3d44f68b8a8353 0x157408581fa8383 0x184a020c1d70082) (w 0x140a085c5c504ce 0x63c49e41e1836e 0x157450e816e83f7 0x8060c5875283fb)) (q (w 0x6dc20988fb160d 0xa5c1ea8304841b 0x14a43c8821386b6 0x85e00381ad030e) (w 0x197c0b4c1690f35 0xfec29786df0437 0x222c10b82210b06 0x1c1bb8187035a))) (q (q (w 0x5ec18242178a4e 0x85c17582e114fa 0x14a4525820d0f22 0x84a106c7a3000e) (w 0x292c3c88ad702f6 0x93c10e836b0a52 0x8363d18007041a 0x160a109c18f0ea9)) (q (w 0x7342b880d9080a 0x3661b882e10a4e 0x1e6c3b388610275 0x364127814902f6) (w 0x17e410685270f22 0x5263d18529000e 0x50e56e81ad0285 0x96c344883f0f55)))) (q (q (q (w 0x63c0fd804b0cae 0x1ebc3aa80ef0652 0x50c3cd87670eee 0x14a43c885270c32) (w 0x83400381490f46 0x5260c783e48287 0x3620b3c1ad02cd 0x50c003833f02be)) (q (w 0x1d540c7815281b3 0x149c294879101b2 0x1c0a181671342 0x5243aa40d98f46) (w 0x57e245879b0ece 0x26f40e641678f5a 0x1c56e81ad041b 0x6c3c842178286))) (q (q (w 0x36443182eb06e6 0x89e00385290286 0x85c11381670f21 0x8320b3c5270a52) (w 0xcec5ec417d82fa 0x85e00d817c841b 0x50c06c81670f1e 0x4ea06cc0070a52)) (q (w 0x23d42fc852702be 0x50e00380d905ce 0x1e420afc24b1685 0x50e3d185290286) (w 0x1e34393807f03f9 0x6b41ad801b0e9e 0x92c1bb8371030e 0x2b5417381c70392))))) (q (q (q (q (w 0x1c06c85270a52 0x6c1ad41678286 0x6e1bb8371035a 0x50c0b3878f0496) (w 0x3640e481c705ce 0x42a06cc529000e 0x54c3c8410b8c32 0x9140e6810b0287)) (q (w 0x14a44d081e102f6 0x149c47a8a4b06e2 0x59e00380d905ae 0xb5c125804106ed) (w 0x106003816701b2 0x1e8a0b3c7d50749 0x2b5c1b940418082 0x89e56b892c83fb))) (q (q (w 0xba43aa422985ae 0x7840bd872d00fe 0x27fc1d2423985ae 0x1d443d080ad0652) (w 0x5ec29382390ee6 0x4ba11cc2d703c2 0x8e40be8b4f172e 0x122c154412f8452)) (q (w 0x5f63ad874b0eb2 0x1ed43bd8329107d 0x14b4213848b0f62 0x1a2443686d50986) (w 0x4cc57486570caa 0x1864396807f02fa 0xee3c9803a8473 0x124c24a8c0910ae)))) (q (q (q (w 0xaa40b782530cae 0x1fc025832917c2 0x1e5c39387710f2a 0x8e630c82390e9e) (w 0x1e3405681670e19 0x59e0bd82390ee6 0x9c40478317132d 0x14b4223803b0c32)) (q (w 0x21b442b86d50986 0x5bc32b865507fe 0x1e5c3a781330302 0xee3c6807f0f2a) (w 0x59c44382170e4e 0xb5c0f0817b025e 0x14a406c82291116 0x23e2938041000e))) (q (q (w 0x202a097c1990551 0x29aa10bc2d7035a 0x540b34229838e 0xb5c00d81eb0556) (w 0x5ec44581c70392 0x14a4293822915aa 0x59c443803a802b 0x5ec11480150e4e)) (q (w 0x23c56a82171116 0x36416b85270a52 0xdc2003c041000e 0x113433b4015848a) (w 0x270c4d38601014e 0x21b442b81630d52 0x2ba432b864f0d12 0x6e194807f0316))))))) (q (q (q (q (q (q (w 0x1cea003c0070f45 0xc3201dc19b032a 0x14c429683ff079e 0x26cc0c186550daa) (w 0x10607180ad0e52 0x6640ca8ad90e39 0xdcc0f882cf011f 0x1d6206cc18706ea)) (q (w 0xab20b3c79f03ce 0x2e8418880511706 0x18641b88373037e 0x1d0c071879080a3) (w 0x6540c78734842f 0xdc412781be8473 0x79c3cd424d86e6 0x14ac0038b570a4e))) (q (q (w 0x14a43aa82170a52 0x24a133c52b000e 0x1c11c826705b2 0x2a243d542678a56) (w 0x1e7a154c72d00fe 0x42c15440418082 0x104295800716ae 0x14ac0038b570bf2)) (q (w 0x1e4429580070e86 0x6c41258245039a 0xd4c0ad837306e2 0x734122839e8083) (w 0xb3c16a83530c32 0x99c29485270082 0x99c1a980d91342 0x10629580070f0a)))) (q (q (q (w 0x1c9a085c1b117b1 0xaa6294826797c2 0x14b427185290f2d 0xaa615486550daa) (w 0xaa415ac5290ee1 0xae60e6810b0553 0x245c0e6810b0e39 0x14b2168c14117c2)) (q (w 0x195436a82db81a2 0x1fc39142e5897a 0x2f2408582e98306 0x11ac17282d1039a) (w 0xae629580070572 0xae4168c52916ad 0xb64167852b000e 0x1d3c5f0804c8573))) (q (q (w 0x14a415a873d0f2e 0x12f4295888b000e 0x14b4172c6df0cbe 0xbae25e852b1116) (w 0xc0e295800705a1 0x8c439a89190e8d 0xc160a087ef122e 0xc1439c899b0e95)) (q (w 0xbac36f865f0c6a 0x222c18182eb8a5a 0x14ac00384bd0572 0x42c39442b985b2) (w 0x16d43174303839a 0x1b542ee803704d2 0x196432a87c90c8a 0x38c103807f0306))))) (q (q (q (q (w 0x7343cf83030f1a 0x149c29487a10e7e 0xb3c159852b000e 0x2c92103c2b905b2) (w 0xc162958b570a4a 0xc1e29385290f19 0x1dcc3a880e303f5 0x1b7c32f85270e7e)) (q (w 0xc1e2958007060e 0xc1c29685271115 0x1c15c8305040e 0xdd2103c2d90a56) (w 0xb3c1038187011e 0x1c72047c52b000e 0x81e0a08be1122e 0x11ac1038bc905d1))) (q (q (w 0xdc3728556840f 0x38c1be8ba90b72 0x1bb43a387b507fe 0x14b41e784df09c6) (w 0x191442286d50a62 0x81c32c86550f92 0x12f429580070552 0xde295800705a2)) (q (w 0x14a410382670569 0x14ac00386df0cbe 0xaa62ac8b5484cf 0x12f416d42b5890a) (w 0xdc13382b50573 0x1e340568a8e84cf 0x197c29385290e7e 0xb4629580070dbe)))) (q (q (q (w 0xe2400080350209 0xe24239400188e6 0x199c13c8000806b 0x217c3228845039a) (w 0xffc2748659048a 0x14b40c18641079e 0x123407182690a62 0x1cfc394878d015a)) (q (w 0xb4429385290f42 0x1c0ad81b104ce 0xdc41b981870a56 0x1c047824d011e) (w 0x142000c8cb0a56 0x5142db408f8362 0x9140e68b970406 0x1461b8852b00a2))) (q (q (w 0x2b63a3848d0f2d 0x1c000852700a1 0x235c2c240518a56 0x1fc0c18659048a) (w 0xc0c3cf878d01c6 0x14c41fd873f039a 0x1c5ab852d1116 0x2d5c29689a50a56)) (q (w 0xb3c16c85270a52 0x14ac00380510566 0xab44c480fa80a3 0x264c1018263028a) (w 0x23c2958007037e 0xdcc1b885270a52 0x60a047c52b000e 0x9c40a14105842e)))))) (q (q (q (q (q (w 0x26a0a1c6190622 0x104c5c285830446 0x90c0a1820f17f6 0x1e403f872d0216) (w 0x149c29481cd020a 0x197c04782cf05b2 0x14ac00380510dbe 0x1c06c88cb0002)) (q (w 0x1943a540018a56 0xc1c17281e702fa 0xf545ab81670a5a 0xa5c44582ad01b6) (w 0x14ac003834b0516 0x14629385290002 0xddc047cb870b05 0x7341a7821d0442))) (q (q (w 0x144000852b000e 0x222c183852c80a3 0x36629581cd069e 0x146000886300a1) (w 0x36456b88d105d5 0x1c293852916ae 0xb3c16c8b170a56 0x8e2028c00100a2)) (q (w 0x14ac003805115ae 0x6c41bb40518002 0xdc3cd40d98492 0xcf406c85270452) (w 0x602882d50002 0x2f407d800500ed 0x7bc0fc82af0556 0x92c1bb81bf17f6)))) (q (q (q (w 0x429482d5038e 0x6028852b000e 0xde0cc81950e39 0xb54000823901b2) (w 0x6295800700a2 0x1e12028c2d51015 0x233a000c0410002 0x17f425b85690766)) (q (w 0xf542f485ab08c2 0x6c40fe40418ab2 0xd3c0d8837480ef 0x21fc1c38a9c81b3) (w 0x140a082c72d00fe 0x1514082410b8362 0xfec3aa810b0287 0x51656584f10217))) (q (q (w 0x59e1fb84130e59 0xe1c0bec07900fe 0x197c0718a130306 0x5140fcc5310dbe) (w 0x1d5406c81cc828b 0xfec5658143049e 0x51416784f103f2 0x6c448340d9832a)) (q (w 0x11cc1c381668287 0x1fc29686d50d7a 0x197c071818300f2 0x65406c852d0dbe) (w 0x6c44eb40d98f5e 0x59e1a98a54828b 0x3443d786d10081 0x654081846b0a56))))) (q (q (q (q (w 0x424680d905b2 0x10616c809306be 0x1eb43bb812f00c9 0x364049c7af0f36) (w 0x12340ca835f0002 0x73206cc04101c6 0x2be406c41fd802a 0x1ca2101c35f0002)) (q (w 0xe1c1fb8413040e 0x60c239807900fe 0x1b7c36a865f0d7a 0x85e03f8a88840f) (w 0x1f02089c1cb0225 0x186a114ca7f108e 0x17b4121c35f0002 0x414045806484cf))) (q (q (w 0x15143cd87ad0eee 0x4103853107f6 0x12340ca810306be 0x364032c26701c6) (w 0x2502020c0410406 0x104045c35f0002 0x1042fa824281b3 0x1eac06886c08407)) (q (w 0x36410182078f36 0x366071848d032a 0x17bc4d081130c59 0x10454880d88407) (w 0x2b2a020c35f0002 0x24a06cc35f0002 0x65406c824b16de 0x24e02080e3091a)))) (q (q (q (w 0xd6c0ad810b03f1 0xd7c000824b06e2 0x71c0e4848d032a 0x106020809305aa) (w 0x24e1af800115f1 0x2684032410b8082 0x22c020c0410216 0x22e2fa861a80cb)) (q (w 0xd7c0008065040e 0x104071848d032a 0xc4407f8a9e80cb 0x17bc0a68505169a) (w 0x10454880648217 0x1d3a020c35f0002 0x9140258371069e 0x12e0e687970ee2))) (q (q (w 0x1eb2032c3bd1235 0x222c32a86d512a2 0x287c4c541f98a56 0x169a103c5950b46) (w 0x1532133c5e50a92 0x2d52134c47d0bc2 0x164c13484790a96 0x81c1568bcd04ce)) (q (w 0xa9c23c855284cf 0xabc2a5848284d3 0x165c4c585e504d2 0x81e10382670b42) (w 0x197c133ca1b0305 0x90a13cc6df04d3 0x81e1af8001040e 0x164c45b80d50531)))))))) (q (q (q (q (q (q (q (w 0xd2c1b8857d1472 0x264c56b837081ab 0x19439140d581aa 0x1e403f83f90e52) (w 0x14ac44581f90306 0x252c06a8065832a 0x3643c882ab0726 0x90c1af80010082)) (q (w 0xa9c2d08af481ab 0x1e44103824301aa 0x160a06ac0db0082 0xa66378882707ba) (w 0x1eba168c413049e 0xfec3bb879b0146 0x7e40c1807907ee 0xd7c000839300ee))) (q (q (w 0x81c06a80db032a 0x1de02080d90f22 0x28e30d85a3128d 0x43c88077055a) (w 0x5e203bc04106be 0xd3c03789390256 0x194231845f07f6 0x2bcc16884bb10f6)) (q (w 0x2c0e68985090a 0x186c1c98af50b3e 0xb3c0ca81030a56 0x3e403b82a505b2) (w 0x406d879101ee 0x19602080d906be 0x734037c1b1127d 0x134037874e81ab)))) (q (q (q (w 0x138c097852d0e4e 0x1e5c3b881cd16ae 0x654081852b0f1a 0x299c4a582b0809b) (w 0x251c051839305a2 0x134032835f0002 0x36403b82cf05b2 0xee4240404d8082)) (q (w 0x26a012c047004a 0x2c012808500d6 0x19603c87d6804b 0xf8a035c1eb16dd) (w 0x1de0e3824b0aba 0x1fc39481410e45 0x13204dc18302fe 0xd7c000894100ee))) (q (q (w 0xddc56b808e809b 0x21ec2be857906e2 0x43c883931472 0x1514020810306be) (w 0xfc2047c02d009a 0x152c11085770782 0x93c5fd858306e2 0x186c2fb808f0826)) (q (w 0xaac026835f0002 0x36657a87908147 0x13407cc0410a8a 0x134a051c0a3054a) (w 0xa9c07c41f98296 0x2a9a051c0a3009a 0x28e207cc2d916fa 0x2c1e288270afa))))) (q (q (q (q (w 0x9945b8879103b2 0x251a103c5450516 0x9dc0258265886e 0x430d85f7040e) (w 0xab412982af06be 0x654020804d0146 0x120422b88b68097 0x81e4a383931296)) (q (w 0x9213bc54515e9 0x7342098947086e 0x7642fb8207049e 0x40c16782770c36) (w 0x12c3c8835f0002 0x96020804d0146 0x134025c1c90989 0x23a012c02505aa))) (q (q (w 0xc240fe408f854a 0x28e30d82ad04c6 0x2bd4168808f040d 0x186c2a285f50f22) (w 0x134020835f0002 0x98c442408f804a 0x75c5b0861a83fb 0xb5412583710392)) (q (w 0x2a6c0f78b6084ef 0xddc19e81bf0c36 0x4295824b06e2 0x23c16a81c906be) (w 0x96081804d004a 0xe4c4c2845b0881 0x23e1c98480809b 0x176200ac3510029)))) (q (q (q (w 0x14b426e86170b56 0x196432a87c90daa 0xdc40b3857b0136 0x15542f6852b049a) (w 0x543d6880d0c0e 0x430d82771342 0xa9406c416786be 0x24c2a280db02ce)) (q (w 0x2bd4168820681b3 0x17b406c879102cf 0xd7c00085450c36 0x65402080250126) (w 0xb540af40418206 0x9404980410406 0x9601289a1178a 0x1742020c3930fbd))) (q (q (w 0x5d206cc8bd1702 0x4548415f8362 0x943a141b186be 0x80e56e81cc83df) (w 0x1e6c09781e10e59 0x2b2c3a187770f5e 0x81e012835f0002 0x9363a581330ee5)) (q (w 0x3e414b810f14ad 0x15641ea8b55154e 0x1cb4554875481f3 0x1ebc3bb87ab0f5a) (w 0x1d0c0f080f9044e 0x43e103804b004a 0x3d45c585a308fd 0x186c01287430352)))))) (q (q (q (q (q (w 0x1214154835f0002 0x10b40e04207821e 0xe644ea847f008a 0x78411381a901ea) (w 0x12c2a285f703de 0x430d82a9040e 0x12e087848506be 0x11fc091845d016d)) (q (w 0x1d0a05bc0f51716 0x96012804b05ae 0x941a989c703dd 0x24e04980248097) (w 0x43e0c389e902f5 0x6a649e87c10ea1 0x59a096c12d0049 0x17b40a9879101ea))) (q (q (w 0x175c0f7804b0c36 0x40128545025a 0x94087809306be 0x960f782d70096) (w 0x2c0fe8bd50399 0x17cc4fc8ba303ae 0x12c07c87ac8097 0x940f782d7110e)) (q (w 0x9dc07a80a28097 0x90c2fa81530f22 0xd7c00089551282 0xb5c02585d7004a) (w 0x7cc2a7400183de 0x5c4000404b83ae 0xb5c000818713ce 0x940d8802503de)))) (q (q (q (w 0x962af84b68003 0x24e122811106e9 0x2f5a051c34f10e9 0x17cc51940f98be6) (w 0x4462f88bb2821f 0x2df2089c9a10225 0x14a4020412d85a6 0x54e0e58b928083)) (q (w 0x2b7a0b3c5ef0b9d 0xa4401141b18356 0x4560cb81148047 0x13202ac2dd00a9) (w 0x148c284404d8a52 0x7be16c8aa68383 0x152085c3490215 0x63c0f340558392))) (q (q (w 0x68e0d1880e83cf 0x24a20b7c18f02dd 0x1440e641f3859e 0x43d141fd90ee) (w 0x1d0c2078104840f 0x12443a141058a8a 0x90e3c88105044f 0x81c0de81bb0f5a)) (q (w 0x124438e428b830e 0x2a340c242a58e62 0x38c03f84e710fe 0x1e443cd87770922) (w 0x1d0c3aa872d0f5e 0x61c56589410f5a 0x6ec0de81b50516 0x2be414542a9840e))))) (q (q (q (q (w 0x139c00d428b8552 0x1e4415a81048037 0xa2c0de81870cba 0x4c400d4105840e) (w 0x1d5439687770f36 0x175c14d8acb0f5e 0x4144a081bd036a 0x41457c828b040e)) (q (w 0x4164de8b388037 0x264a145c97f0971 0x1441b98375059e 0xa2e444828a8553) (w 0x1c7a15ac45709a5 0x24bc29f42d58322 0x250c0c482d485cb 0xaa2121c24305ab))) (q (q (w 0xa2c29f42a98036 0x26ea145c41f049e 0x90c3d642e98146 0xaa43d1828b05d2) (w 0x90e00d80510002 0x13741c387130c01 0x16b4207853d10fa 0x121406d83170f5e)) (q (w 0x3cc02281290952 0xd6c14a84190046 0xddc10e87a3132a 0x1441b987910002) (w 0x90c16b81e10036 0xdcc56b87ad0f56 0x6c028824305ae 0xb6414b83d48047)))) (q (q (q (w 0x1142ac81ee808b 0x8e00d802314ae 0x6c01181f303f9 0x14fc54188e28047) (w 0x89c3c840459202 0x152c60981cc8253 0x2fe4493887d043a 0x964207853d12fe)) (q (w 0xaa402887a3168a 0x8a00dc01b0002 0x14f200dc01b15f2 0x122c3ba402389f2) (w 0xb3c1b940518ee2 0x5ec100872a83c3 0x7be271852c82f7 0x1d4a0fec65f0305))) (q (q (w 0x17c426842018312 0x4c417f4227886a 0x239c45142438652 0x1d0a145c415167e) (w 0x6d43d141898312 0x2b5c0f081cc852b 0xb5c25080b683c3 0x28e05181e0816f)) (q (w 0x1e40f0c40f10e1 0x2bd4207894a852f 0x6f4154c5450726 0xb5e00d82cf840e) (w 0x2272082c2770209 0xddc00f85830446 0x275c1278c0f083e 0x81c05b82a9003f))))))) (q (q (q (q (q (q (w 0x6c16b8277020a 0x41616b82770146 0x97c2b686a30ce5 0x18040ff83d7050e) (w 0x5940b180c90c06 0xca412184e70602 0x1e6c3d787550e86 0x193c344885703ca)) (q (w 0x3263bb83a50cae 0xa6c10381bb052e 0x414a81870b12 0xa5c16a80c88003) (w 0xa6c10380b7003e 0x2b2c00080770b12 0x1dc56580010146 0x600d81051282))) (q (q (w 0x21e200fc0510ef5 0x2be416740a383e6 0x9dc05180010036 0x1ce2000c00115f2) (w 0x291200dc76f034e 0x139436040a38296 0x3260cd8784816f 0x1352075c19b01d5)) (q (w 0x17cc48141058a0a 0x59616283de82c7 0x27aa0cdc2c711ed 0x183432841f38b5a) (w 0x316062896283ff 0xfc212fc28f15a1 0x17b40824277916e 0x1d340d08724820b)))) (q (q (q (w 0x104c1fb40998132 0xa1e2098bea8343 0x2312147c1970e59 0x2cdc17a42958bda) (w 0x1741fb429791da 0x240a8897480bb 0xf9c30287068553 0xb5e21b88c2859f)) (q (w 0x261216cc42d02ad 0x225446342e9885e 0xbd61e088e685d7 0xaa2181c0e10e85) (w 0xb043a142a9878a 0x209c1ed86f0860b 0xc260cf871c860f 0x6960ce81a50e3d))) (q (q (w 0x20ca184c3090e69 0x1ac2a7430d8722 0x35a035cbbf0ab2 0x69418440d78172) (w 0xc26165875e834b 0x1c7a182c3050f59 0x1d52195c197031a 0x50426141898312)) (q (w 0x1d02196c7c10d92 0x1e8a01bc0371656 0x6743aa432f8192 0x1d420cec7850e86) (w 0x6343aa4335831a 0xcee1258b3c866f 0x200a1a0c3e10da5 0x106c29f4343836a))))) (q (q (q (q (w 0x106c0dc853e86b3 0xee01d87a286b7 0x5fa075c0eb0f45 0xdfc526435d9086) (w 0xdae161862686c3 0x7321acc1bd06b1 0x127c416437795aa 0xdfe144836886fb)) (q (w 0x1e2a19bc3370f09 0x1d521c8c75b031a 0x17c5c4439f9386 0xbca02fcb8d1462) (w 0x15c45da43a5835a 0xee65a383d50ab2 0x7f6362807903f9 0x11d2092c2910249))) (q (q (w 0x1f045e343bb908e 0x1fc0c143c982fe 0xf461e088268797 0x25b432982931731) (w 0xf5e03481728527 0x24421efc54512c9 0x270c1fa86cf00f2 0x2bc21f1c42111de)) (q (w 0xfda1f2c1310fda 0x14a41cc43eb810a 0x2e605c81788733 0x1006002800901f5) (w 0x101e22480af0d41 0x102e22980a50d41 0x25b2206c57115c9 0x87c0fa44158b8e)))) (q (q (q (w 0x14a4047441b930e 0x41c052817e811f 0x5b409040a581ba 0x21402140dd8a76) (w 0x48600c84068087 0x1cea0b6c42101f1 0x101e39281918322 0x23da214c89707f1)) (q (w 0x10de5d485ad1096 0x106a0b6c5ab02d9 0x16b447b4441881e 0x17a41d984b6888f) (w 0x15942c081f1000e 0x1594589858483e3 0x96c09880328767 0xbae1758afc88a7))) (q (q (w 0x15fc2c085331431 0x1b2426344638aca 0x11e6584870088cf 0x1bba23ecb1d1125) (w 0x1352240c13308ce 0xc0205cc1470172 0xc22104c2110412 0x211c0bf42118512)) (q (w 0x135c210812b08e2 0x130a180c3dd1456 0x21cc1ef4309938a 0x171c42c43df8aca) (w 0x1fba241c57116a6 0x732249c14108ce 0xf7c2e488b70836 0x1d4a20ac96d082a)))))) (q (q (q (q (q (w 0x12563c187750d5a 0x6a60d483c90ee5 0x12ae24880e308e1 0x1f1c259c193122d) (w 0x186434e865f06ca 0x186458c44c38326 0x13462f98a30898b 0x106620c8ac3106d)) (q (w 0x2dea037c06f0405 0xb8c07342038522 0xa460dd800681cf 0x20b41adc4af06b5) (w 0x2cd423e44d98e22 0x87e2f78215043e 0x20b4283855b164d 0x6be0d7841888fb))) (q (q (w 0x15fc11b85550f99 0x29e41fb44198b06 0x17bc5a58b1c8a07 0xc4436e830e8a0f) (w 0x1334061843c8a27 0x17c45f940c388b2 0x121c24486aa8a2b 0x1a5438189348a33)) (q (w 0xdd459983728a3b 0x152647388d48a67 0x1234298885514fd 0x82c14188a48a97) (w 0x29408381e3001e 0x78e0c1810906d2 0xd9411f824106d5 0xffc42f420b86ce)))) (q (q (q (w 0xeac52d423f87fa 0xd92120c3f507ee 0xcd43c041e383c6 0x1ebc27387548507) (w 0x1dec15e876e866b 0x148c2578b0286d7 0x2c2c29c43ab8822 0xeae20885230756)) (q (w 0xf0c1fec92f17dd 0xf041fe43ab8756 0xd6c47043ab8756 0xf0e2918bef0e22) (w 0x1d543d5818d1021 0x1e6c3c287af0f5a 0x1e240c6875887fb 0x1ddc2f985a887ff))) (q (q (w 0x634225826d07c6 0x1ebc00581cd0a8e 0x91c493879b0f0a 0xff43aa83f10052) (w 0xeac11b882b0822 0x12c41ad81b10786 0x21c291871117de 0x104429183f5010a)) (q (w 0x90a0d8c24f0756 0x1ad45dc426d9036 0x20f450443ab88e6 0xeec0bf43c39772) (w 0xff618c81c487c7 0x237203ac1ab00e9 0x1af44d640c18182 0xf2e0cb83ca8897))))) (q (q (q (q (w 0x12be07783bb14a1 0x11c2273c7b717f1 0x9c41bc45398df2 0x159e433802f054e) (w 0x142c2f783470ae9 0x9c42a288cc8adb 0x281407d42a7854e 0xa4454845738946)) (q (w 0x1c29480fa8523 0x1e34547873e8aeb 0x106a2bcc5270a52 0xb4c06f457b8e2a) (w 0x22240ab84b681bf 0xf5432981f508c2 0x1636072847288c3 0xf661fc83d907ed))) (q (q (w 0x3032136c26d1279 0x20b2152c07f054a 0x254c011853d150a 0x148c1034023881e) (w 0xa9c15740018002 0x100405d88a0840f 0xa9e19587848177 0xd943c488f70e75)) (q (w 0x196432a87c90d2a 0x165e3e480aa8b2b 0x186a103c2070555 0xb74103459d8a3e) (w 0xb9c1b741d583aa 0x63c3d1459f8492 0xa1e2938286831f 0x2362113c525044d)))) (q (q (q (w 0x149416b45a18bde 0x6de0db859e85af 0xaa214ac5010529 0x17cc02f42a98a4e) (w 0x6c60dc81b080bf 0x8a292c5230ae9 0x14845b340238a46 0x6360c683e48aeb)) (q (w 0x87a1f2c1cb0a0d 0x1484145421f843a 0x7c623181f08517 0xaa2180c3e70601) (w 0x72c1dc42a98bea 0x8f43de81808773 0x22e423843e780fe 0x168406185a488c7))) (q (q (w 0x1c12061c33f0622 0x1eb43d185078916 0x140208aee8b3f 0x2bdc57a802b0726) (w 0x168e0da853a8b43 0x2a522d3c1370ea5 0x109c1cf434d869a 0x13040958bdc873f)) (q (w 0x17c42ce45a9898e 0x2b4271873e8b3b 0x11ac298852f091a 0x6e00d8774815b) (w 0x259c0f6859b0561 0x8e410087408563 0x1574399854e8403 0x166e513860e8473))))))))) (q (q (q (q (q (q (q (q (w 0x16de3bb88830f09 0x25ba1b5c36b0eb9 0x2822110c8ab0442 0x6543a145bb857a) (w 0x1d1a2e4c7a30b8f 0x29a426d451d8a3a 0x2b740bd45cb89ae 0xf1405145cf806e)) (q (w 0x117c3db8a988147 0x1e0c0cf872a8bc3 0x239204cc0990ea6 0x1761c588b700ba) (w 0x67e4c784110ae9 0x23c2167c2cf0afd 0x2fba1c5c5590bc2 0x61c195819d0962))) (q (q (w 0x17de21386e08657 0x1e143b388a70f59 0x181659a87aa8c03 0x181e12d889b15f9) (w 0x932305c2bd0831 0x62c3aa424d83ca 0x211c255418b8e5a 0x189e4d1817e8c1b)) (q (w 0x82316c571119d 0xac415740218496 0xaec3c042af83ae 0x75c10342b18e7e) (w 0x1e7c0cd873e8c6f 0x15420cdc78d0f02 0x18ee0eb89f903ee 0x32c1c486670c79)))) (q (q (q (w 0x424226827b0072 0x19640588645020e 0xe624881831366 0x196400986450211) (w 0x38454981830072 0x14ca009c2c10922 0x17cc188831304d6 0x20e452784708073)) (q (w 0x49433440b18d7a 0x144460041259156 0x1dc4c9427b8bd6 0x113601987648623) (w 0x492320c3a30815 0x7ac5df41258442 0x6420f5c8cd168e 0x1c720c8c725035e))) (q (q (w 0x6440c98197035e 0x192e00087848323 0x25aa327c4b30e85 0x196e4a086518a8a) (w 0x22a327c64f0f21 0x23fc328408b8a4e 0x2aac35941d983b2 0x13145c18345061e)) (q (w 0x159c10382d3039a 0x186400281d9005a 0x75632d81d50116 0x15145d1863b052d) (w 0x14000839712d6 0x196c29180070c32 0x2e743a241d583aa 0x7663ca87b10f3e))))) (q (q (q (q (w 0x29ba04fc1b1013d 0x9c30f42978ab2 0x61c145853e868b 0x6742508521054e) (w 0x40ce80f501d6 0x6741ad80ea8517 0xfc21adc001054e 0x934184439796a2)) (q (w 0x9be129826f1162 0x407581870a7d 0x28408e82ac8613 0x9cc184892f07d2) (w 0x6c40788411030e 0x40ce80eb054e 0x31c4438154855b 0x109c08b811d04de))) (q (q (w 0x10ec1ff82830142 0x12a425888f307d2 0x61c184835b125e 0x3c4208828b0f22) (w 0x3ac26c83910362 0x137400082a7033a 0x67438882ad0f56 0x28600082a701d6)) (q (w 0x1044043803d013d 0x27403682e4807b 0xf400580850362 0x3ac0c384110142) (w 0xf600082a7033a 0x140a036c52915f1 0xe4c51c8af50afa 0x294c0168394810f)))) (q (q (q (w 0xba204ecaf515ee 0x27e18388b70f6e 0x2862b28a630bd1 0x1e8a063c1cf15e9) (w 0x67a078c75502de 0x44c28941178366 0x51619e8144823b 0x5562fa814d1301)) (q (w 0x139a0b7cbfd04b1 0x6e43888bef0362 0x206c08f419f8a46 0x12442c641b18486) (w 0x148c0dd88368487 0x148c120853e84df 0xa0e15e80b28483 0x1b6c274823f0a61))) (q (q (w 0x283418f869b10ca 0xa2e0dd82e4847f 0x172156c1370e99 0x89417e405d8702) (w 0x44a112c25b053a 0x16f457642e58bde 0x17bc00087f9042a 0x87c47e42e9867e)) (q (w 0xcfc000837306ea 0xed406e421f8396 0x404145882d125e 0x143c27c8ae3041e) (w 0x6ec01c882f0a66 0x72c19f85ef0002 0x3762b6852305ca 0x3744d0888d15fd)))))) (q (q (q (q (q (w 0x1c54840dd8002 0x11c36542fd81ba 0xdb41b0820f0182 0x1d8459a822309ba) (w 0xbcc455816b037e 0x241409581c70396 0x87c0c3801501ba 0xb9417e82e9061e)) (q (w 0x11e000833f0bde 0x22ac02384cb10d1 0x24140e381cb05e6 0xb9417e82e9002a) (w 0x1134000833f0bde 0x4ac12980150566 0x87c482830f030e 0xb9406e82fd05d2))) (q (q (w 0xcfc2f780010f22 0x171413580c2808f 0x43b340c18bde 0x1fc009887e8187) (w 0x1b0c34184728027 0x144c129829f0cfe 0xacc0f681f70bde 0xcfc12480dd86e2)) (q (w 0x93c1f2837082d7 0x2d5c3b0816b039a 0x11c19f8791037a 0x5ae06180011342) (w 0x2a22031c0630215 0x4c394410b9436 0x85c3cf40138216 0x1f3a009c0130e62)))) (q (q (q (w 0x1cfc38e8a7f00fe 0x6fc0ad80630026 0x5ac0c380c30f22 0x3043d589a116ae) (w 0x73412580dc8027 0x11c19f87910026 0xccc4d08b570186 0x11e2009c0c30f22)) (q (w 0x4a031c4f90a46 0x1e92009c5ef10d6 0x227a060c74101ca 0xdd447e8b1d13ea) (w 0x44d0801306e6 0xdca009c33f0bde 0xcfc02386a70522 0xdf44fb40138026))) (q (q (w 0x190a023c523104a 0x17cc3d540dd9072 0x6fe4a087aa82d7 0x1512107c52715d5) (w 0x42ac806b01ce 0x148c207816e842f 0x87e070873882df 0x21da111c40f07e9)) (q (w 0x72c0e38015074a 0x472124c9a10002 0x2be43d5411d8bde 0xa462e9854e84d7) (w 0x95e190825705fd 0xfda172c4270901 0x18a174c54d0afa 0x12845f740638a16))))) (q (q (q (q (w 0x65c0c9871c85fb 0x12ac0b688f68327 0x9c426186c50e16 0x13fc0fc416d8f56) (w 0x1eaa0fcc3c50a4e 0x17c43d54271886a 0xc3e2e087aa8613 0x1742190c5a50f55)) (q (w 0x164c3d5435b8b12 0xdc62cc87aa86db 0x1eaa13ac58904e9 0x170c3d5437d8bd6) (w 0xe4621787aa8703 0x10fa1cac4310f55 0x162422143a58b12 0xf9621c87aa876b))) (q (q (w 0x1eaa1f4c5bf0f55 0x20c43d5427384e6 0x10be2c488c887ff 0x1eaa218c5891179) (w 0x25143d5443592de 0x10ee4b987aa8873 0x1eaa21fc97b0f55 0x28543d5444392f2)) (q (w 0x12462c4890a88f3 0x27f2254ca0b0f55 0x16240a944ab8b12 0x59e2c4816682a7) (w 0x1eaa07cc0f90f55 0x43c3d544c38c12 0x44608887aa821f 0x1eaa262cb2d0f55)))) (q (q (q (w 0x22ac3d543ad875a 0x13662c489f08997 0x36203ec58900f9 0x162402640d98b12) (w 0x44e2c48112809b 0xaa214ac5890529 0x89c3d542a98b12 0x17e02f87aa844f)) (q (w 0xa4a186c30d0f55 0x16241dc42938b12 0x58e0b187aa8773 0x1eaa073c0e70f55) (w 0x13443d544e78a2a 0x37e06f87aa89a3 0x2eda27fc59d0f55 0x15ec3d545038b12))) (q (q (w 0x144e2c485ca8a1f 0x1eaa110c2210f55 0xe43d5434d869a 0xabe15787aa8073) (w 0x1eaa036c06d0f55 0x9ec3d5409f813e 0xe2e2c4838a84f7 0x1eaa0ecc58903b1)) (q (w 0x16241bc4125824a 0x3062c480c086f3 0x173208ec5890239 0x145630a86130ade) (w 0x41a067c0cf02f1 0x1d0c150849701ba 0x14ce3d687670f46 0x566570815902ed))))))) (q (q (q (q (q (q (w 0x183229fc1bb0605 0x29922a2c917084e 0x4c3b6450b8a16 0x45e29081168acb) (w 0x168a2b3c1b317e1 0x15d224cc1b50932 0x1264561850d0812 0x215c2ff4409836a)) (q (w 0x100c4d444998d2e 0xd0e29181b50686 0x1e8a01cc33d0071 0x8e4018855b105a) (w 0x1e1430587ac8063 0x91446789cd0132 0xdf426488b7048e 0x1cdc2ea83810b56))) (q (q (w 0x7fa018c0310a56 0x15c41108605043a 0xeb4262857e8473 0x1e8c45685068703) (w 0x26430885ab0f5a 0x15c41238245043a 0x13e428284dd0bda 0x21442b8879113b6)) (q (w 0xe062b888510702 0xe0430a88b70819 0xe062b884430bda 0x27042b185e30b0d) (w 0x1cdc3028501043a 0x17b42b883810442 0xeb620e8a208703 0x158c2bf87b70829)))) (q (q (q (w 0x1852201c57110a2 0x17b42b884030dfe 0xaf411283628807 0x18d4340869d0f5a) (w 0x166c2d585da844b 0x1c2c3d681ff057a 0x16042aa8317044a 0x100c0a9821d0ae2)) (q (w 0x44c3c283810bda 0xd1c3bb83810bda 0xe042f6840302a6 0x1e6c30387768227) (w 0xbc43c8812301b6 0x48e0e3829b0396 0x1b0c3818a7f0335 0xccc5dc867f1072))) (q (q (w 0x61c091801b16ae 0x17bc11d401b8f22 0x21dc089801a8247 0x2c4200dc187104a) (w 0x7fe4ed819b848e 0x8960c388770ae2 0x2d4c04c84171481 0x15c40e5835b070a)) (q (w 0x3aa04cc18710ee 0x264234823b96a6 0x21dc2b8801b044a 0x8ea00dc187104a) (w 0x61c41288770ae2 0x20940ff801b0b56 0x6e0c388770ae2 0xec40a982cf0c2d))))) (q (q (q (q (w 0x15c45a98357076e 0x54a0ffc1cb0862 0xedc1678587043a 0x1edc22f850b070a) (w 0x55c25a42258ae2 0x61c43b80ea8477 0x24bc0d28784859f 0x8ec1c182cf083e)) (q (w 0x185c10e8581081a 0x6c21881ff044a 0x61c43b85710396 0x72c1a381668037) (w 0x6e2b8801b02cf 0x54c0d2c35701d5 0x21dc00d86190a46 0x148c0d2401b830e))) (q (q (w 0x1322112c18710ee 0x2c442b8837d048e 0x61c2918877044a 0x6c1be861b044b) (w 0x11c1a881a48037 0x61c02341a5830e 0x10c402640478036 0x3aa11dc1cb0c2e)) (q (w 0x276c04c823b0a22 0x21dc2b8806d0336 0x44c00d81a5008e 0x32442d401b830e) (w 0xa6c0c388770036 0x18640a98224808f 0x1b4414804680db 0x6c0c388770596)))) (q (q (q (w 0x61c41480ea808f 0x6c1a882cb06ae 0x148c075401b808e 0x11c1ab83510036) (w 0x129c41184ac8037 0x26840754047830e 0x158c1d6406d8036 0x1b43f985710906)) (q (w 0x6c4d087850036 0x1b4291804680db 0x2c342c7401b8036 0x15c4302829b008f) (w 0x2660ff806d86ae 0x2c344e689d913a5 0x18cc3e040eb8ae2 0x1e1415e8bb90cfe))) (q (q (w 0x11fc3cd877701b6 0x1dd400f87d08337 0x1ce420c81af07f6 0x1f9a0d2c76f06d6) (w 0x69457e86fb0cbe 0x59c00d829b0bee 0x16ac0a982490c32 0xd5c075861700da)) (q (w 0x44c3cd846b0ae2 0x6940cd8790834b 0x18640b3801b0226 0x116c04c81530492) (w 0x185c03681cb06b6 0x1eb42b8835701d6 0x22dc467406d80da 0x1b41be827b05da)))))) (q (q (q (q (q (w 0x160a036c57106ae 0xbcc0dd83611682 0x71c0e58615002a 0x21dc12289a10ae2) (w 0xd0430b409986a2 0x276c0e5835b070a 0x114c3ac40eb8ae2 0x794019419b8ef6)) (q (w 0x1440a441a584b6 0x1e443a587730eea 0x1e440cd81a500a3 0x185c22c80ea8337) (w 0x4340cd80d908fe 0xacc17981bb0236 0x18642f7837d002a 0xd4412288770132))) (q (q (w 0x71c0e5829b1342 0x1b400d81130ae2 0x1ab418e89f2802b 0x1d543c28777026e) (w 0x6c08988af0f36 0xdf42f7801500da 0xa6c1be8b0d0b1e 0x36615687808133)) (q (w 0x137423e852f0ee9 0x1b6c2ed85ab0c1e 0xd9434c869b0f92 0x15543bd836b0ede) (w 0x169c3cc40eb8b02 0x1a1c36d88c70a5e 0x2fda086c6950d36 0x1e043a6852f026e)))) (q (q (q (w 0x4360868365092a 0xaf408dc1370f3d 0x18d446380d9016a 0x43442d852f0dbe) (w 0x3ac26e847d0536 0xc5c10e840d07f6 0x1b4023816702a6 0x6c00a80990226)) (q (w 0xd92086c29b0ae2 0x21aa09bc5db0f96 0x165c3cc419b8132 0xbac345879f0f02) (w 0x1343c881e5118e 0x12442cd85ab0336 0xfec2aa80eb021a 0xc5c10e840d0b02))) (q (q (w 0xa6c023815302ce 0x1b400d81130ae2 0x4da023c099002a 0x46c3ac404d857a) (w 0x1343c240eb809a 0x155400a801b0f5a 0x15c45a385710b02 0x16543278784821b)) (q (w 0x151c13b80070422 0xf6c00a801b0062 0xf8404f87910afe 0x119428b80470c0a) (w 0x87430a81130c22 0x1b404c8571021a 0x3ac06c40318536 0x6c2bf85550062))))) (q (q (q (q (w 0xf840238605002a 0x44c30884650a2e 0x43410e861500da 0x132018c0990ae2) (w 0x18543bd821d1306 0x26400d85710246 0x155402687ac81d7 0x119428b83e10afe)) (q (w 0x15c43bb8347174e 0x3ac036801b0226 0xc600a87850062 0x15c401886ff0c09) (w 0xfec4044031808e 0x1bfc1b5858306ca 0xd1c2b8876f0eea 0x2ac06c404d843a))) (q (q (w 0x1eb431a87c905fe 0x13429786df0db2 0xfec00d801509ba 0x155422c832104a6) (w 0x145c04f87910b02 0x874036858307c2 0x44c2b88439146a 0x26402380310b56)) (q (w 0x28d437f87a30536 0xc604c80310b56 0x55c018862d1059 0x11c0188571087e) (w 0x185410e83d2809b 0x15c421f8099009a 0x22ba018c0470062 0xc418b8605002a)))) (q (q (q (w 0x1e4200ac0470ae2 0x5426e809f0b3e 0x184430285ab0336 0x11c01883170c2a) (w 0x15c4089801b0132 0x6e2b58602802b 0x1532018c5cf1621 0x16b43704047961a)) (q (w 0x1b6c29680c0809b 0x19d43d3406d8d86 0x2ae19e83748133 0xb5206cc51f1319) (w 0x2c42075c2a70516 0xaa41da410d9476 0x212c2ef4113837e 0x1f8c13b411b88e2))) (q (q (w 0xfe202ec52900ba 0x48e05f8a3d0a52 0x1e6a09bc52904ed 0x70c0b980f181e2) (w 0xfc447c83fb0002 0x1e409180f50a52 0x4dc22c845d085a 0x2fc005805300b6)) (q (w 0x14a41fc84770732 0x55e0a084668247 0x59e39487230136 0x3c20cdc193080d) (w 0x103c3cd81c30b52 0x45432b831710da 0x1cb41fd83cb00fe 0x29c41e280590c96)))))))) (q (q (q (q (q (q (q (w 0xfdc00083bd0842 0x11dc1cc80f50246 0x1f02078c52901b6 0x1f7407840f582ae) (w 0x48c23b8399017e 0x11dc1cc800a81e3 0x3d43b74123817e 0x14a40d041578f02)) (q (w 0x3c609180f1010a 0x1e6c3bb81411271 0x148c1fd87a316ae 0xe0c1e383f907e6) (w 0x2c0ea8297087a 0x247c1ca83848247 0x149c1a283d9161a 0x3cc09180270aa6))) (q (q (w 0x2fc06d800b004e 0x2b3a079c9e501e2 0x148c2b3841101b2 0x2fc01d819d0326) (w 0x2fc32580f3136e 0x20da079c0f10002 0xfe2091c52709f6 0xf1401e8123021a)) (q (w 0x61c00280010a4e 0x1a428d81728327 0x61c002810d1622 0x5ca034c001066e) (w 0x1a2086c05900c2 0x1a034c1870a76 0x117403481a18a46 0x64c5678b1f087a)))) (q (q (q (w 0x3cc0d0840080d3 0x131c3cd419381e2 0x6a4126865710da 0x59c08a8156834b) (w 0x4340bc81ab062e 0xef402c8061034a 0x1a4000842101b6 0x10f422e8b1f0802)) (q (w 0x3c407981930226 0x9ec3d74059817e 0x1e1408a87f5062e 0x26c39686550d2a) (w 0x2141fc40618002 0x4340308776821b 0x1e143bc877680c3 0x1840d4824d021b))) (q (q (w 0xed40c9811300b2 0x1a400080db087a 0x2fc07880f30802 0xf141ca827680b3) (w 0x18607980590a4e 0x1e43d1848b1299 0x28bc1fc87ad11aa 0xe94217845708b2)) (q (w 0x1a421080db00c2 0x149c3c883c50802 0x3c405f80f300b2 0x28b40fe847480b3) (w 0x1e441e283870842 0x2c42030c4cd0612 0x13ec1d483af0086 0x1840c3803d0146))))) (q (q (q (q (w 0x10e18485270002 0x4ac0a5833707c5 0x1084184804309ae 0xf1429383870002) (w 0x36c13340438f22 0x61c29d8b1080c3 0xa1c293800100c2 0x116423a86c50cbe)) (q (w 0x1e4402183a508ae 0x2fc1c3842101b6 0xf5a021c05908f6 0x21ac00340618356) (w 0x13440b1830b00d3 0x4ac03081a9037e 0x5ac034406182fe 0x6e42a04069837e))) (q (q (w 0xcbc03040f18822 0x423a86c50cbe 0xe1c22e8acf01e2 0xed421e87910842) (w 0x65c3254061963e 0xeec04d40f18e5a 0x44c3c880f10137 0x1e42078c4210a46)) (q (w 0x2c441c384210136 0x18407880690002 0xe1c06d8043076a 0x11ec05f802f01f6) (w 0x164017800b00b2 0x133c30d4043817e 0x9c017852707f2 0x16602180bf0202)))) (q (q (q (w 0x18639681990f45 0x14ba034c7c30f11 0xfe204dc72b0dda 0xbc00283c7000e) (w 0x40407e88d5004e 0xe0c58f8acf0086 0xbe05f8059087a 0x2f4a02ccad308e1)) (q (w 0x1d8c39487810562 0x10b423d813681e3 0xd1400540f3805e 0x10b429480bf116e) (w 0x3ce01780f3078a 0x3d63b180f50eb9 0xb407dcb0d15ed 0xbc57a802f0086))) (q (q (w 0xe4402e402d961a 0xb6017847b005a 0x2c29480270851 0xbc01680f308f6) (w 0xc245164027817e 0xb621e83a5078a 0xbe1c183c10879 0x422021cad500dd)) (q (w 0x1be1e781070c82 0x2fe4c28027011d 0x3f652f80f38946 0x2f2c25982f912ed) (w 0x18c29b41018576 0x148c0f041138a46 0x1ea40098782826f 0x158416e850282af)))))) (q (q (q (q (q (w 0x5fc3dd836482c7 0x5ae12f827482cf 0xcea0bcc92102fd 0x148c01d4193830e) (w 0x130a01dc1a10326 0xfbc1d941938ac2 0x7b40fb87370aa2 0x1d8423941938326)) (q (w 0x15441c386bd0f22 0x7dc29484850342 0xb6c3d141a583da 0x64c24281a50daa) (w 0x4d20d2c03b0a46 0x15dc1f484b70762 0x2db40e385610bca 0x6842918193034a))) (q (q (w 0x2f42b941358a52 0x75c15782970556 0x2db409a82dd14f6 0x2f629481a10a46) (w 0x1eba09ac8010bf9 0x15a409a41a58326 0x2841fd81f1015a 0x24341f485ab09c6)) (q (w 0x64c05e85290f22 0x1e6c0d2803b0342 0x257a01dc5230f46 0x992050c4e109be) (w 0x2abc02f40ad81ee 0x3de2468530817b 0x4d614f884d02fd 0x94c42b89710641)))) (q (q (q (w 0x3bc49e826d0cae 0x308403341938652 0x69629186fc80cf 0x7bc13e83a10141) (w 0x1b542ee85df0a5a 0x4d432c86550f92 0x1ba2050c17f1272 0x94c14f41a9857e)) (q (w 0x70e1be834c8357 0x10220f0c5ef1355 0x14a404341e58a42 0x7c64d08216810f) (w 0x4720fbc509094d 0x14a42d0411d867e 0x306060878e83fb 0xfd2036c46b00d9))) (q (q (w 0xf14293805b116e 0x63210bc39503ff 0x1ddc3aa872d047a 0x41c680a30f0a) (w 0xe5413b8287037e 0x28b403c852709b6 0x28b2051c309078a 0xf143dc421d878a)) (q (w 0x89629380a300b6 0xa1c39683e70f09 0xcdc11288bb0b6e 0x28c095814b042e) (w 0x41e28527037e 0x2d6c48e87ac8147 0x1b6c29884850916 0xfec3c887f50d36))))) (q (q (q (q (w 0xfd446f87f30f46 0x85e00087850446 0x8fc17d846d0b21 0x150c0e787a3046a) (w 0x1d0c37184ab035e 0x3b4071870f0d9a 0x6343aa83e70f22 0xc7c08a80db047a)) (q (w 0x1a54379866b0caa 0x43c281970fea 0x251c216805c831b 0x45406d818d0726) (w 0x1e1418f821700f2 0x402480090f5e 0x149c1e280a3050e 0x126143872d0eee))) (q (q (w 0x2fc02e8457100d 0xaa4024405d8726 0xa9a024c0a300ba 0x12202ecb110322) (w 0x2572024c52710d2 0x1d9c051c0ef0776 0x11d40778852822b 0x6363c886c508de)) (q (w 0x88a0c8c7b70569 0x237a10bc3c50a4e 0x286c5284225878a 0x1e8c3b3872d0332) (w 0x644149818d0cbe 0x10841128791005a 0xe1c1fa85ed0012 0xc2429383c507f2)))) (q (q (q (w 0xb610b8049043a 0x1d5412d8a1b0361 0x6363d787670eee 0x85c01681f902f6) (w 0xf143dc85f50bda 0x12410e83090a4e 0x214030402d850e 0x11744844191805a)) (q (w 0x134c0b985a30686 0x149c09184fb0336 0xb40298085078a 0xa2a029c191030e) (w 0xb54137882109ee 0x149c0c88053054e 0x3aa029c02d010a 0x149c27d882109ee))) (q (q (w 0x134c16c853c81d7 0x61c029819101d6 0xb404283c50a4e 0x12400280fa80a7) (w 0x12ba07dc3c507fe 0x6343b381f90842 0x2c340ed838d070e 0x142f685f50612)) (q (w 0x14c016808500f2 0x1602480fb0f22 0x3ec004851309cd 0x161e28527000a) (w 0x149c143822302f5 0x1402d814b078a 0xb60ff80048013 0x1d9c3d781930ea9))))))) (q (q (q (q (w 0x22ec44084dd0eee 0x5440a5802d072a 0x237c3c885270f72 0xc24004804900b6) (w 0x452016c005078a 0x1ee409588bb0842 0x2429383f9070e 0x16c1e288df0f22)) (q (w 0x632029c0050092 0x5440a58053050e 0x124002802d0012 0xc2413884d4800b) (w 0x16bc12e86a08013 0x314567402d853e 0x12623c843b05a6 0x1772029c52311a5))) (q (q (w 0x253202dc2bd149e 0x824301408581b6 0x3c31240c5864e 0x3ee0278109014a) (w 0xe8c00784e10815 0x424083852d0a62 0x13c33f86470db6 0x654549829f026a)) (q (w 0x4fc037411581c2 0x1fdc2968531001e 0x18cc36d810902fe 0x3e07081950c8e) (w 0x4fc270858b102d 0x19c430e862904c2 0x1154065863d0c7e 0x41c1d38011014e)))) (q (q (w 0x29e13e81950212 0x13841d0802d0119 0x14b4298813f002e 0x195436f817f0fee) (w 0x9f405386430c92 0x19fc34785df0542 0x38408a800f0e12 0x14f2007c497032a)) (q (w 0x38409a402d8a3e 0xfec4dc408d8582 0xd544e68514814f 0x15416e86368247) (w 0x50a02ac1cd02c6 0x209a0a1c001111a 0x9644fb849f14b6 0x151881e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(2,1794187),(3,15034212505),(4,8191345281056015335538),(7,299610809315756342266617364505),(9,139102583791803),(10,16979959863),(13,14020088496555383291949),(14,75264635291046463315312792),(15,9150593984536695742522),(16,13960224937),(17,16980385952),(18,75264229462674642682151064),(19,1728663),(20,1384593),(21,15167774855),(22,1013430877135962272),(23,963886332492996754),(24,123157450194977),(25,3209985700644520198170),(26,103375185250551453861462022),(27,123155504037921),(28,7121285473553672781938),(29,1121518917392867442),(30,122058072883233),(32,119311441756302),(33,106113409425553),(34,614086269754238210348554649752),(35,15570878579),(36,75567051186365409569185906),(37,124257096310953),(38,37783396492984790827851801),(40,554663031953063579293235757111),(41,123709756735648),(42,1121496924610199667),(44,29319698144469983294922774),(45,7626953570371634206016490975977494),(46,122058676764705),(47,6936818045460960821362),(48,15033565217),(49,139103322218704),(50,194073399132182),(51,36573216069578322816008206),(52,708176663915698833779585720342),(53,138555177058486),(54,71284395073505132211378290059744043040),(55,381131705011954687059855483829009095147526),(56,76472675473257231524511897),(58,61661563205473305934012554),(59,16913014953),(62,67404551261560489238675571),(66,5571313074861752188942),(67,124259243835569),(68,8301759996831542100102),(69,1794235),(70,4464359791307155259417),(71,14497276054),(72,26296534905579585715617824),(73,127556302250144),(75,1134957138238988320),(76,9298276029017134923869),(77,871585958248666644077842006032),(78,124259243835560),(79,121510666362994),(80,20106885871129542798737606708272775190),(81,3210102802481504583706),(82,86448526675474819022266387),(83,86744892065776782788526105),(84,34760196396652087829258272),(85,869297544232173725),(86,120410953146515),(88,1022573837773095336522956595222),(89,29319661151888348744646694),(90,9150404801458388541468),(91,284755528844466903997535723542),(92,619037123143232533483985461388),(93,75565759774648868162166931),(94,6899906534668695027826),(95,1769687),(96,6937138747480824195424324179132471),(97,1581110),(98,114859537981668596111482906),(99,15168364583),(100,12885696545),(103,66497856869814173953056908),(104,138553095626845),(106,869293695404581009),(107,954879131560116373),(108,1013430326641533073),(110,2547993),(111,136901480063090),(115,1121523863517569138),(117,1013431426891251745),(120,539799892283066771200918421526),(121,16711868620),(122,539798078894022058797917536278),(123,12986944724889504055321),(124,1098993770350174322),(125,3189387694596430508562082309010629110825926671),(126,2040023),(127,9335052420825128337562),(128,792375327445592968764011765785),(130,9335052420824926757018),(133,43525572667139553927364633),(134,10589295891702788390938),(135,1121511768487010418),(136,14698602610),(137,139103322177744),(138,29319808829423729850597401),(139,123709487816849),(140,309519770017737215563647942678),(141,36573843362474465589395478),(142,1139516821147631731),(143,1288061931168702478),(144,230281935322067132098109628426),(145,1139548158101463197),(146,1139547609688113266),(148,117657945710681),(150,1121523862846480534),(151,4612122917624927969297),(154,2066283061724913549334),(155,15101255822),(157,12953026680),(161,9150454350406313246865),(162,106115422724241),(164,3579078226250094272541),(168,15101255840),(169,9335178537555935469683),(170,986394433817034909),(171,8265105218154795892800),(172,544759510679549847462585925770),(175,66498041368780108440174737),(178,11806461178465904492561),(179,2398346976348357214230),(180,1288149352678817824),(181,76473782453554135669293171),(182,4523440386501836109656362402119705),(183,15100936352),(184,9664471073),(188,2213875024315052933142),(189,123155772473377),(190,14899789839),(194,3394610777814538043406),(196,10470228001),(197,10470162465),(198,76169189644257961712705568),(199,15032655901),(205,105563317993505),(206,105563586494497),(207,15100747921),(208,1826969),(209,4612122915974116999197),(210,123709823385745),(212,36574027775855512670076972),(213,1396214294534086678),(215,123709957578905),(219,869298093518168209),(223,14899699826),(224,1121520017105748125),(225,1139531664957284466),(226,222104838832168),(232,265742618007527463),(234,12550856839),(236,846825948315760485068392259672),(240,1139544860908806301),(241,53174921293816300060066955865673089034),(242,123709488111773),(243,436899197539819542),(245,136905037201590),(247,12987070831177367224352),(248,16711688373),(249,309521584070576447957808676896),(250,16711811248),(251,1121520017172856989),(253,1288082823701569558),(254,124259244081334),(256,123155772538913),(257,136904768463029),(259,1121499123901980838),(261,117277610963797497126060049),(262,869297544030847121),(263,1139531116342476954),(264,1116998272919207993),(265,10469777441),(269,1950178497902280736),(271,837753097467387927),(272,1139547609687761010),(273,123709957947534),(275,990912328974811250),(276,34759975017706603835293718),(279,94912114086816708076716054),(284,1139547609620652146),(288,1013431426153185422),(289,12618117929805699014681),(299,11585073224685896048666),(307,157239826710550),(308,238053931352086),(309,16980361330),(310,4611951758295341178902),(311,123709823656089),(312,120410953375858),(313,100617327632498),(316,194073466241046),(317,1139527816330846322),(320,14020088496554242416693),(321,36573585103541737588391974),(322,136343804387383),(324,1116992773347090489),(326,1139531116476686490),(327,9664208929),(328,127558516916401),(330,1139547059865100403),(331,16711606407),(332,119861197537456),(334,11437499272096421175334),(338,9150548914452743004175),(344,8043645190834743615543),(348,12987642788330043277344),(360,119861197414545),(362,85772108693537),(363,990912328974688403),(370,34759975013195857113907229),(372,1017935574865420430),(378,1013430327245988043),(382,1013428124397019281),(384,5071189251595002462039626947493910),(385,10200997911),(386,136349642858551),(387,121510666363088),(388,16846119026),(390,8080646800016024371314),(391,136905640812658),(392,138551418585265),(394,11806853013625329090592),(400,1126034061355532402),(405,9187491964187100848161),(406,3394610782212584636438),(407,15033958433),(410,138548934844507),(411,12886179873),(413,136902151053472),(418,122059750563975),(428,8302034751047320739985),(429,1117027411990839411),(430,2066283055127843782678),(437,9150449853955188408377),(438,138005152817266),(440,134705409843314),(443,869293695672983697),(444,13288915059),(446,16980598898),(447,96723215973969593341706272),(453,1135044010127720563),(455,122059280728199),(458,120410819158130),(459,999920627942555846),(463,12765849529276074516567),(469,284752808613717738307371589654),(476,1121497474097586291),(479,342314804574240774),(481,309519768837001462063827255318),(484,10552375365460568571926),(488,120410953351373),(490,16712106168),(492,122059549622414),(495,139104932790441),(498,120410684416114),(500,136905641074802),(501,999913479774281867),(510,14905261979072161218600),(522,16980582616),(525,16711811245),(538,1139547610761887858),(539,309521584070549423609117614102),(544,16711950509),(547,113643639274792352479641625),(549,15237447501882203758617),(550,554652147266809534891753209882),(551,138554036060363),(553,34759827313132582266470429),(560,1121513967308898456),(561,344407298161287724538416036308078697906198),(576,27506272499037494252404765),(585,3357676757270472687630),(588,1445724207648178236),(593,136903762043084),(594,119311441690777),(595,1121520017173348512),(596,8191345281052122964082),(613,1139547609687883890),(620,9224385467181820387443),(627,1794162),(633,37480131907821365445066780),(638,4464548965583463874585),(639,15101288562),(641,9298280537012527595635),(643,36574286124867380379582496),(647,136904298569842),(652,1837521980254511180),(654,8356976741354039034996821630394400),(658,122605681131654),(665,5030592233854946970388580280746004),(668,35063091916325800731099158),(671,1013416029835419671),(674,36574249204354882725953561),(676,123709823836364),(677,284755528844462396549617623062),(690,7896075761092322623542),(700,10552541996447690915854),(717,1139548161054572717),(731,1135012671697158205),(732,7626493056676983223126425174900808),(733,96718677800160054364004384),(739,10201341985),(740,15033630753),(752,127558181658824),(763,36574286205931623916429337),(768,11807033205447031390240),(782,213856219643910),(784,216055242899462),(785,216057524879400),(786,27202970889757340920266758),(787,3394610782210772647958),(788,220457719136328),(789,222652312666118),(791,224853617901608),(792,3449143),(793,3514655),(796,119861197480086),(802,3449113),(803,3514649),(804,3547417),(805,1499200),(806,378344154973396998),(809,16711876792),(810,3383583),(815,3547423),(817,36270136028414079079350296),(819,3187015),(823,1826902),(832,3547447),(836,3416379),(838,9224385467731911786650),(839,13872496542762679066649),(841,436896997308579865),(846,3547457),(850,222656742391880),(862,3383639),(864,284755528881373903497283764246),(865,3514711),(867,3383643),(870,213858971246598),(877,3514721),(888,119861197537484),(890,3416435),(895,16711655597),(896,999918978003992774),(898,36574286124867380446691360),(919,10588723865274370228250),(923,139104933027954),(944,117659959230487),(992,1288079525166710806),(994,2398328957551801188366),(996,3449209),(1000,36574286124865180886564896),(1002,2892063),(1004,3088695),(1011,10551947485560669921312),(1012,122059749908495),(1015,1288079525166710798),(1021,19647258443765338347929626),(1026,1139513522008596634),(1035,29319845736440270149648410),(1036,2892057),(1038,4612208486017445404701),(1043,14430109898),(1050,139103321989273),(1052,3383607),(1054,2629943),(1058,3449175),(1060,3247018808627060539418),(1065,9150593984536427307062),(1067,3416445),(1071,213310893555784),(1075,842273747645841542),(1076,16980361435),(1077,2048225),(1078,3416411),(1079,27506309415048039130251290),(1085,999913479774273670),(1100,864792845160382608),(1103,1126002723596443802),(1104,1126002723126460554),(1111,136352327213111),(1113,68311614263863674535338006),(1114,1116976274834137143),(1115,1736913),(1119,12618469225971206258775),(1123,11585073225236054728730),(1130,15101296856),(1145,123709890977992),(1146,1139516820946133145),(1148,15101149382),(1149,106115020226720),(1163,1288077324331466777),(1165,3394610777814538125334),(1169,3209985700644520198158),(1171,138554036166864),(1173,29319698144468883111936022),(1175,123709622419609),(1176,13959503921),(1180,3579064711049474424854),(1181,3579064711049474424846),(1182,1288061931168702486),(1187,14430126230),(1189,999913479774462096),(1190,3247018815222586720270),(1191,15168102569),(1196,1013416031648391321),(1198,1288077325875019802),(1200,12987052816778924843040),(1204,136904365760681),(1205,15168102535),(1211,1396163716999209010),(1219,16712040656),(1224,71334297747781722267123744),(1230,138555177017552),(1232,16980582593),(1236,1013431976445870237),(1240,136903694753945),(1246,106115422855328),(1253,13873572905823675023432),(1257,15168250054),(1264,16913137865),(1281,16711958729),(1282,136903761952921),(1286,11806479192865622065184),(1287,1139547610493149365),(1293,1179663),(1297,75260244393928839265738784),(1298,16913211593),(1300,10551947470167238508569),(1301,9224439512026951860429),(1306,1139548161054310573),(1308,15571108055),(1311,1139547611365736648),(1313,1126034609567867034),(1316,14020088512500852293692),(1320,1288077325875019790),(1328,138555176943820),(1334,12987052816778589241376),(1337,14429675667),(1341,136905573720233),(1343,12618090910408166268950),(1346,122060422193353),(1347,309521584070535900715876286496),(1348,34759975017706602023297038),(1349,27808651550416138681237526),(1352,16980361403),(1353,2066283061724913541134),(1355,12953485489),(1360,139103322202328),(1366,1013428126947156118),(1370,14020088505352482938909),(1371,224854087524358),(1374,213309618290737),(1377,123709890822301),(1378,222105711312945),(1382,136904097620166),(1386,106114214731921),(1402,15168364710),(1408,15571017894),(1414,1859699),(1415,1540279456911474743),(1425,9150593986187641815192),(1442,16913277129),(1452,123155503587415),(1453,123159664853081),(1458,1121502422637977753),(1461,1013431426891849943),(1466,4503209975216312363331333216944154),(1467,1396163716999208998),(1468,120410483507342),(1471,138554036060301),(1496,842274297670369430),(1500,11437499272096421175318),(1503,136904365752488),(1504,10469466139),(1511,86742641432381656462999574),(1521,1824026575072108616),(1522,1837537373954220104),(1533,15570837649),(1535,139104933028049),(1537,1013431976714281105),(1539,15571099824),(1549,100063678832697),(1551,13651113095329869389874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526567 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x58e0c481170b91 0x58c16a81e5006d 0xbf40f2818a806f 0xda0b1c187006e) (w 0x58c0c740378086 0x10c01b87548087 0xcbc01bc16300c2 0x18601b87848087)) (q (w 0xa3c01b8117066d 0x45e0ef8662806f 0xde03080370085 0x3241a7834b06ed) (w 0x61c127836e8087 0x352030c0c90086 0x10c0db806105c2 0x84c0b885c70192))) (q (q (w 0x122c4d887ac8087 0x121405f879100c3 0x2c3400081fc8193 0x73206ac0bf093a) (w 0x43b380150386 0x58e184861a802b 0x8400a812f0f5d 0x1214252872d080a)) (q (w 0x27c3cd80bf05a2 0x1ddc06a811101aa 0x27e06a8529037e 0x197c4ae812b0071) (w 0x4c3d781ef0dbe 0x79c3aa81ad0086 0x27c3c880ef0f36 0x272a01cc0010ece)))) (q (q (q (w 0x132c30987ad0b56 0x1a941be83530dce 0x112426e80d109c2 0x1b541ce84710a5a) (w 0x24e442487c9108a 0x1f9c0a086590caa 0x79c3aa80390eee 0x27c3c880ef0086)) (q (w 0xe63cd80010ece 0x1e4401c848500c1 0x2d943aa4039813e 0x189c24581330f5a) (w 0x10c00980d10d82 0x109c000876701de 0x27c3c8879b0072 0xacc47a875480c3))) (q (q (w 0xcb401980d109ca 0x1843bb825b0282 0x10c3cd8039084e 0x1d9c04f879101de) (w 0x18c411740398002 0x257432b86590d12 0x27c3c880ef0086 0x43b3877704b6)) (q (w 0x34c4d0835a80c3 0xd4c03881750c26 0x4ac0988755035a 0xe42f6877700c2) (w 0x2584192811680c3 0x1b5446382570546 0x196432a86890c62 0x4c40fd84530cae))))) (q (q (q (q (w 0x18426e85050eaa 0x3bc081835f0086 0x96c01c809f0f22 0x18600087670eee) (w 0xa8c4b08323022d 0x18c436a88c7018a 0x196432a868910ae 0x3bc4ae80330cae)) (q (w 0x6c31440d584b6 0xb343318685064e 0x6c13f82808037 0x77c24384890037) (w 0x2ee415189610a5a 0x195442b86310daa 0x44612d86570cb2 0x10942d884870a71))) (q (q (w 0x4be11982a2822f 0x14b436f81718d02 0x1e4407780430912 0x5ce0008767013e) (w 0x2efa0b8c1710e31 0x2c343d6801b03ba 0x444528817102e6 0x1ebc08b835f0206)) (q (w 0x3bc3bb825b00c2 0x43b3809f0f22 0x5c315401b8086 0xc9c34081c50546) (w 0xafc15b8a490dbe 0x29440b8801b12c2 0x35409c813d0222 0x1843d7835f0206)))) (q (q (q (w 0x1e44077877704b6 0x10c0008767013e 0x258403587ac8037 0x6c4bb867f0db6) (w 0x96c0308b0d0086 0x1e4400087670eee 0x20c55b401b813e 0x35604f87910a32)) (q (w 0x40e298839d0241 0x13c07783ab161e 0x1b6c36180331246 0x44612d89770cfe) (w 0x10c491803301aa 0x43b3877704b6 0x6c276809f0f22 0x2572019c0610f5e))) (q (q (w 0x43b3804301aa 0x4ba06ac09f0f22 0x96c06a86590c62 0x43b380ef0eee) (w 0x6c276809f0f22 0x2de206ac0610f5e 0x11cc298838707f6 0x196432a88450daa)) (q (w 0x4ba08bc0790086 0x40c23941218cfe 0x48436186db161e 0x35408b895d027a) (w 0x27c3c880ef0086 0x1d9c3bb825b0072 0x1ebc00d84ed0002 0xe7429840d580c2)))))) (q (q (q (q (q (w 0x13b45f2851908e6 0x40e987668207 0xc9c191862e8243 0x40c0908ab7118e) (w 0x211436a82a303be 0x196432a86890c62 0xcc06a8a510cae 0x96c03087af0036)) (q (w 0x1e4407780430eee 0x6e0008767013e 0x6e00d808b0071 0x5dc10c80570409) (w 0xc2419e814d0626 0xe240514033835a 0x2f9442f8ab70cce 0x2c1c2800d0736))) (q (q (w 0x135c21083c5005e 0x34c066800709aa 0x1e44021852b02ea 0xc240008767013e) (w 0x1ddc0d684e909da 0x137427887550066 0x257202bc0390036 0x121455b894d022e)) (q (w 0xfc1cd812717ca 0xbc0058385001a 0x10841ca8027078a 0x1c25484d509ae) (w 0x1e4407780430a56 0x13c43aa84dd0612 0xd3c1a581cd05ce 0x27c000876700ae)))) (q (q (q (w 0x1d540198777035a 0xe400d84dd09e2 0x21241ce864c804f 0x2c00680c91272) (w 0x9c095814b028e 0x13c427684e90eaa 0x27c3c880ef0086 0x3601c80010ece)) (q (w 0x9e1fd80210029 0x1e4407780431272 0x6c0008767013e 0xbe00687af09ba) (w 0x4141b8802b071d 0x14005802f0256 0x1c2548301070a 0x1d9c07780430a56))) (q (q (w 0xc2430986150002 0x1eb4245827b0072 0x1ebc00d83530996 0x27c3c884dd001a) (w 0x1d54098802e800f 0x1ebc0098777000e 0x1eb2003c09f001a 0x1c242848b024a)) (q (w 0x1e4426e800d0f5e 0xd2003c01b013e 0x1abc35c842b06f6 0x6405786210006) (w 0x25742388473009e 0x1b5432f86bd14a2 0x3bc021852d0dbe 0x43b3809f0f22))))) (q (q (q (q (w 0x1c01c801b097a 0x6ac19040038192 0x141c36f85ab0d02 0xf7421a40078a5a) (w 0xfec1e8882701a2 0x1b54296853109ba 0x2c3407081830caa 0x126c1ec81fd00f2)) (q (w 0x2fc1c980f3090a 0x1d0c00087670086 0x86a006c5290006 0x24ac36f8387159a) (w 0x6fc0fa83fb01ee 0x1564586831117f6 0x10c4d0806b03e2 0x1e44072852b16b6))) (q (q (w 0x1d9c0018743001a 0x2fec13c40198002 0x1e6c09d855903de 0x2d6c07280190a4e) (w 0x10c295800d0f22 0xc3a180010ece 0x96c050400d8bae 0x38400781150282)) (q (w 0x43b382c10086 0x1d0c00687ad092e 0x17ec27940198006 0x14b422883a1079e) (w 0x1f2436a868f0bbe 0x74432c865502f2 0x24e409a835d02fe 0x6e07084970582)))) (q (q (q (w 0x197c0e6814304cd 0x10c347870b00ee 0x1d9c070800d0f5a 0xae00187430002) (w 0x18f406582330a65 0x10c29580830d9a 0x38400687ad0582 0xc3a180010ece)) (q (w 0x44037402f8272 0x42415085310a5a 0x195432286310daa 0x4624b82c10cb2) (w 0xac2da85b3005d 0x440c187550f5e 0x1eb400c801b027a 0x43b380e1001a))) (q (q (w 0xae02180030e86 0x141407f80d702bd 0x149c0158353020a 0x4ac09e801104ce) (w 0x343d680430036 0x38400c879b0eaa 0xc3a180010ece 0x18cc05286248023)) (q (w 0x19fc02780830c8e 0x94c046829f1526 0x384008877702aa 0x43b382c10086) (w 0x1d0c00687ad092e 0x643cd87550006 0x6637385568023 0xae0f4801b8d4a))))))) (q (q (q (q (q (q (w 0x177c1d183cf08a2 0x424298852d0d1e 0xb0432186d50e06 0x2ee4273402f892e) (w 0xb04021802f1072 0xc3a1800d0f5a 0x28a2017c0010ece 0xc3a180430caa)) (q (w 0xbc3cd80010ece 0xf3c26f802a8067 0x14c429685df074e 0x190c36a87030212) (w 0x10c017879b0066 0x125c00087670582 0xc3a1800d0f5a 0xb04007879a8057))) (q (q (w 0x343d680010ece 0x812017c0030e86 0x17d40a68313000a 0x72c0158777005e) (w 0x3843aa80110696 0xc3a180010ece 0x251c31c8b228023 0x36c006852b011e)) (q (w 0xc3a180e50f22 0x12ea015c0010ece 0x251c4348457144a 0x14ac0158529011e) (w 0x3943c880db001a 0xc3a180010ece 0x14c440c81088057 0x6e00d83a1074e)))) (q (q (q (w 0x177c385802904d1 0x166c0e681dd0036 0xac24b82c10b56 0xc3a1800d0f5a) (w 0x13ac02180010ece 0x13943cd830909de 0x13c43d784dd0386 0x9c3e8401b8022)) (q (w 0x137427887af0036 0x1eb400884970582 0x1d9c0018743001a 0x90a00dc0430002) (w 0x2c042a88791070e 0xa842ef81cf0aaa 0x1b6434086bd0f92 0x6c29686df0daa))) (q (q (w 0x1eb401584970582 0x1d9c0018743001a 0x1e4200dc0430002 0x1a0405882a1018e) (w 0x14b438286df0daa 0x1eb401584970582 0x1d9c0018743001a 0x6c58680430002)) (q (w 0x5740b088c6804f 0x19ec3238689020e 0x472017cbb90cfe 0x1ddc00982d702d6) (w 0x1e6c3d785ed005e 0x9c26e84e509e2 0x125c008802b0036 0x1d0c00687ad0582))))) (q (q (q (q (w 0x10c00087670006 0x177c1fd89308007 0x1a5438185310c02 0x2ee433f88390db6) (w 0xc02185d70536 0x6e12d82a28023 0x179a013cb590cdd 0xae30c889f1486)) (q (w 0x307a013c523004d 0x20140f082530b56 0x4ac26e80990eb2 0x1bd436080b700d2) (w 0x1afc071865f122e 0x1e9c3cf81d90d8a 0x9c33780010a52 0x1b0426e8462805f))) (q (q (w 0x78a019c619084e 0xd634e865f0c92 0x3dc49c86df027a 0xce019879a8073) (w 0x15e325803f858e 0x10dc35e83fb0a39 0xb1c0138a7f0a96 0x1a618f8a8680c3)) (q (w 0xb1c03087730f42 0x15c3c2806f804e 0xbc0718001004e 0x9c01f40578cde) (w 0xbc33780010f0a 0x15e407d8916807f 0x68c385865f0c92 0xb1c03087a1088e)))) (q (q (q (w 0x4643c54061804e 0x401f80610f02 0xbdc01780270cde 0xfe33780e300ae) (w 0x11c409f80350d89 0x109c0718545058e 0xbc01f87990f06 0x149c013866f0002)) (q (w 0x94c1088114805f 0x4ac3bd88050026 0x1d6404c895d0f82 0x1b140a486c10cbe) (w 0x1e7c3b581d901ca 0x14a40178791004e 0x14a40198790806b 0x1bc17b80608067))) (q (q (w 0x1e4401382890066 0x1d72019c5290ec2 0x1b040a084e30aca 0xb0410887630a8a) (w 0x3d201fc7610f22 0x151425f8141001e 0x15e21386c1016e 0x1b407b83cf0221)) (q (w 0x1dcc5dc867f0db6 0x3a02bc0570ec6 0x1863c0875f016e 0x2dc21b800f0ed9) (w 0x257407d8a5080db 0x197c32484f100df 0x111c2d6870b0e0a 0x4c03687630f42)))))) (q (q (q (q (q (w 0xfc02b82f700c2 0x1e4401387610066 0xce01a8529005e 0x190c32f81e302ad) (w 0x2c436287750d2a 0x3040268141027e 0x15142fb87610582 0x1e643d38765084e)) (q (w 0xbc3c880270066 0x1e8a017c5270a52 0xbe0178033832a 0xe201ac34900bd) (w 0x38c16387c1014e 0x14a43c880270eee 0xe63d6864b0f36 0x205c2d5842101f1))) (q (q (w 0xfe27281330e0a 0x1e5c18b84e309f9 0xfc3a7803500be 0x43bf878d058e) (w 0xd4163816c806b 0xe43c2852903aa 0x9c01787ad0002 0x1e8a01ac7a30a4e)) (q (w 0xd601a864b034e 0x1d74028815b001d 0x1b54210844a8073 0x1e30c852d000e) (w 0x138435280190b71 0x11c429681ef0846 0x1f2442286d5073a 0x196432a86931272)))) (q (q (q (w 0x1d8c3ae87c10282 0x28201fc2c10592 0xfc3b380390282 0x1eb43cd85290f22) (w 0xd401780270ec2 0xd43b340398a52 0xbdc272800e807f 0x1e6c2948791000e)) (q (w 0x9c3b087ad007e 0xa2401c8529005e 0x4c3d7400f806a 0xb0400384e30f0a) (w 0x9c3b380e50f5a 0x14a401a8791005e 0x1e8c3cd800f0072 0x148c3d180430a4e))) (q (q (w 0x3e27180a8800f 0x18c4422805b08e1 0x1c3a140138f92 0xd9418b8a34800f) (w 0x1e8a017c6190d3a 0xacc01786df0a5a 0x1cdc11084dd003a 0x7600380270a52)) (q (w 0x106c1ea83e9116d 0x14a430c8048805f 0x1e6c1148776806b 0x14a43c880e3004e) (w 0x137411087ae8073 0x1c01381ef0a5a 0x1e6c07187c10faa 0xd40e687770f46))))) (q (q (q (q (w 0x14a43c880070076 0x78a01ac0390a46 0x192415d8917027e 0x1d743b7869d0cbe) (w 0x38c53f82290d8a 0x18cc34a81e28073 0x19fc41c813d0c8e 0xaec12d8bb9026a)) (q (w 0xe43c087630ee6 0xaec14f403981c6 0x108419082530ece 0x1864318884508e2) (w 0xfe003830f004e 0x1e4407187c10eed 0x3740f140498a52 0x1d8c3b982b10202))) (q (q (w 0x38c0c18917009e 0xfc34c86590092 0xd401c80e30f0a 0xfe01385290f22) (w 0x1e143d1801d0571 0x1e6c3e086550daa 0xec0e68777004e 0xe401f80e3000e)) (q (w 0x9c2948791006a 0x2ec292401d8a46 0x186416982631762 0x15400382970a52) (w 0xfbc0234035800e 0x1c01a841b0ab2 0x2c345df4035803a 0xfe01a80070392)))) (q (q (q (w 0x734014810b01e1 0x1d843c88027007e 0x1f2014c529006a 0x1c37f83b9042a) (w 0xa40e581c705de 0x1792014c035003a 0xac44f8457004a 0x1b1432f89170256)) (q (w 0xc3c087842108e2 0x1e4400380270c32 0x79a012c5290ec2 0x1e8c3cd875501c6) (w 0x9c14b80bd0f22 0x9e00385290076 0x940e682ef005d 0xa401d801d004e))) (q (q (w 0xcc2938523000e 0x34003401d8a46 0x1e8a003c7a3003a 0x148c003400d801a) (w 0x1f6414e40078e86 0x6a00ec5550bbe 0x122c007401b81de 0x960778228801f)) (q (w 0x9ac003c1a1000d 0x1cc04a8158804f 0xa6418382e907d6 0x1c20983930de2) (w 0xa6404a894a8053 0x103c09b8af50726 0xa443d402b800e 0x24ec39783fb062e)))))))) (q (q (q (q (q (q (q (w 0x12141c981410fde 0x5f2014c007017e 0xa4086402f800e 0x1e8c3c2802f0fde) (w 0xa60a0896b0726 0xfec42288bf07e1 0x124c49d8659077a 0x1c21381410fde)) (q (w 0xefc1c3886e8067 0x13840198081005e 0x8a440b80e901da 0x109c3d187ad0916) (w 0x1ddc0a080290f22 0x4340b44029961a 0x15143a1819f035e 0x1ddc3d687910282))) (q (q (w 0xa40118b0d0056 0x6bc1e44029800e 0x101425287388057 0x1214459829901c2) (w 0x1dec05f8393010e 0xfec18a40358eba 0x4c02c811b0d32 0x3bc3bd8775003e)) (q (w 0xac39c401f8f22 0x121400980390cb2 0x3bc00f840f0226 0xdac01a8791084e) (w 0xa43b7877b0eba 0x27200fc007161a 0x2c34015ca390aba 0x96c15e844c806b)))) (q (q (q (w 0xfda01cc8530916 0xff201dc00716ea 0x18ac10581650636 0x1b7c03d869d0c3a) (w 0xfec2098a6d0e42 0x3b401980790076 0x94114876501d2 0xce21381410072)) (q (w 0x1d7c3c1848b0049 0x1d9a019c7ad0066 0x103c0898485004a 0x7c01a87910066) (w 0x25c3c2401f8052 0x7c014c777004b 0xce0038396803f 0x7e014801f004d))) (q (q (w 0x23541ee84851321 0x103c01988f90e02 0x7c3cd4029800e 0x12140e7801c803f) (w 0x7605f8af51472 0x1c209819f0089 0x61c01b805d065e 0xf0a00fc007003e)) (q (w 0x3bc009403381de 0xe6095868c8027 0x1d2405a80330eb5 0xee00388688067) (w 0x25ac00280ad0015 0x1d9c15e801c807f 0x17641cd8556803b 0x7342d586e50246))))) (q (q (q (q (w 0x54c30986230eaa 0x11e18b831b063a 0x11141c2828d13a5 0x12f43aa84f3028e) (w 0x8c43fd40498bf2 0xd9c34a8655023e 0x1a94562804d8262 0x25ac005804909d6)) (q (w 0x8b4026404f800a 0x51c39781810eaa 0xe14219820f0256 0xf3c023804f0736) (w 0x1c2c4b08a6d09ba 0x2c245894f0dbe 0x17b40028b0d12d6 0x3b43664047852a))) (q (q (w 0x2af411681810306 0x2e403a8070809f 0x1d540e681470a0a 0xd9c18b831d02a6) (w 0x11c34e865f009e 0x2c4a785ed052a 0x1c0028b0d12d6 0xe845f18018808f)) (q (w 0x1b7c3858a6d0bb2 0x13c50640198916 0x7cc00c869d0cbe 0x11c3d7831f0b5a) (w 0xb1416382c30e86 0x2c3401f87910916 0x8dc18e804c8033 0x15541d085850092)))) (q (q (q (w 0x29b42ef83fb079e 0x122c36f870b12c2 0xda418c804e808f 0x11c34e865f06ca) (w 0x1a400587af052a 0x1ddc4b580050032 0x2c3401f87910916 0x22ca00cc7a30f5a)) (q (w 0x2fc1c984a5043e 0x6460d404787a2 0x42024c01f0f5a 0x1e8c3b3848b01de) (w 0x1ddc00e87910092 0x2c343d6801f0032 0x7a008c785065e 0x46003801102c6))) (q (q (w 0x24e400583fb0689 0x2fc242812b14e6 0xc3200cc00701b6 0x7627a84f716d6) (w 0x21aa024c0d90ea9 0x13600f80110bda 0xf0425c80890445 0x13e00380050706)) (q (w 0x1eb43d782c700d1 0x13c49787430eee 0xb4586803f12d6 0x23cc46a8485081e) (w 0x4400f804d168a 0x1044396402d8f0a 0xf427d81970a7a 0xb43c28007030e)))))) (q (q (q (q (q (w 0x7c273801f0022 0xeac3f48922805b 0x844181877704b6 0x1d9c242892f0f22) (w 0x103c14a8aa10a92 0xb4008801f09f2 0xbd4113403d800e 0x1c01e826a809b)) (q (w 0x1ce4324806e807b 0x3bc0d7870b0cb2 0x16dc19885dd0026 0x11c54385ad0f22) (w 0x12f43bd836b0efa 0x1d9c242840f161a 0xf45a288f311aa 0x1c0168011003e))) (q (q (w 0xa7c41e83648027 0x2122023c2110606 0xfc401983870262 0x24bc25083c10f22) (w 0x121420785b7008e 0x23543b3801304b6 0x7c01e8b4511e6 0xce003802d0022)) (q (w 0xf0c41c851d0f69 0x6bc1088303053e 0x1d9c009825b0066 0x2d1447988d5090a) (w 0xf4008801f081e 0x1d9a009c007005a 0x74026402d805a 0x2f043bb401d817e)))) (q (q (q (w 0xe22019c5b702ce 0x2c3c23a86b1091e 0x1a3400b8421156e 0x20e435e812b16ee) (w 0xc7c34a816700ce 0x1ddc3d687af0b76 0x3bc142803309f6 0xc24016801d0f22)) (q (w 0x4400f803d0026 0x6940cd40138f0a 0x5e0038187035e 0x44009833709f6) (w 0x1c6014011803e 0x7e24c83648027 0x172016c007035d 0x186a019c007033e))) (q (q (w 0x73201ec00706da 0x37c39b823914f6 0x14ec1ac88f2808f 0x1e8a026c007037a) (w 0x6ec152404f8006 0x136242804d00a6 0x117c29680650081 0x1400c800909ba)) (q (w 0x251c06d80bf090a 0xc12004c00704e2 0xde41c688f304de 0x1964318801b039e) (w 0x30c12d8a511246 0x6600187a30f22 0x24f450d840f0091 0x1063d180c301de))))) (q (q (q (q (w 0x11cc0e7838706f1 0x196431888450036 0x1e4406180ef0082 0x6402680190006) (w 0x1e8a00cc0030f46 0x1ddc00c800309fe 0x6e00080350033 0x6c00e80090f45)) (q (w 0x67c0c640098032 0x2343a18835035e 0x1eb43cd825b0282 0x1c00087a30eee) (w 0x6600180090186 0x103c0d781b50089 0xf340d4401b800e 0x246c0628255179e))) (q (q (w 0xcd41368329156a 0x215c34481410f5e 0x5200ec7550cae 0x56207802100c6) (w 0x6c077801d0fcd 0x1e6c3d687770f22 0x14fc1de8184803b 0x544413802f066a)) (q (w 0x5400e839303ca 0x1e8c3bb879b081e 0x2400180190ece 0x2c3403540038002) (w 0x2600189a10002 0x3403b850f0399 0x242ac80e71342 0x10c3d140038006)))) (q (q (q (w 0x5ba006c0030013 0x2b0c0c54015849e 0x5bc29e89e1049e 0x1c0c3840f0046) (w 0x6a001c00d0006 0x1c0da81f703ca 0xb8c1018372801b 0xcec2ac8093039a)) (q (w 0x7600385368033 0x14f2010c00707ed 0x1c2694023800e 0x10600383f4806b) (w 0x2a42021c007037d 0x1c5154049800e 0x1460038a84809b 0xfe2022c0070089))) (q (q (w 0x1c2534053800e 0x15e003822280ab 0x17202cc0071351 0x28fc2f34007800e) (w 0x904011405b8abe 0x5a02fc41100bb 0xcdc030c1870382 0xe1c1de805280c7)) (q (w 0x60c23a84c100f2 0x1b5432f86bd0d8e 0x16c2f440538dbe 0x138c511405b940a) (w 0x19e001878480cb 0x1182008c0030021 0xf7c0f6805b0946 0x7ac5df82910ade))))))) (q (q (q (q (q (q (w 0xa6c58685590a9e 0xd202dc0270022 0xd645b843307da 0x19458684e70f35) (w 0x1ac3c287770f5e 0xa6c00187a30012 0x7a032c01100b6 0xf5418f82bb0b56)) (q (w 0x1ebc3c287770e86 0x15c25880951132 0x113c00e8569030e 0x301c4c3899d0046) (w 0x16c0018441081e 0x1d9c03280110ab2 0x7e207805c803b 0xe4c3a182c70051))) (q (q (w 0x16e001832e8053 0x185a02ec0610655 0x15c420d86ff17fe 0x17845868969039a) (w 0x1054507803b00a2 0x80c067403b8ab2 0xd420d8b7f039a 0x288c2788755028e)) (q (w 0x1ddc3d187850f5e 0x280c2a6800b0716 0xa5c0028b0d12d2 0x4400e803b0ab2) (w 0x943cd40358006 0xec01a80258eee 0xd600e80110006 0x298445b804d130d)))) (q (q (q (w 0x9cc1f2832107d2 0x140058309008e 0x9c0124047852e 0xd400e80470006) (w 0x113c02040258022 0x15404a8250804f 0x249c586804b00ae 0x11040fa803b089e)) (q (w 0x4400e80030ab2 0x29ea01ac025081e 0x37c0e6894f007a 0x4400e80350882) (w 0x9602d801d804a 0x74012805d00cd 0x124001c0110006 0x7604580028023))) (q (q (w 0xa012c3390005 0x17d40014035829e 0xf602180028077 0xa021c9bd0005) (w 0x22840014047841a 0x12e10380028093 0xa026c1450005 0x2ac001405183aa)) (q (w 0xe433800280ab 0x2562005c0350015 0x14d40224025804a 0x61c00b8059005a) (w 0x6f402f4017806e 0x103c209809a806b 0x11c0e6404587f6 0x8ac31882a0808f))))) (q (q (q (q (w 0x1660c187c50cb2 0x8b4150883d06fd 0x1ed202dc8b50466 0x1763c587a90506) (w 0x1e043c1800f0f11 0x1e64141879e80bf 0xef41c38a8a80c3 0x14c02280410042)) (q (w 0x242020c07f00f2 0x109c0208099057a 0x3bc02e805f00c2 0x12040d9874c8083) (w 0x1163c08725084e 0x14e3c288af00b1 0x1e8c3c288af0165 0x3bc0298233045a))) (q (q (w 0x2c34035802b0f22 0x115c01c884880b3 0xe141c388d5090a 0x2d1426c802111e6) (w 0x1e401d8059081e 0xac3c880ef00a6 0x102010cb0d00d6 0xe63c88233045a)) (q (w 0x11402d81b91435 0xe402b801f077a 0x14c03c807f0042 0x1e44077801100d6) (w 0x1e6a00fcb0d0056 0x195c43687af073e 0xb94394402194a2 0x15c01a871f077a)))) (q (q (q (w 0x34010807900fe 0x1e4400f801d009e 0x1d9c0088b0d0056 0xb740eb804a801b) (w 0x862098026803f 0x1d0c2208b5b1511 0x7c16982df039a 0x4b200fc0fd0f22)) (q (w 0x194c2818485010a 0x1e442138559003e 0x8450d401f81fa 0x743cd801f00f2) (w 0x7600680110ab2 0xec00280030091 0xa2001c0050016 0x7bc06d87a3155a))) (q (q (w 0x1c2432f86db0306 0xbc24285d90e16 0x2fc2d6879b0aaa 0x1ebc01f8a390726) (w 0x4458687ad0f0a 0x1600e800d0002 0x1d0c09480130215 0x1d545a2802d1586)) (q (w 0x109c007881d0f46 0x1ebc2d680030f36 0x1eb43c287910022 0x400e800500a2) (w 0x11c0bd4001801a 0x93c56a88fb030e 0xe0c3817b0402 0x13402a8031152d)))))) (q (q (w 0x732001c1870006 0x240004005804a 0x67427d80168013 0x2401980630046) (w 0x40c380070826 0x1600282d4800f 0x61c01b80190035 0x8c12580eb000a)) (q (w 0xc0b7840f002a 0x40c380070086 0x7a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h55 h59 h61 h79 h87 h95 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u23 := (R (R (R Z4029 u53 53) u87 87) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u56 := (R u63 (R u55 (R u23 Z2815 23) 55) 63)
  have u51 := (R u63 (R u55 (R u23 Z2824 23) 55) 63)
  have u39 := (R u63 (R u55 (R u23 Z2826 23) 55) 63)
  have u103 := (R (R (R Z4109 u39 39) u53 53) u117 117)
  have u115 := (R (R (R Z4153 u51 51) u53 53) u117 117)
  have u120 := (R (R (R Z4158 u53 53) u56 56) u117 117)
  have good : Claims4 f s2526567 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u23 Z1037 23),(R (R Z2034 u39 39) u56 56),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u23 (R u15 Z314 15) 23),(R u18 Z1303 18),(R Z2221 u123 123),Z3579⟩,⟨(R Z564 u79 79),(R (R Z1471 u31 31) u61 61),Z2363,Z3854⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1736 98),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4069⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1120 82),Z2064,Z3319⟩,⟨Z405,(R (R Z1366 u31 31) u59 59),Z2256,Z3632⟩,⟨Z613,Z1506,(R u127 Z2414 127),Z3901⟩,⟨Z792,(R u34 Z1811 34),Z2956,Z4132⟩⟩,⟨⟨Z184,Z1199,(R Z2115 u97 97),Z3420⟩,⟨(R u65 Z449 65),Z1404,(R (R Z2297 u47 47) u61 61),Z3719⟩,⟨(R u15 Z634 15),Z1532,(R Z2487 u128 128),Z3931⟩,⟨(R Z827 u79 79),(R u103 Z1880 103),Z2995,(R Z827 u79 79)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1260 u17 17),(R u98 Z2157 98),Z3488⟩,⟨(R u15 Z518 15),Z1432,Z2331,Z3765⟩,⟨Z690,Z1617,(R u115 Z2682 115),Z4039⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z3111,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1083 18),(R u103 Z2042 103),Z3221⟩,⟨(R (R Z347 u79 79) u87 87),(R u82 Z1316 82),Z2228,Z3591⟩,⟨Z590,Z1480,Z2368,Z3863⟩,⟨(R u15 Z778 15),(R (R (R Z1769 u33 33) u39 39) u51 51),Z2912,Z4077⟩⟩,⟨⟨(R u65 Z126 65),(R u23 Z1135 23),Z2080,Z3324⟩,⟨(R u1 Z417 1),(R Z1388 u95 95),Z2262,Z3639⟩,⟨Z617,Z1510,(R u127 (R u103 Z2425 103) 127),Z3908⟩,⟨Z797,(R u98 Z1826 98),(R Z2964 u123 123),Z4140⟩⟩,⟨⟨Z194,Z1225,(R u34 Z2122 34),Z3439⟩,⟨Z460,Z1414,Z2303,Z3735⟩,⟨Z652,Z1536,(R u115 Z2624 115),Z3944⟩,⟨(R u82 Z907 82),Z1905,Z3004,(R u82 Z907 82)⟩⟩,⟨⟨Z275,Z1267,(R u98 Z2163 98),Z3496⟩,⟨(R u15 Z525 15),Z1438,Z2341,Z3813⟩,⟨Z700,(R (R Z1631 u31 31) u64 64),Z2753,Z4047⟩,⟨(R u18 Z986 18),(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128),(R u18 Z986 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1094 18),(R u103 Z2046 103),(R Z3225 u128 128)⟩,⟨Z377,(R u82 Z1325 82),Z2233,Z3603⟩,⟨Z600,(R Z1496 u95 95),Z2374,Z3873⟩,⟨(R u15 Z782 15),(R u115 Z1780 115),(R (R Z2938 u59 59) u61 61),(R (R Z4119 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z130 65),(R u55 (R u23 Z1145 23) 55),Z2096,Z3333⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),Z2268,Z3651⟩,⟨(R u15 Z621 15),Z1516,(R (R Z2460 u47 47) u64 64),Z3916⟩,⟨Z817,(R u98 Z1836 98),Z2971,Z4165⟩⟩,⟨⟨(R u1 Z212 1),(R Z1229 u87 87),(R u34 Z2134 34),Z3456⟩,⟨Z497,Z1423,Z2323,Z3745⟩,⟨Z664,Z1541,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3951⟩,⟨(R u23 Z922 23),(R u34 Z1917 34),(R Z3015 u114 114),(R u23 Z922 23)⟩⟩,⟨⟨Z287,Z1274,(R (R Z2193 u47 47) u59 59),Z3553⟩,⟨Z541,Z1442,Z2345,Z3830⟩,⟨Z718,(R (R Z1654 u95 95) u128 128),(R u120 Z2794 120),Z4054⟩,⟨(R u82 Z1007 82),(R (R u103 Z2005 103) u119 119),(R u127 Z3162 127),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1108 82),(R u120 Z2054 120),(R u127 Z3255 127)⟩,⟨Z401,Z1337,Z2250,Z3616⟩,⟨Z609,Z1501,Z2378,Z3879⟩,⟨(R u15 Z786 15),(R u115 Z1792 115),Z2946,Z4124⟩⟩,⟨⟨Z159,(R u23 Z1184 23),Z2109,Z3375⟩,⟨(R u65 Z441 65),Z1399,Z2273,Z3703⟩,⟨(R u15 Z630 15),Z1527,Z2483,Z3924⟩,⟨Z821,(R u98 Z1840 98),(R Z2990 u50 50),Z821⟩⟩,⟨⟨(R u65 Z227 65),Z1247,(R u98 Z2148 98),Z3463⟩,⟨(R Z510 u66 66),Z1427,Z2327,Z3760⟩,⟨(R Z670 u79 79),Z1548,(R u120 (R u115 Z2678 115) 120),Z3959⟩,⟨(R u115 Z963 115),(R u98 Z1932 98),(R (R Z3092 u59 59) u64 64),(R u115 Z963 115)⟩⟩,⟨⟨Z300,Z1288,Z2205,Z3572⟩,⟨Z558,Z1453,Z2358,Z3840⟩,⟨Z722,(R u34 Z1719 34),(R u120 Z2897 120),Z4062⟩,⟨(R u82 Z1012 82),(R (R u103 Z2010 103) u119 119),Z3177,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1057,(R u103 Z2039 103),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u23 (R u15 Z317 15) 23),(R u18 Z1305 18),(R Z2222 u123 123),Z3582⟩,⟨Z565,(R (R Z1473 u31 31) u61 61),Z2364,Z3858⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1739 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4070⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1121 82),Z2065,Z3320⟩,⟨(R u1 Z408 1),(R (R Z1367 u31 31) u59 59),Z2257,Z3633⟩,⟨Z614,Z1507,(R u127 (R u103 Z2416 103) 127),Z3902⟩,⟨Z793,(R u34 Z1812 34),Z2957,(R (R Z4136 u53 53) u117 117)⟩⟩,⟨⟨Z185,Z1222,(R Z2116 u97 97),Z3432⟩,⟨(R u65 Z450 65),Z1407,(R (R Z2299 u47 47) u61 61),Z3722⟩,⟨Z643,Z1533,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R (R Z3935 u53 53) u117 117)⟩,⟨(R Z828 u79 79),(R u103 Z1882 103),Z2997,(R Z828 u79 79)⟩⟩,⟨⟨(R u65 Z239 65),Z1262,(R u98 Z2158 98),Z3489⟩,⟨(R u15 Z519 15),Z1433,Z2332,Z3774⟩,⟨Z694,(R (R Z1628 u31 31) u64 64),(R u120 Z2690 120),Z4040⟩,⟨(R u18 Z982 18),(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128),(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1087 18),(R u120 (R u103 Z2043 103) 120),Z3222⟩,⟨Z353,(R u82 Z1319 82),Z2229,Z3593⟩,⟨Z596,Z1482,Z2369,Z3864⟩,⟨(R u15 Z779 15),(R u103 Z1777 103),Z2922,Z4078⟩⟩,⟨⟨(R u65 Z127 65),(R u55 (R u23 Z1136 23) 55),(R Z2089 u33 33),Z3325⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),Z2265,Z3641⟩,⟨Z618,Z1513,Z2435,Z3909⟩,⟨Z814,(R u98 Z1827 98),Z2965,(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z195 1),(R u120 Z1226 120),(R u34 Z2125 34),Z3445⟩,⟨(R Z484 u2 2),Z1418,Z2306,Z3737⟩,⟨Z653,Z1538,(R u115 Z2630 115),Z3945⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z3007,(R u82 Z910 82)⟩⟩,⟨⟨Z276,Z1268,Z2170,Z3536⟩,⟨(R u15 Z529 15),Z1439,Z2342,Z3814⟩,⟨Z701,Z1643,Z2773,Z4048⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),(R u127 Z3151 127),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1095 18),(R u120 (R u103 Z2047 103) 120),(R Z3226 u128 128)⟩,⟨Z378,(R u82 Z1329 82),Z2235,Z3613⟩,⟨Z603,(R Z1497 u95 95),Z2375,Z3874⟩,⟨(R u15 Z783 15),(R u115 (R u103 Z1789 103) 115),Z2943,Z4121⟩⟩,⟨⟨Z139,(R u55 (R u23 Z1148 23) 55),Z2097,Z3337⟩,⟨(R u65 Z434 65),Z1394,Z2269,Z3661⟩,⟨(R u15 Z622 15),Z1519,Z2466,Z3917⟩,⟨Z818,(R u98 Z1837 98),Z2977,Z4166⟩⟩,⟨⟨(R u65 Z221 65),Z1235,(R u34 Z2135 34),Z3458⟩,⟨Z498,Z1424,Z2324,Z3756⟩,⟨(R Z666 u79 79),Z1542,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3952⟩,⟨(R u23 Z934 23),(R u34 Z1918 34),(R Z3016 u114 114),(R u23 Z934 23)⟩⟩,⟨⟨Z288,Z1277,(R (R Z2195 u47 47) u59 59),Z3559⟩,⟨Z546,Z1444,Z2354,Z3833⟩,⟨Z719,(R (R Z1655 u95 95) u128 128),(R u120 Z2795 120),Z4055⟩,⟨(R u82 Z1009 82),(R (R u103 Z2007 103) u119 119),(R u127 Z3163 127),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1109 82),Z2055,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z402,Z1341,Z2252,Z3618⟩,⟨Z610,Z1502,Z2379,Z3881⟩,⟨(R u15 Z787 15),Z1799,Z2947,(R (R Z4128 u53 53) u117 117)⟩⟩,⟨⟨(R Z165 u2 2),(R u23 Z1187 23),(R Z2111 u97 97),Z3395⟩,⟨(R u65 Z443 65),Z1400,Z2275,Z3706⟩,⟨(R u15 Z631 15),Z1528,(R Z2484 u128 128),Z3925⟩,⟨Z822,(R u98 Z1841 98),(R Z2991 u50 50),Z822⟩⟩,⟨⟨(R u65 Z231 65),Z1248,(R u98 Z2151 98),Z3464⟩,⟨Z512,Z1428,Z2328,Z3762⟩,⟨Z671,Z1551,(R u120 (R u115 Z2679 115) 120),Z3960⟩,⟨(R (R Z964 u81 81) u87 87),(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64),(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨(R u15 Z302 15),(R u18 Z1296 18),Z2211,Z3574⟩,⟨(R Z560 u79 79),Z1464,Z2359,Z3841⟩,⟨Z723,(R u34 Z1720 34),(R u120 Z2898 120),Z4063⟩,⟨Z1021,Z2011,Z3196,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1072 u81 81) u87 87) u117 117),(R u120 (R u103 Z2040 103) 120),Z3211⟩,⟨(R u103 Z330 103),(R u18 Z1306 18),Z2223,Z3585⟩,⟨Z587,Z1478,Z2365,Z3860⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R Z4074 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z118 65),(R u23 Z1130 23),Z2067,Z3321⟩,⟨(R u1 Z411 1),Z1375,Z2258,Z3635⟩,⟨Z615,Z1508,(R u127 Z2420 127),Z3903⟩,⟨Z794,(R u34 Z1814 34),(R Z2961 u123 123),Z4138⟩⟩,⟨⟨(R Z190 u66 66),(R u120 Z1223 120),Z2117,Z3434⟩,⟨(R u65 Z452 65),Z1412,(R (R Z2300 u47 47) u61 61),Z3724⟩,⟨Z650,Z1534,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3938⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u103 Z1893 103),Z2998,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z244,Z1264,(R u98 Z2160 98),Z3491⟩,⟨Z522,Z1436,Z2333,Z3794⟩,⟨Z695,(R (R Z1629 u31 31) u64 64),(R u120 Z2691 120),Z4041⟩,⟨(R u18 Z984 18),(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128),(R u18 Z984 18)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1089 18),(R u103 Z2044 103),Z3223⟩,⟨Z363,(R u82 Z1322 82),Z2230,Z3595⟩,⟨Z597,Z1490,Z2370,Z3866⟩,⟨(R u15 Z780 15),(R u115 (R u103 Z1778 103) 115),(R (R Z2934 u59 59) u61 61),Z4114⟩⟩,⟨⟨(R u65 Z128 65),(R u55 (R u23 Z1139 23) 55),Z2091,Z3327⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),Z2266,Z3642⟩,⟨(R u15 Z619 15),Z1514,(R (R Z2458 u47 47) u64 64),(R (R Z3913 u53 53) u117 117)⟩,⟨Z815,(R u98 Z1828 98),Z2966,(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z200 1),(R u120 Z1227 120),(R u34 Z2126 34),Z3449⟩,⟨Z486,Z1420,Z2309,Z3739⟩,⟨Z654,Z1539,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3946⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1911 34),Z3010,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z277,Z1271,Z2174,Z3540⟩,⟨(R u15 Z530 15),Z1440,Z2343,Z3816⟩,⟨Z704,Z1649,(R (R (R Z2776 u50 50) u53 53) u56 56),Z4049⟩,⟨(R u82 Z998 82),(R u103 Z1985 103),(R u127 Z3153 127),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1103 82),Z2052,(R Z3227 u128 128)⟩,⟨Z387,(R u82 Z1331 82),Z2240,Z3614⟩,⟨Z604,(R Z1499 u95 95),Z2376,Z3875⟩,⟨(R u15 Z784 15),(R u103 Z1790 103),Z2944,Z4122⟩⟩,⟨⟨Z146,(R (R u23 Z1150 23) u31 31),Z2102,Z3339⟩,⟨(R u65 Z437 65),Z1395,Z2270,Z3670⟩,⟨Z625,Z1520,Z2472,Z3918⟩,⟨Z819,(R u98 Z1838 98),Z2978,Z4167⟩⟩,⟨⟨(R u65 Z225 65),Z1236,(R u34 Z2137 34),Z3460⟩,⟨Z504,Z1425,Z2325,Z3758⟩,⟨(R Z667 u79 79),Z1545,Z2647,(R (R Z3956 u53 53) u117 117)⟩,⟨Z951,(R u34 Z1923 34),(R Z3017 u114 114),Z951⟩⟩,⟨⟨(R Z296 u66 66),(R Z1285 u81 81),(R (R Z2196 u47 47) u59 59),Z3560⟩,⟨Z548,Z1446,Z2356,Z3835⟩,⟨Z720,(R (R Z1656 u95 95) u128 128),Z2799,Z4056⟩,⟨(R u82 Z1010 82),(R (R u103 Z2008 103) u119 119),(R u127 Z3166 127),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1113 82),(R u120 Z2056 120),Z3317⟩,⟨Z403,(R (R Z1363 u31 31) u59 59),Z2253,Z3619⟩,⟨Z611,Z1503,Z2381,Z3895⟩,⟨Z789,(R u34 Z1800 34),Z2948,Z4130⟩⟩,⟨⟨Z172,(R u23 Z1190 23),(R Z2112 u97 97),Z3412⟩,⟨(R u65 Z446 65),Z1401,Z2276,Z3716⟩,⟨(R u15 Z632 15),Z1529,(R Z2485 u128 128),Z3929⟩,⟨Z823,Z1852,Z2992,Z823⟩⟩,⟨⟨(R u65 Z233 65),Z1251,(R u98 Z2152 98),Z3465⟩,⟨(R u15 Z513 15),Z1429,Z2329,Z3763⟩,⟨Z678,Z1552,(R u120 (R u115 Z2680 115) 120),Z4034⟩,⟨Z970,(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64),Z970⟩⟩,⟨⟨(R u15 Z305 15),(R u18 Z1297 18),(R Z2217 u123 123),Z3575⟩,⟨(R Z561 u79 79),(R (R Z1469 u31 31) u61 61),Z2361,Z3848⟩,⟨(R u15 Z735 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u120 Z2904 120),Z4064⟩,⟨Z1023,Z2026,(R (R Z3198 u61 61) u64 64),Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1076,(R u103 Z2041 103),Z3212⟩,⟨(R u103 Z333 103),(R u18 Z1308 18),Z2224,Z3589⟩,⟨Z588,Z1479,Z2367,Z3861⟩,⟨Z777,Z1746,(R (R u120 Z2911 120) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z125 65),(R u55 (R u23 Z1133 23) 55),Z2076,Z3323⟩,⟨(R u1 Z414 1),Z1381,Z2261,Z3637⟩,⟨Z616,Z1509,(R u127 (R u103 Z2422 103) 127),Z3907⟩,⟨Z796,(R u34 Z1815 34),(R Z2962 u123 123),Z4139⟩⟩,⟨⟨(R Z191 u66 66),(R u120 Z1224 120),(R u34 Z2119 34),Z3437⟩,⟨Z455,Z1413,(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨Z651,Z1535,(R u115 Z2623 115),Z3939⟩,⟨(R u82 Z906 82),(R (R Z1903 u97 97) u117 117),Z3003,(R u82 Z906 82)⟩⟩,⟨⟨(R Z270 u2 2),Z1265,(R u98 Z2161 98),Z3495⟩,⟨(R u15 Z524 15),Z1437,Z2339,Z3799⟩,⟨Z698,(R (R Z1630 u31 31) u64 64),Z2693,(R (R Z4045 u53 53) u117 117)⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1093 18),(R u120 (R u103 Z2045 103) 120),(R Z3224 u128 128)⟩,⟨Z374,(R u82 Z1323 82),Z2231,Z3596⟩,⟨Z598,(R Z1495 u95 95),Z2371,Z3868⟩,⟨(R u15 Z781 15),(R u103 Z1779 103),(R (R Z2935 u59 59) u61 61),Z4115⟩⟩,⟨⟨(R u65 Z129 65),(R u55 (R u23 Z1142 23) 55),Z2093,Z3328⟩,⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),Z2267,Z3644⟩,⟨(R u15 Z620 15),Z1515,(R (R Z2459 u47 47) u64 64),Z3915⟩,⟨Z816,(R u98 Z1829 98),Z2968,(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z205 1),(R u120 Z1228 120),(R u34 Z2131 34),Z3452⟩,⟨Z491,Z1421,Z2319,Z3741⟩,⟨Z663,Z1540,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3950⟩,⟨Z917,(R u34 Z1916 34),(R Z3013 u114 114),Z917⟩⟩,⟨⟨Z281,Z1273,(R (R Z2191 u47 47) u59 59),Z3543⟩,⟨(R u15 Z531 15),Z1441,Z2344,Z3823⟩,⟨Z713,(R Z1653 u95 95),(R u120 Z2793 120),Z4050⟩,⟨(R u82 Z1000 82),(R u103 Z1989 103),(R u127 Z3154 127),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1107 82),(R u120 Z2053 120),(R Z3229 u128 128)⟩,⟨Z400,(R u82 Z1332 82),Z2242,Z3615⟩,⟨Z606,Z1500,Z2377,Z3878⟩,⟨(R u15 Z785 15),(R u115 (R u103 Z1791 103) 115),Z2945,Z4123⟩⟩,⟨⟨Z158,Z1182,Z2103,Z3351⟩,⟨(R u65 Z440 65),Z1398,Z2271,Z3691⟩,⟨Z628,Z1525,(R Z2482 u128 128),Z3923⟩,⟨Z820,(R u98 Z1839 98),(R Z2989 u50 50),Z820⟩⟩,⟨⟨(R u65 Z226 65),Z1242,(R u98 Z2145 98),Z3462⟩,⟨(R Z509 u66 66),Z1426,Z2326,Z3759⟩,⟨(R Z668 u79 79),Z1546,(R (R (R Z2670 u50 50) u51 51) u56 56),Z3958⟩,⟨(R u115 Z952 115),(R u34 Z1924 34),Z3071,(R u115 Z952 115)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1286 u81 81),Z2200,Z3561⟩,⟨Z554,Z1447,Z2357,Z3837⟩,⟨Z721,(R (R Z1657 u95 95) u128 128),(R (R Z2804 u114 114) u117 117),(R (R Z4060 u53 53) u117 117)⟩,⟨(R u82 Z1011 82),(R (R u103 Z2009 103) u119 119),(R Z3175 u117 117),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1115 82),(R u120 Z2057 120),Z3318⟩,⟨Z404,(R (R Z1364 u31 31) u59 59),Z2254,Z3620⟩,⟨Z612,Z1504,(R u127 Z2411 127),Z3896⟩,⟨Z791,(R u34 Z1810 34),Z2955,Z4131⟩⟩,⟨⟨Z176,Z1196,(R Z2114 u97 97),Z3417⟩,⟨(R u65 Z447 65),Z1403,Z2285,Z3718⟩,⟨(R u15 Z633 15),Z1530,(R Z2486 u128 128),Z3930⟩,⟨(R Z825 u79 79),(R (R (R Z1875 u33 33) u39 39) u53 53),Z2994,(R Z825 u79 79)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1259 u17 17),(R u98 Z2154 98),Z3467⟩,⟨(R u15 Z517 15),Z1430,Z2330,Z3764⟩,⟨Z681,Z1606,(R u115 Z2681 115),Z4035⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),(R (R Z3096 u59 59) u64 64),(R u18 Z972 18)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R u18 Z1299 18),(R Z2219 u123 123),Z3578⟩,⟨(R Z563 u79 79),(R (R Z1470 u31 31) u61 61),Z2362,Z3849⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1735 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4068⟩,⟨(R u23 Z1025 23),Z2029,(R (R Z3199 u61 61) u64 64),(R u23 Z1025 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
