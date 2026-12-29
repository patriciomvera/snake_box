import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2075525 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 8929043885775664726162) (lf 132507057873101) (lf 548894)) (node (lf 5570453523) (lf 106115221553312) (lf 1693419988130267224) (lf 12214640694)) (node (lf 53328528744465) (lf 13624729743) (lf 3375425) (lf 2064470)) (node (lf 102816082649227) (lf 1567303803656110156) (lf 9663963152) (lf 102816082649227))) (node (node (lf 4764917767) (lf 101717107957911) (lf 876647) (lf 12215148598)) (node (lf 47830836387863) (lf 1745097) (lf 16980541660) (lf 126456320278586)) (node (lf 1466531) (lf 132505178546321) (lf 3359063) (lf 16643981408)) (node (lf 97318524510375) (lf 860261) (lf 136349106503696) (lf 97318524510375))) (node (node (lf 110511187435657) (lf 106115288719529) (lf 132506722107568) (lf 15436374118)) (node (lf 88520954929301) (lf 5436416009) (lf 3244303) (lf 133053792796736)) (node (lf 10847144912192639614982) (lf 16443416787) (lf 3539297) (lf 136354877866086)) (node (lf 106114751783081) (lf 127558852821190) (lf 126454038577176) (lf 106114751783081))) (node (node (lf 11745222791) (lf 9150449853405299277976) (lf 139104933028083) (lf 11677728814)) (node (lf 6107389983) (lf 1053954476615417994) (lf 3309861) (lf 16107724912)) (node (lf 12416524455) (lf 66526426882073) (lf 3277173) (lf 12416524455)) (node (lf 1466419) (lf 9150666052579048063144) (lf 1278042) (lf 1466419)))) (node (node (node (lf 1597575) (lf 16443154611) (lf 130307900154029) (lf 786462)) (node (lf 14161207443) (lf 680003) (lf 136905641238745) (lf 131953610063926)) (node (lf 106113677893785) (lf 1712209) (lf 3547567) (lf 15435874394)) (node (lf 6862972516324592599178) (lf 121510263619740) (lf 102264245534736) (lf 6862972516324592599178))) (node (node (lf 13355786375) (lf 101167352135830) (lf 1974385) (lf 12886237248)) (node (lf 30238650327047) (lf 1876181) (lf 3187075) (lf 136351925076026)) (node (lf 1482915) (lf 63228026216531) (lf 3539287) (lf 15705350250)) (node (lf 792729753094504590) (lf 1941733) (lf 10200834072) (lf 792729753094504590))) (node (node (lf 11476787339) (lf 136901614297257) (lf 1666395641519816754) (lf 16241680498)) (node (lf 101715631349909) (lf 14564335817) (lf 3424537) (lf 1597526)) (node (lf 100616656707719) (lf 14564368533) (lf 3178857) (lf 136355146301546)) (node (lf 132504104607919) (lf 127008761233574) (lf 136349643374616) (lf 132504104607919))) (node (node (lf 792721505079378056) (lf 12550815914) (lf 139104664576181) (lf 128654538260526)) (node (lf 120957017759892) (lf 761933) (lf 3522863) (lf 16644595832)) (node (lf 11879653513) (lf 66526963769369) (lf 3375481) (lf 11879653513)) (node (lf 11289920815357025861650) (lf 1925227) (lf 15436316774) (lf 11289920815357025861650)))) (node (node (node (lf 1335443) (lf 1098979476296319124) (lf 139104127393965) (lf 15704342558)) (node (lf 86321931657363) (lf 1728707) (lf 136905574121688) (lf 105565599039546)) (node (lf 105563922071696) (lf 53331750363153) (lf 3260741) (lf 16643981402)) (node (lf 15906218155) (lf 1585320401054597152) (lf 9664380944) (lf 15906218155))) (node (node (lf 11208417415) (lf 1515577) (lf 13577312604388730732592) (lf 1335382)) (node (lf 100615582834823) (lf 15503794375) (lf 3252619) (lf 12885606464)) (node (lf 1482925) (lf 6241820755) (lf 3490139) (lf 16242221170)) (node (lf 1450033) (lf 7047274567) (lf 102264782405656) (lf 1450033))) (node (node (lf 25840603766799) (lf 136901614280857) (lf 134156727894226) (lf 2064547)) (node (lf 6789122479188201341064) (lf 15638012041) (lf 3408159) (lf 1597536)) (node (lf 127005875364007) (lf 1540279456911474710) (lf 3285391) (lf 16913399920)) (node (lf 132503030833297) (lf 136905372803303) (lf 1335452) (lf 132503030833297))) (node (node (lf 7674638256168252850312) (lf 2588730) (lf 136905641074869) (lf 16912859182)) (node (lf 1288047087694561294) (lf 14832771277) (lf 3408183) (lf 786518)) (node (lf 15637749897) (lf 119311240331416) (lf 3539321) (lf 15637749897)) (node (lf 102816485367955) (lf 130307900137643) (lf 16644276344) (lf 102816485367955)))) (node (node (node (lf 2617319431) (lf 1396146674501828630) (lf 9298240007367613317292) (lf 2064414)) (node (lf 954862087519248530) (lf 1646787) (lf 1121530463204868280) (lf 12482986042)) (node (lf 417827) (lf 16174948553) (lf 3293511) (lf 15435874400)) (node (lf 3288719399) (lf 8634112179769926238370) (lf 126453501706256) (lf 3288719399))) (node (node (lf 1122313) (lf 66524816023577) (lf 132506789224625) (lf 1335392)) (node (lf 100065692762246) (lf 1646665) (lf 3449251) (lf 15369502784)) (node (lf 1368103) (lf 6241820693) (lf 3440993) (lf 2064613)) (node (lf 62126769446929) (lf 6912794663) (lf 10201251864) (lf 62126769446929))) (node (node (lf 96216999387271) (lf 136901614182553) (lf 2007157) (lf 11677491246)) (node (lf 7969822190145161576584) (lf 15772262603) (lf 3522847) (lf 15436636262)) (node (lf 8486322024707362447522) (lf 53332287348821) (lf 3391859) (lf 8486322024707362447522)) (node (lf 132504104607889) (lf 136904835915945) (lf 12886179904) (lf 132504104607889))) (node (node (lf 188435) (lf 12953518256) (lf 9150688575524852891828) (lf 13087719478)) (node (lf 53328528793625) (lf 1712327) (lf 3244349) (lf 15704342614)) (node (lf 129204361732267) (lf 1558296054712647754) (lf 3383707) (lf 129204361732267)) (node (lf 133603213631667) (lf 129758144315562) (lf 11677319198) (lf 133603213631667))))) (node (node (node (node (lf 1138823) (lf 8929061900174174208146) (lf 132507057873069) (lf 1597470)) (node (lf 10134659219) (lf 1597507) (lf 1693419988130267192) (lf 15369420854)) (node (lf 53330676293657) (lf 1663119) (lf 3440961) (lf 786522)) (node (lf 129205167055019) (lf 139103053717661) (lf 10939924496) (lf 129205167055019))) (node (node (lf 9597689991) (lf 101717107859607) (lf 876591) (lf 12482723875)) (node (lf 47832447000599) (lf 1876169) (lf 16980476124) (lf 128655343566906)) (node (lf 1859747) (lf 1080978823225868432) (lf 3408215) (lf 2064480)) (node (lf 97318524477583) (lf 958565) (lf 16912613392) (lf 97318524477583))) (node (node (lf 900812294115631238) (lf 106115288719513) (lf 1990771) (lf 15704809578)) (node (lf 119307280507029) (lf 5973286921) (lf 3457297) (lf 136352327729216)) (node (lf 100617059377319) (lf 14295916693) (lf 3162467) (lf 16913317990)) (node (lf 97318524493969) (lf 127558852821158) (lf 128653061865496) (lf 97318524493969))) (node (node (lf 44533509398543) (lf 1531963) (lf 136905641320661) (lf 11677769774)) (node (lf 121506840682645) (lf 1679437) (lf 3326245) (lf 16241279043)) (node (lf 11342766217) (lf 66526963769429) (lf 3309941) (lf 11342766217)) (node (lf 63225878470707) (lf 8855486620552901755048) (lf 1278048) (lf 63225878470707)))) (node (node (node (lf 1204363) (lf 12416622741) (lf 139104396091597) (lf 827422)) (node (lf 14161436819) (lf 811075) (lf 136905641238713) (lf 133053121708086)) (node (lf 106113677893777) (lf 62128917192781) (lf 3178821) (lf 15704342618)) (node (lf 8633859947400709554314) (lf 53332555800609) (lf 105562780467216) (lf 8633859947400709554314))) (node (node (lf 10134610055) (lf 828762948696850582) (lf 7584161873) (lf 1597475)) (node (lf 47830836371463) (lf 1026937276964864194) (lf 3195139) (lf 16912957498)) (node (lf 1417385) (lf 133055135768770) (lf 3359067) (lf 16107044965)) (node (lf 96768768688270) (lf 2007269) (lf 10939990040) (lf 96768768688270))) (node (node (lf 13624500363) (lf 136901614297241) (lf 1666395641519685682) (lf 16643981347)) (node (lf 119307817394325) (lf 15638077641) (lf 3490073) (lf 737347)) (node (lf 127005875314855) (lf 16443482325) (lf 3211625) (lf 16913350762)) (node (lf 132503030849681) (lf 1908841) (lf 16912678936) (lf 132503030849681))) (node (node (lf 936836693155233928) (lf 1532082) (lf 134706483601589) (lf 131953073193006)) (node (lf 14765260957) (lf 14027432139) (lf 3162419) (lf 2064451)) (node (lf 15637815465) (lf 136903762026649) (lf 3424633) (lf 15637815465)) (node (lf 102816619602099) (lf 7181459531) (lf 15704752234) (lf 102816619602099)))) (node (node (node (lf 1597587) (lf 1499191) (lf 9298240007368016167084) (lf 16107044894)) (node (lf 99516339658901) (lf 1859779) (lf 136905574121656) (lf 12482797626)) (node (lf 105563922038928) (lf 62128917192721) (lf 3293509) (lf 2064474)) (node (lf 15906250925) (lf 1859683) (lf 9664413712) (lf 15906250925))) (node (node (lf 13355901063) (lf 35737953558553) (lf 132507057856721) (lf 737315)) (node (lf 83573018345606) (lf 13490512007) (lf 3293443) (lf 12885639232)) (node (lf 1876141) (lf 7852433491) (lf 3244381) (lf 16643981413)) (node (lf 35737416622097) (lf 7047274535) (lf 105563317338136) (lf 35737416622097))) (node (node (lf 25840603750407) (lf 106115288604825) (lf 134156727894194) (lf 100067235512366)) (node (lf 7969714099905612644488) (lf 8560262142083443769480) (lf 3440927) (lf 1597541)) (node (lf 127005338427527) (lf 1540279456911376406) (lf 3457393) (lf 136355683172466)) (node (lf 106114751733905) (lf 132506789404873) (lf 11678220334) (lf 106114751733905))) (node (node (lf 936845490254913672) (lf 2588736) (lf 139104664330421) (lf 102266795671606)) (node (lf 1318945) (lf 15906513101) (lf 3424567) (lf 827478)) (node (lf 1400875) (lf 136354006204568) (lf 3187075) (lf 1400875)) (node (lf 133603213615283) (lf 129207851638955) (lf 2064540) (lf 133603213615283)))) (node (node (node (lf 4764803079) (lf 1396146674501730326) (lf 925803) (lf 11677319203)) (node (lf 1237015) (lf 1679555) (lf 139104664527069) (lf 12483035194)) (node (lf 811043) (lf 14027399313) (lf 3342663) (lf 15704342624)) (node (lf 3288719375) (lf 8929260084949279064226) (lf 128652524994576) (lf 3288719375))) (node (node (lf 40133852274697) (lf 106115288719541) (lf 132506990739664) (lf 1335397)) (node (lf 1253401) (lf 5436416071) (lf 3482023) (lf 126456722931776)) (node (lf 30239724199943) (lf 7852433429) (lf 3473761) (lf 128658296356966)) (node (lf 106114751783085) (lf 128108608643271) (lf 10201284632) (lf 106114751783085))) (node (node (lf 9731956871) (lf 7084382990303170461848) (lf 66528306159701) (lf 13087653934)) (node (lf 7969822190145161560200) (lf 13758980235) (lf 3178789) (lf 15704342595)) (node (lf 8486285992611741450374) (lf 53332287348809) (lf 3424627) (lf 8486285992611741450374)) (node (lf 7084346957107568115856) (lf 136905372803273) (lf 1278019) (lf 7084346957107568115856))) (node (node (lf 3422740499) (lf 12953518240) (lf 9298262528114529304756) (lf 12214517814)) (node (lf 35736342749201) (lf 14027382927) (lf 3277117) (lf 16107044950)) (node (lf 102815948431499) (lf 1810525) (lf 83572547584016) (lf 102815948431499)) (node (lf 133602945163411) (lf 129207784521898) (lf 12214255646) (lf 133602945163411))))) (node (node (node (node (lf 1204359) (lf 12416622771) (lf 139104127639757) (lf 704542)) (node (lf 12013707411) (lf 581699) (lf 1693419988130136120) (lf 126456051843126)) (node (lf 53330676293649) (lf 1630351) (lf 3506497) (lf 827482)) (node (lf 129204361715851) (lf 139103053652125) (lf 95667175669776) (lf 129204361715851))) (node (node (lf 10134560903) (lf 100617327796375) (lf 843823) (lf 12483584058)) (node (lf 30238650327059) (lf 1745101) (lf 139104597410012) (lf 131953878499386)) (node (lf 19596607522) (lf 1728595) (lf 3424599) (lf 15435874405)) (node (lf 96218744414351) (lf 1876195) (lf 10470227992) (lf 96218744414351))) (node (node (lf 900812294652502150) (lf 136902151184567) (lf 64329148424243) (lf 16107044899)) (node (lf 101715631349911) (lf 14564270279) (lf 3178773) (lf 16913006656)) (node (lf 96218610196615) (lf 14832836821) (lf 3195235) (lf 131957099724906)) (node (lf 132503030849705) (lf 1044962122311188646) (lf 131951596797976) (lf 132503030849705))) (node (node (lf 82209907429036952849072136) (lf 483379) (lf 136905641320629) (lf 15369355310)) (node (lf 10738704532) (lf 5436448843) (lf 3162407) (lf 16241942642)) (node (lf 15637749927) (lf 66526426865689) (lf 3342709) (lf 15637749927)) (node (lf 63225610002451) (lf 9150634525732254580904) (lf 1278053) (lf 63225610002451)))) (node (node (node (lf 1335435) (lf 16443187381) (lf 139104396091565) (lf 1875998)) (node (lf 945853788350218387) (lf 1630403) (lf 136905641107641) (lf 136351656640566)) (node (lf 106113677861009) (lf 53331750395921) (lf 3195205) (lf 16107044954)) (node (lf 8633913990596238000266) (lf 1585320401323098144) (lf 9664225296) (lf 8633913990596238000266))) (node (node (lf 11208351879) (lf 101167352037526) (lf 7584161841) (lf 1597603)) (node (lf 47832447049751) (lf 1630279) (lf 3219847) (lf 12885450816)) (node (lf 1482921) (lf 116562394103954) (lf 3391835) (lf 16108003440)) (node (lf 96768768655502) (lf 1892455) (lf 95667712540696) (lf 96768768655502))) (node (node (lf 111062084075659) (lf 106115288703129) (lf 1666395090623021106) (lf 16644333688)) (node (lf 101715094446217) (lf 15638143177) (lf 3522841) (lf 1597530)) (node (lf 127004935774343) (lf 14832803989) (lf 3309929) (lf 133057014022256)) (node (lf 106114751766673) (lf 66528037642313) (lf 1277982) (lf 106114751766673))) (node (node (lf 936845489248256136) (lf 1532074) (lf 139104933028053) (lf 133052584837166)) (node (lf 14765236372) (lf 14832738507) (lf 3309875) (lf 2064579)) (node (lf 12416524425) (lf 136903761928345) (lf 3449251) (lf 12416524425)) (node (lf 100617462112403) (lf 130307900334283) (lf 16107405424) (lf 100617462112403)))) (node (node (node (lf 873787397950750854) (lf 31339772796951) (lf 8855504637150434525356) (lf 16241279006)) (node (lf 117108525703317) (lf 630857) (lf 136905573990584) (lf 13087752250)) (node (lf 1335331) (lf 16174948557) (lf 3162439) (lf 827488)) (node (lf 129754184655018) (lf 106993846205060452603936802) (lf 9664462864) (lf 129754184655018))) (node (node (lf 13356032135) (lf 66524816023607) (lf 132507057856689) (lf 1335386)) (node (lf 100065759912082) (lf 15503777927) (lf 3326211) (lf 12885688384)) (node (lf 1876149) (lf 5704933397) (lf 3318163) (lf 16644874360)) (node (lf 62126769446959) (lf 6913024071) (lf 10201096216) (lf 62126769446959))) (node (node (lf 1215997189231337478) (lf 136902151184553) (lf 134156727763122) (lf 102266258800686)) (node (lf 7969822190145161576596) (lf 1663051) (lf 3473695) (lf 1876163)) (node (lf 127005875298439) (lf 1540278906820018198) (lf 3482023) (lf 16913416306)) (node (lf 132504104607913) (lf 132506789404841) (lf 12215091254) (lf 132504104607913))) (node (node (lf 172051) (lf 1581121) (lf 9298276040563618513108) (lf 105565330604086)) (node (lf 18144022437905) (lf 15906611405) (lf 3506487) (lf 1876054)) (node (lf 102816082665643) (lf 136354006106264) (lf 3219847) (lf 102816082665643)) (node (lf 133602810945683) (lf 129758144512202) (lf 286750) (lf 133602810945683)))) (node (node (node (lf 2617368583) (lf 1396146124410372118) (lf 925799) (lf 11678277678)) (node (lf 17044108140563) (lf 1745091) (lf 139104597410012) (lf 12483076154)) (node (lf 1368227) (lf 16174948497) (lf 3162443) (lf 16107044960)) (node (lf 3154436111) (lf 8929278099347788546210) (lf 131951059927056) (lf 3154436111))) (node (node (lf 84122371432583) (lf 101717107974297) (lf 132506990739632) (lf 1876131)) (node (lf 84628054252200188107210772) (lf 7047028807) (lf 3514795) (lf 128655746220096)) (node (lf 56628540203047) (lf 14564368595) (lf 3490145) (lf 131956831289446)) (node (lf 97318524526737) (lf 128108608643239) (lf 10201333784) (lf 97318524526737))) (node (node (lf 11745239183) (lf 9150449853405433594024) (lf 1675403390463279188) (lf 11677646894)) (node (lf 3959676947) (lf 129206375243915) (lf 3227941) (lf 15705071722)) (node (lf 8486322021408760414342) (lf 66526963769431) (lf 3506547) (lf 8486322021408760414342)) (node (lf 8855234388183685070992) (lf 136905372803241) (lf 1597596) (lf 8855234388183685070992))) (node (node (lf 417811) (lf 12953452704) (lf 9298276040562678857908) (lf 12214550582)) (node (lf 53328528793617) (lf 1712271) (lf 3309885) (lf 16241279062)) (node (lf 129205167038635) (lf 53332555817045) (lf 10470162448) (lf 129205167038635)) (node (lf 133603213598867) (lf 1941613) (lf 12482723870) (lf 133603213598867))))) (node (node (node (node (lf 1335431) (lf 12148170901) (lf 139104127639725) (lf 737310)) (node (lf 12013723795) (lf 614467) (lf 1693419987324829752) (lf 128655075131446)) (node (lf 88521223381137) (lf 114362766901390) (lf 3522881) (lf 1876058)) (node (lf 129205167022219) (lf 138553297895628) (lf 100065222246416) (lf 129205167022219))) (node (node (lf 11208302727) (lf 101167352135846) (lf 1648379043383132206) (lf 12885426211)) (node (lf 47830836371475) (lf 1876173) (lf 3162371) (lf 133053390143546)) (node (lf 1417379) (lf 50033618231379) (lf 3490135) (lf 15436914790)) (node (lf 96768768688294) (lf 1908965) (lf 10200793112) (lf 96768768688294))) (node (node (lf 900812294652559497) (lf 101717107875993) (lf 1666395641519816786) (lf 16107462768)) (node (lf 119307817394327) (lf 15638012103) (lf 3375385) (lf 704579)) (node (lf 127005338443943) (lf 16443449557) (lf 3309923) (lf 133056611369066)) (node (lf 106114751783057) (lf 127558852591782) (lf 133051108442136) (lf 106114751783057))) (node (node (lf 114910844690577) (lf 12550815914) (lf 139104664576213) (lf 126455514972206)) (node (lf 120957017759892) (lf 6241787981) (lf 3309863) (lf 16643981379)) (node (lf 12416589993) (lf 66526963769417) (lf 3252619) (lf 12416589993)) (node (lf 11289668611578869858322) (lf 9150666052578913616040) (lf 1876124) (lf 11289668611578869858322)))) (node (node (node (lf 1597579) (lf 16443154581) (lf 132507057627309) (lf 15435874334)) (node (lf 151738241949714) (lf 1663171) (lf 136904835801273) (lf 16912924726)) (node (lf 88521156264080) (lf 62128917192777) (lf 3227973) (lf 16241279066)) (node (lf 11879686315) (lf 1585320401323032608) (lf 13087408144) (lf 11879686315))) (node (node (lf 13355835527) (lf 100617260679318) (lf 7583965233) (lf 704547)) (node (lf 100615582834835) (lf 12027736542807803314182) (lf 3227907) (lf 13087801408)) (node (lf 1876137) (lf 133055068520594) (lf 3440987) (lf 16241279077)) (node (lf 96218677297294) (lf 57731273482311) (lf 100065759117336) (lf 96218677297294))) (node (node (lf 1171471) (lf 136902151184565) (lf 134706483716275) (lf 2064419)) (node (lf 119309428072601) (lf 14564270217) (lf 3359007) (lf 786499)) (node (lf 100617059360903) (lf 1540279456911474758) (lf 3211631) (lf 136355548954736)) (node (lf 132504104607917) (lf 13282160193960349040712) (lf 1277987) (lf 132504104607917))) (node (node (lf 936845490254913678) (lf 12550815914) (lf 139104933028021) (lf 136351119769646)) (node (lf 120957017759892) (lf 15906480331) (lf 3359031) (lf 737366)) (node (lf 15637881001) (lf 136354006204616) (lf 3506553) (lf 15637881001)) (node (lf 133602945179827) (lf 130307900334251) (lf 16241623154) (lf 133602945179827)))) (node (node (node (lf 1006706695) (lf 1396146674501828646) (lf 9298226494919463764140) (lf 16643981342)) (node (lf 954862087250813074) (lf 11953940565911115726914) (lf 136904768684216) (lf 12482953274)) (node (lf 319523) (lf 14027432081) (lf 3211591) (lf 1876064)) (node (lf 1433647) (lf 133606435250403) (lf 15369109520) (lf 1433647))) (node (node (lf 7305658333200028598407) (lf 66524279136281) (lf 132507057660081) (lf 786467)) (node (lf 100065759912070) (lf 1035937878814244998) (lf 3350935) (lf 12885729344)) (node (lf 1026919682631073954) (lf 7852499029) (lf 3375457) (lf 2064485)) (node (lf 62125695688721) (lf 6913024039) (lf 13087473688) (lf 62125695688721))) (node (node (lf 9731956875) (lf 136902151184537) (lf 133605831098546) (lf 105564793733166)) (node (lf 7969822186296669536392) (lf 1486246156249423938) (lf 3490079) (lf 15435874371)) (node (lf 6715398561535624495238) (lf 1777753) (lf 3359091) (lf 16913465464)) (node (lf 132503030800529) (lf 136904835915977) (lf 12483526714) (lf 132503030800529))) (node (node (lf 3422724115) (lf 1441187618644951072) (lf 9298276040563618513076) (lf 12214362166)) (node (lf 35736342749209) (lf 1712331) (lf 3522871) (lf 15435874390)) (node (lf 96218878664843) (lf 6241869907) (lf 3416479) (lf 96218878664843)) (node (lf 102816619585683) (lf 129758144512170) (lf 1335326) (lf 102816619585683)))) (node (node (node (lf 4764852231) (lf 101717107957927) (lf 925743) (lf 12214255651)) (node (lf 30238650343447) (lf 1679561) (lf 16980541676) (lf 15369453626)) (node (lf 1400995) (lf 132505178579089) (lf 3342667) (lf 16241279072)) (node (lf 11142049619144025096206) (lf 827491) (lf 133050571571216) (lf 11142049619144025096206))) (node (node (lf 92919001391241) (lf 136901614297269) (lf 132506990543024) (lf 15435874339)) (node (lf 84628054252200188107210760) (lf 7047094345) (lf 3547567) (lf 131954281152576)) (node (lf 10847144907794593103878) (lf 14832804051) (lf 3514795) (lf 133056342933606)) (node (lf 132503030849709) (lf 128108608413863) (lf 15369175064) (lf 132503030849709))) (node (node (lf 11745222795) (lf 9150418326558640242840) (lf 1675405039932047444) (lf 11677679662)) (node (lf 6107160595) (lf 15772246155) (lf 3260709) (lf 16107044931)) (node (lf 11879653543) (lf 53332287348761) (lf 3539315) (lf 11879653543)) (node (lf 8855301943827363070096) (lf 136904835670185) (lf 1278038) (lf 8855301943827363070096))) (node (node (lf 679955) (lf 106115221553312) (lf 2039929) (lf 12214599734)) (node (lf 53330676293663) (lf 1663175) (lf 3350935) (lf 16643981398)) (node (lf 129204227498123) (lf 53332555817037) (lf 9663922192) (lf 129204227498123)) (node (lf 6863008549520194945170) (lf 139104396091627) (lf 12885426206) (lf 6863008549520194945170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6de0db81b90cad 0x6dc2c281b50b15 0x1d6616482aa836f 0x1d6e39e841f0ccd) (w 0x1d6c20e84250cd5 0x133e2bc84ce8eb7 0x1c4430b80e10d51 0x141e25f85068ebb)) (q (w 0x12f4282475f84ee 0x15aa3b0c4d704ee 0x1d9628187638ada 0x1a6a3b3c2770906) (w 0xe5c1e0476981c2 0x1db62b685388ed7 0x12141c8856b8ad6 0x1dc607f83908edf))) (q (q (w 0x15a23b9c4cf0a6d 0x15e429b47758af2 0x184c189857e8eef 0x144c29a84e08ef3) (w 0x184a270c297024a 0x1dee38686a501c2 0x9a23bac77509dd 0xa4c1fa477d8306)) (q (w 0xf9a3c0c28f0eff 0xbac3ac478382ca 0xc5c18d82aa85d7 0xc6e25f84d8862f) (w 0x137425884f904e1 0x60c0d744b1824a 0x2c40a7822c89b3 0x13e6227826889bb)))) (q (q (q (w 0x9da3c2c1f904d1 0x7f41354787836a 0x17e40c185fc8f13 0x1c0c07086088f17) (w 0x106c210873c8f1b 0x3fc07d85948e7b 0x4840fe80148f1f 0x13ae2b984ea8f23)) (q (w 0xf923c9c235042d 0x3c21dfc2c7077e 0x7fa3cac0f9013e 0x64424f4797840a) (w 0x1e6e1ff843a8f33 0xf443cec1510785 0x1afc32b86750d76 0xffc1fa479f8d86))) (q (q (w 0x1e8e12681368f43 0x141429ec53f0a79 0x1e9e0ea827e8f4b 0x14aa25cc4b909e5) (w 0x14ae29b84f38af2 0x18d636686350029 0x1ea632886ed0029 0x18a635786290029)) (q (w 0x18e631c86d10029 0x189634a86250029 0x69a3d1c2530f45 0xeac24f47ab82a2) (w 0x523d7c3a90f5b 0x13ba31ec2ab0c7a 0x1ece28087b18af2 0x12f427a47b58436))))) (q (q (q (q (w 0xea41d5849c8f6f 0x1eee2b685248f73 0x1efe1a987bd89a6 0x15a4290c5790a41) (w 0x1f0e25c84d28f83 0x188633c86210029 0x9f225fc4bf09d1 0x8d437f44e98376)) (q (w 0x8ba3e2c6b10cf6 0xd7434647c782a2 0x14da3e4c67f0cf6 0x12f426b47cb8a42) (w 0x135e0b28136897b 0x19fc35a82350e41 0x19c40dd81368f9b 0x19c23e7c7390ca2))) (q (q (w 0x4da3e7c7cf0382 0xa5a318c6f50c62 0x48413447d18a16 0x1ebc3d147d3823e) (w 0x194409b47a38fa6 0x94c3d186518e72 0x107c3a847d3849a 0xf3a3ebc7cf0fab)) (q (w 0x138a3ecc41f084a 0x6ba25bc125096e 0x9b2271c18100be 0x118424a47db82ea) (w 0xeac23284d68fbb 0x135e08e8495092e 0xfe23efc183034d 0x72413c47e18306)))) (q (q (q (w 0x1f961cb83f68fc7 0x14b629185770a59 0x1f9e3a183d10ea1 0x1fa633881c90ea1) (w 0x1bda3f5c4610921 0x10fa3f6c6fb07a2 0xf541e347ef8816 0x73c13e47f1828e)) (q (w 0x1efe3df80f08fe7 0x1fd636c841d0dc1 0x1fde309841b0c21 0x6ba3fcc151078d) (w 0x6040d747fb82a2 0x17f427180148ffb 0xa4c1e444e38c06 0x1d8407847ff851a))) (q (q (w 0x20060c0826c8ec3 0x187630e865b0029 0x1142401c2070131 0x6aa402c3a50756) (w 0x56a403c05f0302 0xb2c1f2415b823a 0x1d12404c43f087a 0x124a405c421083a)) (q (w 0x8a2406c3a70756 0x1102407c0af03ee 0x154a408c2c9059a 0x108c33544bb8976) (w 0x106c33445538e8a 0x19ba2a9c553083e 0x1c6a409c65d06ba 0xb4a40ac6610846)))))) (q (q (q (q (q (w 0xc8a169c31907a6 0x97a191c2a1054a 0x9da40bc12b0262 0x15b42ad48198366) (w 0x155e2bc85568ab7 0x110421e82f3082d 0x9722bcc12f02de 0x9aa40dc12b0262)) (q (w 0x59c0ed481d83ee 0x15642bb84f0903f 0x105e1d484169043 0x9aa411c20504d5) (w 0x15cc253482583c2 0x49400084db104f 0x116e22d84849053 0x12ae25684ab0001))) (q (q (w 0x1562256c3690909 0x8d435e45598aee 0x129c00045778e92 0x1dd424344a78952) (w 0x63c0c644a98436 0x20b60d781ad1057 0x6ba417c08704d5 0x20b6416811d023e)) (q (w 0x20c611982350b91 0x9e20acc11d02b1 0x8d432b483383aa 0xc6415548358ca6) (w 0x12b611b84ac906f 0xe6e09183a50735 0xfda41cc23504ed 0x116424f483b87fe)))) (q (q (q (w 0x20fe1a58388907b 0x1272420c4590941 0x8d42ff484387fe 0x1abc11a86e8908b) (w 0x212610484a0908f 0x6aa425c37b1081 0x90413c484d82be 0x21461e9843a909f)) (q (w 0x128a429c23104f1 0x15cc28e48558696 0x215e23684a08a3b 0x216633581b30b39) (w 0x216242dc197036a 0x4e410d4859836e 0x217e11b86c290bb 0xaaa430c2b10781))) (q (q (w 0x4c40ef4863868a 0x10fc0b583e490cb 0xb1415548678876 0x21ae095826090d3) (w 0x124424b820d08f5 0x21be1b0848490db 0x6ba438c16b092d 0x16ac00a4873830a)) (q (w 0x209c28545ab8b6e 0x97a285c2970002 0x209e13e827b02ce 0x21d624883ab10d9) (w 0x127243bc1f9045d 0xe941cc4879868e 0x21ee18983908733 0x114243ec1f904d5))))) (q (q (q (q (w 0x61c136487f8696 0x12440b784949103 0x194c02885869107 0x221e2508670910b) (w 0x115a3b9c7730719 0x7b4114488983f2 0x8643e180f09117 0x22361e884408f87)) (q (w 0xd4c447c7cb0721 0x224e084827a9123 0x121c0d883cb0881 0xaaa44ac23904ee) (w 0x225e408843d081e 0x1cc03780230089 0x213642681ae8047 0x14c4223853f0ab9))) (q (q (w 0x12d427f851e9133 0x195228fc00105ae 0x119c338489b81c2 0x1ede3db8526913b) (w 0x1db41c6489f8432 0xc743ad45258a4a 0x22863de80f08edb 0xf541e148a386a2)) (q (w 0x227422848a58296 0x524123822c914f 0xe343bb84ee9153 0x27c07c84ef8432) (w 0x20d407f84ee8eef 0x224241ac6530cae 0x149a455c0a30206 0xffc3ad45278a7e)))) (q (q (q (w 0x142427b48ad8ce2 0x229a457c21d09ef 0xc1a453c8ad072e 0xc40ad42b7856e) (w 0x19c2456c2270452 0x229c15588b1880a 0x221a453c6650cb6 0x22c41558341067e)) (q (w 0x221e453865b0cca 0x3cc07f827d0cad 0x144c29a8562914f 0x8b2458c29708ba) (w 0x22411448b382ce 0xf0c0b08496916b 0x52c1e148b787b2 0x114a45dc3d91173))) (q (q (w 0xa5a45ec46503de 0xad41e4450f8a1e 0xf043c183c8917f 0x23061e884908f07) (w 0x127a461c49f0ce1 0x118424e48c588c2 0x23261c285d2918f 0x1152465c16507c5)) (q (w 0xa5a466c46503de 0x82423e45138a26 0x127a467c45108ae 0x15ac24044f989f2) (w 0x19c446484a291a3 0x221c332865b0556 0x14c629f85309193 0x862461c8871185))))))) (q (q (q (q (q (q (w 0x227446448d3815a 0xf4421d489d9186 0x8a401882269187 0xe6e149839a9193) (w 0xe62401c0851005 0x48410143998246 0x55e08e81568407 0xcb223ac3ab08e9)) (q (w 0xeac23c432d8522 0x11ee1d5847a88f3 0x8021cec1230739 0x47c0c442018242) (w 0x63608f818c8313 0xcaa0c5c11f0315 0xa44197432b8522 0x57608e815c865f))) (q (q (w 0x11da1dfc3a7077d 0x4840ff44778756 0x11f61d5847c83ff 0x1052170c28f05c1) (w 0xa3c17544158752 0xf861d383e085d7 0xf9a1f1c3a707c5 0xea420c43e7874e)) (q (w 0x104e1d484128833 0x1e5a1f2c3a707c9 0x9d442c47978242 0x20ae08f882a90b3) (w 0x11721e7c3a1079d 0xa1c16b445d8746 0x117e1d1845e85af 0x79a0f4c11903d1)))) (q (q (q (w 0x45c0a041e78232 0x4fe08b813e8283 0xe52157c285055d 0xe843ec411b8236) (w 0xb4e15882d2872b 0x147a3ecc0b11151 0x17dc271451f850e 0x22a61af88aa89c7)) (q (w 0x2259c4b30001 0x12bc00044b5896a 0x12be26d81248003 0xa5a092c4df0249) (w 0x144414b44db8a1a 0x109e2a78426852f 0x130a264c56d0991 0x14fc26544c38aaa))) (q (q (w 0x133628484cc8997 0x145226fc5730a85 0x15cc27245098ae6 0x14362ba854489cb) (w 0x226dc57509b5 0x159c28740018ace 0x4962a881248a1f 0x146214bc551052d)) (q (w 0x14d425945118a6a 0x144e29a85128967 0x5225ac4ff0969 0x4a400a411d823a) (w 0x48e09180148253 0x5208ac1150029 0x48400a411f823e 0x49e09380148243))))) (q (q (q (q (w 0x5227fc63b0029 0x190400a45158bee 0x14d632480148a33 0x5229fc6470029) (w 0x193400a45438ba2 0x153e32180148a8b 0x4da00ac5830029 0x3409b4007800e)) (q (w 0x460088136801b 0x46a09bc62d026d 0xe6208dc39f0516 0xe941ce43998526) (w 0xe7e0b283be873b 0x452091c2930245 0x1b4c27f41158c56 0x4de36a8136877f))) (q (q (w 0x146227fc6030a29 0x1b9429a45158db2 0x14d6370853e8a33 0x151229fc5dd0a85) (w 0x1b742a745438dd2 0x562c780148a8b 0x4822a7c08b08a5 0xcb22a8c00d000e)) (q (w 0x199a2a7c4510a9e 0xbd421f45558842 0x15b620584a28acf 0xd422b9c4b309d9) (w 0x12822bac4850f82 0xcfc43f458388ce 0x114c1a084568b1f 0x1776135889a8ba3)))) (q (q (q (w 0x10ec2208193082d 0x18ae23188c08bef 0x18b632981f91135 0x121a31dc0890659) (w 0xf2c320c2770eca 0x190e21f843b0362 0x3400880070c39 0x191e19284548c3b)) (q (w 0x1d82324c4610941 0x28c2ba464d815a 0x93c12a861c8aeb 0x64420c46d38cca) (w 0x28c1a846d587f6 0x15d611b85748ecb 0x153243fc459088d 0x3d4451454d8a26))) (q (q (w 0x1212455c3610142 0x235629085691082 0x224a44cc89906f1 0x102c2a948d78486) (w 0xdec25048d9880a 0x23761bd84a291b7 0x199430e48df8816 0x23862c182aa8c3b)) (q (w 0x128a471c40b093d 0xf3c24048e587fe 0xe0c1c282aa879f 0x174c474c4a311cf) (w 0x1202475c6650cb6 0x23b621d83cb107a 0x9aa43cc34510f1 0x93430e48ef8412)))))) (q (q (q (q (q (w 0x10fc165843c91e3 0x23d613b865691e7 0x3aa47bc39707e9 0x117424048f986f6) (w 0x23f6234845291f7 0xe0628785330701 0x127a10ac21503cd 0x7ac135450f87fe)) (q (w 0xf2416383c28a67 0x23fe184843a858f 0x240616482cd0f35 0x7e432982370431) (w 0x5f420c490383c2 0x9b2482c3fb07ea 0x7e4113490782fa 0x36c04180989213))) (q (q (w 0x91413c490b81b2 0xf0401a8156921b 0x814101490f8786 0xfd2488c22f045a) (w 0xf6c15549138802 0x245e1eb83c0922b 0x24661b6836b0555 0x1d6248dc20908f5)) (q (w 0x21b23acc34505e2 0x111a436c2a107b6 0x101c25148419082 0x247e20884a2923b) (w 0x2486237823f0925 0x9b2491c46f0941 0x284448492587de 0x7dc117492781f2)))) (q (q (q (w 0x24ae11f84949253 0x22da43fc11b10fd 0x11bc223861d0726 0x1014251492d88b2) (w 0x24c61248496925f 0x59c24b493387b2 0x24d61ff83dd087a 0x187249bc3cb0f35)) (q (w 0x63c0ed493988de 0x24f61bd891c9277 0x24aa49fc37b11c9 0x22dc487492b88ca) (w 0x250e203849e9283 0x7cc22a49458c3a 0x103424f494788ca 0x252e10282689293))) (q (q (w 0x199a4a6c16b07c5 0x19a4210855307a2 0x254620082aa929f 0x12824a9c7590939) (w 0xb6415549558eb2 0x146c14a82ae92af 0x8403c84b50a3e 0x1e61a8834f06f2)) (q (w 0x215a14ac1910311 0x147416b44b58706 0xe6c1fa42d78fa2 0x147622f84468a37) (w 0x23d228fc46d0555 0x21fa47ac23104ae 0x19ac21388c10a1a 0x46c28e4427875a))))) (q (q (q (q (w 0x144c2b085470a1b 0x41c072451d852e 0x100c0e8843e90ff 0x256e237849e92b3) (w 0x25023b2c35f0ec9 0x19a24aec4970496 0x224c2e9495f8842 0xd3c01082ae92c3)) (q (w 0xca403c402186a2 0xb541d6851a92c7 0x121c216827692cb 0x244e16c8912885b) (w 0x145a2b5c56b0719 0xa841c4496789b6 0x1116222821892d3 0x146a4b5c0ad01e1))) (q (q (w 0x25941bc451b85aa 0x14841f4832912c6 0xac444e496589e6 0x25be12b889292db) (w 0x1daa431c2ed10c5 0x116424083cb12da 0x25c61e583c692db 0xaaa41bc315106d)) (q (w 0x21e61ff890110f2 0x11024b9c75f0a81 0xa941b7497582ce 0xf4c4304977853e) (w 0x1484279896290c3 0x25724b1c38d0a6e 0xb9416b497987a2 0x8c44b042e586f2)))) (q (q (q (w 0x194c0568219106a 0x784070865503f2 0x74c0e688f0906b 0x16b407988a704f6) (w 0x195c07e858501f2 0x10744b1458581fe 0x24b41eb8490914f 0x9b425a817d0556)) (q (w 0x147432a85d305c6 0x155c3ad841d01c2 0x196433186650cb6 0x12d61f4847f0cd6) (w 0x14bc2ad841d0a39 0x14dc1c7830b05ca 0xd5c1ad8359096a 0x196433183e9114e))) (q (q (w 0x11fc33583290c36 0xb9440988a685cb 0x1964335855307d2 0x14da172c65d0c36) (w 0x146a185c38d12ca 0x13cc2ab8379084e 0x1252213c3e90cda 0xe6c47a89130a3e)) (q (w 0x10fc1e883db0362 0x14dc1c783090f36 0x199432d84270a02 0x16b440983ff0852) (w 0xffc185835706be 0x19b4194861b0cb2 0x78422644278cba 0x19541bc826b07d6)))))))) (q (q (q (q (q (q (q (w 0x14dc07084f30aae 0x144c2b144b5871a 0x16b44bc85548a37 0x12d41ab881306be) (w 0xb942138669073a 0x197432d866d0652 0x1e2172c65f0bf2 0x10741cb8451064a)) (q (w 0x13cc29083e90eb6 0x118403cc38d0a6e 0x109e335861b0cb2 0x196403c896d0eb5) (w 0x14e43b1866b0c36 0x1974213866f071a 0x251203cc2e50cbe 0x16b424a888304a2))) (q (q (w 0xd5c409835f08c2 0x19c4172865d00f2 0x231203cc5530cc2 0xc64476442787fe) (w 0x109c33788eb07fe 0xffc1c685390ec6 0x19c433082e500f2 0x12d42138812896b)) (q (w 0x1e4330867105ca 0x7843bb862c884f 0x12d43238350896b 0x8c448c85ad0142) (w 0x1484248849311c6 0x196c1c68537129e 0x124225ac4610cca 0x118425a8357129e)))) (q (q (q (w 0x284481889a896b 0x13cc41a85ac89e7 0xe342a084f70bba 0x109c25a866f1026) (w 0x197433082e500f2 0x1614338865f0bf2 0x22fa03cc6610bf2 0xad41e342e582aa)) (q (w 0x57c1e3442782aa 0x13ce49f875a896b 0x1e0a297c3ed0945 0xe422adc3c1059a) (w 0x161618783cd11a2 0x17763e885090041 0x177430dc5270ab9 0x1164225451d8a3a))) (q (q (w 0x92c11481e111b6 0x28405685ad0ca6 0x14842ab83510136 0x147418783910a6e) (w 0xdfc32c866308fe 0xeb41f4832906fa 0x177442585848a3b 0x196433185370a42)) (q (w 0x16161d6837d06fe 0x148c08d85591081 0xc3c3e885dd09be 0x147433785850722) (w 0x1964331866b0bf2 0x1e41be837f06f6 0x19b432e83290cc2 0xeb433883e90cbe))))) (q (q (q (q (w 0x19c403c837b11ca 0x147603c867109e6 0x64c30e892102ad 0xc24220843b02be) (w 0xd3c3dd85390722 0xf041e182ad056a 0x10cc252462d87a2 0xaf424084590782)) (q (w 0x1d8c1a785dd055a 0xe4429b85390a42 0xeb432c86630612 0x1872316c62d0cde) (w 0xaac2518473081a 0x196c1ea83d311b6 0x1872323c37b0cca 0x64c15588db08e6))) (q (q (w 0x10ec1e182b102be 0x15b432383c10882 0xdec33285530c5a 0x1e41be837f0ce2) (w 0x19b432e83290cc2 0x196c28e839d0cbe 0x147628e86690aaa 0x18b61ec8259092d)) (q (w 0x195649e893911b5 0xe744ae83d10aa5 0x1e432d862d0caa 0x1e427986708cab) (w 0x16b432a866712be 0x14741ab881306be 0x13ce33886610cba 0x55a28ec2b1122d)))) (q (q (q (w 0x59430e465582be 0xac416382090782 0xe5c44e845708a2 0x231c28e88868ccf) (w 0xac44434777872e 0x23ec1e5876b11ba 0x144c29085630ad2 0x16141c8830f0bba)) (q (w 0x199c3bb83250cde 0xdec32c8663075a 0x24f41be837f0886 0x19c4279893f0cd6) (w 0x19743ad866100f2 0x1e4338865f127e 0x158e23088da8a27 0x12d22c2c31911c1))) (q (q (w 0x11a4155861d0562 0x110420688db08ce 0x191c332865b0876 0xdec332865b0b0a) (w 0x19c4279855311be 0x144c334855500f2 0x13cc2b188128a27 0x198428980790ce2)) (q (w 0x144e152841489e7 0xd422aac19104d9 0xca41a745638652 0x174c07988f88b0b) (w 0x9aa03cc4f300f2 0xca445144f38f22 0x14b41aa45d38142 0x28c10d452d86f2)))))) (q (q (q (q (q (w 0x10ec24484a48c8f 0x11bc24a44a58816 0x12743ac84908cbb 0x198e04f87c2893b) (w 0x10ea332c4690941 0xf02333c2ab05ea 0x95424b466987a2 0x19be106849e8cd7)) (q (w 0x1e0a3bbc34708f5 0x22408e4783872e 0x8e434648138062 0x6e60dc8688906b) (w 0x21ea420c39707f5 0x37c25948878a7a 0x12ce18f87ee81bf 0x9b23f7c1f304dd))) (q (q (w 0x34310489b8306 0x1a3a44ec6830022 0x231e34386890f36 0xe740a986651139) (w 0x1e6c33c83c1078e 0x1a140e2843b0326 0x204421184210ca6 0xb14166879b0d0e)) (q (w 0x14842ee48d18592 0x14dc194837d06fe 0x3f443d867b0cfa 0x19dc02e85fb0b0e) (w 0x107c329841d0d02 0x177429783068bbb 0x1a3c20d868706f6 0x1a1c3b583c10d16)))) (q (q (q (w 0x1a2420e841b0d0a 0xd5c1bd868f11a2 0xb2416282cd0572 0xb40d186548573) (w 0x19ec4b1867c8347 0x161c07e861f0cee 0x107c32985fb00ba 0xf1c0d184410d12)) (q (w 0x1a143b5868b07d2 0x194c0e380708a5f 0x3fc20f85870cea 0xc2c34480f301fa) (w 0x17ec33d867d0876 0x1a2c297830707da 0xd5c30f86770ed6 0xf0415c82cf0592))) (q (q (w 0xae634282c5059a 0x9b4167c0e10ce5 0x11042fd867d0342 0x108c32982c9059a) (w 0xae4343841b0d12 0x1a1416282cd078e 0x107421088c68573 0x19fc16482cd0572)) (q (w 0x11040d183c68573 0x1084342841b0d12 0x7240d3430b8d0e 0x10ec17783068a5f) (w 0x1a244bb83d10616 0x1a1c21086850836 0xd1c250868e8617 0x195615585dd868a))))) (q (q (q (q (w 0xae434186790616 0x1a06003889c8617 0x21e42b683850ba9 0xc2c34786790d06) (w 0xd1c19e8450913b 0x231c244854e918f 0x23463b583970f06 0x229c1bd892f0d1d)) (q (w 0x19f433f858701fa 0xc1c02e85fb0cf6 0xfa430f867705b2 0x1a2c32a841f0ca6) (w 0xd5c20e868511a2 0xc2c33c86830572 0x9b2185c89d0d12 0x3842fd489d87e6))) (q (q (w 0xe6c1fd48a78cfa 0x1f8421b81aa91a3 0xe5c46344378306 0x194c3f082ce91b7) (w 0xc541798689083e 0x1a0c33c82ab05d6 0x17742fd830b0572 0xd1c4aa42cf8cfa)) (q (w 0x1a0c15c83150556 0x106c344830b0cf2 0x6aa167c2cf0d0e 0xb3c34742eb837e) (w 0xc2e19e832c859f 0x1776426815d035d 0x19cc46fc0e10cf9 0x1f84471c5fb11c3)))) (q (q (q (w 0x1a2432984010fc3 0xb64342841d084a 0x10041dd843a91d7 0x1a3a476c913062a) (w 0x194c16c87e1080a 0x23ac4768689083e 0x1f2c3b847e1859e 0xae43f0865491d7)) (q (w 0x19523f0c6790d06 0xae633c86830572 0x72413e465592ee 0xb3e17c82ce91db) (w 0x1a14461840b0571 0x1a2416786550842 0x1a3c3f086870836 0xb3e05087be8573))) (q (q (w 0xf0a32ac1cb0359 0xdec1c647bf828e 0x23c619e863a8fc3 0x14ae1c6852b06f1) (w 0xdce1b982a106e9 0x1a021bac51b11f5 0x94c13f451b8d06 0x93413d468183a6)) (q (w 0x23e60e6827c91eb 0x8a47dc05d0359 0x8e039817105a2 0x1b52481c16502b9) (w 0x114a36ac8f7072e 0x69a48bc1f308ca 0x14dc1c6492d828e 0x934129851a925f))))))) (q (q (q (q (q (q (w 0x251610482009273 0x8c422388210435 0x253e248849708b2 0xf241e581390951) (w 0x6fc40449558782 0x1ed413b495d8256 0x257e04381208f6b 0x115c228820903fd)) (q (w 0x25960a8822c92c3 0x25b608f811d035d 0x1ed24bbc1910879 0x5940ab47b58466) (w 0xfd24bcc3c10792 0xf1a14ac3fb052a 0xbd41c4497b859a 0x25fe104849292fb))) (q (q (w 0x85a4c0c80d0e69 0x82424f498383c6 0x261e0e78278930b 0xbe016802f0791) (w 0x124a4c4c3d10785 0x243c4a08161068e 0x20444a8498b8786 0x26361ed843a92a3)) (q (w 0x231c4c7c4610a9d 0xe9c4a185509323 0x12544418491040a 0x1144148808b1322) (w 0xfea4a1c46108a6 0x1d6a4c8c3f705de 0x2b41a849938306 0x17fc07e858a932b)))) (q (q (q (w 0x231c2a749978d6a 0x266e0b384929333 0x15424cec40307ed 0x1e5c4418205120e) (w 0xa44229808b092a 0x11444cc8491074e 0x267e0da86c49333 0x14624d0c0ad0f85)) (q (w 0x268e398800d000e 0x1a7c00680070c49 0x47c08e81a6934b 0x269e09b800d000e) (w 0x9b24d2c0111349 0x5ec13649a9831e 0x269e00889a69357 0x1834003800d09fd))) (q (q (w 0x11e24d6c60d0022 0x128c4d7c49f0696 0x26ce3ed89ac9363 0x1c00680110c51) (w 0x87c13349b58d72 0xbcc20b49b7834e 0x12124dcc43d0882 0x87c12e456b8ad6)) (q (w 0xda4ddc161040a 0xe5c1e449bd856a 0x27061cb83c2937f 0x270e0b38161034d) (w 0x26be20389af1239 0x11e24e2c33f0659 0x5e4416485590aa 0x10344ae49c7835e))))) (q (q (q (q (w 0x272e20383f69393 0x215423b49cd82f2 0x21561ff843c88ef 0x158a105c20b01c9) (w 0xbd420a45258a4a 0x128424f8183139f 0x274e0c183fa93a3 0x9fa4eac1831385)) (q (w 0x273c25049d784aa 0x276610689cf893e 0x276e0d381831371 0x6b24eec1530359) (w 0x257c4efc02b0062 0x278e116822713c3 0x27960e281bf1359 0xd2c47382f10711))) (q (q (w 0x1e40a8860e93cf 0x26724f4c4230842 0xb3446549eb82f2 0x125a4f6c493092a) (w 0x11ec1a382a11196 0x59c21e48cb93da 0x6440c981a693df 0x6b4024818c93e3)) (q (w 0x58409589c313e7 0x10406949f582ce 0x1ee03d821493ef 0x85624f89e70945) (w 0x17324f3c3d10879 0xc6410a49f991ce 0x27ee206860d0c06 0x180c22083db13f1)))) (q (q (q (w 0x183a4fcc9230c1a 0x180c3ac88c10842 0x25cc1c649fd8c1a 0x93c2d385ff0206) (w 0x124c1ab89190462 0x11bc30686030922 0x6c421a860906f6 0xffc30889fd13f2)) (q (w 0x11bc491895b05ea 0x125c24d89ee92e7 0x25d24f7c3dd1106 0x18343ac89f987ba) (w 0x126c21d49fd8c06 0x27bc3ac89fd0926 0x27be1ee860d0c06 0x9e24fec4210c21))) (q (q (w 0x204415549ff84aa 0x17e2500c6030c1a 0x184450089e50846 0x11b425183ff0816) (w 0x11024f7c9ef0942 0x125c2368167106e 0x26b41ee89ef1106 0x25ce306860312e6)) (q (w 0xaaa4f7c1f304d5 0x6c43af4a018642 0x280e1e8860e8ebf 0x281616682c50ed5) (w 0xb6447b84050c31 0x28261ec83c2940f 0x282e1a180ed0b99 0x1862506c3970b1e)))))) (q (q (q (q (q (w 0xaac506845108ce 0x183430182b1140e 0x11a430c4a07872e 0x15d61b08574941b) (w 0xaaa507c3971285 0x1b52508c40107a6 0x11a450883e7053e 0x114c2e884650dab)) (q (w 0x23dc4bc89ad03de 0xc025818502fe 0xf240b2860d0c06 0x5fe503876b072e) (w 0x624045815309fd 0x119448b845108a6 0x13fc0a981889427 0x1144229808b03e6))) (q (q (w 0x285423586d4942b 0x6441f889ad1426 0xf240b2860d0c06 0x5fc503876b072e) (w 0x4c45068a1488d7 0x5fc50383970792 0x1b5620f861282ff 0x27ec21f4a0d8bf2)) (q (w 0x17e430c86d51427 0x5fc4d6818f02f2 0xe5c1e4816508d6 0x11720bfca070ed6) (w 0x120c25b83650aca 0x85c3d88569090e 0xc406b85a7046e 0x182c2fa819712f2)))) (q (q (q (w 0x85e2fd83c90272 0x17e40a982df09fd 0x7bc1028207042e 0xb44234845303c2) (w 0x185c1f3855b135a 0x183450783ff080e 0xf240b283cb0886 0xfdc1fd8a070ed6)) (q (w 0x85e30c839702fe 0x28444d681f50ba1 0x5943068603133a 0xfdc503876b0792) (w 0xd9610b839702fe 0x117615084630f05 0x117446783d70555 0x7d422889ad080e))) (q (q (w 0x59430686030116 0xfdc503876b0792 0x85c1cb817f1322 0x101c23e41f586ca) (w 0x11a420c4217935a 0xaac1eb82170262 0xd940fa84530ba2 0x5940bf83f71322)) (q (w 0xe5c503876b0792 0x14b20bfc60d0c06 0xd842d741f58652 0xb2c1f342178d1a) (w 0x117611d827a86cb 0x16f2235c245092d 0x1c82241c35d06c2 0x120e24185c906be))))) (q (q (q (q (w 0x1bfc37883690b71 0x82411344838906 0x1c6c1af85c28ab7 0x171c1af871e8bf3) (w 0x1e0e0dd82788dab 0x80a503c049034d 0x28461168227010e 0x26b2503ca070359)) (q (w 0x26b250ac1d5039e 0x185250bc255049e 0xd1c4a84a1982fe 0x254624b89b90926) (w 0xca42b1861b0899 0x5ac0b281ac8c37 0x28761ee89b89437 0x287e4d38175136d))) (q (q (w 0x120a510c1f104d5 0x269a511c357092e 0x28961d28399028e 0xaa41d383710921) (w 0x257a513c2a30756 0x28a6135826d0302 0x1e3c2bf81050c11 0x28ae04980da8f1f)) (q (w 0xaaa077c09301dd 0xa941b8447388e6 0xa4c1ce4a2d853e 0x204e1488812873b) (w 0x265a49cc2431271 0x42447a49978f1e 0x1a06086868091eb 0x1542431c28f10c5)))) (q (q (q (w 0xc644c645518022 0x272609989c8945f 0x21b2518c17905d5 0x4c44d742a38546) (w 0x201640288ce90db 0xb5a467c35f124d 0x20344f642d7850e 0x26be0958a1c924f)) (q (w 0x2da44bc133112d 0x154205ac0b5000a 0x4cc4ae40b7826e 0x426080548aa3) (w 0x15640b82788003 0x114a260c69f1349 0x244223ec5d108fa 0x71c13e469f829e))) (q (q (w 0x257611d8278902f 0x12c4d2c1910319 0x281c4d249ed87e2 0x4e40d649a5834e) (w 0x80c002815a943b 0xe9c1d4843c82b7 0x8b40a889269467 0xf0c16383e6946b)) (q (w 0xf2c15687f8946f 0x28ee02e806e9473 0x6222c7c58f0a9d 0x28f61fb83f50096) (w 0x23dc025818f0311 0x824114404b8fca 0x264420c4a3f8926 0x444b6499187ee))))))))) (q (q (q (q (q (q (q (q (w 0x3400885429483 0x291639a8a43800e 0x291e38185630de1 0x10345094a498e3e) (w 0x292e18e810e9427 0x10f2427c1d5109d 0x10342514a4d87de 0x103423b8948949f)) (q (w 0x294e0c8826894a3 0x48a52ac0330165 0xe94003800d0022 0x29660f580b694af) (w 0x9e252dc0110239 0x297e12a8a5d8382 0x2412530c0a10ac5 0x2416149828f0536))) (q (q (w 0xfea531ca5904d5 0x72c0d54a6585be 0x29a602c81ae94cf 0x8a2535c0330459) (w 0x29b60fc89090062 0xc40a48a590451 0x276609889d894df 0x29c60be878510d9)) (q (w 0x273c4d8851308f1 0x144e1fd841488f3 0x29ce016802b0459 0x29d616582c9092d) (w 0x11ea159c2b3060d 0x6ba53bc1f903d6 0x64c1fb4a79829e 0x5441134a7b9322)))) (q (q (q (w 0x29fe290856294fb 0x8a4116814b14b1 0x2a0e20e860e9503 0x2a1630a817f0c21) (w 0x124c543c777092d 0x2a2e12a83d91513 0x8dc1b080a30951 0x2a360f182188953)) (q (w 0x2a3e11f824914ad 0xf444a0898b10d1 0x3400885aa90d3 0x16ae2df80070b7e) (w 0xba4161835909c1 0x14dc0328771071e 0x19626a84cf0986 0x4400680070a89))) (q (q (w 0x50c11642c38e52 0x1c08f42e9848e 0x7b411344c38022 0x1094211873a89ab) (w 0x1ca607085e08b7f 0x124a4a0c4230585 0x262e13c849f086a 0x2502548c3d1121d)) (q (w 0x1c30e811f1076 0x295c09b8011001a 0x1f8c4c583ab08de 0x262e13c81cf1066) (w 0x1b4a549c4610925 0x47408f852f0846 0x4400382c3026e 0xea41ff840d001a))))) (q (q (q (q (w 0x14be4c58255049e 0x1a369c4250a29 0x95412786d30f5a 0x32369c52f1316) (w 0x95429786d30f5a 0x42369c98b049e 0x93c29786d30f5a 0x65c548898b04aa)) (q (w 0x93c12a8a57048a 0x28cc4d346d39316 0x93c369861d0392 0x252230ec98b04aa) (w 0x73c4c5843d0916 0x16e2297c52f0c3a 0x14fa30ec0ad013e 0x1b4e0068011000e))) (q (q (w 0x3400880070c71 0x17f405086968f5b 0x28433d4a958b62 0x165230ec61d0b5e) (w 0x5254bc0f501f2 0x1c5c3d64a99801a 0x4400385148f5b 0x268a393c727001a)) (q (w 0x38430a49a38022 0x2a7618e84409537 0x272a54fc0ad0435 0x5f43c249cb82fa) (w 0x2a8e1ec866a9543 0x1a6a552c0e10e05 0x2aa64778aa78f1a 0x2aae0d980510ec1)))) (q (q (q (w 0x11d623a88370f35 0x2ab61d583a70921 0x6de42d81b70d7d 0x216e0ba81bb136d) (w 0xa4c148829d1009 0x26de0fc8454900b 0x27c2435c13110d5 0x5140d649f182a2)) (q (w 0x2ac6058822c955f 0x110c5084ab382aa 0x22fe0a988be956b 0x2ade1e18a1b146d) (w 0x4fa55cc0e10ddd 0x17c0d5413f89ca 0x2aee030882c89cb 0x282255ec3d10925))) (q (q (w 0x2afe1cb8a09828e 0x2b0620082d907f1 0x2b0e22b85d10659 0x9f2562c04f0359) (w 0x27cc4964ac78212 0x119412784949593 0x2b3610287e29597 0x239a567c3d510a9)) (q (w 0x2b4620684a311e6 0x2b4e0d683050791 0x2b563028ab90d2d 0x1812481c02d1205) (w 0xccc22f4ab99572 0x117e21086f68667 0x210a56bc919092d 0x9643184ad988b2)))))) (q (q (q (q (q (w 0x2b7620388c495b7 0x254424b8347112d 0x1bec3f689e7157a 0x225e37b86c90dea) (w 0xe5c3b5891310d1 0x100418f88c290d3 0x1bec3f684971232 0x2b7e1d686c90dea)) (q (w 0x10fc40882f50555 0x2b8e0ec8a9c95c3 0x2b9637d87ed1539 0x852573c24f04f5) (w 0x20da574c43f11e6 0x230c24e8aeb88da 0x1bec3f6849d87fe 0x1bdc36486f5083e))) (q (q (w 0x1124199844c95db 0x12dc26f85650236 0xf4c23a4333895e 0x128c24f838311ce) (w 0x108c37d86f907fe 0x112636486f5083e 0x10942118aed0df1 0x7fe04581fe88eb)) (q (w 0x62402483bb060d 0x49427d82728093 0x6261ff843e824b 0x2b82139c61d0c09) (w 0x5e41fc44af868a 0x63c0c983f8896f 0x1104207891489f7 0xc7c500440f887e)))) (q (q (q (w 0x18c2207c40f063f 0x27822b2c1d703a2 0x5444b28227140e 0x249c10488ca8d93) (w 0x278617e81ac922b 0x1154114833f0c75 0x278a19fc1ef08d2 0x278e0a1863b940e)) (q (w 0x1f7454982cd1299 0x192416688e6929b 0x1bda500c7dd1526 0x5bc45c4ae1884a) (w 0xe5c0f788fc9173 0x2bb6190885091fb 0x23a2577c7e10945 0xdb424b48e995da))) (q (q (w 0x1812576c24b07ae 0x50c5084af181fe 0x28ae11e8a2a95e7 0x1a3a4a8c9510879) (w 0x1cea57ac6c50f26 0x1d5a39ec73d1016 0x15cc0f4480b86ba 0x9ac0f08af483d3)) (q (w 0x150427b81ad0272 0x9da2b9c757071a 0x14044b5839100c6 0x13d43d884bd0a7a) (w 0x19f43038235153e 0xddc4ca4af58d66 0x8d454f84f50a4e 0x2bd4362868f0c32))))) (q (q (q (q (w 0x6b409c85730eae 0x26822b9c80b01e6 0x26e257ac235104a 0x2bd430c4af782ea) (w 0x1d5c02786c50d1e 0x20e22b9c0f30ae6 0x14432648398366 0x1864326c1b3046a)) (q (w 0x2bd63ab86c50d1e 0x15ce079857300f2 0x1c4a57cc3290895 0x14f44ca838d06ee) (w 0x9dc28085050a42 0x1b143478619046a 0x202c3ab81b115f7 0x67a2b9c0f30ae6))) (q (q (w 0x9b411681730272 0x12fc18d80f10136 0x240a7863a95fb 0x2c0640087a895ff) (w 0xed42264b0395fe 0x158c2c2807b0042 0xdd428484eb0652 0x1c4c243837d0fa2)) (q (w 0xc4417384410796 0x21ec1c887510612 0x15042af8571071a 0x1440d98afd0a52) (w 0x1d5c30c8b0300f2 0x98c37587370d8a 0x1374580407b901e 0x26a40ed4375901e)))) (q (q (q (w 0x1d5404d856289d7 0x13ac0af8909045a 0x14457e85290e26 0xdd403c81b10c32) (w 0x15cc03dc80b00f6 0x8ba1bac5a301e6 0x44003800d023a 0x14122b9ca59026e)) (q (w 0x6fc13b8751110e 0x1ce41188a1f0362 0xc2427584409017 0x21ec1c883cb0ea2) (w 0x14143b1853d090e 0x1e40d982770a06 0xd7439c85731016 0x442405c23101e6))) (q (q (w 0x221e1ba80c901da 0x17ca50fc3d51539 0x221e4438b01820e 0x6b2581c4230e95) (w 0x2bf42af4b0580c2 0x221c3914b078896 0xa141448354910f 0x46403e81e89613)) (q (w 0x466028859280fb 0x16fa0f4c3dd0881 0x2772585c5531522 0x264c39e49dd80c2) (w 0x264e24b862d07ba 0x264c2678357125d 0xae44c9492f92d6 0x184c0bf8a82961b))))))) (q (q (q (q (q (q (w 0x108c3084a838fee 0x1e42118686961f 0x2c4628d817502fa 0x1e24b3c967055d) (w 0x5d40be8b039606 0x32e06580ec9627 0x1ce458980b71326 0xedc3f34b1584da)) (q (w 0x13dc29b821d10f6 0x265430d85290a42 0x1254249832906ae 0x2c540f982090eaa) (w 0x41c2d180f303c2 0x1c4c1358619015a 0x3b21dbc8870d1e 0x16fa064c3b70192))) (q (q (w 0x9b403c817d02aa 0x1f6426e8007045a 0x32c24a43b78162 0x25407640cb8496) (w 0x32413580cb14ee 0x10241fc40c9910e 0x10261ee89508197 0x1362443c18314d1)) (q (w 0x1dcc4b54a698272 0x32606485f28ee7 0x1c8a58ac061035d 0x2af438e40c98192) (w 0x109420f84590e32 0x7e438f83290896 0x2bf4381855f03c2 0x1c3258bc1b300a2)))) (q (q (q (w 0x4242f94b198836 0x2af422783c29637 0x2c7e1ae85a0963b 0x9e2204c1d50811) (w 0x2c6c0644b219352 0x2c761e88b1c8193 0x154c2df844f1579 0x2c8e585839d1616)) (q (w 0x2c36028892f1619 0x246a592c3d9078d 0x1cf248dc4950696 0x51422781c50786) (w 0x286c3d48493155e 0x1e402781810306 0x7f405b8b0d125e 0x1a3c589880d03e6))) (q (q (w 0x14941ab891a83fb 0x1c4c0fe837b0eaa 0x3cc34785a3015a 0x7f6064826d06f6) (w 0x13ba48dc30d0a15 0x1d5c056835d046a 0x1c42277c6c50d1e 0x2c361c6892f86ba)) (q (w 0xdec0f081fd09dd 0x186458080f30192 0x10fc42c41fd84d6 0x165c05b81750322) (w 0x9dc18481b100c6 0x1ec429e8501071e 0x2b44d0821909ea 0x1b14136868f03c2))))) (q (q (q (q (w 0x8c4064837b01e6 0x2c040fe825904a2 0x14458f406384d6 0x6b429e8079071a) (w 0x268410c804f09ea 0x6e413b44ef815a 0x150403c850713b6 0x161c3e4838d15ea)) (q (w 0x3cc08384ef0cea 0x206c11880c906f6 0x5bc0b389bb03c2 0x7f4031820504ba) (w 0x18e13586190be6 0x29620dcc34b14ed 0x31c11681651626 0x92c4c084950926))) (q (q (w 0x9b403181b908fe 0x1ec2d140c98192 0x6e6083837480f7 0x1b142d1880b0ead) (w 0x3240dc80c5048e 0x17cc03181eb020e 0x18e3918b1b04d6 0x124c1a282cd06e1)) (q (w 0xf643ad40c5892a 0x75c22040c987ba 0x6aa0dcc31d07ba 0x9760ba81fd837a) (w 0xdd600481570ffd 0x16ba277c41f0e19 0x16ca405c831106a 0x169a40dc83110be)))) (q (q (q (w 0x2672418c61d0146 0x66c078483582fa 0x1504283831b04ee 0x7444464859871a) (w 0x125c1a38a7690bf 0x6b24cec3d1157a 0x6b24ddc1c30286 0x21a2459c1431166)) (q (w 0x34261486987a2 0xe7458544c3826e 0x1e640be846113b7 0x2bd603c812b14ef) (w 0x2bd405b82591325 0x2bd612884949327 0x264e4c98b0188de 0x804585c09101d9))) (q (q (w 0x264c1364b1b8c92 0x21c06b49938f5e 0x1f7423682011006 0x2c0401f82591106) (w 0x4c4c782009007 0x2c6e58d88e70526 0x25e40c583ff07c5 0xa4c004828d001e)) (q (w 0x256c23788e70926 0x2c6c09681311246 0x264c1b6836b019e 0x2da067c7af04da) (w 0x23124c9cb011006 0x256a58dc64912fa 0x264a4bec92312fa 0x1ebc03c880314ee)))))) (q (q (q (q (q (w 0x4ac0be89da9007 0x107c2f6499380f2 0x1e405b81b913b7 0xdac58d899312fa) (w 0x18c3d7826d1006 0x33e03180cf0222 0x200e1fa828f12ad 0x154a067c0cf04d5)) (q (w 0x255e251891d081a 0xc24189843f0e19 0xdec24d838f09d6 0x164c079812b12ae) (w 0x25f60648a5892af 0x6cc57e854112ae 0x3cc35985930232 0x125c24a880d00f2))) (q (q (w 0x1441948b0692af 0x6dc20f859d0e9a 0x7e40f0807901e6 0x16fa4c9c49508b2) (w 0x28bc1e8839b1006 0x264c53bc079081a 0x125423681f9101a 0x20344be8957092e)) (q (w 0x255e1258497020e 0x107c2128a030c25 0xd5c24b895712fb 0x16524c9c0790496) (w 0x264c501c6b5162e 0x18c03c80f312fa 0x92c1ab8497020e 0x24f42a94993819e)))) (q (q (q (w 0x167249ec541071a 0x3cc20f8afd00a2 0x1e407981b7127a 0x1034275843c836f) (w 0x203409581b714ee 0x1d6c42a85be836f 0x2964540816502be 0x31c1b5822d036e)) (q (w 0x92c406807912ae 0x3cc50181f9020e 0x264c083824b00f2 0x125a0dbc0cf00c6) (w 0x236425144eb92fa 0x13ac1b6891911ce 0x203403c81b70c06 0x9ac03180cf0496))) (q (q (w 0x744206843e836f 0x13ae4838553063a 0xaac46cc00f0a7d 0x154c1cd8803080a) (w 0x6e43ec893307be 0x125c0fc880f101a 0x24ce125849508da 0x203449984eb14b1)) (q (w 0x236448c49338496 0xe6c2a98803080a 0x29645408a6f0372 0xdb40fc880f101a) (w 0x92c116893306d6 0x18c49980c709d6 0x9ac06781b70222 0x239c2b682aa819f))))) (q (q (q (q (w 0x2c740af890e836f 0x125c1048777089e 0x1bdc44b87ed157a 0x11d438044eb8df6) (w 0x1782067c0cf00f2 0x8d44d08119020e 0x181c388867d0d66 0x1444d047ed81e6)) (q (w 0x225e3a08599046a 0x23dc46cc2f70c85 0x166c1ae823507fe 0x239a499c5a10b3a) (w 0xffc18484a310a2 0x192c3a7874900ca 0x8d442386e70e66 0x6cc028876101e2))) (q (q (w 0x109421188971266 0x149244bc0ad083e 0x16742cd835d127e 0x112a499c5a10b3e) (w 0x15641ff8329107a 0x13443a787490ea6 0x1443b080f1046a 0x108c44b89330366)) (q (w 0x112e3d780ad083e 0x1884401814d058d 0x9b43c483971622 0x128c10483831362) (w 0x1a1c1ff8881093e 0x109421186890d0a 0x3cc22587af083e 0x12c20a6c1e100f2)))) (q (q (q (w 0x259a163c7330c96 0x4f4193830d0622 0xd441a983910276 0x12e43dd8537043a) (w 0x2b44b584d3099e 0x162c33a835d00a2 0x53435b86ad0d86 0x5360f0807901e6)) (q (w 0x14f4242884b0719 0xc9e28185050ec6 0x15fc1ae82351072 0x17fc2fd844b8c2e) (w 0x18c0798107029a 0x1e406781e10fda 0x134611a85f0829b 0x8743d8850104ee))) (q (q (w 0x1886056819b033a 0x78431084d11341 0x7440eb80b68c43 0x176431085d48fdb) (w 0x1e4079814d0b9a 0xffc385414d819e 0x2062310c42309de 0x6cc2838afd0462)) (q (w 0x20f631080789007 0x225e3a783ff0e91 0x166a49ec41f0846 0x824abc59d07fe) (w 0x152c28484db0512 0x12041e783a10a92 0xdf418884a108b2 0xe343b8837b06fe)))))))) (q (q (q (q (q (q (q (w 0x200c29485410ae2 0x1094211895700a2 0x24f41e7c35d083e 0x136e4d88079107a) (w 0x108c35f83ff0d79 0xffc3084549883e 0x152e20f84230c26 0x41c4d8854909b6)) (q (w 0xfe226dc07901e6 0xffc2f6483d85be 0x107c21189b10bd6 0x18c03c81eb03f2) (w 0x5340fc81eb09b6 0x190a0a6c0cf00c6 0xd7411a84db863a 0x19f435986210e1a))) (q (q (w 0x25c24b3c41f0e22 0x17942584971855a 0x9aa2e7c2630b9e 0x8f42b9414d829a) (w 0x61c41e45e5848e 0x203c4648634907b 0xf3e1e7854a92fb 0x8a24c9c8ef093d)) (q (w 0x108c2f545e58bca 0x11641bd856a9407 0x178a53bc49f0946 0x2b45558595020e) (w 0x1ad4079867f0f9a 0x107c1ff871c95fb 0x7ac4d88b07902a 0x2c5e135807903f2)))) (q (q (q (w 0x1eb418e81d70311 0x205420f89070e3a 0x182458b8afc9637 0x33c03c8063029a) (w 0xd8c1b3891a80c7 0x29429e838d071e 0x20e455585050152 0x12141b3850a829b)) (q (w 0x294250876308b2 0xdec1bf837d0152 0x20e40a68aab0a06 0x1bcc36380f30b22) (w 0x181435886f10c5e 0x2a608385de814b 0x1bfc33d87c5014a 0x33c03186ef0e02))) (q (q (w 0x21f422440a580f2 0x1c0408884250dee 0x29403c80cf00c6 0x268a031c0630152) (w 0x130c1fb40a58e62 0x47411340a994ae 0x446003800d019f 0x2dc0fc85551361)) (q (w 0x1ee21b1c7af04d6 0xa9e15382a90712 0xaa628a84210a89 0xd9e098812b06c5) (w 0x1516136818708f1 0x1f1605b84c304dd 0x53248dc25115b5 0x1c141c0414d846a))))) (q (q (q (q (w 0x2b6e52c85e49347 0x1dce1ab87730571 0x2c7612c80c9092d 0xf445558231092d) (w 0x19cc3508589015a 0x1c4c07086aa963f 0x192594c063164f 0x25ac0d988c30612)) (q (w 0x46431084ef0e12 0x1c1431986cb0b26 0x1622032c4250cfa 0x158a595c05101c2) (w 0x134c1ab86a70f76 0x2b44b58b1f141e 0x19cc35286a10d46 0x108c0328b2b01c2))) (q (q (w 0x2b5403c841f084a 0x230c5178214963f 0x107c58387190e3a 0x2c7c38b86d1084a) (w 0x18c594807901e6 0x230c4fd89729653 0x10942a586130c1e 0x2cae30c89fb883e)) (q (w 0x230a594c0791652 0x1a8c18e8b2d87fe 0x230a597c6a50d42 0x18842778709063a) (w 0x2cbe59780e1084a 0x17342ebc7290bad 0x18c5948b31820e 0x2cce07087129653)))) (q (q (q (w 0x2cde3558b358c32 0x162259cc2351555 0x19cc2fe86a90c9a 0x1c4459c85928c9b) (w 0x2cee05680e11673 0x112a59ec3090c85 0x1822225c8a71676 0x2cdc326844b15fa)) (q (w 0x2b54594807901e6 0x229e0318b3100c6 0x1a4435980e10bfd 0x229e03188a715fb) (w 0x11b417b877f106d 0x2af41ff877f8f36 0x1a9435086a307a2 0x203420f84250846))) (q (q (w 0x1e4453824b0d56 0xf443844b2980c6 0x1f9a598c42509de 0x246259dc425083e) (w 0x1c2c3b58913051a 0x108c21284ef0e12 0x28fc23d844f01c2 0x124c063836b0452)) (q (w 0x92c4068b3b092e 0xf443bf447b80f2 0x16642cd8957157a 0x2cc23bfc80d0b3a) (w 0x2cee125849701c2 0x76a59fc0e109dd 0x279c0a582f709f6 0x1c243858b310876)))))) (q (q (q (q (q (w 0x38421184250c42 0x2cec063822d167e 0x11ee125807908f6 0x28041b582930a9d) (w 0x280640687dd08c2 0x11ee594847b114d 0x11ec59dc1070e51 0x2a14307447b9652)) (q (w 0x1e423d8b2a950b 0x2af457588c288f7 0x1094583871d0e32 0x10fa575c6d1083e) (w 0xffc47b804b05ee 0x2ca649f89628097 0x12c2595c04b0d4e 0x2cfe031869d0c46))) (q (q (w 0x76c11383bd10a9 0x4b40988209147a 0x284223bc49f08ee 0x29440544b418296) (w 0x12c23b8247047a 0x13bc31087090e16 0x38421184250e0e 0x2cfc59988a708ef)) (q (w 0x229e031807908f6 0x128c5a1c37b12c5 0x2cfc59d88a6968b 0x2cee552869a914f) (w 0xe8e1d183a10901 0x18440bf8b450c29 0x108c2a5817f8c1e 0x18042fa8607084a)))) (q (q (q (w 0x1864240c61706ba 0x18c56a807901e6 0x229c30488a708f6 0x11ee0af843c80c7) (w 0x1c4a453c9370d7d 0x19603c80ff00ca 0x10044be800f1231 0xc243cd88c3133a)) (q (w 0x125c2a083570ee2 0x1c2c032824b1006 0x164c2778b310e12 0x3fc37787070232) (w 0x19603c8423084a 0x134c25c88250439 0x540048868904b 0x39404980910402))) (q (q (w 0x166c2cb888104d6 0x14400ac59d0b32 0x1e42118425083e 0x25f61e88496926f) (w 0x2c2406f84fd04e1 0x20943dd81170276 0x98c056896b09a6 0x11d4275411781fe)) (q (w 0x3fc40c8231022e 0x9ac03c8425083e 0x13ac0be891a822f 0x133c4b584750df2) (w 0x9ac13681170a02 0x108c212841f01fe 0x2c44136411780f2 0xf4458e849704a2))))) (q (q (q (q (w 0x107c34282b90d12 0x5209dc079084a 0x107c49b813b022e 0x19403c8423084a) (w 0x45e3bf85a2802b 0x154c4408ab30a69 0x145209dc80f0eb6 0xedc138c73b1102)) (q (w 0x4ec13581eb133a 0x1e42118425083e 0x13ae125880d101e 0x13f628c88810e8d) (w 0x116427e8af908e9 0x7ac1db8271157a 0x4ec13584eb03c2 0x144401855f10fa))) (q (q (w 0x92c407880d022e 0x10942118065002a 0x3fc03c8063083e 0x1bbc056867c802b) (w 0x3fc33e8b3900cb 0x1d5c1ae8afa822f 0x1a1c49f838c876f 0xb1a275c7c90d12)) (q (w 0x140429b84eb1072 0x108c20f8263099e 0xb1e07f81b3076e 0x5cc2738141033d) (w 0x150413680df097e 0x187c33b84eb0156 0xedc163896b01e2 0x108c212841f01fe)))) (q (q (q (w 0x45e02881b3022e 0x5341bd88e50e01 0x19ec37f86fb0df2 0x45c36386f30c5e) (w 0x45e211841f01fe 0xdec2d189570945 0x2b41ae823510b2 0x45c2c885870b42)) (q (w 0x45e211841f01fe 0x1dc41e5840311fd 0x8f41ae84870ca2 0x1d443a58231048e) (w 0x108c20f807b0eae 0x14440185710a82 0x237203dc0ff00f2 0x21420a0cb0d0c42))) (q (q (w 0x119c473814d906e 0x264c24f84a31362 0x1ba43a788970e82 0xf3c57741738f5e) (w 0x1ec0a0817306ba 0x15042118425083e 0x3fc03c80511006 0x2b0c452801080f7)) (q (w 0x264c0fc83971542 0x1be438083ff0892 0x1ec37a86f70df6 0x45c2118425083e) (w 0x167a03dc079002a 0x128c1bd896310fa 0x16841ae85a312ae 0x16442c9858d0b02))))))) (q (q (q (q (q (q (w 0x1094211811700f6 0x5407f8079083e 0x1ee3f38496802b 0x45e55580ad0ba9) (w 0x14012809901a9 0x11b448582d10086 0x2c745808497092a 0x17b447285ea8087)) (q (w 0x45a04cc77306f6 0x264021411781fe 0x108c2f981170462 0x14407f8063083e) (w 0x542be801500f2 0x45a04cc0150bbe 0x17542be85df09a2 0x26600a80790132))) (q (q (w 0x17b42f48b2d0bd5 0x10c1ab87710612 0x107c21284230be6 0x200c2a0824b00f2) (w 0x10e07f807900a2 0xd741c6893f0be5 0x3fc2f885ed0bd6 0x200c2a08423083e)) (q (w 0x177c03c80ff00a2 0x5404c857d0086 0x249421d401580c6 0x1c2c18e81b9121e) (w 0x10942778b310e12 0xd5c03d40438846 0x146a04cc0ff071a 0x2a7c344868510be)))) (q (q (q (w 0x94413b85010f62 0xc2458e80990462 0x3fc1c6838f06ae 0x6740cd8425083e) (w 0x8c403d409980f2 0xa24194807c80f7 0xae44ca80ad043a 0x9dc03d811786ae)) (q (w 0x14dc28384f70a42 0x107c07f80990a82 0x6740cd8053084a 0x5f4591407b80f2) (w 0x266135826d016e 0x1a1a0a0c7af00f2 0x2a7c3448685165a 0x8c413b85010f62))) (q (q (w 0xc2458e8b010282 0x3fc1c6838f06ae 0x66c2118425083e 0x2620a0c079033a) (w 0x1ebc58e80999602 0x148413b8231022e 0x150429b850709ee 0x98c07f807b0282)) (q (w 0x1e40ce819b00a6 0x9a452984c280a7 0x24644a5849680f7 0x100414983ef0ca2) (w 0x6e4548843b0806 0x1f9c3a1874b063a 0x2da08bc7390ea2 0x1ee3d7807b0aaa))))) (q (q (q (q (w 0x506149828d0781 0x154c1b684050556 0x6e40648b1d0eb6 0x128c250846d00f6) (w 0xdec08b87af1246 0x66425c8a9e82e7 0x67e4b5876109a6 0x230a163c0ff015a)) (q (w 0x146c1c7c31d0806 0xb1c34486850d0e 0x109420f823104a2 0x26408b43b78846) (w 0x1dcc5568b1d076e 0x108c021817300a6 0x3fc03c841f084a 0x14e3d98a9e8087))) (q (q (w 0x26603d89070151 0x1ba08bc8af0a51 0x23bc24a417383a2 0x18b45808098876f) (w 0x2b7c37c40998f5e 0xf3e21284230dee 0x1bec57282510ac9 0xf3e20f8425079e)) (q (w 0xf3a25fc555087d 0x10e00a80790086 0x14e07f805304ed 0x1d243ab83ff11d1) (w 0x211c4c0874f0e82 0x6740298231046a 0x107c21284230336 0x24f4474405380f2)))) (q (q (q (w 0x10943a0841f0e9e 0x8d442389810eae 0x1e402982c70462 0x23a40eb837480a7) (w 0x1a3c163c3ff0312 0x1a243428687063a 0x1a0c20f84250846 0x10c00a807900a6)) (q (w 0x1bcc31784b08087 0x173c131804300a7 0x61c16f804c8087 0x19a2026c5530a6a) (w 0xc1428a85350246 0x29621bac05714e6 0x9ac18e81b902e6 0x107c21283750276))) (q (q (w 0x92c406880f00f2 0xdd603180150086 0xf3e3a18ab30f51 0x2c402d81551379) (w 0x1d0c3d484d1807a 0xb0c1d4883c89cf 0x5cc01f84eb801a 0x15c026831d00d6)) (q (w 0x14cc40783cf0006 0xc740b984ea879f 0x139c0018057009a 0x20741e782470a66) (w 0x1362118425083e 0x9c41ff839d1149 0x91c3ec89b10276 0x9ac1b181f903ee)))))) (q (q (q (q (q (w 0x1094211804d0a66 0x541ba8079083e 0x1e4200ac04300c6 0x2a62021c26b1102) (w 0x2da026c0070022 0xe5c2a9413b8412 0x5459341738eb6 0x18d4070862484e3)) (q (w 0x3fc5978b1e86eb 0x1e42118425083e 0xdd21e7c271002a 0xdd60098009001e) (w 0x22b2273c3dd092d 0x203457683df016e 0x89406c44eb8496 0xaac57682d1115a))) (q (q (w 0x246424b849508da 0x247a27ec24b101a 0x13f4508455f870a 0x4c4095855f1402) (w 0x13ac28f44fd8496 0x24645808497092a 0x2842275c24b101a 0x147e24b87dd02ca)) (q (w 0x284400680070239 0x147e40687dd0a3e 0x2a4a088c0b70221 0x8a4116820302ca) (w 0x147c08880e70186 0x30e1c2824b101a 0x44116816301a1 0x3bc0618091015e)))) (q (q (q (w 0xdd427e84eb070a 0x18c138824b101a 0x33a031c3cf002a 0x18c2eb40c38242) (w 0xffc26d4063802a 0x107c21186a50d46 0x19cc354835d046a 0x259a067c0ff0c9a)) (q (w 0x2b54067844b01c2 0x33e07f8079166e 0x1a84351835d1655 0x1a4c34c86a90d4a) (w 0x11dc03c40ef8c46 0x28f414988e882c7 0x1c2c18e818903a2 0x1c1c31084ef0e12))) (q (q (w 0x9da138c423084a 0x3841384327864e 0x3bc394807902c6 0x107c2128423164e) (w 0x2b5403180cf00f2 0x85200ac0ff002a 0x12c2031c32107fe 0x33e131872b0c8a)) (q (w 0x127a077c09301a9 0x2c1c5758099091a 0x109440a87190e46 0x54390871700f2) (w 0x58e0eb8a1e8133 0x2c6c5838aa9093d 0x2b455585950e46 0x5403c867f0f9a))))) (q (q (q (w 0x2c5c39141d788fe 0x1bc404c81d708fe 0x207431c4099802a 0x205438c84d11102) (w 0xb1c39141d7884a 0x1c6440a831d0e2e 0x1e420f84250e3a 0x5404c85e30f1e)) (q (w 0x2640eb878e84e3 0x2cec00a807904e2 0x100c0ca4015802a 0x5841e1409982fa) (w 0xfc06841d782de 0x9c600a861881a3 0x183a163c4250c1d 0x10942a5861311d2))) (q (w 0x1e3c2e68603083e 0xd7411a83270643 0x1ebc30289fb0c2e 0x416082857c864f) (w 0x127c25083ef0b1d 0x6eb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19948973277228446670512134),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,864786796234940447),(16,103375185313602399407587400),(17,8597119583838906024081),(23,127008760782983),(33,1094503915087945862),(36,4726373434563204072960972771655851),(37,76473524293741836458475694),(38,8412526040113757683728),(41,704570),(42,9150454355355390812312),(49,76473450479740094089019537),(50,100061598179351),(60,1425454),(61,1139541010403459240),(62,513446645296685062),(76,1085496715363352749),(82,1089970077414260850),(84,8707921674059747000488),(90,12215058583),(91,1026919683100868776),(97,7158165463545855164550),(98,1121530462466408600),(100,136904835449001),(101,1058458625931321514),(103,16107659376),(104,55616823422429918951276689),(111,14942272563556993196038),(119,65288783476248604570755222),(130,702640713217089569),(136,564559297605610791693488291986),(138,80273610948643),(139,1544764912113598486),(140,648567827518971919),(141,194620672491619),(142,873790146729820294),(143,873792345753075846),(144,873796743799586950),(145,124804368777350),(146,6711410722),(147,873793445264703622),(148,873797843311214726),(155,107214464712872),(157,1103507265045233832),(159,1751956333227466758),(160,15571148995),(166,72846488535441071161286850),(171,819750800968704134),(172,1035927981531660455),(173,599232499111751435999570624679),(174,1035927981128999046),(177,132506654679185),(185,133606770761902),(191,2821365511782837183431359504256932058826539038),(196,1139543212648169648),(197,1053937981860438154),(198,1053944578930204810),(207,1764730584649793254458840997609486),(209,100067437764751),(219,76473450448206100000424093),(220,136905372278929),(235,127008761127081),(243,1378133375436873746),(244,1121528812326486185),(250,34760011924705551143452694),(254,788225053955334286),(255,950361788171845811),(256,1089971177462849682),(257,1089973376486105234),(261,101716973584541),(266,9335115476167445512386),(267,9150404799260976144438),(302,842269349196734606),(312,1135012670891827265),(313,100065759379479),(330,8670987639222433071242),(331,14794739153262386675778),(337,9298280542513911234761),(339,16980418716),(340,1053968766440915078),(343,1468229558448218118),(345,936859786657513607),(347,69520909383212929630978182),(348,14564114486),(353,1053941280395296874),(355,15435423774),(359,26599578080260235488075790),(361,1085494518286459016),(363,3911160149773751246920),(368,128656552321162),(370,127008761110663),(372,824254950418882710),(373,1085463729074946190),(389,14564352146),(395,1026937277300359313),(397,3547423),(399,8892357580805304238225),(400,9335079357749355880478),(401,131955691233424),(403,76468137051739810523635742),(405,16242082003),(406,14228807826),(407,16242073746),(409,916111901088998416896095567906),(415,9335146997514868547765),(433,9335169496821240594600),(434,1117024664621293736),(435,1139547057717436589),(441,16644776088),(442,1139544862452703403),(448,30226576990133590396829762),(455,9187564045425672822929),(458,197919140020271),(460,15705358563),(461,16242229475),(462,16242262243),(463,136355079839911),(465,206716307021912),(475,1121515067021918389),(479,80273610948709),(496,1117024664621465768),(497,1080992019110232232),(498,1117020816129196200),(499,1117024664621220008),(516,5111783787105978287095069350920361),(519,616566985757421325704538464401),(521,1135039063399415980),(522,1080994218401956012),(523,1135037413930401964),(524,1135039063399170220),(531,127558852468871),(534,931027628072796158036596424736),(539,72846451542859436610936974),(546,93696068076206599713513494),(548,76473708765683969191231535),(557,13872496542212319518776),(558,106115154485408),(559,15435915350),(565,1121523865061171383),(569,76473598022154291630325941),(570,139104931725359),(572,76473708765688922161709228),(573,1085497268139008167),(574,9298276039463032750258),(576,76473708112582851002892318),(577,16644243545),(590,626472924403062546764371099842),(594,76473745654662473696542925),(595,1751936541212688390),(596,4464580488031405129753),(597,1769950939722170374),(598,13872496542762679066649),(599,72846193342493847952310448),(600,6711361570),(601,1139543210634641553),(602,1044962120431968425),(603,1062978718233125037),(604,3449143),(605,3481969),(606,3514655),(607,1085481871956377773),(608,837768498281513018),(609,1026919682631098536),(612,3449113),(613,3514649),(614,3547417),(615,3383583),(616,1040432129505370247),(618,828762948898177171),(619,9187573042176412975271),(620,1058448728514674830),(622,828762948495417479),(623,3187043),(624,3689727158896883679266),(625,6457108103609828458526),(626,96768768688267),(627,1121528812863422633),(628,106114617548960),(631,16106864687),(633,1094481374629412998),(635,3547447),(636,9335147005764091469994),(637,129206173704365),(639,80273610948638),(643,3547457),(644,3187015),(645,247613398103517356855681761286),(646,7545972555181855351556413193879634),(647,139104597450987),(648,3318087),(649,72544293951494368339001514),(650,1035908187906162790),(652,1089951383434608754),(653,819754099772031030),(654,136904701657289),(656,3383639),(658,284755528881373903497283764246),(659,3514711),(661,29319845736440270149992480),(662,27808651550416138681237526),(663,139104932995265),(664,3514715),(665,12550856885),(666,1080944184179867760),(670,3514721),(671,85771705991302),(673,1116972981198831736),(674,626472622208523624510198743179),(676,1139541010738053167),(677,139104126099486),(678,13318999627365622546498),(679,134156727894228),(680,9150670557827942441133),(681,16108044462),(682,15906332845),(683,3383667),(684,3416435),(685,1103483076057931942),(687,139101979648157),(689,12618090910408166268950),(691,1085489020191482032),(693,36574286124867380446691360),(694,139104395952333),(697,68915671624575129729958038),(698,4464634531228745654297),(699,9150639008432972570679),(700,76171219020309195453202601),(705,139104530170069),(706,12618090910408166268998),(711,134156727894237),(725,810742502202212376),(735,15705358383),(744,133605831123122),(745,284753715345052483775252078606),(747,12483526687),(750,8486322025257252274310),(754,68915671624574030218207382),(763,9298244509318241714380),(764,1053925882802675799),(781,34760233285634986286137366),(782,100065758928919),(786,837749804301860922),(788,864771402066083904),(789,9187573055923462799573),(790,1121523315305160857),(792,98967590600790),(794,80273610948698),(796,80273610948704),(797,7158165463547868733606),(798,64080595611984007657504902),(800,36573843362462369216593952),(801,596758433233301074223644999712),(803,11437373169657520111641),(804,139104933011676),(808,138550546104488),(810,1085463728604979342),(814,1139547609419415733),(817,16926990841650492131713038),(818,139104530170037),(819,596757225045801650684908077250),(821,1121523865061171369),(823,139104060121269),(832,106114214731921),(847,73146875099735434166681735),(868,8523269561548874842287),(873,1026919682631073948),(874,1089954680358510679),(915,1035926881885814886),(916,10469466143),(926,16108044518),(940,1026942225639678146),(941,16108011694),(942,16644522104),(943,1950155949793017888),(944,19647110820264355939139598),(945,3449209),(946,12618009843415447429145),(947,36574286156377732283760672),(948,102261024579615),(949,1094503917638443206),(950,126457864372369),(951,36574286124865180886564896),(954,3088695),(955,1135041812513890484),(956,1080943081916342302),(957,16107651184),(958,129205167079599),(960,15839617219),(961,106115221545133),(962,133603213631658),(963,11806425149669892284448),(964,16308986003),(965,1058439924568932382),(966,786491),(967,9664208929),(968,8965991420966902775942),(969,11437526296992653131814),(970,10551974489564368805902),(971,837771247731761298),(972,139104596893867),(973,1139543212648366288),(974,1044962122311065775),(975,559606930624056423382736355374),(976,1139543212648317130),(977,9334921798841869369497),(978,2892097),(979,1085473625417785504),(980,138548264124550),(981,1040432131049119914),(982,98967590600800),(983,2072805),(984,3383607),(986,19647073926779507122053142),(987,2810167),(988,16980418780),(989,3449175),(990,2810143),(991,1044962122311000233),(992,3088727),(993,16926990841650492131688462),(994,1026923531458674856),(995,1040432131183337622),(997,2892119),(999,1135013221050490926),(1000,14315123807345938333762),(1001,869297544836251801),(1002,16913399855),(1003,1135039060446183601),(1004,100616656593031),(1005,12550791341),(1006,1139547611231617208),(1007,1058448728581857446),(1008,1585388571379564576),(1009,132504104665263),(1010,1094504467595583658),(1011,1135044010932306022),(1012,1135013220848631854),(1013,1139547611231748312),(1014,8892357563211104788625),(1015,133603213615274),(1016,1085494517078286505),(1017,132504104575136),(1018,16108011715),(1019,16108044318),(1020,1044962120432017583),(1021,1040432130981970062),(1022,842269348726947979),(1023,15503745190),(1024,12550791307),(1026,138555110088899),(1027,102816149790859),(1028,74962293209726508034556072),(1029,1116992773347090489),(1030,16711983288),(1031,842274297670213779),(1032,132505715417264),(1033,116009685147786),(1034,15704899680),(1035,106114617442449),(1036,11806208971939372072977),(1037,1116998270905163831),(1039,7084382987553988771984),(1040,3039543),(1041,12550873269),(1043,9150454355355659141272),(1044,450396248902615046),(1045,1053944579265749130),(1046,8633913992245169733770),(1047,12550594707),(1048,819738700904062999),(1049,132504104665257),(1050,1085496717980688557),(1051,1085492868750647490),(1053,1139543212648317098),(1055,134705007132828),(1056,1094503917571096746),(1057,1139544862318485724),(1058,864757652734271518),(1060,139102986346675),(1061,16979501149),(1062,96218677321870),(1063,132504104657065),(1064,1085497268072218825),(1065,12953452601),(1066,1139543212648366256),(1067,139104932823253),(1069,7121285487299313131693),(1070,1396207697464320022),(1072,132506655146185),(1073,1026942225639629000),(1074,8855301946026721869968),(1075,74962293209726508034818248),(1076,5050921703014810272329389078659246),(1077,1116998273120706712),(1078,1139547061408850093),(1079,13872496542762007986201),(1080,1121515066820534441),(1081,1058442130840731787),(1082,9298280542513307254996),(1083,1094477526070509718),(1084,76473450479740094625972418),(1085,12987016787981636993041),(1086,16308986039),(1087,86321931649169),(1088,15772115083),(1089,136905573990569),(1090,6715398548333900587023),(1091,8670811983992216232071),(1092,1094498968359362743),(1093,828762948898046099),(1094,1121528813870252208),(1095,1544788004408262688),(1096,29319698144468883111936022),(1097,106115221397657),(1098,7626978365443625745080110658355225),(1100,35063091961364546388115530),(1101,15772115119),(1102,129207851638971),(1103,1544765462205054998),(1104,1544752266454679566),(1105,26599578134303431016497166),(1106,1085494518957400233),(1107,76473228997194221915807808),(1108,29319661219450040407744537),(1109,36573216146123571549315086),(1110,8486331036855090659496),(1112,35365286531782856464203842),(1113,824254950418858126),(1114,950360688727310483),(1115,1121523315976634537),(1116,1040455771153162409),(1117,1121523315976364201),(1118,1121529913046130869),(1119,127008761045127),(1120,1121530463808970968),(1121,1121528814205984976),(1122,139104933011692),(1123,133605831155925),(1124,101167352135815),(1125,5111783787408652626005323712725159),(1126,1121529911972389045),(1127,3579060207452397232153),(1128,1090000317876617386),(1129,11437373169657520209951),(1130,12655605966224877092920),(1131,106115154288793),(1132,596758433048833633486549483552),(1133,1094503917571219669),(1134,16980475997),(1135,100059517992991),(1136,102266795638815),(1137,12483739702),(1138,139104396075228),(1139,9335079443521531822237),(1141,12654903332112488210463),(1142,132504104591520),(1143,16443203765),(1144,14564352151),(1145,132506990485680),(1146,106115020071065),(1147,1094504467595583690),(1148,106114483224721),(1149,96768768655505),(1150,9335147005214604058805),(1152,1139543212648243401),(1153,1049465169229701263),(1154,1135039063264878779),(1155,15772115117),(1156,1094477526137757862),(1158,136902151168176),(1160,8929061901822569136274),(1161,132506923581645),(1162,5111783787408652626005323712716967),(1163,1121529913046163637),(1164,9187505488733100589209),(1166,139103993299117),(1168,1139547610493149365),(1169,139104932823221),(1171,9187577558973266985127),(1172,842273746773524627),(1173,1121529912375042229),(1174,1040428282691272873),(1175,1116946039942357079),(1176,1121523865061089449),(1177,2821381867934177215167263938204996969418637328),(1178,9335174030111171870889),(1180,869296444452053046),(1181,7084346957107501006992),(1183,139104396075101),(1184,1053941280395296815),(1185,1139547611231772898),(1186,1103514961828012178),(1187,1121529911972421813),(1188,139104597450925),(1189,102816753819818),(1190,76473745663680668939780273),(1191,5050894460773731803735194545209366),(1192,5111783787106126014170596113776812),(1193,76473561164708136510693570),(1194,571996609764109550677930729494),(1195,9335119933581074186256),(1196,1085496716772614289),(1197,139104932954293),(1198,106115154485424),(1199,873796744135131270),(1200,8966135548799832473746),(1201,156547503123621811077211596800598703620128),(1202,1040432681274695830),(1204,121509726724252),(1205,10551929453568162258958),(1206,7158124910807975280774),(1207,136902150955161),(1208,127004733939783),(1209,1139547611097038878),(1210,1085495067505270953),(1211,1085495065357689003),(1212,8523413684433464967302),(1213,1040450824424702118),(1214,1121528813870317752),(1215,1121523862913589427),(1217,11437499272096421175334),(1218,139104060088499),(1219,132504104665261),(1220,1121528813870399654),(1221,1139547611097211064),(1222,1121528814205796553),(1223,1139547611231699156),(1224,9298240006267967209642),(1225,139104060137653),(1226,12617969311018801094687),(1227,12886081569),(1228,9187577560622870315190),(1229,1121530463204548777),(1231,1135012666797334575),(1232,26296202859679909463449614),(1233,3431499767861029175362),(1234,8744810635517526139046),(1235,8412526042313250930856),(1236,12550807725),(1237,12550774923),(1238,98967590600734),(1239,9298280541963685331113),(1240,1139547061408858292),(1241,842272098110210078),(1242,864790096045736000),(1243,1099011913835569335),(1244,9298244509318241452204),(1245,824254950418817166),(1247,1094503917571063974),(1248,1094503917638443174),(1249,101716571013289),(1250,14832787602),(1251,6862977020473640075402),(1252,9335169526511208620205),(1253,1139539913509134509),(1254,1139539913509036205),(1255,1139544862251368620),(1256,76473561182699992212930731),(1257,1058470170803527855),(1258,1058448729185837225),(1259,1121502421899878560),(1260,1139542662825058485),(1261,16107405359),(1262,127005405601927),(1263,96768768532615),(1264,114910777696422),(1265,7158165463547868733609),(1266,1085466478122491934),(1267,1121528814205984944),(1268,100616521998366),(1269,1085496717980590253),(1270,130305752514731),(1271,16308986037),(1272,1067480117562171565),(1273,70729023428980979902275750),(1274,1053944579802652841),(1275,65289410570967669760229521),(1276,1121528812326559913),(1277,139104931405854),(1278,15704317982),(1279,136902151110825),(1281,15704752175),(1282,1094503917571219657),(1283,96768768655499),(1284,1121523315976298665),(1285,120960574971934),(1286,16107552798),(1287,1139547611231772903),(1288,8929061902373466046630),(1289,1139543208688459806),(1290,1085473625149415454),(1291,1121502422503882782),(1292,129208119345182),(1293,128104850071694),(1294,96768768458791),(1296,12550840467),(1297,127555698098265),(1298,70730536080009972552138919),(1299,16711983256),(1300,873801143792361606),(1301,65288746582760457151651976),(1302,14564303000),(1303,136905372827849),(1304,1085496714558021774),(1305,16175112368),(1306,75264635363083714307678358),(1307,9150666051479267508390),(1308,1040432130981437511),(1309,936845491261669521),(1310,8707921672960638042284),(1311,9187523484988258820246),(1312,4624869764775942602002249773301894),(1313,9150611980242568675448),(1314,1116991675178483832),(1315,1540294300922478614),(1316,1540364119910842390),(1317,1085482419967197336),(1318,8892389116999019921579),(1319,139104395952301),(1320,9335169527061702672557),(1321,130304678707373),(1322,109411608748178),(1323,124806650757288),(1324,8412557571359201657000),(1325,564559297457987292910505246854),(1326,106115221545129),(1327,136902151102633),(1328,103367400738063698075312153),(1329,1026923531660001448),(1330,129207784259723),(1331,1085463728873414798),(1332,1058448728514478119),(1333,896317493198766215),(1334,1094477526137757831),(1335,68915671629080378624761991),(1336,9335169523209788121261),(1337,101167351849095),(1338,136903225057464),(1339,76473265498816973340344352),(1340,824254950485901447),(1341,9298240006267967250602),(1342,1040432681274720431),(1343,15237528568874922598422),(1344,69823878640316744065187990),(1345,16309420062),(1346,62679277158430),(1347,76171514217785310546690228),(1348,9298280542513306992820),(1349,76171514204268461733347497),(1350,11437499272096421175318),(1351,1121521114201645228),(1352,75264524642109965081100456),(1353,1139547611231748280),(1354,102264782405655),(1355,79167052046361),(1357,133048558116923),(1358,132506721845393),(1359,11437373169657520111647),(1360,1094503914618151085),(1361,1121523315305357481),(1362,6442934303),(1363,1523808),(1364,16443154528),(1365,19647110815760756311769105),(1367,792729753027199111),(1368,828762947891437703),(1369,1040432681274515591),(1370,6863017558368784269427),(1371,74962256293718159898493070),(1372,704571),(1373,8633913992245169700999),(1374,1121530463808970936),(1375,9187573052624927580329),(1376,132506923409578),(1377,133605830836370),(1378,96768768655375),(1379,106114684526745),(1380,579425760714622238660811366566),(1381,1121529912375124149),(1382,1085473625216540847),(1383,9335137998015349260457),(1384,76473450448196202784989341),(1385,1040455770549117094),(1386,1523798),(1387,75264192587193745604542617),(1388,1139543212648267893),(1389,68915671624570731414888598),(1390,1139547611231772845),(1392,15435743279),(1393,132506721984657),(1395,136902151151776),(1396,9335137998564903895216),(1400,53332085841953),(1401,73146875104243433854066857),(1402,1121530462130839705),(1403,623994626214584604382704558251),(1404,13651113095329869389874),(1406,12886425664),(1407,828762948562706567),(1408,1139547609419391129),(1409,16913350830),(1410,96768768655495),(1411,1139541009530355759),(1412,188022327369750),(1413,120956816400531),(1415,15703859230),(1417,138551015874731),(1418,96218677297287),(1420,16107003994),(1424,106115422945453),(1426,1121523314097201318),(1427,16912957471),(1428,23112682199975860042493872367523314543485629251616),(1433,16911917087),(1434,2064443),(1435,2064570),(1438,596758430023418982762189094944),(1440,73148535320217816925634729),(1441,300828722160736996942196257151435705434144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2075525,get4 s2075525 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2075525 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e21c2c9851361 0x542fd8015064e 0x2bc27f432784e2 0x7e40c385e50162) (w 0x26c21e7c7851542 0x27ec1e7854b1326 0x1e430c87af161e 0x5419385fd002a)) (q (w 0xf3e12c84e6864f 0x112e12884650929 0x2c3c13880630311 0x180c30686130afe) (w 0xc9c0d981b50362 0x121a031c01500f2 0x1452193c23506ba 0x2bd223bc00f0026))) (q (q (w 0xf6424944db88e2 0xdac04a80d489cf 0x13ae20088c281ab 0x3400380110a69) (w 0x78c194844c89fb 0x27ec19084808a3f 0x10403543218c1a 0x5419080788903)) (q (w 0x9c4031826315aa 0x114c045879680c7 0x7fc229427188a2 0xa3c14a41ff88a2) (w 0x182214ac293001e 0x49200ac063002a 0x5600a86270d6e 0x18e1f983ed09f1)))) (q (q (q (w 0x1272092c4650925 0x63c261432187a2 0x1c6c210871888a7 0x1ee03d89b0893b) (w 0x1aac27cc0e10c31 0x1d1429787488acb 0x1e8c13c45818e96 0x17960e78a568b9f)) (q (w 0x55e51b800702ad 0x273a2bec0fd0af9 0x2dc56145f18262 0x18be3e988928c43) (w 0x44609b80110221 0xcfe234833f0941 0x1a9a326c57d0b99 0x235c2f946699536))) (q (q (w 0x1a0e59081dc8cf7 0x1942379c7290b99 0x107429a46f5839e 0x4ec24f47178a2a) (w 0x10fa394c3ff054e 0x1034574472b862a 0x1cee5198a430dd2 0x1d1613e81091405)) (q (w 0x280c0e788f51281 0x1d1600a80790e8a 0x23d408486f504f9 0x1d163a285528deb) (w 0xe6c16c80491581 0x2a447a84690712 0x6243cd81cf147a 0x127c1a583ab106e))))) (q (q (q (q (w 0x12614a83ff0946 0x17cc00a87450dea 0x2a600a87450092 0x26c20abca5702ad) (w 0x55c0c781930fca 0x95c20f875b0e5a 0x23d4084889304fa 0x2a43a2801500f2)) (q (w 0x127c16c883e82af 0x7740c984fb0946 0x95e13d8279021a 0x2a403c815713b5) (w 0x4243eb827c82af 0x55c054801511ea 0x1e8a054c1570be6 0x55e08488930fe6))) (q (q (w 0x241c14ac72904d5 0x2a40ab85ea8deb 0x1ca600a80790846 0x5439481570de9) (w 0x11a44e741578152 0x18c4e546f58262 0x2b1c03d87a309f6 0x18e47a896f1126)) (q (w 0x18c48387a304ad 0x2a400a81570aa6 0x4243f9862e80c7 0x1e450180a9002a) (w 0x18c2f9407b8aa6 0x18c483865082af 0x5405488f500f6 0x94c419406382ae)))) (q (q (q (w 0x107c12988930bda 0x18e00a806300f2 0x1ee12188930b99 0x9e40e782950091) (w 0x108c2f582431126 0x18c121889300f2 0x95c2a94049802a 0x18c12188930092)) (q (w 0x90c4194049802a 0x2a600a804900c6 0x57c23580c70459 0x90c13c827b02d6) (w 0x14fc43e854482af 0x1ec0ab85d7101e 0x224c3ec812b025a 0x5403180490486))) (q (q (w 0x19ec03140498152 0x128200ac049002a 0x18e2378049818a 0x1ee07f80f90b65) (w 0x169a054c0e10b61 0x19220abc0ff0206 0x170a12bc461018a 0x17142db85c10642)) (q (w 0xc8612484e6852b 0x128c473831910a1 0x107c2a486bb0d7e 0x1ae435785d9084a) (w 0x4452b862088d7 0xb9c19889a289cf 0x14dc1c8838d0622 0x164c45580f1099e)))))) (q (q (q (q (q (w 0x46636580a10232 0x4400680070c69 0x15ec0e685aa8a7f 0x28422a2c0fd01f2) (w 0x15260a583d91526 0x18862e680f90b49 0x9ec13c81d9021d 0x29c40258a508c5f)) (q (w 0x9042f485eb0da6 0x10944ed862f0476 0x65c00a82a70846 0x9144c589da8097) (w 0x21c52a404b8096 0x1d6c1168227078e 0xa9e0ea815f02d6 0x18be53880e10d49))) (q (q (w 0x65c2a984ef03ba 0x14dc3f041dd883e 0x3c43a384cf11ca 0x28449980510ba6) (w 0x46608c87108c6b 0x54241833f0c69 0x1ebc0884635832e 0x120c31a81188cf7)) (q (w 0x171a08cc197002a 0x16d42dd85c31652 0x5424181190b52 0x1bda08cc33f032e) (w 0x19ec19f81190892 0x42c15381dd039e 0x108c212827b04f2 0x4660cb8015083e)))) (q (q (q (w 0x18bc0eec72d09f9 0x107c0cb855309de 0xb0c1ff8a76867f 0x29dc39d4449948a) (w 0x120c22481cf081a 0x8ec120833f002a 0x108c0cb81190462 0x2d0c48e404b8096)) (q (w 0xd7c153867b0e9a 0x95c27786450dbe 0xa54486858100c6 0x9144c58475144e) (w 0x108c212819708fe 0x17d40bf4119883e 0x181c30286010a96 0x5408c84830096))) (q (q (w 0x12e2118425032e 0x9042a28a150c25 0x3cc13d827d0476 0x54235841f0096) (w 0x42c47c404b832e 0x1a94070870c8233 0x95e383853e82ff 0x197214ac4c101c2)) (q (w 0x165c026433f847e 0x11ae41182608893 0x13f6420819111ed 0x9e229fc2e10565) (w 0x17ca153c241054e 0x14cc32845458216 0x1c022a5c279039e 0x1a0a2c0c5cb06be))))) (q (q (q (q (w 0x65c59b82790a96 0x9b22a2c27b0a8a 0x151411d86511626 0x65c00a82a7166e) (w 0x74c08589d6854f 0x152e085827e8a8b 0x18be07e81010b4d 0x18bc2bf80f90af5)) (q (w 0x179e2f386d28aff 0x394075834d012d 0x12c15386c4869b 0xa060e682808097) (w 0xf7c1b8462f8216 0xf7e54987dd118e 0x174a31ac4250e85 0x4c4528464580a2))) (q (q (w 0x1a0e1ff8a3c8cf7 0x21da369c0e10d45 0x241c52b47078056 0x4b45a0839a8e53) (w 0x1d1607685d68e77 0x1dc61a4834501d9 0xfea3b9c12d1681 0x1c52d477f830e)) (q (w 0x80a3cbc00d026e 0x118449347a39092 0x1f2610482028f67 0x8a4116815f14b1) (w 0x26e23e6c7af04f2 0x1f5e09581d507aa 0x15f42cb88f50099 0x2bc445404d81fa)))) (q (q (q (w 0x20344658a108afb 0x22b40ad8a108b2f 0x200e21185c282b7 0x203e0a5816b0785) (w 0x207614782df0185 0x20962e2835f0df5 0x1a5a2fcc5f90df1 0xdc2419c5b106be)) (q (w 0x84c418483987ae 0x198658386609063 0x28fa41ec52f0cf5 0x4b4545483f847e) (w 0x2660e880989083 0x2aaa404ca331011 0x9242a440fb81f6 0x103e099840e8a93))) (q (q (w 0x2452423c80d1195 0x4cc5684859901a 0x1026297840890bf 0x1522445ca3312a1) (w 0x28cc2574549825a 0x103e0e8840e895f 0x130a204c12f0811 0x15b423941918322)) (q (w 0x63c0c544738942 0x225e13a804a8adb 0x1942228c29108a1 0x2c2436348af8482) (w 0x1f7e0a187de9197 0x28da46bc1f70241 0x10743a148e982a2 0xd7434d48f78ea2))))))) (q (q (q (q (q (q (w 0x21c05946978d2e 0x5443ff86c891ff 0x1d2c21087429217 0x24564f48610921f) (w 0x246e3a384210e7d 0x1d0222fc45f0df1 0x1a8237cc7490842 0x17aa48ec6a30842)) (q (w 0x1c2a48fc5e90842 0x166a492c7090842 0xa9c338459b80a2 0x24de0968af29267) (w 0x24f6352841d0d41 0x25060ee841d0e4d 0x1c724a8c9f3034d 0x259e3a786fb06ba))) (q (q (w 0x9fa34bc6970d51 0x90452e496f8382 0x261607e887a9303 0x262e05980131451) (w 0x1d424c9c1750985 0x50c503499d883a 0x1ec0ab85fe9347 0x1b1407f86189363)) (q (w 0x9b40bd8a62937b 0x9ac0fb811e82f7 0x107435d49e984da 0x27ee532873c93e7) (w 0x14e428387630859 0x10ac320442d8a82 0x10b62168391085e 0x19062ec80ff0b99)))) (q (q (q (w 0x280635d80ff0c1d 0x280e31480ff09fd 0x1e2503c4210d79 0x281c35d4a118b7e) (w 0x28562128708940f 0x1aaa50fc11301d1 0x7144d14a3d927e 0x18d631a80789347)) (q (w 0x28fe0e28143034d 0x1c24521c42500f1 0x295640089e894a3 0x183a045c08b1169) (w 0x1d7c2a048b593fa 0x41608285d88ebf 0x2aea2ecc4250e81 0x59c4c949fd829e))) (q (q (w 0x252a52dc1ad035e 0xea421d4a5d8316 0x22e43b94a63874e 0x9ce41882728ee7) (w 0xf441e1815f135d 0x6042ee48319522 0xa4400989608bbb 0x4cc32849618526)) (q (w 0x206e40d867494cb 0x18224d2c9a5087d 0x15fe2bf85bd152e 0x29c638d80ff0d79) (w 0x29de30380ff0d65 0x2302538ca710c21 0x29dc3814a8b88ca 0x13ec178856694ef))))) (q (q (q (q (w 0x2b9c3d642ed85da 0x2a5e1ee89308acf 0x21c612a887113ad 0x2a6634088f50ca1) (w 0x25ba4ebc1c113ad 0x19042f1496f84a6 0x2a6e1ff88f28c83 0x15fa4b4c29f12d1)) (q (w 0x2b1e0798aad902e 0x190a568c10b102d 0x202c13b4adf846a 0x2ba63d788e695cb) (w 0x9b40f98175016d 0x20042794aeb84d6 0x2bb60a38b2489e7 0x47a12fc10904bd))) (q (q (w 0x3fc30b4aef8302 0x3fc2fd4af38e42 0xfbc24f4af58cfe 0x2c1e0b3894c95f7) (w 0x2312586c3dd0875 0x4e40d442f585ea 0x3c410d81b1009e 0x141c18d84f704ee)) (q (w 0xf442068a868353 0x29e2543c9e7157a 0xf743354a798056 0x114614984508cd7) (w 0x9ce30e82730bf5 0xb3a01ac03514d5 0x1ef41aa4a6b81ea 0x2c3e09e868e8f7b)))) (q (q (q (w 0x1f8a588c02d02b9 0x93c4d34b13849e 0x240c0d54b1784aa 0x20bc0594903834e) (w 0x93c3d789929637 0x264e13c89ff04da 0x17ba58ec10b0bdd 0x5d40ca4b1f8212)) (q (w 0x2c8e106825a832b 0x12523d2c7a50721 0x17ba592c23f0ab6 0x59c49b4b299126) (w 0x8fc2ad8abc9657 0xc00580b28ab7 0x8fc10780c4965b 0x3ae1a680eb01ca))) (q (q (w 0x1fe198807f0a15 0x83e19c80750a15 0x223219cc46d1181 0x2062285c8c30326) (w 0x100c4f347a58f4a 0x27403a80bc965f 0x94c12680a480eb 0x34606880a4813b)) (q (w 0x6b2598c1890ea9 0x53c26c4b39860a 0x2cfe4118a5a9677 0x4825a0c5630d65) (w 0x2ca5a1cb1500be 0x7dc08e4b4594f2 0x2d1e1168229029e 0x1ad25a4c1510791)))))) (q (q (q (q (q (w 0x8f4114404b8096 0x125c53a83709697 0x10f40e28167002a 0x266c2204b4d87ba) (w 0x24641e7499b87ba 0x11bc3378494969f 0x2d4e47784a096a3 0x1ba5aac9730c2d)) (q (w 0x4b43bb4b578396 0x340038a4096b3 0xbaa518ca311483 0x130a4bbc1bf12ee) (w 0x8525adc25904a2 0x16f2219c4990866 0xf440a04b5d8c8a 0x206e405881a96bf))) (q (q (w 0x11025b0c7810db9 0x24d41ce4b6387b6 0x24d61ee87eb116e 0x1c205851d0c79) (w 0x230c52b8011001a 0xeac23788370a16 0xce41e88141126a 0x1c15443399182)) (q (w 0x11bc31ec011001a 0x125c248840d13f2 0x24d6531879b0876 0x298c20683ff0c79) (w 0xaa231ec93507ba 0x3400384c31076 0xf745318a570022 0x6fc5084b65926a)))) (q (q (q (w 0x23141cd883b16cf 0x18f421f8b65031e 0x11bc41184948c7b 0x26945084b658c7a) (w 0x125411f83dd02ba 0x24d421a863d08de 0x28420aecb6507fe 0x125411f89351206)) (q (w 0x4c45b2818d08de 0x10d40ae80030c7a 0x24d431e8b5107fe 0x24154415d8672) (w 0x1e0231ec013001e 0x2d8231ec63d07fe 0xffc15449038842 0x103410a49039206))) (q (q (w 0x179c31e83190266 0x20dc47388568bcf 0x179c3d788578632 0x179e19c815d0c7a) (w 0x59c42a8857123d 0x20dc23683dd0932 0x5742f3863d025e 0x208c2eb44998672)) (q (w 0x11bc4b988570866 0xc6424c8131026a 0x5760ae83390c7a 0xce61ff87810429) (w 0x10ce20682ed0945 0x126604f80f70f69 0x278a2f3c1e111a5 0x2841a8463d8492))))) (q (q (q (q (w 0x5e40fe485786c2 0x247e44d807883fb 0x1c249ac31d087d 0x177a5a8c059007a) (w 0x82e079827b0416 0x82c31881d304f9 0x1bc2105c0f311f2 0x82e10586b115e2)) (q (w 0x164437880fd0c09 0x94c449420b8416 0x2b5413180528b23 0x177e1ea844080a7) (w 0x125a092c24f0249 0x9e2318c4911646 0x2c440d34893849e 0x24643ee4af18356))) (q (q (w 0x234622188d09623 0xf12591c1531629 0xf160d6844105f6 0x11025b2c1831075) (w 0x1d9a1cfc39f05f2 0x10fc21d81b10796 0x2bde57b826c8ecf 0x22525b4c2650899)) (q (w 0x158a44ac5010ad2 0x1f2e1af83910f96 0x20a25b5c8e50d1d 0x3c405f8075002e) (w 0x1afc568801480eb 0x3fc2ce85ed0b8a 0x17b638e80fd01f2 0x79c01083af0899)))) (q (q (q (w 0x37c25584ed0a2e 0x29c055899501c2 0x161415e832906a2 0x2ae3708a54814f) (w 0xc05540df829e 0x2ac3708b468157 0x1cb40308a5a83cf 0x2ac0fb853503d6)) (q (w 0x1fea055c0df03ce 0x1f6c0ee402f805e 0x8f412381dc83cf 0xebe4ec8478857b) (w 0x2ae06f80ab045d 0xab437d8361059d 0x1cf452d83c7009e 0x1afc3ef861301ee))) (q (q (w 0x774120816702de 0x171405582230e5a 0x37e411874f057a 0x37c11f824903b9) (w 0x2ac110826681bf 0x222206fc0df02ea 0x24240a888130732 0x262a0eec1810306)) (q (w 0x6040158535015e 0x203c39e42238156 0x1cb40d6822714b2 0x37c0ee839d02ea) (w 0x9b411181830156 0x2ac0a8873c8157 0x181a055c26d0306 0x37e2c2835300ca)))))))) (q (q (q (q (q (q (q (w 0x77635482350d21 0x1ad2111c9db00f1 0x1034404407b80f6 0x216c3c142678256) (w 0x12ae3db8a8c857b 0x21e40ae44ed86a6 0x14d616683e28a2f 0xfea396c79b0ea9)) (q (w 0x287a3dbc2df030a 0x2c742cf4097812e 0x73c0ea80a48fbf 0x20a608389f69027) (w 0x216e0c4816b0f35 0x60c0d5815f09b1 0x262e41182789113 0xc1a4ecc5210ec9))) (q (q (w 0x1ef44b549db87e2 0x1d6425747bd815a 0x27de0df80b6895f 0x29560f58a3f034e) (w 0x145628a89030fe9 0xaa421289d30cb5 0x48e1478123075a 0x89409187ff08ed)) (q (w 0x1cf2090c1f70242 0xe74229880f038a 0x7e426c8aff14f2 0x484539822503d6) (w 0x1ea091c221101a 0x16f4304807b81ee 0x145c3a144779362 0x1d6c21289130cb7)))) (q (q (q (w 0x48c110880d0012 0x4842df81f90736 0x32441a80068feb 0x1fd403c49038eb6) (w 0x186c38141238246 0xe723fac71f0de2 0xf241e383d90e52 0x8940f581f90246)) (q (w 0x15ea090c1210066 0x2d04358412386be 0x28440c08a548e53 0x8940908221101a) (w 0x8940fc839d1312 0xb7443c897c9363 0x20ec1ff83f90736 0x3c0fc89b1030e))) (q (q (w 0xb76110880d0242 0x2da4d8c9190165 0x2a241ee8a559356 0x20340fc81eb05ba) (w 0xb7639e81210442 0x5ea412c8250e39 0xb741e188bb074e 0x7e41ce8121044a)) (q (w 0x1d420bdc1211102 0xf745444225933e 0x299452a42dd8492 0xb760f581f905ba) (w 0x7ac11682490ca1 0x2a0442c48bb82f6 0x7e445d821f101a 0x87e16e89ab02f6))))) (q (q (q (q (w 0xb76406824b144d 0xd9e590824506cd 0xaf61b382bd1265 0x9b41f7880f0eb5) (w 0x1f340bd838508f2 0x2604120884f04f2 0x7ac0fc87af016e 0x1f3c1538367857a)) (q (w 0x22bc13c836703d6 0x9ac1b382bd03d6 0xe6c1fb873c854f 0x89c53e87e30342) (w 0x11a4337895d0412 0x1e0c08842bd893e 0x8c422c856a86cf 0x90c2418ac706ce))) (q (q (w 0x128c1bd82bd06ce 0x90e3d78981093e 0x72408e8a370e2d 0x269c006813714ae) (w 0x1c22006c0070022 0x183c31f86f7014e 0x232c20e84310e7e 0xc2429085570976)) (q (w 0x28dc15985370a76 0xfc41f788e7071a 0x29e4539810f0906 0x26041fe83a90162) (w 0x25740e381b101e6 0x7bc22e822d0136 0x90c3f182090be2 0x8ec113884906f6)))) (q (q (q (w 0x30c02f8872814f 0x8242f884d5014e 0x29e11d82270fc6 0x259c37d85250e19) (w 0x26c07980a70e9a 0x1f8c0f7845d045a 0x8ec113884906f6 0x3c3ff8514814f)) (q (w 0x8ec26a80a70012 0xa3c14d8512814f 0x126c07642bd8526 0x8a408780830422) (w 0x7b606181ed0afa 0x29c0a884050e79 0x2604006823b0fc6 0x1eda1b3c2430752))) (q (q (w 0xfc625084690736 0x84407180c1021d 0x30611483f10936 0x3040f7839b13f5) (w 0x7b40a88367082a 0x53c3f181a1057a 0x8ec4ae81c7014e 0xea44c0800d08ba)) (q (w 0x101c39e400d8486 0x90c00689f1081a 0x34153875c801b 0x24dc402863a801b) (w 0x19440e081430482 0x3060f78b4a814f 0x1aac03c800d09f1 0x38e1538079001a)))))) (q (q (q (q (q (w 0x24340cb800d0e26 0xa9c3b481ed8376 0x7b430481ed0e06 0x8461538aa683db) (w 0x21cc0f7839d11d1 0x8ec0a88a7d164a 0x6844c8873c8483 0x28d44ae839b001a)) (q (w 0x2594566820903de 0x8440f6822d0452 0x107438642438476 0x38c1b3c709057b) (w 0x38e0e48211032e 0xfc60cb841d0fd1 0xcfc23780c70091 0x1241f887428093))) (q (q (w 0x9e4121823b01c6 0x17c12040498476 0x4b426e80c70252 0x1b240e484d50486) (w 0x8ec02481510ffe 0xf9c1b282b2818f 0x38c06280ec81c7 0x20b43fc83c907e6)) (q (w 0x2cb45a28a730066 0x135409682a70166 0x29f410382090392 0x71c12180c7021e) (w 0x1240a887ff0d92 0x12611d827b0476 0x7b412282dd0221 0x3405340c78092)))) (q (q (q (w 0x12410881ed054e 0x344c080c6801b 0x1e444b8210801b 0x208c261400d801a) (w 0x23c4495404982c2 0x29e0f788cd0456 0x2af2063c05f12bd 0x1b82071c23f08ca)) (q (w 0x28c1a940ed96be 0x17c20f6c35f021f 0xa7c170421191de 0x5ee0bd822c8457) (w 0xe32016c02d0e0d 0x5ec113423b86ba 0x9060a4824902f7 0x1e20c8c3a90321))) (q (q (w 0x2ec03d42438f0e 0x91611e857c80f7 0x2d3a153c0090a29 0x28cc257412f825e) (w 0xea65318866867f 0x102210ac7af0429 0x4dc52043f184aa 0xfde5af8868826f)) (q (w 0x6aa03fc28900fd 0x3c15343fd8306 0xfc609583f0854f 0x2aba204c131150d) (w 0xf641cc441580c2 0x117646a83508863 0x128223cc35d0ad5 0x11841eb82ab05ea))))) (q (q (q (q (w 0x126e42285fa85eb 0x1f12257c1b11589 0x135632884bb8f5e 0x22e40b0844f045d) (w 0x144e31085e2889f 0x13a228ac849016d 0x11ec1e1453b8212 0x5ac496447b87aa)) (q (w 0x54130456b8f7e 0x15f600687c70452 0x6ba2f8c17915e1 0x184a31dc82d02ee) (w 0x542bf45ed8bda 0x3413081108d93 0x1c1e57986c28dc3 0x19ca38bc49b0c2d))) (q (q (w 0xc2428541dd83ba 0x46427486c88f0f 0x5ac21d46c981e6 0x2a6c19c47c5887e) (w 0xe645128ac88f9b 0x2c3c3a147cf8256 0x172c44a87508fd3 0x21160e289f6901b)) (q (w 0x257c0c28b43035d 0x259453e8151015e 0xfd40c883fa909f 0x21a64f986be87eb) (w 0x8f412284dd0185 0x1a14056860e8187 0x21ce0e3889289bb 0x199e1a287590ccd)))) (q (q (q (w 0xfd2082c1050bc5 0x265a449c397116e 0x7a244bc0f312de 0x100458641e9838a) (w 0x119445e89988803 0x169c11c8616915f 0x22e60e289e2916f 0x26b244bc8970afd)) (q (w 0x11da45dc1bd0386 0x1c240bc0f3102e 0x3a4069875900ba 0x180c3068091105e) (w 0x13fc02c80688123 0x22ec32088010122 0x173c0798817007e 0x186409588bb102e))) (q (q (w 0x9f423b4059825a 0x72c3fb406981e6 0x9b2034c89b00d2 0x1fdc13181970f16) (w 0x226c10840d38396 0x2d4404880b88423 0xc7c02088291456 0x18341c188e7067e)) (q (w 0x84407480930c06 0x18644d9809301a6 0x3cc03480590b9a 0x16619485748083) (w 0x1a6352841b0d45 0x122048c2350ecd 0x118444140498f5e 0x3a61b0889481a7))))))) (q (q (q (q (q (q (w 0x8b2108c1d50bbd 0x1aca18fc14b089e 0x5ea19fc5bb0466 0x5bc1e3444f8296) (w 0x1e22bac14b1212 0x142426245cf9112 0xcd401d808f055e 0x20426480bd017e)) (q (w 0xd8407888ab09a6 0x6c26480be8077 0x198c078803b09a6 0x6e11b8361013e) (w 0x2b6a01dc24b1565 0x110c151408185d2 0x1ec422283508547 0xbcc44642af8a42))) (q (q (w 0x20dc5b1433593ce 0xe0c2c144c98556 0x160e3eb85e48a13 0x522f2c2710929) (w 0x29a4348460d95e2 0x1e54070821b009e 0x121a3b3c31b09ee 0x15042b883910856)) (q (w 0x1b0c33a881b0ece 0x1e2e20f80790b66 0x1e2c18488a70d89 0x15042b88391090e) (w 0x206c36183690ece 0x16cc33a809f00f6 0xc243cd86c48ecf 0x1d9e3b386b28f17)))) (q (q (q (w 0x1afa40bc04f0cc5 0xf2c362879b0856 0xc241b48571090e 0x15c6160820e8857) (w 0x2fc05e821b003a 0xc6c26684f70f2a 0xe441c682e70856 0xda431386ad0d6e)) (q (w 0x86a03dc09f00f6 0xc6c27b8795033a 0x1d9c03c807b0a82 0x19d436185b3013e) (w 0x2c1c4ff407b9036 0x10ae13587ef016e 0x1d9e2308b110189 0xaaa414c24b1561))) (q (q (w 0x1e6a417c8db140a 0x106c35e48a78672 0x89c06287a29177 0x3423b47a382f6) (w 0x23c620d86be91b7 0x12a486c00d15f9 0x257603c8933801a 0x25744afc0611675)) (q (w 0x2576006890d0c52 0x281a4c0c42300f1 0x3443e839d05ca 0x34314890d12ba) (w 0x26460f5826092bb 0x8bc116803d02da 0x1b201ec00d006e 0x1b20b6c26d0ada))))) (q (q (q (q (w 0x1ee428a456d8fda 0x267e172873c8f73 0xc14f82cb0a7d 0xb2e1ae834e853f) (w 0x284229fc00d132d 0xe741728b67160a 0x904117887714b2 0x554508487785ba)) (q (w 0x9aa43bc877029e 0x48600188770242 0x21de172887d0739 0x1b82090c1210e7a) (w 0x29b42ba886b14ba 0x109c17283a7073a 0x54001800d056a 0x48403c85bf0dc3))) (q (q (w 0x21141b187389357 0x23240f5873d1172 0x29fc28043638012 0x2b0c48d892508be) (w 0xd8c118822104ee 0xe640d880050136 0x264411742218906 0x3411088b3168e)) (q (w 0x53c0d680090006 0xd8e3d787388443 0x88405880818102 0x53c58a887702ea) (w 0x257409089ab00c2 0x48629f8003000a 0x8b4117816f14b1 0x5bc2354221874e)))) (q (q (q (w 0x257c00a8427001a 0xf543a8422f8242 0x8bc4648a59070a 0x1e40be83ef083e) (w 0x257c1728427074e 0x4840aa82b5137e 0x1bc45ae8608845f 0xe162ca87030e3e)) (q (w 0x2a3a117c22f04d9 0xb94117817b120e 0x240a117c12102aa 0x1c550845f8736) (w 0x11ae120817b047e 0x117e43e823f08bd 0x7ac4e58835108d 0xe6c22f88c914de))) (q (q (w 0x117e16e846b10fa 0x124c0f589cb0eed 0x23240bd849714de 0x1c41a875a88d7) (w 0x9041cd846b047e 0x8fc550800688d7 0xb7422f846b14da 0x10f40b9445f8482)) (q (w 0x7e4561878507de 0x117c435881f000a 0x8bc536800d002a 0x1702235c12112be) (w 0x1bdc39f860f0c8a 0x120c21285990e12 0xc641f682b28e73 0x2b0c1f283e11012)))))) (q (q (q (q (q (w 0x11ac435816f103e 0x1ce40168a6d03f2 0x1e400a822f08be 0x3429f812112be) (w 0x4863b6802d800a 0x1c442e48a610c2d 0x1702117c6ff0ea6 0x215c16342b3884a)) (q (w 0x148444a42c78652 0x109439f42c7858e 0x285457082c707c3 0x257415988db0906) (w 0x1d6c2ec8003000a 0x5443e80790242 0x1bec3e5870c8243 0x107c3fa874d0b8a))) (q (q (w 0x5bc2ba822703c2 0xc741b288db0906 0x134421380790612 0xf404d82e50726) (w 0x48415a805b02aa 0x2274370403d805a 0xad4172803d060e 0xf6016805b0242)) (q (w 0x1cf2090c29f07cd 0x26ec32a8121084e 0x16c01e814f110e 0x272c0b6403d805a) (w 0xc18b840f10b2 0x9c1cd805b0012 0x216423689268243 0x5b418e856c82db)))) (q (q (q (w 0x7ac013805b0242 0x29b40bd88ad14de 0x9e01e8241005a 0xb840368029060d) (w 0x103c41a87ed054a 0x7e41cd875b063a 0xb402d80030012 0x904013823f000e)) (q (w 0x294c49a4029807a 0x1c014875b03a2 0xf41208027047e 0x241c1ce4027805a) (w 0x5ec547826b03f2 0xf4013815505ca 0xb942128726804f 0x9c09a83a50266))) (q (q (w 0x9e01e824100f2 0x19540bd8a8f133d 0x9c0a7888704ba 0x9e016805b007a) (w 0x9c4e382dd000d 0xa6030814f0006 0x2a4c089834d0be5 0x5ac0b38b2b1376)) (q (w 0x9c002800d0052 0xa6030814f035a 0xa411f897f044d 0x19c072402d829e) (w 0x2c941728534807b 0x77c01e830707e6 0x1840d68b15001a 0x89c1038035025a))))) (q (q (q (q (w 0x287a01ec14f047e 0x3401e8655018a 0x89c1038209138e 0x8fc030814f105a) (w 0x17cc01380030052 0x7bc10487a3005a 0x14014823f044e 0xa60a78829029e)) (q (w 0xf44213402d802a 0x109435286a1007b 0x107c3bd405b883e 0xf4013802900f2) (w 0x1b6002869e807b 0x256408980eb0be5 0x1401e800d0b7e 0x396016802900f2))) (q (q (w 0x1c072840d1189 0x3964648a6303de 0x212402dcb3500b5 0x3943e48203018a) (w 0x1e401380050292 0x3ae464802d0052 0x143e487a300b5 0xb40148079004e)) (q (w 0x25c2f941139192 0x2a4c23182ef070e 0x6e41ee899b0f8a 0x3ac08980a701ca) (w 0x3401a8a73060e 0x16a002c02d000a 0xd60148079004e 0x574206848f0875)))) (q (q (q (w 0x8fc1248007006a 0x16fa002c00514c6 0x289c18a84250cb6 0xb401480790012) (w 0x1d6a002c005007a 0x1601e80050052 0x1772003c00313f9 0x2192014c00300be)) (q (w 0x5bc51b402d825a 0xb441e340358786 0x16e058806c807b 0x1b6413882304f5) (w 0x25e3cb8a571311 0x29e1ee8975092d 0x2c604f8b1f0b8d 0x1f0a072c41f0cd9))) (q (q (w 0x144006868b10a6 0x1a2c05888130b3e 0x7840798615001a 0x19b4072874d03e2) (w 0x27433185c68163 0x204c3f9827f0462 0x34345841f0e9a 0x3f438f40eb80a2)) (q (w 0x19b42cf80b101d6 0x2c60f8861503c2 0x27608688f90139 0x43404e828101a1) (w 0x74c2a585ee813b 0x209a068c281014a 0x23e400680a504aa 0x2c404e8b1d01a2))))))))) (q (q (q (q (q (q (q (q (w 0x21604381f1010a 0x2af404ec41f0e99 0x12e410e813d0e7e 0x34345866d09a6) (w 0x34602887de8163 0x3cc006868b0cc6 0x2c406880f081d7 0x1d4c079809f128a)) (q (w 0x185413d80eb046e 0x814345866d03c2 0x2c600680850402 0x171a068c2b50a31) (w 0x80410280b11652 0x216135800d010a 0x19a2058c4230e8d 0x1d52042c70f010a))) (q (q (w 0x1bf2075c37b11ca 0x6c4598410d8daa 0x1d4c1e8872c8227 0x141c08982770472) (w 0x1b04081838d0a82 0x19b405880eb010a 0x274336831d07c2 0x5743aa409d8cda)) (q (w 0xda43a980e50e9a 0x2762e3809d06ae 0x25f43cd8b5903b5 0x22341e8850b157a) (w 0x1b0411882390ea6 0x1cfc2118747010a 0x25f2058c66d084a 0x207c0ed8abd16b2)))) (q (q (q (w 0x22341e8850b0f36 0xcdc2a6839481d7 0x3ac3a98485090e 0x14143b1853d071a) (w 0x43405888190a06 0x1b8c184830d0622 0x1b042e381030e5e 0x1d3404e859f010a)) (q (w 0x1cfc211874701ca 0x1e92058c66d084a 0x436081823906d2 0x3ac18a85170ea9) (w 0x1cfc058810d0ea6 0x1cc421184250e8e 0x1b042e3866d0dca 0x1d3404e859f010a))) (q (q (w 0x21600a871f01ca 0x1a9a04ec3690859 0x7141e240b19136 0x1362072c3d5028e) (w 0x86a075c0310056 0x94456b410d846e 0x106c072874c8227 0x5d41ce8747014a)) (q (w 0x43a090c0850306 0x5944a8410f86c2 0x1f340c441498256 0x3843ed86a6829f) (w 0x14620aac0850e1e 0x246c09089dd03e2 0x201c44d826d04d6 0x1c3c07086a7010a))))) (q (q (q (q (w 0xe740d083c28243 0xf220b6c89b04da 0x6840f8839d01a2 0x9b413588011136) (w 0x48404280e10d4e 0x714052870f01a3 0x6860908155010a 0x57c0b58305078d)) (q (w 0x34435380a51112 0x106c3a3870f01c2 0x55404281a10e9a 0x38405840a58242) (w 0x214052891b0e1e 0x6ac18183fa810b 0x2c610287c6814b 0xf02042c0850c29))) (q (q (w 0x34644683d105f6 0x2cb2090c16b0969 0x226c57e4155847a 0x6860068657001a) (w 0x76e23f841b0f3d 0x884514880f13bd 0x1abc486817514b2 0xe743ce81510d72)) (q (w 0x77e00686570342 0x340ef826b15f9 0x77c02f87fa83bf 0x29aa100c00d0cae) (w 0x1ac42d985ff06c2 0x26d41008129015e 0x28dc0e581bf0b16 0x2d2415686af0d86)))) (q (q (q (w 0xbc2b58151034e 0x1fec02781a1073a 0x76c006865703be 0xe7435e83ad0426) (w 0x23c2017c00d0342 0x25943e38205108a 0x1ae40ef81a7005e 0x68435e865702a2)) (q (w 0x68445d402f801a 0xbec3fc41db801a 0xf4412480970a16 0x28e41a941df81c6) (w 0x77c3618361090e 0x1d8c3dd81db0d7e 0x16cc07a80f109a6 0x1ac404d80af0462))) (q (q (w 0x18a40fd87c714fa 0x1ae4030805f0bfe 0x162c017800d0cae 0x7bc42240f5801a) (w 0x1af20edca7d1216 0x77e00681a111e2 0x1f1c35c815503b5 0x77c0e289b503de)) (q (w 0x3d40d687fb031e 0x3432b802f02a2 0x1ac419288aa82ab 0x55441689b70bfe) (w 0x83411e86c30b66 0x76c0e289b501c6 0x1fec0d6818f03be 0x195c0a886b901ea)))))) (q (q (q (q (q (w 0x342c5802f0342 0x20b459f890881c7 0x3d6027800d0d72 0xbc07a818115f9) (w 0x38c02787fb02a2 0xbe00681a10cae 0x1af432b81cb11e1 0x23ec017800d0342)) (q (w 0x3432b8151005e 0x38e0a48440805f 0x340e480551371 0x5264df808481eb) (w 0x5561be837f0fa1 0x16aa0abc1570b79 0x6862a2811915ce 0x6941358b050f21))) (q (q (w 0x1240d6826d0302 0x60613c87db04da 0x9a44e187ef016d 0x7843318602834b) (w 0x1240d6826b009e 0x1ebc3e985b7034a 0x9f407982790462 0x1260c0800d0cf2)) (q (w 0x1ebc024812b15d5 0x1fbc23489d08093 0x7240e081bb0976 0x226c4e740498092) (w 0x70425d88ef0392 0x5844f084408303 0x208c25d41a582de 0xebc13c81a503bf)))) (q (q (q (w 0x9e44c9826d0306 0x1263ed80490302 0x20f4136817d0aa5 0x118402a41818092) (w 0x9b40068799031e 0x154024801480ab 0xfbc21540558302 0x23144e78a0f1286)) (q (w 0x14bc02a87af08c2 0xb14090875a8303 0x124297849706e2 0x27fc0b581670696) (w 0x69623780550976 0x27fc0b3816b0925 0x80602a81a50976 0x69410082050189))) (q (q (w 0xf0c3ad41a584d6 0x2514005818b07de 0x27fc0b5815f04d6 0x128c49184bb04da) (w 0x14bc0c081a50942 0x62e02a8049001a 0x1a120d2c0490eb5 0x340248079084a)) (q (w 0x62c006806c8403 0x81e0248a428407 0x2b8c13c816f03bd 0x81c2cc41df83b2) (w 0x6960d2805503be 0x6e028801b059d 0x694212860f0e82 0x120c101807901e6))))) (q (q (q (q (w 0xacc02480530316 0x696100804900f2 0xc24108851504d5 0xe341c8868906f6) (w 0x3c4267853710f6 0x161c08085fb110a 0x69402a80490f5e 0x342d78053042e)) (q (w 0x107c32941018316 0x15408081df0d12 0x3433f800d0092 0xf1a080c00d04e6) (w 0x13d42938353055a 0x77e13581e10432 0x9e4118816102de 0x12411141d383a6))) (q (q (w 0x7644c5410b8216 0x9cc0e984bb0216 0x62c02a80530906 0x42e08081a5001a) (w 0x181c02c884b0a49 0x74e2d38b550c12 0x11640288957093d 0x80602c85d30846)) (q (w 0x6e100801b0b25 0x6c2d086450e21 0x158c02888a08037 0x6c100c5bb0af6) (w 0x124029807903a6 0x4040d283ad00aa 0x120c214810b01e6 0x74e4f780850316)))) (q (q (q (w 0x9e4118816103bd 0x74c25d81d507aa 0x694080805500a6 0x200a0e9c18b0906) (w 0x16b20efc1d5159e 0x23bc28742039006 0x16b40ef84bb0406 0x12402981d30146)) (q (w 0x74e08081a500aa 0xca42dd83610e21 0x29220efc35306aa 0x2832101c5bd0146) (w 0x2702103c1d30092 0x75c13c815f02d6 0x1544f784bb072e 0x80420f801a80ab))) (q (q (w 0x14c2a98055010a 0x74c07981a5075a 0x3430e818b0906 0x81c024810100f2) (w 0x340c5806d0216 0x183c20e86128037 0x1b620f807880ab 0x6e02480150035)) (q (w 0x4ea080c7b1098d 0x85421f410b8756 0x20c4092839c8277 0x2120c5c00d07a2) (w 0x97c3f941a588ae 0x34098812b130e 0x23cc10a41d38a5e 0x50436c41d7887e))))))) (q (q (q (q (q (q (w 0x806507894c8283 0x150a103c01b0ead 0x82602f80610f12 0x106c3a080e50e9d) (w 0x288426142118842 0xe7439a87490422 0x17c03085430412 0x82644d826d02ea)) (q (w 0x1f6c3b3801504b5 0x295c250849f0822 0x6060c083a50526 0x16ca108c1e900f1) (w 0x285c13d421582ae 0x15fc36481a101f2 0x9ea0d0c0f30c42 0x26b210bc0f304aa))) (q (q (w 0x17400a404d809a 0x70c0de81368443 0x88e12388b8837b 0x22ba120c7e50109) (w 0x7bc042425d872e 0x7ce0f9808483df 0x21212fc4650109 0x1154042426988d2)) (q (w 0x9fe1cb808484fb 0xe72140c7910109 0x1184042429f8886 0xb1e23380848567) (w 0xcba167c4430655 0x7e404242dd8886 0xb96231808483f3 0x2120fdc1fb0109)))) (q (q (q (w 0x110c1cd42fb89ae 0xc462218874861b 0x21218ac8cd0109 0x1dac042432b8c56) (w 0xcde2e88084865f 0x2121a6c8c50109 0x24ac04243558a9e 0xe1e463808486c3)) (q (w 0x2121cac4431221 0x245c04243979332 0xe763c480848737 0x2121d2c44310d9) (w 0x110c33d43af88fa 0xf863c28084878b 0x21021f2c8050109 0x2a4c042440f8886))) (q (q (w 0x109e4a380848823 0x212215caa10109 0x1f74042443b8c92 0x115e47e808488ab) (w 0x21222fc8bd0109 0xfdc0424461941e 0x118e55f808487ef 0x212232ca830109)) (q (w 0x9c4042417382e6 0x7fe0ff808484e3 0x2121bac3750109 0x1bd4042446789fa) (w 0x11ae221859688d3 0x2120adc44302b5 0x1ecc04243df87be 0x123e221873a88fb))))) (q (q (q (q (w 0x1dca25ac443126d 0x13cc04244bb8886 0x135e43e808489a3 0x212279caeb0109) (w 0x2a2c04244fd95ba 0x14664b080848a2b 0x102229acb070109 0x110c59544098886)) (q (w 0x139e27380848a7f 0x212021c0430109 0x11440424543931e 0x152e3f5808488a3) (w 0x2122a6cacb0109 0x2704042454f93de 0x49609280848ad7 0x2a222b6c58f0109))) (q (q (w 0xbd404245758886 0x162e449808485eb 0x2122c7c6650109 0x34c042431f863e) (w 0x1426284808481a7 0x2122cbc7670109 0x110c1c24599905e 0x8be221822e870b)) (q (w 0x21202dc44300b5 0x110c0b6459f8bca 0x76e0ed808482db 0x212101c4430405) (w 0x112c04242018402 0x30606080848887 0x2120c0c1810109 0x42c113408584ba)))) (q (q (q (w 0x976098812d041a 0x2dc52b83a70785 0xf0e0958578874f 0x6360988b530319) (w 0x1c0a09ac13508e5 0x2c64385444b925e 0x1a222bcc0e108e7 0x1a3a2d0c6870836)) (q (w 0x171e33a85ad8036 0x16bc33f80f90bf5 0x19fc07e85fa8ba3 0x9ec08c89388bbb) (w 0x17742c38af50cea 0x9ee07985d10baa 0x1af22c3c27f0ad9 0x41421187490122))) (q (q (w 0x214403c883b11ce 0x7440e781bf08a6 0xeac22c81d7106e 0xacc23d8269058e) (w 0x25e442281948ba3 0x2dc004828d0a32 0x2dc25185d1032b 0x6941d5826908f6)) (q (w 0x1a6c0ee8478834b 0x12240ae428d8d52 0x9ac28c43ab887a 0x99c0eb8293032a) (w 0x4cc095813103a2 0x84c3f98997081a 0xa9a0cac3c501e6 0x10a40ebc01301da)))))) (q (q (q (q (q (w 0x11ee51788e684cf 0x263400a825b14e9 0x99c42f82ab037e 0x4cc09581310abe) (w 0x103424f846d0a5e 0xe240e884b284cf 0x127c2368267020a 0x14bc20682130946)) (q (w 0x6fc5484105832a 0x1d620cac12b13ce 0x4c15341d183ae 0x5740e8850b08f6) (w 0x10340998429149e 0x28420ebc3c503a3 0x532133c1d11392 0xa440d2414d8532))) (q (q (w 0x75c24f82130526 0x5340db41a5881a 0x14240998267034a 0x1aea0a6c40d03ae) (w 0x90441b84250122 0x114c03c82410bb2 0xfa40a78b61037e 0x4cc0958131029a)) (q (w 0x116428481d1020a 0x74c20681d7093e 0x53614d83888123 0xd2c0a689690275) (w 0x73c20684a3093e 0x5dc272413b8122 0x4ac0ba8af0829b 0x10cc5b0851682ef)))) (q (q (q (w 0x696206813307d2 0x5720e8c7db00f1 0x15441d5843f12a6 0x10945b08079037e) (w 0x17a420681330842 0x25a425141d38122 0x6541e8829f114e 0x74c1e2840d0266)) (q (w 0x15da099c0910426 0x6fc176813b1302 0xd2c1c482f1087e 0xd3404884a3093e) (w 0x1d2209dc133081a 0x14c40a898108f2 0x10fc0df813b06f6 0xd2c1c482ed05e2))) (q (q (w 0x128c24f834d08b2 0x103408280910266 0x4ce5008718820b 0x1b4209dc40b0e55) (w 0x3e004800f1406 0x65600a82210ca9 0x26b20e9c3d70a95 0xb144bd41d792de)) (q (w 0xa4650d813684cf 0x2a32149c33d059d 0xa6e33f869b0146 0xa9e4c188210a3d) (w 0x50614c83e70281 0x14dc1f5855716d1 0xca411d89630a56 0x60c14f429986ba))))) (q (q (q (q (w 0xbb644d8014859f 0xcca178c09310fd 0x14f42ac839106ba 0xd2e0f184f509e2) (w 0xaaa1a6cb010d55 0xcd61b78b5f066a 0x1652017c04b005d 0xdec22e41238246)) (q (w 0x13dc14d436f8a4a 0x230410680968537 0xe260e281bf12fa 0x149c29e838d0405) (w 0xd7c55484948757 0x288457743c586ae 0xb3c45f43eb948a 0xf5c18842cf9646))) (q (q (w 0xd7421643118542 0x280c31c440d846a 0x135a219c99700ae 0x128430c447b85ba) (w 0x2714505832c8913 0x1f0424344b38112 0x22dc04e44e586a2 0xc5c183409d8c2e)) (q (w 0x1d1425944f180ae 0x11ec1968343138a 0xd8c278447b8112 0x1e44c0859a8967) (w 0x154607f86be89e3 0x15de1ae888f06a1 0xd9a191c323060d 0x3ac2cac93d01c2)))) (q (q (q (w 0xb840a484890eb6 0xac4e283410646 0xc4001832d054a 0x22405c803305ba) (w 0x167c43342a588f6 0xac18383f313da 0xd8c01980310292 0xc8e2bb875c85c3)) (q (w 0xc2421c84910e46 0x2c540e4899705c2 0x3ac018809b13be 0xa8402983250c6a) (w 0xd0415288430616 0xc40a489c5065a 0x22405c803305ba 0x153c22942a188f6))) (q (q (w 0x277c58a8abb038a 0xd8c0188003002a 0x2e405a82a50542 0xa8604482dd08f6) (w 0x36a152c8eb06a1 0x2aea170c5f3020e 0xb82001c0030a9e 0xb8619b82711092)) (q (w 0x19c19180e70c81 0xb841f983070612 0x540de8443038e 0xc0758aa706c6) (w 0x544ef8b15037a 0xb741a183410542 0xac18589c5065a 0x2d40188033004a)))))))) (q (q (q (q (q (q (q (w 0xc9404d80b900a6 0xe1b1847b0112 0x164c359833f1555 0x38449240258cfa) (w 0x384034402b923a 0xaaa019c4730063 0x15c25982db0902 0x1ed202bc363062e)) (q (w 0x1d0c36285cb027a 0x1e9a033c2250d1e 0x14ec4d3408984a6 0xd8c15540b986c6) (w 0x461b1801081cf 0x1d62075c36310f1 0xd8c48c413d86c6 0x2de1b180b6837b))) (q (q (w 0x218a0e3c363106d 0xd8c4d3422586c6 0xa861b18a6e84a7 0xfda155c3631501) (w 0xd8c2b942db86c6 0xb861b184c285bb 0x13ca088c3630221 0xd8c518432386c6)) (q (w 0xd061b18b5a865b 0x139a09bc363026d 0xd8c19c434386c6 0xfce1b18b168673) (w 0xc5a1fbc36308a5 0xd8c28b431786c6 0x114e1b187968873 0x26c217ac36305e9)))) (q (q (q (w 0xd8c264447b86c6 0x6de1b181b68903 0x165a244c3630ccd 0xd8c2cc44b386c6) (w 0x13261b188a68987 0x44a04bc363012d 0xd8c0a7411386c6 0x76e1b181da829f)) (q (w 0xcd2148c3630521 0xd8c1c4433586c6 0x436051810c86c7 0x1263918049154d) (w 0x13421c4c5e704d5 0x140413b81b113ba 0xe621c4c3890f62 0x15c405f42f585ea))) (q (q (w 0x2a12273c2e7017a 0x13ce03c8981084a 0x126c45b805b109d 0x8c423f86030bfe) (w 0x1fdc01c82d28a2f 0x9cc2a084cd017e 0x169c24383cb0ff2 0x22d415885390ec6)) (q (w 0x1fe411b85fa8073 0x22d4158803907a6 0x1f2a01cc5a70fee 0xb4e2d3860504e6) (w 0x42429d88f503ad 0x1e3a2b8c5cd03af 0x25cc30c40418082 0xdec49186188ae7))))) (q (q (q (q (w 0x279c0c585828aef 0x384365418b9062 0x8cc13288d28b07 0x13440e2841484cb) (w 0x128422c84470646 0x260434986eb0ab2 0x2c24070837b0a46 0x1b2c36380ad0a5a)) (q (w 0xa0c14382850c02 0x9da143c2890516 0x14b603c82330336 0xd7c1c6893f0dd5) (w 0x1a4c44d80150b6a 0x1b2c14386db01c2 0x2b458485210a6e 0x2e400a42878d8e))) (q (q (w 0x16d447a81d902c6 0x3e4356858d0bb6 0x2e614380ff01fa 0xf544968a4d0f7d) (w 0x2e605c86ce850f 0x8d413b81b1029d 0x165e44d869287ab 0x18020d4c1a90a51)) (q (w 0x148407440b98172 0x13642c186928b33 0xa143de804f0b07 0x160c300459b8512) (w 0x163407e86ce8b07 0x4e42cd858300ba 0x232c29484f7153e 0x160e3638601015a)))) (q (q (q (w 0x1b2c2c6c0e10c01 0x1a4c5b286ea8b37 0x160c21286588b3f 0x1b5a2c1c0b90dae) (w 0x1b1a2e8c0b9084a 0x17430088970f7a 0xa141fe8af1009e 0x60c05c82130512)) (q (w 0x1b9c21c86ea8427 0x84c0e486ad046a 0x174432c81831582 0x39a109c5830506) (w 0x166c34943fd85ca 0x1b6a109c2130b07 0x2e436b82130842 0x2e420f86de8173))) (q (q (w 0x107c32c42138cb2 0xa1416545d18dbe 0x166c2cb42cb8512 0x2e436f841b0db6) (w 0x260436d40b98426 0x2e426b86768427 0x166e20184b68b2f 0x166c1fd8a3f14ad)) (q (w 0x176e0e281ac8bb3 0x115c41d83f70311 0xd5222bc27f114a 0x3ac1cc85dd870e) (w 0x1a4a2a5c54b0566 0x163636585970b1a 0x1edc1a18301138d 0x118c5a4845f07ea)))))) (q (q (q (q (q (w 0x1742180c15104fe 0x16d4125896512fa 0x26c1ab835f0dce 0x1b1c465834f0596) (w 0x2e433b8289050a 0x1b2c070859e850b 0x109436f86db0cb2 0x1b5c300841d0842)) (q (w 0x27a2165c58d061a 0x9c141845f9102 0x84c2c180b90cee 0x149c1424213832e) (w 0xa2c0f0844d0aba 0xb2c367858d0512 0x9dc25780f08507 0xa12144c5070636))) (q (q (w 0x26c11882890a52 0x3fc14187c714fa 0x1b3c00686ad0c02 0x196405c867702a2) (w 0x1ad205cc2cb0426 0x472109c7230036 0xa0e14e833703f6 0xf4416d878b0f95)) (q (w 0x1afc35e86bb00f6 0x1ac420f8981084a 0x19d404f84770d6a 0x1acc2d980790096) (w 0x1ee0a385da8097 0xa161ec82490ae9 0x39a055c0ab0d49 0xa8408f428b88e2)))) (q (q (q (w 0x9e20c3c18702fa 0x8c440b42a187e6 0x14ec3c181ab0b76 0x38437982a102f2) (w 0x5e412942a183c6 0x118c13f8085014a 0xcde09585f08597 0x11cc384846300f1)) (q (w 0x10a4386841d09de 0x10a61ec856a87e7 0xcbc0af82f90bbd 0x1c2a226c3dd0ad6) (w 0x197c528844d0846 0x1c4a211c3f30e1a 0x22a41568aed0a96 0xbcc381812f0b76))) (q (q (w 0x7a421e867d0612 0x1acc21181c50c7a 0xfcc38683f107ba 0x11da179c6ef0d9a) (w 0x277c2194217842e 0x3640418015035a 0x125c0b8816b01b6 0x3cc095887105f6)) (q (w 0x3a041c21704b2 0x1c418b800f8026 0x225c0e1803f00ba 0x544eb801501e6) (w 0x3cc10b808306d6 0x114417a8354807f 0x34c159841106d6 0x1344034407184b2))))) (q (q (q (q (w 0x1ffc15a846501c2 0x57c0e2873d15da 0x2ce4576408385e6 0x26bc39e40d9828e) (w 0x54038808301b2 0x4f458585f280e3 0x4740de82d9056e 0x50c0a2851906da)) (q (w 0x22240c284970822 0x9644268a1b035a 0x20e00a807108c6 0x7a4038846311ed) (w 0x36600a808305fa 0xdac0d38afb0a85 0x36406982b308fa 0x96404182fd03d2))) (q (q (w 0x20e00a807108c6 0x20c0e2853511ed 0x1c600a807108c6 0x20e04d822d04e5) (w 0x20441f8829d06e1 0x1d6a06cc1d50cd6 0x3644ff815f0852 0x9e206dc19700e2)) (q (w 0x47606c82550402 0x36c08e8a5f0ce1 0x3642a940db80e2 0x36e52f80db00e2) (w 0x4761ef84310821 0xdc409ec3450875 0x4740b080d304ce 0xe1c2a1411d80e2)))) (q (q (q (w 0x51408e8398828b 0x4f4069411d81a6 0x57e0cb8172827b 0x57c03c8afb1385) (w 0x4f41b882cd0822 0x11440a2811d01d6 0x1c406982b3145a 0x24f4070846481a7)) (q (w 0x1a3c0518066823b 0x4744ea86710b96 0x34c029803f05e6 0x123422884c301b6) (w 0x1a3a033c071145a 0x19c42e587e90c8e 0x19c21e83ef034e 0x1c451683970986))) (q (q (w 0x5bc11880d300a6 0x1234228816702c2 0x9cc1a940678f62 0xf1c156852100a6) (w 0xd5c03880670732 0x12342ee816102de 0x2fc16084e080cf 0xe44051837f06fa)) (q (w 0x1cdc39185cb071a 0xfc17980b90c9e 0x8c4069805300e2 0x19c26385370d1e) (w 0x222a01fc35701a6 0x19c2033c3dd038a 0xb143a88aed083e 0xb941b882c9131a))))))) (q (q (q (q (q (q (w 0xf642618493082e 0xfc3768a2d0256 0x1d4206dc07101a6 0x109420e807900ce) (w 0x19e3a186ed0256 0xfe069803f01b6 0x107433888b90ea1 0x34c3a186ed084a)) (q (w 0x11ea06dc03f0492 0xc7c0028227010e 0x1bb406d83210296 0x9240388a2d01a6) (w 0x1f54338403f807e 0x125c0b586ed0c7a 0xfc0698249152e 0x1d0c231874a80e3))) (q (q (w 0x107c03c841d0836 0x71c05340db8ea2 0xb9428c80db023b 0xb9408e40db9106) (w 0x19a08ec6ed1106 0xbbc03c858b13aa 0x1d4420c8413083e 0x19e095812d023a)) (q (w 0x1e420d889b0e95 0x29a08ec751083e 0xb94033811d169a 0xfc03880db1106) (w 0xdf4458403f81a6 0xeba033c0b906fe 0xb6c3a1407184fe 0x65c4c084250e96)))) (q (q (q (w 0x1ec454f805281a7 0x6740cd82770a02 0x476056819f01b7 0x1f6c5778a21016d) (w 0x32a05bc26b04da 0x12cc1cc82cd044a 0x15b420884550f32 0x9ba065c2b30876)) (q (w 0xfc191413d91ae 0xcdc0df870c828b 0x52e3848925083a 0xb2c0bc81930481) (w 0x586181832c82bf 0x5e42cd830305d5 0x5c61af839082df 0x924498816502f5))) (q (q (w 0x5ce0e2844082cb 0xe020cfc7750909 0x2e414b41c38172 0x80605c87d083ab) (w 0x258a10bc0b9094d 0x2e403e42258172 0x83e05c820e80fb 0x203ac0b900e9)) (q (w 0x2e40aa40018172 0x8b605c829882ab 0xda05cc0b909cd 0x78410c415982b2) (w 0xc6c26680748483 0xba133c54104b3 0x114c1d3402f801a 0x9e609687ce84df))))) (q (q (q (q (w 0x1682101c2030de1 0x2a6214bc7f7015a 0x168c2e586c50d92 0x3f407c80ff0be6) (w 0x2e214cc7230c32 0x85c100429d846e 0x79610c845b03ca 0xc5411f808b0615)) (q (w 0x1fec186408b86c2 0x6160c287b700be 0x1212100c1510ab5 0x17da15bc235088a) (w 0x1d2c20d87510fce 0x1b140818276858b 0x14a43288507049e 0x2af42c2823113f2))) (q (q (w 0x130c1a385cb0e26 0x1c8c2858357037a 0x39c156888d0362 0x1942081c6ed0562) (w 0x40c46080a708e2 0x142c37682b101ce 0x160404d88a28207 0x68c41f86190532)) (q (w 0xca41838113009e 0x4843898a5707da 0x40c1e083c7065e 0x230c285888d0e46) (w 0xb1437687510fce 0xc441454103875a 0x68e0de8251092a 0xa660a8805d0ca9)))) (q (q (q (w 0xb0400b837f041d 0x2fc05e838d0722 0x86427a84cb0a7a 0x83e04f80f90cc6) (w 0xe341c880170171 0x12f429e80bf0f2a 0x5e04f80f90996 0xcec04782170989)) (q (w 0x2fc05e801900ee 0x79403e407781f2 0xe4400e837f057e 0x133c2a08795071a) (w 0x86c03b84c7099a 0x15bc27a84ad090e 0x3e404f820f002e 0x33c0bf401d86d2))) (q (q (w 0x2ab423b40778c26 0x8a03ec0bb01e6 0x184c18e8ae303b2 0x2ec07984770afe) (w 0x3e403e8079083e 0x23d4044804c8047 0x1362bf80f30fe6 0x1f62ce80fd0c25)) (q (w 0x23d4274896f0891 0x1e42bf80f301fa 0x75c026807d083e 0x13403e841f00f2) (w 0x1364cb864d0afe 0x17f203ec5510c25 0xfd2044c69101fe 0x384366408f94ae)))))) (q (q (q (w 0x27e312811f09fe 0x98c1df81150961 0x128c30c409f813e 0x2ee0c980b986f6) (w 0x1a6a05ec89b0ed1 0x2c44b240f99136 0x3f657481348163 0x113a07fc1bf10bd)) (q (w 0x45614285490492 0x1e208fca210251 0x1f6c3d64129836a 0x51c0a980b6826b) (w 0x834102827c8327 0x226044869a836b 0x6b40d7816707ed 0x7964de872283b3))) (w 0x1ac03781690089 0x1ae0138006808b 0x1a0431782f10585 0x6f94e2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1697253587065287860230),(1,1728663),(2,16711606407),(3,1053944579668435079),(6,1581239),(7,13087801377),(8,98967590600851),(10,1425561),(11,8701401337294121692771898978721817),(13,16980123835),(14,20106601917395090568547027024315932697),(16,103375185313602399407587400),(17,6509830169),(18,3894673300019914812816879652167702),(19,12550856839),(20,1035930730847658123),(21,128658297012255),(22,1080969475833340048),(23,15503646784),(24,1080992565912363039),(25,131957100331039),(26,9150666051479267647654),(28,58656931932707519333524643532184485918),(29,1121523313090437255),(30,1040442028130091145),(31,16711491698),(32,842269341948059678),(33,1058452577610416242),(34,62871522038249713900306566),(36,12953444448),(37,864786796167823391),(38,9664471073),(41,86),(42,16108011550),(43,64080374224014834150809739),(44,36574286205931623916429337),(45,6863013050369298194547),(49,1139547607271907480),(50,100061598179351),(51,35365286531790004430790728),(52,131957100331066),(53,128655142805639),(54,1425521),(55,70728949556424195703652385),(56,76171477279255116050219122),(58,47525580171614371215325860694117785622),(59,1966192),(60,1425454),(61,1085494515534733454),(62,1080969471202172961),(63,30226576958603994689978374),(64,6899906538517992513686),(65,101166211072023),(66,1121525515335147634),(68,105565598990369),(69,136901480063090),(71,1058456975187476648),(72,1139543208487002167),(75,9187564043223227007144),(76,1085496715363328145),(78,614064202836095017817093685273),(79,94018043199622),(82,1058470169058599082),(83,1121528812863619241),(84,837753099681783832),(85,1080964527627829306),(88,1040432131384664214),(90,12215058583),(91,873801143792500870),(92,15838453790),(93,97318389653534),(94,1058442126142693407),(96,824258247879999602),(97,7158160958848662446218),(98,1121530462466408600),(99,7158142941150007386246),(100,136904835449001),(101,76473745605108581929427058),(103,16107659376),(104,9187564043226314047631),(105,9298280541960195162159),(106,75263491412736369298186390),(108,1121528811319795864),(109,19647110851797799735123983),(111,12618392664777339625542),(113,72846414644858892733243561),(114,1085494518957334697),(115,116561924391106),(116,1020135437826175645975857856537),(117,9335137998014409965762),(118,136904701403248),(119,65288783476248604570755222),(122,623996742093032378955101233304),(124,129204361101370),(125,2398328957001978265617),(126,9335137978771412787357),(127,9335137975471602770077),(128,2547993),(129,76171514154716222186192983),(130,139104395567159),(133,134702188298408),(134,11437526309087280939033),(135,12618117929805699014681),(136,828762948831117480),(137,9187523495984113295513),(138,9187518980838674210931),(139,1544764912113598486),(140,106114483200145),(141,194620672491619),(142,26296534905579585648459807),(143,873801144194908294),(144,127006882013353),(145,684626314170916880),(146,1121523863517569138),(147,873793445264703622),(148,95665095450673),(151,9187564028380759531673),(153,126456722931745),(154,842272098110210144),(155,810744151738220686),(157,139104395829424),(158,7158178974346347888774),(159,1751956333227466758),(160,1117024662070820966),(162,136901748449394),(164,1058472919313989746),(165,1035927981598810202),(166,96768768712843),(167,139104396075184),(170,14315123814493904920648),(171,83567246057496),(172,4665444488107986224187216522969223),(173,569508639911113083534869594227),(174,139104932995288),(175,9187537021625127247986),(176,72846451515833440330440872),(177,132506654679185),(178,1121515067021910185),(182,8560329684531371434099),(183,132506923163821),(184,12986944724889504055321),(185,1085495067505189033),(187,8486344547104082747565),(189,1121499123901980838),(191,131953878499359),(192,5132066197616287397210596090118258),(194,1058446529491198067),(195,581890458266291085233161035922),(196,1139543212648169648),(197,5111783787106273615165125123555502),(198,9335106464568264974474),(200,130304208887976),(201,1040438179101270183),(202,132502292471953),(207,1400686012351053880),(208,1121502420288675873),(209,623997043955417272257856348275),(210,1139547611097555117),(212,6957299824448018501093261901553686),(218,115461137539186),(219,9335137985368885313693),(220,136905372278929),(222,1121515617918664857),(225,3689767698990916796488),(227,132505379938498),(232,12550774830),(233,9335174024612338540658),(234,1805998431794724936),(235,869290945887281182),(236,833264898855452814),(237,8892371076209278574706),(238,9150449853955188408377),(239,103372307846721725492936726),(242,16913006625),(243,8855279427478694985840),(244,1121528812326477993),(246,12618009843414642122777),(247,100617462112370),(249,102816485367922),(250,34760011924705551143452694),(252,102816619585650),(253,100617327632498),(254,1058442131310518414),(255,9003029023752843591794),(256,9187564043223428407471),(257,12618257556789055389751),(259,136352395387000),(260,1116995523670302840),(261,704545),(263,16617317566374688207582504735411003417),(264,1121528812326428718),(265,12550144064),(266,105563317084184),(271,9298280512273448853643),(272,10268844175),(273,8892204442472773132441),(274,19109802627395240610011181250072821792),(277,128656485195914),(278,20106906165920360379722851518909792288),(279,12618689922695858905176),(285,12987052816778924843040),(288,1396214294534086678),(289,11806699895636045004832),(290,100617461899411),(297,810744701695393960),(299,98967590600794),(300,8782530972987464589622218542227478),(302,134702456807590),(303,136905640812658),(306,93694961046369001565052953),(307,7159938204695330955706438439346198),(308,139104664068210),(311,1040430481982980264),(312,9003029023753044934770),(313,12215058455),(316,8634098645877877235881),(317,12214255649),(318,134154512908402),(319,129208120270962),(320,7158178972145177116786),(321,68312167945452498931728498),(323,8892389116445841547433),(324,1072108970650359255324858507286),(325,9187582042779671871669),(326,5030513006902465600555706632060960),(328,1049437680969285774),(329,14564352115),(330,837768498281512991),(331,1080992565643894807),(332,1085494516071653521),(333,1072112295786884207889086873625),(334,3122269041077113403337834539496895646804393990),(335,15705333875),(336,41376988212960419043778824344801902623),(337,9298280541962477576307),(338,240186967199498103152007438358),(339,284755831075917288663650066470),(340,1053968766440915078),(341,8523238036351483216022),(343,1022573837773095336522956595222),(345,139104933027954),(347,7626953570371634206016490975977494),(348,14564114486),(350,16106971226),(353,1053941280395296874),(355,139104664330354),(359,1040434330004938867),(361,450656117724211812122119897118),(363,3911160149773751246920),(365,75264524660127112369651826),(366,6899906541266771706006),(368,98967590625448),(370,136905641074802),(372,824254950418882710),(373,1085463729074946190),(374,15772115097),(384,75264303281159090401042546),(389,14564352146),(390,15436898419),(395,116562259886225),(397,3547423),(401,102816082624626),(403,113643491624268673533354039),(405,9187564043225643262066),(406,72846451475293346767110286),(409,916111901088998416896095567906),(410,8892371094353166794928),(411,8671005642625155195053),(412,1139543212648177864),(415,864774697379110967),(416,1121498023584948377),(417,98967590600818),(421,3467922425874635527749032648370423968150339616),(422,9187451428493598072890),(433,9187564043225642967215),(434,1117024664621293736),(435,16108011610),(439,344385862230143264171385650378038420176918),(441,16644776088),(442,1139544861915308146),(450,45944494325615876601405472),(452,314453144607088833804284192213039046721567),(455,9187564045425672822929),(458,6863013045421294633075),(459,9187577556224219463794),(460,15705358563),(461,1121520564580032626),(462,12550561906),(463,1117025212095135911),(465,206716307021912),(466,1139547060938580083),(468,9150670557827942711496),(469,1062198497131167148275352920096),(471,9298276030114096889970),(475,1121515067021918389),(481,9298244509315087335593),(482,9187307310550568591385),(487,1121528812863299737),(490,792358098593123057195991621664),(496,102816619511922),(497,1080992019110232232),(498,138555109695602),(499,1117024664621220008),(501,5030517958964596194808446866997368),(504,1121528811387101353),(506,1058470170803470504),(507,98967926169768),(510,9187582042779671871602),(512,9187564045424129581225),(516,75264524642086874934255731),(518,36574175444400187866800160),(519,9298280536463375671411),(522,96768768680071),(531,1121511768487010418),(533,1058448729051603058),(534,36574175444400737622622240),(539,72846451542859436610936974),(540,9335174030111171772610),(541,139104932823154),(545,1121515066619011186),(549,136345482371159),(553,98967590600871),(554,1139547609419415666),(555,76473450479741743289262194),(558,626464155262989654142744985622),(559,1058452577610817670),(560,1139547610694869106),(562,16107061278),(563,1058472919582482546),(564,1139542662825025650),(565,5111783786803820583133962007117939),(569,16108044378),(570,139104931725359),(571,12886147105),(572,36574286124867380379582496),(576,9187564032779477336240),(577,16644243545),(580,8892375600152152965314),(583,8375659580162179407987),(588,2398324453952576544793),(589,864791192133902366),(590,15705358432),(594,76473745654662473696542925),(596,4464580488031405129753),(597,12654984380961251581974),(600,6711361570),(602,6863017558368448749683),(603,1062978718233125037),(604,3449143),(605,8523413677836462268531),(606,3514655),(607,1085481871956377773),(608,837768498281513018),(612,1139543212648366280),(613,3514649),(614,3547417),(616,873801143792222322),(618,102816418201768),(619,12550856818),(620,1058448728514674830),(621,1121515068766724249),(622,1035927976699158551),(623,3187043),(625,6457108103609828458526),(626,36573843362474465589395478),(629,9187564045425673109709),(630,284752808613717738307371589654),(631,16106864687),(632,1053937979980242959),(633,11677876254),(635,3547447),(636,16912179259),(637,129206173704365),(638,1139547610694393970),(643,3547457),(644,139102516387954),(645,1121528813870252205),(646,7545972555181855351556413193879634),(647,139104597450987),(648,3318087),(649,10470228001),(650,9187564043225642999922),(651,4766938243191594713808690748006430),(652,107214867447922),(653,819754099772031030),(654,136904701657289),(655,111829881506892948957519927),(656,3383639),(658,284755528881373903497283764246),(659,3514711),(661,29319845736440270149992480),(662,96720485328872199396990991),(663,139104932995265),(664,3514715),(665,12550856885),(669,869290946961055897),(670,3514721),(671,6863013051470286495859),(674,1121502421430018193),(678,1121515067424546930),(679,12550840434),(681,16108044462),(682,15906332845),(683,3383667),(684,3416435),(687,139101979648157),(689,12618090910408166268950),(690,16912957531),(691,9187347838004714799200),(694,134155587002482),(696,106114617384990),(697,136905372303390),(698,9298280537012527595635),(699,136901345124382),(700,131957099290655),(702,74961924036126762446684310),(703,10201727009),(704,138548666441817),(707,1099007517198622834),(711,139102986346610),(712,106114214764697),(714,131956831895583),(716,849299712404793168039778713625),(720,131957100298294),(725,810742502202212376),(726,106115422928950),(735,15705358383),(739,102816551534646),(743,1058448728111824942),(745,284753715345052483775252078606),(747,12483526687),(748,72846451511323793389117610),(750,134155586969714),(758,16107044897),(764,128653061865561),(774,8486322025807008301209),(781,34760233285634986286137366),(782,100065758928919),(790,1121523315305160857),(792,75264192533143952200892568),(797,8633913992245639692430),(800,12886179873),(801,596758433233301074223644999712),(808,138550546104488),(814,1139547609419415733),(816,139104127139936),(823,139104060121269),(832,106114214731921),(833,76473450479738993033724076),(843,136351924822074),(868,106114483200033),(873,1053944574500364319),(892,136355147202680),(899,136352327729185),(907,1116998272918429726),(916,12618437700773613142038),(926,16108044518),(941,16108011694),(942,16644522104),(943,1589867979603378208),(944,19647110820264355939139598),(945,3449209),(946,12618009843415447429145),(948,102261024579615),(951,36574286124865180886564896),(952,14564368541),(954,3088695),(956,1080943081916342302),(957,16107651184),(958,129205167079599),(959,1058470170803527819),(960,15839617219),(963,1121528813869965393),(966,786491),(969,11437526296992653131814),(972,139104596893867),(973,1139543212648366288),(974,1044962122311065775),(976,1139543212648317130),(980,138548264124550),(981,1040432131049119914),(982,98967590600800),(984,3383607),(987,129207784300683),(988,1139531664017686696),(989,3449175),(997,284755528844462396549617623062),(1003,9298244509318174482601),(1004,100616656593031),(1005,12550791341),(1008,1585388571379564576),(1009,132504104665263),(1016,1085494517078286505),(1017,132504104575136),(1019,16108044318),(1021,1040432130981970062),(1022,842269348726947979),(1023,15503745190),(1024,12550791307),(1028,9150670557827942449320),(1029,1116992773347090489),(1030,8356976741354039021481074945957920),(1034,15704899680),(1037,1116998272919207993),(1038,8670884046535197343878),(1041,12550873269),(1042,131951596798041),(1045,1053944579265749130),(1046,8633913992245169733770),(1049,837753100084912186),(1050,1085496717980688557),(1052,9187528014428691398808),(1053,1139543212648317098),(1063,581901641088376937585229111430),(1066,1139543212648366256),(1069,1139543212648169641),(1070,1396207697464320022),(1071,9335137975471669878941),(1072,132506655146185),(1076,131956831944768),(1079,13872496542762007986201),(1081,1121502422235472017),(1085,12987016787981636993041),(1087,86321931649169),(1092,1058448728514699406),(1094,1121528813870252208),(1096,29319698144468883111936022),(1100,35063091961364546388115530),(1101,15772115119),(1103,1544765462205054998),(1105,26599578134303431016497166),(1114,15705358366),(1116,8892204443023065866409),(1119,127008761045127),(1120,1121530463808970968),(1121,1121528814205984976),(1127,3579060207452397232153),(1128,1058472369826644083),(1129,11437373169657520209951),(1130,12655605966224877092920),(1131,7158178974346951868550),(1132,596758433048833633486549483552),(1133,12282167329),(1134,16980475997),(1135,100059517992991),(1136,102266795638815),(1137,12483739702),(1138,139104396075228),(1140,74962256293718160435437736),(1142,132504104591520),(1146,106115020071065),(1151,98416492470406),(1152,1139543212648243401),(1154,1135039063264878779),(1155,15772115117),(1157,1040432681274704047),(1158,12483747904),(1159,16913350886),(1161,132506923581645),(1162,128655142739998),(1166,128658297012282),(1167,15772114990),(1168,1139547610493149365),(1169,139104932823221),(1170,15705358426),(1172,842273746773524627),(1177,12281446447),(1178,132506990280849),(1181,7084346957107501006992),(1182,131956831895610),(1184,1080990366487117992),(1188,139104597450925),(1189,102816753819818),(1191,5050894460773731803735194545209366),(1192,8633913992795529773222),(1194,571996609764109550677930729494),(1197,139104932954293),(1202,1040432681274695830),(1203,136355548889177),(1204,14832705692),(1205,10551929453568162258958),(1206,7158124910807975280774),(1207,869290946692645017),(1208,127004733939783),(1211,1085495065290580110),(1214,1121528813870317752),(1216,1425515),(1217,11437499272096421175334),(1218,12987016787981636984849),(1220,1121528813870399654),(1226,12617969311018801094687),(1227,12886081569),(1230,16913399911),(1232,26296202859679909463449614),(1233,1085468127255666827),(1234,72846414644858892733243558),(1236,12550807725),(1238,98967590600734),(1244,9298244509318241452204),(1245,824254950418817166),(1252,9335169526511208620205),(1254,1139539913509036205),(1255,1139544862251368620),(1257,1058470170803527855),(1260,15237447501882203758617),(1261,8744815151213257777294),(1266,1085466478122491934),(1269,1085496717980590253),(1272,1067480117562171565),(1274,1053944579802652841),(1280,1035933474257379361),(1283,128658297061440),(1284,1121523315976298665),(1289,1139543208688459806),(1292,129208119345182),(1293,128104850071694),(1294,96768768458791),(1296,12550840467),(1297,127555698098265),(1302,14564303000),(1303,136905372827849),(1307,9150666051479267508390),(1309,936845491261669521),(1310,1085496715295563834),(1311,1085468127255675049),(1313,1425511),(1315,1540294300922478614),(1317,1085482419967197336),(1319,139104395952301),(1323,124806650757288),(1327,136902151102633),(1331,1085463728873414798),(1336,128655746220065),(1339,12885639201),(1340,824254950485975175),(1341,9298240006267967250602),(1342,1040432681274720431),(1350,11437499272096421175318),(1352,75264524642109965081100456),(1354,102264782405655),(1358,132506721845393),(1361,1121523315305357481),(1362,6442934303),(1363,1523808),(1369,1040432681274515591),(1370,6863017558368784269427),(1371,74962256293718159898493070),(1372,704571),(1374,1121530463808970936),(1385,1040455770549117094),(1386,1523798),(1388,1139543212648267893),(1391,596758433233301074223644991520),(1394,96723215973969593341706272),(1396,1139532215182966941),(1398,1121523314097250473),(1400,8486322025807343861928),(1403,76171219020335034714685615),(1404,13651113095329869389874),(1406,12886425664),(1408,1139547609419391129),(1409,16913350830),(1417,1121528811319894191),(1421,102814538981510),(1425,127005338452103),(1427,16912957471),(1431,9187564045425672847533),(1433,16911917087),(1434,2064443),(1435,2064570),(1438,596758430023418982762189094944),(1444,1040455772025577647),(1450,1139543208419590174),(1451,8892267488468502978702),(1455,136905372786883),(1458,9335137998015013806255),(1461,1085496717577994294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2075525 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254066831700e5 0x93416181cd10fe 0x1a0407986dd00de 0x8c2e1406f94e2) (w 0x1be2f5804d00de 0x1844369801b0e95 0x7c03f40738e16 0x13b44ca83910576)) (q (w 0x14f429389a1015a 0x1fe0f188d309ea 0x116427b824104f9 0x2561c684790a82) (w 0x640aa83b3027d 0x43411d84870582 0x13dc29b8569017e 0x22442948521099a))) (q (q (w 0x33611b80a3021e 0x43604d80b104e5 0x17e2087c0e10b4d 0x107c20d80791136) (w 0x20cc0ae8825027f 0x120c1ab85bb021e 0x43c2dd41698b7a 0x16f40b48580821f)) (q (w 0x8fc0c883e082d3 0x64441181808323 0x235a0c0c56d093e 0x208c1db4191843e) (w 0x8160af8078839b 0x60210bc7db15a9 0x87e21d84550566 0x9060b4835f00a5)))) (q (q (q (w 0x1e210fc21f0e45 0xf1210bc475042e 0x1bc40b48483047e 0xa16120878c849b) (w 0x57438e841f03a1 0x9aa0e8c3570906 0x143d681d10322 0x120c1ab8165049a)) (q (w 0x904142869b0da2 0x19840c1894a82cb 0x19740ae846f139e 0xd5c391813112b6) (w 0x904142869b0906 0x5d40be88148323 0x4fc38e41d184da 0xf0c07d85ce827f))) (q (q (w 0x288c09182fd02ce 0x5741ee81b9014e 0x120c1ab8233027e 0x1bc40b486090142) (w 0x5940e887ad0cfe 0x64412082850d36 0x127444d875a814f 0x1ad400d840f07e2)) (q (w 0x6440e887ad014e 0xa1434d86d10906 0x90455340a78482 0xd5c241803f043e) (w 0xd0a053c0a70482 0xb9c0e141238fb6 0x5962b18710827f 0x12840f0845915f1))))) (q (q (q (q (w 0x1d741bd875704d6 0x148c05085590a4a 0x1c84388822f0c2e 0xdba0b3c0a700a6) (w 0x99c0b841698652 0xab45a489808323 0xffc1a9829f0e16 0xc2407486430a42)) (q (w 0x1c14303870d0322 0x8e421681690c66 0xffc59e41b9805e 0x181c38689250322) (w 0x10b40b486330e0a 0x340dc8afd0472 0x1484184880c8373 0x1c4c05385630f96))) (q (q (w 0x70e0538239085a 0x3405381b915fa 0x7461ff80b88373 0x74414f89150791) (w 0xdec46a834f055a 0xca42fa83ad045a 0xffc46c41d18c0e 0x74418688b50f42)) (q (w 0x184c30c800d0bfe 0x2a542ff809d0472 0x59c0dc80a1001a 0xfe20dcc0a700a6) (w 0xc7409084371276 0x190c17c82fd05ee 0x77a0a7c14f07fe 0x2d2414482ad0a52)))) (q (q (q (w 0xa7c385898102a2 0x74600680a7029e 0x24943848b651485 0x181c38681d1061a) (w 0x29c11c842d02d2 0xc345b2886883a3 0x24cc0178a0700f2 0x59c029800d03a2)) (q (w 0x70c36241d18372 0x59c029800d03a2 0x260449484e283a3 0x9c1318611122a) (w 0x87e17b87a083bf 0xffc0a78643061a 0x8e40ef8619029f 0x2842ff809d0c26))) (q (q (w 0x14c00681d10136 0x2760dc8167014e 0x8e41a882590a51 0x182435a83290142) (w 0x27431b87150e06 0x29c029800d02ce 0x78440d820e813b 0x384354826b0036)) (q (w 0x192c34686170eae 0x27405387110e66 0x1ec418480e882cf 0x37a0dcca8d0322) (w 0x255415682f90b32 0x1a640a7829f124a 0x181c33e870d0372 0x14c0b486330e0a)))))) (q (q (q (q (q (w 0x202c0e1842d04ea 0x53e1398053014e 0x19f407085ad0ce5 0x6e611b881b0bf6) (w 0xe8447086230039 0x70e19484e501c2 0xeac0b882e700fd 0x1a6454684f50a7a)) (q (w 0x70c31987050cfa 0x17f4255856280ff 0x1fe03f85fb0c0e 0x189c33a86b70039) (w 0x720b8c5ff0d66 0x1a3c0e1c64f0e6e 0x5c400d86190e26 0x53c0dc807f04c6))) (q (q (w 0x27402980a704e6 0xc6c03a407f82ce 0x80c1578529098e 0x19fc02c8273046e) (w 0x1c5438186090e42 0x14c053807f0c6e 0x226c2fe4059813a 0x14a4109829a80ff)) (q (w 0x3413d8237148e 0x1c8423b80f70142 0x16410580230c12 0x135c3ae4059814e) (w 0x1dc10f8456813b 0x38427940f784fe 0x2c400181b4829f 0x340ed89f504c2)))) (q (q (q (w 0x26040a786a282cf 0x10b407b807702ce 0x260207bc239014e 0xc2422b870b02ce) (w 0x181c38680a10322 0x2b5407b86330e0a 0x3de11c80a7085a 0xffc32183190671)) (q (w 0x24720dcc23902e3 0x1dc0dc88b501c2 0x249203bc239085a 0x3dc03b870d0372) (w 0x1de11c80a7085a 0x16404e890d0aca 0x27448680770e26 0x2a9c02c84d700b2))) (q (q (w 0x1de46d805909ae 0x17f204ec27f12a9 0x19cc311869d003a 0x1dec0dc84f881ef) (w 0x6e438941d181ee 0x10b40e881df8e1a 0x1dc40580a70eba 0x163c01c87e083a3)) (q (w 0xd0c2e680a701fa 0x41406682ad0fe2 0x182c30c88b5032e 0x1dec070814f0bf6) (w 0x10b428c837301ee 0x202c05380530eba 0xe603b805903a2 0xc2407487b104c9))))) (q (q (q (q (w 0x19f434c84730322 0xe431987050c0e 0x202c02980a704e6 0xe60e8875d00ee) (w 0x25429b832513b1 0x8dc4714095871a 0x202417e8a1a81d3 0x53e1ff818910aa)) (q (w 0x6261d883b90951 0x13cc3078197019a 0x3dc070860b1432 0x33602988e301d2) (w 0x86c1c680190539 0x133427b8537017e 0x7b446785290a42 0x2740c487088033))) (q (q (w 0x1c143038019055a 0x3a447180cd0c66 0x33602980a704e6 0xe8c43782c100cd) (w 0x14dc2b480bf071a 0x22442948521099a 0x1d72033c0a303da 0x2fe03b8059019a)) (q (w 0x1fc42c78a4f14ad 0x13cc45a861912aa 0x19c07082ad0fee 0x14c07488e301ee) (w 0x163c1a140cd86f6 0xbf44d240f7820a 0x3dc07a83bd035a 0xab40e489550fe2)))) (q (q (q (w 0x1c2c49280191302 0x1c1430386b308e6 0x2541bd80cd0c66 0x9cc3ae80e911c6) (w 0x1dc0298059014e 0x1e200cc0bf0072 0x2b9444d821b0332 0x185c00b850509ea)) (q (w 0x202c399864b0d1a 0x1a240dc868e8073 0x18fc00e40bf885a 0x1e427984250e4a) (w 0x19c156809d1136 0x2fc0ef826300a6 0x29c1398039085a 0x1dc405801900b2))) (q (q (w 0x86c0d88a1c8073 0x82428284f515ca 0x1d2430b8981002e 0x29c399864b0d1a) (w 0x6da033c2731016 0x54c15a8037007a 0xde268850900c2 0x26042ea86850d1e)) (q (w 0x19e434385a10842 0x6401c80b500b2 0xddc22e403d80ee 0x3360e18618817f) (w 0x2541bd8263017e 0xe244c0409580a6 0x1b34303870b124a 0x9cc033803d012a))))))) (q (q (q (q (q (q (w 0x640298059014e 0xe601c80771016 0xbfc038877f0501 0x9fc04e854f056a) (w 0x19e10386c2807b 0xab40f0889f03d9 0x9fc04e854f075e 0x17fa038c2370146)) (q (w 0x8dc31386b7003a 0x7400d80cc803b 0x1dc2e38067046e 0x7601c801904c6) (w 0x1c24033c425123d 0x14c02c80a700e2 0x6c03b867d0e22 0x26043eb832280e3))) (q (q (w 0x1c4239870b124a 0xe400e86b30036 0x247a00cc0590032 0x1c6200ec053023a) (w 0x74304403980ce 0xf401c401d8cfe 0x1b4400e86b50036 0x7605387210cfe)) (q (w 0x12435a83890c11 0x2a9c00e8815093a 0x1c8433f82370146 0x14c02c80190da2) (w 0x76011801980ee 0x107403c88ed0e39 0xbe40224023884a 0x27415a82b1060a)))) (q (q (q (w 0x11dc2bf80230e32 0x1c8411b80a301e6 0x14c00c827b003a 0x8e053805900ee) (w 0x8c40a804908ed 0x117a00cc019003a 0x202c07085b1004e 0x16e42e485b702d2)) (q (w 0x67a00ec019014e 0x7841ba821908b2 0x16bc40d826b04da 0x7407085b109ae) (w 0x29c2dd85b30b92 0x7600c85cb0032 0x2342011c0190151 0x7dc155881d030e))) (q (q (w 0x8a401183a5004e 0x26c2db82310106 0x8e13980190b4e 0x16943b7838315b1) (w 0xffc3218309038e 0x29c011842d0b8a 0x642d985c90b6e 0x8a40fc80a88047)) (q (w 0x169c139809b0462 0x5c42e240278032 0x29c0118027085a 0x172c00c85b30b92) (w 0x16cc2de8157003a 0x7600c85bb0b4e 0x12e43dd82b706a1 0x43c2d840238ec6))))) (q (q (q (q (w 0x6400e80278036 0x1ee200ec0190b96 0x170445c8a7d149e 0x106c21089810b8a) (w 0x1494118880b06f6 0x17242db80a702d2 0x16f400e85c30b72 0xe600c85bb02ae)) (q (w 0x394086826112c9 0x10844c085c50b82 0xe404d82730836 0x7414f85b30b86) (w 0xe600c85cb0032 0xf600e84d702cd 0x2d407080370b61 0xe42db85a5007a))) (q (q (w 0x17144c085a70b76 0x170c21085c10836 0x642e58019003a 0x642e58019004e) (w 0x132c25e80748033 0x9e1198074803b 0x1dea01bc08b0031 0x13c4a481ab0486)) (q (w 0xc6c13b80f10362 0x2a9a01cc7990a0e 0x8c401c8541071a 0xacc21d837b018a) (w 0x52201cc019014e 0xb7c17f80e70506 0x119c28e828f05b2 0x71a01ec00504fe)))) (q (q (q (w 0x1162858abd05ca 0x21c059818f14f1 0x1264b2890b14fa 0x16600c80630221) (w 0x114c00880b30729 0x2c447f8a7c80cf 0x8fc02c8b3680e3 0x16600c800500ce)) (q (w 0x3242df86830ae9 0x12d408a80790eb6 0x1640968249091e 0x1e1c3e540598032) (w 0x1322033c6990d4a 0xf444be870b1202 0x19c34d407789de 0x107c03b808381c2))) (q (q (w 0x6402480791302 0xaa03bcad50142 0x1dc186815b139a 0x19a03bc12b0262) (w 0x1c8c277841f01c2 0x28402483d100f2 0x4c403b857515aa 0x243a033c01900b2)) (q (w 0xc34235815b13d6 0x4c400c807700ce 0x1c32033c0590256 0xe443b0850b085e) (w 0x13c17e8563148e 0xa240ec85290a82 0x4c400c80a702a2 0x164a03bc02f0462)))))) (q (q (q (q (q (w 0x20c277870b071e 0x1e44c0841f01f6 0x28400c802f00ee 0x1aaa041c23115aa) (w 0x21e48e893d034a 0x249438489eb0579 0x3843848a43012b 0x19c041830d010e)) (q (w 0x9f202cc0590032 0xf1c19281fb0916 0x17c18288a3024e 0x5443ff81d9009e) (w 0x6400280a70092 0xbc01e80391606 0xfc045834315aa 0x5bc49e403d8032))) (q (q (w 0x5bc15e4067923a 0x19c07089250e12 0x6401f808b0686 0x19e56a80a1007a) (w 0x109435080391669 0xf403380791266 0x22c1a18ad50142 0xe602c8019007e)) (q (w 0x1a7418d84cd004d 0x14a433986910c46 0x9e050856301c2 0x8cc546801d09e9) (w 0x1c14359867d0d32 0x7605080270c66 0xcf413b81b10901 0x5c51681b50a0a)))) (q (q (q (w 0x1a41198515157a 0x1a6c34886230d3a 0x97c28c80a70ce6 0x9e0708019010a) (w 0xd44005882b0351 0xc24192830b111a 0x145455e8191036a 0x19f438184730466)) (q (w 0x9c31987050d66 0x74042825f0142 0x640538ad50072 0x36c19288a28017) (w 0x1af455e8233036a 0x1e44c085530d0e 0x97c05080850016 0x29c56a8039003a))) (q (q (w 0x2174144400b8032 0x5c2a084f5004f 0x1a7451e8233071a 0x2474348893d0c46) (w 0x2b5405086730d36 0xae41198218802f 0x6d413e849503c2 0x12e43dd8351064a)) (q (w 0xf600c825f014e 0x1d200bc0e1002d 0x1a6419f82650202 0x28431987050cfa) (w 0x5c296867280b3 0x134c078805901c2 0x2c57e803d0a06 0x2b5401c801d0142))))) (q (q (q (q (w 0x57c036400b814e 0xff200bc0690d4a 0x7fc02cc51d05b2 0x5c2bc827f08ce) (w 0x96c1a18519008a 0x243a033c019007e 0x3840a5406d866e 0x1e4069875a80eb)) (q (w 0x19c06586ab00ea 0x2c12d83430a32 0x2b5401c801d007e 0xb72005c019014e) (w 0x454008c0110166 0x7600c80050a66 0xe600c82170e01 0x2cba033c0770091))) (q (q (w 0xbdc1e0829f09f6 0x142c1e8807785f2 0x19c03c841f019e 0x6400e80390142) (w 0x7ac58d8228803b 0x19e00c8005047e 0x20e0bd81430221 0x19c04182490021)) (q (w 0x1d0a008c019000a 0x109448986d90872 0x19e03c875b0b7e 0x7418680190022) (w 0x174c02782ea8023 0x5d444d80950e7a 0x20d42df4083861a 0xe404180790eb6)))) (q (q (q (w 0x29c00e830d0022 0x226c00540118016 0xd240f8808c803b 0x200404f829306e2) (w 0xe600c826d039a 0x6400e829f0a3a 0x2c1678011016a 0x4dc02785d28107)) (q (w 0x226c14f8a0904ae 0x2c00c80a70106 0xfbc461408380a6 0xf441e382f904da) (w 0x174c2c9408d8032 0x6c40cd81b3153a 0x23409c804b0932 0xf4454886310572))) (q (q (w 0x14c0058019014e 0x12e09680790022 0x1afc2e9823301b5 0x107c02984ef0d12) (w 0x2a44025829e811b 0x1e40468019025a 0x40a025c0a70022 0xc24278879b0802)) (q (w 0xe1401287cb0ba6 0xf44025809702c6 0x20c03c841f011a 0x18740298019014e) (w 0x248c48740258022 0x249424e852506f6 0x14c00c80a7003a 0x4da00ec0110c3a)))))))) (q (q (q (q (q (q (q (w 0x12e4e983031112 0x13c18481e9026d 0x127439e85d30f96 0x29c00e804b124a) (w 0x1874029800b0032 0x19c012830d0022 0x7600c8025061a 0x29c04689a90811)) (q (w 0x4c4095825b0032 0x16fc1868834804b 0x1f6c03c80250eb6 0x46008800b003a) (w 0x208c19e88390925 0x6412f8427039a 0xfc0058123003b 0x33a012c0190022))) (q (q (w 0x741a1825b008a 0x1e420f80ed09ae 0x4401f800b004a 0x1df41cc40258032) (w 0x2bc2033c1f30736 0xd0c0ba80839352 0xfc00584d700ce 0x19e01280190022)) (q (w 0xc94281852d1145 0xdc213803d0d0a 0x1bdc0508019014e 0x56201bc079084a) (w 0x11c18182ff016a 0x28bc1fc842b0086 0xd0c201817d0132 0x109436c86bb006e)))) (q (q (q (w 0x19c03c875b0b7e 0x4401f800b004a 0x7c000400b8032 0x107c2b986128003) (w 0x8fc038401180f2 0x15dc292401f800a 0x4c4008801f04e6 0x10e200fc6050c12)) (q (w 0x184c30c80bb0276 0x260420f8611044a 0x17d4301801900f2 0x29c30286070c12) (w 0x142c25b87f6804b 0x27c40ec830305fa 0x26b401281510092 0x961d68019022a))) (q (q (w 0x14a427b8a8d0961 0x17ec13982330eca 0x1824194801f004a 0x182c2fa85ff0c0e) (w 0x2c00c80a70c0a 0x184c4f58572803f 0x22d4212841d00f2 0x6400f830d0c1e)) (q (w 0x4a4309401f8016 0x9dc0d88a130f56 0xe3411885410a0e 0x10ec3cc837b018a) (w 0x6405386190566 0x15cc00c40258c12 0x96c022403788ca 0x119401b8131004a))))) (q (q (q (q (w 0x180c00c801f007e 0xda012c00b0bfe 0x22d423284f302de 0x11dc005801f004a) (w 0x119c02c83968017 0x961278062803f 0x6c00c80e10982 0xb4c4398778806f)) (q (w 0xdc3048011135a 0x4600c852f001a 0x111c1b883930a39 0xf64249845908da) (w 0x15640088aa304aa 0x29c19485630a46 0x3413980530032 0x9601280188023))) (q (q (w 0x1a9408c89850b11 0x14dc07085d70d36 0xde02985630a42 0x1fdc29284070171) (w 0x29c00880370c12 0x14bc006827300a6 0x95a008c01b0032 0x1e415081c10376)) (q (w 0x181c33e84ef0d32 0x6c012801108e6 0x4600680190a5e 0xde15c81cd0ce5) (w 0xf2403c82b50071 0xe4c09c819d07ae 0x42c30d821d0926 0x93c01b826b03c2)))) (q (q (q (w 0x14a427b80b50032 0x14c13980a70ac6 0x9bc1354037801a 0x174c07086ab006e) (w 0x29c00c8011081e 0x154a01bc00b00a6 0x1f6c2aa89070316 0x186407080370d56)) (q (w 0x2c008800d0032 0x4600580110e26 0x6c230803108c9 0x5fa018c0190a5e) (w 0x1194039801d0836 0x64092808507a2 0xcaa00ec0110016 0x1fcc0e38a4b0ee2))) (q (q (w 0x3428c80190a16 0xdc0708016806f 0xb6c03940398032 0xf600687db1302) (w 0x7e13f8905003d 0x7c039841b019d 0x7e0068019007a 0x7c01b803908c9)) (q (w 0x2c018801d0686 0x7600c8011007e 0x49404283d108e5 0x11cc2778204803f) (w 0xc401e80368063 0xfc00e801f0686 0x4600580190022 0x1e44ce8b130031)))))) (q (q (q (q (q (w 0x2c0128743084a 0x13e404a401d8022 0x2bc41298175010e 0x1d0c21280790392) (w 0xc3400c852f01b2 0x297c4a0401f801a 0xc600f875b0032 0x1d6c01881bb066d)) (q (w 0x74006801f0e7a 0x1e200ec0110016 0xf8c3f1801f81a6 0x4941278025059a) (w 0x6401f800d0a9a 0x14bc006806c804b 0x34297801f039e 0x2c00880250686))) (q (q (w 0x7e00e8019007e 0x1d6c0bc81bb15e1 0xd0c00f800d0e7a 0x2c00c803f004a) (w 0x159a006c01d0022 0x144c2bf86c90a8a 0x3cc00580190342 0x24842e5400b801a)) (q (w 0x172a006c00b0032 0x1494008c37b1246 0x16e400c800d04e6 0x36053800b0b76) (w 0x171420d80110449 0x16a400c800d07a2 0x2c2dd85b9075a 0xc24108400d814e)))) (q (q (q (w 0x15ec15288a300a2 0x29c08a816304e6 0x2c2d385b90032 0x16ac03b850a8023) (w 0x2c00c83d10022 0x170c44d80a88023 0x171420f841b00f2 0x16ec194800d0022)) (q (w 0x16e410a85b30b7a 0x16c2006c00b0b4e 0x14ac16a80e113a6 0x171447285ca8023) (w 0x170c008841d06f6 0x29c212842100f2 0x16ec19485a70b7a 0x1704186800b0b72))) (q (q (w 0x360058215001a 0x10ec06281810151 0xfc00585bb0566 0x2c2e58019001a) (w 0x172a006c00b0b4e 0x16ec07085b10036 0x2e006800b0b4e 0x834196400d85da)) (q (w 0x465af88c112fa 0x26e200cc7db026d 0xf441b1815d12ee 0xd8c0ae8af6803b) (w 0x944077401f87a2 0xa7c0c280c2804b 0x26ec0d68a3707ee 0x2c0a882990ff6))))) (q (q (q (q (w 0x91c260403180ba 0x176201bc00b156a 0xdc0c184d90606 0x8c4216403782de) (w 0xe634b86a9156a 0xe416781830279 0x61406180370156 0x540a887ff005e)) (q (w 0x127c35540378016 0xfdc061825d0ffa 0xc1451b87fb086a 0x1e745a48ad302d6) (w 0x5443ff8037053e 0x1aaa01bc00b002a 0x77433980ad02d2 0x14c34c86970d52))) (q (q (w 0x8941bd8b6a8073 0xd741f4867d0c3e 0x5444d8038807b 0xfaa021c0370016) (w 0xd74374826d02ea 0x116029800b002a 0x22fc01c80e5016d 0x2c00a8043053e)) (q (w 0x592023c0370cf2 0x9b2011c7bb0046 0xe341bd8801031a 0x8c39440498a72) (w 0x288404f40238f76 0x2c00a880104da 0x13c00cc01900a3 0x2b401184d312d6)))) (q (q (q (w 0x14c0728045008e 0x54021829f117e 0x11601b80390016 0x259c1ae841b0e91) (w 0x51c3ed8452808f 0x228c028804f156e 0x11cc14b8329008e 0xa7c45f8039008a)) (q (w 0x5401b80530086 0x38422540378016 0x91c0b0808e8087 0x614427816f0186) (w 0x1160a887ff0016 0x4dc12e849f1665 0x2b4c21a8305037e 0xa7c3ce8b490976))) (q (q (w 0x98c02d8151008a 0x27c425b40458016 0xd40ec8a570606 0x61442780c3048e) (w 0xd60a887ff0016 0xd414f84bb11d1 0x2c00a805b008a 0x10c55c403584c6)) (q (w 0xf601e868c8087 0x1acc28183d50e25 0x2b407080230e22 0x71414340239572) (w 0x10c011803c808b 0xdc01a8ab9075a 0x178407e8712807b 0x1a3a023c0e10d9a))))))) (q (q (q (q (q (q (w 0x146c0df85d510be 0xe7c56940598cf2 0x95c11a81bf12aa 0x2b407087110d66) (w 0x10c430804700b2 0x5401e829f01ca 0xdc01a8ab90016 0x1acc206870c807b)) (q (w 0x2ae446f80e10e22 0xd601e8037006a 0x1c0c00580bd0029 0x1b4407e85e2806f) (w 0x2c00a81350e46 0x1c7407288610ed2 0xdc14f871b0836 0x2c00a80350e06))) (q (q (w 0x213c1008032806b 0xec0bd8ab50ffe 0xce005824b02a2 0x441b182fd1119) (w 0x71c2754011808a 0x2d7c008836b037a 0xd3400540118016 0x4e41de894e806f)) (q (w 0xc0c27d403d8726 0x10e0bc81a7035e 0xf44e68a7b0149 0xdc26081790086) (w 0x1a643398329015a 0xd5c31680530022 0x143201bc89b0016 0x5540ea84df0ac2)))) (q (q (q (w 0xa94291830f0ab2 0x2b44ca837f06fa 0x19cc3528329044a 0x1a4434c869d0c46) (w 0x11fc1d680371136 0x441f4803300a6 0x2c00a803501f2 0x2c580868e806f)) (q (w 0x116446e8898807b 0xef41fc849105aa 0x5e44e684070726 0x146c34780478086) (w 0x14c33e8329007a 0xf6005862d0066 0xd5c0058b010e25 0x164c189834a80b3))) (q (q (w 0x12f44b5804f03fa 0x10c09c821d09ea 0x1c14386805904ae 0x2b40f180e10c66) (w 0x2c1ab862d007a 0x441f48053075a 0xcc15c803c80b3 0x18e5748922807b)) (q (w 0x37c43d80dd0001 0x12f4293853d12d6 0x42ae83328003 0x38431987050e1a) (w 0x65c02c803d03c6 0xcc029847f075a 0xdc552801107d2 0x60058015006a))))) (q (q (q (q (w 0x19cc15c801f0b41 0xd8c068801c8023 0x7343ed82c2803b 0x106c0e681e6806f) (w 0x282400e8069006e 0x5401a8001053e 0x14435540378016 0x230c0de80970816)) (q (w 0xa7c5048b5f0a16 0x1a201ec00b002a 0xe44184803d0032 0x228c290804f0a6e) (w 0xca401b83570ac6 0x2b414f8a09117e 0xcc02980010022 0x460058015006a))) (q (q (w 0x11cc3ed8051012d 0x282445f80110d32 0x5401a8001053e 0x5b419a40118016) (w 0x1c741e8801f06d6 0x4434d871b0836 0x54000829f0a3a 0x37a008c0350016)) (q (w 0xab405681e3022e 0xf0409c83570572 0x15e41e88989003a 0x14c000829f0022) (w 0x2c00a80350066 0x10b447286128003 0x186403f82630a2e 0x541f4822506f6)))) (q (q (q (w 0x17fc2fa83ad0016 0x1824302835d0c0e 0x47c4d640118002 0x180c2fe87db1002) (w 0xa7c3fb80e5117e 0x279407e86188033 0x1dd44c1401f8c06 0x1c5c2fd83cb090e)) (q (w 0xe7c09c89150782 0x642e6801f15a6 0x4414f87f710c2 0x2c00a861706ba) (w 0x4600086050c12 0x2c125803b109d 0x2c58086188033 0x26b40238618803f))) (q (q (w 0x181c194862d003e 0x4400580150c0a 0x101405c401f8002 0xd5c0de82250c32) (w 0xeb400583e9003e 0x181c30485f50c06 0x7e00880010c0a 0x12240e384a50c31)) (q (w 0x741e8836b037a 0x7c14f87f70a3a 0x5400086030022 0x38453b40018016) (w 0x400680118112 0x17b40c98194801b 0x22200ec00b002a 0x106c53b801d01c2)))))) (q (q (q (q (q (w 0x3c4cb800d14e2 0xe7c4ed400d8002 0xc740ca893514ce 0x2c00a805d0396) (w 0x37c4b88326803b 0x155c09c85270ad2 0xd7428f82a70aba 0x841e68326803f)) (q (w 0x13d43d885270ad2 0x151c09c85110f26 0x7c1c9811b156e 0x9ec0f1801d0c26) (w 0x1c1c018835d0936 0x224304800f075a 0x1741f485ff0082 0xca44cb800b002a))) (q (q (w 0x4105800d0c0e 0xb5c17181a2803f 0x18b41bc81371602 0xd5c1c5835906b6) (w 0x8610583290016 0x6f418b82d9060d 0x4dc128802501aa 0x37c04d82ad15da)) (q (w 0x149c29880210c36 0x82c079851f0aba 0x78c02e81fd07d2 0x66005801904f6) (w 0x147409b806303c9 0x7c00c83931412 0x190402e860703fa 0x1824305800f132e)))) (q (q (q (w 0x342ff80410112 0x66000800b002a 0x1fdc0e5831d1475 0x3cc4cb800d0032) (w 0x600580150002 0x25b419680af05d1 0x94a006c00b0186 0x6600580c30446)) (q (w 0x44c24a83db0515 0x6f42608251003f 0x860058695025e 0x18341298341003d) (w 0x2c00a812f037a 0x1e04181800c803f 0x363db83ff0f42 0x2c3d482450ca1))) (q (q (w 0x9429f8018804b 0x34005805b0dda 0xc344f587b700b6 0x3600580150002) (w 0x7d407083b50c1d 0x19f200cc3291132 0x1acc225871115be 0x116404d828d0032)) (q (w 0x19bc049850f01ae 0xb84168837b12d2 0x216c3cd83a911ca 0xb5417b80eb0872) (w 0xffc41d87a10f02 0xc344f580531226 0x3400580150002 0x9601c85fc8033))))) (q (q (q (q (w 0x181c22580230cf9 0x34029802509f2 0x136c073400d8032 0xa8c0708603135a) (w 0xc344f58913079e 0x8e00580150002 0x4c147809f07f5 0x136c12b40098012)) (q (w 0x6f4151802301ce 0x640068021025e 0x27ac48987b70012 0x2c00a8001061a) (w 0x2c00a889b154e 0x2c12384b4801b 0xfd418181368027 0x2c061804b0026))) (q (q (w 0x184a004c7b70012 0x17fc30b8717085a 0x3407080548027 0x4006893d0002) (w 0x226c000800d06ce 0x22d2006c00b002a 0x6600680010056 0x20405788010551)) (q (w 0x86005801500d6 0x5d40d582fd097d 0x2c00a8021037e 0x8600680010032) (w 0x1a1a011c1c501c5 0x22d426e80ad0842 0x243c0ae86f8804b 0x5da015c35706ba)))) (q (q (q (w 0xac24e4031837e 0xae0298001001a 0x12409b829102e5 0x1eec0278309121e) (w 0xac2b188a3054a 0x249445a80250652 0x64018849d140e 0x2c00a802100a6)) (q (w 0x3439e800d0002 0xc745ab400d8002 0x260fe80088033 0x174500842100de) (w 0xc340058015009a 0x22010c00d0002 0x2c00a89970442 0x12740068001061a))) (q (q (w 0x72004c0010042 0x7f448981cb003e 0x76005801500ba 0x2804007841d00fa) (w 0x34000830d009a 0x1084099400f8012 0x34000800f14e2 0x107400e871c801f)) (q (w 0x1b4438c8997093a 0xc340068009001e 0x6c2f940018002 0x23d426a40098002) (w 0x26000800b0012 0x14ec084896f0529 0x4006c5d711ea 0x22007c00b002a))))))))) (q (q (q (q (q (q (w 0x1f6c00d85f30b22 0x2c00a8001001e 0x40eb85cd0013 0x600580150012) (w 0x54411e81ef044d 0x2af2004c0010016 0x4005825104be 0x6fc4f8843e801f)) (q (w 0x91c0ec834305fa 0x544000800b03b6 0xf4417e89768037 0x2bc04f401d8a16) (w 0xba43ec89a3147e 0x7ec093401f8016 0x1c1f2814d075e 0x5bc4e481bf0732))) (q (q (w 0x7e000801f0686 0x8c4559884f00d1 0x1aa434b80ab085a 0x5443ff802f0d36) (w 0x15f2010c00b002a 0x17c09381fb015e 0xd0c02180070c76 0x5443ff80090002)) (q (w 0x15e2003c00b002a 0x1c12387d9109e 0x6c0a887ff0042 0x1e00580150012) (w 0x25941a180c70c75 0x1401f830114fa 0x243ff80070496 0x2c00a800102a2)))) (q (q (q (w 0x9f41348b26800b 0x406081ef0006 0x7c2ca40078016 0x140058015000e) (w 0x1a5406586aa800f 0xfc1a1800b0496 0x1c07080010116 0x32c3894021800a)) (q (w 0x2c12580210d9a 0x1c045803f0686 0x2542002c001000a 0x13040a38045038a) (w 0x8627b8026800f 0x11a2012c0910d55 0x42c782690b0e 0x1ec18287f0804f))) (q (q (w 0xac07f83428057 0xe642b6402f8002 0x42c782690a1e 0x26541bb823a8063) (w 0x2b401085290a82 0x1a4435481dd0d2e 0x2c00a869b0ce6 0xb1c0e3403395aa)) (q (w 0x53c13c802303fe 0x14644e48343038a 0x38401940238002 0xcc409f4033800a) (w 0x26541c8823b0576 0x84294854106a6 0x194388844b046a 0x1acc38287030cfa))))) (q (q (q (q (w 0x2b5400580150066 0x740034021800a 0x9c5934007801e 0x9c00b8342804f) (w 0xfc0058015000e 0xc435540078002 0x5c0128342802f 0x24f43398001007e)) (q (w 0x741a14007800e 0x3e000803f001e 0x41c11080571059 0xeec1de8951005a) (w 0x2141b585dd0926 0x4c4221825f04a2 0x2c00a8001001e 0x2ba40de81d2801f))) (q (q (w 0x4005843b0abe 0x3c1a18b33002f 0x84003803f0a32 0x7600085d7000a) (w 0x110c1b68063164d 0x9600085190016 0xacc27e839904e1 0x9e00085190196)) (q (w 0x7401280750685 0x14010803f000e 0x400580150bae 0x2c00c8014800b) (w 0x160088004800f 0xc641c6875f0881 0x163c07e837b07a6 0x1c5c00986190b9a)))) (q (q (q (w 0x2c00a80010012 0x185c1ae86030bfe 0x6c3fb40098c12 0x450c800b002a) (w 0x4c01786188023 0x5400485cd0022 0x185c1ae86030016 0x26002860915aa)) (q (w 0xc13e82690c31 0x400580c103de 0xe0008465003e 0x8c134850f1169) (w 0x2423280030c32 0x14000800b002a 0x88400384648007 0x2c00180f3132e))) (q (q (w 0x1732001c0050002 0x140018603001e 0x173400b8618800f 0x143018007135a) (w 0x1e0008003007e 0x124c1f18b550c31 0x110c12f825106da 0xfc23f800b0262)) (q (w 0x32c30c40098002 0x244d686030496 0x3e000803f0016 0x26b400780270c31) (w 0xfc00280070012 0x52001c0010006 0x15c4001800b001a 0xe001800b002a)))))) (q (q (q (w 0x153a002c00109ad 0xac19140078002 0x2c00a80010006 0xf9c11583068013) (w 0x1840a983c706ca 0x50440084d1056a 0x444d83ad025a 0x5d459184d0801b)) (q (w 0xeb400081410686 0x48420a400d801a 0x51c3ff84d1056a 0x540008009001a) (w 0x40a280030016 0x26001800b002a 0xd0c0ba80050105 0xaa2003c0070002))) (q (w 0xa40e28415073a 0x1cf4000889b000a 0x2c00a80071136 0x90006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h95 h103 h111 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2075525 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1285,Z2782,(R Z3967 u79 79)⟩,⟨(R u1 Z426 1),(R (R Z1658 u94 94) u128 128),(R (R Z3092 u59 59) u64 64),Z4042⟩,⟨Z795,(R u103 Z1997 103),Z3614,(R (R Z4123 u62 62) u107 107)⟩,⟨Z1063,(R (R Z2354 u14 14) u62 62),Z3898,Z1063⟩⟩,⟨⟨(R u1 Z103 1),Z1370,(R u63 (R u55 Z2817 55) 63),Z3984⟩,⟨Z519,(R u98 Z1736 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4059⟩,⟨(R u82 (R u65 Z864 65) 82),Z2056,Z3716,(R Z4139 u112 112)⟩,⟨Z1156,(R u34 (R u18 Z2557 18) 34),Z3916,Z1156⟩⟩,⟨⟨Z185,Z1425,(R (R Z2910 u119 119) u128 128),Z4006⟩,⟨Z592,(R u34 Z1812 34),Z3385,Z4076⟩,⟨(R Z941 u20 20),(R u98 Z2151 98),Z3764,Z4156⟩,⟨Z1213,(R (R Z2641 u119 119) u123 123),Z3934,Z1213⟩⟩,⟨⟨(R u103 Z345 103),Z1446,Z2992,(R Z4025 u112 112)⟩,⟨(R u13 Z634 13),(R Z1903 u109 109),Z3495,Z4096⟩,⟨(R u82 Z998 82),Z2233,Z3847,(R u82 Z998 82)⟩,⟨Z1235,Z2695,(R (R Z3951 u14 14) u109 109),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1323 82),Z2789,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1668 1) 34),Z3111,Z4046⟩,⟨Z815,Z2011,Z3620,(R Z4127 u109 109)⟩,⟨Z1070,(R (R Z2377 u109 109) u112 112),Z3902,Z1070⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1390 u95 95) u123 123),Z2859,Z3988⟩,⟨Z529,(R u98 Z1742 98),Z3318,Z4063⟩,⟨(R u82 Z903 82),Z2076,Z3724,Z4144⟩,⟨(R Z1178 u119 119),(R u98 (R u82 Z2586 82) 98),Z3920,(R Z1178 u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1429,(R (R Z2934 u59 59) u61 61),Z4012⟩,⟨Z603,(R u98 Z1836 98),Z3434,(R Z4082 u107 107)⟩,⟨Z951,(R u98 Z2158 98),Z3793,Z4160⟩,⟨Z1217,(R (R Z2646 u119 119) u123 123),Z3938,Z1217⟩⟩,⟨⟨(R Z400 u70 70),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2998,Z4029⟩,⟨(R (R Z720 u77 77) u94 94),(R u34 (R u6 Z1923 6) 34),Z3543,Z4100⟩,⟨(R u82 Z1008 82),Z2242,Z3858,(R u82 Z1008 82)⟩,⟨(R Z1260 u26 26),Z2700,(R Z3955 u14 14),(R Z1260 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1337 u94 94),Z2799,(R Z3976 u79 79)⟩,⟨Z486,(R u98 (R u65 Z1694 65) 98),(R (R Z3118 u123 123) u128 128),Z4050⟩,⟨(R (R Z827 u79 79) u112 112),Z2029,Z3637,(R Z4131 u109 109)⟩,⟨(R u82 Z1109 82),(R (R Z2460 u47 47) u64 64),(R Z3907 u107 107),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1394,(R Z2885 u64 64),(R Z3996 u107 107)⟩,⟨Z546,(R u103 Z1778 103),Z3322,(R Z4068 u107 107)⟩,⟨(R u82 Z910 82),(R u34 Z2122 34),Z3739,Z4148⟩,⟨Z1182,(R u55 Z2600 55),Z3924,Z1182⟩⟩,⟨⟨Z308,Z1436,(R (R Z2959 u123 123) u125 125),(R Z4016 u62 62)⟩,⟨Z612,(R u98 Z1841 98),Z3462,(R Z4086 u112 112)⟩,⟨Z961,(R (R Z2193 u47 47) u59 59),Z3823,(R Z4164 u62 62)⟩,⟨Z1224,Z2678,(R Z3942 u14 14),Z1224⟩⟩,⟨⟨Z404,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z3007,(R Z4033 u62 62)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1942 98),Z3574,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u82 Z1012 82),(R (R Z2271 u107 107) u112 112),Z3864,(R u82 Z1012 82)⟩,⟨Z1267,Z2736,(R Z3959 u14 14),Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1364 u31 31) u59 59),Z2805,(R (R Z3980 u62 62) u79 79)⟩,⟨(R Z510 u66 66),(R u98 Z1730 98),(R Z3123 u128 128),(R Z4055 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z2043 103),Z3649,(R Z4135 u112 112)⟩,⟨(R u55 Z1136 55),Z2537,Z3912,(R u55 Z1136 55)⟩⟩,⟨⟨Z141,Z1413,Z2904,(R Z4000 u112 112)⟩,⟨(R (R Z564 u79 79) u107 107),Z1799,Z3333,Z4072⟩,⟨Z917,(R u34 Z2135 34),Z3760,(R Z4152 u62 62)⟩,⟨Z1202,(R u55 Z2613 55),(R Z3929 u107 107),Z1202⟩⟩,⟨⟨Z332,Z1440,Z2965,Z4020⟩,⟨Z616,(R u103 Z1881 103),Z3467,Z4092⟩,⟨Z965,Z2224,Z3835,Z965⟩,⟨Z1228,Z2682,(R Z3946 u14 14),Z1228⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R (R (R Z1654 u94 94) u95 95) u128 128),Z3015,Z4037⟩,⟨Z784,(R u111 (R u103 Z1989 103) 111),Z3601,(R Z4119 u107 107)⟩,⟨Z1053,(R (R Z2297 u47 47) u61 61),Z3881,Z1053⟩,⟨Z1274,(R (R Z2750 u119 119) u125 125),(R Z3963 u79 79),Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1286,Z2783,(R Z3968 u79 79)⟩,⟨(R u65 Z434 65),Z1659,(R (R Z3093 u59 59) u64 64),Z4043⟩,⟨Z796,(R u111 (R u103 Z1999 103) 111),Z3616,(R (R Z4124 u109 109) u112 112)⟩,⟨Z1064,Z2374,Z3899,Z1064⟩⟩,⟨⟨(R u65 Z115 65),Z1375,(R u63 (R u55 Z2821 55) 63),Z3985⟩,⟨Z522,(R u98 Z1737 98),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4060⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2063 u112 112),Z3718,(R (R Z4140 u62 62) u112 112)⟩,⟨Z1161,(R u34 (R u18 Z2561 18) 34),(R Z3917 u62 62),Z1161⟩⟩,⟨⟨(R Z190 u66 66),Z1426,Z2912,Z4008⟩,⟨Z595,(R u34 Z1814 34),Z3395,Z4077⟩,⟨Z948,(R u98 Z2152 98),Z3765,(R Z4157 u62 62)⟩,⟨Z1214,(R (R Z2642 u119 119) u123 123),Z3935,Z1214⟩⟩,⟨⟨Z363,Z1447,Z2994,Z4026⟩,⟨Z710,Z1905,Z3496,Z4097⟩,⟨(R u82 Z999 82),Z2235,Z3848,(R u82 Z999 82)⟩,⟨Z1248,Z2696,(R (R Z3952 u14 14) u112 112),Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1328 82),Z2793,(R Z3973 u79 79)⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),Z3112,Z4047⟩,⟨Z817,Z2025,Z3632,(R Z4128 u109 109)⟩,⟨Z1072,Z2448,Z3903,Z1072⟩⟩,⟨⟨(R u65 Z125 65),(R Z1391 u123 123),(R u55 Z2865 55),Z3990⟩,⟨Z530,(R u98 (R Z1745 u66 66) 98),Z3319,(R Z4064 u62 62)⟩,⟨(R u82 Z906 82),(R (R Z2111 u107 107) u109 109),Z3733,Z4145⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),Z3921,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1430,(R (R Z2935 u59 59) u61 61),Z4013⟩,⟨Z604,(R u98 Z1837 98),Z3437,(R Z4083 u109 109)⟩,⟨Z952,(R u98 Z2160 98),Z3794,(R Z4161 u62 62)⟩,⟨Z1218,Z2647,(R Z3939 u62 62),Z1218⟩⟩,⟨⟨(R Z401 u70 70),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z3001,Z4030⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u98 Z1932 98),Z3553,(R Z4101 u62 62)⟩,⟨(R u82 Z1009 82),Z2265,Z3860,(R u82 Z1009 82)⟩,⟨Z1262,(R u55 Z2712 55),(R Z3956 u14 14),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1341,Z2801,(R Z3977 u79 79)⟩,⟨Z497,(R u98 (R u65 Z1695 65) 98),(R (R Z3119 u123 123) u128 128),Z4051⟩,⟨(R (R Z828 u79 79) u112 112),Z2031,Z3639,(R (R Z4132 u62 62) u109 109)⟩,⟨(R u82 Z1115 82),Z2488,(R Z3908 u109 109),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1400,Z2897,(R Z3997 u109 109)⟩,⟨(R (R Z560 u79 79) u107 107),(R u103 Z1779 103),Z3325,(R Z4069 u109 109)⟩,⟨(R u82 Z912 82),(R u34 Z2125 34),Z3745,Z4149⟩,⟨Z1190,(R u55 Z2601 55),Z3925,Z1190⟩⟩,⟨⟨Z317,Z1437,(R (R Z2960 u123 123) u125 125),Z4017⟩,⟨Z613,Z1850,Z3463,Z4089⟩,⟨Z962,(R (R Z2195 u47 47) u59 59),Z3829,Z4165⟩,⟨Z1225,Z2679,(R Z3943 u14 14),Z1225⟩⟩,⟨⟨(R Z405 u70 70),(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),Z3010,Z4034⟩,⟨Z777,(R u98 Z1943 98),Z3575,(R Z4116 u107 107)⟩,⟨Z1023,(R (R Z2272 u107 107) u112 112),Z3866,Z1023⟩,⟨Z1268,Z2745,(R (R Z3960 u14 14) u62 62),Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1366 u31 31) u59 59),(R u63 (R u55 Z2808 55) 63),Z3981⟩,⟨Z512,(R u98 Z1731 98),Z3220,(R Z4056 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z2044 103),Z3651,(R Z4136 u112 112)⟩,⟨(R u55 Z1139 55),Z2538,Z3913,(R u55 Z1139 55)⟩⟩,⟨⟨Z159,Z1421,(R (R Z2906 u119 119) u128 128),Z4003⟩,⟨Z565,(R u34 Z1800 34),Z3335,Z4073⟩,⟨Z934,(R u34 Z2137 34),Z3761,Z4153⟩,⟨Z1210,Z2623,(R Z3930 u109 109),Z1210⟩⟩,⟨⟨(R u103 Z333 103),Z1441,Z2968,Z4021⟩,⟨Z617,(R u103 Z1882 103),Z3488,Z4093⟩,⟨Z966,Z2228,Z3837,Z966⟩,⟨Z1229,Z2690,(R Z3947 u14 14),Z1229⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3016,(R Z4039 u107 107)⟩,⟨Z785,(R u103 Z1991 103),Z3602,(R Z4120 u107 107)⟩,⟨Z1057,Z2329,Z3895,Z1057⟩,⟨Z1277,(R (R Z2752 u119 119) u125 125),(R Z3964 u79 79),Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1316 82),Z2787,(R (R Z3970 u79 79) u107 107)⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1663 1) 34),(R (R Z3094 u59 59) u64 64),Z4044⟩,⟨Z797,(R u111 (R u103 Z2002 103) 111),Z3618,(R Z4125 u109 109)⟩,⟨Z1065,Z2375,Z3900,Z1065⟩⟩,⟨⟨(R u65 Z116 65),Z1381,(R u63 (R u55 Z2824 55) 63),Z3986⟩,⟨Z524,(R u98 Z1739 98),(R (R Z3229 u94 94) u128 128),Z4061⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2064,Z3719,Z4141⟩,⟨Z1167,(R u98 (R u82 Z2577 82) 98),(R Z3918 u14 14),Z1167⟩⟩,⟨⟨(R Z191 u66 66),Z1427,Z2922,Z4009⟩,⟨Z597,(R u98 Z1827 98),Z3412,(R Z4078 u62 62)⟩,⟨Z949,(R u98 Z2154 98),Z3767,Z4158⟩,⟨Z1215,(R Z2643 u119 119),Z3936,Z1215⟩⟩,⟨⟨Z378,(R u30 (R u13 Z1453 13) 30),Z2995,Z4027⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u34 Z1906 34),Z3498,Z4098⟩,⟨(R u82 Z1000 82),Z2239,Z3849,(R u82 Z1000 82)⟩,⟨Z1251,Z2697,(R Z3953 u14 14),Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1329 82),Z2794,(R Z3974 u79 79)⟩,⟨(R Z455 u77 77),(R u98 (R u65 Z1689 65) 98),Z3113,Z4048⟩,⟨Z820,Z2026,Z3633,(R Z4129 u109 109)⟩,⟨Z1074,(R (R Z2458 u47 47) u64 64),Z3904,Z1074⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),(R u55 Z2866 55),Z3992⟩,⟨Z531,Z1746,Z3320,Z4065⟩,⟨(R u82 Z907 82),(R (R Z2112 u107 107) u109 109),Z3735,Z4146⟩,⟨(R (R Z1180 u95 95) u119 119),Z2594,Z3922,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1432,(R (R Z2938 u59 59) u61 61),Z4014⟩,⟨Z605,(R u98 Z1839 98),Z3439,(R Z4084 u109 109)⟩,⟨Z953,(R u98 Z2161 98),Z3799,Z4162⟩,⟨Z1222,Z2664,(R (R Z3940 u14 14) u79 79),Z1222⟩⟩,⟨⟨(R Z402 u70 70),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z3003,Z4031⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z1936 98),Z3560,(R Z4102 u62 62)⟩,⟨(R u82 Z1010 82),Z2269,Z3861,(R u82 Z1010 82)⟩,⟨Z1264,Z2732,(R Z3957 u14 14),Z1264⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1344,Z2802,(R Z3978 u79 79)⟩,⟨Z498,(R u34 Z1719 34),(R (R Z3120 u123 123) u128 128),Z4052⟩,⟨Z830,(R u103 Z2040 103),Z3642,(R Z4133 u112 112)⟩,⟨(R (R Z1126 u70 70) u94 94),Z2511,(R Z3909 u112 112),(R (R Z1126 u70 70) u94 94)⟩⟩,⟨⟨(R u65 Z130 65),Z1401,Z2898,(R Z3998 u109 109)⟩,⟨(R (R Z561 u79 79) u107 107),(R u103 Z1791 103),Z3327,(R Z4070 u112 112)⟩,⟨(R u82 Z914 82),(R u34 Z2126 34),Z3756,Z4150⟩,⟨Z1191,(R u55 Z2606 55),Z3926,Z1191⟩⟩,⟨⟨(R (R Z323 u5 5) u39 39),Z1438,(R (R Z2961 u123 123) u125 125),Z4018⟩,⟨Z614,Z1852,Z3464,Z4090⟩,⟨Z963,(R (R Z2196 u47 47) u59 59),Z3830,(R Z4166 u62 62)⟩,⟨Z1226,Z2680,(R Z3944 u14 14),Z1226⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z1606,Z3012,Z4035⟩,⟨Z782,(R u98 Z1948 98),Z3578,(R Z4117 u107 107)⟩,⟨Z1051,(R (R Z2274 u107 107) u112 112),Z3868,Z1051⟩,⟨Z1271,(R (R Z2747 u119 119) u125 125),(R Z3961 u79 79),Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1367 u31 31) u59 59),(R u63 (R u55 Z2811 55) 63),Z3982⟩,⟨Z513,(R u98 Z1732 98),(R (R Z3224 u125 125) u128 128),Z4057⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z2047 103),Z3661,(R Z4137 u112 112)⟩,⟨(R u55 Z1148 55),Z2539,Z3914,(R u55 Z1148 55)⟩⟩,⟨⟨Z172,Z1423,(R (R Z2907 u119 119) u128 128),Z4004⟩,⟨Z588,(R u34 Z1802 34),Z3337,Z4074⟩,⟨Z935,(R u98 Z2145 98),Z3762,Z4154⟩,⟨Z1211,Z2624,(R Z3931 u112 112),Z1211⟩⟩,⟨⟨(R u103 Z336 103),Z1442,(R (R Z2990 u26 26) u62 62),(R Z4023 u107 107)⟩,⟨(R u13 Z630 13),Z1888,Z3491,Z4094⟩,⟨Z967,Z2229,Z3840,Z967⟩,⟨Z1231,Z2691,(R Z3948 u14 14),Z1231⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3017,(R Z4040 u109 109)⟩,⟨Z786,(R u111 (R u103 Z1993 103) 111),Z3603,(R Z4121 u107 107)⟩,⟨Z1058,Z2330,(R Z3896 u14 14),Z1058⟩,⟨Z1280,Z2753,(R Z3965 u79 79),Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1322 82),Z2788,(R (R Z3971 u79 79) u109 109)⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1666 1) 34),(R (R Z3096 u59 59) u64 64),Z4045⟩,⟨Z814,(R (R u103 Z2007 103) u119 119),Z3619,(R Z4126 u109 109)⟩,⟨Z1069,(R (R Z2376 u109 109) u112 112),Z3901,Z1069⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1389 u95 95) u123 123),(R u55 (R Z2829 u39 39) 55),Z3987⟩,⟨Z525,(R u98 Z1740 98),Z3317,Z4062⟩,⟨(R u82 Z902 82),Z2065,Z3722,Z4142⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z3919 u79 79),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z193 u66 66),Z1428,(R (R Z2933 u59 59) u61 61),Z4010⟩,⟨Z598,(R u98 Z1828 98),Z3432,(R Z4081 u107 107)⟩,⟨Z950,(R u98 Z2157 98),Z3773,Z4159⟩,⟨Z1216,(R (R Z2645 u119 119) u123 123),Z3937,Z1216⟩⟩,⟨⟨Z399,(R (R (R Z1494 u77 77) u94 94) u95 95),Z2997,Z4028⟩,⟨(R (R Z719 u70 70) u77 77),(R u34 Z1916 34),Z3505,Z4099⟩,⟨(R u82 Z1007 82),Z2240,Z3854,(R u82 Z1007 82)⟩,⟨(R Z1256 u26 26),Z2699,(R Z3954 u14 14),(R Z1256 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1334 82),Z2795,(R Z3975 u79 79)⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),(R u98 (R u65 Z1692 65) 98),Z3117,(R Z4049 u62 62)⟩,⟨(R (R Z825 u79 79) u112 112),Z2028,Z3635,(R Z4130 u109 109)⟩,⟨(R u82 Z1103 82),(R (R Z2459 u47 47) u64 64),Z3905,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),(R u55 Z2869 55),(R Z3995 u107 107)⟩,⟨Z541,(R Z1769 u39 39),Z3321,Z4066⟩,⟨(R u82 Z909 82),(R (R Z2116 u107 107) u109 109),Z3737,Z4147⟩,⟨(R (R Z1181 u95 95) u119 119),Z2597,Z3923,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1433,Z2947,(R Z4015 u62 62)⟩,⟨Z610,(R u98 Z1840 98),Z3460,(R Z4085 u112 112)⟩,⟨Z960,(R (R Z2191 u47 47) u59 59),Z3820,Z4163⟩,⟨Z1223,(R Z2670 u20 20),(R Z3941 u14 14),Z1223⟩⟩,⟨⟨(R Z403 u70 70),(R (R (R Z1499 u77 77) u95 95) u125 125),Z3004,Z4032⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z1937 98),Z3572,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u82 Z1011 82),(R (R Z2270 u107 107) u112 112),Z3863,(R u82 Z1011 82)⟩,⟨Z1265,Z2733,(R Z3958 u14 14),Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1363 u31 31) u59 59),Z2804,(R Z3979 u79 79)⟩,⟨(R Z509 u66 66),(R u34 (R Z1729 u2 2) 34),(R (R Z3122 u123 123) u128 128),(R Z4054 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z2041 103),Z3644,(R Z4134 u112 112)⟩,⟨Z1129,Z2525,Z3911,Z1129⟩⟩,⟨⟨Z139,Z1404,Z2901,(R Z3999 u112 112)⟩,⟨(R (R Z563 u79 79) u107 107),(R Z1796 u107 107),Z3328,Z4071⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2134 34),Z3758,(R Z4151 u62 62)⟩,⟨Z1192,(R u55 Z2607 55),Z3927,Z1192⟩⟩,⟨⟨(R u103 Z330 103),Z1439,(R (R Z2964 u123 123) u125 125),Z4019⟩,⟨Z615,(R (R Z1875 u5 5) u39 39),Z3465,Z4091⟩,⟨Z964,Z2223,Z3833,(R Z4167 u62 62)⟩,⟨Z1227,Z2681,(R Z3945 u14 14),Z1227⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1631 u31 31) u64 64),Z3013,Z4036⟩,⟨Z783,(R u111 (R u103 Z1986 103) 111),Z3579,(R Z4118 u107 107)⟩,⟨Z1052,(R u13 Z2283 13),Z3875,Z1052⟩,⟨Z1273,(R (R Z2748 u119 119) u125 125),(R Z3962 u79 79),Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1369,(R u63 (R u55 Z2815 55) 63),Z3983⟩,⟨Z518,(R u98 Z1735 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4058⟩,⟨(R u82 (R u65 Z862 65) 82),Z2053,Z3670,(R Z4138 u112 112)⟩,⟨(R Z1150 u31 31),(R u34 (R u18 Z2551 18) 34),Z3915,(R Z1150 u31 31)⟩⟩,⟨⟨Z184,Z1424,(R (R Z2909 u119 119) u128 128),Z4005⟩,⟨Z590,(R u34 Z1811 34),Z3339,Z4075⟩,⟨(R Z940 u20 20),(R u98 Z2148 98),Z3763,Z4155⟩,⟨Z1212,Z2630,Z3933,Z1212⟩⟩,⟨⟨(R u103 Z342 103),Z1444,(R (R Z2991 u26 26) u62 62),(R Z4024 u109 109)⟩,⟨(R u13 Z631 13),(R u103 Z1894 103),Z3493,Z4095⟩,⟨(R u82 Z997 82),Z2230,Z3841,(R u82 Z997 82)⟩,⟨Z1234,Z2693,(R (R Z3950 u14 14) u107 107),Z1234⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R (R Z1657 u95 95) u128 128),Z3071,(R Z4041 u112 112)⟩,⟨Z787,(R u111 (R u103 Z1995 103) 111),Z3613,(R Z4122 u107 107)⟩,⟨Z1059,Z2331,(R Z3897 u79 79),Z1059⟩,⟨Z1282,Z2781,(R Z3966 u79 79),Z1282⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
