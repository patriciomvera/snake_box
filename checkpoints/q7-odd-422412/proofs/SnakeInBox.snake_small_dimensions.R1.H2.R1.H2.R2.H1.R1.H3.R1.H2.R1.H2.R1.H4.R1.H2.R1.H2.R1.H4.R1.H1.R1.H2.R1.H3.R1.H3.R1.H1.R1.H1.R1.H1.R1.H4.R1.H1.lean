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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 128657491050586) (lf 548871) (lf 548871)) (lf 8633913991695816810658) (lf 66526963769431) (lf 3424567)) (node (lf 1187857) (lf 12148170901) (lf 123709890961569) (lf 10939924496)) (node (lf 7896026205551489900678) (lf 1876169) (lf 139104396091627) (lf 123155906297886)) (node (lf 123708011454617) (lf 15101206733) (lf 1761463) (lf 131953610063926))) (node (node (node (lf 2617368583) (lf 15705350250) (lf 2617368583) (lf 2617368583)) (lf 97318524477583) (lf 123709622395033) (lf 3211591)) (node (lf 679955) (lf 35737953558553) (lf 958565) (lf 16912613392)) (node (lf 7969822190145161560200) (lf 7047028807) (lf 1648379043383132206) (lf 12886237248)) (node (lf 1384611) (lf 8855446076609772716176) (lf 139104597410012) (lf 136351925076026))) (node (node (node (lf 40133852274697) (lf 136355146301546) (lf 40133852274697) (lf 40133852274697)) (lf 97318524493969) (lf 1810525) (lf 3440993)) (node (lf 117108525703317) (lf 9150418326558640242840) (lf 128108608413863) (lf 131951596797976)) (node (lf 10738720910) (lf 58829979623499) (lf 1666395641519816786) (lf 16107462768)) (node (lf 100617059377319) (lf 1744981) (lf 3449251) (lf 14630469699))) (node (node (lf 96216999387275) (lf 1466419) (lf 123709890863261) (lf 3506547)) (node (lf 87421443301523) (lf 1597507) (lf 9150666052579048063144) (lf 15436316774)) (node (lf 106113677910173) (lf 15906611405) (lf 139104933028053) (lf 128654538260526)) (node (lf 11879653513) (lf 1761367) (lf 3178789) (lf 2064451)))) (node (node (node (node (lf 1335431) (lf 16913219674) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 66526963769369) (lf 3350935)) (node (lf 114910844690577) (lf 16443154581) (lf 123709823844512) (lf 105562780467216)) (node (lf 84628054252200188107210760) (lf 1026937276964864194) (lf 139104127639725) (lf 128653464518686)) (node (lf 8265006124671624773784) (lf 16174948553) (lf 1693419988130267224) (lf 105565599039546))) (node (node (node (lf 4765048839) (lf 16242221170) (lf 4765048839) (lf 4765048839)) (lf 96768768688270) (lf 9150593986187843240088) (lf 3359063)) (node (lf 14161191059) (lf 106115288719541) (lf 2007269) (lf 95667712540696)) (node (lf 6107389971) (lf 14027399367) (lf 7583965233) (lf 14362001443)) (node (lf 1482921) (lf 102158438020455122562727954) (lf 139104597410012) (lf 117660629778496))) (node (node (node (lf 756688309946753158) (lf 16913399920) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030849681) (lf 123709890978005) (lf 3162467)) (node (lf 1237015) (lf 12550815914) (lf 15503777959) (lf 10604478494)) (node (lf 18144022437905) (lf 129207314784459) (lf 16443662563) (lf 2064419)) (node (lf 100617059360903) (lf 6241820693) (lf 3244303) (lf 1597541))) (node (node (lf 9731956871) (lf 11289920815357025861650) (lf 8265136760400524181660) (lf 3375481)) (node (lf 100615985504407) (lf 811075) (lf 1925227) (lf 16644276344)) (node (lf 123705863954585) (lf 13624729743) (lf 9298276040563618513108) (lf 16912859182)) (node (lf 15637749897) (lf 1540279456911376406) (lf 3309861) (lf 14362124374)))) (node (node (node (node (lf 1597579) (lf 128657893703776) (lf 1597579) (lf 1597579)) (lf 1433647) (lf 136904298930391) (lf 3522881)) (node (lf 936845490254913678) (lf 1396146674501828646) (lf 1859683) (lf 119856431841296)) (node (lf 119309428007061) (lf 15503794375) (lf 9298226494919463764140) (lf 16912728094)) (node (lf 319523) (lf 16174948497) (lf 16712114409) (lf 119859250413626))) (node (node (node (lf 13355786375) (lf 2064613) (lf 13355786375) (lf 13355786375)) (lf 35737416622097) (lf 1558296054712647754) (lf 3539287)) (node (lf 945853788350218387) (lf 136902151184567) (lf 7047274535) (lf 10201096216)) (node (lf 14765260957) (lf 14564335817) (lf 132506789224625) (lf 15033172003)) (node (lf 1876149) (lf 120410819158163) (lf 3219847) (lf 126456722931776))) (node (node (lf 13624270987) (lf 106114751733905) (lf 139103053766869) (lf 3178857)) (node (lf 47830836387863) (lf 2588730) (lf 66528037642313) (lf 12483526714)) (node (lf 53328528793617) (lf 129207314768011) (lf 1099011914909499570) (lf 11677491246)) (node (lf 8486322024707362447522) (lf 16443416787) (lf 3424537) (lf 15704342595))) (node (node (lf 96217938911371) (lf 133603213615283) (lf 53332555800609) (lf 3539321)) (node (lf 100615985488019) (lf 1859779) (lf 130307900137643) (lf 95668115193886)) (node (lf 88521223381137) (lf 13960265870) (lf 2040039) (lf 13087719478)) (node (lf 129204361732267) (lf 14564384967) (lf 3309863) (lf 131955757547606)))) (node (node (node (node (lf 1105927) (lf 16913268832) (lf 1105927) (lf 1105927)) (lf 3154436111) (lf 136904298930389) (lf 3227973)) (node (lf 172051) (lf 12282388631) (lf 8929260084949279064226) (lf 128652524994576)) (node (lf 7969714099905612644488) (lf 15503777927) (lf 925743) (lf 12215148598)) (node (lf 1400995) (lf 132506252353737) (lf 16712016057) (lf 126456320278586))) (node (node (node (lf 11208417415) (lf 136354877866086) (lf 11208417415) (lf 11208417415)) (lf 106114751783085) (lf 14765744338) (lf 3490139)) (node (lf 117108257235091) (lf 106115288604825) (lf 15638257891) (lf 123155503644696)) (node (lf 1288047087694561294) (lf 14564270217) (lf 132506722107568) (lf 15436374118)) (node (lf 56628540203047) (lf 8043744303020015894674) (lf 3285391) (lf 136352327729216))) (node (node (lf 17043571204103) (lf 7084346957107568115856) (lf 139103053766813) (lf 3211631)) (node (lf 30238650327047) (lf 12953518240) (lf 132506789404841) (lf 14362574934)) (node (lf 53330676293657) (lf 14832738507) (lf 1675405039932047444) (lf 123156980039726)) (node (lf 12416524455) (lf 16443482325) (lf 3408159) (lf 16241279043))) (node (node (lf 10671480967) (lf 6863008549520194945170) (lf 1585320401323032608) (lf 3383707)) (node (lf 118209782210711) (lf 1646787) (lf 1062978719843958954) (lf 10603749406)) (node (lf 123705863938193) (lf 53331750395921) (lf 1990871) (lf 12214640694)) (node (lf 129205167055019) (lf 14430036119) (lf 3309875) (lf 123159932829786))))) (node (node (node (node (node (lf 1161964990027153414) (lf 131956025983066) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 8633859947400709554314) (lf 53332287348761) (lf 3506487)) (node (lf 44533509398537) (lf 16443154611) (lf 123709890896033) (lf 95667175669776)) (node (lf 7896026205551422750854) (lf 1745101) (lf 132507057873101) (lf 10604027934)) (node (lf 123708011454609) (lf 16174948557) (lf 1117025763931635894) (lf 133053121708086))) (node (node (node (lf 4764852231) (lf 16107044965) (lf 4764852231) (lf 4764852231)) (lf 96218744414351) (lf 136904298930329) (lf 3342663)) (node (lf 5570453523) (lf 66524816023607) (lf 1876195) (lf 10470227992)) (node (lf 3959676947) (lf 7047094345) (lf 1974385) (lf 1597475)) (node (lf 1417379) (lf 1728595) (lf 16980541676) (lf 16912957498))) (node (node (node (lf 84122371432583) (lf 16913350762) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849705) (lf 53332555817045) (lf 3490145)) (node (lf 117110136348821) (lf 1531963) (lf 15504007367) (lf 133051108442136)) (node (lf 87971601760398) (lf 1486246156249423938) (lf 1666395641519816754) (lf 16241279011)) (node (lf 96218610196615) (lf 6241820755) (lf 3514795) (lf 14631329882))) (node (node (lf 9731956875) (lf 63225878470707) (lf 139103322218653) (lf 3539315)) (node (lf 100615582834835) (lf 581699) (lf 8855486620552901755048) (lf 15704752234)) (node (lf 123705863954589) (lf 14027415751) (lf 139104933028021) (lf 131953073193006)) (node (lf 15637815465) (lf 1540279456911474758) (lf 3195173) (lf 2064579)))) (node (node (node (node (lf 1597575) (lf 15033213024) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 123709622509781) (lf 3375425)) (node (lf 792721505079378056) (lf 1098979476296319124) (lf 123709823778976) (lf 9664225296)) (node (lf 101715094462613) (lf 1630279) (lf 139104396091597) (lf 131951999451166)) (node (lf 8265006124671624741008) (lf 14027399313) (lf 1693419988130267192) (lf 12482797626))) (node (node (node (lf 9597689991) (lf 16643981413) (lf 9597689991) (lf 9597689991)) (lf 96768768655502) (lf 9150562459341049888920) (lf 3408215)) (node (lf 12013723795) (lf 101717107974297) (lf 1892455) (lf 100065759117336)) (node (lf 10738704532) (lf 14564270279) (lf 132507057856721) (lf 14362632278)) (node (lf 1876137) (lf 120410953392339) (lf 3162371) (lf 119859653066816))) (node (node (node (lf 900812294115631238) (lf 136355683172466) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751766673) (lf 123709890977997) (lf 3195235)) (node (lf 17044108140563) (lf 1532082) (lf 1044962122311188646) (lf 1335452)) (node (lf 35736342749209) (lf 15772377291) (lf 16443662515) (lf 2064547)) (node (lf 127005875364007) (lf 7852433429) (lf 3178773) (lf 1876163))) (node (node (lf 96217938927759) (lf 102816619602099) (lf 9298154428528259072156) (lf 3424633)) (node (lf 118208171548823) (lf 1630403) (lf 7181459531) (lf 2064540)) (node (lf 106113677910161) (lf 13960298694) (lf 9298276040563618513076) (lf 102266795671606)) (node (lf 1400875) (lf 1540278906820018198) (lf 3326245) (lf 15369683030)))) (node (node (node (node (lf 1335443) (lf 131956428636256) (lf 1335443) (lf 1335443)) (lf 26941189316623) (lf 123709622509721) (lf 3547567)) (node (lf 7674638256168252850312) (lf 1396146674501828630) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 101715631349897) (lf 13490512007) (lf 9298240007367613317292) (lf 11677319203)) (node (lf 417827) (lf 132506252353741) (lf 16712114393) (lf 123157785346106))) (node (node (node (lf 10134610055) (lf 128658296356966) (lf 10134610055) (lf 10134610055)) (lf 62126769446959) (lf 121510733439179) (lf 3359067)) (node (lf 151738241949714) (lf 106115288703129) (lf 6913024071) (lf 13087473688)) (node (lf 14765236372) (lf 15638077641) (lf 132506990739664) (lf 15033720928)) (node (lf 1026919682631073954) (lf 133605361377491) (lf 3227907) (lf 128655746220096))) (node (node (lf 13624500363) (lf 132504104607913) (lf 121510733455517) (lf 3211625)) (node (lf 47832447000599) (lf 1581121) (lf 13282160193960349040712) (lf 12886179904)) (node (lf 53330676293663) (lf 8634058123378647646346) (lf 2007157) (lf 13087653934)) (node (lf 8486285992611741450374) (lf 14295916693) (lf 3490073) (lf 15705071722))) (node (node (lf 10671480971) (lf 102816619585683) (lf 1585320401323098192) (lf 3187075)) (node (lf 118208171532435) (lf 598083) (lf 129207851638955) (lf 100066161770526)) (node (lf 106113677893785) (lf 13557612686) (lf 2040023) (lf 117659958689846)) (node (lf 102815948431499) (lf 14430134471) (lf 3326247) (lf 133055269191766)))) (node (node (node (node (lf 1006706695) (lf 15435874405) (lf 1006706695) (lf 1006706695)) (lf 11142049619144025096206) (lf 123709622493337) (lf 3293509)) (node (lf 3422724115) (lf 12282290327) (lf 8929278099347788546210) (lf 131951059927056)) (node (lf 7969822190145161576596) (lf 8486466154191170060422) (lf 876647) (lf 12482723875)) (node (lf 1466531) (lf 123709085524113) (lf 136905641238745) (lf 128655343566906))) (node (node (node (lf 13355901063) (lf 16913317990) (lf 13355901063) (lf 13355901063)) (lf 97318524526737) (lf 14765744330) (lf 3244381)) (node (lf 99516339626131) (lf 136902151184553) (lf 128108608643271) (lf 15369175064)) (node (lf 88521357582479) (lf 15638012041) (lf 1085497268139327664) (lf 15704342563)) (node (lf 56628540137479) (lf 8929188018558074372242) (lf 3293443) (lf 16913006656))) (node (node (lf 25840603766799) (lf 8855301943827497320616) (lf 139103322218709) (lf 3285391)) (node (lf 47830836371463) (lf 12953452704) (lf 136905372803273) (lf 14631010394)) (node (lf 53330676293649) (lf 15906480331) (lf 139104933028083) (lf 11677769774)) (node (lf 11342766217) (lf 14832803989) (lf 3440927) (lf 16241942642))) (node (node (lf 11745222791) (lf 8929043885775664726162) (lf 1585320401054597152) (lf 83572547584016)) (node (lf 7895918115861830975622) (lf 1679555) (lf 129758144315562) (lf 13087522846)) (node (lf 123708011454621) (lf 62128917192777) (lf 1990839) (lf 15369420854)) (node (lf 129204361715851) (lf 972895731106496662) (lf 3326259) (lf 14630559834))))) (node (node (node (node (node (lf 1138823) (lf 133055537627226) (lf 1138823) (lf 1138823)) (lf 8633913990596238000266) (lf 66526426882121) (lf 3522871)) (node (lf 97317584773263) (lf 12416622741) (lf 123709622460577) (lf 100065222246416)) (node (lf 1253401) (lf 1876173) (lf 132507057873069) (lf 15369224222)) (node (lf 7084274890716363292816) (lf 14027432081) (lf 2039929) (lf 136351656640566))) (node (node (node (lf 2617434119) (lf 16108003440) (lf 2617434119) (lf 2617434119)) (lf 96768768688294) (lf 136903761928345) (lf 3342667)) (node (lf 10134659219) (lf 66524279136281) (lf 1908965) (lf 86871619387416)) (node (lf 6107160595) (lf 5436416009) (lf 7584161873) (lf 1335363)) (node (lf 1482915) (lf 63227757764691) (lf 16980541660) (lf 12885450816))) (node (node (node (lf 92919001391241) (lf 133057014022256) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783057) (lf 53332555817037) (lf 3514795)) (node (lf 954862087250813074) (lf 483379) (lf 15504007335) (lf 136349643374616)) (node (lf 10671538318) (lf 14698520779) (lf 1666395641519685682) (lf 16241680498)) (node (lf 127005338443943) (lf 5704933397) (lf 3547567) (lf 15033172035))) (node (node (lf 87420906365063) (lf 63225610002451) (lf 139103053717661) (lf 3309941)) (node (lf 118207768879251) (lf 614467) (lf 9150634525732254580904) (lf 16107405424)) (node (lf 88521357598865) (lf 14027415695) (lf 136905641074869) (lf 133052584837166)) (node (lf 12416524425) (lf 12617969311018801217558) (lf 3227941) (lf 119861129461846)))) (node (node (node (node (lf 1204363) (lf 15369764960) (lf 1204363) (lf 1204363)) (lf 15906250925) (lf 119311441764505) (lf 3440961)) (node (lf 936836693155233928) (lf 1499191) (lf 123709555343520) (lf 13087408144)) (node (lf 101715631349911) (lf 12027736542807803314182) (lf 139104396091565) (lf 133051511095326)) (node (lf 8265006124671490523280) (lf 16175079633) (lf 1693419988130136120) (lf 13087752250))) (node (node (node (lf 10134560903) (lf 16644874360) (lf 10134560903) (lf 10134560903)) (lf 96218677297294) (lf 9150593986187843141784) (lf 3424599)) (node (lf 14161207443) (lf 106115288719529) (lf 7047274595) (lf 102264782405656)) (node (lf 120957017759892) (lf 15638012103) (lf 132507057856689) (lf 14630469667)) (node (lf 1482925) (lf 118211795902611) (lf 3187075) (lf 123158187999296))) (node (node (node (lf 900812294652502150) (lf 16913416306) (lf 900812294652502150) (lf 900812294652502150)) (lf 132504104607917) (lf 139103322218715) (lf 3309923)) (node (lf 30238247673875) (lf 1532074) (lf 1908841) (lf 11678220334)) (node (lf 53328528793625) (lf 14698504331) (lf 134706483585203) (lf 100067235512366)) (node (lf 127005338427527) (lf 14564368595) (lf 3277077) (lf 15435874371))) (node (node (lf 10671497359) (lf 100617462112403) (lf 1843297) (lf 3449251)) (node (lf 100615582834823) (lf 1663171) (lf 130307900334283) (lf 10603487262)) (node (lf 123705863954577) (lf 114362766901390) (lf 9150688575524852891828) (lf 105565330604086)) (node (lf 102816082665643) (lf 14564384979) (lf 3162407) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 133055940280416) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 119311441666201) (lf 3178821)) (node (lf 936845490254913672) (lf 1396146674501730326) (lf 133606435250403) (lf 15369109520)) (node (lf 119309428072601) (lf 15503909063) (lf 925803) (lf 11678277678)) (node (lf 811043) (lf 123709085556881) (lf 16712114361) (lf 12483076154))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 62125695688721) (lf 120960977617098) (lf 3391835)) (node (lf 86321931657363) (lf 136902151184565) (lf 6913024039) (lf 117657945423896)) (node (lf 120957017759892) (lf 14027399305) (lf 132506990739632) (lf 1335397)) (node (lf 1368103) (lf 120410953375891) (lf 3252619) (lf 131954281152576))) (node (node (lf 111062084075659) (lf 132503030800529) (lf 139103053766861) (lf 3309929)) (node (lf 30238650327059) (lf 1441187618644951072) (lf 136905372803303) (lf 1278019)) (node (lf 35736342700049) (lf 6241787981) (lf 66528306159701) (lf 117659421818926)) (node (lf 8486322021408760414342) (lf 14832836821) (lf 3522841) (lf 16107044931))) (node (node (lf 11745222795) (lf 133603213631667) (lf 12986944727638820388896) (lf 3219847)) (node (lf 100615985488007) (lf 630857) (lf 129758144512202) (lf 102265185058846)) (node (lf 123705863938201) (lf 1712209) (lf 2039991) (lf 119858981978166)) (node (lf 129205167038635) (lf 118211661586583) (lf 3359023) (lf 136353804124246)))) (node (node (node (node (lf 2617319431) (lf 15436914790) (lf 2617319431) (lf 2617319431)) (lf 97318524510375) (lf 136903762026649) (lf 3342661)) (node (lf 188435) (lf 828762948696850582) (lf 827491) (lf 133050571571216)) (node (lf 7969822186296669536392) (lf 1646665) (lf 876591) (lf 12483584058)) (node (lf 1859747) (lf 132505178546321) (lf 1121530463204868280) (lf 131953878499386))) (node (node (node (lf 13356032135) (lf 131957099724906) (lf 13356032135) (lf 13356032135)) (lf 132503030849709) (lf 120960977617098) (lf 3318163)) (node (lf 117108525670547) (lf 136902151184537) (lf 15638257863) (lf 126454038577176)) (node (lf 87971601760398) (lf 8560262142083443769480) (lf 1990771) (lf 15704809578)) (node (lf 10847144907794593103878) (lf 8929206032956583854226) (lf 3326211) (lf 14362001475))) (node (node (lf 1215997189231337478) (lf 8855234388183685070992) (lf 123709890928797) (lf 3359091)) (node (lf 47832447049751) (lf 106115221553312) (lf 136905372803241) (lf 15033663584)) (node (lf 88521357631641) (lf 14832771277) (lf 139104664576213) (lf 15369355310)) (node (lf 15637749927) (lf 16443416725) (lf 3490079) (lf 16643981379))) (node (node (lf 11745353871) (lf 8929061901273685835922) (lf 12986944727638820388896) (lf 10470162448)) (node (lf 7896026205551489900690) (lf 1679561) (lf 1062978719843958954) (lf 117658348077086)) (node (lf 106113677861009) (lf 53331750363153) (lf 1892567) (lf 126456051843126)) (node (lf 129205167022219) (lf 1777753) (lf 3359031) (lf 15369715802))))) (node (node (node (node (node (lf 1204359) (lf 136354072559706) (lf 1204359) (lf 1204359)) (lf 8633913991695749628042) (lf 66526426882073) (lf 3244349)) (node (lf 97317584773257) (lf 16443187381) (lf 123709823844560) (lf 102264245534736)) (node (lf 84628054252200188107210772) (lf 1876181) (lf 139104127639757) (lf 126454441230366)) (node (lf 8264866511433774596240) (lf 15101206729) (lf 66528305946681) (lf 16912924726))) (node (node (node (lf 4764917767) (lf 16241279077) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 9150593986187843240136) (lf 3277139)) (node (lf 12013707411) (lf 66524816023577) (lf 1941733) (lf 10939990040)) (node (lf 6107389983) (lf 7047028745) (lf 7584161841) (lf 1597603)) (node (lf 1417385) (lf 63228026216531) (lf 16980476124) (lf 13087801408))) (node (node (node (lf 110511187435657) (lf 136355548954736) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607919) (lf 1567303803656110156) (lf 3539297)) (node (lf 954862087519248530) (lf 12550815914) (lf 127008828350631) (lf 16912678936)) (node (lf 1318945) (lf 15772262603) (lf 1666395090623021106) (lf 16644333688)) (node (lf 100616656707719) (lf 7852499029) (lf 3383707) (lf 15033983072))) (node (node (lf 96216999387271) (lf 11289668611578869858322) (lf 139103053652125) (lf 3252619)) (node (lf 87421443301511) (lf 680003) (lf 9150666052578913616040) (lf 16241623154)) (node (lf 106113677910169) (lf 14027382927) (lf 139104664330421) (lf 136351119769646)) (node (lf 15637881001) (lf 1540279456911474710) (lf 3260709) (lf 123159664394326)))) (node (node (node (node (lf 1335435) (lf 126458870415456) (lf 1335435) (lf 1335435)) (lf 129754184655018) (lf 123709622509769) (lf 3506497)) (node (lf 936845489248256136) (lf 31339772796951) (lf 1013430876934635680) (lf 117657408552976)) (node (lf 101715094446217) (lf 14430052551) (lf 8855504637150434525356) (lf 136350046027806)) (node (lf 1335331) (lf 15101206673) (lf 1693419987324829752) (lf 117660227125306))) (node (node (node (lf 11208302727) (lf 2064485) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 1794139) (lf 3490135)) (node (lf 14161436819) (lf 106115288719513) (lf 7047274567) (lf 105563317338136)) (node (lf 120957017759892) (lf 13490512009) (lf 132507057660081) (lf 14631067738)) (node (lf 1876141) (lf 133605361361107) (lf 3195139) (lf 15369502784))) (node (node (node (lf 11476787339) (lf 16913465464) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 123709890977949) (lf 3342691)) (node (lf 30238650343447) (lf 12550815914) (lf 66528037642343) (lf 12215091254)) (node (lf 35736342749201) (lf 15772246155) (lf 16309313747) (lf 105564793733166)) (node (lf 6715398561535624495238) (lf 14832804051) (lf 3375385) (lf 15436636262))) (node (node (lf 11745239183) (lf 102816485367955) (lf 53332555800657) (lf 3506553)) (node (lf 118207768879239) (lf 1728707) (lf 130307900334251) (lf 10940039198)) (node (lf 123708011454623) (lf 13960298638) (lf 2040051) (lf 12214362166)) (node (lf 96218878664843) (lf 119311441748119) (lf 3211559) (lf 128657222615126)))) (node (node (node (node (lf 873787397950750854) (lf 136354475212896) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288719375) (lf 136903762043033) (lf 3195205)) (node (lf 1204243) (lf 1396146124410372118) (lf 8634112179769926238370) (lf 126453501706256)) (node (lf 6789122479188201341064) (lf 14430036103) (lf 925799) (lf 12214255651)) (node (lf 1368227) (lf 132505178579089) (lf 16712016089) (lf 15369453626))) (node (node (node (lf 13355835527) (lf 133056342933606) (lf 13355835527) (lf 13355835527)) (lf 62126769446929) (lf 120960977617098) (lf 3440987)) (node (lf 99516071190675) (lf 136901614280857) (lf 6912794663) (lf 119856968712216)) (node (lf 1302559) (lf 15638143177) (lf 132506990543024) (lf 15435874339)) (node (lf 30239724199943) (lf 133605361344659) (lf 3260675) (lf 133053792796736))) (node (node (lf 1171471) (lf 132504104607889) (lf 121510733389981) (lf 3162479)) (node (lf 47832446984211) (lf 12953518256) (lf 132506789404873) (lf 1597596)) (node (lf 53328528744465) (lf 14027432139) (lf 1675403390463279188) (lf 119858445107246)) (node (lf 11879653543) (lf 16443449557) (lf 3359007) (lf 16107724912))) (node (node (lf 96217938911367) (lf 133603213598867) (lf 1585320401323098144) (lf 3416479)) (node (lf 118208171532423) (lf 11953940565911115726914) (lf 129758144512170) (lf 105563719991326)) (node (lf 106113677893777) (lf 62128917192781) (lf 1990887) (lf 123157516910646)) (node (lf 102816082649227) (lf 14430134423) (lf 3277107) (lf 16913186902)))) (node (node (node (node (lf 4764803079) (lf 15704342629) (lf 4764803079) (lf 4764803079)) (lf 97318524510351) (lf 136904298930377) (lf 3162439)) (node (lf 417811) (lf 1515577) (lf 860261) (lf 136349106503696)) (node (lf 7969822190145161576584) (lf 5436416071) (lf 843823) (lf 12885426211)) (node (lf 19596607522) (lf 132506252353681) (lf 139104664527069) (lf 133053390143546))) (node (node (node (lf 7305658333200028598407) (lf 133056611369066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783081) (lf 14698561738) (lf 3375457)) (node (lf 99516339658901) (lf 9150449853405433594024) (lf 15638257831) (lf 128653061865496)) (node (lf 10738720918) (lf 1663051) (lf 64329148424243) (lf 16107044899)) (node (lf 10847144912192639614982) (lf 8929206034056095482002) (lf 3350935) (lf 14362894422))) (node (node (lf 87420906365067) (lf 8855301943827363070096) (lf 139103322218701) (lf 3391859)) (node (lf 47832446984199) (lf 106115221553312) (lf 132506789159081) (lf 1876124)) (node (lf 88521357631633) (lf 15906513101) (lf 139104664576181) (lf 126455514972206)) (node (lf 12416589993) (lf 9003002018649834406036) (lf 3522847) (lf 16644595832))) (node (node (lf 6420178585566483398790) (lf 12416622771) (lf 123709890961617) (lf 86871082516496)) (node (lf 7896026202252887867526) (lf 1745097) (lf 129207784521898) (lf 119857371365406)) (node (lf 123705863905425) (lf 62128917192721) (lf 1892535) (lf 128655075131446)) (node (lf 6862972516324592599178) (lf 53332287348821) (lf 3408183) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8d611a82370e9d 0x8d434182330d11 0x21461988308846b 0x214e1b9832906dd) (w 0x215641a85190ebd 0x215428b851f0ec5 0x175e33c85d690ab 0x205a42bc1270f31)) (q (w 0x1af242cc80f099e 0x19e4305485b8812 0x204c20486c090bb 0x49c3d0485f908e) (w 0x218e403870f10c3 0x1bc432c38506dd 0x18462e2861090cf 0x216c407486985aa))) (q (q (w 0x170c307485b9072 0x19aa435c5dd05aa 0x21be306886d8cda 0xc22438c2d50b16) (w 0x19e42fa4415882a 0x21ce33686408beb 0x21d623d866b8cd6 0x54c23d48778b1a)) (q (w 0x215e42b87fe90f3 0x19a243dc5d70c7d 0x19e431f487d8cf2 0x20d41bf869690ff) (w 0x1c2c1bf867e9103 0x1e74093870a9107 0x21f42fe48859006 0x221e093878e90fb)))) (q (q (q (w 0xb22444c34b0869 0xbc427a488b83f2 0xd5c428488d85da 0xc22448c371111f) (w 0x67a1c2c3850716 0xd3421d45e98bd2 0x17162e285de9127 0x17942da860705a1)) (q (w 0x7e411642d1833e 0x177e0a381408b6b 0x179616a852908f5 0xdc2303c2770595) (w 0x7e437a48958616 0x49c38048978de2 0x226e09387069133 0x11ea44ec0e70285))) (q (q (w 0x20d244fc37f02ae 0xdca450c5150a36 0x53c34948919122 0x57436c48a382a6) (w 0x11ec20084090d6a 0x9dc00b48a5828e 0xe3c1b848a78336 0x22ae07c81449153)) (q (w 0x1392456c2a30521 0x4e2457c32d0982 0x168a458c14d019e 0x11343dd48b38416) (w 0x14ca45ac7ab0f5a 0xf3444748b78a02 0x10ec21c84890916 0x22ee28084f49173))))) (q (q (q (q (w 0x123245ec2b30365 0xe3424648bf8842 0x230e075813e9183 0x502462c6f10eaa) (w 0x1cac00b48c780fa 0x232e03888c98f7e 0x190a466c07d0e99 0x233e30786438c8a)) (q (w 0x94c16e48d188f2 0x23561cc848c91a7 0xa542e0c5c10c01 0x18ce33c86328c03) (w 0x118c09a48d78c7e 0x1f0c397801691b3 0x1d2c3f180168e5f 0x1e9c390801691b7))) (q (q (w 0x1ccc3e380168e43 0x1e3438e80168e67 0x23761c383088e3b 0x1224246845f08b6) (w 0x238618a836a91bf 0x122a46ec44b11b9 0xc2422f88e38702 0x239646f84210836)) (q (w 0x239e22f845b0611 0x10ea45ec2b91179 0x23ae22a88e9868a 0x2392206c40d0829) (w 0x168a20ac7c30ffa 0x1cca476c4a70952 0xe0418448ef80e6 0xbb4177843491e3)))) (q (q (q (w 0x23d633c85fc91e7 0x23e614a88f78c16 0x168247dc5c30c05 0x18b247ec4a70952) (w 0x24062ed88ff8cda 0x19e4314490387d2 0x176a483c669120b 0x1c6400b49098b82)) (q (w 0x8e416d47198ee2 0x1dcc15187f49217 0x1154184490d8f52 0x1dcc2008784921f) (w 0x241431f49118eee 0x170e2e185dc9227 0x205a2eec85d0c51 0x18a63bb87ad0546))) (q (q (w 0x50242ec4490611 0x1f4114491580e6 0x9a42dc85f6922f 0x1cac0d945b98bce) (w 0x185417b45f78fd6 0x6640cd82c88e57 0x246447688bc9233 0x20c43a581b29233)) (q (w 0x1d2e15982b91232 0x134a48dc5191091 0x17aa48ec5190a3e 0xb322dfc19f0b7e) (w 0x2b421c45eb83da 0x24860388140923f 0x892491c0e1027d 0x1c40a2492583f2)))))) (q (q (q (q (q (w 0x24a60fc84fa924f 0xb5a495c07d0289 0x125427b492d848e 0x24c61cc88e6925f) (w 0x18ac31ac6770c69 0x1c44498870a9267 0xe3442449318e0a 0x24de12682da926b)) (q (w 0x1fa49cc18105b1 0x24ee1b8836b00a2 0xc2249ec2eb0635 0x122c1b582ed06b2) (w 0x240e4818138927f 0x25063e785170fad 0x250e38585150e11 0x14c4a2c1cb0459))) (q (q (w 0x1d41b8836f0636 0x25261d387fe928f 0xb32435c86b0271 0x1d4c00b494b83ee) (w 0x7dc114494d8e2a 0x74a4a8c075129f 0xccc27241d3832e 0x20f24a9c5370a6a)) (q (w 0xb224aac51b0a2e 0xcdc29c495784d6 0x14743b149598662 0x14543b0495b907a) (w 0x1d9a4adc95b0a32 0x20424aec7550802 0x25863ac895f8a3a 0x258e1c484d70679)))) (q (q (q (w 0x259617f83030741 0xb024b3c31906e1 0xb524b4c1a7035a 0xe8c21f496b8462) (w 0x19e633c865c92db 0x3ac4b7c15d027d 0x25ce13982ca92e3 0xfea0e8c1d903a1)) (q (w 0xfea4bac2eb05de 0x10fc1a28369081a 0x17fa4bbc3b501ca 0xdca2ffc65f0cee) (w 0xbbc21f4979862e 0x19a42c7497b85da 0x3dc079801692fb 0x2606253851092ff))) (q (q (w 0x260e2be8579106d 0x260c3f685770fe5 0x261613f82ca9307 0xb2a4c3c161027d) (w 0x19cc2d5498984c2 0x67c00185e11317 0x263e2aa858c931b 0x16be2d885af0005)) (q (w 0x14e22d8c4090b19 0x19dc32f499186ca 0x171c32e85428cbf 0x20e42be87f48b8f) (w 0x15c42b987ec8cbb 0xa8c3d9465d8cba 0x15cc3f946779082 0x15e43fa49938ade))))) (q (q (q (q (w 0x1fca4c9c9931096 0x1e0a4cac7730af6 0x26564ca85810af2 0x16ae2d685ab0005) (w 0x5022d6c3291279 0x102423e499782c2 0x266601d837088fb 0x163a48fc91f0289)) (q (w 0xdba43ec29510fa 0x8122d6c3730b5a 0x8b4115899b8412 0x267e05582ca933b) (w 0x26860cb81990459 0xa8c362499d933a 0x94c16b49a38542 0x1d34151874e934b))) (q (q (w 0x26a61c48308934f 0xeac1b0836b0a26 0xfce21f843b07e6 0xb2a2d8c2a50b61) (w 0x82c1f949ab815e 0x128c24c43f389ea 0x1e40a149ad833a 0xa940b386b8935f)) (q (w 0x18a640b828d0c52 0x13fa4d8c34b06e5 0x15e44d6834b07e6 0x14427f43f38afa) (w 0xa8c16a49b3809e 0x26de28084f6936b 0x8aa4dcc5530b45 0xf6423449bb807a)))) (q (q (q (w 0x16924dec5a30b4e 0x14042d049bf8aa6 0x270e15186f69383 0x5024e2c2630a8d) (w 0x3a409f49c7809e 0x15c42b784989393 0x15ec2bf84989397 0x243e228890e939b)) (q (w 0xed421f49cf886a 0x274e1eb856c93a3 0xfea4eac4590871 0x275e00a840d01ca) (w 0x26fa4ecc2830b49 0x83411449db8882 0x75c11449dd8416 0x75c01c81d493bf))) (q (q (w 0x5124f0c229045a 0xf442d249e38072 0x279e1e883ba93cb 0xdc24f4c2ad05ad) (w 0x14bc28749eb8712 0x27be0b086d893db 0xb5a4f8c4d70a65 0xf642d349f3853e)) (q (w 0x237622488dc93eb 0x121a4fbc489091a 0x1f44a649f9871a 0x1e444e49fb80f2) (w 0x27f6266858e913b 0x1a6a4ffc5610b49 0x84411987630462 0x280e0da82949403))))))) (q (q (q (q (q (q (w 0xe1c1c0885d0875 0x281615287b890bb 0x10fa4f1c07913c5 0x58c3694a078766) (w 0x282e22583089413 0xdba506c3d50611 0xc3c1b54a0f80fa 0x284e225843a9423)) (q (w 0xd6421c4a158612 0x14dc0f184e4942f 0x103c1844a198a66 0x58c2454a1b8816) (w 0x287e20f8308943b 0x282a510c3cf0611 0x101c2c644498892 0x288e22c87ba9417))) (q (q (w 0xb6a512c1fb0459 0xe1c4784a2784ba 0x28a603e837291e3 0x4fa515c38d06d5) (w 0x1a9c00b4a2d81e2 0x6b451346a78d66 0x262c30a4a278352 0x50230ac2f70006)) (q (w 0x68400b498b80be 0xb640ef82c08343 0xe641844a2f85b6 0x28ce07b813e9463) (w 0x10ac246835d0911 0xb6251ac2fd0606 0xcc424442b18562 0xf5c2d04a378916)))) (q (q (q (w 0x28ee47988b89473 0x28f602f816d0281 0x11ea24bc4a3092d 0x9d41654a3f86fe) (w 0x29060fe82cc84eb 0xdaa521c1691245 0x11342d24a458696 0x292602d8684948f)) (q (w 0x16943b44a4b8e9a 0x16e62dc819e949b 0x10fa527c87b08ed 0xe542454a17942e) (w 0x15f424c4a518306 0x242409c44998af2 0x15342b649098526 0xd84288454d8506))) (q (q (w 0x294e12985348a23 0x11ea52ac4d50a71 0x29661f48a579226 0xc2252dc17305b1) (w 0x14e252ec4210836 0x163c1178a5f899a 0x287a530c2a705aa 0xe4c5184a1f8832)) (q (w 0x14cc10685109463 0xa0c1644a638a72 0x102443a858e94cb 0xac0264875899e) (w 0x8b2533c0950122 0xd449d49df93be 0x1914330493b86e2 0x1892534c6390a82))))) (q (q (q (q (w 0xc1a185bd0c12 0x189628384f48687 0x1b40a04a6b868e 0x29be2ae876894db) (w 0xa4c47dc8fb0c5d 0x29ce280876894e3 0x18b6316887308ed 0x4e2439c39110a9)) (q (w 0x29de1f38a759202 0x1aa253cc25105b9 0x187417b4a7b829a 0x17f643f85fc8c3b) (w 0x239243fc0730289 0x51c09f4a7d8302 0x18be322862e94ff 0xb72540c45b0ed1))) (q (q (w 0x140442a48bd917a 0x184c3024a838ed2 0xdbc01b836a8c0b 0x2a0a543c38d150b) (w 0x1b43784a838aee 0x2a1418d4a898d06 0x58c378431b86d6 0xd7c2434a8b8d9a)) (q (w 0x18f43324a8d86c2 0x2a3e17b85570c36 0x1a0c35482571179 0x54c0a8814d0e9e) (w 0x22f63ae8715028e 0x2a4632088ff07cd 0x2a4e1ad83610875 0xdc230cc61905ed)))) (q (q (q (w 0x6043544a95806a 0x2a5e3a689a7054a 0x168a54cc5a30ed1 0x29ec3784a9b8ab6) (w 0x5c4bf80e514f7 0x1b3238ac7530e2a 0xd1c18d497f88ce 0xd242258434953b)) (q (w 0x186e30d82f6886b 0x162254fc8e70b4d 0x25fc2d34aa18cd6 0x1d743a983090ed2) (w 0x56c544497f9506 0x54c4624a8982a6 0x1a0a551c3e1028e 0x54c0a8874f04ae))) (q (q (w 0x18e63228638954b 0xa4a54cca831531 0x29bc4bf4aa781ba 0xf7e06083de92ff) (w 0x16824bfc97f1531 0x1b41d04a6f88a2 0x157422d85a09533 0x2a940d389529553)) (q (w 0x123245ec75d117a 0x14ca555c48b07aa 0x2a7c3b44aad89aa 0x2a0e54187530eba) (w 0x284a557c17b0d99 0xbc44d64ab18692 0x125e0ce8496935b 0x15a20e7c197039d)))))) (q (q (q (q (q (w 0xbbc1dc45698952 0x15b6254856c8773 0x9ea24dc19d0935 0xbbc1de427b8336) (w 0x7fe0cc81fe877b 0x812100c1990401 0x66410142058332 0xeee17783ba8407)) (q (w 0x7521dfc2ef077d 0x66c13e41d5832e 0x22be25288ae84fb 0x9e22b5c4a90ad5) (w 0x66410342798336 0xd4e1768352840f 0x223a287c4a70a1d 0x1294270488f85da))) (q (q (w 0x138e25284e289c3 0x144a273c4a509cd 0x12942724513894e 0x27ee03989fa89cb) (w 0x279a0e8c19703a1 0x12a44e949e785de 0x272e0ce89ca93a7 0x27324cdc1991335)) (q (w 0x12a42a649cd833a 0x12660ce84988a9b 0x155a269c49f09a5 0x12842ac45578942) (w 0x9a60c982688ab3 0xea2133c19304cd 0x6440df43a985ce 0x6f60c881bc837f)))) (q (q (q (w 0x124a186c2e30619 0x127c48e4493832a 0x258e1888962923b 0x28924f6c4a713d9) (w 0x1bec4984a2580e2 0x26864d089e09263 0xd0a1f9c97b07e5 0x444a3434385ca)) (q (w 0x25de4bd8976928f 0xa2ddc5bb0005 0x16cc00145bd8b7a 0xe2db80028b67) (w 0x67a2dbc5e1033d 0x179c0cf45e18bc6 0xbde30b82f6833f 0x14822f1c6590a41))) (q (q (w 0x19b42e845218cae 0x174e32285d28ba3 0x19222eac6130ba9 0x19cc30f45e78ce6) (w 0x17b633985ec8c27 0x192a290c6730a41 0x19d42f046178cea 0xbde33a82f68bc3)) (q (w 0x18622d9c6670b65 0x196c00146198cce 0x67e32d819e8007 0x186a2ddc63d0b75) (w 0x18242f9461b8c7a 0x17ee30485fa8be7 0x5a2dec6090b79 0x69400b4197832e))))) (q (q (q (q (w 0x6760ce8016834b 0x5a0c7c18f002d 0x66c00b41998332 0x68e0d180168337) (w 0x5a304c725002d 0x1bbc00b461f8e6a 0x191639c80168c7b 0x5a324c745002d)) (q (w 0x1b2c00b464b8e82 0x19663a380168caf 0x5a32dc73d002d 0x240d940178d02) (w 0x3e00781b28013 0x6ca009c0130365 0xba424941b38e4e 0xbc424b4493893a))) (q (q (w 0x126e251849a8ccf 0x272a336c1dd115d 0xbc44e6467385e2 0x15361e8854c8ceb) (w 0x67224cc2f10931 0x1c8c0c7419d85e2 0x18261708608831f 0x6ca30fc7c90c3d)) (q (w 0xd7c4f641b38f96 0x18f637d863c8d03 0x1922322c7cf0c89 0x1f5c32546498fb6) (w 0x195e36b86568c97 0x196a32cc7df0cb1 0x1a3400b465b8fa6 0x1b2e0028946802f)))) (q (q (q (w 0x14e2377c30b06d5 0x260410681a709ca 0x3c004819a8e4b 0x1cd628d875e8e4f) (w 0x169a39cc3610a6d 0x1d0622f873d8a16 0xf9a2fcc5bb0bf1 0x1da23a2c58d120e)) (q (w 0xd1418d4747948e 0x1d7454083088f97 0x15742d248af8ea6 0xc243b488e7128f) (w 0x28624e5c7530eba 0x1441a949cd8a16 0x26024f0c37106d6 0x27b62998539041a))) (q (q (w 0xe54540c1790915 0x13c1014ab388c2 0xb54437858e956b 0x14cc11784cd10df) (w 0x244a64ab78a6e 0x93455cc00f0026 0xb6416d82b90566 0x156c2d24abb8eba)) (q (w 0x1cf4541895a957b 0x272e4e5876908be 0x10e2541c4d514c5 0xedc4fd4abf8746) (w 0x1d1606987449583 0x2ae2561c29f05b1 0x2b163ae82b50576 0x144002893d06e1)))))))) (q (q (q (q (q (q (q (w 0x2b2618d8ac786a6 0x3441f385dd05a9 0x1aa43788407054e 0x5d40b182350e9e) (w 0x1b340a3817902f6 0x2b364fd81409597 0x13fc567c20b0a25 0xe9c5654ad189ea)) (q (w 0x2b2e3b189cb0eca 0x2152569c0d307cd 0x2b2c3aa8ad58afa 0x2b2e3b388af0912) (w 0xc241eb88af1499 0x2b2e56587530eba 0x1d323a2c2a50e89 0x1d1442a8ad78afe))) (q (q (w 0x21540698ad695b3 0x2b7630d865495b7 0x101c068814914ed 0x19a44df858c95bf) (w 0x22bc4fc4ae1920a 0x178432984d295c7 0x2b8c1eb8a4c8bc3 0x1d4c3ae83091596)) (q (w 0xd2c21d4a4d915e 0x10e41e887469597 0x22bc3a9875d0612 0x2b8e03281428e8f) (w 0x1d5a572c3cd0871 0x22523a3ca4d0e8e 0xeac21c489580ae 0x275c077894c949b)))) (q (q (q (w 0x22bc4ff876895cf 0x1d1c3a9875d0612 0x22be2b085a08e8f 0x10c2568c34b15a1) (w 0x11042d24a6994d2 0x2bae22085a695d3 0x169a55cc75d1571 0x134c2c44aed8a02)) (q (w 0x1194233830895df 0x28e2579c5a715e3 0x2aec3a74a3987aa 0x15f450c4aa39546) (w 0x2bde14182ca95eb 0xb6a57cc15d0d99 0x1d3c3418afb84ae 0x2bf60a3815902ae))) (q (q (w 0x14ca57fc2b31571 0x14d2580c32d0652 0x13d2581c5370666 0x11040984b05892a) (w 0x155e2ab8588960f 0x58435480d10de1 0x111a584c2d914b6 0x2bba223c6190c76)) (q (w 0x2b5a30cc2f70ca6 0x13d231dc545051e 0x29ea329c5030692 0x1c5638a80f701de) (w 0x16044d381731575 0x18ee31d83e694f7 0x168a56bc4590d99 0x2b5c2d24b0b8a02))))) (q (q (q (q (w 0x2c36487843895af 0x243c5808ae707f5 0x2b9e3ae87530872 0x2b9c587c4330b4d) (w 0x26b427a834906a2 0x4c2573c5010afa 0xd4421d4b1188b2 0x2c5627882cc9627)) (q (w 0x6f258bc2830ad9 0x39c5714b198be2 0x2a4654884769637 0x2c761988337116d) (w 0x2c7e07780e51299 0xb32590ca310915 0x102c2444b2383ea 0x135c4f64b259642))) (q (q (w 0x2c7446a4b2785fa 0x2cae23186cc9653 0xc22596c553148d 0x2b3a229c45708a6) (w 0x2b3e27a84ff06c2 0x1aa402f81570d05 0x4fc46281410e2a 0x1c560a387550de2)) (q (w 0x13d2462c50b0b41 0x10741844b2f8a06 0xd74428441d884a 0x140c299485187aa) (w 0x2cce4df85409663 0xc2259ac5090b4d 0x189259bc5a70a0e 0x158c2d243498692)))) (q (q (q (w 0x17be2f781bc8c4b 0x2ce60a680d114b1 0x1d1a59dc20904b1 0x22da59ec2ff0606) (w 0x51c0984b3f9462 0x2d0e2208b349683 0x2cc25a2c44115d9 0x14242d14b319462)) (q (w 0xcc45934b479572 0x2d2e1ae83089693 0xb325a6c90f0b49 0x14342d14b4f9166) (w 0x2cae595848696a3 0x502377c33f0ddd 0x1b345a9c06d02be 0x10c25aac1270de2))) (q (q (w 0x241431983e30dde 0x2d5e567843a8ddf 0x1a0a38ac14d0e29 0x5340ab86f114da) (w 0xcac18d4b59828e 0xf344444b5b86d6 0x168642885a096bb 0x169238ac3e10e29)) (q (w 0x21444e04b5f90a2 0x146c42a8761116e 0x165c3af875d0ea6 0x2d863b485710b26) (w 0xc325b1c3470611 0x16f41a1862305ea 0xf8c2188027013a 0x82c0ff409d87ce)))))) (q (q (q (q (q (w 0x1a4031894c85eb 0x15662ac85408687 0x54c54481410de1 0x5c40954b658e9e) (w 0x2da62b185a296cf 0x2dae1ec83d11111 0xc22569c40315a5 0x27444a64b6d93fe)) (q (w 0x243c4578308929b 0x274628d8760915f 0x1b325abc34b16ad 0x2aec3544b6f94b6) (w 0x22dc2c885a296e3 0x15c442a87690a02 0x1aa415e8b6e96e7 0x11e431f890515a6))) (q (q (w 0xb740f0804a96eb 0x30444e82bd0242 0x55c36686f10d52 0x1d345ba814702a2) (w 0x1a0c2b987550aea 0xcfc53984f496eb 0x11e431f86330862 0xc245ba874f02b6)) (q (w 0xe441c183890d06 0x1d4c5b9837510aa 0xe9c3ae86730ae2 0x1d7c4e885730eaa) (w 0x26ac21f4b738ae2 0x2dde2b8885496eb 0x2dda5bcc4530875 0x19cc1a584f514e6)))) (q (q (q (w 0x2d845b987570eba 0x1d7c4e887590eca 0x9c1864a738ae2 0x2725b0c3e707c6) (w 0x13c1b7409d874e 0x2dee1a784ff16e7 0x140458e8a39084d 0x2d761ea8b5c96fb)) (q (w 0x21445bfc31106d5 0xd2c5ae843b084e 0x163c29382d49703 0x2cbe1a38b2e9707) (w 0xd2c5bd8a851299 0x1d3c57e8b70929b 0x11da5b8c36f1512 0x2a8c354466b8cd6))) (q (q (w 0x11a238ac1470e2a 0x29ec57a8aa385fe 0x1da435485011382 0x16242c78553054a) (w 0x16043a687670eba 0x133445b876896f7 0x19044368b7b170b 0x2dec38a847696f7)) (q (w 0x12645978759129a 0x2c2c3b447158eba 0x29ec366494d8aa6 0x25342d8858d0d52) (w 0xdd4239864110da 0x21542c0874d0e2a 0x1d6453987670afa 0x2dee0be82d88e2b))))) (q (q (q (q (w 0x2dec15c82b3168d 0xc3c1b18af4968f 0x162c53d89bc95eb 0x15f43af8a69095a) (w 0x1d5c218863710da 0x2bd41fd83a31372 0x13d419f834f163e 0xff43b4850115ce)) (q (w 0x2b5459784090d52 0x1d9453987670e2a 0x27443ae84990eb2 0x18ea38ac57d0ebe) (w 0x18ee1a5876512da 0x1d5a4dcc14705b1 0x21b404e858d0c76 0x190448286330cf2))) (q (q (w 0x13a438987510c7e 0x25743b188550a2e 0x29cc3b387150eaa 0x243a31dc7590eca) (w 0xd2c565836b0622 0x2414319809d0eae 0xdd429285890cd2 0x1d743a9863b08e6)) (q (w 0x215427487130ea2 0x1d8c3aa87690a2e 0x29cc3b3871512ba 0xa4a31dc7590eca) (w 0xa9456989bd8a7e 0x2414323860501a6 0x37409c4a7b8c7e 0x2bd622c85a495cf)))) (q (q (q (w 0x18cc04e8ad70ead 0x1c4c3a8863f120a 0x1c544ae87550eca 0x145c274875914e6) (w 0x1bba56bc5530ec6 0x2d1c5b246ef874e 0xdfc3418b590d52 0x2b5c23b8473028e)) (q (w 0x1d8c3b4863b0aa6 0x1d64539871512ba 0x16241ba8b848c77 0x2b5e31f866908e6) (w 0x2c7e4878b6b1381 0xe9c04e84ad0a81 0xe241848b1f0eae 0x13343b488b70706))) (q (q (w 0x1d4c320886d0b12 0x13a438987510eba 0x2b5c33c8633120a 0xd2c5b844ad8eca) (w 0xdd437781470eae 0x2b5c256847708e6 0x1d9c31d894d0eca 0x29cc38a895d0eaa)) (q (w 0x2dbc35444ad8eb2 0x16c414f89a70a83 0x1d34320886d0b1a 0x1d8428d875f0afe) (w 0x1cac190858e8c77 0xd042a385ab051e 0x10c401380d709d6 0xa3e1d383e307ce))))))) (q (q (q (q (q (q (w 0x15fc14f8b6f134d 0x2dbc1298afe8683 0x143411782d50e9e 0x2d32275c5330a72) (w 0x1334275894d8712 0x1d743a983410b1e 0xd063b0851b0ebe 0x13ae14f82d9134d)) (q (w 0x1bc409f80e11599 0x163c2668539154a 0xd044a6814709d6 0x29ec354828f0eae) (w 0x1d3431d85530aaa 0x21b428d875f0afe 0x184448286330cf2 0x1d4c323863f0c82))) (q (q (w 0x1c4c3a8875b0eba 0x2d92147c95b0ec2 0x51c57e86a91576 0x256c3b4828f08ee) (w 0x1d543b38765095a 0x1d64539871512ba 0xd060bb82d8851f 0x2832256c8eb0611)) (q (w 0x10cc2d244eb86b2 0x1c561a7836e8e27 0x21924a6c3b7087d 0xd6c2994865868e) (w 0x27ec07086a894e7 0xd1c1b54a7b82ae 0x26a61c189a8954b 0xc241c484db13d9)))) (q (q (q (w 0x28461c48a109577 0xc2254ec2fd1539 0x2b362808b1d1472 0x14e2434c8690c8d) (w 0xc0c2134ad783be 0xd6c3924afd85fa 0x29ce53989ec8e4b 0xb6a392c7251431)) (q (w 0x13645294aff82c2 0xa7c152854094a7 0x150629984cd0b1e 0x1bc43418a7b027d) (w 0x51c58188bd04ae 0x288245eca890e9e 0x15dc42a4a2186b2 0x163c2a089a694f7))) (q (q (w 0x133423b864110da 0xe241b88533117a 0x15dc280897f1602 0x15e44ae857b0e9a) (w 0x29ec4e8856f0ece 0xa3c3b485770ebe 0x18cc04e428f8eb2 0x27623b863f120a)) (q (w 0x11ea2a0c61b0cc9 0xc641b948bd8802 0x2a262208aca92ff 0xc8c30c4b47851e) (w 0x18fc334847b0b12 0x2d661d884388c33 0x1d525b2c3b70871 0x2d144e84b6b8afa))))) (q (q (q (q (w 0x1da45b5875f10aa 0x2d1442a4b6b851e 0x99c5aa868296df 0x151c51f82a3013e) (w 0x184432f86410bca 0x2d84318862b11fe 0x17ec2f386130926 0x1d443ad861d0e56)) (q (w 0x2ba41474267874e 0x2a8423d45e58ed2 0x2ae2268c37b09a2 0x1d3c52d82b9050e) (w 0x2b6435484d104ce 0x1d9c5a185e50aa6 0x110c22287690ae2 0xe9c3ac828f0d9a))) (q (q (w 0x13a43ab876516d6 0x2d82133c7630956 0x269a268c72b0c26 0x19822f2cb090afe) (w 0x2bb413345fb8c5e 0x2dbc3b4828f0882 0x1862133c28f0ed2 0xf8c4828619937e)) (q (w 0x1d6c39e89e10616 0x1d9c29184410ea2 0x110c255895b0ae2 0xe9c133828f088a) (w 0x1da45b587650eae 0xa7c2f246838eb2 0xf8c26883210b1e 0x1904482886d07ce)))) (q (q (q (w 0x1d6c1ba847b0c7e 0x15c43b384ab0ea2 0x1b3422184450d06 0x2dac1d38759051e) (w 0x1d8439a87570eca 0x2dbc3b4426784ce 0x15c43af89d1051e 0x2dac1f0826712ba)) (q (w 0xc865a382678eb2 0xa3c2f2c441157d 0x2be409f468384ce 0x32406e86a90de2) (w 0x1d8e48283e715a6 0x14e44d3c1d7039d 0xec418484d70996 0x2b9c37889fb00f2))) (q (q (w 0x15c3ae87530872 0x1d341b5834506e2 0x154c3288aee9543 0xc7c18685a50c26) (w 0x23fc1f383e301be 0x19a423d8aa10bb6 0x256c29187630c7e 0x15c42bf87670e9a)) (q (w 0x99c14784410eb2 0x15f43aa84ab0ed2 0x1a0c19087530936 0xc241e086188ec7) (w 0xd542b887670e7a 0x190423d895b0a2a 0xc441f188ff120a 0x1d6c3ae87630616)))))) (q (q (q (q (q (w 0xa3c22087590ea2 0x15f43aa84ab0ed2 0x1a0c19087610ea6 0x1d9c4df863a8c33) (w 0x18641ba847b0ae2 0x1da414784410eb2 0x15c44ae43218642 0xc863ac857d0642)) (q (w 0xa3c2208acb13a1 0x99e190875f04ce 0x1da41338b4514f5 0x15dc39a4321851e) (w 0x99e13383210ec2 0xb32190c3030a1d 0x18ee28786198416 0x4ba341c3a707cd))) (q (q (w 0xe9c1f1475b8182 0x1b340a38b068ebf 0x4d2133c267051e 0x229c16540bd817a) (w 0x3441d38a76851f 0x10c449983ea8d9b 0xdbc1a3895a8ec7 0x257606881389267)) (q (w 0x2a2a4e8ca13143d 0x1aa449980570d9a 0x239c24581470eaa 0x1d7459e88f10ed2) (w 0x104421182670ea6 0x1d4c3ae841f143e 0x2cda499c3fd04ce 0x2b6c1f34a1391ce)))) (q (q (q (w 0x1d3c1538ae11517 0xff43b4848b155e 0x108435489330ece 0x23c42078755074e) (w 0x1d4c3ae8267167a 0x18dc47f8a8a8e9f 0xcfc3a784410862 0x1d54354836b074e)) (q (w 0x284c20784210656 0x1d4c3ae8b3d11e2 0x1d941fe82670ed2 0x24ce19589e08e9f) (w 0x1d3e3ab874f12b5 0x1d743a388e70e79 0x2a2e13387690ea6 0xbf41958b1d13c1))) (q (q (w 0x23c43a78a8b1543 0x1d4c3ae8267167a 0x2cf44788b2b0ed2 0x99c3b487530eba) (w 0x24ca53dca7b0e9f 0x29ec59582fd159a 0x2cf4478874f1396 0x1da413387530eba)) (q (w 0x6b42b68a468e9f 0x113450f85a70a1e 0x1134565848711d6 0x2cf447887690e9e) (w 0x29ee13387530eba 0x24ec39ac4cb0e69 0xcdc56587610936 0x25641958371010a))))) (q (q (q (q (w 0x121c53d88eb0e8e 0x1da43a7844d0916 0x1d4c3ae8b3d11e2 0x75c39a493b84ce) (w 0x21449d816f04b2 0xcdc195895906e2 0x23ac2d387470a1a 0x122c243849b14f6)) (q (w 0x1d3c2268acb0ec2 0x1d7459e88f10ed2 0x163239ac2670ea6 0x1d1e2ed886d165a) (w 0x4e421c8ac10de1 0x1d3454b80d30e8e 0x122c0a383fd0af6 0x107c20787550ece))) (q (q (w 0xdc402b84210d52 0x121c39a89cb0656 0x23c43b4874f089a 0x1d4c3ae8267167a) (w 0x1cd60a486cc84cf 0x1234245841f11cd 0x1d1e0678908883f 0x168a3a7c55f0b49)) (q (w 0xd84299475d8abe 0x2bc1dd47678612 0x24ee1c08a1e8ed3 0x27e24e5c90f16d9) (w 0xa1c16c4a7b889a 0x2a5e14385a29517 0x512088c1110269 0x7ec27d4aaf81ee)))) (q (q (q (w 0xa9c434847a9583 0xea631383a890d3 0x1e12313c5191199 0x3ac3554ad9854e) (w 0x11b43c289110812 0x2ba624a84fe95b7 0x3cc35584030ee5 0x48c2de4aef81c2)) (q (w 0x2be609285ba8b7b 0x2c1e230845d0611 0xb3a433c34710cd 0x7e41664b0984e2) (w 0x4c00787189657 0x11843674b2d8ef6 0x2cf63138370966f 0x1dfc3c088b70f0d))) (q (q (w 0x126c11084ca9687 0x1d343be85771122 0x1dfc4ac851d0a36 0xbfc3bd8771116e) (w 0x2d1e198832b066e 0x111451f891309a1 0x1a140a883a70886 0x2e0403786f30eea)) (q (w 0x15f44488b3d0ee6 0x1dbc3bd87710ae2 0xc7417f83fd0ef2 0x14643a6846d0662) (w 0x14543bf85770f06 0x2d1c3c085170efa 0x269a59ec32b0f0e 0x1daa4d3c0350442))))))))) (q (q (q (q (q (q (q (q (w 0x269c29c4b55824e 0x126c28a84cb0f02 0x1e025b5c7710efe 0x1e1c26888b706ee) (w 0x185c2498a690aaa 0x18dc47f8b610c42 0xe9c31f843108e6 0x13a45c087750dde)) (q (w 0x1e143b9833f16d6 0x15f4448836b0f06 0x1dc43be85770ae2 0xff43bc876f0ef6) (w 0xcac19b831d05fe 0x11ce59e846d0662 0x11cc28b851b1685 0x21aa239c331066e))) (q (q (w 0x1db4068814f054e 0x1bc12386f30d0a 0x1df428f874d119a 0x8bc4d384ed0996) (w 0x15c1b585390a66 0x1e0c39a868489a3 0x1d34379857700de 0x145c28c86270efa)) (q (w 0xd2c3ba84d10f02 0x2d22268c05706d6 0x146c3c0877d168e 0x2244268877f0a2a) (w 0x103c3c286ab0ee6 0x11cc3bb8a1f0842 0xbfc19b832b0662 0xff43bd877105fa)))) (q (q (q (w 0x1df42bb8b6a88e7 0x2b92268c77f0a36 0x185e4f0855587aa 0x2782268c4d106e1) (w 0x185a377c3cd0872 0x13542be842715fa 0x1e0428d877d09a2 0x13463bf84730a2a)) (q (w 0x1e1a30bcaab127d 0x1dec3b883090e7a 0x120428a878108e6 0x29a612382248e6b) (w 0x120439a83030ddd 0x1dfc239877b0c2e 0x16943c344d189a2 0xc2430bc3d507ae))) (q (q (w 0x1cd60048b2c8ddf 0x1dec2398aa50ddd 0x8aa268c4d10ee2 0x27043c34b3d80ce) (w 0xe0c18483d710a2 0x1dc43bd847309a2 0x189c30b88909687 0x1dc43bd8b430f02)) (q (w 0x2d0e29782288c4f 0x14643a6892916a9 0x223c1c1835f0f02 0x11cc3bd87710612) (w 0x185c31386f309a2 0x13444288aca8c2f 0x1dd2313c7710ef6 0x2d7a30bc6270c2e))))) (q (q (q (q (w 0x11cc1c1830907ae 0x1e0426887710ef6 0xf5e30b877f0a2a 0x1e1a268c5310455) (w 0x4cc0c643d787ae 0x189e07081448c2f 0xdca447c4bf09a1 0xf341dc492980ea)) (q (w 0x131e263822c968f 0x2d264ef81d50459 0x1dd2263c4c709fd 0x2d7e3b58b55824e) (w 0xe0c28186731431 0x1df428b8781165e 0x130c27a4b6b8ef6 0x2dbc283878696df))) (q (q (w 0xf5c2398b6b068e 0x21e6489887896d7 0x1dec2398b6b0ddd 0x22943bb4b6b8ee2) (w 0x2dbe01e822c914b 0x1dec3b885550611 0xd1450a4b7188e6 0x1dec3b88b710606)) (q (w 0x2b941844a1588e6 0x1dc43bd8473068a 0x2a0c2134b718876 0x2dc41ea8851121e) (w 0x11cc3bd8771142a 0x1df418a85150f02 0xf5c5b5877f0a36 0x2ab459b8426942b)))) (q (q (q (w 0xf54428830906c2 0x1e04239877b0ee2 0x146c3be83150a2a 0x109e1eb8b6b0efe) (w 0x10ac59081750d9d 0x1dec3b8830315fa 0xc5428a878108e6 0x2dac3bf851b0efa)) (q (w 0x1bba213c42707ae 0x11ce3b8877b08e6 0x91c16d4427884e 0x51c0ad876d0ddf) (w 0x1d7c482863f08f6 0x1ddc34285770f06 0xff41ba838d0722 0x1e0428e874d0616))) (q (q (w 0x1df418a87730a2a 0xf5c5b5877f0a36 0x11ca1ebca150eea 0x146c3be8aad0a16) (w 0x14543c083d7084e 0xf5e3c38b6b0efe 0x8aa213c0d11205 0x58c0a044738492)) (q (w 0x285603e83709207 0x160a541c1630d9d 0xd4a24bc4970aa2 0x235c2184afd86ae) (w 0x57436748d788ee 0x10a417f842c966f 0x10b62a085568853 0x122a2a0c77b0e69)))))) (q (q (q (q (q (w 0x2d4c3794557871e 0x2dae0a987358d9e 0x2dc612882b905b9 0xb6c159824b1659) (w 0x1aaa596cb7105b2 0x2d4c3798b2d029a 0x1b3c5b5876d028e 0x2e0615982d8965b)) (q (w 0x245c2c24b05b5 0x51c3bd8b711702 0x2cb65968b6b0eda 0x2cb4355814d0e69) (w 0x2cb623187868e6b 0x51c39a87770aae 0x1bc11547358d9e 0x2e1e05d812e96d7))) (q (q (w 0x2e2611984cf10dd 0x299a5c5c4c903a9 0x299e04a81e90676 0xfe601d83f901fd) (w 0x15025c6c1dd03a9 0xc225c7c2b30572 0x2e4e4758b918622 0xdaa526c90f1499)) (q (w 0xcc0cd4b958712 0x8f44a94b978156 0x116436e4b99834e 0x5125cec8191737) (w 0x23e416a4b9f81e6 0x2e8e07b87329743 0x2d2a5d2c0ab0335 0x2d2e21f843b079e)))) (q (q (q (w 0x2bf41b84ba78652 0x4fa5d4ca2915fb 0x1dc5574bab81e6 0x6640cb822c955f) (w 0xbac1768a28975b 0x2ec6123818c975f 0x14c0ea83151451 0x1f4115822903b2)) (q (w 0xc540298b489767 0x2e825dac37106de 0xbd427a4ba18542 0x3cc35342f589fe) (w 0x2e9c1b74bb78d6a 0xd2c27f4ba786e6 0x2eee1198ba09773 0xa425dec35d0741))) (q (q (w 0x12744c64bbf84c6 0x93416b449d85d2 0x115622a873c9783 0x5125e1c04f0599) (w 0x3c44644bc5815a 0x9d41dd4bc781ea 0x2f2621f843b079e 0xeec5e5c3cf0875)) (q (w 0x3407f4bcd887e 0x58436e4bcf800a 0x2f4e0dc880e97a3 0x2c325eac31313d5) (w 0xdc25ebc309075e 0xe244f68bd9865a 0x11444f28b0c93db 0x24f25edc97b05fe))))) (q (q (q (q (w 0xdd452f4bdd8712 0x123422e88f094bf 0x1e44b34bdf8912 0x2f8e18888e697c3) (w 0x24f25f2c32d1279 0x136c2994be78656 0x13dc1ad84fe97d3 0x2f4e5e9877697d7)) (q (w 0x1a225f6c0dd07cd 0x2fbe3d686f702a2 0x2fba5f8c50509ed 0x2fce0a380951146) (w 0x19225fac0dd1211 0x2fde414800f0012 0x1e5c00780090e39 0x39c03b814297f3))) (q (q (w 0x6640cb822497f7 0x2ff60d9800f0012 0x2ffe0cc819b059d 0xb325fcc01317f1) (w 0x7cc1664c018412 0x2ff60098bfc9807 0x1c14004800f0c79 0x15b2602c7050026)) (q (w 0x169c603c5a307b2 0x302e2f58c049813 0x2400780130e41 0x1dc3904c0d8f5e) (w 0x14e41af8980981f 0x1dc0d24c118a6a 0x1c46074c1380e2 0x19ae335858c981f)))) (q (q (q (w 0x30560ef81d90449 0x301e2848c071669 0xee260bc16515c5 0x27d42b64c19879e) (w 0x306e2868b9893eb 0x1a8a4fac9f50ad5 0x14e260ec6e90812 0xdfc43a4c1f9462)) (q (w 0x308603b814490eb 0x1b3a43ac15710e9 0x140429a4c2382c2 0x309e2308134984b) (w 0x502614c2850255 0x1c400b4c2b80d6 0xb6a616c07700d6 0x5843754c2f843e))) (q (q (w 0x30ce5e181409863 0x2e5e0a08b970595 0x1942316c62d0d05 0x30cc5cb46518bda) (w 0x143e1b0850e972f 0x30ce2d285a303f2 0x13fa61ac0bf0255 0x15dc24b4c3783f2)) (q (w 0xbf417f846a892f 0x30ee15d82dc9873 0x143e2d1850f0b49 0xb640fc8c3d850e) (w 0x7e46084c3f859a 0x7341154c41844a 0xe541cd83089887 0xcc01c822a988b))))))) (q (q (q (q (q (q (w 0x90c11e8c04988f 0x239c48784689893 0x312e1ec8af106ba 0x1c42626c1f117e1) (w 0x313e38286fb11ce 0x3146115804f0409 0x77c0ec81a7182a 0x93c12a8c0498a7)) (q (w 0x315e023811898ab 0xbfc17c8a31164d 0x168c62585a698b3 0x316e26a85349897) (w 0x1c242b8851b0e0d 0x2b5a5b4cb690a02 0x146c3844ad789ba 0x317e28f86f098bb))) (q (q (w 0x309462e4c619892 0x13742b8870718c2 0x318e15d82d698c3 0x3012632ca31090d) (w 0xb2a5b4cb6918c2 0xe741844c6184e2 0x1d16203874498cf 0x1bc4634c5190e15)) (q (w 0x31b61a5836e98d7 0x1c1437d885d1489 0x1bc1b7485d8696 0x101c3564c6f871e) (w 0x101c3554c718f42 0xccc2734c738f0a 0x31de15482d898eb 0x31e620084070d71)))) (q (q (q (w 0x31e43628403102d 0x1f9c20486b498f3 0x8fc15682dc98f7 0x138c298822898fb) (w 0x31ec3fa44e38666 0x5ec3644c7b98f2 0x204420186be98ff 0x1b0c20188149903)) (q (w 0x321611c82d69907 0x12a643c04f0449 0x1d45da4c89866a 0x321e643822a976b) (w 0x322e17e8a5d11a9 0x3236129824d1809 0x151a647c5770e19 0x17ee1d386830bf6))) (q (q (w 0x32460f181dd0455 0x324e5f284e306e1 0x214a4f6c2fd13d9 0x304264ac2fd06a6) (w 0x13ac1b54c9789ba 0x25743844c9990a2 0x257602b81470d7e 0x17144ae807d12b5)) (q (w 0x20440a384770c8e 0x15c428f883292bb 0x257429c82470ec2 0x224419b83fd0882) (w 0x20844288c9907aa 0x120421487ef0fa6 0x63403681888ec3 0x62422c88428313))))) (q (q (q (q (w 0x27841ea88910ec2 0x21442408c9905fa 0xb2a0c4c7d31042 0x2ebc0cb448184de) (w 0xb340fb8ba48ec3 0x56c38048918596 0x1502451c8a30cfe 0x22e24aec24b04a2)) (q (w 0x102c47848b9889e 0x286c2464c998916 0x327605f81209937 0x4d264fc4590d9d) (w 0x159c1844ca1817e 0x38407387189947 0x126e178849a994b 0x19d2339c4a30ce5))) (q (q (w 0x128c24c46758946 0x1a0610686808933 0xd0a288c4a70a21 0x3e45e3434380de) (w 0xabe1578b8e978f 0x2e025c7c8a317dd 0x5f45b84bef82e6 0x2e2e01e8b8a96e3)) (q (w 0x2882275c2ed09d5 0x3a46524a2185de 0x29be2ae8a6e994b 0x1c9a577c0f115dd) (w 0xe245f447278026 0x305e0738c1697d3 0x2a8260dc1af1835 0x65424e4aa18662)))) (q (q (q (w 0x12760d68c06832b 0x2eca59cc4031671 0x145da4bb3800a 0x2fce09b8bf2976b) (w 0x2e4a5a5c97b1695 0xc1c5ed4b9385d6 0x301e0d68c3e97b7 0x1f2a61fc1a7192d)) (q (w 0x1c08047cb85fa 0x6cc39340fd81fa 0x1c9e0d78b988203 0x324a5ccc07d1751) (w 0x172402e4ba993be 0x25a416b405d8b66 0x17262a58b168b67 0xb6a3cbc79717f1))) (q (q (w 0x2ec0954b17848a 0x2fe61a58ba68177 0x324e01e84c11719 0xb5a64bc16f05b5) (w 0x32a65fe8ca78552 0x14c655c20b0409 0x321c6554cad89e2 0xbf44c04cab844a)) (q (w 0x283c5ee8a28995f 0x1294253853497bb 0x32be65784e49963 0x213a659c0530b59) (w 0x24aa267c83b099e 0x1c44554cb581e2 0x13d402981fe996f 0x8240ff4cb989ee)))))) (q (q (q (q (q (w 0x2c164978b0500a6 0x2f5265dc16105b1 0x3d45d64cbd80f2 0x33064958cbf81e2) (w 0x3302661c16f0281 0x18f2662c07d175e 0x1692663c07b00ea 0x1ec4cc4cc988c6)) (q (w 0x13dc5f585129997 0x33360098bac97d7 0x2400780130cb1 0xd3c2d64ccf905a) (w 0xd345d34cd1800a 0x1fe434187e699a7 0xdc266bc81519ab 0x13d2336c22b0cda))) (q (q (w 0x27a266cc53706ca 0x14342d34cdb84a6 0x14344fa8b5099bb 0x33862308a1a99bf) (w 0x2400780130339 0x9ac0804ce38946 0x339e009819699cb 0x26ee03d89bb06e5)) (q (w 0xdaa674cc730ee5 0x12145adcb5b05d6 0x25fe03d897e890b 0x8a2675cce50595) (w 0x19c1164ced8492 0xb1e13982c699df 0xb2a61ec1ad1879 0x101c3414cf18a96)))) (q (q (q (w 0x3024190856c99e7 0xdfc43b43218a1e 0xc841068c088adb 0x32be6578c1099eb) (w 0xc6a67bc5170e0d 0x33e61a58a4505d6 0xa9420380d310f9 0x33ee131829290fb)) (q (w 0x2ede1f080f7176d 0x33f607880f50d4d 0x1a9a336c07d0cd9 0x2435d800f0026) (w 0x2432d4cff8d76 0x34064108013001e 0x340e00980090331 0x1d4c280851d0fa5))) (q (q (w 0x14744194d058b46 0x49c36d4d078a3e 0x342e28e8d009a13 0xcac133851d0311) (w 0x10742d283d50612 0x142c296859d0ae6 0x34142d184a70a02 0x62616b892d05b2)) (q (w 0x2ae40cc89b71a15 0x6cc009800f0012 0x624254856319c6 0xb5c12689a5125a) (w 0x29a428e8ac48313 0x34040d981970332 0x143400780130012 0xaec15a84a70a02))))) (q (q (q (q (w 0x6242ca85a30312 0x65e28f86448313 0x165606e80cf0d69 0x1e7c4d2c1271009) (w 0x2ae609a865694d3 0x3c00980090cad 0x4c0048732958b 0x8141144d05801e)) (q (w 0x754685c005006a 0x1dca0e8c1d903a2 0x34362ca86ab01a2 0x239a687c1270e5d) (w 0x1a4a688c4630dbe 0x5a689c149029a 0x20346824d15801e 0x4c00486449a0b))) (q (q (w 0x195a68bc81d001e 0x34660058011002a 0x4c5fb4d1b91ce 0x1e140dc883897ef) (w 0x347e09387089a3b 0x14e2690c1270e19 0x37414a4d238722 0x349e019813e9a4b)) (q (w 0x34a607280ef0331 0x2044695c5151025 0x34be09387f89a5b 0x34c6118805b10d5) (w 0x34ce2b489a9116d 0x8d650082350f69 0x297212dc1df04b5 0x1fac36c84610f7e)))) (q (q (q (w 0x1ac6764a018826 0x22fe0b488be99db 0x1fc269accc90db1 0x143469bc7ef0a2a) (w 0x4c436c4d39966a 0x34f60e1822a9a77 0x13fa5cbcb97027d 0x940de435186a2)) (q (w 0x350609387e49a7f 0x259a672cce50591 0x17b40de4d4380d2 0x351601285b70bdb) (w 0x253a6a3c1f1125d 0x1d4114494f80c2 0x352e03d899c9a93 0x353603d81c90455))) (q (q (w 0xdba6a7c34b1509 0xd2c5434d51869a 0x35563028bbe9aa7 0x31126abc38f0919) (w 0x3566246848908ba 0x1b646adcab314ba 0x54c0a787e70d1e 0x1ad43df87eb028e)) (q (w 0x5a42464d5d8296 0x19442694d5f871a 0x248c35a41bd837a 0x1c434788c902aa) (w 0x177c0a3806b00ee 0x134e0b982da80d7 0x1f2a328c2850269 0x29744fb4d618702)))))))) (q (q (q (q (q (q (q (w 0x5ec16d49f78302 0x359602b8bf89ac7 0x2fbc11f82390bed 0x112c4744d6789a6) (w 0x35a632882d891d3 0x53436c8d670d69 0x1ad45f786d89ad7 0x8e434785f70292)) (q (w 0x1fb26b6c23f048a 0x15b26b7c5170aee 0x16aa2b6c7e718f6 0xe0452e4d7181b2) (w 0x1fc428b89829ae7 0x35de29e82431aeb 0x1fb26bcc4d91849 0x44c3f7851b12c6))) (q (q (w 0xa2c2808af1022a 0x2fc12f85a50b46 0x1efc3f581ad0abe 0x234416a4d7b82e2) (w 0x243422088d186fe 0x8f454d85a70fe2 0x35dc6bd85f7041a 0x1f9c0b8868f045e)) (q (w 0x7426bdc7a902ea 0x1fdc2808cab12c6 0x1fc411b88d09afb 0xa7c08a81131afa) (w 0x168c145844115e2 0x6b42af80bf0b4a 0x1a3c3fb87bf0fd6 0x44e0ba87e702e2)))) (q (q (q (w 0x4562d38b0315e1 0x14246a3428b8a1a 0x145428b87ef0fda 0x1efc3f5828b0fe2) (w 0x146c0e287ec8a13 0x234628087ef1956 0x4563df87eb022a 0x14242fb8d479aea)) (q (w 0x14f43d48d7b0226 0x11646a041138fee 0x17dc2af85a51a83 0x35ee05a812a9aeb) (w 0x14e26a3c53d1a8d 0x4c26bec33b066a 0x1fdc3c781131a82 0xd45c641138dfa))) (q (q (w 0x44e08986d89aff 0x154c2ad85b10fe9 0x1f9422c8d818b4a 0xb54306886d024e) (w 0x8bc15087f70fce 0x157c6bb85f69b07 0x118c2d385a5041a 0x1b643b987f71b06)) (q (w 0x14246ba4d778dfa 0x35d63fb878f1a8e 0x157c6a385090bed 0x35dc6ba45098b4a) (w 0x1ea408986b50dfa 0x1fba089c6d90f1e 0x1fc46128d478a36 0x7140ee87ed0a2e))))) (q (q (q (q (w 0x35de3a785f69aeb 0x1fda6c1c8f1090d 0x12c46a24d858b4a 0x24342c588ad19f6) (w 0x98c39487e90fea 0x361e3d487730fe6 0x12d62c284b50cb9 0xa5c06a80d90329)) (q (w 0x154c2a18d87096a 0x23d433c886d1b0a 0x1fcc131860b0c1a 0x2cd469b41958ee6) (w 0x145c32e44b5847a 0x17dc12187f10cbb 0xa8c2d28563096a 0x1dcc0ca82d5121a))) (q (q (w 0x1ea411787f70422 0x4542fb41958dfa 0x158c3df87eb0516 0xa2e28d87ec822b) (w 0x145c25ac5710fd9 0x361c08a8b358fe2 0x23d443685a50aa6 0x1fdc108860b0c1a)) (q (w 0xe2429c4d378f1e 0x146c18487ed09ae 0x14042fb87ef0ace 0x1efc3f588d10a16) (w 0x19a424985c691a3 0x149c2df858b0c9e 0x1fa43fa890d05aa 0x145c28a87a90e52)))) (q (q (q (w 0x1fc428b87ed0ae2 0x98c3fb8d3911a2 0x154c3c787730fe6 0x1fdc69b85a50b4e) (w 0x22b46a28cfa8a4f 0x65429345bf84c6 0x44e36c81130f1e 0x65613e80a70265)) (q (w 0x1b640ca854b0b49 0x307a089c7f70226 0x350436c419589b6 0x1fdc3c7811304fb) (w 0x1ea437e8d5d0dfa 0x1fdc6c087e68227 0x50407088ca8a4f 0x106424448cb827e))) (q (q (w 0x57446344199642 0x5745fd88ca91a3 0x234646881129197 0x156c2ae8a350611) (w 0x149c2d28163146e 0x21b43fb87bf0fd6 0xa8411782d50c1a 0x32449545278d6a)) (q (w 0x149c3f98cfb121b 0x8bc16a860b11ea 0x1fda293c6b50542 0xdd453045098a12) (w 0x19a444f847b0fe2 0x180c47a86430c16 0x1f411581b5177e 0x1ad415087f518f6)))))) (q (q (q (q (q (w 0x34e41024c1f8fce 0x75408a8c5b1382 0x5144f187f1179e 0x23d430582d5046e) (w 0x8ac0da8d75177e 0x1a3c60f807d0452 0x14243f9816302be 0x234429386b50542)) (q (w 0x1dcc3fb87a90226 0x45608988c70f1e 0x142609f80a5025d 0x44c3d4806b0229) (w 0x122c20d8c4480d7 0x1ac36c41158912 0x1fbc2b8828a80d7 0x1a3a293c4db116e))) (q (q (w 0x149c3f8837f16a6 0x11dc23c8c7b06ea 0x8bc16a860f0c86 0x1fac3df8af10882) (w 0x1ad423187e702b2 0x35544c145279196 0x234623b851b0c8e 0x136c2b881d10b39)) (q (w 0x32ac0da88d118f6 0x167c280850d0fde 0x2bc422089591606 0x1f9c0ac87eb0f7e) (w 0x1ad4150852708c6 0x44c03587731196 0x7463c787f70f52 0x191c3f986050b7d)))) (q (q (q (w 0x31ec23b8d6f0a2e 0x84439487e90fea 0x1ad415087e702b2 0x1972293c7730f52) (w 0x7443f885270b0a 0x1fdc3c784631196 0x1b6403584410226 0x44e23186d880d7)) (q (w 0xa9451f85fd19f5 0x1ad46868c7b0fe6 0x1fd43b98d671aee 0x91c3f88239047e) (w 0x1f9c6b682450d1e 0x2ef41b741d18db2 0x9f40e8452790a6 0x1b640bd8d6883a3))) (q (q (w 0x8fc2fb86fd03a2 0xacc49c45bf8472 0x74408985be8bfb 0x58432841138dfa) (w 0x1fca0e8c6d91976 0x3246b7860519f6 0x55c23e81430c8e 0x2ec14f86b51826)) (q (w 0x1efc65d81611ace 0x1b64220868f06fe 0x8fc2fb87e703a2 0x91c3f882450472) (w 0xa1c69a41d18fea 0x44c0e8816f05b2 0x1e3c11f82390bee 0x44e03587f70ee6))))) (q (q (q (q (w 0x314a0e8c2870b49 0x15b223ec1e7184a 0x17dc23e87f1137e 0xa7c4b4868f03a2) (w 0x359c16d82d702ee 0x1f9c6b587f50fee 0x11f608986d900d6 0x15b637e89ef05b5)) (q (w 0x11f6089806b08fa 0x44c16d817b0db1 0x1e3a23ec47d00d6 0x15b423e87f704fa) (w 0x2e02089c11300d6 0x154c585427d828e 0x44c0c48b3488fb 0x2e9a035c7f700d6))) (q (q (w 0xd8418441139366 0x348a2b6c53712b2 0x48c2d545bf84ae 0x3546b846518b6e) (w 0x197615a82d881ab 0x12323b9ca1f11a9 0x118447888cb943e 0x118450f445d88ba)) (q (w 0x312a468c48b091a 0x140458285371606 0x146428e87f10fde 0x1ac3aa87bf0fd6) (w 0x15844d449398fee 0x147c49c87ec92d3 0x34ca49cc06b0eaa 0x168c2328af109ae)))) (q (q (q (w 0x1fc43f785010b4e 0x1efc3f585190a3a 0x1d5428f87ed1272 0x24e636c87f700d6) (w 0x1d5449c851f0969 0x140429b406b80d6 0x24e61cf848a896b 0x343437e49ef82da)) (q (w 0x2cd60c18556960b 0x14e22b6c3d50ad9 0x239c2444bbd871a 0x82410684fa9827) (w 0xe5e1cb8c66983f 0x168a62dc5170fd9 0x221c3f24c678a5a 0x1fbc28084f50696))) (q (q (w 0x15fc33a87ed0a36 0x221e3f886fd00d6 0x7ec5e3821f0289 0x1f46484d3380d6) (w 0x26dc6998c2512a6 0x19d42bf87eb0a02 0x15fc3f68d4700d6 0x1fc43fb806b110e)) (q (w 0x221c2ba806a910f 0x1ac2bf8c5a910f 0x1fb23aac755110e 0x1d563aa88878a3e) (w 0x1aa1cec39d13e1 0x2bca3aac7550afe 0x113c5404af3873a 0x316e26f83089503))))))) (q (q (q (q (q (q (w 0x327208ac17f0229 0xcd408c4d338556 0x34de23187f69a6b 0x34e645089551065) (w 0x9a26a0c2a30d9d 0x136469142698bf2 0x348e0b886ea8bf3 0x8aa6a2c51d1085)) (q (w 0xb9c1f54d4780f6 0x8ac1334d5585c6 0x15c0da82131acf 0x27c1344213845e) (w 0x137429c409f8326 0x9a603d8c428327 0x310e385857719ed 0x1dfa67bc51d0e11))) (q (q (w 0x3040994d6b8a3a 0x35be4828bec9adb 0x2b9a677c1f919dd 0x1ec1164a4f949e) (w 0x35d628a88029ae3 0xb5a6bbc33b0095 0x8ec1144d819802 0x268c56c86aa9b0b)) (q (w 0x268c50286ae95b3 0x343406986a4940b 0x7d45f84d8787c2 0x6cc0078d0297e3) (w 0x362628c86e49a07 0x2d8e27a82ed16c5 0x362e578873d0611 0xc326c6c05b17e9)))) (q (q (q (w 0x140434c4d8f8c42 0x14043d94d918d36 0x364e28c851d0f6a 0x147438585010e11) (w 0xe4455b4d958a32 0x3410182cc9b2f 0x20a45fb4d9984f6 0x14c278820297ef)) (q (w 0x169c2a68619087a 0xb3422c85a50596 0x186630c8c089b37 0xc14183846911f9) (w 0x191428d865a9b3b 0x368622081329b3f 0x368e0808d03059d 0x293e1fe8a4f07ad))) (q (q (w 0x369640481270f45 0x369e06b80df1319 0x20226d4cd090da1 0xdd455b4dab824e) (w 0x36be09386d09b5b 0xb426d8cc8f0e0d 0x1e4a6d9c7950e36 0x127c2c44d2f9a5e)) (q (w 0x262414b44a18942 0x1f9406e87749b6b 0xb5447b8d248fcb 0x85430048f782a6) (w 0x1ca416842158bb6 0xd3c02a46018fd2 0x240098d148e53 0x215424a895a8fd3))))) (q (q (q (q (w 0x1cbc093871c9a2b 0x36e6578812c9b6f 0xb426ddc127100d 0x36f616188230e7e) (w 0x83a2fcc2550bf1 0x45a107c1f50a0a 0x147c3834dbf808a 0x370e0ad867c9b83)) (q (w 0x163a6e2c0e30c79 0x4626e3c2a30802 0x1ba26e4c3d507b6 0x4c3254d419a82) (w 0x151a6e5c00f0012 0xbd26e6c263074e 0x373e178801105da 0x1e22094c1290b75))) (q (q (w 0x82468145bb824e 0xc8412981009ba3 0x146c4074dd391da 0x21026ebc8111bab) (w 0x3766421883d0312 0x4aa6edc91905ad 0x54433e410b8216 0x377e0d6850e9bbb)) (q (w 0xb6a600cc010e95 0x1d2c52d4de182fa 0x6a40d6825c9bc7 0x379e6ee86c89bcb) (w 0x192a684cd090d91 0x11e26f4c6450a2e 0xe0c29b4deb8c86 0x36ee6dd87a09bdb)))) (q (q (q (w 0x37be3d18dab0e21 0x134e52d8c0109a5 0x300636081590f69 0x37c60a9814d0d5d) (w 0x1a926f9c1270d59 0x1cba6fac15302b2 0x37de009800f0012 0x1b246fcc14d0d45)) (q (w 0x294e2808a529bf7 0x372a6fec1270f39 0x5dc5c24dcb904a 0x380609388029bff) (w 0x1ff46fb4e038f3a 0x381620487a09bef 0x1a3a703c5bb0f55 0x1fa2704c6b502ae))) (q (q (w 0x55c33e4e0b8d2a 0x29c0624e0d8d46 0x381670286ac9c1f 0x1fda708c05b0271) (w 0x372a709c6c70806 0x30ea70ac24b04ae 0xb7270bc25102ee 0x55c3524e1982ee)) (q (w 0x53433d4e1b82a2 0x1af270dce1b0cfe 0x55c3634e1d8806 0x1b7c5624e1f8d42) (w 0x4c41ed80c49c43 0x92c16f4e238256 0x2152713c1771c4b 0x15fc41d4e298afe)))))) (q (q (q (q (q (w 0x5dc57d4e2b8a3e 0x38be28f883a9c5b 0x337a718c05b0d99 0x140465c4cdf835a) (w 0x15fc66f89ad1973 0x38ce108857f1a0e 0x38a24d9c9b319a1 0x1e6a719c2111c66)) (q (w 0x38cc7154e35824e 0x33aa719c5750af6 0x23b40c48e3799be 0x38cc71582751c52) (w 0x2f6c3b44e2b8422 0x1da622c84390596 0xab416b82531c51 0x36a2715c2111c56))) (q (q (w 0xd6c29b4e338266 0x38ee09986ea9c73 0x14e271ec21112b5 0x15fc68344c18982) (w 0x390610888549c7f 0x13fa721c177025d 0x49c3ff4e4583fa 0x6cc0048ce69c8f)) (q (w 0x2fbc3f44ce7801e 0x1fa60a88ddd0d2a 0x1ada6eec62f0d05 0xf40e94e49824e) (w 0x393628e86be9c97 0x393e36084030fe1 0x1fba728c37506e1 0x271c0ff4c819902)))) (q (q (q (w 0x271e03c814483ff 0x8d2663c07d198d 0x3ac5db42358422 0x33f60748cfc976f) (w 0x38526c3c28d1b0d 0xc0462c4e1584a2 0x394e0c48cde98b3 0x1f2a72ac15f1315)) (q (w 0xc1459847cb85f6 0x2a7617d8a9c9663 0x3582645c2f91915 0x93c1074d6185f6) (w 0x254e6588952841f 0x65272bc45b0b49 0x5c46ad419585fe 0x34c60a78d309ab7))) (q (q (w 0x10b25bcc97b16f1 0xbec598442d8942 0x2ee0b080ba9663 0x395a645c3011915) (w 0xbe40ca4e578aba 0x15b6658856c832b 0x13dc16484a70201 0x17c32b495792ae)) (q (w 0x396e1058d029cb3 0x328e2d2873d1945 0x1ab272ec1b1121e 0x80a72fc68702ae) (w 0x101c3514e618412 0x82c6e989e89cc7 0x23b416682cb1cb6 0x146440949e99812))))) (q (q (q (q (w 0x396e28f86e09ba7 0x10aa732ce550e65 0x26ba733c48d1556 0x52435b4e6981ea) (w 0x19f2735c6ff0d22 0x29742464e6d8292 0x39b673686a29cdf 0x39c6244841b1641)) (q (w 0x28d424689331ccd 0x28d66aa87bc9267 0x39ce3f784070d7d 0x249273ac44d0915) (w 0x10043fb4e778382 0x255e0fc89568fef 0x39e642485171075 0x1e3e3c784010f25))) (q (q (w 0x1b8273dc57f1cf1 0x146c41d4e7d8a2e 0x146c41b4e7f9086 0xa2c3f74e81907e) (w 0x210428d88388517 0x2ff42828e7e9d07 0x91c15489531962 0x39ec66d8267125a)) (q (w 0x254a73dc57f1c56 0x35f40254caf995e 0x3a166f386dc9afb 0x2062743c07519a1) (w 0x145442147f78fee 0x146c3cc4e899092 0x146c3714e8b8f36 0x146c4004e8d8dc2)))) (q (q (q (w 0x16c34c4e8f8ffe 0x3a4e10f836e9d23 0x23b471b4e9589f6 0x39ec714827519b6) (w 0x27a665389e89c6f 0x23b411c823f19d5 0x39ec4f48e7b1c6e 0x255c11f8e7693d3)) (q (w 0x38dc4d689e9093a 0x306c65449579cf6 0x255a4f4ccdb048e 0x39b436449578af6) (w 0x32a603e8cc0994f 0x1f41a585270875 0x1e7428b87989983 0x204c28b880e99b7))) (q (q (w 0x25044d98ca89c6f 0x15ec69c8e29135a 0x372c28b8d169953 0x314662882249cdb) (w 0x341273bc24505ad 0x3a5e2fb8ccf0802 0x26c273bce77030d 0x17143ff813900ae)) (q (w 0x2ce432381270616 0x1a5c44080d1113e 0x1fb435e8707101e 0x35944014e998a2e) (w 0x34441281270272 0xe8c2208888904b 0xf9c23b88031113 0x175c47f863f19e6)))))))))) (q (q (q (q (q (q (w 0x1b0406888250bb6 0x1fc442288130e16 0x39dc1a08e99108e 0x32a44ab894119b6) (w 0x31ec69c8e29028e 0xaa41568e6c8683 0x39ec69c849d0682 0xab673e86e48553)) (q (w 0x204a154c2a902e6 0xd0642387f10802 0x5ec372817b1cf9 0x1e3c3d042a98552) (w 0x209673186e88f1f 0xb72154c57b0551 0x31f47364957847e 0x38a41548c771216))) (q (q (w 0x38ac13342a98b02 0x91c65889e898ef 0x15fc73d82a918ee 0x169c1af8a1a8553) (w 0xb6c34085a686bf 0x2ce24f4c4630916 0x54451f4c778616 0x32a60f68d0298fb)) (q (w 0x20e26b2c12f1d09 0x2122714c8470a2e 0x7046434e2b8a2e 0x37c46fa86f69cc7) (w 0x39de0ab86889cdb 0x303e607815b1859 0x248a616c1530e21 0x30b43dd4e7b82ca)))) (q (q (q (w 0x3a6e5d78bac985b 0x33aa74ec9730c95 0x12b20f9c2cd03e6 0x9cc0cc44ad861e) (w 0x54139c2cd0596 0x37160748dc499d7 0x10ec1d184411521 0x18c38a4a91887e)) (q (w 0x3a8673b86ae9d3f 0x3a8e0a389c91316 0x45a6dcc0471b71 0xbd2752c0b502e2) (w 0x2d46dc4ea78696 0x18f46e2813e9b73 0x5743724ea98d4e 0x3ab622c86e49d57))) (q (q (w 0x145c3d84eaf8876 0xd3c03a80549d63 0xd4202acd3903f6 0x15442a435183f6) (w 0x33ae67586449d67 0x391a163c1f9058d 0x1c1c03785ad0696 0x11b407180f11d32)) (q (w 0x391a74cc5171a72 0x116473e4eb58a2e 0x1c1c75a834b0876 0x336c28b8e991256) (w 0x2e0a74ccd39058e 0x191c320861110da 0x14a4292886e9707 0x3a62294cb8308f6))))) (q (q (q (q (w 0x16043aa486f8b02 0x37a4163886f0802 0x3acc42a8e791a72 0x1b4c0a986c890df) (w 0x1ec40a987069707 0x3aa60ac8ea89d33 0x51c02a872102a6 0x28b428b8e989d67)) (q (w 0x51c42a82a91d66 0x54c31e486f90de 0x32d43254eb38e42 0x3ad6437885500aa) (w 0x221274ec86f1d39 0x3aba442c86f1d6a 0x34e44428eaf8696 0x215443780551d3a))) (q (q (w 0x1eca02ace291cf2 0xf74099486f8a36 0x3a760ae89c8910b 0x1c1a75acd0704cd) (w 0x252c75a4c5f98be 0x21bc3d84eb79482 0x2dce0298b7290df 0x33aa75cc51f0ffd)) (q (w 0x33ae75b82670a3e 0xb3c27f82ed0335 0x367a0cdc2c703f2 0x26b40cd8273002a) (w 0x66e13a8ceb1d6e 0x26ca163c0e30539 0x26ce75a8581135a 0x33ae3848e9d0d7d)))) (q (q (q (w 0x146c3838e9d0d79 0x11ec1ba8a6119d6 0x184431f8669024e 0x10043418631120a) (w 0x226c28d8d1e99d7 0x33ac06489271d6f 0x3a2c4378e811d1a 0x32dc75b4ceb8eaa)) (q (w 0x3a2c4d9805519d6 0x13e2675c2a90336 0xd3c03a836f1686 0x32dc6f744f983f6) (w 0x33ac0fd89b71d0e 0x66c02a89ad1366 0x27364e683089367 0x26ca5a1c51b0d7d))) (q (q (w 0x2d143d149b38af6 0x398e1218e6299d7 0x99a75bccdf1971 0x3adc7174ebb9c5e) (w 0x3ad40cd8267135a 0x286275ec57b00aa 0xdac17e830506b6 0x32d468f4ebf93c2)) (q (w 0x367c7458ebd0a36 0x226a68fc19b1366 0x3a2c6cf8d1f196a 0x226e0cd8ebd1366) (w 0x3af446d8cb51bdd 0x8aa68fc19b1366 0x3b0612181c119b2 0x1e7c1d38b4511ad)))))) (q (q (q (q (w 0x26b428084f5067e 0xe9c65a8d209d87 0x3b0c576844111ae 0x13d419f82ed0332) (w 0x226c68f8501136e 0x26cc0cd87550802 0x226e4d680551d7a 0x26ce18183831399)) (q (w 0x226e2bd85811135 0x26b439784f91d1d 0x1cbe02a8eb904ce 0x70612181c10449) (w 0x302268fc5050e4d 0xaac163426d84da 0x87416a82a70d6e 0x3b040098953045e))) (q (q (w 0x11dc323861104da 0x2bb428089b70882 0x1cbc7478d1f1012 0x1d542008eb904ce) (w 0x1ff415487ab00aa 0x66e4d6819b1136 0x66a136c51f04cd 0x2f320cdc57b0b02)) (q (w 0xb1e02982ab801a 0x1cbe4bd82cd04e6 0x66a3fec94b04e5 0x14e2397c5810e5e) (w 0xed44d4836b17ca 0x10ec46d821f079e 0x13e45d3843f09fe 0x25ec73f88310696)))) (q (q (w 0x1540cd8ebb135a 0x26b475b8d0689f3 0x1cbc133805509f2 0x2d842de86229137) (w 0x1cdc3cc87071a43 0xf9c1f1802705c6 0x12cc5994ec18746 0xc746904b338746)) (q (w 0xd346cf83b10612 0x24ac59987370e0e 0xf8c06482e3004e 0x18fc482867907ce) (w 0x10ec2c0875512f6 0x3a2c21c83a311fa 0x4f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(19,32247201236423174962245811225883404373264656392280),(42,9150666050926625734753),(46,19948973277228446670512134),(53,117660227911766),(78,156547503123621811077211596800598703620128),(79,513446645296685062),(93,869294244556415123),(94,990909026748571795),(106,14351864157160289329175),(126,963870386419859607),(128,1026919683100868776),(133,833253902531109015),(136,8117544775266906382489),(137,71032804635591001436078219),(138,8412728728487013326993),(148,14942272563558670942214),(196,139104932995265),(199,80273610948643),(201,1121528812326486185),(202,9187564041576979701936),(203,1035908187906162735),(204,873792345753075846),(205,614087780763781106072084553760),(206,124804368777350),(207,26911473698),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(217,107214464712872),(222,33853797224871843395330054),(223,1324114369164140550),(224,1085468127255675049),(231,819750800968704134),(232,139102986379445),(233,1035923583082487942),(234,1035927981128999046),(249,1026923531659968651),(255,6862972516324592582815),(256,1053944579064430763),(257,1053937981860438154),(258,1053944578930204810),(259,1053944579064422538),(263,1085496715363328145),(265,3288653839),(266,10588683330128273858582),(282,1080969473349263407),(301,8855301948225745174700),(307,1425454),(308,127005405601927),(310,1425511),(313,873801144329126022),(314,16308986039),(316,837769598330101906),(317,1089971177462849682),(318,106115020038177),(325,128658297241686),(327,1094481374629412998),(340,16644579511),(341,1089991520709853323),(342,16108011676),(343,869296444452053046),(344,136902151168160),(355,1089991520709599371),(360,6711361570),(378,8670987639222433071242),(379,14499591248083033849922),(390,1468229558448218118),(397,8486466158589417947330),(400,76473708765688922161709228),(416,9150666047630171045977),(417,80274080784430),(420,1139539913509396685),(424,1058470171944280203),(425,1053962173263995018),(431,626466576952146197360676577474),(450,1026937277300359313),(459,8892357580805304238225),(462,1085497268072161425),(468,14757908718808822603794),(476,981902380739747986),(477,1089988771796639890),(478,1089990970819895442),(479,1089990970954113170),(491,14564114486),(495,73752592536779443454320793),(505,1135036314016243927),(508,896316391606640786),(518,8412692696941886718105),(522,9335065931070697578586),(524,75264524628598618993475744),(526,9187505488733100589209),(527,76473745596118426715701408),(531,26599578080260235488075790),(532,1117015867454570648),(534,7626485626920758319577906935300162),(538,1058469622188753101),(547,30226576990133590396829762),(548,8412728729038447247554),(553,8412710713539151020189),(554,139104395944141),(558,75264044999739702894657693),(569,1085463728604979342),(574,139104396075125),(576,12550840467),(578,8486515703133926670497),(585,194620672491619),(587,5030641769895663112414069523923122),(588,1859799),(589,16242262243),(590,1139547061408850093),(592,206716307021912),(598,76472970792329436978536642),(602,1139543212648169648),(608,8892371089404491858087),(611,71032915207958055708082318),(615,1135043460975173737),(616,8892380097151891718286),(617,106115422724249),(624,1117024664621465768),(625,70428415436174596618125454),(626,1117020816129196200),(627,1117024664621220008),(629,1026942225639629000),(636,5111781311528204908642435961987104),(644,990879889623326867),(647,1139544862251368620),(648,1135037413930541228),(649,1135039063399170220),(656,1751961834812653614),(659,8855446083206707806350),(660,36574175444400737622622240),(672,819754099772031030),(678,136355885244595),(682,14698619093),(683,123709823385745),(684,112443752355270242096283730),(692,1135043461982863572),(693,1135043461982863540),(694,8892326058356624605360),(714,963853886832238615),(720,76473561164708136510693570),(725,1751936541212688390),(726,1035945575596540038),(727,1769950939722170374),(728,13872496542762679066649),(729,9150454355355390812312),(730,1058448728514674830),(731,26039058466),(732,4206308040657774854162),(733,864793389143949343),(734,15089733922307694649350),(735,132506721984657),(736,3449143),(737,3514655),(738,3547423),(739,1860050425496748082),(740,136355885252787),(744,3449113),(745,3514649),(746,3547417),(747,3383583),(750,2810177),(751,10671472673),(752,4132543606553617956898),(753,1765472633694765102),(754,14697603155),(755,3187043),(756,27112800290),(757,12550791341),(758,1751956333227466758),(759,1765467132109578246),(761,3350823),(762,3383599),(763,963869287847886934),(764,132506654679185),(765,34760233285634986286137366),(766,123708011618457),(767,3039543),(768,14362001466),(770,3547447),(771,16308986003),(772,80273610948675),(776,3547457),(777,3187015),(778,247613398103517356855681761286),(779,67707963330591315329187984),(780,9335169527058078793901),(781,14942313105852063088706),(782,15052993570294320398402),(783,80273610948709),(786,139104932823221),(787,87421443268750),(788,74961665682618988334882871),(790,284755528881373903497283764246),(791,3514711),(793,3383643),(794,3416411),(796,3514715),(797,1080994218401956027),(798,711649014735487006),(801,3514721),(802,1035908187906162790),(804,1089951383434608754),(805,1080944184179867760),(808,3689646084755191750662),(809,1085496717980950733),(811,85771705991302),(812,1116972981198831736),(813,1053922586415644778),(814,136902151151776),(815,3416435),(819,15705358563),(821,36574286124867380446691360),(822,9150634513634136809631),(825,2040035),(826,1859767),(827,9150639008432972570679),(828,3383667),(832,130307833077937),(833,12618090910408166268950),(851,684627416971264024),(869,7896143322233626288267),(870,284753715345052483775252078606),(887,132504104591520),(905,1139544860841894091),(906,129206576070795),(908,819735405792378934),(910,837749804301860922),(912,864771402066083904),(914,5111781311226121239412233716981960),(915,9150670557827942441133),(916,129204025933963),(917,14315123807345938333762),(919,5030636814204762923549121621794848),(921,1008886590141939808),(922,100065289355297),(924,1085489020191482032),(926,139104395952333),(928,139104395993293),(930,4464634531228745654297),(931,16926990841650492131713038),(933,869297544836251801),(935,139104530170037),(938,14362820694),(941,990909026748571801),(942,139104530301109),(943,12618090910408166268998),(944,6457112614357087371398),(945,27808651550416138681237526),(947,596757225045801650684908077250),(948,9335142492817742848157),(953,616566985757479877998930313376),(967,9150593984536695742522),(971,837768498281513018),(997,1035948325181456589),(1010,8043744286519219970071),(1012,477896845173195353846318374943),(1019,1135030265761964121),(1022,873801144329429126),(1042,1116978479696126039),(1064,1026942225639678146),(1065,13557637262),(1066,16108011694),(1067,1035947773545725983),(1068,9150621011627119288416),(1069,9150621011629736509529),(1070,8670983144969459712030),(1071,9150666047626010296409),(1072,1116994970223075359),(1073,1117012566838853752),(1074,129206374768782),(1075,129206375014545),(1076,299610809205174961963494801433),(1077,19647110820264355939139598),(1078,3449209),(1079,128658297061440),(1080,36574286156377732283760672),(1081,126457864372369),(1082,36574175471427282584936465),(1083,36574286124865180886564896),(1084,12654903332112488210463),(1085,2892063),(1086,4464580488031405129753),(1087,10671538315),(1088,8855473062466563088465),(1089,8855148803293056737310),(1090,134704940097693),(1091,126458199195695),(1092,129207313866835),(1093,129205167079599),(1094,15839617219),(1095,8892380109248801398926),(1096,873801143792361606),(1097,14765744267),(1098,13959225359),(1099,8670739917045080899614),(1100,1008893184392781883),(1101,5030636814204615309064135299047456),(1102,87971601784967),(1103,12987016787981636935697),(1104,16108011627),(1105,1008893187613794337),(1106,7139962842307234528985037685784630),(1107,8965991420966902775942),(1108,123708346867854),(1109,118209782210702),(1110,11437526296992653131814),(1111,626472924218563573681246240962),(1112,10551974489564368805902),(1113,139104596893867),(1114,995401077208334400),(1115,1139543212648366288),(1116,8412728727937257570461),(1117,1139543212648317130),(1118,12987052816778589241376),(1119,1013424278857834649),(1120,132506252411040),(1121,118208238706841),(1122,1139544862318362829),(1123,11745362079),(1124,963850593868234838),(1125,75264044999732556740444320),(1126,819742552952848430),(1127,2892097),(1128,75264044999732556069077149),(1129,1085473625417785504),(1130,1085491219751575712),(1131,29319845736440270149992480),(1132,1139534411521564820),(1133,138548264124550),(1134,8412728729038447321282),(1135,9335079445721628819616),(1136,127008023118026),(1137,123709823754400),(1138,9335079445720152146073),(1139,9335079445721964413122),(1140,15101288653),(1141,16980336845),(1142,2072805),(1143,8264857497636577525856),(1144,1026944424327389378),(1145,14765744323),(1146,3383607),(1147,240186664156269352916145717279),(1148,1445686270402805782),(1149,2810167),(1150,16980418780),(1151,3449175),(1152,2810143),(1153,123705729720462),(1154,3383639),(1155,3088727),(1156,16926990841650492131688462),(1157,106114617548960),(1158,11745353751),(1159,9335079443522806939842),(1160,9150593984536427307062),(1161,2892119),(1162,10738720907),(1163,96768768688287),(1164,9334921798841869369497),(1165,16913399855),(1166,197919140020271),(1167,990912325216264334),(1168,96218006151307),(1169,87971601784979),(1170,1058448728581857446),(1171,96217938968715),(1172,111063963394187),(1173,11745353878),(1174,132504104665263),(1175,1094504467595583658),(1176,8302030243596516327454),(1177,614088989948012807706455048344),(1178,138553566306416),(1179,132504104575136),(1180,1085491220019675281),(1181,9187505493132019638466),(1182,1035945575462789254),(1183,68917073707744515891708064),(1184,16108011715),(1185,131957100101662),(1186,1040432130981970062),(1187,139104530170069),(1188,8486484121853924925523),(1189,12550791307),(1190,133605361270931),(1191,842269899086766219),(1192,102816149790859),(1193,9150670557827942449320),(1194,16108044391),(1195,869295894897696928),(1196,132505715417264),(1197,16108044462),(1198,7121262966551994310710),(1199,128657893621807),(1200,128657894260832),(1201,1085494518286459016),(1202,1080987070167130256),(1203,127007552815239),(1204,76473745672688417816322242),(1205,11806208971939372072977),(1206,14698496083),(1207,87421711753366),(1208,118208171581593),(1209,12550856851),(1210,118761685803158),(1211,8412701704137718521999),(1212,118211057139847),(1213,1794243),(1214,1855549573910167608),(1215,127007150432391),(1216,1135037413930401964),(1217,7651246166),(1218,12550873269),(1219,106113543676054),(1220,1531955),(1221,87971601719435),(1222,450396248902615046),(1223,13872496542212319518776),(1224,1085495067169652879),(1225,8053997654),(1226,7651115062),(1227,106113543676046),(1228,114359343890567),(1229,1053944579265749130),(1230,8633913992245169733770),(1231,12550594707),(1232,8486322025257252348046),(1233,1116976274834137143),(1234,1089990964241981471),(1235,100067437764751),(1236,1085492868750647490),(1237,14161502355),(1238,16242229475),(1239,87971601760391),(1240,129207314727054),(1241,626472622171585122908172255426),(1242,11806461178466844147744),(1243,1139543212648317098),(1244,12953518113),(1245,111062486999175),(1246,93696068076206599713513494),(1247,16980344949),(1248,1139544862318485724),(1249,7084261359569871495198),(1250,13651108582383788974135),(1251,10671538311),(1252,100616052662425),(1253,76473745596115127912431810),(1254,5132063720829625326867595944067266),(1255,76472970792326687528386754),(1256,75264044999738604926877890),(1257,1117027414004408500),(1258,139102919475357),(1259,68916704763853643288092819),(1260,139102986346675),(1261,16979501149),(1262,130303873360014),(1263,96218677321870),(1264,1053962173532438726),(1265,11208482951),(1266,139102986608851),(1267,1103514963975757970),(1268,9335106467317849260189),(1269,132504641650830),(1270,1135039612953632910),(1271,1085491220019667089),(1272,1085497268072218825),(1273,12953452601),(1274,1117027414004564148),(1275,68917073739267513857351833),(1276,132506252443864),(1277,87420973473838),(1278,1693481561116835896),(1279,139104932823253),(1280,1013431426757107798),(1281,1396207697464320022),(1282,1116998270905163831),(1283,133605361377482),(1284,1013415480080457792),(1285,13872496542762007986201),(1286,8412710712439907877058),(1287,114362766712991),(1288,132505581207753),(1289,76473229087284363116740802),(1290,114362498277535),(1291,14698561741),(1292,74962293209726508034818248),(1293,8412728726839155589314),(1294,1013430876397363357),(1295,9187505493132019597506),(1296,1026942225236975816),(1297,995415927058309184),(1298,1058442130840871051),(1299,8855306449626147848336),(1300,111063963394207),(1301,132506252296390),(1302,100616052662419),(1303,9150454355355659141272),(1304,8892357587952331268290),(1305,118208238706823),(1306,188030850195478),(1307,123709823721632),(1308,139104060383445),(1309,1026944424864342176),(1310,123705729622155),(1311,12987016787981636993041),(1312,15772115083),(1313,123705729687699),(1314,129207314809030),(1315,139104597319899),(1316,6715263390866586460175),(1317,6715398548333900587023),(1318,76472970792329437045653698),(1319,537320986753730234229943689230),(1320,1013430876196315281),(1321,9335137998015349399721),(1322,1121528813870252208),(1323,1544788004408262688),(1324,29319698144468883111936022),(1325,106115221397657),(1326,8412728726838417309849),(1327,132502963167313),(1328,7626978365443625745080110658355225),(1329,76171219020335037466517712),(1330,134702725243050),(1331,8597119583838906024081),(1332,1089990969074270239),(1333,139103993348301),(1334,10738720913),(1335,1139544312226996437),(1336,1544765462205054998),(1337,9298244509318241714379),(1338,1544752266454679566),(1339,26599578134303431016497166),(1340,869295894494970001),(1341,1139543211977171160),(1342,9335079445720152416409),(1343,10671538209),(1344,1013430326641533073),(1345,1013409982522318902),(1346,13960298631),(1347,132506252296327),(1348,15772377181),(1349,134703127896224),(1350,130307229155533),(1351,35365286531782856464203842),(1352,66196141545404274179309590),(1353,15906595021),(1354,114362498211975),(1355,139104060121269),(1356,72543814259587258091036815),(1357,139104933011692),(1358,1058472370632261837),(1359,9335115476168519254210),(1360,1139543211507392713),(1361,8265136760399987286172),(1362,129206576586950),(1363,11437373169657520209951),(1364,1139544312227045589),(1365,123709354016928),(1366,1121528814205984976),(1367,118209245339783),(1368,129207717552333),(1369,123708816728209),(1370,1053937981860438159),(1371,596758433233301074223644999712),(1372,8117288049746241470598),(1373,623997044324487280414646960322),(1374,139104933011676),(1375,14765744211),(1376,1062978718233125003),(1377,12953321529),(1378,1026919682631073948),(1379,579425459663930110650858692808),(1380,579425459663930110650858668226),(1381,15772385499),(1382,76473450479740094625972418),(1383,9298240006267967611082),(1384,9298240006267967594700),(1385,12618009843415447429145),(1386,16107888814),(1387,1121528812326559913),(1388,1116992773347090489),(1389,74960116147105199498666038),(1390,13318999627365622546498),(1391,36573216146123571549315086),(1392,12655605966224877092920),(1393,720663361621205127),(1394,120960977674453),(1395,10551929453568162258958),(1396,1094503917571096746),(1397,16980475997),(1398,139104396075228),(1399,5866744739803985289270),(1400,9335079443521531822237),(1401,626470506366937860168909824145),(1402,139104597270685),(1403,16443203765),(1404,14942272563556993196038),(1405,132504104468625),(1406,8634058122828555862154),(1407,106114684543133),(1408,132506990485703),(1409,132506990485680),(1410,7896026205551489368087),(1411,8412728729037172129949),(1412,133603213615274),(1413,139104597450987),(1414,9335079442422691332290),(1415,1139540462795382987),(1416,139102919065757),(1417,129207382007947),(1418,130307900137659),(1419,106114617442449),(1420,1819510327638024198),(1421,720663361822531719),(1422,1139543212648243401),(1423,626470506330030856276081705154),(1424,72846193360509895997669536),(1425,15772115117),(1426,72846193360509896198996128),(1427,9298244509318174605513),(1428,9335137998014946812064),(1429,15772115119),(1430,1013431424408330294),(1431,132506923581645),(1432,8892389116998885998797),(1433,111834973357762419910041671),(1434,123709823656081),(1435,819743653539029046),(1436,3579060207452397232153),(1437,7084346957107501006992),(1438,792729752825897095),(1439,626470506330048875623198916802),(1440,14765236257),(1441,128653061840920),(1442,139104396075101),(1443,981904030141407378),(1444,8486322025257252274310),(1445,1026941125591122120),(1446,9335151504965135564994),(1447,139104597008557),(1448,139104597450925),(1449,10671595665),(1450,981884778284761119),(1451,1135039063265132763),(1452,120960977641619),(1453,1035947225669828810),(1454,129207314882773),(1455,981886985562406943),(1456,103375185313602399407587400),(1457,8707921674062834335944),(1458,133605428519059),(1459,86321931649169),(1460,9335174030106943537182),(1461,96768768655505),(1462,76473745596115677668245698),(1463,896312544523829383),(1464,106114214731921),(1465,13960044683),(1466,120410080764051),(1467,16712073390),(1468,1026941125121343645),(1469,106115221364881),(1470,76473708761182573084483798),(1471,127007553306825),(1472,106115020095641),(1473,864778000343506977),(1474,106114483224721),(1475,990891434562527379),(1476,299615645461891771489036132384),(1477,109413622153383),(1478,1049465169229701254),(1479,1008911880251637793),(1480,8523422699330777702594),(1481,9335092958169979846855),(1482,132504708784326),(1483,106665178562719),(1484,8634058120078233428106),(1485,1139533865859899488),(1486,123160135164000),(1487,118208171499662),(1488,19647073926779507122053142),(1489,67707778714526292569571424),(1490,873796744135131270),(1491,1026941125121294478),(1492,70428415458692594754764934),(1493,118208238706835),(1494,7158124910807975280774),(1495,13087662239),(1496,596754805312387332284288794768),(1497,64986588919345491624583307),(1498,968388281309192331),(1499,968361341193633816),(1500,129207784661162),(1501,279794095952418218034696757270),(1502,132506722246832),(1503,11437499272096421175334),(1504,132504104665261),(1505,12550529163),(1506,116009148244110),(1507,824246153117778006),(1508,8080637785668266156178),(1509,120410819158218),(1510,1089991520709853330),(1511,963870386017198219),(1512,1008912430208901216),(1513,8486511180284925698087),(1514,132504641192071),(1515,76473524235186243397812418),(1516,128107064926350),(1517,16980336853),(1518,72846267097936696846835846),(1519,8412728726287990128797),(1520,127007552954503),(1521,76473081513331774044299458),(1522,1049465171377447046),(1523,1035947225669755014),(1524,136905372827849),(1525,9298240006267967209642),(1526,12617969311018801094687),(1527,106115020071065),(1528,1085496717980688557),(1529,67707520608741791562473503),(1530,26296202859679909463449614),(1531,1089970077414260850),(1532,1058471271456063630),(1533,788217906391621767),(1534,8412526042313250930856),(1535,873801141846098054),(1536,8855301930079440609313),(1537,12550774923),(1538,810742502202261534),(1539,76473413397078220452782240),(1540,1139547061408858292),(1541,6899893027718842007582),(1542,864790096045736000),(1543,58034896418080613427060769),(1544,9298244509318241452204),(1545,76472970819351583693226144),(1546,101716571013289),(1547,87421443252359),(1548,995415378779332754),(1549,9335169526511208620205),(1550,1116978479696191577),(1551,129206173704365),(1552,96217938968711),(1553,869294794446463030),(1554,1139543212648366256),(1555,1013422626838913172),(1556,101716973584541),(1557,96218006151313),(1558,1135012669817626657),(1559,869290946826862735),(1560,138551418429599),(1561,76473561182699992212930731),(1562,99516541018265),(1563,1058470170803527855),(1564,1135028616763613340),(1565,1121502421899878560),(1566,1139542662825058485),(1567,9298280541963685331113),(1568,623994626140594960057253593254),(1569,133606770196510),(1570,8412728724089973784721),(1571,96768768532615),(1572,8892141388779454971934),(1573,9335115476167445512386),(1574,1085496717980590253),(1575,1013431425616298014),(1576,8633913992795529773222),(1577,1053944579802652841),(1578,8892141388778314014750),(1579,65289410570967669760229521),(1580,9298244509318174744777),(1581,72846377841457033391915177),(1582,128653464494110),(1583,126455515430942),(1584,16308986037),(1585,136902151110825),(1586,72846193360509896266252482),(1587,1139544862318469297),(1588,131951998918686),(1589,131953073569822),(1590,129207314808974),(1591,123708615549073),(1592,9150422813659485626426),(1593,9150404799260976144438),(1594,1117024664621293736),(1595,7342241038334381252633),(1596,1117015863091470423),(1597,1117015867252736089),(1598,12987016787981636984849),(1599,1013416029836263454),(1600,8634085150470546735193),(1601,8929233021562488823895),(1602,106115221545133),(1603,96768768655499),(1604,941344690761965702),(1605,1085491218744606873),(1606,8892199937224012447774),(1607,127004197142558),(1608,128104850071694),(1609,128106460790951),(1610,1053962173062168714),(1611,123708011577503),(1612,68917073743778261719597216),(1613,68917073721255315042222240),(1614,65288783476248604570755208),(1615,1139532216457936950),(1616,990891434562527385),(1617,76473450448210498046935221),(1618,716156463526002742),(1619,711654513233231905),(1620,8412557569709665771688),(1621,8744810635517526139046),(1622,130305752514731),(1623,623996742093032377854448730280),(1624,16175112368),(1625,8486466138244425801862),(1626,100617059295379),(1627,968374536943952011),(1628,76473450479738993033724076),(1629,106115221414045),(1630,132504641331335),(1631,58639654547857848767987850),(1632,72544220155519118771216528),(1633,123708011438222),(1634,100617059295370),(1635,96217066496030),(1636,139104597319837),(1637,114360954577031),(1638,4624869764775942602002249773301894),(1639,1116991675178483832),(1640,1058472370631721099),(1641,1026941124583997579),(1642,846818694760842776950768074774),(1643,846824135148410040490903928854),(1644,8892393622247847624847),(1645,131956831895610),(1646,139104395952301),(1647,1139547061408899245),(1648,68917073748281861346967709),(1649,124806650757288),(1650,8412557571358731878568),(1651,1026919682631073959),(1652,9150548930945954291766),(1653,1085496715295563834),(1654,1085463728873529489),(1655,8670811983992216232071),(1656,16443662523),(1657,103367622207080622914215958),(1658,76473708765688922161709233),(1659,128653464035358),(1660,8671005662968670716104),(1661,11437499272096421175318),(1662,824246153117777944),(1663,810742502202212376),(1664,1053941280395296874),(1665,1026919682631098536),(1666,1008905284121591904),(1667,15705358383),(1668,119857371906107),(1669,70729023428980979902242951),(1670,963870386016215063),(1671,8043438017558255984671),(1672,1139534415615557826),(1673,1008885483583037465),(1674,133606770761902),(1675,1035926881885814886),(1676,1597596),(1677,9335079445721964413084),(1678,9150620988537844391975),(1679,9150670557278186627245),(1681,138549270880401),(1682,11437373169657520111647),(1683,87971601703047),(1684,7932973744041330139274),(1685,131956428595296),(1686,131957100642400),(1687,1008926175781453855),(1688,2398328957001978265617),(1689,65288746582760457151651976),(1690,65289705903524282327285908),(1691,1013431426555813974),(1692,16108044518),(1693,120960641663062),(1694,792729753027199111),(1695,1324114368627269655),(1696,1116992773615525945),(1697,127007552839815),(1698,16913350703),(1699,96768768655495),(1700,96768768688267),(1701,8633913992245169700999),(1702,100617126535303),(1703,129207314808967),(1704,120410483048587),(1705,1085496717913841799),(1706,188022327369750),(1707,123709554950289),(1708,68917073725751215135105169),(1709,8412728714190879137937),(1710,963817603619627039),(1711,1085491219751231641),(1712,1035951624051933389),(1713,123708011577501),(1714,67707963186474477717422113),(1715,96768164479022),(1716,990898033041604765),(1717,128655074705455),(1718,120960574529689),(1719,15237406969485557424159),(1720,96218677297287),(1721,8412728726838752854169),(1722,131956025942106),(1723,1049431081818857606),(1724,9335137998015349260457),(1725,87971467567251),(1726,8892123369431062618246),(1727,1049465169229701263),(1728,106115422945453),(1729,8412728728488490205378),(1730,788225053955334286),(1731,711652309847171095),(1732,16107405359),(1733,76473450448206100000424093),(1734,215418493826497826570983694353),(1735,1765467133854670854),(1736,9335119933581074186256),(1737,1139541010738053167),(1738,1139541008456212510),(1739,596758430909011320936241496096),(1740,599233708074473546525510582444),(1741,9335169514413695025309),(1742,1139536614840287388),(1743,1053968766440915078),(1744,10537304157),(1745,1026923531458674856),(1746,138553096355871),(1747,3689740664197066539031),(1748,119859250954271),(1749,138553095315487),(1750,596758430023418982762189094944),(1751,102265051111455),(1752,86869069840414),(1753,1523770),(1754,1396218692513349654),(1755,8043618165941666365471),(1756,5132014189020592667226374608658569),(1757,1117012566838542367),(1758,16107659376),(1759,55616823422429918951276689),(1760,126454440779806),(1761,702640713217089569),(1762,6752197464743073595422),(1763,113643491624268673533354039),(1764,8154420235271450837128),(1765,1080962878159519856),(1766,111829881506892948957519927),(1767,129205704016046),(1768,1026919682966642856),(1769,131956428505135),(1770,126458870456416),(1771,128658297323616),(1772,1053948423730757738),(1773,9334921798841265389721),(1774,15827824379233628250134),(1775,1139544862251368629),(1776,106114684493969),(1777,869297543963713689),(1778,1080963428250927248),(1779,711654512695975969),(1780,1080990364205138054),(1781,1932097572630560800),(1782,132506990518448),(1783,138553096355998),(1784,864774697848676383),(1785,837753099681783832),(1786,711652310518341665),(1787,981883686357368922),(1788,702645111263338527),(1789,711654513232846881),(1790,1080966172667240479),(1791,106114483200145),(1792,1080983764853022751),(1793,1080983769819512863),(1794,9150422813660022513722),(1795,981890284365807647),(1796,7895891089862395871265),(1797,810742502202146832),(1798,702645114417979425),(1799,954862089062776981),(1800,10551749296938616537105),(1801,1135024764042879065),(1802,869293696008462448),(1803,1121502421430018193),(1804,869295894964707473),(1805,711652313672720417),(1806,8486186877131357364311),(1807,1134990678645547041),(1808,98967590600860),(1809,810735904394248338),(1810,869295894763405457),(1811,869295894763380881),(1812,136355549855864),(1813,16913399911),(1814,132504104444049),(1815,16913317935),(1816,2332702436106670014641409597054993),(1817,990911777272397855),(1818,1053944574500364319),(1819,131956832206944),(1820,1085481873164558512),(1821,16913236116),(1822,16108044335),(1823,15704973359),(1824,16108011567),(1825,990898031430893713),(1826,1058470170803527819),(1827,1035947767908229151),(1828,981868285610156056),(1829,1035937327380496551),(1830,128653061382168),(1831,8855401009271242760281),(1832,13288718417),(1833,1139543762806513837),(1834,87421711687819),(1835,139104530211029),(1836,5866767257255587995782),(1837,15436316719),(1838,9335137989217176010933),(1839,6862873421734660751393),(1840,1053939631262097546),(1841,1085468127255666827),(1842,67705712670180088998838368),(1843,74961702814824861019668632),(1844,100616052662407),(1845,8043492068451037167649),(1846,864778000075071521),(1847,68917073689727917956006041),(1848,72846193360509894789431449),(1849,8634040080387332194393),(1850,1139534415481405600),(1851,7084198295981418356761),(1852,16913400038),(1853,87421443268753),(1854,15436316785),(1855,16913350886),(1856,133056612319346),(1857,136355147202680),(1858,1008893188419747873),(1859,1058472370631991435),(1860,16913400042),(1861,128658297012282),(1862,15705358492),(1863,128658297274458),(1864,8633724803119682150415),(1865,936859785047171243),(1866,8707921663066107158703),(1867,74961665921321318558793817),(1868,8486367051903113371681),(1869,6457076578412974391430),(1870,100615985537177),(1871,129206576095371),(1872,7084234350619175419937),(1873,58035191565981941401911329),(1874,55616380669045303061651592),(1875,8670987648568281907338),(1876,3712077142411711330104304162054174),(1877,1080952431926517872),(1878,1139542661952921712),(1879,1139542662892445808),(1880,126456723021888),(1881,58034269170230913495998497),(1882,15705358510),(1883,626472622208528154501192302766),(1884,126458467663919),(1885,16913318062),(1886,9150620989091224797281),(1887,74962293200719308108988614),(1888,6937153600644642445008344579760200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16043aa8b3307c5 0xcbc08e4b338746 0x35f408e4d218656 0xdc4037822112b2) (w 0xa7435f8d7d9a42 0x25f2761c29f054e 0xf8c59984af0cf2 0x7041848ec315c2)) (q (w 0x2bc05683b10152 0x146c1a68d9f040a 0x10ec2c0875512f6 0x21bc21c83a311fa) (w 0xa746be86bc92fb 0x3b04570829f054e 0x32d40e08309063a 0x2bc05683b10152))) (q (q (w 0x25f41a68d9f040a 0x3a04013847b06ea 0x1d54200897b10de 0x23f421d84390b02) (w 0x1cbc154873d15da 0x15444d84f91836 0x116474640278336 0x14041a584f48383)) (q (w 0x26b427c80270382 0x9e2bd819b00aa 0xdaa0cdce6303e5 0xa7c14e41c19352) (w 0x13e662e870683e7 0x1cbe0ad81590cf5 0x51c75180e91316 0x1cf475487208e7b)))) (q (q (q (w 0x51c09b8a2d027e 0x226e0a98c0c8e7b 0x3a7a4bec1470255 0x147c74c4b338722) (w 0x9c154873d04ce 0x35f64ea87ba98bb 0x51c03083910121 0x11b41548b8f0492)) (q (w 0x1846bd8eb280c3 0xaa439e8e6d1706 0x15462e8027028e 0x1866e186d2804f) (w 0x317638281530f5d 0x21026e1c39106e1 0x213c5768e638a36 0x3a7e41c862d0882))) (q (q (w 0x31ec74f857b1095 0x249c3fa80c901d2 0x11b432c8ebd196e 0x201c154873d00aa) (w 0x34139473d804e 0x32de65a8ebc8feb 0xd44731473d8e7a 0x15ec41c89ad1cc7)) (q (w 0x1cf401386591d7a 0x1fd63ef87f48e7b 0x20e239eccb70e79 0x20b40cd4cb78a3e) (w 0x1cf4387880710c2 0x9c02a8ebd0cb2 0x196441c89ad1cc6 0x1fd42bd8ebd004e))))) (q (q (q (q (w 0x1c3c4038861004e 0x287a02ac0270e7a 0xc644d6419b868a 0x141a589b105ea) (w 0x1fd60bd89e88e7b 0x32a2416c1c91a95 0x27a6115822d03be 0x3a6a6a5c44d0dd5)) (q (w 0x113421d4e6380fa 0xbac176836a9d37 0x3a8e2b385a89d3f 0x291e0d689d3148d) (w 0x2732754c1630dd5 0x29ca75ec40b081e 0x3af2392c725094a 0x14ca75ec38d0822))) (q (q (w 0xb3a252c4a5094e 0xbb40cd42998532 0xb3e03987148337 0xfb650d83ed0869) (w 0x2c12155c34d0555 0xa8c3c344359b0e 0x1c561268d02894f 0x1b92582c4f10b45)) (q (w 0x3dc5714d8782c6 0x19f40aa86a295c7 0x113c36f84489d83 0x3b165e781449d87) (w 0x267410281a71715 0x3b26448892a9d8f 0x2d22765ca1b11bd 0xe1c5b64ecd83ee)))) (q (q (q (w 0x2a406243818702 0x2db607b89c6818b 0x26c2767cbaf05e9 0x23b446f4ed18632) (w 0x2816502876c9da7 0x3b5607980f711b5 0x14da76bc2a50d7d 0x53c33e4ed99956)) (q (w 0x1ae468987009db7 0x54c3d94d139c36 0x54c3d54e1b9022 0x1eb40a586b89dbb) (w 0x3b860ad86989dbf 0x1c2276ecedd0dfd 0x52c3514e1b9c36 0x3b960a587a69dc7))) (q (q (w 0x1a4a770cee11021 0x1cbe39786b902aa 0x1fe261dc2531875 0xd7439c4ee79dba) (w 0x341239cc359183e 0x30ee61d89370cba 0x2342774c39b0919 0xae44ab4eeb82f6)) (q (w 0xe6c0bf848c92af 0x2e0e5c186dc9ddb 0x3bbe05a80e50231 0x2a8a778c5011605) (w 0x3b043694aa385fa 0x1cbc75087ac9de7 0x3ba60c18ee89d43 0x3bd62808c4b1431)))))) (q (q (q (q (q (w 0x51c77bcb171a25 0x3bee0bb8b169df3 0xb5277ec2a3156d 0x2bec6894eff95b2) (w 0x23b45784f01828e 0x1b4c77186c89e07 0x9c40f681009e0b 0xa3a783c2cb059a)) (q (w 0x73459e4f099296 0x2eac0328720967b 0x1232785ce550282 0x5845cb4f0d8826) (w 0x3c4664884e69e1f 0x2e5a789c1730581 0x7dc0cc4f1582c6 0xe6c0b6848c9e2f))) (q (q (w 0x36745518ef48737 0x1ddc0a986f29b3b 0x289e5138a2e9e33 0x3bd238ac2530e29) (w 0x3b6c3644ef591da 0x15c0da82269db7 0xb5409c8295045e 0x89e30885c50c0a)) (q (w 0x14dc18d835b158d 0x8a41334f1b871a 0x343421a86f29e3b 0x2d6c252819a886b) (w 0x99a0cdc411071a 0x24041f54f1f848e 0xdc015833c9203 0x1a945fa86aa8057)))) (q (q (q (w 0x3c860dc8786867b 0x121a791c03503a9 0xad45fe4f258892 0x35fc1144f278576) (w 0x23b46544d7f844a 0xb5c63182cd056a 0x32a60bb86e698c7 0x11e2794c1730dcd)) (q (w 0x584373487b90f6 0x3cb6467847a9e57 0x1b9a797c1790dcd 0x5d43734f3182c6) (w 0x3cd652d86e69e67 0x3cde002800d01f5 0x185279cc63f08f5 0x1852050c3c30142))) (q (q (w 0x1b9a1e4c3c90132 0x83452a461582ba 0x3cb44b5420d955a 0x3cee0af813e9e5b) (w 0x2660658099020d 0x32e0a98a7f0e19 0x3cf6032805f0c91 0x3840738e550c91)) (q (w 0x1b0c373869d0196 0x54c0ac815b0e1a 0x3cfe0a389148197 0x3d0607380e10c91) (w 0x1a740a38f3d0281 0x3cfc7a086c302ae 0x3d0e052812a9e7b 0x3cf637381471e7a))))) (q (q (q (q (w 0x3d1615c82b317ed 0x30d45fb4f4785be 0x389a7a3cf4704a2 0x1a743738f470216) (w 0x1c340a681510d86 0x32c3db81471e7a 0x2fc53c8bf68217 0x1b9c0958b851e8a)) (q (w 0x4fc38681510d3a 0x42c06587b7028e 0x46442880948197 0x36fe6df8bf694f3) (w 0x1b0c0a6813f0e19 0x32e0a3810b0196 0x122c085c4631099 0x3cf60a380cb102a))) (q (q (w 0x1f6c79e88511681 0x42c2444f3d9052 0x32c40a81471e7a 0x18c04640cb8dce) (w 0x42e25a884c80c7 0x291279ec167027d 0x16d2198c3310656 0x26144f44f478392)) (q (w 0x3d2633c854693d3 0xdca7a5c1490d5d 0x3d2431f4afd95fa 0x3d361218f069e93) (w 0x18d631586350861 0x1c827a7c0890741 0x2a7a7a8c0f701e6 0xfa254fc5011de2)))) (q (q (q (w 0x13644e64f5391f6 0xbf418183931662 0x316e62d8b3e9eab 0x99a7abcb690e1d) (w 0x87c59d4f598486 0xd2c63684ff010a 0x3c0048ccc9eb7 0x26b42a485a2999b)) (q (w 0xd4c74982029ebb 0x340a749c20916e6 0x15842ce81df152e 0x824298852f1352) (w 0x1403a8cb29ebf 0x32ca100c201040a 0x2ad61018ab5000a 0x2f8e74f8be313c1))) (q (q (w 0x26a41848aad1539 0x14ac6254aad97d2 0x136c564452b8b3a 0x14dc52a85390a16) (w 0x1672564ce9f096a 0x2f5256bc4dd15ae 0x2141b8402b8056 0x2782042c5371602)) (q (w 0xb1c1014cb3865a 0x312a7b0c2cd058f 0x19d424b4f638a5e 0x34c3b644978aa2) (w 0x34c3c24f658d5e 0x2b645024f678d8a 0x5b41cd8c12940b 0x118c0b184888737))))))) (q (q (q (q (q (q (w 0x304e46a8c1295b3 0x239a7b4c88d0fa5 0x3dae243859f13e2 0x319a7b6c4db0a71) (w 0x319e2b98ac90b22 0x3dbe1b4822d1d69 0x3b7a7b8c86b10dd 0x3b7e0a38e6d11be)) (q (w 0x3dc402b8f6f06dd 0x12945b484351dbe 0x6a45c5850d045e 0x15d415b829f13c2) (w 0x22dc299850b1d26 0x319c2ce85731592 0x3b141a94f6f8ac6 0x1b412c4ec586de))) (q (q (w 0xadc7b78ec500fa 0x15d40d485630b3a 0x143445b85731592 0x3b1663385330a16) (w 0x3ad27b7c07d1d69 0xd4c0028f739692 0x4c6cf4f7586de 0x99c12180751eef)) (q (w 0x143425280371a0e 0x142c4f085731592 0x142c74985751eea 0x14cc76285731592) (w 0xde2b88c67116e 0x4c48f859f15ad 0x158456b4ac9894a 0x12945ea80090612)))) (q (q (q (w 0xdbc1a68ac91b3e 0x3dbc28085730f96 0x2b2628080370ae2 0x2d66184890f16b1) (w 0x26141028f6f1ee5 0x6945ac84db0b3a 0xdc3e58575094a 0x158c28085710ae6)) (q (w 0x1cc6a84b599592 0x2d6465e8b4c98cf 0x319c2528ac90ac6 0x2fa44574ac9806e) (w 0x15cc3e589ca96b3 0xeec21c49cb894a 0x4c1218eb49aa3 0x15cc2b784a51aa2))) (q (q (w 0x354629c850d0a02 0x167c56b800f1eed 0x140428684a51aa2 0x2b5e21980b08b3f) (w 0x2b5c1b780571ee1 0xeec1a6843e95af 0x3f476f8ad7034a 0xa1415b85a5086a)) (q (w 0x158c2ce829f04fe 0xac29c822f0b3e 0x2da44e582ff09b6 0x2d6428685011592) (w 0x15d42b980370f96 0xae25285710ade 0x54008800b1b3d 0xdc280888c806f))))) (q (q (q (q (w 0xae2b8802b006f 0x367a15bc51b1ed1 0x312a15bc2b70a02 0xdc1c481af0a1a) (w 0x2bc44ff459f9c42 0x23b44e5c3891352 0x15c401580370b3e 0x30944e58e8c8b3f)) (q (w 0x158426e859d03be 0x167c01b81ab1352 0x36a226ec5710056 0x272c5a6852b130a) (w 0x6b40d8856316d2 0x15c401b838909ba 0x12a44b440378056 0x4400a819689bb))) (q (q (w 0x4345e7459f8016 0x245a086c87f0282 0x3ad41c48baf1ec6 0x15bc4d688ed136e) (w 0x14044468c4a92d3 0x7645c58afc9397 0x3d7c295822b021a 0x2ebc2b984dd121e)) (q (w 0xe244e5857500fa 0x2d442b98ab4821b 0x434133859f09ba 0x23b41c489691396) (w 0x2ebc2cf8752821b 0xdc08685a509ba 0x2e82015c5710056 0x1382086c0cf0296)))) (q (q (q (w 0x3441f344dd83c6 0xa944fe452b880e 0x1d4e0f88d848b3f 0x14da4b4cb2b04cd) (w 0xd2c21f49fd8722 0x2b265cb86fc93ff 0x2b5e0a387bf1aba 0x2d3603380430125)) (q (w 0x23225a8c14715f5 0x2d6660b8e551cf6 0x1ea2612cbc30121 0x2b5e3aa8b5115ae) (w 0x54c35a8b590df9 0x1b625a8c7e702b2 0x2d660a382d91852 0x2d642fb825105b5))) (q (q (w 0x23225acc147170a 0x28f479d80651e86 0x19636c81471206 0x232251ec97d0db1) (w 0x1bf40a586b51af6 0x1b645ac87a900ca 0x2f0c0464d51828e 0x31142fb8c2503c2)) (q (w 0x300c51e80c1017e 0x51c3f587bf1aa2 0x52c35a86d90eaa 0x2d643d480650dfa) (w 0x28f60a38d3a8bef 0x47c166820904b5 0x19c0198a3d1402 0x2b5c0a3808d012a)))))) (q (q (q (q (q (w 0x31142fb80430eaa 0x1bf40a586b50182 0x1b645ac87a900ca 0x51c09587eb0f7e) (w 0x1ea436c8b510db2 0x177c37e406596b2 0x1943f3868f02a2 0x3a74166806a84b7)) (q (w 0x248c12d88c9009e 0x1a3c36c81510dfa 0x51c03287e71c12 0x96c0738f3c84b7) (w 0x38240a887a90dfa 0x19434787e702b6 0x17de0a3889c84b7 0x51c500811114b5))) (q (q (w 0x34dc244411184b6 0x1bf40a787a90222 0x19434781470bee 0x3744166411184b6) (w 0x44608886d88bef 0x52437e8d271205 0x1ad436c814704b6 0x446032868f0222)) (q (w 0x96e0a382b10551 0x96c03587eb0bed 0x51c16d82d903be 0x4fc05d80fe8563) (w 0x1ad436c81490dfa 0x51c16c82b10566 0x96c08880650d1e 0x322c5838e708223)))) (q (q (q (w 0x1ea40a78ac884b7 0x19434781110eaa 0x1802032c7bf028e 0x14e2035c06b0586) (w 0xf6c063411189b2 0xa944c48746818f 0x8a479182248563 0x18060b488e48bef)) (q (w 0xdbc1b883451721 0xdfc23c468f870a 0x1b662108eec8d6b 0x121a3dfc11511ce) (w 0x7346b843818702 0x14e41b384ca8fcf 0x29942d143678456 0x23260fc89b68fd7))) (q (q (w 0x96a500ca971811 0x1334438425b82ea 0x21c629b8533045e 0x269e26589a706e1) (w 0x2bb251ec06d06e1 0x118c3674a5b88c6 0x2b2617e8cb294cb 0xfc62be83f11d7d)) (q (w 0x2b1e18d8359158d 0x1e1a56bc35906d5 0x329409f4b5188a2 0x2864276831a96b3) (w 0x19cc25182f10cce 0x19a453044a38932 0x14744664b918c16 0xc444878786919b))))) (q (q (q (q (w 0x26a25e1c7710ef6 0xdc428a878116a2 0x1dfc3b8877b1786 0x23363bf88cd16a3) (w 0x16d444580391749 0xb640ef8dd09787 0x286c4fc4c2585b6 0x349e3b88ec89967)) (q (w 0x34de2988c9104bd 0x34ee2bb849b0995 0x1da445783870319 0x1dc43bd85830f0e) (w 0x35463bd8f4c915f 0x1ddc3c38aa911e1 0x28146a8878110ea 0x1df4457856f0f0a))) (q (q (w 0x2bf43408d371a76 0x1dc43bd8bc31846 0xdcc1ab86ab1256 0x1f40a080890d0a) (w 0x190c1c688a4915f 0x3bfc28b860f0f02 0x1db41ba81470f0a 0x11ec4898682914b)) (q (w 0x2a0c3bb49138806 0x22942b787831226 0x8bc355806b028e 0x1df2452c77506ea) (w 0x308c69b88a50996 0x22bc4ce89b109e6 0x35c41b982090112 0x39c01d8c471996)))) (q (q (q (w 0x5044f180c901ee 0x2296002807d1256 0x132c2988c9118e9 0x132411648af8ae2) (w 0x3b1a5e1c07d1692 0xdc41b78bc300a6 0x2cdc1fc4d3780fa 0x3b1c006887f1242)) (q (w 0x2294693807d1786 0x247c5a881d49aa3 0x1c644ce8353034e 0xdcc1ab8053040a) (w 0x349c69b807d1aa2 0x233448f4b51914a 0x2f3a466c71906a6 0x233448a887f166e))) (q (q (w 0xd5c5a88b490afa 0x1f469b8d5106e6 0x1dda466c8a51a4e 0x1aac12f89131986) (w 0x32465281470112 0x1e0c4ef892b0282 0xdd42be806b0aee 0x14bc4ee89b10eea)) (q (w 0x8b45a484c509ee 0xdcc1a78917142a 0x2294466807d1786 0x2814257858e898b) (w 0x15bc436877d0f0a 0x29643c186410aee 0x308c355891308f6 0x13de0a380c90eea)))))))) (q (q (q (q (q (q (q (w 0x2a0c3bb8aef17f2 0x50465280f300d6 0x1dc43bd83751256 0x13140fd871900fa) (w 0x2f9248fc8a5119a 0x1e043c388b7097a 0x1b3c5a9868506fe 0x3cc577806b09ee)) (q (w 0x24ac0a08719194a 0xdc445281fb0eee 0x131403e891f18da 0x240c36744c5919a) (w 0x1e1a262c07d098a 0x15b424544f795da 0x26400d898c914b 0x1caa04cc1390212))) (q (q (w 0x13aa466c37906fa 0xdbc1b8891f8656 0x122c48f848c931b 0xb2a4eec36f06e2) (w 0x11342d284390a9a 0x2a0e61e83208a9b 0xe3c037898d1aad 0x1d7c1d3863495df)) (q (w 0xe3c577848a8c6b 0xfa43f286fe95df 0xa8c3c44b378ebe 0x14543714b518f42) (w 0x2cc448d4bc38dca 0x2a745528b630976 0xe3c55586d911ca 0x355c52e83610826)))) (q (q (q (w 0x35145778267022a 0xd86577826711ca 0x2b9a577cd8904cd 0x2cc63c1870d0196) (w 0xaa25b1cdf10f59 0x14344a942a98aea 0x23ec67d4c3d834e 0x34c693c3e91987)) (q (w 0x125a6a8c4071a6f 0x541db8cf11116 0xb6c6038de49117 0x3576566802a980f) (w 0x3a1c5d481f70401 0x1f466280051156 0x2e3426848ab835a 0x134603e800516e6))) (q (q (w 0x14c450a8b9f17c9 0x2ebc5c681990456 0x512268c4d100fa 0x2ea603e8b9f9996) (w 0x2ea429889e30455 0x2852268c07d09a2 0x134411684e31926 0x6a403e84d51156)) (q (w 0x138e069891289a3 0x2ab2455cbcf1255 0x14044264aad8a06 0x15f43f94cc5956e) (w 0x37c645b884c9b0b 0x13fa704c0dd1b09 0x1a7273dc34f03f6 0x2c7c4d44e9d9952))))) (q (q (q (q (w 0xd2c0894b1f8712 0x145c4db88448227 0x3b1641b89ad1d02 0x3b1e126825317ed) (w 0x22da62bc17118ad 0x99a764c4b503c6 0xd2c4294edf845a 0x32ec4c28c249ddb)) (q (w 0x21aa791c2cd02c2 0x2cc279dc2a1019e 0x261416b4f4380fa 0xb6413f8c249e9b) (w 0x46c19c8a0c9ebf 0x10845094117822e 0x22409a441b8836 0x28360a78e10826b))) (q (q (w 0x2b9a7b1c17d0129 0x15b2480c0dd1202 0x8f4080456d90a2 0x191415b89409edf) (w 0x1c040a58b62856f 0x19ea5b1ce6d0d72 0x393c4094e6d8806 0x317662e880c9ee3)) (q (w 0x3dce0ec89851a05 0x100c7bac0d307d1 0x7b479382d69eef 0x130c2514f798452) (w 0x2cbc1a383830382 0x2512251c2fd0606 0x3e465f8e8703f6 0x377a261c07d175e)))) (q (q (q (w 0xbb41b94ddf95ee 0xd5c1b84f7b85d6 0x2f44380435786e6 0x74c7258a949efb) (w 0x122c55088e683a7 0xe3425288df1cea 0x392e1d183e2952b 0x39d61c483111429)) (q (w 0x29327bfc40108ed 0x3d40a24a4d85fe 0x11643714f8180ee 0x3e164cf81449f07) (w 0x74a7c3c29f1259 0x23f451d41c7838e 0xe8c6b741d3889a 0x35be76d86d29477))) (q (q (w 0x3e263dd81531031 0xaa6e2c0ed1b89 0xc040ca4f8b8312 0xc062318a1c832b) (w 0x309a50ec15d1245 0xccc5644c2782f2 0xade00582b69593 0x3cea1b0c17f06c1)) (q (w 0x32c42b64f3b8296 0xc1e1838a4c8adb 0x2862526c4a514c5 0x3a7c18d4a63894a) (w 0x312e4768c4a8637 0x316a256c2eb0959 0xc147aa4c5b8356 0x6ce0d98ccc9963)))))) (q (q (q (q (q (w 0x222a2f0c49f0bc1 0xa946a8488b8af2 0xfc62b983f0999b 0x128a6a8c1891ab9) (w 0xe440424305860a 0x28617380a0810b 0x3daa251c3e1166d 0x1b41b744a98952)) (q (w 0x7e41144b37871e 0xade00882b69abb 0x32c2013c585004d 0x9dc4454cb185f6) (w 0x44e008811284ef 0xd7a445c2fb1365 0x6b430c435f88fe 0xae4159800888ff))) (q (q (w 0x26ce010809e8c33 0x34f2678ccf10aa1 0x39c6104d3d80f6 0x3d5648b82669843) (w 0xbc42a84f6b845e 0x113421c4497892e 0x3e3e57083e69f1b 0x1bca7c8c4010cd5)) (q (w 0x26fc43b49c39386 0x26fe0bd848890ef 0x2c827c9c20b12a5 0x23f647988fd15ca) (w 0x2d2a572c8ed1b45 0x384c23d405180a2 0x37ec36e4b2187c2 0x27664ec81009b47)))) (q (q (q (w 0x47408d817d0095 0x3e5e0b9890a9f2b 0x2e0a0f8c1f10bed 0x1c3a7ccc1470262) (w 0x2d443b54f9b9386 0x1ed4151884696a3 0x3947524f9d8f02 0x3e7e2068eee9d4b)) (q (w 0x272a7d0c14705b5 0x5f458b4fa39de2 0x3e9e2d286ea9f4b 0x3dba790cf211075) (w 0x2fbc7424f6f8486 0x2de27d5cd131f53 0xe345b94fad869a 0x308431387209f5f))) (q (q (w 0x1e9c58687ba8c4f 0x2f82586c2ff0f5e 0x18fc23d886f06ea 0x1ea42018ad3120a) (w 0xe8c1d883ab0e42 0x1eb43578147161a 0x28a43408b0e8f53 0x24ac01d8c470f76)) (q (w 0x1f45e287211752 0x23746be818c961b 0x332c62380890872 0x1e9c49588c70c4e) (w 0x231a587c07d0f5e 0x27ac3da4ba99412 0xc2443785150622 0x1db45d487a9142e))))) (q (q (q (q (w 0x189c4ff8cb50f66 0x1e9c5878721118e 0x2c32313c07d0f5e 0x1c84495803b1362) (w 0x334c313807d178a 0x189e03e87af0f4e 0x1ea614b88fb07d5 0x1c1a47dceb10f69)) (q (w 0x1d9a4f5c77d01ba 0x243a3b3c3d510a2 0x18436e4a1791da 0x64e121819280c3) (w 0x2c3635282a70e1d 0x2c3e11d82411809 0x4bc16583dd1c1d 0x2d8c78284630b4a))) (q (q (w 0x23925d4c147162e 0x24a5e2c6fb0e0a 0x4bc08c885100de 0x1bec38280b5133e) (w 0x18f4033808a9c1f 0x2c3c5c1894b1c1e 0x51c5d48bc5008a 0x69c5878ba91bb6)) (q (w 0xd4c63740678e22 0x22e416580a7184e 0x2c5c782800d0e0a 0x19a5d4c6fb028e) (w 0xb6c5b140678352 0x2cf44a7863d1752 0x250a4a7c14709f2 0x253e595894f0492)))) (q (q (q (w 0x355c08a86d909d5 0x225c1664b3d98de 0x9244a182c30422 0x2ea65958dde912f) (w 0x2d347078d290205 0xe5c0238c571a66 0x1c142328af10ada 0xb3409780bf0df6)) (q (w 0x252c05f88971752 0x19c36487111816 0x326a033c147129e 0x3c92382cab3071e) (w 0xe9c3a248978336 0x2d3620888c0929f 0xab25d4c5170dc9 0x22dc7464bc588c6))) (q (q (w 0xe3425288e7065a 0x118c37282eb08c6 0x26da605c4631cfa 0x147c133821f1eba) (w 0xdc425a85010dc2 0x117c231838d13c2 0x2f165e28c0b089a 0x1a5a605c2b305bd)) (q (w 0x1457e4c278a3e 0x1e7428a879a9a67 0x1dfc4da88409aaf 0x145437249b58f66) (w 0x21c615188709bb7 0x377e08f82850231 0x6ac0d784a504bd 0x39f64768f729c1f))))))) (q (q (q (q (q (q (w 0x346e23186df1a35 0x442758c4071721 0xaa45174f2584a6 0x14045548c5a9ebb) (w 0x1eac0a7869098b7 0x3ec61218d789ee7 0x3ece38784070d49 0x2cc18686130b95)) (q (w 0x41c08483c50082 0x2b7c2ed80a30ba2 0x2ca020c4070272 0x174408440a38b9a) (w 0x4e402085db003e 0xa9420380cf0e8e 0x1b3c15486d2803f 0x10635182a5054e))) (q (q (w 0xb2c16682711849 0x23d44de83e6878b 0xc0c55645cd920a 0xc244d48f6c955b) (w 0x251e23289469edb 0x1a8c36e81590da5 0x2d2401e8d329f6b 0xc22699c07d045a)) (q (w 0xf225aecb5d0662 0x87c1334fb7864a 0x13c428f8cd91f73 0x12d476482589f77) (w 0x3efe28f87b09f7b 0x147c7e0c07b04cd 0x2c4a7e1c5770f62 0x35f41db87211446)))) (q (q (q (w 0x1b642244a239f86 0x288e51186d29627 0x35da6bec57d1f7d 0x53c3854d7783d2) (w 0x3d2a7e1c7b50d36 0x1ebc3d3868904b6 0x1a3434a825a9e97 0x3d2c0a5814f0cf6)) (q (w 0x3d2e1a789288d2b 0x22da7e2cbf90f55 0xf42d64fc79396 0x3f2e07a89c69f93) (w 0x39a45b14fcd8dee 0x71a7e7c2a9028e 0x14543da41c78392 0xaa428e87b29fa3))) (q (q (w 0x3f4c41682669fa7 0x3f327e9c2a90e42 0x3f147e6c2a9024e 0x1ec15487a70f5e) (w 0x3f4c15487890e42 0x19d633a8ea68f5f 0xaa43c48fcd0f55 0x1c847e987af0cea)) (q (w 0x14643da46758552 0x99c2bf8fbe8f5f 0x1ec7a34fc58552 0x2f261a58bc89e8f) (w 0x19d43908f471f89 0x147413346758552 0x21ba7e6c7b31f8b 0x19d633a82a90afe))))) (q (q (q (q (w 0x3f4e35f851b0d79 0x1af441c8869101d 0x1afc43488109fab 0x31e47ea851b1082) (w 0x332c1ba838d1146 0x9ac12f829d01da 0x35c40f682a90352 0x15fc03d822b045e)) (q (w 0x97e0e485751e8e 0x15fc2ba8cf51cfd 0x7b412f81b30486 0x3d1c03d822b1ae2) (w 0x3e044f481c904ea 0x2082135c07b0392 0x3d1c2bf881d0a36 0xa74135828a853b))) (q (q (w 0x99a135cf470afe 0x9ae33a826b1c7e 0x9d4135834b1799 0x15fc1c88d3884d7) (w 0x15fc69c429d9792 0x21a60038bc91043 0x1a443484731d69 0x71c0038bc90afe)) (q (w 0x9ac003857f053a 0x20220e3c007000a 0x2302135c547074e 0xa7627084e5066e) (w 0x138426e8d3d10a9 0x10041f144dd8aea 0x13946488eb489c3 0x142bf8575192a)))) (q (q (q (w 0x1ec75a4869838e 0x38ba434c57f10d2 0x2fc4154838d1f7a 0x9d42bf89ad09ba) (w 0x27a64348f4704ce 0x2742208aed1075 0x20dc41c880f0802 0x13a43ff87cd0e6e)) (q (w 0x13742ba851f1793 0x99c13a857f038e 0x19d445188691e8e 0x221c4f48005000e) (w 0x21a47a382670afe 0x7740f4803e9147 0x1e407a8cbd09ca 0x15fc26e85751146))) (q (q (w 0x38bc0058ef49147 0x3d1c13388a30626 0x15fc26e857510d2 0x51c7348b8e8627) (w 0x3dcc37f44dd8552 0x117449d848890d3 0x15fc7a38d389147 0x1a6c02d870a93d3)) (q (w 0x15fc4f4885499eb 0x341c5e487ec93d3 0x203a5e4c2750a3e 0x1fb63f68839117a) (w 0x13742bf81c71791 0x3dce2ba89e9071a 0x14cc1ad8b1506a5 0x141338f73150a)))))) (q (q (q (q (q (w 0x2c564f48313038e 0x2a1c1c68a9514e5 0x3dce005814709ba 0x3a5a7c0c7251509) (w 0xb543af829f04be 0x191c31f8611120a 0xe347478e810616 0x90c57e83131ee6)) (q (w 0x27a403d822b045e 0x9d40e48d7103da 0x3d1c00280070cea 0x97e0e3857f162a) (w 0x97c3f6851b1085 0x2f547c08375071a 0x3d1c1898f730afe 0x3f2c58a89e900f6))) (q (q (w 0x2c547a3857f0516 0x2c3408c4a84bf 0x383c4458e928517 0x15fc154825f0516) (w 0x7241158d7117aa 0x2c547a3807b038e 0x3ad212fc57513d2 0x23b4418428b9a8e)) (q (w 0x20c6439825e8627 0x3702439c51f0d79 0x1d7c295830b147a 0x24145c8452b874e) (w 0x147c41b452b8a56 0x3ae4443852b0ebf 0x71c12f8fcf18f6 0x14003867510e6)))) (q (q (q (w 0x13c412a8ce48a57 0xd6c1a9808f17e2 0xdc42528a630062 0x71c0028a8717aa) (w 0x32da047c25f00d2 0x20c442a808f0a56 0x23e13a89ad04ce 0x147c4078e991791)) (q (w 0x71c12f8c170552 0x2320e3c08f04ce 0x1a41c881c702fe 0x215412f808f0086) (w 0x11cc410408f8afe 0x1a404781c919de 0x4aa047c57504be 0xd6454240898112))) (q (q (w 0xcc4cc41c786ba 0x129628f880e84bf 0x30408c83d50269 0x3174045808d070a) (w 0x1a40218e691706 0xaa4005814709ba 0x26a475f413581da 0x14ae002882c89bb)) (q (w 0x2b0209ac1351f9d 0x2b44ff4821869e 0x1403a8ecc905b 0x221e3df86ea9063) (w 0x2e0c36f8f05002a 0xd824ccc2a91ade 0x441b049e98016 0x2e0c4cc89e90cae))))) (q (q (q (q (w 0xaa436f8d6f1e0a 0x3b8c4438b829333 0x1b5c36f82d31db6 0x15c48048878d92) (w 0x7a427349e98616 0x9c0ea4a858676 0x1b4a0edc02f03b6 0xe4412f4887910e)) (q (w 0x122c6b98488950f 0x2c561238ed89583 0x2f26517898505b1 0x2fc607b80f30cb1) (w 0x3cf262ec05f0279 0x8dc3d94ce581d6 0x55c00b4e0f8d32 0x3a4e07980f7176e))) (q (q (w 0x272270ece1d101d 0x18e421849c982d2 0x3a5e2ba86588c73 0x51275cc1611755) (w 0x3e4c6bf4ecd8192 0x1c160bc87049db7 0x1922771c4ed0995 0x1eda79ec07700e2)) (q (w 0x3cac7af4f479e56 0x1b0a795c829059a 0x1d92794c0cf1e52 0x27cc4844f5f8a32) (w 0x1a7402d82a90f06 0xaa43c18f291d8e 0x9bc13081470e1a 0x1d947958f5f108a)))) (q (q (q (w 0x3d143a386c293e7 0x3b1c49b82dd053e 0xaa43c18519108a 0x1a744f980cb00b6) (w 0x3cac38682610eca 0x2e147a249f384de 0x38946df4ec782fa 0x1b9a6dfc17d1d8e)) (q (w 0x38945fb82511c32 0x2fdc15d8a2e9c33 0x32a470c8b850552 0x9bc05389f31b7e) (w 0x146442240a78156 0x6e42b888368577 0x1d942ed85c1052e 0x3a724f9c2a90f06))) (q (q (w 0x1e0c3a38ca980b6 0x4e26dfc1470552 0x51c06789f31952 0xb646df82a51096) (w 0x1d941308f2b0e1a 0x29c13d827f0f06 0x3cd436149f38552 0x29c13d827f13e6)) (q (w 0x3092053c2cb0552 0x13c4515427f8cba 0x32a628e883e93e7 0x312a6dfcc8308f5) (w 0x12e42998e198712 0x20dc0c48eb70a02 0x146428f883f108a 0x29c3b287db0a3a))))))))) (q (q (q (q (q (q (q (q (w 0x112473840a7909a 0x1dcc2244e259916 0x3a9a3b9c4190896 0x20c0844e9d8226) (w 0x3ca665487649d8f 0x3cae4c184011095 0x3cd62208aed1099 0x21141c884b51951)) (q (w 0x8bc42687650a32 0x320c20489929e8b 0x42a4c9c46d0d86 0x13546f8410b845e) (w 0x42c16a82a71096 0x56423b86470c22 0x32a479a80a70f6e 0x1d941c8875f0eca))) (q (q (w 0x21326f8c7650576 0x212c7af88450056 0x1b0c6f883fd0812 0x15c4425402b814e) (w 0x29c3db82a71be3 0x3cd63b2851f106e 0x163c1e38add1239 0x11dc2b8884b0b1a)) (q (w 0x1834307886d0c86 0xdf44c98f3512d6 0x56441387d906f2 0x1a7405387b70d86) (w 0x1d9428f88370056 0xa9c2048f2c86f3 0xde46f8899382b2 0x1b0c3b2851f106e)))) (q (q (q (w 0xac34e80a70f6e 0x1d942b8875e8057 0x101c28f898286f3 0x33123afc6c30eca) (w 0x1edc3618155071a 0x2054425875f014e 0x1d7e34e83790056 0xa9c3c185751095)) (q (w 0x1b0c3af8add8542 0x1d9415d80a70f6e 0x27bc48f88c08ebf 0xe7c0b68b37147a) (w 0x3442c087f2923f 0x15c79d886b0f06 0xe7c460848b131a 0x247c38687b70196))) (q (q (w 0x29c3618f2f1052 0x247e01588150ebe 0x247a452c8a51181 0xac40a839f0216) (w 0x2b743b282bb0ebe 0x32a405387b70d86 0x96c373402b8eca 0xac3b28519108a)) (q (w 0x46a085c8290fb6 0xa7c05b811d010e 0x14041278ab717ee 0x213425a8ec916fa) (w 0x100405387b70196 0x15f43f988151096 0x2ccc1c88d430c92 0x23da043c02b0216))))) (q (q (q (q (w 0x1e0c151886b0432 0x212c04380c901c6 0x15f43f98f4506f2 0x2ccc1c88d430c92) (w 0x147428f883f106e 0x1edc06588150eca 0x2114015810b014e 0x337c7de40879ebe)) (q (w 0x21142b8884d01c7 0x147c41b8f290a32 0x21e0538765010e 0x21c1c489cb1099) (w 0x20a47948519108a 0xe244e540878eca 0x32a43b282bb1052 0x4fa085c84d0eca))) (q (q (w 0x59472a83799e82 0x1b9c043870d0056 0x2c2c2c880e28057 0xac79482bb116e) (w 0x1d94053810b109a 0xac30a88c68057 0x29e463802a810f 0x14a2085cb2b0055)) (q (w 0x15c442582a70812 0x58c40a8517106e 0x1b0c42280cb0dce 0x29c7a380a7010e) (w 0x6c162809e814f 0x20da0b2c1090526 0xaee42285170afe 0x22ba1cfc4011b09)))) (q (q (q (w 0x1f9c4b3837309e6 0x1ec1348319039a 0x2cac4ff8a688b23 0x18560158bed0746) (w 0x11ec31f89051306 0x32c15d8783073e 0x145c41b85711096 0xaec3c1439f908a)) (q (w 0x10b433489050c2a 0xc243f983c10802 0x219c1b88311062a 0xddc292869d00de) (w 0xe7c1ba837f06f6 0x212c3ed88290fb2 0x211428b88370ae2 0x59459842bb8056))) (q (q (w 0x1f642e285d50c0a 0x1c343c180dd0196 0x594318861482cb 0x1c343c18407054a) (w 0x1b0c79988e482cb 0x20542bf898302ca 0x20dc2b8884b0576 0x21143ed88290a2e)) (q (w 0xde2053c0a70e1a 0x596015815d1242 0x2ec215dc5311a75 0x22421bbc22b08e6) (w 0xd9a1bcc02b0fb6 0xd9e26c81c50486 0x97c26585311089 0x20fc24d8e810a2a)))))) (q (q (q (q (q (w 0xac62380390076 0xe401985b486f7 0x1f644d98138873f 0xde4085837a885b) (w 0x1496152829486f3 0x2fdc28a83671089 0x7e40f6849b107e 0x8f45fb475f8056)) (q (w 0x20fc28a884506ce 0xdc23b2c02b0936 0x101c7ba44c18982 0x247e0c08ac0915f) (w 0x27724d9c98d0919 0x12fc74049dd871a 0xac25a85391db2 0x29a606987f293df))) (q (q (w 0x212c2048d6d0d85 0x2bc423d83fd1f16 0xe341c489a9102a 0x2b763ed882906ea) (w 0xe244d48af11d45 0x2fdc3ed88290a5e 0x2cde0158243047a 0x15fc42588710f05)) (q (w 0x16a474085530ac6 0x87c1b84b7d95da 0x2bc44f88b011d8a 0x1edc3ed882916fa) (w 0x90c11e8bf7048e 0x7746284bb18056 0x3e8c25a41dd834e 0x10b6216829297ef)))) (q (q (q (w 0x3a02312c4410c49 0x1d7e01581f90ebe 0x374654c57f0f05 0x35b62008df0998b) (w 0x37c61b9805315f9 0x8a448b80571661 0x15c47954b318056 0x5cc4ab4ea38956)) (q (w 0x132428b88369d8b 0x1a740378b6b06e2 0x2dae1ba802b06fe 0x7260e481cb004d) (w 0x3ca61158c9306e1 0x3cae01580571e85 0xd2c18b807b06e5 0x1edc5348ba09e5b))) (q (q (w 0x91c0da87830afa 0x1f4422822d128a 0xac41f8e810a2a 0x2ec24a2c22f0196) (w 0x29a60658501166e 0xde601583791255 0x1b9c0b2857f179d 0x3a04015892b0afa)) (q (w 0xac495837b0c92 0x266c4a286c282cb 0x24ac0b2800d01c2 0x21120b2c3790056) (w 0x183c5348643147e 0x1edc15082d5109a 0x1b9c5a981610d3a 0x8bc065802b118e))))) (q (q (q (q (w 0x1b0c3f98c8302ca 0x3c407080f30f06 0xde6015892b08da 0x2abc1ba8dbf0fe5) (w 0x289432186491996 0x2e8416a81b50c1e 0x1b9c0b087b70542 0x21c36184c30f06)) (q (w 0x3cf40a281410192 0xac117816506f2 0x11ea0b2c46d0196 0x174c32181090106) (w 0x1fcc14a8c830c06 0x1e0c0798ba10542 0x32462384c30c92 0x6d4361846d0196))) (q (q (w 0x245c0fd807d0456 0x1a743db802b02ca 0x24ac4638b5302c2 0x14e2041c6e70056) (w 0x213456e83799e52 0xa8414a86030c86 0x231c76681610f6e 0x72c42287830dce)) (q (w 0x20c41f8e810a2a 0xac03e822b036a 0x20e36181650196 0x20a0b2cbf71099) (w 0xe2429d4083810e 0x4cc402845309ae 0x1e7c102820b024e 0x1d7a043c7db1052)))) (q (q (q (w 0x1c3405a80870902 0x20fc28a88450106 0xac74082690c92 0x35b452c40878dce) (w 0x1e0c3f9830b1c12 0x72c2be837506e6 0x321c03a8b7300a6 0x1c34065802b010e)) (q (w 0x1fca043ce810106 0x15f41ba837318ee 0xac03a8b7300a6 0xdee74080830e1a) (w 0x37c4001842f0751 0x4e47958bed0046 0x15fc2e289050f06 0xf0418586470c7e))) (q (q (w 0xdd44d48b3908f6 0x1f6c41487d90e86 0x14544228e810196 0x20c38680d1107e) (w 0xac260822a8007 0x3a0441f8515108a 0x132c2cf87828753 0x176c185886d0afe)) (q (w 0x15c1118139084e 0xc52a884b0752 0x11b40658c8301a2 0x211424d80830e1a) (w 0x192404b883f0a2a 0x3a0413486c306f6 0x146c04389830056 0xdd479c4003907e))))))) (q (q (q (q (q (q (w 0x12fc59885390bae 0x8940e58ea31306 0x145428d88450006 0x32c015883f1d02) (w 0xf0c17b85e28007 0x3dfc18f8b6b06aa 0x18fc1f483e708f6 0x1f642ed85d711fe)) (q (w 0x32c0158211104e 0x26c440240879306 0x3574264879f024e 0x21c09c80570456) (w 0x260c425878301ba 0xac2b8857f1d46 0x13a4041870d0196 0x2692043c4ab0006))) (q (q (w 0x1c343ed882917f2 0x2642112c0030106 0x357461b8035171a 0x35fc29c4035924a) (w 0x160a17bcfbb06ca 0x2de41f982ff1eda 0xbdc09386e7100a 0x1e7c1128cd90a02)) (q (w 0x1c340158829006a 0x211418289ad0106 0xc04388370a2e 0x9c42540038fb6) (w 0x21c00185751a9a 0xd2c60f40038056 0x2cac3cf8127100a 0xc041870d0056)))) (q (q (q (w 0x21e1888b94806b 0x13ec27f8513135a 0x2de410f845708b2 0x20141a58bf90876) (w 0x42c3cf81270dce 0xac3ed8829006a 0xd600180830e1a 0x192418c82bb12cd)) (q (w 0x87c10e82cb04de 0x1d94015894b059a 0x145442280031d02 0xdc2085c035107e) (w 0x213459b8bdb1726 0x20a409386e7100a 0x1454422810b0f3e 0x20c3868003107e))) (q (q (w 0x132a085c0351d02 0xc2c2208b7d0a5a 0x21341f48477166e 0x175c37388ff0c7e) (w 0x15c11081390bb6 0x32c6b68cc50216 0x1d9424d80830e1a 0x211412387b71d02)) (q (w 0xac01a883f0a2a 0xd47408d850006 0xd60e68cee8007 0x304a041c0a71099) (w 0x2134053c741159a 0xc40a80831052 0x241430a410b8fb6 0x212c77f84070c16))))) (q (q (q (q (w 0x32c2bf85710f06 0x20a412d86c31b0a 0x58c38687db0106 0x1b9c085817b0f6e) (w 0x592085c003102a 0x20a4041810b045e 0x20c28a883e8107 0x59626a8bbc8217)) (q (w 0xc40a838d13dd 0x42c422884d0586 0x15c2dc89088217 0x1e0c79480dd0546) (w 0xe3432480970afe 0x1d0c5de826912a2 0x42c3cf80cb104e 0xac6c281651096))) (q (q (w 0x2112085c003102a 0x20fc08581658a2a 0x240c373410b8106 0x1c3400188150446) (w 0xac48b802b0216 0x8aa10ec10b0e1a 0x1c34015821d00fa 0x358c373410b8216)) (q (w 0x42c3db8003102a 0xac12381648217 0x5960858083107e 0x1454422807d13b9) (w 0xac00188151052 0x20547988083107e 0x3ccc361421d8006 0x175c47a842c8443)))) (q (q (q (w 0x43415082d50c16 0xb0c37381750d86 0x8bc00188150196 0x42c66281650f6e) (w 0x89610e870d1b0a 0x6d41168faf1339 0x88479d810d00ae 0xac0018815044a)) (q (w 0x21140b287b7045e 0x20c085883f0a2a 0xae654821d0e1a 0x15c42888efd1095) (w 0x230454a848b07fa 0x1d9442281ad071a 0x205406587db0a2a 0x42c041883f0006))) (q (q (w 0x1e0c01581650f6e 0x604737402b8afe 0x22dc10f8bd88107 0x2bb2065c4b5136e) (w 0x2114426810b978a 0xc40a8e810a2e 0x298a001c02b106e 0x26b428080cb0aea)) (q (w 0xbf42858a628057 0x5967e887b28197 0x15a210ec3a315bd 0xe344fc84a907b2) (w 0x1aec50986c68443 0x896205840f0d66 0xd641ad85a70d8d 0x23c450d8fd311c2)))))) (q (q (q (q (q (w 0x89420586bb0d66 0x91c2d98c10844b 0x118c351422d8552 0x1acc35d86c718ca) (w 0x116c4fc42bb844a 0x89611286c70576 0x1b042be85170d79 0x118c2444225844a)) (q (w 0x2c7451c842a8577 0x15dc00142f78a02 0x110c222872a86b3 0x37d45a986a286f7) (w 0x1a9a1d4c72f0d72 0x39541e0cae31756 0xc241878a3c8787 0x2c44363440b870a))) (q (q (w 0x10b62bc80028857 0xf02215c1470855 0x10ac6fd8e0d1316 0x33fa1e0c6b9028e) (w 0x10ae70b8dff0cba 0x3d721e0c3c11c91 0x344c16c842b130a 0x4dc35c81471bf2)) (q (w 0xb041b383208857 0x11fe4c2849b08fe 0x229a260c6830d6d 0x7dc11182cb1a8e) (w 0xb3473e822b059a 0x402264c2d70bd6 0x4061648c151612 0x1d1c37d8f230cad)))) (q (q (q (w 0x8ac165805704c2 0x1d2c35981011cfa 0x51c16b829f11da 0x54008800b05b6) (w 0x40626482a90ee2 0x23b408081a71e0d 0x2c242af8c328203 0x91c11f823915ca)) (q (w 0x2cac28741018202 0x8fc5728af7048e 0x13264c28ae48593 0x7e43a5847f0b05) (w 0xb5c1548c63059a 0x4062f581010592 0x394c16681f512b5 0x156c2d942c98202))) (q (q (w 0xb3415488b30412 0xf1226ac2c908ff 0x135416488ed0302 0x23b40b383c489ab) (w 0x23b41e245118592 0x3634380452d8592 0x11047c887770d26 0xb2c10582610b4e)) (q (w 0x99c26a806b059a 0x5f40a385110202 0x1356154829f0a5a 0x135626a8553169d) (w 0x170469285771a39 0x37402d81390bb6 0x13543c2870f0d3e 0xb24035829f057a))))) (q (q (q (q (w 0x144408082a904ce 0x3604296817d028e 0x2dda0bec2c908fe 0x289a164c1010312) (w 0x40442a447f8552 0x144628f877c89ab 0xaa4080852d84ce 0x1af402d82b08a77)) (q (w 0x14ec28f88390d2e 0x40413381470592 0x2f240bd816f0d92 0x2f22158c2c90552) (w 0xaa4158855b8306 0xaa45e442b18592 0x34c3c045698592 0x3c8c35145798d82))) (q (q (w 0x167e154843511da 0x23b42d9cf230d9d 0x167c06985b98552 0x167e154843500d6) (w 0x40415884a504cd 0xb5c0f384c88bc7 0x109a264c2570b7e 0x160a00fc05b003e)) (q (w 0xb5c1298ae518c2 0x18560be82a9053e 0xdd42d2844108e9 0x79c16585390a96) (w 0x3184572825305ae 0x11d60be82a90b06 0x11d2324c9db0b19 0x185414a86030c86)))) (q (q (q (w 0x135413381470372 0x40415882c918f6 0x18562b485e30b3e 0x197630289890525) (w 0x20e415284750c8e 0x15a426a81470c2a 0x167c15882c918f6 0x40413388730bc6)) (q (w 0x276416542b18a76 0x1e0422083751e4a 0x18fc51f847708f6 0x1bcc52581390bae) (w 0x23b434281570b72 0x31cc158817d0202 0xb2415486ab00d6 0xc84141850e88eb))) (q (q (w 0x14643a644d58596 0x11d4264853b8f02 0x11d6154810102fa 0x1cd45178a95180d) (w 0x13261548771028e 0x3d822b4c2a90a75 0x1b341858775148a 0x5bc3798a4b084e)) (q (w 0x4042b48a95071a 0x1dc40358c7302fa 0x13242bb80030d56 0xaa423a87770562) (w 0x11d43bb855b0592 0x10d2213c2a90592 0xaa447684270b66 0x11d65ba8bcc884f)))))))) (q (q (q (q (q (q (q (w 0x18bc1f4830b1a75 0xb2c13082930c06 0x152c54144c99af2 0x18c2287c2cb0a1e) (w 0xc2c1f4854b8cba 0xb3450084ef0996 0x79c264850f0aee 0x94416b829f03b2)) (q (w 0x5dc0808aee84a3 0x143c12b8f4c8a1f 0x31ec21a825115ca 0x5f4035818302d6) (w 0x109c15882a90592 0x253c4ed862c8307 0x3d5c38086ff04a3 0x36442d1450f8d4a))) (q (q (w 0x1b3428e855300b6 0x7c348455b929e 0x38c4403401f8ab6 0x29d200fc01f0d3e) (w 0x1adc33d868300b6 0x366c287801f0ab7 0x404035818704ce 0xac425582a902fa)) (q (w 0x148c0c18147084e 0x143e00182c918f6 0x3c8c37482510db5 0x23b479186a311da) (w 0x18a42a58cd684a3 0x109c154806b04a2 0xc1648c7b028e 0xb1a128cc610a1e)))) (q (q (q (w 0xb3423a8283160a 0x40463082510596 0x764264425182fa 0x94c26c82d7053e) (w 0x5f4035825115ca 0x31ec15884270552 0x35e472642518592 0x393435444c984a6)) (q (w 0x143c57b8b0a8a1f 0x34c35484c915ca 0x5f4080806b04a2 0x94621382b10552) (w 0x1404585888d0441 0x9442bb82c905ee 0x11345f142218562 0x1adc20388068993))) (q (q (w 0x152e1f483eb074e 0x6a44ec84830991 0x944158874111da 0x36640be82210596) (w 0xaa42bb82210596 0x886158817d0202 0xcf448484070e1d 0x884080895a84a3)) (q (w 0x17145738d94867b 0x132c185854b0c62 0x75c0f18c0909de 0x15a60018de504ba) (w 0x9443018ddd0dfd 0xb5c14f82931212 0xb3400182a90ad2 0x94428c8cf484a3))))) (q (q (q (q (w 0x98419e85770a9a 0xac4164817d00d6 0x109c1108183028e 0x5bc21a810104ce) (w 0x19f2128c2cb0552 0x34c66b433d947e 0x14643ab454d8d72 0xe9c56986a28ad3)) (q (w 0xc03585690b3f 0x40419e863f120a 0x31ec37284270306 0x51c11082510592) (w 0x14643ac45698552 0x31ac79186e50ad2 0x884128810111da 0x13c42e485a28ad3))) (q (q (w 0x15a4165847517b6 0xb240be84d5059a 0x88615885770442 0xc2ad8519003d) (w 0xac4255806b0aee 0x34341648c7b028e 0x40421382670552 0x366c0c182510442)) (q (w 0x9441108137030e 0x2f2416481010306 0x1c2a00fc2a90592 0x88638381838a2e) (w 0x2a8c08183d51f29 0x3984163800508d2 0xa042d18b0b0a16 0x2764630828304de)))) (q (q (q (w 0xb2c57782530e2a 0xb640c08167059a 0x7c6f1891905ae 0xaa4476810102fa) (w 0x113447e8c12803f 0x946067822482fb 0x47469080310095 0x117c462404b87f6)) (q (w 0xb1e62585368563 0x2292164c2fd0a16 0xe341b743d5871a 0xbac1768a2a884f) (w 0x2f04789893689ab 0x62415481ad034e 0xbfc19684dc8ab7 0x2c0c62544dd89ca))) (q (q (w 0x14f460445698a6e 0x16ce22688f28aef 0xa2dcc25305b5 0x49c3e1456f8ade) (w 0x178e22781308b93 0x39c230ac22f14bd 0x9442ca46298302 0xd2c10f885284a3)) (q (w 0x152400145959772 0x197622f84c88a93 0x2a1427381e70241 0x64e0c982668d3b) (w 0x1a9a354c3a90d5d 0x1fa460246bb82ae 0x90444d8b0e8d87 0x52c33d46cd8476)))))) (q (q (q (q (q (w 0x53c352467f8cfe 0x3a7233fc67f02aa 0x24bc00146e79cf6 0xece1d980028e1b) (w 0xa2bdc57b0005 0x157c001427184e2 0x15462a880028abf 0xa24ac4950005)) (q (w 0x14f424d4735914e 0x153e2a780028937 0xef213dc53d04f5 0x157400143bd8a7a) (w 0xebe1d780028abb 0xefa1ddc53d0775 0xedc00143bf8a7a 0x160e29e8582876f))) (q (q (w 0xa2b5c53d0ad5 0x14f44f34743940e 0x1d3629e89ac8e97 0xa3abc53d13a5) (w 0x395c00147599552 0x1d9653780028ebf 0xa3c1ca9b0005 0x2d94001479f929a)) (q (w 0x1f665eb80028f6f 0xa3edc53d13e9 0x14f424e46078c0e 0x1fce29e8cde893b) (w 0xa190c53d0641 0x2ba40014805957a 0x209e6218002902b 0x394a414cd150005)))) (q (q (q (w 0x14f43b448378a7a 0x20fe29e8eb68ed3 0x291a39ec53d0e79 0x14f415548458a7a) (w 0x212e78480028557 0xa13ac2750005 0xa3c001484d9e0e 0x125e24b8002851f)) (q (w 0xa429cc610005 0x33c4001427784ee 0x226e29e8bcc90e7 0xa453cc5b0005) (w 0xf14001474f8e9e 0x22ce4a38002878b 0x38a479ca230005 0x14f401540e38a7a))) (q (q (w 0x11d629e84748057 0xa29ec53d0a99 0x2c4c08a40038eba 0x15360ac8e76822b) (w 0x24aa3aecaaf1cc5 0x1d764a5875d01e6 0x1403881fb1691 0x249647a8cfa91fb)) (q (w 0x328a497caf10d9d 0x100440349458362 0x30c09949478ff2 0x49c6ba88008187) (w 0x1dfc28a8780929b 0x260e0ac83a892a3 0x3b2a4c4cae31cc9 0x242c15f49918606))))) (q (q (q (q (w 0x5a450245418a82 0x58c2f1499b82de 0x26b664f8786934b 0x24ba4e9ca650eed) (w 0x28f2497c7710ef6 0x145c3be80890622 0x2bec4ae8781050a 0x1a143678cbb05b6)) (q (w 0x5640ab86f30eda 0x274c4978147029a 0x24dc29d42858d56 0xaf415c82af0a82) (w 0x1bcc3b68cbb17de 0xa140a3815102b6 0x14ee36784630eee 0x317462b80b50e31))) (q (q (w 0x150472a8ca48a83 0x2c6c3b8877b15e2 0x23402f8b588a83 0x2bc4023854110a2) (w 0xaba2a0c77b0ee2 0x3c643b682d91bfe 0x118c29d86850a82 0x2d040a382850d9e)) (q (w 0xf6c08b42858d9e 0xa143c342af8606 0xf5c0bc8d588a77 0x26fa2a0c77b0ee2) (w 0x326a497c17b1932 0x24bc5838461070e 0x15f421a446182f6 0x2cac5fc8b5e925f)))) (q (q (q (w 0x1df4497886b00ae 0x146411b851704ce 0x58c3c089510de6 0x12244fc876d140a) (w 0x14ec3b8877b137e 0x2cb41eb85410d0a 0x25760b181428a83 0x22e24e9c5530b19)) (q (w 0x145c3c049d982c6 0x118c4fc49db8efa 0x27764ed83d70f0e 0x2f7c0ba85710a81) (w 0x27741eb87710ef6 0x5ec4518eea93bb 0x2f7c2108b069147 0x1dec2a081751582))) (q (q (w 0x141c52e45418ee2 0x26fc3fa8a2f0b4e 0x199a283c46302f6 0x26a458089f1148a) (w 0x6bc487850d0eca 0x3e441518fcc8ef7 0x168c2a986e912c2 0x8f46e88061136e)) (q (w 0x69c0d6824f049a 0x1164220850d035e 0xa340358b03089a 0x1dec0d7890f0a1a) (w 0xd6415b477b885a 0x1dee3bd87f5802a 0x169a4dfc3591879 0x14343c1850d0ef6))))))) (q (q (q (q (q (w 0x14cc4288f8a8ef7 0x116436b890f09b6 0x3e2a487c50d035e 0x169a2cdc5350b36) (w 0x1dec3f9850d121e 0x26a44f88fbe8ef7 0x15743fa815b0612 0x27c4252490f8b46)) (q (w 0x279e3e383091352 0xc244d489f1184d 0x6bc4f387f5121e 0x1fcc28685a30aba) (w 0x119c126823d04ce 0x1fcc4df850d0b4e 0x1fd60a3893700c2 0x1fcc3fa824f137d))) (q (q (w 0x243e1cc8d1a8feb 0x243c2468aa11a35 0x1dec28685a70fea 0x243c20f47f5828e) (w 0x107e0a386d70832 0x262c4918c170345 0x1847da8b83028e 0x243e36b87f50312)) (q (w 0x26fe00a8571056d 0x6bc4f3cbe915e1 0x1fd4286890f137e 0x243e0a3890f0262) (w 0x107c23184d50831 0x6bc0a387f5121e 0x243e4df8850883f 0x279c4dfc015056d)))) (q (q (q (w 0x33747c5890f041a 0x1fcc106c50d035e 0x83460d8eb4921f 0x279c487835893cf) (w 0x147c43887b093cf 0x1c3465b870d1352 0x3da411e8dd104ce 0x6b44f384e917ee)) (q (w 0x83420f81af034e 0x243c2d185531166 0x11a2106c55b0a1a 0x120e17d85370906) (w 0xb040c08aa3058d 0x168c1ec84831782 0x14340d381ad0b4e 0xa3449b824d0312))) (q (q (w 0x3522163c20d0ef6 0x7b42fb41ef83de 0x17ac1334483834e 0x14dc2d08f8a8ab7) (w 0x99c11e87270b36 0x6bc28d851f1ed2 0x166e10686e10a1a 0x166e2cd85710fe5)) (q (w 0x3da41ac851b0c89 0x166c0058011002a 0x27c45e245a18a1a 0xf642d08a3111ce) (w 0x14340d785a70b46 0xb1c7e286768b43 0xd7429b823d0e72 0x16842d183d908d2))))) (q (q (w 0x1e0c10685a70ef6 0x2102386c59b0a1a 0x1ac4b08fc51f22 0x341c220828d0afa) (w 0x14dc11e82670e1a 0x1684234873906ba 0x168c3c1855307b2 0x107c106859b0b4e)) (w 0x2fda106c50d0ef6 0x50d848e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139104060088434),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,139102583791803),(19,1035928528602734689),(21,626470506330039857426009022579),(26,8671010148973494280327),(27,9335174030109896605854),(32,85772108505145),(37,4381532852081048213366829793575056),(40,8412701700842337722507),(42,9150621008333282263137),(46,19948973277228446670512134),(48,1008911880117420065),(49,936836693155209352),(50,14362001441),(51,6899870500373311791134),(53,14362787926),(65,68917073689727917956276377),(66,1085497266058567825),(67,132506654949577),(68,941349639436796049),(71,117660295028871),(76,389329552765864932019075665589778470084630),(78,156547503123621811077211596800598703620128),(79,513446645296685062),(80,30226576958603994689978374),(81,219907962871826),(83,76473450479740095162761376),(93,869294244556415123),(94,990909026748571795),(97,120960574726301),(98,954879131560116373),(99,995394484165582994),(101,9335169526511208890573),(106,14351864157160289329175),(113,5132063720829809704225343093735539),(126,963870386419859607),(128,1139528366422450351),(133,1139543212648349921),(134,2398324453952576544793),(136,1085494517749383337),(137,1058471271926030475),(138,8412728727937257513105),(139,4624936620792319960538468557439124),(148,14942272563558670942214),(154,123157584338977),(178,131957100380224),(190,76473450448213248101073056),(193,131951999377438),(196,139104932995265),(199,80273610948643),(201,1121528812326428718),(202,1121528813467541680),(203,1035908187906162735),(204,873792345753075846),(205,9187564042676491477209),(206,124804368777350),(207,26911473698),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(217,8412526041763293757582),(222,33853797224871843395330054),(223,1324114369164140550),(224,8892357580804834508994),(227,14832738439),(228,824254950284402785),(231,819750800968704134),(232,139102986379445),(233,139103322202272),(234,1035927981128999046),(237,1035919732711039073),(238,8634125667475641458857),(247,96768768712843),(248,71032878224385271357874344),(249,824256599484973113),(255,6862972516324592582815),(256,8634112172070593200299),(257,1053937981860438154),(258,1053944578930204810),(259,1053944579064422538),(262,139104395567159),(263,1085496715363328145),(265,3288653839),(266,10588683330128273858582),(270,63775301488567738366566414),(272,131956831666206),(274,123709487775768),(275,8782716688776668839248514517295126),(278,623996742093032378955101233304),(282,1080969473349263407),(296,1013393482733314071),(301,8892357587951122882713),(303,13959880839),(307,1425454),(308,127005405601927),(309,111834936455214295537082418),(310,1425511),(312,102816485367922),(313,873801144329126022),(314,12550856818),(315,9150571451694414192754),(316,837769598330101906),(317,819754100241612915),(318,106115020038177),(319,1121521664494231712),(322,139100435169313),(325,1053968768454410375),(327,873801141309194354),(332,102816619511959),(334,9150634525732052992160),(340,1581239),(341,120410885677171),(342,16108011676),(343,564567458924853888509690454166),(344,1139544862318403789),(347,139103657549970),(349,1139534415279685789),(355,1139543209829310519),(356,1139543210634789040),(359,129206576210059),(360,6711361570),(378,8670987639222433071242),(379,76473708761182572614697112),(384,1139534414742806685),(386,132506923409602),(387,1139531116678127810),(390,1468229558448218118),(393,229),(397,1035945575999684808),(400,76473708756678420748140659),(408,129207314882761),(414,106391228158818840012849184),(416,9150666047630171045977),(417,80274080784430),(420,1139539913509396685),(424,1058470171944280203),(425,1053962173263995018),(427,13758939278),(428,1892466),(431,76472970819352134455795906),(432,1026944423118971025),(435,1085494518957334697),(443,596754805238559823592804253838),(444,8892267492317867663502),(445,117269494288334069109948482),(448,76473745596118427521188034),(450,1026937277300359313),(459,8892357580805304238225),(461,76472970819351583290286225),(462,1085497268072161425),(463,1058448728514551943),(468,1008889883777048600),(471,120410819158130),(473,120410953375858),(475,120410684416114),(476,981902380739747986),(477,963886882650996851),(478,981901281160478835),(479,981902380672106611),(480,67707778682950510058922008),(481,64985666478548567813398552),(482,1026926830463221874),(484,247616118186611489771324874758),(490,1085491218274975904),(491,14564114486),(495,73752592536779443454320793),(502,71032804631087402815512770),(504,8892384605702140387536),(505,1135036314016243927),(508,896316391606640786),(517,68916704772860842274447505),(518,8412692696941886718105),(522,9335065931070697578586),(524,75264524628598618993475744),(525,76473229087284363452235929),(526,9187505488733100589209),(527,1139543208486166561),(531,132506252296334),(532,1117015867454570648),(533,67706967183888381087309848),(534,1761394),(538,963870386419859479),(547,30226576990133590396829762),(548,8412728729038447247554),(553,8412710713539151020189),(554,139104395944141),(558,75264044999739702894657693),(560,8412728725738234585245),(569,1085463728604979342),(570,986405979695833203),(574,139104396075125),(575,74962256122552785749344400),(576,12550840467),(577,8486344547104082747565),(578,8486515703133926670497),(585,194620672491619),(586,129208120270962),(587,74962403881174953736159346),(588,1859799),(589,15705333875),(590,1139547060938580083),(592,206716307021912),(593,846816880043695580120248672326),(594,126458870366255),(595,1135007169776197689),(596,626471715477224913887389417666),(598,9335079442423026974919),(602,1139543212648169648),(608,846816878936697266070224044054),(609,1058446529491361943),(610,100067303481398),(611,71032915207958055708082318),(612,626468390562272581384421376204),(615,1135043460975173737),(616,9187564044322805768351),(617,106115422724249),(618,16175079619),(622,5030634339535307484578848320274600),(624,12618117935304398225478),(625,284755528844462396551161184281),(626,1117020816129196200),(627,1117024664621220008),(629,1026942225639629000),(635,1085496717577994294),(636,128658296782878),(643,5132063716900431792546479594700957),(644,990879889623326867),(646,9335137998015148073135),(647,128654538637336),(648,126456051449903),(649,1135039063399170220),(656,1751961834812653614),(658,11437526291493953937430),(659,8855446083206707806350),(660,36574175444400737622622240),(661,1053944579668435079),(662,126456052432950),(669,12214255649),(670,56829040619362911808916063675453464631),(672,1117016414861107254),(676,16443531378),(677,846825948315481241548315213846),(678,864770299802165273),(679,15235440754),(680,1099002567986659442),(682,14698619093),(683,123709823385745),(684,112443752355270242096283730),(685,12550774830),(686,139104664330354),(687,139104664068210),(692,1139543212715163824),(693,1135043461982355571),(694,1085489020795371696),(695,2039922),(699,1139547061005746291),(700,8855256894083166822423),(701,1499250),(705,1117019165787865203),(712,129208119844999),(714,8670987648569288564911),(719,846798140586493244266087374903),(725,1751936541212688390),(726,1035945575596540038),(727,1769950939722170374),(728,13872496542762679066649),(729,139103322202307),(730,1058448728514674830),(731,26039058466),(732,132504104542368),(733,864793389143949343),(734,15089733922307694649350),(735,132506721984657),(736,3449143),(737,3514655),(738,3547423),(739,1860050425496748082),(740,119859854139423),(742,1022573837773095336522956595222),(744,3449113),(745,3514649),(746,3547417),(747,3383583),(750,2810177),(751,10671472673),(752,504460889471647778),(753,123709756276893),(754,14697603155),(755,3187043),(756,27112800290),(757,12550791341),(758,1751956333227466758),(759,1765467132109578246),(761,3350823),(762,3383599),(763,8486322025807343861928),(764,132506654679185),(765,34760233285634986286137366),(766,123708011618457),(767,3039543),(768,9335079445720152137881),(770,3547447),(771,12550561906),(772,80273610948675),(776,3547457),(777,3187015),(778,132498198241329),(779,67707963330591315329187984),(780,8412584594056007590023),(781,14942313105852063088706),(782,15052993570294320398402),(783,80273610948709),(786,139104932503645),(787,986393883255758912),(788,72846193360509894789701785),(790,284755528881373903497283764246),(791,3514711),(793,3383643),(794,34760011924706101771714630),(796,1932094823784398922),(797,1080994218401956027),(798,711649014735487006),(801,3514721),(802,1035908187906162790),(804,13873091020662002876472),(805,1080944184179867760),(808,3689646084755191750662),(809,1085496717980950733),(811,85771705991302),(812,1116972981198831736),(813,1053922586415644778),(814,76473192207308664719778000),(815,3416435),(819,15705358563),(821,36574286124867380446691360),(822,9150634513634136809631),(825,2040035),(826,100615112966208),(827,9150639008432972570679),(828,3383667),(831,711652313672458273),(832,130307833077937),(833,12618090910408166268950),(839,69823878784447326041809038),(842,72846082531392026856136735),(846,614090803631881119930512515220),(851,684627416971264024),(852,1008911879848075288),(858,12987016787981905428497),(861,45944568216195854193926161),(865,3914950763908924189811467533164577),(869,7896143322233626288267),(870,475423383278404302773246763041),(876,123708548259985),(883,8670996659618042036363),(887,132504104591520),(898,8412728725738234290321),(905,1139544860841894091),(906,8892357570357997478059),(908,819735405792378934),(910,837749804301860922),(912,864771402066083904),(914,623996742093032377856596467912),(916,129204025933963),(917,14315123807345938333762),(919,1008889889078911009),(921,1008886590141939808),(922,7158178972145177116786),(926,71032472414028946530689139),(928,139104395993293),(929,120410953302130),(930,4464634531228745654297),(931,16926990841650492131713038),(933,1103499570611110003),(934,15436898419),(935,139102986346610),(937,1058442131310518414),(938,14362820694),(939,1117027412326383731),(940,1139540463198052466),(941,990909026748571801),(942,118210050777247),(943,139103322153074),(944,6457112614357087371398),(945,27808651550416138681237526),(946,1139540462795399282),(947,72846340947973834647601346),(948,9335038907275722072179),(953,75264524628598618926366880),(957,1139543211574140983),(961,139104932954226),(967,9150593984536695742522),(971,837768498281513018),(975,120410080436338),(980,26297162157928486757777430),(983,131954280759343),(987,120960977100914),(991,9335079445720152088721),(997,1035948325181456589),(1004,76472970792323388859236466),(1005,1117027413601452147),(1010,8043744286519219970071),(1011,127005338452103),(1012,477896845173195353846318374943),(1013,1139540460647653546),(1014,871584749544235018415329902624),(1017,1139547061341233267),(1018,9335169526507382431777),(1019,1135030265761964121),(1022,873801144329429126),(1026,139104932823154),(1034,1058472919582457970),(1040,129758144094347),(1042,1116978479696126039),(1043,131951999467550),(1044,131956630470770),(1046,129207314342035),(1048,1035930730847658123),(1051,1139543209829310579),(1055,626472622171607639805522198643),(1058,76473708689116182483411059),(1061,873801143792222322),(1062,1026923531123097714),(1064,1026942225639678146),(1065,12550840434),(1066,16108011694),(1067,1035947773545725983),(1068,9150621011627119288416),(1069,9150621011629736509529),(1070,8670983144969459712030),(1071,9150666047626010296409),(1072,1116994970223075359),(1073,1117012566838853752),(1074,129206374768782),(1075,129206375014545),(1076,8043645194136902647841),(1077,19647110820264355939139598),(1078,3449209),(1079,128658297061440),(1081,1017928977057464434),(1082,36574175471427282584936465),(1083,626464155263030187089012916256),(1084,12654903332112488210463),(1085,1292586425543950368),(1086,4464580488031405129753),(1087,10671538315),(1088,8855473062466563088465),(1089,8855148803293056737310),(1090,134704940097693),(1091,105563720744993),(1092,129207313866835),(1093,76473708761179824573751496),(1094,15839617219),(1095,8892380109248801398926),(1096,873801143792361606),(1097,14765744267),(1098,13959225359),(1099,5050916747929848845424482691121346),(1100,1008893184392781883),(1101,986405979695497331),(1102,87971601784967),(1103,12987016787981636935697),(1104,16108011627),(1105,9187505493130476003485),(1106,8892344067806392090784),(1107,626470506330017337229587062898),(1108,123708346867854),(1109,7896026214897808507019),(1110,11437526296992653131814),(1111,12618117929805699014681),(1112,10551974489564368805902),(1113,139102516387954),(1114,995401077208334400),(1115,1139543212648366288),(1116,8412728727937257570461),(1117,1139543212648317130),(1118,12987052816778589241376),(1119,1013424278857834649),(1120,132506252411040),(1121,118208238706841),(1122,1139544862318362829),(1123,11745362079),(1124,9335137998015013806255),(1125,75264044999732556740444320),(1126,117269494288329120636485649),(1127,2892097),(1128,75264044999732556069077149),(1129,1085473625417785504),(1130,1085491219751575712),(1131,29319845736440270149992480),(1132,1139534411521564820),(1133,138548264124550),(1134,8412728729038447321282),(1135,9335079445721628819616),(1136,127008023118026),(1137,123709823754400),(1138,9335079445720152146073),(1139,9335079445721964413122),(1140,15101288653),(1141,16980336845),(1142,2072805),(1143,8264857497636577525856),(1144,1026944424327389378),(1145,8670956108524597166144),(1146,3383607),(1147,240186664156269352916145717279),(1148,1445686270402805782),(1149,131956831944768),(1150,8671005642625087955083),(1151,3449175),(1152,26297162157928485549760526),(1153,123705729720462),(1154,3383639),(1155,3088727),(1156,16926990841650492131688462),(1157,106114617548960),(1158,11745353751),(1160,9150593984536427307062),(1161,284755528844462396549617623062),(1162,10738720907),(1163,96768768688287),(1164,9334921798841869369497),(1165,16913399855),(1166,197919140020271),(1167,8412728728487013654681),(1168,96218006151307),(1169,87971601784979),(1170,15237528551280588808214),(1171,96217938968715),(1172,111063963394187),(1173,11745353878),(1174,132504104665263),(1175,1040431580085157911),(1176,8302030243596516327454),(1177,614088989948012807706455048344),(1178,138553566306416),(1179,132504104575136),(1180,1085491220019675281),(1181,9187505493132019638466),(1182,1035945575462789254),(1183,68917073707744515891708064),(1184,16108011715),(1185,131957100101662),(1186,9335137989766931824821),(1187,9150593986729276547159),(1188,8486484121853924925523),(1189,12550791307),(1190,1080992568059584543),(1191,36574286205931623916429337),(1192,131957100298294),(1193,9150670557827942449320),(1194,16108044391),(1195,869290946692645017),(1196,132505715417264),(1197,16108044462),(1198,1013397337870090382),(1199,128657893621807),(1200,128657894260832),(1201,1085494518286459016),(1202,1080987070167130256),(1203,127007552815239),(1204,15772114990),(1205,11806208971939372072977),(1206,14698496083),(1207,87421711753366),(1208,118208171581593),(1209,12550856851),(1210,118761685803158),(1211,8412701704137718521999),(1212,118211057139847),(1213,1794243),(1214,10537304097),(1215,127007150432391),(1216,1135037413930401964),(1217,1008889885924794401),(1218,12550873269),(1219,106113543676054),(1220,554662123266328911722218397792),(1221,87971601719435),(1222,1026942225639669902),(1223,13872496542212319518776),(1224,76472970819351034809827488),(1225,36573585072016539659739153),(1226,7651115062),(1227,106113543676046),(1228,100615918420001),(1229,9150598470542459920441),(1230,8633913992245169733770),(1231,12550594707),(1232,8486322025257252348046),(1233,1116976274834137143),(1234,123709756268701),(1235,70126220951338424229871793),(1236,1085492868750647490),(1237,14161502355),(1238,121510733201462),(1239,87971601760391),(1240,129207314727054),(1241,8412728729037708722318),(1242,792356587177400500631468638240),(1243,1139543212648317098),(1244,12953518113),(1245,111062486999175),(1246,93696068076206599713513494),(1247,16980426947),(1248,1139544862318485724),(1249,7084369466306188484638),(1250,13651108582383788974135),(1251,10671538311),(1252,123707340349593),(1253,9335137998015148204232),(1254,5132063720829625326867595944067266),(1255,76472970792326687528386754),(1256,75264044999738604926877890),(1257,1693488158186602552),(1258,139102919475357),(1259,68916704763853643288092819),(1260,8412728727937257562269),(1261,131956831862838),(1262,123707273224246),(1263,96218677321870),(1264,1053962173532438726),(1265,11208482951),(1266,139102986608851),(1268,60149335686491133622616095),(1269,8486322015906839584791),(1270,1135039612953632910),(1272,1085497268072218825),(1273,8892398125847408066731),(1275,68917073739267513857351833),(1276,132506252443864),(1277,87420973473838),(1278,132506990280849),(1279,15772377298),(1281,1396207697464320022),(1282,1116998272919207993),(1284,1013415480080457792),(1285,13872496542762007986201),(1286,10551830369978246414353),(1287,114362766712991),(1288,132505581207753),(1290,114362498277535),(1291,1139532216458084546),(1292,74962293209726508034818248),(1293,8412728726839155589314),(1294,87421711753363),(1295,9187505493132019597506),(1296,1026942225236975816),(1300,111063963394207),(1301,132506252296390),(1302,100616052662419),(1303,9150454355355659141272),(1304,8892357587952331268290),(1305,118208238706823),(1306,188030850195478),(1307,123709823721632),(1308,139104060383445),(1309,15237960912789815353375),(1310,114362498146449),(1311,12987016787981636993041),(1312,15772115083),(1313,123705729687699),(1314,129207314809030),(1316,6715263390866586460175),(1318,9298244509318241820880),(1319,537320986753730234229943689230),(1320,1013430876196315281),(1321,9335137998015349399721),(1323,1544788004408262688),(1324,29319698144468883111936022),(1325,1139543212648308893),(1326,8412728726838417309849),(1328,7626978365443625745080110658355225),(1329,9150670557827942711496),(1331,8597119583838906024081),(1333,139103993348301),(1334,10738720913),(1336,1544765462205054998),(1337,9298244509318241714379),(1338,1544752266454679566),(1339,26599578134303431016497166),(1340,37887480772766443279360020708420886664),(1341,1139543211977171160),(1342,9335079445720152416409),(1343,10671538209),(1344,1013430326641533073),(1347,132501285773447),(1348,15772377181),(1349,134703127896224),(1350,130307229155533),(1351,35365286531782856464203842),(1352,66196141545404274179309590),(1353,15906595021),(1354,1139543211976966304),(1355,139104060121269),(1356,72543814259587258091036815),(1358,1058472370632261837),(1359,76473450479740095162761392),(1360,1139543211507392713),(1361,1008927827197239452),(1362,129206576586950),(1363,11437373169657520209951),(1365,123709354016928),(1366,75264524660125465249947842),(1368,129207717552333),(1369,123708816728209),(1370,8634112172069787893931),(1371,596758433233301074223644999712),(1372,8117288049746241470598),(1373,623997044324487280414646960322),(1375,14765744211),(1376,8412728728487013384345),(1377,12953321529),(1378,1026919682631073948),(1379,579425459774628592790428778690),(1380,128658498601161),(1381,15772385499),(1382,76473450479740094625972418),(1383,9298240006267967611082),(1384,9298240006267967594700),(1385,12618009843415447429145),(1386,16107888814),(1387,121509995192518),(1388,1139534415279677597),(1389,74960116147105199498666038),(1392,12655605966224877092920),(1395,10551929453568162258958),(1397,16980475997),(1398,139104396075228),(1399,16107552924),(1400,9335079443521531822237),(1401,626470506366937860168909824145),(1402,139104597270685),(1404,14942272563556993196038),(1405,132504104468625),(1406,1053962172860842122),(1407,106114684543133),(1408,132506990485703),(1411,8412728729037172129949),(1413,139104597450987),(1414,9150296712868308394014),(1416,139102919065757),(1418,72846414644862741695029414),(1419,106114617442449),(1420,1819510327638024198),(1422,1139543212648243401),(1423,76473450479740094760231106),(1424,106394769969700992501547040),(1425,15772115117),(1426,72846193360509896198996128),(1427,9298244509318174605513),(1428,9335137998014946812064),(1429,15772115119),(1431,132506923581645),(1433,132506922918027),(1434,123709823656081),(1436,3579060207452397232153),(1437,7084346957107501006992),(1438,68917073626661577972457617),(1439,626470506330048875623198916802),(1440,14765236257),(1441,128653061840920),(1442,139104396075101),(1443,981904030141407378),(1444,8486322025257252274310),(1445,1026941125591122120),(1446,1121528813467656352),(1448,9150449853955188408377),(1449,10671595665),(1450,981884778284761119),(1451,1135039063265132763),(1453,1035947225669828810),(1454,8670996655769617268930),(1455,981886985562406943),(1456,103375185313602399407587400),(1457,1008911880251703329),(1459,86321931649169),(1460,9335174030106943537182),(1462,14429708423),(1463,896312544523829383),(1464,106114214731921),(1466,120410080764051),(1468,1026941125121343645),(1469,106115221364881),(1471,127007553306825),(1472,106115020095641),(1473,1008911880251736097),(1474,106114483224721),(1475,990891434562527379),(1476,299615645461891771489036132384),(1477,109413622153383),(1479,1008911880251637793),(1480,1020135437826175646525613670425),(1481,9335092958169979846855),(1482,132504708784326),(1483,106665178562719),(1484,8634058120078233428106),(1485,1139533865859899488),(1486,123160135164000),(1487,936844940431966343),(1488,19647073926779507122053142),(1489,67707778714526292569571424),(1490,873796744135131270),(1491,1026941125121294478),(1492,16107405415),(1493,118208238706835),(1494,7158124910807975280774),(1495,13087662239),(1497,64986588919345491624583307),(1498,968388281309192331),(1499,968361341193633816),(1500,129207784661162),(1501,279794095952418218034696757270),(1502,132506722246832),(1503,11437499272096421175334),(1505,16108044444),(1506,139103657795805),(1507,824246153117778006),(1509,120410819158218),(1511,963870386017198219),(1512,1008912430208901216),(1513,8486511180284925698087),(1514,132504641192071),(1517,16980336853),(1518,72846267097936696846835846),(1519,8412728726287990128797),(1520,127007552954503),(1522,1049465171377447046),(1523,1035947225669755014),(1524,136905372827849),(1525,9298240006267967209642),(1526,12617969311018801094687),(1527,106115020071065),(1528,9150553421901131235448),(1529,67707520608741791562473503),(1530,26296202859679909463449614),(1531,1139543212648333488),(1532,1058471271456063630),(1533,788217906391621767),(1534,8412526042313250930856),(1535,873801141846098054),(1536,8855301930079440609313),(1537,12550774923),(1538,810742502202261534),(1541,869294245697290393),(1542,864790096045736000),(1543,58034896418080613427060769),(1545,76473450448213247899746464),(1548,995415378779332754),(1549,9335169526511208620205),(1550,1116978479696191577),(1552,96217938993287),(1553,869294794446463030),(1554,1026926829993549984),(1555,126453501255696),(1556,101716973584541),(1557,96218006151313),(1558,1135012669817626657),(1559,869290946826862735),(1560,138551418429599),(1562,99516541018265),(1563,1058470170803527855),(1564,1135028616763613340),(1565,9187564039375808626784),(1567,9298280541963685331113),(1568,623994626140594960057253593254),(1570,8412728724089973784721),(1571,96768768532615),(1572,8892141388779454971934),(1574,1085496717980590253),(1575,1013431425616298014),(1576,8633913992795529773222),(1577,1053944579802652841),(1578,8892141388778314014750),(1580,9298244509318174744777),(1583,126455515430942),(1586,72846193360509896266252482),(1587,120410483187851),(1588,131951998918686),(1590,129207314808974),(1591,123708615549073),(1592,9150422813659485626426),(1593,9150404799260976144438),(1594,1117024664621293736),(1596,1117015863091470423),(1597,1117015867252736089),(1598,12987016787981636984849),(1599,1013416029836263454),(1600,8634085150470546735193),(1602,106115221545133),(1604,941344690761965702),(1605,1085491218744606873),(1606,8892199937224012447774),(1607,127004197142558),(1608,128104850071694),(1609,128106460790951),(1610,1053962173062168714),(1611,123708011577503),(1613,68917073721255315042222240),(1614,65288783476248604570755208),(1616,990891434562527385),(1619,711654513233231905),(1621,8744810635517526139046),(1622,130305752514731),(1623,623996742093032377854448730280),(1624,76473708761182573151494313),(1625,72846193360509896199078082),(1626,100617059295379),(1627,136354877866031),(1628,76473450479738993033724076),(1629,106115221414045),(1630,132504641331335),(1631,58639654547857848767987850),(1632,72544220155519118771216528),(1633,12654984380961251581974),(1635,96217066496030),(1636,139104597319837),(1637,114360954577031),(1638,36574249186331140179812377),(1639,1116991675178483832),(1640,1058472370631721099),(1641,1026941124583997579),(1642,846818694760842776950768074774),(1645,131956831895610),(1648,68917073748281861346967709),(1649,124806650757288),(1650,118210453299353),(1651,1026919682631073959),(1652,9150548930945954291766),(1653,1085496715295563834),(1654,1085463728873529489),(1657,103367622207080622914215958),(1659,128653464035358),(1660,8671005662968670716104),(1661,11437499272096421175318),(1662,824246153117777944),(1663,810742502202212376),(1664,1053941280395296874),(1665,1026919682631098536),(1666,1008905284121591904),(1667,15705358383),(1668,119857371906107),(1669,70729023428980979902242951),(1671,8043438017558255984671),(1672,1139534415615557826),(1673,1008893188151312417),(1675,1035926881885814886),(1676,1597596),(1677,139103322218696),(1678,9150620988537844391975),(1679,9150670557278186627245),(1680,7416487435122425118868),(1681,138549270880401),(1682,11437373169657520111647),(1683,284752808613717738307371589654),(1684,7932973744041330139274),(1685,131956428595296),(1686,131957100642400),(1687,1008926175781453855),(1688,2398328957001978265617),(1689,70730646931614499184394399),(1690,65289705903524282327285908),(1691,284752808613717738307371589657),(1692,16108044518),(1693,1053969871657287846),(1694,96768768680071),(1695,1324114368627269655),(1696,1116992773615525945),(1697,127007552839815),(1698,16913350703),(1699,96768768655495),(1701,123709890977948),(1702,100617126535303),(1703,129207314808967),(1704,76473745654670720771915970),(1705,1085496717913841799),(1706,188022327369750),(1707,131957100331066),(1709,8412728714190879137937),(1711,1085491219751231641),(1712,1035951624051933389),(1714,67707963186474477717422113),(1715,96768164479022),(1716,990898033041604765),(1717,128655074705455),(1719,864778000343892001),(1720,96218677297287),(1721,8412728726838752854169),(1723,128102769434758),(1724,9335137998015349260457),(1725,87971467567251),(1726,118210385412143),(1727,8597218666330316988586),(1729,8412728728488490205378),(1731,1080987616432873584),(1732,16107405359),(1733,76473450448206100000424093),(1735,1765467133854670854),(1737,1139541010738053167),(1738,1139541008456212510),(1739,596758430909011320936241496096),(1742,42041866001037801908814890898667618460),(1743,1053968766440915078),(1744,10537304157),(1745,1008893188419813409),(1746,138553096355871),(1747,3689740664197066539031),(1748,119859250954271),(1749,138553095315487),(1750,596758430023418982762189094944),(1751,102265051111455),(1752,86869069840414),(1753,1523770),(1754,1396218692513349654),(1755,8043618165941666365471),(1756,5132014189020592667226374608658569),(1757,1117012566838542367),(1758,16107659376),(1760,126454440779806),(1761,132504439890062),(1762,824242854582894622),(1763,113643491624268673533354039),(1764,8154420235271450837128),(1765,1080962878159519856),(1766,111829881506892948957519927),(1767,129205704016046),(1768,1026919682966642856),(1769,131956428505135),(1770,126458870456416),(1771,128658297323616),(1772,1053948423730757738),(1773,16107405419),(1775,7969808679346279465096),(1776,106114684493969),(1777,869297543963713689),(1779,711654512695975969),(1780,1080990364205138054),(1781,1932097572630560800),(1782,132506990518448),(1783,138553096355998),(1784,1053962172861079694),(1785,837753099681783832),(1787,981883686357368922),(1790,1080966172667240479),(1792,1080983764853022751),(1793,1080983769819512863),(1794,9150422813660022513722),(1795,981890284365807647),(1797,810742502202146832),(1798,702645114417979425),(1799,8633940996796946661425),(1800,10551749296938616537105),(1801,1135024764042879065),(1802,869293696008462448),(1804,1139543212715286722),(1805,8634085138376321482785),(1806,8486511163792654278743),(1807,1134990678645547041),(1808,98967590600860),(1809,810735904394248338),(1810,72846193360509345033617561),(1811,869295894763380881),(1812,136355549855864),(1813,16913399911),(1814,132504104444049),(1815,16913317935),(1817,990911777272397855),(1818,1053944574500364319),(1819,131956832206944),(1820,1085481873164558512),(1821,16913236116),(1822,16108044335),(1823,15704973359),(1824,16108011567),(1825,990898031430893713),(1826,1058470170803527819),(1827,1035947767908229151),(1829,1540347076943732806),(1831,8855401009271242760281),(1832,13288718417),(1834,87421711687819),(1836,5866767257255587995782),(1837,15436316719),(1838,9335137989217176010933),(1839,6862873421734660751393),(1841,788217355763269766),(1843,74961702814824861019668632),(1844,100616052662407),(1845,8043492068451037167649),(1846,5608458770086332391440),(1849,8634040080387332194393),(1850,1085494517279613087),(1852,16913400038),(1855,16913350886),(1857,136355147202680),(1858,1008893188419747873),(1859,1058472370631991435),(1860,16913400042),(1861,128658297012282),(1862,15705358492),(1863,128658297274458),(1864,8633724803119682150415),(1865,64985629549024475609833505),(1866,8707921663066107158703),(1867,824239005419749496),(1868,8486367051903113371681),(1869,139103322202314),(1870,8670996659618042036398),(1871,1704131),(1872,1008911879848984609),(1874,64986551913254707258335368),(1875,8670987648568281907338),(1876,138553565913247),(1877,1080952431926517872),(1878,1139542661952921712),(1879,1139542662892445808),(1880,1020135437826175645975857856537),(1881,58034269170230913495998497),(1882,15705358510),(1884,968380033428332691),(1885,16913318062),(1886,626470506145563418837789630658),(1887,74962293200719308108988614),(1888,702645114417717281),(1889,1013431426891710658),(1890,869290946692620441),(1891,5679292590952196048860084468629521),(1892,1139543212648169641),(1895,71032730740515120327417994),(1896,1058472920723079303),(1897,1139534415279964320),(1898,1135025314268897418),(1899,8633760840166997958711),(1900,72846414644858892733243558),(1901,5030634339232965133009376467329192),(1902,8043645194133748531233),(1903,93469629595694),(1904,8634085111984552419361),(1905,71637525826843542858285222),(1906,878307482668359705),(1907,8265123235304366096417),(1908,1013428676904624273),(1910,129207314751630),(1911,65289927079803932852248712),(1912,1139543212648112304),(1913,864776900563828769),(1914,76473708761182573486997698),(1915,67706967129849591994974241),(1916,8265010635967833505825),(1917,106114617417873),(1919,96723215973969593341706272),(1920,8892339555958011396129),(1921,1139532215182966941),(1922,864778000343957537),(1925,64986847074673984699244608),(1926,1013428127618302105),(1927,873804443132616861),(1928,9150666052577034363022),(1930,1013416581336916125),(1931,7158178969948368552070),(1933,4888640139939974774716667128201392),(1934,96768432914478),(1935,132504104607790),(1936,1135033562148757543),(1937,1026926830463213725),(1938,1085494517749522601),(1939,75264044855604722401665196),(1942,1058466323385147527),(1947,963857191877664907),(1951,10671448097),(1956,1589833896957722674),(1957,129205905252491),(1959,72543814259587258091184289),(1960,7932964730244871307328),(1961,1400667868462891030),(1962,96768433053742),(1963,9335137963375833579550),(1964,132503030800430),(1965,581900130853547714323231867041),(1966,1116998822540869784),(1969,7674714826158548066440),(1970,7084369463005371957271),(1971,9150404799263056519191),(1972,15839289450),(1973,93469159071790),(1974,75264524628591471094153392),(1975,8892357563211104788655),(1976,8855446079355061403737),(1979,12618009843414642122777),(1980,75264044855605821913292942),(1981,1597582),(1982,1008912430208385054),(1983,12987052816778924843040),(1985,1139539363418038378),(1986,102815008710798),(1987,132504104591417),(1988,1135030264284848159),(1989,139104932995288),(1990,139103322202322),(1991,626464155262989654142744985622),(1992,36574286124867380379582496),(1995,869290946961055897),(1996,1008927275696242721),(1997,9150449851754554531870),(1998,9150666030035837517881),(1999,4624921765511848427887129443590280),(2000,12953452577),(2002,106114617385105),(2003,16376365212),(2004,67706967156870089911959585),(2005,8265010639266368323617),(2006,1026941124986773643),(2007,132506252042379),(2008,9335137998015349252265),(2009,9150296712869919252510),(2010,1008911880117485601),(2011,2028471241696026172677569518837766),(2012,97318255845422),(2015,126456722620463),(2016,9597673518),(2017,8855301933380123099169),(2018,1425515),(2019,9335137998015416795336),(2020,8486466155290681467022),(2021,12282224775),(2024,131954281111616),(2025,128658296733720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa461498d3f0521 0x2a5440788c71d31 0x166e16987cf028e 0x16922d0c50b1bd9) (w 0x16847b685610ada 0x15867c5881d0f9e 0x183c321862508ed 0x166c7c583fd05aa)) (q (w 0x8f41218d17045e 0x3f140c487b10ac2 0x2bc4370459b9066 0x15d43be45a98b52) (w 0x34e40c487b10542 0x203c1588a1e8c4b 0x1f3c40e86250b36 0x90c68b85631f16))) (q (q (w 0x3f1469c8561047a 0x142c2d442b19066 0xac435e8425083a 0x90c11e8d170ac6) (w 0x1f3c40e8f8b0ac2 0xac64198fc51a72 0x1f1a212cfab171d 0x158600580111d66)) (q (w 0x35ea2b1c0151f3d 0x2522cdcb63028e 0xae4009424f849e 0x45e00a81170566) (w 0x166c57d8d7b1a25 0x11c7b1459b828e 0x16a612b83970612 0x1896072801f1b5d)))) (q (q (q (w 0x1b6c31280b9022d 0x114600a85a908a2 0x95c285835d0a6d 0x1b7c2288da286bb) (w 0x1fd40a38e8506ba 0x2e0c15482850312 0x11462cd86c90b36 0x166e15982b9001d)) (q (w 0xcc045462585be 0x2c02185a91b92 0x1fd46d186250cae 0x62412b835d050a) (w 0x2e0c74286df0552 0x36da045c451028e 0xd7612b82df0c32 0x16a63998151002d))) (q (q (w 0x16a430c88d30011 0x51c1ae812b017e 0x22c6f1845908a2 0xaa414281890fea) (w 0xd742cd82d886bb 0xa140c487f5028e 0x2fca1aecf010552 0x166e5c78b63008e)) (q (w 0x2a840908d93152d 0x9541338c0d017e 0x11640a9859b0492 0x2e3c5b18047049e) (w 0x34122cdc1470116 0x93c5f98255186a 0x166c0a38b63008e 0x15841848b8f072e))))) (q (q (q (q (w 0x22c232846708a2 0x9247e2424f86ba 0x256458e8709171e 0x119437d84670612) (w 0x2a5a12ac24f0116 0x31541338c9d1b2a 0x11c12a80950492 0x51c5c78b63072e)) (q (w 0x119c12786fb0612 0x323212ac08b08ca 0x186431e435d97de 0x1fd41ae862505be) (w 0xaa40c48f01050a 0x11440a3824f04aa 0x3012045c8ed0116 0x242c77c824f92ae))) (q (q (w 0x1bc458b8425028e 0x1c2c28c8255828e 0x7c6d4435d8116 0x368c22681371e0a) (w 0x311464d4397826e 0x117c36f83970dae 0x51c6538da308b6 0x5346e94397826e)) (q (w 0x2d8c77c82670116 0x114609b839708c6 0x114435b842b1be5 0xe5c2318b6308b2) (w 0x231c1334397826e 0x1b0422fc51908a3 0xa1c585850e8b37 0x166c49b824719fe)))) (q (q (q (w 0x1aa465d82db03be 0x1a62287c1470d4a 0x2c2c7e2896102ae 0x28bc57d8247050e) (w 0x22c0c48cbb15fe 0x118c28782a9028e 0xa7c538459b872e 0x3dc465d82630d06)) (q (w 0x7c385879d1006 0x1a0c44f86908c33 0x1896317864319aa 0x3412378ce5f0f25) (w 0x18942018c7b056a 0xa7c3788cfb0c06 0x2c5c16d82d903be 0x186428c82671216))) (q (q (w 0xa14069801f028e 0x166c15ac0650552 0xe5c23184590a1e 0x1eb45a9872e8b37) (w 0x2d4c2a646f196c6 0x2d8c1cb850f0de2 0x1532287c4630b36 0x2d8c35487ad1e16)) (q (w 0x15362878463028e 0x3ae465d8c291c45 0xe5c1ae850f028e 0x3cc5d1439788c6) (w 0x1f1c406840a8b37 0x1aa42a6872f02b2 0x119c287839716c6 0x1b4c1cbc46308ca)))))) (q (q (q (q (q (w 0xce4036808c8817 0x3ed47828147091a 0x1b5c36f8c451d82 0x1b7c4738ec11f6a) (w 0x1b5c7da845b0816 0x15f45e24339872e 0x33cc2b886e88817 0x2b0c67d86030c5e)) (q (w 0x7c06986d1178a 0xa140a3840b00ca 0x113436d83390552 0x102e1cb86a3072e) (w 0x2bec22dcb1715dd 0xce619c8397028e 0x1b72232c1471755 0xe5c20583391c1a))) (q (q (w 0xe5e4dc80608673 0xb1c485849d12b5 0xae415e82b31c42 0x1841548285072e) (w 0x237a142c339028e 0xaf668d842105f2 0xce40a38e210356 0x6c447241ab850a)) (q (w 0xa140d58d1b05f2 0xaf20d5c1470672 0xce40a381ab035e 0x1b6468d41ab850a) (w 0x116a0d7c1ab0672 0x6bc5c1808b028e 0x277436741ab8356 0x1dc60787328363)))) (q (q (q (w 0x34c67d407180e2 0x2efc2ff8dcc80ef 0xaf60a38c34850b 0x236a163c0bf16cd) (w 0x1a4a19cc2ed1176 0x17744b543979cda 0x190c23b853c8817 0xe9c569445b8c5e)) (q (w 0xb341118f8488cf 0x143e0e6894b0ec2 0x132c29881e318e9 0x51229ecbe10632) (w 0x8ac29e8f7b1122 0x143c595849b00fa 0x9a287c2670ae2 0x1004294453d8a56))) (q (q (w 0x16cc3df454d8546 0x20c65345dd8626 0x27ea041c3131ade 0x226c1ac45ff8a3e) (w 0x6842ff8d170afa 0xcc03981a3034a 0x17fe21980ad05de 0x317a36cceb30e65)) (q (w 0x3eca36fc0ad198e 0xefa378cdc50aea 0x13e2155c2750556 0x1b7e36f8dc519a2) (w 0x154c51089c10e21 0x282c27c8bd506e6 0x241428b86690e16 0xcc1f3870f161a))))) (q (q (q (q (w 0x1a9437885750076 0x32436f8f3701f6 0xaa437b80ad0746 0x1b7e18986fd0e0e) (w 0x1b7a378c5a50e21 0x241c2c746df8afe 0x160436f470d87ce 0x341c1a786448dbf)) (q (w 0x12345b147278a3e 0x1ce628c879c8e5f 0xcc4d8852b1d69 0xfdc05680fb011e) (w 0x1d865dc8d9e81f7 0x3ec076819d0332 0x15ea07dc0ad05de 0x3ec05687f5877e))) (q (q (w 0x1b7a07dc57f07ee 0xee41e98c191c66 0x2b41fb80fb0556 0xebc0e0895a901b) (w 0x20341a6892905de 0xeea40ec31301f6 0x20341a6881d1796 0x20761fb80ad01f6)) (q (w 0x1441c4889b1051 0x20744d88a450dce 0x20341a682ab1252 0xc4c05683f701f6) (w 0xfac02b8a7480a3 0xc2c1d182ef174e 0x3ee1898755069a 0xca41978063171d)))) (q (q (q (w 0x51c4cc8fad089e 0x10ec18982a901f6 0x3f1474840fb869a 0xaac07d432984ce) (w 0xfd405686df0192 0x5fc24740fb80a2 0x54c3da417f871e 0xbfc2bf893c865f)) (q (w 0x2b401d80fb0772 0x1fd207dc05107ea 0x123e056805107ea 0x1d8236fcfc50cb5) (w 0x6640ce848f0afe 0xbbc028803b01f6 0x5d47d34051815a 0x35cc47883d10912))) (q (q (w 0x3f4177825f11ba 0xc4c02880ad0206 0x1c24708869881f7 0xebc4d48d38891f) (w 0x1b9e3fb884e875f 0x26c412f82ef075d 0x2b408180330076 0x38ea1d7c31300a2)) (q (w 0xebc1dd83d317b6 0xcc01d83730866 0xebe02880ad0206 0x10043b0ca5707cd) (w 0x203642088110fef 0x1a7240ec1730261 0xccc1c885a51a46 0xe844478fc49053))))))) (q (q (q (q (q (q (w 0xdd4035880d1052 0x3592406c3330ae2 0x20340a3869d0722 0xeec3a583cd07a6) (w 0x34ec2b883590666 0xdcc1ab8433075e 0x3f41d180c904be 0xcc01d89b10072)) (q (w 0x3ec02880ad0206 0xd5e1e7812c81f7 0x1ffa1d7c3130789 0x49c1e2c8030a2e) (w 0xe7c406ccdb0d3b 0xd4c1ac86f110aa 0xcc60c83d106e6 0xefc00283b90606))) (q (q (w 0x2b4081803b01f6 0x15bc50c46f180a2 0xd64019836d195a 0x218a1b6c3130076) (w 0xdd42b788190fee 0x35c41238b8f06da 0xe7c01c80c9188e 0xbfc03583a31d76)) (q (w 0x1bc44e08b4713f2 0xd6460c83b907a2 0x2b408180fb077e 0xd4c1b9436d80a2) (w 0xdb4019803b000a 0xee418180510206 0xf9a019c0ad01f6 0x27941dc436d90f2)))) (q (q (q (w 0xe7e05680fb1832 0xa7c37581710241 0x133c42786e70e1a 0x15bc424806b0192) (w 0xb41d18359073e 0x2a1c1dc83d3077e 0xcc5a38c1902fe 0x2b408180fd01f6)) (q (w 0x18f2016c3f700a2 0x53435640338b52 0x53435b40518dea 0x49c74740fb8dfe) (w 0xc4c4d4825e81fb 0x12240b18fa68207 0xf3c01683cd07a2 0x48618982ef11e2))) (q (q (w 0x12342458449168d 0xbbc07f8169117e 0xdc20b8c313015a 0xfbc1fa848d0276) (w 0x5c20bfc121005a 0x484016817f04be 0x58c6a58c188243 0x3e4056848d090e)) (q (w 0x15ea0b8c02d0242 0x2b40b883cd0776 0x5c6016812101f2 0x5fe1df875f0dd5) (w 0x58c0bf8bdb0dd5 0x5fe1e783cd0912 0x2b43aa82ab178d 0x23c21cfc02d01f2))))) (q (q (q (q (w 0x5fe18982ef02fe 0x8ac0f781cb0401 0x3e40bf81708397 0x48601680ad0242) (w 0x5c603e81cb122d 0xc4c1778cd30771 0xc0c7a786ca82ff 0x5040b8817f05fe)) (q (w 0x1f45d684c30556 0x3d409080ad05de 0xefa0e5c02d01f2 0x3e40f7c57b1126) (w 0xbbc1c283cf015a 0x5fa224c313005a 0x484056844912ca 0x192a0bfc02d01f2))) (q (q (w 0xb407a80ad0a32 0x5fa224c1cb04ce 0x5fe016844900e6 0x256a267cc670fe9) (w 0x5fc0e5802d059e 0xa9c74b417f8892 0x99c2bf87268397 0x2b401680f51cc6)) (q (w 0x5c20583e48893 0xdbc1b5806d0616 0x99c1d180c90892 0x5641cf84031cc6) (w 0x3d467e86750396 0x25aa205c0ad005a 0x11ec00b86470c22 0x72c20583750722)))) (q (q (q (w 0x19d4133840302b2 0x3d40568e6319fa 0x72e0bf839f005a 0x30640a083d30c2d) (w 0x102e0398c670772 0x102c4d483cf03dd 0xc4c15482ef0102 0x3a841cb87608103)) (q (w 0x133c1d183750722 0xaa409080ad0192 0x5fc1cf80f901d2 0x2020f7c02d0396) (w 0x72c0bf80e90242 0x7bc056802d01f2 0x72e1a687f48103 0x99c11784c302e1))) (q (q (w 0x18c4308896b05aa 0x31e440b83e5054e 0x16b41c886930ae2 0xe7c1d180c906de) (w 0xaa43d688ef02fe 0x1ccc15580e90d72 0x3e409080f50102 0x25820b8c0ad005a)) (q (w 0xd3c1dc82ff0d96 0x1ccc07c8363069a 0xb407a80ad0102 0xe4475041ef8242) (w 0xc2c0f7836f02e2 0x23bc0bf80e90552 0xb405680f50102 0x72c1b940e98242)))))) (q (q (q (q (q (w 0x204477873301d2 0xb405680f501f2 0x67c05140818242 0x41c14983cb0136) (w 0x1d1431885d50c0a 0x32463c881707ce 0xa8440587310746 0x28e3bb86b90f5a)) (q (w 0x3062074c713077d 0x1d2c07440f58866 0x3d40908819100a 0x2041f080a3015a) (w 0x15f46eb40a38242 0x28c035859b069e 0x28e0408121005a 0xf9c074c37514ad))) (q (q (w 0x3fc63d817184be 0x2b41d180c900d6 0x30720bfc0810242 0x67e31f847b0266) (w 0xa5439381b51dbd 0xd4c029819f11ea 0xd941e983cf0756 0xbbc1ba89a90706)) (q (w 0x1c9c133419f8626 0x15f40cf8a150397 0xfd407b80ad0192 0x72a0cfc02d02fe) (w 0x38ea0f7ca150afa 0x7bc4d483d3079e 0x3dc1f783f51f16 0x67c01680ad05de)))) (q (q (q (w 0xdda0f7c3130146 0x341c13388c70266 0x1e408183d30ae2 0x7bc07f80f50072) (w 0xb405682ef033e 0x67e05180810242 0x2b6c0f7cf8b0f0d 0x3daa155c64308f6)) (q (w 0xaac30782d512d6 0xdc41ba83910d0a 0xfd438c807300a6 0xb405680f707de) (w 0x100c0b842ab8102 0x1aac155806b01fe 0x2b41d180c9033e 0xa2a0b8c0a30102))) (q (q (w 0xf442b8859d0a62 0xe4081825f079a 0x20405682ef01fe 0x5c414f8a0507ee) (w 0x3a412f41718102 0x1ac07f840315a6 0x5c4357876d07ee 0x28c04080ad0746)) (q (w 0xefc2b7817e81d3 0x3a41a580a3015a 0x6744db88da82e3 0xd3c0b880f70332) (w 0xb405682ef01d2 0x99c0dc8bba81d3 0x2edc73187190c8a 0x3243258f510afa))))) (q (q (q (q (w 0xb407b8081015a 0x67e2be8d3882e3 0x5c60748171069e 0x5c4051857102fd) (w 0xee2074c0e91a72 0xf9a145c303068a 0x2c8431f89051c26 0xefc1ba817f100a)) (q (w 0xec074834b06e2 0x1ac07f80f500f2 0xe8c06480a302e2 0x28e040802d015a) (w 0x205c42c82a50e19 0x31ec3bb86b91026 0xe8c064856f02fe 0x3a6040806b0242))) (q (q (w 0x27042b7817f1031 0xee41ac83d101d2 0x3d4090834b077e 0x5fc4b040e9815a) (w 0x15c468340f58242 0x4841bb826701ea 0x3fc03c81410072 0x3d601680ad0102)) (q (w 0x48407a896506e1 0x3fc01d802d00f2 0x34b207ac0ad0102 0x40c2b7812102fe) (w 0x5040b580f50776 0x3fc03c80e9132e 0x28c04080ad05de 0x1c9a051c3f7005a)))) (q (q (q (w 0xefc731826706b2 0x39c056834b069e 0x3a601680a301d6 0x14c0398b490395) (w 0x204073835906a6 0x28c075828b077e 0x20607480ad005a 0x2041a68e630dbd)) (q (w 0x2b405180e701d2 0xbbc5d34081805a 0x10ec2ff83130102 0x2482051c081005a) (w 0xefc1ac40e982ba 0x28c1dc82ff127a 0x3d601d83f5015a 0x28a413380ad032d))) (q (q (w 0xd64016808101ea 0x3d4039837282e3 0xdca0bfc02d0102 0xb40bf817100f2) (w 0x2ae20b8c0f50102 0xf3c1b980730276 0xefc1de80f707a6 0x20405180f502e2)) (q (w 0xd5a040c02d015a 0x3a4c56283bb07a6 0x2040a3802d00da 0x6840d181210e66) (w 0xc4c05682ef034a 0x2b4731826c8147 0x28c1ac40f5805a 0x50405680f50c8a)))))))) (q (q (q (q (q (q (q (w 0x28e0168081028e 0x28c03c85df0101 0x231c42a40a3805a 0x28c79f808081eb) (w 0x1cc4cb402d805a 0x28e18987048103 0x2ff207bc2b911a5 0x14d2090c3131f2e)) (q (w 0xc4c184413b8b32 0x5fe18988e482e3 0x24fa0cbc3130819 0xc4c1f941cb8626) (w 0xaae18989768517 0x23c2184c31313ad 0xc4c50d43578626 0xe7e1898a30872f))) (q (q (w 0x29721dcc313143d 0xc4c00943bd8626 0x3e189800e8027 0x2aea004c3130011) (w 0xc4c56643bf8626 0xf461898b24879b 0x21421f2c313167d 0xc4c22943ef8626)) (q (w 0xfd6189841c87e7 0x24ea1fbc31313a1 0xc4c5a5440b8626 0x10761898ba6881b) (w 0x273a224c3130fb1 0xc4c53e44538626 0x16a61898b92899f 0x31922ffc3131889)))) (q (q (q (w 0xc4c46e46178626 0x1b2e18989a88ceb 0x2ff2275c31309d5 0xc4c57946df8626) (w 0x1176189845c8de3 0x2342382c31313ed 0xc4c6ad47138626 0x1cc61898d028e4f)) (q (w 0x27323afc31316f1 0xc4c1f647618626 0x70618981c087db 0x222a3ecc3131d79) (w 0xc4c1af47f58626 0x12b618984ac86bf 0x33823fbc3131099 0xc4c38a48058626))) (q (q (w 0x202e1898b068e2b 0x6ca414c31314f1 0xc4c4e541b38626 0x21461898a9e909b) (w 0xe6a42cc3131e4d 0xc4c609439b8626 0x21c61898f2290c7 0x263212dc31304b5)) (q (w 0xc4c64d48798626 0xd8618983609117 0x3092300c3130c01 0xc4c3df48938626) (w 0xe0618983808f7f 0xe1244fc3131ba1 0xc4c58f43858626 0x44e1898112917f))))) (q (q (q (q (w 0x3de2468c3131aa1 0xc4c67348d38626 0x22e618988b891bb 0x225a20dc3130835) (w 0xc4c7b648978626 0x23961898d8a91bf 0x3dba3b3c3130ecd 0xc4c34748e78626)) (q (w 0x23b61898b3c8d1f 0x2fe2477c3131559 0xc4c4d948f18626 0x243e1898fc6920f) (w 0x2b02494c3131b05 0xc4c48f493b8626 0x24fe1898e24923f 0x1dca4a5c3131d39))) (q (q (w 0xc4c5ae47738626 0x9fe189827e92cb 0x18a220cc3130831 0xc4c08a46298626) (w 0x137618984dc822b 0x29a0bec31302f9 0xc4c46540a78626 0x25de1898bf69197)) (q (w 0x132232ec3130cb9 0xc4c6dc44c98626 0x26461898990931b 0x1182157c313055d) (w 0xc4c4ec44618626 0x26661898bde932f 0x141a451c3131145 0xc4c28645078626)))) (q (q (q (w 0x26a61898cb28a1b 0x45a2b1c3130ac5 0x34c29241178626 0x249c5d980fe8627) (w 0x8ac1028d0b001a 0x231a07fc07d122e 0x2bd43fc452597a2 0x341414381270dba)) (q (w 0x1494380879318a6 0xaa43bb820d125a 0xa1c2be8100850f 0x34ac4088dd51032) (w 0x3edc08441019022 0x36c2143c355020e 0x11e2292c2670a3e 0x21741ba87011d0a))) (q (q (w 0x19841888643148a 0xe8c1e7854702e2 0x10fc03e806f0882 0x98c27f84910876) (w 0x2a4c15486f30dea 0x541a5881509f6 0xcd4522491780fa 0x2d41f981190622)) (q (w 0x259421d891702e6 0xd2c41684fb1526 0x344c6f544fb802a 0x217430183750e02) (w 0xa941858293148a 0x13ec352892f199a 0x10ec22086f504c6 0xd2c40a857d00d6)))))) (q (q (q (q (q (w 0x1c3c15486f300de 0xd2c5ba857100fa 0x13ec26389b089f7 0x10d448944c78696) (w 0x93a27dc6a50dfa 0x20560b98f9717de 0x28d242ec88309f5 0x7a48bc7bd01ba)) (q (w 0x26e63f089b38afa 0x4024e5c1270f81 0xff420086f91abe 0x18bc51a83e301ba) (w 0x151c66686610d62 0x1ef42b882630fba 0xba4171857d06b2 0x26e47e2878b05ce))) (q (q (w 0x40de49b989d2 0x1d04264400185e6 0xff43e289f9071a 0x3494000858f1b8e) (w 0x18c448286050cd2 0x143c37c80dd1aaa 0x1ef43ee82a30fc2 0x12ac291857d0ae2)) (q (w 0xd644dc87a509d2 0x1be2000cfc50422 0x32406e81bd9256 0x151c330862f1aaa) (w 0xbce17382e904c6 0x1b52264c90d1f89 0x143e7e288c702ba 0x1ac44ce82a11405)))) (q (q (q (w 0x1814495850f179e 0x1f42648d550c62 0x26e43d284e9051a 0x13261f080011f8a) (w 0x1f72162c2c5154d 0x181416282a30ade 0x1be406e8d550c62 0x26e43d282f30992)) (q (w 0x60008fc50f16 0x4179c57d0f79 0x3b145f781208003 0x8bc4bb4121848e) (w 0x1e2a264c2a305aa 0x15f448b450f9656 0x98c2a386610c5e 0x143c1ac82e705d2))) (q (q (w 0x27124dcc0010fa2 0x7024e2c2e705d2 0x1b541e783f30622 0x27361a589ff0876) (w 0x1f4417081270f82 0xb844e649cf8002 0x1a2a4e6c0010fa2 0x15c02d83710722)) (q (w 0x1f1431486b093a3 0x28340a881490f4a 0x3b243f0462985c2 0x275e3048b870026) (w 0x2ccc1c8820f1a86 0x4e40a386290d16 0x1d4400087d113a2 0x11044e7878b1372))))) (q (q (q (q (w 0x18c42e282e30ec6 0xf8406e8a350daa 0x27343e082e705ca 0xe4410789d693a3) (w 0x51c314868b1666 0x8646da420f8882 0x274418c820f1202 0x18c42e286050daa)) (q (w 0xf8406e8a350ec6 0x1d4417382e505c6 0x1f444e7878b1372 0xbcc4e687c10002) (w 0xb8412d86d4841f 0x10042b887dc8c53 0x34c35886290f8a 0xb9c17183e31aaa))) (q (q (w 0xd644e286610c5e 0x1da436a42f385e6 0xb9417186350f82 0x1e2c1ac857d0f7a) (w 0x29a172c44105e6 0x100435887c502d2 0x274a314c2e1080e 0xb9448289c10cd2)) (q (w 0x1e94151862907c6 0x1f7417382e3003e 0x1be42be87bd0ae2 0x1f44179878b041e) (w 0x231a000c7e10002 0xb543d2420f828e 0x133429c822f048e 0x19a423d858f06ea)))) (q (q (q (w 0x18c448286110c7e 0xb9c171840107c6 0x22bc4828eb085cb 0xe340b786b10f4a) (w 0x231c17287c502d2 0xb8c2b787dd041e 0x23c44e5878a85e7 0x240402b85b58b6a)) (q (w 0x18a617382e105c6 0x16d637c82e10b69 0x1e943e2824707a9 0x1bc345814f02a2) (w 0x6d431481470b6a 0x28d431886051a4a 0xb8417986f901ba 0x27fa179c42d0f7a))) (q (q (w 0xaac35843b38766 0x1be406e80cf0f7a 0x31b46a78609141e 0x6f2155c3510696) (w 0xaac3e081bd824e 0x198c3028cfb0192 0x4179874d138a 0xd4646487e08557)) (q (w 0xbcc3a682ab0f16 0x1d341a842ab8002 0x16d61a5840c86a3 0x3241c481bd0f82) (w 0x2714331860519f6 0xbcc15583510f16 0x147c3a841bd8002 0x43e681bd0557))))))) (q (q (q (q (q (q (w 0xbce28f87cc837b 0x1e921a8c8d10fc1 0xa7c3ee82a3125a 0x6f61708351037a) (w 0x140c1a38e950a6d 0x1f3415581bd0706 0x146c3e841bd8002 0x600087cd037a)) (q (w 0x1d4400085190fa9 0xb9c17184e0837b 0xb8631f8c7c8557 0x43ea85170f99) (w 0x19844e2835906a3 0x1f5428a87d10a1e 0x1be2000c1bd0002 0x6f448b8a35121a))) (q (q (w 0xd442be80010c5e 0x6f615386b08003 0xd46000857b0edd 0x1dba270c65d090d) (w 0x1dba287c0010afe 0x1822314c0010b02 0x4d4516868b1caa 0xaa43d2814702b6)) (q (w 0x18d6000876f0f8a 0x28b448a8e690c11 0x1e92304c0010ede 0x43b782a914c2) (w 0x19742ba87dc8cbb 0x11ec51f83750faa 0x2414308863f0cd2 0x1ac420183e30c62)))) (q (q (q (w 0x18240af815d0d16 0x1dbc17382e30c6a 0x1f1431487bd0002 0xaac3ee42e38daa) (w 0x1dbc2c085750f7a 0xb92155c7c50002 0x1ef43ee81c903e6 0x151c13085810aea)) (q (w 0xba4155862b0cbe 0xb8c37c815305ce 0xd443e282a90f4a 0x147c3a885170faa) (w 0x726000876f0f9a 0x9c17280ed0379 0x16042ba87bd0fba 0x1e9417186f902a6))) (q (q (w 0x1f14000876f0552 0x147c3a885170faa 0x1d7a076c1c90f9a 0x15fc07641bd810e) (w 0x9ca076c0010ede 0x3b0c4fc41c99482 0x1d4428782f283e7 0x4015876e8557)) (q (w 0x146c3e882ab06a2 0x1f3428b87d5071a 0x628787e101da 0x114a076c5e10b1d) (w 0x19fa155c1710756 0xb8e5b18f050146 0x7c2172c85905ad 0x52437b41f1834e))))) (q (q (q (q (w 0xb9e33f86af0d12 0xba637d8ee50d65 0x1a32179c0150ac1 0xd463e387a702b6) (w 0x42228443151d 0xf8e52883968757 0x52440c80a30d41 0x1f8c38886eb029a)) (q (w 0x15860aa896a8a1f 0x1aa06ac00101a9 0x23d469285e18afa 0x86410b82d50c16) (w 0x178606e85e08c13 0x85443546298f02 0x182431482158272 0x39041698f9d0f02))) (q (q (w 0x18260bf884885a7 0x12a314c247192d 0x100c23d404b8746 0x15e47b88a908807) (w 0x46a31ac81307c2 0x104c0ba8eef03ca 0x275442441e5816a 0x204c42f866a8cbb)) (q (w 0x19743724663908e 0xc22335c3b70cbb 0x11e44094309861e 0x1fa33fc37506ae) (w 0x29141c5867f14fe 0x3400a80070622 0x19fc3af86e48cff 0x10741d880ad0882)))) (q (q (q (w 0x3d2233fc0150866 0x3a9c1d1867f0922 0x344ad8acb13fe 0x19fe335879d04c6) (w 0x348408e833506d5 0x2fd431a8a4f053e 0x204c037869b02a2 0x10cc1f9844f083a)) (q (w 0xa34495870b0882 0x6d426588348c6b 0xa5c6bb84910966 0x197c2e0811d0a8e) (w 0x17642ed830b07fa 0x374573890114ee 0x54448f88128d17 0x1c34586b19f86))) (q (q (w 0x2a41d1866b002a 0x24ac38583b50fe2 0x3dc2345c69b015a 0x52453b83fd1252) (w 0x2fd2359c7f10d82 0x1acc345829f0d62 0xec41d180150d36 0x2b4495870b01ba)) (q (w 0x34e2345c3b50fe2 0x1ac603788f10d1e 0x2a434586350dc9 0x1ac405683b50fe2) (w 0x107231ac0150762 0x6d469d44338866 0xc341b887a90666 0xd140b8831d0622)))))) (q (q (q (q (q (w 0x255431084330876 0x16447885af1a72 0x1ac434d863500ae 0xe8c39f8097002a) (w 0x24ac38580dd0762 0x41da87f1015a 0xd2c7568ace812f 0x1d34450883d1596)) (q (w 0x25a186c66b0afe 0x1e04335879d04c6 0x25e05782cb061a 0xc3647889e91489) (w 0x99c33f851f1069 0x1e02219c9ab012e 0x3a9c219874d0afe 0x26ac04b800d12b6))) (q (q (w 0x372a04bc65d0cd6 0x1b92219c2b90566 0x202a310ceab1af6 0x108649d89990842) (w 0x18d63f88e4f14b1 0x198a32ecd87118d 0x15442b785531b42 0x3cc15085ad09e6)) (q (w 0x1ed405680a50156 0x2d2437281611256 0x51c32e8cb50f02 0xd6469c88c700fa) (w 0x2ae31086c1000e 0x2ae055835910a9 0x4dc60082b51091 0x1862056c46d0d82)))) (q (q (q (w 0x1fc415487810af2 0x175476382d4856b 0x1ed431882a10c22 0x1e040b086831226) (w 0x24ac65a88c70192 0x188436080971006 0xb5415385588aa3 0x18c431586110cbe)) (q (w 0x184c332849316c2 0xdf4466861b0bce 0x15d42bc42a78002 0xa9c4c98913108e) (w 0x212415a87b5046a 0x147c04e84450886 0x1a6c2a882671f8a 0x1b0409b88230e7e))) (q (q (w 0x1fc4727846d074e 0x200c31080ab015a 0x2ae5a98001012e 0x2122056c2a10ac1) (w 0x58c09f80a511b2 0x29637280ab1026 0x294079892b15a9 0x2ae0dc8312814b)) (q (w 0x25c40186071bf9 0x21220dcc0a50e16 0x25c701423588c6 0x1082153c0a50e16) (w 0x25cc15342b582ea 0x5d400a8608854f 0xe5c40288e282eb 0x122c05e835686fb))))) (q (q (q (q (w 0x18ea05ec015046a 0x118c2d38b2b151a 0x10442408756846b 0x212423182350b4a) (w 0x5e434d8d3104ce 0x5ec3da82a11c06 0x5d412880bd0d82 0x1c2c0dc82a70f02)) (q (w 0x262210c097014a 0x1a0c31885c50baa 0x8d442445518002 0x10843f8855107fa) (w 0xa8469882671c06 0x5ec0bc87b50d36 0x1b0412880bd028e 0x6e4153878102ea))) (q (q (w 0x25c40188230e7e 0x2f637280a50e16 0x186a0bac001088d 0x439541b98002) (w 0xa9e000861c846b 0x16ba210c0010b55 0x457c44478002 0x276000809c8aa3)) (q (w 0x27a2acc0010b79 0x4094409f8002 0xf2600083c88253 0x2622b0c0010ca1) (w 0x446640998002 0x176000805c8b57 0xdea2d7c0011b4d 0x4143437b8002)))) (q (q (q (w 0xa1e13082928003 0x192a2dec84b04cd 0x16cc0be45e780ea 0x181e236898282fb) (w 0x388a13bc56f04ed 0xf8422d4609801a 0x21547438d3887c3 0x2e3c34a8d6e88b7)) (q (w 0x4403a841c8c23 0x69c0ea4075869a 0x35bc4768f04883b 0x1baa309c1471706) (w 0x54440c4619856a 0x20a30dc6a10e22 0x187622786750896 0x341a310c54f0225))) (q (q (w 0x1d0c2be874d0226 0x44e03a8267069a 0x3ad2315c3a31201 0x3444d835900ea) (w 0x10fc310834d0226 0xd34089800d1136 0x2b9c1ba887a80eb 0x252c6834113861a)) (q (w 0xa94000430d84ce 0x9942108234869b 0x2c211ac293131e 0x267413340b184c2) (w 0x122433a848c84cb 0xa8c4de858c8c43 0x1946483848a8c77 0x2e5418d465d926a))))))))) (q (q (q (q (q (q (q (q (w 0x298c19b85328637 0x198e243843b09e2 0x3343aa89710d81 0x354210870b01ae) (w 0x1cfc41186e50b6e 0x204c39386c0819b 0x1b947e181530296 0x3563da870b0fae)) (q (w 0x190c1f385e508ed 0x35e305860f120a 0xc9400d84450791 0x424083847708f6) (w 0xa4c30185d30c86 0xf26067814d0e8e 0x11dc23d801b0001 0x170c32181091162))) (q (q (w 0x6e067814d0ba6 0xf2c05984210b95 0x424083801d0136 0x8d404f409b829a) (w 0x11ec01084450646 0x175c32388b108ee 0xa5404d85cf0baa 0x19bc30185b10b1e)) (q (w 0x53406783c90036 0x55c35e401b8812 0x1aec00b409b8d2e 0x2ce3778266813f) (w 0x51c1078ef716c5 0x299a083c10508da 0x1c2c1c885bf04ae 0x4140a38b631a26)))) (q (q (q (w 0x29b211ac2670a32 0x41c11a83c9828e 0x1a821e5c46d029a 0x2ec70582531af2) (w 0x24dc2ef8079002e 0x1a6434d809b122a 0x8d41e58ea11c1a 0x99c7e285190a3e)) (q (w 0x4140ab814d020e 0x4a083c46d028e 0x1b0405d89370b72 0x51c48a81070d4e) (w 0x32e446d414d8a32 0x1464325893709a6 0x99c48a8a1d033a 0x5361338147029a))) (q (q (w 0x53435f8a1d0cb5 0x3f140a38915020e 0x55e03c8140829b 0x51c4638147029a) (w 0x2fbc07b86c2829b 0x11b46898147126e 0x1a6c0a8870a846b 0x242c4ab8e0a8797)) (q (w 0x344c0a3815117de 0xf2c28c826708da 0x99c40a814d046a 0x344c11a83cb0a32) (w 0x38820a6c46d029a 0x383407b82b3126e 0x51c16c8147029a 0x8d422f86e4846b))))) (q (q (q (q (w 0x5360a3814d1bce 0x29fa11ac45f0f69 0x245444e801701c2 0x41c3548b8f028e) (w 0x2e3a16cc46d029a 0x2454390442194fe 0x56c21080e701c2 0x5343548b8f05b2)) (q (w 0xb66083846d028e 0x350c75943c98792 0x1c2a210cb330722 0x15c4788432f865e) (w 0x11c431c44458996 0x12446e685fb0cc2 0x3bc03283a7088a 0x98c76e833f0192))) (q (q (w 0xe2c4d88373007e 0xc6402181cd0a76 0x41c35481351a86 0x19c37a8c8f08da) (w 0xb64197851904ce 0x7ec394403f8792 0x99c01f863d00cf 0xf24210832f0a32)) (q (w 0x19c759403f85b2 0x16ea033c3c90632 0x26c47598edd006a 0xfc0a980671e96) (w 0x1084197851904ce 0x14641a183c905b2 0xf2416c8421065e 0x1e240a986f4806b)))) (q (q (q (w 0x19e10688da807f 0xce209acf7b0331 0x16cc68741fb833a 0x1bc1b58cc70742) (w 0x69c0ee84f50a26 0xbac17c819d09ce 0x15c438e82fb05da 0x7ec0338204834f)) (q (w 0x88c10f84cb034e 0x664175819d026a 0x19c17a820680cf 0x19e0cc82ed033a) (w 0x664033857f0ee1 0x4d626a87d680cf 0xb0c30f818f05a1 0x4d2033c067031f))) (q (q (w 0xadc46d41a78a2a 0x2672033c19900ce 0x34620fdc205083a 0xbbc46d843d08b2) (w 0x19a103c19905da 0x169c38842b7802a 0x3c0c4a242eb8882 0x8ec11c8b8e85df)) (q (w 0x379c3f488148477 0x255c16d82450476 0x10c6ef423b828e 0xed44ff42f581de) (w 0xd0e0a38b168673 0x41c352846d0781 0xe8421580508743 0xe8623681070d4a)))))) (q (q (q (q (q (w 0x177c0408079013d 0xe843518bab0786 0x1ae204fc147020e 0x2eac4c443a1844a) (w 0x166c61486088783 0x27c0a38cbb027e 0x222a1e1c09f0dba 0x1b841c68315154a)) (q (w 0x107636b86e50dc6 0x107428c813508c1 0x51c28c8fc50a3e 0x238414e441d8422) (w 0x10443b384eb04a6 0x23041e888a5081e 0x10741e1429d871a 0x107626a829c8787))) (q (q (w 0x99a210cbaf04cd 0xf0e1e1820f841e 0x10ae37d81490d19 0x329c04f83a108c2) (w 0x51c77b83c30686 0x14643eb43438786 0x3e8412b8dd30146 0xd0e1a18267013e)) (q (w 0x122221ec40f1dd1 0x344428743e387c6 0x10f40a386d707c6 0x27c1d083431b46) (w 0x118c28743438786 0x344c653809f0742 0x143a1f1c3c30686 0xf8c244848b06be)))) (q (q (q (w 0xf0c1a18d130856 0x27e0a3809f0742 0x122423187e308c1 0x6bc37543438826) (w 0x27c1a184130912 0x27a0d7c42d028e 0x146470a43439bc2 0x99c0a3809f186a)) (q (w 0x2e121a1c343048a 0x27c5b88e21028e 0x9f604f827d0686 0xd0e04f81af1f52) (w 0x6bc13e897d1d09 0x382c0a88d048743 0x936129824d191a 0xce004800f0065))) (q (q (w 0x51c20f82df0572 0x186c12682a90a76 0x27c1d080b50686 0xb7e0d7827d1d0a) (w 0x204c28b857d101d 0xf2a1a1c1af05be 0xd0c11d82670a32 0x27c0d7827d05be)) (q (w 0x28ca04fc09f19ca 0x56c40741af828e 0xafa0adc7b10d2e 0x2542b981df0b02) (w 0x51c02182f5023e 0x2e3a08fc0ef013e 0x27c0a3811f091a 0x27c0a3872f035e))))) (q (q (q (q (w 0x3a64407411f835e 0x10c034808c8477 0x47c2098b8f028e 0x1e4a13ec09f035e) (w 0xdf4782403f807e 0x51c08f827d16c6 0x47e0d7800b013e 0x35bc209880b0911)) (q (w 0x27c0a382e7171e 0x47c19a81af0016 0xb7e0518f0484fb 0x27c13e804316c6) (w 0x143a021c1af0016 0xb9c11285ff1322 0x6bc005809f028e 0x3041ab427d823e))) (q (q (w 0x3bc08c811f0016 0x10c0a3827d0826 0xbd4063848885eb 0x3bc2098ddf0232) (w 0x10c003814704fa 0x4640608384818f 0x2d8c021814701de 0x6bc0638b8f1706)) (q (w 0x10e08f800b013e 0x47c00583ef1f31 0x27c06381af0086 0x31e61688188087) (w 0x27c5c181471622 0x3bc2278b4081df 0x35bc2ee86ea8233 0x3bc04f81191e0a)))) (q (q (q (w 0x2eac021865681df 0x262c7604119828e 0x1b4c0a381191186 0x4660a385e3013e) (w 0x5643548bb712dd 0x10c04f87330e42 0x3bc08c81471756 0x51c4c58ea0823f)) (q (w 0x46404f811f12e2 0x396409e411f81de 0x47c7da806101d6 0x51c5d58043013e) (w 0x29fa030c0ef0232 0x3be04f8fb501d6 0x46607781470781 0x27c07586071ea1))) (q (q (w 0x3bc72a811914fe 0x2440f0804c81df 0x15f40ad404d811a 0x231c133809f0a3e) (w 0x1a82046c0ef028e 0x27c779409182aa 0x104c4ba40ef9186 0x1a340aa8225176e)) (q (w 0x46604f80110f4e 0x5c0aa89710449 0x2eac021809f0e42 0x2446be411f828e) (w 0x25c4112837d15b2 0x51c08f892104ce 0x51c0778119013e 0x51c2464091811a))))))) (q (q (q (q (q (q (w 0x466676826681df 0x119432b830111b5 0x103c026411f8086 0x2341c7811e809b) (w 0x3954375411f8122 0x441ca83970736 0x4f60468091023e 0x10c786804d0919)) (q (w 0x47c09e814700be 0x192a026c08d0122 0x794644405f817a 0x10c0a380e51dde) (w 0x53c390408d8826 0x204a00bc63d002e 0x145c1974091865e 0x226404f857d0476))) (q (q (w 0x2e3c01f8ee70722 0xfe0268061013e 0x441ab880b0eb5 0xb9c6b7808d002e) (w 0x51c01f838f070e 0xfe0268043013e 0x51c1738f0d171d 0xfc0774061813e)) (q (w 0x3be0378266817b 0x1bc29c8c9109c9 0x147c06a82670492 0x8ec01f80610a2e) (w 0x35604f804d017a 0x11c03185630db1 0x2f45c180d505fa 0x184021809f028e)))) (q (q (q (w 0x8ea023c04d007e 0x11c209809f04da 0x21e40984063809a 0x1840a3806300de) (w 0x11c2098b83007e 0xb7a023c04d013e 0x1840238b6305d2 0x15cc01f804d013e)) (q (w 0x11e25d84fc807f 0x99a01fc57d007d 0x924133404d8d9a 0x3c1405182e680c3) (w 0x1b6205ec2e900c7 0x10c0a38d7b1806 0x27c5c18b63007e 0x47e166803e81ab))) (q (q (w 0x7f4133851d1c35 0x27c01f811f03ee 0x3a940ef8828823f 0x30d40968013008a) (w 0x47c36c80e5016a 0x2e0c5b18043028e 0x35404f82f3171e 0x46c4c2803e81ab)) (q (w 0x1b5c0d280e5016e 0x104c0218147057a 0xabc2ff40b781aa 0xafc0c7801501ca) (w 0x16042b98489091a 0xfc021809f028e 0x2de05b80d50826 0x540728dc90bfd))))) (q (q (q (q (w 0x10c244848d031e 0x104c05b8045007e 0x1232022c14701aa 0x1146b78017011a) (w 0x10c04f81470826 0x35404f80bd01aa 0x3540828062802f 0x11604f80170022)) (q (w 0x35400b80110145 0x8940bf87ba80c7 0x35404f8147008a 0x1a82022c0170022) (w 0x1bac388814f00c6 0x5fc1714063808a 0x4406a809f028e 0x5e0318045002e))) (q (q (w 0x2eac021818f1e7e 0x5e01f8017028e 0x386a01fc2c71a01 0x1ecc77086e316a6) (w 0x389c01f404388da 0x25201fc04316e2 0x2d9c060810f070a 0xfc1598d010496)) (q (w 0x10c5b881470fa6 0xfc08386be807f 0x231a01fc6e305b2 0x834680404382ce) (w 0x3dc154877f1702 0x256a022c84302ce 0x1b8a021c0450086 0x341c69c82670242)))) (q (q (q (w 0x7c42140458afa 0x10c3848e35008a 0x207437140439002 0x349a021c0431f06) (w 0xdd423783710616 0xc7c01180a0808b 0x3746938bed08f6 0x180c321862f17ea)) (q (w 0x210a031c263154e 0x15cc64040438086 0x1afc204884108da 0x190c201408d8086) (w 0x34e204ac60306ea 0x17ac172409f848e 0x82c09d892c8143 0x30fc05085f7040a))) (q (q (w 0x15c404f8d390312 0x1b2a050c0750552 0x1f4c1168539060e 0x27c4198517107a) (w 0x1c2205bc0a10086 0x19b402b80bd9162 0x190c23d837506f2 0x163c338866f0b8a)) (q (w 0x145c41e80b7099a 0xa9401f8833013e 0x1dfc02186bf1082 0x15f404680a10552) (w 0x18141438496816f 0x11dc7c886470aa6 0x154c2d288428183 0x10c35f874501ab)))))) (q (q (q (q (q (w 0x1fbc55f82a90efe 0x3960508841016e 0x11dc7c885cd0c7d 0xfc1ac80e50882) (w 0x28442082a5011a 0x1afc05b87ef01a6 0x396154877f0086 0x35fc0ee8edb0401)) (q (w 0x2964257887c81ef 0x14e46558375036a 0x41606980f70a6a 0x17ac32d8d3d195d) (w 0x160c082801f04ee 0x20cc04f8517107a 0xfc05b87ef01ca 0x2844208075011a))) (q (q (w 0xaa43bf80430d7e 0x2862918dd8811b 0x34e205bc8ab1731 0x28642080a10ae2) (w 0x741bd84b10bd9 0xc4c7bf858f064a 0x181431f86690212 0x296431889050baa)) (q (w 0x39615280d3115e 0x1c24082c1270035 0x39418580b7021f 0x207c39d80a1054a) (w 0x2344008211007e 0x1dfc02186bf0fde 0x79c26e40a18552 0x62429c892d0956)))) (q (q (q (w 0x16ac41e8521048e 0x110c77d869906fe 0x8443e9881f1086 0x2de1ba808d1002) (w 0x1dfc02b807d0179 0x2f602186bf0552 0xd4c04f8e391a71 0x2f41b8836f062a)) (q (w 0x2dc23b86470b8a 0xaa401f8375176a 0x24b204fc0a1011a 0xc5c18a81d503b2) (w 0x91c11582291be2 0x171405e819f0552 0xfc04f847b0c8e 0x23637180a1011a))) (q (q (w 0x320420485731081 0x10c35f846d011a 0x99c28c8dd8811b 0xa4a04fc585011a) (w 0x5847ae40a18c0a 0x43c021809f016f 0x1dfc152881f0e76 0x1afc04f88410552)) (q (w 0x205ec6e30086 0xa5423d8477003a 0x17442e0863f0212 0x102415285db0bae) (w 0x2f6c0628e428003 0x123c42189d508b2 0xfc40f873b0002 0x27c420808d04ce))))) (q (q (q (q (w 0x33c05e88010dc6 0x1afc154877f0e12 0x10c04f80b70086 0xf1c0ba40018dc6) (w 0x11dc2d8832506aa 0x18fc334810908f6 0x2de20482a50b9e 0x23d46838cfb06b1)) (q (w 0x207c21780b7017b 0xa940468267007e 0x10c35f809f1082 0x99a05bc2a90efe) (w 0x2104152808d017a 0x1dfc02186bf013e 0x195448e40bd8552 0xc9c1aa84430372))) (q (q (w 0x42423d84770b1e 0x2f42e7863f0cd2 0xfc40f80b71002 0x1dfc152808d04ce) (w 0x27c42084090552 0x1c2205bc0430d7e 0x1cec400801b10e2 0xaa43bf82a5103e)) (q (w 0x10c35f809f1082 0x80a04fc79b0dc6 0x1e6c04f82cd00ea 0x40d6808d016e) (w 0x33c4c387088003 0x1dfc37180010192 0x602186bf0552 0x10e40f873b05a1)))) (q (q (q (w 0x11ec4da86150b1d 0x23d4321860b0cd2 0x16141468cfb0c06 0x1ecc01f8529107a) (w 0x10e021808d8002 0x183443680d50b19 0x33c384409f8882 0x474133866d0d7e)) (q (w 0x14e426b833b1a0e 0x2514144837512b2 0x1f4c2d2887703a2 0xfc294883d0b0a) (w 0x8bc06480010f66 0x26d402184411086 0xfc2c2828d013e 0x83442140b78002))) (q (q (w 0xfc294883d1a02 0x2de05b80010f66 0x65c2d283dd0239 0x1fbc421850b0ec2) (w 0x1c2406780dd0d7e 0x79c68382670cda 0x2adc08884df03d2 0x32422087d30a72)) (q (w 0x161414689b5045e 0x2f600087b3007e 0x2f41ba88771085 0x14a441e8441016e) (w 0x1ecc01f809f0086 0x2f144fc40438002 0xa5a05bc4ab013f 0x7b413340bd84c6)))))))) (q (q (q (q (q (q (w 0x3563418806818b 0x127c5af871b0035 0x3961d3870d024e 0xf84201835500c5) (w 0x1e4467d86030c86 0x39439687fb0eea 0x43e661868281cb 0xb52088c3891099)) (q (w 0x21b42c7411b845e 0x12bc25b887c823f 0x11dc00e834c825b 0x181431f8109052a) (w 0x2ce431889050baa 0xc941d5401d9eee 0x42423b84a11416 0x24142ea863f0cd2))) (q (q (w 0x34c7bb8a590c62 0x4ee3fb82668213 0xf9a00ec2a50039 0x21b42e088ff0c76) (w 0x5562868266827b 0x5d62e985c30131 0x17142ea82a10131 0x1dac3c4871b0f2a)) (q (w 0x34434181270c62 0x33ec0ba86028133 0x1eac3ba87910542 0x34404c872d0ff6) (w 0x1f3c468883a8133 0x17ba0bac51f165e 0x8e40f8418f888e 0x30dc13341978552)))) (q (q (q (w 0x124c094864c833f 0x27422084f6834b 0x23fc09e80d4835f 0x100428a884081ab) (w 0x49c4a341d98682 0x2f606e80bc83bb 0x54176806709fd 0x3e6c294870a80cf)) (q (w 0x1dfa0efc6f70e1e 0x27ac06e81e18a36 0x8f424141e589f2 0x7c6109829483db) (w 0xca0fec4471b1d 0x28ec31f40138026 0x153442440338182 0x84e2af8b0a8183))) (q (q (w 0x896372854d0dd1 0x96211cc4a11055 0x2c2c37887db0352 0x8ee28087f312ee) (w 0x1f8c12d423d8fbe 0x52c12d86b68497 0x3b9c3d587c30db6 0x15f43aa4277826e)) (q (w 0xa1e575809c84fb 0x12ac38d87930f1e 0xa263aa850109d2 0xa5602b8dc30651) (w 0x31c4157c25b1b5d 0x37430680d50f1e 0x1e243d0876b0992 0x223409382bd8eaa))))) (q (q (q (q (w 0xafe2bf85010afa 0x133416a822f0a71 0xdb4386860d06ea 0x1e843c9878f027a) (w 0x1ab2163c75501ba 0x13841fe8099055e 0x1d541d382c7071a 0x1e243b58b510afa)) (q (w 0x49c15f857f0f1a 0x2661ac81270f46 0x3b2157cad713c1 0x251c6e388bd0646) (w 0x201c151872d0ff2 0x96c75886b681db 0x190c33480ed071a 0x1b6c553860311ea))) (q (q (w 0x148c255857d0eaa 0x1eac40382a30f86 0x1e442bf877504c6 0x34ba04cc3590132) (w 0xe4474f8147152a 0x2640a981370c22 0x3e241b08df281db 0x3a7c13b814b01da)) (q (w 0x26409b86110722 0x15f43c740999c0e 0xafe200827c81db 0x1e4a163c0991c05) (w 0x3b43d08b510a52 0x15fc163812705bf 0x1dd42a6827c85c7 0xb8c40388030ff2)))) (q (q (q (w 0x7f213ec57f0132 0x4941f58029080a 0xe9c06e8d2517da 0x23d4482857d0eaa) (w 0x12ac11b82d50c16 0x5e42ab41258e36 0x3743b18da90882 0xcfc1858755074e)) (q (w 0x1bc63783710afa 0x99c0928687071e 0x21843b58b510a32 0x49c2bf827d058e) (w 0x23d43f28cfa824b 0x8dc16a860b0afa 0x1ada0fec7751006 0x33340bc8809082a))) (q (q (w 0x22a43aa830b0db6 0x7f4348806f0afa 0x1dd4151851904ce 0x4943c888071006) (w 0x26604c857f04fa 0x264092c1531a5d 0x1ab43df87a283fb 0x7f4093878d0d0e)) (q (w 0x8de04c814f0296 0x21a435b87bf1011 0x52c09b82370f86 0x26670381fd0132) (w 0xd620fec2df0f39 0x1ec2f340998132 0x9f62318556846f 0x2b2a163c0dd1521)))))) (q (q (q (q (q (w 0xe8c08942df942e 0xfcc776843f00ae 0x11042be87550dd2 0x1f7c3c288171596) (w 0x37409e42e38696 0x3dfc32089ad05cb 0x11042be87550802 0x2e7456542f59596)) (q (w 0x2642bf82e305ea 0x100416342e386b2 0x15fc3b6857d0eaa 0xd2c17187ad0f72) (w 0x21c0f942c78132 0xb8e1a58e9a83e7 0xbd6761867516fd 0x25ec191c34b1596))) (q (q (w 0x31a163c099058e 0xfcc56543258116 0xc441c5836a864f 0x2641a58327065f) (w 0xb1c5c78b8305e6 0x45478242f3826e 0x24e430841159ade 0x2b2a193c147026e)) (q (w 0x25ec08a8335889e 0x26416382f3026e 0x1e847bf8792822b 0x135c4d38538858f) (w 0xec436581710b52 0x1f9c32c42f393aa 0x11543bd820505e6 0x1e143ef80750936)))) (q (q (q (w 0x21047e286e9109e 0xcee04c81150afe 0x19043388649058d 0x1d5406e82e5044e) (w 0x1d43bd82050afa 0x2d447e287a301da 0x4542bf879b0ed6 0x1c62163c33b0132)) (q (w 0x1b3c10282f30fce 0x115403a849b0fe6 0x1ec0e6899c8687 0x1dfc1a18fc4869b) (w 0x45419d857f0546 0x2321b6c09912f6 0x20443bf840101ba 0xd0e4bd834286f7))) (q (q (w 0x15c7bf80451179 0x3741728bf50c82 0x10041a1837d84c6 0x16921a1c57d0eaa) (w 0x116417989d50e96 0x3f121bfc57d0dba 0xdb41bd837f0686 0x15f43aa897b08aa)) (q (w 0xcec04c857f058e 0x129a1a1c1150936 0xdb61a1833b0afe 0xdf6200837d0f0d) (w 0x1d541a1836d1032 0x15fc19d82c70afa 0x210428a8846858f 0x145404b864a8677))))) (w 0xd3419d82a306f6 0x15f46ab895b0eaa 0x4542bf82c712a2 0x163c09900ea)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128655813328993),(1,139104060088434),(4,98967590600839),(7,98967590600843),(9,67706487500997274710966305),(11,1761313),(13,20106601917395090568547027024315932697),(14,1349331213576545591808247678088578475061616662),(15,139102583791803),(19,1035928528602734689),(21,626470506330039857426009022579),(22,1728663),(25,2164069300711384587147234845122281038833923572897755160598),(26,8671010151720326799393),(27,9335174030109896605854),(31,128649974784033),(32,85772108505145),(33,4746383463504526401794694638403639),(34,23596129642475155042909435547246583830),(35,71335294376443485124878506),(37,4381532844222440022505737640083539),(38,475423383278327734429534240801),(40,6862900447730471485473),(42,9150621008333282263137),(46,1697253587065287860230),(47,1080987614889164912),(48,132503030603822),(49,10505658187620803681588654651823965248114730991647),(50,14362001441),(51,1058470170333364358),(53,14362787926),(56,67706930236360894014677025),(58,1794187),(59,93695994163116321169399833),(64,106113543676043),(65,557135889348186451694786314273),(66,1085497266058567825),(67,132506654949577),(68,941349639436796049),(69,9335137991967364071457),(70,38882373333029080283479604536747155478),(71,117660295028871),(72,8855446067260836151329),(74,11474816119501614219289),(75,131956093378672),(76,9150625511933514039327),(77,8486186900221437157409),(78,19109802627395240610011181250072821792),(79,1139543212312764632),(80,1950089428668399638),(81,1013428126678753425),(82,131952066846832),(83,9335137998014946754720),(85,93696215596118192817561625),(86,11806208971389616201745),(88,945838395053203507),(89,132504104468526),(91,1139543211977146471),(93,869294244556415123),(94,93695994163116321102151711),(96,623994319813557499134325743648),(97,120960574726301),(98,102815948431406),(99,1135030264285872161),(101,9335169526511208890573),(102,8855274886487618019334),(106,8539508527287539113596986302324758),(107,97024377134875824259072022),(113,5132063720829809704225343093735539),(114,1373279148574574851845795863720805445308424411847330045974),(116,788217356501590155),(118,9150625515231645474874),(119,9731956782),(122,131956831682719),(123,41210956509473238913606857451915051183),(125,8043492068447883051041),(126,1053968771272106015),(127,4746544416868639605415102110752920),(128,1053965471060451424),(129,1085484071449190535),(130,2454419179369517882660587839938585),(131,6509830169),(132,164715609056293214608402239853931062886425),(133,1139543212648349921),(134,2398324453952576544793),(135,284753715345052498620337020950),(136,139104396075217),(137,319901816457094419012142252653939114893326),(138,9150643533478849101855),(139,4482917660280064795871778228568211),(140,1085460979356147758),(141,1441249191900151840),(143,1896081970556502072),(144,1085473624813707417),(146,8265123231999589621791),(148,1824007880823816198),(150,4464575984432851640345),(154,15101091952),(157,102815612420142),(158,1042382087327481035551121268758),(166,106112536551457),(170,1139543212648046638),(171,10738720903),(173,8486511185785705512993),(178,131957100380224),(184,116561924391106),(186,9187564045425606148143),(190,1139543211977171104),(191,1139534413803290777),(193,131951999377438),(196,139104932995265),(199,3763342978062366162950),(201,1121528812326428718),(202,1121528813467541680),(203,1058472369222705325),(204,873792345753075846),(205,9187564042676491477209),(206,124804368777350),(207,1058470170803527726),(208,873791246241448070),(209,873793445264703622),(210,32040297801485104726687750),(211,15101091947),(213,9335047883686570516513),(215,22016488997602225474732729881595867558123495768096),(216,15100985398),(217,810744151738220686),(220,1824012830304206920),(222,1085494518487793821),(223,1324114369164140550),(224,1085484071986446530),(227,14832738439),(228,1058452577610817670),(229,8301989710652933456032),(231,819750800968704134),(232,139102986379445),(233,139103322202272),(234,1035927981128999046),(236,614090803668810644567303594071),(237,1035919732711039073),(238,74961665939285683584065567),(239,5030631850959625915637973905571870),(240,128655075106870),(242,8634112154476527411223),(246,8892366574258851537069),(247,1121528812863406134),(248,11437233557518913028111),(249,72846304040973788767666370),(253,4746653355894328169277149863297158),(254,41210936219633273541051366341257674784),(255,6862972516324592582815),(256,8634112172070593200299),(257,1053937981860438154),(258,1053944578930204810),(259,986382336437338246),(262,139104395567159),(263,10670686241),(265,1139543212647948402),(266,160949132097927575430135726094),(270,63775301488567738366566414),(272,131956831666206),(274,614090800790546542094801362976),(275,8782716688776668839248514517295126),(278,623996742093032378955101233304),(282,1080969474423906368),(283,1080960127635415152),(284,206724829847640),(285,42041866001037801945573255111393910899),(286,42041866001037801945564238015393366131),(293,1135039612349292697),(294,596754805902705669437358473249),(295,477899263283174577329709195294),(296,1013393482733314071),(298,8265010626614467502110),(301,1085491218274820249),(303,13959880839),(306,8633913987295756763182),(307,1425454),(308,127005405601927),(309,111834936455214295537082418),(310,1425511),(312,102816485367922),(313,873801144329126022),(314,12550856818),(315,8892312533805926981663),(316,837769598330101906),(317,819754100241612915),(318,1139534411521564817),(319,136902151069856),(322,284755831075917288663650066470),(323,344404969882604958582643842800734261493792),(324,2821381867769869709633478734665707883153801248),(325,138554237477079),(327,873801141309194354),(328,93702598165047054264844334),(330,8892384594704136921103),(332,102816619511959),(334,8892344071654682927264),(339,1837523629186318408),(340,1581239),(341,76472638732915663712092354),(342,16108011676),(343,1053963823471001798),(344,1139547610627752038),(346,123708078530713),(347,107213860454534),(349,1139534415279685789),(350,1551071085004670300006926315432040061199144667152931618847),(351,1040433776624935001),(354,11437373171306854801439),(355,5030609577710694396702216937537567),(356,1139543210634789040),(359,129206576210059),(360,6711361570),(361,614090801749844775826272550943),(364,9664471073),(367,1139539913039478978),(368,15200626076826783178769),(369,139103993340123),(370,1042382087327481035551121268767),(371,864778000075456545),(372,878307491057958945),(373,129752976039966),(375,9335137978771412787357),(377,42041723999409055072401728394302300307),(378,8523409193480704573634),(379,76473708761182572614697112),(384,1139534414742806685),(386,132506923409602),(387,1139531116678127810),(388,7933045819780531167379),(390,1035952173807517870),(393,11437526309087280939033),(397,8892366589104003563718),(400,76473708756678420748140659),(401,1058472921126363330),(402,8892339571353455935521),(403,8892344074403326468127),(404,1053937979980242959),(407,127007150645393),(408,129207314882761),(410,129207717552285),(412,129207314866323),(413,136355549888632),(414,106391228158818840012849184),(416,9150666047630171045977),(420,1139539913509396685),(422,8634116660276319305863),(424,1008913531800780833),(425,1053962173263995018),(427,123709286916290),(428,1892466),(430,76472823227371948303720478),(431,9335065930524633211074),(432,123708078497937),(435,1085494518957334697),(443,596754805238559823592804253838),(444,8892267492317867663502),(445,38884462587106755805761649639718060063),(446,343034868247666395577739076552686018232351),(448,9335174021314072215746),(459,1013429227600052418),(461,9335065929973467701393),(462,1085497268072161425),(463,1085491219483205826),(468,1008889883777048600),(471,106115422748786),(473,129207314866290),(475,120410684416114),(476,1121520016837673154),(477,963886882650996851),(478,1013429226861772953),(479,76171514199766512648683714),(482,131956832157786),(484,10671104033),(486,9335137998014409965762),(488,8892344074404871291040),(490,1085491218274975904),(491,14564114486),(495,73752592536779443454320793),(498,76473450479742294186164418),(502,8670983144970735247554),(504,8892384605702140387536),(505,995415927595483293),(506,1121515617918664857),(507,9187491979034602586306),(508,896316391606640786),(513,12986944724889504055321),(517,1121520016837714114),(518,120410550649032),(524,9187564039927376658592),(525,9335110970919087521945),(526,1085491219684401312),(528,13087531054),(530,1008905832937685025),(531,132506252296334),(532,1117015867454570648),(534,1761394),(537,8855306451825036828784),(538,963870386419859479),(548,9335038901779036651634),(552,10738720814),(553,9335038905077705801922),(554,139104395944141),(557,131956832125067),(558,9187491980132570366109),(563,103367400765086945107173401),(569,1085463728604979342),(570,986405979695833203),(574,139104396075125),(575,74962256122552785749344400),(576,12550840467),(578,8486515703133926670497),(585,194620672491619),(586,129208120270962),(587,74962403881174953736159346),(588,1859799),(589,15705333875),(590,1139547060938580083),(593,846816880043695580120248672326),(594,126458870366255),(596,626471715477224913887389417666),(598,1139531116678119623),(602,1139543212648169648),(608,846816878936697266070224044054),(609,1058446529491361943),(610,100067303481398),(611,581901642010754669268970922014),(612,792358098593123057195991621664),(615,1139534413803561113),(616,9187564044322805768351),(618,16175079619),(622,614091105900306089425457660072),(624,9335106470618532085968),(625,284755528844462396551161184281),(629,121510599155912),(636,128658296782878),(637,35560540677029360042707556189195206686),(643,626472621581127163719884112029),(644,990879889623326867),(646,1139543212648046767),(648,126456051449903),(656,1751961834812653614),(658,95668115750942),(659,8855446083206707806350),(660,36574175444400737622622240),(661,1053944579668435079),(662,126456052432950),(669,12214255649),(670,70730646787499860863950945),(672,1117016414861107254),(676,16443531378),(677,846825948315481241548315213846),(678,36574175444400187866800160),(679,15235440754),(680,1824007879146070022),(682,14698619093),(683,123709823385745),(684,1842004685469507590),(685,12550774830),(686,139104664330354),(688,450392400612024326),(692,1139543212715163824),(693,1135043461982355571),(694,1085489020795371696),(695,2039922),(699,1139547061005746291),(700,8855256894083166822423),(701,1499250),(705,1117019165787865203),(712,129208119844999),(714,8670987648569288564911),(719,846798140586493244266087374903),(720,139104395829424),(725,14315123814493300858897),(726,1035945575596540038),(727,450407795184123927),(729,139103322202307),(730,129207314817224),(734,873801141040594990),(735,132506721984657),(736,3449143),(738,3547423),(739,1860050425496748082),(740,119859854139423),(747,3383583),(752,1040431573171953687),(753,123709756276893),(756,27112800290),(761,3350823),(762,3383599),(764,132506654679185),(765,34760233285634986286137366),(766,123708011618457),(767,1013426478418247825),(768,1139534413803282585),(770,3547447),(776,8892195421527541555231),(777,7158201487945633071137),(779,8892344074404938547394),(780,138553566183577),(781,1135030262004056097),(782,68010231800598452325449761),(784,1013430327178707104),(786,583961764442307556406043194347505435484182),(787,986393883255758912),(788,1085491218207858847),(789,63774047033422727061168142),(790,284755528881373903497283764246),(791,3514711),(793,3383643),(794,4868308189156528697426565730140182),(798,711649014735487006),(801,3514721),(802,1035908187906162790),(805,1080944184179867760),(808,123709018079374),(809,1085496717980950733),(812,1116972981198831736),(814,1135030811894071408),(815,3416435),(817,5030634339837428236495667240501419),(819,15705358563),(825,2040035),(826,1013431426891784386),(827,9150639008432972570679),(828,3383667),(832,130307833077937),(833,12618090910408166268950),(839,8523382166933459837070),(846,1080990369036328991),(858,12987016787981905428497),(869,132505379938498),(876,67706930159792552986853409),(879,810744701695393960),(883,1135043460573347929),(887,132504104591520),(898,8302021233650899099801),(902,36573843362474465589395478),(905,9187491972985744785565),(906,1085473625149415595),(912,864771402066083904),(914,623996742093032377856596467912),(920,98967590625448),(921,1008886590141939808),(922,7158178972145177116786),(924,131953878057007),(926,71032472414028946530689139),(928,139104395993293),(934,15436898419),(935,139102986346610),(937,1058442131310518414),(938,14362820694),(940,1139540463198052466),(942,118210050777247),(943,120410080870557),(944,626472622171585114112280559810),(946,1139540462795399282),(947,8892375600152152965314),(953,9187564039927309549728),(957,1139543211574140983),(961,139104932954226),(967,9150593984536695742522),(971,837768498281513018),(975,120410080436338),(983,131954280759343),(987,120960977100914),(991,1139534413803233425),(997,1035948325181456589),(1004,76473450457220447221768386),(1013,1139540460647653546),(1014,871584749544235018415329902624),(1018,9335169526511208865992),(1022,873801144329429126),(1026,8302030247998388715677),(1029,1013431425616593053),(1030,1080990369037369375),(1040,129758144094347),(1042,1116978479696126039),(1043,131951999467550),(1046,129207314342035),(1048,1035930730847658123),(1051,1139543209829310579),(1055,626472622171607639805522198643),(1058,76473708689116182483411059),(1062,1139543212648177864),(1064,9335137998014946754736),(1065,12550840434),(1066,16108011694),(1067,1035947773545725983),(1068,9187347845152077373612),(1069,9150621011629736509529),(1070,326706632784777954285952322915054397947934),(1071,9150666047626010296409),(1073,9335137992516784636064),(1074,129206374768782),(1075,129206375014545),(1076,8043645194136902647841),(1078,3449209),(1079,128658297061440),(1081,1017928977057464434),(1082,36574175471427282584936465),(1084,121510599196814),(1086,4464580488031405129753),(1087,10671538315),(1088,8855473062466563088465),(1089,8855148803293056737310),(1090,134704940097693),(1091,105563720744993),(1092,129207313866835),(1094,15839617219),(1095,8892380109248801398926),(1096,873801143792361606),(1097,106114953076896),(1098,13959225359),(1099,616566985831266862540575539394),(1101,986405979695497331),(1102,87971601784967),(1103,98967926169768),(1105,1121520015294079133),(1106,8892344067806392090784),(1107,626470506330017337229587062898),(1110,11437526296992653131814),(1111,12618117929805699014681),(1112,10551974489564368805902),(1113,139102516387954),(1114,995401077208334400),(1115,1139543212648366288),(1116,1013430325702033565),(1117,1139543212648317130),(1118,12987052816778589241376),(1119,9335137998014544224450),(1120,132506252411040),(1122,1139544862318362829),(1123,11745362079),(1125,9187491972986416152736),(1127,2892097),(1128,9335174030111171772610),(1129,9187347846251589001358),(1130,1085491219751575712),(1131,29319845736440270149992480),(1133,138548264124550),(1134,98967590600871),(1135,9187564032779477336240),(1138,9335137985368885313693),(1139,1085466478256726191),(1140,15101288653),(1141,16980336845),(1143,9187564045424532234434),(1144,129207314694286),(1145,8670956108524597166144),(1146,3383607),(1147,240186664156269352916145717279),(1148,1445686270402805782),(1149,131956831944768),(1150,8671005642625087955083),(1151,3449175),(1153,123705729720462),(1154,3383639),(1155,1013431426153185422),(1156,16926990841650492131688462),(1157,106114617548960),(1159,1139543212648366280),(1160,9150593984536427307062),(1161,284755528844462396549617623062),(1162,10738720907),(1164,9334921798841869369497),(1165,16913399855),(1168,96218006151307),(1169,87971601784979),(1170,15237528551280588808214),(1171,96217938968715),(1173,11745353878),(1174,132504104665263),(1175,1040431580085157911),(1176,8302030243596516327454),(1177,614088989948012807706455048344),(1179,132504104575136),(1182,1035945575462789254),(1183,8892344073853705912473),(1184,16108011715),(1185,131957100101662),(1186,9335137989766931824821),(1187,9150593986729276547159),(1188,8486484121853924925523),(1189,1058470171944370350),(1190,1080992568059584543),(1191,36574286205931623916429337),(1192,131957100298294),(1193,9150670557827942449320),(1195,869290946692645017),(1197,16108044462),(1198,1013397337870090382),(1199,128657893621807),(1200,128657894260832),(1201,1085494518286459016),(1202,1058466323519602882),(1203,127007552815239),(1204,15772114990),(1205,11806208971939372072977),(1206,14698496083),(1209,12550856851),(1211,139104396075184),(1212,118211057139847),(1213,1794243),(1215,127007150432391),(1216,1135037413930401964),(1218,12550873269),(1222,626456298684318981464989507721),(1225,36573585072016539659739153),(1226,7651115062),(1227,1013430325702025373),(1228,1013428676434591901),(1229,9150598470542459920441),(1230,8633913992245169733770),(1231,12550594707),(1232,8486322025257252348046),(1233,1116976274834137143),(1234,123709756268701),(1235,70126220951338424229871793),(1236,8892344074404871372994),(1239,87971601760391),(1240,129207314727054),(1241,139103724642491),(1242,792356587177400500631468638240),(1243,1139543212648317098),(1245,111062486999175),(1247,16980426947),(1248,1139544862318485724),(1249,7084369466306188484638),(1251,10671538311),(1252,123707340349593),(1258,139102919475357),(1261,131956831862838),(1263,96218677321870),(1264,1053962173532438726),(1265,11208482951),(1270,1135039612953632910),(1272,1085497268072218825),(1273,8892398125847408066731),(1276,132506252443864),(1278,132506990280849),(1279,15772377298),(1282,1116998272919207993),(1284,1013415480080457792),(1288,132505581207753),(1290,114362498277535),(1291,1139532216458084546),(1294,87421711753363),(1300,111063963394207),(1301,132506252296390),(1307,123709823721632),(1308,139104060383445),(1310,114362498146449),(1312,15772115083),(1313,123705729687699),(1314,129207314809030),(1316,6715263390866586460175),(1318,9298244509318241820880),(1321,9335137998015349399721),(1325,1139543212648308893),(1328,7626978365443625745080110658355225),(1329,9150670557827942711496),(1333,139103993348301),(1334,10738720913),(1337,9298244509318241714379),(1339,26599578134303431016497166),(1341,1139543211977171160),(1344,1013430326641533073),(1348,15772377181),(1349,134703127896224),(1350,130307229155533),(1352,66196141545404274179309590),(1354,1139543211976966304),(1355,139104060121269),(1356,72543814259587258091036815),(1358,1058472370632261837),(1360,1139543211507392713),(1361,1008927827197239452),(1363,11437373169657520209951),(1365,123709354016928),(1368,129207717552333),(1369,123708816728209),(1370,8634112172069787893931),(1371,596758433233301074223644999712),(1379,579425459774628592790428778690),(1380,128658498601161),(1381,15772385499),(1384,9298240006267967594700),(1385,12618009843415447429145),(1388,1139534415279677597),(1392,12655605966224877092920),(1395,10551929453568162258958),(1398,139104396075228),(1405,132504104468625),(1406,1053962172860842122),(1408,132506990485703),(1413,139104597450987),(1418,72846414644862741695029414),(1419,106114617442449),(1420,1819510327638024198),(1424,106394769969700992501547040),(1425,15772115117),(1427,9298244509318174605513),(1428,9335137998014946812064),(1431,132506923581645),(1434,123709823656081),(1437,7084346957107501006992),(1441,128653061840920),(1442,139104396075101),(1444,8486322025257252274310),(1446,1121528813467656352),(1448,9150449853955188408377),(1449,10671595665),(1450,981884778284761119),(1451,1135039063265132763),(1453,1035947225669828810),(1455,981886985562406943),(1456,103375185313602399407587400),(1457,1008911880251703329),(1460,9335174030106943537182),(1462,14429708423),(1463,896312544523829383),(1466,120410080764051),(1469,106115221364881),(1472,106115020095641),(1473,1008911880251736097),(1476,299615645461891771489036132384),(1477,109413622153383),(1479,1008911880251637793),(1480,1020135437826175646525613670425),(1483,106665178562719),(1484,8634058120078233428106),(1485,1139533865859899488),(1487,936844940431966343),(1488,19647073926779507122053142),(1490,873796744135131270),(1492,16107405415),(1494,7158124910807975280774),(1500,129207784661162),(1502,132506722246832),(1503,11437499272096421175334),(1505,16108044444),(1506,139103657795805),(1511,963870386017198219),(1513,8486511180284925698087),(1514,132504641192071),(1517,16980336853),(1518,72846267097936696846835846),(1520,127007552954503),(1522,1049465171377447046),(1523,1035947225669755014),(1524,136905372827849),(1525,9298240006267967209642),(1526,12617969311018801094687),(1527,106115020071065),(1528,9150553421901131235448),(1530,26296202859679909463449614),(1533,788217906391621767),(1535,873801141846098054),(1538,810742502202261534),(1541,869294245697290393),(1542,864790096045736000),(1549,9335169526511208620205),(1552,96217938993287),(1553,869294794446463030),(1555,126453501255696),(1557,96218006151313),(1559,869290946826862735),(1560,138551418429599),(1564,1135028616763613340),(1565,9187564039375808626784),(1567,9298280541963685331113),(1568,623994626140594960057253593254),(1571,96768768532615),(1572,8892141388779454971934),(1574,1085496717980590253),(1575,1013431425616298014),(1576,8633913992795529773222),(1580,9298244509318174744777),(1588,131951998918686),(1590,129207314808974),(1593,9150404799260976144438),(1594,1117024664621293736),(1596,1117015863091470423),(1597,1117015867252736089),(1598,12987016787981636984849),(1599,1013416029836263454),(1602,106115221545133),(1605,1085491218744606873),(1606,8892199937224012447774),(1607,127004197142558),(1609,128106460790951),(1610,1053962173062168714),(1616,990891434562527385),(1619,711654513233231905),(1624,76473708761182573151494313),(1627,136354877866031),(1628,76473450479738993033724076),(1629,106115221414045),(1630,132504641331335),(1631,58639654547857848767987850),(1632,72544220155519118771216528),(1633,12654984380961251581974),(1636,139104597319837),(1637,114360954577031),(1638,36574249186331140179812377),(1639,1116991675178483832),(1640,1058472370631721099),(1645,131956831895610),(1649,124806650757288),(1652,9150548930945954291766),(1653,1085496715295563834),(1657,103367622207080622914215958),(1659,128653464035358),(1660,8671005662968670716104),(1661,11437499272096421175318),(1664,1053941280395296874),(1667,15705358383),(1668,119857371906107),(1672,1139534415615557826),(1673,1008893188151312417),(1675,1035926881885814886),(1678,9150620988537844391975),(1679,9150670557278186627245),(1682,11437373169657520111647),(1683,284752808613717738307371589654),(1684,7932973744041330139274),(1685,131956428595296),(1686,131957100642400),(1687,1008926175781453855),(1688,2398328957001978265617),(1689,70730646931614499184394399),(1690,65289705903524282327285908),(1691,284752808613717738307371589657),(1692,16108044518),(1693,1053969871657287846),(1694,96768768680071),(1696,1116992773615525945),(1697,127007552839815),(1698,16913350703),(1699,96768768655495),(1702,100617126535303),(1703,129207314808967),(1705,1085496717913841799),(1707,131957100331066),(1712,1035951624051933389),(1715,96768164479022),(1716,990898033041604765),(1717,128655074705455),(1727,8597218666330316988586),(1732,16107405359),(1739,596758430909011320936241496096),(1742,42041866001037801908814890898667618460),(1743,1053968766440915078),(1745,1008893188419813409),(1746,138553096355871),(1748,119859250954271),(1749,138553095315487),(1750,596758430023418982762189094944),(1753,1523770),(1757,1117012566838542367),(1758,16107659376),(1760,126454440779806),(1763,113643491624268673533354039),(1767,129205704016046),(1771,128658297323616),(1773,16107405419),(1775,7969808679346279465096),(1780,1080990364205138054),(1783,138553096355998),(1784,1053962172861079694),(1787,981883686357368922),(1792,1080983764853022751),(1793,1080983769819512863),(1794,9150422813660022513722),(1799,8633940996796946661425),(1804,1139543212715286722),(1805,8634085138376321482785),(1806,8486511163792654278743),(1807,1134990678645547041),(1812,136355549855864),(1813,16913399911),(1814,132504104444049),(1815,16913317935),(1819,131956832206944),(1822,16108044335),(1823,15704973359),(1824,16108011567),(1826,1058470170803527819),(1827,1035947767908229151),(1829,1540347076943732806),(1832,13288718417),(1837,15436316719),(1838,9335137989217176010933),(1841,788217355763269766),(1843,74961702814824861019668632),(1845,8043492068451037167649),(1849,8634040080387332194393),(1850,1085494517279613087),(1852,16913400038),(1855,16913350886),(1857,136355147202680),(1858,1008893188419747873),(1860,16913400042),(1861,128658297012282),(1862,15705358492),(1863,128658297274458),(1866,8707921663066107158703),(1868,8486367051903113371681),(1871,1704131),(1872,1008911879848984609),(1876,138553565913247),(1879,1139542662892445808),(1885,16913318062),(1887,74962293200719308108988614),(1889,1013431426891710658),(1892,1139543212648169641),(1895,71032730740515120327417994),(1896,1058472920723079303),(1897,1139534415279964320),(1898,1135025314268897418),(1899,8633760840166997958711),(1900,72846414644858892733243558),(1903,93469629595694),(1905,71637525826843542858285222),(1908,1013428676904624273),(1910,129207314751630),(1912,1139543212648112304),(1914,76473708761182573486997698),(1917,106114617417873),(1919,96723215973969593341706272),(1921,1139532215182966941),(1922,864778000343957537),(1927,873804443132616861),(1930,1013416581336916125),(1931,7158178969948368552070),(1933,4888640139939974774716667128201392),(1934,96768432914478),(1935,132504104607790),(1936,1135033562148757543),(1938,1085494517749522601),(1942,1058466323385147527),(1960,7932964730244871307328),(1961,1400667868462891030),(1962,96768433053742),(1963,9335137963375833579550),(1964,132503030800430),(1965,581900130853547714323231867041),(1966,1116998822540869784),(1970,7084369463005371957271),(1971,9150404799263056519191),(1972,15839289450),(1976,8855446079355061403737),(1981,1597582),(1982,1008912430208385054),(1983,12987052816778924843040),(1986,102815008710798),(1987,132504104591417),(1989,139104932995288),(1990,139103322202322),(1991,626464155262989654142744985622),(1992,36574286124867380379582496),(1997,9150449851754554531870),(2002,106114617385105),(2007,132506252042379),(2008,9335137998015349252265),(2009,9150296712869919252510),(2012,97318255845422),(2015,126456722620463),(2016,9597673518),(2018,1425515),(2020,8486466155290681467022),(2021,12282224775),(2024,131954281111616),(2025,128658296733720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d40a38325025d 0xe446a186d916c6 0x2645c18075171e 0x54c69582c7026e) (w 0x45409b82c71c36 0xbce22a82f2858f 0x10dc18580570c55 0xe0c22b81c106de)) (q (w 0x1eea0e0c303068a 0xd3439086d305e6 0x1d424d857f1f8a 0x4543d987a70132) (w 0xb1c3d98fd1058e 0x1d52163c359022a 0xcc7bf4325885a 0x3b0a019c0dd0802))) (q (q (w 0xc9c62c844f0dae 0x221c0a388b8864f 0x1b8a1a1c13712f6 0x19c453043459502) (w 0xb947e2860d044e 0xb963d0879b0d5a 0xdb6693889517e9 0x281412882e504c6)) (q (w 0x21141de8755040a 0x29ec4d483d707fa 0x113403a838d08aa 0xb1c08a80990b66) (w 0x4546ab82e58afe 0x182c70789b486ff 0x2f0c47a851502f2 0xa8c1a68cfb00be)))) (q (q (q (w 0x6c406e833b12b6 0xb942be875506fe 0x15fc04c807503a6 0x1a3a172c2c7022a) (w 0xb941ac437f80de 0x1baa1c2c7a305cb 0x2e44363438785ca 0x94414988f5109e)) (q (w 0x98c1c3825b140a 0x27e41fe83d7070a 0xe3426a8c591d86 0xb9416381150132) (w 0x4541728e890afe 0x9441b642e586b2 0xff41de8755140a 0xe3422a8a7b1352))) (q (q (w 0x1db43c482630f4e 0xb1c226857f05ca 0x4543d98fd10132 0xd6417287bb05ca) (w 0x74c1938e8884a3 0x4541638251028e 0x155c17340998132 0x235a0e9c147056a)) (q (w 0x1d543c783a719d6 0xd2c3c8833f0b02 0x9463c9874d1176 0x2a5c05f804b0861) (w 0x1ab40d98d2919d6 0x6c1218249043e 0x182c3198da912ee 0x1dac5a882bd0992))))) (q (q (q (q (w 0x1c6c3d0879304a2 0x31344db87910f2a 0xf3419f883f1042 0xd2c5978501111a) (w 0x6e04c874d1176 0x9c03d8bd51de9 0x20fc09388070ff2 0x22ec1a58501111a)) (q (w 0xd2c5aa404b8e9a 0x12e025874d1176 0x23d445681bb0ac1 0x201c3ff84c90c16) (w 0x98c093872d0ff6 0x22ec1a5801b0096 0xaaa00dc0990e9a 0x26407e404b9422))) (q (q (w 0x3a0a05fcdb30036 0x7843be42518132 0xed403d8d9e83c3 0x1b2c25689d506e2) (w 0x25ec03a83071d1a 0x1d54155c74d061a 0xaf60f082a306f6 0xe8c06e84011f1d)) (q (w 0x1b844ea875508b2 0xa8c15e851b0556 0x1d34186853d03c2 0x36cc05f82510132) (w 0x26400d8dd70036 0x6c04c880c8037 0x1d541a08e4a817f 0x26c44bc84530616)))) (q (q (q (w 0x25c11b864b1dda 0x2b2a128c34b00ea 0x1c44d42bd88b2 0xb1e1a580270b02) (w 0xb9677685b518d9 0x285a183c097046e 0x37a456583b50612 0x153442d87551e5a)) (q (w 0xa8c18385170a52 0x21544bd82c713b6 0x1d43a683491c52 0x6c04c80bf1c6e) (w 0x6e04c801b1a72 0x6c3d140bf9b4a 0x353c2978d4c858f 0xce41034307804e))) (q (q (w 0xa8c1be87551e5a 0x13fc183878700ea 0x2fc186834b09ea 0x2643a6884f058e) (w 0x2fe00d88190036 0x2fc00d80991cf1 0x6e04c801b1cfe 0x2fe683853d04cd)) (q (w 0x1f7c3a083cd013d 0x213c04c801b1d06 0x1af204fc0991c52 0xdc2103c6e104b6) (w 0x3bd410f83991602 0x26dc280888d10a2 0x6c04c874d107e 0x113c3318bb8858f)))))) (q (q (q (q (q (w 0x4dc1c6874d1bde 0x6c04c82c70dd6 0x13545a18206858f 0x3a3c1d18f8c860f) (w 0x344482812707ce 0x27e41fe838d1722 0x1d547e980d1978a 0x135406587d9077a)) (q (w 0x3a2c5e2838d13f2 0xb1c04f801b0132 0x27e04c82c71cfe 0x34e466d82e30d39) (w 0x6c04c809f1cf2 0x49c2ca87aa8037 0x20fc3d389771dea 0x26400d87890e9a))) (q (q (w 0x27c04c886e813f 0x6c47d801b0f76 0x32c4453401b8132 0x17fc51b8e66813f) (w 0x118c3df80a302f2 0xb1e36583708147 0xc267c689d50db9 0x2e6a103c207101d)) (q (w 0x3741924327889a 0x22dc1968a62864b 0x14ac13343498a02 0xdee5448f7e86db) (w 0xe344f68725084d 0x25dc121879686fb 0x336c00d8c1b0426 0x1e6428f82671d16)))) (q (q (q (w 0x27021c2c7a30132 0x3bc43658f030aba 0x84c66782431d92 0x1d6430b43878fbe) (w 0xe1c374438b978a 0x3a0c28f82671a3e 0xe1e41c884f1c52 0xe56133851f1c8d)) (q (w 0x84c4bb82431bed 0x9244fe4243824e 0x6c12183848733 0xe1407e80991836) (w 0x2641c283950132 0xf9419b876081fb 0x3da43ac838b073e 0x1a72121c4e90a02))) (q (q (w 0x369404c838501fa 0x22fc580831a81fb 0xd2c216850105be 0xe8c2a984968637) (w 0x1d3c7c7858d04f2 0x89c22086710f6e 0x1d540f284010066 0x2fc0f0842d0546)) (q (w 0xef41834033826e 0x29ec3aa8d6101a2 0x8140198dd7085a 0xc6c333830d1836) (w 0x2641c2838700ea 0xce00d80fd12f6 0x9442a6857b13b5 0x38dc1bd863f120a))))) (q (q (q (q (w 0x34e4216875505c6 0xe1c4bd803310aa 0xce00d80fd0132 0x15ec3c382a30589) (w 0x2fe1bd86470c0a 0x2fc40c83350dd5 0xcc73f83b30eaa 0x6c04c838701fa)) (q (w 0x1ec32c4033870a 0x1f7c4ff88f1076e 0x1e9c47840bf80ea 0x3f4019801b11e6) (w 0x6e04c803310de 0x1efc6d24033824a 0x1e3434386ad01a3 0x1ada07ec14b029e))) (q (q (w 0x49c3e1886901a2 0x4dc019814b01fa 0xd8430840338036 0x92c36340d1826e) (w 0x51c193813081fb 0x4dc06381371706 0x49600d803302a6 0x49401983430035)) (q (w 0x24c0ed87ac8067 0x1bc1248473114a 0x147c308839104ce 0x1e9c3dc87b111f6) (w 0x26400d81470066 0x1564153401b826e 0x32e410489768067 0x6440c74093936e)))) (q (q (q (w 0x99a092c2970246 0x98c092414f8202 0x63e0c08620824b 0x1b3a0c8c2a916bd) (w 0x1b3a0edc7770a82 0xaa409c84350242 0x12fc76c41e5826e 0x18fc23d83750a72)) (q (w 0x3f1412381e50bae 0xaa4488877f12a2 0xe8c5b041e588da 0x1d7c4ff8623063a) (w 0x4e406d85590d9e 0x191c31f85c5120a 0x12ac0f2834b06f6 0x24443c287170eaa))) (q (q (w 0x190206dc46d0552 0x22f4266829f023e 0x82c1ba8535125a 0x91c1148379040a) (w 0xaa43bf89511f8a 0x244406d805711e2 0x1d415487710f0a 0x2c6206dc46d0eaa)) (q (w 0xc7c01483550372 0xfa423d8477074a 0x762014ca770472 0x14747e28029125a) (w 0x47e23687550002 0x4e653b888908ed 0x12442a383a313fd 0x14842d541b99296))))))) (q (q (q (q (q (q (w 0x1a7a0ecc4790d6a 0x2b2c22081d91f4a 0x31e41ff81b90422 0x13a41bd882b0272) (w 0x23fc31f80bd023e 0xa7c32f886d0b82 0x2fd42ec85db0bae 0x37423684ab15ce)) (q (w 0x47e06d82630eaa 0x31e4220856b07bd 0x2f6c37481ad07fa 0x22f423d84790762) (w 0xdd43658643040a 0x91c1bc86030452 0x2eb40da8097017a 0x3f1428a834d133a))) (q (q (w 0x11b403a82a90002 0x15c7bd88f11ef6 0x36e3aa80db023e 0x258208fc2a903b5) (w 0x3b5c42041398202 0x17c1c68b148373 0x6e47e28515069a 0x1d4474897b0e0a)) (q (w 0x176c2e080bd036a 0x47c1318ae717ea 0x17e06d81390eaa 0x3f14194838d0689) (w 0x5ec2f141b992b6 0x2fb41d183090dd6 0x6d405e86030c5e 0x47c03a81b9133a)))) (q (q (q (w 0x36c3aa80570272 0x5ec41241b980be 0x6e41fe818f0c42 0x4e402f80571ef6) (w 0x29da02fc75501b6 0x151209cc0dd12da 0x4e20c7c34b12da 0x98c5fa88170b0e)) (q (w 0x4e44bd82f48273 0x176432f8acb031e 0x4e61a5826315ce 0x17c09c805705c9) (w 0xd643aa80db023e 0xa5c29f858880bf 0x3b6429c81b5099a 0x170431f88bd06ea))) (q (q (w 0x29dc2ed85d710da 0x36e20080dd15ce 0x8a4102877b0f45 0x1dac03a80db00ae) (w 0x3f146ab82470552 0x21f435640db8f36 0x3b640c084cd036a 0x1e4c1c683d5177a)) (q (w 0x355c7e2824701b6 0xaa43b5878d0f36 0xd2c2008a9081b7 0x1e4c17a843a8273) (w 0x1e3406d834b0272 0x1d54154876b01ba 0x15f402f87a106b2 0xc7c1aa803280bf))))) (q (q (q (q (w 0xfa423d8f7f036e 0x170447f863f017a 0x29dc2ed85d7074a 0xce20080dd15ce) (w 0x36e12389770f0d 0x23fc31f80290179 0x176c2eb886d0b82 0x31f2014c0dd15ce)) (q (w 0x49402e86030c86 0x3d4c14b405d8246 0x24fa010c0210046 0xaa45aa40238302) (w 0x84396805c817b 0x98c06e8029024e 0x2f4700851903ba 0x12ac2be846d0eaa))) (q (q (w 0xb84343402180be 0xe9c5f68efb120a 0x1dac3c887550da2 0x1464133857d0552) (w 0x17c01080ed0f3a 0x1464701402188da 0x8601083588053 0x48435b82a501c9)) (q (w 0x36ec6d481270802 0x17606e846d0552 0x18bc1b8830b0945 0xa5c34886030722) (w 0xcc02b821900b6 0x49c39687fb100e 0x77413180dd026e 0x11b4154805d04ce)))) (q (q (q (w 0x1d5402f80210322 0x3f1412383788067 0x11ec1ba8aed0f36 0x241422080570c7e) (w 0xe9c341862d14ee 0xcc3c880ed0f46 0xaa43aa819101ba 0x15f4010846d00be)) (q (w 0x5ec499402186b2 0x141a019c38d04b6 0x36a40bd84631ad2 0xaa43e187f91012) (w 0x17c010805d824e 0x39615a8da8817b 0x36a42a98cc90f45 0x1d5407286ad129e))) (q (q (w 0x1e843c887930afa 0x8408f80bd0f1a 0x862b8835900be 0x51c55889650c41) (w 0x534034873c80bf 0x146404b88130c96 0x1d44a582f100be 0xa44ad82670042)) (q (w 0x25c5d6402984ce 0xfc03785151ef6 0x1d4080834d029a 0x2b2c22c81aa80d3) (w 0x34d2034c06916ae 0x27fc5228d130152 0xfcc1888331065e 0x2a6416834b028e)))))) (q (q (q (q (q (w 0x1d4c1bf83db022d 0x368c742806f10ce 0x2b2c0ce882d0152 0xbc424d834b12fe) (w 0x4dc0348075028e 0x2f0a034c0290042 0x8403481470bc6 0x17e4bd805e817b)) (q (w 0x1a60108069017a 0x8ac0e28c0b11b9 0x3ec122806f0ea6 0x2f60a387f9029a) (w 0x255c00982450dbd 0x4e0a3890b17de 0x253409b81270179 0x1447d2814c817b))) (q (q (w 0x8409b80bd0f26 0x241a05ec0690052 0x3960378b35071e 0x1f0c73584cf0c31) (w 0xad436840ed826e 0x1e3434381490d5a 0x1a409380ec8203 0x51c01480e50202)) (q (w 0x228a014c021017a 0x1a66d481270f86 0x2f67e2803f12c1 0xe442df84bb1489) (w 0x252c04382df0c36 0x2f46e781370696 0x3ea072c0290042 0x49c6978df71816)))) (q (q (q (w 0x27f42828147026e 0xa405e85f904ae 0x34ba076c0e50042 0x3b4072802105b2) (w 0xa401081470dde 0xe4425a87a281cb 0x4c3438257017a 0x1e4c368805102a2)) (q (w 0xa4010813701ca 0x2c9c761848a8027 0x5f402f838d09aa 0x2a546d54051828e) (w 0x8426a8051028e 0xf52028c0130052 0x51c080805f84ae 0xa400980510f1a))) (q (q (w 0xacc67140138042 0xa601f88108043 0x2042009c01306b1 0x2dbc5a440018002) (w 0x4c69c403f86e6 0xce4089875480a3 0x10ec1d186450882 0xd2c4ff805700f6)) (q (w 0x1df442b807511e2 0x4c15487cf101e 0x8dc478407b80a2 0x145c4a083c5012e) (w 0x144009812700f6 0x8aa03dc01310aa 0x1bc1a589b11f92 0x144009814d048a))))) (q (q (q (q (w 0x4c42a807b002e 0x1a72028c0131c6e 0x2422028c0510026 0x25e067807b9f0e) (w 0x6b464285730581 0x8ac0fd82050386 0x1d5404b80570452 0x1d413182a9048e)) (q (w 0x48435e81271d1e 0x1ea04bc0131d1a 0x48435e80cf04c6 0xde404a812480f7) (w 0x33c108805700b2 0x48435e809700f6 0x428d8e8d0d2e 0x4c1548051048e))) (q (q (w 0x4c15481e080b3 0xe24224405980b2 0x70407b822d0a72 0x48421687550ade) (w 0x146c7468e8f0f9e 0x400982a9024e 0x78402c8051048e 0xde202cc0130552)) (q (w 0x164037c39100de 0x3f1402882a9048e 0x12c14540598002 0x12e329897b0696) (w 0x160c21d83cf11bd 0x12e025834b13fe 0x91c154865312f6 0x1ee009874d00a2)))) (q (q (q (w 0x1ec093850d1011 0x2fa03dc05900a2 0x4b400e40958272 0x201c4a381210d6e) (w 0x36a442b872d0ff6 0x15bc2168755012a 0x164093807b064a 0x36a00ec01300a2)) (q (w 0x7402880590552 0x147c4a58856803b 0x7402c874d04ce 0xecc42b407b8026) (w 0x44a04ac0130a3e 0x15c21d83a30882 0x25e478834b13fe 0x2543aa851f10ae))) (q (q (w 0x1ec6e7801304ce 0x742968059003a 0x375a00ec2a90026 0x91c02540598026) (w 0x1d3432982a90f8e 0x12c04988188097 0x164009874d1a5e 0x162025c051003a)) (q (w 0x15c10e4059803a 0x1bc47889ff0d26 0x10b435c88170eaa 0x1f1c12381210ade) (w 0x164136807b8552 0x203c0288d2f0dba 0x760258013003a 0x2f4025c1470ddd)))))))) (q (q (q (q (q (q (q (w 0x33e202cc01d00a2 0x16fc42b8a45065a 0x5c0a6851f0722 0x7402c804b04ce) (w 0x160a025c01300a2 0x4c154807b1876 0x14469786dd04da 0x375c4078017028e)) (q (w 0x76009801d0096 0x12e00e80131d15 0x74028c01319b5 0x99c3d1804b0a1a) (w 0x4c00e87990a3e 0xb8c5468ad0803b 0x160a025c34b09ea 0x25ec02583f707da))) (q (q (w 0x1d3400e82a90696 0x11b402e404b8026 0x14400e8069003a 0x153c4ff404b8096) (w 0x4c1718d6115a2 0x12e00e804b085a 0x1b0418984b7115d 0x12c40640518a2e)) (q (w 0x91c5de404b8026 0x2594774832d00fe 0x2914565844b1d86 0xe3403a8d5318da) (w 0x4dc00e804b12f6 0x5ec54a8da480b3 0x7426a8da900bb 0x9b2025c0590096)))) (q (q (q (w 0x19a02cc17b0dde 0x19e178800b0022 0xbc417688bb0fc5 0x1ee4bd85c880d3) (w 0x256009804b1a71 0x122c73383371499 0x1074310877302fa 0x35fa011c38d0046)) (q (w 0x3b645de83790446 0x12c00982a9048e 0x254186801d071a 0x4e02580130cce) (w 0x254009805d0039 0x241c1b48b5a803b 0x1074460848b055e 0x746d4404b871a))) (q (q (w 0x1ec3c640138026 0x4a42f440138026 0x176416813e803b 0x26bc03c83f91361) (w 0x252c02e819d113a 0x1d415484510422 0x14042a485a280bb 0x231c04ac09300f7)) (q (w 0x36e0098710817f 0x2b2c2638c2f0a4d 0x99c58b85910c7a 0x1c2c28b85190e0e) (w 0x3961a5801300ea 0xb7c2808b011489 0x39607280ed917e 0x44a186ef1f89))))) (q (q (q (q (w 0x39600980e501ef 0x3ee4638fc50001 0x36c072810180ba 0x2e0412740e58202) (w 0x2c5c485888309f6 0x146438382670afa 0xaa4413870b0a2e 0x40600986ff0e02)) (q (w 0x44e0c486ef107d 0x1d5417584010139 0x44c3a684ab0afa 0x13a437f87010dda) (w 0x4c0c4870f0a02 0x45c3778524822f 0x39438880130202 0x3de00980f70026))) (q (q (w 0x32ec0e884331eb9 0x200c04e86e50882 0x146440983410e7e 0x1d5424e88c704ce) (w 0x3d4255857d0ae2 0xd6407a410189d2 0x40607b80e50202 0x1d3425c8111116d)) (q (w 0x3dc08080bf0226 0x3aea05fc0f701f6 0x142446d4101918e 0x27422086eb122a) (w 0x20243a484e90dce 0x3942be84ab0ae2 0x206407b857d0eaa 0x3dc05f810106b2)))) (q (q (q (w 0x3dc07d80f702ae 0x91c42c82dc817f 0x6b40ff40e5832e 0x2a2c58540f79126) (w 0x834529811319c6 0x44623e85428203 0x252089c18901b5 0x32342b440958a1a)) (q (w 0x2a647bd40038006 0x45e17d82f91d3e 0x2fc009811f8df6 0x1bec07d80bf00d2) (w 0x8207dc0bf0026 0x15c424e82d70572 0x61c1b583330996 0xcbc188821f0446))) (q (q (w 0x131c22c8a171dda 0x1c1c4bf863d1596 0x3ec28c851704ce 0x1c441a580750026) (w 0x2172010c0130e16 0x15f4364817302ee 0x145c38380130552 0x1c0438580210dfe)) (q (w 0x1cf2010c0fb0026 0x1464052864b00f2 0x5ac03a8cc104ce 0x1b82090c0fb0042) (w 0xa9403b41238afa 0x24142cf88070d6e 0xcf4323863f0c0a 0x1b44091875518f6)))))) (q (q (q (q (q (w 0x5840b581670a2e 0x3ec0b086e501f6 0x1af444084e280ef 0x15cc1e287551752) (w 0x5ac0b380770ae2 0x216a03bc0fb02c2 0x48403b41238afa 0x840b086dd0042)) (q (w 0x86009811f01f6 0x8403bc0131285 0x4861a6864a823f 0x5840108ddb0001) (w 0x21d2010c0fb023e 0x1a8c37086e90082 0x181418940418cfa 0x11ec31a8647096e))) (q (q (w 0xdd45cf411f8d82 0x20d42bc864b023e 0x31ec03e8041014a 0x116c42a8e290eaa) (w 0x5841ac842d0ade 0xaa4413816702d6 0x8601080fb0026 0x3ec01080131ef9)) (q (w 0x10628680928043 0x140437d80030e9a 0x1c1c28f81548007 0x18fc24885c6823f) (w 0x110423b80930aa6 0x2bb4200850d1616 0x323c2be82630eaa 0x841068f57023e)))) (q (q (q (w 0x4c38880130dea 0x1043a6807a823f 0x30c408f407b8042 0x2efa03dc07b01f6) (w 0x213c152858f0962 0x191c30286c71076 0xdda092c64110da 0x2022094c26700fa)) (q (w 0x243a09bc6c708ce 0x12e407685a71546 0x13a428080411ed2 0x3ec0b0807b1862) (w 0x13e4020c021023e 0x3fc496407b8026 0xaa407fcfc5048e 0x1ec0b380410002))) (q (q (w 0x47e010820d01f6 0x47c07d8c3100f5 0x10a44b182ee80f7 0x71446e857d0092) (w 0x3f14123826918a2 0x407d817302ee 0x1bec0c4807b0082 0x1b24010820d0026)) (q (w 0x48c63d40498026 0x1240b380fe80f7 0x10400080fb0552 0x1c44010c021041a) (w 0x8437540418026 0x3df407d804102c2 0x882010c01301f6 0x5bc07a40418026))))) (q (q (q (q (w 0x3b3a07dc0410093 0x3fe178801105da 0x241a07dc0fb0041 0x5bc1c78b3500da) (w 0x48e13f8bea823f 0xe3425a824704d9 0x298a09cc0130e0e 0x218c59483cd0726)) (q (w 0x4e6280813902de 0x3ec09c801309f1 0x5bc54a41498042 0x26fc07d80210292) (w 0x2a7402c846a8293 0xe3414e8aab0916 0x36e0a480da80b3 0x1e468b80bb0c89))) (q (q (w 0x21e4129805908d6 0xb3c555848b153a 0xa7446083d5126e 0x1660b7805d071a) (w 0x36c41d862904d9 0x1760a480fb0042 0x202a011c0230095 0x12e1e8880511aa)) (q (w 0x232a011c16f0045 0x5bc5a6838d11de 0x136c52640bb8226 0xe340cd8897090e) (w 0x2ec011811281b7 0x148c02e81350047 0x43a02ec02101f6 0xff43aa8435054a)))) (q (q (q (w 0x133c769857d0d4a 0x4c64786f50552 0x4c38782e30dfe 0x31fc05dc0130e22) (w 0x1dc009805d0042 0x133c463847e80bb 0x11fa03bc16f023e 0x1dc463816f0c32)) (q (w 0x73a03bc16f023e 0x7e413340fb8422 0x47e0e682668227 0x80a03fc21100fd) (w 0x84412c41358422 0x5360fb82668293 0x99a0a8c23f04cd 0x1f413341558446))) (q (q (w 0x55e120826680fb 0x99a0b0c21104b9 0x28a413341679342 0x5de4ef826682d7) (w 0x99a0bdc88f04cd 0x2eb4133417d9732 0x63e5fd8266830f 0x99a0c8cc4104cd)) (q (w 0x224413341ab9892 0x6e64958266836f 0x99a0e0ccbf04cd 0x26ec13341c3988e) (w 0x73650a8266838b 0x99a0e7cccb04cd 0x3a5413341d197ba 0x76e108883e83b3))))))) (q (q (q (q (q (q (w 0x99a0eec92104cd 0x1ff413341e5924e 0x24e108809283ef 0x2cea0fcced904cd) (w 0x30ac13341fb8422 0x80e1088ab483ff 0x99a0d9c1b304cd 0x13441334209898a)) (q (w 0x87646982668417 0x99a10fcc2104cd 0x130c13342239cea 0x8a669e8266844f) (w 0x99a115c62704cd 0xd9c133422d91ce 0x38e10880e2846f 0x99a11cc59104cd))) (q (q (w 0x20c4133423f9a66 0x9166a382668483 0x99a015c02b04cd 0x3c5c133424786f2) (w 0x3a607482668493 0x99a0f6c1ed04cd 0x398c133424b91fa 0x9461088328849f)) (q (w 0x99a12bc75d04cd 0x3144133407180e2 0x976309826684b3 0x99a0cbc19704cd) (w 0x84411e42699f62 0x2f610880bc847b 0x99a07bc21101ed 0x84411d406f80de)))) (q (q (q (w 0x84610882948477 0x99a090c12104cd 0xfc133426d869a 0x3960728266807f) (w 0xada133c39904cd 0x19213cc00b0022 0xc0204065802e 0x13e400987110026)) (q (w 0x83c01040038026 0xb6a13fc0030083 0x2040d081a302c2 0x9fa040c89d143a) (w 0x1cc66841618a3e 0x26c04086e08343 0x51c0b0880f14da 0x8413f8003022e))) (q (q (w 0xaa42c180948103 0x2560408021002e 0x26e3758a1d11b5 0x68470f8147113a) (w 0xc0a38a6d002e 0x25440c8021012a 0x51c5368002812b 0x51c07a40038042)) (q (w 0x2540c4808081eb 0x39433981228103 0x51c04a8081032e 0xb6440740818042) (w 0x20401080030a3e 0x428e827e8007 0x4c12a40038006 0x287436e40818042))))) (q (q (q (q (w 0x20204ac18f0e66 0x63c04d40418082 0x1c441ae81308103 0x8400981470d92) (w 0x204c53682d88137 0x146404d8021028e 0xb6440c409b8082 0x51c04d810115f6)) (q (w 0x2f400183590042 0x2fa001c0210082 0x1dc429d86f31846 0xe00982a90006) (w 0xc02e81470175 0x8445186c88043 0x1c2c4a185170e0e 0xa010c0030026))) (q (q (w 0xa020c02100ee 0x15c402040498092 0x2c2a010c0210092 0x2bb41e689310952) (w 0xc00981390e82 0x4c38880210a46 0xd6c1cb86fc8083 0x1a9451589f910fa)) (q (w 0x6040da8c93189e 0xf540fc84cd09ae 0xe3478f85370a72 0xaa427c87090a3a) (w 0x10401080030026 0x162009c0130e1e 0x4c01080030272 0x72c28180468083)))) (q (q (q (w 0x322c1de876709d6 0xe34555848b1182 0x27c41888ee2808f 0x11c73384d7010e) (w 0x2f8479280f701f6 0xaa42be838d0166 0x84020800302de 0x2a546a240418026)) (q (w 0x4c0b780410166 0x8a009c0030042 0xc01080130ae2 0x69c03387d28027) (w 0xc0d880030026 0x6c11040038552 0x6ec00e40138006 0x132430588f5177e))) (q (q (w 0x3b413386ff171e 0x1bdc37d87030dda 0x1bd43a681db0a02 0x6c7cd87070e1e) (w 0x76009828d0006 0x147c10981ab12ed 0x6c3838013003a 0xc00d87110006)) (q (w 0x8600188fa803b 0x574728885f08f5 0x70c6b38143007a 0x182c31f82d5045e) (w 0x23d40668cfa8047 0x37a400c82ad0046 0x38dc1518517014a 0x6e200cce4100fa)))))) (q (q (q (q (q (w 0x1ac42d802381d6 0x6441a854d0a52 0x36cc7208e370496 0x66151801d051a) (w 0x10600e802101ea 0x38a2023c15d08a1 0x3d440dc40418082 0x33ac23b40498006)) (q (w 0x183c32180471c0a 0x8c0c640598992 0xc3c9805908a2 0x92c024850104ce) (w 0x1d340ed8583002e 0x8e146801d0082 0x33ec02cc0c90371 0x182c47a802300bb))) (q (q (w 0x12400b82a30992 0x76c146824b0b06 0x8e00e80410e9a 0x92c0118bf10371) (w 0x1043a681db0b06 0x1aa011c28d003a 0xa342a68041885a 0xc2c4828e4a8093)) (q (w 0x3bb44d8863f08a6 0x1de200834b06f6 0x1814482804700a1 0x371c3388669055a) (w 0x42410f86c080a3 0x1dc4018051095e 0x37a4216806b0682 0x38dc02480a5106a)))) (q (q (q (w 0x8415180ff0046 0x7403e828d0496 0x86720801d041e 0x38a2024c0470dd1) (w 0x1c40c340218042 0x1de1a481cc80a3 0x8403385011c32 0x36b445e409b803a)) (q (w 0x248c02840bb8802 0x51c0ac83a9031e 0x26c0018fbe80a3 0x1ac05d84a4817f) (w 0x1404011828d085a 0x183c32182a30136 0x32dc01080bf0992 0xd241b840238136))) (q (q (w 0x56a036c39100da 0x74001806d0a3e 0x8601080230136 0x64011c0030f75) (w 0x30401140198042 0x8400c842d00d6 0x660108819051a 0x6204dc0210045)) (q (w 0x84427801d01ea 0x2fe76a81b88033 0x34c20180451efd 0x1bac02386c7024a) (w 0xa3405f806b0dce 0x3063d1807d0546 0x33603e842111e1 0x334404812d0211))))) (q (q (q (q (w 0x1b9c37580470d8e 0x20ec06080bf00d6 0x92c04d82a30042 0x84717828d003a) (w 0x30603e88f0817f 0x2fe01080bf1031 0x14413c811906a1 0x38ba072c24b00a3)) (q (w 0x2fc04d80e50042 0xc146801d0032 0x760a380948033 0x213c01080191031) (w 0x42c0c140198042 0x6c00c87110e0e 0xaec44340218006 0xe3403b4095828e))) (q (q (w 0x12c12d82f680ef 0x5aa04dcad902c6 0xec0b38a3909e2 0x2b64180895d06ae) (w 0x37a4372807d00ce 0xa341258517014a 0x3960b18450817f 0x6403b80bf0dc2)) (q (w 0x2bb472040778042 0x1de00c8077178a 0x63c09f80e10e41 0x1bac72080e4817f) (w 0x3d603e865c81d7 0x3de1c6807d0ca1 0x1bac291816301e9 0x64010807701d6)))) (q (q (q (w 0x1b1a00cc0771c5e 0xaf442b4021915e 0xaf470140778dc2 0x88403b85170dca) (w 0x1dc02382ac80ef 0x18bc4a48ad281d7 0x33ec18586031362 0x387415080d31a6e)) (q (w 0x15bc28b80eb0d7a 0xa3400c857300d6 0xc47d8cdb1c6e 0xf12075c07700fa) (w 0xc2c25989b10bf6 0x3dc42bc82a11a6e 0x20d46f4821f0d82 0x98c03e80eb014a))) (q (q (w 0x92c0018cdb11f6 0x1dc2b9806b0ade 0x1de720828d0032 0x2f1453583b90701) (w 0x1d3403380770032 0xb9c5598f0480ef 0x3ae04a84230772 0x1de00c80770add)) (q (w 0x3ac04a842305d1 0x3ae02386ea812b 0x1c203bc0771cf1 0x11740e9407181c2) (w 0x102c38940e1828e 0x221a07ac1631332 0x29ac46840e181c2 0x1dc3c687a301f7))))))))) (q (q (q (q (q (q (q (q (w 0x3ea07fc74d0032 0x76429b40fb80ce 0x4062818383068e 0x2062084c5730031) (w 0x1d3407d8711012e 0xa34084806b0032 0x3ec6f7807700ce 0x25e00c80770e9a)) (q (w 0x74427a852f0389 0x1f41a5828b18da 0xa8406980a08213 0x28609b86c70c62) (w 0xc3dd881901d6 0x15cc03580ff04c6 0x3ec04b8109051a 0x38bc03b80190e9a))) (q (q (w 0x6403b874d01f6 0x2e3a04bc0190ade 0x1ba075c14708a2 0x1be075806180c2) (w 0x25c037874d02e9 0xc14680770032 0x652037c0190ade 0x232c0c988971eb6)) (q (w 0x25e1c684d50202 0x135408088d11bdd 0x1dc037874d012e 0x271a075c0030032) (w 0x15cc49e40ff84be 0x3d40e68c3901fe 0xc3a6809701d6 0xee44fc88d1071a)))) (q (q (q (w 0x1bc00c84d50202 0x1be00c856f00ee 0x1d3400c817500ed 0x6600c856f00de) (w 0x1e22037c5010f05 0x1bda03bc00303fa 0x10040ef40978456 0x304075c70f0e02)) (q (w 0x306033857d00d6 0x1abc7b280451225 0x2743698047140a 0x1ee43d687ab0802) (w 0x3d603e828d0e3e 0x130207fcbcf03c9 0x33ec301862f0c4a 0x57c05281b90192))) (q (q (w 0x31ec07f8451049e 0xa340358047140a 0x89403541018472 0x404084c6dd051a) (w 0x13a403580eb01ea 0x45403b80c10956 0x15f4001828d0032 0x57405f40778032)) (q (w 0x15f400c40bf81d2 0x3ecc21a8f8e8183 0x1c3c0358463056a 0xcd437f83a70e22) (w 0x3422075c28d00d6 0x270c37a80eb0646 0xc00c81150e1e 0x3ae14680c100ee))))) (q (q (q (q (w 0x3ac03b80e50da1 0x406504823481eb 0x33ca085ccc319e5 0x33ec30186a30c5e) (w 0x1bac30086db00b2 0x350202cc0e50dd2 0xc8c02c89a3008e 0x6407580f50202)) (q (w 0x30403580770006 0x93c37d4059851a 0x1640058011002a 0x2e0018019022a) (w 0x377a008c0a91595 0x32844c6808910f2 0x3bc0a3804d016a 0x6d40d28284802b))) (q (q (w 0x32406f80151ace 0x43c388806501de 0x100401a80110dfe 0x2e3c5b18b830e02) (w 0x2c03284ab09d2 0x1bd4146870f1386 0xc00c81150dda 0x1c4423181d28023)) (q (w 0x6408a801104ba 0x2b62008c00b0006 0x114400840158836 0x2e033800b028e) (w 0x1ac008c8cf0175 0xd6280857d0992 0xa3438789c30e22 0x44264404d8dee)))) (q (q (q (w 0x13602687008023 0x1c4402cc08b15d9 0x296c388404d809a 0x6408a804d0d92) (w 0xd2026c00b0006 0x2d443d18035851a 0xa343c987a10f12 0x1de00580030032)) (q (w 0x110458585531f21 0xa342be806b15da 0x2fc50240898f76 0x1b4c3dc828d0112) (w 0x2c00180190f5a 0x88c7814089809a 0x3a4040408b95da 0x334050408182ba))) (q (q (w 0x1ac40c82630102 0x206146808b0afa 0x1bac15180350db9 0x1dc00580190102) (w 0xbba01ac089009a 0x8341348ccf0446 0x6401a86e9109e 0x1eb201ac04d0016)) (q (w 0x7fc75040778792 0x77403b8051003a 0x2c0018035028e 0x26c3d1401d809a) (w 0x1b4400e804d0016 0x2024069810a806b 0x1ac427805181fa 0x96c0258a05132e)))))) (q (q (q (q (q (w 0x12e14681630136 0x101c576810f1169 0x1de14686af1eca 0x182c040c8f500b9) (w 0x5a44cd80770992 0x15f41e6806b10c6 0x1bac236828d0e82 0x7401a804b0032)) (q (w 0x1ba4001800b009a 0x2c00180350096 0x3da01ac01d009a 0x7401a804b828e) (w 0x2c034800b009a 0x2a00ec7390017 0x43a01ac0030f5e 0x200a026c2a30b5e))) (q (q (w 0xd04424804d1d5e 0x1cfc41180c100d6 0x74005828d0a32 0x1464423401d806a) (w 0x76005801d00d3 0x212456c835f0601 0x33cc40140898dca 0x2694360857915c2)) (q (w 0x118c56c801507fa 0x1464151828d0dca 0x1464044806b1092 0x4540058c69051a) (w 0xd400e80030032 0x226a00ac00b00d2 0x2d1404e401d8696 0x12ac27480ed0f56)))) (q (q (q (w 0x6415f80030e3e 0x1a61a581bc806b 0x15f403580350f75 0x1ee400a828d0f5a) (w 0x1b4a01ac0030032 0x281403b408984b6 0x11b43dc828d0c02 0xd2c4b281f280ef)) (q (w 0x1dc3dd408b9562 0x1bdc01a857d00d6 0x6408a828d0f12 0x1ba201ac0150006) (w 0xa243c84077847a 0x26e3d1857d01da 0x132430586790221 0x124403b80a184c6))) (q (q (w 0x5404d80350126 0x2a600c80030016 0x2022060c3911479 0x1b9c375804d00d2) (w 0xa340358749105e 0x2a442780190afa 0xd400a80190136 0x2a540b680e2809b)) (q (w 0x1bd43d18069871a 0x2c0018019022a 0x2a600a804d0137 0x28604984910141) (w 0xa8c028c0510dd5 0x2842be808b00d6 0x2c00c828d0152 0xd60268035002a))))) (q (q (q (q (w 0xd43878069109d 0xc00c8115009a 0x1b7201ac0150016 0x2c02c83c90476) (w 0x640018015006a 0x1c441e488188017 0x6408a80350016 0x5404d800b8006)) (q (w 0xa8c0288064809b 0x51c05387bb0116 0x2c02680a7109e 0x6400a8035028e) (w 0x62005c0670006 0xdba005c00b06b2 0x3444243401586ea 0x2c2b88018806b))) (q (q (w 0x6622880c68017 0x50409f80711d41 0x9f2026c14703fe 0x3aa4228405182f2) (w 0x22e0058d3880e3 0x59204dc0bf0da5 0x2042050c00b0006 0x3fa053c5150a9a)) (q (w 0x48408480a9808e 0x250c19d80a7014a 0x15f403580030132 0x29e146808b0016) (w 0x1f405389031785 0x22c00180991286 0x43a04cc00b0142 0x262053c2a101a6)))) (q (q (q (w 0x34b2045c08b0ae2 0x250c00d8153012a 0x22c0a384510006 0x2c744800b0142) (w 0xeea045c00b1c7a 0x275409783d3016a 0x69c3e9409988b2 0x1ac7b2810e8143)) (q (w 0x1eac04d8a050afa 0xa3443782bf012e 0x6c37b87b90f12 0xc3d6800b0006) (w 0x26e1ac886e812f 0x25e001800b012e 0x3332044c7a70111 0xe340e6806b0616))) (q (q (w 0x224357886f0afa 0x1e24045800b051a 0xc00d86f70f72 0xc005809b012e) (w 0x25e0ae80988113 0x22204cc2ef1819 0xc00587b30a3a 0x3c741178ba08113)) (q (w 0x2c1328205036a 0x18f417986c88137 0x1bec045807504da 0xc00d800b0936) (w 0xe2417740b5851a 0x8dc25f8c050a72 0x22c106800b04b2 0x6c005849b0df6))))))) (q (q (q (q (q (q (w 0x6c00584f90006 0x142c4f040bf8006 0x11ec05d830b06ea 0x183c48286430946) (w 0x2fc11782d50c16 0x1845c780b50d92 0x13e42be82bf00d6 0xa343808f9b0e1e)) (q (w 0x22c04480030036 0xfe46f840b58016 0x814006807503ca 0x834005828d1eaa) (w 0x20205fc07d0116 0x11c05f40818546 0x182c16a822f1d1a 0x22474182a30102))) (q (q (w 0x2fe05a8db30016 0xdd405488bd0db9 0x8bc7aa8247040a 0x1ac305863f05aa) (w 0xa342be807d0102 0xa8c005808b041a 0x2246d980b5017e 0x26c05486e8819b)) (q (w 0x1ac02486c501a6 0x2fc066807d0afa 0x224045820d051a 0xc05a804d016a) (w 0x10d44928b908093 0x2adc28583bd0d4a 0xe342be84e107fa 0x2c045808909f2)))) (q (q (q (w 0xa347cd80491b66 0xc00d86fb0e1e 0x1340a38a94809b 0x22c001801b0df6) (w 0x394746404d8092 0x182c08d409b8016 0xe3403e8081048e 0x13404582a3051a)) (q (w 0x2260448db30092 0x1ac18583fd1a6d 0x266c0e684e10d8a 0x2a541c686010afa) (w 0xa34050809b0112 0x1246d9800b0116 0x124026804b009a 0xd6427c40498116))) (q (q (w 0x124001801b0016 0xb1c34087648097 0x3b7c11f8b8b039a 0x10841008f1d02ee) (w 0x834005828d00fa 0x12c045842d06b2 0x2c67b40498092 0x12e02480030036)) (q (w 0x27435f80971001 0x10c2be806b01a6 0xd6439d828d011a 0xafc37188410cee) (w 0x147c4af879b1082 0x2c0018d070a3a 0x302026c04b0092 0x2f402640898616))))) (q (q (q (q (w 0x1b8a026c0490016 0x14740508a9502c6 0x2c026804b0092 0x105c35f40498116) (w 0x33ec55380cf00d6 0x3a3a025c263051a 0x18c093806b0556 0x190c23b847b06aa)) (q (w 0x207c745804b0c06 0x15bc7c583fd0e76 0x12400582b10a36 0x91a025c28d0116) (w 0x11ec16a8375045e 0x180c47a86430c16 0x12c5b4807d00ba 0x341c001886f041a))) (q (q (w 0x15bc7c583fd1d16 0xa3404580490016 0x49c1058b688097 0x3d6429988011a02) (w 0x142c2d0838311d6 0x12c15086bf07ea 0x3a2c28d8f8b0fa6 0x21bc68382b11bae)) (q (w 0x22c106800b0006 0x15c4024404b8092 0x1afa025c04b009b 0x108c747806b014e) (w 0x2dc1fe819b0822 0x21bc1588e8b0a36 0x22c005828d0006 0x1242b7804b0092)))) (q (q (q (w 0xac2025c0490ae2 0x12400580290a36 0x2f1420c40298096 0x22c00580290142) (w 0x13402581470092 0xbf43b388c48053 0x12e01487a28093 0x39fa011c0290045)) (q (w 0x1f2c1df404d8052 0x2c026405d8d96 0x1b1c0698044809b 0x11c31f88bd1efe) (w 0x1f4151808100d6 0x213c388857d0dd6 0x134014828d1032 0x12c01180030036))) (q (q (w 0x8e014800b1a8a 0x51c01480030031 0x66011800b017a 0x6600c83590099) (w 0x6c01480710e21 0xa46a280190006 0x2e02685710016 0x82400cc2270371)) (q (w 0x4e69c800b0026 0x1bca011c00b0411 0xc00d800b0afe 0x15fc01140298026) (w 0x276a009c0130052 0x15d400940238016 0x7040dc40238046 0xa6210807d00ea)))))) (q (q (q (q (q (w 0x4e01185710025 0x6c2011c57f0a75 0x325449e40458016 0xf5c0f7404795fa) (w 0xc00d800b0097 0x824379404d8026 0x3bd2026c00b009a 0x9c7e08bd50df6)) (q (w 0x13400987110e1e 0xaa031c0030036 0x18c3808711071a 0x13400980030036) (w 0x6c27c804d0aea 0xae02685750006 0x6601580190099 0xa41b680551bad))) (q (q (w 0x21fc14d8ede80c7 0x109c06583531f5e 0x640148063071a 0xac03e804d0026) (w 0x641be806280e3 0x1f4026801300e2 0x15ec02685750056 0x15fc0264013809a)) (q (w 0xe3432840138026 0xae72080128033 0xc00d8dc10025 0x4c00585108037) (w 0x15ec034883a809b 0x1f3c41c8027101e 0xac00980030a3e 0x4c683801b009a)))) (q (q (q (w 0xc7e5804c8007 0x146400940038036 0xb9c0288f048037 0x1e02015c14702fe) (w 0xa00dc00b0036 0x14600d804d8afe 0x2c3b880ed0f0d 0x18c0d7877480c7)) (q (w 0x13a4255857d0eaa 0x1e1400182bf0e2e 0x24c3c340638016 0xc0098063092a) (w 0x14400587770016 0x1474009404d809a 0x15fc026800b0efe 0xc2bf80450006))) (q (q (w 0xe00580030046 0x2e00d800b0096 0x285c776832f00fd 0x19c03a834b1596) (w 0x6e47788d08027 0xe00185750015 0xa005c0270e65 0x25a400140238586)) (q (w 0x12e1668002808b 0x136001842d003d 0x1e7c0cf8fc10339 0x44c120834b007e) (w 0x67c3a682750006 0x34e201fc0030696 0x9bc0014051808a 0x19e138800280c7))))) (q (q (q (q (w 0xa034c1f50005 0x1cd400140718226 0x22e16580028103 0xa046c0c50005) (w 0x24640014093829a 0x26e4b98002812f 0xa050ca410005 0x2e5c00140a79646)) (q (w 0x2d60c880028153 0xa05bc55b0005 0x6dc00140bf930a 0x32e5ba8002818b) (w 0xa011c02305a1 0x2ffc00140cd83ee 0x396139800281bf 0xa074c5bd0005))) (q (q (w 0x4ec00140eb9e2a 0x3d6787800281df 0xa07bc28f0005 0xa6400140fd9c8a) (w 0x4063f5800281ff 0xa084c99f0005 0x874001410b90a6 0x4467c28002821f)) (q (w 0xa089c8730005 0x9040014115875e 0x23e0478002822f 0xa00fc01f0005) (w 0x924001411988ea 0x4860f680028237 0xa091c2570005 0x120400141259366)))) (q (q (q (w 0x4b60e48002824f 0x44a001cdbd0005 0x8a408d8081076e 0x234085873102a2) (w 0x1604047412f8126 0x4e67ac82288263 0x1b2c5ea87cb02e1 0xd8c123413b9f82)) (q (w 0x160c2b683fb06d2 0x18c0658439045a 0x14408d8ba5015e 0x39fa057c08b0126) (w 0x1c13d8bd51cba 0x22c0578fc100e2 0x4e407740af80a2 0x22c05780ef8102))) (q (q (w 0x2be02580510126 0x1b2c7dc8be706e1 0xdc2aa88df0276 0xde2b9818911d6) (w 0x4740c5812b1d19 0xbc095c08b0502 0x359c08781d50072 0x1cc4206859906ca)) (q (w 0x48461f85370a6a 0x4aa017c04b00c2 0xdc45f2803b0062 0x2fc2b2859d0a62) (w 0x3c7c7ac8fb9113e 0xc0c2aa8981005e 0x12c01b805d05fe 0x18402285730242)))))))) (q (q (q (q (q (q (w 0x375a017c051015e 0x332013ce83004e 0xbe01780318262 0xc82005c00b0cb1) (w 0x114046808b00c6 0x91401e8afc8073 0x1c469c403d9f82 0x1ffc08286bc80bb)) (q (w 0x1c1c41c87371036 0xa7c04b851b0efa 0x53c0c4800105ae 0x114090802f1e3e) (w 0x3c0c099409780a2 0x2fe35f80b90dc6 0xa4c2f880d90aa1 0x2c430282a30522))) (q (q (w 0x146c39b86bd0172 0x22c2058c109017e 0x181405880cf03e2 0x1ea058c2a30b8a) (w 0xf6c08e86bf0a36 0x7a42c585530b4a 0x14e426684dd03ce 0x11dc1ba83fd0812)) (q (w 0x221474640b988f2 0x2e605c84410b4a 0xeb405886470ce2 0x46c508810902e2) (w 0x8bc164803d06a6 0x5c2058c2a305aa 0xd4c0848a110172 0xf601e82c90236)))) (q (q (q (w 0x11041a9801508f1 0x1cc464a89450fea 0x190c01e8f591f72 0x2c4306860f10da) (w 0x48408b886f0546 0x12c7418e8f0b06 0x25c01784f903c2 0x239200ac051008a)) (q (w 0x3a44598fc117aa 0x14402280151d1a 0x165c3b385a4802b 0xf67c58aa10b26) (w 0xbc01e80151bad 0x8a00ac051008a 0x5473f402f8e92 0x2cc5c74015808a))) (q (q (w 0x1440308015028e 0xf60988054802b 0x540228131004d 0x160a00ac0150aea) (w 0x6e2013c0150246 0x45c0be80470076 0x156022804780fa 0x3bfc4ea80d71031)) (q (w 0x55c1178c7b031a 0x2040d981c3043e 0xb4115811300ce 0x6e405b812f0192) (w 0x1f403a804b08a2 0x114333812300d6 0x541078015004e 0x540918046804f))))) (q (q (q (q (w 0x52013c045004e 0x375a014c0270052 0x9c014803d008a 0x5406281b8804f) (w 0x2fa41f981288053 0x73c0e186811a72 0x10e401489e3043e 0xfc22881b9005a)) (q (w 0x152014c015004e 0xa400a803d8246 0xa60698ba0802b 0x52023c1470151) (w 0x344200ac0270aea 0x1d044d489e1061e 0xc5c6f84027871a 0x9c01c811b1f82))) (q (q (w 0x5405780450b06 0x26041f88a8c804f 0x3ee405a853717ca 0xdf475f8fc102aa) (w 0x2bc0228051071a 0x12c013808d002a 0x2ef426f8f1a804f 0x2bc08587311eb2)) (q (w 0x174216808d00e2 0x9e0258027002a 0xae00b801f0055 0xfc06d80370095) (w 0xde0288015004e 0xee42cb85930091 0x14400a80271f16 0xfe2b980268073)))) (q (q (q (w 0x1265638ac91499 0x27e4242859714e5 0xdc1c680490832 0x14400a80270072) (w 0x312013c045007e 0xb421c8675039e 0x9c00a803d0372 0x31d469d40158062)) (q (w 0xc647e089670352 0x5408d827b023e 0x1c4190402780e2 0x234045802700c6) (w 0x541ac80711d12 0x5ec1b840278096 0x47c18c8fc10996 0xb4093811a805b))) (q (q (w 0x9c00a82370e62 0x12c038849b011a 0x22c04980ee805b 0x9e0258027005a) (w 0x26dc280810119c5 0x542bf8026805b 0x390400ac0150ae2 0x25dc0068134804f)) (q (w 0x22c41b871504f6 0x14042bb400d8096 0xc600a8d07004e 0x5401880fb1a0d) (w 0x52018c0270e9a 0xc601880379c5e 0x81a01ccd070029 0xf63d88e990296)))))) (q (q (q (q (w 0x22c1418b0b1c5d 0x341c0138031002a 0x147c01e4031802a 0xd8447b8810807f) (w 0xc5435f867700d6 0x9443d9810d0ae2 0x86410b8e3d0422 0x49401880150a3a)) (q (w 0x178410a40458062 0x49428e87b30cee 0xc400a80450ae2 0x546b5801519ee) (w 0x2adc1b08fb2808b 0x2ec380838d01c6 0x1bdc00a857d0dfa 0x183c3218501024a))) (q (q (w 0x2da47ab8f9b0992 0x11409286f7041a 0x3b4400940498062 0x540248c688027) (w 0x4943d780148093 0x1562b8803080a3 0xb4a02ec57d0061 0x1efc07140618a32)) (q (w 0x1abc3d68067871a 0x1ee400a84070802 0xe7404c86d280e3 0x29dc02d86890bf2) (w 0x3b43d583a700e2 0x54028820d0a02 0x1540188045024a 0x12402e806b01ba)))) (q (w 0x154030801480a3 0x1da030c0510092 0x2b9c2eb860b0992 0x159c5854071824a) (w 0x17e41ce8ccf02e2 0x1de280869f10ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,128657894416490),(1,1966192),(4,98967590600839),(5,74961887327287846869483654),(6,76473450290563619025215535),(7,98967590600843),(8,344405803104593280469449782231131922817056),(9,76473229100791859839615023),(10,1589294),(11,1761313),(12,132506251952270),(13,9335174030111171854530),(14,1058466323317801075),(15,16980295873),(16,103372455420677613704233015),(17,819234),(19,16108011714),(20,26296534901072137126412313),(21,1139534413803274273),(22,9335137998011389788328),(23,2064484),(24,15436628083),(25,5030634339535012282622775246987421),(26,9335065929974407561410),(27,16913318082),(28,15705358530),(30,596756619328382612274948612127),(31,596756619328382612271257624607),(32,12214747222),(33,4746383463504526401794694638403639),(34,76473192040650185242468384),(35,13020422177),(36,626456299495980203410941280286),(37,170),(38,16980123762),(40,626456299495980203411545448480),(42,16711696499),(44,9335137998014879350817),(46,14429995123),(47,8892344060109743456401),(48,626470202585735739450063249440),(49,12148170899),(50,704545),(51,42041866001037801724212326225469661231),(52,15772000427),(53,14362787926),(54,76473708761182573486661777),(55,1139547611097555058),(56,23112760260770772661047548477958111008385279451150),(58,1794187),(59,42041866001037801945573244114129846288),(61,1117015863091576921),(63,5829819724262903169071),(65,557135889348186451694786314273),(66,1085497266058567825),(67,132506654949577),(68,132501822644295),(69,178),(71,14362796167),(72,8855446067260836151329),(74,9335174021312192692257),(77,1499283),(78,19109802627395240610011181250072821792),(79,626472622171607639256303214706),(80,1925259),(81,76473708689112332649078929),(82,131952066846832),(83,1925293),(84,13020430495),(85,93696215596118192817561625),(86,11806208971389616201745),(93,7140004938915411448747889822990368),(94,128657893220385),(96,132504440004753),(97,120960574726301),(99,1135030264285872161),(101,14698496147),(104,72846082540418468168343583),(106,8539508527287539113596986302324758),(111,106662426919046),(112,9187491965289029156897),(113,5132063720829809704225341080231983),(114,106664909947014),(117,123708078547101),(118,1139543212648259778),(122,106665581207709),(123,106661890015346),(126,129207784521867),(127,12282314903),(129,1085484071449190535),(131,6509830169),(134,2398324453952576544793),(136,10671513742),(138,12953321586),(140,120410886193267),(146,16980435137),(150,129205636882566),(154,1053936882281431087),(155,846827157241300856178161147959),(158,1042382087327481035551121268758),(164,7084346956007787855919),(191,1139534413803290777),(204,873792345753075846),(208,1058472370631860363),(223,1324114369164140550),(227,14832738439),(253,7084346955458032042031),(257,8634112172069653667887),(262,139104395567159),(266,160949132097927575430135726094),(285,42041866001037801945573255110252716079),(289,76473708761182573487202418),(294,596754805902705669437358473249),(301,1085491218274820249),(303,13959880839),(309,111834936455214295537082418),(315,8892312533805926981663),(317,819754100241612915),(323,344404969882604958582643842800734261493792),(340,1581239),(364,9664471073),(371,864778000075456545),(379,76473708761182572614697112),(386,132506923409602),(428,1892466),(461,9335065929973467701393),(462,1085497268072161425),(490,1085491218274975904),(491,14564114486),(530,1008905832937685025),(534,1761394),(537,8855306451825036828784),(538,963870386419859479),(585,194620672491619),(588,1859799),(596,626471715477224913887389417666),(602,1139543212648169648),(612,792358098593123057195991621664),(677,846825948315481241548315213846),(695,2039922),(701,1499250),(705,1117019165787865203),(726,1035945575596540038),(761,3350823),(762,3383599),(766,123708011618457),(776,8892195421527541555231),(782,68010231800598452325449761),(790,284755528881373903497283764246),(791,3514711),(801,3514721),(827,9150639008432972570679),(828,3383667),(902,36573843362474465589395478),(934,15436898419),(1014,871584749544235018415329902624),(1029,1013431425616593053),(1062,1139543212648177864),(1087,10671538315),(1091,105563720744993),(1102,87971601784967),(1111,12618117929805699014681),(1113,139102516387954),(1117,1139543212648317130),(1120,132506252411040),(1146,3383607),(1148,1445686270402805782),(1151,3449175),(1154,3383639),(1160,9150593984536427307062),(1161,284755528844462396549617623062),(1165,16913399855),(1175,1040431580085157911),(1179,132504104575136),(1193,9150670557827942449320),(1199,128657893621807),(1205,11806208971939372072977),(1225,36573585072016539659739153),(1226,7651115062),(1235,70126220951338424229871793),(1251,10671538311),(1252,123707340349593),(1265,11208482951),(1272,1085497268072218825),(1273,8892398125847408066731),(1276,132506252443864),(1282,1116998272919207993),(1294,87421711753363),(1301,132506252296390),(1313,123705729687699),(1316,6715263390866586460175),(1329,9150670557827942711496),(1334,10738720913),(1339,26599578134303431016497166),(1354,1139543211976966304),(1371,596758433233301074223644999712),(1398,139104396075228),(1405,132504104468625),(1413,139104597450987),(1424,106394769969700992501547040),(1449,10671595665),(1457,1008911880251703329),(1462,14429708423),(1469,106115221364881),(1473,1008911880251736097),(1476,299615645461891771489036132384),(1488,19647073926779507122053142),(1502,132506722246832),(1513,8486511180284925698087),(1520,127007552954503),(1526,12617969311018801094687),(1555,126453501255696),(1593,9150404799260976144438),(1597,1117015867252736089),(1619,711654513233231905),(1627,136354877866031),(1630,132504641331335),(1652,9150548930945954291766),(1667,15705358383),(1678,9150620988537844391975),(1682,11437373169657520111647),(1688,2398328957001978265617),(1732,16107405359),(1739,596758430909011320936241496096),(1742,42041866001037801908814890898667618460),(1813,16913399911),(1814,132504104444049),(1815,16913317935),(1822,16108044335),(1823,15704973359),(1824,16108011567),(1837,15436316719),(1843,74961702814824861019668632),(1849,8634040080387332194393),(1858,1008893188419747873),(1919,96723215973969593341706272),(1922,864778000343957537),(1936,1135033562148757543),(1971,9150404799263056519191),(1997,9150449851754554531870),(2015,126456722620463),(2021,12282224775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1dc15188f90991 0x1c402b805b0432 0x3740288061041a 0x12402a805d00d6) (w 0x1260188045002a 0x12a2028c5190029 0x29dc4888b0b071a 0xa1a02dc57d00d6)) (q (w 0x1ac38b87771222 0x16c497806700bb 0x14040768775074e 0x12ac00a80510f02) (w 0x1bcc022812509d2 0xc42be806b00aa 0x17202dc04907ae 0x14041c8839d006a))) (q (q (w 0x4c3ba80510f02 0x15f402d80571492 0x1241eb86f300aa 0x12ac00a804509d2) (w 0x20bc01740138062 0xd3c07e40138026 0xd6101804a805f 0x4a022c08f0259)) (q (w 0x11600980450b02 0x38fa024c34b0195 0x4e0098015008a 0x1160a38afb1d09) (w 0x38b416d84250499 0x242022c147008a 0x4c00a80518a32 0x1b042198b7a80ab)))) (q (q (q (w 0x204c053810705b2 0x5402a8519017a 0xac48d40558026 0xae009801500aa) (w 0x5405e823b018d 0x4c0158b830ae2 0x4c0158015007e 0xf5c2bf803c807f)) (q (w 0x18dc47f8bed0a3e 0x28ac1d3833f0862 0x1104227832b04ee 0x122c7828e6707fa) (w 0xfc06888c101c2 0x51c00a86110722 0xac0098065002e 0x17f4007807e807b))) (q (q (w 0x540418ca7038e 0x269a007c1470916 0xcc04389f109da 0xf5415480170ae2) (w 0x122c40583370656 0xc40a388c1071a 0x122c129861d001e 0xf541c6801900be)) (q (w 0xac01e8937008a 0x8a007c013028e 0x3e00787030dda 0x4d2009c04f0095) (w 0x22c025827b035a 0x6609b8786802f 0x2a015c047001d 0x244c360400b8afe))))) (q (q (q (q (w 0x200c1ba80c901ce 0x1ac00e8be1138e 0x12c050857d0332 0x38f4409857f001e) (w 0x5428c80a51c82 0x37a018c02b001e 0xd9407140338142 0x126403681451176)) (q (w 0x68201ec57d01e6 0x3e4078800b0afe 0x392005c00f0aea 0x2e007800b10fe) (w 0x15fc2d6805301fd 0x39c63d80d4807f 0x15f441d40458192 0x3c0198573007a))) (q (q (w 0xf600a851f0062 0xf4027c57d1a0d 0xf64585403d802a 0x8ec1828aed08d2) (w 0x14e0188571002a 0x25ac30589050031 0x2d4c50e8a050d42 0x206403587bb0dd6)) (q (w 0x54007857100a6 0x20ec00d85828033 0xc401980490032 0x6601e80150a3e) (w 0x1d4421820d0269 0x10c04e88010096 0x15c433b88410802 0x341c4af877f0e76)))) (q (q (q (w 0xc401e806b0032 0x6600a851d0a3e 0x5400c8e3f0016 0x190402287748017) (w 0x39c0648b210c5a 0xe9c386401980d6 0x110400c87f9102e 0x133426c80090186)) (q (w 0x132c03d8a050f76 0x1ac06489e30ae2 0x97c1ba8b6d011e 0x1e40a080e7031a) (w 0x264e3803b0182 0x1ffc40789130d79 0x29c42684f30012 0xdd400b804b003a))) (q (q (w 0xec12f806b06e6 0x23c064810301ce 0x32f403c89c716da 0x3c0058005000e) (w 0xac00a851f0062 0x7c07a86ea8013 0x18c0068e408017 0x1bac15481250116)) (q (w 0x2400a803301ea 0x2006c00f16da 0x3400480150a3a 0x361a581188003) (w 0x3c00480010015 0x2600980168003 0x396a005c16d14d9 0x38a009c0150afa)))))) (q (q (q (q (q (w 0x41c680150036 0x7e2b886e08033 0x2ef429b84bd13e5 0x840df402b871a) (w 0x9ac249864f0be6 0x86c2a580251ece 0x44426580570616 0x17d4482867904c2)) (q (w 0x14cc305808b09de 0x5240f18eff03ae 0x7ac034802b045e 0x7c2c187bb0096) (w 0x2941c68019001a 0x4c035851f0a32 0x400584e9002a 0x40758033001e))) (q (q (w 0x15fc3a6400d801e 0x3600680e5005e 0x4e006804f0029 0x21043068e730279) (w 0x1dfc2b880d3015a 0x341c3d986bf0d32 0x54009806b0a3a 0x3c000800b001a)) (q (w 0x21fc039803e8017 0x1604007809b01be 0x2db4007400b8016 0xe34720400d8016) (w 0x542b889c704be 0x4e000800f0016 0x1b041d384070e19 0x133428c8803108e)))) (q (q (q (w 0xe3427985830996 0x32401d825f06e6 0x1e44f189c7003a 0x400780150096) (w 0x34035800b000e 0x5400b8013140a 0x3f2c0058007000a 0x22002c00f0016)) (q (w 0x290c09f80e70066 0x44e481690282 0x160028015001e 0x4007816f0151) (w 0x3c02380048003 0x1621680018002 0x221c17388b30145 0x41ac40078002))) (q (q (w 0x2e000856e8013 0x3c8436382330051 0xe6c0fd400d9092 0xbdc106802d12a6) (w 0x400a8501013e 0xe28c8002801f 0x1ba009c009004d 0x347408640178002)) (q (w 0x12d455b822f0f0a 0x4438740198a02 0x7628086f30e02 0x6600c8391184d) (w 0x643628d970cf5 0x31ec7df801d1a62 0x281421a806b0a02 0x21423181848033))))) (q (q (q (q (w 0xe3454a89f914c6 0x1400d82f70032 0x5400480130a02 0x341a00cc0010af6) (w 0x6600a80190012 0x645b18095000d 0x2e8200cc7bb000f 0x33c10a82170432)) (q (w 0x5428f877d0d7a 0x2c0048019140a 0x1c38880010af6 0x52c00386c68037) (w 0x1c388801b0032 0x540048fbe800f 0x6e10680348033 0x347434f82311741))) (q (q (w 0x190c05587ec803f 0x182c307837511ea 0x34c00f84c9156e 0x1ae200fc06b0a02) (w 0x31ec00f86c50022 0x1b4007850100d6 0x28140038015085a 0x42bd80090016)) (q (w 0xe00a80030032 0xdd41c689930eed 0x1b42808685156e 0x10b46748b890f02) (w 0xc355877d0f0a 0x2c5028007002a 0x64000857b0012 0xe00480151a0e)))) (q (q (q (w 0x2400a800d0081 0xc00c80010af6 0x1e146398b88801b 0x212441d800d132a) (w 0x240058a05002a 0xc00c80010af6 0x1a8404488ae801b 0x2e8430182310c5e)) (q (w 0x3c8442780d30156 0x14035883b0d8e 0x240058007002a 0xc00c80010af6) (w 0x42bd8787001a 0xe00380470006 0xc003c0010099 0xe00a80091c5e))) (q (q (w 0x3638b87790045 0x190c69280bb17a5 0x1324305860f11ea 0x32dc00685010546) (w 0x5400c800500d6 0x3600980170012 0x3e6c00e800500d5 0x4c00b800d0dee)) (q (w 0x42bd8009006e 0x541218e40801b 0xda007c00106b2 0x2c007800106b2) (w 0x164028400b801a 0x2c063800b002a 0x5fc1ac883a801b 0x40068003028e))))))) (q (q (q (w 0x51c0bf8e2b0016 0x221c006800304b6 0x2e00480390016 0x3da006c15d0151) (w 0x34001400f8002 0x540058d89001b 0x57444e800e8023 0x3674576400f8006)) (q (w 0x242b7800d01da 0x4e00580110002 0x4216801b0d9d 0x2c0068013002a) (w 0x1baa006c0110012 0x3400281a1001e 0x54683800b0012 0x5a405440058012))) (q (w 0x15ec001800b000a 0x1bac00380058002 0x1c0b98114800f 0x600280030002) (w 0x1f2400040038e46 0x400180228003 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4128,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1071,Z2229,Z3575⟩,⟨Z353,(R u82 Z1322 82),Z2474,Z3899⟩,⟨Z563,(R u98 Z1737 98),Z2781,Z3972⟩,⟨Z822,(R u103 Z2039 103),(R u127 (R u123 Z3063 123) 127),Z4046⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1161,Z2267,Z3644⟩,⟨(R u13 (R u1 Z424 1) 13),Z1400,(R u34 (R u18 Z2561 18) 34),(R Z3917 u62 62)⟩,⟨Z617,(R u34 Z1802 34),(R u55 (R Z2829 u39 39) 55),Z3988⟩,⟨(R u82 Z901 82),Z2063,(R (R Z3224 u125 125) u128 128),Z4063⟩⟩,⟨⟨⟨Z159,Z4160,Z159,Z159⟩,Z1214,Z2329,Z3760⟩,⟨Z498,Z1444,Z2630,Z3936⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z1860,(R (R Z2933 u59 59) u61 61),Z4010⟩,⟨Z948,Z2117,Z3333,Z4083⟩⟩,⟨⟨Z329,Z1235,Z2370,Z3840⟩,⟨Z539,Z1659,Z2695,(R Z3955 u14 14)⟩,⟨Z806,(R u98 Z1948 98),Z3003,Z4029⟩,⟨(R u82 Z1008 82),Z2170,Z3488,(R Z4101 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4132 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1103 82),Z2242,Z3613⟩,⟨Z399,(R u82 Z1334 82),(R (R Z2484 u111 111) u128 128),Z3903⟩,⟨Z590,(R u98 (R Z1745 u66 66) 98),Z2788,Z3976⟩,⟨Z826,(R u103 Z2043 103),(R (R Z3092 u59 59) u64 64),Z4050⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1179 u95 95) u119 119),Z2272,Z3716⟩,⟨(R u65 Z441 65),Z1421,(R u98 (R u82 Z2587 82) 98),Z3922⟩,⟨(R u13 Z637 13),(R u98 Z1826 98),(R u55 Z2869 55),Z3995⟩,⟨(R u82 Z907 82),Z2089,(R (R Z3229 u94 94) u128 128),Z4068⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4164 u62 62),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1218,Z2356,Z3765⟩,⟨Z512,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u123 Z2640 123),(R Z3940 u14 14)⟩,⟨Z782,Z1886,(R u123 Z2940 123),(R Z4015 u62 62)⟩,⟨Z960,(R u34 Z2135 34),Z3385,Z4089⟩⟩,⟨⟨(R u103 Z333 103),(R Z1260 u26 26),Z2377,Z3858⟩,⟨Z544,(R u34 (R u1 Z1669 1) 34),Z2700,(R Z3959 u14 14)⟩,⟨Z810,(R u103 Z1997 103),Z3012,(R Z4033 u62 62)⟩,⟨(R u82 Z1012 82),(R (R Z2195 u47 47) u59 59),Z3495,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4136,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1129,Z2255,Z3619⟩,⟨(R Z403 u70 70),(R (R Z1363 u31 31) u59 59),Z2488,Z3908⟩,⟨Z607,(R u103 Z1778 103),Z2804,(R Z3980 u62 62)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z2047 103),(R u123 Z3099 123),Z4055⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4152 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1190,(R (R Z2297 u47 47) u61 61),Z3724⟩,⟨(R Z455 u77 77),Z1427,(R u55 Z2601 55),Z3926⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u98 Z1836 98),Z2904,Z3999⟩,⟨(R u82 Z914 82),Z2097,Z3320,Z4073⟩⟩,⟨⟨(R u65 Z233 65),Z1225,Z2361,Z3793⟩,⟨Z519,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2664,(R Z3945 u14 14)⟩,⟨Z786,Z1898,(R Z2963 u125 125),Z4020⟩,⟨Z965,(R u98 Z2151 98),Z3434,Z4093⟩⟩,⟨⟨Z340,Z1268,Z2448,Z3864⟩,⟨Z550,(R u98 (R u65 Z1695 65) 98),Z2736,Z3963⟩,⟨Z814,(R (R (R u103 Z2009 103) u111 111) u119 119),(R u127 (R u123 Z3049 123) 127),Z4037⟩,⟨Z1053,(R u123 Z2204 123),Z3505,Z4120⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4140 u62 62),Z88,Z88⟩,(R u55 Z1148 55),Z2261,Z3635⟩,⟨(R u13 (R u1 Z411 1) 13),(R u123 Z1383 123),Z2538,Z3913⟩,⟨Z613,(R u103 Z1791 103),(R u63 (R u55 Z2815 55) 63),Z3984⟩,⟨(R u82 (R u65 Z862 65) 82),Z2054,(R u123 Z3106 123),Z4059⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1210,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3739⟩,⟨Z489,Z1437,(R u123 Z2622 123),Z3931⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128),Z4006⟩,⟨Z935,Z2112,Z3324,Z4077⟩⟩,⟨⟨Z305,Z1229,Z2365,Z3820⟩,⟨Z529,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2680,(R Z3950 u14 14)⟩,⟨Z796,(R u98 Z1936 98),(R (R Z2991 u26 26) u62 62),Z4025⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3462,Z4097⟩⟩,⟨⟨(R u103 Z344 103),Z1282,(R (R Z2459 u47 47) u64 64),Z3881⟩,⟨Z557,(R u98 Z1730 98),(R Z2749 u119 119),Z3967⟩,⟨Z818,Z2026,(R u127 (R u123 Z3056 123) 127),Z4042⟩,⟨Z1064,(R u123 Z2216 123),Z3560,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4129,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1072,Z2230,Z3578⟩,⟨Z372,(R u82 Z1323 82),Z2476,Z3900⟩,⟨Z564,(R u98 Z1739 98),Z2782,Z3973⟩,⟨Z823,(R u103 Z2040 103),(R u123 Z3068 123),Z4047⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4145,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1167,Z2268,Z3651⟩,⟨(R u1 Z426 1),Z1401,(R u98 (R u82 Z2577 82) 98),(R Z3918 u14 14)⟩,⟨(R u13 Z630 13),(R u34 Z1811 34),Z2859,Z3990⟩,⟨(R u82 Z902 82),Z2064,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4064 u62 62)⟩⟩,⟨⟨⟨Z172,(R Z4161 u62 62),Z172,Z172⟩,Z1215,Z2330,Z3762⟩,⟨Z504,Z1447,(R u123 Z2634 123),Z3937⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1875 u5 5) u39 39),(R (R Z2934 u59 59) u61 61),Z4011⟩,⟨Z949,(R u34 Z2122 34),Z3337,Z4084⟩⟩,⟨⟨(R u103 Z330 103),Z1248,Z2371,Z3841⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),Z2696,(R Z3956 u14 14)⟩,⟨Z807,(R u103 Z1985 103),Z3004,Z4030⟩,⟨(R u82 Z1009 82),(R (R Z2191 u47 47) u59 59),Z3489,(R Z4102 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4133,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1109 82),Z2250,Z3614⟩,⟨(R Z400 u70 70),(R Z1337 u94 94),(R (R Z2485 u111 111) u128 128),Z3904⟩,⟨Z594,Z1746,Z2793,Z3977⟩,⟨Z828,(R u103 Z2044 103),(R (R Z3093 u59 59) u64 64),Z4051⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4149,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1180 u95 95) u119 119),Z2273,Z3718⟩,⟨(R u65 Z446 65),Z1423,Z2594,Z3923⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u98 Z1827 98),Z2897,Z3996⟩,⟨(R u82 Z909 82),Z2091,Z3317,Z4069⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4165,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1222,Z2357,Z3767⟩,⟨Z513,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R Z2643 u119 119),(R Z3942 u14 14)⟩,⟨Z783,(R u103 Z1892 103),(R u123 Z2942 123),(R Z4016 u62 62)⟩,⟨Z961,(R u34 Z2137 34),Z3412,Z4090⟩⟩,⟨⟨Z334,Z1262,Z2380,Z3860⟩,⟨Z545,(R u98 (R u65 Z1689 65) 98),(R u55 Z2712 55),(R (R Z3960 u14 14) u62 62)⟩,⟨Z811,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3013,Z4034⟩,⟨Z1023,(R (R Z2196 u47 47) u59 59),Z3496,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4137,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1135,Z2256,Z3620⟩,⟨Z404,(R (R Z1364 u31 31) u59 59),Z2511,Z3909⟩,⟨Z608,(R u103 Z1779 103),Z2805,Z3981⟩,⟨(R u18 (R u1 Z838 1) 18),Z2051,(R u123 Z3100 123),Z4056⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1191,Z2307,Z3733⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),Z1432,(R u55 Z2606 55),Z3927⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z4000⟩,⟨(R u82 (R Z916 u66 66) 82),Z2102,Z3321,Z4074⟩⟩,⟨⟨(R u65 Z239 65),Z1226,Z2362,Z3794⟩,⟨Z522,Z1606,(R Z2670 u20 20),(R Z3946 u14 14)⟩,⟨Z787,Z1903,Z2965,Z4021⟩,⟨Z966,(R u98 Z2152 98),Z3437,Z4094⟩⟩,⟨⟨(R u103 Z341 103),Z1273,(R (R Z2456 u47 47) u64 64),Z3866⟩,⟨Z551,(R u34 Z1714 34),Z2745,Z3964⟩,⟨Z815,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u127 (R u123 Z3050 123) 127),Z4039⟩,⟨Z1057,(R u123 Z2210 123),Z3506,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4141,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1150 u31 31),Z2262,Z3639⟩,⟨(R u1 Z414 1),(R u123 Z1387 123),Z2539,Z3914⟩,⟨Z614,Z1796,(R u63 (R u55 Z2817 55) 63),Z3985⟩,⟨(R u82 (R u65 Z864 65) 82),Z2055,Z3111,Z4060⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4157 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1211,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3745⟩,⟨Z491,Z1438,Z2623,Z3933⟩,⟨Z755,(R u98 Z1841 98),(R Z2911 u128 128),Z4007⟩,⟨Z937,Z2114,Z3325,(R Z4078 u62 62)⟩⟩,⟨⟨Z308,Z1230,Z2367,Z3823⟩,⟨Z530,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2690,(R Z3951 u14 14)⟩,⟨Z797,(R u98 Z1937 98),Z2992,Z4026⟩,⟨(R u82 Z999 82),(R u98 Z2161 98),Z3463,Z4098⟩⟩,⟨⟨(R u103 Z345 103),Z1285,(R (R Z2460 u47 47) u64 64),Z3895⟩,⟨Z560,(R u98 Z1731 98),(R (R Z2750 u119 119) u125 125),Z3968⟩,⟨Z819,Z2028,(R u127 (R u123 Z3057 123) 127),Z4043⟩,⟨Z1065,(R Z2218 u111 111),Z3561,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1074,Z2231,Z3579⟩,⟨Z387,(R u82 Z1328 82),Z2479,Z3901⟩,⟨Z565,(R u98 Z1740 98),Z2783,Z3974⟩,⟨Z824,(R u103 Z2041 103),Z3071,Z4048⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1177 u95 95) u119 119),Z2269,Z3670⟩,⟨(R u65 Z434 65),Z1404,(R u98 (R u82 Z2583 82) 98),Z3919⟩,⟨(R u13 Z631 13),(R u34 Z1812 34),(R u55 Z2865 55),Z3991⟩,⟨(R u82 Z903 82),Z2067,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4065⟩⟩,⟨⟨⟨Z184,Z4162,Z184,Z184⟩,Z1216,Z2331,Z3763⟩,⟨(R Z509 u66 66),(R u30 (R u13 Z1453 13) 30),(R u123 Z2635 123),Z3938⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R u103 Z1880 103),(R (R Z2935 u59 59) u61 61),Z4012⟩,⟨Z950,(R u34 Z2126 34),Z3339,Z4085⟩⟩,⟨⟨Z331,Z1251,Z2374,Z3848⟩,⟨Z542,(R u34 (R u1 Z1666 1) 34),Z2697,(R Z3957 u14 14)⟩,⟨Z808,(R u103 Z1988 103),Z3007,Z4031⟩,⟨(R u82 Z1010 82),(R Z2192 u47 47),Z3491,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1115 82),Z2253,Z3616⟩,⟨(R Z401 u70 70),Z1341,(R (R Z2486 u111 111) u128 128),Z3905⟩,⟨Z597,(R Z1769 u39 39),Z2794,Z3978⟩,⟨Z829,(R u103 Z2045 103),(R (R Z3094 u59 59) u64 64),Z4052⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4150,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1181 u95 95) u119 119),Z2274,Z3719⟩,⟨(R u65 Z447 65),Z1425,(R u55 Z2595 55),Z3924⟩,⟨(R (R Z719 u70 70) u77 77),(R u98 Z1828 98),Z2898,Z3997⟩,⟨(R u82 Z910 82),Z2094,Z3318,Z4070⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4166 u62 62),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1223,Z2358,Z3773⟩,⟨Z515,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2647,(R Z3943 u14 14)⟩,⟨Z784,(R u103 Z1893 103),Z2948,Z4017⟩,⟨Z962,(R u98 Z2145 98),Z3417,Z4091⟩⟩,⟨⟨(R u103 Z335 103),Z1264,Z2435,Z3861⟩,⟨Z546,(R u98 (R u65 Z1692 65) 98),Z2732,Z3961⟩,⟨Z812,(R (R u103 Z2007 103) u119 119),Z3015,Z4035⟩,⟨Z1051,(R u123 Z2199 123),Z3498,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u55 Z1136 55),Z2258,Z3632⟩,⟨(R Z405 u70 70),(R (R Z1366 u31 31) u59 59),Z2525,Z3911⟩,⟨Z610,(R u103 Z1789 103),(R u63 (R u55 Z2808 55) 63),Z3982⟩,⟨(R u18 (R u1 Z840 1) 18),Z2052,(R u123 Z3101 123),Z4057⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1192,(R (R Z2323 u111 111) u125 125),Z3735⟩,⟨Z486,Z1433,(R u55 Z2607 55),Z3929⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128),Z4003⟩,⟨Z917,Z2103,Z3322,Z4075⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1227,Z2363,Z3799⟩,⟨Z524,(R (R Z1631 u31 31) u64 64),Z2678,(R Z3947 u14 14)⟩,⟨Z794,(R u34 Z1916 34),Z2968,Z4023⟩,⟨Z967,(R u98 Z2154 98),Z3439,Z4095⟩⟩,⟨⟨(R u103 Z342 103),Z1274,(R Z2457 u47 47),Z3868⟩,⟨Z555,(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),Z3965⟩,⟨Z816,Z2011,(R u127 (R u123 Z3051 123) 127),Z4040⟩,⟨Z1058,Z2211,Z3536,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1156,Z2265,Z3641⟩,⟨(R u13 (R u1 Z417 1) 13),(R Z1388 u95 95),(R u34 (R u18 Z2551 18) 34),Z3915⟩,⟨Z615,Z1799,(R u63 (R u55 Z2821 55) 63),Z3986⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,(R Z3123 u128 128),Z4061⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1212,(R (R Z2327 u77 77) u125 125),Z3756⟩,⟨Z492,Z1439,(R u123 Z2628 123),Z3934⟩,⟨(R (R Z772 u77 77) u111 111),Z1850,Z2912,Z4008⟩,⟨(R Z940 u20 20),Z2115,Z3327,Z4081⟩⟩,⟨⟨(R (R Z323 u5 5) u39 39),Z1231,Z2368,Z3833⟩,⟨Z531,(R (R Z1657 u95 95) u128 128),Z2691,(R Z3952 u14 14)⟩,⟨Z804,(R u98 Z1942 98),Z2997,Z4027⟩,⟨(R u82 Z1000 82),(R u98 Z2163 98),Z3465,Z4099⟩⟩,⟨⟨(R u103 Z346 103),Z1287,(R Z2461 u64 64),(R Z3896 u14 14)⟩,⟨Z561,(R u98 Z1735 98),(R Z2751 u125 125),Z3970⟩,⟨Z820,Z2029,(R u127 (R u123 Z3061 123) 127),Z4044⟩,⟨Z1069,Z2223,Z3572,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1075,Z2233,Z3601⟩,⟨Z396,(R u82 Z1329 82),(R (R Z2482 u111 111) u128 128),Z3902⟩,⟨Z588,(R u98 Z1742 98),Z2787,Z3975⟩,⟨Z825,(R u103 Z2042 103),Z3087,(R Z4049 u62 62)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1178 u119 119),Z2270,Z3703⟩,⟨(R u65 Z440 65),Z1413,(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨(R u13 Z634 13),(R u34 Z1815 34),(R u55 Z2866 55),Z3992⟩,⟨(R u82 Z906 82),Z2076,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4066⟩⟩,⟨⟨⟨Z185,Z4163,Z185,Z185⟩,Z1217,(R (R Z2354 u14 14) u62 62),Z3764⟩,⟨(R Z510 u66 66),(R (R (R Z1494 u77 77) u94 94) u95 95),Z2636,(R Z3939 u62 62)⟩,⟨Z777,(R u103 Z1881 103),(R (R Z2938 u59 59) u61 61),Z4014⟩,⟨Z951,(R u34 Z2134 34),Z3341,Z4086⟩⟩,⟨⟨Z332,(R Z1256 u26 26),Z2375,Z3854⟩,⟨Z543,(R u34 (R u1 Z1668 1) 34),Z2699,(R Z3958 u14 14)⟩,⟨Z809,(R u103 Z1991 103),Z3010,Z4032⟩,⟨(R u82 Z1011 82),(R (R Z2193 u47 47) u59 59),Z3493,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4135,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1126 u70 70) u94 94),Z2254,Z3618⟩,⟨(R Z402 u70 70),Z1344,(R Z2487 u128 128),Z3907⟩,⟨Z605,(R u103 Z1777 103),Z2802,Z3979⟩,⟨Z830,(R u103 Z2046 103),(R (R Z3096 u59 59) u64 64),Z4054⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4151 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2276,Z3722⟩,⟨(R u65 Z452 65),Z1426,(R u55 Z2600 55),Z3925⟩,⟨(R (R Z720 u77 77) u94 94),(R u98 Z1829 98),Z2901,Z3998⟩,⟨(R u82 Z912 82),Z2096,Z3319,Z4072⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4167 u62 62),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,Z2359,Z3774⟩,⟨Z518,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2652,(R Z3944 u14 14)⟩,⟨Z785,(R u103 Z1894 103),(R u123 Z2952 123),Z4019⟩,⟨Z964,(R u98 Z2148 98),Z3432,Z4092⟩⟩,⟨⟨(R u103 Z336 103),Z1267,Z2446,Z3863⟩,⟨Z547,(R u98 (R u65 Z1694 65) 98),Z2733,Z3962⟩,⟨Z813,(R (R (R u103 Z2008 103) u111 111) u119 119),(R u127 (R u123 Z3045 123) 127),Z4036⟩,⟨Z1052,Z2200,Z3500,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4139,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u55 Z1139 55),Z2259,Z3633⟩,⟨Z406,(R (R Z1367 u31 31) u59 59),Z2537,Z3912⟩,⟨Z612,(R u103 Z1790 103),(R u63 (R u55 Z2811 55) 63),Z3983⟩,⟨(R u82 (R u65 Z859 65) 82),Z2053,(R u123 Z3105 123),Z4058⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,(R (R Z2324 u77 77) u111 111),Z3737⟩,⟨Z488,Z1436,(R u55 Z2613 55),Z3930⟩,⟨Z724,(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),Z4005⟩,⟨Z934,Z2109,Z3323,Z4076⟩⟩,⟨⟨Z300,Z1228,Z2364,Z3818⟩,⟨Z528,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2679,(R Z3948 u14 14)⟩,⟨Z795,(R u98 Z1932 98),(R (R Z2990 u26 26) u62 62),Z4024⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3460,Z4096⟩⟩,⟨⟨Z343,Z1280,(R (R Z2458 u47 47) u64 64),Z3875⟩,⟨Z556,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3966⟩,⟨Z817,Z2025,(R u127 (R u123 Z3055 123) 127),Z4041⟩,⟨Z1063,(R u123 Z2212 123),Z3559,(R Z4123 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4143,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1158,Z2266,Z3642⟩,⟨(R u13 (R u1 Z423 1) 13),Z1394,(R u34 (R u18 Z2557 18) 34),Z3916⟩,⟨Z616,(R u34 Z1800 34),(R u63 (R u55 Z2824 55) 63),Z3987⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2057,Z3220,Z4062⟩⟩,⟨⟨⟨Z139,Z4159,Z139,Z139⟩,Z1213,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3758⟩,⟨Z497,Z1442,(R u123 Z2629 123),Z3935⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z1852,Z2922,Z4009⟩,⟨(R Z941 u20 20),Z2116,Z3328,Z4082⟩⟩,⟨⟨Z328,Z1234,Z2369,Z3835⟩,⟨Z532,(R (R Z1658 u94 94) u128 128),Z2692,(R Z3954 u14 14)⟩,⟨Z805,(R u98 Z1943 98),Z2998,Z4028⟩,⟨(R u82 Z1007 82),Z2166,Z3467,Z4100⟩⟩,⟨⟨Z347,(R u82 Z1316 82),Z2472,Z3897⟩,⟨Z562,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3971⟩,⟨Z821,Z2031,(R u127 (R u123 Z3062 123) 127),Z4045⟩,⟨Z1070,Z2224,Z3574,Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
