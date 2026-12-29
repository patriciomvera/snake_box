import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 12550815914) (lf 9298240007367613317292) (lf 15435874350)) (node (lf 47832447000599) (lf 5436465227) (lf 1693419988130267192) (lf 131955757547606)) (node (lf 106113677910161) (lf 119311441764505) (lf 3342675) (lf 106113677910161)) (node (lf 106114751733905) (lf 123710025212121) (lf 131951596797976) (lf 106114751733905))) (node (node (lf 4764917767) (lf 1630403) (lf 132507057660081) (lf 128655075131446)) (node (lf 118209782145159) (lf 132506252353681) (lf 16980476124) (lf 15705350250)) (node (lf 1368227) (lf 9150562459341049888920) (lf 3285391) (lf 1368227)) (node (lf 133603213615283) (lf 860261) (lf 16107405424) (lf 133603213615283))) (node (node (lf 13624500363) (lf 1630279) (lf 133605898215603) (lf 12885729344)) (node (lf 6107389983) (lf 5704933397) (lf 3424537) (lf 6107389983)) (node (lf 56628540203047) (lf 53332555817037) (lf 10470162448) (lf 56628540203047)) (node (lf 1396146674501730326) (lf 1908841) (lf 136350046027806) (lf 1396146674501730326))) (node (node (lf 5570453523) (lf 14564270217) (lf 9298276040563618513076) (lf 16107724912)) (node (lf 1318945) (lf 1540278906820018198) (lf 3424567) (lf 1318945)) (node (lf 129205167038635) (lf 139103053652125) (lf 16912613392) (lf 129205167038635)) (node (lf 136901614297269) (lf 129758144512202) (lf 1335397) (lf 136901614297269)))) (node (node (node (lf 1597575) (lf 2588730) (lf 925743) (lf 16643981358)) (node (lf 87421443301523) (lf 5302181903) (lf 136905641238745) (lf 128657491050586)) (node (lf 106113677893785) (lf 119311441666201) (lf 3539287) (lf 106113677893785)) (node (lf 864788446778294416) (lf 123709890961569) (lf 1335452) (lf 864788446778294416))) (node (node (lf 11208351879) (lf 630857) (lf 132506722107568) (lf 13087752250)) (node (lf 1253401) (lf 63228026216531) (lf 3162371) (lf 128658296356966)) (node (lf 19596607522) (lf 1558296054712647754) (lf 3539315) (lf 19596607522)) (node (lf 6863008549520194945170) (lf 1941733) (lf 10603577374) (lf 6863008549520194945170))) (node (node (lf 43433863667727) (lf 127008023044231) (lf 1108019114164240562) (lf 131954281152576)) (node (lf 14765260957) (lf 14832804051) (lf 3359007) (lf 14765260957)) (node (lf 819747502366670982) (lf 123709890977949) (lf 100065222246416) (lf 819747502366670982)) (node (lf 135802102669491) (lf 136904835915977) (lf 12215148598) (lf 135802102669491))) (node (node (lf 14161207443) (lf 129207314784459) (lf 16712130803) (lf 14630469710)) (node (lf 35736342749201) (lf 9076798002144061571270) (lf 3350935) (lf 35736342749201)) (node (lf 1053944578863022218) (lf 15101321435) (lf 10200924184) (lf 1053944578863022218)) (node (lf 136901614297257) (lf 139104396091627) (lf 2064419) (lf 136901614297257)))) (node (node (node (lf 1335443) (lf 12953518256) (lf 843855) (lf 13087719478)) (node (lf 118208171548823) (lf 62127843434513) (lf 1121531563521933496) (lf 15369764960)) (node (lf 123708011454621) (lf 136903762026649) (lf 3490139) (lf 123708011454621)) (node (lf 1080969475564830864) (lf 1013431976714698912) (lf 12886179904) (lf 1080969475564830864))) (node (node (lf 13356032135) (lf 1745091) (lf 1666395641519816786) (lf 12483076154)) (node (lf 101715094446217) (lf 133605361377491) (lf 3293443) (lf 131957099724906)) (node (lf 1482921) (lf 122610245066955) (lf 3449251) (lf 1482921)) (node (lf 12148170901) (lf 6912794663) (lf 10603839518) (lf 12148170901))) (node (node (lf 1187857) (lf 7047094345) (lf 139104933028083) (lf 1597518)) (node (lf 1288047087694561294) (lf 16443449557) (lf 3178789) (lf 1288047087694561294)) (node (lf 15637749927) (lf 121510733389981) (lf 9664315408) (lf 15637749927)) (node (lf 1107986675685179542) (lf 132506789159081) (lf 12886237248) (lf 1107986675685179542))) (node (node (lf 117108257235091) (lf 1053954476615417994) (lf 16577880295) (lf 15435874382)) (node (lf 53328528744465) (lf 9076798001593970114710) (lf 3522881) (lf 53328528744465)) (node (lf 3154436111) (lf 14967070879) (lf 13087473688) (lf 3154436111)) (node (lf 136901614280857) (lf 139104127639725) (lf 12885426222) (lf 136901614280857)))) (node (node (node (lf 2617319431) (lf 106115221553312) (lf 7584161873) (lf 123157516910646)) (node (lf 118208171532435) (lf 132505178579089) (lf 139104664527069) (lf 133055940280416)) (node (lf 123708011454609) (lf 136903761928345) (lf 3440993) (lf 123708011454609)) (node (lf 11289920815357025861650) (lf 133606435250403) (lf 15033663584) (lf 11289920815357025861650))) (node (node (lf 110512261177481) (lf 1745101) (lf 135806129692851) (lf 12885450816)) (node (lf 7969822186296669536392) (lf 8929188018558074372242) (lf 3547567) (lf 16913399920)) (node (lf 1876149) (lf 120960977617098) (lf 3219847) (lf 1876149)) (node (lf 16443154581) (lf 1044962122311188646) (lf 15369224222) (lf 16443154581))) (node (node (lf 172051) (lf 15638012103) (lf 139104664576181) (lf 1597541)) (node (lf 122056529404054) (lf 1761367) (lf 3211569) (lf 122056529404054)) (node (lf 15637881001) (lf 139103322218701) (lf 126453501706256) (lf 15637881001)) (node (lf 66524279136281) (lf 9150666052578913616040) (lf 1335374) (lf 66524279136281))) (node (node (lf 1237015) (lf 15906480331) (lf 16577781943) (lf 16643981390)) (node (lf 106113677910173) (lf 66526426882073) (lf 3342661) (lf 106113677910173)) (node (lf 1369155862660497424) (lf 1585320401323098192) (lf 123155503644696) (lf 1369155862660497424)) (node (lf 136901614182553) (lf 132507057627309) (lf 14362001454) (lf 136901614182553))))) (node (node (node (node (lf 1138823) (lf 1532082) (lf 925803) (lf 15704342574)) (node (lf 30238650327059) (lf 5436465223) (lf 1693419988130136120) (lf 136353804124246)) (node (lf 123705863954577) (lf 123709622509769) (lf 3359063) (lf 123705863954577)) (node (lf 132504104607913) (lf 123710025212113) (lf 136349643374616) (lf 132504104607913))) (node (node (lf 10134560903) (lf 1663171) (lf 132506990739664) (lf 131953610063926)) (node (lf 7895918115861830975622) (lf 1008921229187940496) (lf 139104597410012) (lf 16108003440)) (node (lf 1400995) (lf 9150593986187843141784) (lf 3359091) (lf 1400995)) (node (lf 102816619585683) (lf 958565) (lf 16644276344) (lf 102816619585683))) (node (node (lf 25840603766799) (lf 56630687948871) (lf 1108019665061036242) (lf 15369502784)) (node (lf 155037179789330) (lf 6241820693) (lf 3490073) (lf 155037179789330)) (node (lf 127005875314855) (lf 123709890978005) (lf 86871082516496) (lf 127005875314855)) (node (lf 1396146124410372118) (lf 136905372803303) (lf 16912728094) (lf 1396146124410372118))) (node (node (lf 10134659219) (lf 8560262142083443769480) (lf 9150688575524852891828) (lf 16644595832)) (node (lf 18144022437905) (lf 122610110882003) (lf 3506487) (lf 18144022437905)) (node (lf 129205167022219) (lf 9298167940976811344076) (lf 10470227992) (lf 129205167022219)) (node (lf 106115288719529) (lf 129758144512170) (lf 15436374118) (lf 106115288719529)))) (node (node (node (lf 1204363) (lf 1581121) (lf 876647) (lf 2064430)) (node (lf 118207768879251) (lf 1712209) (lf 136905641238713) (lf 131956025983066)) (node (lf 123705863938201) (lf 136903762043033) (lf 3359067) (lf 123705863938201)) (node (lf 1080969475564863656) (lf 123709890896033) (lf 1277998) (lf 1080969475564863656))) (node (node (lf 13355835527) (lf 11953940565911115726914) (lf 1085497268139327664) (lf 12482887738)) (node (lf 84628054252200188107210772) (lf 102158438020455122562727954) (lf 3187075) (lf 131956831289446)) (node (lf 1417379) (lf 122610379350227) (lf 3309941) (lf 1417379)) (node (lf 8929043885775664726162) (lf 2007269) (lf 100066161770526) (lf 8929043885775664726162))) (node (node (lf 87420906365067) (lf 963880284776317062) (lf 2007157) (lf 136352327729216)) (node (lf 14765236372) (lf 16443416787) (lf 3440927) (lf 14765236372)) (node (lf 1035920284480454790) (lf 139103053766869) (lf 102264245534736) (lf 1035920284480454790)) (node (lf 100617327796375) (lf 136904835915945) (lf 12482723875) (lf 100617327796375))) (node (node (lf 14161436819) (lf 129206375243915) (lf 16712130791) (lf 15033172046)) (node (lf 53328528793617) (lf 9076798002144061571222) (lf 3375425) (lf 53328528793617)) (node (lf 11879686315) (lf 15101321431) (lf 100065759117336) (lf 11879686315)) (node (lf 136901614297241) (lf 132507057873101) (lf 2064547) (lf 136901614297241)))) (node (node (node (lf 1597587) (lf 12953518240) (lf 843823) (lf 12214452278)) (node (lf 118207768879239) (lf 62128917192721) (lf 1121531563521802424) (lf 126458870415456)) (node (lf 106113677861009) (lf 136904298930377) (lf 3318163) (lf 106113677861009)) (node (lf 1466419) (lf 1013431976446263456) (lf 1597596) (lf 1466419))) (node (node (lf 40133852274697) (lf 1679561) (lf 1666395641519816754) (lf 131953878499386)) (node (lf 6789122479188201341064) (lf 120410953375891) (lf 3326211) (lf 136355146301546)) (node (lf 1876137) (lf 999920078253867210) (lf 3506553) (lf 1876137)) (node (lf 16443154611) (lf 128108608643239) (lf 117658348077086) (lf 16443154611))) (node (node (lf 792721505079378056) (lf 5436416009) (lf 136905641320661) (lf 14362894422)) (node (lf 122606352326807) (lf 16443482325) (lf 3195173) (lf 122606352326807)) (node (lf 12416589993) (lf 139103053766813) (lf 119856431841296) (lf 12416589993)) (node (lf 1515577) (lf 136904835670185) (lf 1597475) (lf 1515577))) (node (node (lf 99516339658901) (lf 6241787981) (lf 16577880279) (lf 15704342606)) (node (lf 53330676293657) (lf 1777753) (lf 3547567) (lf 53330676293657)) (node (lf 1450033) (lf 14967038111) (lf 10201186328) (lf 1450033)) (node (lf 106115288604825) (lf 130307900154029) (lf 548910) (lf 106115288604825)))) (node (node (node (lf 4764803079) (lf 581699) (lf 7584161841) (lf 12214640694)) (node (lf 100615985488007) (lf 132506252353737) (lf 139104597410012) (lf 136354475212896)) (node (lf 8264866511433774596240) (lf 9150593986187843240136) (lf 3490145) (lf 8264866511433774596240)) (node (lf 102816619602099) (lf 8634112179769926238370) (lf 1876124) (lf 102816619602099))) (node (node (lf 756688309946753158) (lf 1876173) (lf 134706483716307) (lf 13087801408)) (node (lf 7969822190145161576584) (lf 8929206032956583854226) (lf 3383707) (lf 16913465464)) (node (lf 1026919682631073954) (lf 122060489244874) (lf 3416479) (lf 1026919682631073954)) (node (lf 1499191) (lf 9076843046387410583718) (lf 126454441230366) (lf 1499191))) (node (node (lf 3422724115) (lf 14564335817) (lf 134706483601589) (lf 1876163)) (node (lf 122056529404046) (lf 1540279456911474758) (lf 3309875) (lf 122056529404046)) (node (lf 15637749897) (lf 123709890863261) (lf 128652524994576) (lf 15637749897)) (node (lf 66524816023577) (lf 1925227) (lf 14362632278) (lf 66524816023577))) (node (node (lf 17044108140563) (lf 14832771277) (lf 16577650871) (lf 2064462)) (node (lf 123705863954589) (lf 66526963769369) (lf 3162439) (lf 123705863954589)) (node (lf 106114751766673) (lf 1585320401323098144) (lf 15369175064) (lf 106114751766673)) (node (lf 7084382990303170461848) (lf 139104127393965) (lf 14630469678) (lf 7084382990303170461848))))) (node (node (node (node (lf 1204359) (lf 1532074) (lf 925799) (lf 16107044910)) (node (lf 30238650327047) (lf 5436465167) (lf 1693419987324829752) (lf 123159932829786)) (node (lf 123708011454623) (lf 136904298930391) (lf 3424599) (lf 123708011454623)) (node (lf 132503030800529) (lf 123710025179345) (lf 16912678936) (lf 132503030800529))) (node (node (lf 11208302727) (lf 1728707) (lf 132506990739632) (lf 136351656640566)) (node (lf 7896026202252887867526) (lf 1728595) (lf 2023647) (lf 2064485)) (node (lf 1466531) (lf 9150593986187708924056) (lf 3391859) (lf 1466531)) (node (lf 133603213631667) (lf 1876195) (lf 2064540) (lf 133603213631667))) (node (node (lf 43432789811215) (lf 98531217785703672605851654) (lf 1108019665061036210) (lf 126456722931776)) (node (lf 10738704532) (lf 7852433429) (lf 3522841) (lf 10738704532)) (node (lf 127004935774343) (lf 123709890977997) (lf 10939924496) (lf 127004935774343)) (node (lf 101717107957927) (lf 132506789404873) (lf 1335342) (lf 101717107957927))) (node (node (lf 14161191059) (lf 1663051) (lf 9298262528114529304756) (lf 2064579)) (node (lf 35736342749209) (lf 119311441748167) (lf 3522871) (lf 35736342749209)) (node (lf 837764100167843978) (lf 8265136760400524181660) (lf 86871619387416) (lf 837764100167843978)) (node (lf 106115288719513) (lf 129758144315562) (lf 15704809578) (lf 106115288719513)))) (node (node (node (lf 1335435) (lf 1441187618644951072) (lf 876623) (lf 102266795671606)) (node (lf 87421443301511) (lf 62128917192783) (lf 136905641107641) (lf 136354072559706)) (node (lf 106113677893777) (lf 136904298930389) (lf 3391835) (lf 106113677893777)) (node (lf 1080961228892078224) (lf 1013431976714764496) (lf 12215091254) (lf 1080961228892078224))) (node (node (lf 11208417415) (lf 1646787) (lf 1990771) (lf 117660227125306)) (node (lf 84628054252200188107210760) (lf 120410953392339) (lf 3252619) (lf 136354877866086)) (node (lf 1482915) (lf 122610379350219) (lf 3375481) (lf 1482915)) (node (lf 8929061900174174208146) (lf 1892455) (lf 105563719991326) (lf 8929061900174174208146))) (node (node (lf 87420906365063) (lf 1035937878814244998) (lf 66528306159701) (lf 16913006656)) (node (lf 120957017759892) (lf 14295916693) (lf 3490079) (lf 120957017759892)) (node (lf 11879653543) (lf 121510733455517) (lf 105562780467216) (lf 11879653543)) (node (lf 1107986675685277862) (lf 136905372803273) (lf 12483584058) (lf 1107986675685277862))) (node (node (lf 151738241949714) (lf 129207314768011) (lf 16712130775) (lf 827470)) (node (lf 53330676293663) (lf 9076770979996205891734) (lf 3440961) (lf 53330676293663)) (node (lf 15906218155) (lf 15101321375) (lf 102264782405656) (lf 15906218155)) (node (lf 106115288703129) (lf 132507057873069) (lf 12214255662) (lf 106115288703129)))) (node (node (node (lf 873787397950750854) (lf 12953452704) (lf 647215) (lf 117659958689846)) (node (lf 118209782161559) (lf 132506252353741) (lf 1121531562716496056) (lf 128657893703776)) (node (lf 123705863905425) (lf 123709622395033) (lf 3375457) (lf 123705863905425)) (node (lf 63225878470707) (lf 1013430876934635680) (lf 1278030) (lf 63225878470707))) (node (node (lf 84122371432583) (lf 1745097) (lf 1666395641519685682) (lf 136351925076026)) (node (lf 7969714099905612644488) (lf 133605092909203) (lf 3449251) (lf 16913350762)) (node (lf 1482925) (lf 122060556427474) (lf 3539321) (lf 1482925)) (node (lf 12416622741) (lf 1108013067185963206) (lf 119857371365406) (lf 12416622741))) (node (node (lf 936836693155233928) (lf 14027399367) (lf 136905641320629) (lf 14631329882)) (node (lf 87971601760398) (lf 14832803989) (lf 3227941) (lf 87971601760398)) (node (lf 11879653513) (lf 139103322218709) (lf 123154966773776) (lf 11879653513)) (node (lf 35737953558553) (lf 8855486620552901755048) (lf 1597603) (lf 35737953558553))) (node (node (lf 117108525703317) (lf 14027432139) (lf 16577880247) (lf 16107044942)) (node (lf 53330676293649) (lf 66526963769431) (lf 3178821) (lf 53330676293649)) (node (lf 35737416622097) (lf 1008928926708973726) (lf 117657945423896) (lf 35737416622097)) (node (lf 136902151184553) (lf 139104396091597) (lf 1597486) (lf 136902151184553)))) (node (node (node (lf 2617368583) (lf 614467) (lf 7583965233) (lf 15369420854)) (node (lf 118208171532423) (lf 123709085524113) (lf 16980541676) (lf 16913268832)) (node (lf 1335331) (lf 8265118743802991411352) (lf 3514795) (lf 1335331)) (node (lf 133602945179827) (lf 8929260084949279064226) (lf 15436316774) (lf 133602945179827))) (node (node (lf 900812294115631238) (lf 1876181) (lf 134706483716275) (lf 12885540928)) (node (lf 7969822190145161560200) (lf 6241820755) (lf 3178773) (lf 7969822190145161560200)) (node (lf 1368103) (lf 1810525) (lf 3383707) (lf 1368103)) (node (lf 1396146674501828646) (lf 1108013067185733798) (lf 128653464518686) (lf 1396146674501828646))) (node (node (lf 188435) (lf 15638077641) (lf 139104933028053) (lf 15436636262)) (node (lf 999887088878010510) (lf 1540279456911474710) (lf 3359031) (lf 999887088878010510)) (node (lf 8560118009301034123400) (lf 139103322218653) (lf 131951059927056) (lf 8560118009301034123400)) (node (lf 106115288719541) (lf 130307900334251) (lf 14631067738) (lf 106115288719541))) (node (node (lf 30238650343447) (lf 15906513101) (lf 2039929) (lf 123159664394326)) (node (lf 88521357598865) (lf 123709622509781) (lf 3342663) (lf 88521357598865)) (node (lf 132504104607917) (lf 1585320401323032608) (lf 126454038577176) (lf 132504104607917)) (node (lf 9150418326558640242840) (lf 8855504637150434525356) (lf 15033172014) (lf 9150418326558640242840))))) (node (node (node (node (lf 1335431) (lf 12550815914) (lf 925775) (lf 16241279022)) (node (lf 47832447049751) (lf 5302214727) (lf 136905775554745) (lf 126458467762266)) (node (lf 88521223381137) (lf 136903762043081) (lf 3490135) (lf 88521223381137)) (node (lf 132504104607889) (lf 123710025113761) (lf 10604478494) (lf 132504104607889))) (node (node (lf 10134610055) (lf 1859779) (lf 132506990543024) (lf 16912924726)) (node (lf 7896026205551422750854) (lf 63227757764691) (lf 2015454) (lf 2064613)) (node (lf 1859747) (lf 1794139) (lf 3506547) (lf 1859747)) (node (lf 133602945163411) (lf 1908965) (lf 10940039198) (lf 133602945163411))) (node (node (lf 43433863553039) (lf 127008023060679) (lf 1108019665060905138) (lf 128655746220096)) (node (lf 120957017759892) (lf 14564368595) (lf 3277083) (lf 120957017759892)) (node (lf 127005875298439) (lf 139103322218715) (lf 9664053264) (lf 127005875298439)) (node (lf 101717107957911) (lf 132506789404841) (lf 12214255651) (lf 101717107957911))) (node (node (lf 12013723795) (lf 12175328513094859710530) (lf 9298276040562678857908) (lf 14362001486)) (node (lf 53328528793625) (lf 122610110881991) (lf 3244349) (lf 53328528793625)) (node (lf 1053936882281627786) (lf 9298154428528259072156) (lf 10939990040) (lf 1053936882281627786)) (node (lf 136902151184567) (lf 129207784521898) (lf 16107462768) (lf 136902151184567)))) (node (node (node (lf 1597579) (lf 106115288670369) (lf 876591) (lf 105565330604086)) (node (lf 100615985504407) (lf 53331750412305) (lf 1121531563521933528) (lf 16913219674)) (node (lf 123705863938193) (lf 123709622493337) (lf 3440987) (lf 123705863938193)) (node (lf 1080969475564863632) (lf 1013431976714764448) (lf 12483526714) (lf 1080969475564863632))) (node (node (lf 13355901063) (lf 1679555) (lf 64329148424243) (lf 123157785346106)) (node (lf 84122774184073) (lf 133605092925651) (lf 3260675) (lf 16913317990)) (node (lf 1417385) (lf 121510733439179) (lf 3424633) (lf 1417385)) (node (lf 12416622771) (lf 7047274567) (lf 13087522846) (lf 12416622771))) (node (node (lf 79174434898054) (lf 5436416071) (lf 1675403390463279188) (lf 639043)) (node (lf 1302559) (lf 14832836821) (lf 3522847) (lf 1302559)) (node (lf 12416524455) (lf 139103053766861) (lf 13087408144) (lf 12416524455)) (node (lf 1107986675685277846) (lf 136905372803241) (lf 12885426211) (lf 1107986675685277846))) (node (node (lf 86321931657363) (lf 981896882577490058) (lf 16712130743) (lf 1876046)) (node (lf 35736342700049) (lf 9076798002144061472918) (lf 3506497) (lf 35736342700049)) (node (lf 15906250925) (lf 14967070935) (lf 105563317338136) (lf 15906250925)) (node (lf 136902151184565) (lf 139104127639757) (lf 12482723886) (lf 136902151184565)))) (node (node (node (lf 1006706695) (lf 106115221553312) (lf 1974385) (lf 119858981978166)) (node (lf 100615985488019) (lf 123709085556881) (lf 1121530463204868280) (lf 131956428636256)) (node (lf 123708011454617) (lf 136904298930329) (lf 3408225) (lf 123708011454617)) (node (lf 63225610002451) (lf 1859683) (lf 14631010394) (lf 63225610002451))) (node (node (lf 110511187435657) (lf 1876169) (lf 135806129692899) (lf 16912957498)) (node (lf 7969822190145161576596) (lf 8043744303020015894674) (lf 3514795) (lf 136355548954736)) (node (lf 1876141) (lf 122060556427466) (lf 3187075) (lf 1876141)) (node (lf 16443187381) (lf 1108013067185963174) (lf 123155906297886) (lf 16443187381))) (node (node (lf 936845490254913672) (lf 14564270279) (lf 139104664576213) (lf 15033983072)) (node (lf 999887088878010510) (lf 16443416725) (lf 3309861) (lf 999887088878010510)) (node (lf 15637815465) (lf 123709890928797) (lf 15369109520) (lf 15637815465)) (node (lf 66524816023607) (lf 9150634525732254580904) (lf 639011) (lf 66524816023607))) (node (node (lf 954862087250813074) (lf 14832738507) (lf 16577781975) (lf 16241279054)) (node (lf 88521357631633) (lf 53332287348761) (lf 3293509) (lf 88521357631633)) (node (lf 62126769446929) (lf 1843297) (lf 119856968712216) (lf 62126769446929)) (node (lf 136902151184537) (lf 139104396091565) (lf 639022) (lf 136902151184537)))) (node (node (node (lf 4764852231) (lf 680003) (lf 132507057856689) (lf 126456051843126)) (node (lf 118209782210711) (lf 132505178546321) (lf 16980541660) (lf 15436914790)) (node (lf 417827) (lf 9150593986187843240088) (lf 3539297) (lf 417827)) (node (lf 102816485367955) (lf 8929278099347788546210) (lf 15704752234) (lf 102816485367955))) (node (node (lf 11476787339) (lf 1026937276964864194) (lf 134706483585203) (lf 123158187999296)) (node (lf 3959676947) (lf 7852433491) (lf 3375385) (lf 3959676947)) (node (lf 30239724199943) (lf 53332555817045) (lf 83572547584016) (lf 30239724199943)) (node (lf 1396146674501828630) (lf 1108012517094375590) (lf 131951999451166) (lf 1396146674501828630))) (node (node (lf 417811) (lf 15638143177) (lf 139104933028021) (lf 15705071722)) (node (lf 122056462221454) (lf 1540279456911376406) (lf 3408183) (lf 122056462221454)) (node (lf 102815948431499) (lf 139103053717661) (lf 136349106503696) (lf 102815948431499)) (node (lf 101717107974297) (lf 130307900137643) (lf 15033720928) (lf 101717107974297))) (node (node (lf 47830836387863) (lf 15906611405) (lf 1693419988130267224) (lf 126458199326806)) (node (lf 106113677910169) (lf 136903762043093) (lf 3342667) (lf 106113677910169)) (node (lf 132503030833297) (lf 1585320401054597152) (lf 128653061865496) (lf 132503030833297)) (node (lf 1531963) (lf 9298226494919463764140) (lf 1876014) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8fa35ec4070ce1 0x1af435546bf84b6 0x101420986048d7b 0x14f426446bd8d7a) (w 0x1b0629e84ea8993 0x834278c4b909e1 0x83425b84ee8d87 0x14c429746c5899a)) (q (w 0x1204364c4ed0d8f 0x96c1924481841a 0x1b361cc83b48d97 0x1462367c309047d) (w 0x14be29786d18a62 0xdfa369c48306fe 0x14f429646d581da 0x13dc28984d68daf))) (q (q (w 0x137226bc22b0252 0x89c1f046d78dae 0x5441ec46d98446 0x1b7613a86be8db7) (w 0x82225cc4b9099d 0x4a426a84ad09ce 0x100c20586aa8413 0x3b40748554895b)) (q (w 0x6f60eb81bc899f 0x1356073807d01a1 0x1272273c1af0351 0xd1c32646ab82da) (w 0x1b861f484228dbf 0xe3c1c882c70db9 0x1b761b48337066a 0x4ea371c30b0929)))) (q (q (q (w 0xf3424746e583da 0x1ba623b84a68dcf 0x176e32985db0029 0x13bc28dc51d0a35) (w 0x85a375c37d0ca7 0xa6c1c946ed8306 0x12d625a84e08ddf 0x52270c53d0a15)) (q (w 0x52285c6550bba 0x522e8c63b0ba2 0x522eec5df0cae 0x8fa2e6c6290b9a) (w 0x8522efc35906aa 0x1b92378c4a102de 0xc0436746e583e6 0xac423982e88603))) (q (q (w 0x1bce1d5849c8d9f 0x89419946f58752 0x14f426e43338446 0x1bde25b84e289bb) (w 0x1be61d483ab0935 0x132c37dc5310a09 0x140a37fc2df0dfb 0x1c0e29687018a7a)) (q (w 0x52382c4b50995 0x8fa2e4c6110b92 0x1c0428a434f869e 0x12de25b84cc8e0f) (w 0x1a6a266c6c10a05 0x140e30c863f03ae 0x802360c4f50455 0x1b92384c123024a))))) (q (q (q (q (w 0x4ea372c7090dea 0x1b942f5c6a70bd6 0x16c2384c1ed03e6 0x129a385c5bf080e) (w 0x22406c470d88ea 0x1c4622884928e1f 0x1c4e110822505e1 0xf8a38ac4510889)) (q (w 0xa6c2ef47178732 0x143629d850c8e33 0x16e42e187190b7d 0x11a4228848e8e33) (w 0x1c761fa84268e37 0x1c7e30083c30c09 0x84a390c17d0429 0x1c960f28723822e))) (q (q (w 0x198237fc6ff01a1 0x16c2393c65d080a 0x16f2394c5bb0822 0x18f2395c5b1081a) (w 0x1cbe2f8872d882a 0x1cc61108227077d 0x52362c6c501a1 0x19fa2e2c5c50bea)) (q (w 0x5233fc6670822 0x110a2ecc6510bb2 0x52a399c3a50756 0x9741eb414b8242) (w 0x1ac239ac427084a 0x1242202c40b080a 0x10a239bc3a70756 0x181239cc25b04be)))) (q (q (q (w 0x180a39dc6b1081e 0x1cee39d84090806 0x1cf62fc82f50c11 0x1cfe2fe840f0d29) (w 0x1d06097813503f9 0x148a3a1c1750419 0x89419d453d8a7a 0xea41ff47458446)) (q (w 0x1d1e0d7820287ff 0x12a23a4c1930405 0x4268874b8a6e 0x1134241474d8252) (w 0x1d3e17d8482889b 0x14b2292c53b0a49 0x148c219453b8a7a 0x75c32344bb8976))) (q (q (w 0x12a400045238d66 0x1b5c24244a98956 0x19c10144ab8382 0x7540eb85828daf) (w 0x1d4e0c182108ea3 0x80a3a7c1d90e9d 0xe941ce475580d6 0x3fc2bc4757824e)) (q (w 0x1a6c0dd850303b2 0x1d661a985948a07 0x12723adc3e907c5 0x112c24f475d8896) (w 0x1d860eb85ac8ebf 0x1d8e31d81d70cc5 0xe7623584690739 0x118a1a7c34b069d)))))) (q (q (q (q (q (w 0x6cc24f476585a2 0x1da619e875e8ecf 0x8423b5c2cb093d 0x10841fe476d83c6) (w 0x1dbe1e284228843 0x3623b8c2d30941 0x117424f4773820a 0x1dde0ec864a8eeb)) (q (w 0x8fa3bcc2b10675 0xb3c11f477b868a 0x1dfe1a283368efb 0x108c213815707ad) (w 0xbf4181823e87af 0x1e06189823e85fb 0x123c24a81b708c9 0xd0e1a1877a8f07))) (q (q (w 0x63a3bdc2f90905 0x19320c7c191025e 0x55c24a419186a6 0x15c42b380148f0b) (w 0x43a584f48acf 0x12c06d44f58456 0x84c0a981fc8e97 0xa6c11f4787842a)) (q (w 0x123c1d587828f13 0x1e360f382128f17 0x1e3e1c8825b071d 0xe6a3c8c2d10935) (w 0xe411f439b874a 0x95c12540398266 0x1e56149837e8f27 0xcda3cbc1a50405)))) (q (q (q (w 0xb4c221479984d2 0x1c4623487108f37 0x127a3cec1630409 0x564249479f868e) (w 0x127c30547a1891e 0x1de61b787788f47 0x1e9612e82550779 0x1c160df870501a1)) (q (w 0x1e9e0d9843f08c5 0x10a23d4c1830849 0x1c1c1bf47ab8786 0x42410947ad85be) (w 0x1ec623584908f5f 0x1ece18a830f047d 0x12140b983c10851 0x1e023dac1db041a))) (q (q (w 0xa543c44781861a 0x8fc156826e8f13 0x147429347b78446 0x13fa288c5110862) (w 0x413384b309d2 0x13fe1f783e084cf 0x141a293c4570c15 0x1ee60df86f78dee)) (q (w 0xdea3ddc4110c01 0x342282c5050da2 0x1ef616e86d18dfa 0x110a3dfc3c7076d) (w 0x13e411547c18a4e 0x35602680d489f3 0x4ec20081450f7d 0x1efe01883b6828b))))) (q (q (q (q (w 0x1f0e04080f30f59 0x182a283c51d0a0d 0xfa435e47c586aa 0x13cc27247c78c16) (w 0xba401782ea89cb 0x11c41cc87c08f93 0x93417447c18f8e 0xc141c647c78f92)) (q (w 0x73c016814a8f97 0xfbc305414b839a 0x17d43e0823f0f9b 0xb243d147c18bfe) (w 0x17fc3e6823f0596 0x14aa3d1c7c10bea 0x8ac22784f70a26 0xedc0a784948457))) (q (q (w 0x50c1db444f8796 0x67422244f78796 0xc4125452b88aa 0xefa3e0c3b5076e) (w 0x123a36dc3b50db6 0x127430547cd8786 0x1f46228849c8f9f 0x162a3e9c4510935)) (q (w 0x6cc23347d586c2 0x12823ebc4430892 0x1f5425047d98bbe 0x17fc2fa823f0c16) (w 0x1e8c3e747d58f46 0x1f6e04381be8f9f 0x149e3e785270fa9 0xf8c1f0804104dd)))) (q (q (q (w 0x115c1aa849a8f9f 0xe4416783928fab 0x1f7e1b483348fbb 0x182a3f0c3c30845) (w 0x1e8c2fa85ff0fb2 0x1f8e088858a8fb3 0x151a3bfc2690efd 0x89c3ab47e5808a)) (q (w 0xe6e093839a8eaf 0x5220d6c1250359 0x89415b41498242 0x118e1d58462856f) (w 0xe7a232c3ab08c9 0x884125439f824e 0x6ae09281aa8497 0x59215dc2250575))) (q (q (w 0x48c0b341658246 0x9be111826e82cf 0x93215cc2250571 0xeac230424d8442) (w 0x6a609281a888c3 0x5a2233c3ab08cd 0xea41fe41698246 0x9c6111827087fb)) (q (w 0xf621eac3a707a9 0xea420043d9874e 0x139e09284e68803 0xe723b2c3ab0ec9) (w 0x8843c9439d824e 0x1e9e1d587a68f27 0x1f2a3e6c46b0f99 0x47c0cc47cb86d6))))))) (q (q (q (q (q (q (w 0x87e10f82aa8333 0x108210dc21b0489 0x11bc27b42458752 0x10862d787188557) (w 0x99a227c46b089d 0xbdc3e1421d843a 0x516003814484cf 0x2258c4b10001)) (q (w 0x12bc00044b38966 0x12be26881288003 0x1302094c4d30251 0x147426144c18a62) (w 0x131627984c48987 0x4a2268c53709f5 0x148400041298a72 0x12c628984b08003))) (q (q (w 0x52259c4e90965 0x4b400a41218242 0x49e0938014825b 0x5208ec11d0029) (w 0x49400a41238246 0x4ae0958014824b 0x52269c5e10029 0x178c00a44e98b4e)) (q (w 0x13de2f3801489e7 0x5227dc5890029 0x151400a45138bca 0x1e003813a802b) (w 0x4ea006c00d0275 0x175409d40118022 0xe6e113839a8277 0xe721cfc3a5073d)))) (q (q (q (w 0xb2c3d3439d844e 0x49e11381268a3b 0x134a08ec5d30239 0x196c09d44d38cb2) (w 0x91613e82448277 0x13ca274c5af09d1 0x198427b44f38cba 0x13ee2c984fa89ef)) (q (w 0x52289c65f0a25 0xea40a240158a9e 0x14861b4877e828b 0xada298c10b0b15) (w 0x14de03581250492 0x49229cc06b0889 0xada2a2c00d000e 0x109a29cc4430a72))) (q (q (w 0xfd4250458984fe 0x136a2eac3590b4f 0x1c0c16e44b18962 0x1e7c30544db8906) (w 0x17fc3e2823e8bc3 0x115c24f45e38bea 0x8fc30585df08af 0xf5a2f2c5f50bfe)) (q (w 0xb243cd45e787ea 0x111416584488e07 0x10a40b783fe8e33 0x43c1c8477f8846) (w 0x59a3cdc35b052e 0x1b24242479f807e 0x5cc1e086c9841a 0x17123d3c4270846))))) (q (q (q (q (w 0x17160068011000e 0x127a3e1c27d0941 0x1f6439d47c588a2 0x179430583590b4e) (w 0x1f6620686028bcb 0xece24883b30399 0x136a3f3c2a50669 0x74c10944db8102)) (q (w 0x7bc0fa85c48fd3 0xb5c06347eb8bfe 0x129a063c49f0b16 0x10023f6c5f906d6) (w 0xb723f7c3e702da 0x76426d47f18102 0x1fc07187bc89b7 0x31c11f47f385f2))) (q (q (w 0x178c30585f50bfe 0xbe42988568818f 0x14b43af84828feb 0x11e4253475f8e02) (w 0x17b4300836d0fef 0x1fc04082430b52 0x182c3af82dd05b6 0x1fd4298856903b6)) (q (w 0x17dc15487e30be2 0x181c2f187ed0a63 0x11dc3dd475f8bca 0x17dc29885f90ebe) (w 0x31c2f286070bc6 0xb2c2f040c78c12 0x17d42ff823f0fbe 0x13406e42cb8bc6)))) (q (q (q (w 0x31c16585fa81bb 0xb2e02287f2818f 0x132436384eb0f69 0x1dd430545318996) (w 0x17d42ff823f0bc6 0xfb421240c7818e 0x178e20386048bc3 0x42c2a382cb0ad1)) (q (w 0x144419442cb821e 0xbc601582f08a23 0x31c1f783f50e75 0x182c06383590942) (w 0x1f8e13b83e08ebf 0x17123f6c33d0941 0x9dc25045c58bfe 0xa0c1bc47f587c2))) (q (q (w 0x143437d851705b6 0x1c1c16d450d8a1e 0xca4140828706f2 0xfa425042878a1a) (w 0x10c2287c6030a1b 0xe5c28a853d0eba 0x99414083e106f2 0xa0620686030652)) (q (w 0x1812218c2a9050d 0xcf4203840d0a1e 0xd7c1b0823e8a2f 0x162c3aec4a10e0f) (w 0x180c1f485ff0bea 0x1fe62038605081a 0x1fd43e747fb8bee 0x180430183990f46)))))) (q (q (q (q (q (w 0x17dc2fa8411081a 0x1fee3fd860a8ffb 0x17123c8c2cf0f21 0x1a415d47ff82fe) (w 0xed2400c2ef05d2 0x200e1238477078a 0x118c402c1b30405 0x16a4060849d0bde)) (q (w 0x8d4123880106e6 0x11dc17983270ff6 0x10b430583e90e7a 0x103430184110c02) (w 0x5222f7c4070c0a 0xbb40a6802d012a 0x108c3fc82470f4a 0x103430183e9084a))) (q (q (w 0x256208860108ee 0x180404a83c50ff1 0xc243fc40958822 0x138414082a5012a) (w 0x101c30283e90a2a 0x182c20686030bde 0xc260c38214812b 0x3cc07885f10a8e)) (q (w 0x1f94068480781c2 0xdcc03c829f0b52 0xf1440082ed0846 0x180423b8235048e) (w 0xfa419387f90822 0x12e420686030c16 0x1b2c3b742ed8a3e 0x201c1768791064a)))) (q (q (q (w 0xa0415280950ad2 0x10b41bb851509c2 0x181430583e90bde 0x18042068603080e) (w 0xf143fd40958822 0xfa41bc828b0846 0x101c302860b012a 0x103430184110c02)) (q (w 0x2562f784310bf2 0xcf4305840d0a1d 0x2562038605012a 0x200a140c2470769) (w 0x1ff430082ed8732 0x178c193860b0822 0x181c39e840d0c06 0x9742124379812a))) (q (q (w 0x149c3034431884e 0xbb43dd450f812a 0x101c30286070a1e 0x1f5a287c7d9012a) (w 0x1eec2f7c4710732 0x17fc1f487a3046a 0x101c30280950c0e 0x143c2fc8287054a)) (q (w 0x1802143c7d906f2 0x8cc3e784110732 0x181c19385f50a4e 0x25604a82870fb2) (w 0x182a143c39907c1 0xef204ac0950a2e 0x11642224379848e 0x145e286860a8a1f))))) (q (q (q (q (w 0x1b2e1f5826907c1 0x103430285170c05 0xd4c2c54517880e 0x2542fd860b0e7b) (w 0xfa424e40958a2e 0x1e8e12382e88a2f 0xcda3f2c34f0669 0x6cc23147f984da)) (q (w 0x426380c28ff7 0xf8419684a08003 0xcb60cd82028187 0x129a263c08d01b9) (w 0x9641db47fd88e2 0x9dc3e74803877e 0xbba403c399050e 0x1b82404c4770492))) (q (q (w 0x16a2405c25b04be 0xe42165c0fb0596 0x11c4366480d8f12 0x20460b08204901f) (w 0xe3414d8295018d 0x8d412a88009027 0x11dc1238800902b 0xf143bf4817846a)) (q (w 0x1f0c063477f8466 0x1bba3c7c78f0722 0xd742c547c39016 0x17f4305878f1033) (w 0x169c305478f812a 0x2542fe80c70bc6 0x204e40985e29037 0xae40058271066d)))) (q (q (q (w 0xfa42f14271866a 0x8cc30584a104e2 0x162a138c81b046a 0x9c42fd82a90596) (w 0x181c04a85fd0bf2 0x204a138c78f0c12 0x17f440d82710606 0xf143ab4271812a)) (q (w 0xb2e1f486e10f9e 0x17f4305881904e1 0xb2c3ec4271812a 0x1d7c11985f50536) (w 0x17f413883690c16 0x1b82138c5e3012a 0x10343008603078a 0x9c42f2829b0822))) (q (q (w 0x178c30580950bfa 0x9c623584a6812b 0xc0e1a8834d047d 0x84a1a6c09d1011) (w 0xc40a4435183ee 0xa8a2c5c3b7076a 0x109421181530ffe 0x180e1e6823e8bcb)) (q (w 0xc1e18382ff047d 0xa0623583c90501 0x18261da82570f81 0xc4618c8311047d) (w 0x11ac3e682d30f05 0x9ec35f475f8786 0xfac21146bf859e 0x182c28685e28f1f)))))))) (q (q (q (q (q (q (q (w 0x17140be85f08fff 0x10c40b98153041a 0x1cf43ff481383a6 0x128239ec5fb0c16) (w 0x78424843fb87f6 0x1cf43ec47ff88be 0x13fe13484fe8e7b 0x1eb240dc45f093d)) (q (w 0x1e0a40ec0e700fe 0x14423c1c23504ba 0x5ac1cb83e504ca 0x54c13d85c50f9e) (w 0x1254370844b08be 0xf0c3e68425067a 0xc9c2fa83e90a1a 0x2542f182a908d6))) (q (q (w 0x99630586070e7a 0x3d41be86531025 0xa7c0be85470be2 0xa2c13d85e50b8a) (w 0xcf424a845f02a6 0xf0c3e684250846 0x11ac2fe83e90a1a 0xfbc2504511812a)) (q (w 0x182c28885e28a8f 0x178e0a984948a23 0x17961f483cf084a 0x1c7a288c5110f75) (w 0x1f2a38fc411080e 0x151a3e7c27504ee 0x17fc2fa80c70bbe 0x99613287ba818f)))) (q (q (q (w 0x1f2a2a3c7890dc1 0xc9c06388151032 0x17e4236836b0e7a 0x1444305809504ca) (w 0x99616680ca818f 0x322063c0c70fb1 0x1c7c04a451181c2 0x1b8435f850c8e7b)) (q (w 0x17fc2fa84070c0a 0x31e305873d018e 0x1f622ffc02f0f25 0x1e243c740c7818e) (w 0x1b3412b85268c0b 0x1b361f7849c8a4f 0x1f4a39ec3f10939 0x5fc215478f869e))) (q (q (w 0x1c7c29386008857 0x31c04a84690822 0x180635582048a4f 0x123a293c5270fb1) (w 0x11a429384510e3e 0x25604a860b018e 0xf52063c3f70939 0xfac11f43d582ae)) (q (w 0x13f4114821a87d7 0x8402e84b3043a 0x8616e82db0652 0x136202ec16d02c9) (w 0x312094c1790252 0x117c24e4179820e 0x8a617b87f0843b 0xcea16dc775047d))))) (q (q (q (q (w 0x11ac35e43298eaa 0x13f6181833689b3 0x832010c2a90041 0xdea20dc4850836) (w 0x8d41b245278a5e 0x10be21781be8a5f 0x110a38fc08701a1 0x1e4411f475588a6)) (q (w 0x147a3bac3e91016 0x54c21446c38d86 0x1e4e07c82148f23 0x823d4c3c70f51) (w 0xdec28a870109c2 0x13861e4848e8043 0xaea3ddc2f506fd 0x5341de47d3858e))) (q (q (w 0xf2c0fc84948fb3 0x8e41fe47f188d6 0x20560b682049027 0x33240cc2a905b9) (w 0x1ef2066c07501c2 0x70240fc07f0552 0x122425148218102 0x17da251c3f50846)) (q (w 0x122424f4095812a 0x126c35f848e9047 0xe4418985de8937 0x1f438248258726) (w 0x20a622c849e904f 0x1252415c4590939 0xd3c16d482d83ea 0x20be0db821285b7)))) (q (q (q (w 0x1192418c1b70939 0x20d6248883385a2 0x125241bc46f094d 0xe6436d483988de) (w 0xb403481208db7 0x18842068612805b 0x20ee0ed862480d3 0x12ca41ec39907cd)) (q (w 0xd5c11f483f817e 0xa6438e484186b6 0x210e0d082068e3b 0x1874008800d0b91) (w 0xd842c64845800e 0x184430e87750b4e 0x104430945a78c4e 0xb441638442908f))) (q (q (w 0x185a425c3991093 0x11c4425484d8182 0x1bfe03f86fe9097 0x213e18686050f01) (w 0x101c31085a70c45 0x9ba2d3c613081a 0x21461f383e304f2 0xc7e18f82350645)) (q (w 0x85a191c61d1089 0x214e0c0884583e6 0x85242ac1ed0425 0xe643f7485782f6) (w 0x97c11f47ef850e 0x68422a844490b3 0x217613f83d690b7 0x217e0f681f30645)))))) (q (q (q (q (q (w 0x12aa430c1b30355 0xed41df83c1027a 0x19c013812490c7 0x219e24f869c90cb) (w 0xbba434c2750545 0x19c09247d38fa6 0x110c0d981a890d7 0x26406c486d8892)) (q (w 0xefc0a881488133 0x1741f0486f876a 0x97c1de405d87ce 0x21ce0ca843490e3) (w 0x127243ac3a90939 0x5f410848778366 0x97c12c82ee90f3 0xfe01f820485df))) (q (q (w 0x25e04d80970bb5 0xcec15c82c9066d 0xc00580a48573 0x21ee07c8598814b) (w 0x8d41a5876b0fc9 0xf0c1db476b8e8a 0xfae39c83ea8fcb 0x124243ec3cd0845)) (q (w 0x6a4273813910b2 0x129c195849e90b3 0x1b3411283070a72 0x11a442484510886) (w 0x1512366c45110ea 0x123c0d783a70e7a 0x1ac36684930f42 0x11442228443044a)))) (q (q (q (w 0x9e41f346cd88d2 0x1242a1427987c6 0x10c2a84047808e 0xb72023c0470b62) (w 0x3ac2a6473d810e 0x168243ac63f0b5a 0x32c43fc595080e 0xfcc1e585450362)) (q (w 0xa1c3f786090752 0xb8c29c83310656 0x1ac11286cd0ffa 0x11a442484450886) (w 0x54c248432b8d7a 0x151411f83d30e72 0xf9c42d81610752 0x1b2c198885907c2))) (q (q (w 0xcac25382e30a72 0x110c03582251092 0xf8a171c469088a 0x20442a2432b87da) (w 0x124c27387a1035e 0xe9c112844500d6 0x11a422182e3091e 0x15c267887480d7)) (q (w 0x21c38242e381c2 0x18f402485ac8663 0x48c092820687e7 0x21660b5820489cf) (w 0x13a242dc15f0409 0x442dc8007001a 0xb4c23148818b72 0x1742441c4a1093a))))) (q (q (q (q (w 0x190c003800d0022 0x10a413e83fe910b 0x149c2414887884a 0x2226401824a8a4f) (w 0x222e0b081c90401 0xeda446c399077d 0x3f406e488f8732 0x3f616482b681bb)) (q (w 0xf8a3b8c77108c5 0x1dc4230489187e2 0xa3c149867488c3 0x1dc63c484288527) (w 0x1092449c0f90b19 0x11cc253489587d2 0x6d60da80c4912f 0x169204cc3730131))) (q (q (w 0xfc06d489981f2 0x36c4328202807f 0x1416282881890cb 0x36a01fc03f10c9) (w 0x9fc1fe486586da 0x226e03980c487fb 0xd9e119823506cd 0x127a44ec1f5042d)) (q (w 0x6dc1fec49d07fa 0xda41b582b6913f 0xa5c14e823e9143 0x177c1a78364852f) (w 0x228e169870704f6 0x22960b684a10d56 0x1092453c2390545 0x177c2e148a982a6)))) (q (q (q (w 0x2202455c5b90b5e 0x2d2456c17f030a 0x1e243bf48af806e 0x12823bfc235045a) (w 0x1092451c49d1146 0x1c1c2c348b18786 0x16c420a85a89167 0x10a41e688b28b53)) (q (w 0x22d640d85b90b5e 0x1f3445bc40b0b75 0x22e62dc85af0d7e 0xdea45bc46b116d) (w 0x15942d680f30d86 0xbcc18881d303de 0x16bc45b848f0922 0x1b0e19e845f0b72))) (q (q (w 0x177c1898747092d 0x5cc20f86c30b6e 0xfa42de88b9116a 0x117c40d821d04fe) (w 0x22a210ec5b90b5e 0xf3c3d084950932 0x1afc1e787908627 0x108a454c5af0b72)) (q (w 0x1afc45484910932 0xf3c2dc85af0626 0x22a620585bc8627 0x11ac39448b5912a) (w 0x7d410843138626 0x22ee3c4838c9173 0xc4c25083e90e55 0xe7c1db8728917b))))))) (q (q (q (q (q (q (w 0x22f444048bf829e 0x125210ec21d117b 0xf3c2d785e5117e 0x1040b248bf88a2) (w 0x23061f483e307c2 0xe7423585bb1152 0x87610e85b9117e 0x22d21cec1e91071)) (q (w 0x1f3424b85bb02a6 0x16f210ec3cf043a 0x123c24e83e9116e 0x22cc24f48a988be) (w 0x22a41e685b90b5e 0x87610e888108be 0x16bc1e688b31045 0x1b0a411c21d0b72))) (q (q (w 0x1e042db842902e6 0x1afc37085bd07ea 0x117c24e85af0b72 0x16e418988808b73) (w 0x22f210ec823043a 0x80a10ec21d1036 0xa7c11f43138342 0x2004002824c8b73)) (q (w 0x95c407424d8576 0x1415b42bb84be 0xbe426d46c38496 0x20061cc86cc89b7) (w 0x15aa411c3c9047d 0x84a454c62505f2 0x79c41c48b383ba 0xbd417c8578916b)))) (q (q (q (w 0x160c17b869a916f 0xbec2ba4583916e 0x1a6e2c186830cfa 0x22de2b982f70ccd) (w 0x7440e680670359 0x8cc3d986ee80cf 0x60c0be8880835b 0x124416883ea917b)) (q (w 0x1aa21f5c495110e 0x16da443c46b0822 0x133e267854301ea 0x2f245fc2fd0725) (w 0x2342e448c380e6 0x8e418e40898112 0xe7a463c233118b 0x5bc122439f844e))) (q (q (w 0xb6112802c848b 0x1ffa367c36f0d9d 0x27c04b47ff88de 0x27e0f2885e812f) (w 0x21520f2c4cf10e9 0x44c42944cf8212 0x1c56234871490a7 0x1512044c08f0111)) (q (w 0x23406e45458022 0x14de112853681bb 0x20723ebc7330fad 0x33c171481d85ee) (w 0x1dae11e876a85c7 0x1b6a165c22d0595 0x10413746db88e2 0x151242fc3e107c6))))) (q (q (q (q (w 0x8cc16545458276 0x1d063a082108597 0x11123fdc4390ff5 0xbc2222c71908ce) (w 0x20c410942f1804e 0xe643df824a90eb 0x16523dfc80f08e2 0x9ba464c541051e)) (q (w 0x231415148cb84ea 0x23161d4885e8547 0x233e1d288cd8476 0x23461d383a90849) (w 0x234e33d82430d5d 0x84a3b9c36d0ee5 0xb5c03b48d581f2 0x2196082886485af))) (q (q (w 0xa462aa82910cd5 0x124446bc1b3039d 0x22241df48d988de 0x25c1b987129113) (w 0x19f204bc0090bb6 0x176e34c86851032 0x128233ec1830ed9 0xdbc253468587ee)) (q (w 0xfdc23080c68d33 0x1db60b682008e27 0x1c0068011024d 0x66c2a248db874a) (w 0x237e008812091bb 0x80a454c8a90c29 0x4d444f48dd91ba 0x23861c4831e913f)))) (q (q (q (w 0x118a471c2f91031 0x118e1fe88831026 0x97612e825b0929 0x1a62409c8351169) (w 0x20cc24a469988e6 0x7d423583cb0f62 0x7cc08b82169067 0xbe404084aa842f)) (q (w 0x6540df44ab83b2 0x7840f488da91cb 0x34008856691cf 0x159e2bd80070af6) (w 0x4400680070a25 0x1c091457b8d42 0xdbc33446a18022 0x3400385d891d3))) (q (q (w 0x1aa2475c66f0022 0x165a476c413081e 0x103c2bd48ef8182 0x103c443867291e3) (w 0xfa420f8491012a 0x162a443c211093a 0x1d6c47848f38786 0x3400385c50246)) (q (w 0x117c46d813b0022 0x5f43a988870756 0x114424847538422 0x103c3f5488788d2) (w 0x7bc1f483f70af6 0x12743f5c75303ea 0x13ca243c753090e 0x1bcc00348f18826)))))) (q (q (q (q (q (w 0x1d4c0fa81ef11e2 0x1bcc00648f18fd6 0x7bc0fa87eb11e2 0x1bcc00848f18ea6) (w 0x7d40f787eb11e2 0x121c0f388f30ea6 0x1d4c0f781f511b6 0x1d4c0fa81ef0b8a)) (q (w 0x109424580c6890f 0x1fac243817d0ea6 0x21c03e8574890f 0x4400384fa8aeb) (w 0x1c2ee45c5801a 0x161a379c00d0022 0x1fc30a47538182 0x15522bac5750ad6))) (q (q (w 0x5230ac0e301ce 0x1a4437947eb801a 0x3c00984fa8d23 0x1ab2379c5df0012) (w 0x1b3a478c6250282 0x1b3a47ac25904be 0x702367c25504b6 0x58444848f7810e)) (q (w 0x23e620a866a9123 0x10c36245fd8bfa 0xaa4439417582ea 0xeac1d3848e90e7) (w 0x1054207867291f7 0x23fe0a9818a91fb 0x89c11282310fad 0xfe01f80d88faf)))) (q (q (q (w 0xa5a480c3c30f61 0x240e1c9838f06ae 0xada3cdc79b0f66 0x1b72482c4490e32) (w 0x12a236ec3490222 0xf1c44a4085810a 0x242603780c4920f 0x1eca485c431069d)) (q (w 0xc341c7490d84fa 0xc3c14b430d901a 0x1c8a487c38f0722 0x3fc422491183da) (w 0x244e2258516908b 0x109c39c827f047d 0x20e0418084922b 0x1bba042c1ef0425))) (q (q (w 0x1e041c949178f02 0xe4c1ad87809233 0x1054333491b8722 0x1dba2fcc5f9123b) (w 0xfa421347a58f4a 0x16ce2ba85b2923f 0x128248ac2cf1229 0xd1c1c8838f121a)) (q (w 0x24862ef838e921b 0xf92295c46f0a55 0x180a491c16b02de 0xfe6213842907f2) (w 0xfe414cc2990b71 0x221c12f83d487f3 0x67428743d58e22 0x1dba287c4790732))))) (q (q (q (q (w 0xa7c21445b9853e 0x16e43ae4603878a 0xf2418c88388ebb 0xf4411f41eb83d6) (w 0xf461a3850c8633 0x1092487c115121d 0x10542ca43eb87d6 0x12b420286a8924b)) (q (w 0x6662588198880b 0x66221ac2a90869 0xfaa02fc11f00be 0x1104035411f879e) (w 0xdc42cb4199887e 0x4242d243eb8b0e 0x10342018674887f 0x47e0c1811e8807))) (q (q (w 0xa4c2a8828d0ab9 0xa4e42c8210851b 0x110620a84130ce1 0x19bc3e084110d3d) (w 0xe9411b83a70cb6 0x47e252811e895b 0x1244167825f0639 0xf2c35e44b18926)) (q (w 0x102433a465b879e 0x20ec2b5469f882a 0x1ddc2b746a98ea2 0x2042b247518ea2) (w 0xcaa3bbc2d90aea 0x124068483b82c2 0x24a620a867a924f 0x1a8609d800d0d41)))) (q (q (q (w 0x129422f81f10925 0x24b622885389257 0xcc2497c14d0b15 0x1da41bd49318086) (w 0xfa42ad49338906 0xfa432349358aba 0x24de204840f0c92 0x103c2df83e90b79)) (q (w 0x201424e49398812 0x1bf637e871e9277 0x2c49ec1670409 0x1a841f1493f8356) (w 0xfa433a43e391b6 0x250620a88fd0812 0x20043384943812a 0x251620a88fd0826))) (q (q (w 0x247a4a3c9250129 0x1a7c04a49498516 0x1041ef81669297 0x128428e88150672) (w 0x8141a9849f0406 0x3409081cc8673 0x614483494d800e 0x104c34f88eb0ce2)) (q (w 0x144a4a7c41511fa 0x2524a8c4f30816 0x105404a495391fa 0x81a4abc67b12ab) (w 0x25662a282078d42 0x253c338817f1161 0x253e20989410d3e 0x12824adc8150941))))))))) (q (q (q (q (q (q (q (q (w 0x201c441490b9216 0x2504338893b0942 0x257632888fd0826 0x12940fc865b0929) (w 0x2586477858e92bf 0x1e9a347c0c10d1d 0x3042c749638516 0x259e20a862a92cb)) (q (w 0x172e31885cb0411 0x1432033c14300cd 0xe8423f463186a6 0x10c443443a18746) (w 0xe8e1f483e5123e 0x172c20a80c111d1 0x172e20a85b088ff 0x1a82434c3c30929))) (q (q (w 0x1512100c2010eda 0x80637a8201102a 0x1db611382210769 0x806100881107c5) (w 0x80240ac1ff0411 0x1fc637a87f11256 0x1faa474c3630191 0x15123f5c0070022)) (q (w 0xe6439d492b8366 0x5fc2f049698d7a 0x142c06085cc8bc3 0x8fc1e684948a17) (w 0x12522e6c4a50622 0xd841fd496b879e 0x12942a2894c87f7 0x25043ac84a0929b)))) (q (q (q (w 0xdd404a84150cf6 0x80433d4759819e 0xf0c4af86e303e2 0x1a7c47e84a50616) (w 0x105420986710cde 0x257433d41f1812a 0x7c404a841506de 0x186c40a41f18eb2)) (q (w 0x7c423f42018b8e 0xeda0f8c0950eb2 0xc2e2528159029e 0x19a223fc8070941) (w 0x10542e3c5b106e2 0x7c4371c0950c37 0x205607a85408eb3 0x1f8425086bf0fe1))) (q (q (w 0x1a7c4a086510ce2 0x23f437a84150826 0x11fc33847f1812a 0x105420989410ca2) (w 0xc9c4aec8fd08ff 0x220a3acc0950eb2 0x1d64101894110ee 0x184a3acc0950fe2)) (q (w 0x1d644b347f1882a 0x172a3acc09512ae 0x7e44b5487786e6 0xb5405a495f894a) (w 0x4c27940b5859e 0x23406a4967801e 0x19ec20686b4811b 0x184c0eb867881ab))))) (q (q (q (q (w 0x25ae0f885a88d6b 0x34003801109ed 0x13c407a874289ef 0x1734294855103a6) (w 0x117413d8873129e 0x12843f0844b08be 0x184c3388677093a 0x250434f86690ca2)) (q (w 0x105420984ad128a 0x1d642fc8095094a 0x14a64ab896b06e2 0x19dc241853b10e5) (w 0x127423f82f50896 0x19a430986790d6a 0x14a420a894111fa 0x2544b5837112ae))) (q (q (w 0x228a241c7590bf2 0x235a0f5c7e103d6 0x11fc0f5846103be 0x1a7c3288671093a) (w 0x104c256894111fa 0xdc404784a5082a 0x254241895712d6 0x23e0f8809510ee)) (q (w 0x89c007822300b9 0x23e04785fc83bf 0x7ae33584110d25 0x217a047c08f0e5d) (w 0x126c37041f18fea 0x120e25283c307d2 0x7c2256c4550921 0x5ac35040c38186)))) (q (q (q (w 0x14a606085b083e3 0x1c8446d453b8c56 0x173610981f303da 0x2562349c0eb0a81) (w 0x24123acc18302fa 0x84c04747f58a8a 0x1c2638487ae90e7 0x21de09d80111299)) (q (w 0x235e09881350319 0x1d624a2c6930b0d 0x1d6610886f5065a 0x17361f485cd0185) (w 0x2492477c8ef0b0d 0x23c04a88730212 0x247c21888a48213 0x83c1d288db0746))) (q (q (w 0xfa42e680c30226 0x30e0ef81ed03e6 0x424061843f0429 0x17aa1d1c08f12a6) (w 0x7cc1d1843f82fa 0x254c08480c303da 0x2562061c94b011e 0x7cc0f688d11022)) (q (w 0x20141f141098422 0x5f41f4849d0dea 0x254c06181090306 0x23c3d785a5011e) (w 0x214446686a08747 0x105447543e391b6 0x60c0be83a303da 0x23c04a89530212)))))) (q (q (q (q (q (w 0x23e04a869f0186 0x127a061c68f0b85 0x1922084c45f0962 0x15ba1d1c58101e6) (w 0x15b22e6c0ed01ce 0x3cc2b2468f8182 0x236c3fa47af81da 0x39c2b147f58022)) (q (w 0x1ea2452c58710e7 0x61c08d48cd87d2 0x13da492c2130422 0xbec33c44f78d46) (w 0x242c23f46a38ae6 0x23f4475817d0e26 0x1ea424386510cde 0x250420984150ce2))) (q (q (w 0x774492447f8d3e 0xddc047869f08fe 0x1ea608688568cdf 0x14fa42bc2fb0c69) (w 0x1a8c147855f05f6 0x19a2485c37b06fa 0x24ec1a9862b0182 0x1a7c4a0847f0a1a)) (q (w 0x172c337841511fa 0x8433b45cb8e5e 0x199c286850f067a 0x175c32785c7116e) (w 0x23f434f847f0ce2 0xdcc2098415081e 0x143e1bb808f019e 0x11fa2e3c5570fd5)))) (q (q (q (w 0x3c42a0447f83ba 0x11fc109466f8ac6 0x172c396850f01c2 0x143e42b856c88ff) (w 0x22722e5c4150ae5 0x159242bc181021a 0x14fa492c0eb01e2 0x2496492854301ce)) (q (w 0x171249dc1e30dd9 0xb5403b45c58b36 0x24a203bc0c50192 0x51c05142d588fe) (w 0x28e0a581cd039e 0x52e086817b0431 0x73e20987f70d5d 0x1c5223fc10d0611))) (q (q (w 0xf4c18e47158a8a 0x253644387111092 0x25ae10582d5094d 0x11d44b5496d88de) (w 0x25ae021881e88eb 0x25be10582d5039d 0x2302389c1350e25 0x1a7c3fb87130eae)) (q (w 0x82c16a897191fa 0x11d64b7847512da 0x25b625384790d79 0x23724b9c81111b5) (w 0x25b437a84870e26 0xb5423a896f0f2e 0x60c4b644758416 0xb5423a81e30422))))) (q (q (q (q (w 0x9ec1b144758416 0x18ac294866892df 0x4c423c80668a53 0x4ec00388de80cf) (w 0x11ec25348df801a 0x155c26787ea88f7 0x632349c0eb0d26 0x141c40c47eb82de)) (q (w 0x22d61e188b492eb 0x1a024bbc40f0afd 0x1dda4bcc58105ee 0x8dc3bf47778376) (w 0x25e00780968eff 0x1d2a4bdc4870e25 0x8ec302497d81ee 0x23660f088d88c0b))) (q (q (w 0x20ca0d6c22d0359 0x10544a748338262 0x1cd64688734929f 0x23ca3c1c2370f05) (w 0x41c3cd48f388d6 0x5d607481748f37 0xfe227ec74509f9 0x79c40943f9826e)) (q (w 0x24361b4890c9027 0x110a08fc487023d 0x25a4bfc39908e2 0x8bc30240978026) (w 0x6b611b81ac8c0b 0x24523c1c25b0f05 0x5fc1fc491591a2 0x47e099811e87f3)))) (q (q (q (w 0x81a453c235114d 0x129c46881c91116 0xbc401587d28393 0x81e0b686a08057) (w 0x1a723e9c16b02cd 0x83c0e4488b88ea 0x23b43ac81e303ba 0x25c425384790d7a)) (q (w 0x1a5a0e4c70d039e 0x222c24381cf8812 0x16720f1c4750392 0x4c051420f8826) (w 0x22d4409884f0366 0x23f42d089010786 0x1cdc204820f1066 0x1c9408881e708de))) (q (q (w 0x28e0f181050392 0x724051848712d9 0x78c08885a48147 0x1c961128442841f) (w 0x83c38883890f89 0x78c0e481e70146 0xe4c3ee83208147 0x8540ee843e8393)) (q (w 0x28c4b6893b0426 0x158c071854083bb 0xe3c187880c83c7 0x83e1ae85c483cf) (w 0x83c1c78765093d 0x24ec39084750d22 0x28c0ee896d1166 0x28e38680a30f1a))))))) (q (q (q (q (q (q (w 0x3400881211111 0x236c090c13b000e 0x18b417a862e8277 0x1654208859c83bb) (w 0x28e0518094841f 0x1662187c4110cf5 0x101c33d4321928a 0x11ec051443f8d72)) (q (w 0x11ee3d1823e8147 0x161a187c30f0d5d 0x77431a41e383c6 0x85412284a083bb) (w 0x1692122c35d0722 0x1ebc2d6459d818a 0x3c42a6462d8b9a 0x193407685c28d73))) (q (q (w 0x8140af88dc8e23 0x1d6635c856e82bf 0x146427886c70835 0x1064364441b8a3e) (w 0x106e20d837f083a 0x10762c880ed0b0d 0x13c631e80ed0b61 0x1b262e880ed09d1)) (q (w 0x2523b2c3530b45 0x110404a478d91da 0x179e2f3823e8f47 0x9ba3eec7131181) (w 0x1044334481384ee 0x2c15c46878d0e 0x104431e488b8082 0x3cc29f46458c8a)))) (q (q (q (w 0x1c0c1b148b381ea 0x205640a8590916b 0x1582122c1110489 0x3942b948dd81d2) (w 0xae002802a9277 0x25161a383490b49 0xba6112822105d1 0x25b61d383a90845)) (q (w 0xba22d9c7770b65 0x5f43504777860a 0x25c61ef849c8d43 0x26062a080ef0ac5) (w 0xea4c1c0a501bd 0xee214826302aa 0x89c112801310d9 0x21b61f4885e82ab))) (q (q (w 0x1ac23a8c7510c1d 0x1502358c403080e 0x1142b0498581d2 0x25be453896e8ac3) (w 0x24942bc86150b6d 0x13c6278866a8c2b 0x249634a80ed0c8d 0x19ac31e80f50aa1)) (q (w 0x262607a855a930f 0x158a2dec9250b79 0x3cc2bf492581ca 0xe94462498b8c8e) (w 0x8cc11a8362918b 0x26264c48694931b 0x22cc2bc80ef0aa9 0x263e0c1889c9167))))) (q (q (q (q (w 0x26462398373094d 0x264e31e840d0c8d 0x2656344840d0cd1 0x201c1cc827f1169) (w 0x162613d8588916b 0x162242ec27b10b9 0x30a13bc2771246 0x1ccc23d40c39322)) (q (w 0x1ac4339447b88e6 0x23ec411848e8b13 0xd32339c35706b6 0x1e1444e434d86e6) (w 0x10342cf46b183ea 0x4541c947338b2a 0x262c34a4785853a 0x107620e85988d2b))) (q (q (w 0x225c1b980c10b51 0x10c244ec9951047 0x8cc297498b87d2 0x23be1b988ee8a5f) (w 0x30433484070d15 0x8fc1b985a905da 0x23bc1b088c506be 0x30e061889d112e)) (q (w 0x30e06188230d0d 0xbb645987590c7d 0x8323acc4070cd5 0x101c34b48238d52) (w 0x3841848614913b 0xd8c1b58776918b 0x8bc11884730fae 0x25c06085ae8eef)))) (q (q (q (w 0x7fc061865502aa 0x161a04bc47305b2 0x18da060c591124a 0x1342e84097812e) (w 0x30e4be80db0132 0x23ec21d82811081 0xd6c182867308f6 0xa06239836b06ae)) (q (w 0x1f1a21dc36b112d 0xd8a23dc2c9059e 0x22d44c6847b10ba 0x195623980d50876) (w 0x1aa43d78049104d 0x1a7431385c30b0a 0x111c0c9867b0c9a 0x21741b182c905a6))) (q (q (w 0x25432a8373011e 0x35421d88b5131a 0xf741eb465588e6 0x1e1c086820512de) (w 0xb4c38184470342 0x217404783630592 0x25c2d28655094e 0x35421d88b5131a)) (q (w 0xd8a164c43f08e6 0xb2211ec23b047a 0x25c21d823d0f2e 0x169414087a2812f) (w 0x101c3244097812e 0x11cc45a87a2847b 0xe4a04bc0d5012e 0x1b12140c29d0206)))))) (q (q (q (q (q (w 0x16aa0bbc04502ee 0x25214ec61901da 0x1a8204bc09712ba 0x54c1ea42c98306) (w 0xf5646d871486c7 0x88c20683e10cbd 0x1ddc2218499044e 0x25c11382250ca2)) (q (w 0x26142c3409788e6 0x1f1c23d824c8877 0x128c3c0424d812e 0x9361a1824c88e7) (w 0x1c9223dc3cf1059 0x141c16f44a3844e 0x15d42d985aa8cab 0x1594198856a8b67))) (q (q (w 0x1a860a086268ce7 0xaa362c04501a1 0x6dc0fd402b804e 0x1c96329837e8e2b) (w 0x11740fd81530ee1 0xe4a3bbc1b7090e 0x16427a47af922a 0x11743e642c38586)) (q (w 0x1f840b787aa89eb 0x1c96392874282df 0x16603d80590155 0x2bc03a829900a9) (w 0x181c20a867680f7 0x181e3f3873c815f 0x45608a87b30729 0x15ba33bc0ff01b1)))) (q (q (q (w 0x11e41df473d81c6 0xb5616a863e877f 0x23c24a825d0639 0x12941e7842502a6) (w 0x123c3bb849488f3 0x11ca1cec3cf073a 0x12941ce8381070a 0x18141e385e6873b)) (q (w 0x11ce1198239052a 0x170218cc3190a8d 0xc5c4af421d843a 0xe142f1439d873a) (w 0x12941e78423084a 0x109623584e0870b 0x1db2270c88b02cd 0x1d422f1c46b0786))) (q (q (w 0x11a449645e78d52 0x40c14089208c0b 0xd7407d838e8503 0x1aa6377892081f7) (w 0x1e22377c6d90cbd 0x177a3a8c7e10756 0x1dde1c684990ede 0xd1c2ef838b0595)) (q (w 0x1f5e3b687c08f8f 0xe7a3f3c46b0786 0x1c6c235844f0bca 0x13d43a845e5879e) (w 0x1fb41be47518f9a 0x17dc3a184ef0a36 0xa2c2a8866b130e 0xfdc0b783f90ea2))))) (q (q (q (q (w 0x1db427a863d11d6 0x1f3422f85e50786 0xfe6235886903a6 0x2542205c40b0ddd) (w 0x228a205c40b07d2 0x217a3a8c3e90db2 0x17da13ac3e104ea 0xa021fcc3f90882)) (q (w 0x9541da428186da 0x1ad431e43b58f82 0xbe403f82dc8f83 0x19a41b6853a8fdb) (w 0x1a7c2fb453b86d2 0x158c03f86c48bef 0x7442ff8494905b 0x6b442081e68bff))) (q (q (w 0x79e3a48704835b 0x10a21c0c3810191 0x1e7c4c14429878e 0x7bc256479f82ce) (w 0x2176047831c895b 0x123e24787150929 0x209a38ac117011d 0x23a445c1d90e92)) (q (w 0xc543c2489786da 0x1e1648785df062b 0x6b245ac8311105 0xf0424041ad8216) (w 0x1206213842302e6 0x128444186bf0bc9 0xf1c370813107d2 0x1632477c39f0eae)))) (q (q (q (w 0xb1c3ef48fb86ba 0x245604480d88fbf 0x1ed6275852d0f69 0x854109815303e1) (w 0x11c41cf83b89243 0x177c1c48262925b 0x211c30f42638716 0x16400b874c908f)) (q (w 0x80a3a6c0d1015a 0xd1c24f83350a3a 0x227e44f84628a3b 0x18fa41ac8351071) (w 0x11ac43445cd8b9a 0x4bc1fb87349073 0x21a6238888e8e6b 0x20416f86f711c9))) (q (q (w 0xfe2447c2f90def 0xa2416f49518eea 0x22be08388ae92bb 0x257e48f81570dc1) (w 0x3e446a87471241 0x1d1c108496f840a 0x2dc130877c9307 0x44c02b40b38166)) (q (w 0x1df6237883484c3 0x102e279840b0e4d 0x259a279c4130be9 0x72c23784f30e62) (w 0x24f2092c1a3024a 0x1af20d1c18f1016 0x1af20d1c1a3090e 0x4bc0ae81a3030a)))))))) (q (q (q (q (q (q (q (w 0x22443c6415d84be 0x1df43ab815d000e 0x72c0d2825f077a 0x11bc39b802f0046) (w 0x8e0cd8125038e 0x12541e683c90d79 0x8e0e3846f0046 0x256c2a2839d1295)) (q (w 0x1cdc004819b0bbe 0x1df20aec1c708de 0x68e0cd81a50cb6 0x5740d18811000d) (w 0x11bc39b819b0046 0x1e320aec125038e 0x6940ae839f077e 0x576092802f0396))) (q (q (w 0x16dc0d1c0e50b99 0xb6a1cec62d0af2 0x8c004867b09fe 0x1d5c0e3846f0e6e) (w 0x23b40928955034a 0x494050809b06ea 0xe7a011c09502ba 0xefc1de83cb12e6)) (q (w 0x66c0d2846f0046 0x20dc092802f0396 0xe7c3f2878c8047 0x26e0e581a508de) (w 0x1d5c13587751071 0x58c3ad83e907ca 0x8c00781a50136 0x26e0e3846f0e6e)))) (q (q (q (w 0x1df41e7885b0a89 0x1cdc0d2819b0136 0x101401181c708de 0x2864bc86968137) (w 0xedc15583a702bd 0x8c0e5846f0136 0x8c3ce81a5073e 0xa3414886968047)) (q (w 0x49634c80968137 0x57631984070c55 0x57e35b84070cf1 0x17f20b1c3730ccd) (w 0x19820cdc09508ea 0x1e2418e41a58bc6 0x20e43d582d10e72 0xb7a0e3c8d11202))) (q (q (w 0x12520e5c2f70102 0x21ec2db426b8f02 0x28c29d819a851b 0x8e01181d08147) (w 0x25ec33e832d11d5 0x1e5c33d80a30bee 0x24ec2d840a38146 0xa4617a837a8337)) (q (w 0x8e23780230399 0x81a0e6c6d701bd 0x10ec2c842078752 0xb6e24383f88557) (w 0x102a0d1c0a90345 0xdc419d432d8012 0xea61b4851c8677 0x18221dfc96d07ad))))) (q (q (q (q (w 0x1bd445143d78eda 0x47e0fa811e87cb 0xc621fcc5e30905 0x8ec23941338266) (w 0xc663b683b48477 0x223a1dac36b117d 0x121c4a8440583b2 0xe161c284788817)) (q (w 0x2532239c3a511dd 0x41c03d447588d2 0x11e61d5877680f7 0x17fa126c2e90499) (w 0xdb407d42e988de 0x120e23484ac81f7 0x47a196c00f0659 0x3a40bb411f825e))) (q (q (w 0x8ee117823a82ef 0x1a126c36b0499 0xe6a256c1f303da 0xbd429344f38796) (w 0x14763b085aa89ff 0xe3a29dc1d90a4d 0xd242d145b18222 0x1be43ef880c8b9b)) (q (w 0x28a2fac3690666 0x1bd44ac40a392aa 0xf8c467800c8bef 0x17ae2fb85ea87c7) (w 0x16622b0c5610b85 0x1d9c2a245ff914a 0x18b6286867a8c13 0x196e4a980950d3e)))) (q (q (q (w 0xf2092c955024a 0xf605c80b70226 0x1d4205bc51d0b81 0x1a8435740b99316) (w 0x185426783208a3b 0xf8410383e68ccf 0x138c1208654840f 0x195624f864c87c3)) (q (w 0x166233ec6f5069d 0x14ac0354699902a 0x1abe10386a188aa 0x2dc0ec87230ac9) (w 0x2de2e085ab03a6 0x93226dc2a909b5 0x1d4a126c30508da 0xd742c7835d06da))) (q (q (w 0xd742cd86f2860b 0xe601c805688db 0x171420688110b3d 0xc161ae83050b2a) (w 0x1ade33484150bf5 0x23f2182c369060a 0xe0c04a869f12be 0xfdc3b74305860a)) (q (w 0x1bce22887a08daf 0x1bbc22c82cb0bbd 0xe0c1b483e90a2e 0x252c1ed83050272) (w 0x4e41ae87328273 0xc1617c87b48273 0x4ca1edc0a30f0d 0x15ea099c3e90faa)))))) (q (q (q (q (q (w 0xf8e47583e3081a 0x12821eac6f307a9 0x205a09cc1391286 0x134425e445985fa) (w 0xb04019806d0436 0x18426080ab015a 0xbe406887f30996 0x6c26080ac8067)) (q (w 0x209c06880330996 0xce0ec82f900fa 0x1b52030c19b0c79 0x132c37d82df0506) (w 0x24820cdc4c90a2a 0x68610182050342 0x1c0426e842f05b9 0x22c413e87aa8437))) (q (q (w 0x166407985908583 0x1064324442f8ac6 0x12141e0864d0dc2 0x106614582fb0a6a) (w 0x74260c2530585 0x135405680ab0382 0x106425c84c509ca 0x19041bf837b04e6)) (q (w 0x68c17d85cf0c72 0x7020d1c07d06ee 0x12e427284d502e2 0x1f404a81a30a3e) (w 0x179c307864b0ade 0x22c04985d08347 0x1066238888c8127 0x21b218ac3150685)))) (q (q (q (w 0x23ca268c3e90fc6 0x14d63f288b1029a 0x210c2a283631171 0x3a42df43638406) (w 0x1cf22a2c6490aba 0x190c31d854d035a 0x153c2ab81ac8b9f 0x173c07280e90a7e)) (q (w 0x212c15d823e8a9f 0x155e3a886e08577 0x16fa2e7c40f0129 0x1a9a31cc55d0086) (w 0x104c2be46418dea 0x169409c87848d4f 0x82c21d8925083a 0x16442c385930b36))) (q (q (w 0x1e1c3a382128877 0x35e02580d68dab 0x1f92048c0910ced 0x125233bc8df11b6) (w 0x35a377c3cf0f22 0x67448240f781ee 0x26607c80988df3 0x23a391c50d0d75)) (q (w 0x245c1a1472786d2 0xd0e1b4830d068a 0x1c921a2c07d124d 0x1c9607981db05f6) (w 0x2422398c7af0721 0x2e448f4107820e 0x5bc1e183188173 0x1cde0ab87d88e67))))) (q (q (q (q (w 0x15a22f8c0a30be1 0x123c2c1473d8b96 0x1064057458385e6 0x1ea404285668833) (w 0x1d1c1ed456790ae 0x21cc30a82130ace 0x159e067857901c2 0x1162a480450c25)) (q (w 0x25ec10281610e75 0x5ac228874082c3 0x1aae10280a30d56 0x45c0d0474182c2) (w 0x1d063a081610dea 0x58437a80ff0341 0x58437a81a08ea7 0x155449885b68343))) (q (q (w 0x128419e84ff0c32 0x814101816d0326 0x1d4c04a87410bf2 0x74c0d0811301c2) (w 0x112c30045558146 0x1ff447845558aaa 0x34426584b511ee 0x17042af80870086)) (q (w 0x74c0fb85550c4a 0x1d0404781610bf2 0x3843a980a3012a 0x1aac14981a10226) (w 0xf741b1411382c2 0x1f441fe88010d9a 0x121c08986f508a2 0x95c39b86bc82c3)))) (q (q (q (w 0x121c24a8389063a 0x22e40ab815305a6 0x81449081130bee 0x121c26c845f0dea) (w 0x55c3d886bc8343 0x6842fb88b902a6 0x12c20fbc4870226 0x84c3f5811909b2)) (q (w 0x7dc09881af0422 0x80c24381a1093a 0x7de23583b68343 0x2c0b383dd0d7a) (w 0x55c0a6820310c2 0x206c2fb82051172 0x5840d0849f0942 0x58608980a3090e))) (q (q (w 0x222a0d0c0a3108d 0x1ab42ac857d0086 0x3840b081a10826 0x4440828587012a) (w 0xa4e0b080a30daa 0x28c14981190da9 0x28c36a429382c2 0x204311436382c2)) (q (w 0x25bc2b143898b02 0xede05185b30dea 0x28c37a896f0b19 0x16cc2fc83b70102) (w 0xa4c0f543b78146 0x154408685948963 0xcc37f44d986c6 0x16ec35680338086))))))) (q (q (q (q (q (q (w 0x25407084d90826 0xa4c0b0869b06c6 0x7640f344138bf2 0x2542dd86ad0092) (w 0x7040ec821c83cf 0x142425c84e5068a 0x79c0a0824305be 0x25407081130826)) (q (w 0x58434d83630d7a 0x79e1db85f90526 0x19e21a2c1d90cf1 0x137428d852d1266) (w 0x10541a281c109c6 0x1a6c04a80e10282 0x12c41db829302c2 0x1d240df414186c6))) (q (q (w 0xdfc28f834589ca 0x15640ec8671051e 0x79c08081410d5a 0x58434d836301c2) (w 0x1a9c25883b70526 0xff20a0c1a1012a 0x68610184630366 0x79e31184090bd9)) (q (w 0xae2149c0a30c25 0x10542f642b98652 0xef2149c2930146 0x141c16f8241125a) (w 0x80c0c981bf09c6 0xf841dd4329920e 0x64c21c843d037e 0x74c10183fd113e)))) (q (q (q (w 0xd161a2850886c7 0xf741dc824105be 0xd8c4348205116a 0x74c0a781590652) (w 0x21fa0acc1810422 0x61c4c1410d821a 0x16cc0ac85f7021a 0x17e408c81010d36)) (q (w 0x50405181610226 0x1da4282410d8526 0x16dc2da811989b6 0x12720acc565043a) (w 0x103c2258043126a 0x154a0c0c4db103e 0x1a32019c1810066 0xce019855f12d6))) (q (q (w 0x14fc40c80430da1 0x105401940438aee 0xce40ac80430067 0x44c2fc811b012a) (w 0x3841498141075a 0x58434d8417021a 0x4642cb4159815e 0x158c37a896f0b46)) (q (w 0x176a08cc6f512de 0x17e408c8503068a 0x58434d80e10526 0x4661898159015e) (w 0xae40d9897109c1 0x464101820506e2 0x466089831302b2 0x8440e9814f0651))))) (q (q (q (q (w 0x4642fb8183078e 0x50414981130bf2 0x25da08cc1610d36 0x15a20acc183120e) (w 0x201428b418192ee 0x15a40ac85f70302 0x44c2fc81190102 0x1f1a08cc2930282)) (q (w 0x1bd41f4850d0db2 0x50408c81390ffa 0x1c7c05b81be82b3 0x1a3205bc4b909ca) (w 0xb84154857705f2 0x9401d418185be 0x961c585df04c6 0x24b401280090291))) (q (q (w 0x2dc28481810482 0xd1c24e841f008e 0x84430481b311c2 0x1bd42fc81310e8e) (w 0x254149810d01c2 0x28c08285b3094e 0x50409c87fd015e 0x80c0c981610232)) (q (w 0x80c49f811302b2 0x46409c87fd02b2 0x960a081130146 0x19cc38282f90b81) (w 0x2de012873a8077 0x142425c871f1271 0xf741dc82410302 0x6340a681571106)))) (q (q (q (w 0x16d208cc0af11ae 0x1c1401d84e312ea 0x46410881d3037e 0xee10280af0146) (w 0xea401d84090c71 0x17e40c980b70ffa 0x3840a081610226 0xa4c09c8025021a)) (q (w 0x28c08285b3012a 0x1e542a0403b8406 0x46620485fa816f 0x46415482290ac5) (w 0x145438080af0bf2 0x1684149810d016e 0x9401d81610d36 0x25bc2d0875901c2))) (q (q (w 0x9401d86f50e16 0xf7c3fd849c816f 0xdc415c876b094e 0x2dc19c811b0406) (w 0x58408981a1040a 0x2de01d8025021a 0x8440a6815710d1 0x4663fe83990616)) (q (w 0x59c0a680031111 0x44c18582050422 0x28c3cf820482b3 0xff421e81590226) (w 0x17dc38581190406 0x44c05b831308e2 0x17da05bc0250282 0x46608983130232)))))) (q (q (q (q (q (w 0x2bc02184090065 0xeb42fc873b0232 0x1a6c01280e10282 0x254051857502c2) (w 0x43401d80b70526 0x2dc067811b0672 0x1b540b0810d0076 0xf2012c0a302c2)) (q (w 0xd9429780a7059e 0xfd43e984e10006 0x67c0d8849d0a2e 0xb2430483130366) (w 0x814101887f0306 0x84c08b80ff0e2a 0x9438486e50422 0x9605186f50226))) (q (q (w 0xce1ab87891235 0xd1c09c85f50d51 0xf6013804e8077 0x28c3b98865014a) (w 0x2963fe80ae8087 0x109a053c3ab1255 0x112405740b787ca 0x44e22b80ae821b)) (q (w 0x466213843107c9 0x46e09c83470665 0x506235892f03ed 0x16920acc76d0cb9) (w 0x201c05741618272 0x61c15087308303 0x67e0c18216831b 0x1c7a0d0c437015d)))) (q (q (q (w 0x145425c870112ba 0x1fd20d8c0870a3e 0xc4c252883b078e 0x84a108c399024a) (w 0x22020fac0e103ea 0x3240b042178d26 0x4ea10ec3870706 0xe7a09dc36b094a)) (q (w 0x8a63f388b107da 0x98e2a180e50a7d 0x98c07780e90ac9 0x98e09c867a81df) (w 0xa4e2f7845b12fd 0x34414482850f59 0x66e03f82f70336 0x15ca154c717015d))) (q (q (w 0x58e44b81630102 0x2ba15cc3990d41 0x11a405742b18562 0x6760ce80ae8593) (w 0x2ba170c455015d 0x111c05742f98886 0xca61cc80ae8627 0xe7a199c42d08c9)) (q (w 0x10b40d54339885a 0xd1622880ae8357 0x2ba157c2af015d 0x11c405742b5856a) (w 0xe0e22980ae86c7 0x2ba0d3c1a7015d 0x10b43ab43878ef2 0xe7e216878a8733))))) (q (q (q (q (w 0x2ba1d4c70d015d 0x203c05743ab8bde 0xee638180ae876f 0x1d7a1ddc719015d) (w 0xa1c05743c7885a 0xf763e880ae850f 0x2ba1f0c42d0f05 0x10b416543ed8a72)) (q (w 0xff636d80ae8597 0x2ba209c849015d 0x1fbc057406b80d6 0x10de2168460883f) (w 0x2ba21cc445015d 0x10b4389443d8f7e 0x111621688328887 0x2ba223c887015d))) (q (q (w 0x1b3c05744498f1e 0x114e47a80ae88a3 0x2ba22ac7c5015d 0x241405744578a56) (w 0x118641e80ae88b7 0x25ea231c969015d 0x11d40574465885a 0x19e216806688d3)) (q (w 0xaa238c42d0fb9 0x25c057402b885a 0x11d63cb80ae812f 0x2ba0aac155015d) (w 0x1fd405741998332 0x136630280ae8963 0x2ba251c4a3015d 0x10b43e344db8e36)))) (q (q (q (w 0x140e43480ae89c3 0x11ca241c483015d 0x1d540574473885a 0xf561ea80ae8a57) (w 0x1162099c133015d 0x20a40574459885a 0x14fe35080ae8a73 0x2ba2a1c6f3015d)) (q (w 0x1abc0574125824a 0x155637c80ae8aa7 0x2ba15dc2bb015d 0x84405745599056) (w 0x8a621682288423 0x2ba149c293015d 0xc5448740af8572 0xc5607986b88573))) (q (q (w 0x10b639d83c30f19 0x18622afc0f30e79 0xac419a456991f6 0x152418481e68563) (w 0x38407980f10c1e 0x79a2b4c56b0ad2 0x183c46a809f0e42 0x38407580f50b56)) (q (w 0x16341ae86190ad2 0x22bc03785c88aeb 0x25f4044406f81ae 0x184430e870700de) (w 0x12c48a406f898e 0xdc03786bf00aa 0x23c30e86110e0e 0x1ea404f405586ba)))))))))) (q (q (q (q (q (q (w 0x15414e860f0426 0x16341ae85750a92 0x163428880e10ad2 0x45410e890e80ab) (w 0x22602a862680df 0xb241c783570665 0x55c24a8497094a 0x4e4313409f82a6)) (q (w 0x169c087890281af 0x43e30e861101ae 0x17e404486ff0b55 0x169c07d8626822b) (w 0xa7627a862681f7 0x208c0b980b90c4d 0x183c044861d053a 0xcce3748846853b))) (q (q (w 0x169c2d8829d1175 0x6b42068621108e 0x187430884070c46 0x185c454881e86af) (w 0xd5c1ae8349078e 0x16cc36284c909d6 0x6b42b583330bf2 0x169c04486110c3a)) (q (w 0x43c0228549108e 0x16ac30984070c46 0x115206bc0d701f6 0xcce06b862706ba) (w 0x1e1c25083ef0f65 0x4e408885b1048a 0x169c1c7411186ba 0x916313835d0272)))) (q (q (q (w 0x103445d829d0c41 0x1324311861f09d6 0x45436281770486 0x169c2f385b31152) (w 0xb64122810b0ad6 0x152409c86130112 0x3ec2d5810f008a 0xd7429c81110c1e)) (q (w 0x1844199862701ae 0xac442640458c3a 0x3ec2d581390c1a 0x17e431380d706ba) (w 0x254a022c201008a 0x884437408989a2 0x128207dc3630012 0x114421140898112))) (q (q (w 0x105433c410f88a6 0x13fc0eb872e8223 0x17e408888f90d32 0x25424e844b021e) (w 0xfdc218817f02fa 0xd3c1a38353067a 0x88c1c3410f826e 0xd8c1964111821e)) (q (w 0x13fa08ac01302aa 0x9419d87630876 0x17e4063844b022a 0x88c33186570222) (w 0xd4c1a3810f044a 0x1cd2063c1bb067a 0x31c250410f86c6 0x31e1fb83dd07ee))))) (q (q (q (q (w 0xb6a088c29f0855 0x1afc08ac095082a 0x164c1a783cd0846 0x12841fb813706a6) (w 0x31e063844307ee 0x1cd408c822701f5 0x261a07dc3f702fe 0x1c8407d811992aa)) (q (w 0x3ee07081bb0272 0x129a08cc17d0231 0x3ec08c810f821e 0x5fc08741198886) (w 0x43e22180fb0232 0x1e3208cc29b08d9 0x46423687c30dae 0x3841fb84a1021e))) (q (q (w 0x209207dc44301f6 0x3842c9830d0232 0x1c3c06e812a821f 0x10bc20e80e10e96) (w 0x164c07d84870d32 0x4c0d2832c81bb 0x442095c4170233 0x1c1c3424111879a)) (q (w 0x4461fb81370222 0x14441b083110229 0x4dc079873d022b 0x1cbc07d80dd0256) (w 0x22ca0aac0fb090e 0x4440aa863f022a 0x121c09b80dd0256 0x7ec12e40dd81f6)))) (q (q (q (w 0x4ac11f887d011e 0x4dc097813507f6 0x127422e84a5090e 0x5fc38e411187ee) (w 0x1174088869906ca 0x6ec06e84a1093a 0x3ec24380c707ee 0x1944208865c81bb)) (q (w 0x43c1ae830d034a 0x38407d80dd0272 0x23ca06ec137082e 0x13443c6410f825e) (w 0xf740b781118732 0x45634280c707ee 0x4461fb811107b9 0x248c0a480031195))) (q (q (w 0x43c38383390f4a 0x4442f188b108d6 0x4dc09781bb022a 0x1a141fb83dd018e) (w 0x45608c86be8223 0x222088c1110885 0x2261fb80c7044e 0x7c404a82a90881)) (q (w 0x4bc09a89530172 0x4461fb8111026e 0x8bc213838b06c9 0x45c29780b68233) (w 0xb4c08c887903fa 0x4bc09a84a1093a 0x1c840be848707ee 0x2de08880c70376)))))) (q (q (q (w 0x14ba08bc111041d 0xce42ab84a10536 0x4dc08783c30fc2 0x6ec08b844307ee) (w 0x1e8a087c111018e 0x2243c485df0ede 0x4dc250849d05a6 0x173c291408987ee)) (q (w 0xb4c1b28277016e 0x12840638089093a 0x43c1fb83dd0222 0x173c27f86b2816f) (w 0xcf404b85f90e7e 0x2241b28277016e 0x12741ee844b05a6 0x374088810f0942))) (w 0x44c3f7018e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3320711202731244797958),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,1282437145588709876344517400990511179273355296),(17,1121499123901980838),(18,139102583791803),(21,74357129242571347149774963),(22,116009685147786),(25,5050916747325275241643025536123037),(28,524949448326766574443886280849),(29,76473450448213248101073056),(30,83022792745098),(31,999905782454812831),(33,8301998709603099148432),(34,123707273224246),(35,86871082655759),(42,139100435169313),(44,84628054252200188509888531),(46,1058470170803519626),(47,513446645296685062),(48,864778000074915873),(51,8523233532751855820915),(52,15704965174),(53,9187577556224219463794),(55,68917073743771113484394641),(59,810735904394248338),(61,4888625273776661923659067449024654),(65,14351864157160289329175),(66,136902151151776),(68,139104395567159),(70,720663361822531719),(71,15034212505),(72,999917327729549465),(73,7932964726946336424000),(74,46),(75,121510666362994),(76,968380033428332691),(77,131956428898385),(79,5111783782269832223719591739916445),(80,8855446079355061403737),(81,1581239),(82,15503966322),(83,134702188298408),(87,1121525515335147634),(89,4624936620792319960538468557439124),(90,8154420235271450837128),(92,1139543212648333488),(96,864778000343957537),(97,549710364289783516039910400064),(102,990909026547212321),(106,2064618),(107,1013409982253522998),(119,711652313672458273),(123,8191070527389523124363),(125,9335169526507382431777),(126,995415378779332754),(131,86321931640977),(132,626472924587480438006806388888),(134,1108009767241400434),(137,139102986608754),(138,76473745596116228296548464),(141,139103322202307),(142,80273610948643),(143,9187564038826120192169),(144,609136323207223068872374845608),(145,873792345753075846),(146,1761394),(147,124804368777350),(148,4132521059414798778384),(150,873797843311214726),(153,626470506330017337229587062898),(156,16980386015),(157,69823878811474970180681896),(160,9187523510829667762353),(162,5111776358256927579784468160151687),(165,869295894763380881),(172,135255501070438),(174,16107651130),(175,16644964472),(176,15101321372),(177,1004390133312970775),(178,102266125508746),(179,128654404575370),(180,128655344099466),(183,1121528813870252205),(186,2398328957001978265617),(188,86321931649169),(192,71335294367430789385699442),(198,72846082666520359931740305),(199,131954281685136),(200,995415927058309184),(204,9187537010630480781426),(205,29319661214943689786515481),(206,100617462112370),(207,1085491218207809689),(208,135806129561714),(209,614089290961820438820022648863),(210,136904701403248),(211,100617327632498),(212,837769598330101906),(213,819754100241612915),(214,72846193360510994301034649),(216,106690950599804599530684447),(218,101716973584541),(222,11437526296992653131814),(227,616566985868110797346587410584),(228,614086269754220192650973413528),(229,12618009843414642122777),(230,999901932284960910),(231,131956428505135),(238,9150593984536695742522),(239,15772180666),(241,711654513233231905),(242,1008911880251637793),(243,16107618358),(245,15436873824),(250,136902151053345),(251,1121523866068074662),(256,12550848566),(259,1058470170803470504),(260,6711361570),(264,4888642616726969116158018606030962),(267,3914950763908924189811467533164577),(269,1022573837773095336522956595222),(270,15101321425),(271,12470512453668838203410),(276,616566985868110800644585398387),(277,35365286531782856464203842),(285,76473708761182573151494313),(286,131954280882240),(293,117661167575174),(294,75264118800228997450621128),(302,1121531561172869304),(304,7674714826158548066440),(305,15101321294),(306,120960574972061),(307,29319661219450040407744537),(309,616568497062341871219030638776),(311,119860459298954),(312,16711999710),(314,1062978719844090065),(316,129207784546474),(320,76472970819351583290286225),(323,1062978720179503218),(326,1008912430208385054),(328,12987052816778924843040),(329,623996741871657937073822146674),(331,8412728724089973784721),(332,8892357580805304238225),(337,67707852749232456374354064),(340,1062978720179241074),(341,864778000343892001),(343,118211795902578),(346,118211661160562),(347,981902380739747986),(348,68917073752786559076343953),(349,71032915325061543570718834),(352,1121528813870227632),(353,247616118186611489771324874758),(356,16712130674),(357,76473450479734596463829107),(362,8265145753304180457519),(363,1103480874954039442),(368,136905640812658),(369,67707520608741791562473503),(372,75264192524140601371189414),(374,1008911879848984609),(375,9076847545038497456278),(376,9076798001593969664135),(380,1108019663920054386),(382,8412728726839155589314),(384,8412692696941886718105),(385,8412710713539151020189),(386,1020135437826175645975857856537),(387,9187505488733838868674),(388,132504104468625),(389,1040455773703315625),(390,616566985757479887895810031776),(391,2064614),(392,9187505488733100589209),(393,1108019662846050418),(394,864770299802165273),(396,9076843046387410714833),(399,1117015867454570648),(400,1008893188419747873),(401,819754099772031030),(404,129208120270962),(405,1085496717980573866),(408,26296202859679909463449614),(412,15705333875),(417,75264524628598618926366880),(418,139104933027954),(422,1040450275608092807),(424,136902150979737),(433,16577781874),(435,1135028616763613340),(444,9076843046386672410790),(448,1013432526268792989),(449,136905641074802),(450,616566986052618781477324857513),(452,8855256894083166822423),(460,15436898419),(461,15705358563),(462,1008911880251703329),(463,76171514222283411542409331),(464,206716307021912),(465,8855301930079440609313),(468,14899667058),(469,623996741871657937073956601970),(473,616568497505077240885111349426),(474,68917073721255315042222240),(475,1058473471284658290),(476,1108009767979884658),(477,1108009767442727026),(479,9150670557827942711496),(488,1139543212648308955),(490,626472924587498453504558989426),(491,9076843046387410739414),(492,1117024664621220008),(493,1116998822540869784),(496,9298280544710786883699),(497,119858848432296),(498,1139540462124204226),(501,122606016217118),(502,74357940935341041421811826),(505,864777994169081871),(508,626472924513770034453660074207),(510,614090803705735665615608791154),(511,1135037413930401964),(512,1135039063399170220),(513,1966187),(514,36574249186331140179812377),(517,626472924403062544563535626318),(521,1108009767711449202),(524,1058472919313989746),(525,36574175444400737622622240),(526,1008911880251736097),(527,76171182131349938308202610),(528,8302030243596516327454),(530,1121530463137759433),(532,1085494517749383337),(534,16712024297),(535,1008911880117485601),(538,13651113095329869389874),(539,1117027413601452147),(540,76171477328791963172225138),(542,8671014676764995158130),(543,2064624),(544,1884207),(545,1139547061341233267),(546,9298280536463375671411),(547,1139547610493157490),(548,626472924218563573680977756274),(550,13872496542212319518776),(551,1121523315976634537),(554,139104932823154),(555,1121520564311597170),(556,38386083324819199516112626683615920243),(557,74357276816523389419274354),(560,1058472919582457970),(561,16107987058),(562,1139543209829310579),(563,1135043461982617780),(564,5132066192176010650078611258933362),(566,139103322218696),(568,76473708761182573218447475),(569,9335137993614819663987),(570,12550856818),(572,5132056293189426494568793181388994),(573,9187586566721338089641),(575,132504104444049),(576,596758433233301089616807788576),(577,1121523863517569138),(579,139104932995265),(583,616568497062287809880083726488),(589,5132066198221377717020289555636418),(593,135256306376818),(596,1751936541212688390),(597,4464580488031405129753),(598,8412584594056007590023),(599,26039058466),(600,609135416143869414538539761778),(601,1842008533760098310),(602,3449143),(603,3514655),(604,3547423),(605,1860050425496748082),(608,2028471241696026172677569518837766),(609,3514649),(610,3547417),(611,8191075032088863449223),(612,3383583),(614,2810177),(615,106115020071065),(616,9335137998015014084826),(617,80273610948709),(618,10551974489564368805902),(619,3689727158896883679266),(620,76473745587107379573063794),(621,1139547610493419634),(622,3383607),(624,5132046387855612801639656736432243),(626,3547447),(627,873801141846098054),(628,711649014735487006),(632,1008911880251097121),(633,1121524965713928361),(634,9335174030110903435477),(635,1080962878159519856),(636,15052993570294320398402),(637,85771705991302),(638,8412715217138912657565),(639,36574286124867380379582496),(641,1058473471284396146),(642,284755528881373903497283764246),(643,3514711),(645,8043618165941666365471),(646,139104396075228),(647,9150422813660022513722),(649,1053922586415644778),(651,139104597450987),(653,3514721),(654,1135033562148757543),(656,129207717552333),(658,3416435),(659,36574286124867380446691360),(660,119859250970702),(661,9187586558474799693938),(664,710650428004830577800832614425),(666,75264709154592199297220790),(667,69823509818040105039192202),(669,299616551934913580619228512281),(670,3383667),(671,1121525514999603314),(673,9335174032858675486834),(674,8855301933380123099169),(675,626470506330048875623198916802),(679,596755109204125761569277878303),(681,9187537018878160076914),(682,609134811680959608873823649906),(683,9335137998015416795336),(684,139104060088434),(687,83569393803297),(688,1134993977180282895),(691,67706967183888381087309848),(701,1053941280395296874),(705,4990047234383469608629616620806231),(708,16108044394),(709,9076843046387410452648),(718,16912744596),(723,14564114486),(724,1294366),(729,963870386419859479),(732,1085497268072161425),(734,8634085138376321482785),(738,98967590600860),(739,810742502202146832),(741,10200932376),(742,1117016417478860920),(743,107),(744,864771402066083904),(746,139104395993293),(748,80273610948686),(750,1008886590141939808),(752,1085496718383227025),(753,136905372786883),(754,9335174030110903435433),(755,1116998272919207993),(757,102816418201768),(760,12281446446),(764,1753174),(766,1835104),(767,1008893188419813409),(769,1085494517279621265),(771,846818090371742449085144555551),(778,1008893188151312417),(781,122601586679838),(790,132506923532366),(792,1139543212648259741),(800,229),(802,15436611648),(809,2892097),(810,134155184111680),(813,1802318),(819,8265010639266368323617),(823,702645114417979425),(827,616568497394396776992341328040),(830,1139532216458084546),(831,15436791894),(835,15436824666),(839,837753099681783832),(840,1008905284121591904),(842,8634085138375918829601),(845,1117015867252736089),(847,1966127),(849,1116976276981882958),(852,626470506071762930094734590112),(856,9187586552975899041952),(858,1116992768381034553),(859,1785946),(862,1966310),(864,14315123807345938333762),(865,8043744303020015943879),(866,10551893412126692392977),(867,3449209),(868,58034269170230913495998497),(869,1085496717980950733),(873,36574286124865180886564896),(878,8412728727937257840797),(879,1013431426891644992),(880,1139543212648366288),(881,14966013982),(883,9187586568372283441353),(884,15503966423),(885,1445708812874547232),(886,1085473625417785504),(887,9187586566721338212521),(888,1139531664957218976),(890,2072805),(891,284752808613717738307371589657),(893,3449175),(894,12654858277971051143182),(895,26599578080260235488075790),(896,3383639),(898,16926990841650492131688462),(900,869297543963713689),(901,16107421726),(903,999887088878035091),(904,1135012669817626657),(911,10551929453568162258958),(912,132504104575136),(913,1117025214511415416),(914,36573585072016539659739153),(915,14967070873),(916,15436333086),(917,15704768542),(918,12885426223),(919,1572928),(921,75264709154589450182508717),(924,132505715417264),(925,1966314),(926,1245208),(927,15705309280),(929,11806208971939372072977),(930,14899962051),(931,12550873269),(934,389329552765864932019075665589778470084630),(935,13872496542762679066649),(936,9335137998015148204232),(941,1139543212648317098),(942,626470506366937860168909824145),(946,1139547059999432824),(952,72846340947976033335263408),(954,76473450479740094625972418),(957,13872496542762007986201),(959,9298244509318174744777),(963,9150454355355659141272),(966,1917158),(969,106114684543133),(972,1058467972988494029),(973,68917073752772812697968785),(974,15772115083),(976,1121531563521802409),(977,230),(979,596758433233301074223644999712),(981,1121528813870252208),(982,29319698144468883111936022),(987,68916704768357243251392650),(988,1544765462205054998),(989,12987052816778589241376),(990,26599578134303431016497166),(992,1116998272918601785),(993,76473450479738445694050464),(996,9076798002144061571207),(997,1121520017039089872),(998,1121530463808970968),(999,1121520016703463627),(1003,9076843046387410714824),(1005,11437373169657520209951),(1010,9187586566722344992934),(1011,9187564043226314358984),(1012,12953321529),(1014,12618117929806504124441),(1016,12214255663),(1019,15503966391),(1020,1058467972988493963),(1023,1139547610493149365),(1025,1108012517094400166),(1028,8523395679932774531207),(1029,1139543212648243401),(1032,15772115117),(1033,121510666264714),(1036,12618090910408166268950),(1038,3579060207452397232153),(1040,11437373169657520111641),(1043,16926990841650492131713038),(1046,708148856186404542788254556177),(1047,134703127896224),(1048,139104060121269),(1052,1121528813870317752),(1055,15089733922307694649350),(1056,8412728729037172129949),(1058,869291496448450713),(1063,616566986015765833424005963970),(1064,1058470171877130378),(1065,106114214731921),(1066,106115020095641),(1068,12550807725),(1070,8265145767050157392072),(1071,1062978719844090060),(1073,4990044759108075033841701747089430),(1075,134155452776544),(1077,873796744135131270),(1079,9076838540037124964486),(1080,9076838535089524097190),(1082,1139540461050306720),(1083,68916999794653686249390248),(1086,1121528814205796553),(1087,1966236),(1088,810742502202261534),(1090,864790096045736000),(1097,869294794446463030),(1098,1139543212648366256),(1099,14966579353),(1100,138551418429599),(1101,99516541018265),(1102,131956428505167),(1104,1013432525933666450),(1107,123159598211216),(1109,1013431425616298014),(1110,8892141388778314014750),(1112,1121528814205984944),(1115,963853889651286094),(1116,136902151110825),(1118,8892199937224012447774),(1120,9335137998015013798060),(1121,65288783476248604570755208),(1122,8892339555958011396129),(1123,1008925627905581208),(1124,85771571437649),(1126,9335137998015349399721),(1128,16175112368),(1129,138553900851271),(1130,106115221414045),(1132,1121523862846480534),(1133,124806650757288),(1134,1134986275296911391),(1135,1026919682631073959),(1137,103367622207080622914215958),(1138,11437499272096421175318),(1139,1121521114201645228),(1140,76170591758967940576444573),(1141,98967590600782),(1145,9187564043226314096808),(1148,15033172015),(1150,1916975),(1151,1080969476101775532),(1152,1121530463808970936),(1156,87971467567251),(1157,106394622395774242019573792),(1158,76472970819353232557736089),(1160,123708011618457),(1161,139104396075125),(1164,616563056637872157412197679264),(1166,14362001455),(1172,2064431),(1179,1139541010738053167),(1180,1139541008456212510),(1184,16980484143),(1185,2072813),(1186,15101305051),(1187,156),(1188,1139543212647907409),(1189,240),(1191,1139547607003177007),(1193,234),(1194,79),(1195,252),(1200,119859250954271),(1201,596758430023418982762189094944),(1202,102265051111455),(1212,8855401009271242760281),(1214,999886538987937931),(1216,702645114417717281),(1220,8634085111984552419361),(1223,1121528811319795872),(1225,15705047104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x195a05bc66703c9 0x31e004800f0d92 0x3761ce80e11211 0x42087c17f00ad) (w 0x4c05981ed03e6 0xc2448486148023 0x982059c0e101ba 0x61c14c823f006e)) (q (w 0x22c012896481bb 0x22c03880108117 0x4c06e834b0b2e 0xfd413d84268023) (w 0x442ff4071830e 0x38419080710b36 0x28c02a848701f6 0x2cc2c380b3083a))) (q (q (w 0x7b40f9800c8023 0x14a045c219001b 0xd406e80b5004e 0x17fc04584fb0012) (w 0x61c038805501f6 0xc842cd80a3090e 0x9e00880e1083a 0x61c10c84ad0a15)) (q (w 0x17740758014806b 0x12b4376800680a7 0xd4062807300a6 0x1c241a9801101c2) (w 0x15424380fb004e 0x3410940078146 0x121c07d80e1000e 0x1e46280a300aa)))) (q (q (q (w 0x7941ce803705c5 0xd640588fc801b 0xd405e89371061 0x61404a888500e6) (w 0xdc08780ed001a 0x38401381e5073a 0x61444d8690801b 0xe7401b810f05c6)) (q (w 0x79414c800d01c2 0xd8400880c7047e 0x1e003802706be 0xd8411f880b0e55) (w 0x1c013835f0b5e 0x230c49c8830801b 0x3402b88ad012a 0x7941ce8299006e))) (q (q (w 0x1c2d7823f01c2 0x36013835f06c2 0x13a201ac4cf1179 0xd40458219095a) (w 0x121c462805501f6 0x384003800d0146 0x1e37a80270022 0x95c438400d8e16)) (q (w 0x30401289608023 0x33c2ff8347019e 0x164c14b83b4804f 0xd541ac859b004e) (w 0x33c07081e30bfe 0x1c07381ce804f 0x33c013835d012a 0x15dc2b3868e806b))))) (q (q (q (q (w 0xd741ce8353006a 0x156a013c0cf004e 0x145c2e7873f01e2 0x23543c38309036e) (w 0x28c0708007090e 0x1ee201ac35d0e7a 0x23540ca881903a6 0x16fc319868b0142)) (q (w 0x102404a4037804a 0x154040803700a7 0x1cf401a85f90146 0xd6013835d06a6) (w 0xe8c32382990595 0x18ec31e8407081a 0x157c2fe40378c86 0xdc18a407186ba))) (q (q (w 0x18ec321863f047e 0xd7439e803500e2 0xd61b0835306be 0x18fc18a83730185) (w 0xd74070839d0e7a 0x6d403b4037806a 0xd4070809911aa 0x361ae8027001a)) (q (w 0x1cf401b80f30bf9 0x1644006c35d001a 0x1a7c2a388fc804f 0x72411b825f012a) (w 0x168c09c839308fa 0x4e42c980e11232 0x166c14b859b085e 0xbf44c0842f0b26)))) (q (q (q (w 0x9c4c0859b0502 0x164c217835506b2 0x1e8a013c00d0182 0xd1c1ac813908b2) (w 0x11b400685930b36 0xbcc2258424806b 0x238c40c84350b46 0x138c26f85070a4a)) (q (w 0x6543d187e911ca 0x17e401280810b1e 0x154070846d006a 0xd1c2cb80270146) (w 0xd60068563001a 0x34070830910fd 0x19bc2cc4027804e 0x360068035004e))) (q (q (w 0x1cf2013c3730121 0x43201ac36d011e 0x1142c6403780ca 0xd1440586e6808b) (w 0x1561f482c90892 0x19611b83a70fad 0x19a42eb864f0041 0x1c620185a1080e)) (q (w 0x1c44bc8407116d 0x3e44a340718bf2 0x1aec202863680ef 0xf8a045c6270b0a) (w 0x15e2048c69f0e42 0x23c19e800d00e2 0x250c418400d8de2 0x25204cc8d500e3)))))) (q (q (q (q (q (w 0x1e4c0a980990122 0x32048c37111aa 0x23344a5400d88ca 0x21542b1409992a6) (w 0x244006809907c6 0x1dc1b8836d075a 0x84a006c37312ae 0x121c4a5407180e2)) (q (w 0x34054807107b6 0xc62006c07712ae 0xf0c05c87ab0672 0x1cc0bc407191a2) (w 0x1961d2806480e7 0xc6c2f182c1047d 0x229c2f2839e80ef 0x1a6c1e187ab0b06))) (q (q (w 0x1c41cf40918bf2 0x1c61e187ab114e 0x17c204cc8b70cd5 0x252433d40a985aa) (w 0x15cc2a886790e4a 0x2a434f841511fa 0x129434f807111f2 0x3444b8373012a)) (q (w 0x101c4bc407186da 0x1d0a048c0910132 0x58c0ea8819099a 0x18f42b986130aa2) (w 0x23e404884150cd2 0x129403885f9012a 0x225c176837106e6 0x1da038c36d001a)))) (q (q (q (w 0x252c39c87ab114e 0x1c418f84a500ca 0x1c61b6889706e6 0x193c010833d0c59) (w 0x173c20a88fd0bae 0x23e4176861b075a 0x1de1b9891c8043 0x1dc01084150131)) (q (w 0x225c1b980cf031e 0x254038836d001a 0x253c22f83f88043 0x19420a867b11fa) (w 0xdcc0108095094a 0xcf428240719296 0x19a433584a101e6 0x20439784151282))) (q (q (w 0x1a6c04a85f90fe2 0x2540388929006a 0x341b8836d06e6 0xf943d34071912e) (w 0x19e42dc80f303b6 0x10544a086510cd6 0x1de494869b0d3e 0x2462f1817f038d)) (q (w 0x1dc34f86030451 0x2a41b988970042 0x2ce1b6800d00e2 0x84059817f0d3d) (w 0x53401180668167 0x1672011c18b11fe 0x236448080d30372 0x61433b81e10ffe))))) (q (q (q (q (w 0x1dc03280230786 0x225c01080710152 0x12941b9836d001a 0x239c3f340238166) (w 0x19e2f181c70c06 0x7a40f088e70241 0x19c34f406580ca 0xdcc03b80b30046)) (q (w 0x1c40548021112e 0x2542e5836d001a 0xcbc07e400d912e 0x8e0f986ec8043) (w 0xc02033c641047d 0x19043db40718c82 0x2ce32083aa80ef 0x1dd205ac641060d))) (q (q (w 0x190418140c38c82 0x34e320849a818f 0x213a06ec6410621 0x19041fe40fb8c82) (w 0x43e320877081fb 0x1d72088c6411219 0x19043cd41178c82 0x48632088768233)) (q (w 0x2102095c64109f9 0x190414c41378c82 0x55632084b08293 0x1ea0b1c6410ea1) (w 0x1904037407b8c82 0x5de32086a880df 0x6b20bfc64109c1 0x1904205418b8c82)))) (q (q (q (w 0x6b632088de831f 0x9320dac64107a9 0x190413541b98c82 0x72632082ba8377) (w 0x19da0e7c6410aad 0x19041a141e18c82 0x7ce320830c83e3 0x842107c6410571)) (q (w 0x190409d42118c82 0xee320803a8277 0x2e210cc6410525 0x190436e40b98c82) (w 0xce3208032844b 0x15208ac6410229 0x130405640558c82 0x92117c2730156))) (q (q (w 0x10542f942378dd2 0x5cc05c423f8c9e 0xcd2121c1d7041a 0x6a2122c26900ee) (w 0x6ce0d980a71022 0x9bc108c21100b9 0xfb411a823901fa 0x129c092845b0366)) (q (w 0xedc0a8832906c6 0xc0028419028e 0x1f3c0d9845a81fb 0xf242a9838300ce) (w 0xca41b180fd00d6 0x2400283b702a2 0x21ba035c419028e 0x3f6035832906c6))))))) (q (q (q (q (q (q (w 0x48c0d380370195 0x17442882231026 0x84132403788ea 0x42c16b40219142) (w 0x119a064c0c90196 0x3241dc81370792 0x1554103802105f2 0x58401b800f0016)) (q (w 0xca41b181250272 0x3f403583b702a2 0x2ca010c0a50832 0x71405381bb07e2) (w 0x19c40182a90286 0xde194836304f2 0x1ae09c84990719 0x1ac059844f0b15))) (q (q (w 0x2c22d82b7006e 0x964123826f07da 0xaa41b1806704aa 0xca413c81c908c2) (w 0x58201bc0210442 0x66416683a90196 0xdc1dc83bb0a56 0x10f2035c32906c6)) (q (w 0x326200812f07b2 0xabc13780030495 0x8d4010827908c2 0x92a065c329006e) (w 0xaa41958145024a 0xdc11a802104f2 0x32c10c832906c6 0x49406440cb80d6)))) (q (q (q (w 0x8d413c82a90196 0x44c0358329006e 0xca41b180370772 0x9540898066806f) (w 0x1ae09c8221071a 0xee424c809707d9 0xfbc0e4832900d6 0x1ae1b180210442)) (q (w 0x128204bc2e50d85 0x84110806b0302 0x1f2c244843c80d7 0xd8c04b82f90166) (w 0x25e03580210652 0xbc24581d10351 0x204408680050062 0xfb4361824b087a))) (q (q (w 0x14fc22787cb02aa 0x25c010832906c6 0x92415a812c805f 0x2cc29b86c30872) (w 0x217c0c08233005e 0x884194836304ea 0xa1c020806b0042 0x8e442f4031806e)) (q (w 0x842018c3290062 0x494125843d0006 0x107c11a8021071a 0xc41ef806b0472) (w 0xca420983b9006e 0x874253404186c6 0x1b0a020c3630082 0x9f401780b3024a))))) (q (q (q (q (w 0x84110806704fe 0xbe020803100d6 0x116c23a800b02c9 0xfb40a680a70b16) (w 0x964123841f021e 0xca41b182331006 0xf7c03580210442 0x10401b803102da)) (q (w 0x4941ba400b805e 0xbe33e84a08043 0xb403b83c50779 0x11dc3e482491012) (w 0xc61e58502805b 0xde19483d7089d 0x1061e78125094a 0x1a1c020840f0d11))) (q (q (w 0x106029868b0bf6 0x12541ca83d3026d 0x7e42528161062e 0x153407185ac80d7) (w 0x27a03bc0ef0ade 0x4e407081310702 0xe0c1ad8038812f 0xe0404fc7a1072a)) (q (w 0x58410e84a50ae2 0x874252809e8167 0x4e4072864c813f 0x16bc1c0809e8193) (w 0x1dc04b80b30192 0x7d4070836d02c2 0x384463803880ef 0x49442e82ed04b6)))) (q (q (q (w 0x217411681f500ee 0x195201cc077024a 0xb3c168886701e6 0x7d403b873d0072) (w 0x19342af869c8073 0x12940978131036a 0xe60fa80770072 0x111c463838311d1)) (q (w 0x54c0ab84950922 0x129403b842f0072 0xe60fa812501c2 0x18ec02b80e90029) (w 0x1ac4558009001e 0x23c1b6821d072a 0x55c05e80bb00c6 0x1ac424a83d302b6))) (q (q (w 0xe40fc80e1094a 0x5418b808e802b 0x199403540158072 0x4e410e81610216) (w 0xba41de4039811e 0xf2c25281e90286 0x254c00587a280c7 0x47c118831c8017)) (q (w 0x12940c1847b0e72 0x53401886bc80d7 0xe4005806b1172 0x1ac39d4077824a) (w 0x1dc09280390016 0x11a4279844680ef 0xc741678454812f 0x53c25285430022)))))) (q (q (q (q (q (w 0x49401c800b012e 0x129420984d88023 0x441cd4097824a 0x462528543012e) (w 0x25c00880c308c5 0x150c1a288c70946 0x2c01c8125094a 0x147441086268023)) (q (w 0x231c0e4860b0b0a 0x4942fc80390016 0x123425181d30022 0x25e4a984dd094a) (w 0xcfc056825309ad 0xdec1bf80810682 0x17a4352869d0b0a 0xe400a8041047e))) (q (q (w 0x4409285f90016 0x12fc28a862703a6 0x561798011012e 0xc7412d887d087d) (w 0x72424883ff0706 0x231c09784a50796 0x4400a8665024a 0x4418780390016)) (q (w 0x18c008830e802b 0x5600a8041824a 0x1294377827d0709 0x99c01888d2812f) (w 0x125414583ff029e 0x4941e786ef012e 0x12943d08383025e 0x193409285f9087e)))) (q (q (q (w 0xe1437740318c4e 0xe0c0928031087e 0x1a742c284a50f42 0x1dc00880150082) (w 0x8aa008c0390016 0x5611f8341067e 0x1432018c23f0105 0x20b41f5403989a2)) (q (w 0xdbc2fc83270b2a 0xdc41b487270642 0x1de17b837e8083 0x14542cc88c90ac6) (w 0xdbc2fc80410992 0x1c9c1b483710642 0xa0c0e540418a82 0x1c2a041c4cb0df6))) (q (q (w 0xc3a04bc37f0362 0x1e3435e809f8072 0xbbc1bc40b38732 0x66c2c040bb88ee) (w 0x2f634b80ed0d02 0x25c041828509a9 0x39c32480a30c46 0x19d42c080bd0142)) (q (w 0x20e34b86810b7e 0xa0c14286fd05bd 0x28611f84b2812f 0x13e205ec23f0d81) (w 0x8fc25440c9847e 0x38e11f883e8197 0x17a000c23f0001 0x8fc161405f847e))))) (q (q (q (q (w 0x3be11f874c81d3 0x3ba07ec23f045d 0x3be28f84b9098a 0xea085c46b0fc9) (w 0x28c054403b8236 0x43609c87c28153 0x782087c13902ed 0xda4107411388d6)) (q (w 0x44608d8110823f 0x7ca08dc46b0a69 0x39c0cd40338066 0x4be09c8478825b) (w 0xd42032c46f00c9 0x153c1554137820a 0x76407e414383ca 0x65c06580bc828b))) (q (q (w 0x161205ec1bf089a 0x4642c0414781ca 0x151407680e50d2e 0x19242df86610b42) (w 0xb7c00d800081cb 0x130c28380ad00b2 0x603e87db09c6 0x94c00b834101d1)) (q (w 0x2b4055837b06fe 0x6fc27184c30a36 0x6e03e80e7104e 0xdec1bf801701f9) (w 0x12dc28d80ad09aa 0x5e03e80e70986 0xb1403680cb0979 0x2b4055801900b6)))) (q (q (q (w 0x2f402f405981ce 0xdfc00e834104a2 0x132428f84d506f6 0x70402c84bf098a) (w 0x14cc271874f090a 0x39c03e801b002e 0x7642b9401785f6 0xda41c8401b8cf2)) (q (w 0x105423f8674803b 0x168202cc0950812 0x102407080590612 0x1544079872f012a) (w 0x1660788095082a 0x133c47581831089 0x25420a869f0e42 0x16e02c80e10e7a))) (q (q (w 0x1c842678023042d 0x17e1bb861501c2 0x14c2ae80eb0b7d 0x171202dc05b00be) (w 0x19bc01181ed0e42 0x38410980e100b6 0x1542011c05b10fe 0x1cba02dc095082a)) (q (w 0x16e011805b01ea 0x25420a81070b29 0x1b64aa85d880bf 0x165407b807b0189) (w 0x3c0708095082a 0x17c03680350096 0xd4263404b8e7a 0x16c02c873d0096)))))))) (q (q (q (q (q (q (q (w 0x5a201ac94b01c2 0x48c111812700ba 0x134c08e82088097 0x1942025c04b03fe) (w 0xda43a2405d881a 0x1b61b985a880bf 0x1ee16080b50f99 0x178c16080b51071)) (q (w 0xdbc01080b31296 0x255a03ec36b06e6 0x6b2055c3c3112a 0x354085830b07ee) (w 0x1ec0db80ab0672 0x1f405985e31162 0xdbc1b583730042 0xb9c1de40219296))) (q (q (w 0x5340ab87a31072 0x1e8a03dc4a502a6 0x1d1c10180a71202 0xdbc4a5807b07c6) (w 0x14a2010c02110b2 0xdcc1b7807b92aa 0x17f2010c02100fb 0x7fc03e40a786d6)) (q (w 0x143c29d856c80fb 0x244c33d40ab8c6a 0x15cc35181db0a4e 0xdac04a808f11fa) (w 0x18f40108679014e 0x2f64a589550146 0x23c2b9801b002d 0x175c33c80bd0c26)))) (q (q (q (w 0x1b41b589550cda 0x1adc03e80a70042 0x255432d401786de 0x10a200bc017067a) (w 0xdac0474021830a 0x29c073873c80db 0x159203ec01700da 0x29c036807d00b2)) (q (w 0xc4a00bc373002e 0x492036c1b7035e 0xae00b84770056 0x1f646088cd0731) (w 0x22f42e380eb0d21 0x1ba2053c18302fa 0x1c4434e40bd802e 0x32e02c88f8818b))) (q (q (w 0x1c3a073c89712f9 0x2340738513112e 0x1ce039857a811b 0x167c2de80e10119) (w 0xddc34a86471312 0x214c0a58072811b 0x5242c44073811a 0x5e403a80b100ae)) (q (w 0x1cc0f6857b02f6 0x23442980e10cbe 0x15c02c857e80af 0x1da02bc59f00b6) (w 0xa1437f40598a36 0x1ce0d880770506 0xce43c6877f0fad 0x1d609c8017094a))))) (q (q (q (q (w 0x262046c1950385 0x98a04cc01712aa 0x26604c80b192aa 0x16b2073c0170bf1) (w 0xdd2074c63f0346 0x3bc03b40eb802e 0x3ac00680b281df 0x19e409685c08167)) (q (w 0x250c3d340f18c96 0x52402040f383b6 0x127c0ac834b06a6 0x1b1c24283c1075e) (w 0x1eb436985190896 0x1294079828b00ee 0xdc4078895703b6 0x1fc37140418146))) (q (q (w 0x76c20d80830082 0xdc40788327002e 0x28c04c80e70166 0x19e2020c0a90bfa) (w 0x20e31285c100e6 0x764079c9550c25 0x2cc1b8808301eb 0x26400b80410bf2)) (q (w 0x1834039862a81ef 0x1dc07e837a820f 0x1c14261851b003e 0x65433685d709c6) (w 0x3cc03986f711ca 0x2cc1b885b3020e 0x26400b80410bf2 0x64c000407781ee)))) (q (q (q (w 0x80403985d70406 0x17e404c807703fe 0x2cc19380170082 0x164271400181ee) (w 0x10637b88e50506 0x2cc1b880010b51 0x32c04a40018bfa 0x19e2000c00100b3)) (q (w 0xca43d1407792aa 0x255c4a9894b0072 0x3c434140b38002 0xaf415f84fe81e3) (w 0x7c0508501043e 0x1c0405f87ed05be 0xa2c298830501a2 0x175c315867501de))) (q (q (w 0x1fc09684750cda 0x3c40ed841b01ce 0xc9c1b880a90b52 0x404c80170166) (w 0x7e02c85fd0146 0x12aa050c32910c5 0x512054c3af0762 0x2b40e0837b0032)) (q (w 0x1c0426284e50a2a 0x660e5881d0a12 0x3d2050c4a50141 0x94c00a40b3803e) (w 0x2b41bd83a10ef6 0x1c0426285150a5a 0x2040e587ad0a12 0x90405087a2802b)))))) (q (q (q (q (q (w 0x5c2fc8081002a 0x1dc05980f30d6e 0x254c00f80010132 0x2a433840158bfa) (w 0x1de0ec82410142 0x254a00cc1d90031 0x19b42eb801900ee 0x16a404180f300e6)) (q (w 0x16cc2fc80010132 0x7c00b801506e2 0x1cf405880590bfa 0x115c0ce83b28003) (w 0x1294032812105c2 0x9741514015802e 0x12940b780911072 0xda00cc001002e))) (q (q (w 0x7e00b84a50796 0x1ea01bc0cf01d5 0x202c0e74065819e 0x169c0ea81be80e7) (w 0x1b418984930326 0x12d437d82dd054a 0x41708099094a 0x10b403a873a80ef)) (q (w 0xde058803680eb 0xf0c247807312ad 0x1ce0988001094a 0x23f403987ff0cf5) (w 0x25434f83c3082a 0x5d42a840738002 0xf0c00c85e103a6 0x253c4ab407b8002)))) (q (q (q (w 0x184c0ea81750aa2 0x1cc03d811300c6 0x1cbc20a88fd0d3e 0x5c2fc807f012a) (w 0x18e01b83690002 0xe64365818f12ad 0x4b4328878d0002 0x5c33f836903d6)) (q (w 0xdc03186bd0c8a 0x194402a895680e7 0x19fc1b481eb025a 0x1e3435e8001002e) (w 0xdc03980630c8a 0xdc00685a8806f 0x1af41b8809e801b 0xe6401b87290f1a))) (q (q (w 0x1ccc4a5400d801a 0x4400a8017094a 0x136c08a845480ab 0x105c1e1816f01aa) (w 0x5402a84630652 0x42d483710022 0x8340b98738802b 0x1dc16384ed063a)) (q (w 0x124404081d500da 0x264c39d8069091e 0x129417080af085a 0x441b680e7002e) (w 0x5400085a906e2 0x252a02ac037001a 0x1541f181fb0032 0xdb41b88011002a))))) (q (q (q (q (w 0x3401b80010b52 0x4602c800d8f46 0x441b6895500c1 0x7bc084400d801a) (w 0x460008017094a 0x5624180af0859 0x1294399832912a5 0x444ab4019802e)) (q (w 0x101c27b4011801a 0x252a01bc8eb0226 0x15600b800100d6 0x5bc0be83e10451) (w 0x252c00b84a5090e 0x4402a8037002f 0x254a008c00d0002 0x644a5401f803e))) (q (q (w 0x4400a801f006e 0x463d1800d0002 0x252c1e180fb1071 0x4402981a500ea) (w 0x5c09d40158002 0x4222801503de 0x1e8c00680110272 0x1cf400883690016)) (q (w 0x25c3dd4001811e 0x21c046400b8362 0x88c02583e6801b 0x2c400040118026) (w 0x10dc09881888003 0x110c05c8517022e 0x56331801387d2 0x1b1200bc0010fed)))) (q (q (q (w 0x66275854b0992 0x18f433c82430c25 0xde00080a4803f 0x1944278818b0b29) (w 0x12e00080cf00c2 0xba018c031095d 0xdf2017c3e90b72 0x13bc28d850d067a)) (q (w 0x152c14786370486 0x18ac31a860d0c5e 0x1d942864053802e 0x2324375824280ab) (w 0x128419e83530b1a 0x166202ac05507d2 0x19400b80550c62 0x75c018870480ab))) (q (q (w 0x189c2f486a5032a 0x5c02980550d76 0x19ec02a80cf0ac2 0x18a4017403180aa) (w 0xc4032863700a7 0x43a2802e80ab 0x1fe4122812a805f 0x169405d80c70002)) (q (w 0x1f6c09e80790bf2 0x13ac26e81bd11ca 0x19940eb8195041a 0x105c09440598002) (w 0x16435285e900a2 0xbc35d84150c4e 0x19400b803100aa 0x194018802f0cf6))))))) (q (q (q (q (q (q (w 0xbe00080a51296 0x42c88191066d 0x1742018c02f00ca 0x24c01682eb0566) (w 0x431d847700e2 0xbd4043800a805b 0x183c074802d0bf2 0x9a4136872d0be2)) (q (w 0x192c03280cf0062 0x8f4017863d0c7e 0x1c8a005c02f0c7a 0x14c00c402d8b9a) (w 0x183404386370486 0x2f401685f90c56 0x66032800b002e 0xcc433d82890115))) (q (q (w 0x62c06b85e7032a 0x251400c850d0b4a 0x2c02f80bd0bf2 0x252c000801700ca) (w 0x14343264019806e 0x19411e86df005b 0x2e00c863d0016 0x31200cc0070189)) (q (w 0x2c06780190a1a 0x33c27880ed113a 0x47c06040198016 0xa8400e402f8556) (w 0x407080cf0286 0x3942038060803b 0xd2400e80e10222 0x64067805f005e)))) (q (q (q (w 0x7600080650016 0xc600e88dd0015 0x1ba028c1470015 0x7401880510692) (w 0x1484067805f005e 0x2e00c80650016 0x2c2c881910059 0x2c31e823d00ca)) (q (w 0x6611d81328017 0x1b84069845d0291 0x1ffc479401d87d2 0xf0c0b780210226) (w 0xc6417f84f48043 0xf0c23580210292 0x117403340218bc6 0xbe0008270805b))) (q (q (w 0x2e2018c0e30191 0x1463ad88c102d6 0x11ac00e83390041 0xc200ec5e30786) (w 0xa4409f824f04e6 0x145400682df06fe 0x132415384b50df6 0x21c38f87bd0996)) (q (w 0x141c303400d85ea 0x180c0e180c709c6 0x340238171030e 0x21c0ca82f50b2a) (w 0x19442eb86130cf2 0x28c20a869f0cda 0x17e404a8001019e 0x21c04b837e801b))))) (q (q (q (q (w 0x18ac30681dd0362 0x17e40518377001a 0x19ac1128594801b 0x3404a84150ca2) (w 0x19400080370dd2 0x1cfa006c00104e2 0x19a010c5cf00ae 0x180c0638799019a)) (q (w 0x15cc01181870b2a 0x10540ef80cb0cd6 0x344a58021012a 0x25420a85290002) (w 0xec33d4023819e 0x33c4aa852901c2 0x1e8c011894b001a 0x240078010801b))) (q (q (w 0x40c64009844e 0xfa40d0849c801f 0x36a011c0510023 0x342e140318002) (w 0x14e24384708077 0x1c2a02ac00101b1 0x20bc28b4057801a 0x224466805311b6)) (q (w 0x252c3d1895700a7 0x1c84042811280b3 0x244c219405f931e 0xee243803a80c3) (w 0x129a031c05912a5 0x1af2011c0010046 0x1960008063014a 0x1940528023061d)))) (q (q (q (w 0x18e4a9800100c6 0xc8a032c0a303ce 0xfa4011807d10ea 0x19431380a30e42) (w 0x18c03480a300c6 0x86c3a740238146 0x6e2b9801b0102 0x16041c481d90081)) (q (w 0x1464363801b080e 0x1a6c0af837f0a2a 0x57413886e90bf2 0x26c07f80a30d7a) (w 0x401180570202 0x8c02b80f90b32 0x6c01b86bc8037 0x10600685a88037))) (q (q (w 0x129c02883990021 0x102008c0010036 0x4600880231132 0x2ac28a81950975) (w 0x145c19e844b1216 0x121c02883970a1a 0x294011810101fe 0x4020801b0022)) (q (w 0x4444c80228023 0x406f40118082 0xfe000803e8037 0x62a020c00105e1) (w 0x40e640578002 0x19600081f280c7 0x8da019c0010065 0x405d40678002)))))) (q (q (q (q (q (w 0xa3400889528003 0x2202008c00d0046 0xe41cc80190ab2 0xfa4044800d07a2) (w 0x30c14a83be8033 0x64082810f021a 0x6e4021401987d2 0x7c4007813706ce)) (q (w 0xec082803300ca 0xb42494033890e 0x16c34e402d8792 0x3844a580530612) (w 0xe63d180370022 0x8201dc04d0061 0x8a008c0110072 0x28c00885ab1126))) (q (q (w 0x4bc28b4011801a 0x175428680c30842 0x105c008800d0032 0x6600685c31296) (w 0x3600c800d0e55 0x44006810500b1 0xdc3d1400d92a6 0xca006c00d0033)) (q (w 0x444a5800d005e 0x174004865e801b 0x28c0088045001a 0xbd44b187ba801b) (w 0x17e2008c5f90ca6 0x1c2864021817a 0x90c05e8010800f 0x5fc286401187d2)))) (q (q (q (w 0xce006872e8047 0x18200ac0150b45 0x65412184eb0a7a 0xcc0288397002a) (w 0x2544a584150c56 0x564ab87a3001a 0x1c01a80130b31 0x1e8c006894b002a)) (q (w 0x170c01a869c800f 0x1e8c0058015000e 0x30c0874007801a 0x1c07089290baa) (w 0x2404a894b002a 0xb424a40078032 0x1e8a004c46b01ba 0x25447e8007005e))) (q (q (w 0x2405a81c6800f 0x5041fa85e5029e 0xf0c0fb811b11e6 0x5c00380f28013) (w 0x5c22040078f46 0x360ff80068017 0x1a009c205000d 0x1e7400340158406)) (q (w 0xb601f80068033 0x822019c747000d 0x139c003400d801a 0xe62f58006806b) (w 0x1a01fc063000d 0x19c0034025804a 0x10e070802c800f 0x7a019c0330425))))) (q (q (q (q (w 0x34420a84c909d6 0x7c0438020803f 0x16a43d18095000e 0x112c240401f92a6) (w 0x16e41f4851702c6 0xfcc02386790f82 0x1c04a801f0092 0x254c1f485a90f46)) (q (w 0x742398188803f 0xfa400f80091162 0x1e8c4a980070112 0x255c07980950d3e) (w 0xc82003c7a3002e 0x29a004c0e10612 0x2423f8215016e 0x244401c400981c2))) (q (q (w 0x38439081e3033e 0x60c01981fc803b 0x7410a80570426 0x1cbc02f8009001e) (w 0x264a5800701c2 0x2410584150095 0x1e8c00380951296 0x16a404a8441002e)) (q (w 0xc401e8054800f 0x13c435801a8013 0x4d40b3400f802a 0x4e00a80130356) (w 0xd200ac043000d 0x4433d401d8032 0xbc33c86130d6a 0x25420a844111fa)))) (q (q (q (w 0x1cb4220866b002e 0x5404a84151296 0x3c080802c8023 0x254c00880070032) (w 0x1041568324801f 0x11dc1a680010056 0x1104014809d005e 0x254013809d0036)) (q (w 0x60078011000e 0x2200ac1010075 0x401280151132 0x44003800f0006) (w 0x4081802c8003 0x13c01f400f800e 0x1c00e8019001e 0xea007c09511fa))) (q (q (w 0x8c34f40118206 0x3c00880030012 0x24a404a80070002 0x140018013012a) (w 0xdc04a800b001e 0xe2e980018f46 0x32000c6590001 0x10006)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h87 h95 h103 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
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
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2805,(R Z4028 u87 87)⟩,⟨Z522,(R u55 Z1961 55),(R (R Z3093 u59 59) u64 64),Z4120⟩,⟨Z811,Z2253,Z3706,Z811⟩,⟨Z1225,Z2462,Z3936,Z1225⟩⟩,⟨⟨(R u1 Z103 1),(R u98 (R u65 Z1689 65) 98),Z2901,Z4045⟩,⟨Z558,Z2057,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4144⟩,⟨(R u82 (R u65 Z859 65) 82),Z2273,Z3823,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1268,(R u34 (R u18 Z2557 18) 34),(R Z3957 u14 14),Z1268⟩⟩,⟨⟨(R u65 Z239 65),Z1746,Z2958,Z4071⟩,⟨(R u13 Z634 13),(R u34 Z2126 34),Z3434,(R u13 Z634 13)⟩,⟨Z935,Z2331,(R Z3896 u14 14),Z935⟩,⟨(R (R Z1366 u31 31) u59 59),Z2647,Z3979,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1840 98),Z3013,Z4096⟩,⟨Z777,(R (R Z2196 u47 47) u59 59),Z3575,Z777⟩,⟨Z1058,Z2375,(R Z3917 u62 62),Z1058⟩,⟨Z1424,(R (R Z2747 u119 119) u125 125),Z4003,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u63 (R u55 Z2815 55) 63),(R Z4032 u87 87)⟩,⟨Z539,(R u55 Z1977 55),Z3111,Z4128⟩,⟨Z815,Z2258,Z3724,Z815⟩,⟨(R Z1229 u87 87),Z2474,(R Z3942 u14 14),(R Z1229 u87 87)⟩⟩,⟨⟨(R u65 Z126 65),(R u34 Z1719 34),(R (R Z2910 u119 119) u128 128),Z4052⟩,⟨Z565,Z2076,Z3317,Z4153⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R (R Z2297 u47 47) u61 61),Z3841,(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26)⟩,⟨Z1282,(R u98 (R u82 Z2586 82) 98),(R Z3963 u87 87),Z1282⟩⟩,⟨⟨Z320,Z1792,(R Z2964 u125 125),Z4075⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u98 Z2148 98),Z3460,(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨(R Z964 u87 87),Z2359,Z3901,(R Z964 u87 87)⟩,⟨Z1371,Z2681,Z3984,Z1371⟩⟩,⟨⟨(R u65 Z447 65),Z1886,(R u127 Z3045 127),(R Z4104 u103 103)⟩,⟨Z785,Z2217,Z3613,Z785⟩,⟨(R Z1075 u87 87),(R u127 Z2411 127),(R Z3922 u87 87),(R Z1075 u87 87)⟩,⟨Z1429,Z2781,(R Z4015 u62 62),Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u63 (R u55 Z2823 55) 63),Z4037⟩,⟨Z545,Z2021,(R Z3119 u128 128),Z4134⟩,⟨Z819,Z2265,Z3739,Z819⟩,⟨(R Z1233 u87 87),(R Z2485 u128 128),(R Z3946 u14 14),(R Z1233 u87 87)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1732 98),(R (R Z2933 u59 59) u61 61),Z4057⟩,⟨Z605,Z2102,Z3325,Z4158⟩,⟨(R u82 Z907 82),Z2313,Z3861,(R u82 Z907 82)⟩,⟨(R u82 Z1322 82),(R u55 Z2613 55),(R Z3969 u103 103),(R u82 Z1322 82)⟩⟩,⟨⟨Z353,(R u34 Z1811 34),Z2992,(R Z4080 u103 103)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2157 98),Z3488,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1000 82),Z2364,(R Z3906 u103 103),(R u82 Z1000 82)⟩,⟨(R Z1392 u95 95),Z2692,Z3988,(R Z1392 u95 95)⟩⟩,⟨⟨Z489,(R Z1901 u103 103),(R u127 Z3055 127),(R Z4108 u103 103)⟩,⟨Z795,Z2222,Z3619,Z795⟩,⟨(R u55 Z1148 55),(R u127 Z2424 127),Z3927,(R u55 Z1148 55)⟩,⟨Z1436,Z2788,(R Z4019 u87 87),Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1658 u94 94) u128 128),(R u55 Z2865 55),Z4041⟩,⟨Z551,Z2053,Z3220,Z4138⟩,⟨Z823,Z2269,Z3760,Z823⟩,⟨(R Z1260 u26 26),Z2525,(R Z3952 u14 14),(R Z1260 u26 26)⟩⟩,⟨⟨Z186,(R u98 Z1739 98),Z2942,Z4065⟩,⟨Z615,Z2114,Z3339,(R Z4164 u62 62)⟩,⟨(R u82 Z914 82),(R (R Z2327 u77 77) u125 125),Z3868,(R u82 Z914 82)⟩,⟨(R u82 Z1334 82),(R Z2643 u119 119),Z3974,(R u82 Z1334 82)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R u98 Z1828 98),Z2998,Z4089⟩,⟨(R (R Z773 u77 77) u95 95),Z2170,Z3546,(R (R Z773 u77 77) u95 95)⟩,⟨(R u82 Z1011 82),Z2369,Z3912,(R u82 Z1011 82)⟩,⟨Z1404,Z2699,(R Z3994 u103 103),Z1404⟩⟩,⟨⟨Z512,(R u98 Z1937 98),(R u127 Z3062 127),(R Z4112 u103 103)⟩,⟨Z806,Z2233,Z3641,Z806⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z2456 u47 47) u64 64),Z3931,(R (R Z1205 u20 20) u22 22)⟩,⟨Z1440,Z2795,(R Z4023 u87 87),Z1440⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R u63 (R u55 Z2808 55) 63),(R Z4029 u87 87)⟩,⟨Z524,(R u55 Z1964 55),(R (R Z3094 u59 59) u64 64),Z4122⟩,⟨Z812,Z2254,Z3716,Z812⟩,⟨Z1226,Z2463,Z3938,Z1226⟩⟩,⟨⟨(R u65 Z116 65),(R u98 (R u65 Z1692 65) 98),(R (R Z2906 u119 119) u128 128),Z4046⟩,⟨Z560,(R Z2059 u103 103),(R (R Z3229 u94 94) u128 128),Z4146⟩,⟨(R u82 (R u65 Z862 65) 82),Z2274,Z3833,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1273,(R u34 (R u18 Z2561 18) 34),(R Z3959 u14 14),Z1273⟩⟩,⟨⟨Z308,Z1763,(R Z2959 u125 125),Z4072⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),(R u34 Z2135 34),Z3437,(R (R u13 (R Z643 u5 5) 13) u14 14)⟩,⟨Z952,Z2356,Z3897,Z952⟩,⟨(R (R Z1367 u31 31) u59 59),Z2678,(R Z3980 u62 62),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),Z1850,Z3015,Z4100⟩,⟨Z782,Z2197,Z3578,Z782⟩,⟨Z1069,Z2376,(R Z3918 u14 14),Z1069⟩,⟨Z1425,(R (R Z2748 u119 119) u125 125),Z4006,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1606,(R u63 (R u55 Z2817 55) 63),(R (R Z4033 u62 62) u87 87)⟩,⟨Z542,Z2011,Z3112,Z4129⟩,⟨Z816,Z2259,Z3733,Z816⟩,⟨(R Z1230 u87 87),Z2476,(R (R Z3943 u14 14) u87 87),(R Z1230 u87 87)⟩⟩,⟨⟨(R u65 Z127 65),(R u34 (R Z1729 u2 2) 34),(R Z2911 u128 128),(R Z4053 u103 103)⟩,⟨Z588,Z2089,Z3318,Z4154⟩,⟨(R u82 Z902 82),Z2303,Z3848,(R u82 Z902 82)⟩,⟨Z1285,(R u98 (R u82 Z2587 82) 98),Z3964,Z1285⟩⟩,⟨⟨Z328,(R Z1794 u103 103),Z2965,Z4077⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z2151 98),Z3463,(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨(R Z966 u87 87),Z2361,Z3902,(R Z966 u87 87)⟩,⟨Z1381,Z2682,Z3985,Z1381⟩⟩,⟨⟨(R u65 Z452 65),Z1888,(R u127 Z3049 127),(R Z4105 u103 103)⟩,⟨Z786,Z2219,Z3614,Z786⟩,⟨(R u82 Z1103 82),(R u127 Z2414 127),Z3923,(R u82 Z1103 82)⟩,⟨Z1430,Z2782,(R Z4016 u62 62),Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u63 (R u55 Z2824 55) 63),(R Z4038 u103 103)⟩,⟨Z547,Z2031,(R Z3120 u128 128),Z4135⟩,⟨Z820,Z2266,Z3756,Z820⟩,⟨Z1235,(R Z2486 u128 128),(R Z3948 u14 14),Z1235⟩⟩,⟨⟨Z159,(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z4061⟩,⟨Z612,Z2103,Z3327,Z4160⟩,⟨(R u82 Z909 82),(R Z2323 u125 125),Z3863,(R u82 Z909 82)⟩,⟨(R u82 Z1323 82),Z2624,Z3970,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z400 u70 70),(R u34 Z1812 34),Z2994,Z4082⟩,⟨Z757,(R u98 Z2160 98),Z3489,Z757⟩,⟨(R u82 Z1007 82),Z2365,Z3908,(R u82 Z1007 82)⟩,⟨Z1394,Z2693,Z3990,Z1394⟩⟩,⟨⟨Z497,(R u34 Z1916 34),(R u127 Z3056 127),(R Z4109 u103 103)⟩,⟨Z796,Z2223,Z3620,Z796⟩,⟨Z1182,(R u127 Z2427 127),(R Z3928 u103 103),Z1182⟩,⟨Z1437,Z2789,(R Z4020 u87 87),Z1437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u34 (R u1 Z1663 1) 34),(R u55 Z2866 55),Z4042⟩,⟨Z555,Z2054,(R (R Z3224 u125 125) u128 128),Z4139⟩,⟨Z825,Z2270,Z3762,Z825⟩,⟨Z1262,Z2537,(R Z3954 u14 14),Z1262⟩⟩,⟨⟨(R Z188 u66 66),(R u98 Z1740 98),Z2946,Z4066⟩,⟨Z616,Z2115,Z3341,(R Z4167 u62 62)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2328 u77 77) u125 125),Z3875,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1341,Z2644,Z3975,Z1341⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1836 98),Z3001,Z4090⟩,⟨(R (R Z774 u77 77) u95 95),(R (R Z2191 u47 47) u59 59),Z3560,(R (R Z774 u77 77) u95 95)⟩,⟨(R u82 Z1012 82),Z2370,Z3913,(R u82 Z1012 82)⟩,⟨Z1413,Z2700,Z3996,Z1413⟩⟩,⟨⟨Z513,(R u98 Z1942 98),(R u127 Z3063 127),(R (R Z4113 u62 62) u103 103)⟩,⟨Z807,Z2242,Z3642,Z807⟩,⟨Z1222,(R (R Z2458 u47 47) u64 64),Z3933,Z1222⟩,⟨Z1441,Z2799,(R Z4024 u87 87),Z1441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u63 (R u55 Z2811 55) 63),(R Z4030 u87 87)⟩,⟨Z529,(R u55 Z1968 55),(R (R Z3096 u59 59) u64 64),Z4124⟩,⟨Z813,Z2255,Z3719,Z813⟩,⟨Z1227,Z2466,(R Z3939 u62 62),Z1227⟩⟩,⟨⟨(R u65 Z117 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2907 u119 119) u128 128),Z4048⟩,⟨Z562,Z2064,(R u127 Z3258 127),(R Z4151 u62 62)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2275,Z3835,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1274,(R u98 (R u82 Z2577 82) 98),(R (R Z3960 u14 14) u62 62),Z1274⟩⟩,⟨⟨Z309,Z1769,(R Z2960 u125 125),Z4073⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u34 Z2137 34),Z3439,(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨Z953,Z2357,Z3899,Z953⟩,⟨Z1369,Z2679,(R Z3982 u87 87),Z1369⟩⟩,⟨⟨(R u65 Z441 65),Z1852,Z3016,(R Z4102 u62 62)⟩,⟨Z783,Z2198,Z3579,Z783⟩,⟨(R Z1070 u87 87),Z2377,Z3919,(R Z1070 u87 87)⟩,⟨Z1426,(R (R Z2750 u119 119) u125 125),Z4008,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2820 55) 63),Z4034⟩,⟨Z543,Z2019,Z3113,Z4131⟩,⟨Z817,Z2261,Z3735,Z817⟩,⟨(R Z1231 u87 87),(R Z2482 u128 128),(R Z3944 u14 14),(R Z1231 u87 87)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1730 98),Z2912,Z4054⟩,⟨Z590,Z2091,Z3322,Z4156⟩,⟨(R u82 Z903 82),Z2304,Z3858,(R u82 Z903 82)⟩,⟨Z1286,Z2594,Z3966,Z1286⟩⟩,⟨⟨Z331,(R Z1795 u103 103),Z2968,(R Z4078 u62 62)⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z2152 98),Z3465,(R (R Z723 u70 70) u94 94)⟩,⟨(R u82 Z997 82),Z2362,Z3903,(R u82 Z997 82)⟩,⟨(R Z1389 u95 95),Z2690,Z3986,(R Z1389 u95 95)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u14 14) u26 26),Z1898,(R u127 Z3050 127),(R Z4106 u103 103)⟩,⟨Z787,Z2220,Z3616,Z787⟩,⟨(R u82 Z1109 82),(R u127 Z2418 127),Z3924,(R u82 Z1109 82)⟩,⟨Z1432,Z2783,(R Z4017 u87 87),Z1432⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u63 (R u55 Z2826 55) 63),Z4039⟩,⟨Z548,Z2051,(R Z3122 u128 128),Z4136⟩,⟨Z821,Z2267,Z3758,Z821⟩,⟨Z1248,(R Z2487 u128 128),(R (R Z3949 u14 14) u103 103),Z1248⟩⟩,⟨⟨Z172,(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),Z4063⟩,⟨Z613,Z2106,Z3333,(R Z4161 u62 62)⟩,⟨(R u82 Z910 82),(R (R Z2325 u77 77) u125 125),Z3864,(R u82 Z910 82)⟩,⟨(R u82 Z1328 82),(R Z2641 u119 119),Z3971,(R u82 Z1328 82)⟩⟩,⟨⟨(R Z401 u70 70),(R u98 Z1826 98),Z2995,Z4084⟩,⟨(R (R Z771 u77 77) u95 95),(R u98 Z2161 98),Z3491,(R (R Z771 u77 77) u95 95)⟩,⟨(R u82 Z1008 82),Z2367,Z3909,(R u82 Z1008 82)⟩,⟨Z1400,Z2696,Z3992,Z1400⟩⟩,⟨⟨Z498,(R u98 Z1932 98),(R u127 Z3057 127),(R Z4110 u103 103)⟩,⟨Z797,Z2229,Z3632,Z797⟩,⟨Z1190,(R Z2430 u103 103),Z3929,Z1190⟩,⟨Z1438,Z2793,(R Z4021 u87 87),Z1438⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 (R u1 Z1666 1) 34),(R u55 Z2869 55),Z4043⟩,⟨Z556,Z2055,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4140 u62 62)⟩,⟨Z830,Z2271,Z3763,Z830⟩,⟨Z1265,Z2538,(R Z3955 u14 14),Z1265⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1742 98),Z2947,(R Z4067 u103 103)⟩,⟨Z617,(R u34 Z2122 34),Z3412,Z617⟩,⟨Z917,Z2329,Z3881,Z917⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2645 u119 119),Z3976,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R u98 Z1837 98),Z3003,Z4092⟩,⟨(R Z775 u95 95),(R (R Z2193 u47 47) u59 59),Z3572,(R Z775 u95 95)⟩,⟨Z1021,Z2371,Z3914,Z1021⟩,⟨Z1421,Z2733,Z3998,Z1421⟩⟩,⟨⟨Z518,(R u98 Z1943 98),Z3071,Z4115⟩,⟨Z808,Z2250,Z3651,Z808⟩,⟨Z1223,(R (R Z2459 u47 47) u64 64),Z3934,Z1223⟩,⟨Z1444,Z2802,(R Z4025 u87 87),Z1444⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1499 u77 77) u95 95) u125 125),(R u63 (R u55 Z2814 55) 63),(R Z4031 u87 87)⟩,⟨Z531,(R u55 Z1970 55),Z3101,Z4127⟩,⟨Z814,Z2257,Z3722,Z814⟩,⟨Z1228,Z2470,(R Z3940 u14 14),Z1228⟩⟩,⟨⟨(R u65 Z125 65),(R u98 (R u65 Z1695 65) 98),(R (R Z2909 u119 119) u128 128),(R Z4049 u62 62)⟩,⟨Z564,Z2067,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R Z4152 u62 62)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2276,Z3840,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1277,(R u98 (R u82 Z2583 82) 98),Z3962,Z1277⟩⟩,⟨⟨Z310,Z1780,(R Z2961 u125 125),Z4074⟩,⟨(R (R Z720 u77 77) u94 94),(R u98 Z2145 98),Z3446,(R (R Z720 u77 77) u94 94)⟩,⟨Z963,Z2358,(R Z3900 u87 87),Z963⟩,⟨Z1370,Z2680,Z3983,Z1370⟩⟩,⟨⟨(R u65 Z446 65),(R Z1875 u5 5),Z3017,(R Z4103 u103 103)⟩,⟨Z784,Z2201,Z3601,Z784⟩,⟨(R Z1072 u87 87),Z2380,Z3921,(R Z1072 u87 87)⟩,⟨Z1427,(R (R Z2752 u119 119) u125 125),Z4010,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1649,(R u63 (R u55 Z2821 55) 63),Z4035⟩,⟨Z544,Z2020,(R Z3118 u128 128),(R Z4132 u62 62)⟩,⟨Z818,Z2262,Z3737,Z818⟩,⟨(R Z1232 u87 87),(R Z2484 u128 128),(R Z3945 u14 14),(R Z1232 u87 87)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1731 98),Z2922,Z4056⟩,⟨Z593,Z2093,Z3323,(R Z4157 u62 62)⟩,⟨(R u82 Z906 82),Z2307,Z3860,(R u82 Z906 82)⟩,⟨(R u82 Z1316 82),(R u55 Z2600 55),Z3968,(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u34 Z1800 34),(R (R Z2990 u26 26) u62 62),(R Z4079 u103 103)⟩,⟨Z724,(R u98 Z2154 98),Z3467,Z724⟩,⟨(R u82 Z998 82),Z2363,Z3905,(R u82 Z998 82)⟩,⟨(R Z1390 u95 95),Z2691,Z3987,(R Z1390 u95 95)⟩⟩,⟨⟨Z486,(R Z1900 u103 103),(R u127 Z3051 127),(R Z4107 u103 103)⟩,⟨Z794,Z2221,Z3618,Z794⟩,⟨(R u82 Z1115 82),(R u127 Z2420 127),Z3925,(R u82 Z1115 82)⟩,⟨Z1433,Z2787,(R Z4018 u87 87),Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1657 u95 95) u128 128),Z2859,Z4040⟩,⟨Z550,Z2052,(R Z3123 u128 128),Z4137⟩,⟨Z822,Z2268,Z3759,Z822⟩,⟨Z1251,Z2488,(R Z3951 u14 14),Z1251⟩⟩,⟨⟨Z185,(R u98 Z1737 98),Z2940,(R Z4064 u62 62)⟩,⟨Z614,Z2112,Z3337,Z4163⟩,⟨(R u82 Z912 82),(R (R Z2326 u77 77) u125 125),Z3866,(R u82 Z912 82)⟩,⟨(R u82 Z1329 82),(R Z2642 u119 119),Z3972,(R u82 Z1329 82)⟩⟩,⟨⟨(R Z405 u70 70),(R u98 Z1827 98),Z2997,Z4086⟩,⟨(R Z772 u77 77),(R u98 Z2163 98),Z3495,(R Z772 u77 77)⟩,⟨(R u82 Z1009 82),Z2368,Z3911,(R u82 Z1009 82)⟩,⟨Z1401,Z2697,(R Z3993 u103 103),Z1401⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z1936 98),(R u127 Z3061 127),(R Z4111 u103 103)⟩,⟨Z805,Z2230,Z3639,Z805⟩,⟨Z1202,Z2435,Z3930,Z1202⟩,⟨Z1439,Z2794,(R (R Z4022 u87 87) u103 103),Z1439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 (R u1 Z1668 1) 34),Z2898,Z4044⟩,⟨Z557,Z2056,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4142⟩,⟨(R u18 (R u1 Z838 1) 18),Z2272,Z3764,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1267,Z2539,(R Z3956 u14 14),Z1267⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R Z1745 u66 66) 98),Z2948,Z4070⟩,⟨(R u13 Z630 13),(R u34 Z2125 34),Z3432,(R u13 Z630 13)⟩,⟨Z934,Z2330,Z3895,Z934⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2646 u119 119),Z3977,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),(R u98 Z1839 98),Z3004,Z4094⟩,⟨(R (R Z776 u77 77) u95 95),(R (R Z2195 u47 47) u59 59),Z3574,(R (R Z776 u77 77) u95 95)⟩,⟨Z1057,Z2374,Z3916,Z1057⟩,⟨Z1423,Z2736,Z4000,Z1423⟩⟩,⟨⟨Z519,(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64),Z4118⟩,⟨Z809,Z2252,Z3670,Z809⟩,⟨Z1224,(R (R Z2460 u47 47) u64 64),Z3935,Z1224⟩,⟨Z1447,Z2804,(R Z4027 u87 87),Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
