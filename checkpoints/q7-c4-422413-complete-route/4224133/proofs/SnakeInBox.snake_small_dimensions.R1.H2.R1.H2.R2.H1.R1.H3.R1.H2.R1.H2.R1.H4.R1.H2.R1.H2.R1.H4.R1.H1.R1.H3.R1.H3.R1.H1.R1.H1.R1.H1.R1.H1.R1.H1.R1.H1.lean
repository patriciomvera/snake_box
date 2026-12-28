import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1335363) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913990596238000266) (lf 13893165199) (lf 1892527)) (node (node (lf 11745239183) (lf 1966147) (lf 11745239183) (lf 11745239183)) (lf 6863008549520194945170) (lf 12617996333166656798742) (lf 136904768684216)) (node (node (lf 14429642899) (lf 138555109113976) (lf 14429642899) (lf 14429642899)) (lf 103366643826842) (lf 1810525) (lf 3473719)) (node (lf 811043) (lf 5973286983) (lf 1892455) (lf 3391859))) (node (node (node (lf 10134560903) (lf 16644333688) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488486540) (lf 132506252353737) (lf 63228563054643)) (node (node (lf 114908697059465) (lf 15369683030) (lf 114908697059465) (lf 114908697059465)) (lf 16443220149) (lf 53332287348761) (lf 139104597409980)) (node (lf 972861642219094152) (lf 1548461) (lf 16980353243) (lf 3211591)) (node (lf 1368103) (lf 15638012041) (lf 1908841) (lf 3359103))) (node (node (node (lf 1812062219) (lf 138550143057966) (lf 1812062219) (lf 1812062219)) (lf 1450033) (lf 102158438002440724053245970) (lf 68727597867123)) (node (node (lf 10403094675) (lf 15369764960) (lf 10403094675) (lf 10403094675)) (lf 66524279136309) (lf 136903762043033) (lf 3482023)) (node (lf 12550627475) (lf 614467) (lf 53332555800657) (lf 3424599)) (node (lf 1384489) (lf 129206509461643) (lf 58830516477995) (lf 123154966773776))) (node (node (node (lf 9731940491) (lf 113262180548666) (lf 9731940491) (lf 9731940491)) (lf 1466419) (lf 7852433491) (lf 9298262528114529304756)) (node (node (lf 47830433718291) (lf 16644874360) (lf 47830433718291) (lf 47830433718291)) (lf 9150418326558640242840) (lf 51133398278219) (lf 3178789)) (node (lf 120958896783500) (lf 56630151012359) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 1400875) (lf 15906513101) (lf 139104127639757) (lf 119856968712216)))) (node (node (node (node (lf 1204363) (lf 14631067738) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 44535523155985) (lf 16175177937)) (node (node (lf 11745222791) (lf 123159127523406) (lf 11745222791) (lf 11745222791)) (lf 1482805) (lf 118211661586583) (lf 70926889492541)) (node (lf 14429905047) (lf 68723570860085) (lf 68725718605901) (lf 3391803)) (node (lf 1859747) (lf 7047159881) (lf 1612345848116297798) (lf 3277173))) (node (node (node (lf 13355835527) (lf 11677491246) (lf 13355835527) (lf 13355835527)) (lf 11142112670088899674150) (lf 8265082710607389065360) (lf 1666395090623021106)) (node (node (lf 936828446616682632) (lf 133055269191766) (lf 936828446616682632) (lf 936828446616682632)) (lf 11437260579666835947542) (lf 66526426865689) (lf 778303)) (node (lf 1269787) (lf 16980091053) (lf 15101305037) (lf 3359055)) (node (lf 30239724199943) (lf 58829174317131) (lf 13282196222757233557544) (lf 3473791))) (node (node (node (lf 5033385995) (lf 117659958689846) (lf 5033385995) (lf 5033385995)) (lf 11879702701) (lf 133605361361107) (lf 68727597867061)) (node (node (lf 14161207443) (lf 133055940280416) (lf 14161207443) (lf 14161207443)) (lf 66524279021593) (lf 136904298930377) (lf 3522823)) (node (lf 14698373275) (lf 1679561) (lf 106389051217826615441096736) (lf 3359067)) (node (lf 7046832169) (lf 1053962173263995018) (lf 1630361895557480490) (lf 128652524994576))) (node (node (node (lf 13758734477) (lf 12483076154) (lf 13758734477) (lf 13758734477)) (lf 63225878470707) (lf 14832804051) (lf 66527500640313)) (node (node (lf 47832446984211) (lf 133056342933606) (lf 47832446984211) (lf 47832446984211)) (lf 33539064422427) (lf 12765570287955625000986) (lf 3326245)) (node (lf 10335993998) (lf 118211393167559) (lf 1053968771944571042) (lf 3539303)) (node (lf 32438747488267) (lf 15906480269) (lf 139104127393965) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 132505178595533) (lf 16174948529)) (node (node (lf 1187857) (lf 128656685744206) (lf 1187857) (lf 1187857)) (lf 7852236853) (lf 972895731106496662) (lf 14020102025498824900668)) (node (lf 48930482233367) (lf 1548475) (lf 123709890978005) (lf 3350935)) (node (lf 1482915) (lf 14564270279) (lf 15638257891) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 123156980039726) (lf 22541666230281) (lf 22541666230281)) (lf 97318524510375) (lf 8855446076609772716176) (lf 133605898215603)) (node (node (lf 936845489248239752) (lf 15369715802) (lf 936845489248239752) (lf 936845489248239752)) (lf 101717107859607) (lf 123709622509781) (lf 8658034785)) (node (lf 1269899) (lf 12685090993) (lf 9298167940976811344076) (lf 3490127)) (node (lf 88858040197222780681601030) (lf 58829979607051) (lf 136905372803273) (lf 10939924496))) (node (node (node (lf 13624254603) (lf 15369420854) (lf 13624254603) (lf 13624254603)) (lf 11879686289) (lf 133605361344659) (lf 136905641320661)) (node (node (lf 1243039680132456466) (lf 15436914790) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 12416639129) (lf 9150593986187843240136) (lf 3277077)) (node (lf 12684845197) (lf 1876173) (lf 123709890961617) (lf 3490139)) (node (lf 12416524455) (lf 6241787981) (lf 15772442795) (lf 138548129792016))) (node (node (node (lf 43431850270731) (lf 16107651130) (lf 43431850270731) (lf 43431850270731)) (lf 102816619602099) (lf 16443449557) (lf 13872528070709319761976)) (node (node (lf 118207768879251) (lf 133056611369066) (lf 118207768879251) (lf 118207768879251)) (lf 11584834534455803985946) (lf 121510733439131) (lf 3457327)) (node (lf 1228942) (lf 127008023109831) (lf 827491) (lf 3359083)) (node (lf 102816082665643) (lf 12322848423588720623686) (lf 1974507) (lf 136349643374616)))) (node (node (node (node (lf 4764852231) (lf 1966115) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 132506252353743) (lf 1085497268139327664)) (node (node (lf 79724190736521) (lf 138552290541646) (lf 79724190736521) (lf 79724190736521)) (lf 12685090997) (lf 53332287348821) (lf 139104664527037)) (node (lf 84122774184073) (lf 139100906021037) (lf 139103053766869) (lf 3227973)) (node (lf 1482925) (lf 15638077641) (lf 15504007367) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 128654538260526) (lf 110511187435657) (lf 110511187435657)) (lf 11879702671) (lf 63228026216531) (lf 1099011914909499570)) (node (node (lf 3422773267) (lf 133055537627226) (lf 3422773267) (lf 3422773267)) (lf 101167352037526) (lf 136904298930391) (lf 3293443)) (node (lf 14698111123) (lf 1540272) (lf 6376087639) (lf 3293523)) (node (lf 127005875298439) (lf 129207314784459) (lf 8855486620552901755048) (lf 9664225296))) (node (node (node (lf 11476885643) (lf 133053121708086) (lf 11476885643) (lf 11476885643)) (lf 16174686377) (lf 1089990970954113170) (lf 139104933028053)) (node (node (lf 14295441557) (lf 1966309) (lf 14295441557) (lf 14295441557)) (lf 16711622837) (lf 9150593986187843141784) (lf 3293463)) (node (lf 14832607373) (lf 47834058006599) (lf 15101264080) (lf 3440993)) (node (lf 15637815465) (lf 14832738507) (lf 68726792478765) (lf 100065759117336))) (node (node (node (lf 43433863536651) (lf 13825065027) (lf 43433863536651) (lf 43433863536651)) (lf 102816619585683) (lf 9003002018649834406036) (lf 136904835801273)) (node (node (lf 100615582834823) (lf 16644964472) (lf 100615582834823) (lf 100615582834823)) (lf 103916399583387) (lf 990912328639266970) (lf 3162419)) (node (lf 1335331) (lf 1035945575462789254) (lf 1876195) (lf 3309933)) (node (lf 129205167055019) (lf 14027448523) (lf 1925351) (lf 12214255651))))) (node (node (node (node (node (lf 1138823) (lf 13825761358) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 936862535504150670) (lf 1695919)) (node (node (lf 13892722831) (lf 16241279043) (lf 13892722831) (lf 13892722831)) (lf 8929061901273753084066) (lf 12617996332616565440534) (lf 1121530463204868280)) (node (lf 118209782145171) (lf 103366643761306) (lf 53332555817045) (lf 3506487)) (node (lf 1368227) (lf 7047028807) (lf 57731273482311) (lf 3424627))) (node (node (node (lf 13355786375) (lf 16912769148) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 123709085524113) (lf 1666395641519816786)) (node (node (lf 114910844559501) (lf 126458199326806) (lf 114910844559501) (lf 114910844559501)) (lf 1499191) (lf 66526426882073) (lf 139104597278908)) (node (lf 972878684850667668) (lf 16980091053) (lf 139103322218709) (lf 3293511)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 66527500755017) (lf 3383707))) (node (node (node (lf 2885804043) (lf 102266795671606) (lf 2885804043) (lf 2885804043)) (lf 26941189365777) (lf 102158438020455122562727954) (lf 66528306159701)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 31339772715033) (lf 136904298930389) (lf 3514795)) (node (lf 14698111123) (lf 680003) (lf 53332555800609) (lf 3473751)) (node (lf 3825541159) (lf 129207314768011) (lf 1630362445917470794) (lf 9664503824))) (node (node (node (lf 11610988683) (lf 117660227125306) (lf 11610988683) (lf 11610988683)) (lf 32439284441139) (lf 6241853525) (lf 9298276040562678857908)) (node (node (lf 30238247673863) (lf 16913309820) (lf 30238247673863) (lf 30238247673863)) (lf 1531963) (lf 51133398278171) (lf 3195173)) (node (lf 990895282450497676) (lf 56630687883271) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 32438747504683) (lf 14027432077) (lf 139104127639725) (lf 123155503644696)))) (node (node (node (node (lf 1335435) (lf 15033720928) (lf 1335435) (lf 1335435)) (lf 4094009357) (lf 53331750412361) (lf 16175177905)) (node (node (lf 13892706439) (lf 13825253454) (lf 13892706439) (lf 13892706439)) (lf 4094074931) (lf 118761685926086) (lf 68727329235005)) (node (lf 118209782145159) (lf 68723570860077) (lf 68725987057749) (lf 3440955)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 1612345848116297766) (lf 3309941))) (node (node (node (lf 11208417415) (lf 113261375242286) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899674126) (lf 8855378520966094717072) (lf 134706483716307)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11437260579666835849238) (lf 66526963769417) (lf 210015311609918)) (node (lf 50031738707987) (lf 4228341815) (lf 16980386013) (lf 3408207)) (node (lf 56628540203047) (lf 58829979639883) (lf 136905372803303) (lf 3506559))) (node (node (node (lf 80396297311661228071944203) (lf 119858981978166) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 11879702697) (lf 133605361377491) (lf 112434528969722038816768052)) (node (node (lf 12013756563) (lf 136354475212896) (lf 12013756563) (lf 12013756563)) (lf 12416639157) (lf 123709622395033) (lf 3490059)) (node (lf 120409073868939) (lf 1745097) (lf 106390194929471084095537184) (lf 3391835)) (node (lf 7046897705) (lf 5436448843) (lf 15906726115) (lf 16107307024))) (node (node (node (lf 918828891648401546) (lf 15369453626) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225610002451) (lf 16443416787) (lf 13872528070710125199448)) (node (node (lf 47832446984199) (lf 136354877866086) (lf 47832446984199) (lf 47832446984199)) (lf 32439015923739) (lf 12765570287955624935450) (lf 3260711)) (node (lf 10335993998) (lf 113812943986823) (lf 1089997568963535010) (lf 3211625)) (node (lf 58827831894059) (lf 1695823) (lf 8855504637150434525356) (lf 128653061865496)))) (node (node (node (node (lf 1006706695) (lf 15436374118) (lf 1006706695) (lf 1006706695)) (lf 15906218155) (lf 114912858316945) (lf 132507057856721)) (node (node (lf 44532435656719) (lf 16107814990) (lf 44532435656719) (lf 44532435656719)) (lf 12416622771) (lf 118761685827734) (lf 14020102025498824769596)) (node (lf 48932092846103) (lf 16980091067) (lf 123709890977997) (lf 3547567)) (node (lf 1417385) (lf 15638012103) (lf 128108608643271) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 11677769774) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510351) (lf 1728595) (lf 134156727894226)) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (lf 100617327796375) (lf 136903762043093) (lf 3162371)) (node (lf 1532059) (lf 12617973936) (lf 6510338139) (lf 3539279)) (node (lf 100617059377319) (lf 99739700883462732043010058) (lf 136905372803241) (lf 95667175669776))) (node (node (node (lf 10403045515) (lf 126456051843126) (lf 10403045515) (lf 10403045515)) (lf 16174686381) (lf 981902380739747986) (lf 136905641320629)) (node (node (lf 10268876947) (lf 15704342629) (lf 10268876947) (lf 10268876947)) (lf 16711622839) (lf 8265118743802991411352) (lf 3293461)) (node (lf 14832607387) (lf 1876181) (lf 123709823844560) (lf 3244381)) (node (lf 15637749927) (lf 7315529805) (lf 1062978719843958954) (lf 10200834072))) (node (node (node (lf 25839664226311) (lf 133053390143546) (lf 25839664226311) (lf 25839664226311)) (lf 100617462112403) (lf 14564368533) (lf 136905641238745)) (node (node (lf 10268893319) (lf 136355146301546) (lf 10268893319) (lf 10268893319)) (lf 11584834533905444192282) (lf 121510733373595) (lf 3506479)) (node (lf 10335993998) (lf 127008023044231) (lf 860261) (lf 3391851)) (node (lf 102815948431499) (lf 12322848423588720623630) (lf 1974503) (lf 138548666662936)))) (node (node (node (node (lf 4764917767) (lf 1966243) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 123709085573265) (lf 1990771)) (node (node (lf 97316511015053) (lf 119861129461846) (lf 97316511015053) (lf 97316511015053)) (lf 12416622741) (lf 48934106603545) (lf 139104664395965)) (node (lf 101715094462613) (lf 16980091067) (lf 14832853205) (lf 3260741)) (node (lf 1876141) (lf 14027399305) (lf 15504007335) (lf 3391869))) (node (node (node (lf 900812294115631238) (lf 16107552814) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745452199) (lf 50033618214931) (lf 1099011914909499570)) (node (node (lf 5570256915) (lf 136354072559706) (lf 5570256915) (lf 5570256915)) (lf 100617260679318) (lf 123709622509721) (lf 3326211)) (node (lf 12550627467) (lf 1507504) (lf 6376087631) (lf 3342675)) (node (lf 6715398561535624495238) (lf 120410282221707) (lf 9150634525732254580904) (lf 113259361976336))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 1744981) (lf 139104933028021)) (node (node (lf 954862087250813074) (lf 16241279077) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416524441) (lf 9150593986187708924056) (lf 3375385)) (node (lf 103364428988556) (lf 56630151028807) (lf 123709823844560) (lf 3490145)) (node (lf 12416524425) (lf 15906480331) (lf 59930564993069) (lf 102264782405656))) (node (node (node (lf 43433863536647) (lf 14362001475) (lf 43433863536647) (lf 43433863536647)) (lf 133603213631667) (lf 1761367) (lf 136905574121688)) (node (node (lf 118207768879239) (lf 16913399932) (lf 118207768879239) (lf 118207768879239)) (lf 102816351084699) (lf 120960977617050) (lf 3359031)) (node (lf 319523) (lf 1035945575865442438) (lf 1908965) (lf 3342701)) (node (lf 129205167022219) (lf 14027448519) (lf 1925327) (lf 12215148598))))) (node (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 1712209) (lf 1080992568866095278)) (node (node (lf 11745222795) (lf 117661569302606) (lf 11745222795) (lf 11745222795)) (lf 8929043885775664726162) (lf 119311441748119) (lf 2072701)) (node (lf 12282159239) (lf 102816283967642) (lf 53332555817037) (lf 3522871)) (node (lf 1400995) (lf 7047094345) (lf 57731273482279) (lf 3506547))) (node (node (node (lf 10134610055) (lf 100067235512366) (lf 10134610055) (lf 10134610055)) (lf 26941189349415) (lf 132506252353681) (lf 1666395641519816754)) (node (node (lf 114910844559497) (lf 128657222615126) (lf 114910844559497) (lf 114910844559497)) (lf 31339772698647) (lf 66526963769429) (lf 139104060407996)) (node (lf 972878684850667656) (lf 2072765) (lf 15101305045) (lf 3424585)) (node (lf 56628003282983) (lf 1663051) (lf 66527500754985) (lf 3408255))) (node (node (node (lf 5033287691) (lf 12214362166) (lf 5033287691) (lf 5033287691)) (lf 26941189333009) (lf 120410953392339) (lf 66528306159669)) (node (node (lf 10403111059) (lf 128657893703776) (lf 10403111059) (lf 10403111059)) (lf 66524279136297) (lf 123709622493337) (lf 3547567)) (node (lf 12550627467) (lf 811075) (lf 53332287299617) (lf 3490135)) (node (lf 2751782921) (lf 981897982156300426) (lf 1630362445917470762) (lf 15369109520))) (node (node (node (lf 13758472331) (lf 119859250413626) (lf 13758472331) (lf 13758472331)) (lf 63225878454323) (lf 7852499029) (lf 2039929)) (node (node (lf 47830433718279) (lf 128658296356966) (lf 47830433718279) (lf 47830433718279)) (lf 33539064487979) (lf 52232909905947) (lf 3227941)) (node (lf 120958896734348) (lf 98531217785703672605851654) (lf 106994141370980030466244642) (lf 3424615)) (node (lf 58827026571307) (lf 15906611405) (lf 139104396091597) (lf 10201374744)))) (node (node (node (node (lf 1335443) (lf 1335397) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 53331750412305) (lf 16175145169)) (node (node (lf 13892968591) (lf 15369617486) (lf 13892968591) (lf 13892968591)) (lf 4094107701) (lf 972895731106496662) (lf 68726792364093)) (node (lf 7896026202252887867526) (lf 12685107381) (lf 68725987057741) (lf 3473723)) (node (lf 1384611) (lf 99135754527527676485877768) (lf 1612345848116068390) (lf 3252619))) (node (node (node (lf 13355901063) (lf 117659421818926) (lf 13355901063) (lf 13355901063)) (lf 11142112670088899641358) (lf 8855446076609906966672) (lf 134706483716275)) (node (node (lf 936845489248256140) (lf 138552827412566) (lf 936845489248256140) (lf 936845489248256140)) (lf 11437260579116744491030) (lf 53332287234073) (lf 8658067577)) (node (lf 50031738707979) (lf 4228341807) (lf 16980353237) (lf 3440975)) (node (lf 56628003266567) (lf 50033081278475) (lf 136904835915977) (lf 3539327))) (node (node (node (lf 9597722763) (lf 123157516910646) (lf 9597722763) (lf 9597722763)) (lf 11879702673) (lf 120410953375891) (lf 112434676543674628493180980)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 136901614297269) (lf 136904298930329) (lf 3326221)) (node (lf 12684845205) (lf 1876169) (lf 106390194929471084095471648) (lf 3440987)) (node (lf 7046766601) (lf 6241755211) (lf 15906726091) (lf 133050571571216))) (node (node (node (lf 1171471) (lf 126456320278586) (lf 1171471) (lf 1171471)) (lf 63225878437907) (lf 14295916693) (lf 13872528070710125199416)) (node (node (lf 10256777027746147745798) (lf 138553901154406) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 11584834534455804051498) (lf 12765570287405265141786) (lf 3408175)) (node (lf 1261718) (lf 127008023060679) (lf 1089999767986790562) (lf 3228009)) (node (lf 58827026554891) (lf 44535523139655) (lf 9298226494919463764140) (lf 16107372568)))) (node (node (node (node (lf 1543626759) (lf 15704342563) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 123709085573321) (lf 132507057660081)) (node (node (lf 44533509398537) (lf 133054732320846) (lf 44533509398537) (lf 44533509398537)) (lf 12685058227) (lf 118211594469526) (lf 14020102025498287898684)) (node (lf 84628054252200188107210772) (lf 139100906021045) (lf 139103322218715) (lf 3178821)) (node (lf 1482921) (lf 13490512009) (lf 15638257863) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 15369355310) (lf 92919001325703) (lf 92919001325703)) (lf 11879702699) (lf 50033618231379) (lf 134156727894194)) (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 101167352135846) (lf 119311441764505) (lf 3187075)) (node (lf 1794203) (lf 12617973936) (lf 6510338135) (lf 3162451)) (node (lf 127005875314855) (lf 99740291233316286277107722) (lf 132506789159081) (lf 100065222246416))) (node (node (node (lf 11476787339) (lf 128655075131446) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 1089988771796639890) (lf 139104664576213)) (node (node (lf 12147925139) (lf 15705350250) (lf 12147925139) (lf 12147925139)) (lf 136901614297257) (lf 9150593986187843240088) (lf 3162391)) (node (lf 12684796045) (lf 125358554317000) (lf 15101296856) (lf 3318163)) (node (lf 12416589993) (lf 7315628109) (lf 1941613) (lf 10939990040))) (node (node (node (lf 43431850270727) (lf 136351925076026) (lf 43431850270727) (lf 43431850270727)) (lf 133602945179827) (lf 16443482325) (lf 136905641238713)) (node (node (lf 12282175639) (lf 138554169589866) (lf 12282175639) (lf 12282175639)) (lf 103916399648939) (lf 120410684874907) (lf 3522863)) (node (lf 53328528744465) (lf 963883583378350214) (lf 893029) (lf 3457387)) (node (lf 129205167038635) (lf 12322848423588720590862) (lf 1974479) (lf 11677319203)))) (node (node (node (node (lf 79187223900077411688054791) (lf 16241279011) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906349229) (lf 132506252353741) (lf 64329148555347)) (node (node (lf 114908697059469) (lf 123159664394326) (lf 114908697059469) (lf 114908697059469)) (lf 16443187381) (lf 53332287348809) (lf 139104127525053)) (node (lf 119309428007061) (lf 1548469) (lf 139103053766861) (lf 3293509)) (node (lf 1876149) (lf 15638143177) (lf 15503777959) (lf 3416479))) (node (node (node (lf 900812294652502150) (lf 133052584837166) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745419407) (lf 63228026183699) (lf 133605831098546)) (node (node (lf 5570453523) (lf 138553095848026) (lf 5570453523) (lf 5570453523)) (lf 1515577) (lf 136903762043081) (lf 3350935)) (node (lf 14698111115) (lf 12617973936) (lf 6376054863) (lf 3359063)) (node (lf 8486285992611741450374) (lf 129207314800843) (lf 9150666052578913616040) (lf 117657408552976))) (node (node (node (lf 13624500363) (lf 138550679928886) (lf 13624500363) (lf 13624500363)) (lf 16174686353) (lf 5973385299) (lf 9298276040563618513076)) (node (node (lf 1237015) (lf 16242221170) (lf 1237015) (lf 1237015)) (lf 16711622825) (lf 1794139) (lf 3490073)) (node (lf 120956615032972) (lf 56630687948871) (lf 1859683) (lf 3514795)) (node (lf 15637881001) (lf 13758980237) (lf 13429788191944442740780) (lf 113259898847256))) (node (node (node (lf 9731956875) (lf 1876035) (lf 9731956875) (lf 9731956875)) (lf 133602945163411) (lf 12617996333166656897094) (lf 136905574121656)) (node (node (lf 118209782161559) (lf 136355683172466) (lf 118209782161559) (lf 118209782161559)) (lf 846779546229620890) (lf 120960977551514) (lf 3408183)) (node (lf 352291) (lf 1646665) (lf 1941733) (lf 3285391)) (node (lf 6862972516324592599178) (lf 14027448463) (lf 1925295) (lf 12482723875))))) (node (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 53331750412365) (lf 16175177961)) (node (node (lf 13892706443) (lf 119860592590926) (lf 13892706443) (lf 13892706443)) (lf 8929061900174174208146) (lf 119311441649815) (lf 70926889558125)) (node (lf 14429642887) (lf 1548349) (lf 68725987057755) (lf 3359035)) (node (lf 1466531) (lf 5436416009) (lf 57731273252903) (lf 3539315))) (node (node (node (lf 11208351879) (lf 102266258800686) (lf 11208351879) (lf 11208351879)) (lf 25841409253391) (lf 8855446076609906966728) (lf 1666395641519685682)) (node (node (lf 792713258540826760) (lf 16107880534) (lf 792713258540826760) (lf 792713258540826760)) (lf 11437260579666835947558) (lf 53332287332377) (lf 1056831)) (node (lf 972878684850651272) (lf 16980091061) (lf 139103322218701) (lf 3244363)) (node (lf 56628540153895) (lf 50033081294923) (lf 13282128667113555558440) (lf 3441023))) (node (node (node (lf 2885902347) (lf 113261912113206) (lf 2885902347) (lf 2885902347)) (lf 1369121227708629008) (lf 133605092925651) (lf 68727597867093)) (node (node (lf 12013723795) (lf 16107962464) (lf 12013723795) (lf 12013723795)) (lf 66524279136281) (lf 136903762026649) (lf 3383707)) (node (lf 14698111115) (lf 11953940565911115726914) (lf 106390194929471084095537232) (lf 3539287)) (node (lf 7046766631) (lf 1053955576194228362) (lf 1630362445917274154) (lf 126453501706256))) (node (node (node (lf 11611021453) (lf 123157785346106) (lf 11611021453) (lf 11611021453)) (lf 32439284424723) (lf 14564368595) (lf 66528306077785)) (node (node (lf 47832447000599) (lf 16108011622) (lf 47832447000599) (lf 47832447000599)) (lf 33539064487963) (lf 12765570287955625001034) (lf 3309861)) (node (lf 10403111055) (lf 98531217821732469624815622) (lf 133606435250403) (lf 3457383)) (node (lf 58827831877675) (lf 14832738445) (lf 139104396091565) (lf 15369175064)))) (node (node (node (node (lf 89070240874630) (lf 1876131) (lf 89070240874630) (lf 89070240874630)) (lf 11879686315) (lf 123709085573325) (lf 16175145137)) (node (node (lf 7600842263877932630150) (lf 126457662455886) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7852204085) (lf 118761685926038) (lf 14020102025498824900700)) (node (lf 1253401) (lf 12685107373) (lf 12839492372788973043788) (lf 3522875)) (node (lf 1417379) (lf 14027399367) (lf 1612345298024710182) (lf 3375481))) (node (node (node (lf 13745036271623) (lf 119858445107246) (lf 13745036271623) (lf 13745036271623)) (lf 11142112669538808283150) (lf 8855446076609906933904) (lf 134706483585203)) (node (node (lf 936845489248256136) (lf 123159932829786) (lf 936845489248256136) (lf 936845489248256136)) (lf 101717107957911) (lf 66526963769369) (lf 8658067553)) (node (lf 1269907) (lf 4228309039) (lf 16980353229) (lf 3457359)) (node (lf 56628540137479) (lf 58829174300683) (lf 136904835915945) (lf 83572547584016))) (node (node (node (lf 10403029131) (lf 12214640694) (lf 10403029131) (lf 10403029131)) (lf 16174686383) (lf 133605092909203) (lf 139104933028083)) (node (node (lf 14161436819) (lf 15435874405) (lf 14161436819) (lf 14161436819)) (lf 12416639145) (lf 136903761928345) (lf 3178773)) (node (lf 14832328853) (lf 1745101) (lf 106390194929471083827036192) (lf 3473755)) (node (lf 11879653543) (lf 7315497035) (lf 15906726059) (lf 136349106503696))) (node (node (node (lf 25839664226315) (lf 128655343566906) (lf 25839664226315) (lf 25839664226315)) (lf 92487031301390908245950482) (lf 14832836821) (lf 13872528070710125068344)) (node (node (lf 10268893331) (lf 16108044394) (lf 10268893331) (lf 10268893331)) (lf 11584834534455804051482) (lf 121510733439179) (lf 3440943)) (node (lf 1261710) (lf 118210990497927) (lf 1876069) (lf 3309929)) (node (lf 58827831861259) (lf 44535523106831) (lf 9298240007367613317292) (lf 133051108442136)))) (node (node (node (node (lf 2617368583) (lf 15704809578) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 114912858284177) (lf 132506789224625)) (node (node (lf 44533509529617) (lf 136353267253326) (lf 44533509529617) (lf 44533509529617)) (lf 16443154611) (lf 1777753) (lf 139104664527069)) (node (lf 84628054252200188107210760) (lf 12685107373) (lf 15101305051) (lf 3195205)) (node (lf 1876137) (lf 14564335817) (lf 15638257831) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 126455514972206) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 63228026200147) (lf 134156727763122)) (node (node (lf 5570224147) (lf 16107913306) (lf 5570224147) (lf 5570224147)) (lf 101167352135830) (lf 123709622509769) (lf 3260675)) (node (lf 12550627475) (lf 1540280) (lf 6510338127) (lf 3277139)) (node (lf 100617059360903) (lf 120410416455883) (lf 136904835670185) (lf 102264245534736))) (node (node (node (lf 13624270987) (lf 16107618358) (lf 13624270987) (lf 13624270987)) (lf 11879653521) (lf 1089990970819895442) (lf 139104664576181)) (node (node (lf 12147957909) (lf 1966181) (lf 12147957909) (lf 12147957909)) (lf 12416622745) (lf 9150562459341049888920) (lf 3277079)) (node (lf 14832607381) (lf 1630279) (lf 15101296848) (lf 3375457)) (node (lf 11879653513) (lf 14027432139) (lf 68726792478797) (lf 95667712540696))) (node (node (node (lf 43433863553039) (lf 138550948364346) (lf 43433863553039) (lf 43433863553039)) (lf 133603213615283) (lf 14832803989) (lf 136905641107641)) (node (node (lf 14429659287) (lf 16242311282) (lf 14429659287) (lf 14429659287)) (lf 103916399648923) (lf 120960977617098) (lf 3244337)) (node (lf 158331889188880) (lf 1035941177416278150) (lf 958565) (lf 3244397)) (node (lf 102816082649227) (lf 12322848423038629232654) (lf 1974447) (lf 11678277678)))) (node (node (node (node (lf 9597689991) (lf 16241680498) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 123709085556881) (lf 64329148424243)) (node (node (lf 97316511015049) (lf 14362124374) (lf 97316511015049) (lf 97316511015049)) (lf 12685058197) (lf 66526963769431) (lf 139104597410012)) (node (lf 828746454143238280) (lf 16980091061) (lf 14832853197) (lf 3342661)) (node (lf 1026919682631073954) (lf 14564270217) (lf 1044962122311188646) (lf 3441021))) (node (node (node (lf 1138699) (lf 136351119769646) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 102157552558725185994768402) (lf 2007157)) (node (node (lf 10134659219) (lf 15033213024) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 119311441666201) (lf 3449251)) (node (lf 14698373275) (lf 581699) (lf 1843297) (lf 3408215)) (node (lf 8486322021408760414342) (lf 120410416439435) (lf 1925227) (lf 119856431841296))) (node (node (node (lf 1207006484530069517) (lf 12482797626) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 8855234388183685070992) (lf 6241820755) (lf 9150688575524852891828)) (node (node (lf 30238247673875) (lf 16643981413) (lf 30238247673875) (lf 30238247673875)) (lf 16711622809) (lf 52233044189267) (lf 3244321)) (node (lf 120958896783508) (lf 47834057990151) (lf 63229100089443) (lf 3162467)) (node (lf 15637749897) (lf 14832771277) (lf 139104396091627) (lf 117657945423896))) (node (node (node (lf 9731956871) (lf 15435874371) (lf 9731956871) (lf 9731956871)) (lf 133603213598867) (lf 12617996333166656897046) (lf 136905573990584)) (node (node (lf 12282159251) (lf 138554706460786) (lf 12282159251) (lf 12282159251)) (lf 103366643826858) (lf 120410617757850) (lf 3424567)) (node (lf 417827) (lf 5436416071) (lf 2007269) (lf 3482023)) (node (lf 8633859947400709554314) (lf 13893197967) (lf 1892559) (lf 12483584058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd52481c44b0915 0x1e4c3774905872e 0x1fb2484c765120f 0x242e47c88c7095e) (w 0x1e42486c1290601 0x12fc1aa490f8f26 0x1e443c987589223 0x1b1c3d086aa9227)) (q (w 0x1afc3c8866e8d8f 0x24563d187568f23 0x1d5c48bc7a30f41 0x246e2a789198d56) (w 0x1d9a383c7a30e0d 0x247e2c7891d8d82 0x1aac48bc9170f1d 0x248e1eb89049243))) (q (q (w 0x104e209841706a9 0x1aaa492c1ab0451 0x3140b749278f56 0x3cc0b8492982e2) (w 0x24b607d84929257 0x24be29985351135 0x22ba498c14309f5 0x24be497889d0a72)) (q (w 0x1be2499c1eb0455 0x9bc37086f98f2a 0xa7433149358316 0xe3c1cb8492926f) (w 0x2436183890c9273 0x1a8249dc2930501 0x58249ec2110426 0x119c491493f864a)))) (q (q (q (w 0x13f427d85550aae 0x250e18888769283 0x15624a2c2d7033d 0xc944a149478996) (w 0x252620c85589287 0x5c24a5c0f702d9 0x252c416494d81ee 0x2546046816e929f)) (q (w 0x3a4a9c807001d 0x20943fd8955810a 0x1d6e3ae875a92af 0x1a0a4acc77f0e5d) (w 0x15fc47082df099a 0x96419d495b8af6 0x257e210855892bb 0x1bcc398c75d0e61))) (q (q (w 0x1afe35f86fe92c3 0x258e09b813b001d 0x5923a4c7a30e91 0x1e743844965864a) (w 0x2026404800e92cf 0x3a4b4c823001d 0x1ffc007480b9016 0x4bc4b6c13112d7)) (q (w 0x1c7a4b8c13312df 0x25ce37483470d7a 0x149c291841506a9 0x1aaa4bac5550ab2) (w 0x103c2ab47a78f4e 0x13141aa852712ef 0xd524bcc9750996 0xce24bdc5270a46))))) (q (q (q (q (w 0xc8c352897d8432 0x251616d894492ff 0x226a488c4b51221 0x221a4c0c53b0a7a) (w 0x1bc24c1c809010e 0x261e11689858d82 0x262640580871111 0x201c4428087001d)) (q (w 0x22724c5c9890a6a 0x262c4c6c5370a7a 0x222404688309317 0x264615e82aa931f) (w 0x14d4442808d1059 0x103c1aa498f931e 0x2656407800e9327 0x1e8c37d499786aa))) (q (q (w 0x1b0e36187028df7 0x26662be857f0d3d 0x14542ab84f71246 0x1d063c987409337) (w 0x1d1a39ec7a30e79 0x1fec007499d8d8a 0x1bc43bf87a8933f 0x268611686f18d56)) (q (w 0x268e16880f5023d 0x8b437ac6c50de9 0x1d0439649a58e8e 0x26a61248338934f) (w 0x14741aa49ab8646 0x212424f885a935b 0x1cf43ab49af909a 0x26ce3ce879a9363)))) (q (q (q (w 0x5144dac08702dd 0x238c4118944936f 0x67a4dcc30f0626 0x92441349bb8492) (w 0x21ac4218945065e 0x26dc00747ff8ffe 0x67a4dec7fb108e 0xd1a403c8a1100e)) (q (w 0x61c17f49bf8e2a 0x15fc35049c1830a 0x27044a289c38afa 0x238c411819e928b) (w 0xb5c16d89451047 0x62c35e86e8928b 0x1ba6042816e8d7b 0x5044e0c0ef02d9))) (q (q (w 0x271e327867e938b 0x18d24ddc24b1375 0xaea4e4c5790afe 0x3a4e5c183030e) (w 0x5b415b80530196 0x1bf24e6c10902e2 0xab417789cf92ce 0x274e327863493a3)) (q (w 0x5b40b7810112a9 0x27560a1816c92ab 0x1d5c394c7a30e51 0x1d2e3ce874a93af) (w 0x276644c841911f5 0x232a4edc64f0cf5 0x12024eec6af0d5a 0x216a4cec705133a)))))) (q (q (q (q (q (w 0x1bfa4efc84d0d62 0x241e11686ff920e 0x1a0415081d9033d 0x155a4f0c2150cfe) (w 0x94c19c49e387b2 0x60c0c382b493cb 0x13344ad89e113cf 0xb4419b833b0cca)) (q (w 0x8dc14a82b493c3 0x5b24ddc9e71376 0xcdc07a89a3029a 0xefc27b49a385a2) (w 0x27a621c88b293cf 0x3a4f5c7f7001d 0x200c00749ed9396 0x230c35888ea9007))) (q (q (w 0x15e42bf863293df 0x27ce0c181bc93e3 0x23e23d5c75d0f55 0xbfa4fac8c70d62) (w 0x19f24fbc30d04e2 0x20fa4fcc57b0afe 0x17ba4fdc82d093e 0x1dc24fec57d07c2)) (q (w 0x4d40b747718f46 0x1e0e3c987828f47 0x13ec27f83d9078d 0x2806045800e93ff) (w 0x280e42581ab1165 0x28163c0879d0df9 0x404503c12f02d9 0x41c080800e9413)))) (q (q (q (w 0x28362be85ec9417 0x283e14982990601 0xa9a508c10113a9 0x8ba509c22f0dfe) (w 0x7ac5094a158dfe 0x22ba509c6a904d2 0x1aca50bc8890a76 0x43708a198f2a)) (q (w 0x7940f68a1b8316 0x7b6257866e83cb 0x5b250ec79d0f01 0x28141544a1f8202) (w 0x5b2510c6a90c4a 0x7ac1174a2381ba 0x289e07f816c944b 0x28141564a298286))) (q (q (w 0x47a502c6a90c4a 0xe7c01d4a2b813e 0x28be012816c945b 0x1ace35a86b30001) (w 0x189a35ac7910f3d 0x50c40547918c82 0x28c63ce86ec8f3f 0x7ac41f47098e12)) (q (w 0x14dc44a4a3390ea 0x14dc4234a359192 0x52427d4a37909a 0x14cc29b88869473) (w 0xc1c19b4a17942e 0x1aa413482f29477 0x28fe0d5822e947b 0x1a4a362c6c50e1d))))) (q (q (q (q (w 0x41c0b8470f8c82 0x7b616381ec9483 0x5ca521c0c902d9 0x6ac2c74a4581ba) (w 0x6242bc856a948f 0x292604581708ad7 0x219a360c6c10e01 0x292e1308269060a)) (q (w 0x293644485351109 0xa9a527c135142d 0x177c34f4a51939e 0x295616387de94a7) (w 0x5ba52bc06d0455 0x26b252cc05900aa 0x263452645198a32 0x29363548a3e935b))) (q (q (w 0x284a52dc4710cbd 0x28c43c04a5d8356 0x297e27883028f03 0x1dd2530c9cf05d9) (w 0xa8434f47758efe 0x1b043b34a638d4a 0x1d9e13482ee8d83 0x1dca532c1eb0b8d)) (q (w 0x29a637e8a678f3a 0x29ae40585371005 0xcd2536c13502e5 0x95c0534a6f859e) (w 0x29ce09a84fa94e3 0x1a9230ac6150bd5 0x1b141764a758baa 0x29e629084fc94ef)))) (q (q (q (w 0xc0a3b9ca310ee5 0x21c5004a318636 0xc123fdc7fb146e 0x14cc4c14a018292) (w 0x285c1f5808b1312 0x29ee0d582a69307 0x223a53ec4750d49 0x1cd253fc8c30a6e)) (q (w 0x2a0638a87358f2a 0x2a0e045808d13d5 0x2c2542c08b1255 0x198c31a4a87873e) (w 0x2a2e22584fe9513 0xd523b2c7930ec9 0x11bc1aa4a8d8a26 0x2a462388354951f))) (q (q (w 0x2a4e25884b706a9 0xd5254ac6ff0451 0x2a4c2494a978992 0x2a6e23483549533) (w 0x19ec340829d0cc1 0x2a7e2888a8c953b 0x8fa550c4a30cdd 0x9841824aa38422)) (q (w 0x273e4e782a8954b 0x16e2360c6c10555 0x2a9e33d867f03ba 0x171a554c1d90d01) (w 0x145c27b4aab8eea 0x264e20a8992955b 0x25f2557c13502d9 0x27ca4bec9fd043a))))))) (q (q (q (q (q (q (w 0x27f615d82b703a2 0x2ac607f816d0196 0x122a3eac7d5001d 0x206c0074ab388d2) (w 0x200c55ac5f51037 0x2ade08088090a76 0x15e42bf82810c69 0x11a41aa8457033a)) (q (w 0x100c2aa8415081e 0x122a55cc489090a 0x264a1fdc55907f6 0x121c258840311b2) (w 0x16c4b18ab907f6 0x4242fa808702de 0x22c255cc00b0202 0x273a55dc88d0a76))) (q (q (w 0x273e3548a3d04d2 0x28f619d82990671 0x2af60ca819904be 0x255455e80db02b9) (w 0x107c20e813107c6 0x2c08080f70aa2 0x12c455c8abb06aa 0x2a24aac4b7156e)) (q (w 0x2b412b8abf807a 0x2b0e37f82aa9583 0xd1c0008a190e29 0x286629485568e2b) (w 0x12c425b835512aa 0x255655b8ab91576 0x2b1616381eb139d 0x2244415889510c2)))) (q (q (q (w 0x2b1e42387dd112e 0x20bc45c8ac510c9 0x212c3f088bb116a 0x4a44b18ac70a76) (w 0x18cc33d807d02de 0x16642ca84750856 0xd542fc86010be6 0x122c1c783df06ee)) (q (w 0x3744aa85590aaa 0x2aec00580f70212 0xcda4aacab71572 0x258e49d8281052a) (w 0x2b1630085fd0ad1 0x2b1e13182671435 0x2b2634d82a10cc5 0x22da565c13102dd))) (q (q (w 0x1084566c8930a76 0x155423483df06aa 0x2aec4aa84850ab2 0x15524aacab71572) (w 0xd542478ab788d2 0x6340074ab99526 0xa6417080cd031b 0xddc19d8339092a)) (q (w 0x23c25d86010472 0x2ae41ef841f0aaa 0x14c1fe89391576 0x202429d8802959f) (w 0x2aec2948ab895a3 0x2b3c2ac84b70aae 0x2ae64aa817102da 0x100424a80cd1035))))) (q (q (q (q (w 0x5b40298ab90bea 0x27ca55cc95502e2 0x125415d859d047a 0x273406680cb059e) (w 0x5b402989ed1396 0x334568423d82e2 0x12e4249848f0802 0x5b4029823d1572)) (q (w 0xb824aac95502e2 0x272e19c833703aa 0x2a724e6c42106a9 0x155255cc67b0afe) (w 0x4d40b684850a2e 0x1f40b74acf92aa 0x2b4e28b895495a3 0x50c1cb84b1132d))) (q (q (w 0x155c2aa83d700b6 0x2b3c56984f709f6 0xc840b2495592aa 0x155c20e8acc959f) (w 0x124c5578abb1526 0x41c0b8808b0052 0x9ec15d4acd92aa 0x2a4c2948acc95a7)) (q (w 0xa42498aaf1576 0x255408381710116 0x15641ef855492ab 0xd241a784d71577) (w 0x221c29c8884959b 0xfe44f149819302 0x229a1fcc5fb0792 0x278e4aa89810bea)))) (q (q (q (w 0x155456ac5251325 0x17d445b4ad78ab2 0x25544c089e30a72 0xfe61fc840293c7) (w 0x223256cc0c502e1 0x13ea56dc8a10a7a 0x50c0b680c90a2e 0x248c2aa4add93c6)) (q (w 0x6f415a4adf8aae 0xc0a0dec1950596 0x25cc0c54ae1861e 0xcec10a833692e7) (w 0x2b9628b894095c7 0x4d44aa8adb13c6 0xe5c2aa4ae793c6 0x11c434f4ae98aae))) (q (q (w 0x1074304835515d7 0x203c2648a888c13 0x3c4cb81870312 0x119c22a85150a26) (w 0x2af455685570ab2 0xffc1fe80870116 0x2b9c30185f50106 0x203e56e89e312aa)) (q (w 0xbba4aac3990ab1 0x203c3d149978d8a 0x14e4417480f93c6 0x15e42b449e3905a) (w 0x224429b88c48ad3 0xdd61c883749513 0x13f2556c08702e1 0x2b9e28e8add8772)))))) (q (q (q (q (q (w 0x18ca576c9111259 0x112427d8aef88ea 0x2bc628a86a28893 0x2bce2db84bd0cf5) (w 0x2bd633d81dd0cfd 0x13ea57bc6a31081 0x18f257cc4ff07b2 0x9cc15b4afb84f6)) (q (w 0x2bf620f855684e7 0x245e35589170cdd 0x24642a54aff8c82 0x2c0e3a587a49603) (w 0x141c582c6ab09ce 0x45a583c5330d5e 0x1c52018c0310592 0x123a164c3a7075a))) (q (q (w 0x87434f4b098972 0x13dc02d83c69617 0x18bc32f4b0d89f6 0xf942f64b0f852e) (w 0x172417586288bdb 0x8c1ca803c9623 0x12044d8854e8047 0x10ec21a87149363)) (q (w 0x132c26283549627 0x2a5e2618a96962b 0xf24e6c41d1399 0x2c5e05880ad003e) (w 0x13aa1b8c3710929 0x1d743c24b198a0e 0x5c258dc7510c46 0x9ec31a4b1d8106)))) (q (q (q (w 0x2c8603e8168963f 0xaa4361c6c30e89 0x2c9603681689647 0xcea593c40b0a9d) (w 0x73c4f94b2984ae 0x2cb619283369657 0x1eae35587ab0e89 0x1242597c7a50d55)) (q (w 0xc6c4204b3186ee 0x141c57b8b338a0e 0x2cd62838b0095ef 0xcda57bc50115ed) (w 0x1e743d24b378622 0x1a3c3cdc6ab0f36 0x1c7e38f83468f3b 0x154a3d2c10902e1))) (q (q (w 0x24542a34b39880a 0x1d743a247a18f42 0x11c423a85548e8b 0x11e606c8478922b) (w 0x1eb259dc40507e1 0x1aac1798b3d8d8a 0x2d062928554967f 0x9045a1c2bd0675)) (q (w 0x1c163898704968b 0x2d1e35582a90f5a 0x2d2e0738b49858e 0x123a5a6c97b0aa9) (w 0xce25a7c48b005a 0xc1c19c4b5184b2 0x2d56099830296a7 0x122a5abc4970aa9))))) (q (q (q (q (w 0x1a025accb4f06ee 0x12e45534b5b85aa 0x2d7e25c855296bb 0xad415b802b13e5) (w 0x2d8e094894e96c3 0x2ada5b2c5f11075 0x1d543c54ab788ce 0x2d9e1a3864d0e3a)) (q (w 0x18d25b4c2cf0569 0xd1a5b5c65304ea 0xb7c3eb47198e32 0x11ac33d4b6d8942) (w 0x2dc6188830296df 0x1a7a5b9c52f0d3d 0x1fdc5054b758c9e 0x1b406e81708fef))) (q (q (w 0x2dde24b85589417 0x13da5bcc13302dd 0x16e25bdc3b90a26 0x2df634081d383a6) (w 0x18ca38ec71d068d 0xa5c3314b7f8aba 0x16a25c0c6330c7a 0x2e0e2c4858f038e)) (q (w 0x12bc24780f10fad 0x1e8435540f1892e 0xfcc4eb854c8f43 0x2e1e12e87b2970b) (w 0xd1a5c4c3250d49 0x1d743a84a819502 0x52e0a584fe8ea3 0xce259ecb3d0d55)))) (q (q (q (w 0xcac4134b8b8642 0x2e3e065816c971b 0x1a7a59ecb3d05dd 0x1a7c4204b918a46) (w 0x1aaa5c9c5010a0e 0x1cbc3bf87a98f52 0x1aac58184e88e5f 0x2c0e18883388eff)) (q (w 0x2e562ab846f0ab1 0x4cc5cbc3110601 0x2e6e4bd869e9733 0x5c25cec35d07e1) (w 0x20925cfc16d00a6 0xc4c3524ba185a6 0x2e9617888269747 0x19fa5d3c05b0789))) (q (q (w 0x6242b44ba985a6 0xa1e0c382868ad3 0x197a0ddc1830375 0x15fc330465f8afe) (w 0x15b60c4856c8cc3 0x7f2142c1870509 0x61410041fd830a 0x7fe0c281fe8403)) (q (w 0x19720dfc183037d 0x61c141465d8afe 0xa060c382808507 0x198a49bc57f126d) (w 0x15f42f546638afe 0x16e62bd85b88bd7 0x17ba2dec57b0b79 0x15ec2dd45ef8afa)))))))) (q (q (q (q (q (q (q (w 0x24ee0c3893a8b77 0x296a541c0871505 0x6245624a5b8afe 0x2c3e2bf8b0e958b) (w 0x169a564c4751591 0x15dc32645a78ae6 0xd9e19f83668c9b 0xeca1dac3410769)) (q (w 0x15cc2d443b38682 0x192e2bb864a8b53 0x6c2137c17f04dd 0x15d42ee41b182f6) (w 0x110e1a184428bbb 0x110221fc343087d 0xcfc1b244418686 0x158e0c0856286cb))) (q (q (w 0x15922b0c1810ac1 0x1ac40f645658302 0x18562be861483db 0x251258cc5331631) (w 0xb443ff49459372 0x258e0c389628fff 0x6f249ac17f1269 0xcac4e841bd8322)) (q (w 0x5f60be81e49373 0xb220f2c5351361 0x154430442c98682 0x26c62998b348c13) (w 0x21a1c3431625 0x1aec00046b98d72 0x635b80008d77 0x12a00ec6c90039)))) (q (q (q (w 0x1b840c5404b8d96 0x1b26371818a8d6f 0x62a365c6e50315 0x1c5c1a3418b8dce) (w 0xd1e38d83468dc3 0x1aaa1c6c7250719 0x1e4c1c646ab8f5a 0x1b763ae86dc871b)) (q (w 0x72025c75d0095 0x1e543af401d8e26 0x1b563ca86d48dc7 0x1b82364c7970d91) (w 0x1e343b646e18f2e 0x1b2e3c686ca8dcb 0x1baa373c78d0e31 0x1df400046eb8efa))) (q (q (w 0xd1e3be83468003 0x1b62369c7550da5 0x1d5439146d98eaa 0x1c5e3aa87388e27) (w 0x1c7235cc7550d71 0x1c4436647198eaa 0x1aee38886ba8d9b 0x3a0c1c183001d)) (q (w 0x62400741918322 0x5e60bc800e8313 0x3a0c2c185001d 0x63c0074187830e) (w 0x1c46400800e831f 0x3a38dc80d001d 0x207c007471d9026 0x1c96410800e8e47))))) (q (q (q (q (w 0x3a39cc817001d 0x1c0cf400f8f62 0x2e005819e800f 0x158a006c00d033d) (w 0xd142b0419f868a 0x158e1a285648ac3 0x15820cfc571033d 0x15c42b145618ae2)) (q (w 0x15962bc856c8ac7 0x2c3a2b6c5791589 0x15fc564475588d6 0x1d7e4c6898e8ebb) (w 0x26ea30ac3e10c29 0x1084304476d8662 0x1df635789b08c13 0x2e723c6c3d90aa5))) (q (q (w 0x245431947938756 0x1caa3cacb650ad2 0x1e4c41547978e96 0x24ea3d6c4050832) (w 0x1e541aa47b1855e 0x20d41aa8ab7106a 0x200606786348f2b 0x20360058007030d)) (q (w 0x2006319880108a5 0x155c20e840f0c09 0x205e012810c9027 0xcd2409c5291025) (w 0x204c3ca481f8cea 0x414595479596ca 0x7fa409c2b7056a 0x3244fe482180b2)))) (q (q (q (w 0x8440ff4915800a 0x13a24c6c3050602 0x1e643a58693121a 0x20ea486c6c7165e) (w 0x14941aa498f883a 0x57a4ddc8351363 0x1a8a4e8c3110266 0x2b2632a8ac5864a)) (q (w 0x18f2577c46915dd 0x5ba587c63508d6 0x2cd60368b138252 0x1e545cec5f31075) (w 0x2eb610e85ea9757 0x2e465c88baf8d46 0x2ec61af83590e29 0x4c40b7804d02b9))) (q (q (w 0x13b428483429767 0x1c40b7812909d6 0x1ecc1af835900da 0x101421283f107e6) (w 0x1c63fa88330aae 0x114a284c55d0b85 0x157431e4bb58192 0x2fc14f80da976f)) (q (w 0xa7e0b6815d02c2 0x2ee60cf86bb0ec5 0x7fa5ddc52915f9 0xc141878bbd80aa) (w 0x1cea5dfc16f0602 0x1c4f54bc18d76 0x94c5e1c00b001a 0xcdc19c82db05ae)))))) (q (q (q (q (q (w 0x10cc31b4bc5906a 0x2f260948a44978f 0x2ede1308433176d 0x2f2e13e80ff056d) (w 0x155a5e6c43308fd 0x263c2ab4bcf8a26 0x2f461b98494931f 0x155a5e9c9eb020e)) (q (w 0x9045a94bd58832 0x188c3c1872c97af 0x1d41b083f497b3 0x2f6e21e82c880eb) (w 0xcda5eec7990d25 0xb745e14bdf857a 0x15525f0c83505b2 0x9843134be39376))) (q (q (w 0x2436597890d143a 0x11fa5f2c2bd0669 0xd641644be781ce 0x1dba5f5c35f17d3) (w 0x19045ec4bed8e32 0x20dc42087ad0abe 0x17c42f986091072 0x20b421c88350aae)) (q (w 0x12c44dd8bab107a 0x20fc5f1883506aa 0x1dac2d347ad9076 0x1fc0b846c98d92) (w 0x15542338a7297b3 0x26ec41a835517df 0x4823d6c7ad105e 0x9a4019882501f2)))) (q (q (q (w 0x4fc09e882713d6 0x31402d89ea81f3 0x123c5a784f709f6 0x2c325f9c44517e3) (w 0x29cc4f14bf58be2 0x1eb42aa84b108ce 0x1eb64dd883506aa 0xcec19b821504bd)) (q (w 0x278e0948a229377 0x1a4615e8a3b0d21 0x2fde129830f0671 0xd543d684c317c5) (w 0x2ebc34f4be3906a 0x2fe632c869e975f 0xfc421983a509ed 0x249c3a087310906))) (q (q (w 0xb3c12f4bfb8f4e 0x2456067891497fb 0x197a5ffc2a10d49 0x1e0c3a64c018542) (w 0x2c6e58d84e68e9b 0x263a601c2d1066d 0x97a4c7cbe30a52 0xcdc19d821503ae)) (q (w 0x1252602c9a305a2 0x1d2c5974c078052 0x2c161d58b049813 0x300634f8c010d49) (w 0x122a605c5011589 0x14045c44c0d8866 0xfda608c5e5181f 0xd740b78c1380da))))) (q (q (q (q (w 0x13ac09485f3106e 0x1d2c41783ab1822 0x20e44938731165e 0x16042d34c159056) (w 0x1b84319876b0ad2 0x139c1c284070866 0x116c32a8c0b0a8e 0x19ac0e58c1506aa)) (q (w 0x245c487874b0eb6 0xeac3d38b2f124e 0x20a441988351072 0x17c441e882f1056) (w 0x2ec2605c82d107e 0x10cc177847d0256 0x1574587863304c2 0x171c2e1835503de))) (q (q (w 0x17542f28827060e 0x11945c98af70d46 0x20cc41a85010a0a 0xeac31f87f51052) (w 0x170c10285dc95ef 0x15743bb8c158b92 0x102c20386330dce 0x139c2a38433086a)) (q (w 0x1d2c533875b15ee 0x2cbc49386c50e82 0x20cc1d586ab0f4e 0x2bde31f88411052) (w 0x2bdc60bc5f11071 0x20bc415882d1816 0x142257bc83d1082 0x111c5c986330baa)))) (q (q (q (w 0x20d460883550caa 0x2e4e12e86188a13 0xd542ae86550c65 0x2e4c2ea85e50b86) (w 0x10cc202840d0f66 0x168428484e70a8e 0x1d2c533875b0cd6 0x1e9c5978927121e)) (q (w 0x2f0a284c3ab106a 0x2b241aa4bc3906a 0x2dce2f28b729593 0x20f2220ca810881) (w 0x142641f8c170a12 0x2d9431985f30ad1 0x18fc5b98355088e 0x20d441d8af70a12))) (q (q (w 0x20f4420882f1056 0x140459986a48a13 0x139c1f6854695ef 0x1d043a5875b08fa) (w 0x2cce3d38b2f124e 0x20da1b3c01906cd 0x170c2af8c0b8be6 0x20e460cc3ab0baa)) (q (w 0x299c6078c1b8bbe 0x3076415883b165e 0x245c33581cb0b4d 0x1e9c487855f0c3a) (w 0x1b9c3b58777182a 0xeac58284370dc2 0x305c2d3cb2f14ce 0x1d6c2a3840b080e))))))) (q (q (q (q (q (q (w 0x20ec4148833124e 0x20ac4188c1d107e 0x20bc41885091082 0xfc42af83668a13) (w 0x20e41d585c307e6 0x303c2ea883b0bbe 0x2cbc4938a670e62 0x14142a086e10e42)) (q (w 0x127c25588291066 0x123a30ec83f094a 0x303e219876b81ee 0x3056296852f06a9) (w 0x2c1260bc1291649 0x17c45ac88390866 0x20ac41d85f3183b 0x308660784e6983f))) (q (q (w 0x20bc415861d183d 0xeac610461d93f6 0x1d2c60e85f91072 0x20ac25787d7165e) (w 0x20fc4fd882f1076 0x19542238478983f 0x11e4608835488f3 0x20f460f85011076)) (q (w 0x27ec25787d70c3a 0x20fc41888350a12 0x1b40b844799082 0x2cbc5338c188a13) (w 0x210430ec5df1072 0x2bae2378aea9823 0x2bac1aa852f1801 0x210441a861b1822)))) (q (q (q (w 0x299c5bf85c29823 0x195423383ab165e 0x2d942f2883906aa 0x304a5bfc8350baa) (w 0x4a424a816b06ae 0xeac58284eb0866 0x1cc407b85f11072 0x304e59789270e96)) (q (w 0x134260cc2551785 0x2dfc57584db1826 0x21044158c11107a 0x2dfe41784791076) (w 0x1874608caeb1801 0x1794564461d8c36 0x2e24420883d106a 0x20ec5bf85010c3a))) (q (q (w 0x2104417882b08f2 0x187658884ec88f3 0xfcc1f8872106cd 0xd9e25585410dc2) (w 0x151c20584070b4d 0x1b8619283388b4f 0x32422b47218482 0xdb4564c4930916)) (q (w 0x2dfe5b288389623 0x2dfc1d58b6309d5 0x1d4424f84af0fae 0x62a5b1c83f124e) (w 0x1a4c14681cb0bb2 0x2bfc38c866b0d1e 0x2c142d384370c82 0x102c20385f11072))))) (q (q (q (q (w 0x243c4d98b630a8e 0x249c3d38b2f0eb6 0x20fc3fa88291066 0x10cc274428d9076) (w 0xce2609c1290b4f 0x30861928c1f84ba 0x2102611c1750f66 0xd2c6004c1b9836)) (q (w 0x210429f83eb08f2 0x299c30d84dd1836 0xa342838501165e 0x17e441b428d9076) (w 0x306e07b849288f3 0x24b2612c1291295 0x1794420492d86e6 0x116c23083550d1e))) (q (q (w 0x1daa613c5d5106a 0x210461187d7097e 0x11042308c270d1e 0x151c05d840b080e) (w 0x1d2c4d9875b09d6 0x2cbc4938b010866 0x17c441c83ab160a 0x11ec41488330baa)) (q (w 0x19ac2d08b92984f 0x103422087b308c2 0x2ec202840b080e 0x1d2c3ad84eb0a8e) (w 0x1e9c5978927121e 0x2d9441c83ab160a 0x20a4419847b184e 0x20ec5b1828d107e)))) (q (q (q (w 0x120400a83f6984f 0xd740cf4c2986be 0x11c615c3f70b92 0x1d8461486b30082) (w 0x102c2038719137e 0x1cc43ad84eb0a8e 0x249c3a0874b14ce 0x20e41d587a7165e)) (q (w 0x2ccc21d84350be2 0x20a44198c27105a 0x20ec5b1828d0fea 0x4a407b816a96c7) (w 0xfcc0368c0f09da 0x2cbc493874b0e62 0x20ec2ef88390756 0x150424b85071082))) (q (q (w 0x14045c484af0fae 0x20fc4fd85071082 0xa3c3264c0f96c6 0x111c319464d8ce2) (w 0x19343354c278caa 0x245c31f8ac48c9b 0xc9419e4ac59082 0x2b1415e825d185b)) (q (w 0x160c1f8840d0f66 0xdf41a387890c9a 0xeac2e18c2706aa 0x177c2f288390ad2) (w 0x20a441988350baa 0x140c2828501107a 0x1e9c48785071082 0x249c3988b2f14ce)))))) (q (q (q (q (q (w 0x20ec5ce8b89106e 0x141c4208501107e 0xa36607828d16c6 0x20e2326cc0b1075) (w 0x1e262ea85df0b8e 0x1a9457b83071749 0x102c1a180430f12 0x138c61483f107ee)) (q (w 0x299c398847d09c2 0x2cbc49386c50e82 0x19341ae86ab0f4e 0x20cc146882d1076) (w 0x210428285010fea 0x10e6078b630a0e 0x9d4146c6570c69 0x1e262f28b0c89c3))) (q (q (w 0x6c2562c3eb0bbe 0x19c40e28013054a 0x168c1c683f50b1a 0x20cc37583470816) (w 0x4e48787651052 0x2bfa0d8c2bd1475 0x1cdc22186410d22 0x2b14420850d0026)) (q (w 0x26cc280882f0baa 0x10cc4938731165e 0x11f424080b708be 0x7161ae87a70e82) (w 0xa961e883cd07e1 0xe36600834f17e9 0x1034348cb870c31 0x5435d46eb880a)))) (q (q (q (w 0x28ee1fa83f1008a 0x120423e80b70dd6 0x1fd4416835d13f6 0x16842d1871f1052) (w 0xe3442086410cd6 0x4c39b84430c36 0x117c05b81c5054a 0x1cc423e84810866)) (q (w 0x1e9c4938741121e 0xfac414883306ba 0x1404021882f107e 0x143a009c9fb105a) (w 0x110a0e2c6e70ea6 0x143e23e8481016e 0x2dc2218a3b0e75 0x29b2221c47d0902))) (q (q (w 0x3002375c0dd00da 0xe361c6869f08d6 0x302a375c6eb07e9 0xf0c27e40138026) (w 0x2a04287473b827a 0x28ee18e8bc28ea7 0x2cb2009c0131075 0x2f421f4a6d857a)) (q (w 0x27aa540c6250c46 0x13dc27e844d027a 0x2e1e18e800a96c7 0x1ecc5d2c25d0675) (w 0xed2607c2bd081a 0xed61fa83f1008a 0x303c54085830abe 0x1b9c4df87270e6a))))) (q (q (q (q (w 0x2bfc320866b0b46 0x243c3c188291066 0x143449387310f4e 0x112c53945a38a16) (w 0x20da607c50114e7 0x11ec41f85f30b46 0x20bc0098c0f107a 0x7122d1c83b0086)) (q (w 0x188c2e186430752 0xdf42f988370abe 0x2c34219844506aa 0x17542ef85e51072) (w 0x20a44198835071a 0x4c280883f07d6 0x2cbc53387a70f06 0x10c41785a31082))) (q (q (w 0x20f22d1c83b0c36 0x4c2d1882f181e 0x42c5e845a38086 0xe944968b6297a3) (w 0x20a4419883706ce 0x12bc3eb84a508f6 0x2f121b3c501092e 0xcec12c82531476)) (q (w 0xed42c1866d057a 0x1c9c2a083670abe 0x129441488330dce 0x20bc25787d70956) (w 0x2a0441d86410a1a 0x249c3c1890f0e62 0x19044df87350f4e 0x11ec41488330a1a)))) (q (q (q (w 0x124a1b3c4a50956 0x3dc2c483b586ae 0x2c3421986230cce 0x20fc5f98c010bca) (w 0x20e42af861b092e 0xf541e685c28b07 0x1d942c1882e87ab 0x2d9441d87a70f06)) (q (w 0xfac1b388410c9a 0x1f5c02180130a02 0xd9e41f85a3095e 0x20f22c1c44b17e1) (w 0x168c24b858306ce 0x10c41785010026 0xd9e37287768027 0xaf4183825d0679))) (q (q (w 0x2bfc320833d8d26 0x1b961ae8c0a8b47 0x1794586843308fa 0x168c420838d0bbe) (w 0x1d6c2a3840d0f66 0x2cbc49387411366 0x20bc41f83eb0f4e 0x4c41d882d0086)) (q (w 0x148442046e78c36 0x151c20687b30b46 0x2cbc49389b30eb6 0x10c417883f0dce) (w 0x245a2d1c0131076 0xcf659789b3067a 0xd7419e86470ea5 0x20fc41488330c9a))))))))) (q (q (q (q (q (q (q (q (w 0x168c41d882d0086 0x101c20587a70e82 0x1d6c2a3840d0f66 0x1a7a2d1c013124e) (w 0xaf448b863f158a 0xd7423e8433165a 0x21043d387410c9a 0x168c42085211076)) (q (w 0x10c417883f105a 0xeec0658bd28b47 0x193658684f709f6 0x15a2373c13d1515) (w 0x18cc3bbc5f30be2 0x190441e844b125b 0xe3219ec33d0c7e 0x10cc29087898f12))) (q (q (w 0x17c441c855f0c46 0x17cc41b87a70f06 0x14845294a3b8c36 0x13f40a680f8958b) (w 0x170c4888629074a 0x17542f28433089a 0x20d41c687890d46 0x20e430d8c230fae)) (q (w 0x2b1441c855f0a42 0x17cc41b8a3b0c7e 0x2cbc53387a70f06 0x29cc34b8b9281f3) (w 0x16842f885690c66 0x1e9c48785f30cd6 0xdb4245438d8896 0x2dcc28c89110d2f)))) (q (q (q (w 0x18cc31b85690c9a 0x112c1c6863f158a 0x308c3eb80f9107a 0x10343d9833d1082) (w 0x2c043ad8547080a 0xfac41a883b124e 0x20bc2d18013107e 0xf0c37340138086)) (q (w 0x2a0405e8bc081f3 0x199c0d786230c4a 0x20942c4858f007e 0x2d3c07e835713d6) (w 0x20a4078848f0916 0x129424f84970fea 0x170a05ec4af0fae 0x1c7c35b83a90bb6))) (q (q (w 0x69c01f86bb0d66 0x3ec41289eb04d6 0xd5c1b0849301fa 0x199c32285890b16) (w 0x10cc22686230c52 0x1fd44148833017a 0x20bc25284ab092e 0x20dc2af84af0fae)) (q (w 0x1d943c18a670be6 0x17c441c87a7165e 0x20fc00989fb107a 0x112c3b5403f8086) (w 0x20bc4fd8497007e 0x4c25787d70086 0x27aa009c83b107e 0xdcc249403f804a))))) (q (q (q (q (w 0xc0c14a82848087 0x4ec18140bd860a 0x115207ec1fb01e3 0x2dec0d3c4fd019a) (w 0xcf61a785130772 0x20ea1c6c0cb056d 0x20c21d4c3eb17ea 0x2502252c0130a2e)) (q (w 0x3340098831106a 0x12941d485a388aa 0x20c419e87ad0696 0x263c41843a98026) (w 0x27342ab44a58026 0x20c457484a48bb7 0xb9c34944a58026 0x1d2c4d9862709d2))) (q (q (w 0x14043d38b2f0f06 0xea44178439094a 0x210441e8641105a 0xd3c2ed43a9907e) (w 0x115427b44a5906a 0x2f8c1eb8139069e 0x20d457485571282 0x20c428b80131062)) (q (w 0x1c441d41398026 0x10e41d58b050a02 0x1d2c3988139105e 0xea441c8b2f124e) (w 0x20f441680131062 0x176a038c8271082 0x2ba45d54139906a 0x20c21d4c0131062)))) (q (q (q (w 0x4e61a580130272 0x20c403885170751 0x15a45c043a98026 0x140458284330be6) (w 0x20d41d4882f0272 0x20c40388bab0696 0x20ec2f888390026 0xea62ea861880e3)) (q (w 0x2c12252c4a517c5 0x1404289882f0872 0x2f8c2f88839094a 0x20f441680131062) (w 0xfac2d18bf4894b 0x20c428b834b0692 0x24322d1c4a50026 0x20bc21c81390a02))) (q (q (w 0x20f4320882d0b46 0x210403884a5107e 0x4e61ae847c80e3 0x2e04252c43308f9) (w 0x17cc41b856906ba 0xd2c4168835092e 0x17c43d387410ab2 0x20c40388bab0842)) (q (w 0xd7424040718026 0xc0410788208b47 0x1c6038883a8c9b 0x1b9e19b8157024d) (w 0x1e2618781f50605 0x1eb62ed84b10aa9 0x24361a5838f1591 0x25064c784b712bd)))))) (q (q (q (q (q (w 0x1c24c7c34b1621 0x20ec00988311282 0x25064af883a80e3 0x2f8c1f0834f1801) (w 0x1c42958ae90aae 0x13f24fdc0131062 0x2406683c7878e 0x168a51dcb0d08aa)) (q (w 0x9ec15a4a7381ba 0x1c42958ae8958b 0x4c41889fb1756 0x2fec4ac86ea8027) (w 0xd52038c35d0f52 0x10a28fc51f0a36 0x24642a64043820e 0x1f40ba87b28dd7))) (q (q (w 0x253c0b787f70fae 0x124a3fbc82d02da 0xb4c19a436f86de 0x27ac080882c9233) (w 0x2e0c012807d06ba 0x1c643b7816d02de 0x102c41488330a16 0x1dbe20687b3080e)) (q (w 0x3bc41684a10fad 0x9403e89eb0202 0x1dbc580816d02de 0x1d9442080130cca) (w 0x1dbe20687b30f4e 0xfa4a7c46d053d 0x13f40b780c900ae 0xfe09a8aaf09f6)))) (q (q (q (w 0x5ba4fdc06d07e9 0xfc4174b1180da 0xae41498286807f 0x4140dc8b638576) (w 0x153409a876e9727 0x5b23b7c9270eb6 0x151409a87f714e6 0x5bc1ae89fa8a8b)) (q (w 0x1dbc2a281350fee 0x1e9c3d4874112b2 0x20e45ce88370abe 0x125c33f476f8a02) (w 0x14843b749fb857a 0x20c441e8b65007e 0x4044f5403f905e 0x12f425983548edf))) (q (q (w 0x2f0602c81fc94e7 0x2f1628584990a8d 0x2f4e26784c706a9 0x2a725f8c2df0675) (w 0xf7c4824bf388ea 0x16c454e490588de 0x69c27b4bfb8696 0x30be16f8336834f)) (q (w 0x6ea618c2df0d01 0x167c01581d10562 0xc6435241bb8926 0xbe42e94c338bc6) (w 0xee457385e10d4a 0xc0c065828485f3 0x17e42b54c3585fe 0xd2c1cc8a9c986f))))) (q (q (q (q (w 0x145c2aa803e9873 0x188a61dc03f105e 0x155261ec7a70f06 0x155a61fc8410a2a) (w 0x130c620c1a71246 0x20bc41a8a970a26 0xfc0098c3b0972 0x30ee1508660807f)) (q (w 0x310e2f183290d49 0x2d6a622cbe10d01 0xb743404c478b5e 0xd2c1a78be29893) (w 0x11c2eb871497c7 0x17242e1836106b6 0x16ac41b855f0b12 0x1d945338b191076))) (q (q (w 0x2cbc21b843d0ea2 0x20cc58289270f4e 0x20f400987f51052 0xfc28388390756) (w 0x17cc5ac4c4b8b42 0x20b454e834b1076 0x20d458284330872 0x20e441e801307d6)) (q (w 0x2104625803f0a0e 0x2f0a626cb651062 0x20ea193c3270652 0x31460098c4f8b56) (w 0x18740f7843d0d75 0x140c57b871f104e 0x1fd441488330a0a 0x18762e185d50b92)))) (q (q (q (w 0x20b430e8c0d1609 0xd5c1ae836106b6 0x314441b855f0b12 0x1d443b2878314ce) (w 0x20f449387a7165e 0xfc5b288390756 0x30362d08c4d1062 0x18fc31282691741)) (q (w 0x2bdc413867b0d02 0x20dc2af85c30baa 0x2cbc3c18a67173a 0x20e41d5883d0f4e) (w 0x3134418803f16ca 0x209a57bcc0d0026 0x189413082eb060a 0x4a40f0867b0c7e))) (q (q (w 0x1e0c53384eb0b92 0x249c3d38b2f0ea2 0x2bdc5ce88370abe 0xeac41e8013181a) (w 0x2bde01f8b651072 0x4c41a8c4f1539 0x20b254ecaf717c6 0x2e861ab835d1592)) (q (w 0x2e842c485a11571 0x20dc2af87a70eca 0x20e441e84dd153a 0x2f8c009803f16ca) (w 0x20d45a68a9d95ee 0x303600985ad15ee 0x10e458285010aa9 0x20e401f8af7107a))))))) (q (q (q (q (q (q (w 0x2cec5af4c4d96ca 0x263c0dd897b06ae 0x249c3988c4d105a 0xeac2b284dd106a) (w 0x2a7401f8b651072 0x4c57b8c0d0d02 0x2e0c1b385dc931f 0x17241c283d3040a)) (q (w 0x299c1f885890b86 0x1e9c59787310eca 0x20dc2af8ba1124e 0x2f8c54e8685131e) (w 0x2d9441c83ab15ee 0x137400986651066 0x2f6a1b3c83d007e 0x278c2764385886e))) (q (q (w 0x1b45e4498f88fe 0x152c611883a953b 0x4e621c813895ef 0xd841ad861d15ed) (w 0xeac2af88410b12 0x16845b288391896 0x1d4436387571062 0x299c3d387830eca)) (q (w 0x20b426087d7165e 0x20dc49387450272 0x20f401f8497173a 0x1a422c4c3670026) (w 0x151c348c175080a 0x20c4283883b0efa 0x13043eb86c70eae 0x249c3a28139105a)))) (q (q (q (w 0x16241b38013092e 0x299c2af85c30baa 0x2e7441b883d165e 0xfc5b288390756) (w 0x1d5c57b88308b13 0x20b426087d70d8e 0x20dc49387450272 0x20f401f8497173a)) (q (w 0x4c2c4884106ce 0xd841ad861c95ef 0x18721adc55f0756 0xfdc2c7840b002e) (w 0x210457b835b07e2 0x20e41d5855f0b12 0x1d943c18a6716ca 0x1e9c59787310ea2))) (q (q (w 0x20c45ce8837124e 0x4e21adc83d007e 0x20b423c85898f56 0xd9c24b835b0972) (w 0x11e6009883d007e 0x249c3a28751131d 0x10e423c88390756 0x125c1ad84b9105a)) (q (w 0x4c41e803f06ce 0xd6e169833a807f 0xca62f183290d41 0x1fda1b3c51916e9) (w 0xb4c34044798252 0x15a23d5c0130c3b 0x19cc319883b0b56 0xf941ed84f68fef))))) (q (q (q (q (w 0x2bde10b8164931f 0x263e225898f14e5 0xfac1c98c4f16b1 0xf7c1aa4b3b8916) (w 0x2e0e13d830096bf 0x1df43a884791631 0x17c441c83ab124e 0x125c418883b08f6)) (q (w 0x1043b08c2a88f3 0x101c1a18719008e 0x151c6148b190816 0x1cc43a2875114ce) (w 0x1b1c4938b2f0eae 0x10d45b288390756 0x141c23c882d1666 0x186c3fa88291066))) (q (q (w 0x11e624b8831007e 0x1fdc2a386911075 0x1b1c3ab8c0f1602 0x13044c78b650fae) (w 0x20c400988350896 0xfc23c882f092e 0xd7425286328d23 0x110a252c8370ad2)) (q (w 0x15145804443978a 0x151649387451062 0x101c2a2850b0ea5 0x302c1ae84430816) (w 0x1d5c39887451076 0x1a4441686c7124e 0x20cc4208479105e 0xfc30d87f51052)))) (q (q (q (w 0x20ea23cc4971062 0x11e4009864f16e6 0x4c41a8a73007e 0x20b45ce84a48a8b) (w 0x125c49387450a8a 0xfc23c80130c9e 0x524181447996ca 0x15165f0867c894b)) (q (w 0x1a461578b471049 0xfac41d85b11839 0x20c428384790026 0x1fde4208b9d105a) (w 0xfc422e83810881 0x75460c43818a8e 0x101420686190f66 0x2c6405d83810883))) (q (q (w 0x20e41d58b050bae 0x1a3c2ea883b0be2 0x19ec340863f0ca6 0x1e6439887510fee) (w 0x20cc36389270eae 0x4c01f861b1052 0x20c4420850708f2 0x10400b87148703)) (q (w 0x10d421d840b080e 0x2c143c98b1907ee 0x1d4439885070756 0x2dfc00bc35d124e) (w 0x20dc3b2835d0b1a 0x20cc2d08c510f4e 0x10641887f51052 0x5c31e8261054d)))))) (q (q (q (q (q (w 0x20942f988370ad2 0x20ec34087ab057a 0x2d9441c8b050866 0x20a441987a70d7e) (w 0x11e4009803f0fea 0xe0402088310a0e 0x112c59d40179082 0x2d3c07c876e8083)) (q (w 0x5c417844b091e 0x1a4207cc03f08f2 0x17cc2b4863d04c2 0x1a0415e80f91076) (w 0x112c24780dd0082 0x5c41784790026 0x2db423e4041807e 0x4c33f86330866))) (q (q (w 0xd7401f84791062 0xc1c307833481f3 0x3e431f86750d26 0x20ec2d588370ad2) (w 0x1e64420801316ca 0x20b449387450d8e 0x2db42a340f98082 0x194c34785d50882)) (q (w 0x20ec33d86810c7e 0x1e64020882d01f2 0x4c01f86c70eae 0x10642084791062) (w 0x20b42d58071106d 0x20bc02085010b06 0x20ec01f8479002e 0x15043a940718026)))) (q (q (q (w 0x20dc1ae80710816 0x20a4419883b0b56 0x142c49387450c36 0x20b441888410a1a) (w 0x4c02085010b06 0x11e401f8017105e 0x20a4372844280e3 0x1d5c5b6861b0fea)) (q (w 0x1c441d86810d8e 0x21042808583105a 0x10449387310e8a 0x5c0098479105e) (w 0x143a038c03f1062 0x15041a387370dca 0x20b441d80710816 0x1404285850d0b06))) (q (q (w 0x20cc49380410e8a 0x2104418861b1052 0xfc23c8017105e 0x10618d86a0802f) (w 0xc9c038c5e70d41 0x19fc57a883b17c2 0xfc23c80170c9e 0xc3c19a40178026)) (q (w 0xe0613d8b6081f3 0xfc5d584c91281 0x5ba009c013002e 0x7642dc40178106) (w 0x110609a8016807f 0x20ac221c5f51075 0x196455340138026 0x19641aa445d8696))))) (q (q (q (q (w 0x15062508be688f3 0xd522c1c3990cf5 0x13f22ebc51917f2 0xb7c596451f8a3e) (w 0xd542f08c008d1f 0x1b96489854a8d23 0xcda39bc31305fd 0x1e2c325475385a6)) (q (w 0x9444a2464b8e32 0x1dbe18983370672 0xa9a3c5c0dd1799 0x113c2474793857a) (w 0x1ece02d816e8f57 0x2a6a3fac2950501 0x16b433d47f787b2 0x244e13086349067))) (q (q (w 0x24c24a0c1ef0b91 0x119c22b493188a2 0x3340628370928b 0x263e3a2878486e3) (w 0x1a8c34f83e11759 0x2cee0cf85c89667 0x11fa5b2c34f0bd5 0x244460d4b6d8872)) (q (w 0x2486490867096e7 0x69a5bfc31d02b5 0x2e7654b84b90a26 0xda622583690915) (w 0x2e86264897b0aad 0xad2348c97b0d21 0x14542ab4bad84c2 0x2f2632d867e978b)))) (q (q (q (w 0xd5419383e50d41 0x20d41ce85b30ce6 0x179423c4bcd88de 0x16cc19386a50d46) (w 0xd5223cc8350b62 0xc9c1ef86a108ea 0xe6430985b308f2 0x1a6419a45b1906a)) (q (w 0xc9c40f86a08c27 0x181e2d986070c1e 0x2f845e1865b0cf9 0x19f240fc25304b2) (w 0x207c2f38be10c26 0x1a7c482867a8c27 0x20fc33b833a97b7 0x24344164be18d62))) (q (q (w 0xf7c58d83550872 0xb7419386a50a02 0x20f42af8be10d02 0x2f6c31f864f0cb2) (w 0x181c40f86130c32 0x17c441b88390756 0x20fc41d88410be6 0x20d441886b10d5e)) (q (w 0x2a5a417c82b105e 0x1ab441f88351432 0x210441785590026 0x130c5a04a198026) (w 0x1ab441f8835139a 0x210441d882f1432 0x2e842ac4a198026 0x2d0629585549637)))))))) (q (q (q (q (q (q (q (w 0x155a5d0c6570d45 0x195c3504be18a56 0x4c5f0882e97c7 0x20d43044be79432) (w 0x2f9c4e685230aaa 0x20bc41a8a191076 0x1b1417846098026 0x110e2218608905f)) (q (w 0x132454b897b12ed 0x207c30986188c13 0x184a40fc4790c27 0x1ac441f881f179a) (w 0x25de35788411076 0x177c1aa84671619 0x9a44cb45e58bca 0xadc31188250f0e))) (q (q (w 0x1134242855f050e 0x20e441381290866 0x69c27e84f7106e 0xc7c189863f0cee) (w 0x17cc2f8883d060e 0x2dd4352869f07ae 0x24142f285d715d6 0x20ec4208977072e)) (q (w 0x20d435886af107e 0x176a226c4430026 0x20fc54b84c30a26 0x188e41a86ad1076) (w 0x20d45d585e51821 0x2f1442045e58a2a 0x4c22688310c46 0xf5c0d347878886)))) (q (q (q (w 0x20e654b84b90986 0x2eac41c85e51075 0x210428a8787072e 0x20d422688310c46) (w 0x2a5a226c4430026 0x20d43578831179e 0x20ec290881e8bcb 0x110c00985e51082)) (q (w 0x188e2078a968bcb 0xd542f384710a89 0x210420884790bae 0x188c41886af1076) (w 0x20d42f28397120a 0x104622684430026 0x210441d851517a9 0x20fc35886ad1062))) (q (q (w 0x110c009844d0822 0x210430386128823 0x1ac4357883f1076 0x11342ac8830889b) (w 0x1552226c4110026 0x20c441d89cd0a22 0x4c41a88410d5e 0x11e622684110886)) (q (w 0xc9e3528c49064d 0x16c419385e71889 0x110c23c84110a42 0x30fa193c83b089a) (w 0x20c420884430d5a 0x4c193883f0d62 0xc9e14e83368027 0x30ea221c2190d41))))) (q (q (q (q (w 0x113633f833708ea 0x19f423cc4710cc1 0x16c6150867c8a8b 0xad415c80ff050d) (w 0x190435a86928baf 0x27c4dd45e58d4e 0x181e092817103ae 0x14c309c12f133d)) (q (w 0x1e1e099816c8d6b 0x5040b680c71731 0x20e607b87d8903f 0x212a41fc0590309) (w 0x12bc41c4841826a 0x20e629f885b135e 0xc12309c1310c25 0x2e449a497783f6))) (q (q (w 0x26c629489b0932f 0x2144006800b133d 0x119c3194a19800e 0x119c2294aeb88e2) (w 0x2a362378a8c979b 0x2f3e1c8802d06f1 0x13625dac4671769 0x286226ac4d50696)) (q (w 0xb6c19d44d990a2 0xcda5eac2571433 0x2fe618e8be785ae 0xc02600c2511715) (w 0xc7419b4c0b84fe 0x2b40eb8022981b 0xc7426c40238152 0xe8458b4c0f8642)))) (q (q (q (w 0x18d20efc0b103be 0x124a60cc2770ca6 0x30760b88c1b8052 0x308e187830d09b1) (w 0x30a618180cb05fd 0x5740af821b00d5 0xb5c16d84d89857 0x2fce5f9867a987f)) (q (w 0x1c9a622c2690c49 0x940c347278d96 0x1bd41154c4b818e 0x29ac5088a16989b) (w 0x214044808d0ebe 0x50c0b9475f8446 0x293c0b74c4f8202 0x124a3afc75f149f))) (q (q (w 0x41c4054945928a 0x314e063818698a3 0x13fc27e846916bd 0x31560a3816e96bf) (w 0x18f431982970501 0x31661c8837698af 0x18f262dc495091e 0xa5c31e4c5d8896)) (q (w 0x18f262fc44b0c66 0x31862258c5f0502 0x2f23afc6030ebd 0x4044044c6383ee) (w 0x260c5038c65820e 0x319e4978a17010e 0x319c0b88acb18c9 0x2b2c4054c67925e)))))) (q (q (q (q (q (w 0x24bc08381011312 0x319c2998a1707d6 0x334200849498cf 0x319c0b8816d1306) (w 0x1e7a497c92f142e 0x15742e4479f828e 0x285e52882ee9307 0xbb2528c5f1118d)) (q (w 0x319e11587098e12 0x1aa45288a8903d6 0x28d4525875f1062 0x31a618389ad1516) (w 0xaf45448a5d14fd 0x231c19d85f10be6 0x1b43af88310482 0x2f44338a35146e))) (q (q (w 0x29ac02a80571516 0x4240808a4f020e 0x297649789ad02da 0x1bbc35f8bdf0551) (w 0x2a240f5822b18d7 0x3743af88310d52 0x29746348a351496 0x15454580bd10ce)) (q (w 0x41c0808a6b00ae 0x26b40b68109146e 0x29444978a4f00da 0x97c0ea83369063) (w 0x24bc09a8830935b 0x28de3d1892e9063 0x5b406483ff09fd 0x21c045880b0f3e)))) (q (q (q (w 0x1e7e4978831146e 0x6ac15e8a1312d5 0x1ce438e89bb177e 0x17fc0c681870e46) (w 0x2a0c04185fb0bea 0x5b4012806d010e 0x293437f82ac9063 0x224a37fc6a90356)) (q (w 0x7ac37f8a7f0be6 0x1e7c29b875f1056 0x2a242f888928dff 0x2f443082690dfe) (w 0x20c44018a3500aa 0x262c54581090ff6 0x14dc3af84ff0192 0x374497806d0f3e))) (q (q (w 0x29aa37fc16d004a 0xffc02b88850202 0x14d40b680250dfe 0x24ba37fc79f0a6e) (w 0x1f5237fc6ff026a 0x19f23afc7df0202 0x1bfc51b479f8b72 0x1fee29081608dff)) (q (w 0xada418c36d06a9 0x27cc0ca81d1050e 0x69450d492f96c6 0x9a431341a5835a) (w 0xab40f08aa4835b 0x27e4470498b8452 0x28d650e86269427 0xa9a51bc6f50451))))) (q (q (q (q (w 0x15c450d4a4b84d2 0xe4c2494a4d868a 0x1a6c61d4a4f873a 0x123c0148c5894bb) (w 0xf942e94a6b892a 0x2d8a53fc3b909fa 0x8ba497c92f004e 0x125c1da47098e12)) (q (w 0x2a263548c66876b 0x254a53cc13514f1 0x13f2552c10501fe 0x2efe0a5845508d2) (w 0x30ee00180090219 0x8a417681a11759 0x314a62cc6f50d8a 0x319e15c82b5020a))) (q (q (w 0xbb2634c1ab1185 0x31b619582630612 0xada407c80f0dfd 0x25d2637c0ff171e) (w 0x188c2ab46098c12 0x31ce1c8837898e3 0x2c7a63ac0871595 0xbd41404c778c9e)) (q (w 0x1a841ec82950ba6 0x174a63cc5e10d3e 0x1a7c35084ef05ea 0x297e34e8a5e98f7) (w 0x297c35182f709f9 0x24ec63d85cd0b9e 0x29cc1ce88010cfa 0x18cc0678c7906aa)))) (q (q (q (w 0x1736575864f0c6a 0x6742be80410501 0x18d431980cf0b9a 0xc6435045cd8c9e) (w 0xa4c2bd880d0bc6 0x19fc57a867b1276 0x18d431980cf0b9a 0xbd419a45cd8c9e)) (q (w 0x65414081d90cf2 0x18cc067839d0b72 0xfa40ae45cf8c6a 0x31a442643e987ca) (w 0xf641ee815c94bf 0x130406d83e90ba6 0x16e40ca8a7f1002 0xe741aa8635019e))) (q (q (w 0xfa62bd863315d6 0xa041f482f70669 0x76431a80cf032a 0xe742e786790b72) (w 0x2b7454b43e98c66 0x200456d8149151a 0x1bfc2fd84c90972 0x267415645cf95d6)) (q (w 0xcbc0d5835d01ce 0x234444687e71142 0x2a342ab499d90a2 0x13342fe8795133a) (w 0x125c13084c90bf6 0xfa433e893b0b9e 0x18cc2258635019e 0x31a616f84d295bb))))))) (q (q (q (q (q (q (w 0xcbc0738b230a81 0x20dc42987e918f3 0x20aa41bc8a31186 0x17f444487dd18f2) (w 0x20ae42388850bf6 0x20ea208ca7b0821 0x1c1442b8411065e 0x125c1ae847d0e8e)) (q (w 0x17ec41b882b114e 0x2b7463484cf0bfa 0x2bac21982610896 0x19f449d85cf057a) (w 0x18d431980cf07d2 0x1e2416e880c8823 0x1e1c49d45cf8526 0x19f42088801090a))) (q (q (w 0x18d431980cf07d2 0xbec14043e995d6 0x16e45af85d3032a 0x19f44fc83b907c2) (w 0xe5c0678c69084e 0xa040cc81fc8823 0x13f42e9805905f6 0x20ae56d899c8f13)) (q (w 0x2a5c49183e10f11 0x13342a887951056 0x33c130844b0822 0x2bac24b86350c66) (w 0xfa42fe85fb072e 0x36c0b144118bf2 0x33c60c82f505f6 0xf7c31984c10c6a)))) (q (q (q (w 0xf841eb85d307c6 0x104440084b9084e 0xfa41cb85fb15d6 0x6543cf41638bf2) (w 0xe5c0b182811276 0x18cc06785f907d2 0x61a0b1c5f10c6a 0x8741818145020e)) (q (w 0xc5c11042fb9276 0x17e45538a4f05f6 0x203449d81f50be2 0x33c57a867f0526) (w 0x19ec2bd86350c66 0x2e9c18142fb82c6 0x7d410c82150ba6 0x174c02883c4862f))) (q (q (w 0x112c18b82fb043e 0x17e455383490bf6 0x203449d81f50be2 0x33c57a867f0526) (w 0x19ec2bd86350c66 0xd741fb421f82c6 0x173a17dc89311ce 0x33c49d857b09ea)) (q (w 0x174c10e84a4862f 0xd2c10f8801062e 0x7d42f885f9154e 0x24ec149857b101a) (w 0x58c33f8af50cf6 0x58e31a8633019e 0x1c8a10fca770d55 0xc5e46e800b000e))))) (q (q (q (q (w 0xfa61258249000d 0x104612582491019 0x25aa213c2110401 0x1296435800b000e) (w 0x3cc2e7c08902e1 0x1e560a189c08f13 0x6fa3cfc32f1719 0xfca0dfc23f0c02)) (q (w 0xb6c60747978f2e 0x1292415c2d10672 0x21ac5c58837801a 0xb5c581882b0656) (w 0x924412482b85b6 0xb44195832d187e 0x5a41198c28933b 0xbf20b4c0ef0282))) (q (q (w 0x5bc1198085030e 0xcc409981690f12 0x5a6415899d0ffe 0x2f0c119c20f16a9) (w 0xcbc1198c3e9383 0x26743ff81691382 0xb5c168882b0662 0x3bc503416985b6)) (q (w 0x13c423484568467 0x1a8423a865e8fff 0x24da4cec6a51057 0x6124e0c635161e) (w 0x1b943374a778112 0x10341d58b848dcb 0xbfa53dc6a90d4e 0x20ac6194adb8532)))) (q (q (q (w 0x114a415c3190bc6 0x29f432f4add88d2 0xf942fb85ea94fb 0x24f435186a103fe) (w 0x2d7e06582ba927b 0x8fa56dc29315b5 0x19720e8c1d503a2 0x1034449465d94fa)) (q (w 0x2e165e88a6a94fb 0x2e360a0886b0019 0x18d25d3c02702e1 0x12bc3f04c198ada) (w 0x293c2dd4c339176 0x8f6084823c98d3 0x77452785f30b79 0xdcc15d86310b3e))) (q (q (w 0x4245c981b917a2 0x2e2c00345bd800a 0x293e0b484db069a 0xce419683210949) (w 0x1452784b71756 0x85c2948164949f 0xcb443584a51526 0x18125e8c4b71756)) (q (w 0x83c10c82530ba6 0xd241a683c5000e 0x293c1988bd109b6 0x18c4225844701b6) (w 0x2240148b850926 0xaec5b18a4902e2 0x16f4002800302d2 0x42411e82cf0596)))))) (q (q (q (w 0xb4c11e8109174e 0x129419584d8847b 0x1364195886a894b 0x1ad40b645bd801a) (w 0x5bc08386128c63 0x1ad6195823d02e2 0x18c2527c72907e5 0x1ad404489570202)) (q (w 0xcac11e832d104a 0x1ad63b1819e8c63 0xeac1f849578d7a 0x2e9e1d583f2970b) (w 0x14a42ab83e302c9 0x74402c820097a3 0x17dc438420182de 0x18c4421879f18f3))) (q (q (w 0x7440df423d847a 0x18c60a08a1e837f 0x1a3cfc10913d9 0x29ea50fc2d905ba) (w 0x18c453b4a7b8a0e 0x29de11e8b7903ee 0x8f263dcb790479 0x314c1824c7d8266)) (w 0x2240428c7d02da 0x29de11e8a7718f6 0x42403e807f13d9 0x18f7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,95663820357678),(11,13892796561),(14,130868802688602808906743815),(17,7674741834561635860620),(24,693282995252667918627511648273),(31,1080992019110232241),(32,139104597409979),(33,127008090284167),(37,129660024460957366941220875),(56,1139544862318100653),(58,100949106390483070995275783),(94,8929066404872709161106),(120,103366643761291),(124,102816686669997),(126,129205234262155),(156,846785747288966696202599587919),(165,986403780672577675),(177,9187577560622870315190),(180,12416393279),(188,80273610948643),(190,2170465435547780508135207559380998),(193,91819019944070),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(207,194621209362531),(210,17115838850114959986196219847254360074),(211,8929215044004330766538),(214,13651113095329265180727),(216,499769),(221,574474002033400409435051335854),(222,8486326532155951661190),(223,55919534564749182701256838),(226,307039356319764441765379637314),(232,833262149740863630),(233,8855486620552901755047),(239,8597119583838369095820),(242,316941969755201819257287737366),(246,13872496542762679066649),(254,837765199746654346),(255,1053937981860438154),(256,70729023469513376548593806),(271,38689094494810157191938090),(281,1253523),(286,118209983750207),(311,11289920813158069854226),(313,828762948898046099),(320,837769598330101906),(321,1089973376620331187),(322,1089971177462849682),(323,1089973376486105234),(326,1139544311555596466),(335,990908476590063756),(338,12322848430735546228806),(356,2028466290842674116885172300431366),(380,76473229078274415552733371),(381,827016490278240968495615000590),(395,8929034874177625145458),(403,16443211957),(404,139104597401773),(414,8929282601297611768013),(417,2028466291749516060052333485178886),(419,14794739153262386675778),(429,16711606448),(434,12027736546106405347334),(435,76473745663678469782593736),(436,8966104026902922125513),(439,972895730502123655),(440,1040449725315375251),(442,977398780709625990),(448,73450729886136926427529384),(450,2332724719933924086383570313297926),(454,828762947153215635),(468,1085495067505197165),(473,12175256455500821782538),(474,118207567044679),(483,70730278001249820706291850),(490,1630361895557636173),(500,1026919682966675591),(508,68010121070601563676983434),(509,1013428677844287695),(520,8412526043962652614802),(521,1026937277300465809),(531,1053946229137170570),(543,12470404365078758055954),(544,14698537105),(545,1139544858761240749),(548,1094498968963555482),(550,9298280542512569057464),(558,76473745650164372365574357),(572,1135041812513890484),(594,56221766037665589102788671),(618,1117015867454570648),(620,819754099772031030),(624,1139544311555612853),(644,1228815),(647,6937420966373282454330931436748870),(652,1139536064883155144),(655,1026941125121343642),(672,103366736668787293322403865),(674,76171514204269013099806900),(688,194620672491619),(689,194621209395299),(690,16242262243),(692,15705358563),(693,16242229475),(694,1859759),(705,1121530462131069129),(708,2596433186609757704566984049025086),(721,103366958029716727928578070),(723,12766097210211606159386),(724,1621361843598065704),(728,1121523863249158325),(732,1080992019110232232),(733,1117020816129196200),(734,56221766037665589102796863),(742,9335174031210683580598),(743,11745280135),(747,8929061902373466046630),(749,1085492869623152852),(750,1639378441399271468),(754,309521584070553927758970847288),(757,1080994218401956012),(758,9298226494919463903404),(759,1135039063399170220),(771,72543518999077242902093974),(772,1139547610225057999),(777,100065961099318),(778,1067481768574460076),(782,136904768684215),(785,9187505493132019638479),(792,14429937811),(805,2434178864865468816033824912195636),(806,70729097265498520244568235),(814,9150688575525389566132),(815,1117027414004367540),(816,1135041812513849524),(817,1135043461982617780),(839,16980582553),(840,626472622208501129055070486728),(843,1040450275608510665),(853,237503102304318),(857,14351864145614343323654),(858,224308023312483),(859,14315123789751604543522),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,3449143),(864,13245041498890371907606),(865,2810167),(866,3547451),(867,227057741840446),(868,259998239548003133278107533346),(869,14647165183078376472610),(870,3350797),(873,3318037),(874,3186967),(876,3318039),(878,3514649),(880,2072752),(881,3187043),(882,2596448045819348736855267885908000),(883,995414277253963912),(884,11745312907),(885,38689205319407381120532512),(888,166584602312766),(890,3547439),(892,3186995),(893,3383607),(895,1835103),(898,3547447),(899,3383611),(900,153522700935622380045549748238),(903,114852675792889122835365948),(904,80273610948675),(905,3318087),(906,2028448957264014187361744988487686),(907,3318099),(908,14942313105852063088706),(909,80273610948709),(910,1035908187906162790),(911,15052993570294320398402),(912,2072625),(913,1089951383434608754),(914,1116972981198831736),(915,12212194965348715659298),(916,3383631),(919,184176788357182),(920,3514703),(922,3187027),(923,139100771729578),(924,1053922586415644778),(925,129207382007947),(926,3383639),(928,3449175),(930,3514711),(932,3383643),(933,3416411),(934,3039579),(936,3514715),(937,16711647415),(938,136355885244595),(941,3514721),(942,136355885326525),(943,5608490317826732245016),(946,3449191),(947,94904919870141509616984090),(949,118761685926041),(950,1026924631171670191),(951,1139513520330776700),(952,3383659),(953,2973999),(954,3481963),(955,1974499),(958,4612122917624927993888),(959,38689094629935189986885658),(960,3039535),(961,3449203),(963,1532054),(964,11745304711),(965,12618523288958145331287),(966,1013428677374484683),(968,13651153631026661179442),(969,11437814525719537401894),(970,14698094739),(971,12802463769505168965646),(973,209465555796030),(974,38690238436163497690366014),(975,968374534997622918),(976,38689205319407381657550910),(977,1794190),(978,14429905038),(979,230906032537662),(980,233105055793214),(981,1094493471136465043),(982,1085492869623152855),(984,837771247530205330),(985,13624262795),(1002,684627416971264024),(1018,851282596369686674),(1019,1026942225236975816),(1021,1139531114865705100),(1023,1089992620019769490),(1024,9003105606939157643476),(1025,927821796849270862),(1027,963869287847886934),(1028,981864992377716826),(1029,1008886590141939808),(1030,8412526043962317013138),(1031,95),(1033,8486331036855090684078),(1035,7896026202252887867535),(1037,131951194357894),(1039,1532051),(1040,1053937981860438171),(1041,1135006073687965820),(1045,76473708765686170228523181),(1047,15975159623998677270554),(1048,8523422700980582056135),(1049,1121530463137759433),(1051,8412553066109837049914),(1052,9150404798711757217846),(1055,94018647244934),(1056,100065960738870),(1153,1094495120471548102),(1154,125359158403281),(1155,11474154063415671570446),(1156,2941231),(1157,1117024664016846937),(1158,8929206035155875668169),(1159,3449209),(1160,1026940026482163865),(1161,134156727894067),(1162,1035943925054292115),(1163,38690090862203211029659704),(1164,136901815623856),(1165,38689205319405182097276960),(1166,3481959),(1167,1914086473058533414),(1168,38690090808160015501213752),(1169,1026940026280878283),(1170,91277699689437103546294314),(1171,235304079048766),(1172,1204366),(1173,10268819591),(1174,134156728017106),(1175,599232499111764944048062873743),(1176,133605428519059),(1177,91277847263391892245962766),(1178,282280554095039643588122443794),(1179,1135043461982617785),(1180,118211527385238),(1181,837771247731761298),(1182,9335151508261589835914),(1183,139102986125452),(1184,13355924648406880313355),(1185,12684591162),(1186,73148055835491134084399250),(1187,123709018415257),(1188,132506252411087),(1189,14429667481),(1190,14429659278),(1191,8117517736626174992524),(1192,13892968602),(1193,963850593868234838),(1194,128108205899977),(1195,282281160255261575416230772770),(1196,3481935),(1197,125909182128248),(1198,16174743721),(1199,132506252411081),(1200,2744623),(1201,102266796662930),(1202,139102986076300),(1203,3416379),(1204,1134987379708313724),(1205,837749804301860922),(1206,837754752641056826),(1207,102264984354874),(1208,10402971706),(1209,2028448957264014187371642338213922),(1210,1139536065151566031),(1211,1058448728715903115),(1212,1139536065151492249),(1213,1139536065151606984),(1214,138554573168849),(1215,16980345005),(1216,119861130412127),(1217,1630427866859126826),(1218,3481903),(1219,15680011712221449338894),(1220,8264798949191549976654),(1221,51513710587401913503921931202173648918),(1222,8633918497494601515146),(1223,3039575),(1224,11437814525719537303574),(1225,1026944424327389391),(1226,125903880405126),(1227,282280554095039643588122443803),(1228,16980418780),(1229,9335065931624279081170),(1230,9335169527061367193780),(1231,819735405792378934),(1232,38689094494803559316766734),(1233,12282175624),(1234,12654745684133082873870),(1235,2810191),(1236,12617900205),(1237,16979976365),(1238,8855283929428987838608),(1239,9150593984536427307062),(1240,125359426871496),(1241,3416445),(1242,13892796555),(1243,13893066891),(1244,18136064257745605194104854),(1245,1080965077316993168),(1246,6899902018972895789110),(1247,14315123807345938333762),(1248,9298276039463032791218),(1249,16980418748),(1250,12550611091),(1251,1139547611231617208),(1252,16309330098),(1253,1116996073896181912),(1254,1085492869623087313),(1255,284754923200821343185946230806),(1256,14765482132),(1257,1139547611231699122),(1258,14698070163),(1259,2892111),(1260,1135030815182258254),(1261,1139547611231748312),(1262,136354475286653),(1263,1117015865105063990),(1264,136904298651801),(1265,221207),(1266,16174776493),(1267,990912328639307915),(1268,8486484121853924925523),(1269,783706608773414958),(1270,824241204979908742),(1271,1117019166458519654),(1272,16309330130),(1273,1035923583082487942),(1274,136355549806721),(1275,102816619602090),(1276,16711983288),(1277,136905572950073),(1278,8486326530506415587462),(1279,8634062630277010899082),(1280,120409074057386),(1281,8486484158686758821927),(1282,287236849347511855016967454742),(1283,1228947),(1284,1761427),(1285,188431),(1286,1135037413930401964),(1287,102816753819802),(1288,14698602643),(1289,15369437304),(1290,11474154062865580212238),(1291,153522700935649406041897353242),(1292,11812544665),(1293,2028404384168011861222355525255174),(1294,3416435),(1295,1121521663957368967),(1296,287236849347511855567058911254),(1297,1261591),(1298,91277847263391892178780174),(1299,12282183827),(1300,14698340499),(1301,55617118538808251510825103),(1302,977373487780929670),(1303,10335936647),(1304,139100771664026),(1305,9150422825756194070571),(1306,1878064824006098994),(1307,15975159617400802197542),(1308,120960977617083),(1309,599233709292125307270466224332),(1310,1482928),(1311,91277699689437103479144462),(1312,14429569159),(1313,14161232019),(1314,10335928343),(1315,13208332681418425950255),(1316,13892763783),(1317,93695994050526330485137446),(1318,245127845437653925773738852358),(1319,15237433987234829778958),(1320,15772418144),(1321,1139544862318485724),(1322,7895891077217273716791),(1323,11142477469355365228586),(1324,1400971),(1325,1117027414004408500),(1326,1103514964445528253),(1327,8486511180284925698087),(1328,11474154070013546741802),(1329,139104060407989),(1330,13355929156954310008879),(1331,3416427),(1332,2974007),(1333,8486470663288824971407),(1334,2072633),(1335,103366375375017),(1336,761188061149233288),(1337,1121521666105204940),(1338,139102986403949),(1339,118209916559423),(1340,16980336842),(1341,2535566148944674663267414774521870),(1342,1080977166776803345),(1343,8670987648569556943002),(1344,916177787583101432530488442964),(1345,113809252540462),(1346,13892788359),(1347,8006823787225169404044),(1348,235226743528457478738983337998),(1349,1094495120404332698),(1350,8412728729038447386824),(1351,1026942225639637192),(1352,1103507267595632840),(1353,1026944424662982860),(1354,11474154063415671603238),(1355,1121521666642092236),(1356,8412728725738905714838),(1357,1026942225236984008),(1358,1812127759),(1359,1026944424931451080),(1360,113643749955257344492765209),(1361,6973661989615506342030),(1362,963870935705796694),(1363,75264635363109006095352008),(1364,1121515066820534441),(1365,1914089222441615402),(1366,13892763787),(1367,1794198),(1368,1035928531287302278),(1369,995414279334830278),(1370,113809252499590),(1371,15101239507),(1372,9298280542513307254996),(1373,15101264077),(1374,131953543463056),(1375,515043508832489561450664263814),(1376,62871522002217068389302406),(1377,11179006162634902126614),(1378,1094477526137757862),(1379,16616688732438838669006218255830958086),(1380,8929206035155875692742),(1381,1163403),(1382,1117016417008984216),(1383,120957890101388),(1384,10335953035),(1385,1094477526070509718),(1386,1026944424931369167),(1387,125359426830543),(1388,10403078286),(1389,102816753819818),(1390,995415378779332754),(1391,1026944424864284875),(1392,102815948423322),(1393,1507501),(1394,125359426855066),(1395,1139539913039519898),(1396,15101296841),(1397,133605831155925),(1398,8412683683694915035271),(1399,133605831188693),(1400,1139544861244612796),(1401,1121530462063894697),(1402,136905573990569),(1403,990895283994206356),(1404,120410617782426),(1405,1094498968359362743),(1406,123709823754385),(1407,316950433453550339013697060920),(1408,38689205319407381657403424),(1409,1532080),(1410,316944992291134308760995618878),(1411,4612122917624525439038),(1412,1121520016703504534),(1413,1139544860908822701),(1414,8634067138824709456076),(1415,133605831123122),(1416,1261583),(1417,1163291),(1418,1026944424662892697),(1419,62871522110316104501043340),(1420,12765709902292852490266),(1421,1139547610225058000),(1422,13892763793),(1423,1099011914909311159),(1424,84672462856331),(1425,12654745688531666354198),(1426,10335993871),(1427,871548476862227118711013711904),(1428,12349415569),(1429,1035925232752582790),(1430,2072760),(1431,228707009282110),(1432,569517707998579937309006938246),(1433,9335151511563212128465),(1434,221199),(1435,1532088),(1436,123709823844433),(1437,109420847483397314911485994),(1438,38689094494810157191938074),(1439,38689094494809606832078874),(1440,16980386008),(1441,1441849),(1442,466993),(1443,38689094494807957900247062),(1444,316949223531367832180928749590),(1445,316949223531480426020239458329),(1446,1139536065151566024),(1447,118761685926023),(1448,16174776489),(1449,1441853),(1450,12617998506),(1451,15101296729),(1452,8486475169637500305608),(1453,1121523865061089449),(1454,616567892894588977933727752392),(1455,824250001677009043),(1456,8486331036855090659496),(1457,8929061901822569136274),(1458,1080994218402029740),(1459,2515308503280075497729613917339700),(1460,100617260703910),(1461,1121529913046130869),(1462,103367400751576146292432918),(1463,1121523865061335251),(1464,12550750362),(1465,1026938926232289433),(1466,1139547611231781084),(1467,15101198425),(1468,1532046),(1469,1058469622188753101),(1470,616566683599825468032359530663),(1471,99516138291340),(1472,76171477315282266889027794),(1473,1094478076094898330),(1474,100949253964441708053258310),(1475,1026924630433398923),(1476,16980476124),(1477,1441965),(1478,6641602578040726118458),(1479,12013715603),(1480,626471413208890032881827225804),(1481,8929264565456209068167),(1482,15101239504),(1483,12550815898),(1484,1532082),(1485,9335151509363786260680),(1486,616567287988934789903635087562),(1487,1228939),(1488,1139544311153000629),(1489,139104060407995),(1490,16174743697),(1491,100949253964441708053258254),(1492,136905573990583),(1493,1094498417932353582),(1494,101167352037427),(1495,9335151511563212128460),(1496,16617114724944771795730637837180223498),(1497,14765162635),(1498,981904030141407383),(1499,133597307232307),(1500,282281160218219458583758716934),(1501,15101173905),(1502,1053937981860438159),(1503,599229175598864247485581377675),(1504,837765199746654363),(1505,810743601982406702),(1506,139103322202320),(1507,134156727500883),(1508,1139547609419415733),(1509,133603012305043),(1510,981904030141407378),(1511,1035947225669755031),(1512,123708816982164),(1513,1121521666105114777),(1514,11342651537),(1515,499761),(1516,10067517575),(1517,76473745668182069678473425),(1518,15200693646216236073020),(1519,1540153),(1520,16980386000),(1521,1139544312226742453),(1522,12617908281),(1523,12617949337),(1524,16617195862012337906097615151594356742),(1525,2028466291749552967052931537059858),(1526,13318999627365622546498),(1527,123709823869141),(1528,16711549081),(1529,76171514204269013838307544),(1530,8892321555856643178700),(1531,16174768301),(1532,1482905),(1533,76171514204273961640591561),(1534,72542375296441073282678928),(1535,1139545411738632373),(1536,1417361),(1537,12617965721),(1538,1080964527561056400),(1539,968389378673074311),(1540,190773858123838),(1541,1094478076094660755),(1542,1507509),(1543,103916064014390),(1544,9335169527061367455961),(1545,12766097243746845032539),(1546,139103523545288),(1547,10066550799),(1548,134156727500975),(1549,972895727079514247),(1550,118761685434503),(1551,16174776465),(1552,16980517009),(1553,851283146125410358),(1554,14429659163),(1555,1139544311555875029),(1556,103366643761299),(1557,8117486211428514922634),(1558,16980050096),(1559,16711647385),(1560,136904768684185),(1561,9150566928848098377817),(1562,8929070911221921120426),(1563,16242270435),(1564,76171514204266814009647305),(1565,963870386017198219),(1566,38689906390261073732845630),(1567,833265998165647414),(1568,599231896087867832412541731028),(1569,139103993299117),(1570,13651113095330338922551),(1571,1121523315305275561),(1572,136904768684201),(1573,98416425296010),(1574,15975159617400802197518),(1575,120410952851598),(1576,8265109701964690702432),(1577,98416425255046),(1578,14698004619),(1579,8966135548799832473746),(1580,8782738975626274227393163868626986),(1581,8486470663288824971398),(1582,1094498968963571890),(1583,1094498968963571893),(1584,73450582456316567458594962),(1585,73146911988719982226849931),(1586,981902926401323098),(1587,101167352037514),(1588,9150634525731381903510),(1589,11179573619486485790742),(1590,11585118260682304167978),(1591,12349530259),(1592,9187505493132221030607),(1593,1035947225669755014),(1594,1695883),(1595,9335174031210079281335),(1596,12483682362),(1597,968374534997680271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404417,get4 s2404417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31f64f5832f133d 0x31fe3e886410f99 0xc0a3cfc79f18f9 0x31f60a2816f00aa) (w 0x320611e81070f0d 0x32043cf831118f9 0x8f611e863114ee 0x283a17ec29305f9)) (q (w 0x312c180479f8266 0x30ec0998a7782de 0x1a820b4c169047a 0x157c4294c4b8c9e) (w 0x320e1ae88529903 0x4cc0b6831102d1 0x174c2f885ee82d3 0x29fe02b805514fe))) (q (q (w 0x2cda53bcc7d14ed 0x1dc3da416982d2 0x321e1868336990b 0x32261d683a70685) (w 0x47a2f5c3e50bd5 0x61c1824c8b83ae 0x57c1f3806a991b 0x2b6c19b4c8f82b6)) (q (w 0x18fc5e34c91861a 0x2452189fe978f 0x324e16e833a9487 0x17ae35085eb0d45) (w 0x2dda5abc50116ad 0x108c1aa4b77880a 0xe740e9441f883e 0x2df264ac67d0cfe)))) (q (q (q (w 0x325433084710696 0x10b41a4842e8cc3 0x10be316856a885b 0x294a5bec3130669) (w 0x1a92529c5df17fe 0x1e0c3144bff982a 0x32664e68552992f 0xdda64dc3ab09d5)) (q (w 0xdde22b8ac9000a 0x8b264ec1eb0b89 0x16b41aa4c9f92c2 0x328e16980f89943) (w 0x277446686b11201 0x157c48f87a8994b 0x21d425187da923f 0x216c25187d8994f))) (q (q (w 0x1f5425187249953 0x32b61658c0c9957 0x319a657c12f144d 0x128c3f14cb18306) (w 0x12844654cb3893e 0x1f7a65accb30fe2 0xcea65bc89d095e 0x32ee1258cb9859e)) (q (w 0x32f607f8b5f144d 0xa5c31780cf050d 0xd2c1a7842a997f 0x32d465b88aa9983) (w 0x330e1d588f4996b 0x33163ee84a11109 0x8fa663c2970569 0x2d62664c1b30496))))) (q (q (q (q (w 0x1faa1c9c48b0726 0x2322665c8c50942 0xcd2666c7ef0942 0xea667c2490646) (w 0x2c544af4cd18736 0x263c3144cd38692 0x1ce24c7c43916da 0x235450f800b001a)) (q (w 0x32d266ac2dd05b2 0x314a66bc4970d02 0x7de180830303ee 0x336612c825309b1) (w 0x336e128825709b1 0x33762ab84b11325 0x97a66fca930ab1 0x1fea670c9cd083e))) (q (q (w 0x12dc54647fb826a 0x3bc079899e99c7 0x185610c861499cb 0x29725dac4851769) (w 0x3343ff4a5d88ea 0x17b62be85ec8fff 0x2a920e9c57b03a5 0xb4461f4aa58212)) (q (w 0x32ce6598cb6987f 0x203265bc0f519c9 0x1ab4387480d801a 0x2db629c8b6c8e1f) (w 0x1292672c0f317b1 0xe5c48644a58b7a 0x4e629d81388b7b 0x2932486c34d17f5)))) (q (q (q (w 0x6644154a4d8302 0x2e064f88b809057 0x2e4a22ec35308b9 0x15dc3254b93800a) (w 0x162629d85888c97 0x290a5fdc9f91929 0x1ab457f4a438286 0x6960bd81a495ff)) (q (w 0x2e7253fc05314fd 0xcb462c4b9d8986 0x150629a854098b3 0x318a17cc51d05f1) (w 0x14ec582451d8012 0x214c2d18846960b 0xfd22d1c6010c06 0x14d41ae840d00ee))) (q (q (w 0x16c27983c88a6b 0x20de435883698c7 0x325658786630c69 0x3032603c025180d) (w 0x109c11f4ce785b2 0x20942fb8856884f 0x323a195c32b065a 0x2418e80d5025e)) (q (w 0x323e28084fa81ab 0x1f42674c55f0b15 0xcd2675c899081a 0xd742c64ced8596) (w 0x9ce07f82728b1b 0x33be16782cb1785 0x33c619d83390642 0xa1e143800513e5)))))) (q (q (q (q (q (w 0x17dc678ccf10655 0x9415c4cf3865a 0x33de1ad832a99eb 0x61267cc00b0305) (w 0x2a8c0054cfb81fe 0x2d8c082881b010a 0xce451e8cbd059e 0xcac17188d90676)) (q (w 0x22440d4aa399e6 0x25fa67ec171173e 0x18d44e0800b0eba 0x33f408282af1036) (w 0xce451e8cbd059e 0xcac46c8aa30676 0x2a8e2b68cf719e6 0x2b2a139c2730019))) (q (q (w 0x14c0c14cf3810a 0x201a67bc16d02e2 0x281c67b4cff8642 0x2a8c0db833b0562) (w 0x2040b841b78656 0x11a421585528563 0x33c2551c34b069e 0x5b20dbc32d036e)) (q (w 0xc943504cf181ea 0x3406677833699ef 0x3032681c1cf0bad 0x9645e1832b19de) (w 0x20ec19681b704a6 0x414658432d865a 0x2c006872499df 0x5ca682c8e1000e)))) (q (q (q (w 0x3fc11c823716be 0xe3607f838c82e7 0xcda5afc08518a9 0xcda683c67d0542) (w 0x19044564d09863e 0xeac2e44d0b9152 0x343e16583369a1b 0x5cc082881b0016)) (q (w 0x1db411c82351992 0x6dc124832b11b2 0x5cc67e832d0bee 0xcb40db832b0bee) (w 0x6de1298ca282e7 0x27dc11ac8210601 0x29ba195c30d0332 0x9ec4e0432d84b2))) (q (q (w 0x32540da85688edb 0x179c32e80709043 0x29be2948a9280e3 0x328e1c081cf1589) (w 0x238446e864111c5 0x25a432083169993 0x1c005800d0e4a 0x340c44cc99992)) (q (w 0x33f62bc80070016 0x60a688c2711019 0x190447b4d13801a 0x8c419a4d1591f6) (w 0xcd2118c30d13ee 0x21224fbc2dd0496 0x112c3194ca99952 0x34662258b4e9a2f))))) (q (q (q (q (w 0x174a0a5c3c30295 0x9ec17f4c37986e 0x2b1401582b69a37 0xe445474d1d84f6) (w 0x20aa547c48f092a 0x20ae18781f51a36 0x197a68fc4a316d9 0x2d962f5899d16ca)) (q (w 0x1a0267ac02719e9 0x2672690c399072e 0x323a691cb650432 0x1e6c3874c8f8866) (w 0x2f1c349479b8d5a 0x1b1c3a8879909d2 0x151430e4bc7924e 0x2f72692c5b30a8b))) (q (q (w 0x11e43404bdd8d8e 0x349e16e85af0cfa 0xcec2aa81d70dcd 0x34ae16e867c9a53) (w 0x33f2696c2690551 0x34ae33e8d2b05b2 0x34be16682d519f9 0x2a2a698c3150601)) (q (w 0x1f6a02ec05900ba 0x1562699c17302d2 0x41c3af4d358972 0x343ea475f88f6) (w 0x1f9c00387e70016 0x2c2e58586a29a6f 0x3400580070e71 0x1c0c24d3991aa)))) (q (q (q (w 0x33f464a4d3b801a 0x200a69ec2d3059e 0x2234006800b000e 0x223c0d588469a7f) (w 0x4c0b988269a83 0x18943c082289a87 0x351637a89328f03 0x16a26a3c64f0cf9)) (q (w 0x275c2a44d4997da 0x5cc19788428a93 0x352e12c8c9293af 0x6ac64e8a69054d) (w 0x35362fb8bc294d3 0x2cb416e82d90bce 0xcbc2af8a689a9f 0x1cdc41b4a6984d2))) (q (q (w 0x353c2f9871d14d2 0x34e44e98723030a 0x2c406800d000e 0x177c2f384d919fa) (w 0xb6415e857d0baa 0x177e59682dd05a6 0x16a41e7846117d9 0x18a431283830392)) (q (w 0x8a42c5858f0b92 0x26142af81eb14d2 0x28743808775123a 0x6ac13482a70dfa) (w 0x17c466a4461865e 0x1cdc41b846188c2 0x1c4438e89d3062e 0x19940c381850e36))))))) (q (q (q (q (q (q (w 0x33f416984d9057a 0x162e59682d905ba 0x24ec4e98461062d 0xaf433282e308c3) (w 0xb7467e82d309b2 0x21aa2d4cb2d05b2 0x21f446885a90082 0x162c003857f0ade)) (q (w 0x177c59682dd05b2 0x10423088368b17 0x15fc2b7887d11a2 0xaf4332858b0016) (w 0x33f416984d90bbe 0x10659682d905ba 0x104006857f19ed 0x2cb416e82d90bbe))) (q (q (w 0xb7416c8d4d0be6 0xc8c4f24041965a 0x2252020c04108c3 0x7ac42a456f80ee) (w 0x374247458b9086 0x34003880a8b53 0x13c03545df8016 0x292a388c16502be)) (q (w 0x2e9c423487d82e6 0x2c0074a4b90aa 0x177e46085de94d3 0x1c72396c6bf0e59) (w 0x2344005800d000e 0xc5e0068316974f 0x2586115896107e5 0x2fb62ea83a50b8d)))) (q (q (q (w 0x23aa51bca370d55 0x1aaa67bc85b0356 0x2ec3144d459a8a 0x2be454784fa9a9b) (w 0xe5c4814d4f8896 0x5cc59e4d51871e 0x2a5654a82a6967b 0x2a520fac1f51a35)) (q (w 0x99c1564a958356 0x70c147818a9aa7 0xb4c15a41c38aee 0x35562d78c48851f) (w 0x21f20d6c4390359 0x1e3c382866d0b0a 0x16160b986c70d56 0x2861cd80a10075))) (q (q (w 0x355e2bf857b0cf5 0x21546acc1ab11c9 0xce26adc22d1266 0x17f45e04d5d849a) (w 0x218217cc5d305f2 0x18da5e0c17302d2 0x11c426b4d5f84f6 0x358e12883389ac3)) (q (w 0xfe26b2c35d07e9 0xdae4c9808b06d6 0x5b21fcc50b0e31 0x142c38f4a7794ee) (w 0x18fc4894d678a1a 0x2c9e2558b269227 0x255a1fcc50d07f1 0x1af2286c6410c92))))) (q (q (q (q (w 0x5a6b4c2c50582 0x4dc4a94d6b8266 0x35b6030815a826f 0x31164548d0b1889) (w 0x2b426b7c08102dd 0x1cd45404d718262 0x29de0998a769503 0x16ac33e4d738622)) (q (w 0x35de266867e9aeb 0x1562417c82f0d55 0x149420f4d798836 0x35f62ac8d7b8aaa) (w 0x114a6bfcbbb162a 0x201a6c0c63d161e 0xce419d832105b6 0x324c67f4d8397f2))) (q (q (w 0x33fa6c2c339147a 0xb6433f4cff863a 0x17dc4534d878ca6 0x362e20f85589b13) (w 0x56a6c6c40f1629 0x1d2c2d34d8f842e 0x5cc1738b468b4f 0x36460e4866c85cf)) (q (w 0x15526c9c4250ab5 0x365e2ed8d958986 0x366637f8cb5122d 0x5926cdc12d167d) (w 0x5cc3b34d9d88e6 0x155c262841e8ecf 0x193c3514d9f8aaa 0x368e29586a29b43)))) (q (q (q (w 0x228a6d2cbe71969 0xc8c4034da78bf2 0x36ae16c83369b53 0x17cc4534dad900e) (w 0x7a435d4daf9146 0xbb40d480b50ec6 0x21f469687670ac2 0x21ec4548c4504d2)) (q (w 0x32726d8c173100a 0x36d62ec8db3833e 0x29860b98a61054d 0x36de16281a3054d) (w 0x36ba6dcc2450f79 0x36f61178dbb8356 0x2b1a6dfc253100d 0x78c0f481a90346))) (q (q (w 0x370e2f988a29b83 0x151a6e2c1731b79 0x1145634dc78956 0x226c0d481a31632) (w 0xce412087a30452 0xbcc17883070616 0x21ec6e2806d166a 0x249c3a88805113e)) (q (w 0x1aac37a8b2f12ce 0x5cc44e86af0dfe 0x3740d582ac9b8b 0x37262fc816d1146) (w 0x1aac382812905d6 0x5cc44e86af0dfe 0x2f1a6e5c1eb114a 0x2b1a5e3c6af0a0e)))))) (q (q (q (q (q (w 0x254c008807f1b72 0x5b40b880530286 0x226c402889f10f6 0xaf415580dd178e) (w 0x370411682410676 0x227c43d8b3d04c2 0x1aac38286f5100a 0x5cc44e86af0dfe)) (q (w 0x369a6dcc1e303d2 0xce4120822d0356 0x1bd44248db9060e 0x227435786ff0d56) (w 0x7ac4528173115a 0x369e6c4882d10c6 0x254c16380f30fbd 0x37406281470556))) (q (q (w 0x2f1a6dcc17102de 0x1abc0b98b3d04c2 0x1e4e3c98336978f 0x226c5e3830705ca) (w 0x369c03682271b72 0x1aac3828dc51b96 0x3624416884902e6 0x227435786ff10c6)) (q (w 0x3b2113c8ab115a 0x1b541148b470352 0xcdc35b8241057a 0xbb4183830b0672) (w 0x1bd4597896718da 0x226a36ac1730d56 0x1e6c280850709f6 0x4a405d86d505d2)))) (q (q (q (w 0x1c146db8805113e 0x227435786ff0d56 0xba6219817304d2 0xaf437185850ac1) (w 0xc1c18483370d6e 0x2cfc3b381eb03c6 0x189c6db81ed05d2 0x2874382878f188a)) (q (w 0x2cbc35586c712ce 0x89c4548d0b04d2 0x5cc402889f1156 0x218c6c4882d1092) (w 0x22b444e86af0dfe 0x94c67f8dac844f 0xba64538d8504b2 0x36f22c2c1ab1b85))) (q (q (w 0x1bd4424816f00da 0x4a40b986af0d56 0x374592822c8dab 0x6ac6c282ad0482) (w 0xbac45285f91146 0x212409486d503d6 0x1bfc35587050dea 0x1b560b9889d0d5e)) (q (w 0x944563806f0f79 0x8ac40381a90346 0x90416c82dd0452 0xc1c1858d85066e) (w 0x227c43d8b3f05e2 0x1bd45978967100a 0x229a5e3c1730d56 0x369e4528d858be2))))) (q (q (q (q (w 0x1b545e38dad83d6 0x1abc37f88631092 0x20b411388ad113a 0x9045f842279b12) (w 0x2f1e2fc88a48dab 0x87e0b981eb043d 0x2916156806d1489 0x372445182eb147d)) (q (w 0x1bd409481730bf2 0x1d8c6da4a3f8e0a 0x6a40d186bb158e 0x7ac10f822f0356) (w 0x299c37a8a3f114a 0x227c43d8b2f0d56 0x4b430d8173100a 0x1ab444d880f0256))) (q (q (w 0x4a40b7806d1156 0x28fe450812915ca 0x3741168b450555 0x36d60b7816d00da) (w 0x254c0e08011158d 0x227c43d812f19fe 0x3740b88053100a 0xce419d82bd0556)) (q (w 0x37046da81e303d2 0x2cf4597896705e2 0x21ec44f8805147e 0x1ab435586f50e0a) (w 0x20b411388ad1156 0x218c0b988491b12 0x642b1858e9b73 0xb146b48ac70ec6)))) (q (q (q (w 0x1b40b880dd0556 0x9046dc401982e6 0x17e44518019045a 0x7a40f18dc1114a) (w 0x1c143b282f103d6 0x1e9c59e89670dea 0x227c43d8b2f0d56 0x1ab430d8173100a)) (q (w 0x22b41138a3f1156 0x218c4248d89105a 0xb1615e82a88033 0x285a51fc06d0459) (w 0x3744c84a1782e6 0x1b412081710676 0x624c8c22f0452 0x29244a94019901e))) (q (q (w 0x14c09a812f1302 0x3746dcc16d02e2 0x261435f87a90556 0x203c3554dbd8dde) (w 0xa9c6e2c7051b87 0x6ac6de822905ca 0x20b40b985f91146 0xce4120884917be)) (q (w 0x1142e44dc9860e 0x1b8c154819f158e 0x68c0b886b701ba 0x8a403681ab0352) (w 0x299c37a87051266 0x7ac0b98b2f0d56 0x9046e488a5101e 0xc2c1848bdf0672)))))))) (q (q (q (q (q (q (q (w 0x22ac3568019060e 0x2124402889f10f6 0x20b430d8863115a 0x2a5c4af40199b12) (w 0x259c09482f09b93 0x264403686fd02de 0x26460f58173045e 0x14a44c98a970ab1)) (q (w 0x14a454b4dcb8a4a 0x626e6c5570ab2 0x4a46da401985d2 0x5cc3558b3d0e0a) (w 0x374640781ab1b9f 0x1afc3b389e30559 0x374e37686ef12ce 0x9a40b981ab1ba2))) (q (q (w 0x373a6e8c8491152 0x22b435688a904d2 0x117c38b843e9b9f 0x1c3c3b084e50176) (w 0x28744d985610c4e 0x36d406e86fd140a 0x28fa272c12902da 0x37419d81710482)) (q (w 0x139450b89b9057a 0x22b40b98dcf1322 0x139668588a904d2 0x78c16080bb1499) (w 0x36c4622862703d2 0x259c50e870505da 0x87c59786ab167a 0x1ab4454826902e6)))) (q (q (q (w 0x68c0d48d0b115a 0x1afc162833a8177 0xbb4544870b0482 0x2b9444d42c582e6) (w 0x26e609488a10256 0x1d8416085611441 0x26e435986b90d6e 0x37416281e903c6)) (q (w 0x4a40b7816d00da 0x9a4402889f10f6 0x2c5452a866e8583 0x226c2aa833d092e) (w 0x189c38784df0a02 0x1c1c48787830f32 0x229416087670e16 0x1ab445482691142))) (q (q (w 0x19bc2628a548583 0x155c4538497139a 0x1e6438785010aaa 0xbb43858707121e) (w 0x9a40b988a103d6 0x374c27242c58d5a 0x137e454826902e6 0x6a40d182c10175)) (q (w 0x22a46e882c509be 0x342c45686ad1092 0x252445340bb9156 0x1e8c3378981092e) (w 0x1c14036878f0d56 0x36f443e822d0df6 0x229a160c1730356 0x15542ac8525139a))))) (q (q (q (q (w 0x1bec3c7866f092e 0xc1c5ef88a110fa 0x22b445486ad1a16 0x137e50e8b2e858b) (w 0x7ac5a389e3167d 0x5cc26f8c450ac2 0x22b435688a904d2 0x24cc59a89ce89bf)) (q (w 0x1c042b0898503d6 0x36e406e82a91442 0x68c35e876309be 0xce412082c1058a) (w 0xc1c185830917be 0x22ac3568d0b0176 0x22b40b98805113e 0x2ee42488a904d2))) (q (q (w 0xb0613481731ba5 0x20b400c82e90175 0x666c4822710c6 0x366a05dc261043d) (w 0x2dc21f86b903d2 0x287431286290c86 0x89e38b8173165e 0x226c2e3852114e9)) (q (w 0x30b2162c12d0092 0x90454e82ab057a 0x7ac1788229045e 0x1bd43828da702e6) (w 0x6ac59786ab12ce 0xc7c6d442e982e6 0x1ac41748dae887f 0x1584322862485d3)))) (q (q (q (w 0x218a26fc7610316 0x3624416884905d2 0x227445586ff0032 0x1396390822c85d3) (w 0x229a321c5af1a55 0x6417486fb8082 0x81c0f1822885d3 0x360c65a470f82e6)) (q (w 0x227445586b10ce2 0x1bdc03782468e2f 0x1c5c2d286cb158e 0x227c43d82ab002a) (w 0x22ac0d58173100a 0x9045f2824104c6 0x5cc172822f0452 0x6ac387890f060e))) (q (q (w 0x2cfc54e822e848f 0xab46c288a503d6 0x1e9c37a8705048e 0x5cc45586b10d56) (w 0x91e0d5889d0dfe 0x91a37bc0cf0501 0xba400c88630df6 0x91e6c4882d1092)) (q (w 0x1aac3828bdf10f9 0xc1c0b988ab0d62 0x2b1c31f8d908e2f 0x17242ea80450d42) (w 0x7b4076489b993a 0x1d8431f86d91303 0x226c2ae819f0c6a 0xaac00a85f9114a)))))) (q (q (q (q (q (w 0x8bc114824117ca 0x21ec130826705ca 0x299c1838805113e 0x1e9c4878705165e) (w 0x1ac435586f50e1e 0x1c5c45481731156 0x227417482471146 0x21246c4882d0dfe)) (q (w 0x21243c9801910c6 0x1aac38282e9060e 0x1bfc44e88ab0d62 0x2ee200ac86302e6) (w 0x24cc2e38c9d008a 0x1160b98207041a 0x32742e483cf0bb9 0x1af4371877b033e))) (q (q (w 0x17e445280450d6e 0x21ec131826705ca 0x228c3428805113e 0xb9630d81a30352) (w 0x1772387c6550d45 0xf3c02486bb0ef6 0x1ad43428c9d0b92 0xaa405a80450d76)) (q (w 0xb140b9880510f6 0x17e445281b1060e 0x2cbc53388a3167e 0x5cc35587050dea) (w 0x7ac5e340458c36 0x299c45182e5008a 0x5cc35586f5165e 0xa440f640458352)))) (q (q (q (w 0x15843b180ed0d7a 0x81c26f86d9044e 0x21ec54e80b50456 0x2cbc50e8805113e) (w 0x1e9c48786ab0dea 0x1ac40b98269167e 0x3b40d882e681db 0x5cc1348b3f0b7e)) (q (w 0xa444c040ed8d62 0x1acc10386d70d6e 0x2a7405a89330002 0x201444f887b1a5a) (w 0x243c35587050dea 0x6c40b986b10f4e 0x2cfc07688a5058a 0x1ac45978a67060e))) (q (q (w 0x6454826902e6 0x189c3b186450d79 0x137c11380b70ac2 0x2d60b98b2f143a) (w 0x1ae405a8bdf168d 0x7ac0f481e309be 0x11445482690002 0x287400a81a90346)) (q (w 0x21ec45586b1165e 0x218c0b98805113e 0x646c4882d1092 0xba4183889d0dfe) (w 0x600c86fb048e 0xaaa00ac4250aad 0x259c35f82f113c6 0x1160b986ed0dde))))) (q (q (q (q (w 0x264205ac80f0d8d 0x22942c281eb008a 0x11642488a70be2 0x36fa05bc253114d) (w 0xcdc5f3833905b6 0x75414682e081db 0xcdc2f983390ad2 0x3614453830701da)) (q (w 0x9a44548261008a 0x203c3d440459092 0x89e1148985040f 0x229c076895d087d) (w 0x11416387df057a 0x3624416884910c6 0x2982022c8ab0032 0x3b66d688491b76))) (q (q (w 0xcec21f8259114d 0x3b607682bd17be 0x17cc1208a951145 0x17c445281eb0672) (w 0xc1c4248173114e 0x3b41838bdf01da 0x646c4882d10c6 0x1b42724045808a)) (q (w 0xb040b9812902de 0x35da076c849142e 0x20cc2b4424785be 0x25ec2918801152e) (w 0x368457885e30bd2 0xb7421f88071896 0xa4632788a105b2 0x200431984510501)))) (q (q (q (w 0x10fc2d7856913a6 0x2e6c6d085e1063e 0x2a5c26484c30a4e 0x193c14889c71a8e) (w 0x11400080191142 0x1a8c33b85548523 0x17e42b2859e8583 0x25ec1cc838f058b)) (q (w 0x228c19283370582 0x9a407681a10356 0x22a442488a11636 0x5cc483887c81db) (w 0x6ac16288a285cb 0x221403b82e50342 0x10541cc838f0f7a 0xb04403897b04a2))) (q (q (w 0xcdc12082d905ba 0x2c6c07683070672 0x29b445488491142 0x20b443180450522) (w 0x600080191b12 0x1a8200cc1eb05d9 0x18a2022c29d0532 0xe7401f40ed8abe)) (q (w 0x305201fc9c71a8e 0x271c6a38da1073a 0xb0603b83f28523 0x1bd40b985091265) (w 0xa5414c82b485cb 0xba60b986c685cf 0x175a26fc3ab14c9 0x2a5c2aa44e58366))))))) (q (q (q (q (q (q (w 0x1616211897a8a13 0xb3c67f8d63100d 0x33fa2f4c0010596 0x17a419b833b04ae) (w 0x16ac1278b608bd3 0x10fc6b1462785a6 0x416582cf100e 0xcec12b843e8c8b)) (q (w 0x22ea21fc645066e 0x1a4a322c9010a0e 0xd7452346b58a0e 0xd542db86808d7b) (w 0x127420581e48b6f 0x29f43e541e586b2 0x1b661ae8d3e8daf 0x3e607c820f15c1))) (q (q (w 0x153c283840d110d 0xe7426946fb8a96 0x1bfe33f867d08de 0x34ea38bc50717b9) (w 0x193c400477b8016 0x20160d589a08f27 0x95612a825b1019 0x247a12dc9f111b9)) (q (w 0xbfa416c1ab06ba 0x237418b4235846a 0x1f4428387be862f 0x6ac64f8d649067) (w 0x21ee0da85d69093 0x19ae2bb85730cd5 0x2d8244dc5ab0d01 0x4ec09b489f9a22)))) (q (q (q (w 0x2c6888d30826f 0x1c0068a688277 0x146c06c815c920f 0x260651988f28a37) (w 0x23aa4c8c2691679 0x102c6e349a18a6a 0x13ac1c284e89373 0x16360d5858c870b)) (q (w 0x273e23784770241 0xc02502c35d0b1d 0x24140ae427784ee 0x28860988b20942f) (w 0x2c003800d1035 0x9a421c86289467 0x235c4408972947f 0x68c36449739032))) (q (q (w 0x23d428388b48d93 0x18d4067893a94ab 0x4b435c4a618c66 0x101c1a14a658256) (w 0x117622e85b68687 0x19f22dbc6530cf9 0x83c3bd4a698c5a 0x29f60d58ce894eb)) (q (w 0x270c5b282591019 0xc8c0384a898626 0x23bc02088f2953b 0x346c04ae191ea) (w 0x127c48b4b21901a 0x239429a87c896cb 0x21b429a87b6978f 0xc8c18f8cfc97bb))))) (q (q (q (q (w 0x34125f2c5af17bf 0x17aa622c323063e 0x124264fc199063e 0x20346c044918c56) (w 0x2e2e1298b8a99d3 0x23ba685c6af11f5 0x2f9a698c87103d6 0xb445964be7863e)) (q (w 0x6540cc825e9a77 0x1c260f587089aef 0x360e0b489d71a85 0x358a6c2c55f1939) (w 0x94c19a4d89861e 0x3467e8ce89b23 0x2c003880899d3 0x23645194d9b801a))) (q (q (w 0x36a61ae88e69b4f 0x36b63ee84af112d 0x21d26cdc8b11b35 0x12bc3d74daf895e) (w 0x15346d6840d0f9e 0xb2c6844db18a96 0x36d63bd87369a13 0xcda6dcc9c31a22)) (q (w 0xb3c5964dbb859e 0x1f7c0ba87bc9b7b 0x1f7e3e289068f7b 0x2402483c3231ac5) (w 0x1f6a6dfc7f3095e 0x141c6754daf9b5e 0x36fa6e3c54f0a96 0x22b26dfcdb10a0e)))) (q (q (q (w 0x369a6e7c7f30942 0x371a6e8c25104ba 0x95c6494dbf9b7e 0x76456285449b8f) (w 0x374e1678195039e 0x375629f890b0a95 0x1efa4aec2cf12b9 0x1fca6ebc88700ee)) (q (w 0x20cc0ba87e10a0e 0x32d436b87a11bb3 0x2bfc18b4ddb8a7e 0x377e17385d69bbb) (w 0x22ae3e789a11155 0x36a4d0c31d106d 0x11de0ad816108ee 0xcca6f0ca131019))) (q (q (w 0x20344e94de384a2 0x2c2c18f8bdf1bcb 0x2baa6f3c64f1b42 0xe746d084d317be) (w 0x193c6a389c70dfe 0x2a760cc8a9c8dff 0x17cc1c087770ed9 0x37a618781f48703)) (q (w 0x37ae147859b0c79 0x240a534c59114d1 0x12522cac61d0b2a 0x121c2cf459d8b3a) (w 0x345c2ca86730566 0xace2258deb14d2 0x1bea2cac3c50ba5 0x36fc41988bd1866)))))) (q (q (q (q (q (w 0xc846c746739b62 0xb2c4068d3c8df7 0x30ce1908de294d3 0x30cc19b831d19f1) (w 0x6544108b689867 0x33e61658d3c9043 0x40e081810b0311 0x34f64118ddd1a09)) (q (w 0x13e25c3c321170d 0x10343e64d8f827a 0x7ac47a4dbf912a 0x6e44f64ddd90ee) (w 0x65443d4b6396c6 0x27e40db889e90f7 0x9c419541b785a6 0xb3c0ca8d248657))) (q (q (w 0x1d5c2068a4e913f 0x34961918d90949f 0x94c30c893917fd 0x1c4fe4d918bce) (w 0xc8c6c849fd901a 0x31a43bb84e113fa 0x344a634c5f30082 0x2ed2689c00b000e)) (q (w 0x1bfc15c86330566 0x271c2d785970b22 0x136a159c64f1a8e 0x12541c88599184e) (w 0x110c2f546ff891e 0x12541c884da8887 0x19741944391891e 0x61232ec3230bc6)))) (q (q (q (w 0x1dec48a82cf1a3a 0x37a42e884e115f6 0xc0402c89c30c0a 0x17461898d1b04f6) (w 0xadc15c81cf1a21 0x245618989c316fa 0x369a4fec2cf13f9 0x309e5fc8afb8642)) (q (w 0x3476016848706e9 0x19f431685ff0b3e 0x35542d782b9051e 0x86412f4d55836a) (w 0x378e15087529b23 0x37ae4fc86610bad 0xa1e5b082870bad 0x37b6168803f17e1))) (q (q (w 0x130440085191bcd 0x16bc2d68591098e 0x351c4e3864f1bda 0x166c64a44c785a2) (w 0x17e413d8ac50656 0x34e405d8b608b37 0xc1c1908259106e 0x88c60683370676)) (q (w 0x246a05dc5f10be6 0x1fb26f3c5ff0dae 0x32d43e58de702ea 0x355429f82b90212) (w 0x88c05d89bb036a 0x379e0b988709aab 0x229a6aac0bb1aaa 0x22926f6c7ed0942))))) (q (q (q (q (w 0x29fc2984ccb9996 0x319c0988bb302de 0x10bc26980db0692 0x2f2c33e861d0ca2) (w 0x42419b8321181a 0x376c48d442f8572 0x18766f384d38dae 0x4c40b780570a3e)) (q (w 0x10bc26a83a318ce 0x35542fd842d06f6 0x4145b4819703ae 0x73c15c810919ae) (w 0x26ec19d81d90a7e 0x319a1bdc2230176 0x73c1bd860518ea 0x2ec6aa833b1376))) (q (q (w 0x2f74430437b8446 0x128443143a390c6 0x29640fe442d8fb6 0xcec68189ba83fb) (w 0x2ec111842f981a 0x33d465840bb86f6 0xdee0b681710262 0xdea26accaf0212)) (q (w 0x35c452ccbcb19de 0x2f2e03e8c5494ff 0x2f7665881b918cd 0x2f6262ac07d0f65) (w 0x35c46584c67820a 0x2ee05d8caf18ce 0xdea677cc7b0f49 0x2ec1bdccaf01ea)))) (q (q (q (w 0x62415789c08177 0x4d43be88089a07 0x5d40b98d0302da 0x3c4b58969095e) (w 0xb4c16887d50e4a 0x33e2681ccaf0176 0xabc02684770642 0xb2c098816d02de)) (q (w 0x22426aaccaf05a2 0x19cc0f587bd178e 0x1b143ab83a305e6 0x1ea435586c712b2) (w 0x21bc0ba8a7a8747 0x21dc3db886510c2 0x17cc1d181730fb6 0x292416982d10be2))) (q (q (w 0x1b40b681350252 0x5c401382bb04c2 0x2ec6aa8d03020a 0xb4429f8cb50c3a) (w 0x5b409a8a4905a6 0x2ec6aa8d03020a 0xc8457b83388747 0xd3429880070c3b)) (q (w 0x111c26d80db0692 0x14fc1d18493180e 0xb3c16982d10596 0xa40b68135195e) (w 0x3554681810502e2 0x27c46a743a38176 0x27b23dec44b028e 0xdc6029808f06e2))))))))) (q (q (q (q (q (q (q (q (w 0x29ee00289f31979 0x2654167818f14d1 0x29a66338caf1ae2 0x29c056839b0079) (w 0x2ec53483a2807b 0x25a40b98afe8747 0x29a6391872512d6 0x4240b6837102e1)) (q (w 0x20dc0b98d3c95ef 0x5bc02684770642 0x29a66578a690262 0x88c5c98af7196a) (w 0xb4416582bd0a7e 0xe8c05d82cf05a6 0x5cc2578916978f 0x34dc41b8d051992))) (q (q (w 0xb4416582bd1716 0x2ec16983a3059e 0x355649781709a07 0x134a6edc10914f6) (w 0x414524816d026a 0x340c438817314d2 0x88c5e38ddb196a 0xb4416582bd0a7e)) (q (w 0xe8c05d82cf05a6 0x29a46778cb489a7 0xe8c2698c67195e 0xb2c16882d3059e) (w 0x2ee29f80bb057a 0xe8e3e78077112d 0x318a269c56f0f99 0x7c050456f87b2)))) (q (q (q (w 0x1d7e07b875e8143 0x37420e1c17b0385 0x5cc1774a6984ae 0xbc60b982f085df) (w 0xbb2179c17305e5 0x5cc49942ed82e6 0x2f1e29e8d649267 0x2a725c2c53b1709)) (q (w 0x66432e4a9d8082 0x3560cc80d48cbb 0x34a2631c1951a4d 0x14dc5934d0385b6) (w 0x189e2d98626964f 0x227a4dcc6b11371 0x148c5c8489f8082 0x30e61a68c389723))) (q (q (w 0x2a8a038c19900e1 0x6042864aa388ce 0x349e0bf8dc08a1b 0x2cfa402c32f1009) (w 0x5cc6ad4b3f82e6 0x2b1e0bf8ac69a53 0x20ba38bc6af0e2d 0x14f4416482f82e6)) (q (w 0x151616985448a7b 0x1982100c1930401 0xd2c1b5466193f2 0x20b62b3863286d7) (w 0x334a354c6a91b05 0x5cc6964cd3869a 0x2c9e3588b269a5b 0x26e26adc32f1b6d))))) (q (q (q (q (w 0x1abc35a45378a6e 0x26e629d8c9a8d6b 0x2e4200cc1730031 0xe5c61c4b918caa) (w 0x14362bb850c872f 0x263a118c2cb0461 0x14cc38b45398a72 0x14f6197853c8a67)) (q (w 0xbe21b5c00306d5 0xcbc42442f98bc2 0xe1629d83848aef 0xfca29dc8ab112d) (w 0x15c5df4717881a 0x22ae0828cfa9093 0x1154234834f078d 0x345455043c793fe))) (q (q (w 0x263e3f688f9114e 0x32325dfc00b17b9 0x289c01288491156 0x21260a4816f02da) (w 0xc0205dcd730175 0x4cc188816d055e 0x301c01489449157 0x7fc54482fe928b)) (q (w 0xc4c195899d0432 0x84e109877a944f 0x20ac544c80d1b69 0x1d4c51382cf0596) (w 0x270c63e83370672 0x289e05d82230626 0x2c0261ccd771a45 0x3d43034c8d9bce)))) (q (q (q (w 0x181e19d8497196a 0x369a64dcb2d0175 0x5d43ed4cfb92fe 0x30e419c4d158f6e) (w 0x18fc2f54c39864a 0x34140b98b65064a 0x30e421f8907106e 0x326c15e82cf0596)) (q (w 0x30e651380bb0446 0xb3c6b2c2cb1b4d 0x2ec61c865d1936 0x4a458889329873) (w 0x1aac41786f51623 0x20dc69c817303d6 0xc1c18f824104b2 0x326e19b8d250676))) (q (q (w 0x1c2ea8d850e39 0x266434f800d0016 0x18fc53385010be6 0x5cc5b28b2f1602) (w 0x341440383171a72 0xb2c16782bd106e 0x17c464d82d1196a 0x14fc05d8a271872)) (q (w 0x1f1c2ea8d849a4b 0xc942f986a1183e 0x349431f8a6702ea 0x34dc0b98b65165e) (w 0x341440383171a72 0xb2c1688461106e 0x17c464d82bd059e 0x30e651380bb1872)))))) (q (q (q (q (q (w 0x33b2139c273177d 0xa1a5dfc31f1aee 0xc8c2eb81cf04e6 0x27e43a9833b063e) (w 0x88c5138c3905a6 0x87c47742738176 0x218403b8716944f 0x172c2b44c398f6e)) (q (w 0x360e10781fe9a4b 0xc4c68d833918fa 0x73c5d68a2698fb 0xb3c19b833b060e) (w 0x2efc646850119f6 0x2ec1398c7d10e2 0xb443034bad8446 0x95c65c4607996a))) (q (q (w 0x32e669d8d14991b 0x360440d82af1491 0x181453d84770262 0x1b5c3d04d3b8ad2) (w 0x1fec2808d3b0bfe 0xce412f821712fe 0x2cb416782d1064a 0x181c5d68cb902e6)) (q (w 0x9cc63e8d090a7e 0xce23d0c2230176 0xc94350860b8c16 0xaf45b2863f0ff7) (w 0x20dc68281731936 0x1e84230895d100e 0x2ec1398c7d1a12 0x244c5b247a18446)))) (q (q (q (w 0x326c18382bd05da 0x7ac3628da7183e 0x341469c81730d56 0x241c646883719fa) (w 0x88c63e87a1087e 0x10fe05d8d0904e6 0x1ca4487866f0a75 0x18fc2a387570eb2)) (q (w 0x97c62183290a02 0xaf416783250672 0x17e42fd86d7165a 0x2ec21f85f10c0e) (w 0x369a29dc2230a7e 0x17c429d8907191a 0x10fe05d8d09087e 0xcec26382b3007d))) (q (q (w 0x10fc169804113f2 0x9ce05d853f04e6 0xc4c4e189fd1229 0x64c63480708567) (w 0x270c19585f30566 0x2ff221fc5f10626 0xcdc19c821918f6 0x3424189899d0c62)) (q (w 0x24bc1678c6e898f 0x14ee08481711bb6 0xb441c883530019 0x31bc0668907191a) (w 0x14ec5c98b6306e2 0x5c40298d09098e 0xce21b8c10902da 0x18bc19286a11b22))))) (q (q (q (q (w 0x27b460380270576 0x5b40b8805318f6 0x9e26a82cf0212 0x9c22786ff14f5) (w 0xb44167810906e2 0x17cc6ed437189aa 0x1a821c8c4d5059e 0x15fc2be899902a6)) (q (w 0xdc421f839118d2 0x1354167810902da 0x9cc26a82d306e3 0x9ce111853f0176) (w 0x2f1a1c8c5151001 0xb441bd443f92b2 0xc44455833686f7 0x181e6378bdc898f))) (q (q (w 0x202a317c273118d 0xb2c64346ff9ae2 0x25745fb85df0eb3 0x85460685de8f43) (w 0x366415e83370676 0x257446588cd0c82 0x9cc3d0886702e6 0x18bc1bd82731192)) (q (w 0x15645ca84d686f7 0x1e86566842b0c5f 0x10be1118d73085d 0x1e3a455cb5715fd) (w 0xaf4438898f05d2 0x88c6028d73085e 0x30dc2fd83c4885f 0x245665388629227)))) (q (q (q (w 0x17963cd81730bca 0x2cda497c1410309 0x10bc6c48c8d1aca 0x5c404f833a931f) (w 0x27f607a82d11346 0x88c14382950379 0xcdc4c78c8d18ce 0x35c430341bd885e)) (q (w 0x245a0dec42f037a 0x341440381730946 0x181e41b8d371992 0x6f415e82cb1802) (w 0x10bc64689fd131e 0x347c06e8786837b 0x201c550878f0e7a 0x34dc6648d051b36))) (q (q (w 0x2cdc15e82cb062e 0x7c4fe803a885f 0x3d466989a302e2 0x2124217473d92ba) (w 0x10be39e895d17ee 0xaf416582530c0d 0x1cf44ae83370672 0x21261bd81bd085e)) (q (w 0x33d44c7c053011d 0x37420c817102da 0x1d142808d1f0aae 0x5cc18389270f36) (w 0x34146cd8807106e 0x257411188231a6e 0x268e19d82150e7a 0x27f60828cf502e1))))))) (q (q (q (q (q (q (w 0x10bc4248c0d1345 0xc5a4d1c37b037a 0xcec10a89a3181a 0x212642481bd12ba) (w 0x181a4d1c5f311d9 0x257415e82cb1716 0xdec0de842f0e7a 0xcec12e884896af)) (q (w 0x23a424c1bd16ae 0x106426b84731766 0x145c2ab855515d2 0x119c27c4b578f46) (w 0x5bc2aa805709f3 0x25ac4e681470a22 0x27f412e8b5696c7 0x27f639e82230676))) (q (q (w 0x156430c839d0c5d 0x179645585e496af 0x1dc4568bc71345 0x10142f287d113b2) (w 0x13e42aa45e596ae 0xfcc0a38511074a 0x225c39284f9939a 0x1ea44ac85e50746)) (q (w 0x10642028b6302e6 0x2e4c6aa45e596ae 0x256427c48ab820a 0x1ea439184d3112a) (w 0x5cc20c84050bca 0x22ac2128b5716c6 0xce4183821d16ae 0xb2c303819b04a6)))) (q (q (q (w 0x212451489fd057a 0x6f44ae873d085e 0x15520dec22306f6 0x181a1bdc5251b3a) (w 0x3412217c2bd059e 0x156227cc30f061a 0x13142ed45e5962a 0xa3a455c5551093)) (q (w 0x1c005800d0306 0x19941868dd31bc2 0x60e10a82d313f2 0x22b60ca81d90a89) (w 0x175c003800d1865 0x19f42cb82e69347 0x268c14a8b610542 0x27e410a81831376))) (q (q (w 0xb4c19d88ad0ea6 0x19f2173c1bd0446 0xb4c14a82a10c4e 0x15142d582868b2f) (w 0x60c45682e70b2e 0x6f416987530676 0x263c0b641bd8446 0x2cb40de428782e2)) (q (w 0x84c688873685cf 0x270c4ce8d230bc6 0x245c31f8da28427 0x34dc41b84a302e6) (w 0x1a8a2d5cd05100e 0x110a313c55514b6 0x148c32f85ab0cba 0xce410988c70c4e))))) (q (q (q (q (w 0xb9c15e82cf05a2 0xc940de8d0904e6 0x14ac31342e7837a 0x257423082730bbe) (w 0x6f417383251a12 0x175c0e78d1285cf 0x1d4c19d83130646 0x342417382d313f2)) (q (w 0x83c67c41bd837a 0xd92173c27b1a36 0x120438985870706 0x1dc03981c70316) (w 0x28dc490864901ba 0x128c55082e51266 0x1fb43e588ef1a62 0x23ec453881911ae))) (q (q (w 0x1d044c2887111f2 0x1e9c3d486ab0f1e 0x10244b943658d8e 0x16943248647178e) (w 0x1ea4490891712b2 0x239c44984a300ee 0x23ec45387ed0f96 0x17ec3d0837d11f2)) (q (w 0x9446f383650bf2 0x231c1208d650406 0xcdc15e82d105ce 0x9cc0de8dbb0672) (w 0x18e43c582ba86cb 0xaec15781708577 0x26140d0893300da 0x1ea451b863f0e82)))) (q (q (q (w 0x5cc0f589170f4e 0x201c41b8d390946 0x94c69b8d0519fa 0xaf416582d10482) (w 0x17c41c083370672 0x6f41118dbb06ca 0xe0e2cd8ca286cb 0x161e462821f10cd)) (q (w 0x2da41308a2710e1 0xcc41c18307039e 0x166e11181bd06ca 0xe0c2d2c2151341) (w 0x88c0de83650662 0x7ac18e8d388b57 0x5cc32ec6ab18b2 0x166c12083070b56))) (q (q (w 0x166e1b282150662 0x25642408b77178d 0xd743d387a90e82 0x1f2c473889300ee) (w 0x3744388173114e 0x32340e78a510572 0xd94198838304e6 0x166c2fc85fb0446)) (q (w 0x29fc4dd459b837a 0x6f411183310b36 0xc3c67c459b86ca 0xc8441b45ab84f6) (w 0x15645438b168cbf 0xcec1678afa8e27 0x166e1b2859b147a 0xe041b285a50675)))))) (q (q (q (q (q (w 0x88c0de859b12ba 0x2bac57785548b4b 0x27342f9878b8ad2 0xcc441b821d16ae) (w 0x21ac2d282cb05a2 0x17c41b2827310ce 0x6f42cd895d0702 0xc1c32e45a58446)) (q (w 0xcec10a824102e6 0x166c4ae85f106ca 0x68415d465d8b4a 0x7ac130863f146e) (w 0x231465985871b32 0x1e9c3a088cb113a 0x98467c42bb82e6 0x1e861658d39043e))) (q (q (w 0x8745ab878b1399 0x17c418387a10336 0x16942cd895d037a 0xd9432e833105a2) (w 0x19244cb882e8f17 0x7ac10189210392 0x32cc2c382bb1b32 0x22fc46688c50bbe)) (q (w 0xa8c2b4878b1196 0xd94183861b04e6 0x17c4111895d0702 0x16940b981bd0b36) (w 0x197416882cb057a 0x229425187ea8393 0x166c2f981c88577 0x36e21b2cdbd0393)))) (q (q (q (w 0xc4c68d8339041e 0xabc55643819a12 0x29ec1b58d81031e 0x21c22c3c5690c0a) (w 0x7240de83650702 0x14542c383548b37 0x15fc1118a3312fe 0x231c56684430caa)) (q (w 0x6f468483650672 0x72419b82d104e6 0x3465589168b0f 0x341440380070016) (w 0xa2c21d89348b4b 0x2cfc41784e9110a 0x15cc0e381291372 0xe8c6eb866d02de))) (q (q (w 0x7ac4998a3700da 0x2cbc3a586c70f1e 0x71e0b987a9130a 0x71c47982bb122d) (w 0x9444bf85010a2a 0x161c2ff85a50406 0xa8c463859b02e6 0xd94684861b04e6)) (q (w 0x90419b82d1057a 0xce4221857f0c7e 0x72419281c9037a 0x23e455087ec838f) (w 0x18fc363878f114e 0x5cc111825f0652 0x2bc429188008517 0x2f146c042bb8d46))))) (q (q (q (q (w 0x1954406800d19c2 0x94467e82bb0afe 0xb4446388710516 0x9cc19b8339057a) (w 0x17e42fd85d11a12 0x88c0e481bd038e 0xe444cc428b86ca 0x174a15dc57f06a6)) (q (w 0x18d434c875d15be 0xaec3bd880d161e 0xa2c1918bdf0bbe 0x6f413981c706ca) (w 0x176a0e3c1c91a12 0x345878d810a2a 0x1ddc2ef82bb101a 0x34240e3846112ba))) (q (q (w 0x6f60de82730392 0x219a0e3c279030d 0x1fa20e4c863093e 0x2f0a13cc8a30946) (w 0xa2e6a1830d061e 0x75415dc2491b4d 0xc4419b83390596 0x181a1b2c1bd1076)) (q (w 0x92412582bd0596 0x15ce18e8da68723 0x92c1c88587866e 0x309c60143918492) (w 0x10ba1c8c24b0722 0xce419d832105a2 0x20ec1b28391147a 0x33440934365837a)))) (q (q (q (w 0xa2c68043918ab2 0x350a145c95d0bee 0xa2c5fb842f8bee 0xce21b2c1bd06ca) (w 0xcea173c33705ce 0xb9e17385ab0706 0x1db464a82311589 0x8c613d82e70ada)) (q (w 0xcdc12582490ae5 0xc844d442e78676 0xb2c1678a330707 0x8c46a188d905ce) (w 0x2d82118c365037a 0x9ec3b685f71042 0x10bc173c5f10ad2 0x17cc1b28231037a))) (q (q (w 0xd9626a82318462 0x350c499806d0f49 0xc8419c82410492 0x369c0b986ab0dea) (w 0xb2c16788ef10e2 0xd96263823106ca 0xcd2217c19509c9 0x2a62272c3210492)) (q (w 0xa1c06d802917a2 0xdec0848caf02e2 0xc846008339042e 0xb3c46388d91b4e) (w 0x17ec26a82cb05a2 0x17f46a182730462 0x21ea143c4c706ca 0x2d4c4174365859e)))))))) (q (q (q (q (q (q (q (w 0x15ce37a893286f7 0x2bda2cdc69706a9 0x125c60d45a59726 0x8f40a28d3d13da) (w 0x5b40b882bd0596 0x2fdc08484d50c62 0x14ec143823112ba 0x16ae14385f30462)) (q (w 0xb94094824106f5 0x1aac0f5810902da 0xdee69c82e582e6 0x2e2c6568607906e) (w 0x17c41738d4312ba 0x17cc14382310b56 0xb3c2174231850e 0xa1c2fb823085cf))) (q (q (w 0xcdc16782128463 0x8c418983390eb2 0x7fc0c983808427 0x174418080590bf6) (w 0xc4c109827b1a36 0x34246dc42138462 0xe04189832d00e2 0x8c41898213065a)) (q (w 0xce43ac8d2280e3 0x8c403885fd0626 0x7c45b48db88427 0x346c2b4828d0476) (w 0x17dc10985fd04f6 0x1c6118831300e2 0x1c46a1853b0379 0x15f4406863483e3)))) (q (q (q (w 0x84e19486a119fa 0x1c46a184d50379 0xb3c53d80268477 0x1c46a181bd0476) (w 0x33b20f8c23103e2 0x127c2ef423b863e 0x231a143c8071a0a 0xc0647c88a7093e)) (q (w 0xcea0e4c1c910e9 0x26ac6d3442f8496 0x369a29dc2e71a12 0x13842d5c9ab1976) (w 0x7c42fe85690a76 0x181a0f8c0710462 0x17c44ae8d0908c2 0x1c41188d43037a))) (q (q (w 0x1c60f885f703e2 0xcdc69182cf0701 0x7c668483130672 0x33bc483837b1719) (w 0x342408485a502da 0x8c42fc8d43037a 0x189a1bdc07106ca 0xdea29dc52b064a)) (q (w 0x8c403885f903e2 0x113c2ce8cbc86f7 0x1a92013c109004e 0xc942ab83390c2a) (w 0x9c1bd459d8a56 0x17e40f88d43037a 0x1c4300823100e2 0x11da013c0710be6))))) (q (q (q (q (w 0x18e0c78063027a 0x1c618183190275 0x1c603881f30275 0x4ee0918a2d023d) (w 0x1c9209ec4970b51 0xd7444a41bd9ae2 0x5fc0c0862883e7 0x3b621c80ec82ff)) (q (w 0x2db424081f311d1 0x32c066863c83e7 0xdee00289448463 0x16961a485e11735) (w 0x18f22d4c1471369 0x355a2e8c27d089e 0xeec27b46078972 0xe5e1cb842a8777))) (q (q (w 0x30421ddc3bb1619 0x189e25c8a9307c2 0x18a606e82bd1a59 0x10642078b911325) (w 0x10660838bd8881f 0x1a44549844b16f5 0x155a32ac4b11332 0x4043d5465d9362)) (q (w 0x1a5e41889028d23 0x307234cc9b10aa9 0x23641aa46ab820e 0x1d660838a488d8f) (w 0x23ea0a7c14f0241 0x94249476d8d5a 0x1ab447c478b8052 0x36b40ba8b008f43)))) (q (q (q (w 0x203c44487bb0fba 0x1ea60b98b048f4b 0x1fac20681750dd5 0x1eae40788c50f92) (w 0x1eac3d48dd71a89 0x1e9640781730f4a 0x1ea64078d0b1601 0x314a3d5cdc71b4d)) (q (w 0x257c4d84821820e 0x299c4c18c569063 0x24ea431cb2f0866 0xcec64a86ad05ca) (w 0x23544718d5711c2 0x20c43bb8611033a 0x17dc6a186910ab2 0xb962f8880f05c6))) (q (q (w 0x21ee1a4834b0a61 0x642e48bb709cd 0x1d2438383ab03d6 0x23a383c80f0ee2) (w 0x293c2a647718f16 0x2216407840d00ee 0xb8c0b98863160d 0x4c43b84863901e)) (q (w 0x1dc607b816d02e2 0x1e9464a82411479 0x350c652802712c6 0x1e96407856905c6) (w 0xeac35781751109 0x366c69c85df001e 0x34fc003800b1a6e 0x1dc43d28ce71a96)))))) (q (q (q (q (q (w 0x17dc6a18b8b0d22 0x203c2f885f305c6 0x54c4a581de8ee3 0x1dc412e83390c32) (w 0x14c41a883df07ce 0x15a45ac8aef0866 0x2e2c2f985f10bda 0x54e172887b0a02)) (q (w 0x226467582c10fa1 0x76c41142c1901e 0x9745d28a3d0162 0xf9c3a789590582) (w 0xeac29884e707be 0x2d6447a8aef0866 0x17cc2f88d430ad2 0x226445e85f71716))) (q (q (w 0xb8c2808153119a 0x54e40782e510f6 0x203c0d586f1045d 0x303c60f87b485cb) (w 0x203c05d828a8de3 0x2e2c67385de8e9f 0x31c59847719a96 0x2fc40ef47a5800a)) (q (w 0xf941ef825d0c32 0x1e9449d488587ce 0x11d431b8ba90cfe 0x108c36347a588d2) (w 0x166e4f8859a9147 0x122c2198b0511dd 0x1564451842b071e 0x14940b987a11576)))) (q (q (q (w 0x228e0a985011126 0xbac3f680dd1691 0x10cc431876b091e 0x26e446388f910ae) (w 0x2cbc3a583ab160a 0x203c34881730f42 0x203c3d0802711de 0x54c28088a31126)) (q (w 0x245a431c153116e 0x1fb432382c70952 0x139c09580f70592 0x122c03a843309d2) (w 0xdf449c838f0f96 0x239c42b86c7083e 0x2364449881911ae 0x1cc4597874b080a))) (q (q (w 0x1d64078173124e 0x12a60ce85791929 0x1d2323c44f0501 0x149429485590bf2) (w 0x1e8401388630a02 0x54c47c880f02a6 0x35c436b854680eb 0x203c463881b1216)) (q (w 0x22fe6b88abc9147 0x5b401280f71145 0x4a4493875b02de 0x1d2c5ac843309d2) (w 0x203c0b987a1165e 0x21ec2808b59089e 0x54c43180750bf2 0x1d40a988b680eb))))) (q (q (q (q (w 0x355c650867a80eb 0x1ce2431c5250a52 0x160c6e648a380fa 0x31c3d8458396ba) (w 0x24d610881fc8f63 0x19ea4a2cd57154d 0x25ce23a8aef0b22 0xdb4690862b0375)) (q (w 0x166c43181bb8b5a 0x355c300897306aa 0xba640782e886db 0xb7430283831b4d) (w 0x263e09886fa9307 0x260c2fe8ce1031e 0x1e6434983070672 0xb7c08380db05d2))) (q (q (w 0x348449c863f05ba 0x149467389b10b06 0x140455d855906da 0x1d43488d5702a6) (w 0x258c2c8863486db 0x23ba4cbcba90cf6 0x1c1e34987990e0e 0x11dc09880431035)) (q (w 0x1c1c183833705be 0x14c41f389970c7e 0x17e44b98d431126 0x1a4417185010c02) (w 0x174a021c80f19ce 0xce416e898314ea 0x1e643498307066e 0x18ac3fb83e505d2)))) (q (q (q (w 0x1e945ac863f0a62 0x21ec6738043128a 0x54c171850106da 0x1562021c0751aae) (w 0x26c4431859b0376 0x191a0ddc5250a52 0x19fc319863505b2 0x355c2c142e99752)) (q (w 0xb745548c9286db 0x18046ab81ba8b07 0x10c35788c700ea 0x263c40d41bb82a6) (w 0x36c19081070672 0xb7c2458da7089e 0x34841c7893905ba 0x11d432989b10ab2))) (q (q (w 0x1abc46381bb06da 0x1d40a98d570086 0x23ea021c153116e 0x2402021c04302a6) (w 0x9c14040758eda 0x2384254844f0d5a 0x29bc407819d13e2 0x54e02182e30972)) (q (w 0x2cbc094874b1371 0x203c26d80f702da 0xdb63b888c68377 0x6ea254c24b1925) (w 0x2314444817306da 0x27720ddc46f0a02 0x21ec45781bb06da 0x2cbc2d38c068377))))))) (q (q (q (q (w 0x301a2d3c80f1006 0x26e427487390866 0x203c2d38c09101e 0x1efc20685468b4f) (w 0x2024493807f0eb6 0x4c409785a7110e 0x253407b816d0252 0x140426d85a7901e)) (q (w 0x11bc43d849702e6 0x10c0a981bb0d5e 0x352c5c58d3e8c57 0x300469f464799ce) (w 0x5d43dd8dc70e0f 0x339c3ee86470f52 0xb9403b800e8c8f 0x34e400381eb09b2))) (q (q (w 0x2c6a1874f174e 0x352c2fb8b8b001a 0xb8c0b985f3110a 0x2c5a3a7c80f06a2) (w 0x151c36b8a691b8e 0x1db640789270eb6 0x140467386470e9e 0x1abc1f383df02e6)) (q (w 0x11bc298887b092e 0x54c31584c10376 0x304c0b641bb8086 0x203c4a680f714d6) (w 0x17c4597874b116e 0x5cc26d8ca5101e 0x6ec2fc836d0c57 0x10c237815310f6)))) (w 0x36d8a02 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117660227911766),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,95663820357678),(10,132506252443793),(11,13892796561),(12,11585037196439035723823),(14,130868802688602808906743815),(17,7674741834561635860620),(19,136351723815006),(24,693282995252667918627511648273),(30,53198934853679317580349574),(31,76473745663680668939780273),(32,16980582641),(33,623995230197816031331596484667),(34,139104060121269),(37,129660024460957366941220875),(46,1094495120404078731),(49,66195625410415712990806150),(56,76472970648196653763477643),(58,1135043461646393468),(80,114910240563337),(90,27717009470),(91,117659623858262),(93,9297983242256677322799),(94,8929066404872709161106),(106,12147908752),(118,111829881547431942942285874),(120,103366643761291),(124,102816686645402),(126,129205234262155),(129,1022435325195247754),(155,963873134997454934),(156,103367400792108542938767439),(157,55616786497414924738887814),(158,118211593576471),(165,1058466323049701515),(167,8154433743321553879176),(169,5111768926989545437754709089689659),(177,9187577560622870315190),(180,12550848575),(185,516155),(188,80273610948643),(190,2170465435547780508135207559380998),(191,203417369329699),(193,9298280513373228949681),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(207,194621209362531),(210,2089335797133173826439968242941962),(211,8929215044004330766538),(214,111829918476942290041921591),(216,499769),(219,75264524637584925044097192),(221,5111768929709628531887624732778555),(222,1116972981668593784),(223,55919534564749182701256838),(225,1819518574713471015),(226,307039356319764441765379637314),(227,842273747645841542),(228,9150593984536695742522),(232,833262149740863630),(233,1080992019110232231),(239,8597119583838369095820),(242,38689205287875036433350678),(246,13872496542762679066649),(248,9335169525961721340087),(249,6937183316948720518830955654995990),(250,8966176069101918019757),(251,6936818041062713122950),(254,102266259734699),(255,1053937981860438154),(256,8633913997743332073614),(259,28455206974),(265,76473561196237180246589608),(271,38689574254271261716135983),(275,4722645732437975711782),(280,133605830647955),(281,1253523),(282,8633923006042299809964),(285,139100503318704),(286,14429921343),(291,136905574064281),(298,8892357563211104788625),(301,15369650290),(311,11289920813158069854226),(313,824229107063308335),(315,1094478076094881946),(316,8486466127797655748697),(320,837769598330101906),(321,1089973376620331187),(322,1089971177462849682),(323,74961665921321318558793817),(325,1085468127053725742),(326,1139544311555596466),(327,136901480038566),(328,9335174031210213507256),(335,990908476590063756),(338,12322848430735546228806),(344,11745280145),(345,626467180012936801543408418966),(349,1080962878495121576),(352,827020116169976890161529176111),(354,1089998668676251814),(356,2028466290842674116885172300431366),(370,38689426536200734379425806),(371,1089973376687399081),(372,75264635376617605148893370),(374,1414163272303001642),(375,1414163272303001626),(376,1414163272302936090),(377,1414162721943142426),(380,626468692609219500911581560987),(381,827016490278240968495615000590),(382,6936818046562083356826),(384,1117024664017354841),(395,1089970077414260850),(403,16443211957),(404,139104597401773),(405,1053945129424298158),(406,132503769112745),(414,8929282601297611768013),(417,136129065503738978077645951747797083570182),(419,14794739153262386675778),(429,16711606448),(434,1089998115900416169),(435,76473745663678469782593736),(436,8966104026902922125513),(437,8412728727388374507655),(438,5111768925780508924159885537181755),(439,972895730502123655),(440,9335169517164353216686),(442,977398780709625990),(443,4908912642396202648349303235002568),(445,8929206034601757237383),(448,1139544308938367144),(449,1433773),(450,57491443542417847953778846112267059206),(454,101167351947411),(456,557138306461838821665126088838),(457,8597218685024632193230),(459,623997044361407779714067169424),(465,9150512881256066572303),(468,1085495067505197165),(473,12175256455500821782538),(474,118207567044679),(477,8634067138824709456011),(483,599233709255209296722970951818),(490,1630361895557636173),(500,1026919682966675591),(508,122408351372412926619615298),(509,1013428677844287695),(519,76473524262212790373720271),(520,8412526043962652614802),(521,1026937277300465809),(524,14429593735),(527,1026944424327389329),(531,579413066993516285054074077322),(534,7896044216647773003834),(535,12349464745),(543,15680196381248863199246),(544,14698537105),(545,9335151511563211866289),(548,1094498968963555482),(550,9298280542512569057464),(558,5132066196407472442726687203328169),(560,16980517037),(571,6936786504320315179148),(572,1135041812513890484),(584,74055672591451736891768982),(594,6863008549519725232191),(596,16711540905),(611,1532087),(617,8929151952371149299727),(618,14429913271),(620,819754099772031030),(623,109411771653779054783848495),(624,1139544311555612853),(626,12349464749),(636,1116996623987441784),(644,1121521666642116812),(646,37783396502000237560561704),(647,6937420966373282454330931436748870),(652,1139536064883155144),(653,986405426718515340),(654,8929066404873044705419),(655,1026941125121343642),(665,4612208489316584243260),(666,100949106403997718168330257),(667,12987052816778924777545),(668,34760233285634986286137366),(669,1139547061408768180),(670,316947410622438421332469669935),(672,12618009843415447429145),(674,9298280542513306984628),(676,101251116484464441448595488),(688,194620672491619),(689,194621209395299),(690,16242262243),(692,15705358563),(693,16242229475),(694,1859759),(695,128657693171867),(697,15975362285431414972430),(699,2089320948200596116642836349575182),(705,16711876777),(706,9335079445721964486801),(707,131953744773288),(708,316947410474810426097557692478),(709,8633913996085943459883),(710,108202698242195238399959087),(714,584378731273512068515273982090),(715,9187564020133684224177),(717,73450766910246507417059532),(718,16980459745),(721,846805999452776386206116528150),(722,9335151508814030446797),(723,38884340974378867564292649263016116286),(724,14698537099),(725,1139542659402465455),(728,1121523863249158325),(731,1121529913448792245),(732,1080992019110232232),(733,1117020816129196200),(734,1089990971021205705),(742,9335174031210683580598),(743,11745280135),(744,1094498968694874259),(747,8929061902373466046630),(749,1085492869623152852),(750,1639378441399271468),(751,1008905284121591904),(754,1026944424058912921),(756,117660227608662),(757,9335151511563211866284),(758,1135037413930541228),(759,1135039063399170220),(771,136904567431383),(772,1139547610225057999),(773,16175177916),(777,100065961099318),(778,130307833077937),(782,14765367444),(785,9187505493132019638479),(787,626470808303217832652583919825),(788,11437814574651831443511),(789,23021416400269983513338117198526751081005121765435),(791,9150598488137800417432),(792,14429937811),(801,9187577554025263235241),(802,9298276025712023183453),(805,297140974714950986839901093940),(806,70729097265498520244568235),(810,5132063719016052093979966962327752),(814,125359426765000),(815,851282596235378746),(816,623997044361407791257462669479),(817,1135043461982617780),(821,1693423836756484184),(825,479159448337125967234458777065634606596128),(839,16980582553),(840,133605160050835),(843,601708682971479263127449272524),(844,125359426830536),(852,12215238719),(853,14497276039),(857,14351864145614343323654),(858,14020088509750865256508),(859,14315123789751604543522),(860,14942159955973048975366),(861,15089733908562725388294),(862,108202661326189092844003375),(863,3449143),(864,13245041498890371907606),(865,2810167),(866,3547451),(867,131955624083656),(868,17448186498066363853450889720930557986),(869,14647165183078376472610),(870,3350797),(873,3318037),(874,16711360561),(875,1080977169931051089),(876,62266321312731439733334087),(878,3514649),(880,2072752),(881,3187043),(882,2596448045819348736855267885908000),(883,995414277253963912),(884,11745312907),(885,38689205319407381120532512),(888,1085467577029148688),(890,3547439),(891,950361788171845811),(892,3186995),(893,97318390153364),(895,1008886590611701856),(898,3547447),(899,927840490560299086),(900,264937908971150434294726705166),(903,1139544311153205436),(904,8117486230121823240336),(905,68009751991583457846370444),(906,2028448957264014187361744988487686),(907,100948885029553636389298190),(908,14942313105852063088706),(909,80273610948709),(910,1035908187906162790),(911,15052993570294320398402),(912,2072625),(913,1089951383434608754),(914,1116972981198831736),(915,12212194965348715659298),(916,3383631),(918,2744631),(919,184176788357182),(920,3514703),(922,3187027),(923,139100771729578),(924,1053922586415644778),(925,129207382007947),(926,132506252140697),(928,3449175),(930,3514711),(932,3383643),(933,3416411),(934,3039579),(935,343046002966314913896779374922704932692027),(936,3514715),(937,16711647415),(938,136355885244595),(940,14430101639),(941,3514721),(942,136355885326525),(943,118207634554904),(946,3449191),(947,11585073225236054728730),(949,118761685926041),(950,22747295603535161295361717769418450610855585972286),(951,1139513520330776700),(952,136905372729440),(953,2973999),(954,3481963),(955,1974499),(957,1026919682631098536),(958,4612122917624927993888),(959,38689094629935189986885658),(960,2353044269853599608671035514503206),(961,3449203),(963,1532054),(964,11745304711),(965,118761685377159),(966,1013428677374484683),(968,13651153631026661179442),(969,76473745663672971553325268),(970,14698094739),(971,12802463769505168965646),(973,37783396492988639789695036),(974,38690238436163497690366014),(975,12550873269),(976,136355549028477),(977,1794190),(979,230906032537662),(981,1121528260691591313),(982,1085492869623152855),(984,102266997989527),(985,13624262795),(990,1094495120403906699),(1002,684627416971264024),(1007,810742502202146832),(1018,851282596369686674),(1021,16980541681),(1023,133055739748507),(1024,9003105606939157643476),(1025,927821796849270862),(1026,38689426680315922522431502),(1027,963869287847886934),(1028,981864992377716826),(1029,1008886590141939808),(1030,1026919683100868776),(1031,95),(1033,8486331036855090684078),(1035,7896026202252887867535),(1037,131951194357894),(1039,1532051),(1040,118209513709706),(1041,1135006073687965820),(1045,9335169523209788121261),(1046,1099011915513651410),(1047,4722789854223926640666),(1048,1085492869623161048),(1049,9298140877039728304144),(1051,837768498281513018),(1052,9150404798711757217846),(1055,94018647244934),(1056,100065960738870),(1060,8892357587952868204697),(1085,1135030266232520905),(1086,11437499272096421175334),(1090,1121528813199138961),(1101,1121528813870317752),(1103,1121529364296949929),(1105,8633733831765856927850),(1109,1085492869623152793),(1110,9298280542510018601129),(1119,131953543463051),(1153,1094495120471548102),(1154,125359158403281),(1155,16979959953),(1156,2941231),(1157,1117024664016846937),(1158,9298280542513911234761),(1159,3449209),(1160,1026940026482163865),(1161,73148720008353628869181578),(1162,9150548933144977547322),(1163,38690090862203211029659704),(1164,136901815623856),(1165,38689205319405182097276960),(1166,3481959),(1167,316947410622438425180156444710),(1168,38690090808160015501213752),(1169,1026940026280878283),(1170,91277699689437103546294314),(1171,235304079048766),(1172,1204366),(1173,10268819591),(1174,134156728017106),(1175,842267148965462150),(1176,133605428519059),(1177,11142315338119512449038),(1178,103916332499115),(1179,1135043461982617785),(1180,118211527385238),(1181,837771247731761298),(1182,9335151508261589835914),(1183,139102986125452),(1184,13355924648406880313355),(1185,12684591162),(1186,9187577558973267247304),(1187,123709018415257),(1188,132506252411087),(1189,14429667481),(1190,14429659278),(1191,8117517736626174992524),(1192,13892968602),(1193,963850593868234838),(1194,128108205899977),(1195,282281160255261575416230772770),(1196,3481935),(1197,125909182128248),(1198,16174735529),(1199,132506252411081),(1200,1906744597028558015456429025345550),(1201,102266796662930),(1202,139102986076300),(1203,3416379),(1204,1134987379708313724),(1205,837749804301860922),(1206,837754752641056826),(1207,102264984354874),(1208,10402971706),(1210,1139536065151566031),(1211,1058448728715903115),(1212,1139536065151492249),(1213,1139536065151606984),(1214,138554573168849),(1215,16980345005),(1216,9150639005139001606187),(1218,3481903),(1219,15680011712221449338894),(1220,8264798949191549976654),(1221,51513710587401913503921931202173648918),(1222,8633918497494601515146),(1224,38689869402176441069002778),(1225,1026944424327389391),(1226,125903880405126),(1228,16980418780),(1229,9335065931624279081170),(1231,819735405792378934),(1234,12654745684133082873870),(1235,2810191),(1237,16979976365),(1238,8855283929428987838608),(1239,9150593984536427307062),(1240,125359426871496),(1241,3416445),(1242,13892796555),(1243,13893066891),(1244,12765628834750780792858),(1245,1080965077316993168),(1246,6899902018972895789110),(1247,14315123807345938333762),(1248,9298276039463032791218),(1249,16980418748),(1250,12550611091),(1251,1139547611231617208),(1252,16309330098),(1253,1116996073896181912),(1254,1085492869623087313),(1255,995412625906122888),(1256,14765482132),(1257,1139547611231699122),(1258,14698070163),(1259,102266795712559),(1260,1135030815182258254),(1261,1139547611231748312),(1263,1117015865105063990),(1264,136904298651801),(1265,221207),(1266,16174776493),(1267,990912328639307915),(1268,8486484121853924925523),(1269,783706608773414958),(1271,1117019166458519654),(1272,16309330130),(1273,1035923583082487942),(1274,136355549806721),(1275,136901815558313),(1276,16711983288),(1277,136905572950073),(1279,8634062630277010899082),(1280,120409074057386),(1281,8486484158686758821927),(1282,13208332681419566997542),(1283,1228947),(1284,1761427),(1285,188431),(1286,1135037413930401964),(1287,102816753819802),(1288,14698602643),(1289,15369437304),(1290,11474154062865580212238),(1291,8412692693639996014732),(1292,11812544665),(1293,2028404384168011861222355525255174),(1294,3416435),(1295,1121521663957368967),(1296,10067517579),(1297,1261591),(1298,91277847263391892178780174),(1300,14698340499),(1301,55617118538808251510825103),(1303,10335936647),(1304,139100771664026),(1306,1878064824006098994),(1308,120960977617083),(1309,599233709292125307270466224332),(1310,1482928),(1311,111829881506892948957519927),(1312,14429569159),(1313,128657558978707),(1314,93697432896561880404115471),(1315,13208332681418425950255),(1316,13892763783),(1317,6774904225824438227951665614864398),(1318,29922832695026112912244742),(1320,15772418144),(1321,1139543212648267957),(1322,9298212975316300472413),(1323,11142477469355365228586),(1324,133603012305034),(1326,134706416558269),(1327,8486511180284925698087),(1328,9003105606937009922230),(1329,139104060407989),(1330,122407096840672632358789126),(1331,3416427),(1332,12081045649),(1334,2072633),(1335,1026944424931434711),(1336,761188061149233288),(1337,1121521666105204940),(1338,1026919682966642856),(1339,1540283),(1340,16980336842),(1342,108203104088588605979025455),(1344,963229180482502800010052812884),(1345,113809252540462),(1346,13892788359),(1348,9335079424828491792552),(1349,1094495120404332698),(1350,8412728729038447386824),(1351,8412710711340798935190),(1352,1103507267595632840),(1353,1026944424662982860),(1354,255034388509275425107414999082),(1355,1121521666642092236),(1357,1026942225236984008),(1358,139104463233197),(1359,1026944424931451080),(1360,113643749955257344492765209),(1361,8855450582408893153424),(1362,100615448510550),(1365,1914089222441615402),(1367,1794198),(1368,1035928531287302278),(1369,995414279334830278),(1370,113809252499590),(1371,15101239507),(1372,9298280542513307254996),(1373,15101264077),(1374,131953543463056),(1375,515043508832489561450664263814),(1376,62871522002217068389302406),(1377,11179006162634902126614),(1379,2028404386284037923462673126735878),(1380,8929206035155875692742),(1381,1163403),(1382,1117016417008984216),(1383,120957890101388),(1384,10335953035),(1385,1094477526070509718),(1386,1026944424931369167),(1387,125359426830543),(1388,10403078286),(1389,102816753819818),(1390,995415378779332754),(1391,1026944424864284875),(1392,128651182932074),(1393,1507501),(1394,125359426855066),(1395,1139539913039519898),(1396,15101296841),(1397,133605831155925),(1398,8412683683694915035271),(1399,133605831188693),(1401,1121530462063894697),(1402,136905573990569),(1404,120410617782426),(1406,123709823754385),(1407,37783396492988639521259576),(1408,38689205319407381657403424),(1409,1532080),(1410,38689574245281106435366974),(1411,4612122917624525439038),(1412,1121520016703504534),(1413,139104597278893),(1414,8634067138824709456076),(1415,133605831123122),(1416,11142315338119512449051),(1417,1163291),(1418,1026944424662892697),(1420,12765709902292852490266),(1421,1139547610225058000),(1422,13892763793),(1423,1099011914909311159),(1424,601707776203323071159241900200),(1425,12654745688531666354198),(1426,10335993871),(1427,12987052816778052313120),(1428,12349415569),(1429,1035925232752582790),(1430,2072760),(1431,228707009282110),(1433,9335151511563212128465),(1434,221199),(1435,1532088),(1436,123709823844433),(1437,109420847483397314911485994),(1438,4722789854223926706202),(1439,4722789853673566847002),(1440,16980386008),(1441,1441849),(1442,466993),(1443,38689094494807957900247062),(1445,316949223531480426020239458329),(1446,1139536065151566024),(1447,118761685926023),(1448,16174776489),(1450,12617998506),(1452,8486475169637500305608),(1453,1121523865061089449),(1455,14698274955),(1459,2515308503280075497729613917339700),(1461,1121529913046130869),(1462,12618090910408166268950),(1463,1121523865061335251),(1464,12550750362),(1465,1026938926232289433),(1466,1139547611231781084),(1468,1532046),(1470,139100771778736),(1471,99516138291340),(1472,9298276039463033012434),(1473,1094478076094898330),(1474,12322906976431257542726),(1475,125357010518155),(1476,16980476124),(1477,1974445),(1479,12013715603),(1480,76473524289237686672859340),(1483,12550815898),(1484,1532082),(1486,75264561522086766345658570),(1487,1228939),(1488,1139544311153000629),(1489,139104060407995),(1490,16174743697),(1491,1035926881885814886),(1493,1094498417932353582),(1495,9335151511563212128460),(1496,16617114724944771795730637837180223498),(1497,14765162635),(1498,119861331779735),(1500,282281160218219458583758716934),(1501,15101173905),(1502,1053937981860438159),(1503,9335133465825064108176),(1504,113261912113215),(1506,139103322202320),(1507,12322888959833724805134),(1508,1139547609419415733),(1509,14698029195),(1510,981904030141407378),(1511,1035947225669755031),(1512,123708816982164),(1513,1121521666105114777),(1514,11342651537),(1515,499761),(1517,76473745668182069678473425),(1519,139103456174248),(1520,16980386000),(1521,1139544312226742453),(1522,9335174025712857014461),(1523,16980025497),(1524,16617195862012337906097615151594356742),(1525,2028466291749552967052931537059858),(1526,1630433370859986986),(1527,123709823869141),(1528,16711549081),(1529,76171514204269013838307544),(1530,8892321555856643178700),(1531,16174768301),(1532,1482905),(1533,9187577558973266985127),(1535,1139540463399272636),(1536,1417361),(1539,118211594018951),(1541,1094478076094660755),(1542,1507509),(1543,103916064014390),(1546,139103523545288),(1547,10066550799),(1548,134156727500975),(1551,16174776465),(1552,16980517009),(1553,851283146125410358),(1554,14429659163),(1556,103366643761299),(1557,8117486211428514922634),(1558,16980050096),(1559,16711647385),(1560,136904768684185),(1562,8929070911221921120426),(1563,1090000867967975594),(1564,6774834895136207209545971211386927),(1565,963870386017198219),(1566,38689906390261073732845630),(1567,101716369547318),(1568,599231896087867832412541731028),(1569,139103993299117),(1570,1139547057851531384),(1571,1121523315305275561),(1572,136904768684201),(1573,1139547611231781052),(1574,15975159617400802197518),(1575,120410952851598),(1576,8265109701964690702432),(1577,98416425255046),(1578,13624287371),(1579,8966135548799832473746),(1581,8486470663288824971398),(1582,1094498968963571890),(1583,1094498968963571893),(1584,73450582456316567458594962),(1585,1135044011537260713),(1586,981902926401323098),(1588,5132051341429158627525811758235798),(1589,11179573619486485790742),(1590,11585118260682304167978),(1592,9187505493132221030607),(1593,1035947225669755014),(1594,1695883),(1595,9335174031210079281335),(1596,12483682362),(1599,9298248963432396005392),(1600,8486321992267675230262),(1601,8486321976872633163830),(1602,6715263404610951700495),(1603,12550865077),(1604,2028466291749516073564784185065478),(1605,6789199049178161004692),(1606,12282306705),(1607,120406858768467),(1608,12550840490),(1609,16711549097),(1610,9298276039463032750258),(1611,1896078671618916402),(1612,8892357587952868196564),(1614,13355929156955920621615),(1615,1139544862251368629),(1618,138555109933185),(1620,9150548930945954291766),(1622,1499317),(1623,1499283),(1624,828762946549137542),(1626,1117015867252736089),(1627,84122774093878),(1629,12282355881),(1631,134704335896755),(1632,1080981022584717456),(1633,9298212923638247186507),(1634,7896134288640320413774),(1635,1103483076057931942),(1636,76171477310752275358351477),(1637,8634085150470546735193),(1638,8929233021562488823895),(1639,139100570378413),(1641,132506252288153),(1642,1121524962492252266),(1643,8560298174177856389209),(1644,1085467577835462710),(1645,819754100107386934),(1646,8412728728488557338831),(1647,1026944424528707788),(1648,564568667813847565138505597096),(1649,8412728729038447386839),(1650,10268844167),(1651,2039989),(1652,73450656238788712510881960),(1653,9298086833846011830353),(1655,118209782104209),(1656,12282183833),(1657,1433739),(1658,101167351849095),(1659,9150620988537844391975),(1661,1139542661885493416),(1662,124806650757288),(1663,117660429123670),(1665,123709555024025),(1666,1116991675178483832),(1667,136904768422069),(1668,16980041909),(1669,138554572284001),(1670,13355924648408021327914),(1671,12617965749),(1673,1026919682631073959),(1674,6862873421734660751393),(1675,1099011914909573335),(1676,1094495120471548039),(1677,1094478076094898346),(1678,119310837670039),(1679,103367622207080622914215958),(1680,136903225057464),(1682,15906685155),(1683,247607957310063223079140941863),(1684,747786514375139103323181146126),(1685,1121530463204958380),(1686,11437499272096421175318),(1687,1121521114201645228),(1688,1080992565912002603),(1689,100065759191064),(1690,136904298914000),(1691,810742502202212376),(1692,1053941280395296874),(1695,927840490828922958),(1696,8486430115490425069607),(1697,102266259095598),(1699,1139547611231748280),(1700,297137347420983308888509530152),(1701,16712081577),(1702,13651108582381641228307),(1703,8966144560948835467414),(1704,1094495120404390089),(1705,93694038682141518159069203),(1707,16711983320),(1708,8634112112688173015079),(1709,11437526291494759424041),(1710,12617900177),(1711,1099011913835569335),(1712,9150688561780017922200),(1713,12617883793),(1715,123315045737123898500644930),(1716,123617129618052973334986786),(1717,13893066897),(1718,846761402274291851),(1719,11745312913),(1720,1187979),(1721,187),(1722,1121530463808970936),(1723,1080963428250927248),(1724,123709555335313),(1725,1026944424595824785),(1726,125359426830481),(1727,125359426314385),(1728,8966135553199758000274),(1729,1053939631262097546),(1731,136905506881717),(1732,12550774929),(1733,1026944424595849361),(1734,8412728726838752960665),(1735,990912328639266955),(1736,8855504605810728960144),(1737,1085491220020134033),(1738,136904298954965),(1739,1121528813669064924),(1741,981883686357368922),(1743,1026944424863801489),(1744,1139547611231649980),(1745,139104597319868),(1746,9150593984536830713945),(1747,131953476337832),(1748,1080990360245231687),(1749,16711647413),(1751,9150422813660022513722),(1752,58491062362195244701993486051009331232),(1753,896375582583995310105178890287),(1758,16980041897),(1759,8929151952371149709393),(1761,28992077886),(1762,20871905342),(1763,16711491729),(1764,9187564041576979726537),(1765,1121521666642125007),(1766,136904500322512),(1767,9298122867041077305433),(1770,7140022271286031101436025530712096),(1772,76170370100764090078830625),(1774,9298212957725321977899),(1775,8929075414271926919334),(1776,6789212565475876470904),(1777,136905640829109),(1778,626472924476817994559859818664),(1780,1094503914618151085),(1781,5111783787408652625982233968566452),(1782,1080981568514433113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404417 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x339c6e38c01174d 0x339c2f8876c8c8f 0x130424b81730edb 0x18ac1b683e70d5e) (w 0x21ec29883df0bf2 0x1404021846f02a6 0xb6c21741538376 0x238c53780428377)) (q (w 0x5cc2d3436d82a6 0x169c2f888fa8b4f 0x125c28084db194a 0xdb40a988cd10f6) (w 0x23ea26dc04308de 0x169e44c8ce70e9e 0x350c0ba85490581 0x22142fb8ceb0fa2))) (q (q (w 0xb8c28085a71a16 0x226445e88f50756 0x13043f98497101e 0x14043b688cc8583) (w 0x238c482849702e6 0x17c4685454987ce 0x130416088cd0a92 0x21ec466853109b6)) (q (w 0x10c237815306da 0x54e21185588087 0x123c62b80c70c79 0xdb6085836e8583) (w 0xdbe29385230d8d 0x182a26dc59b0ad1 0x1fec0214549864a 0xc9422183388b37)))) (q (q (q (w 0x225a2cdc0430b36 0x34122d3c8890d62 0xb02305c5df0d62 0xe540a744db89b6) (w 0x272c07b8b7302da 0x23120a7cc150a5e 0x350c0f589810d62 0x22ba315c80f05c6)) (q (w 0x53a3a7c8bb0d62 0x15fc02186570eba 0x94c30c476d8b36 0xcb40848c688f4b) (w 0x1db401389f50bee 0x166c2bf875d0a56 0x84a2cdc80f0086 0x1db60ce81970afe))) (q (q (w 0x1a440a788bf0311 0xb8c5a782c1064a 0x17f4192876d0be2 0xa32160c59b0086) (w 0x53c4b180450b96 0x113c192876d165a 0xb8c021859b0582 0x17c429589f4851b)) (q (w 0x10c2cd828d004e 0x2acc1aa428d901e 0x15a41f285ad0b26 0x33f45ef83291896) (w 0x19ec57a82e905b2 0xa3432789c71aae 0x25ea146c04305c6 0x2d1c42642c1896e))))) (q (q (q (q (w 0x18dc06e810904c2 0x245c219863f151e 0x23040b98501160a 0xba640788c51112) (w 0x9c17482c71099 0x272a174c80f1196 0xc945968549008a 0x164e2f387a48a93)) (q (w 0x15a419684e10bbd 0xc9429585f30a92 0xd54482839d0b26 0x14ac29788c11222) (w 0x1386021828d08de 0x1f8a1b7c4b706dd 0x305429784bf05d2 0x13841b789f51182))) (q (q (w 0xba6021828d092e 0xba452885f106dd 0x1522174c043051a 0x14fc1b7c5f706e2) (w 0x14bc488804305d2 0xa3402183251386 0x272c32b844286e3 0x27d401383250672)) (q (w 0xc944e1891106e2 0x14fc021828d0a5e 0x18d21b8c80f05d2 0x195c02282930b96) (w 0x1161928b2d1396 0x203c29f89f5004e 0xc942f8876d1222 0x10c17483710a5e)))) (q (q (q (w 0xdbc45b42e9851a 0x22c4160852f1222 0xba61748043051a 0x270a1b7c6430ad1) (w 0x10c60a8371864a 0x10e14682e9097a 0x1ed203ac7a100e9 0x2b4a146c7c70356)) (q (w 0x24ba174c1b90216 0x138668d8b8300b2 0x275a2cdc1331295 0x10cc582823d09aa) (w 0x17cc2b48aef1702 0x21dc6a188750d5a 0x10c280886110de 0x13566b9880f0bee))) (q (q (w 0x179e25c89cd0ab1 0x22144eb872f1871 0x219c29886af0176 0x21dc6a183ab0bce) (w 0x203c435886110de 0x222435788988177 0x2bbc6b980ba8a63 0x10c2fb85f30ad2)) (q (w 0x93c19c40bb89aa 0x2ec6b9886489ab 0x6d415a40bb8086 0x13822f3c27b1a5e) (w 0x35cc438467b85d2 0x9a05dc0430176 0x17c44384691901e 0x2d6205dc0bb0086)))))) (q (q (q (q (q (w 0x2ea397c46908de 0x6ac42b40bb9ae6 0x342c463476d91ce 0x1e9623a89448f43) (w 0x21c23d4c52b0175 0x10cc26d89110a92 0x1ac4437886b160a 0x8f459644db90ea)) (q (w 0x1404297852d09b6 0x218443287a910ce 0x21c226dc0bb0086 0x2ec26d85498082) (w 0x12fc0a744db8086 0x3054596804505ae 0x10c43584db064a 0xb6410940458176))) (q (q (w 0x30541928af30522 0x21ac26d80450c9e 0x1dfa022c0bb0086 0x35cc022414f901e) (w 0xfe0ea803e808b 0x20fa109ccfd1bc9 0xb045c18d1b06da 0x2c7c2bf875d12f6)) (q (w 0x1e5c27342918ba2 0x346a1b6c80f0756 0x7d202ccb8300b2 0x14ac43341f58632) (w 0x203c43a80270d62 0x136e02280bb0086 0x15a42cc81030921 0xe02081c2910582)))) (q (q (q (w 0x24f408189f5065a 0x16413d8737004e 0x136c18989c3008a 0xaca013c80f0176) (w 0x19ec2708d090216 0x1cdc0138de903f2 0x2ec26d827b0626 0x179c67e4027808a)) (q (w 0x62402c83150632 0x357c2278c7705d2 0x2ed415b40598c9e 0x15a40fa8d2f138e) (w 0x31dc13d8d5f00b2 0x11401385490c9e 0xdda013c0430176 0x10e0138b590e5e))) (q (q (w 0x11f2022c80f0dc9 0x203c2a74059901e 0x40e407854a8177 0x13a2085c80f09d5) (w 0x203c27341f5901e 0xa46407854c83f3 0x1202159c80f0a8d 0x203c24142e9901e)) (q (w 0xc66407847e862b 0xfca196c80f09d9 0x203c1fa4377901e 0xfc640783f08703) (w 0x2c021f9c80f07ed 0x203c57f43f5901e 0x11f64078b4687ef 0x245a23fc80f1695))))) (q (q (q (q (w 0x203c3d34481901e 0x12464078b2e8907 0x2cfa26dc80f124d 0x203c28744e1901e) (w 0xa9640782a489cf 0xbea009c80f0025 0x203c48d42fb901e 0x13ae407891e89d3)) (q (w 0x168a276c80f1879 0x203c375450f901e 0x15264078a4a8a8f 0x1e722a5c80f12c1) (w 0x203c6a1454d901e 0x1666407879a8a9f 0x87a2d1c80f1679 0x203c402421f901e))) (q (q (w 0x15de40785768ba3 0x36c22f3c80f105d 0x203c6ea467b901e 0x1bae40789908dcb) (w 0x1c5a139c80f04e5 0x203c3394717901e 0xa2e407828a8ce7 0x7ca3bfc80f1241)) (q (w 0x10447f41f3901e 0x26c23cbc6af11ee 0x10a3cdc55711ba 0x339c18b4043953e) (w 0x31223cecd4b1716 0x11342aa47a78b66 0xba23d4c2df099a 0x1cb41c047bf8e8a)))) (q (q (q (w 0x1dc1ae80e70552 0x22843f3888d10a2 0x10944e687c511a2 0xaf42ab86a7080a) (w 0x12e42fa8261099a 0x1a9c59183188e5b 0x378418782808fef 0x16cc3078335052a)) (q (w 0x183e332872d0cfa 0x183c16989f90bb5 0x33c2f985f71756 0x132449687770c6a) (w 0x1cb613a8de08c1f 0x39c0d589a505d1 0x15fc2ed47fb8d4e 0x355c64c460f8c1e))) (q (q (w 0x20043298b20900b 0x36543078804901f 0x17b430c460f8f3a 0x203a402c19303aa) (w 0x2bbc28b80271716 0x355c3d385f50eee 0x2c82407c79d0c1e 0x15fc329867715c6)) (q (w 0x1e743bb8d4b1002 0x20be40784b90986 0x1fda41fc4c91519 0x10cc1308cd901ce) (w 0x18d430c82bd05a6 0x27e44f888a10fce 0x6742bf857b0afa 0x15444178777107e))))))) (q (q (q (q (q (q (w 0x203c24b84b9099a 0x1f12307c79d0c1e 0x90412e87fb00ee 0x151430c835d10a2) (w 0x234445087e7111a 0x1040ce857b0afa 0x12e42648551151a 0x1ea42f985f5092e)) (q (w 0x4c307861b0082 0x2a7a2a2c6a70bee 0x1042a28d57121a 0x2c322a2c60f0c36) (w 0x154c1a7860d16de 0x17c42fa8d571932 0x28ec1a88c408c1b 0x151430684c30972))) (q (q (w 0x183c30d85f50be2 0xb7416c8da68a8b 0xdee012837a8c1b 0x1c7a3d4c5150b79) (w 0x152a253c4a7095a 0x19fa256c3ab03d6 0x60a166c2cd198e 0xdd42cf47fb8626)) (q (w 0xa421bac5af188e 0x1c8a407c4070a0a 0x2884672816d025e 0x1fc03e8722905f) (w 0xacc05a8756907f 0x1a8a442c40510c7 0x146c22a48af853a 0x1ac424f88628a37)))) (q (q (q (w 0x174463188e89163 0x2cb41208215062e 0xb7c5f88ce7066e 0x22fe45888fd0f2e) (w 0x11542838d8f1171 0x2ecc19280d911fe 0x22a445f850102c2 0x3d407b86a910b2)) (q (w 0x5d441e8dbf0fde 0x214043804d00ae 0x2b2c09887cd00da 0x1c8a042c0091ae2) (w 0x23da077c0f301de 0x29c418b40f5983e 0x3d4190831d02a2 0x1c8c0b780f58042))) (q (q (w 0x1fbc0ba87cd107e 0xce245fc08501de 0x1a52466c15b0136 0x1e6444285a10752) (w 0x2d447b82c70efe 0x95c6e386af11fa 0xc74192831711fe 0xcbc46683070642)) (q (w 0x22e23bfc081107a 0xc9447f850709f6 0x33343bf850102be 0x314454885902de) (w 0x40406480bf01fe 0x1fbc0ba87cd117e 0x21629f808501de 0xc5a077c257062d))))) (q (q (q (q (w 0x5b23bfc2db05ae 0x141c4314885810a 0x49447f84970d5e 0x2e2c47b4125965a) (w 0x5cc6df81250efe 0x21cc45c808b003e 0x4cc09a882f0e46 0x22140b88053025e)) (q (w 0x20fc0b84125810a 0x1f34417c16d025e 0x21409287ef02ea 0x3034077833a810b) (w 0xcc40ad40ef9802 0x56405841258136 0x23dc212801510c7 0xce451e831703b6))) (q (q (w 0x59c41f80bf024a 0x1c8a077c0ef1802 0x3bc0b7892901ea 0x2144648d71105e) (w 0x3d6051816481df 0x179c3828d270555 0x39c0b9847f1b86 0x22162fb8012824b)) (q (w 0xcec42c82bd024a 0x23fc12c895d0d5a 0xc940948173062e 0x30ac4398307063a) (w 0x11cc5d989d10e22 0x1eb42ed88a9159a 0x2e2c44188db11ba 0x232447b879d11fa)))) (q (q (q (w 0x3be3f780ef010a 0x96419d85f11009 0x136c3a281f2824b 0x20f419785f30bea) (w 0x49418b8a3d049e 0x1ab4348885901ce 0x22a447f839d1172 0x29bc29589b10a2e)) (q (w 0x2e2c47e80ef0aa2 0x237424b88f70f3a 0x3be3f780851192 0x3bc2aa883111ed) (w 0x3be04288c911ba 0x4960b9816910e5 0x2144648cd30f35 0x3cc1c841f381de))) (q (q (w 0x131434c41238246 0x237466981f3139a 0x23dc07780851192 0x3be0a28976810b) (w 0x1b9c0ab80a50245 0x2962aa85591a06 0x29da091c3e1186d 0x6a456341578636)) (q (w 0xe460f584e083e7 0x1a66358879711f9 0x4e65e389a70271 0x15ba1bac1b506e9) (w 0x53a2b7c4030bf6 0x1b0c17447978872 0xcb621c832c8d87 0x2c23cdc2990d45)))))) (q (q (q (q (q (w 0xf123cec2150436 0x4a40fa43c587b2 0x9a443848bf8e96 0x6ac1348780919b) (w 0x81417847818d4e 0x9a43fb4205841a 0x24060a98b4c8fef 0x2d32488c5011371)) (q (w 0x514038491792be 0x21b42e8884280e3 0x10e418a491b9a52 0xc563a28314923f) (w 0x12420f8c75303e1 0xef427f4921946a 0xc343cf8336924f 0x95c581479f8bd2))) (q (q (w 0x17a46c4879f100e 0x1e7e55582068bd3 0x24a60998a2f16f1 0xcdc16780b7100d) (w 0x405bccad0672 0xb3c67a492d9252 0x2a940b8892d19fe 0x24b600189290002)) (q (w 0x2dc67f895d114d 0xb6453a8b54816f 0x75405b80011142 0x254a497c339066e) (w 0x449689c501e2 0x2dc45089cb14ea 0x24bc19c833703aa 0x5b406a810c81e3)))) (q (q (q (w 0xcdc07882d7026e 0x2dc000892d0bd2 0x2dc000c0010622 0x334c4d888aa816f) (w 0x4de283810281e3 0x16c22f4c09d142d 0xb642db45b18532 0x22ae3ba82068b6f)) (q (w 0x24b637a87051315 0x25ec265c4cb02a5 0x196c2f5492f9b3e 0x1cc426d45eb8332) (w 0x35d423c889a927b 0x1e7e1d5879e88f3 0x11a427880cd08a5 0x4fe09f8b9689e3))) (q (q (w 0x210a44dca9f0aa9 0x8ba4a9c17302d2 0x75453a49619a62 0x136a4b9c339066e) (w 0x5723dfc35d0f7e 0x224520497787c6 0x262e03687a29307 0x19042a6498f978e)) (q (w 0x10862108a9e8a9b 0x15be2ab856f02dd 0x17fc0b88559179e 0x2644243856e9323) (w 0x1d22b7c55902e2 0x155c46c852b1b9a 0xc4c56189609323 0x272c0d582c701ce))))) (q (q (q (q (w 0x239c40d8ab110ae 0xdac0438abd1076 0x20c30185ff0bf6 0xdae3f688f911b2) (w 0x264646384051321 0x172232ac4b70ca9 0x1a742f648ab9156 0x282c15545ed843a)) (q (w 0x267651182ac932f 0xcea4d0c30f1869 0x60e16987530306 0x23f24d1c39d0b71) (w 0x269635688f70c1e 0xcdc0ea829d062d 0x148435249a98672 0x27462908b88938b))) (q (q (w 0xc0c5968a0f12e5 0xce218dc1330636 0x26b6291841f135a 0x275e19b829312e5) (w 0xc620dbc89f036d 0x120c3a083f5191e 0x14265dd8508913f 0xd7448f49dd9362)) (q (w 0x48e1eb8122923f 0x6da0e3c105038d 0x17dc138827b08f2 0x231a0dbc041055e) (w 0x26dc0e344799bda 0x9c407c880c936f 0x3e60e38145055e 0x60c18981f70c09)))) (q (q (q (w 0x3e41ba8145036e 0x9ec2b281c70006 0xabc4db89f90212 0x7ec518818281f3) (w 0x3e60e3814501f2 0x231a0dbc46b08ad 0xfc2eb41c78dae 0x1ac443341f7839e)) (q (w 0x14c20fdc9810c56 0x362a13dc5a70082 0x264c6e642af9aae 0x14c6126833a86eb) (w 0x12842b2c0e705d1 0x23456c89508b4f 0xa8c3018bc0811b 0x18ac0b488268c57))) (q (q (w 0x18ae0b982a3065e 0x14c3a982f712d5 0xb4c1c6817319ea 0x1a4416982b702e2) (w 0x1fec4b642f78d4e 0xbdc08287530676 0x1a441698173071a 0x26d44b542f78d4e)) (q (w 0xc4c0c1438d90c2 0x3fc1c681838ea6 0x1a9c3488173020a 0x254c17b816d05ee) (w 0x121c63941058c56 0xe36301889285ef 0xb4c2ff8b2b0675 0x377a015c02b0d22)))))))) (q (q (q (q (q (q (q (w 0x95c12887530e5a 0xa3c16986650676 0x110a315c691090f 0x9cc463472d8c9e) (w 0x1a4c2808c708ff7 0x209c05a8798904f 0x21dc10f88f4904f 0x351c31f87fb104e)) (q (w 0x377c0ec85fb0cfa 0xcec4dd8583060e 0xa3c130862b0ea6 0x1a4416989f90056) (w 0x8546f0402b8026 0x199419d81cf0c57 0xadc15c8753052a 0xae015869105a6))) (q (q (w 0x26ea413c3250ea5 0x18aa4b6c33b039e 0x1d4c19d8c8d052a 0x572315c2d30cca) (w 0x37341f185a30252 0x132454b80db1362 0x377c2c1827d0986 0x1d4c4dd896d060e)) (q (w 0x278443082d313f2 0x4c139802b1112 0x9843488105071a 0xe34348835b1aee) (w 0x9f44b6828e84fb 0x9f61c6869105a6 0x323410a8cad1a7d 0xac13e87530676)))) (q (q (q (w 0x41434882d3071a 0xcec2ff88128057 0x9f644982d30a62 0x323468489071b4d) (w 0x94448c49b780ea 0x18ac13e49ed8646 0x25b213ec02b136e 0x18ae167827d0366)) (q (w 0x175c6a381d91859 0x18ae16781950c56 0x160c26183751125 0x65c015862b0f42) (w 0xdd46de807486eb 0x1b41b543758056 0x25ec160856f114e 0x25d44bf85510a2a))) (q (q (w 0x342446c8da712f2 0x414449807513ea 0x327a015c3750056 0xe740e9436b8cb6) (w 0x9d46c385b7051e 0x224c30189ba83a7 0x9f41ba802b05a6 0x9d635688228057)) (q (w 0x269447f427d9a0a 0xe76652869086eb 0x18ae3e086b10f9d 0x25742308d090c15) (w 0x17d401547c18082 0x11846848d3e92eb 0x26964ba802b12ba 0x1a444f8c6ad112d))))) (q (q (q (q (w 0x165c1298d3e93fb 0xb4c4ae87530676 0xac4d2889913fa 0x17e4409402b92ea) (w 0x8ec13882cb0656 0x369c41581f08477 0x26dc5df8313059e 0xc4c19b869100ea)) (q (w 0xe34015869100ea 0xa3c07c82b883e3 0x7c2138c2d301f3 0xaa0f8c02b0306) (w 0x9d427c42cb8306 0x9d613e8d0f061a 0x3424195c5f51a7d 0x1a444ae8bf704ea))) (q (q (w 0xae16581f10056 0x31020f8c49f0205 0x15545e284710c4e 0x95c16d833284eb) (w 0xe365e587388597 0x2e4227cc64f0c65 0xcbc4924627869e 0x4de35781369027)) (q (w 0x1692384c1730e11 0x279c1dd45a586a2 0x60e0c184868777 0x2ffa243cd5717e5) (w 0xee417c482b9386 0x116358804485f3 0x20121dcc34b0e5d 0x5cc256472f83ba)))) (q (q (q (w 0x18e0cc8062895b 0x17fc01682f71af1 0x106c041840302e2 0x167c68e8b5a85ef) (w 0x6d42ff82d50572 0x183403a41b58b5e 0xb9619782e485ab 0x195220dc6ad0a99)) (q (w 0xb5c003454d8972 0x2ef40b7459f85b6 0x50c1b981888cab 0x112c3de8d4f092a) (w 0x171c3b9822e86e7 0xe743e086908f7b 0xe744fa8690873b 0x176a3e0c517073b))) (q (q (w 0x2016348807517de 0x24961ce88e10f82 0x249435688e31009 0x20163e0839d0d22) (w 0x2fd2471c35d0fd1 0x26642ed841d08ce 0x1d5415a4925978a 0xb3c65d869f12da)) (q (w 0x33046d383e11336 0x2ba449289b70856 0x2f144bf85551a12 0x2014348802b07d6) (w 0x22f2167c7c1073a 0x1f3a3aac8bb0d5a 0x2e823e0c7d10d5a 0xc9413e47d1863e)))))) (q (q (q (q (q (w 0x307c0568a3d0436 0x26dc646842504ba 0x34243ef40ad873a 0xac14580770f82) (w 0x20164ae806d015a 0x11843e080771109 0x2b4353802b100a 0x16ac009480580da)) (q (w 0x1f2c03a80771a12 0xac35380ad100a 0x1c4a056c69100da 0x10944ae801502b2) (w 0xcec1688c1f073a 0x1ab443b42d184ba 0x270c54445ab90ea 0x1d2c48848058626))) (q (q (w 0x24cc20286ed0aae 0x1c8413e4885895a 0x2b40158691110a 0xe746568d9b0516) (w 0x2b65c5895d059e 0x11da167c27d0d21 0x23c1928721809a 0x5b4348802504fa)) (q (w 0x4a439e8caf02de 0x20dc2f88d39015a 0x88c168802b07d6 0x25741ce8cad0516) (w 0x201416740ad9716 0x25745c58cad015a 0xcdc0ea8cfa815b 0xe74192852b0672)))) (q (q (q (w 0x2b434880751a12 0x2b416981f6815b 0x351c1b241f7832a 0xa2e05682d30b5e) (w 0x284c6f08d130569 0xad605682d30cca 0xad40fbc28b03ed 0x2b4169833b1a12)) (q (w 0xb3e03b87ca8517 0x73c168ccad0569 0x2b4169833b15c6 0xcd46c88c4a86cb) (w 0xc8c66789ed0bae 0x9c416981990326 0x9c43d0828b015a 0xba2145c0ad06ca))) (q (q (w 0x1dc5e3835d134e 0x1f2c4c888a711ce 0x125c25c862d036a 0x32ec2c1867d0026) (w 0xa3c353802b03b2 0xcec29f82b901ba 0xa2c65685d70306 0x2b4169836504e2)) (q (w 0x6d457182b4836b 0x6d605682d3195a 0xcec3a9821505a1 0x2962145c0ad05a6) (w 0x26c405682d31766 0x36c26486651426 0x27842618195018e 0x73c15c88ad051e))))) (q (q (q (q (w 0xa2c2c182d30676 0xa2e0568827015a 0x1d4a168c35b0159 0x7dc68482b50646) (w 0x1c20fbc2d1015a 0x3e40e786651426 0x7dc05682d105a6 0x202c13989ea80e3)) (q (w 0x30a40da81b900e2 0xa2c11b823b14ea 0x3e40e786651426 0xc4c16880ad05a6) (w 0x13cc1e2407183ee 0x1c43028c3701fa 0x28c468d82191746 0x8dc11d8a75056a))) (q (q (w 0x7dc07c8313039e 0x284c01583eb05a2 0x1c605682d30cca 0x6d414587fb1075) (w 0x19f207ec5fd01f3 0xb9c14b82cd1346 0x180403882d31bd6 0x2b4138828f01f2)) (q (w 0xfa421389188373 0x19945098cf501fa 0x6e40e9827105a6 0x32c405680f90c02) (w 0xb4c14782b9018e 0x139415a40fd815a 0x6cc05682d303a6 0x6ce07c860101fa)))) (q (q (q (w 0x1c40d98de30cc1 0x2b430082d317f6 0x2fea038c0f901fa 0xadc15c8c5b197e) (w 0xb4c01583eb0212 0x3f60388003015a 0x227466b81730f7d 0x9cc0ec88671186)) (q (w 0x5b441d89bb01ba 0x4c419d86e919e2 0x6d405682d30056 0x131c07e80710516) (w 0x2b416985308057 0x60c05640fd8056 0x4246e389f28213 0xc056802b01fa))) (q (q (w 0x180407c402b80e2 0x165c3a9402b8056 0xb441298259056a 0x1f82015c02b015a) (w 0xa442508dcf0a0e 0x1202038c47b0176 0x330c45e40ad858e 0x3f6238866281f3)) (q (w 0x4266d0821d16e9 0x60e44385071131 0x224a0d9c35d00b1 0x2f4c61841b59b52) (w 0x214c07387e88373 0x1a020e7c1b30632 0x11bc3d241d3952e 0x194c5b5816283ef))))))) (q (q (q (q (q (q (w 0x8de328835482c7 0x8ee449857711cd 0x40c05d840b1acd 0x373421189dc84e3) (w 0x337c5498d7a84e7 0x185c2dc428b9776 0x864352428f8732 0xdda14bc52b042a)) (q (w 0x16b44bd42b58756 0xae63278af4856f 0x12b2166c1eb0bcd 0x22dc43888ef1322) (w 0xac19289ca85a3 0xb9e15c821285a7 0x22dc47780ed11cd 0x5a2076c8a711ee))) (q (q (w 0xa743cd435b8056 0xd8c0d7858e86cb 0xe765458026835f 0x321a1f4c61b1219) (w 0x1e4172442385b2 0x3a46a9442783d2 0xf2c1e985c288e3 0x355c14c82128797)) (q (w 0xae66d089c70572 0x111e22384b5091d 0x19fa256c52d0e1d 0x157c43644b594c2) (w 0x320442a44c790de 0x13ce24f84e889cb 0x1af22cbc1eb1025 0xb9424185c10eca)))) (q (q (q (w 0x16be1ae893d07e6 0xae22e0c44b180d 0xd8438a41098212 0x10f421b8d0d008e) (w 0x26e41f983cb06fe 0xeac15a8b050abe 0x1d44103877512b2 0xc3413b42b989b6)) (q (w 0x168c69385e684ef 0xdfe28388b086c3 0xf2e206817509d1 0x10de09a8a2f0f45) (w 0xf3c10687270765 0x1d1418c43b38aea 0x8841f28160879f 0x1abc570416180d2))) (q (q (w 0x132c44d42218d62 0x155c6c6855487cb 0x132e21c87f6887b 0x2c2c2b48be51a55) (w 0x149c3c985a50d46 0x169654b84c30c9e 0x175e08381010e49 0xdcc0a1814918c1)) (q (w 0x5d400746179a9e 0x18b608081070ebe 0xfc2330c25317e1 0x5921f8c7570e52) (w 0x3434449416581b6 0x224403b87c88cc7 0x1a60348ace8cfb 0x41c08081470311))))) (q (q (q (q (w 0x15e4225861715f2 0xc74190800c8c2f 0x1ba4044896a8d23 0xac354470f82de) (w 0x1c9e67388368e2b 0x31e2394cc0d106d 0xac0b4871502e6 0x35c4504872282d3)) (q (w 0xac092473d8832 0xa140a08b70824b 0xa4c60641418056 0xbd44eb41418282) (w 0x5065cc88dd0282 0x56a17acdab12e5 0x17c450647538536 0x16d612c85b50c32))) (q (q (w 0x1a8a3c9c1251b85 0x2e2c295879b9352 0x1a644648375064a 0x1e962668d0286eb) (w 0x36ca1bac37511ed 0x2b1c35c82050ec2 0x5bc09484e104ce 0x6a40d1806d00de)) (q (w 0x207411385970456 0xac42c88db1106 0x1e4c36286f503d6 0x1fde09282070eea) (w 0x2b1c0d48073045d 0xc1c10f82cd025a 0x90412282430672 0x49446d88830fee)))) (q (q (q (w 0x1bd40f5802b10b2 0x1cbc00a47f78f26 0x300447b8317084a 0xce451e833b064a) (w 0x1fee3fb87cd0b7e 0x343403c82051499 0x99c2ff88950f3e 0x1b41448b1309c2)) (q (w 0xc5c0d481a311d2 0x94411385970456 0x1f343fd824104ae 0x22e401588590fee) (w 0x1b1437a887303d6 0x49410387750f26 0x165e07888f689c3 0x216446e80e70fde))) (q (q (w 0x6c423e47938056 0x8ac1168d2706c2 0xaaa3cfcdc30dea 0xcec18382bd06c2) (w 0x1e7c12087f78672 0x1c8a3cfcdc30e0a 0x22a4097813106f6 0x3743c9816d02e2)) (q (w 0x216446d88830f3e 0x134a3c9c1250056 0x138447887930bf6 0xafc0c544e190e6) (w 0x6a40d1847d14ca 0x8ac11681e305d6 0x23da3c9cdc30dea 0x165c61d47fb8bea)))))) (q (q (q (q (q (w 0xaaa2cbc8dd08f6 0xcec15e847d03e6 0x1e4c12082450486 0x165c45480f70fde) (w 0x37401287fb011e 0x4b4589816d00da 0x370c38284e10252 0x49446d8883103a)) (q (w 0x1f3445c802b10b2 0x20f40a0887306ea 0x68c1448a1a83e7 0xc5c0f481e30352) (w 0x95c128822b045a 0x236c441881d0482 0x9160158859024a 0x13866e187050fed))) (q (q (w 0x23da2cbc0dd105d 0x236c44184e104ba 0x4942cb802b10b2 0x76c43185568b2f) (w 0x28f419d82e10bd2 0x8cc13980bf0672 0x20fc6be816d048a 0x4a40958b1300da)) (q (w 0x23746e186f50b2e 0x22e4439802b024a 0xdd40a0883d03e6 0x127c34788fc817f) (w 0x9163fd889483e7 0x192c0ec8289062d 0x1a5431f83d30d06 0xcdc18382150d6a)))) (q (q (q (w 0x126447e8bf105be 0x125c24e8ccd093e 0x12443be85471366 0x232428381251106) (w 0xc94621879a87a7 0x140428388f111fe 0x36fc2698547056a 0x136c39883eb0e7a)) (q (w 0x12764548085024a 0x1e7c1bb812d0685 0xfbc64484db0e62 0x150427481e506be) (w 0x1fbc66680e70b4e 0x216446d8883103a 0x49426d87450056 0x2e920f2c8c9093a))) (q (q (w 0x36fc47b89070efe 0x7cc274434387d6 0xf4c47f81e50686 0x2324122849d010a) (w 0x49445c8375017e 0x2fe0a08873107a 0x15c026851b1b1d 0x10dc41f808f1296)) (q (w 0x2fc3ca87a3026a 0xc8403141418a02 0x160c21b8ce7062e 0x12bc45488fd1422) (w 0x125c0a087ef199a 0x14fc1f5854709d2 0x49434c80bf010a 0x86c0ef861880c7))))) (q (q (q (q (w 0x290c41f4085843a 0xcec0ed80af0be2 0x1e54391412584ba 0xc5c3ce80850066) (w 0x97460f8a3d024a 0x10146df88f71796 0x18e1f580bf00c6 0x2374092c13515c9)) (q (w 0x18e05f80631192 0x365c2898dc9153d 0x18e0318244817f 0x1c7a0a0c1351295) (w 0xfd427485030816 0x136c3ad880f094e 0xd7424f82e883b7 0xe243348d4883bf))) (q (q (w 0xb1c15541cb8396 0x7ce251856483cb 0x18a122c3251055 0xac2031c8f70bee) (w 0xb64683431781ba 0xdd6390816e8687 0x1f9c4d887e70f59 0x1eb21c4c7ed096e)) (q (w 0x1f9c41843d3804e 0xe261c485550712 0x276a24ec93d1709 0x2a7a15bc109056e) (w 0x10aa253c0271aa2 0xe5e1ef83970f52 0xb9c25a83290ad1 0x361c01582b70c9e)))) (q (q (q (w 0xe261c487ec856f 0x166437584e31241 0x1f5225ac64104d2 0x134e6b884191412) (w 0xaca28dcc3b1441 0xbb22b2c505080e 0x896134887d044a 0x18a2cbc521127d)) (q (w 0x1e443f845e998ba 0x13fc28f84330b5a 0x6ac1ab87e9058a 0x1e0c15683810342) (w 0x120c13487050e62 0x1abc3ed8dc309b6 0x10343f98063017a 0x3743eb85971516))) (q (q (w 0x1ba402680570fba 0x1b4043805502da 0x28443d181350faa 0x1f9c26987af086e) (w 0xac69987d90fc6 0xce46bb89ca8343 0x39c42b42c58056 0x1ac405d45978fda)) (q (w 0x7ec0208d308177 0x27346e641fb8a9e 0x23546cb854f8a4a 0x192e4778221118a) (w 0x19a648b82c10f59 0x17d448b85151249 0xd7436182aa8d33 0x39c2f988e50356))))))))) (q (q (q (q (q (q (q (q (w 0x19a444884970002 0x1a9c16385f5122e 0x231446a802b10aa 0x25ec42446b58442) (w 0x1ad43f58cd3122e 0x192c4c086ad1bba 0x88446288d50446 0x335464346b591de)) (q (w 0x23cc6a58bf71a72 0x1ad40ab88f50d5a 0x1abc6ee46b591de 0x7ac11181fb10ce) (w 0x17cc43641fb8d6a 0x1ccc38282ab0356 0x1dc16380e7056a 0x109426287b70fb6))) (q (q (w 0x1a9c2ab85db080a 0x42fa8861122e 0x1a64432802b0cd2 0x9404744c590d6) (w 0xac0b6816f1876 0x21c429584c48cd3 0xac2c582231302 0xdb2262c6b503d6)) (q (w 0x1dc03180010872 0xe3c3db89db1592 0x1544432841f0732 0x140428a852312f6) (w 0x2db2291c40510d6 0x69c43282b5134e 0x1f6c5ba80e700c6 0x248c03b83e10002)))) (q (q (q (w 0x10ac24b84b9099a 0x2ba42aa87b71982 0x218420285230a12 0x131402086091636) (w 0x7ac015858b10d6 0x9f20d3c1570d6a 0x1eb21f0c19d032e 0x2fdc1f08a930a52)) (q (w 0x13160d384b900ea 0x9f412c872f0675 0x154403a8bf71922 0x1cfc45f892c8a47) (w 0x366c21c8b6d0e8e 0x2e9c07381ab0a8a 0x352c66c85f31a6e 0x140401586a70c1e))) (q (q (w 0x14a43638bf70482 0x11bc0158001092e 0x131429184c9099a 0xb52361c1e1034e) (w 0xce418785ed0c32 0x154459b86790d86 0x108c0f081a70a46 0x148e0d381e10a46)) (q (w 0x276447680770271 0x4e447545ed880a 0x17b435688970746 0x1f0458680630eaa) (w 0x1014212846715d6 0x17d42ab85db159a 0x9f42f982db0ad2 0x125c03a8bf707c2))))) (q (q (q (q (w 0xcaa09cc02b0002 0xaac380891d0d7a 0x39c5d381ab0abe 0x2fdc69b84d90be6) (w 0x133401586a70c1e 0xe8e63888928657 0x215c3e580770475 0xac000899107d6)) (q (w 0x85c61481648477 0xcac6d3830f0672 0x4e426684c305ba 0x148c64886b5057a) (w 0x69c01584c50002 0x226209ccb3703c2 0x1dc1b6416593e2 0x2bbc031843902ca))) (q (q (w 0x273428087c10eaa 0x155420284250842 0x352c2f985690ab2 0x9f210bc949032e) (w 0x1af2195cbf71922 0x157c0d580e70d82 0xb7c26c8ba71a6e 0xac35382bd05b2)) (q (w 0x1a0c147855886db 0xa3e19b833b14ba 0x1dc1478b390aed 0xc3461187df174e) (w 0xcec19b8ba50482 0x186c5fb802b06da 0x108c69f44c58c1e 0x85c19585f3098a)))) (q (q (q (w 0x2fdc0d386b503c2 0x10a10bc1391292 0x13166ab832b8be6 0x257c26283e10655) (w 0x252410b80010aaa 0x4e40d3802b17ee 0xb644d082d4842f 0xcae03a802b089a)) (q (w 0x1552291c02b10ad 0x29da195c1e10656 0x361c2c18da7061e 0x4e410b832b00ea) (w 0x125c4a44139834e 0x1d1435e8b6d10c2 0x85e3808703123a 0x6bc1b1801d0ed1))) (q (q (w 0x5f43db8073005e 0xafc161826b174a 0x85c15582ad057a 0x217c43486a701ce) (w 0x15da0bec1ab03d6 0x21842ad8077080a 0x9044a4828f0f6e 0x2fc416f84cd174a)) (q (w 0x21946a5817d0fb6 0x183c30d886b017e 0x5f60f5886d0b56 0x1eb44af85f50989) (w 0x131c0be80010972 0x16ac438860f0be6 0x69c09c858b10d6 0x4e635a81eb0056)))))) (q (q (q (q (q (w 0x5f62ef86af1045 0x2fdc0208d4b0846 0x2b6c0ea8804834f 0x329418983370672) (w 0x30d20d7cbf7034e 0xc4c2f583390e5a 0x7ec0d787a113ea 0x4e60f0802b0272)) (q (w 0x6be46186af11d9 0x7ee187830d02f9 0x29f210bc2211189 0x2172110c8131212) (w 0x9ae015884d0d5e 0x33642f98a95174d 0xac35382bd0526 0x96412082610272))) (q (q (w 0x1ab442d428f84a6 0xa3c19b42bf90ba 0x1ec45c7893a851f 0x83c5aa82c38056) (w 0xa3e147833705aa 0xa3c19b81570585 0x25dc1aa428f8672 0xcae6e68d211362)) (q (w 0xabc20f84cd0e25 0x369c18782c2855f 0x1d414a8c930676 0xb0e1478325051e) (w 0x74a1b1c325051d 0x32c061832b069e 0x764188802b0fea 0xd8c03a8da7032e)))) (q (q (q (w 0xa541618331042a 0xc4414141d3851e 0xac307861b0587 0xcae0e9828f052a) (w 0xd3c5758d931855 0x33c0618b8115de 0xac3fa80090196 0xafa061c5f30ad2)) (q (w 0xc4406142bf8056 0xb0c19581d3051e 0xc9414782950056 0x1ac443a40c3851e) (w 0x1abc43b41d390ce 0x190c67e42c390ce 0x33c32784f90ad2 0xc4c19187f50506))) (q (q (w 0xa5401589f50f42 0x6ac52287088507 0x1c2c35f85f313de 0x277c0e980cb05da) (w 0x1a9c18980410fea 0xa5618382610056 0x31c0658b250e11 0x98401587f50586)) (q (w 0x6bc0d581a7060e 0xa54652826b0be6 0xa3c06182170506 0x352c65240c38272) (w 0x204c5a2887c834f 0x1c3438589850d7e 0xa0e0d5826905da 0x261435f8997045d))))) (q (q (q (q (w 0xa3e353870d0e16 0x3740368a150555 0xbc4094816d02de 0x1a9c19d82bd051e) (w 0x69c0fd82c30356 0x7ee09c826b060e 0x7ec10a831d02f9 0x17cc0d741fb834e)) (q (w 0x339c65241af83f6 0x69c4f2817c83f7 0x18a0bec1fb035e 0xafc14181a79382) (w 0x16042b480c30272 0xb741418c0e835f 0x4e401581af0c1e 0x197a0d7c30702fa))) (q (q (w 0xa640d785ab05ba 0x23aa0fdc3110676 0x17cc135c8ed0d5a 0x352c2f98ba68507) (w 0xa3e187830d0506 0xc8430c85b3174d 0x137c15a85d5080a 0x28f42fa888f00ee)) (q (w 0xbb438689590eea 0x239405f82691166 0x23443e3886d10a6 0x4e4015860f0be6) (w 0x5f40fd828f060e 0x23b20fdc1fb0506 0xcec4a185f3035e 0xdb469a80008507)))) (q (q (q (w 0x17d42f9833b1a7e 0xac13e8d390c1e 0x16ea147c17d084a 0x18641d085f317e2) (w 0xa3c10e80850f3a 0x5f40fd8a3d084a 0x23ac0d78874810b 0xa0c356833b1a96)) (q (w 0xce418880850be6 0x9646738ba6810b 0x6be2f9808504a6 0x6bc0d58ce719b1) (w 0x211a0fdc02b010a 0x172442583ab0bea 0x214442a84e5017e 0x366a05fc60f0056))) (q (q (w 0x108c10ecd3f1a1a 0x1a1c3c042838a8a 0xa0c1a18823106e 0x8842e285a10bea) (w 0x1bb4533860f0abe 0x192c0d786a70452 0x8a43768a67017e 0x96435385f303f6)) (q (w 0x2140be824104a6 0x1ab447940bf8272 0xf4c00041af91ea 0xfcc2af835d00c6) (w 0xac26e83ab1a1a 0xa0e5e3800083f7 0xac2ab87ad080a 0xa5631e8062851f))))))) (q (q (q (q (q (q (w 0x6cc35e84330abe 0x156466f84970002 0x1d5414784210a26 0x17d40b2807703f6) (w 0x299c3a087650e62 0x204c37686ef0de6 0x30c015856904d6 0xafc09c817d0482)) (q (w 0x9743e0825307c2 0x17cc05f81af010a 0x182a05fc59d010b 0x9ea0b2c323063e) (w 0x2d4205fc0bf0bea 0x17120bec085064a 0x6ac2af822f0ee6 0xa7419a41af8d4e))) (q (q (w 0x594308833883f7 0x9ae042804102fa 0x18ec2198da50365 0x16842c9860b0cae) (w 0x1d3c62e80010b1a 0x1bbc1d587410eca 0x6bc11787bd00c6 0x1a9c2b489ef0356)) (q (w 0x85c05f80c30272 0x5f40b2802b13be 0x17cc13580850082 0xce412e862a835f) (w 0x1e040e9426b80ee 0x157c350863f046a 0x30c11185f313de 0x90401589df042e)))) (q (q (q (w 0x182c5f180630272 0x9ac0d785d504a6 0x1040be8165017e 0x7ec30541d3810a) (w 0x1040b28a9d0d42 0x118430541fb8c36 0x74c0fd806317c6 0x59413581af0baa)) (q (w 0x2fc042804102fa 0x1cda042c0850b3a 0x31ac42b40bf8c9a 0x1a9c115802b010a) (w 0x9a417989e30272 0x215c396806310e2 0x259c042802b13ea 0x1a9c120822b0dda))) (q (q (w 0x30c19c80bf0272 0x1cb403141658446 0x25e4168889282fb 0x369c170897f0a2a) (w 0x14fc12080850056 0xa5c67041af83aa 0x6bc32c86770ab2 0x59419b81d5053a)) (q (w 0x270c19c8443017e 0x59604280c30446 0x2140d7c2d5066d 0x2b1c0d182aa83a7) (w 0x1fcc43b80e705e6 0xbc443841fb8d4e 0xebc2e281fb0d12 0x4a4278863d0aba))))) (q (q (q (q (w 0x419f835f0cd2 0x224c25383810a96 0x101423a84871326 0x19dc33a85590aaa) (w 0x148c111802b0afe 0x1e8403a8c2f11ae 0x1bb4533896711de 0x80c39886ef0d7e)) (q (w 0xbfc19b82bd04a2 0x1bcc06181d3041e 0x4e435382410456 0x2b1a0fdc08502ca) (w 0xd7c15582a90346 0x8d601586a70b2e 0x15642aa8903072d 0xd5c11a80010972))) (q (q (w 0x21c44c888b70702 0xd041d583eb0056 0x1e8446b852300ea 0x8d604288ef1a16) (w 0x8d2135c99106ed 0x23bc685826b075e 0x21f4438427b810a 0x239c31a81ab00c6)) (q (w 0x9ec44985ff0ad2 0xbfc19b82bd03f6 0x74c101820f04a2 0x1bbc37986bf0e62) (w 0x4e435382410456 0x1d461785230186 0x59619c808502ca 0x21c413482671771)))) (q (q (q (w 0x6ac0d4817b0622 0x74e1d788810a46 0x74c176831110e1 0xc1c09c85c70b8a) (w 0x299c4b3889311de 0x12459d41d3810a 0x1adc56382690dc6 0x21c463682f105da)) (q (w 0x23ec0e985d90622 0x59418381391102 0x68c0bd88ef11ae 0x6ac47385ff0352) (w 0x299c4b380850a46 0xebc5a1823483a7 0xddc188808511de 0x8ac12082431322))) (q (q (w 0x74c37686fd0e56 0x59409c86a70f96 0x239c2ff88931a16 0x74e04285230356) (w 0xc3416a8b291b4d 0xeac45b41fb861e 0x16b41358a9f046b 0x1bcc28485b10e62)) (q (w 0x95c11589f91b4e 0x1a9c1208331042a 0x342c03a81650272 0x1e842ff889311de) (w 0x8d44774267810a 0x1b141128870846b 0xddc2a587330e0a 0x11a431b8063046a)))))) (q (q (q (q (q (w 0xabc202851108ea 0x66c10d85090e26 0xcec64982bd05aa 0x224c0e981fb04ce) (w 0x1a9c0d588e70bfe 0x59418380c30272 0x2143d0852300ea 0x1574310829483a7)) (q (w 0x27e46e642258866 0x99e04280750f42 0x99a135c02b0b2d 0x413582ab057a) (w 0x1d401585590972 0x1afc04287a10a46 0x4e4353822f0dde 0x13dc11a426783a6))) (q (q (w 0xc64449843306ee 0x130c31189051246 0x10143d08075092e 0x2aec11b844c846b) (w 0x8de4fc867f0aaa 0x8dc25c82350001 0xaac15e89f91a42 0x148c03a802b0d4e)) (q (w 0x355c54d42358f42 0x2c2449c85551576 0x37413580010972 0x1d043988267046a) (w 0x8bc37786f30d7e 0x4e401586a703a6 0x74e04287a100ea 0x13343408955046d)))) (q (q (q (w 0x1d43d081d305be 0x5960b28325010a 0x21403a859d13e9 0x8be1938da683a7) (w 0x1dc44986230add 0x21412b85830f96 0x74c0cb816500da 0x8d60e982dd0676)) (q (w 0x21411a8ce71b4d 0x7dc2aa423583a6 0x15bc20a89930c46 0x9cc3e541f78bfe) (w 0x2140fb889300ee 0x66c0e9816500da 0x95c6d341f7846a 0x241c3d5423584a2))) (q (q (w 0xc8c6d342378f42 0x99e3d08c930672 0x74c0fb87a106d6 0xc4c05f427b810a) (w 0x2f6c31f878110e2 0xe942ea83570806 0x1d942e485c50b1e 0x1bb437785a114ce)) (q (w 0x9ec12082290442 0x239c4e980630abe 0x224c2ff85690eda 0x8dc46c87cb00ee) (w 0x85c42b87a106d6 0x59403681d303ee 0x4e4111802b0d4e 0x97a042c0850186))))) (q (q (q (q (w 0x142205fc1d5052e 0x84a061cb1b0b0a 0x27244e9864f06de 0x66c6d3413980c6) (w 0x327a0b2c19d032e 0xc7c6d341d38cae 0x7ec0d741f78646 0xb542c341af84a2)) (q (w 0x1d46e38251042f 0x78c35c81c28443 0x6b40d4812d0256 0xc1c15682ef05da) (w 0xcdc38286c5143a 0x1d1c39f8181068a 0x132c5b68539057a 0x97a095c2690d4e))) (q (q (w 0xcec57182210b06 0x148c09584970446 0xce410c8c368387 0xbcc18383a503c2) (w 0x9a430d8767065a 0x19a46e5855483c3 0x259c0f081291802 0xaa438186fd0ea2)) (q (w 0x125c0e182bd05aa 0x88c35382690256 0x11ec0b28523010a 0x26442bb412b84d6) (w 0x1dc12085f911ce 0x300419087cb0672 0x14fc16a8523010a 0x70e04285fb1126)))) (q (q (q (w 0x58c26485670b71 0x58e0ca85b71b0e 0x95c0f0c5f90475 0xcec12081631b4e) (w 0x17ec44981c315c6 0x21423d812b00c6 0x2ae2095c8b70a7e 0xee402184a70732)) (q (w 0x17e42aa85590bf6 0x9040f040438972 0x7ec18782d50676 0x6ac4c341c3810a) (w 0x17e415488e70e02 0xbfc3e5826100ee 0xbd412081af057a 0x224c0e18339066e))) (q (q (w 0x9ac09588710bf6 0x148c0b280430002 0x14fc042802b0d4e 0x2c6c2a882e68257) (w 0x15e42e583290d3e 0xac2e6864f02c6 0x4ac264824482c7 0x2c3bd8912835f)) (q (w 0x58c0d785831576 0x4ac0618abd010a 0x1a744d641af8446 0x6bc2f08a970aaa) (w 0x4ac58d80850446 0x2b8c05f8338835f 0x30c11181af0646 0x14ac4cc40bf8256)))))))) (q (q (q (q (q (q (w 0x2e7205fc12b017e 0x18242aa8cc11246 0x58c28a8bc50186 0x10fc3a1412b82ca) (w 0xd743e582e900ee 0xe8c2848497080a 0x9ac28b85550aae 0x4ac47380430002)) (q (w 0xac05f85f902ca 0x10e04285f1010a 0x21402185f100e9 0x4ae18f8338817f) (w 0x2fc042852b14a5 0x6be29580be82c7 0x2ba43518a931ac1 0x10c0d7855515fa))) (q (q (w 0x58c6bb831f033a 0x4ae05f812b0446 0x272a0b1c5f10109 0xac021812b03ee) (w 0xb8419a41af82c6 0x4ac13e82530056 0xc8402181af00ea 0x10c09581af04fa)) (q (w 0x65416980be8257 0x2e22021c0430256 0x2ba466083550bc2 0x24bc4bc852b0aae) (w 0x214021816500ea 0x286203ac0850be2 0x2945f840bf84b2 0x1d416f84cd185e)))) (q (q (q (w 0x66413340438086 0xcea03ac04302c6 0x1d60b180750c1a 0x369a052c02716e9) (w 0x4ae5e4868103b2 0x178c2f0860d14e6 0x58c3d080850afa 0x4ac3d041658086)) (q (w 0xc943d0412b8c1a 0x183419b804302c6 0x36c37d41af82c6 0x29cc0db83930372) (w 0xf141ec800900b6 0x83c3528659186e 0x6640cd83230652 0x1d40b280a5035e))) (q (q (w 0x2143d085fb0bf2 0x2b9a03ac1630086 0x29cc22e40a585f2 0xd9c2b541af93f2) (w 0x6bc1a485e1014a 0xc7c3068da713f2 0x10c0b187a10646 0x29603a80850bf2)) (q (w 0x2d3c0478c4f031d 0x83c61b84ef0786 0x146411a84bd0256 0x1a843528c4b0cb6) (w 0x2944e1833902ca 0x1e8411180750bf6 0x1d6042804302c6 0x21419185e31389))))) (q (q (q (q (w 0x29602181630f42 0xe9419c820f186d 0x6b43c2875103f2 0x140405288b70872) (w 0x18fc32786a500c6 0x215c19183290bc6 0x21c40158001010a 0x10c3d0807502ae)) (q (w 0x1834596407582c6 0x10c0b187a100ea 0x1d40b189f480eb 0x13544fa40438086) (w 0x1d635380430026 0x93c124824b045d 0x1a9c02180130672 0xce203ac0751b46))) (q (q (w 0x4c4fb8ce70576 0x1d402086a70086 0x92410b4075864a 0x10c009824f0496) (w 0xb52042c0750d4e 0x10c009833b0706 0x17dc04280750d4e 0x10e35380430026)) (q (w 0xac4238cdb1909 0xf940138d9e80eb 0x1f52042c4bb1af2 0x2fac1bb40a582ea) (w 0x90452b816e8257 0x1dc6a041638672 0xb3c4494165851a 0x2b1c5898390835b)))) (q (q (q (w 0x6be0f582270346 0x1ee43e48d730f6e 0x1dc03c807b0f86 0x944101806d0482) (w 0x10c0cc8075065e 0x1b40d788608373 0x22444458879065e 0x10c3dd806f00e6)) (q (w 0x80c12081b91ae6 0x1be0cc807504a2 0x37415e8dc50555 0x17e40b28171066e) (w 0x1bc197821500da 0xac128819900ea 0x112c031406f8086 0x1d6329806280e7))) (q (q (w 0x18a0d7c65700c5 0x18cc03141b98c6a 0x76631b80628387 0xa120f0c63900c5) (w 0x186c22b41f78c36 0x40e021810283f3 0x19ba0fdc64f00c5 0x10c33842038086)) (q (w 0x85e021866c841f 0x116210cc61b08a9 0x114403142218c36 0x8be22780628453) (w 0xa4211ac0430d29 0x10c15942378086 0x91602186928477 0x18a124c65100c5)))))) (q (q (q (q (q (w 0x2a2c031424b84fe 0x99e30d856a84a7 0xfd2135c61b1571 0x1124031427b8086) (w 0x9fe5c0806284fb 0x18a142c04308f9 0x10c23f428d96ea 0xa463138062851f)) (q (w 0x2d214bc61b1591 0x10c24040b58086 0xace0218dc2855f 0x124215ac0430905) (w 0x10c26d42bb8086 0x81e0218206857f 0x18a161caef00c5 0x240c03142cf961e))) (q (q (w 0xb5630d85bc85a3 0xcf2173c80100c5 0x10c2c442ed8c36 0xbd61b4806285e7) (w 0x18a17cc93100c5 0x317c03142ff98c2 0xc3e02184e8861b 0x147205ec61b0179)) (q (w 0x186c3ff43138c36 0xca602184ea864f 0x13b2195cc0b00c5 0x274c03143358086) (w 0xd0660c8062867b 0x18a1a1c61b18fd 0x34640314363992a 0xda668b806286cf)))) (q (q (q (w 0x33221b5c0430a8d 0x312c031436d8c36 0xe4e0218aa086df 0x18a1cccc5700c5) (w 0x10c2d1405d80ba 0xe8e6a880628743 0x87a1dccd4f00c5 0x3604031421f8086)) (q (w 0x89e02182268787 0x17421e2c0430cd5 0x10c2f343d38086 0xf96021853c87c3) (w 0x1b921fac0430cf5 0x10c37544218086 0x10fe41680628847 0xdea221c0430ce5))) (q (q (w 0x186c29d437b8c36 0x8c611880628893 0xb92013c02700c5 0x1a5c03142e58086) (w 0x53e021814e8897 0x1e5a01fc03f00c5 0x186c1e3444d8086 0x113e6748062878f)) (q (w 0x18a228c0431235 0x361c031445589f2 0x116602187be88af 0x7c222ec0431155) (w 0x10c44f41f18086 0x1c6021807088eb 0x9d2091c61b0245 0xdcc03142758c36))))) (q (q (q (q (w 0x11f6021892086e7 0x6da23fc9c900c5 0x186c07641b78c36 0x84e109806281db) (w 0x18a1cec39d00c5 0x10c1c844818fa2 0x2b602180ac8723 0x109a138c04304e1)) (q (w 0x12b403144278086 0x9de13b80628907 0xb32243c04309c1 0x10c1b042cd8086) (w 0xae602182b886c3 0x76a248c0430b5d 0x42403141db8086 0x111e22380628213))) (q (q (w 0x18a256c0430f3d 0x10c1e5440f881e 0x130e30b80628797 0x18a262c5a500c5) (w 0x10c27944cb8b82 0x1276021849c89ab 0xe5a253c4a700c5 0xadc03143978c36)) (q (w 0x12d602184b4856f 0x18a021c0430ac9 0x74c03144db97c6 0x18e042806283a7) (w 0x210a042caa303f1 0x1386437886d14fa 0xa12274c4190dfd 0x9a41c844eb84d2)))) (q (q (q (w 0x76431f82ae89db 0x5c4014861289e3 0x10643da44f3891a 0x21344a983cb0c26) (w 0x125c25b84bf0fb2 0xfdc0d88598897f 0x149c27bc85b10ba 0x125c28089530972)) (q (w 0x1d6c29b838489f3 0x1ed21c2c2bf0ea2 0x12541bd80230796 0xe1442d84c10fb2) (w 0x13e442686130022 0xd541f381351096 0x4a44a987f9109e 0x241424b8501108e))) (w 0xc9c279846f10a2 0xc9c42384f3097e 0x70b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,11677450286),(10,132506252443793),(11,13892796561),(12,11585037196439035723823),(14,130868802688602808906743815),(17,7674741834561635860620),(19,995415378846400626),(21,183),(24,693282995252667918627511648273),(30,53198934853679317580349574),(31,76473745650164368942637170),(32,16980582641),(33,12986944727089064566861),(34,36574286124867380446691360),(37,129660024460957366941220875),(44,1540279456911474758),(46,986406527370879090),(49,8412728725735482728562),(52,120960037789844),(55,927838841627598863),(56,871585958027008451779867836448),(57,120410953375858),(58,136905640812658),(66,594279228978066643760893263987),(70,13892968595),(80,114910240563337),(82,45944568216195854193926161),(86,4464634531777159290905),(90,3383358),(91,1753174),(93,12987052816778656350240),(94,6899902032168378056819),(95,16174620825),(97,1139547610225057937),(106,12147908752),(118,916148173254470455447329333298),(119,129205167079563),(120,132506453811353),(122,8117508748120295637137),(124,9298212975317508284491),(126,1135043461982658740),(129,1585320401323098144),(130,639039),(132,1139547609688113266),(133,1558296054712582170),(145,1058460825155879027),(146,15302664411),(149,454633859402235799525011484646539853447182),(155,12987070831177367224352),(156,76473745623115283454853234),(157,55616786497414924738887814),(158,118211593576471),(159,14698373298),(160,14698602649),(165,1058466323049701515),(167,414381199000584218),(169,123709555286161),(171,2072763),(176,7564011843719496286362),(177,11142680181917071302698),(178,69520835506133846053937167),(180,63),(185,516155),(188,80273610948643),(190,76473745650166568704155762),(191,203417369329699),(193,9298140911124588765262),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(207,194621209362531),(208,1008926727483883544),(210,2089335797133173826439968242941962),(211,9298276030114432434290),(214,1080977169930641423),(215,139104664068210),(216,499769),(217,12618036865563303231567),(218,1080990368231252039),(219,1103501769634365555),(220,134155586650226),(221,11745435801),(222,1116972981668593784),(223,55919534564749182701256838),(225,134155586912370),(226,307039356319764441765379637314),(227,1080987069696835665),(228,9150593984536695742522),(229,31737992514565309171515449),(231,846820506821127387566534443087),(232,833262149740863630),(233,1139542662825025650),(236,134154512908402),(237,8275470735617547397922289581555737),(239,103367622153040725921095702),(240,1099002567986659442),(242,93696215411453014768295958),(246,13872496542762679066649),(248,12987052816778924843040),(249,12618117929805699014681),(250,1558296054712647706),(251,819754100241612915),(252,981901281160478835),(253,139104933027954),(254,102266259734699),(255,1053937981860438154),(256,8633913997743332073614),(257,1693419988130136120),(258,1414190210337841178),(259,3473470),(263,1693419987324829752),(265,76473745596093685287944306),(267,1693419988130267192),(268,963886882650996851),(270,7342772080645354432000200985559082),(271,481918149437308975),(272,981902380672106611),(274,97863179329587),(275,279249568330498086),(276,120410684416114),(279,118211661160562),(280,124255217016946),(281,1253523),(282,1711436585126035516),(283,1585320401323032608),(285,1585320401323098192),(286,14429921343),(290,1711436585662906428),(291,136905574064281),(292,136905641074802),(293,102816350888050),(297,986406529451376754),(298,8892357563211104788625),(301,15369650290),(307,15436898419),(309,9298280537014675341427),(311,11289920813158069854226),(312,8276094665860160089353458796740640),(313,136904500322449),(314,76473598022165837844799603),(315,102816485163122),(316,8486466127797655748697),(317,436899747295903776),(318,1017933926604423282),(319,9298276030116244635762),(320,837769598330101906),(321,100953201963996846175674382),(322,279253966913945622),(323,74961665921321318558793817),(325,125359426822289),(326,1139547610761887858),(327,4464503913093844582425),(328,9335133493865563725938),(330,124258908258418),(331,8043753311868605218931),(335,990908476590063756),(338,1504253408134668358),(343,544999332492329016),(344,11745280145),(345,3539006),(346,3440702),(347,76473745596118427252506738),(348,156547669297411121435583051938136097832974),(349,3407934),(351,3506238),(352,9335079445721964552407),(353,124259646742642),(354,9150666027836277719184),(356,2028466290842674116885172300431366),(357,103365435662481),(358,481918149437284378),(359,124259109585010),(360,986407080079966322),(361,139104865386648),(362,981902930294153331),(370,463901001343385614),(371,9003029041347177382002),(372,1540279456911376406),(374,8670983144970533838963),(375,1414163272303001626),(376,1414163272302936090),(377,34760417753075723381891134),(378,8080646800015688802418),(379,123708951314577),(380,120960977100914),(381,100954161410918086504693774),(382,6936818046562083356826),(383,68312389450507019835555954),(384,1117024664017354841),(390,1017933926738862194),(391,436897547735777312),(393,6899902034917157068915),(394,1932092074401251350),(395,11745239063),(396,1540279456911474710),(397,16980410555),(403,121510196109427),(404,4243233078742872473638),(405,846779544618819698),(406,12765664862997775466522),(410,522480785270915134),(414,1139547610090455154),(416,134152365400178),(417,9297807598024261525520),(419,14794739153262386675778),(429,1531967),(432,247607957346974727824092749850),(433,9298276030114096889970),(434,139102986379445),(435,986407080079450226),(436,1099002568590942322),(437,436899746759032864),(438,76171477031524700146016371),(439,1139547610761625714),(440,2072805),(441,69823878820479972760797298),(442,6936786504320315179147),(443,1504246261309063182),(445,981902925864427635),(447,37783396411922196894187582),(448,1504246261309030414),(449,1433773),(450,547234484727820666546288484406),(452,123709487775768),(454,8634062595088545005674),(456,481917599077490714),(457,13872496542762007986201),(459,5050914270538354700687120524247155),(460,8338874179505261527154),(462,8154429267762761384050),(464,32989308665882),(465,986406529921523826),(468,1085495067505197165),(473,2211005499581924213504224828604426),(474,118207567044679),(476,8412701704137785655410),(477,1053963273782313099),(481,8338910223695174844530),(482,206716307021912),(483,579422134970316159343226077299),(485,3579064710501731868689),(487,1932092624492707862),(489,463901001410535438),(490,1630361895557636173),(496,32989308600346),(498,34760565381070958293868591),(500,9298280541962477576307),(504,1589814654229102662),(505,1504245711217672206),(506,871584748658467005220858331168),(507,4612231017210124419128),(508,122408351372412926619615298),(509,1013428677844287695),(519,76473192193796215496368242),(520,8412526043962652614802),(521,1026937277300465809),(524,14429593735),(525,4612231017211466842174),(527,1026944424327389329),(528,106394622792095407274688544),(529,517946946456313882),(531,3800385095994014294027),(534,7896044216647773003834),(535,12349464745),(539,1794183),(542,1026944424864243865),(543,1099007517198532722),(544,14698537105),(545,7140032177226632345236223594078240),(547,968391028141899890),(548,1139547060267548787),(549,571997215002210520882378014834),(550,4243165518152533000218),(551,68916815462319288170643570),(552,747786514375157185341655736334),(554,1139547610090717298),(555,136903694655602),(556,3800425643785434152982),(558,481939041164967978),(560,16980517037),(568,93694961032858202682998803),(570,542264284430116438528821035030),(571,6936786504320315179148),(572,1080987070233772121),(574,522480784197009458),(575,15369388146),(576,139102986346610),(577,139102516641906),(579,3569951698200114756318835157188630),(584,264950301457015742814237351950),(590,3948013103325702045758),(594,6863008549519725232191),(595,68917073748280761432785010),(596,16711540905),(598,2028404387190879880142281521676302),(602,309521584070549409865490980919),(609,69823841890960828628648050),(610,626472923923402157154128019570),(611,8634112156672665083962),(613,986406525491798130),(617,118207701721112),(618,4464548962835691454496),(620,819754099772031030),(621,1139540460714762354),(623,109411771653779054783848495),(624,7261682063565781206096727329161263),(626,8634112154473641828406),(627,846853145309220565352855535686),(628,1008924523830059104),(629,4243030392569445408790),(630,4243233054552609906714),(632,63475173115656505253150776),(635,623996739915780572928855752758),(644,1121521666642116753),(646,37783396502000237560561704),(647,103369872980071943854538774),(653,963870386017149067),(655,1026941125121343642),(657,1966134),(664,12349464721),(665,4612208489316584243260),(666,100949106403997718168330257),(672,12618009843415447429145),(676,827014676003959742973000204302),(678,76473229073770815925461207),(679,1121528813669064925),(688,194620672491619),(689,194621209395299),(692,15705358563),(694,1859759),(697,15975362285431414972430),(705,16711876777),(709,8633913996085943459883),(710,108202698242195238399959087),(714,584378731273512068515273982090),(715,1080963976328306711),(716,4612231017210392854588),(717,14429937817),(718,16980459745),(719,1026922431410020487),(723,12618009843414642122777),(724,14698537099),(730,76171218903226052179755177),(743,11745280135),(747,1117010915222438008),(749,1085492869623152852),(750,1639378441399271468),(751,1008905284121591904),(754,1026944424058912921),(756,1017933926738837618),(759,1135039063399170220),(771,136904567431383),(772,1139547610225057999),(777,100065961099318),(778,130307833077937),(782,14765367444),(785,9187505493132019638479),(788,11437814574651831443511),(790,7932780074412939157537),(791,9150598488137800417432),(792,14429937811),(802,9298276025712023183453),(803,136904633884774),(810,1053937981860438170),(814,125359426765000),(816,136905372311705),(817,109416642040079674583506986),(820,7896134300738774040720),(830,8634004047191259602959),(839,16980582553),(840,125357010518163),(844,1139543212178546907),(852,12215238719),(853,14497276039),(857,14351864145614343323654),(859,14315123789751604543522),(861,15089733908562725388294),(862,108202661326189092844003375),(863,3449143),(866,3547451),(868,17448186498066363853450889720930557986),(869,14647165183078376472610),(870,3350797),(873,3318037),(874,16711360561),(875,1080977169931051089),(876,62266321312731439733334087),(878,3514649),(880,2072752),(881,3187043),(883,995414277253963912),(884,11745312907),(888,1085467577029148688),(890,3547439),(891,950361788171845811),(892,3186995),(898,3547447),(899,927840490560299086),(903,837765748294303802),(904,8117486230121823240336),(906,1425471),(907,12322861933837510909966),(908,14942313105852063088706),(909,80273610948709),(910,1035908187906162790),(914,1116972981198831736),(915,1121498573340737594),(916,837770697304768570),(919,76171219020328988810092713),(920,3514703),(922,3187027),(923,139100771729578),(924,1053922586415644778),(925,129207382007947),(928,3449175),(930,3514711),(932,3383643),(933,3416411),(934,3039579),(936,3514715),(937,846778446919188620),(940,14430101639),(941,3514721),(942,136355885326525),(943,118207634554904),(946,3449191),(949,118761685926041),(950,1080990366620311591),(951,1139513520330776700),(952,136905372729440),(954,3481963),(955,1974499),(957,1026919682631098536),(958,4612122917624927993888),(961,3449203),(963,1532054),(964,11745304711),(965,118761685377159),(966,1013428677374484683),(968,13651153631026661179442),(970,14698094739),(977,1794190),(978,136904298537113),(979,136905372663977),(981,1121528260691591313),(982,1085492869623152855),(985,13624262795),(1007,810742502202146832),(1018,851282596369686674),(1025,927821796849270862),(1026,1139513522142937256),(1027,963869287847886934),(1028,981864992377716826),(1029,1008886590141939808),(1030,1026919683100868776),(1035,7896026202252887867535),(1037,131951194357894),(1039,1532051),(1040,118209513709706),(1041,1135006073687965820),(1048,1085492869623161048),(1049,9298140877039728304144),(1051,837768498281513018),(1052,9150404798711757217846),(1056,100065960738870),(1085,1135030266232520905),(1086,11437499272096421175334),(1105,8633733831765856927850),(1111,1139531664621772981),(1112,4464548965584940433470),(1126,1080966172868272179),(1137,8486186868883812048920),(1152,1139536065151565969),(1154,125359158403281),(1155,16979959953),(1157,1117024664016846937),(1159,3449209),(1162,9150548933144977547322),(1163,1139543212178546904),(1166,3481959),(1167,103367400792108542871592982),(1171,1058466323049865370),(1172,1532039),(1173,10268819591),(1177,11142315338119512449038),(1178,103916332499115),(1179,1135043461982617785),(1184,13355924648406880313355),(1186,9187577558973267247304),(1187,123709018415257),(1189,14429667481),(1190,14429659278),(1191,8117517736626174992524),(1192,13892968602),(1193,12214329398),(1195,282281160255261575416230772770),(1196,3481935),(1197,125909182128248),(1199,132506252411081),(1200,747788327911460493904329359374),(1201,102266796662930),(1202,139102986076300),(1204,1134987379708313724),(1205,837749804301860922),(1207,102264984354874),(1208,10402971706),(1209,125356943507627),(1212,1139536065151492249),(1214,138554573168849),(1215,16980345005),(1217,14429839495),(1218,3481903),(1220,8264798949191549976654),(1221,1794063),(1222,8633918497494601515146),(1223,12323411386187062575183),(1225,1026944424327389391),(1226,125903880405126),(1228,16980418780),(1230,11437674914131088916518),(1231,819735405792378934),(1237,16979976365),(1239,9150593984536427307062),(1240,125359426871496),(1241,3416445),(1242,13892796555),(1244,12765628834750780792858),(1245,1080965077316993168),(1246,6899902018972895789110),(1247,14315123807345938333762),(1253,1116996073896181912),(1254,1085492869623087313),(1255,995412625906122888),(1256,16980476123),(1258,14698070163),(1265,221207),(1268,8486484121853924925523),(1276,16711983288),(1277,136905572950073),(1279,8634062630277010899082),(1280,120409074057386),(1281,8486484158686758821927),(1282,13208332681419566997542),(1283,1228947),(1284,1761427),(1288,14698602643),(1289,15369437304),(1292,11812544665),(1294,3416435),(1295,1121521663957368967),(1298,91277847263391892178780174),(1300,14698340499),(1301,55617118538808251510825103),(1308,120960977617083),(1310,1482928),(1311,111829881506892948957519927),(1312,14429569159),(1313,128657558978707),(1315,13208332681418425950255),(1316,13892763783),(1320,15772418144),(1322,9298212975316300472413),(1327,8486511180284925698087),(1329,139104060407989),(1330,122407096840672632358789126),(1331,3416427),(1332,12081045649),(1334,2072633),(1335,1026944424931434711),(1337,1121521666105204940),(1340,16980336842),(1344,963229180482502800010052812884),(1345,113809252540462),(1346,13892788359),(1351,8412710711340798935190),(1352,1103507267595632840),(1353,1026944424662982860),(1355,1121521666642092236),(1359,1026944424931451080),(1367,1794198),(1370,113809252499590),(1371,15101239507),(1373,15101264077),(1374,131953543463056),(1375,515043508832489561450664263814),(1376,62871522002217068389302406),(1379,2028404386284037923462673126735878),(1381,1163403),(1382,1117016417008984216),(1384,10335953035),(1386,1026944424931369167),(1387,125359426830543),(1390,995415378779332754),(1391,1026944424864284875),(1392,128651182932074),(1396,15101296841),(1398,8412683683694915035271),(1404,120410617782426),(1406,123709823754385),(1411,4612122917624525439038),(1414,8634067138824709456076),(1416,11142315338119512449051),(1418,1026944424662892697),(1420,12765709902292852490266),(1421,1139547610225058000),(1422,13892763793),(1427,12987052816778052313120),(1430,2072760),(1433,9335151511563212128465),(1434,221199),(1440,16980386008),(1452,8486475169637500305608),(1455,14698274955),(1459,2515308503280075497729613917339700),(1462,12618090910408166268950),(1464,12550750362),(1465,1026938926232289433),(1468,1532046),(1470,139100771778736),(1471,99516138291340),(1475,125357010518155),(1477,1974445),(1487,1228939),(1490,16174743697),(1491,1035926881885814886),(1495,9335151511563212128460),(1496,16617114724944771795730637837180223498),(1497,14765162635),(1498,119861331779735),(1501,15101173905),(1506,139103322202320),(1507,12322888959833724805134),(1509,14698029195),(1510,981904030141407378),(1512,123708816982164),(1514,11342651537),(1515,499761),(1519,139103456174248),(1520,16980386000),(1523,16980025497),(1524,16617195862012337906097615151594356742),(1526,1630433370859986986),(1528,16711549081),(1532,1482905),(1536,1417361),(1539,118211594018951),(1542,1507509),(1543,103916064014390),(1547,10066550799),(1551,16174776465),(1552,16980517009),(1554,14429659163),(1557,8117486211428514922634),(1565,963870386017198219),(1567,101716369547318),(1570,1139547057851531384),(1574,15975159617400802197518),(1576,8265109701964690702432),(1577,98416425255046),(1578,13624287371),(1581,8486470663288824971398),(1586,981902926401323098),(1590,11585118260682304167978),(1594,1695883),(1601,8486321976872633163830),(1604,2028466291749516073564784185065478),(1605,6789199049178161004692),(1609,16711549097),(1611,1896078671618916402),(1614,13355929156955920621615),(1620,9150548930945954291766),(1626,1117015867252736089),(1627,84122774093878),(1634,7896134288640320413774),(1637,8634085150470546735193),(1642,1121524962492252266),(1644,1085467577835462710),(1645,819754100107386934),(1646,8412728728488557338831),(1647,1026944424528707788),(1648,564568667813847565138505597096),(1649,8412728729038447386839),(1650,10268844167),(1651,2039989),(1655,118209782104209),(1657,1433739),(1659,9150620988537844391975),(1662,124806650757288),(1666,1116991675178483832),(1670,13355924648408021327914),(1673,1026919682631073959),(1674,6862873421734660751393),(1679,103367622207080622914215958),(1680,136903225057464),(1682,15906685155),(1683,247607957310063223079140941863),(1684,747786514375139103323181146126),(1685,1121530463204958380),(1686,11437499272096421175318),(1688,1080992565912002603),(1689,100065759191064),(1690,136904298914000),(1691,810742502202212376),(1692,1053941280395296874),(1695,927840490828922958),(1696,8486430115490425069607),(1701,16712081577),(1702,13651108582381641228307),(1708,8634112112688173015079),(1709,11437526291494759424041),(1710,12617900177),(1712,9150688561780017922200),(1713,12617883793),(1716,123617129618052973334986786),(1717,13893066897),(1718,846761402274291851),(1719,11745312913),(1720,1187979),(1721,187),(1726,125359426830481),(1727,125359426314385),(1729,1053939631262097546),(1739,1121528813669064924),(1741,981883686357368922),(1747,131953476337832),(1751,9150422813660022513722),(1763,16711491729),(1766,136904500322512),(1772,76170370100764090078830625),(1782,1080981568514433113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404417 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe14000844d1081 0xe16280812912a6 0x21441f3c0f110ad 0xd541f1829e88df) (w 0x13404e806a892b 0x5740af816b0436 0x2fa4524884680d7 0x1ac0948613065a)) (q (w 0xc6400d80dd01c2 0x10e43a2875100b2 0x12c42398001057e 0x1fe4427834f08b6) (w 0x212c3ec8953092e 0x155c428846f024a 0x2db43a082b48037 0x6c2ed885680b3))) (q (q (w 0x373427b401b90a2 0x6c28089050a56 0x6e4a9849710a2 0x1ae6e38c0f0671) (w 0x10645048d71133d 0xc9460f8856813b 0x2132070c1750f6a 0x3863ec80e10a56)) (q (w 0x2cb461f846110ad 0x22bc66d40e181c2 0x3841928b2d0672 0xa7408e82d282bb) (w 0x15543518bd10cee 0x25fc61f415f864a 0x57c426421b8fb2 0x1ed4070821b02ea)))) (q (q (q (w 0x1a8a0afcb2d02ba 0xc9457485551522 0x21340ba821a88b7 0x2144596815f08b6) (w 0x3860ae87b501c2 0xe6c01d80a11255 0x133416f85590dce 0x32dc08f403b8f4a)) (q (w 0x57606b8cda8143 0x2a405780610142 0x2840aa8332815f 0x336a030c0a300c2) (w 0x49c48280f5063a 0x184053815d10a2 0x1fc4cf4061815e 0x282051c0d300fa))) (q (q (w 0x184051806100fa 0x28e06581d880c3 0x1860308c01187d 0xd544cf805502c1) (w 0x21440ad80d901a6 0x35c5bf40af981e 0xe430980af09b2 0x26404f80370066)) (q (w 0xdc607403980c2 0x35b465b403780c2 0xcc309816b0232 0xce01b803900c2) (w 0x28645d981d70141 0x30fa01bc337181e 0x30fa01bc0370c3a 0x10a41cd81271716))))) (q (q (q (q (w 0x2414019885701e2 0xe601b83df10a2 0x2e2c26c8cd91431 0x21c65b406197f2) (w 0xe6c43d81210f46 0x1841ef80e10862 0xe456a8851120a 0xce01b803310a2)) (q (w 0x267a01cc5290bc9 0x8cc5428613136a 0x26612c885680c3 0x1340ad8c0f1432) (w 0x134204fc1311596 0x273c16f8385004e 0x7c43d811f0242 0x267c0b68171155e))) (q (q (w 0x8cc030809f196e 0x214401b80330072 0x336442b401f81c2 0x53406b83390067) (w 0xde65b816d003e 0xcdc19d8099181d 0x4c40b6811b0073 0x76200fc01f006e)) (q (w 0x109442b403784c2 0x272a04cc55700c3 0xe7c66d80b102b2 0x2644d889050992) (w 0x215a04cc01f10a2 0x26c429489050b6a 0x214a04fc0e110a2 0x1dc2c58bc7087e)))) (q (q (q (w 0x4a417885f7104a 0x2ecc39886c51856 0x11cc23382bf0566 0x176c0008d61108e) (w 0x254c3d6841d0bea 0x2ba418888430036 0x324c04f8557080a 0xce41838c0f0642)) (q (w 0x215c00f87b510a2 0x215a019c0990066 0x155204cc5550a9e 0x27e42b88511062) (w 0x10cc0e140338066 0x17c42f98569039e 0xafc15787450c7e 0x27465a800112a6))) (q (q (w 0x17d442382bd10b6 0x336c035833b10ae 0xcc42681750f6a 0xaf41fb801f0fb2) (w 0x1ac19d8cb510b6 0x5d43da8cdb013a 0x21744a98033109a 0xce00f87d901c2)) (q (w 0x32a41fb406b947a 0x15644d8851705aa 0x21744a988510aaa 0x216c15e801f01c2) (w 0xcc18e833705b2 0x12bc1fb409d8036 0xb6442d809d109a 0x254c18e8337057a)))))) (q (q (q (q (q (w 0x7c3ec80e110ba 0x97442b409d8066 0x1f640ba87b50143 0x7e426806b003e) (w 0xa74149809d0681 0x762035c033181a 0x1ac6708cdf15ba 0x28406a87110a4a)) (q (w 0xa4c14e829b17a2 0x654428831d181a 0x7c04e80330332 0x21440928033147a) (w 0xc94241401f803e 0xfcc60b810a8067 0x10ec06e80e50592 0x73c1ae8459086a))) (q (q (w 0x1cc43ec87f9109e 0x254c15f87510e8a 0x17ec423406b90a6 0x465485f900d6) (w 0x1ac2f98856813b 0x146c1e482f7108e 0x212c04e80011952 0x1404317837d0a2e)) (q (w 0x9cc5dd80610aae 0x1864288d7f0516 0x37402c83110655 0x4cc045816d137a) (w 0x1ae1f5810516f2 0x1acc137812d0741 0xbc06886cf0df2 0xabc08b81150c92)))) (q (q (q (w 0x1b6c00f88450ff2 0xaf401c402f816a 0x34408a402f805e 0xcdc0c582bd0da6) (w 0xbc18383090616 0xc418c84350876 0x7c3fc884f00b2 0xafc3a280b50db6)) (q (w 0x5b45248612805f 0x1f6442d802f01ba 0xfac0828ca90002 0x6c0198992805f) (w 0xbc42e8b4117c2 0x1ed4428806b1086 0x6e654800100c2 0x6c42588510249))) (q (q (w 0xbe66e85548037 0x26c4294841519bd 0x214400d802f805e 0x135c3d688568037) (w 0xa0a018c851069e 0x155c01884051526 0x6c423885115d2 0x32241f9403190a6)) (q (w 0x1d140b881b300da 0xafc06e80e50e62 0xdf4000835d08b2 0x213c4d88a6f02d2) (w 0x125c3ec88510ff2 0x256410340339096 0x214c019803112a6 0xc600d88470bf2))))) (q (q (q (q (w 0xc403b85fd1049 0x1843da801b108e 0x17cc64180008063 0x10142ab885714de) (w 0xafc398854907e6 0xc44a988550756 0x6c42388511096 0x143a018c851024a)) (q (w 0x41c15f80010e8a 0x5bc4a980dd0c26 0x1b403b882502e2 0x1843da84970062) (w 0x27c1f3801b108e 0x107442b401b90a2 0x214400d8dcd152e 0x6e428801b0132))) (q (q (w 0xc66e6862315ad 0x2c52019c517004d 0x16744e586a50bc2 0xe629583250aaa) (w 0x108a030c50706d5 0x67c22e406b8252 0x11344f182848133 0x9a40158d330fc2)) (q (w 0x2cb407082bd0fb6 0x2763f3831b0056 0xa1402c826910c9 0x28668a8866813f) (w 0xac0b986a91aba 0x34b42508866815f 0xacc3828a6d013e 0x55c07080e7015e)))) (q (q (q (w 0x2dc04e802b064a 0x276280852b0a42 0x2a4011839f0915 0xa1406e8a8e8047) (w 0x265418d896b04d2 0x7e42978d710832 0xaf4290852d1412 0x202a04fcb2d047a)) (q (w 0x29040b880af8c5a 0x2a3c60380ae8163 0x7e4297852b0162 0x27c290852d1412) (w 0x2be04e802b01c2 0x23043f381750f89 0x1343a983748163 0x2c405781311596))) (q (q (w 0x14ac5048b2d013e 0xac0708325013a 0x27e0808c50813b 0xc4c07786550179) (w 0x1a143b740af828a 0x8c406383b88163 0x360a065c2ff0bd2 0x2df4181841100ba)) (q (w 0x9fc4268045057a 0x29cc549885b0eba 0x18fc186801f092e 0x32c2f4824b06d2) (w 0x2be42b4827d10a2 0x17603984fb0a02 0x215c3da82550155 0x8da055c851081a))))))) (q (q (q (q (q (q (w 0x2ae00f80ab07e2 0x144055801b1099 0xd5c1ca884700ae 0xd9c16882f5133e) (w 0x14041d283a300ba 0x13ec1298af906aa 0x92c186807304fa 0x21442b480cb0bd2)) (q (w 0x32c0398a3880a3 0x52c028405d90a2 0x29cc1b3844b133e 0x17a4125807315f2) (w 0x32a028c8510196 0x9fa055c8510292 0xb0c03980510a42 0xda028c05d0156))) (q (q (w 0x1ddc42b40378c7e 0x14041fa405180a2 0xd601a811e80bb 0x11f2055c6451195) (w 0x1c5400940d38872 0x50c0a3896a81ab 0x1134345847c81af 0x36613484390846)) (q (w 0x65c0ce835b0949 0x14544cc40e18336 0x3be25d876a81cb 0x96a07ac26108fd) (w 0x42e0ce847f0dee 0xcd208cc2df13f1 0xa1c5ac855f0866 0xd3432083f7092e)))) (q (q (q (w 0x23541b888230a7e 0x23642f98ba70be2 0x19940ce81970336 0x46c07a82a68237) (w 0x2e9c0d582b30e0a 0x6740cb819b0be6 0x17dc009802b10a2 0x9041e940f591b2)) (q (w 0x1f1421480770c32 0x15f42bd8351069a 0x2e9c29f802b10a2 0x6740cd81970be6) (w 0x23641f585f7106a 0x238415e80f48237 0x20d41978119174a 0x214446c83eb0bee))) (q (q (w 0x21aa08cc11b0056 0x6e443e83390622 0x15e415e82a704c2 0x46c12e81ab0afe) (w 0x17cc5d382b30e0a 0xcbc0ce81970336 0x214446c85f7106a 0xb1c07a411b8056)) (q (w 0x4643f3811b1426 0xfac2fb8835065e 0x3d646c802b10a2 0x223408cc5f511b1) (w 0x39c40340f581ea 0xaf417082ab0c0e 0x21440cd8197033a 0xac07a88c101c2))))) (q (q (q (q (w 0x2bc4c6411b8fce 0x1894134886b0292 0x1e0c2af864103ee 0xac0708851056a) (w 0x17c408c8a4311aa 0x2304072882311b2 0x6740cd819701ea 0x9840a4899c815f)) (q (w 0x15e405781b90216 0xacc38281ab0afe 0xac070801310a2 0xac6b9810a815f) (w 0x1f9c1b680ac81cb 0x21ac24b84bb100a 0x8741ab81eb052e 0xf942af83291142))) (q (q (w 0x17c446a80af01ca 0xd4c0cd8197033a 0x236415d8a670356 0x2304070801310a2) (w 0x464446802b01ea 0x256c08d40af8cca 0xacc38280af1426 0x38400988510356)) (q (w 0x2be01580f51182 0x2bc46885f311b1 0x267a057c8d90bee 0x9403682e50056) (w 0x2e9a070ca83010e 0x1ce40f580e10bfe 0x63418288370bf6 0x314c0c2818f0322)))) (q (q (q (w 0x32401280871506 0x39618a82be81c3 0x26340ff819903ed 0x11a461540bd817a) (w 0x127c52f40f5869e 0xc644d782ad19ee 0xacc13087450e0a 0x4c2b482cf057e)) (q (w 0x180c2ff85fb128a 0xd2c00083eb020a 0xad41348c968217 0x1ce438e896b0abe) (w 0xf2208dc99f0233 0x264a08fc4030f1a 0x2bc21e855908d2 0x2bc55b89928243))) (q (q (w 0x155c54f8bcc824f 0x32408689470ab2 0x12142ac4145815e 0x13bc08f4147824e) (w 0x2b7a08fc4030aa6 0x47c5e6846709de 0xc045802d0806 0x49c0648147028a)) (q (w 0x47e01585fb015e 0x114a093c46b1289 0xf220a2c34f076e 0x51404585fb0f46) (w 0xac064810d1876 0x267c4c68118828f 0x13d42ff88210c06 0xfac0828073077e)))))) (q (q (q (q (q (w 0x41c01580c90866 0x4240f68c448297 0xad44b4890f0d4a 0xf641ed863f160e) (w 0x6241e48c650372 0x20843af899f031a 0x10cc1f58105013e 0xe94015811f0192)) (q (w 0x4260a58485020e 0x4240aac0870f65 0x52c2428489052e 0x5541e44109828e) (w 0x52c084834f02ab 0x113a084c5fb028e 0x8840c7818d0322 0x3cc06483bd0782))) (q (q (w 0x51e057810901ee 0x42407b814502a9 0x24ca0a5c1470192 0x2804036896b0daa) (w 0x414301801302de 0xacc14386f507d6 0x314c0c8873908ea 0x202c0c2818f031a)) (q (w 0x51c0a583bf09ea 0x42407b80f30002 0x32406e83eb020a 0x5ba084c02b023e) (w 0x9a43c8414781c2 0x51e09a81468297 0x114c1a585ff06f1 0x51c0648489005a)))) (q (q (q (w 0x5660648ab482ab 0x42e229846b0215 0x31d40ac81070bea 0x47c064843301ba) (w 0x5660a38bb50056 0x27c632806112d1 0x47c1f5810518ea 0x17ec5d78221020e)) (q (w 0x11a41a781b70bea 0x3240a3815903f2 0x21c05e811a82b7 0x56c202840302ce) (w 0xfac08285ff0bf6 0x554301802b0866 0x56411081070212 0x3d205ec0c9028e))) (q (q (w 0x59c316821908da 0x47c40580bd0106 0x13d40b740f58192 0x18b40c68abe8213) (w 0x51407b8107013e 0x16c1e4834907ba 0x47c06483ff02de 0x114a02dc5fb017a)) (q (w 0x122401683790696 0x18b41e1402d8192 0x15a405e80f518a6 0x262404185fb0bfe) (w 0x47c1f580c9004a 0x16c0168403010e 0x59c070402d8bfe 0x1224072800080b7))))) (q (q (q (q (w 0x41402d840306ae 0xac21980dd07d6 0x16c1ff810880b7 0x49c209402d805a) (w 0x42a02dc0af082e 0x3862fa84330442 0x46402d82d306c5 0x208404f862d0322)) (q (w 0x3dc08381310266 0x5bc0a38bb501c2 0x17d42b4802d07fa 0x2f400f85ff0bf6) (w 0x10cc064811f0056 0xb606e83eb020a 0x9a02dc0af170d 0x2bc14540bd83f2))) (q (q (w 0xacc0b28c4c81c3 0x2bc4c940f5844e 0x4260578aec820b 0x2732085c0af1525) (w 0x2bc0064119815e 0x2e057800a801b 0x29ca003c0af000d 0x2bc3d6411b815e)) (q (w 0x49e05785da823f 0x2dca0a2c0af1635 0x2bc4064147815e 0x566057897882ab) (w 0x287a0adc0af083d 0x2bc547415d815e 0x58605783b882bf 0x35fa0b2c0af1b99)))) (q (q (q (w 0x2bc3bd416b815e 0x65e057851e832b 0x2a7a0cdc0af0581 0x2bc537419d815e) (w 0x70e05789b0836f 0x24020ebc0af089d 0x2bc6be41f9815e 0x866057891683ff)) (q (w 0x337a078c0af01e1 0x2bc4b9421b815e 0x8860578d12843b 0x182211bc0af04e9) (w 0x2bc1b9423d815e 0x94e057859e8497 0x9ca109c0af0425 0x2bc3484255815e))) (q (q (w 0x96e057865c84b3 0x1312137c0af081d 0x2bc2844273815e 0x9f60578d9684eb) (w 0x30a13fc0af056d 0x2bc03140c3815e 0xa0e057869880c7 0x153a145c0af094d)) (q (w 0x2bc24a4297815e 0x49605781248537 0xc2153c0af15ad 0x2bc01c4031815e) (w 0xbe057802e8073 0x338a065c0af0195 0xa4c0d340af815e 0x49a15bc3370eee)))))))) (q (q (q (q (q (q (q (w 0x49e1a783490386 0x7ac11385f314bd 0x2314120824f0026 0xb06433802b02e6) (w 0xb320f2c0e703c9 0x69a161c3070252 0x87c13082690eee 0x1dc419d8307064a)) (q (w 0x5cc46280130672 0xb042fb802b109a 0xb06463817390ce 0xe02167c5f7118d) (w 0x2474103412b8256 0x20a419781ab0b1e 0xcfc2f9887f0bee 0x2112168c881068a))) (q (q (w 0x27ea168c2d10056 0x11f414280590c7e 0x41c080896885b3 0x282420c81bc85e3) (w 0xbd65048cee837b 0x23ea108c2110329 0x2d9a17bc4790efa 0xbfe16885050a06)) (q (w 0x1aca181cafd0215 0x1e6168807b00f2 0x2042182c42d10cd 0xc360bd8181140a) (w 0x582189c2d11761 0x23a0b0c1430202 0xce4534823907fe 0x23ec12283070f46)))) (q (q (q (w 0x1431f81fb00ea 0x13ec28084ff0012 0x5b2122c2290286 0x26cc12281d918a6) (w 0x8a400480050576 0x1eaa122c1690286 0x8a427843159802 0x229c3ca87ed0946)) (q (w 0x1fb4163816911f2 0x23e40b68795018e 0x215c12281610286 0x314c4ea41618056) (w 0x2752002c0050012 0x26140b142298192 0x23bc10f8307040e 0x4c0a18229124e))) (q (q (w 0xac42b826902d2 0x249c0b080131a62 0x5a443881430452 0x58c0a1895082c7) (w 0x16002813e82c7 0x11e41e5416382c6 0x369a114c7ed118e 0x962122c2db05ae)) (q (w 0xa1415e8337085e 0x9a40a1816d01ba 0x144388a2910ae 0x5ba12cc16902c2) (w 0x17e44ff431b811e 0x37406482ad0eda 0x58c0a1800902da 0x215c13482b50d7e))))) (q (q (q (q (w 0x58400288711452 0x160b482590026 0xaac1d384990395 0x1db417d858d08b2) (w 0x1cc444988d711ce 0x1afc103891d057e 0x5a41688857056a 0xafc398812a8287)) (q (w 0x1b8c04c412b82d2 0x23bc35b8ac70762 0x68c11585f90486 0x349c3b681ab0352) (w 0x34b415482ab04c6 0x1bd442b88d71032 0xb440b482b30e0a 0x231c0ba82f68133))) (q (q (w 0xb1c59688f90062 0x4c0368099057a 0x5c3e5808d02de 0x40400288b70fda) (w 0x37406280ff10ae 0x2360b48233140e 0x2c641f0820d0bb9 0xb2409684df0ef2)) (q (w 0xc4c4778d310e32 0x17e421a835906be 0x50c2a085a70086 0x235c40c88c708f2) (w 0x1d5c44982e30fda 0xafc3a88745016a 0x229c2cb82070eea 0x10e0b482d10546)))) (q (q (q (w 0x347c1c9863f03b1 0x10c12a88f9058e 0x324063806d0026 0x2cc0b6816f1ade) (w 0x1e3c097808d0fda 0x22dc15f8745016a 0x28244538597000a 0x4e0b482a30466)) (q (w 0x3432021c1690451 0x26fc0f786e3033e 0x4ac47784090626 0xd640da84350bf2) (w 0x2db4174831908b2 0x1d1444988d71032 0x22dc1038775057e 0x59204cc16905a2))) (q (q (w 0x126c47c812b080a 0x5bc03680990946 0x165c00987cb0086 0x20640598a09114e) (w 0x22dc11987ed11ae 0x4bc0468893000a 0x792002c5230546 0x21c2009c1690356)) (q (w 0x155a002c005103e 0x10aa021c21b0a4e 0x3484124815b020a 0xb7c12385591576) (w 0x14bc4b2408d899a 0x2ce0b4822c8133 0xaaa062c1690455 0x5a415640c782d2)))))) (q (q (q (q (q (w 0x3fe0b4827a8193 0x1df2082c16907ed 0x5a4142412b82d2 0x56e0b4828e8287) (w 0xaba05ac1690169 0x5a4159416382d2 0x7be0b482b48397 0xafa114c1690575)) (q (w 0x5a4103422b82d2 0x8b616886ba840f 0xd1a0e2c2d10389 0xb444df424385a2) (w 0x92616886b2848f 0xc3a12cc16905e5 0xb440d2426382d2 0x9ee0b4836a834b))) (q (q (w 0x1662142c2d107f1 0xb44563428f82d2 0x89e0b482268547 0x2992154c1690a65) (w 0x5a40a742ab85a2 0xab60b4844c829f 0x2582157c1691161 0x5a420d42b382d2)) (q (w 0xaee0b48458856b 0x11d215fc16908b9 0x5a405642c982d2 0xba60b48470815b) (w 0x121a138c2d104e1 0xd82179c2d102d2 0xb4415c42f785a2 0x5a424842b982d2)))) (q (q (q (w 0xb440b481da85f7 0xc3e0b4837e83b7 0xb4616881690959 0x12d2189c1690795) (w 0x5a424e431982d2 0xcae0b484d48653 0x39207ac16901e9 0x5a427540e582d2)) (q (w 0x1660b48058865f 0x13c2030c16900c1 0x5a4512433582d2 0x3660b480d8867f) (w 0xb620f2c16903c9 0x5a406942d982d2 0x5a6083816c81a7 0xde0b180370285))) (q (q (w 0x258a0b1c02b19b1 0x2f456e43418056 0xd1601589ca817b 0x1bc2057c0af0a99) (w 0xa5c13e43478056 0x26004837484fb 0x91a14bc07309f5 0x187c1e743498492)) (q (w 0x39c05681430456 0xebc4a0434b858e 0x1f1c0ba87e8869b 0x5f42f18212869f) (w 0xc94673804106de 0x3a109cb2d03aa 0x103415740a5814a 0x8d40ee83a886a3))))) (q (q (q (q (w 0xce451e830705c2 0x10343d7825d0676 0x1d6c3cc823b080a 0x141c3f6822b016a) (w 0x7ca0eec7f30fc2 0x215a0f9c7ed036a 0xf3413d4353919a 0x8ac398840706ee)) (q (w 0xad628382b486ab 0xc743fa877706c5 0xd121acc02b1412 0xade6b98359056e) (w 0x1b5c6b884191035 0x20221acca090476 0x35c420c89690a0e 0x1f3a1adca091066))) (q (q (w 0xd6c1ac84af037a 0x2d43ab8175056e 0x32c02b8188856f 0x1e8c21b8d7309fe) (w 0x2844039802b026a 0x2f215bc2b706bf 0x6bc1b281d906be 0xc9416983410906)) (q (w 0xadc5048b2d02ae 0xade1b282d2835f 0x27604e8361965a 0x1f3c1a184af0159) (w 0x12bc32080ac8687 0x10646b881bd12d2 0x7c504809d0686 0x6be0d781750056)))) (q (q (q (w 0x12bc163832f006d 0x6f44b580dd005a 0x28246b58419163a 0x18b452441bd98ea) (w 0x31d40de800f801e 0xac00f81751412 0x14c406a41af835e 0x29a403a81d88687)) (q (w 0x108c0d8814286cf 0x54401e41b184d2 0x371c0d883670672 0xb408081290682) (w 0x106458e816f01ba 0x3a01ec2e30106 0x5ba007ca0918ea 0x20c20c803d12e2))) (q (q (w 0x5d4015801f001e 0x4cc5b8400f835e 0x339c6008195106e 0x11da171c1af1b8e) (w 0x29a204dc3390136 0x824151436799ce 0x31c06281a90346 0x1c1409682eb046a)) (q (w 0x50c16887990dea 0x20241ad80b50396 0xcec15e832f06be 0xc1c192896906ce) (w 0x37403680d50136 0x339c0b6816f1ade 0x10645048d710e36 0x44460f83588137))))))) (q (q (q (q (q (q (w 0xa5421181b1060e 0xac00f814f0866 0x369a062c0b50eae 0x2024062835b0082) (w 0x33f404d8129026a 0x28246008d7102aa 0x5d4015801f19ce 0xb8c6e38419001e)) (q (w 0x2b2c316400f835e 0x352c3ef40c582e2 0x339c3e581119716 0x3e0ba81af001e) (w 0x7620aac433029d 0x1b220d7c29d0526 0x35425580b307a6 0x93c1448105042e))) (q (q (w 0xce41a282bd0482 0xc1c10687ed066e 0x3764320828f056a 0x1f943f8809d0fe6) (w 0x2d43c787e10fa6 0xac00f81cb0dea 0x160c24b823a813b 0x1034192805b1bb2)) (q (w 0x31d402987dd0012 0x274673837b014a 0x14fc0d080b50eae 0x31403687af1412) (w 0x2204ec00f09a6 0x34dc052832100a6 0x31450485830f16 0x7660078ce709a6)))) (q (q (q (w 0x22e63a808b0149 0x8ec3ab874903e9 0x54404c87e11bb2 0x5b421983370252) (w 0x2943168c0702ba 0x46c06d8bb300d2 0x339c0ec84970966 0x14fc0d0809d004e)) (q (w 0x31404587dd081a 0x3c26987af1412 0x2ecc4a7848a8133 0x2941ab804d00a6) (w 0x125c398878b0702 0x2641b081dd0456 0x22c3ee8027081a 0x1ebc062806d013a))) (q (q (w 0x3c0d08a0909a6 0x1f8a007c02b0a7e 0x2824274408b8712 0x27601383608133) (w 0x4cc052ca510581 0x3c05240c5801e 0x5bc04f805516e2 0x3e00780c502da)) (q (w 0x27e0fc819b0605 0xa6a052c0e1001d 0x155457485570962 0x5bc0438057073a) (w 0xa7a043c00f0262 0x239a062c4b1036e 0x46e15980db8356 0x145c0a8c2d50385))))) (q (q (q (q (w 0x3142aa855902bb 0x5bc026800f010e 0xbdc438404d8262 0x634520806d0166) (w 0x88c19d89bb0482 0xa8a043c1cb0dea 0xbbc1f081e303d2 0x21c40cdc1cb0d8a)) (q (w 0xb840e0818d0022 0xc1c01583c5010e 0x2d43c78223058a 0x440e0819a810f) (w 0x21d446f8d050023 0xc7419080870e4a 0xa6c1628129060e 0x42c0db825b024e))) (q (q (w 0x125c25884b70972 0x175a043ca090446 0x123418382f1051e 0x2f41c78397058a) (w 0x70c01985170232 0x15645a085010a4a 0x282401780870aaa 0x3c015801f009a)) (q (w 0xc6a026c0a50446 0xbf4004408782d2 0xbc19b808f00aa 0x2de409983111252) (w 0x1340528223001e 0x1564c1881a809b 0x33cc504810b024e 0x15640ae8032814b)))) (q (q (q (w 0xce01780a50aaa 0x3e02680d5001e 0xfea026c3030aa9 0x15642aa828b0242) (w 0x4f469640a58976 0xd400340bd820a 0x62a003c0fb04a6 0x15cc0e54035850a)) (q (w 0x9a07dc8c510ce 0x51a08cc08f0996 0x3c4a684010a5e 0x5242b680ca8243) (w 0xac09080270232 0x3c4a5894d00a6 0x49e11c86e08243 0x206a09ec2531659))) (q (q (w 0x17ec2ff85690462 0x49c09e808f0bea 0x2534029812112fe 0x108a090c00f1296) (w 0x1c744b583d317ae 0x6140fb85ff0e6e 0x322a0a3c0d50056 0x3040068a1905b6)) (q (w 0x1b45428146801b 0x252c094894d00a6 0x30409e808e8183 0x253402980f7001a) (w 0x57a060c97f1296 0x7c06083270a5e 0x2f9c07b894b0056 0x25340938121001e)))))) (q (q (q (q (q (w 0xf4c38e4121801e 0x1ce419c85f90482 0x9a42118391060e 0xaf42a18202824f) (w 0x2d4596814f0f1e 0x10cc31f8d050bbe 0xcf404f818d1b36 0x49c2f482950372)) (q (w 0x340c4896b0502 0x1064058890701aa 0x7c5f381210562 0x14c03680f70056) (w 0x3c4a58129129a 0x53c21982948163 0x366c28381218312 0x61c0c6880b0bd2))) (q (q (w 0x14c006818912d2 0x18c20c894b0252 0x49e60080f7129a 0xd8a051c22f0145) (w 0x1a209ec189030e 0x2e2c0c989bb023a 0x49c08c80290212 0x3dc524894b00a6)) (q (w 0xa64a6878b0112 0x1c129814d066d 0x4ea003c94b0052 0x782014c337029a) (w 0xa416f893702aa 0x202c2f48d9b0a0e 0x6244b48187031a 0x4a44a68053001a)))) (q (q (q (w 0x49c05284471296 0x3c058800701ee 0x34119818e801b 0x252c4a68053000e) (w 0x3a006c00f0162 0x632006c00d17f2 0x252c4a680530466 0xa40a68a2a80d3)) (q (w 0xcdc19d894d00d2 0x3a034c94b01ee 0x3c404240898466 0x2abc07080ef005e) (w 0x1d343c8402f81ee 0x125c082408583ea 0x141c0428433091e 0x25ac134802f1016))) (q (q (w 0x4a4557859b1012 0xb7c3928969057a 0x7c058800d00d2 0x253402980890056) (w 0xbe00780f71296 0x2532034c9350439 0x34017814106f6 0x904228400d801e)) (q (w 0x15540a88026801f 0x312017c10b054e 0x19625d813100ca 0x86a042c0051035) (w 0x6145b8402f805e 0x18c409981071ae2 0xd0409040898f0e 0x282409a88090252))))) (q (q (q (q (w 0x6f2058c4191ae2 0x267c3af80f7007a 0x64409e403d85ea 0xcbc065802706c2) (w 0x25ac4cf8725058e 0xd6c05840c58312 0x4d40d882f30426 0x244062809b0252)) (q (w 0x1d7c07b80dd0e36 0x25ac01e82f5133e 0x2c66b884191412 0x8840b3824d047d) (w 0x339c6e3809b01aa 0x1d7c01e80c50162 0x267c04880dd01ee 0x35c40c2896b05ea))) (q (q (w 0xf660084191412 0x12c1f0820b00bd 0x1b3411681e9075a 0xd540ed80e301be) (w 0x108c093404b8456 0x29a419c8307064a 0xb4402584d317f2 0xbd44cf8091001a)) (q (w 0x28246b881790e36 0x200c40480d50832 0x4a409a806d0102 0xf40b68171163a) (w 0x10645048d7112d6 0x12e0448099007b 0xe0202fc5e10519 0x8c5604089876a)))) (q (q (q (w 0x24621b838c8047 0x34e2012c0251145 0x266190831d17aa 0x264199825d11dd) (w 0xb5c6b18d388137 0x26604c82cb0136 0x239404dc5f311dd 0x5c44880b18576)) (q (w 0x39c29f8ccb025e 0xac42a800d016e 0x5ba00bc0990fd6 0x2952012c16d004a) (w 0x185469c823b09b6 0x7541288331080a 0x5c2053c0a70152 0x1ce403f80a70042))) (q (q (w 0x8ac3ad80250262 0x5c04888b500b2 0x2dc015885501ce 0x1fac29f800d1996) (w 0x2e9447740178132 0xcd200bc0170043 0x50c47982610696 0x215407382bd19aa)) (q (w 0x5c03380210056 0x8ac3a285410866 0x14fc04c87eb1996 0x340158855016e) (w 0x34e405f88ee802f 0x1fac19b831d0642 0x8600b87c902ea 0x23ba012c6490069))))))))) (q (q (q (q (q (q (q (q (w 0xb6c16b8d391716 0x1f240ba87eb0042 0x118469c4017802e 0x1ce2010c0bf17ce) (w 0x8452a87950b52 0x103444888ef150a 0x1f2400b826301fe 0xa8469c40358132)) (q (w 0x19e19b867f0b06 0x14e02980cd0e71 0x2fc419b821500cd 0x1e2c029406785be) (w 0x22944a6876b1296 0x125c03388f3093e 0x17dc4774035806a 0x19e2fa88ee80a7))) (q (q (w 0x229466580e70161 0x1fac01588550a7e 0x1fe0338891006a 0x44c116827115c1) (w 0x21f406480e301be 0x32c0d5842704d2 0x234c40a856911ca 0x1fac0158855002e)) (q (w 0x1fc4488665006a 0x2d43ab8d7310de 0x35403381cb0e0a 0x22048c09b00a6) (w 0x64c004c05b0262 0x1e9c4774099806a 0x26e00b80ff092e 0x34e404d8b2d14a9)))) (q (q (q (w 0x246048809919aa 0x103418981070111 0x28243e4873900ee 0x1cc467380910096) (w 0x19c448807f0456 0x35401a87eb0a7e 0x4ac47a406780a6 0x23cc257801705a6)) (q (w 0x1fe01a87eb00ce 0x190414b82f90219 0x1e3c08181ed0a02 0xb4c47a80b50eae) (w 0x22d409a843702da 0xac42a801700fe 0x1fac03388f3095e 0x2e41f0407f806a))) (q (q (w 0x1b440f180d10286 0x71412180250d16 0xe1c1e88465039a 0x2ec08181ed041e) (w 0x1d5c3c78115022e 0x2d425782c70db6 0x5c469881509ba 0x19c479805301aa)) (q (w 0xac42a80350fd6 0xbfa012c07f0512 0x7b4107838b065e 0x1e3c08b81370206) (w 0x22d405a86db0eae 0xb1c00b88d3004a 0x23cc257802b10aa 0xa2401a87eb00ce))))) (q (q (q (q (w 0x1904022402580fe 0x4cc47a8a5504ee 0x2154163801702ae 0x19c47984af0056) (w 0x21bc03f80350fd6 0x4fc1308142808b 0xb1c012886f008a 0xd43f5806711e6)) (q (w 0x2242012c02b10aa 0x4c439c87590626 0x2824025816d0f92 0x9406e80e7114a) (w 0x12bc01588550a7e 0xd43f5806711e6 0x11c02482be804b 0x3241308224806b))) (q (q (w 0xd82022c1ab0d7a 0x1cd412340478a02 0xa94285840b09ce 0x3fc131874112b2) (w 0x7ba024c1ef040e 0x5f419c404b8e82 0xc1c03540538646 0x28741a980ec80cf)) (q (w 0x8b43b1406b8452 0xf1446f407f8ac6 0x219c0e481368113 0x2660f888f88123) (w 0xb2204dc60101a9 0xbac06440a78252 0x8dc5998bc48153 0x2f12058c5150506)))) (q (q (q (w 0x17642e240b984de 0x8242e240bb83ce 0x3c43f440c583ce 0x239a070c8c301bf) (w 0xca469f40e383be 0x21da076cd391b36 0x2d62077c86500c2 0xfa2081c4450966)) (q (w 0x54c0ce4105897a 0x4dc45b41078aaa 0x42e16780d48213 0x5e499801701f5) (w 0x67207dc34b0fb5 0x41e08382750992 0x44e2ab8ae90855 0x13f2012c0251189))) (q (q (w 0x45e29089d117da 0xb9203fc18100fd 0x87a054c1ab0152 0x2e9a08cc2650612) (w 0x120401c411d9716 0x2182090c02b0a56 0x12c4368865123e 0x1f6c0f288748097)) (q (w 0xa6417041278356 0xcec19c852b0e5e 0xac212825d002a 0x9ea00ac27d01e2) (w 0x944394412f8a02 0x31c15e833b04ae 0x4ce30180d48263 0xcda09dc5f510e1)))))) (q (q (q (q (q (w 0x4a4183816d0c52 0x6613484ed0032 0x72c36287050276 0x17ec30180d5004a) (w 0xcdc033816c8277 0x21f406482bd01ba 0x24443b406784d2 0xb41cc409190ca)) (q (w 0xb60b781710462 0x17d4016806d0235 0xac2b4860301aa 0x4ec2fd81cb0dea) (w 0x115406783408193 0x17fc06440cf867a 0x352c22b811c8237 0x22cc09b88e7092e))) (q (q (w 0x198441b411d91da 0x4dc24b842d08ae 0x4de6a5886510ee 0x9040b782c30671) (w 0x1bd419f822700da 0xd1209dc1eb0396 0x2cb41928365048a 0x46c2fa8522827f)) (q (w 0x31458882048283 0x50e21b871c818b 0x25ac0a3c1ab00cd 0x71c09741498e3a) (w 0x19a097cbcb0e76 0x17f406a887101b6 0x35206dc1cb0e0a 0x17c406d414d8bfa)))) (q (q (q (w 0x53e1bd8a4081b7 0x4040b680cd18b5 0x72c382814f0292 0x1a40cc81fc819b) (w 0x25a403088088203 0x60c1ad8a09081a 0x33606680d48293 0xac4328a0300cd)) (q (w 0x1820a7c1cb0e0a 0x173c06b4151881a 0x42447d415382da 0x2ae04c80ab093e) (w 0x15843b18d690179 0x18941858433016e 0x190418c879101a6 0x72c38282690b02))) (q (q (w 0x36a05ec1ef0f06 0x2d7c02a40d38bf2 0x1c14438801901aa 0x34c01281cb0d8a) (w 0xce411c817080ab 0x108c0d8830701ba 0x18145af83c70252 0x34c521805510e2)) (q (w 0x260c04240558282 0x37409481b0810b 0x3540428b9f0dd2 0x1b1438288710032) (w 0x15403580250396 0x26a02ac0d30056 0x1b1438280858032 0x15443880db8396))))) (q (q (q (q (w 0x35a02ac0d3004a 0x556508870f1306 0x199c1ea8a81048d 0x1e0c131827b08c6) (w 0x55e1148a6703de 0x1edc2e1825d0751 0x55c202840d07da 0x3542708a470b42)) (q (w 0x1d9401584dd02aa 0x21a41148a6703de 0x1d6c59384c710da 0x3020aac47b0456) (w 0x14041928c1f17f2 0x98c13d80ef1b5e 0x3c30c40c182e6 0x1684060840507de))) (q (q (w 0x17dc06a84e1148e 0x21941d585c30baa 0x1bd4012802b02aa 0x299c0f787650396) (w 0x21b443081730452 0x2192007c875098e 0x96406a80dd02a6 0x2dc0e483e503be)) (q (w 0x21844368875001e 0x5cc1158745004a 0x3062fb80d4801f 0x1c14012800f0032) (w 0x1eda007c1cb0d8a 0x2f2c24b87db0626 0x35c4b5826b1296 0x218421b8a110206)))) (q (q (q (w 0x141c1f782b881af 0x41406b886501de 0x138452380b70b42 0x21b4263887707ca) (w 0xac43487fd10c2 0x17dc06a80410eca 0x17dc06a801903de 0x1c14362800f02e6)) (q (w 0x5042f980250396 0x224a007c05501a6 0xc5c0e340558282 0x8ac3a2832b01c6) (w 0x206c2658a4081a7 0x4fa06bc12f02c2 0x35c077c02712fe 0x109c1a441038282))) (q (q (w 0x101c07480eb08be 0x239c04481b310e2 0xcac04c80e3061a 0x2d43c78745093e) (w 0x1d6c59381ef0eca 0xf40e340e38456 0x22dc47d80e980c2 0x2dc06b8103020b)) (q (w 0x5042fe80d501c6 0xd8202ac055001e 0x3414081cb2d05b6 0x23e209fc48112fe) (w 0x324a02ac8c700aa 0x34941b78bdf007e 0x10dc0c4403f819e 0x200a0a9c0cb1422))))))) (q (q (q (q (q (q (w 0xb220aac795086e 0x33143ee80e7026a 0x4bc0a980b702aa 0x160c38341558056) (w 0x18424b81c708ae 0x22640aa88870212 0xf4a084c22b0eb6 0x50c5f882411316)) (q (w 0x169c3f641438f2a 0x239c115874506ba 0x4bc06b80b70286 0xfc08485fd01aa) (w 0x35e0a0800f00aa 0x1fc075804501c9 0xd7435e842705d2 0x72c38285bf0356))) (q (q (w 0x239c022c1ef0eca 0x35c4388105016e 0x17f406a81410212 0x231c0078055007e) (w 0x60c0f840558bf2 0x17c402a40d7912e 0x2c34280842080ab 0x15a412584c301ee)) (q (w 0x352082c0cb00e6 0x3d2069c0d301c6 0x34c47c40e38482 0x206a069c0b71126) (w 0x3d60e38ce51796 0x140407a832b027d 0x3d6115875b0132 0x21c42cb80a70599)))) (q (q (q (w 0x3d465a8345060e 0x2dc069860101aa 0xac115875b020a 0x29e52181d3004a) (w 0xd0405380530271 0x1540e981411486 0x40c0eb40a7801e 0x2dc04c850112fe)) (q (w 0x74c115875b01de 0x16440298d2a8133 0x14e06781fb007e 0x14c0a080a70131) (w 0xb4a04cc00f00aa 0x26446340a797aa 0x2f2c07b805c8133 0x54c2b4824b0776))) (q (q (w 0x8ac3ad80cb00e6 0x33e180826280e7 0x71c5e584371035 0xac5218073019e) (w 0x1ce00780550282 0x8e4438893301a9 0x5b40868bf10482 0x1e8c21b813500da)) (q (w 0x33e0e586f50056 0x1cc1af8a43004a 0x1ce02a800f0282 0x34e44c80e9110d) (w 0xeac4858c251631 0x34c47d88b70256 0x1d443ad80ab016e 0xa2055c0250456))))) (q (q (q (q (w 0xb7c4a580f7000e 0x1aac0a4402999ce 0x125c2c180290012 0xf40e3826304f6) (w 0x29a45f8400999ce 0x125c2c18da68053 0x85401481c704c6 0x339c16f8bf1066e)) (q (w 0x1c418a81c68053 0x339c00480b70052 0x1cc055822b0eb6 0x26402a800f0282) (w 0x4c06a4009918e 0x34fc05f85f70fba 0x223c0f885010902 0x8ac3ad80b7112e))) (q (q (w 0xac06581cb0e0a 0x1042f984610ad2 0x1c60d5813a8053 0x17dc41b8ba701aa) (w 0x1ce23080bf17ce 0x32d40e784330731 0x8ac3a2802900e6 0xac06580b71486)) (q (w 0x17cc2b48041004a 0x21846a0813a8053 0x10404e40998056 0x3fa04ec5f300e6) (w 0x1cc04e8cb5008e 0x17cc02080250052 0x2fc5fc82868053 0x5b406e810d0592)))) (q (q (q (w 0x10dc0158b8b026a 0x1b417d4047816e 0x2765c587a3174e 0x6e406a80750132) (w 0x2dc0238d4b0bee 0x17cc1a085690bd2 0x240b980251486 0x2ae0a0800f00aa)) (q (w 0x1c2fb800b011d 0x110c05f894d17f2 0x8ac3ad8b8b007a 0x208c0958d9a800f) (w 0x2e2c05f8bf9050e 0x73c2718a028017 0x3542f9813b059a 0x307c07f83070bee))) (q (q (w 0x35c0058443196a 0x8ac3a2875b0122 0x2dc0b980250056 0x1e0b98029000e) (w 0x34fc41181511b35 0x2e2c01e8ce70222 0x6ac08e400b9a96 0x1d6c06a81370276)) (q (w 0x17cc11585f70016 0x5cc01480ab000e 0x50402a80250012 0xac42b8007801e) (w 0x2e09580488013 0xc4a007c5f10011 0x307c3ec87b5095e 0x216c5968325187e)))))) (q (q (q (q (q (w 0x2134291804108c2 0xac0a08007108e 0x9b46a683908053 0xd3409d8119034a) (w 0x214c27280d50176 0xac42785f30bee 0x8a453381ef0f06 0x210c014885d0012)) (q (w 0x1c0078025108e 0xd82004c02b0282 0xc9461f8c1f00ba 0x1184115875b165a) (w 0x148c015884d0082 0x58c5f887d88053 0x6e400580750942 0x11c429856906ba))) (q (q (w 0x290c05b85f30682 0x211c426884f00a2 0x24014885d0a46 0xac0a08007001e) (w 0x5b46e388388013 0x103409487b5068e 0xeac09580611632 0x8ac3a880091096)) (q (w 0x148c0128847109a 0x504007802910ba 0x1122003c02b000e 0x2bc2aa400997ce) (w 0x14ac15b400b8a2a 0x260908009165a 0x2c405c400f800e 0x646ac80668053)))) (q (q (q (w 0xf60e586c50e0a 0x180c06a804790e2 0x10c34d82e68093 0x56413783450aae) (w 0xa4024829103a6 0xcc03540298ad2 0xac058804701aa 0x26ac0dd8da68087)) (q (w 0x4ec33e82b28093 0x9fa028c1cb0dea 0xbb402f405584e6 0x41c28a800b0226) (w 0x15541cb827e8017 0x17669a84b9013e 0xee266803b0aa9 0x48c53185fd00d1))) (q (q (w 0xab202fc1130bc2 0x19a40a780618252 0x17c28085fd01aa 0x8f402e80b70016) (w 0x154061803b028a 0x167411e805d0016 0x3e003800f0017 0x1fc04a80eb0039)) (q (w 0x109c35e8bc707a6 0x224c0da81ad0f96 0x72c38281ab05d2 0x7bc3b2822b0e62) (w 0xaec075807e803b 0x1a02ac4270d7a 0x4c3f6405d824a 0x124c1c7842a80bf))))) (q (q (q (q (w 0x3dc25d8abb0ab2 0x8c4be85d280d3 0x1f462a8327009e 0x3dc001804d15a2) (w 0xb1c43a4003973e 0x23b2011c067018e 0x6ac67b886d0632 0xc16283070046)) (q (w 0x2e7c06e80f70116 0x3540668101029e 0x1c1429f802b0066 0x23b2001c2670396) (w 0x21b447589e90296 0x13e0a388708047 0x8c03ac5fd01aa 0x72c3828003016e))) (q (q (w 0x622001c1ef0f06 0x1940948cfd0022 0xa7c2e980a30642 0x3f418388710112) (w 0x12c44be83e307ae 0x2941628113092e 0x155c55e80d50202 0x9c2fe804d0aaa)) (q (w 0x4600180b50f1e 0xc2df816b0039 0x4405b80d510e2 0x17403ec5fd11ce) (w 0x22e2fd8007001e 0x146c2ae85ef0b29 0xac00e86bd1802 0x7bc3b288710b7e)))) (q (q (q (w 0x23e05b8893159a 0x92403c812d05a1 0x4540d480d10d9e 0x79421d84350c92) (w 0x73c05680e7058e 0x22cc47682790fd2 0xc3404788cf11d6 0x404438808b1126)) (q (w 0x4405b85fd01aa 0x1d1438287650006 0x8ac0e581ef0dba 0x174003802b0bf6) (w 0x4ec4774011801e 0x21c4473805d8356 0x14203cc60301aa 0x7cc47c40518356))) (q (q (w 0x23e12680d48117 0x13403183270ed5 0x18e03484bb1296 0x206a034c02b00d5) (w 0x2463c4800519e6 0x24406a805d10e1 0xcc034405d91ce 0x246092804701aa)) (q (w 0x134019805101a9 0x494048802710e2 0x22a019c8e700f2 0xcc05b805d00f2) (w 0x44019c22b0e8a 0x1dc1684011800e 0x13606a80e70252 0x155202ec0b70cd2)))))))) (q (q (q (q (q (q (w 0x1e625c8d35072e 0x1d60e5870500e9 0x22e25c80270aa9 0x22c05b80451125) (w 0x1d42fe80d510e2 0x36203ac1250062 0x1e405b86690252 0xc42fe82550076)) (q (w 0x23b409288b310da 0x1343e3409180ea 0x17f43f480b70cd2 0x244046808b04aa) (w 0x1d443688cf111e 0x3b2026c031024a 0x339c0b28383080a 0x3541ae80758952))) (q (q (w 0x1e401e80b71126 0x494018825510e2 0x1b6403a408d809a 0x35467384a90706) (w 0x23404580b700a2 0x494026825510e2 0x44018c8e70062 0x1f6a007c007001e)) (q (w 0x21bc15d807301ce 0x4c3f5401190c2 0x1c4010801391e6 0x3540e587050022) (w 0xf409040218bee 0x17dc06a802110da 0xf62f8800e8043 0x21bc4dc8b3505f5)))) (q (q (q (w 0x257c0e1405190ca 0x4a03ac11f036e 0x1c140d581270276 0x2dc06080138396) (w 0x172046c0f100ea 0x5403a87c70bee 0x233c44780df021e 0xf42fa808d10da)) (q (w 0x3c13e800f000e 0x3ec43a400f800e 0x35200ac0b7122a 0x88c302403d8102) (w 0x1d6111825e80bb 0x352040c78901a9 0x6fc06a40918402 0x27e0e880d4812b))) (q (q (w 0x352051c38301a9 0x357406a40a59356 0x2be11182c48157 0x21a05cc2230cd1) (w 0x2d7c06a40878446 0x12602480d48177 0x2da063c4a901a9 0x24c05940b7801a)) (q (w 0x31d44b540b3812e 0xce2065ca850466 0xc940c6818f00ea 0x336542823318ea) (w 0x6ac01140d1869e 0x14841b0402380ce 0x1c14033801c81a7 0x3560d581cb10e2))))) (q (q (q (q (w 0x2f2c3ca8ce50e39 0x2f9c5ea8da681af 0x17c47c40df920e 0x35202fc1cb0e0a) (w 0x1c05b805f01be 0x17ec2df814d11ce 0x37e672881a80bf 0x152074cbcb0f2a)) (q (w 0x1d9444982e900ce 0x72c0f788710e0a 0x5340748cb50356 0x16fc00380b7001a) (w 0x3540a640558bf6 0x16fc00380b700aa 0xb4202ac8e70bf6 0x1fc075807b0152))) (q (q (w 0x1d9421386bd0ae2 0x1c140d582e903de 0x1c14011807b8396 0x8e0f787830396) (w 0x16fc4388893029a 0x1c05b805f00aa 0x1562f888e70bf6 0x2dc433807b1111)) (q (w 0x2cc187405f800e 0xfc033872680ff 0x6ac02081cb0e0a 0x371c0a6864700aa) (w 0xfa054c055120e 0x1c14027403f8082 0x1a3c1a7404f8396 0x534463803f009e)))) (q (q (q (w 0x15400380410152 0x2a66738706807f 0x1c14438806700f6 0x1c6e380b70396) (w 0x17ec2df85f10356 0x2ce02a814d0c8e 0x21c4027807b1125 0x2dc2fd814d0b7e)) (q (w 0x160a027c5f1000e 0xc840cb8ba7099e 0xcdc60683a5026a 0xd3c03b82df0e2e) (w 0x13c461888f0f8e 0x53411587310166 0x13e02a80070bf6 0x36203dc43905b1))) (q (q (w 0x158447687610556 0x19c51f81ab0352 0x141c030816c8167 0x2cc025887701ba) (w 0x1c140a7843902fe 0x12e0f787830396 0x21c405480450c8d 0x371c2df804b0be2)) (q (w 0x297c033805e808b 0x16fc01588671186 0x5342fd81cb0e0a 0x21c400e88e680bf) (w 0x17c02580450be2 0xfc027814d0bf6 0x1c05b85bf00aa 0x27c07982e0803b)))))) (q (q (q (w 0xf41a1809502e2 0xb8201fc02b011e 0xd0c51e809101d2 0x304015808f007a) (w 0x8ac398898e808b 0x20438e404b816e 0x1140e3804b069e 0x42c0608a431126)) (q (w 0x1c05d801d0266 0x30452180ce808b 0x4cc012800d008a 0xfa022c01d000e) (w 0xd0c18f8091032a 0x12e05280ab007a 0x1a40e9804906c1 0x12c0e382af0a02))) (q (w 0x42c05b800d11f2 0x1c06080450266 0x1ac0294049803a 0x11400680c10092) (w 0x12600e802b000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362787926),(1,343045836792535509779543297358961736310839),(2,1966227),(3,15033909280),(4,16980574433),(5,76473745650164372164001847),(6,1761313),(7,126456319893536),(8,344405803064016107554710846906719193743415),(9,614088988508869471350687195183),(10,74961296860323657812492343),(11,6125867123947898378954145863573518),(12,94912114339046875116003375),(13,15100985398),(14,1058472371303170103),(15,12214255649),(16,344406966280499197356969841397889040572471),(17,2810231493342570991444918528903525069681516591),(18,15705309290),(19,995415378846400626),(20,5132063720527541454930874339901495),(21,183),(22,8338860668706379382898),(23,123709689618636),(24,76171514195260714870325303),(25,74962256307231161159467063),(26,58830448975883),(27,63473070155292609173970966),(28,1139547060267565236),(29,136904298406032),(30,9731956782),(31,1116991675044077614),(32,16980582641),(33,626470204061691474967345913911),(34,8486511200631930675246),(35,72544183289034423147094063),(36,9335088452369113341998),(38,623997044287598296967239122999),(40,470989680159481380646505654767709648773167),(41,9335174029561348702322),(44,517963990832963606),(45,12684951691),(46,1080992568866095151),(49,1080987620057137305),(50,1013429227600060555),(51,1396179110363324454),(55,927838841627598863),(56,481941788937347119),(57,76473450457199002449174583),(58,8855234387083904811055),(60,75264487721594174194188403),(61,75259875432023017860251670),(62,343045836792535509779543297358961736622135),(63,50180892441691839976808651638861733905),(66,94912114861468833158750263),(67,7933027777890405662767),(68,206724829847640),(69,9187491978484712587378),(70,74962293200716557181575223),(71,11879456814),(72,8633913997742929199150),(76,8486430117691394736175),(77,1892398),(78,40047658869501575622891856038015197231),(80,8264979098125117898785),(81,1417262),(83,1139547057247559825),(85,12617654318),(86,544999332492271641),(87,9150666027834801258543),(88,1139539363686473843),(90,413),(91,704545),(92,7896134289743523479599),(94,38383993979106152324436523007267495970),(95,16174620825),(96,1974318),(97,139104932864145),(98,7343009794144497165333153146331181),(99,16711491630),(100,1035951073490583607),(101,113811936976954),(102,9335133479017324347439),(104,5132043910463601828252727399276577),(105,139104865706136),(107,1035948321087299686),(109,1040394743022313527),(111,1080948033007526026),(112,1085493960879374360),(113,69520835506151994505420842),(114,47834259308566),(124,9298212975317508284491),(133,15033172014),(139,13356582240478298988586),(141,123159195369527),(146,1843419),(152,93698613861983016490156054),(153,1695790),(157,58827831894054),(158,76171477031510404481728626),(166,1925166),(173,544983387359035417),(185,1085496168090648672),(207,194621209362531),(211,9298276030114432434290),(215,115461137539186),(227,1080987069696835665),(228,9150593984536695742522),(229,432),(231,846820506821127387566534443087),(233,1139542662825025650),(235,8043744285425212391538),(238,5111781304272878963891653168455704),(247,420),(255,15101264017),(264,103915929821352),(268,139104395993304),(271,481918149437308975),(276,416),(277,428),(281,1253523),(285,1585320401323098192),(286,139104932864207),(298,16711950481),(316,8486466127797655748697),(318,16712081633),(337,247605841542286926641138581510),(340,563013731606028348),(352,128657894359136),(358,481918149437284378),(361,139104865386648),(386,8265105217606919069754),(391,4612231007314721300560),(406,12765664862997775466522),(416,12483715218),(417,12349218862),(418,136352059785368),(422,13355924648407215857675),(423,8486186900221437157409),(424,4464548965584940425233),(456,481917599077490714),(460,8338874179505261527154),(473,2211005499581924213504224828604426),(481,8338910223695174844530),(496,32989308600346),(498,34760565381070958293868591),(539,1794183),(544,14698537105),(623,109411771653779054783848495),(646,37783396502000237560561704),(666,100949106403997718168330257),(672,12618009843415447429145),(692,15705358563),(718,16980459745),(724,14698537099),(803,136904633884774),(817,109416642040079674583506986),(859,14315123789751604543522),(866,3547451),(869,14647165183078376472610),(881,3187043),(890,3547439),(898,3547447),(907,12322861933837510909966),(910,1035908187906162790),(920,3514703),(928,3449175),(930,3514711),(933,3416411),(950,1080990366620311591),(970,14698094739),(977,1794190),(1035,7896026202252887867535),(1137,8486186868883812048920),(1155,16979959953),(1177,11142315338119512449038),(1195,282281160255261575416230772770),(1205,837749804301860922),(1207,102264984354874),(1292,11812544665),(1310,1482928),(1313,128657558978707),(1316,13892763783),(1331,3416427),(1340,16980336842),(1346,13892788359),(1367,1794198),(1422,13892763793),(1430,2072760),(1434,221199),(1491,1035926881885814886),(1528,16711549081),(1532,1482905),(1536,1417361),(1551,16174776465),(1552,16980517009),(1590,11585118260682304167978),(1594,1695883),(1614,13355929156955920621615),(1626,1117015867252736089),(1651,2039989),(1670,13355924648408021327914),(1684,747786514375139103323181146126),(1709,11437526291494759424041),(1720,1187979),(1721,187),(1747,131953476337832),(1763,16711491729),(1772,76170370100764090078830625),(1782,1080981568514433113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404417 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x28f40488211007d 0x23c01e80ab0686 0x71c18788b6807b 0x42c47c803d11f6) (w 0x30405b8133008a 0xf6003801d0092 0x31c67380a31b4d 0x34a01ec0c1007a)) (q (w 0xf4012807101ae 0x44436403f803a 0x110401f88710392 0x7400380b7001a) (w 0x21c43b6813a8023 0x74012803d0056 0xf9400c886c807f 0x1160e586c50e0a))) (q (q (w 0x1145218341034d 0x26401f825d0676 0x1c05b80110882 0x74012803d0ad2) (w 0x1e54542896a8023 0x1262d4801300e2 0xd3c3ca8a850e39 0x12605b85a90092)) (q (w 0x1cc429a80710f6d 0x2fe404e404b8456 0x264025834f017e 0x44160803f0092) (w 0x9401e8007016e 0xac0164011803a 0x52016c0830ad2 0x1c1400c804700e6)))) (q (q (q (w 0x4a00ac1cb0d8a 0x11e06880b7019a 0x11c0398013069d 0xf400a802d0582) (w 0x3405b801d004a 0x29c5d34013800e 0x5443881d300e2 0x94003803d001a)) (q (w 0x566108907003a 0x1f1c1d580770e2d 0x54160804b1166 0x8ac39880130132) (w 0xf400380b70022 0x142009c01d004a 0x1c443288770a0e 0x143200ac2290e96))) (q (q (w 0xaa40d18d0d0bb2 0x22cc09d81eb09be 0x5443688eb11da 0xfc0b98c1f060e) (w 0x8a453380c90132 0x74012803d0022 0xb60098007016e 0x219443b807f0f6d)) (q (w 0x1bd40d5807110ea 0x34a201fc0b70396 0x1f1c18780970126 0x21b447588ed1166) (w 0x4c01682c1007e 0xac00881cb0dea 0x9401e8007016e 0x644384011803a))))) (q (q (q (q (w 0x1b14382804100a6 0x238c07240138396 0x10cc5f880dd0a82 0xe640b9825d155e) (w 0x264022805d1486 0x1d042b4802b0882 0x9401e801103de 0xb600380b7003a)) (q (w 0x1c140d580710261 0x74012803d0396 0x5458e8860807f 0x1c401f886701ba) (w 0x44009802d0c8e 0x2dc00e8025007a 0x38c5f84013800e 0x12c436834f03d6))) (q (q (w 0x5605b802b0132 0x1c72016c0cb0141 0xd3c542823318ea 0xb0400a802d00e2) (w 0xf400380110026 0x1f72008c01d004a 0x17e4008401383ba 0x7604d8010802b)) (q (w 0xd434683510765 0x5dc0cf8c9d0b92 0x1b2c35b86df0dc6 0xe4410f815b1ab6) (w 0x31b41148a670e0a 0x7ac05b81cb0d8a 0x10dc02b896a805b 0x218201aca790f46)))) (q (q (q (w 0xcb41d5896f1492 0x16406e816d0252 0x21c201ec0b710ca 0x1b1400c803f8be6) (w 0x9400881cb0e0a 0x45a020c01d002a 0x299c01a81eb026a 0x740128a430452)) (q (w 0xd600a80110bfe 0x904022c06f1265 0xb4c16d833903ae 0x21c40068b2d064a) (w 0x74c01a81cb0dea 0x5401285ff0be6 0x440208007003a 0xfe01f8010806b))) (q (q (w 0x4f419c8a1900b5 0x43400b8bf90482 0x4d421b806d02da 0x72c37a800d0f46) (w 0x17fc521801d006a 0xac0088015000e 0x37a023c03f0082 0x5ba024cd710466)) (q (w 0x12e006816d102e 0xc1c19b81af0689 0xac0258129059a 0x4c2a08433000a) (w 0xac2ff8049196a 0x1d040088041001a 0x2dc01f804703de 0x1c00a8025006a)))))) (q (q (q (q (q (w 0xa8c0164005803a 0x15d40628d0d01f2 0x3274449834d0b92 0x72c36286f511f2) (w 0x4e0f5822914ce 0xb611983410785 0xb465a8dd90475 0x46c0e380130aba)) (q (w 0x442c0800d000a 0x11c05a87570082 0x4ec0d181a902f6 0x540128035007e) (w 0x17cc463801d000e 0x2fc402540058022 0xfc00b82411486 0x1e8c09a806d0236))) (q (q (w 0x140e586f50056 0x4e003801d002a 0x6401e82df0609 0x940068053165a) (w 0x1b1438280110be6 0x14114874b0396 0x4c003801d002a 0x371c60081d6802f)) (q (w 0x24cc59a82cc806b 0x2fc419b8241060e 0xf60e586f505be 0xf46ec8ded0475) (w 0x644638035038e 0x339c00b811b10e2 0x442f98025001a 0x1b1438280b50eae)))) (q (q (q (w 0x7400a80050396 0x1a002c013000e 0x160158005003e 0x8f42fa85ff0051) (w 0xca003c0050bf6 0x17fc00285f50062 0x12003c5fb000e 0x49400240098012)) (q (w 0x4403e80048023 0xda009c0070012 0x73c16380e70866 0x8c47582790fd2) (w 0x21c40098893029a 0x8ac3a280110006 0x142df80070056 0x2400780b7001a))) (q (q (w 0x132001c5f90be2 0x17e4002827d0016 0x74c01c40038006 0x1401580030086) (w 0x86424b80208013 0x1400180070012 0x2b2004c00f016e 0x3842ec84a30a1a)) (q (w 0x4ec26f8d0d0346 0x223c45988ed03d6 0x30443688eb11ca 0x14fc0198125011a) (w 0xc1148a67000e 0x2400780b7000a 0x14001859c8013 0x3e04d8008801b))))) (q (q (q (q (w 0x23d409280bd1169 0x26c00c88d311e6 0x1b14382806702f6 0xc004800d0396) (w 0x23ba009c871000a 0x157433140158006 0x18c0f5802d116e 0x8a45338007000a)) (q (w 0x3c00a80110026 0x17644ab401790e2 0x31b445b84df1a1a 0x125c044889311f6) (w 0x1b1405a878f03fe 0x7ac1148a670396 0xbc03285548033 0x4a405c8087004e))) (q (q (w 0x640578307059a 0x5c09d81a302f6 0x4c008800f002a 0x1604002800710e2) (w 0x242f9800d0012 0x1fac073807a8013 0x21c41348085116a 0x72c00087050d8a)) (q (w 0xec02980b100f2 0xc00380c30016 0x600480050056 0x22001c04500e9) (w 0xa005c00504aa 0xce419b824105ba 0x2e409483e1060e 0x72c37a809b03d6)))) (q (w 0x2c01d80db0116 0xc44388011002a 0x2400280070002 0x6c004800504fa) (w 0x6b9802b000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h55 h56 h59 h61 h78 h79 h96 h97 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3991,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1074,(R u119 Z2003 119),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R u79 Z334 79),(R Z4095 u56 56),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1282,(R Z2195 u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4167,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1496 u95 95) u125 125),Z2329,Z3577⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),Z2594,Z3835⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1126,Z2054,Z2932⟩,⟨⟨Z386,Z4117,Z386,Z386⟩,(R u82 Z1332 82),Z2230,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z613 u80 80),(R u96 (R u78 Z1540 78) 96),(R u78 Z2365 78),Z3644⟩,⟨Z917,(R u98 Z1841 98),Z2647,Z3880⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4033,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1182,Z2088,Z2966⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1398,Z2259,Z3335⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1666 1) 34),Z2446,Z3719⟩,⟨Z970,Z1894,Z2719,Z3909⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4053,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1235,(R u34 Z2125 34),Z3016⟩,⟨⟨Z516,Z4150,Z516,Z516⟩,Z1444,Z2281,Z3488⟩,⟨(R (R u78 Z721 78) u80 80),Z1765,Z2511,Z3773⟩,⟨Z1023,(R u98 Z1943 98),Z2787,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3998,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),Z2015,(R u119 Z2888 119)⟩,⟨⟨(R u79 Z343 79),Z4105,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1288,Z2211,Z3192⟩,⟨(R u79 Z557 79),Z1507,Z2337,Z3591⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),(R (R Z2615 u55 55) u59 59),Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1151 u55 55),Z2059,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z401 u80 80),Z4121,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1364 u59 59),Z2239,(R u63 Z3246 63)⟩,⟨Z618,(R u78 Z1546 78),(R u78 Z2370 78),Z3680⟩,⟨Z934,Z1855,(R Z2673 u56 56),Z3884⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4039,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1210 96),Z2096,Z2978⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1414,Z2266,Z3349⟩,⟨(R u79 Z660 79),(R u98 Z1735 98),Z2457,Z3733⟩,⟨(R u18 Z983 18),(R Z1903 u97 97),(R (R Z2726 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4057,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1248,(R u98 Z2148 98),Z3091⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,Z1455,(R Z2299 u61 61),Z3496⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1777,(R Z2537 u97 97),Z3792⟩,⟨Z1037,(R u98 Z1950 98),Z2799,Z3934⟩⟩⟩,⟨⟨⟨⟨Z88,Z4005,Z88,Z88⟩,(R u82 Z1107 82),Z2040,(R u119 Z2895 119)⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,(R u18 Z1306 18),(R Z2220 u123 123),(R Z3199 u61 61)⟩,⟨Z572,(R u96 (R u78 Z1529 78) 96),Z2356,Z3613⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),(R u119 Z2621 119),Z3860⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,Z1156,Z2063,Z2958⟩,⟨⟨(R Z405 u80 80),Z4126,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1375,Z2250,(R u63 Z3270 63)⟩,⟨(R u79 (R u78 Z646 78) 79),(R u96 Z1643 96),Z2376,Z3686⟩,⟨Z938,Z1872,Z2690,Z3899⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4043,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1222 96),Z2109,Z2994⟩,⟨⟨(R (R Z484 u2 2) u14 14),Z4142,(R (R Z484 u2 2) u14 14),(R (R Z484 u2 2) u14 14)⟩,(R u96 Z1426 96),Z2270,Z3417⟩,⟨(R u78 Z705 78),(R u98 Z1740 98),Z2472,Z3739⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),(R u119 Z2739 119),Z3917⟩⟩,⟨⟨⟨Z304,(R Z4061 u56 56),Z304,Z304⟩,Z1262,(R u98 Z2157 98),(R Z3096 u59 59)⟩,⟨⟨Z542,Z4159,Z542,Z542⟩,(R Z1471 u61 61),Z2309,Z3540⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1789,(R u34 (R u18 Z2551 18) 34),Z3801⟩,⟨Z1051,(R Z1979 u55 55),(R u127 (R u119 Z2834 119) 127),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4009 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),Z2045,(R Z2911 u128 128)⟩,⟨⟨Z380,Z4113,Z380,Z380⟩,(R u82 Z1325 82),Z2224,Z3221⟩,⟨Z593,Z1535,Z2361,Z3635⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R u119 Z2632 119),Z3873⟩⟩,⟨⟨⟨Z185,Z4029,Z185,Z185⟩,(R u119 Z1165 119),Z2076,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z423 1),Z4130,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1392 u95 95) u123 123),Z2255,Z3325⟩,⟨(R u78 Z651 78),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u63 Z2394 63),Z3704⟩,⟨Z963,Z1886,Z2696,Z3904⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4047,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1226 96),(R Z2116 u97 97),Z3003⟩,⟨⟨(R u78 Z498 78),(R Z4146 u56 56),(R u78 Z498 78),(R u78 Z498 78)⟩,(R u96 Z1433 96),Z2274,Z3428⟩,⟨(R u78 Z717 78),Z1751,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3760⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z2762,Z3923⟩⟩,⟨⟨⟨Z316,Z4079,Z316,Z316⟩,Z1273,Z2166,Z3117⟩,⟨⟨Z546,(R Z4163 u56 56),Z546,Z546⟩,Z1481,(R Z2324 u111 111),Z3553⟩,⟨Z830,(R Z1796 u97 97),(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨Z1064,(R u119 Z1987 119),(R u127 (R u119 Z2843 119) 127),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3994,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,(R Z2006 u111 111),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R u79 Z335 79),Z4097,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1283,(R Z2196 u59 59),(R Z3123 u128 128)⟩,⟨Z554,(R (R Z1497 u95 95) u125 125),Z2330,Z3578⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2597,Z3837⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4016,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z2055,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z395,Z4118,Z395,Z395⟩,Z1341,Z2233,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z614 u80 80),(R u96 Z1541 96),Z2367,Z3649⟩,⟨Z922,Z1850,Z2655,Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4034,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1185,Z2089,Z2968⟩,⟨⟨(R u65 Z440 65),Z4135,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1402,Z2261,Z3337⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1668 1) 34),Z2448,Z3721⟩,⟨(R u18 Z972 18),Z1898,(R (R Z2721 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨(R u78 Z281 78),Z4054,(R u78 Z281 78),(R u78 Z281 78)⟩,Z1236,(R u34 Z2128 34),Z3017⟩,⟨⟨Z520,Z4152,Z520,Z520⟩,Z1447,Z2283,Z3489⟩,⟨(R u78 Z722 78),Z1766,Z2512,Z3774⟩,⟨Z1025,(R u98 Z1944 98),Z2788,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4000,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1093 18),Z2016,(R u119 Z2889 119)⟩,⟨⟨(R u79 Z344 79),Z4106,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u18 Z1293 18),(R (R Z2217 u111 111) u123 123),Z3196⟩,⟨Z558,Z1509,Z2341,Z3593⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),(R (R Z2616 u55 55) u59 59),Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4022,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1153 u55 55),Z2060,Z2946⟩,⟨⟨Z402,Z4122,Z402,Z402⟩,(R Z1366 u59 59),Z2240,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z637,(R u63 Z1566 63),(R u78 Z2371 78),Z3682⟩,⟨Z935,Z1866,Z2678,Z3885⟩⟩,⟨⟨⟨Z218,Z4040,Z218,Z218⟩,(R u96 Z1213 96),Z2102,Z2989⟩,⟨⟨(R u65 Z449 65),Z4139,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1421 96),Z2267,Z3368⟩,⟨Z664,(R u98 Z1736 98),Z2458,Z3735⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),(R u119 Z2727 119),(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4058,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1251,(R u98 Z2151 98),(R Z3092 u59 59)⟩,⟨⟨Z532,Z4156,Z532,Z532⟩,Z1464,(R Z2300 u61 61),Z3503⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1779,(R Z2538 u97 97),Z3794⟩,⟨Z1038,Z1958,Z2802,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4006,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1109 82),Z2041,Z2897⟩,⟨⟨Z362,(R Z4110 u56 56),Z362,Z362⟩,(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),(R Z3200 u61 61)⟩,⟨Z575,(R u96 Z1530 96),Z2357,Z3620⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2623,Z3861⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,Z1158,Z2064,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,Z1381,Z2252,Z3317⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u63 Z2385 63),Z3688⟩,⟨Z948,Z1874,Z2691,Z3900⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4044,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1223 96),(R Z2112 u97 97),Z2995⟩,⟨⟨(R u78 Z486 78),Z4143,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u96 Z1427 96),Z2271,Z3418⟩,⟨(R u78 Z707 78),(R u98 Z1742 98),(R (R Z2482 u111 111) u128 128),Z3745⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),(R Z2751 u125 125),Z3920⟩⟩,⟨⟨⟨Z306,Z4062,Z306,Z306⟩,Z1264,(R u98 Z2158 98),Z3111⟩,⟨⟨(R u79 Z543 79),Z4160,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1473 u61 61),Z2311,Z3542⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1792,(R u34 (R u18 Z2557 18) 34),Z3803⟩,⟨Z1057,(R Z1982 u55 55),(R u127 (R u119 Z2837 119) 127),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4010 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1119 82),Z2046,Z2912⟩,⟨⟨Z382,Z4114,Z382,Z382⟩,(R u82 Z1328 82),Z2227,Z3222⟩,⟨Z594,(R u78 Z1536 78),(R u78 Z2362 78),Z3637⟩,⟨(R u82 Z912 82),(R u98 Z1838 98),(R u119 Z2633 119),Z3874⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4030 u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u119 Z1168 119),Z2077,(R Z2963 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4131,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1393 u95 95) u123 123),Z2256,Z3327⟩,⟨(R u78 Z652 78),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u63 Z2396 63),Z3706⟩,⟨Z964,Z1887,Z2697,Z3906⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,Z2117,Z3004⟩,⟨⟨(R Z509 u66 66),Z4147,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u96 Z1437 96),Z2275,Z3432⟩,⟨(R (R u78 Z718 78) u80 80),Z1752,(R (R Z2487 u80 80) u128 128),Z3762⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z2763,Z3924⟩⟩,⟨⟨⟨Z319,Z4081,Z319,Z319⟩,Z1274,Z2170,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z547,(R Z4164 u56 56),Z547,Z547⟩,Z1490,(R (R Z2325 u111 111) u125 125),Z3572⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1798 u97 97),(R u98 (R u82 Z2583 82) 98),Z3817⟩,⟨Z1069,(R u119 Z1990 119),(R u127 (R u119 Z2846 119) 127),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),Z2011,(R u119 Z2855 119)⟩,⟨⟨(R u79 Z340 79),Z4103,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1285,Z2200,Z3177⟩,⟨(R u79 Z555 79),(R (R Z1499 u95 95) u125 125),Z2331,Z3579⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2598,Z3840⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4017,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1130,Z2057,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z398,Z4119,Z398,Z398⟩,Z1349,Z2235,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z616 u80 80),(R u96 (R u78 Z1542 78) 96),(R u78 Z2368 78),Z3654⟩,⟨Z924,Z1852,Z2656,Z3882⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4036,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1188,Z2091,Z2969⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1403,Z2262,Z3339⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1669 1) 34),Z2453,Z3722⟩,⟨(R u18 Z973 18),(R Z1900 u97 97),(R (R Z2722 u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4055,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1242,(R u34 Z2134 34),Z3071⟩,⟨⟨Z521,Z4153,Z521,Z521⟩,Z1452,Z2289,Z3491⟩,⟨(R (R u78 Z723 78) u80 80),Z1769,Z2513,Z3787⟩,⟨Z1027,(R u98 Z1948 98),Z2793,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1094 18),Z2020,(R u119 Z2891 119)⟩,⟨⟨(R u79 Z346 79),Z4107,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u18 Z1299 18),(R Z2218 u111 111),Z3197⟩,⟨Z562,(R u96 Z1527 96),Z2343,Z3594⟩,⟨(R u82 Z901 82),Z1824,(R (R Z2619 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1154 u55 55),Z2061,Z2947⟩,⟨⟨(R Z403 u80 80),Z4123,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1367 u59 59),Z2241,(R u63 Z3265 63)⟩,⟨Z638,(R u63 Z1568 63),(R u78 Z2374 78),Z3683⟩,⟨Z936,Z1867,Z2681,Z3886⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4041,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1216 96),Z2103,Z2990⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1424,Z2268,Z3380⟩,⟨(R u78 Z703 78),(R u98 Z1737 98),Z2459,Z3737⟩,⟨(R u18 Z986 18),(R u34 Z1910 34),(R u119 Z2729 119),Z3915⟩⟩,⟨⟨⟨Z300,Z4059,Z300,Z300⟩,Z1254,(R u98 Z2152 98),(R Z3093 u59 59)⟩,⟨⟨(R Z534 u15 15),Z4157,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1469 u61 61),(R Z2302 u61 61),Z3538⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1780,(R Z2539 u97 97),Z3795⟩,⟨Z1039,Z1959,Z2804,(R Z3936 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4007,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),Z2042,Z2901⟩,⟨⟨Z372,Z4111,Z372,Z372⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),(R Z3201 u61 61)⟩,⟨Z588,Z1533,Z2358,Z3632⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),(R u119 Z2626 119),Z3866⟩⟩,⟨⟨⟨Z175,Z4027,Z175,Z175⟩,(R u119 Z1159 119),Z2065,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1389 u95 95) u123 123),Z2253,Z3318⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z2388 63),Z3697⟩,⟨Z952,Z1877,Z2692,Z3901⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4045,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,(R Z2114 u97 97),Z2997⟩,⟨⟨(R u78 Z491 78),Z4144,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1429,Z2272,Z3422⟩,⟨(R u78 Z714 78),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3756⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z2753,Z3921⟩⟩,⟨⟨⟨Z307,Z4063,Z307,Z307⟩,Z1265,(R u98 Z2160 98),Z3112⟩,⟨⟨(R u79 Z544 79),Z4161,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1478,Z2320,Z3543⟩,⟨Z795,(R Z1794 u97 97),(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z1058,(R Z1983 u55 55),(R u127 (R u119 Z2840 119) 127),Z3981⟩⟩⟩,⟨⟨⟨⟨Z113,Z4011,Z113,Z113⟩,(R u82 Z1120 82),Z2051,Z2920⟩,⟨⟨Z383,Z4115,Z383,Z383⟩,(R u82 Z1329 82),Z2228,Z3223⟩,⟨Z607,(R u96 (R u78 Z1538 78) 96),Z2363,Z3639⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),(R u119 Z2639 119),Z3875⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4031,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u119 Z1174 119),Z2083,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1394,Z2257,Z3328⟩,⟨(R u78 Z653 78),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u63 Z2399 63),Z3716⟩,⟨Z966,Z1892,Z2699,Z3907⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4049,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1228 96),(R u34 Z2119 34),Z3013⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R u96 Z1438 96),Z2276,Z3437⟩,⟨(R (R u78 Z719 78) u80 80),Z1763,Z2488,Z3763⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),(R Z2779 u56 56),Z3928⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4088,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1277,(R Z2191 u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z548,Z4165,Z548,Z548⟩,(R Z1494 u95 95),(R (R Z2326 u111 111) u125 125),Z3574⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨Z1070,(R u119 Z1994 119),(R u127 (R u119 Z2847 119) 127),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1087 18),Z2013,(R u119 Z2886 119)⟩,⟨⟨(R u79 Z341 79),Z4104,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1286,Z2205,Z3188⟩,⟨(R u79 Z556 79),Z1500,Z2332,Z3589⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1812 34),Z2604,Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1141,Z2058,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z400 u80 80),(R Z4120 u56 56),(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1363 u59 59),Z2236,(R u63 Z3236 63)⟩,⟨(R Z617 u80 80),(R u78 Z1545 78),Z2369,Z3665⟩,⟨Z926,Z1854,(R Z2670 u56 56),Z3883⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4038,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1208 u32 32) u56 56),Z2093,Z2977⟩,⟨⟨(R u65 Z446 65),(R Z4137 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1404,Z2265,Z3341⟩,⟨(R u79 Z659 79),(R u34 (R Z1729 u2 2) 34),Z2456,Z3724⟩,⟨(R u18 Z974 18),(R Z1901 u97 97),(R (R Z2724 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4056,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1247,(R u98 Z2145 98),Z3085⟩,⟨⟨Z522,(R Z4154 u56 56),Z522,Z522⟩,Z1453,(R Z2297 u61 61),Z3495⟩,⟨(R u79 Z761 79),Z1770,Z2525,Z3789⟩,⟨Z1032,(R u98 Z1949 98),Z2794,Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4004,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1103 82),Z2039,(R u119 Z2892 119)⟩,⟨⟨Z349,Z4108,Z349,Z349⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),(R Z3198 u61 61)⟩,⟨Z565,(R u96 Z1528 96),(R Z2354 u14 14),Z3596⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),(R (R Z2620 u55 55) u59 59),Z3858⟩⟩,⟨⟨⟨Z146,Z4024,Z146,Z146⟩,(R Z1155 u55 55),Z2062,Z2948⟩,⟨⟨(R Z404 u80 80),Z4124,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1370,Z2242,(R u63 Z3267 63)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u63 Z1571 63),(R u78 Z2375 78),Z3684⟩,⟨Z937,Z1868,Z2682,Z3895⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4042,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1217 96),Z2106,Z2992⟩,⟨⟨(R u65 Z452 65),Z4141,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1425 96),Z2269,Z3412⟩,⟨(R u78 Z704 78),(R u98 Z1739 98),Z2460,Z3738⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),(R u119 Z2730 119),Z3916⟩⟩,⟨⟨⟨Z303,Z4060,Z303,Z303⟩,Z1259,(R u98 Z2154 98),(R Z3094 u59 59)⟩,⟨⟨(R u79 Z539 79),(R Z4158 u56 56),(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1470 u61 61),Z2307,Z3539⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1781,Z2541,Z3799⟩,⟨Z1043,Z1965,Z2805,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4008,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),Z2044,Z2904⟩,⟨⟨Z373,Z4112,Z373,Z373⟩,(R u82 Z1323 82),Z2223,Z3220⟩,⟨Z590,(R u78 Z1534 78),(R u78 Z2359 78),Z3633⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R u119 Z2627 119),Z3868⟩⟩,⟨⟨⟨Z184,Z4028,Z184,Z184⟩,(R u119 Z1162 119),Z2070,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),(R Z4129 u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1390 u95 95) u123 123),Z2254,Z3323⟩,⟨(R u78 Z650 78),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u63 Z2390 63),Z3703⟩,⟨Z960,Z1880,Z2693,Z3902⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4046 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1225 96),(R Z2115 u97 97),Z2998⟩,⟨⟨(R u78 Z497 78),(R Z4145 u56 56),(R u78 Z497 78),(R u78 Z497 78)⟩,(R u96 Z1432 96),Z2273,Z3427⟩,⟨(R u78 Z716 78),Z1746,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3758⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),Z2761,Z3922⟩⟩,⟨⟨⟨Z310,Z4064,Z310,Z310⟩,Z1268,(R u98 Z2161 98),Z3113⟩,⟨⟨(R u79 Z545 79),(R Z4162 u56 56),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1479,(R (R Z2323 u111 111) u125 125),Z3547⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R Z1795 u97 97),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨Z1063,(R Z1984 u55 55),(R u127 (R u119 Z2841 119) 127),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4012,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1121 82),Z2052,Z2922⟩,⟨⟨Z385,Z4116,Z385,Z385⟩,(R u82 Z1331 82),Z2229,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z612 u80 80),(R u96 Z1539 96),(R u78 Z2364 78),Z3641⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),(R Z2644 u123 123),Z3876⟩⟩,⟨⟨⟨Z194,Z4032,Z194,Z194⟩,(R Z1176 u95 95),Z2086,Z2965⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1397,Z2258,Z3333⟩,⟨(R u78 Z654 78),(R u34 (R u1 Z1663 1) 34),Z2435,Z3718⟩,⟨Z967,Z1893,Z2700,Z3908⟩⟩,⟨⟨⟨(R (R Z273 u2 2) u14 14),Z4051,(R (R Z273 u2 2) u14 14),(R (R Z273 u2 2) u14 14)⟩,Z1231,(R u34 Z2122 34),Z3015⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,(R u96 Z1439 96),Z2277,Z3471⟩,⟨(R (R u78 Z720 78) u80 80),Z1764,Z2499,Z3765⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),Z2781,Z3929⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4091,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1280,(R Z2193 u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u79 Z550 79),Z4166,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3575⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z1072,(R u119 Z2000 119),(R u127 (R u119 Z2849 119) 127),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
