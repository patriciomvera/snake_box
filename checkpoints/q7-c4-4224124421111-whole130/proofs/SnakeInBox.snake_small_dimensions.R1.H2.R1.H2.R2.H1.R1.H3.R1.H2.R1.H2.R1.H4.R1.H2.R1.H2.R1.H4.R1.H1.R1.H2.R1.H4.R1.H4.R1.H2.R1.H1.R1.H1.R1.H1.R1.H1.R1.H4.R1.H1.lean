import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1245208) (lf 141838208024582) (lf 141838208024582)) (lf 10994520702001000833034) (lf 13893189830) (lf 131957302051020)) (node (node (lf 5436088337) (lf 131955757547606) (lf 5436088337) (lf 5436088337)) (lf 11289920813158069854226) (lf 16443416787) (lf 1990875)) (node (lf 963870386017198214) (lf 1116994424628641944) (lf 12765570287955625000986) (lf 3211569)) (node (lf 2214830105) (lf 7047159881) (lf 194621209362531) (lf 3424615))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 132505178595529) (lf 132506990543024)) (node (node (lf 3422740499) (lf 136354877866086) (lf 3422740499) (lf 3422740499)) (lf 4094107701) (lf 119311441748167) (lf 1056831)) (node (lf 119307280490633) (lf 1548349) (lf 6241869909) (lf 3506491)) (node (lf 1417385) (lf 58829979639883) (lf 127008761233574) (lf 3375473))) (node (node (node (lf 5033517067) (lf 131953610063926) (lf 5033517067) (lf 5033517067)) (lf 3288719403) (lf 50033618231379) (lf 16309182643)) (node (lf 86321931657363) (lf 31339772698647) (lf 66526426882121) (lf 3350935)) (node (lf 6107127819) (lf 1679561) (lf 1008927827197329564) (lf 3457359)) (node (lf 127005875314855) (lf 981897982156300426) (lf 132506789159081) (lf 3539321))) (node (node (node (lf 112711552868493) (lf 1917034) (lf 112711552868493) (lf 112711552868493)) (lf 97318524526737) (lf 120410953375891) (lf 2039929)) (node (lf 3691175955) (lf 66524279136309) (lf 119311441666201) (lf 3490079)) (node (lf 121506572181645) (lf 113812943986823) (lf 53332555735073) (lf 3440987)) (node (lf 11342766217) (lf 15906513101) (lf 15772442795) (lf 85771570872336)))) (node (node (node (node (lf 9799024774) (lf 123155503644696) (lf 9799024774) (lf 9799024774)) (lf 129204361732267) (lf 53331750412361) (lf 1974385)) (node (node (lf 114908697043081) (lf 128657491050586) (lf 114908697043081) (lf 114908697043081)) (lf 133602945179827) (lf 14564368533) (lf 1794235)) (node (lf 48932092846103) (lf 33539064422427) (lf 14832853203) (lf 3309875)) (node (lf 6509830169) (lf 13490512009) (lf 16242262243) (lf 3309929))) (node (node (node (lf 110511187370119) (lf 136349911810076) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 132505178595473) (lf 64329148555315)) (node (node (lf 10134659219) (lf 133057014022256) (lf 10134659219) (lf 10134659219)) (lf 12416622771) (lf 118761685926086) (lf 1056881)) (node (lf 7969822190145161576596) (lf 4094009373) (lf 53332555767837) (lf 3178821)) (node (lf 1368103) (lf 12175256455500821782538) (lf 62129454243881) (lf 3359091))) (node (node (node (lf 11476885643) (lf 117660227125306) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 50033618214931) (lf 7852679253)) (node (lf 117108525670547) (lf 11437260579116744491030) (lf 53332287332377) (lf 3514795)) (node (lf 120407060603027) (lf 1630279) (lf 6510338135) (lf 3277139)) (node (lf 127005875298439) (lf 5436448843) (lf 1117024664621220008) (lf 3391869))) (node (node (node (lf 918828892453732493) (lf 117661569302606) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030849681) (lf 981902380739747986) (lf 13872528070709319761976)) (node (lf 5838921751) (lf 11511025036863824265240) (lf 136903762026649) (lf 3227941)) (node (lf 8117414157133615939732) (lf 118211393151111) (lf 106390194929471084095471648) (lf 3318163)) (node (lf 15637815465) (lf 15906480269) (lf 7584194667) (lf 113259361976336)))) (node (node (node (node (lf 581639) (lf 136349643374616) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 62128917192781) (lf 13577380161132188794928)) (node (node (lf 792721505079361672) (lf 126458870415456) (lf 792721505079361672) (lf 792721505079361672)) (lf 133603213631667) (lf 9003002018649834406036) (lf 7852630077)) (node (lf 119307280507029) (lf 11584834534455803985946) (lf 14698569883) (lf 3473719)) (node (lf 123705863938201) (lf 15638143177) (lf 1612345848116297766) (lf 3441003))) (node (node (node (lf 756688309946753158) (lf 102266795671606) (lf 756688309946753158) (lf 756688309946753158)) (lf 12685025453) (lf 132506252353737) (lf 1666395641519816754)) (node (lf 10403111059) (lf 12685090997) (lf 118761685827734) (lf 8657969249)) (node (lf 1269787) (lf 103915929829532) (lf 123709890978005) (lf 3293509)) (node (lf 30239724199943) (lf 129206509478091) (lf 13282196226605859799080) (lf 3506547))) (node (node (node (lf 86321394720907) (lf 128655343566906) (lf 86321394720907) (lf 86321394720907)) (lf 11812593834) (lf 12470512451469814947858) (lf 13724918087124272185396)) (node (lf 117110136348821) (lf 100617327796375) (lf 103972048106303450790821912) (lf 3522841)) (node (lf 120409073868939) (lf 47834057990151) (lf 6376087631) (lf 3408215)) (node (lf 1035927981531652230) (lf 7315529805) (lf 1630362445917470794) (lf 3359103))) (node (node (node (lf 385035) (lf 128656685744206) (lf 385035) (lf 385035)) (lf 1466419) (lf 1744981) (lf 136904835801273)) (node (lf 100615582834823) (lf 101717107875993) (lf 136903761928345) (lf 3211559)) (node (lf 2214813719) (lf 1035941177416278150) (lf 123709823844560) (lf 3490145)) (node (lf 8560118009301034123400) (lf 5436465223) (lf 7315742765) (lf 126453501706256)))) (node (node (node (node (lf 11208302727) (lf 113260167282716) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430763) (lf 123709085573325) (lf 132506789224625)) (node (node (lf 936845490254913672) (lf 136354475212896) (lf 936845490254913672) (lf 936845490254913672)) (lf 1089973376486105234) (lf 12617996333166656897094) (lf 1711438234930479164)) (node (lf 119307280507017) (lf 12550824107) (lf 53332555817045) (lf 3277113)) (node (lf 123156108116120) (lf 1663051) (lf 128108608413863) (lf 3244397))) (node (node (node (lf 221195) (lf 119858981978166) (lf 221195) (lf 221195)) (lf 15906349229) (lf 8855446076609906966728) (lf 134706483716307)) (node (lf 14161240211) (lf 16443220149) (lf 66526426882133) (lf 3227907)) (node (lf 50031738724379) (lf 4228309039) (lf 121510733389981) (lf 3342663)) (node (lf 10847144907794660253702) (lf 129207314800843) (lf 136904835915977) (lf 3408249))) (node (node (node (lf 112710479093899) (lf 1753174) (lf 112710479093899) (lf 112710479093899)) (lf 62125695688749) (lf 133605361361107) (lf 136355885498580)) (node (lf 1677910023) (lf 828762948696850582) (lf 123709622509769) (lf 3359007)) (node (lf 981886983751221386) (lf 12027736546106405347334) (lf 778319) (lf 3539287)) (node (lf 7046832169) (lf 14832738507) (lf 15906726091) (lf 3473791))) (node (node (node (lf 647215) (lf 119861129461846) (lf 647215) (lf 647215)) (lf 32439284424723) (lf 6241853525) (lf 1121530463204868280)) (node (lf 118209782145159) (lf 136901614182553) (lf 51133398278219) (lf 3244331)) (node (lf 516123) (lf 5973286983) (lf 1013430876934635680) (lf 3309923)) (node (lf 58827831877675) (lf 114363102478534) (lf 13429734148749316948012) (lf 136349106503696))))) (node (node (node (node (node (lf 1138823) (lf 113259898847256) (lf 1138823) (lf 1138823)) (lf 10994736874783114616842) (lf 1712209) (lf 131957302050988)) (node (node (lf 5436219409) (lf 133055269191766) (lf 5436219409) (lf 5436219409)) (lf 11289920815357093109778) (lf 14295916693) (lf 1990843)) (node (lf 963870385950048390) (lf 1116994424494424216) (lf 12765570287955624935450) (lf 3244337)) (node (lf 2214830097) (lf 14027399367) (lf 133606435250403) (lf 3457383))) (node (node (node (lf 891803995751907463) (lf 128653330300956) (lf 891803995751907463) (lf 891803995751907463)) (lf 4094009387) (lf 114912858284177) (lf 132506722107568)) (node (node (lf 5570224147) (lf 131957099724906) (lf 5570224147) (lf 5570224147)) (lf 7852204085) (lf 119311441748119) (lf 778303)) (node (lf 119309428072601) (lf 4094124085) (lf 6241869901) (lf 3522875)) (node (lf 1482921) (lf 50033081278475) (lf 1908841) (lf 3457393))) (node (node (node (lf 10403029131) (lf 136351656640566) (lf 10403029131) (lf 10403029131)) (lf 3288719399) (lf 63227757764691) (lf 1099011914909499570)) (node (lf 99516071190675) (lf 11437260579666835947558) (lf 48934106505241) (lf 3416479)) (node (lf 6107389979) (lf 1745097) (lf 1008927827197264028) (lf 3490127)) (node (lf 100617059360903) (lf 1053955576194228362) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 1966192) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849709) (lf 133605092909203) (lf 13872528070710125199448)) (node (lf 5838659603) (lf 66524279136297) (lf 136903762043033) (lf 3522847)) (node (lf 121508719730837) (lf 127008023060679) (lf 53332287299617) (lf 3473755)) (node (lf 15637749927) (lf 14027432077) (lf 15772246187) (lf 100065222246416)))) (node (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 102815948431499) (lf 62127843434569) (lf 62129722695729)) (node (node (lf 114910844559501) (lf 131956025983066) (lf 114910844559501) (lf 114910844559501)) (lf 102816485367955) (lf 16443482325) (lf 133056612221114)) (node (lf 84628054252200188107210772) (lf 32439015923739) (lf 121510733439131) (lf 3359031)) (node (lf 6509830161) (lf 14564335817) (lf 1892455) (lf 3342697))) (node (node (node (lf 92919001391241) (lf 102266258800686) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 132506252353741) (lf 64329148424243)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 12685058227) (lf 972895731106496662) (lf 1056865)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 6510321741) (lf 3195205)) (node (lf 30239724216359) (lf 12175328513094859710474) (lf 66527500755017) (lf 3391859))) (node (node (node (lf 13624369291) (lf 119859250413626) (lf 13624369291) (lf 13624369291)) (lf 96768768688294) (lf 63227757748243) (lf 7852679221)) (node (lf 99516339658901) (lf 101717107957927) (lf 66526963769417) (lf 3547567)) (node (lf 102814874558603) (lf 47834058006599) (lf 6510338127) (lf 3293523)) (node (lf 819750800968704134) (lf 6241755211) (lf 1925227) (lf 3416479))) (node (node (node (lf 385041) (lf 119860592590926) (lf 385041) (lf 385041)) (lf 132503030833297) (lf 1089988771796639890) (lf 136905641238745)) (node (lf 47832446984199) (lf 11511308765289616048152) (lf 136904298930377) (lf 3260709)) (node (lf 8117414157133615939724) (lf 127007486173319) (lf 106390194929471083827036192) (lf 3375457)) (node (lf 12416524425) (lf 8707854109071898132620) (lf 62129722712141) (lf 117657408552976)))) (node (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 129204361715851) (lf 62128917192777) (lf 13577380161131920359472)) (node (node (lf 936836693155217544) (lf 128657893703776) (lf 936836693155217544) (lf 936836693155217544)) (lf 133602945163411) (lf 1761367) (lf 7852499005)) (node (lf 101715631349911) (lf 11584834533905444192282) (lf 14698504347) (lf 3506487)) (node (lf 123705863938193) (lf 14564270217) (lf 1612345848116068390) (lf 3457387))) (node (node (node (lf 900812294115631238) (lf 1490998) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686285) (lf 123709085524113) (lf 1666395641519685682)) (node (lf 12013723795) (lf 12416622741) (lf 118211594469526) (lf 3162371)) (node (lf 3959660571) (lf 4228341815) (lf 123709890977997) (lf 3342661)) (node (lf 56628540203047) (lf 113813212455051) (lf 136905372803303) (lf 3309941))) (node (node (node (lf 95117487743115) (lf 131953878499386) (lf 95117487743115) (lf 95117487743115)) (lf 11812593830) (lf 120410953392339) (lf 136905641320661)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 123709622509781) (lf 3244315)) (node (lf 981870491076804746) (lf 56630151012359) (lf 778331) (lf 3424599)) (node (lf 3825541159) (lf 7315628109) (lf 1630362445917470762) (lf 3383707))) (node (node (node (lf 647179) (lf 131955220676686) (lf 647179) (lf 647179)) (lf 32439284441139) (lf 5973385299) (lf 136905574121688)) (node (lf 118207768879239) (lf 136901614297257) (lf 9150593986187843240136) (lf 3309863)) (node (lf 270363) (lf 1035945575462789254) (lf 123709823844512) (lf 3514795)) (node (lf 1400875) (lf 5302214727) (lf 7584194637) (lf 128652524994576)))) (node (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 1053937981860438154) (lf 132505178595533) (lf 132506990739664)) (node (node (lf 7674638256168252833928) (lf 128658296356966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 12617996333166656897046) (lf 1711438234930348092)) (node (lf 101715631349909) (lf 12550824091) (lf 53332555817037) (lf 3359035)) (node (lf 123156108116112) (lf 50033081294923) (lf 127558852821190) (lf 3260781))) (node (node (node (lf 614411) (lf 123157516910646) (lf 614411) (lf 614411)) (lf 15906218125) (lf 8855378520966094717072) (lf 134706483585203)) (node (lf 14161436819) (lf 16443154581) (lf 53332287348809) (lf 3260675)) (node (lf 3959644179) (lf 516151) (lf 123709890928797) (lf 3162443)) (node (lf 100617059377319) (lf 120410416439435) (lf 136904835915945) (lf 3424633))) (node (node (node (lf 112711552835723) (lf 1785946) (lf 112711552835723) (lf 112711552835723)) (lf 62125695688745) (lf 120410819158163) (lf 136355885498548)) (node (lf 3691192343) (lf 101167352037526) (lf 136904298930391) (lf 3408159)) (node (lf 85837127663781805736280084) (lf 12027736550504451858438) (lf 1843297) (lf 3211609)) (node (lf 7046897705) (lf 15906480331) (lf 15906726059) (lf 3506559))) (node (node (node (lf 9961593105863934033926) (lf 123159664394326) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 63225878470707) (lf 6241820693) (lf 136904768684216)) (node (lf 819738705199775878) (lf 833265998702641304) (lf 51133398278171) (lf 3309867)) (node (lf 516119) (lf 7047028807) (lf 1859683) (lf 3342691)) (node (lf 58827831894059) (lf 114363102478534) (lf 132507057873101) (lf 85772107743256))))) (node (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 53331750412365) (lf 130307833036972)) (node (node (lf 44533509529617) (lf 123159932829786) (lf 44533509529617) (lf 44533509529617)) (lf 102816619602099) (lf 14832836821) (lf 1925339)) (node (lf 1253401) (lf 1531963) (lf 12765570287405265141786) (lf 3162419)) (node (lf 6509830173) (lf 14564270279) (lf 15705358563) (lf 3506535))) (node (node (node (lf 84122371432583) (lf 131951865233436) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 132506252353743) (lf 1990771)) (node (node (lf 3422773267) (lf 133056611369066) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 119311441649815) (lf 210015311609918)) (node (lf 6789122479188201341064) (lf 4094124077) (lf 6241869853) (lf 3350935)) (node (lf 1482925) (lf 58829174300683) (lf 66528037642343) (lf 3482023))) (node (node (node (lf 11476770955) (lf 1523770) (lf 11476770955) (lf 11476770955)) (lf 3154468903) (lf 63228026200147) (lf 2007157)) (node (lf 117108257235091) (lf 11437260579666835947542) (lf 66526426882073) (lf 3449251)) (node (lf 85232590957988797898440714) (lf 1745101) (lf 995415378645057692) (lf 3244369)) (node (lf 127005875364007) (lf 1053962173263995018) (lf 1080992019110232232) (lf 3219847))) (node (node (node (lf 918828891648401546) (lf 1982578) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524493969) (lf 133605361344659) (lf 13872528070710125199416)) (node (lf 3691175943) (lf 66524279136281) (lf 136904298930389) (lf 3178789)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 106390194929471084095537232) (lf 3490139)) (node (lf 12416589993) (lf 15906611405) (lf 1062978719843958954) (lf 102264245534736)))) (node (node (node (node (lf 188423) (lf 128653061865496) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 62128917192783) (lf 13577380161132188991568)) (node (node (lf 114910844559497) (lf 133055537627226) (lf 114910844559497) (lf 114910844559497)) (lf 133602810945683) (lf 14832803989) (lf 8657805373)) (node (lf 84628054252200188107210760) (lf 11584834534455804051498) (lf 14832853195) (lf 3408183)) (node (lf 53328528777241) (lf 15638077641) (lf 57731273482279) (lf 3359083))) (node (node (node (lf 110511187435657) (lf 1425454) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 123709085556881) (lf 63228563054643)) (node (node (lf 12013707411) (lf 136355683172466) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 118761685926038) (lf 8658034801)) (node (lf 7969822190145161576584) (lf 103916399599773) (lf 53332555702301) (lf 3227973)) (node (lf 56628003282983) (lf 12175328519691929477130) (lf 66527500754985) (lf 3424627))) (node (node (node (lf 13624500363) (lf 123157785346106) (lf 13624500363) (lf 13624500363)) (lf 96768768688294) (lf 63228026183699) (lf 8121131093)) (node (lf 117108525703317) (lf 101717107957911) (lf 53332287234073) (lf 3383707)) (node (lf 120407060603019) (lf 56630687899719) (lf 794719) (lf 3342675)) (node (lf 1035923583082487942) (lf 7315497035) (lf 59930565173323) (lf 3441021))) (node (node (node (lf 647185) (lf 123159127523406) (lf 647185) (lf 647185)) (lf 132503030800529) (lf 1089990970819895442) (lf 136905641238713)) (node (lf 100615582834835) (lf 101717107974297) (lf 123709622395033) (lf 3309861)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 123709890961617) (lf 3408225)) (node (lf 15637881001) (lf 1695823) (lf 62129722712109) (lf 119856431841296)))) (node (node (node (node (lf 4764917767) (lf 102265050841116) (lf 4764917767) (lf 4764917767)) (lf 129205167022219) (lf 62128917192721) (lf 132507057856689)) (node (node (lf 936845489248239752) (lf 131956428636256) (lf 936845489248239752) (lf 936845489248239752)) (lf 837769598330101906) (lf 48934106587207) (lf 7315628093)) (node (lf 119307817394327) (lf 12685107379) (lf 990912328639266970) (lf 3522871)) (node (lf 123705863905425) (lf 15638012041) (lf 1612345298024710182) (lf 3506539))) (node (node (node (lf 900812294652502150) (lf 113261912113206) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906250925) (lf 132505178546321) (lf 1666395090623021106)) (node (lf 14161207443) (lf 16443187381) (lf 1777753) (lf 3187075)) (node (lf 6107144219) (lf 4228341807) (lf 123709890977949) (lf 3162439)) (node (lf 56628003266567) (lf 120410282221707) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 112709673787531) (lf 136351925076026) (lf 112709673787531) (lf 112709673787531)) (lf 11745444006) (lf 133605092925651) (lf 136905641320629)) (node (lf 1237015) (lf 101167352135846) (lf 136903762043093) (lf 3391773)) (node (lf 981886983818403986) (lf 56630687883271) (lf 6376054863) (lf 3473751)) (node (lf 7046766631) (lf 7315496973) (lf 1630362445917274154) (lf 3408255))) (node (node (node (lf 385031) (lf 133054732320846) (lf 385031) (lf 385031)) (lf 63225610018867) (lf 6241820755) (lf 136905574121656)) (node (lf 118209782161559) (lf 136901614297241) (lf 9150562459341049888920) (lf 3326247)) (node (lf 270359) (lf 1646665) (lf 123709823778976) (lf 3539297)) (node (lf 32438747504683) (lf 12322848423588720623686) (lf 7584194605) (lf 131951059927056)))) (node (node (node (node (lf 11208417415) (lf 119857237147676) (lf 11208417415) (lf 11208417415)) (lf 1053944578930204810) (lf 114912858316945) (lf 132506990739632)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 12617996333166656798742) (lf 1711438234393477180)) (node (lf 119307817394325) (lf 12550758555) (lf 6510321755) (lf 3391803)) (node (lf 123156108083344) (lf 58829174317131) (lf 127558852821158) (lf 3309933))) (node (node (node (lf 2885902347) (lf 126456051843126) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 16309313747)) (node (lf 7748434236364146507923) (lf 9002857885867424759956) (lf 66526963769431) (lf 3293443)) (node (lf 6107127827) (lf 516143) (lf 123709890863261) (lf 3342667)) (node (lf 127005338443943) (lf 129206509461643) (lf 136905372803273) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 1835104) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 133604958691475) (lf 134706416484532)) (node (lf 5838675991) (lf 100617260679318) (lf 123709622509721) (lf 3440927)) (node (lf 85837127663781805736280076) (lf 118211393167559) (lf 53332555800657) (lf 3359067)) (node (lf 11879653543) (lf 13758980237) (lf 130307900137643) (lf 3539327))) (node (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 14564368595) (lf 1121530463204868280)) (node (lf 963853893275631750) (lf 1116994424628740264) (lf 51133398212635) (lf 3408175)) (node (lf 10551960982613844508694) (lf 5973352521) (lf 63229100089443) (lf 3359079)) (node (lf 58827026554891) (lf 13960339658) (lf 132507057873069) (lf 100065759117336))))) (node (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 62127843434573) (lf 131957301805228)) (node (node (lf 97316510998665) (lf 126458467762266) (lf 97316510998665) (lf 97316510998665)) (lf 100617462112403) (lf 16443449557) (lf 1925307)) (node (lf 48929945346069) (lf 33539064487963) (lf 121510733439179) (lf 3277107)) (node (lf 2214797329) (lf 15638012103) (lf 16242229475) (lf 3178857))) (node (node (node (lf 110510650499207) (lf 133051376877596) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 123709085573265) (lf 64329148555347)) (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (lf 7852171285) (lf 118211661586583) (lf 1056889)) (node (lf 7969714099905612644488) (lf 4094124061) (lf 6510321749) (lf 3547567)) (node (lf 12081004712) (lf 58829979607051) (lf 62129454243913) (lf 3506545))) (node (node (node (lf 13624254603) (lf 113262180548666) (lf 13624254603) (lf 13624254603)) (lf 11142112670088899674150) (lf 63228026216531) (lf 8121131123)) (node (lf 99516339626131) (lf 11437260579666835849238) (lf 66526963769429) (lf 3482023)) (node (lf 102814874558611) (lf 14228750536) (lf 6510338139) (lf 3162451)) (node (lf 127005338427527) (lf 1053962173398212746) (lf 1117020816129196200) (lf 3375485))) (node (node (node (lf 918828892453707914) (lf 2031736) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849705) (lf 1089990970954121427) (lf 13872528070710125068344)) (node (lf 5838659591) (lf 66524279021593) (lf 123709622493337) (lf 3195173)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 106390194929471084095537184) (lf 3539291)) (node (lf 11879653513) (lf 14832738445) (lf 1941613) (lf 1179664)))) (node (node (node (node (lf 319495) (lf 133051108442136) (lf 319495) (lf 319495)) (lf 102816082649227) (lf 53331750412305) (lf 13577380161132188991536)) (node (node (lf 114910844690577) (lf 136354072559706) (lf 114910844690577) (lf 114910844690577)) (lf 102816619585683) (lf 16443416725) (lf 7852630109)) (node (lf 84122774184073) (lf 11584834534455804051482) (lf 14698569931) (lf 3424567)) (node (lf 88521223381137) (lf 14027399305) (lf 1612345848116297798) (lf 3391851))) (node (node (node (lf 110512261177481) (lf 136351119769646) (lf 110512261177481) (lf 110512261177481)) (lf 15906218155) (lf 132505178579089) (lf 1666395641519816786)) (node (lf 14161191059) (lf 16443154611) (lf 972895731106496662) (lf 8658034785)) (node (lf 7969822190145161560200) (lf 103916332548268) (lf 6510321693) (lf 3260741)) (node (lf 56628540153895) (lf 120410416455883) (lf 13282196222757367775272) (lf 3473779))) (node (node (node (lf 909820593553113227) (lf 126456320278586) (lf 909820593553113227) (lf 909820593553113227)) (lf 96768768688294) (lf 12470404365078758055954) (lf 8121131061)) (node (lf 117110136316053) (lf 101717107859607) (lf 66526963769369) (lf 3244303)) (node (lf 120409073868947) (lf 56630687948871) (lf 6376087639) (lf 3359063)) (node (lf 1035927981128999046) (lf 6241787981) (lf 59930564976683) (lf 3506557))) (node (node (node (lf 5301985297) (lf 126457662455886) (lf 5301985297) (lf 5301985297)) (lf 1080961228892078224) (lf 1089990970954113170) (lf 136905641107641)) (node (lf 118207768879251) (lf 136901614297269) (lf 136904298930329) (lf 3326245)) (node (lf 8117414157133615890572) (lf 963883583378350214) (lf 123709890896033) (lf 3440993)) (node (lf 15637749897) (lf 5436465227) (lf 7315742797) (lf 123154966773776)))) (node (node (node (node (lf 4765048839) (lf 1277980) (lf 4765048839) (lf 4765048839)) (lf 837765199746654346) (lf 101553310987325458780586000) (lf 132507057660081)) (node (node (lf 936845490254913676) (lf 133055940280416) (lf 936845490254913676) (lf 936845490254913676)) (lf 1089971177462849682) (lf 48934106587159) (lf 1711438234930479196)) (node (lf 101715094462601) (lf 12685107371) (lf 1810525) (lf 3211577)) (node (lf 88521156264080) (lf 8560262142083443769480) (lf 128108608643271) (lf 3539307))) (node (node (node (lf 1138699) (lf 117659958689846) (lf 1138699) (lf 1138699)) (lf 12684992653) (lf 132506252353681) (lf 16443662547)) (node (lf 12013756563) (lf 12685058197) (lf 53332287348821) (lf 3195139)) (node (lf 50029725442067) (lf 516155) (lf 121510733455517) (lf 3211591)) (node (lf 56628540137479) (lf 129206375243915) (lf 132506789404841) (lf 3375481))) (node (node (node (lf 95118293049483) (lf 1687630) (lf 95118293049483) (lf 95118293049483)) (lf 1450033) (lf 118211795902611) (lf 136905641074869)) (node (lf 1677910035) (lf 101167352135830) (lf 119311441764505) (lf 3522845)) (node (lf 981886983818403978) (lf 12027664488512367419398) (lf 778327) (lf 3490135)) (node (lf 3825606697) (lf 14027432139) (lf 1630361895557480490) (lf 3441023))) (node (node (node (lf 647175) (lf 136353267253326) (lf 647175) (lf 647175)) (lf 63225878454323) (lf 7852433491) (lf 136905573990584)) (node (lf 118209782145171) (lf 136901614280857) (lf 1794139) (lf 3162411)) (node (lf 221207) (lf 5436416071) (lf 123709555343520) (lf 3228003)) (node (lf 58827026571307) (lf 114912858300615) (lf 7315497005) (lf 133050571571216)))) (node (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 123709085573321) (lf 1085497268139327664)) (node (node (lf 1812111379) (lf 133056342933606) (lf 1812111379) (lf 1812111379)) (lf 7852171315) (lf 12617996332616565440534) (lf 1056863)) (node (lf 101715094446217) (lf 846779546229620890) (lf 53332555816989) (lf 3473723)) (node (lf 160532187676712) (lf 58829979623499) (lf 127558852591782) (lf 3285391))) (node (node (node (lf 5033385995) (lf 128655075131446) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 1728595) (lf 16309313715)) (node (lf 15944596496403) (lf 1499191) (lf 53332287348761) (lf 3326211)) (node (lf 3959644171) (lf 178126521466952) (lf 1008927827197329612) (lf 3408207)) (node (lf 100616656707719) (lf 129207314768011) (lf 136905372803241) (lf 3506553))) (node (node (node (lf 112710479126669) (lf 1884262) (lf 112710479126669) (lf 112710479126669)) (lf 11215841098488869093392) (lf 133605361377491) (lf 136355885252788)) (node (lf 47832447000599) (lf 1515577) (lf 136903762043081) (lf 3473695)) (node (lf 121508719730843) (lf 127007486189767) (lf 53332555800609) (lf 3391835)) (node (lf 12416524455) (lf 14832771277) (lf 15772442827) (lf 83572547584016))) (node (node (node (lf 3288604689) (lf 128657222615126) (lf 3288604689) (lf 3288604689)) (lf 11289668611578937106450) (lf 14832804051) (lf 1990891)) (node (lf 963870386017198226) (lf 1116994424628740248) (lf 12765570287955625001034) (lf 3522863)) (node (lf 1318945) (lf 5436416009) (lf 194620672491619) (lf 3408231)) (node (lf 58827831861259) (lf 13960339654) (lf 132507057627309) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9763f3825d1059 0x22be206854b07e9 0xff2458c38b068d 0xe0c1fe48b38806) (w 0x1f4c3be48b58802 0x1b663e986d8916f 0x22e644885a51131 0xff245dc4cf1015)) (q (w 0x22ec44848bd883a 0x1ef43dd48bb9142 0x23060a1884c917f 0xd1a461c5830b35) (w 0x1ef43b748c589c2 0x198a3ddc7bb118f 0x1b643b548c98b4a 0x1b343e886a49197))) (q (q (w 0x233e3e987b6919b 0x1f42468c7d30ed5 0x1a943b588d38fa6 0x1eda46bc56b11ab) (w 0x23242c788d9916e 0x1da437648db8b4a 0x237619f819f0e62 0x165446fc6c70f05)) (q (w 0x234e46987b691c3 0x239646488e38d4a 0x1722385c8cf0e15 0xf5c45848cf83c6) (w 0x22474c3ff11cf 0xd741b483470766 0x23b61eb83fe91d7 0x1f44477c7d30f41)))) (q (q (q (w 0x1074211834691e3 0x1efe36487be91e7 0x95247ac6cb0dc5 0x6cc12348f78422) (w 0x23ee20183fe91f3 0x1f7247ec7db0d49 0x1b8c47fc6a50d96 0x24061a483fe8dc7)) (q (w 0x12c2481c33b1065 0x23a4200490581e6 0x241e1dd840091d3 0x242643c8367110d) (w 0x1c12485c42707fd 0x16642e347058f86 0xad432f490d870e 0x193c19186988cbf))) (q (q (w 0xf8430e490f8d4e 0xe2c25849118c46 0x23bc3be49138706 0x23be13182508efb) (w 0x64442e49158412 0x239e23e88e6922f 0x1672396c7b50e59 0x138c33d4919838a)) (q (w 0x247621285769237 0x1d0248fc7730ee1 0x10c42bb47418f4a 0x1d0e3b987429243) (w 0x15a2362c6c50e1d 0x534004470f9196 0x1f4c3ae49238292 0x1c82492c76b0ebb))))) (q (q (q (q (w 0x1f2c38e49278d92 0x249e49387649253 0x24ae0a3814b0011 0xfe2496c75d0f8d) (w 0x1f5c352492f86ce 0x23fe47f87148faf 0x2312498c3bb10ad 0x1c0aa48c589ae)) (q (w 0x10641a3415582ae 0x2162499c85702af 0x1efc33349358aae 0x1c4e36487128f7f) (w 0x1b7449bc7bd0ea5 0x1d3a49dc49d1273 0x24f63db874f8fa6 0x1bfa49fc6c50db9))) (q (q (w 0x1efc3ab46ff8d96 0x250610382508f7f 0x210a4a1c1c505b9 0x210e41d8837097a) (w 0x1f223a7c74f0ed5 0x1b2437049458f96 0x1b8627186768d93 0x67c38b87c50dcd)) (q (w 0x252617a82d6928f 0x1bba4a5c729067d 0x952360c19f0d82 0x118425646ef8596) (w 0xc3c494870c929b 0x714129494f8592 0x254e3e5875e92a3 0x255e28089558ea2)))) (q (q (q (w 0xffa4acc6a710cd 0x18b42ca495b86ce 0x12340b180d28c5b 0xf641a34163856e) (w 0x257620c857507f2 0x20ae19e83371055 0x9524afc1c50b3d 0xdcc0268961838a)) (q (w 0x21924b1c3ff07fa 0x1a0c4b2c85b088e 0xcf441649678d12 0x25ae2d2859292d3) (w 0x34a4b6c57d1125 0x4d4442496f855a 0x83c1284971903e 0x2446131891092e7))) (q (q (w 0x12b24bac5ff0c35 0x25e626b897788ae 0x188430e838d0b8d 0x1f6e3b987da92f7) (w 0x25f6076828f05ad 0x25fe1c583910c45 0x22123d1c6c70f45 0x181a4c0c81f0a4a)) (q (w 0xd1421e460787c2 0x1f4c3c649838686 0x7ec188478d8f6e 0x68c17f4985864e) (w 0x1ef43d642ff8602 0x1eb602280908603 0xffa3d4c7d30f51 0xda401147d386d2)))))) (q (q (q (q (q (w 0x26263d487a0930f 0x1ee24c5c1ed072d 0x81412847b9928a 0x263e3e186b2931b) (w 0x26460cf80010dca 0x1eaa0fbc1f703fa 0x1ea43db49938f96 0x26560d485948f53)) (q (w 0x1eae3d587cb0efd 0xb4a4cbc6350b2a 0x1acc00042d384e2 0xe0c1b946b38d6a) (w 0x266600f83fe8d6b 0x9ec4cdc6470c65 0x100435a83fc933b 0x267e115821c8d6b))) (q (q (w 0x20be42a81fb105d 0x1c8a4d0c421068d 0x191c34d46cb8d96 0x1c4636387108e47) (w 0x10024d1c3bd0801 0x3bc25549a58772 0x1ac3f749a7918a 0x1e963d287929353)) (q (w 0x8c412849ab8e3e 0x77412849ad845a 0x1c463888782935f 0xc423c1c27b061d) (w 0x26ae0fd85d51356 0x11aa3c7c7cb0f1d 0x1b2c18649b18902 0x1ca43e187469367)))) (q (q (q (w 0x26d62d1858e8e8f 0x15c239dc7c30e75 0x17a434e49b7884a 0x26ee17288669373) (w 0xd1a4dec35f07fd 0x12cc256835d09a6 0xebc0048461137f 0x27062a9885b0776)) (q (w 0x270e2a983bb10b5 0x216a4e2c0f70012 0x27144e049c78aa6 0x156442b49c1926a) (w 0x12c24e0c9c1138b 0x12c24e4c4d906ba 0x11f423f857107ee 0x272e4e489bf068e))) (q (q (w 0x27062a689c110b9 0x13641a383af138d 0x8425884b308fa 0x27064e0801d126a) (w 0x27044e6c54d10b9 0x27324e0c55910ae 0xfb41fd89131266 0x12c4259847d1382)) (q (w 0x271400e89350042 0x27462f48610939f 0x10023c0c7bd0f01 0x107c49947bd86ce) (w 0x14cc2b849d390ae 0x114c1ae84a1068e 0x114c4eac9d307f6 0x14cc1a349d790ae))))) (q (q (q (q (w 0x134c298857093b3 0x248c0cb857293b7 0x134c29880f50a2a 0x106421389d3137e) (w 0x217442d89d707fa 0x156442b854d0aa6 0x270649a89c1139e 0x248c4e7c327102d)) (q (w 0x35400e827b129e 0x4c44df884510ca 0x14c428a86890d02 0x20cc49a81a90d46) (w 0xfb44e989c71382 0x84259494f8832 0x12141a349c1803a 0xff44a789cc93af))) (q (q (w 0xd741fc494f938a 0x15644ea885693bb 0xff24eac94f126a 0x216c2a8885713a6) (w 0x12412849d593aa 0x275422989c693bf 0x12c24a7c94f126a 0x27324eac01d0042)) (q (w 0x276c1a3494f929e 0x154c42e885b075e 0x24d41fb835d0a9a 0x19cc43349db929e) (w 0x27124f0c6450c8e 0xebc1a349db93b6 0x156442e885709a6 0x24d423084a90a9a)))) (q (q (q (w 0x154c42d89db129e 0x274c1ff49e38012 0x15342ac885d10ae 0x278c4f2c34313b6) (w 0x152c498885a93c7 0x69413749318a8e 0x253c4e189e293cf 0x114c26984a89387)) (q (w 0x154442d83b5068e 0x21744f289db126a 0x24c64a789e31262 0x24c649889c310ad) (w 0x2704473c8e70961 0x744ed894f126a 0x27144ed83ff1262 0x1be03788569263))) (q (q (w 0x186c31081e90b8d 0x270e2598858929f 0x276e26984d9068d 0x261a4f1c3690965) (w 0xd1c00484b10726 0xeec229846111d6 0x26fc4e64393875e 0x215c1d789310726)) (q (w 0x13ac1a343938ab2 0x271c1c9893491d7 0x18bc3d486668727 0x261e13882dc8f53) (w 0x274a4f2c1a10605 0x7ec42249e98ab2 0x27b623f834693d7 0x19cc33d82b50cb9))))))) (q (q (q (q (q (q (w 0x91c2c685d293df 0x1e8437e87930c1e 0x1c7c36686c30d8e 0x17a4188871b0e3a) (w 0x7ec351869f064e 0xe4e1c983fc8d3f 0x2712361c53113b1 0x97434f43938726)) (q (w 0x1b1e26286668d3f 0x94a34fc69f1059 0x168c4f046cd84de 0x114c4df46fd8c5e) (w 0x216c42b89d30832 0xe4c49a85530ab2 0x141c1fd4393939a 0x107c1ae84a90a0f))) (q (q (w 0x14cc4ed8531068e 0x15f4430471b939a 0x1c6c4e2471d90be 0x24cc1d783fa8e37) (w 0x12a426c84d313b6 0x215c0588009003e 0x15c41fb84a88e3f 0x1c7c28a83af13b6)) (q (w 0x27341c9855910ae 0xeec4e2471f8e36 0x1e4e38f871b0a2a 0xd9c431869f10bd) (w 0xff42008427084a 0x156412a886110ae 0x12442288170d0a 0x4c40258151029a)))) (q (q (q (w 0x2734498871f0f26 0x27344f485708d3f 0x114c1c984a30e36 0x12c1fe43938d3e) (w 0x164c38882c68d3f 0x19dc0f685c48e23 0x84c12a471b8ce6 0xe4e1c989c68e3f)) (q (w 0xffa3c9c7a50ba9 0xe4c49a4931870a 0x55e20f81568727 0x732499c42507f1) (w 0x24d616e82d703be 0xcfc000898f0e51 0x9cc13c89908e53 0x12b423f8572931f))) (q (q (w 0x271e2188346938b 0x27362bb83df0ae5 0xdba017c02f068d 0xd142a149d3870a) (w 0x10542b545418a82 0x276602584008a87 0x24123d3c7730f4d 0x7b433b4905918a)) (q (w 0xf9c04a49e98ce6 0x3740be43e787be 0xa1c16b49f18aae 0x27d63e586da93e7) (w 0x234e35288d30ccd 0x23542b349f78c8e 0x27ee4a987d493f3 0x14744fec6a509fe))))) (q (q (q (q (w 0x1ca24ffc5470d56 0x167a500c39b0746 0x12b2501c38d0706 0x64c21d4a0589b6) (w 0xd141a185710ae6 0x28261f28604940f 0x282e2eb830b0c69 0x283625384a50921)) (q (w 0xd2507c5e90ba1 0x28460f5801b0712 0x15aa509c5b30c45 0x5f23a7c49d0e9e) (w 0x1d7a50ac143066e 0x140c50a875f93ea 0x1cb43a249f58286 0x1ca220bc417067e))) (q (q (w 0xd1a396c4490882 0x23aa3a2c4ed09ce 0x10ac4e348eb89ca 0xe8409a8502938f) (w 0x186c11a8a08942f 0x81c0d34a198c46 0x71c0de8a1b8012 0x287e465856a943b)) (q (w 0x288619b813302f9 0x288e3ef81830ff5 0x140a512c3670965 0x26bc12a4a278a3a) (w 0x28a61cc83fc935f 0x28ae28089250acd 0x1cf2516c1eb0065 0x41d586bf0e4a)))) (q (q (q (w 0x1e9e3d38770945f 0x28c62d384130c19 0x1d5a47fc8ff0589 0x5f2389c2c50e26) (w 0x231c2b34a338dc6 0x287c0be47538ea6 0x287e206860c918f 0x13a49dc93b02f9)) (q (w 0x10242b54a3580a2 0x28e60ee81cc946f 0x1f6e35287db0ead 0x1b8c50a4a3b893a) (w 0x1f563ea86a48dc7 0x1a5c3e4c7c90f96 0x6fc17882da947b 0x290628e89f8947f))) (q (q (w 0x28ea399c733067d 0xff251dc0e90676 0x23442b24a43884a 0x1dcc3ab47d18fa2) (w 0x23460ca85768eaf 0xc4c522c6cb0fb9 0x1c9c38a4a478d4a 0x292621283fe8e2b)) (q (w 0x292e254801f0959 0xd24526c40307f1 0x294617a8676949f 0x1a72529c327061d) (w 0x1dc63b887730f9e 0x12a23e7c7150591 0xb6a52aca4b06e2 0x29660108a57803e)))))) (q (q (q (q (q (w 0x1c6a52dc2f30cf5 0x136c2b84a5d89b6 0xb5c00e81cc94bf 0x50c5234a6185aa) (w 0x2996074817c94c7 0x299e1f283e10ae1 0x163a478c8f10d49 0x79416d4a698b4a)) (q (w 0x16740ef867a94d7 0x7042ce4a6d8b76 0xdba538c5bb14df 0x166c539c59d0042) (w 0x29de1b585a094eb 0x233e2cd88cf0b41 0xff253cc5b30ce5 0x100c5144a7b877a))) (q (q (w 0x29fe1d883fc94fb 0x50c1894a8182ae 0x2a0e17a82da8627 0x1712540ca81068d) (w 0x2a1e33d8a8583c6 0xcfa544c1430a05 0x1eec33147318e62 0x1f663ec86a48f77)) (q (w 0x2a2e1d8841b07f9 0x163c2ca81d50b61 0x2a3626d8a548b63 0xcfa3e8c7d10d49) (w 0x13a433b47478e8e 0x1d963b98764951f 0xb123b9ca450d49 0x1940b64a4581d2)))) (q (q (q (w 0x2a4e06684909523 0x15a23b9c773061d 0x27ec28048d591aa 0x12142bb49fb8d4a) (w 0xd3c4574a958aea 0x2a5e1b384a8915f 0x25ba54cc5b30c35 0x1ab4464496f815a)) (q (w 0x25e607789789193 0x28fa50ac5531429 0x151c5134a3f81e2 0x236e35688da944f) (w 0x29922a1c6b10a85 0x14ec5034a658676 0x1d3e2a4874e940f 0x231a520c5471481))) (q (q (w 0x151c51548c78a9a 0x25761a0895c9457 0x235ec6bd0001 0x1adc00046bf8d7e) (w 0x1ae635c80008d6f 0x67a000c6bb0001 0x1b9c0cf46bb8dca 0x1b9e374819e8dcb)) (q (w 0x67a374c6eb033d 0x1cac19f419f8dda 0xcfe397833e8dd7 0x1b52352c7dd0d49) (w 0x1c9c36846d58f96 0x1b5e39386d68da3 0x1bda376c7c30e69 0x1f1435b46f78f86))))) (q (q (q (q (w 0x1b963e286e48d6f 0x1dda375c7c50dd5 0x1ed435c47278f6a 0x1b9e3da86e68d73) (w 0x2395c79f0f35 0x1e7c37440018f3e 0xcfe3cf833e8dd3 0x1af2397c7690e95)) (q (w 0x1da439846bd8ed2 0x1bd639286f48e63 0x243235fc7250d7d 0x155c532472583c6) (w 0xcd619a89848e6b 0x258a3a5c55313e9 0x1aac52047698006 0x1e6e2ab8a3a8eef))) (q (q (w 0x24dc2828177093d 0x1e7e3ea87d712a6 0x1cfa3dac5e90c19 0x171c311473f92a6) (w 0x1f0e30282350342 0x7323e2c13914a5 0xecc1fe40198032 0x1f764a987d48f97)) (q (w 0x1882486c3a113f9 0xdf446e496387ca 0x16ac2d688dc930b 0x1405a893493eb) (w 0x28ee478861093fb 0xff2520c6bd0e11 0x4d439a4a53875e 0x188c11a860494cb)))) (q (q (q (w 0x38c35f4a9b8c36 0x24b42814a9d81ce 0x149409c869d125b 0x194c53c4a9f864e) (w 0x23c6478860c9543 0xff2551c525142d 0x2d42344aa587b2 0x2aa60c98574954f)) (q (w 0x167a555c53d085a 0x4d44f84aad8352 0x2ac612b8096955f 0x28ea559c5b31431) (w 0x77416a4a3b8bd2 0x2ade2728aa0956b 0x1dfa55cc44d1401 0x255424d477f928a))) (q (q (w 0x131406e8abb8a02 0x1f2434d4abd888e 0x13fc3b28784957f 0x1e161d0834f0b1e) (w 0x13fc31785cd0d2d 0xdcc1ff45cd928a 0xf14561c0031583 0x1f143158500958b)) (q (w 0x18ac34d47c58d36 0x2b1e39887888c57 0x8a42fc87310f39 0x23243c68a0e8f3b) (w 0x23723c6c6470afa 0xd6246ec5f50be6 0x12b2564c6bf0e72 0x4e43e24acb887e)))))))) (q (q (q (q (q (q (q (w 0xd3c2c747c58a4a 0x4d42928500959b 0x27f605d89fc959f 0x1142568c3490965) (w 0x441ad47478e8e 0x2b4e03b872886b7 0x1a5a3e8c40d0fa1 0x2d42364ad58bd2)) (q (w 0x166a56bc4b10952 0x2b6e1b18ad98b6a 0x166a56ec0770d7d 0xe0c30d4adf86c6) (w 0x1cbc3bc4ae1870e 0xfd2571c58108a2 0x3d4258435b86b6 0x1ccc03986be95cb))) (q (q (w 0xf3c1e583f495cf 0xec00686be95d3 0xf6c1e14aeb87ea 0x2bb607984b28787) (w 0xeb61fa803b0759 0x1742577c3490961 0x1e2a578c3d30796 0x191c56a478b8d82)) (q (w 0x7c601581f095ab 0x2bce2d083870b39 0x22387c70f02f9 0x2f257ac0f301de) (w 0x271c2ba4af78182 0x2bee0738a0095f3 0x183257ec34f0931 0x2bfe20385f38be6)))) (q (q (q (w 0x2c061a1838315ad 0xd8e1a1836315ad 0x2c0e1a085b51535 0x18ca582c0d51595) (w 0x2c261388b07887e 0xd1a585c29105a9 0x80a586c5390a6e 0x16ba101c6e70df2)) (q (w 0x1dc42b446f9958e 0x72a563c52f064e 0x2c3e2ce859b0042 0xb7416d82a90531) (w 0x2c4e25a86769623 0x2c5622580e3093d 0xd1a58bc5bd068d 0x166a58cc4df09aa))) (q (q (w 0x16e456f4b1b8b72 0x149c25b856495bf 0x166c1c28a74963b 0x13c42748346963f) (w 0x2c8e24589ee9643 0x22c2592c5b314f2 0x27ba458c48507be 0x186a593c3430b7a)) (q (w 0x7940d34b298bf6 0x12c42cc82da9657 0xb4e16f82d2965b 0x16c2379c6bd0de5) (w 0x12ec25b87310f12 0x62406e874e8f13 0xd0c1c689ee8e9f 0x1dc35f873c965f))))) (q (q (q (q (w 0xd3c58a83ad00e6 0x1aec37b8200875b 0x1f5c180862e9663 0x2b9a59ac57d1667) (w 0xb72573c4430896 0x168c2c94b37851e 0x2cee17786769673 0x1972257c43f095d)) (q (w 0x16ec52d4b3d8572 0x2cfe015812c94b7 0x2d061eb83d914bd 0x2d0e2e281a30cb9) (w 0x24a55cc4451571 0x24942814b4582fe 0x111c57e4b478ace 0x2ca64e38b2895fb))) (q (q (w 0x2cea3edc7db15f9 0x29b45874b3b8caa 0x2d2e1c58b029693 0x1e525a6c0db02f9) (w 0x10343da4b4f923e 0x2d4621f8a548f6b 0x1f125a9c58315bd 0xee41fe47c5864e)) (q (w 0x2d5e0b8850096ab 0x166a5acc5fb068d 0x15f42c74b5b86ce 0x2d7e32b867696bb) (w 0x1002380c6e50e01 0x1cec1d54b618732 0xbd45a443ab9296 0x24042c7473b8cf6)))) (q (q (q (w 0x191433e4b498b46 0x7c00d812a96c7 0x541ac4b6586e6 0x2b5a00ac49b0932) (w 0x2f25b3c34306ba 0x1cdc1ab4b69818a 0x5e2c886eb002e 0x6be2d681af0b21)) (q (w 0x19422d6c3490b1d 0x275a328c7310f66 0x23d450a47b387b2 0x118c07b84ac93af) (w 0x2db61d888bc96d7 0x24bc5b7c3db0c35 0xff25b8c41b0b66 0xec41fc4b7387b6))) (q (q (w 0x268620d89a096eb 0xd1c21085bd1535 0x277621089dc96ef 0x13ca5bcc6810789) (w 0x2852279c341068a 0xf6c3e14b7b81d2 0x2dbe5b78a9a8f87 0x2a6a3e1c7c3129d)) (q (w 0x19fc5bec3ff070e 0xffa5bfc4210682 0xf644f64b818852 0x2e0e383827e93db) (w 0x1e9e30687a70ad5 0x2a6a5c2c50f0801 0xebc2c78b878b46 0x2e261ff83fd0692)))))) (q (q (q (q (q (w 0x29da5c5c1ff0bad 0xdac1ff4b8d8392 0x2e4623e846c971f 0x28925c9c3671345) (w 0x19da5cac0b90162 0xe444674b97859e 0x1eec2b54b998b36 0x2e6e3ab87b08f77)) (q (w 0x2e762dd82f90cf5 0xd1a58dc35f1635 0x111c24d4b9f87c2 0x2e8e22384989743) (w 0x19a25d2c5a50c25 0x255424f48e391c6 0x249c1884ba789fe 0x2ea652988ea924f))) (q (q (w 0xc425d5c48b068d 0xf9430d4bad8d96 0x16cc2cd4baf868e 0x2ece2458b3c9763) (w 0x1dc629787710acd 0x19d25dac4870cb9 0x193446e4bb78572 0x4e428048dd8c9e)) (q (w 0x2eee05a80089773 0xda42584bbd803a 0x2f0626e84b0977f 0x2f0e200841d0789) (w 0x23a25e2c3270d39 0x278c1b484b108fa 0x2f2621483fc978f 0x2f2e09d813f0d7d)))) (q (q (q (w 0x2f3629e853b068d 0x191c3174bcf8ae2 0x2f4e28f8a2a97a3 0x9425eac06d1069) (w 0x185c1284bd784d2 0x2f6623e84688c2f 0x2f6e4d781cf04a9 0x255e5d1844712ad)) (q (w 0x9525eec02104a9 0x190a5efc253133e 0x2ca4475428d851a 0x6f42ce4be189ca) (w 0x2a9e23e8aa697c7 0x12621ebc3d70789 0x15d24aac50512aa 0x51c0b44be5884e))) (q (q (w 0x23642c94be7818e 0x2ac0b748d98cd2 0x78c0e74be982d6 0x2fb60de824c97d7) (w 0x59c0b4823700c9 0x2fc609c833497df 0x9525f9c35f068d 0x2c40044bf58352)) (q (w 0x2fe61b483fa97ef 0x3dc5fdc0f90011 0x2c8e591867297fb 0x2d0e4f78b430e35) (w 0x18ba5ffc4a111d1 0xabc14b47ab8f56 0x12a45de84b09803 0x3016131897a9807))))) (q (q (q (q (w 0x18641284c078342 0x302e1ae84009813 0x22606cb910961 0xf5c1ff4c0f8166) (w 0x239e47383fe87af 0xdc2608c5f10d31 0x304e25984ad070a 0x22fc3324c1588c2)) (q (w 0x30660e18bde982f 0x72a60dc1c505b5 0x72e2cd85a103c6 0xda44f1847d0961) (w 0x307e21487ee983b 0x49a610c3670b41 0xd9c0e54c238712 0x77c14c82d6984b))) (q (q (w 0x309e58881cd0346 0x2642606cc0d0965 0x18ca0d6c1b5035a 0xf7c21e41b584f6) (w 0x30a64c98632887b 0xb0a615c6ff048d 0x239c5124c2d84f6 0x2ffa473c3670f7a)) (q (w 0xd9c2cf4bff88fa 0xe441c384b0985f 0x1ee63dc86989863 0x16725bec42116f9) (w 0xc8c1864c338b66 0x55a199c33304e6 0xf1261ac5770a76 0x25fc5ac45df8bbe)))) (q (q (q (w 0x261e0d4898696b3 0x19ca61bc3d90789 0xe1c1b949b5936a 0x30ee1c283729873) (w 0x2fe09b80bf02b5 0x186a09bc57d0c61 0x1ac3f44c3d8b7a 0x10343d347e980f2)) (q (w 0x3a424d47a78d62 0x21740c587e6987f 0x310e099881e9883 0x1832622c52f0acd) (w 0x1fa44164c478d52 0x287e3588a1e9893 0x215a4d9c9b30d49 0x1af437d4c4b80f2))) (q (q (w 0xcdc41846fb8402 0x1a0c14b4c4d8676 0x11fc2364c4f863e 0x70c12a450b8a16) (w 0x1bbe377831e98a3 0x1a841d0892d1371 0x1ee4332492d8d46 0x8140d347b98d42)) (q (w 0x3156477886298a7 0x315e0e180f105b9 0x217c3e685a5182d 0x95429281c50d2e) (w 0x315c004814b102e 0x1a2442d86a10636 0x17a434188650c8e 0xb7c377868710c2))))))) (q (q (q (q (q (q (w 0x25a462982f510ce 0x211448182ed05e2 0x21146298c55066e 0xbc40d38969066e) (w 0x270a377c90305da 0x2b3c2ca84470692 0x1f36351875d116e 0x1a5c43185e71809)) (q (w 0x15f43e687c715aa 0x714323852510be 0x219442d88170352 0x2e40a382dd10c2) (w 0xc7c34386830d12 0x1a8437780ed051e 0x211462982f510ce 0xbc40d38969066e))) (q (q (w 0x1ee2377c90305da 0x25ec43185e90b4a 0x21940e2864710be 0x1a1c341824d10c2) (w 0xc84118823910ce 0x211462981a70dde 0x240c17682f505e2 0x1bbe16f833712d2)) (q (w 0x188c3dcc3e10c09 0xb2c17e47cd8c3a 0x8a17ec1df0552 0x2bcc1b7402386d6) (w 0x30162c185a09387 0x305e42f834f10b1 0x77e0f281df0499 0x11a262ac3490b41)))) (q (q (q (w 0xa40934c5788fe 0x9541048bde8053 0x103c20a887298b3 0x2a7e1d08a9e98b7) (w 0x201a5e9c6a117a5 0x171a62ec88f099e 0x271c3114c5f9862 0x318e15482dc98c3)) (q (w 0x3196426851f1029 0x304a633c3a107e9 0x70c16e4c6988c6 0x1474297881c98d7) (w 0x31be323887498db 0x1512606c6831819 0x2aea638c573139a 0x2cc6274abb8d46))) (q (q (w 0x1d4c5d04c73863e 0x31d62be883c8ea7 0x31de1d1839b0e59 0x151263cc1c704a9) (w 0x26022a2c3410686 0x71c129498198da 0x1a0c2c4859c98f7 0x10cc1a34c7d8d0e)) (q (w 0x741294c7f885a 0x179433f85869903 0x19dc1c88a849907 0xd0c5434c858cea) (w 0x2a1e642865d090e 0x75c15083cf1309 0x1a6434b860d044e 0x15a24c2c6a90c1e))))) (q (q (q (q (w 0x16943074c87881a 0x322e01681269913 0x2c0e1a189c71605 0x15c2646c5b30c39) (w 0xe842814c8f938e 0x324e21a83469923 0x32562b9848b18e1 0xdc23d5c7ab0b1d)) (q (w 0x325e2368ad7000a 0x23c635485e911e1 0x19c40f683910b91 0x326e0fd85d29933) (w 0x11a264ec5bb0b39 0x5621b7c36f000a 0x109c1fe4c9f8096 0x328e355885c9943))) (q (q (w 0x23862be88e10fb1 0x1ffa5d3c447174d 0x1722652c855098a 0x13144044ca7871a) (w 0x12fc44c4ca9897a 0xa62408cca91022 0x18ee157863b0176 0x30261c68c090b89)) (q (w 0x32a61a183450875 0x1832655c2af05a9 0x2e42564cad8f42 0x12a41c38a54995f) (w 0x1dfe3bf85909963 0xb6c16a80b30531 0x32d610982509967 0x32de1a087451241)))) (q (q (q (w 0x32e621284370fd1 0x1f3433a848716b1 0xc5416a4b598cf6 0x78c1294cbb9966) (w 0x30241ff4cbd83d2 0xd045be4cbf9872 0xd041e288b496fb 0x330e2df87cc9983)) (q (w 0x1be25a6c1811699 0xe2401946f98696 0x21042068834998b 0x33264ed8576998f) (w 0x1afa665c0cb025d 0x1f8a666c73300e2 0xbdc6654bd597aa 0x128c5534ccb9642))) (q (q (w 0x142e05c850a954f 0x2742544c5531511 0xcac5f349d18d52 0x10862108c3c97cf) (w 0x26e2391c6a70e45 0x155c61f49b98d52 0x2e862a78ba0987f 0x285a635c0f918d5)) (q (w 0x154c5674a178aa2 0x2a8e2a88aa2959f 0x2c022a4c5491639 0x154457e4b018716) (w 0x2c7626f836295fb 0x2aba2abc5571629 0x152c3d34aaf8302 0x2c563588c868f4f)))))) (q (q (q (q (q (w 0x2af24aec34512b9 0x1ac43da4abd8a9e 0x1d3e25f874e8f6b 0x330a3edc5510fb5) (w 0xd3c37c4c878342 0x239635688e48df3 0x1f424fbc6a713ed 0x153c4aa47d18d62)) (q (w 0x1eee35787ba92ab 0x1e7a2aac5550f09 0x15641d647858ab2 0x3fc0028100875b) (w 0x4063588a3081ff 0x2bfa2a4c6ab0a91 0x153c5d145598d52 0x28c626f8b668f3f))) (q (q (w 0x2c5257fc6891819 0x1ab456a4b158a96 0x1f462a587d095ab 0x2b1a486c5511219) (w 0x153c4ab4ac78d56 0x2e8e2a78ba692af 0x1ea5d3c9af197d 0x2c42606c6b90d9e)) (q (w 0x9a46304cbf8386 0x1e7c32387be9987 0x2f4e2238bd28f7f 0x160e461858314e5) (w 0x267a461c57d0b21 0x94c12a804d0bc6 0x16645f54a7387fa 0x1a843b84beb8042)))) (q (q (q (w 0x103c40c47718d46 0x8bc10e4ccf8fc2 0x1812668c5dd009a 0x6ec0d34cd38682) (w 0x6a41294cd584a6 0x33661b884b099af 0x286a669ccd30b8d 0x174a50dc2890526)) (q (w 0x33041b94cdb8bd2 0x17862f0858899bb 0x17262ce8af30b91 0x337e2d1834912bd) (w 0x1b96372871705d1 0xd1423f843b0ae1 0x17404b443b8686 0x16be3c585ae99c3))) (q (q (w 0x1cb23c5c5b30ce9 0x147c5a34ce3869a 0x33964c08956968f 0x1622673cc0f05a9) (w 0x1a145ef4ce98512 0x227c2d288ac99d7 0x270e4e185a0915b 0x33b600183bd0d69)) (q (w 0x225c4428ba110f5 0x33c61d0850499df 0x2d1a679c3a10bad 0x23ba351c6a30d42) (w 0x2c40a94b47840a 0x33de343858899eb 0x276a67cc0f505ad 0x1dfc34c4cfb8a7a))))) (q (q (q (q (w 0x1dfe35085e90afa 0x2af609a85251579 0x69a67ec1c50b91 0x120432e4cff850a) (w 0x340e32388a89a03 0x169431889890c1d 0x2d0a4c4c6a10afa 0x15f45664d058916)) (q (w 0x341e2d28664959b 0x1afa380c70104bd 0x9544b44d0981b2 0xcac142831e9a17) (w 0x343e0a3831e9a1b 0x740df8cff05ad 0x24b6292892c9a23 0x19ea689c4c51741))) (q (q (w 0x18ca68ac38d0716 0x13bc07e4b9b9736 0xa1432e4d1789b6 0x52c6864d198522) (w 0xc7c05882d69a37 0x16943bf4d1d851e 0x6ec129477f8c8e 0x334e66987cc9a3f)) (q (w 0xb52690c0f705ad 0x1341fe4d23838a 0x1a9c3e487229a4b 0x349e21286228f93) (w 0x19d4694cbb50cf5 0x34b613d82c49a57 0x34be17782f3034d 0x2ed432e84811495)))) (q (q (q (w 0x34ce14382d49a63 0x2c3a69ac1331039 0xcdc4d54b0f8b66 0x21b41d088849357) (w 0x34e621783469a6f 0x94a69ac1431a69 0x36c4024d3b839e 0x6cc388480581d2)) (q (w 0x20c40fd883e8e23 0x30b619b8c2c9a7b 0x212269fc1351029 0x20da6a0c7ff01ba) (w 0x1ff640287fd01ba 0x1a92402c3990ba9 0x10a431148379856 0xcdc35487d89857))) (q (q (w 0x351607482c69a87 0x26ba3b9c3370ee5 0x121c32f4d478422 0x352603c886c8cbf) (w 0xc17b82ef01f5 0x121c32c4d4b800e 0x59402f853e9a9b 0x1d5c6774d4f82d2)) (q (w 0x6d622381b499df 0x326a12ec25d10c5 0x6944f24d518bd2 0x249e493850293cb) (w 0x8ee11d8235012d 0x1faa6a9c51702d5 0x149c39847eb80d6 0x17ce20885f29aab))))))))) (q (q (q (q (q (q (q (q (w 0x355e29585270e65 0x355251bc4cb146d 0x18946594d558a56 0x356e3bc85809ab3) (w 0x6e253bc1c714ed 0x6a447b40138026 0x167465e85c89abb 0xb8c17086c09abf)) (q (w 0x358e02881649ac3 0xb526b2c1c511ed 0x1e942e94d6799fe 0x35ae28e85689ad3) (w 0xff26b6c3bb1779 0x6343b84d6f8776 0x1dc609f86b2831b 0x23326b8c3b91485))) (q (q (w 0x13bc33b4d73866e 0x32760de8c9c9aeb 0x35de646822f0f99 0x69a5d6cbad0d49) (w 0x35ee1338d7984c6 0x15da6bec3991485 0x14ec63f4d7f884e 0x290a6c0c5770ae6)) (q (w 0x173c2814d83875e 0x2adc4e34d858d3a 0x36260de82529b0f 0x9326c5c41914a5) (w 0x10546b54d8d8352 0x31fc2bb4d6b8d52 0x364607286b29b1f 0x1c3a6c9c4190e89)))) (q (q (q (w 0x153419b81430a3a 0xe3c3114d958d56 0x55c2b84d97872a 0x2c1e3228b069b33) (w 0x15e26cdc5bd18c1 0x13942b94d9d98fe 0x12240b74d9f95f2 0x1e0e19b87828913)) (q (w 0x15cc2ba84e718fd 0x368e13d87729b43 0x10f645a843d07f9 0x19f2683c6ad1a0d) (w 0x12d453c467d8b86 0xf941a34da58c8a 0x25fe310897f1b4f 0x1dc26d4c1770591))) (q (q (w 0x36ae35d87718276 0x36a419281b10356 0x1c54523830d0666 0x36a619b86a50d96) (w 0x15926c8c0e11b21 0x7ec4d94dad8996 0x23ac49049b3866e 0x36be47585769243)) (q (w 0x36c629d853d02ae 0x15d42bb853d11d5 0x1d403886bc8a7b 0x36d621b8aa89b67) (w 0x67a4bfc48512fd 0x1d6c2684db79b66 0x17fc58b44d18dd6 0x324a375c6210c46))))) (q (q (q (q (w 0x324e375875b885e 0x36e664282af150d 0x29ba6ddc57d0c69 0x10d43114a6f83da) (w 0x13c433d45b58b6a 0x175a278c2f50b72 0x36f62be87d50f1e 0x36fe15582b105a9)) (q (w 0x14f2554c5351551 0x32ca6e0c4270326 0x23ac2b94dc38376 0x36860ca8da09b8b) (w 0x371e29d89c70a79 0x216a30ecb590c39 0x29041414b598eee 0x290628e888e8507))) (q (q (w 0x167a6e4c06d10ad 0x9844c64dcb8692 0x1ae43698144931b 0xa0e0528282828b) (w 0x942369c51d0d35 0x8c46464dcd84c2 0x312c4164dcf8472 0xe561ca80329ba3)) (q (w 0x346208ec11d0579 0x12fc4004dd38916 0x375e207886a9bab 0x37662b3856b0a3a) (w 0x188a55fc51d157d 0x376e21485bf04da 0x372a4ddc9bb1001 0x99468f4dcb8352)))) (q (q (q (w 0x377e53582529bbb 0x1f9a6f0c2f70ced 0x125c2804de380d6 0xf2c51744978eca) (w 0xf2403a8ccc945f 0x1404281844d08e6 0x23544fc895306fa 0x11ce09a851f0faa)) (q (w 0x28ca452c8a51046 0x125e4fc88fd092e 0x28cc3ab84fb0935 0x235a27dc8fd13f2) (w 0x17741e14ccd881a 0x14743f643c3809a 0x25be247896e8bbb 0x14a629685290e65))) (q (q (w 0x211a24bc143092d 0x704659452d80f2 0x379e2d9867a9bcb 0x37a643c80e91071) (w 0x1e726f5c13d0e51 0x1a5e34b869b07a2 0x24a670c26b19c1 0xf242814ded80be)) (q (w 0x1f5446a89531bdf 0x11cc40d4df18a36 0x8a441c88310f2 0x8e01280f10392) (w 0x54e001800502a5 0x33826f9c4030135 0x50c4184df58852 0x37e601680929bef)))))) (q (q (q (q (q (w 0x327a6fdc05f02cd 0x59a6fec3eb17d2 0x229a6ffc537019a 0xbc459f482f905e) (w 0xbb41448cf8967f 0x380e02880929c03 0x17410685fd0479 0x381668c8676841b)) (q (w 0x36b26fecdfd02d5 0x2ae42804dad8812 0x195433b4ab98a06 0x195c6f04e0785ee) (w 0x21c42f488729bc3 0x13a406681289c13 0x38362fd8a989c17 0x1cca0dac6450369))) (q (q (w 0x62707c51b0a32 0x1474444401983c2 0xcbc11b81669c23 0x2c8402a8090846f) (w 0x19543c54e138232 0xd3c2be89969c2b 0x385e3238b32932f 0x31524a3c94705d5)) (q (w 0x110c3944e198352 0x21140fd8a629c37 0x1272531c2710522 0x1dda671c49b19c6) (w 0x1d40388ce302ea 0x338e3eb8937097a 0x27e42b281731bdd 0x1dac4a98ce30a36)))) (q (q (q (w 0x5ce25e88cd0faa 0xc4a671c185102d 0x2684706431383f6 0x16cc33d84e91642) (w 0x2d5c5d04def85ea 0xe9c2824b57888e 0x8ac0d34e0d8282 0x387e0d988c29c3b)) (q (w 0x38860c2818b0fc1 0x21e046808707d5 0x2002711c183103d 0x37427d4e258312) (w 0x133c43b44fb897e 0x133c42a4e279006 0x1fe426787de9c53 0x159c2b48e27081e))) (q (q (w 0x156c4c089f88ff3 0x38a671487fe9c57 0x2092716c52f1051 0x14743fc48258a5e) (w 0x38c6704869c9c5f 0x24e65d089391429 0xb6c25980211825 0x177462e8dd89c67)) (q (w 0x13a3fcc7f91c5e 0x2e642584e2f87b2 0x38de02980949c6b 0x1ac3f681430fc9) (w 0xecc0274e3982fa 0x38f60a685149c77 0xffc258847d1341 0x145271fca2506ce))))) (q (q (q (q (w 0x27dc45443f787ee 0x38d61b38e349c83 0x2a5c1b18d6d125d 0x2d6c5cc88cf194e) (w 0x37925ccc5c906ce 0x39044554d6d8346 0x39061b384b09bcb 0x212a721c5a511c5)) (q (w 0xf6c1fd4c6598ca 0x23343478cac9c8b 0x10342d288e50fa2 0x391e2db87cc995b) (w 0x274e00f84a513a5 0x7324f9c0ed13e5 0x17d40804e498042 0xba438c86e9067e))) (q (q (w 0x2324471864d0c9e 0x1e842d285f30f6e 0x285440e46e9919a 0x17a451e4e4b9442) (w 0x7040f4859c9c9b 0x39461dd80089c9f 0x2122727c63f1c9d 0x206a729c7ff097e)) (q (w 0x63240dc7fb097e 0xf8411d418d8bd2 0x239211dc6030c02 0x12c35a46018c8e) (w 0x25c1c780349cab 0xcdc3bb4e578122 0x396e3b587f89cb3 0xc3a12ec23f04b9)))) (q (q (q (w 0xcdc188430f866e 0xc3619b830c8623 0x3832633c55118cd 0xcec5a64e0d8aa6) (w 0x17ce35485f2969b 0x322251bc54b146d 0x151c6b546ad8d5a 0x35ae3578dac9913)) (q (w 0x10ea106c26b0419 0xcdc493443b88fa 0x366e1a18d9a924f 0x1c3a523c337148d) (w 0xce4388454d8a9a 0x1c463558abe8e1f 0x1d4a55fc3371759 0xcdc3e247538a8e))) (q (q (w 0x153e2a78b568f8b 0x11ca5abcb551711 0xcec6a244738a8e 0x2eb619b8d2c9713) (w 0x35aa51bc6af146d 0xcec522454b8a96 0x1b4e35586d2948b 0x3242106c32d0419)) (q (w 0xe2c5974c918aa2 0xc4e19b83128717 0x28ea3dfc6a70f7d 0x9ac6494a3b8d52) (w 0x151e2a38710965f 0x2ae208ac1151c25 0x154c53145518aa2 0x11ce0c284728aa7))))))) (q (q (q (q (q (q (w 0x1c4630785e90fe5 0x224a531c22f034d 0x264c2e64ab98bd2 0x37451045cd92a6) (w 0x15dc54a84f49927 0x1e8e3d186ac952b 0x1f82696c47d0a29 0x26043e44d45830e)) (q (w 0x15da6b5c899112e 0x14c42998c7f0e8a 0x6046a247459b42 0x139c57c4a239446) (w 0x24c454a44e78ae6 0x2e841a788869263 0x24c42bb4a95893a 0x351614780089263))) (q (q (w 0x212642484bd1099 0x22b25c1c0011705 0x1992456c8e313ee 0x334c4bd4985930a) (w 0x365e6cb803299a7 0x1fbe7108e230fdd 0x37926d6c5170e45 0x324c41048ad915a)) (q (w 0x202e43e884f1016 0x1fc2125c1bb0495 0x1b43f94de580da 0x27443be85949c27) (w 0xff420084030692 0x1ce639c83568efb 0x13a6e1c1a31b85 0x78c5cc4e218732)))) (q (q (q (w 0x78e5ad8c211c6a 0x2e661938133061d 0x10b463f89db1389 0x271625a8aca885b) (w 0x1c1a524c3671491 0xa9c14085f90e56 0x1a7434d81f507aa 0xc440ae815b017e)) (q (w 0x20341938b990a4a 0x2ad453040bf9046 0x7d6138831282bb 0x2252153c05b07d5) (w 0xf564558881097a 0x1f92383c84910a9 0x261c2ca472b80da 0x12c421f83490c6a))) (q (q (w 0x6a45ef480d895a 0x22061478d209093 0x20322a1c18b0a85 0xa4c69049878afa) (w 0x2ad607b894c94c3 0x26404a80510331 0x7360f081cc8333 0xb6a300c60110c9)) (q (w 0x18044314acb839a 0xcb418f460190be 0x38d619b88449c47 0x1e9c3dd8a4d10ad) (w 0xe641a48e250f4f 0x191c3c6857d11b6 0x218426785a50bd2 0x200442f886310ca))))) (q (q (q (q (w 0x3dc49a47bb8d0e 0x1a0c3dd4a4d851e 0xff411a86068f77 0x84c1de82511906) (w 0x397632385468c0f 0x180472fc4cf1001 0x147442d4e619c6a 0x38944fc8e638d02)) (q (w 0x397c3dd8e611c6a 0xe641a487a68f77 0x1e342be85e911b6 0x219443085a50c8e) (w 0x1e9e431868710be 0x52c3c680511c41 0x244308817041e 0x31040c2885f10ca))) (q (q (w 0x1bbc2ad897d0d0e 0x1eec4b488630f4e 0xd2421f87aa8f4f 0x12b42d286470afa) (w 0x219443080f50962 0x218c343885910be 0x1eec3d384b5097a 0x24d2710c6010f4f)) (q (w 0x191c07a84ad1612 0x12f425a886510b2 0x191c2f489849613 0x217c43288610b4a) (w 0x261e07a8986930b 0x1e8426386871309 0x261646687c70f6e 0x12b4451843f1669)))) (q (q (q (w 0x22a41ea868701ea 0x12d44c2889d1a06 0x1eec2ad87a71c42 0x6a416943d58d06) (w 0x25ac32386330cca 0xb4e42f88650b4a 0x18061ea8e350c01 0x18ce16e80bb1621)) (q (w 0x1edc4c9878105a5 0x10fc46687d50fae 0x12d425684b10692 0x38d425e885901ea) (w 0x218c1ea86010f76 0x180633f886085a7 0x350c2f481d70f45 0x211443086e91c86))) (q (q (w 0x41415f867f10be 0x1eec1ea82d31c6a 0x22cc42b41d790c6 0x27fc48688f10732) (w 0x216c43085a50a3a 0x117c21f867f10be 0x216471a80f5095a 0xb4c0eb84b5097a)) (q (w 0x75e43187bb07aa 0x216440086ef19f1 0x205a169c4bd099e 0x203a1eac1851256) (w 0x117e3fd880708e6 0x20844438473113d 0x200407a894c88e7 0x12d425e84cf10b2)))))) (q (q (q (q (q (w 0x3040c781248dd3 0x1e9e25688588f47 0x2523ddc4b5097a 0x31720e6ca39039a) (w 0x35407a8e29142a 0x22ce06a8a32913f 0x338a4a6c18f02c9 0xaac156817f1ac6)) (q (w 0x259424d49858532 0x33c442b4965897a 0x1d1a59ac86110b6 0x27142804c5d8146) (w 0x271647e876513f2 0x2712678c0771401 0x319a681ca3301aa 0x2dc49a473f8e7e))) (q (q (w 0x197e32f86429ac7 0x5b20ebc1d710cd 0x11f466c4e21891e 0x2f4a66cc46d0686) (w 0x216440b84bd026a 0xd347074bd390ca 0x38c3cf85670d7e 0x216425e8ba101ce)) (q (w 0x247c3ab885f10ca 0x15f43d88bd0869b 0x2164430834d088e 0x1a0c01b885f10ca) (w 0x209a1a6c85b0d0e 0x133c09a845f130e 0x31b44fc8d03096a 0x11cc45287810602)))) (q (q (q (w 0x117e4b4882d0fae 0x98c034c41b00d1 0x25cc1fe804f17ae 0x83c1cc83a110ae) (w 0x1ec607a880088e7 0x133c46f8301101a 0x1a8c3b18761096a 0x147c09a84730a06)) (q (w 0x219440b88610afa 0x208a239c68710be 0x1fec4108827130e 0x340c25a84cf026a) (w 0x1e041808c6d13f2 0x117c34384730fae 0x11ce1a681d70d0e 0xffc1fe835d0f85))) (q (q (w 0x1fee4b487768d47 0x1f7c71384290d45 0x15f440680f500f2 0x12d43eb83010f02) (w 0x191c34b46a380d6 0x18243518e1111aa 0x131c26788cd0f8e 0x11fc0b646a38996)) (q (w 0x33fc2368483065a 0x63c49a84ad167e 0x203c3efc05101ea 0x1fc2406c0070fee) (w 0x203435188bb0fbe 0x1fec25a84cf00d6 0x75c2ad8969105a 0xd36239834d000e))))) (q (q (q (q (w 0x219443089871001 0x26bc6bc46a390be 0x83c68d81d712e6 0x20021a6c473069a) (w 0xd32239c4cf1612 0xd3642d86830d0e 0x191c2b385cd0ed9 0x216443082d3088e)) (q (w 0x293400447df90ca 0xc0423987768ff7 0x111c6dd44738fae 0x11ce4b48472901b) (w 0x24147851d0fbd 0x92466947df869a 0x27940d382b1063e 0xa3c44081bb0dde))) (q (q (w 0x1f7c00480f7166e 0x11ce0eb8473069a 0x1ddc3efc4bd10b1 0x22963438473101f) (w 0x217c43288e110c1 0x12d425883491177 0x3dc59b81a90eee 0x1a1c23988a50012)) (q (w 0xd3642d8683069a 0x309a239ca2910ad 0x336460948a5913e 0x1b244528776930f) (w 0x1792452c00711fa 0x84c1de83fd0c2e 0x29360a189c48c2f 0x2932584c4bd1cb1)))) (q (q (q (w 0xcdc47e86c9113e 0x2c2442c8e590a3a 0x347a1a6c34d108a 0x20ac3bb4a4d84ce) (w 0x12f471a87769613 0x99c1254b3790b2 0x2f462fe8c068497 0xb6a1a6c34d10b5)) (q (w 0x1ebc37788df132a 0x21842be862f1666 0x1a241a647af90be 0x168c5b78514932b) (w 0x2ccc331843f180f 0x15f43db85170806 0x218446689f911ae 0x211419b885f0d0a))) (q (q (w 0x1a143d74cd98c8e 0x1eec258843f0692 0x133c42c880101ea 0x191c66c84b5097a) (w 0x3d457747af90ca 0xd344ca87ae95df 0x27f461347af83ae 0x27f64d083fe932b)) (q (w 0x309e1c283890255 0x1eba66ccc1710ad 0xe5a1a6c34d0d02 0x12b2017c5c1005e) (w 0x12d425e88831166 0x25a4636882d13f2 0x38aa2e0c1310296 0x1f7c004814712d2)))))))) (q (q (q (q (q (q (q (w 0x216a3d7c34d0ff6 0x52c2e0846f08be 0x117e1a687af000e 0x12f43dd889f10b1) (w 0x216444f89948b83 0x1b245ac84bd0b82 0x117e22f882b11fa 0x27d22e0cbd310b5)) (q (w 0x198c1948445073e 0x1c8c51585030536 0x21840d388170c8e 0x1d7442f886510b6) (w 0x22fc3b689450ed6 0xca663685670ede 0x1240a58a4d11de 0x75c22f834d0262))) (q (q (w 0x240a385c08edb 0x1704407885a8b83 0x1bbc4f283288b83 0xb7463681bb13f2) (w 0x2dc05881471102 0x4c43b685c10012 0x12b2194c45f069a 0x133c25a87df0f62)) (q (w 0x340c42d45c18652 0x23bc6368cff05a6 0x24024814b149a 0xca42e080b908de) (w 0x75c22f834d0262 0x1b6472d42d38d16 0xca64c3889f01ea 0x117e0a781510011)))) (q (q (q (w 0x27e42e0c52f102d 0x1db60a68e350db3 0x38d400481490db1 0x1a8a36cc45f0eda) (w 0x12d43eb87810602 0x38d425e8859099e 0xd34169845f0db2 0x216a22fc68705a7)) (q (w 0x38d45ac46a3914a 0x38d435146d988be 0x117c36c84bd10b2 0x2f5c30b83288d47) (w 0x1b6425e88590d46 0x161c1a680070092 0xca622f81d705a6 0x2fdc3dd80b90011))) (q (q (w 0x1a141a683290db2 0x375c3f642d385a6 0x21943ed88568653 0x309c1b9445f90be) (w 0x185e34182d28b0f 0x1a8e30b8b3710b5 0x1b6630b8b0910b5 0x227c3b6c51d1389)) (q (w 0xd3409886a511ea 0x185c42d882b0d46 0x1a7c6ec46d98db2 0x27e43b584030bba) (w 0x216a2eec8cd11ae 0x1a9447a889f0eda 0x1245eb8e350bba 0x1a8c1a681310012))))) (q (q (q (q (w 0x177630b81d70db2 0x2dac30bc65f1a41 0x1a8c2ee80b70172 0x1a042c282d3069a) (w 0xb4e169867f05a6 0x21641a6c45f10b5 0x24c0168ac288bf 0x338c028845f0852)) (q (w 0x5fc2ad8e251882 0x1f7c0eb800912d2 0xe14611445f85a6 0xd3421483ff06e6) (w 0x216407680c1097a 0x38946208ce312d2 0x5fc0eb855b08be 0x261416c445f85a6))) (q (q (w 0xac0d38d1b05da 0x34946fa8093039a 0x244c380510852 0x338c2ad8c4102fe) (w 0x216a0e6ce2501ea 0x353c19088651cba 0x338c2ad8c4102fe 0x734060897905b3)) (q (w 0x25a47128ce308be 0x49a0e6c2d303ae 0xdcc1c283890156 0x10a472a83ff0012) (w 0x259425e834d01aa 0x3104712817f10b2 0x25a43eb89370ab6 0x261c214869e8157)))) (q (q (q (w 0x3d42ad8c410012 0x2ac07a8d631c4a 0xb4c0eb81cd1c4a 0x21640b9885a8157) (w 0x2f24609417390be 0x289c2808399087e 0x10a453d41cd8a3a 0x216c0a181cc869b)) (q (w 0x3d43ea8953108a 0x310471281d702e6 0x20b434182d30ab6 0xfe2055c0ab12d2) (w 0xd2466c84290776 0x355c19187c882e7 0x198c0ed85ab05d2 0x35cc3db864713ee))) (q (q (w 0x39c35b86bf0e2e 0x12f40b9849d0aae 0x1f5c49b803710b2 0x24d20b9c84510ca) (w 0x75c15f817301ea 0x38944b4885f020a 0x31040048689130a 0x5ce169855b0156)) (q (w 0x27dc16f8acb0f45 0x156c62088650dd2 0x338c71280ed12d2 0x1a0416980ab02e6) (w 0x2ac67189230156 0x15f467940ab85a6 0x1f320e6c85702e7 0x1eb4103802d0b8e)))))) (q (q (q (q (q (w 0x5fc5268bd7196a 0x156c62082691c4a 0x117e377897c85d3 0x2194430857d1c2d) (w 0xa3c05e843f08be 0x304076885f0d0e 0x117e6718e250012 0xf343dd89f50cc5)) (q (w 0x28f41918325087e 0x191c3e48a270a02 0x219416c84710a3a 0x1edc42d88450286) (w 0x38d43ea8953119a 0x389400480c101da 0x217c174845f19c6 0xb660eb82d30156))) (q (q (w 0x187a1e6c4291201 0x14fc1a083df0b8e 0xcbc02e823902ce 0x11740dd82ed1a9e) (w 0xa4c05e82dd05ae 0x3b406082d90d06 0x338c13482e90012 0x5fc2ad8e251882)) (q (w 0xb660eb80ab05a6 0x27d2174c9df0011 0x19342b28a270792 0x238c3b589530c9e) (w 0x147446687d511a6 0xbb442d81a7043e 0xb7416b81bb05be 0x2dc05880b90f76)))) (q (q (q (w 0xf541348e3505d2 0x4c47128c4110be 0x2ac169855b05b2 0xb469c421f83ae) (w 0x1443d68dff012e 0x117a16cc26917ae 0x310467182d90d06 0x2ac10f8e250ab6)) (q (w 0xba60eb82d302fe 0x21840158bd1034d 0x18c416f857d0f46 0xa1c138864713ee) (w 0xf5606080ed017a 0x12641a48b8119b1 0xf5421f846110b2 0x21943eb89370602))) (q (q (w 0x5fc16c80090dd2 0x156c6208ce310be 0x38d40eb80ab1c4a 0xba6169821f05d2) (w 0xba423282930179 0xb6400480ed0182 0x3894055817f03ae 0x87c671855b1882)) (q (w 0x87c671892305a6 0x112c70d40ab85a6 0xb4e0558866843f 0x33aa174c4291add) (w 0x16221eac0030d12 0x70c1ea445f8d0a 0x171e1d788ea87ab 0x94c12a81e518a5))))) (q (q (q (q (w 0x187e07c8bc68bbb 0x1460e846d13c5 0x197e25383fe8c9f 0x10640ab8455137d) (w 0x1b6626c8b668d47 0x22374c2511059 0x27b41fe471781ee 0xd1c5a083fc8edb)) (q (w 0x69c1358e368edf 0x1ec607b8c148f5f 0x16223efc38706e1 0x29bc6b647fb9726) (w 0x20ae1d889da901f 0x20b2441c11301f5 0x354512489f84a6 0xf94497894e914b))) (q (q (w 0x341438d48b387b2 0x12ae1b284aa91a7 0x188c1cb81e70061 0xe5e28385708063) (w 0x20fc40983351061 0x141e2d98b1e866b 0x16744b2c1dd190d 0x2a324c2cb0f0b66)) (q (w 0x26fe26d8aa108aa 0x16cc32b82fb0cf5 0x2f6a4e2ca7914da 0xf1420049df841e) (w 0x29b61c184a893c7 0x3242565c3931199 0x211c428873f8e7e 0x26ec4194b099096)))) (q (q (q (w 0x1f763ee8c909377 0x218442b86a70272 0x219c422885b102e 0x9ba587c393189a) (w 0x2fac6014b378466 0x1a0c28b8b0e96cf 0x2f7c4164b0f8cfe 0x28645b38c4b1727)) (q (w 0x2d9e2b786830cfe 0x2a7a3f0c06d0fc1 0x218442b85e90d52 0xe4c431881710b6) (w 0x20746488822953f 0x254c18883271032 0x34d472586db1252 0x19fc54f4bc98726))) (q (q (w 0x23d45a687fe97a3 0x2d363f28767032a 0x205409a806d142e 0x20c4425884710a2) (w 0x19fc28b8b6717a2 0x19da5b3c3930d06 0xdc431b84b11106 0x2c3c33f8ab314aa)) (q (w 0x1c001856f0a8a 0x4d45a6463796ce 0x214440a806d1546 0x2f44418884b108e) (w 0xe4c341867f0c6e 0x190439282dc8c6f 0xb72392c4ad0962 0x12b4004864113aa))))))) (q (q (q (q (q (q (w 0x2222320cb6b17f6 0x20bc0fd86a7017e 0x65a05fcd35105a 0x24a44a280bf17ae) (w 0x2f2436d81f30daa 0x1c9406a80f51c96 0xafc341867f0c4a 0x2fe1c9860902fe)) (q (w 0x12c459780f5032d 0x2cec2df8371034e 0x286400189bf1566 0x286405f856f0cfe) (w 0x19042b785450cfe 0x21145e885170c6e 0x26fc58740bf8d06 0x15be05f8c710a8a))) (q (q (w 0x2f4231bc6a910e5 0x4d4584456f8ade 0x215a320c84b102a 0x1d0442d886118ce) (w 0x100c3208e4b0dbe 0x288c1c9867f0d06 0x15bc07a8a9f086e 0x12b41a480d50c82)) (q (w 0x31c4201847f0952 0x19fc28b80bf0aee 0x50c28040bf8d06 0x1b43f3456f8726) (w 0x64c36ac8570c83 0x31fc36a4725817e 0x2fc29d87250aee 0x1bac1318c48817f)))) (q (q (q (w 0x1c9603c882c8a77 0x1f72417c2f7034d 0x216c1c98143066e 0x215c651867f10c2) (w 0x2fe05f8517108f 0x217239fc1430e7d 0x2cbc0d348839c4a 0x1a0c05f884493ab)) (q (w 0x20b413487e6817f 0x1b2c40b8bf100da 0x21840a18c910ece 0x13644bf8bcd10b6) (w 0x215c42e85170ada 0x2a7a511c67f017e 0x2fc33f84d9179a 0x200205fca2310ba))) (q (q (w 0x249a511c8170302 0x249e1c98139064e 0xc244dc4a9f8742 0x1d943e385d51922) (w 0x350c47e88cd0f4a 0xe4c2f486a9066e 0x156c42348cd8742 0x27e205fc0bf0a2e)) (q (w 0x2112423c3930d56 0x254205fc683017e 0xf7c4b14b0984d2 0x21b43ee889292c7) (w 0xbd467c47dd8726 0x2d363548862961f 0x23525b3c3931ae5 0x2ae444a48d58726))))) (q (q (q (q (w 0x21ac206888a9573 0x2f461d08a0e9793 0x2412468c43311a1 0x23fc419490586ca) (w 0x21725e9c3931376 0x9a42da4bf199c6 0x30407781268b6b 0x3056567881897ef)) (q (w 0x1f8e3f881b30fc5 0x1d1a60ec1a11c8d 0x13742bb4747898e 0x1d8c3d28bd09847) (w 0xdb40e385a0984f 0x313610780089893 0x31b623f848514a9 0x1e623ebc3930fad))) (q (q (w 0x2b2c3b547278e4e 0x27ee1c989fa8f33 0xb5a638c5bf0c35 0x31b464b4aa7954e) (w 0x21da643c0bf14aa 0x31ac38b4c6f98de 0xe4c0be471785ba 0x12661c9849882fb)) (q (w 0x159a2b5c3930ad5 0xe4c28145678726 0x14061c985008a07 0x15a227fc39309fd) (w 0xe4c2b245698726 0x12761c9849c8acb 0x126a24fc393093d 0xe4c282449b8726)))) (q (q (q (w 0xfd61c983f48a0b 0x27da4fcc39313f1 0xe4c51049f78726 0x23fe1c988fe9443) (w 0x1f52352c3930d49 0xe4c47e47d58726 0x1f661c987d891fb 0x2baa1adc39306b5)) (q (w 0xe4c5234aeb8726 0x28ce1c98a32948f 0x2ba23e2c3930f89 0xe4c5634ae98726) (w 0x561c98014958f 0x2ee246bc39311ad 0xe4c4784bb98726 0x23861c988e091e3))) (q (q (w 0x2392599c3931665 0xe4c51e48e58726 0x1f261c987c8947b 0x36123b9c3930ee5) (w 0xe4c4d94cb58726 0x28ee1c98a3a9367 0x36f2671c3931b51 0xe4c41b4ceb8726)) (q (w 0x125e1c98496906f 0x2afa67cc3931be1 0xe4c27d4abf8726 0x340e1c98da289f7) (w 0x3932456c3931159 0xe4c6564d058726 0x347e1c98d6a995b 0x392a54ac3931529)))))) (q (q (q (q (q (w 0xe4c71c4d398726 0x202e1c9880a9a87 0x3112649c3931925 0xe4c3fc4c458726) (w 0x238e1c988e28ff3 0x2aa2e6c3930b99 0xe4c45d40ab8726 0x2cd61c98b349177)) (q (w 0x33320ebc39303ad 0xe4c49d4ccd8726 0x1b8e1c986e29277 0xb4a2a1c3930a85) (w 0x16cc69442d38726 0xb4412a43938f16 0xff41ed8ac49a53 0x5f21edc4250c42))) (q (q (w 0x140c06a876711ea 0x1a841cc8b411396 0x1a8406e893a9397 0x2b163618c869277) (w 0x12725a0ccd71059 0x10945d44cd78eae 0x1a84389849a9753 0x1c4c06f88008e27)) (q (w 0x190a389c8591066 0xc2c3c94aa7954e 0x12644aa87130eaa 0xaa41778643087e) (w 0x8d40f285e7034e 0xb7c3388c610c36 0x136c42c84ef096a 0x1494493430b938e)))) (q (q (q (w 0x1d6447a8b7a8e27 0x249e0bf80df093a 0xa240d38b2f0a75 0x16fc4938833154e) (w 0x33641d0830b0cea 0x136c42c84b510ae 0x13bc40089c710b6 0xffa185c58510c2)) (q (w 0x2a9c149800914b2 0x1bfc0fd88f88a77 0x127412a8759105a 0x1a841a483730042) (w 0x14ec41980df07fe 0x2dbc12b899f0ce2 0xc2c1fe83db1586 0x13ac25a858510be))) (q (q (w 0x20044e384db10b2 0xc2e422886109de 0x24dc1638dcb0939 0x17443cb87910e2a) (w 0x215c28383a10af6 0xbbc41980df07fa 0x7942f385ff034e 0x2a646308b6f05be)) (q (w 0x218418585b30f16 0x13bc25a86a11002 0x136c42c86830cfe 0x23ac4e3868110b6) (w 0xf6e5b783fc8617 0xc2c57c453b8b66 0x1f9c1fe806e8617 0x99c1368b6f105a))))) (q (q (q (q (w 0x1be3e681a7138e 0x1bc4e3897511d5 0xc2c33586550cfe 0xbd4400406f991e) (w 0xc2e07480dd1066 0x249e03784e50ae1 0x1d6447a8a650fc1 0x46c248843f093e)) (q (w 0xa0a08dc17f032e 0x5f4522807300ee 0x1d6447a8715142a 0xacc248843f093e) (w 0x46c0c882fb0536 0xd3c16f86a11066 0x2854395411b82fe 0x130c0078a008507))) (q (q (w 0x12742c983f50892 0x24dc3c08741093e 0x200414186dd0dbe 0xc2c08d82f50d06) (w 0x168c33b89e908e2 0x5fc1a786530ce6 0x10dc20184e50ae6 0x216442b8ab710be)) (q (w 0xd0c4db89bf124e 0x1be432806f09ca 0x1bc08dc68110b5 0x61c3f3406f90ca) (w 0x164c65c8b408507 0x205a248c34f11be 0x130e42b8861142e 0x19cc30d86531b4d)))) (q (q (q (w 0x1c4c54f84728dbf 0xff40018c3688e7 0x2fd42c947139582 0x3364648876311be) (w 0x11cc0f981fb105a 0x218440b88450272 0x1c4c239c85710be 0x1a0c36f8ab30b46)) (q (w 0x145c4328bcd0cfe 0x286236fc85b00de 0x219436f85bd0cfe 0x1a0c23946df80de) (w 0x186c2d1885b0cfe 0x219428b8bcd07fa 0xf9454c84eb0f66 0x11ce36f806f11d6))) (q (q (w 0x6442de835d0061 0xc626d8bcd0326 0x186e49989ed0951 0x205c1fe81351395) (w 0x15dc3e9817f0062 0x219423984db017e 0xc642d806f0a2e 0x19fc26184910ec5)) (q (w 0x19cc42f85a30c32 0x215c3298ab710b2 0x15b44e38bcd137e 0x216c0188431084a) (w 0xc6037851710ca 0x30f40f28235034d 0x19ec32a84311b36 0x1b0c27585bd0ce6)))))))))) (q (q (q (q (q (q (w 0xc603788650062 0x1402037c6c30ae1 0x3052218c6db12a6 0x11ce434886b088e) (w 0x12460be8a151a7d 0x20b2261c3af125d 0x81411e424f849e 0x379c15a8d008dbf)) (q (w 0x1440b3471394f2 0x132426687328e57 0x133615a82fa8993 0x31f23f0cbcb0991) (w 0x249e2d9868712ca 0x25561778cab0ced 0x34824b2c97f0aed 0x3dc4bb4975850e))) (q (q (w 0x15a41e9861092ef 0xf4e208876b0f42 0xa9a4cfc0f9177d 0x146c2b442a78bfe) (w 0x17436f49bf880a 0x145c4dc46df865a 0x285e045826e9397 0x343a52ccc310b89)) (q (w 0x7946e14a9f851e 0xbbc655878a9583 0xc00380fc9587 0x11d405387289683) (w 0x11ec04f8728814f 0x2efe2308a2488f7 0x7042db82f103e1 0x2a6411a8a1283e3)))) (q (q (q (w 0x17f62fe8c8c85e3 0x35c085809f02f9 0x23f448f8564813f 0xaf25fac6af097a) (w 0x22c404d4c159a9a 0x1f1a61ec1271863 0x4840494cab9596 0x1c545c44cb982de)) (q (w 0x59c090809a9a1f 0x7ec5234d2180be 0x35360c781269a7f 0x1d444a981791669) (w 0x5e61f6817b093e 0x5ee27b834f0b96 0x358e19b86891089 0x216a6b5cba110b5))) (q (q (w 0x26b418f4d6d8d12 0x69c14784ad0172 0x2444082ef18a6 0x6ec19b88450386) (w 0x1eaa6b7c90312d2 0x191c2be88630b4a 0x84412488610f9a 0xd2421f80b9063e)) (q (w 0x219460184ad18be 0x279418182b10d06 0x6ec25a8d6f10ce 0x1bbc14781c510be) (w 0x25a40e180091102 0x1eae19b88451206 0xd24431857d11b5 0x317c3e688610c8e))))) (q (q (q (q (w 0x1a1c43282491806 0xc0c1588683063e 0x217c6b7886713ca 0x1eac44086ef038a) (w 0x21140e18009051e 0x25a448181bb066e 0x191c2be87a891b7 0x1a1c432843f10c2)) (q (w 0xacc4338683017a 0x240c14786a105de 0x1ea616f8337108a 0x218c40b818d10c1) (w 0x2174190832d0d0e 0x136c338831f1222 0x69c1818c531632 0x217c0dd88db0f52))) (q (q (w 0x1bbc400828f038a 0x25a40e180091102 0x1eac19b88451206 0x15f45688594831b) (w 0x1dac34388b710c2 0x2174432851f0ace 0x27946b784db0d06 0x71442f81a90d42)) (q (w 0x205c0a7885b0f56 0x220437781471446 0x63405c8337108a 0x25a448181c30012) (w 0x330c0cb8af88ce3 0x276c26981571166 0x169443184ad09b2 0x304c259834911b2)))) (q (q (q (w 0x217c0d486a118be 0xb7c0a387ab038a 0x219c0c680b90dde 0x6ec33881a705de) (w 0x25a40e180091102 0x63619b88451206 0x219c0c680ab10b9 0x220433881a705de)) (q (w 0xcdc42286a10012 0x25a40dd81c50386 0x257c60b418d9206 0x61c40046718692) (w 0x19c40f48950830f 0x23dc0bc4671982e 0x216422384f70ce2 0x25a40dd8b0b10ca))) (q (q (w 0x5e619b88451206 0x25a21ebc3d70801 0x295c1b94671935e 0x32f466083d71232) (w 0x19c410782110b12 0x2c2c27b817910ae 0x211448189690376 0x358c42d4179866e)) (q (w 0x26ba0bcc1790ce3 0x25a419b8845041e 0x220416d80f90012 0xcdc42281bb02f2) (w 0x19020bcc90312d2 0x24b43d5c86317ae 0x25a419b8845041e 0x258442f48b38642)))))) (q (q (q (q (q (w 0x89422686fa916f 0x33cc2e8863506a6 0x237c3d283010b2a 0x6a455187630ec2) (w 0x258412a881710be 0xdc481833d0296 0x25a419b8845041e 0x4d445943538742)) (q (w 0x26b40d38d1b102e 0x240c12a82d1063e 0x25a419b8845041e 0x5e4344885b06a6) (w 0xd4e4328337108a 0x346c0a58e23034d 0x1eaa2cac337108a 0x2a8c3b187a517a2))) (q (q (w 0x9c42ca88171ada 0x83c0bc890306a6 0xd4e4b48337108a 0x240c1a9857d116d) (w 0x25a419b8845041e 0x83c694435390ca 0x22ce34388608f57 0xd4e19b884506a6)) (q (w 0x216245bcc271545 0x265c21f84471c66 0x216c43081a910b2 0x1a2434382db130e) (w 0x306c42f82d704e2 0xfb4481886506a6 0xcdc42280070006 0x1a0c422435392d2)))) (q (q (q (w 0xd4e1a9833711b3 0x21840bdc44702f5 0x217c440868710b2 0x21140e181c50012) (w 0xd4c4818969066e 0x22045fd48db90ca 0x217a488c337108a 0x21842c4817b0b42)) (q (w 0xcdc422801f11ee 0x2164673886512d2 0x211434188db1222 0x5ee1a98903066e) (w 0xd4e0bd82d71205 0xd4c14888db05b5 0x240c19b884502f6 0xd4e134864082f7))) (q (q (w 0x359a0bdc17b0ce1 0x5e40e18255040a 0xcdc42289691206 0x236e2128b568ce3) (w 0x314c48182491a65 0x5e419b884512d2 0x265e3308cd2925b 0x187461c868907ad)) (q (w 0x215c0bc899710ce 0xcdc422820502f6 0x265e481896912a2 0x127c31a83551705) (w 0x1a2442d84471c1a 0x1e5449b83010eca 0x218c2f485d30f22 0x254442f857d132e))))) (w 0x7cc629829b125a 0x2164432833b1206 0x2114004809d10c2 0xcee4b48179066e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(10,846849518089030855946956030024),(11,59485062437019035034756677438475403335),(12,126455515504777),(17,8523328107792261324935),(20,65289410570967669760229511),(23,4888595568657767060404891605606545),(24,1121528813466951794),(52,72845492303143909704466573),(55,1013430327178821832),(67,71334740848004539675189385),(79,708186330525516752222779809811),(83,28110587807869520008265734),(85,74961887142613322904313953),(95,1094496220117393614),(127,117659959230615),(128,13577312604388663763017),(138,75263638950656313262219403),(141,1990746),(142,604180330333784201347477020825),(155,13651113095330943262770),(162,27202970889757340920266758),(169,119857237680263),(170,119859250954395),(171,123709286916303),(174,8486331036855090684078),(177,121508719665298),(185,109412029908202684592807978),(188,12349415487),(189,12348678207),(190,1288063580436119574),(195,10200817681),(198,968365739173036095),(204,67707520536671003989860488),(207,222104838832168),(214,31131758528153741401669642),(215,13208413748962376736809),(218,111834677736913307106238519),(229,8523413684433464967302),(230,109415387251655096578826282),(235,74962256289190918019350625),(239,101716571013289),(241,74962330121229603585056975),(248,72846303851798961763590289),(250,11585361481452877209647),(251,32340684347767820887670790),(257,32038452888361113923944458),(262,8892389092256384262289),(271,34759827421229969580310534),(283,544750745893543643508466991252),(285,1080994218401595537),(293,1085468127255675049),(295,96768433111086),(302,131951059410991),(321,9663946777),(326,9003105606938620502163),(339,72845898136035275971076235),(361,9150620989088540393569),(364,4888602985113667842125120987603083),(372,1085487920612253835),(376,1121528813870252205),(382,136351858450599),(383,136351858475160),(384,3449203),(389,136901613510679),(390,1414163272303001642),(391,1414163272303001626),(392,1414163272302936090),(393,11585037213481465954351),(404,8043708236831950323793),(409,1414162722278776874),(410,777497073694674804761036185626),(413,4908922544706410321957085138903062),(415,220457719136328),(422,1085496716705276043),(425,132503030849615),(429,827042477460455760500823244872),(433,8929264583050610270409),(439,65894353330339971014918343),(453,136905439715529),(457,9187568552323835166900),(458,1049431081818857606),(459,68010158000120707809927366),(469,32039633624114613744893962),(470,56831271429371022594851252093598687308),(481,130305953980587),(486,132505043869767),(489,124524082295749764014538784),(490,120408805597319),(491,1053962173465280650),(493,1085496168627699919),(499,995408229403074696),(506,1504246261309063238),(507,66499000698579723998519450),(523,29017319088589939268976656),(528,1121528814205788361),(534,8302003221998886633617),(536,1292583676697788442),(541,8855450582408893153424),(542,8855446083207043825808),(559,16242204891),(569,104580127140965141401460814),(573,28110329535413350150782982),(580,66498926925102680015872140),(584,86445058993852979754565654),(587,316941969902793790093227679776),(588,1540279456911474758),(589,1540279456911474710),(590,1540279456911376406),(591,1540278906820018198),(597,7969961829224621981831),(599,972895730300797011),(609,8523382168583667310797),(612,1837521980254421017),(614,1103483625746530456),(616,36271058496239748084465688),(627,1085491220019675289),(632,1121523314298642585),(633,1117015867454570701),(637,38689205305893832251146265),(639,1558296054712647754),(640,1558296054712647706),(641,1558296054712582170),(642,1558295504352788506),(643,75264524642109967430238414),(645,133055739748507),(660,1837521980522823709),(662,113262180384815),(669,9187564044875917295823),(670,1121520016233332893),(672,123160135155868),(673,1585329197751664657),(674,121510666248348),(675,522470889196339260),(676,1585320400987529296),(677,12987052816778924777545),(678,316941969902744236751417720854),(679,856757874586225719177231654945),(680,856689267197407851383156326406),(681,601694174053453080856019583023),(682,2170475350252355925755882562535503),(683,1540294300318351379),(684,1657386792259280973),(690,12987084341976316444752),(691,12987084341976316444704),(692,12987084341976316379168),(693,12987084341976047943712),(695,1558296054712647739),(705,73450914556265487358607560),(707,569517102945257196904988704902),(714,55314924053963831510130751),(726,1612398074985767010),(727,36271648864101102147436584),(728,891425031574052344718489616454),(730,1085494517279613073),(736,10469777501),(739,9187491979034602627275),(740,9150666051479267508390),(742,1032480682670397415287270629458),(750,842274847224881318),(751,1022436975872401546),(752,16242204843),(761,1657386792259428429),(766,9187564045425672847533),(768,1990762),(771,8855495627750747005067),(779,5030639288877022623496438497558675),(781,596755109167340391702982099142),(782,9187564043773251289260),(783,118211393020039),(789,114852675747837181495312435),(790,108203104070562660382826534),(793,8929174493463661822102),(795,131955220815950),(797,134704335896755),(800,1179727),(807,8929206034605582499975),(808,36272091640008665385730100),(815,968389932321726615),(824,12349136959),(830,9187577545777181294761),(843,7707632597100673135379230344486984),(847,114363102093451),(849,8966131047950527881366),(850,28992077886),(854,13577348635934797389872),(857,213856219643910),(858,1035945575932575878),(859,216055242899462),(860,218254266155014),(861,213308745809960),(862,222652312666118),(863,224851335921670),(864,224853617901608),(865,123709890977992),(866,3449143),(867,113643749955257344492765209),(868,3514655),(869,3547451),(870,8855225379884650250384),(872,3547417),(873,1711431636585504828),(874,1687696),(875,3547421),(876,8929237561452778873033),(879,71333523232276441975726225),(880,1121530462063755417),(881,4722776344524556075030),(882,2103172047373022330904),(883,218256548134952),(884,11812552750),(885,9187564032779745624237),(886,3187015),(887,12416393279),(889,162179173138438),(890,3350823),(891,3186987),(892,297137346941367964621597106216),(893,17531121683048928624328710),(894,13651563455293546053714),(895,3547439),(896,1918682085339255078928),(898,3186995),(899,9150593984536695742522),(901,3088695),(903,31435871654542306642878486),(904,911194596387726154242516713488),(905,9187568552323835429075),(906,3547447),(907,7932924208295196278922),(909,9187577558973267247304),(910,128658296430691),(911,129204361674891),(913,1711434386572542012),(914,1425487),(915,2990435),(916,3099395317538511470598),(917,66496823744058005491163275),(918,27506272503542194532073478),(919,3318099),(920,222656742391880),(921,224306009833544),(922,1288077325875019802),(924,15052930516600733884422),(925,75264192600716640590872729),(927,32342160285472444838887483),(928,3481935),(929,3514703),(930,1013430323420274833),(931,2454453841690544221455374980022290),(933,3394610777814538125334),(935,4722803379867625242649),(937,2596433184796295188168745448374294),(939,3514711),(941,132505379938449),(942,3383643),(943,2842911),(946,3514715),(948,64685206127272410331078795),(950,995411530085949640),(951,75263934274234317501227208),(952,213858971246598),(953,576493741612089370),(955,436899197540089888),(958,512568231187484075031473291302),(959,299616250293822049561925353510),(960,3449191),(961,11585073225236054728730),(962,316940156329556390618482655294),(964,59485386977857125768675234441385836614),(965,1121530463808970936),(966,36574249303445074409619530),(967,3416427),(969,1914089222441615402),(972,23690477630),(973,576509136654090295),(974,33853944816845430664527933),(975,12618090910408166268998),(977,55616380669045303061651592),(978,3481963),(979,118761349890134),(980,458092524111201059150496464959),(981,6899906540717217079435),(982,6494024117452704669832),(983,72845455288056372584865928),(984,69521315270132644193656966),(985,121510599155912),(986,13577312603838975057999),(988,130307833077932),(989,945838393240854617),(990,127008023109834),(991,36574249204355436173115448),(993,74962293200719307437859016),(994,940939013525417476616874319901),(996,544998783004950588),(997,114363102503051),(998,1085496168627437740),(999,15975159621249294188566),(1000,4169401060405654708286),(1001,118211460325511),(1002,27918336062),(1003,28186771518),(1004,28455206974),(1005,316947410474810426097557692478),(1006,4746638506656493238599231621021722),(1007,1049465170840576134),(1008,29319734988405886872133638),(1009,8486322008206566809616),(1012,13825605679),(1013,117657408553007),(1015,123155772473377),(1020,7140022264638931450027757563289632),(1021,8929264587998345420939),(1022,117659959230487),(1026,1630414672786972714),(1029,708171223601909577270332014624),(1030,111829881547431942942285874),(1031,8929264587446643253417),(1032,1117015863091470423),(1037,7895909108658951888924),(1042,1080949679992873053),(1045,8670983143871089336523),(1047,1121498023584923801),(1051,4722645732437975711782),(1057,9150593984536427307062),(1059,436899747295903776),(1060,1053944579131260967),(1088,968376736571383955),(1089,15033630753),(1103,11812519982),(1106,1040449725517127703),(1110,5030636817228663644870905034162232),(1111,100949475365906288218857546),(1112,14832836817),(1113,1532010),(1114,13893189833),(1115,4169446099700664623133),(1116,9150621011627119288416),(1117,73148646198809848877400102),(1118,113813212446865),(1119,3449209),(1120,1008908577555570715),(1121,13208386729564038815782),(1122,119311441690777),(1123,316941969755170284161741307926),(1124,13872496542763753201752),(1125,2892063),(1126,4169446096402129739835),(1127,9150666051479267770566),(1128,1013428676904296593),(1129,75264561576132710787383496),(1130,4722803382616404246560),(1131,4722803380417380991008),(1132,1990714),(1133,108207753199583165714063458),(1134,4464639049123836264488),(1135,3481959),(1136,38689869460746876463071270),(1137,4722911475605067776056),(1138,4464634545523806371902),(1139,127008023109782),(1140,119311240388806),(1141,136904298930380),(1142,113813212455110),(1143,132502896615594),(1144,508965588744929342),(1145,116562259992721),(1146,3547423),(1147,129205167055014),(1148,91277699689437103546294314),(1149,13893156945),(1150,28723642430),(1151,4722645736836559159318),(1152,13960339527),(1153,1491007),(1154,968386083560824967),(1155,120410416398475),(1156,8043712770668483002454),(1157,123708951281809),(1158,38689574245281106435366974),(1159,1711434386102509621),(1160,7932928714641991876671),(1161,118211527385238),(1162,132506923163821),(1163,88521223381088),(1164,1044962122311065775),(1165,1121523864993988761),(1166,1085491219751624864),(1167,3514721),(1168,9187564039926302974112),(1169,120407060603014),(1170,2892123),(1171,1121528813870080169),(1172,3416379),(1173,102814874558598),(1175,1040449725382910154),(1176,74961702814824861489430680),(1177,1085491219147604166),(1178,8486326530506415587462),(1179,3449175),(1180,34759975017706603835293718),(1181,38991104701380416401260569),(1182,3088727),(1183,2547999),(1184,96768768712843),(1185,1040432131183337622),(1186,3416445),(1187,4427475311459307946008),(1188,1121496924475826326),(1189,213310893555784),(1190,56825306493165181198278796),(1191,9150670557827942711496),(1192,127005875372207),(1193,3416411),(1194,1121515066753458342),(1195,34760011924706101771681818),(1196,2031745),(1197,127008023118031),(1198,1013423729370775712),(1199,1044962120432017583),(1200,127005875364010),(1201,132505983885488),(1202,8892344074954157195424),(1203,12550070355),(1204,1425471),(1205,13208413754460270542886),(1206,8634085096041432768608),(1207,134702188167317),(1208,1008926173768187931),(1209,102816149790859),(1210,968375087236817043),(1211,972895731307700371),(1212,118211795427475),(1213,9150670557827942449320),(1214,842274297670213779),(1215,1085489020795486384),(1216,123159933321309),(1217,1080987070167130256),(1218,75264524655623515695136942),(1219,599232500292500697545736077446),(1220,20106926480521241346459497879342301232),(1221,65289669010057027776749704),(1222,102816082665617),(1223,17833685210871661313736710),(1224,1918659564040838266886),(1225,3416435),(1226,599232500034115663481835536518),(1228,114363102060679),(1229,1666398390298755122),(1230,13651135613327402033207),(1231,972895730905047175),(1232,132505379938511),(1233,129206509420683),(1234,129207314800838),(1235,7933045819780329840787),(1236,123154966773807),(1237,32644945066126123295170586),(1238,12685009069),(1239,11745444009),(1240,1103514963975757970),(1241,4722848401019082522671),(1242,108208048433055081740124230),(1243,1085491220020134095),(1244,1711429987989159996),(1245,136351656902713),(1246,127007553347785),(1247,106390194929469433955590176),(1248,118211594215559),(1249,8523413693231168536710),(1250,616566985868164852638689968280),(1251,132506252378321),(1252,1013428127551529110),(1253,1711489362019835964),(1254,123709555318944),(1255,10469482555),(1256,1657386792460615728),(1257,119310837670039),(1258,9187564032777866510481),(1259,1950108670390173718),(1260,113812742299787),(1261,123709622509772),(1262,1085485721589465289),(1263,8486344547104015343750),(1264,127557845295219),(1265,8634058125027982229642),(1266,136351858401432),(1267,1080963428250878096),(1268,136905573990569),(1269,102261762416683),(1270,121510196502728),(1271,1121529363693240532),(1272,10551929457416452915225),(1273,828762948898070675),(1274,36573880323514957748928556),(1275,544998782736515128),(1276,4722803382616941117472),(1277,4722780864068645797914),(1278,132505379922118),(1279,436899197137535038),(1280,27506161805062804009533446),(1281,127007620407462),(1282,1121520016703504534),(1283,8855450584058294812829),(1284,130307833176236),(1285,7505387856700126030729720984199195),(1286,73752592532275843088703636),(1287,1630365194696540234),(1288,109413823348873),(1289,1121528813870252208),(1290,1288079525166710806),(1291,8855378505021028368525),(1292,1085496168627806416),(1293,73448995856160252103032966),(1294,8523206506205483950226),(1295,13577312604388730871887),(1296,1288061931168702486),(1297,10470228001),(1298,1040449725517127830),(1299,1558298803491651610),(1300,13960339531),(1301,316941969902793790644325449754),(1302,900821639964467334),(1303,32039965665507386935296006),(1304,9187568539678377894089),(1305,576494839311581206),(1306,7453250304037310570635),(1307,12987052816778052313120),(1308,1035925232752582790),(1309,508965587134169136),(1310,576524531226345534),(1311,100616656593031),(1312,1117012562409168989),(1313,132506252337354),(1314,1396163716999209010),(1315,576493191252230170),(1316,1085494518890553551),(1317,118761685926023),(1318,132503433502889),(1319,113813010128967),(1320,1121530462130856089),(1321,120410483581133),(1322,8486475169637500305608),(1324,8855486620552029077654),(1325,1121523315305275561),(1326,75264635363109005894017224),(1327,1121520017039089872),(1328,1094492919300546707),(1329,130304208887976),(1330,10551947485560401297437),(1331,130307229155533),(1332,13208413754460270772294),(1333,824256049930616982),(1334,972895731106586825),(1335,1040455771153162409),(1336,1121523315976364201),(1337,936862534430220454),(1338,8560329705974331457736),(1339,1040455772629491847),(1340,1121530463808970968),(1341,129206576603275),(1342,13892198475),(1343,129206576603341),(1344,1058469621718966472),(1345,1121496923670519958),(1346,1080992019110232231),(1347,75264561576132708304060583),(1348,1558296054712582203),(1349,132506923425997),(1350,75264118786712700272099528),(1351,1121530461929537689),(1352,4462635249165255837419295248351370),(1353,73752592536779443454320793),(1354,846820508149126327687409426454),(1355,1040450275608510671),(1356,1121528814205984976),(1357,1085496168627699916),(1358,224855966539786),(1359,6936818045461833425043),(1360,9187573055923462799573),(1361,1558304301049831453),(1362,121509995208909),(1363,604188189753717388217981264050),(1364,1013430326641533073),(1365,123708816728209),(1366,127558852591655),(1367,10551947485560871034905),(1368,936836693155217457),(1369,9187564044875917402320),(1370,986407080079843475),(1371,9187573055923462873301),(1372,1080992568462647392),(1373,227808473537925018619830550550),(1374,4464630029828476870681),(1375,576493741612023834),(1376,8929061901823307538601),(1377,9187564043223428407462),(1378,69521536658088626178605256),(1379,3984933613069542883357),(1380,30830486416546749686562822),(1381,27717009470),(1382,108203104088588605979287631),(1383,190221619183645),(1385,3099408830540040781834),(1386,14020070494803673833564),(1387,8929206035155875692742),(1388,1085494518957547718),(1389,1085494518957662409),(1390,224855429627914),(1391,1121523315976626377),(1392,132506990485703),(1393,34458149440711615975153682),(1394,972895730301067417),(1395,34759827421231619116695558),(1396,1504253408134668358),(1397,123624987840968476690931730),(1398,968389381894381703),(1399,972895729294188615),(1400,1630361895557636173),(1401,127008761258150),(1402,118207768879242),(1403,63475173277808086433841299),(1404,1085491220020101280),(1405,225331384385924658206475477010),(1406,103367400792108542938767439),(1407,968382784086392978),(1408,1089990971021205705),(1409,1085496168560730313),(1410,118761684885527),(1411,1666466566462398514),(1412,1085494516071653521),(1414,121510733349021),(1415,1121514516997619865),(1416,8929061901822569136274),(1417,136905573728345),(1418,12987016787981905813536),(1419,1121528814004502732),(1420,136903762043084),(1421,1121523315976560841),(1422,9187568546825404866761),(1423,8560329705974532849870),(1424,136903761952921),(1425,1121529363693281496),(1426,9187568552323835470040),(1427,1121529364297220297),(1428,8892389116998885998797),(1429,101716906614956),(1430,70428452361209932601024662),(1431,1121528812594897041),(1432,17531343052985563827470346),(1433,4722888963654916128830),(1434,12766200861180406939674),(1435,1080961228623446157),(1436,1612416766616059942),(1437,1121529912375042229),(1438,134706416484541),(1439,65288746528717261354746001),(1440,117657945956491),(1441,75264561576132710451806408),(1442,936828446482432033),(1443,132503701938349),(1444,13208918209852317950050),(1445,1085496168560664777),(1446,1966209),(1447,2974049),(1448,8486475169637231820883),(1449,9187573052624927908041),(1450,129207314809039),(1451,108207753172555520635887714),(1452,981838050986803232),(1453,1044962122311327951),(1454,13208386729564038815814),(1455,1121515068766748853),(1456,13893156939),(1457,1121523865061097589),(1458,569517707961641409315949715604),(1459,27717009467),(1460,64383048328715367900954771),(1461,1094493471136735379),(1462,129206509478033),(1463,1085496168627699915),(1464,9187564043225576104141),(1465,130306088231117),(1466,1058460275534569670),(1467,9187564044874642219212),(1468,1094503366003351690),(1469,10551947485560669921312),(1470,132506856317129),(1471,133606837706953),(1472,132505044304017),(1473,17531416866987303042629638),(1474,120410684907718),(1475,1085496167017054313),(1476,1396163716999208998),(1477,13355924648406880313355),(1478,1040455772629557383),(1479,127007553347719),(1480,1089990971155439762),(1481,1053944578527281198),(1482,1040449725315375251),(1483,9187577545775973195927),(1484,172627285393437),(1485,1544798451580682290),(1486,1121523315305160857),(1487,130306356682952),(1488,12618090910408166268950),(1489,34760011924705551143452694),(1490,111225898316026437949849648),(1491,70428415458710187276583046),(1492,9187564039927309738191),(1493,134705007132872),(1494,11437499272096421175318),(1495,8892375600151817486536),(1496,1121528813870399686),(1497,134706416558269),(1498,134706416525492),(1499,1121523863249158325),(1500,12765561280206010277917),(1501,116008611299462),(1502,116009685147786),(1503,8523382168583599734931),(1504,1013428126947156118),(1505,70730204169238078947467402),(1506,14020102016151365050397),(1507,118211392749703),(1508,8855419053355559501905),(1509,224854087524358),(1510,123709890822301),(1511,1013428677374443677),(1512,13355951674954057736271),(1513,74960116115567355374223382),(1514,113261912653878),(1515,132502896590993),(1516,981904030141407378),(1517,1035927981598785670),(1518,109413152407687),(1519,1053944579131490442),(1520,9187564045425740357849),(1521,1044962122311000233),(1522,1013430876330262673),(1523,8117409665079062012051),(1524,8117414157133615882380),(1525,128106460790951),(1526,1040428282691272873),(1527,544755278406032920444406988938),(1528,15033663521),(1529,1040448076048335047),(1530,4464548965584940433470),(1531,65289927079803932852248712),(1532,968388282987135111),(1533,968374535333232778),(1534,118209782145162),(1535,119311441748175),(1536,1103514961828012178),(1537,972895730300936330),(1538,1094503917571063974),(1539,596757829213554544521375858793),(1540,8597218681173656813736),(1541,118211393175753),(1542,2877899250978227568646),(1543,98416425255046),(1544,14020102020550418202669),(1545,8486470663288824971398),(1546,614091407504369007302144311444),(1548,8633913996643820191879),(1549,1040432681274695830),(1550,1085496168560328873),(1551,8892339564757392293904),(1552,1040455773166624934),(1553,1013428127618302105),(1554,69823804979453883109982342),(1556,1878064824006098994),(1557,1085495067438088337),(1558,11437499272096421175334),(1559,1044962121573064870),(1560,66801158213357756927279240),(1561,1121528813870399654),(1562,8302030247448095752349),(1563,1053963823470960778),(1564,1049465171377447046),(1565,1035947225669755014),(1566,4482848325663525781442146834940040),(1567,1540279456911474743),(1568,15033565217),(1569,1008892084880891931),(1570,12987084341976047550493),(1571,1657386792527921232),(1572,1040455773166362759),(1573,1687599),(1574,842269349062525062),(1575,56826413423925238221193362),(1576,100617059385479),(1577,842272098110234792),(1578,127008760971335),(1579,995415378779332754),(1580,837765749569536138),(1581,1080977166776803345),(1582,34457559077345613054541847),(1584,1085495068646342832),(1585,833266548525547670),(1586,8265123232005697019962),(1587,12322906976431257542726),(1588,73450730012249808406995078),(1589,968374537145409671),(1590,8486497687635838484680),(1591,1117025762320228430),(1592,1121528814205796521),(1593,56826413423925238221193367),(1594,8486321992267675230262),(1595,27506272503543844001349638),(1596,127005338452103),(1597,127005405601927),(1598,127558852501670),(1599,123709286916241),(1600,96768768532615),(1601,1062978720112394410),(1602,9187577558973266985127),(1603,69521389070625237620080840),(1604,12987016787981838319633),(1605,65289410570967669760229521),(1606,1121528814205984944),(1607,1085491220020134100),(1608,12765628834750780792858),(1609,10551929455767185498137),(1610,9039918025895102906524),(1611,4908912642396202648349303235002568),(1612,131957033476281),(1613,13355929156955920621615),(1614,1121523315976298665),(1615,981896331680506002),(1616,123708951314577),(1617,1835137),(1618,9150422813659485626426),(1619,1117024664621293736),(1620,1080981022584717456),(1621,25569525822),(1622,316949224232528777658908663870),(1623,972895727415115923),(1624,8597218685024632193230),(1625,8929061902373466046630),(1626,7708172342584394489531290641326106),(1627,1085491218744606873),(1628,4462667441651496664702395689869452),(1629,8929075413172348158118),(1630,15637799081),(1631,73146875099735434166681735),(1632,1053962173465305226),(1634,896308694488260742),(1635,8855364996965891448886),(1636,1013428127618662560),(1637,75263159357832243644145800),(1638,38689795628726339617931296),(1639,7600761199081552486428),(1640,130305752514731),(1641,74962293200719305290121384),(1642,824257699667894444),(1643,1932092624492609558),(1644,126458200178759),(1645,1630365194696540202),(1646,579425459663930110100766802054),(1647,1040432130981437511),(1648,8892267487368991449233),(1649,4722632225487585665066),(1650,4543799540227452726747481758023706),(1652,1053967119656853683),(1653,38689869460746876731506730),(1654,1058472370632253579),(1655,1062225701984066208323351543830),(1656,3357685767219580567570),(1657,13355924648408021327914),(1658,981870491076845706),(1659,16242204859),(1660,38689205305888334693007386),(1661,1013431426757615773),(1662,74962256293718160435437736),(1663,842273747646120104),(1664,134706416476340),(1665,4722884429816101527578),(1666,4722888962556008562750),(1667,13872496542763753201720),(1668,1841985993033531402),(1669,11409866815),(1670,6899906541816393212058),(1671,1950106471165780006),(1672,6899911046515666509959),(1673,103367622207080622914215958),(1674,136903225057464),(1675,9187491977930661314694),(1676,1103498469489172659),(1677,6899906541816393212043),(1678,6936818046012461760659),(1679,614091407762758516924031156284),(1680,36558171682014199202284711022618157201),(1681,1040432681274720431),(1682,114363102224523),(1683,1085495068646301872),(1685,1121529363692978356),(1686,8117553800061904306330),(1687,136901614297260),(1688,1103514964042612871),(1689,828762948898177171),(1690,119857236893723),(1691,8265123242997524987979),(1692,10552519480646496944150),(1693,8486322025807343845510),(1694,8633913996085943459883),(1695,4722848400468722704410),(1696,963872585039691799),(1697,708167595791243862386629935126),(1698,842273747645841542),(1699,129205167055017),(1700,123159127523375),(1701,1121498024188764299),(1702,65287787225962336526409864),(1703,4543799557155107736773363735101585),(1704,13355951674954057474095),(1705,6936696433977169379421),(1706,222657614946376),(1707,224306882388040),(1708,6863017558368784269427),(1709,222109000056931),(1710,129205167054887),(1711,9150666051479267565734),(1712,1842038771873669164),(1714,1058472918575931567),(1716,1914089222441812010),(1717,12618554794363924963350),(1720,1085496717913841871),(1722,1121530462734844057),(1723,75264524655624065786445995),(1724,1085466478122492072),(1725,132503232192687),(1726,132506252337227),(1727,1013428677307007121),(1728,1013428674152865937),(1729,1085491219952951501),(1731,9187573055923462873297),(1732,127005405601961),(1733,123709756661965),(1734,96768768688167),(1735,1013428677642551441),(1736,213858702778378),(1737,1013429227197423769),(1738,3579078221850168524822),(1739,8892123369431062618246),(1740,1013430876934668495),(1741,1121528813467541680),(1742,8302025743848803926161),(1743,1121528813467697312),(1744,123709823328401),(1746,1121528813869506649),(1749,2176950012070290743302),(1750,1711489362556772412),(1751,1121520016233693344),(1752,9187491980133442781341),(1753,27179474962),(1754,1085491220019650705),(1755,234213022099636242),(1756,75264561576132708304052391),(1759,103916131229862),(1760,1121520016166199441),(1761,8929061902373466005673),(1762,1121520017038999712),(1763,9187564039927443488925),(1764,1687569),(1766,96218878656657),(1767,1121528813870096557),(1768,1687726),(1769,1103503417291497651),(1770,83569393999959),(1773,1121528812259319953),(1774,100617059377297),(1775,824254950418989206),(1776,1121515068766724249),(1777,1179695),(1778,126453501706319),(1779,1121528813870317752),(1780,981902378725490711),(1781,27506161791550352840015878),(1782,7674768860558251925640),(1783,75264524660127114047447193),(1785,6493974569610130817105),(1786,8892262983769364078737),(1787,837769592356388891),(1788,7674750846159474008204),(1789,66498483964537087903039633),(1790,39216688545572550453213186462837874828),(1791,66196547657538609962229900),(1792,1094492919233421465),(1793,7674566196924947456136),(1794,75263602219316446341030067),(1795,1121529912375025817),(1796,1080992567254687822),(1797,75263491412736369298186390),(1798,1558304301049856011),(1800,1053962166686457949),(1801,128652524994639),(1802,9187573055923462537397),(1804,127008760193063),(1806,98967926169768),(1807,108203104088588605979025455),(1808,74054823978158554413744268),(1810,10201341985),(1814,1116978477548707933),(1815,8154384211972057038987),(1816,940906974040069925068044091452),(1821,7637875377908189593739),(1822,8117553796212875042955),(1823,1085494518219399318),(1824,1040450275608486038),(1826,1067467474789310662),(1828,1035937327380496551),(1831,8966158051954092548265),(1832,986402131471908998),(1833,7896044216647773003834),(1834,8486466158036507517062),(1835,53198934889711963091337350),(1841,16308248669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c64282b9150d 0xc8443288630efe 0x2aea1aac85f0352 0x4d429288671626) (w 0x343415c8817157a 0x1dfe4818337108a 0xd543bf88ef034d 0x259c16a885b038a)) (q (w 0x200419d8d1d0d12 0x2460780b101da 0x3540bc88610ce2 0x21144b4868310ca) (w 0x240c4888859066e 0xcee19b88450d0e 0xd543be804b063d 0x6a419b884510c6))) (q (q (w 0xd5642f88650afa 0x129442e867b05a5 0x1a7c2008c09084a 0xc350804b1caa) (w 0x1a1c430868306aa 0x240c4b082d102f2 0x83c4b9825704aa 0xcec4b48337108a)) (q (w 0x13a338c17b10ae 0x219a034c3fd00d2 0x164439185a30cea 0x1d8c3ae88df0f8e) (w 0xae403483990a06 0x69c338831f0642 0x14941aa8bd704c6 0x219442d857d026a)))) (q (q (q (w 0x1a1c43086830d12 0xb4442f8595102e 0x95c12a89610352 0x211419d820f12e6) (w 0x5e44818969066e 0x26220bdc17b10ae 0x36e42f488670c8e 0x23bc343886310c2)) (q (w 0x219416b827119fe 0x306c42f81790d06 0x25cc12b890302f6 0xcdc422820f04aa) (w 0x70c6a2417992d2 0x5ec0bc82db05ae 0x240c4b48337108a 0x131418e87a882f3))) (q (q (w 0x211462982ef10ce 0x5e43778801066e 0x25a40e2885f0376 0x2af440b417b9206) (w 0x1a2454f886510b6 0x198418182b10d06 0x20044818337108a 0x164219dc1790dde)) (q (w 0x12d446f83010dfa 0x2b3c55d87630ec2 0x216c4b381350a4a 0x1a0c432857d0d12) (w 0xcdc422868710c2 0x19c61968a9e86ab 0x69c3388355102d 0x5ec19d886705de))))) (q (q (q (q (w 0x2442f885901ba 0x70c0e281bb031a 0xcdc42282dd0352 0x1bbc400890312d2) (w 0x24f4363417b82f2 0xa142ee8968831b 0x2114481817b0596 0x215a0bdc179066e)) (q (w 0x12c2be88b70efa 0x218c341831f10ca 0x258442f88ef135a 0x205c12882570352) (w 0x240c12a82cb0b2a 0x5ec107817903be 0xcee4b48337108a 0x1df434f842510c5))) (q (q (w 0x15f442e8859130e 0x219402580ab157a 0xbbc341831f10ce 0x216c19d81a70562) (w 0xc37788010d42 0x6a44b0885f000e 0x165440b825104ae 0x77c48182550596)) (q (w 0x21140bd820f02f2 0x21143448969066e 0xcdc42288b3066e 0x5ec1678d0a82f7) (w 0x63219dc1791206 0x259c432849b0c8e 0xcdc42286a10d06 0x13140bd80d505be)))) (q (q (q (w 0x219c0bc86ef1002 0x1c5c42c85dd05de 0xcdc422833b041e 0x5ec16682cf12d2) (w 0x16820bcc1791206 0x841eb417b838a 0xcee22389fa831b 0x229a1aac4470a09)) (q (w 0x1d7c28245958afa 0x15562be85548bbb 0x19c62d98be114f1 0x15d440b81930c81) (w 0x10ac27f85170a4a 0x2bf43a88953088e 0x13ac2728a8110ae 0x2f842d9885f096a))) (q (q (w 0x2d34018868510b6 0x256426d885911d6 0x1a3418846c79946 0x21140f981430ade) (w 0x1b1c1cc86871906 0x1d643a886cb12a6 0x217c540885715fa 0x17ec42d85b3088e)) (q (w 0x12d4018868517c2 0x136c42c84e509d6 0x328c5a6895911d6 0x16cc5ae885e89cb) (w 0xffc5b783490b46 0x1f9c036885707fa 0x237c55788171556 0x2e843ac875511ea)))))) (q (q (q (q (q (w 0x12d401886a101ba 0x13bc40084db10b2 0x2d344ac88eb0856 0x1a3627288611946) (w 0x1b440b8aab0fcd 0x3364422893b0266 0x360c42b85070d12 0x200426d8859096a)) (q (w 0x1894272858909de 0x1b0c2ba817f0062 0x10ac275868d10b6 0x328c5a6895911d6) (w 0x10ac59189b68857 0x25645a680310c4a 0x3745d144e59946 0x6541ff88010692))) (q (q (w 0x145c212891d0062 0x13942de86c310b6 0x2d3465189b712b2 0xc2c5b244eb8856) (w 0x12345e7891d032e 0xd245d183d9068e 0xe6428b86c310b6 0x216427285bd07fa)) (q (w 0x18944db8b25084a 0x25642158ca30062 0xe6427583ff169a 0x328c42c842507fa) (w 0xf641e0430b969a 0x211409c88168783 0x1d444a9850109cb 0x255441980e9093e)))) (q (q (q (w 0x8ac0d382170492 0x258c63886871906 0x15c4592851714ce 0x216c22386250856) (w 0x328c4ac8b4d0062 0x20cc5288800842f 0x56c3c1849f020e 0x1d8436b86cb126e)) (q (w 0x2ee419389570ece 0x111c21588170272 0x328c4ac8b4d0062 0x1a1c422410790b6) (w 0x85c1a3848b020e 0x145c2bb817f0782 0x1894592885f069e 0x15c42a2830b10ae))) (q (q (w 0x2d3401888590856 0x41a0adcca312b2 0x264c3438845036a 0x5fc074849f0ea2) (w 0x2d34018885b088e 0x5720dacca312b2 0xf641578c830426 0xd1c32e8a6712c6)) (q (w 0x2114083848b0cda 0x6d441986871646 0x15dc0bf854502b6 0x2c9442f834f0a2e) (w 0x328c01886250ae2 0x215c4ac8b4d0856 0x1b0a083c8590616 0x18942b88107164e))))) (q (q (q (q (w 0x2d342158ca30062 0x2c9c5e6410792b2 0xc43128571020e 0x25645a6842b1946) (w 0x111c2aa8860820f 0x168c2de86c310b6 0xc2c42b88591432 0x15c4592885f0a2e)) (q (w 0x10ac65180310c4a 0x41e0838959169a 0x1b520adc915034d 0xc2c083815d886e) (w 0x572083cca3169a 0x5766518b4d084a 0x2c9456287d30011 0xc43128b270ae2))) (q (q (w 0x25642158ca3169a 0xbbc3d7815d020e 0x284459185bf12ee 0x65c5928ac50c36) (w 0x15dc23f84ad0226 0x2f3c2b8848b0cee 0x18940838b2702ba 0x2d344ac842b0062)) (q (w 0x9a404a41b59946 0x6946a5882d00ce 0x6d441982fb0e1e 0x44c16f8a11032e) (w 0x122c256867701aa 0x2f3c2bb834508fe 0x2c8c2df85a310be 0x2c94562861b0692)))) (q (q (q (w 0xc43128107164e 0x5742b88b4d12b2 0x2b143b7842b1946 0x2c9c0ae8571164a) (w 0xc4312842b020e 0xc66518b4d12b2 0xac44f4822d034d 0xbe441740678cee)) (q (w 0x5761cc8354820f 0x6d609a85dd14c9 0xf5a10bcd25009d 0x1d94648422d8692) (w 0x200406f88328617 0x8a411283108783 0x13ae63f86408857 0x29d22a2cc9708cd))) (q (q (w 0x111c28045558b66 0x19b6223849e8c37 0x1a3646a89711465 0x124669c84911095) (w 0x1f5a350c4bf11ad 0x1b5e31886c78602 0x1bbe53a83830b35 0x1bf626280dd0935)) (q (w 0x3732387c75711f9 0x1d5c24f47518412 0x1d7665586988eab 0x1f523afc03111f9) (w 0x38346f547619852 0x254c29185210a0a 0x1f5448683510696 0xd2e22383a10f0a))))))) (q (q (q (q (q (q (w 0xfce28283f3093d 0x1f623b1c4290c41 0x945a247678f26 0x32dc5e684e68edf) (w 0x1dfe28e85668efb 0x1e460be86c90ebd 0x1e4e02f842f0135 0x2eda069c48d01a5)) (q (w 0x133433d448d8562 0x1e943ec44cd8ce6 0x17a4354875c8f2b 0xffc1d78bf28ebb) (w 0xa5a3d4c8f307fa 0x10542b447af8176 0x22de27688d0882b 0x2b2a468c40d0ad5))) (q (q (w 0x6443be49038062 0x24463a188fc8efb 0x1d9a48ac7810fad 0x24542c847678742) (w 0x24b628e88d4922b 0x24ee196832b034d 0x111c49ec3a10a09 0x255e41c8835107e)) (q (w 0x217a4acc6c30ae5 0x12ec399496994d2 0x101c3994989896e 0x14bc46a44078816) (w 0x335c47e440b8d56 0x28f2508c34f132f 0xe143d94a578c8e 0x2b121c2c3fd07fe)))) (q (q (q (w 0x2cca533ca5f09b6 0x5e43e44a758afa 0xc40bc87d49503 0x2a7e2928822950f) (w 0x12723cac7950bad 0x15d2557c79f1bd2 0x2e8c42d4abb870a 0x1ecc5f24abd90ca)) (q (w 0x2b166508d7f09da 0x2b46445814310a5 0x291a3e7c7cf0d49 0x99c5f64afd84f6) (w 0x2aee55d891c9617 0x1b8a402c5e91009 0x322a589c33701b6 0x281c21c4b45831e))) (q (q (w 0x2d760a38164969b 0x25fa013c0270125 0x35d407e497f9162 0xe447024b6589b6) (w 0xa4469585c50686 0x35e41264391850a 0x1b5a125c2850496 0x103451d46d78afa)) (q (w 0x2ee618c8254976f 0x21a25cdcb9b0935 0x21d4438886f101a 0x25b4448487590d6) (w 0x305e4a98a8692db 0x1f5c18083d710e9 0x1a1c2c485a100f2 0x3712613c1790062))))) (q (q (q (q (w 0x30a65e68aab0326 0x20b2336c34f0cd9 0x9c43448bb9184e 0x351400f80f905a2) (w 0x35ac42c4bb98522 0x92e107824a984f 0x317e58c8b2101f9 0x15e409784371b2d)) (q (w 0x31c60bf8a2317e2 0x2222135c26b1bc5 0x208a446c88d026e 0x223409a8827026e) (w 0x208409a8886826f 0x2a1c5198993026e 0x31c409bc1790062 0x19146e9896f04d6))) (q (q (w 0xc06a82710cee 0x34ac2df81a70d0e 0xa441428393105a 0xb445dc82cd0496) (w 0xecc3f4426b8d12 0x2cbc11e8619054e 0xd1402d85ff0a82 0x9ac5da8c5f16ca)) (q (w 0x69c1058003051e 0x92c4168d2b0b7e 0xa4465d86891772 0x16e14282d1059a) (w 0xd145978e3b0fd1 0x8f6001867718be 0x9ae6e98e211a31 0x32ec02d8057047a)))) (q (q (q (w 0x69c105882d0636 0xa3c1488d2b0b7e 0x2ee4166824b050a 0x15c135405b85a2) (w 0xcf447e4057865a 0x92e66b823d8062 0x2ee2135ca9510d5 0x120423642a78f56)) (q (w 0x1eae153882c8a83 0x38123f4cdd30ae5 0x1440b280cd0222 0x220c5f88c410296) (w 0x209e5da8b648223 0x19da3d5cc4b0f55 0x19da446cb910a82 0x52c395496f96ca))) (q (q (w 0x2a560bf8bf11882 0x2d960bf80911881 0x90c2be86131151 0x2422121c5930b1e) (w 0x217470882430a3a 0x2b2c3eb87a10f02 0x345c3f442438692 0xc166828f12de)) (q (w 0xb345dc81111772 0x3082088c31502fe 0x317c46943158ff6 0x10740cc43e787ce) (w 0x184e001882718be 0x21723f4c5710331 0x100c21382430ad2 0x3d430984a90fd2)))))) (q (q (q (q (q (w 0x247c69585a30926 0x22340bc8031047a 0x4bc0c781368487 0x19dc5a18645091e) (w 0xf9c12180fd022a 0x1fd208ac00301aa 0x45412e806b0e22 0x7bc56587a10d12)) (q (w 0x9c41c881e90b86 0xc40888bb9051e 0xa141668d2b0b46 0x1a1c1488179105a) (w 0x16e02d82a70f56 0x1ac3fb84470fd9 0x8f43ab87eb093e 0x260455e88588223))) (q (q (w 0x19dc24580571b42 0xe641d98c5f068e 0xd240888053009e 0x69c07e83190636) (w 0x16e418a86890b42 0x1a1c2c4805b0b76 0xc16880d5051e 0xa4469587ab1772)) (q (w 0xa9c4168285059a 0x15e19b86e280a7 0x35416b82710ee5 0x18342f4886080b7) (w 0x147424b41118062 0x1e2c27482fa822b 0x69459786531542 0x361c17841378342)))) (q (q (q (w 0x90e1a289e28343 0x2cea142c2ef1c29 0xbbc1448655154e 0xbd4277867a851f) (w 0xa9e22f85a08523 0x19ea06fc0df0939 0x258472a42cd91d6 0x23b420042fb8092)) (q (w 0x2aea1c8c347066f 0x39241ff43e7884a 0x16e02d8a3288bf 0x12ca24bc05305b5) (w 0x170e1b3846301ee 0x216a306c4270fcd 0x217c42c8865101a 0x1b5c432461390c2))) (q (q (w 0x1b5e018886110be 0x2322371c2671b11 0xebc2004711897a 0x12f42b347ab86d2) (w 0x125e24b82d48fd3 0x125a2dfc5bf0c45 0x117a3f5c1bf05e6 0x60c3f341bf837e)) (q (w 0xd145944183902e 0x1fde20f89bc8feb 0x324a3fdc1051105 0x1aac62241818302) (w 0x22a617689f2904f 0x7c23d8c0050f61 0xce447c41f184da 0x105635884149193))))) (q (q (q (q (w 0x23423bfc6ab0efd 0x1abc05548d18d62 0x1abe1a089048157 0x2b121e9c6b107a5) (w 0xcf46a148ed832a 0x22ee0bc88ba867b 0xb4a47cc34318d9 0x2ec25642d38062)) (q (w 0x6260c484fa920b 0x341227dc6371c61 0xd0c01746378d52 0x1aa60c78d20805f) (w 0x2d32484c493155d 0x5e436b496f8686 0x26f63588cac8daf 0x2f4a16cc18f05b1))) (q (q (w 0x5e42a949e38062 0x22b635388ac8aa7 0x22ea055c6610155 0x6941c948bb8062) (w 0x241605989048727 0xbea353c6a714ad 0x1ac466642fb8006 0xbe21a802e8d63)) (q (w 0xb6221ac34512dd 0x5e44f142d9829a 0x154e018855292df 0x512456c6611159) (w 0x4dc3dc49e38072 0xff209bcc8d1426 0x12a23dcc8b5173e 0xc9460846398c72)))) (q (q (q (w 0x25ee117897a93e7 0x20a44478aa3114d 0x13fc0988d529053 0x17842d04a578a0a) (w 0x2a8e2f48ac68bc3 0x102e46b840b1035 0x224444b896d1229 0x5fc0b48a229037)) (q (w 0x201c06d8838912f 0x554021816e922b 0x8dc0b4404382b2 0x2f8c0f48bec82ab) (w 0x24f60a1893c846f 0x225a0eec1dd14d5 0x18da44bc17f0086 0x285442d4a6b8a3a))) (q (q (w 0x5e447e86c9108a 0x5fc0b58bf0954f 0x2aee0a18abe955f 0x1e8a3cbc9d70f2d) (w 0x23145fb49d781de 0x1e660188798957b 0x1b82562c0ef0179 0x10c0b44ac785ee)) (q (w 0x2ca628e886a8087 0x2a9259dc34f0931 0x1c7c6074aa587be 0x2d3660d8d23038a) (w 0x2f843fb8bab0ae1 0x16cc21287f50ce2 0x1fd6074883c8ce3 0x1fde24288b1175d)))))))) (q (q (q (q (q (q (q (w 0x2e7e431840d10ad 0x16fa5d5c4e30959 0x1c7c00445bf84ce 0x15ac2048d56975f) (w 0x10cc6144bb58ace 0x3045ae4bb98a7a 0x31fc21b843496bb 0x2aac66489db084e)) (q (w 0x2aae5878196886b 0x2e865d087570ebd 0x190a037cba900dd 0x2dac1498a610cde) (w 0x118c2e185850c2e 0x2c922e1cb6b0526 0x2cb230bc5b30fee 0xffa337c0f505ea))) (q (q (w 0x254c65a4a6197d6 0x2b2c3ea8abb0f8e 0xbd46ba4abb8286 0x217c5d28866965b) (w 0x29a25b5c03110c6 0x311a534c34f0afa 0xacc0934ba58bd2 0x13944254bd3825a)) (q (w 0x10c40be44e59a6a 0x2f8e2778de68863 0x20e2608c1fb157d 0x29a44434c299bee) (w 0x3116447888910f2 0x2fa00bc0170b1d 0x146344c5f8d02 0x333c28f832898d3)))) (q (q (q (w 0x2c9a194c9f911ae 0xf442e8451f8c4a 0x74c2c843c98792 0xf8450941db83b6) (w 0x2be46204591991a 0x135c2564b2782fe 0x1aac51e4c6d88aa 0x21442be884e98e3)) (q (w 0x31d663a883e98ff 0x2322642c4bd11ad 0x35744224c8b83f6 0x1c5450a82c71927) (w 0xc4352817911ea 0x156c3fd89bb02f2 0x325e400883301b6 0xb1c5d6800f13c5))) (q (q (w 0x1b4438a817d013e 0x209c33387c111ea 0x133c0bc80310c8e 0x27e06d855b0ff6) (w 0x1c541638bad1925 0x27a333c0db02f2 0x219c64b86670eea 0x27e40089bb1066)) (q (w 0x5e4333c0310d49 0x1c41bf847a8eeb 0x43408582c7001e 0x23d4368871502fa) (w 0x15ac2b383cf0eea 0x1fec26781790062 0x20b43cc80db0ab6 0x219c4008179013e))))) (q (q (q (q (w 0x2204fc9bb1066 0xbb40d3410b81e6 0xdfe45b86c2821b 0x11ee213842504b9) (w 0x61a0f7c1ef0729 0x216a0c3c7e70efa 0x14745fa43958d0a 0x12fc5a7856a8da3)) (q (w 0x7ec42e88830bae 0x20b420184270732 0x2e3c200884517be 0x16842bd80310d06) (w 0x301443080231002 0x1a822ebc36b0392 0x283a350c0310ff6 0x2004011885f0afa))) (q (q (w 0x5e43ec87a50d42 0x218c42e83990062 0x216c22389fe8047 0x5e401188610772) (w 0x109c432885d0732 0x10041ff84030852 0x3346a640238012 0x37409a8801102e)) (q (w 0x1e7c24f8505096a 0x111c47e87570eca 0xff45aa839910b6 0xee6432803102f2) (w 0x1e6625e8a8310cd 0x216c3cc870f0f3d 0x21743a788010d0a 0xd1c1dc8403084e)))) (q (q (q (w 0x219442c803116da 0x8400d801f02f2 0x184a00dc34906c2 0x2c4416e82710d12) (w 0x7c00d87d51326 0x5e4011836b0042 0x6e42c80090062 0x2f7c41685530235)) (q (w 0x180416e86830b96 0x217421383ff003e 0x8c0e181be8047 0x8e42e8427171e) (w 0x219c17a86530cf1 0x159208dc4b5097a 0x28fc2e2811b1cc6 0x1dac2eb86a11002))) (q (q (w 0x156c01881791596 0x10a447984230806 0x1d94513411b8012 0x2d5442d814311fa) (w 0xe6434188450062 0x8c08d817907fa 0x2de400d800910b2 0x8c08d83fd068a)) (q (w 0x6fe00488590036 0x2f7c42d85531059 0xd1c1d883af10c2 0x8400f82dd037e) (w 0x46c1fe83ff06c2 0x216400d86830046 0x168c2d6401b8012 0x378c60c882c8047)))))) (q (q (q (q (q (w 0x7c588411b8012 0x14141cc84010042 0x1d9433f8865088e 0x50c018817911fa) (w 0x46c342884510b6 0x6c343811b8012 0x378c41641bf90b2 0xcea1b0c01b05bb)) (q (w 0x2e0c2e980a50d1e 0x33ac3ec83a70f4a 0x16243148b8d10be 0xc415f817910ca) (w 0x2184182800b10b2 0x7cc341829f10b6 0x184a052c1c304aa 0x1a0c2c48b8d0d8e))) (q (q (w 0x2960188179014a 0x16245c68a7510bd 0x2184018817910ca 0x1a0c4328447014a) (w 0xd84344885910b6 0x2400d811b037e 0x11f4093401b90b2 0x23f446b8cee814b)) (q (w 0xd863418cf68237 0xec600180050035 0x22e047808b02c9 0x2dda1dcc005197d) (w 0x2ea44db8d8b0a62 0xc30f801a8a63 0x120c0524553800a 0x16b60018c18814b)))) (q (q (q (w 0x277a2ebc47508a1 0x98c126461f8006 0x15da126c1c3040a 0x13740c1817f085a) (w 0x60a216cbf11446 0x18a65118bf111da 0x1a7c1d98055042d 0x85e45b895880ab)) (q (w 0x1722350c1a313cd 0xee20f6c59d03da 0x364c2b946c781e2 0x36cc6ad470f8aea) (w 0x36da3a7c1fb1192 0x1d3c12c825b84b6 0x18e456d42599aa2 0x2d4c54d83470706))) (q (q (w 0x2c645508a79068e 0xffa31cc5b30b22 0x1d3e1b38b5b0c32 0x3084612801d178d) (w 0x1f0626d85768f33 0x2952146c4630519 0x36c50a47fb94da 0xe461b38390904f)) (q (w 0xe4245bc92509fd 0x1332464ca9708aa 0x1aac496492593a6 0x64c21a46ab82f2) (w 0x24b61c28576886b 0x139e65b86c309cd 0x367c29989210d85 0x24860bc87768a67))))) (q (q (q (q (w 0x235c28c84090e65 0x247c4df84c913f2 0x25942ba44c991fa 0x28cc051850492b3) (w 0x259647e8765027a 0x37a4efc2490f99 0xbdc15e40df898a 0x112407183f293c7)) (q (w 0x279e154894287e7 0x27e6200804d07ad 0xdcc35a804d1981 0x28fe2d98d769467) (w 0x94c0e181c50155 0x188c530825294db 0x106620c8b748c47 0x16cc5098d270ddd))) (q (q (w 0x29d629a857294c3 0x178442d83490f7d 0x19fc26288650d0a 0x7940d382ef10ce) (w 0x2164076880104a6 0x82410987170012 0xb7c4a181c512c2 0x131447142099a46)) (q (w 0x21642d18d2f10ce 0x31ac62c859f1002 0x824001801f01e2 0xc44a18d2305be) (w 0x8266b281c502f2 0x17860bc803111c5 0x183c18682290d75 0x291c3d086cb0ee2)))) (q (q (q (w 0xd4c4318b670d4a 0x7cc2d185e105ce 0x314442b82570b3e 0xa6c0058c81003e) (w 0xa645888009037e 0x21140e281790062 0x6fe6b2820904e2 0x2cc6598ddf0605)) (q (w 0x8246b281c5050e 0x2d040df4229820a 0x35940e282291622 0x69a0dfc661020a) (w 0xa1c65982f318b2 0x359410481c5000e 0x18c2114c1bf10ce 0x264c307830d0d22))) (q (q (w 0x1a943ea87a10d96 0x7cc2d1857b16ce 0x7c628859f0b42 0x218c38f82570012) (w 0xa645888ac312a2 0xc40df88670452 0x9c442281c502f2 0x6fe6b288650412)) (q (w 0xa640d3800718b1 0x1314433895514b6 0x8240e281bf096a 0x25820dfcd6510b2) (w 0x2b0410482871c3a 0x7145d7882d1aca 0x35940df88010d8e 0x6fe4168951105a))))))) (q (q (q (q (q (q (w 0x38741438bfb1621 0x71456089610426 0x254433f82091aca 0x6fe416867f037e) (w 0x2552104c7bf10b5 0x8a60bd81c513a6 0x21644cb84b512a9 0x5e401882291842)) (q (w 0x6fc2c4817b0692 0x8a606a882d038a 0x18643f383fd1b91 0x8a42e4828784d2) (w 0x3874003804d1622 0x714407825317be 0x20b40df85891232 0x131410442298632))) (q (q (w 0x216443388010d12 0x314c38b82ef05da 0x2792104c2df041e 0xa6610e800901da) (w 0xa64129804d050d 0x29bc104891903da 0x8a44a18d23003e 0x6fc2c4817b0692)) (q (w 0x82641681c510ca 0x7141778e1d04a5 0x16241148d2314de 0x2584104882d037e) (w 0x337c24e4209905a 0x25441448d7a8453 0x1ef407e42879a46 0xa6602680070006)))) (q (q (q (w 0x432173c68317bd 0x393c50d410d83ca 0x8ac07e810d1a46 0xb9c003800304a6) (w 0x20b44b081c50412 0x77450d40fd837e 0x94c4b082091286 0xc07e882d038a)) (q (w 0x71410481bf05ce 0xd9c6e440fd905a 0x71412981e912be 0x1c5c14c8dc883d3) (w 0x69c1448e011286 0x94c11580fd03d2 0x20b40e287e712c2 0x1e5c67940fd8412))) (q (q (w 0x317c42d8857112e 0x7cc02686810f7a 0x2ff4341884512c2 0x36fc0df886101ee) (w 0xacc086894301aa 0xbbc0e281ed0af6 0x69c10482891a46 0x20b4134826104ca)) (q (w 0x1d5c11441bf81fa 0x216426288fd11c6 0xbbc4008867037e 0x348c06a82df021a) (w 0x9940d382891286 0x20b40bc803104c2 0x20b44a880fd0412 0x436262824a81fb))))) (q (q (q (q (w 0x21920dfc17911c9 0xc9c3e441e98d02 0x8a6323875c83db 0x2192115c68310c9) (w 0x2444633424b8cfe 0xb9e0bc89028533 0x30aa1a9c57d17a1 0x1334408468184d2)) (q (w 0x31dc1fa4683896a 0x284424f84bb0ac6 0x23f43ab8743069e 0xfd42b085028ebb) (w 0x146428d894a8f2f 0x146e0fd8ce28a33 0x9ec139827904b1 0x1f6428d86ff0f4a))) (q (q (w 0x131444742598d4a 0x127424f8447100e 0x9e6312868a84e7 0x12b2345c0db1001) (w 0x263c186463b8c76 0x247453f88ea8d4b 0x1c5433347bf884a 0x1a3c59948978592)) (q (w 0x1f643d285d1121a 0x238e01883a102f2 0x218a472cc6910c9 0x305247ec8610452) (w 0x13bc10b49118246 0x60c0bf8744842f 0x272c43047459446 0xc9c431867f1b42)))) (q (q (q (w 0x60c56587c7102e 0xc40bc8bf11446 0x149455d86008cff 0x5e433f84e710b6) (w 0x2fc4511832702fe 0x18aa300c031102e 0x2b2c3b989fb0f8e 0x216c292862b8062)) (q (w 0x4cc0bf817909ce 0x205c5f88a23064e 0x219c34288fc89cf 0x254c3e2885b042e) (w 0x2b2c3ea87c71252 0x5fc0bc886509ce 0x2fc45118183064e 0x85e3008031102e))) (q (q (w 0x9940d344e791b2 0x195c6ba460184c2 0x85c422467f85ee 0x111c3238b32842f) (w 0x4f41f947738062 0x1f564b4886287e7 0x23661dd8b0d1c79 0x2bf413d82450f9d)) (q (w 0x219219cc0310672 0x195443242898512 0x190e32188648cab 0x197232cc6250cb1) (w 0x18942c4465d8c4a 0x18f631e88648b13 0xa5a31fc63f10c9 0x189423642978c4a)))))) (q (q (q (q (q (w 0x15ae018856a88db 0x19a22b3c0310acd 0xc433146698062 0x199601886648cc7) (w 0x219222ac45510c9 0x1174432445988b2 0x119e312846688bb 0x11ba235c62508d5)) (q (w 0x1194432446f8c4a 0x118e231886488cb 0x1a72308c0310c21 0xc4307469d8062) (w 0x1a6601886988c1f 0x15922b4c0310ad1 0xc434d45658062 0x196e312865a8d37))) (q (q (w 0x2192329c65310c9 0x18944d842938526 0x247631289ee8f9f 0x231a47fc03111fd) (w 0xc451548c78062 0x1e6e018879a92bf 0x21924b4c62515ad 0x2adc432498f9542)) (q (w 0x1e1601887849363 0x1f623ebc0310fad 0xc448647d98062 0x1f1601887c4921b) (w 0xd8a4e5c6251649 0x18941c543638c4a 0x27963128b008717 0x1f6a4f7c6251639)))) (q (q (q (w 0xc45b347db8062 0x28ae3128a309437 0x2c42518cb7f10c9 0xc446b4a478c4a) (w 0x296e3128b4291af 0x2c8a537c6251679 0x18945d94a7f8c4a 0x142e312850a9507)) (q (w 0x2cca470c03111c1 0x160c4324a9b8062 0x235601888d48b07 0x34c22a6c0310a99) (w 0xc451e4aa18c4a 0x2ade0188cb4947b 0x36e24d9c0311365 0xc46754abb8c4a))) (q (q (w 0x20de01888369597 0x33e234bc0310d2d 0xc455f4ad78062 0x1d4e0188752957f) (w 0x340a0c4c0310311 0x18944564b018062 0x78e31281e2915b 0x1fe2588c6251a3d)) (q (w 0xc45e247f98062 0x173601885cc963b 0x1b62591c6251b85 0x189445d46d98c4a) (w 0x75e01881d69177 0x15a4cac6251329 0x189431940578062 0x193e312864e8c67))))) (q (q (q (q (w 0x261a351c6a310c9 0x189440749878c4a 0x2fe05f8864901f 0x234a4fdc03113f5) (w 0x189463748d38c4a 0x1c4e3128712964b 0x26fa1c9c6250725 0xc419d49bf8062)) (q (w 0x2b063128ac08677 0x1a322a2c6250a89 0x1894600468d8062 0x2cf63128d009667) (w 0x2c4a57ec03115f9 0xc45084b138062 0xd2e018834a9423 0x1d9a3cac0310f29))) (q (q (w 0xc43f447678062 0x265e01889968fd3 0x219208ac0310229 0x4dc4324285850a) (w 0x184e3128612826f 0x22325a1c6251a55 0xc402d488d8c4a 0x21d6312887480b7)) (q (w 0x219236bc6250dad 0xc420541a18342 0x2d3e3128b908817 0x206e01886251035) (w 0xc523b0c0310ec1 0x18942a043158c4a 0x27ce01889f28a83 0xca2147c28f10c9)))) (q (q (q (w 0x317c43243298062 0x2d560188d3e96a7 0x2ed2553c031154d 0x170c4324b678062) (w 0x185e31286168b87 0x3042146c28d10c9 0xc43ee4b798062 0x132601884c88fbb)) (q (w 0x1b1a1dcc6250771 0x361c43246c78c4a 0x2326464886496ff 0x1eba5c1cc6d10c9) (w 0x18e443247af8c4a 0xc4312811a8c73 0x259601889648237 0x2192104c6250411))) (q (q (w 0xc46424287850e 0xa6601882989723 0x146a3aec0310eb9 0xc412c451b8062) (w 0x96631282a68063 0x2192153c6251221 0x139c43246259c0e 0xdfe1bf8da089cf)) (q (w 0x2c3c07a84e30c75 0x11b231dc2f50dc2 0x73442d443b8876 0x240c3e341cd90be) (w 0x1494185875e90cb 0x2adc188430b82f2 0x4e609c8525064e 0x35a2188c27b11fd))))))))) (q (q (q (q (q (q (q (q (w 0x21c4488c7d90afa 0x223a55bc17910de 0x217a587c885097a 0x1f643d285d30afa) (w 0x2ebe0f985e702f2 0x21825d9c54514a9 0x11aa5d7c5db175e 0x28243028515068a)) (q (w 0x124003822f0bb6 0x18544aa8cfc976b 0x94c52384a514c6 0x71448c817b101e) (w 0x8bc10c80070b12 0x31c0b6417b8bb6 0x291e2ed88609233 0x28fe6198249147d))) (q (q (w 0x219a4efc9df0b39 0xc04419827b1336 0x28fc0bc88450fae 0x2ed428a817b087e) (w 0xf0c13c8a090c06 0x8640248baf0b12 0x5b20bdc5db045e 0x83c6e8421981a2)) (q (w 0x2be469b417b82f6 0x2c9c04a87f9032e 0x31ec3448035012a 0x25618e83171232) (w 0x31c435388291649 0x1d7c3b289811a6e 0x15c41538af88787 0x175404a80c30786)))) (q (q (q (w 0x1d7c3ec891f0f4a 0x1a2452381f30bce 0x28fc1a283e10682 0x31ec00489190632) (w 0x277c2db8a630c2a 0x180c5d785890436 0xc5c504860507d2 0x176c0bd821d063a)) (q (w 0x216a04ac179045e 0x25604a817b83d2 0x5e4430876710ad 0x2542ed81f30bce) (w 0x86e2c2828e812b 0x106c5b9421d850a 0x25411785db0c0a 0x208c4708820812b))) (q (q (w 0x2144470884e854f 0x8bc04a86028787 0x5640b540958bb6 0x1694461415997d2) (w 0x213c70f8830845f 0x9ec36b43e190a2 0x387c41943e99066 0x2d522dbc85f10c2)) (q (w 0x152c2a845db84f6 0x15463af8765123e 0x7b230ac5e70d31 0xec1aa41ed8a5e) (w 0x208632386628ff3 0x3672411c231065d 0xb45e680cd0242 0x28260c98d809053))))) (q (q (q (q (w 0x2f32523cc350ae5 0x6443878a4709da 0x1c3e26e857289db 0x1812531c68f11a9) (w 0x30ac3b18beb1c8a 0x2eca302c2530852 0x2b8456c4af993ca 0x2b86074879095b3)) (q (w 0xb0a2fbc5f70d39 0x2212009c2c50026 0x294a40ec81d030a 0x2e1c3314a538836) (w 0x562238014964b 0x119a593ccbd034d 0x1ddc41d4b7388fa 0x2e1e23f84668eef))) (q (q (w 0x379c53c82b5034d 0x235a5d7c26704c6 0x290444c43f187e2 0x1d563aa875e9483) (w 0x1f225dac3450cb1 0x1f2642d88170a4a 0x17e247ec8fd10cd 0x147a2bfc57f0e4e)) (q (w 0x186a283c5550a0e 0x1a4c3b045558a4a 0x9ec2238b010676 0x1a4e43289b88bf3) (w 0xee2393c5e91221 0x21960eb83b981f2 0x29d2327c0f90c9d 0x1a2423749b98326)))) (q (q (q (w 0x2e5c18a4a758456 0x22dc2b44b978e36 0xfee47983fa916f 0xcf42eec1430bb9) (w 0x20025e2c7ed0fca 0x280c46442838506 0x177450a4315862a 0x67424181568bbb)) (q (w 0x139428b8a5702da 0x305c21f850509fe 0x2326190831f10b6 0x2c42501c283154d) (w 0x9bc1698d1b136e 0x26b423f8679034e 0x8ac18f89690a82 0x302402388c91406))) (q (q (w 0xb4416783ff135e 0x12c4b0825104aa 0x267c00483bb009a 0x378c41680b50946) (w 0x10041cc80f502f2 0x267c5dd42d181aa 0x15dc44148c98946 0x2856169885c9407)) (q (w 0x108c18a84810e36 0xffc21388f30852 0xb4416784a3133e 0x168c08848c99192) (w 0x14c33c8ad10223 0xc0431a896d03ae 0x240c3eb87910f42 0x5e418a82d504e2)))))) (q (q (q (q (q (w 0x128c4cf843f01aa 0x14e24084550806 0x225444885a51035 0x2a1433c82d31132) (w 0x2e5c0f142d58352 0x267c0bc805305aa 0x11542c484810946 0x23cc21484231106)) (q (w 0x232407a83ff084e 0x10041de83bb05a2 0xb46272879080a7 0x128c4cf80530011) (w 0x2d400d4053816a 0x27640b342d580a6 0x139c0bf8c4100a2 0x11c0258166862b))) (q (q (w 0x5fc2b98314877b 0x315c234846f0906 0x213218ac90717b2 0xb4240dc8850bba) (w 0xb4c40d85730322 0x26bc60482cf0cf2 0x5e43b4896104aa 0xc54001843f01aa)) (q (w 0xd0c62b8bd91682 0x14c53a84690902 0xb540268399016a 0x19e60c883bc809b) (w 0x1b6c4a9850510b5 0x2f12464c49109ca 0x23241de818f00d6 0x5e41cc804d105a)))) (q (q (q (w 0x2d0418a843f01aa 0x29d4234848318ae 0x100405a805305aa 0x1d52026c2d5120e) (w 0xd2421f805382f2 0x13425380d510b2 0xb560c7872a809b 0x1094201847b16d5)) (q (w 0x5e418ac9030f42 0x40c00f8b8488f7 0x219a395c04d016a 0x2112464c85d1722) (w 0x92c1e24903939e 0x40c00f80030802 0x11a41a2846f009a 0x22da237c0b50e56))) (q (q (w 0x266420084030732 0x42a395c51d003e 0x212a085c46f016a 0x1cac29588070fc2) (w 0x5e43c888d511ae 0x35440d800b01aa 0xe643e984030d0e 0x42c07d84a70802)) (q (w 0x10fc23780b5009a 0x1cac08588828e57 0x269423784a71346 0x1002085c46f094e) (w 0x1cae287846f094e 0x1cac3f0c4a707ad 0x27e412a481b88de 0x241e5b084fe916f))))) (q (q (q (q (w 0x30943a789f904a1 0x177442d49998b12 0x27e45ed45dd908a 0x26664cc81d1139f) (w 0x1b820e8cc2503a1 0x26340f181a71a96 0x740e8861f037a 0x7445f882d083a3)) (q (w 0x260c200804b05aa 0x7407d83ff1332 0x13406a81791806 0x42c2c480b50a82) (w 0x129c4b4847f0906 0x76395846f0946 0x12e0bf83bd17e1 0x74619e82d50921))) (q (q (w 0x3192168c3bd0801 0x139440e85010672 0x7440bf883305a2 0x1b243b289d902f2) (w 0x3ec45b882d0ebe 0x10fc06a81790006 0x25a423f8483016a 0x7439584a3094e)) (q (w 0x746026810b08de 0x74408587e108dd 0x90c4b441d18e56 0x1cac23784a3094e) (w 0x260448342438216 0x1d940bf82d1103a 0x1a32168c1790ebe 0x14060bc898111f6)))) (q (q (q (w 0x1ac28082d50fcd 0x20b416887910262 0x90c001861f01f6 0x11fc00e8c2103a2) (w 0x5e44b485890906 0x13405a843f01aa 0x11bc39584a70946 0x746115801d8216)) (q (w 0x20b2121c10f1c05 0x1d7c364833d139e 0x2d6a168c00302f2 0xb441c8838d0c7a) (w 0x7441ff845511e6 0x74085872b01aa 0x746026846f094e 0x7422a88f31881))) (q (q (w 0xd1a168c1d108de 0xfec1d980471bf2 0x7422a82d11882 0xc07d846f094e) (w 0x1340e8817f016a 0x1cac08587e0803b 0xe5a00ec46f003a 0x952085c45302ae)) (q (w 0x30820e8c4010bc6 0x297418a42d18bbe 0x12040e8882d05a2 0xcdc20f8157084a) (w 0x206c4d283ff0802 0x11bc2538179177a 0x309423d41d1803a 0x11544d1882d0b12))))))) (q (q (q (q (q (q (w 0x129c1ff800302ae 0x11bc00e804d03a2 0xc5632f846e85a3 0x11fc44681130ae5) (w 0xc540ab845308aa 0x7423784a305a2 0x1340e8800301f6 0x19e420042d1816a)) (q (w 0x187c2ee43158306 0x15cc08986e103c6 0x120c2408589062a 0x55c21289ed08aa) (w 0xffc1cc841f084e 0xb444d184010216 0x740e8800301f6 0x13423784a3094e))) (q (q (w 0x7605a843f01aa 0x136400810d10cd 0x2d6234846b03d1 0x21844318aa31089) (w 0x23a2085c81710ba 0x12a2086c4a509ae 0x161432141d1803a 0x11b405f42d18496)) (q (w 0x164717816a862b 0xd1429c8314867b 0xe5e0658164871b 0x125a1d9c2610dbd) (w 0xfee0d282ef1a22 0x3902234c4a11875 0x2c64237ca97003a 0xc1c522447b96e2)))) (q (q (q (w 0x2c340a481688947 0x129e26d846e894b 0x11bc1b383371631 0x106620c89da8a03) (w 0x177623788b1125d 0x2ff433482df1835 0x30bc25a89a30b46 0x177e0e2836708de)) (q (w 0xd9c23784d311d1 0xfec3f581a689a7 0xdbe250836e87f7 0x2b7231ec0d71a11) (w 0x1cc31e817d027a 0x217440088830992 0x13260bc866711ea 0x172c0bc871d0f29))) (q (q (w 0x197e3ad86208c87 0x163c31a8349095d 0x199e118826e895f 0x19e647b8d47039d) (w 0x118c259835d11c9 0x1b7e22b8b688d1b 0x29aa395c0a70935 0x219c42d88610c8e)) (q (w 0xd9c3cd88588fc3 0x3dc5df47eb8692 0x216c28e895e9037 0x354473481d90ba) (w 0x4f40088ac8916f 0x1e443aa84bb0072 0x198a3aac4471742 0x16ae2d5858f06f2))))) (q (q (q (q (w 0x141401c8ae90e51 0x130425c8a0109fe 0x5e43af4907888e 0x24be25f856a8ebf) (w 0x14624afc17911ad 0x211c20480731b22 0xa6246bc17911ae 0x5e42ae851906f2)) (q (w 0x26666998d588abb 0x5e4162893f02f9 0x24fe0bc89fe858b 0x268e23784e303c5) (w 0x6445fb81eb0251 0x1fa20c8c0c109ba 0x5e447f41eb9196 0x23fe02f894c9197))) (q (q (w 0xfc60bc83f1132d 0x211a4d2c57d1145 0x5e419d484782f2 0x273e26e84ac8677) (w 0x2572064c0c917dd 0x5e4570495d8692 0x1e460bc879093b3 0x27b607682931291)) (q (w 0x91a4ffc0ef0959 0x5e40be424782f2 0xb1e0bc82c682fb 0xb22161c1790585) (w 0x5e44f842c982f2 0x27de0bc89f693e3 0x1e12463c179118d 0x5e43e8478582f2)))) (q (q (q (w 0x1f5e0bc87d68fa3 0x24323ecc1790fb1 0x5e43ed490d82f2 0x23c60bc88f08fb7) (w 0x2a6a470c17911c1 0x5e446a4a0182f2 0x15360bc854c91ab 0x28ea51ec1791479)) (q (w 0x5e45654a3b82f2 0x20de0bc883694d7 0x2b5a2a3c1790a8d 0x5e40c44a7582f2) (w 0x22b60bc88ac8313 0x26f231bc1790c6d 0x5e435849bd82f2 0x2a160bc8b588d63))) (q (q (w 0x12424fdc17913f5 0x5e45fa449182f2 0x1a9e0bc86a6952f 0xd2a508c1791421) (w 0x5e43ca434b82f2 0x1d9e0bc87668f2b 0x4524cbc179132d 0x5e402d411582f2)) (q (w 0x102e0bc840a80b7 0xca23b0c1790ec1 0x5e4218432982f2 0x1f760bc87dc8863) (w 0x46a368c1790da1 0x5e44b2411b82f2 0x18ae0bc862a92cb 0xc23aec1790eb9)))))) (q (q (q (q (q (w 0x5e45db403182f2 0xa660bc82989537 0x2e423b9c1790ee5 0x5e41144aa382f2) (w 0x1f260bc87c88453 0x2322153c179054d 0x5e40f648c982f2 0x1c9e0bc872683db)) (q (w 0x2e82188c1790621 0x5e42a84aa782f2 0x1a4e0bc86928aa3 0xf0a488c1791221) (w 0x5e444b43c382f2 0x23f60bc88fc912f 0x298a009c1790025 0x5e42fc4a6382f2))) (q (q (w 0x1dde0bc87768bf3 0x1d523f0c1790fc1 0x305c567417982f2 0x2b2e09887908eab) (w 0x367a18ac31518ad 0x2d3c5124ad19b8e 0xe240494ad788de 0x12d43898e3c8713)) (q (w 0x23542b586170b82 0x1d7c48f885d1192 0x1ef420188591882 0xeec52188b507fa) (w 0x1ad256ec2e903d2 0x2b861dd80030926 0x61e62081870305 0x2c4625a856b10b9)))) (q (q (q (w 0x2d663c88c431099 0x2d645b0c5c111a9 0x247c58884ad01aa 0x23643f784530ebe) (w 0xff420189a108a6 0x21644ee82e91486 0x1a241dd8add15c2 0x27760d488ba8fdf)) (q (w 0x258412a83490c0e 0x1fbc0f483bb0802 0x1a144304add8092 0x20b44228b7915c3) (w 0x2b76098890315ba 0x21841fe84031475 0x81c366425d84ba 0x25840e28d5f14e2))) (q (q (w 0x29c6560826e8d9b 0xf0c560c133157d 0x29c412981a9054e 0xa9e1a481f3040e) (w 0x13c4d78b3704a1 0xeec20086cd054e 0xa9e0f486850b12 0xa9c416825d10c5)) (q (w 0x1a1448187ef0776 0x2d8442e42a795ba 0xeec1fe8403084e 0x1ad2153c2a70c52) (w 0x2172366c3bb0006 0x114c6cc8a5b03ae 0x18cc0e286cd08d2 0x22d446c8b0d003a))))) (q (q (q (q (w 0x7a41dd80030802 0x2362234c2a70fde 0x265256ec3bb1816 0x7a40018add003a) (w 0x329c2cd49958d9a 0x2b761af8b1b07f2 0x204212ec25d1059 0x19cc12e8a0905aa)) (q (w 0x10041a485990932 0x1f3c319848308fa 0x2c3421f801d08d6 0x1d7c3ab8add11b2) (w 0x1a142c4880f10c6 0x7a41dd800710b2 0xa9c2348995029a 0x11a44ca87bd0fde))) (q (q (w 0x97634483bb054e 0x2114153cb011065 0xc0248bda88d3 0x11ae12e83bb0f7a) (w 0x22c453f8a8110cd 0x236428a89030a2e 0x22d44d0861908a6 0x11ac30f81e907fa)) (q (w 0x11ae1dd87bd04ba 0x1e8443189d110c1 0xff4201846b05ce 0x11ae12b83bb0d0a) (w 0x1a1423589dd04a5 0x1ef4200834903d2 0x28b4094446b8776 0x29623e8483014a)))) (q (q (q (w 0x534098890308d1 0x18ce12e81e902a2 0x260c21e80b50a29 0x11ac1dd83fd000e) (w 0x2fac3e640b58c66 0x2e2441947cf84a6 0x3a442147ef8e2a 0x21643ac8499093e)) (q (w 0xb7c09589ba8eb3 0x11f438987590fde 0x2364068843f003a 0x277c2ce80690352) (w 0xd240d387cf0c32 0x162412e88590802 0xff44d0868503d2 0x11ac35a86e30066))) (q (q (w 0xba45218003116a 0x2502034c3bb0c66 0x13a034c06904c6 0x285a23ec2070466) (w 0x13e23e804f135e 0x42a389c8b11a59 0x2f4c15981651446 0x40c38980670cee)) (q (w 0x23cc047808d0cae 0x16ec593826f1942 0x114124859d1abe 0x100c003847d009e) (w 0x1a2400186b507fa 0x7a42c4825d08d6 0x1a431986850776 0x395c6ff8bf0809f)))))))) (q (q (q (q (q (q (q (w 0x1a0c4cb406782fe 0x2c3406882d50ffa 0x23cc033810b10b2 0x100c1a488b51942) (w 0x1a4344868507fa 0x6f4200825d17d6 0x1ad40038253143a 0x944022800308d6)) (q (w 0x1161dd8633009e 0x20cc027c0e900a5 0x2d43618515087e 0x21643198069008a) (w 0x100445a834908d6 0xb74022c25d0776 0x207c58e884c80cf 0x2fc446a40699572))) (q (q (w 0x100c17387c700d2 0x236428b86c307fa 0xba41dd86890a2a 0x1424034c68500ce) (w 0x1ff416a8bf0816b 0x120c2298859093e 0x10041fe834911e6 0xeec3af8757016a)) (q (w 0x1a421f806704ba 0x38b4088873a816b 0x162446a8aa3104a 0x20ea068c2e70f42) (w 0x1ff416a80d101d2 0x1d5c42c86cd093e 0x1d7c389848308a6 0xff41a4840311e6)))) (q (q (q (w 0xba412e83bb0802 0x10fc342804500ce 0x1a405a850900d2 0x19c1dd8ca080d3) (w 0x7a41dd88b500d2 0x1f8c47087f080cf 0xd240f4806b0fe6 0x9741dd82e90802)) (q (w 0x1a6022882d0d0a 0x1e5439e85eb0751 0x34f441886bf1936 0x38c63a883f1082) (w 0x2d6543878f01d2 0x1b2c0a681310669 0x97403381510eea 0x346022882d0d0a))) (q (q (w 0x1afc2d3873911c1 0x214c42783e10366 0x38443081038bb6 0x1e0400680b501a2) (w 0xfb40f487d70f22 0x20b4098803709ee 0x5443428069008a 0xb2205ac25d00ce)) (q (w 0x1d40d9810304fa 0x1c5419c884f10a2 0x5d43eb87810eea 0x20cc0f486cd0926) (w 0xfb43428069016a 0x114416825d006e 0x1a603381510262 0x1f940c284271099))))) (q (q (q (q (w 0x4c419c806b102a 0x20b40a683fd02a2 0x216441980e9008a 0x19c1dd80690f7a) (w 0x2afa05ac1e904ba 0x34f44098831064e 0x4c402289d9105a 0x216405a8151029a)) (q (w 0x19c1dd80690f7a 0x1bea022c68504ba 0xe8467985d1044a 0x1a60e28ac280cf) (w 0x15d205ac7570ebd 0x1e407e40d1925a 0x94c59582da8207 0x70c0018c5918c6))) (q (q (w 0x42e0e188f705b6 0x205c25a8a090fcd 0x217c5108a1100da 0x211400d885701fa) (w 0x23d442c80050006 0x3e406a823f0eea 0x4460e188f70216 0x200443384c5132d)) (q (w 0x2ee448580fd19b2 0x4440bf82831446 0x3c400f80d5047e 0x42e08580f910b2) (w 0x2532088c3a51715 0x21620c2c6010196 0x10ac34e422591ce 0x27ac430425d864a)))) (q (q (q (w 0xba6134886285bb 0x1d9a193cb730179 0x14743a943358bd2 0xeee28b833a8753) (w 0x20b21f0c1a911c1 0x2c6453c446b9836 0xe4c30e447d8b22 0x2c646f343938b66)) (q (w 0x36c16245098b22 0x142415a847c8b77 0xb9617285ba856b 0xb92284c9e71835) (w 0x254441642e584f6 0x35e06b86bc8b77 0x21122edc7511059 0x146230ec85b0286))) (q (q (w 0xfd400883790d66 0xfd6039813d09fa 0x252a27ec51d0d4d 0x1cc6c888d7098e) (w 0x1a0e1908b008c67 0x2f4a130c2611881 0x151a35ec0f3004a 0x1adc39b45478c8a)) (q (w 0xce619c852c8d9b 0x11ba296c27b0ec1 0xa2086c8e7021a 0x242014c4e101e6) (w 0x262a04cc09907c6 0x1741a381a706ca 0x15dc620436580be 0x2f32389c17f0ede)))))) (q (q (q (q (q (w 0x220c1418579004e 0x280a013c17f0e26 0x584014471382fe 0xd92014c579179a) (w 0x1af40968127019a 0x3cc0148c41004a 0x9e0bf80270e26 0x5fc013857717e1)) (q (w 0x31040128dec804f 0x5fc26e88c517e2 0x10d41414027804e 0x220c0b0ca230053) (w 0x15ca013c02706cb 0x31040c184dd179a 0x9c1c7817f0506 0x220c21a8a22871f))) (q (q (w 0xe3e1c780250e27 0x94c12a81e51c39 0x2f3418a84aa8e6f 0x3340ab85730a6a) (w 0x3cc0938027000a 0xe3c0bf816109ba 0xc540698572862b 0x3cc26e8bd3024e)) (q (w 0xe3c002817f02c2 0x11b4115815881a7 0x140018aaf0a22 0x69c11883e31496) (w 0x26435e812d03ca 0x49c06686af068e 0x2fc4441838f01e6 0x34c0bf8c41004e)))) (q (q (q (w 0x1abc5258347071a 0x49c06688f3000a 0x220c1c7817f01e6 0x9c0698c4117e2) (w 0x69c1328dd0824f 0x220c0bf81250196 0x2caa18acc4117e2 0x26411883150562)) (q (w 0x2314079838f02fe 0x220c09384d711e6 0x26601380d31882 0xc560698aed1105) (w 0x295a1c6c9bd10b9 0x21841d0875f0eca 0x12cc21f846d0496 0x216c1c6885f06da))) (q (q (w 0x12d407980050d12 0x1d6c43184e310ce 0x310426b88f310ae 0x23141f1817f0132) (w 0x220c0938bf1004e 0x14b442240f381a6 0xc540e4843f1066 0x217c2d1836d0b3e)) (q (w 0x1edc323838d0cc6 0x3cc0ac81e905ce 0xf8c42b88630132 0x2314433875b11e6) (w 0x12d445884e309ae 0x220c5f88c41024e 0x5fc001802701a6 0x5ac1908228804f))))) (q (q (q (q (w 0x144342814d10c2 0x2666208bf102fe 0x34e23081490a29 0x168c08f8df311e1) (w 0x219c271891d0dc2 0x8e432f88630132 0x32c5378823065e 0x218416a8dff02d6)) (q (w 0x240288685029a 0x9c0bf81e901a6 0x34e6208bf11106 0x1eb418683210309) (w 0x312c4168a3503e6 0x5fc13d87750d96 0x9c0048051108a 0x3104441802d17e2))) (q (q (w 0x3d4489809281e7 0x1440bf80f31066 0x31044418b0d005a 0x534069804516a6) (w 0x3ce5f880270012 0x30458688c51689 0x34c29c80f301de 0x34e6208bf11106)) (q (w 0xb540b580cb1045 0x28ec43140f380a2 0x100c3ad8257023f 0xd1c01680930122) (w 0xefc1da8dff10c2 0x2fc4441817f00a2 0xb455e40919882 0x552093c539161a)))) (q (q (q (w 0x2b1409381690556 0x24400480c108c2 0x2fc4441802702fe 0x2fc406989231882) (w 0x5fc3874091804e 0x24401480910a6a 0xff2014c0910e8a 0x79c01a409191e6)) (q (w 0x15da069c093012e 0x2f5c416412782fe 0x1b5421a8216829b 0x61614c886082ab) (w 0x59a0e4c4550951 0x2241a383df195e 0x3bc0bf8bf7168a 0x40c23440898182))) (q (q (w 0x61612581848473 0x9c1a483710472 0x187442b885b0806 0x5bc19084e10052) (w 0x5fc46283e31162 0x5545f888830182 0xf8c0b380b90966 0x30404488c51162)) (q (w 0x2fc4441817f01de 0x1f42044c1551882 0xa442e885b0a3a 0x310442b875b10c6) (w 0xb2211cc155096a 0xa8438a820303a6 0xc4411187750532 0x11a413d833915fa))))))) (q (q (q (q (w 0x12b406a80f51066 0x614014861d08da 0x211444184030692 0xdc014885710b6) (w 0x9c0aa80890012 0x14744fd40898472 0xa430e885d10b6 0x8e4254843f02aa)) (q (w 0x321c02140898112 0xa45f8817f000e 0x2422b89a6830b 0x2b942348321030a) (w 0xa430e802706e2 0x33426b83450686 0x33c20c2cbf11106 0x1594433844d0996))) (q (q (w 0x145c4e5856f0a06 0x11a2101c91f10b6 0x15bc21f84ad01ea 0xc8428e88451106) (w 0x217442d817f0086 0x8e65f880290c3a 0x211411c82030ebd 0x305c014861d10ba)) (q (w 0x11c442b818512f2 0x2fc444180cd09ae 0x2a4c1908546830b 0x2fc22a89790086) (w 0x135c0668439030a 0x21740448343068a 0x5544418bf110b6 0x226201802902fe)))) (q (q (q (w 0x132c47885f30755 0x74c4a341558b4a 0x232c164829b030b 0x194c1688271052a) (w 0x159412e815510ce 0x25143d08715144e 0x1dd43b2891f1252 0x20cc3af8a8705ce)) (q (w 0x2bd407a851d006e 0x11545c1897901aa 0x216c42283ed0806 0x217c4798471020a) (w 0x218c014861d10ba 0x220c20e88c508de 0x5560448c410852 0x18ac19088d30085))) (q (q (w 0x21140bf89790a3a 0x2fc444180cd10b6 0x80e014861d10ba 0x1f8451383991905) (w 0x179c0f9885d10b6 0x16944198c4715fa 0x1d94101886703ae 0x554173875f0f42)) (q (w 0x9c42e861d10c6 0x10a442284030052 0x11bc42f88f30846 0x220c620841d118a) (w 0x1558112 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,767611684168065468537604784168),(10,6937391256114866212516770131591240),(11,7261360160768925175141195976376392),(12,126455515504777),(13,963884131992879242),(14,14161666199),(17,1612416773058781282),(19,14429511713),(20,120410953170977),(23,72845750544066088493457553),(24,508965585724825647),(33,544759510679549847462585991314),(34,14698537099),(37,8265132248550264102945),(38,9150269655536751730710),(39,47834259308599),(41,47834259308566),(42,936862535705043083),(43,50031738748950),(45,6789226010846232313882),(51,60149737269758787654810196241998233606),(52,9187564043223428407471),(55,75264524615084520771281096),(67,71334740848004539675189385),(68,968388832675708961),(69,63173310847859545213141137),(72,116562125734033),(74,1941675),(76,554663636600229138920576524321),(79,9150643506538129285217),(82,527426234951974958342899630214),(83,28110587807869520008265734),(85,1035928528602734689),(90,343),(95,995415378846400626),(100,4462657536921223530864991035064458),(104,123709018464416),(105,62871522038249713900290182),(107,1823971594523983878),(111,12618117929805699014681),(121,4462590679998852837931399955751051),(126,15503646766),(127,117659959230615),(128,13577312604388663763017),(129,15503646799),(131,136901614207129),(133,1058469619772547207),(134,127008023109785),(136,13355924648407215857675),(138,436899197472956448),(141,554663031952743786333545431062),(142,604180330333784201347477020825),(143,131948576636976),(147,123709555343393),(155,616566985978867816384903127154),(156,114860719424477891580616733),(162,27202970889757340920266758),(166,132502560841774),(169,119857237680263),(170,1008924528058253345),(171,123709286916303),(172,544759510679549847462585925770),(173,1085496714893582504),(174,12766061192959392145434),(176,123709487775777),(177,121508719665298),(185,109412029908202684592807978),(188,284757040223115861970487869462),(189,933978),(190,157232310468630),(192,1288077326143430681),(193,10470162465),(194,4427475311459307937816),(195,16174415905),(196,53332421566489),(198,8634058125025498710151),(200,68010010214469245141696659),(204,67707520536671003989860488),(207,222104838832168),(208,9187564043226246914162),(214,31131758528153741401669642),(215,13208413748962376736809),(218,27506272499037494252404765),(223,544999334170386520),(228,972895731307823218),(229,8523413684433464967302),(230,109416273159295822887477290),(232,972895730905170071),(235,9150666050926625734753),(237,1612345298024603689),(238,100617193595030),(239,101716571013289),(241,74962256293718162583183475),(244,1794162),(245,10588976087196683132960),(246,544998783340470301),(247,128102769434758),(248,8892371075658583056529),(250,11585361481452877209647),(251,32340684347767820887670790),(260,127005874872366),(262,8892389092256384262289),(267,12483526689),(268,66498779238556251163148428),(269,75264266383184935540662386),(270,75264524655616365983866994),(271,34759827421229969580310534),(274,127007485771862),(276,544998784414605372),(277,1532018),(278,1053962173464789063),(279,108203325485551235583762470),(283,1040455770481967273),(285,1080994218401595537),(286,3506223),(289,515031419168469552435939123339),(291,1360113478899417126),(293,1925234),(294,8892172917275381571719),(295,96768433111086),(300,1040451923734741107),(301,4169198374780171288594),(304,1008903635055517729),(309,6937153602761000305435512970862614),(313,846825948315481241548315213846),(316,128657491705971),(321,10201727009),(322,9187564043223428407410),(323,8892371076209278574706),(324,100617462112370),(326,9003029039695694815346),(327,9187496482082192269426),(328,1121523865665069209),(329,100617327632498),(331,819754100241612915),(332,481935193277063238),(339,819718358127042586),(346,9187564043225575891120),(353,1396146674501828646),(354,2066283061724913549334),(355,1396146674501730326),(356,1396146124410372118),(358,1121523865665241272),(360,1099004767009914994),(361,1117019163707097185),(362,66496713050082214595928203),(364,72845861093901949281116299),(366,128655343083563),(370,36574249060222102464053273),(371,413),(372,97318524297328),(376,1121528813870252205),(381,7896138809287613046923),(382,136351858450599),(383,136351858475160),(384,3449203),(389,481935193209544730),(391,1414163272303001626),(392,517946396499173398),(393,11585037213481465954351),(403,4422102624257213091369524367876211),(404,65894057930196371574030368),(409,1414162722278776874),(410,508965587872505898),(411,13893214406),(413,517964540790104090),(414,61964384996721368115658891),(415,220457719136328),(421,517972787127312463),(422,1085496716705276043),(425,109412029935226482185691215),(426,12765664862997775466522),(429,827042477460455760500823244872),(432,1859771),(433,8523377665534265466995),(434,14429650977),(439,65894464010804413272228039),(447,123709756219537),(450,121510599196879),(452,7674750867600420511884),(453,136903225057395),(454,8264686342706110857295),(456,1040449725651345608),(457,9187564043223495475315),(458,1925210),(459,56826191963904516446953612),(468,34760196392146838866886678),(470,56831271429371022594851252093598687308),(472,117661637206151),(473,8707705472140105195665),(476,7932937721842857205875),(477,995358745675096090),(478,8117481711128026448011),(480,100065759387671),(481,70730646787462470421659686),(484,1630361895557537869),(486,132505043869767),(489,15200626076826045120544),(490,120408805597319),(491,1053962173465280650),(493,1085496168627699919),(496,752164366870962246),(499,132506252337312),(500,8634112154473709068347),(504,3579064714900919287830),(505,12766687180113188610067),(506,826973266125263952599805714459),(507,66499000698579723998519450),(509,1121499123834781831),(515,1837530776011939919),(517,7895909108658951815200),(522,12987016787981905428497),(523,29017319088589939268976656),(524,8670983143871089336518),(528,1121528814205788361),(533,1414190210337841178),(534,118207970197537),(536,3394610782210772647958),(538,123709487816849),(541,594279228978066643760893263987),(542,8855446083207043825808),(554,118211795902578),(556,120410819158130),(558,117112149532786),(559,8486439136440018600103),(561,118211661160562),(562,120410684416114),(563,981902380739747955),(564,837769593967050778),(565,1040432681274490926),(566,981901281160478835),(567,127008090284239),(569,104580127140965141401460814),(573,1121528813870309583),(574,9187577559523090161840),(580,66498926925102680015872140),(582,136904768463029),(584,10552519497145680920598),(587,1121499123901980838),(588,1540279456911474758),(589,1540279456911474710),(590,1540279456911376406),(591,1540278906820018198),(593,93694961028354603122876443),(594,66196068168295132548989075),(595,1121523315909517519),(599,61484056442545548688442607980019204146),(609,8523382168583667310797),(612,123155503603791),(614,9187523502580377649304),(616,36271058496239748084465688),(617,127008694264015),(626,119859250954267),(627,10469916705),(629,123709286916175),(630,123708950945945),(632,1121523314298642585),(633,1117015867454570701),(637,114856808354500720858873916),(638,544998784078979163),(639,1558296054712647754),(640,136904701567183),(641,1558296054712582170),(642,1558295504352788506),(643,75264524642109967228846195),(644,1040432131384664214),(645,121510196109427),(652,1747449987975569480),(653,481917599413059631),(655,1121528812863561843),(660,1837521980522823709),(664,9187564044875514732751),(665,1121528813467689120),(669,9187564044875917295823),(670,1121520016233332893),(672,1103501769634365555),(673,1585329197751664657),(674,569518312498392242719450267763),(676,1585320400987529296),(677,12987052816778924777545),(678,3579082725447983906838),(679,856757874586225719177231654945),(680,299616249703458678612812840966),(681,13893034119),(682,12765664862997775097882),(683,1540294300318351379),(684,1657386792259280973),(686,117269752542751101043810383),(690,1585320401323098192),(691,1585320401323098144),(692,1585320401323032608),(693,1585320401054597152),(695,1558296054712647739),(703,33853944816855327812714540),(705,71032952232058840738758770),(707,569517102945257196904988704902),(708,15705333875),(712,1121528813870227632),(714,9150638968851158327395),(725,113652235457531251960594505),(726,1053944579668435079),(727,36271648864101102147436584),(728,891425031574052344718489616454),(730,1085494517279613073),(731,108207494967663784778072111),(733,127005875372078),(735,1121528812326477993),(736,10469777501),(737,8634044614227690414194),(739,9187491979034602627275),(740,9150666051479267508390),(742,126034796857422979273547858),(747,12470512455318239862802),(749,129204227285038),(750,1040453024387555530),(751,931001942457872475973588738169),(752,66527433523256),(761,1657386792259428429),(763,1711418441103540269),(764,4243161012352003268634),(766,9187564045425672847533),(768,98967926202513),(770,596757828733772546724802691217),(771,8855495627750747005067),(774,123709085573136),(775,1657386792527921200),(776,1657386792527724592),(777,111834272426527470155358258),(778,208923115028540),(779,9187564043225978699891),(781,12765664863547799822362),(782,14631256091),(783,1035930730847658123),(785,8892267506062165672111),(786,1121515066619011186),(788,13892812833),(790,108203104070562660382826534),(793,2454411749915450809180565459435543),(795,63779258589276),(796,9187564043225575850098),(797,1121514517198987417),(798,224851805790218),(799,15235178610),(800,1179727),(801,1035891143395065898),(807,8043748803868984664179),(808,36272091640008665385730100),(809,136905641074802),(810,136905640812658),(812,136355885252723),(813,136355884990579),(814,134704402956403),(817,1693419988130267224),(818,1693419988130267192),(819,1080967826297389200),(820,1693419987324829752),(822,103367400792108542871592982),(823,75264229494199290384801945),(824,9187564045425673248975),(828,8671005645374336917638),(830,9187577545777181294761),(831,1121520016569049241),(832,1085495067438080145),(833,851243555451494426),(837,10200997911),(838,8486470658337264525426),(841,62129588371516),(843,940869492838205937824014409800),(844,208914994790460),(845,208914994659388),(846,208914457788476),(847,114363102093451),(848,131953543487632),(849,8302003222002040750194),(850,6368825186185023938097789209231366),(851,66528171884636),(852,4462667441652123926058495919726737),(853,53332421509152),(854,13577348635934797389872),(856,508960090113040416),(857,213856219643910),(858,1035945575932575878),(859,216055242899462),(860,218254266155014),(861,213308745809960),(863,224851335921670),(864,224853617901608),(865,123709890977992),(866,3449143),(867,6863013050369298194547),(868,3514655),(869,3547451),(870,179771359182854),(872,544988887333396560),(873,1711431636585504828),(874,1687696),(875,1053968764427460658),(876,8302016736099458162803),(879,64987621918987124745617555),(880,1121530462063755417),(881,132506654728361),(882,2103172047373022330904),(883,218256548134952),(884,11812552750),(885,9187564032779745624237),(886,3187015),(887,8560329705974331482318),(889,162179173138438),(890,3350823),(891,3186987),(892,297137346941367964621597106216),(893,17531121683048928624328710),(894,1540297598853333017),(895,3547439),(896,1918682085339255078928),(898,3186995),(899,9150593984536695742522),(901,3088695),(904,113643491678320666228826199),(905,118207701721121),(906,3547447),(907,7932924208295196278922),(909,9187577558973267247304),(910,128658296430691),(911,129204361674891),(913,1711434386572542012),(914,1425487),(915,517976086736068650),(916,3099395317538511470598),(917,56826383301802037027020098710056026118),(918,27506272503542194532073478),(919,3318099),(920,222656742391880),(921,224306009833544),(922,1288077325875019802),(923,101716906598566),(927,32342160285472444838887483),(928,3481935),(929,3514703),(931,2454453841690544221455374980022290),(933,3394610777814538125334),(935,8892371099301170503857),(936,129204361732241),(938,6107578397),(939,3514711),(941,132505379938449),(942,255044967901613269402349912070),(943,428),(944,63779392602162),(945,1085497266461343889),(946,3514715),(948,64685206127272410331078795),(950,995411530085949640),(952,213858971246598),(953,544998783407841367),(954,432),(955,8264961050187745640480),(958,132506251927705),(959,1585320401255989280),(960,3449191),(961,11585073225236054728730),(962,3357699279667998572614),(964,59485386977857125768675234441385836614),(965,1121530463808970936),(966,36574249303445074409619530),(967,3416427),(968,2147696662),(969,72845344589573134576918664),(970,58830449360938),(971,7018540696129529389610611375349786),(972,8523413693780991590574),(973,48384350666807),(974,33853944816845430664527933),(975,12618090910408166268998),(977,55616380669045303061651592),(978,3481963),(979,118761349890134),(980,1040451924674601105),(981,986406529787338887),(982,6494024117452704669832),(983,950359589014364275),(984,8486488680436113793171),(985,121510599155912),(986,13577312603838975057999),(988,130306356666570),(989,945838393240854617),(991,9187564045425270448288),(992,1121520016703488160),(993,74962293200719307437859016),(994,114860719424482289627127837),(996,981870488794849340),(997,114363102503051),(998,1085496168627437740),(1000,508960090381549647),(1001,118211460325511),(1002,13208949747138566045766),(1003,420),(1004,424),(1005,4243215057748501389391),(1006,70730425516595134570651674),(1007,1049465170840576134),(1012,12987052816778924843040),(1013,1040445326731444279),(1018,1035927976699158551),(1019,1085495068377948360),(1020,12765664862997775073291),(1021,8486475169637500330190),(1022,117659959230487),(1026,1630414673122517034),(1029,708171223601909577270332014624),(1030,111829881547431942942285874),(1031,8523413677836462268531),(1037,8523382168583600005267),(1038,8265123178124660703258),(1040,1693419988063158360),(1041,103916332548273),(1043,10551947470167238508569),(1044,68007981018575742270840969),(1045,8670983143871089336523),(1047,1121498023584923801),(1051,26391433527334),(1057,9150593984536427307062),(1059,53332488683552),(1060,1053944579131260967),(1074,5030631862445638813233890301206625),(1082,7505070978810781986970028349177906),(1088,968376736571383955),(1089,15033630753),(1094,9187460449436949430387),(1099,30239925518358),(1103,11812519982),(1106,1040449725517127703),(1108,100617461899411),(1110,8855473049823051710520),(1111,100949475365906288218857546),(1113,1532010),(1115,127008023109655),(1116,9150621011627119288416),(1117,1053968764359983142),(1118,113813212446865),(1119,3449209),(1120,1008908577555570715),(1121,13208386729564038815782),(1122,119311441690777),(1123,3579064711049474424854),(1124,1117015858729320480),(1126,4169446096402129739835),(1127,9150666051479267770566),(1128,12987016787981637378080),(1129,75264487744115471537471603),(1130,53332488618016),(1131,29319808829436374234169367),(1133,108207753199583165714063458),(1134,4464639049123836264488),(1135,3481959),(1136,517972787932479526),(1137,4243233075995502854223),(1138,8486470661086043594866),(1139,127008023109782),(1140,119311240388806),(1141,136904298930380),(1142,123708950913169),(1143,132502896615594),(1144,62129588469840),(1145,116562259992721),(1146,3547423),(1148,1035949424760234190),(1149,13893156945),(1150,1117024664687632444),(1151,61964384938171274156474513),(1152,13960339527),(1153,12483526717),(1154,118761685672083),(1155,471006293541859169428238257925715126272006),(1156,103371201177185291808202822),(1157,123708951281809),(1158,481935743771099215),(1159,1711434386102509621),(1160,517973337956999210),(1162,981884784526180375),(1163,88521223381088),(1164,66497856869814173953056908),(1165,1121523864993988761),(1166,1121523865061326963),(1167,3514721),(1168,53332421574688),(1170,616564264862611900152912478359),(1171,1121528813870080169),(1172,3416379),(1173,102814874558598),(1175,12986944724889504055321),(1176,74961702814824861489430680),(1177,1085491219147604166),(1178,8486326530506415587462),(1179,3449175),(1180,34759975017706603835293718),(1181,103916399558813),(1182,12765628834200420999227),(1183,53332421525578),(1184,96768768712843),(1185,1040432131183337622),(1186,3416445),(1187,4427475311459307946008),(1188,1121496924475826326),(1189,213310893555784),(1191,9150670557827942711496),(1193,3416411),(1194,1121515066753458342),(1195,7018293144695921571928420030791706),(1196,1085491219214500000),(1197,127008023118031),(1198,1013423729370464327),(1199,53332220182560),(1200,127005875364010),(1201,132505983885488),(1202,50032745381907),(1203,12550070355),(1204,8043753311868605218931),(1205,13208413754460270542886),(1206,8634112177563386011744),(1207,1116992773346967574),(1208,1008926173768187931),(1209,102816149790859),(1210,968375087236817043),(1211,972895731307700371),(1212,118211795427475),(1213,74962293182675219765354664),(1214,842274297670213779),(1215,132505983983792),(1216,123159933321309),(1218,75264524655623515695136942),(1219,569518312461471699435135221875),(1220,1837521980254511180),(1222,102816082665617),(1223,9187564043225643262066),(1224,1918659564040838266886),(1225,3416435),(1227,48384350666774),(1228,6863017558367844589683),(1229,1666398390298755122),(1230,13651135613327402033207),(1231,972895730905047175),(1232,132505379938511),(1233,72544072590571531473723507),(1234,8855491060922825105507),(1236,123154966773807),(1237,32644945066126123295170586),(1238,12685009069),(1239,11745444009),(1240,9187564043226247241842),(1241,481918149437308975),(1242,108208048433055081740124230),(1243,1085491220020134095),(1244,1013430327178403985),(1245,136351656902713),(1247,12986944727088460570656),(1248,118211594215559),(1249,8523413693231168536710),(1250,616566985868164852638689968280),(1251,132506252378321),(1252,1013428127551529110),(1253,9187564043225978830963),(1254,123709555318944),(1255,1013428127752462486),(1256,1657386792460615728),(1257,119310837670039),(1258,9187564032777866510481),(1259,64986551913254707258335368),(1260,47832447057946),(1261,123709622509772),(1264,127557845295219),(1265,75264635128894884081246356),(1266,981902930294153331),(1268,136905573990569),(1270,1121496922798055538),(1271,9187519000082476769395),(1272,1288077324331466777),(1273,1711431637256331309),(1274,36573880323514957748928556),(1275,66528171720760),(1276,1053962173465280683),(1277,50583642456090),(1278,132505379922118),(1279,972895731106128019),(1280,63779392733266),(1282,1121520016703504534),(1283,8855450584058294812829),(1284,123709554925713),(1285,7505387856700126030729720984199195),(1286,73752592532275843088703636),(1287,1630365194696540234),(1288,463919145969901590),(1289,1121528813870252208),(1290,1117019166458962054),(1292,1085496168627806416),(1293,3383355),(1295,13577312604388730871887),(1296,1288061931168702486),(1297,10470228001),(1298,1040449725517127830),(1299,1558298803491651610),(1300,13960339531),(1301,9187460451637516640371),(1303,32039965665507386935296006),(1304,132505044328562),(1305,579425459663930110100767072390),(1306,7453250304037310570635),(1307,12987052816778052313120),(1308,1035925232752582790),(1309,62129588273200),(1310,7785513052),(1311,75264524655623515695079595),(1312,1117015867520909405),(1313,132506252337354),(1314,1396163716999209010),(1315,1013428677307007133),(1316,1085494518890553551),(1318,132503433502889),(1319,113813010128967),(1320,1121530462130856089),(1321,132505849684173),(1322,8486475169637500305608),(1324,8855486620552029077654),(1325,75264487744112722489966707),(1326,75264635363109005894017224),(1327,1121520017039089872),(1328,75264524642109967967109296),(1329,526981086296277024),(1330,10551947485560401297437),(1331,75264118786712700137881800),(1332,886401642377635721902182555727),(1333,517972787932512298),(1334,824255500577087585),(1336,594267440659900176538755268723),(1337,936862534430220454),(1338,436899196801646618),(1339,1040455772629491847),(1341,129206576603275),(1342,13892198475),(1343,1121523865396904051),(1344,66528171753532),(1345,134705007009907),(1346,119853277708320),(1347,416),(1348,1558296054712582203),(1349,132506923425997),(1350,75264118786712700272099528),(1351,1121530461929537689),(1352,4462635249165255837419295248351370),(1353,73752592536779443454320793),(1354,8265132239754171080737),(1355,544988887400505424),(1356,1121528814205984976),(1357,508965588275159088),(1358,224855966539786),(1359,1053928081825964123),(1360,1103500118286458995),(1361,544988887064903712),(1362,14832754893),(1363,517963990832963606),(1364,1013430326641533073),(1365,75263565195218960382132368),(1366,127558852591655),(1368,936836693155217457),(1369,9187564044875917402320),(1370,986407080079843475),(1371,70730646877534465519370282),(1373,75264487744095128089059443),(1374,64987289796530653948436616),(1376,32989308600349),(1378,64987511238522682488291475),(1379,1121530462063730841),(1380,30830486416546749686562822),(1381,10402136086),(1382,108203104088588605979287631),(1383,190221619183645),(1384,1121528813467205789),(1385,3099408830540040781834),(1386,14020070494803673833564),(1387,69823509831548701609443443),(1388,1085497268072366281),(1389,1085494518957662409),(1391,1121523315976626377),(1392,1794154),(1393,34458149440711615975153682),(1394,972895730301067417),(1395,34759827421231619116695558),(1396,1504253408134668358),(1397,123624987840968476690931730),(1399,972895729294188615),(1400,1630361895557636173),(1401,127008761258150),(1402,118207768879242),(1403,63475173277808086433841299),(1404,569518312498405754068289568883),(1405,225331384385924658206475477010),(1406,517946396431958042),(1407,968382784086392978),(1408,517946946456313882),(1409,1085496168560730313),(1410,118761684885527),(1411,1666466566462398514),(1412,1085494516071653521),(1413,1085494515534741673),(1414,121510733349021),(1415,9150593986729276547159),(1417,409860005374984217),(1418,12987016787981905813536),(1419,1121528814004502732),(1420,136903762043084),(1421,1121523315976560841),(1422,1711427238203187229),(1423,8560329705974532849870),(1424,136903761952921),(1425,6863017558368448749683),(1426,931003755957250835508787839064),(1428,981897974974750798),(1430,1121530462734835865),(1431,1121528812594897041),(1432,17531343052985563827470346),(1433,1103481976277581939),(1434,12766200861180406939674),(1436,1612416766616059942),(1437,12618036865563303231567),(1438,134704335847539),(1439,65288746528717261354746001),(1440,117657945956491),(1441,1121523862913581171),(1442,65289410557456870878118033),(1443,132503701938349),(1444,13208918209852317950050),(1445,1085496168560664777),(1446,8671010147324763955334),(1447,981904029939548275),(1448,8486475169637231820883),(1450,481917599077490714),(1451,108207753172555520635887714),(1453,1044962122311327951),(1454,56826413324833400894414988),(1455,1121515068766748853),(1457,1121523865061097589),(1458,1008903082950590497),(1459,15054128484548048707616),(1461,13577920662914648899632),(1462,129206509478033),(1463,1085496168627699915),(1465,981904030141407347),(1466,1058460275534569670),(1467,9187564044874642219212),(1468,481918149437284378),(1469,10551947485560669921312),(1470,132506856317129),(1471,9187564043226247209074),(1472,132505044304017),(1475,995415378779332723),(1476,1396163716999208998),(1478,1040455772629557383),(1479,127007553347719),(1481,1053944578527281198),(1482,1040449725315375251),(1484,172627285393437),(1485,35063091916325800731099158),(1486,1121523315305160857),(1487,131955220553809),(1489,34760011924705551143452694),(1490,1657386792460812368),(1491,70428415458710187276583046),(1492,9187564039927309738191),(1493,1121514518809354390),(1494,11437499272096421175318),(1495,9187564043225642967215),(1496,1121528813870399686),(1497,569518312498405754068088193139),(1498,136355885195379),(1500,1121520013012082833),(1503,8523382168583599734931),(1504,1013428126947156118),(1505,70730204169238078947467402),(1507,118211392749703),(1508,8855419053355559501905),(1509,224854087524358),(1510,123709890822301),(1511,1013428677374443677),(1512,13355951674954057736271),(1513,7969808679346279465096),(1514,113261912653878),(1515,132502896590993),(1517,1035927981598785670),(1518,109413152407687),(1519,1053944579131490442),(1520,9187564045425740357849),(1521,9187564043226247004313),(1522,1013430876330262673),(1523,8117409665079062012051),(1526,1040428282691272873),(1528,15033663521),(1529,1040448076048335047),(1531,65289927079803932852248712),(1532,968388282987135111),(1535,119311441748175),(1537,972895730300936330),(1539,596757829213554544521375858793),(1542,2877899250978227568646),(1543,98416425255046),(1545,8486470663288824971398),(1549,1040432681274695830),(1550,1085496168560328873),(1551,8892339564757392293904),(1552,1040455773166624934),(1553,1013428127618302105),(1555,12618554848791562485782),(1556,981886985562406939),(1557,1085495067438088337),(1558,11437499272096421175334),(1560,66801158213357756927279240),(1561,1121528813870399654),(1563,1053963823470960778),(1564,1049465171377447046),(1565,1035947225669755014),(1566,4482848325663525781442146834940040),(1567,1540279456911474743),(1568,15033565217),(1570,59487983428382150590640564383324520527),(1571,1657386792527921232),(1572,1040455773166362759),(1573,1687599),(1574,842269349062525062),(1575,56826413423925238221193362),(1578,127008760971335),(1581,1080977166776803345),(1582,34457559077345613054541847),(1584,1085495068646342832),(1589,968374537145409671),(1593,56826413423925238221193367),(1594,8634112154473641828406),(1596,127005338452103),(1597,127005405601927),(1598,127558852501670),(1599,8634112156672665083962),(1603,69521389070625237620080840),(1604,12987016787981838319633),(1605,91277847448039477437923375),(1606,1121528814205984944),(1607,1085491220020134100),(1608,12765628834750780792858),(1610,9039918025895102906524),(1612,131957033476281),(1613,13355929156955920621615),(1614,1121523315976298665),(1615,981896331680506002),(1618,9150422813659485626426),(1620,1080981022584717456),(1624,8597218685024632193230),(1628,4462667441651496664702395689869452),(1632,1053962173465305226),(1634,896308694488260742),(1635,8855364996965891448886),(1637,75263159357832243644145800),(1640,130305752514731),(1641,74962293200719305290121384),(1642,824257699667894444),(1644,126458200178759),(1645,1630365194696540202),(1646,579425459663930110100766802054),(1648,8892267487368991449233),(1650,4543799540227452726747481758023706),(1652,1053967119656853683),(1654,1058472370632253579),(1658,981870491076845706),(1661,1013431426757615773),(1662,74962256293718160435437736),(1663,842273747646120104),(1667,13872496542763753201720),(1670,6899906541816393212058),(1671,1950106471165780006),(1673,103367622207080622914215958),(1674,136903225057464),(1678,6936818046012461760659),(1681,1040432681274720431),(1682,114363102224523),(1690,119857236893723),(1691,8265123242997524987979),(1693,8486322025807343845510),(1696,963872585039691799),(1698,842273747645841542),(1700,123159127523375),(1703,4543799557155107736773363735101585),(1704,13355951674954057474095),(1706,222657614946376),(1707,224306882388040),(1708,6863017558368784269427),(1712,1842038771873669164),(1720,1085496717913841871),(1722,1121530462734844057),(1726,132506252337227),(1729,1085491219952951501),(1733,123709756661965),(1734,96768768688167),(1735,1013428677642551441),(1736,213858702778378),(1738,3579078221850168524822),(1740,1013430876934668495),(1741,1121528813467541680),(1743,1121528813467697312),(1744,123709823328401),(1746,1121528813869506649),(1749,2176950012070290743302),(1750,1711489362556772412),(1751,1121520016233693344),(1752,9187491980133442781341),(1753,27179474962),(1754,1085491220019650705),(1759,103916131229862),(1760,1121520016166199441),(1767,1121528813870096557),(1768,1687726),(1770,83569393999959),(1773,1121528812259319953),(1774,100617059377297),(1776,1121515068766724249),(1778,126453501706319),(1779,1121528813870317752),(1780,981902378725490711),(1783,75264524660127114047447193),(1786,8892262983769364078737),(1789,66498483964537087903039633),(1790,39216688545572550453213186462837874828),(1793,7674566196924947456136),(1796,1080992567254687822),(1797,75263491412736369298186390),(1798,1558304301049856011),(1800,1053962166686457949),(1801,128652524994639),(1804,127008760193063),(1806,98967926169768),(1810,10201341985),(1823,1085494518219399318),(1832,986402131471908998),(1833,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb42101c6450e35 0x13b40c142398ca6 0x2240aa84270506 0x27241ae81d08113) (w 0xa0c6118c4082ab 0x22409341d182fe 0x253c6688bd6824f 0x6a40448a7284bb)) (q (w 0xd2412e886312d6 0x1f5c3c083fd07fe 0x217c433808903a2 0xa56482893484bb) (w 0x30b414dc4630959 0x4a441982df0366 0x5fc07780c1052a 0x24d214ac82d004e))) (q (q (w 0x322c41980f503ea 0x29ec04b886104ae 0x20b414a800900a2 0x24a437f871504ba) (w 0x9c0bf8a870eea 0x21145f8808903a2 0x49c42f802910b6 0x380c55e800883eb)) (q (w 0x7d412ec341005a 0x9c0bf812717e2 0x21720fac08903a2 0x137443380270156) (w 0x2ac4645429583ea 0xa544198b6d10c2 0x5fc41687750dfe 0xd1c02f885f108a)))) (q (q (q (w 0x2240e884e109ae 0xa560fa84dd17e2 0xae4146878d10c5 0x9a41308159034e) (w 0x21842c283990056 0x22f40498097070a 0x154004829516da 0x12d4014802702fe)) (q (w 0xd1c02f886710be 0x2240e884e109ae 0x1c4c0fa84dd17e2 0x34a0acc08903a2) (w 0x34e26c89db00be 0x2240e8c17f1845 0x13f442e41f586ca 0x9c0bf825c851b))) (q (q (w 0x9766208bf10112 0x2b9421f899d1065 0x9c12e837114aa 0x564543899306ca) (w 0x9760fa884510ce 0x13840df894f10c5 0xa342f3825d096a 0x216c1b280890c8e)) (q (w 0xa40fa885f10ce 0x97607788e483eb 0xfac2fd838d10c5 0x218214ac867076e) (w 0x12d44628295127a 0x14442f875f0eca 0xe241b842959882 0x304c21f82950962))))) (q (q (q (q (w 0x211405f808902fe 0x14442b802910b6 0x5641b2825d0012 0x31040fa84e7004e) (w 0x22e41f78c46852b 0x14742f385fb112a 0xe84430834707d6 0x10fc22a850513f6)) (q (w 0x1e843af876510b6 0x46452a42ab85ce 0x4c4049802d0556 0xa541218167077a) (w 0x310442b800900a2 0x139c044802702fe 0x7d412e8029017e 0x15e208cc15906ca))) (q (q (w 0x7d405f811909ba 0xa40bf815906ca 0x191431b41198112 0x69c6fa871b10c6) (w 0x380c430802b005a 0x2fc4441817f14f6 0xa6a0acc5171882 0x18940ac800901de)) (q (w 0x220c2718027017e 0x20ba0fac17f0f82 0x3044bc8129165e 0x2b1a12ec4e301de) (w 0x56402a8b770cae 0x376c12e800914f6 0x2fc40138a2b11a6 0x1f0444184e31882)))) (q (q (q (w 0x20ca0acc1f502fe 0x35407a82df0622 0x2af43ef89870cf6 0x23e41a0802d12d2) (w 0x9c0fa8159190e 0x220c2718c4117e2 0x246a0acc17f0f82 0xc4416f888d1962)) (q (w 0x261c06a80f51066 0x15120fac4e3004e 0x3044bc8c13168a 0x2fc401381f501de) (w 0x7d644184e31882 0x12b41a380b91bf5 0x97607780c112f2 0x12c42a083491369))) (q (q (w 0xae44114295895a 0x45c08786e10086 0x15f43eb8781052a 0x29ec701809710c2) (w 0x28ac12e800900a2 0x31045f8802703ea 0x56444184e310be 0x4640bf87c1108a)) (q (w 0xd1a08bc0290112 0x327c11a80cd010e 0x208c07981a702de 0x380c04b802b005a) (w 0x220c0bf800900a2 0x972043cc4117e2 0x25a0fac0ef0d1a 0x14402182959046)))))) (q (q (q (q (q (w 0x18940fa80868537 0xa40138159022e 0x138c4228c4117e2 0x5fc04487c11106) (w 0xac414a40878232 0x12b409480b902ca 0x304077808902fe 0x12d43e8885c822f)) (q (w 0x218c134897e8233 0x177442b85170232 0x177408b8dd10233 0x2f341a3805f07b2) (w 0x2d1208bc08712f2 0x11d4571415989c2 0x1e3c28185050ba2 0x179c3af8a870eca))) (q (q (w 0x21841e383a107d6 0x274003858b0496 0x27642b885b0262 0x35220fac5e70519) (w 0x1d7c3a187650f2e 0x20b44a182a68557 0x7d41f583990556 0x12cc42b8349013a)) (q (w 0xc84422885b10ce 0x4c405c80b7172a 0x59c0b784dd09c6 0xd1c08b805f04ba) (w 0xa40bf849302b2 0x21c4bc80ef0112 0x33145fb409d8182 0x310426e81911782)))) (q (q (q (w 0x3bc013817f013a 0x154204ec0ef085a 0x2de42e886700ee 0xe642f385970bc9) (w 0x21842818c470952 0x7cc3b287a1087e 0x1d7c17389fb119a 0x168c337883315fa)) (q (w 0x185c4318b9f14fe 0xd8c42e861d016e 0x216c4228517017e 0x11bc09388570052) (w 0x180441640b7810e 0x380c08784ac822f 0xa6a087c0cd08da 0x33409480430562))) (q (q (w 0x5fc07a84ad08da 0x31045f880890052 0x9c04e81270012 0x4c43414159816e) (w 0x5fc08781670086 0x14442280890052 0x2fc4013809d0012 0x20cc05b81271882)) (q (w 0x28340e4410f82b2 0x646134882c82b3 0x179c11d81c99356 0x4a40ac834707d6) (w 0x69c1d082b90562 0xac016823110c2 0xc8404980970496 0x59c02580430262))))) (q (q (q (q (w 0x216c422808902fe 0x21c23788570052 0x9c04e800900a2 0x2dc0938c4117e2) (w 0x794096410f821e 0xa5204dc02b0136 0x24028808902fe 0x32c6208027013a)) (q (w 0x5660938bf1021e 0x69c1a382351bf9 0x24c04b802b005a 0x43c06580cd02b2) (w 0x31040048051016e 0x9c0bf812717e2 0x2de04e80890052 0x31045f8817f1971))) (q (q (w 0x310408c8724821f 0x13843d985dd10ae 0x21c044810f09ba 0x9c04e800900a2) (w 0x2dc26e8c4117e2 0x36b407986a8821f 0x2fc40bf8a87128a 0x72430140f39882)) (q (w 0x4c41f583a10bce 0x92c16a804b10c2 0x2fc4028885b017e 0xfaa05fc8571882) (w 0x31045f880510096 0x12c0af80f28097 0x48411880bf03ea 0xc841c88093012e)))) (q (q (q (w 0xd1c4338051021e 0x3104422885b0012 0x135c27084e317e2 0x5fc04e80b709ba) (w 0x21c0448029004e 0xa0c06981268053 0x22401488831446 0x8ac014c02702fe)) (q (w 0x32c19581648097 0x1a2419e853e810f 0x82c0b58165019a 0xcb45ae80090296) (w 0xa4013817f00ba 0x2266208bf11106 0x3d459f81dd1861 0xa4043816b189e))) (q (q (w 0x1e4a04ec02b02fe 0x8a445940b784da 0x219c05b8863017f 0x12c0bf84e3118a) (w 0x220c04481a70056 0x2fc401483211882 0x2fc4f4886681a7 0xac05b88630096)) (q (w 0x310404481a71106 0x1974014817f17e2 0x2a5205bc04b068a 0x220c541865d019a) (w 0x7945b240bf97e2 0x220c015817f025e 0x90c04d40f39882 0x3cc06683470706))))))) (q (q (q (q (q (q (w 0x27419080d3016e 0x31040038089034e 0x220c5f8814b010e 0x217204dc17f0052) (w 0x2a0442d80f58a3a 0x266431804b0132 0x26443382f90cf9 0x58c1a3809b005e)) (q (w 0x2dc05f80f3019a 0x310404e832101a6 0x21c0d380070096 0xa44418bf10296) (w 0x47a017c08902fe 0x24c12b826d0806 0xbc10a87ad10c2 0x52c04381a70056))) (q (q (w 0x2fc4441802902fe 0x30f2017c0891882 0x69c01589d703ca 0x3bc060808702ce) (w 0x5fc0178009028e 0x2fc44418029004e 0x1b7a017c0891882 0xac1a381a70516)) (q (w 0x51c07780c1168a 0x17c00488c5157a 0x3104044802f00a2 0x9c0bf888317e2) (w 0x4140b040278052 0x10d4013402b804e 0xac0e88800805f 0xc2c459404b804e)))) (q (q (q (w 0x215c361885b026a 0xa402584270866 0x3684013802f102e 0xa6013802b1002) (w 0xa40c18a470daa 0x5fc015880109ba 0x89c34e4027804e 0x311c307819f0ac2)) (q (w 0x19342f988dd0e62 0x2a5c3478c468053 0xb8433180290826 0x25143d087b705c6) (w 0x12f454382e70bc2 0x2e3c1b58bc28053 0x1fac1ff402b8006 0x1e4458289fa805f))) (q (q (w 0x15c4df86328097 0xcfa044c2e70ed6 0x251c38c83250bee 0xa8c34d409385d6) (w 0x2e6a049c0930542 0x2662218649096e 0x26e4a586ed06b1 0xb2204ec0771795)) (q (w 0x2de3ba87151092 0x238205fc13d0f21 0x1e52069c00f0022 0xb2201ec03d007e) (w 0x9ec164403f81d2 0x3ce131882c81df 0x20b2087c2051059 0xcec42d4119849a))))) (q (q (q (q (w 0x27c42e411f8c3a 0x48620188c6813f 0x168c36e88bf0cd1 0xe41e7872a824f) (w 0x211c3ab83770022 0x22143af89970f22 0x212a08dcaa70236 0x4460641598752)) (q (w 0x54376851882bf 0x257c3ab879f06ee 0x122200ac75f108e 0x2cbc6e7898f090a) (w 0x2a9c135405d80ba 0x58e477882c82c3 0x257a0b3c5bf1059 0x2b9c59d416b8806))) (q (q (w 0x24dc3a08ae90812 0x1f64423895f01ce 0x7261a78a110fae 0x71460d85090e6d) (w 0x77637981b883a3 0x1ada0f2c8c11109 0xb8c0dc86f100e6 0x1c5413d8bad0592)) (q (w 0x4d421841b98eea 0x81649b8c2683eb 0x30b2105c80f19f9 0x8562d186690e16) (w 0x3ba113c5b30d01 0x2ba41d640ef81d2 0x8a658a840d069e 0x1afa118c0e91271)))) (q (q (q (w 0x2a744c4423581ce 0x8ee00a817914ea 0x1d7c11d87651c19 0x221c3fa81788487) (w 0x21bc358889c849b 0x155c1d28ad284c7 0xd3c457822915d2 0xf4c10f4229962a)) (q (w 0x9b6209895e84d7 0xa5641f834b1071 0x12d40b883bb0af1 0x1d5c0bf879f00a6) (w 0x8ea14dc4470ebe 0x1d9441d8c290ff2 0x5e40f242a38ebe 0x1b2415180e90e6a))) (q (q (w 0x255a151c8590ebe 0x7ac5bd42a78e6a 0x169401441eb8a3a 0x52457b402990c6) (w 0xaae232829301da 0x140a168c5bd1799 0x74216ac8d507de 0x822170c79101aa)) (q (w 0x147416a42eb847e 0x254c30e82f990ba 0x15fa186c85b150e 0xe6c14687730856) (w 0x111c0a1893d0a0a 0x216442d884510ce 0x18242c5830d004e 0xa3654389531252)))))) (q (q (q (q (q (w 0x1d1c486430d8496 0x215442887e90a96 0x4f44df851d0efe 0xc3417c81e50286) (w 0x247c5438953051a 0xfbc368428d8ebe 0x254c0a1885d144e 0x9c42c8867150e)) (q (w 0xa3642d828d108a 0x10dc481891712b1 0x1b5423482e90d16 0x35441681d11066) (w 0x21140a1805700f2 0xa342ad83ed0c12 0x145c25a854e85d3 0x15d42bb89530eae))) (q (q (w 0x61c21b8a870ebe 0xba40bf802710b2 0x3a441942e9851a 0x11d4000874908a2) (w 0xe8449e8c9112ca 0x1dc41681d110c2 0x50c02b807901aa 0x2a1c4a98073108a)) (q (w 0x2f32000c2e90496 0x10dc2ba85771696 0x40bf818709ce 0x216c14682e90496) (w 0x38c51783548003 0x1d447388590676 0x15c3b280d500e2 0xff2146c1430ebe)))) (q (q (q (w 0xd541cc823b183e 0x1c403588e710b2 0x2a1c02b895301aa 0x215a174c1430b16) (w 0x177c38342f98002 0x50c0f288551242 0x79617387b705c2 0xdf41e884c70f39)) (q (w 0x1aac49084fd0da6 0xba442a884d0c8e 0x2a1c4a281e5105a 0x172c17c80010c12) (w 0x1f9447687fe83cb 0x1d5c42a806b0dfa 0xbac416828d0ebe 0x7945248859088e))) (q (q (w 0x9e417c80010b96 0x211445b805683cb 0x20542768ca4851b 0x20cc5678c3f16f6) (w 0xa3442c82a3088e 0x254c364875710ae 0x162c0f28a870ebe 0x12f411841e58002)) (q (w 0xa046d987088463 0xa3614e80a10503 0x26a2151c9f912c1 0x115451280d5118e) (w 0x256c20184291342 0x134c23784b50286 0x92c1b382a3105a 0xbae42281e505f2))))) (q (q (q (q (w 0x2002186c23f01f9 0x15c476831181ba 0x1ac3f3811510ba 0xbac42c830d105a) (w 0x1532175c2f9108a 0x147421f8403114a 0x12d442e881d12b6 0x209a186c14308de)) (q (w 0x20044dd8b6f024e 0xc3421284dd1266 0x92c422883310ce 0x7942378367096a) (w 0x2172093c2eb05f2 0x7ae419886703d6 0x1df4400890101bd 0x251449b8139102e))) (q (q (w 0x1b6c36e892912a6 0x20cc433886116f6 0x2114175885903d6 0x79417c81270496) (w 0x3a425e88c683cb 0x1094419886710ba 0x21140a181e50806 0xbac17c812710b2)) (q (w 0x7961b382a2824f 0x2d6c25a81a90429 0x216a0f5c46f1842 0x1df442e4127824e) (w 0xd241cc804d144e 0x1d940ba83ff07fa 0x2c24416861d047a 0x216c01388590c52)))) (q (q (q (w 0x49c42b81870852 0x3384302404d8002 0x23b4498421584d2 0x10a410a423d8852) (w 0x217425e802e842b 0x134419823d10ce 0x21640c388570852 0x4093817f004e)) (q (w 0x1e4170882c8003 0x49e6c886ba809b 0x22604484cb11ad 0x97423684830085) (w 0x10e0c784ad06c6 0x1c4473823b10b1 0x15c170882d01aa 0x63e0a183ed0b16))) (q (q (w 0x8ee23783670831 0x134c1fe815d10b1 0x5760a1875f0eca 0xde400884b90135) (w 0xf2c03c8053154e 0x111c3af87650a0a 0x266204dc1750676 0x2f34021423d8352)) (q (w 0x217426e83631206 0x224190880110b2 0x20cc234882701d2 0x13436a88f501aa) (w 0x216c42b877500ae 0x2162021c8450c3a 0xb944008231021a 0x216c42e818f1066)))))))) (q (q (q (q (q (q (q (w 0x13602188450c3a 0x8240ae806b0c19 0x134c42c4089908a 0x224419805701d2) (w 0x211442d8043009a 0x162c04d82088087 0x10c01388590c3a 0x20ca026c86710b6)) (q (w 0x9c42c804d0bf2 0x187442288670086 0x744416404390b6 0x1dec2c08bd0809b) (w 0x10c12540898d7e 0x35407482248137 0x175a112c05702bb 0x1afc59a8c910e9a))) (q (q (w 0x92c07080e910c2 0x15c3b2807700e6 0x215c08188330ebe 0x211430e885b0086) (w 0x217406a81208207 0x12d426988e707fe 0x2182090c46f06ce 0x1de42c0824b1aa2)) (q (w 0x15c3c780e31b66 0x3f40908859150e 0x187442d80430b16 0x40c0008863108a) (w 0x48411288328243 0x40e42d88450206 0x1445a08dbf072d 0x25840e886010092)))) (q (q (q (w 0x1260e2825317be 0x218403b80730111 0x1d943c783f30496 0x215c3af8a870eae) (w 0x218c42d80430b16 0x40c01388590002 0x126c22482808113 0x2d545bc8175053a)) (q (w 0x9c42c82bf01fa 0xef2090c75f0eae 0xf142b280cd0a2e 0x100419b840311e6) (w 0x48441987eb07fe 0x220c620885d097a 0x218442d84e702fe 0x9c42c82e70ed6))) (q (q (w 0x1f9c476880083a3 0x3f4090806b098a 0x28ea090c02710b2 0x1fe3f3808100fe) (w 0x23b41a480df1001 0x484419807f1216 0x21843af875703a2 0x219c43180890136)) (q (w 0x216442d861d108a 0x40218103004e 0x101429585688003 0x1fe34280008087) (w 0x1dac5e580431311 0xfc4173879100ee 0x14d448187228103 0x10dc2ba40898a2e))))) (q (q (q (q (w 0x82204dc17f030e 0x3a404040df9896 0x2c340f688168103 0x145c3f4885915b6) (w 0x131c5b34103908a 0x4860218a370e66 0x199461681d50025 0x146c09086f51ac2)) (q (w 0x20cc13d864713e6 0x1f1c3eb86c501be 0x215c173876b0f6e 0x1fc422886710c2) (w 0x6e2009c85d0b16 0x1e6c22583510a36 0x1d5c13d80e9187e 0x48601388590ebe))) (q (q (w 0x12f409080df1065 0x215c009802710b2 0x2114433886110ba 0x22009c07f0b16) (w 0x4865c680451036 0x6e60e289990011 0x191c0a48c070cc5 0xd2424c843f0b82)) (q (w 0x100c423810307fe 0x12f43b587b70eae 0x2164173875f1546 0x16245c681210012) (w 0x100c2614103808a 0x12d44dd895f118a 0xba0e8c46f03d6 0x216446484bd0806)))) (q (q (q (w 0x1fc2c4800103a2 0x217443388450026 0x2bd44dd402f9066 0x219c02281eb177e) (w 0x40c01741d19066 0x1fc43380010026 0xc845bc402f90ba 0xd7c24e84a502e2)) (q (w 0x1d7c3ab83ff0692 0x9c42c817f0412 0x85428d882c8207 0x304081883304f6) (w 0x12f42148b8f0012 0x21644418bf11882 0x114017817f004e 0x219c42280010026))) (q (q (w 0xbe42e807f10c2 0x12640738071043d 0x10441ff8349093a 0x12f446484030826) (w 0x1d7c3ab886710ba 0x116c1fb41718412 0x108c47988cf161a 0x2fc406081490206)) (q (w 0x11400d81711106 0x150c3f3858903c6 0xb9c3b58867097a 0x40e42e886110c6) (w 0x1fac07781a904b1 0x12f438a81031066 0xbc0f188590eea 0x4c422886710ba)))))) (q (q (q (q (q (w 0x4e03f80010b12 0x4e00981e90001 0x1e42017c2ab0011 0x38435f409d813a) (w 0x7a2081c09d01ca 0x2c9206fc00101be 0xb9c32387b71b06 0x1b0c4db84b510ce)) (q (w 0x4c00084251606 0x2aa20b8c0df00fe 0x240c03587e7084e 0x5c4105882d11fa) (w 0x1fc2c480010026 0x37e00081e901be 0x205c3be868b12dd 0x2114009827b1732))) (q (q (w 0x37c3ba86cb1066 0x97a009c00103d2 0x101c381861100da 0x5c61718d610dce) (w 0x291406a84b50f4d 0x10fc0b88bad13ee 0x266c191832508ea 0x23f401885e915aa)) (q (w 0x2184433884504f6 0x1f1c3d0883310ae 0x1f5c18086c505ce 0x4c43180df00fe) (w 0x205a009c00103d2 0x3a405b41719442 0x29dc00481d110b2 0x162413d851b105a)))) (q (q (q (w 0x21140008013008a 0x37c419807f10c2 0xa0a000c00103d2 0x4e0bf84ed17ca) (w 0x20b203fc7dd1109 0x259460640df9b1a 0xf5c20080370732 0x29b201bc3ed047e)) (q (w 0x1a5a0e8c82d04d2 0x1aac49084c70996 0x7ae17387c70a3a 0x7b60fc85f10ba5) (w 0x9420fcc1011aad 0x17ac6234209812a 0x137442c420b8792 0x1e4409386e4844b))) (q (q (w 0x244402083090446 0x1f5c3c081db0ba2 0x36406b41278542 0xc241118791033e) (w 0x174448881270082 0xa843eb878103b6 0x35e342861c8083 0x164a06cc2551059)) (q (w 0x35840e9883315de 0x35546ab8801033e 0x12f426584cf10b2 0x27d43328663096a) (w 0x243c2958527064a 0x191c42286a70d32 0x1e0417387c70f6e 0x7ac1ca41278fae))))) (q (q (q (q (w 0x18242e588670c8e 0x20ac4e48bce83d7 0x10d436a842507fa 0x1df440089f110b2) (w 0x211442d87c5102e 0x1b2c3b282e70f8e 0x1b243c880d50eea 0x240c30a42318ebe)) (q (w 0x10dc1348db50c42 0x312c036882d0fce 0x8c40448d7110ae 0x191c0f5885d01ae) (w 0x22617387c710ce 0x2ac432899f1ba1 0x17d43998d611066 0x17cc26384cb10b2))) (q (q (w 0x16943d08711024e 0x12d417387b71a0e 0x442f8863037e 0x1b520f5c8670c8e) (w 0x4a40968829148e 0x216c3e28817122e 0x1d9417387c7108a 0x1d7c42e87750d96)) (q (w 0x2004342879101aa 0x7ac06b87910212 0x6fc68384b505be 0x191c42f808910c6) (w 0x417387b710ce 0xc1c0538a808113 0x149c4fa40a7827e 0x3543dd85670cc6)))) (q (q (q (w 0x17bc00580a70f22 0x1dac42f81270156 0x1f1c32389f30f6e 0x10fc422827705ce) (w 0x2f5c4bd8cd2814f 0x20b43f38ddd04d2 0x236c42b8c4b00da 0xfa4053885d04f2)) (q (w 0x1e043db85ab10c2 0x1c74500885f0fae 0xb9c32380890dae 0x29e000884510ce) (w 0x23f468385e90081 0x1c7443080a710c6 0x2a1c3db878f0112 0x442f884505ce))) (q (q (w 0x1a5a020c8670c8e 0x2262b4856706fa 0x29e5e68cfb02a9 0x20b207cc0f90155) (w 0x10412541098b5a 0x2df43e18a42824f 0x12d4025412d884a 0x1d8a025c51d1242)) (q (w 0x128c39a415584d2 0x1d7c3b282d4837f 0x29f43a541eb90ae 0x27ea118c51d1b2a) (w 0x45426584c718ba 0x29d402b8a850a3a 0x1874433804110b6 0x36844004251908a))))))) (q (q (q (q (q (q (w 0x1d3422880dd04a7 0x28c23a85170d7e 0x1b5459a8c9100e6 0x34430861d10ae) (w 0x1d94422885b00ae 0x2fe4004400d8ebe 0x20cc1e288590b86 0x1a2c02f805113e2)) (q (w 0x64c47680971002 0x100c12b80830fce 0x17a447888170d5a 0x4b443185a50272) (w 0x1b2c128885d001a 0x1e843e386c90eca 0x15c173875f0eea 0x216c30e812710c2))) (q (q (w 0x217c43388450082 0x10602081e90002 0xfcc33680e7120d 0x1d5c3a187db069e) (w 0x61a041c75f0eca 0x1304396409791da 0x5d403b80731422 0x49e01388590a0a)) (q (w 0x2cec02984c115f5 0x148c290812709f2 0x1d7c3b2875707e6 0x49e0138859069e) (w 0x1254396800f12d5 0x5d450842518982 0x966013885904ab 0xe6412c83fd10ad)))) (q (q (q (w 0x15dc28b84b50a06 0x5fc0c384371b6a 0x9763af876509ce 0x15641d1825104b1) (w 0xb9c3d0802710b2 0x27ec3eb87810b4a 0x9463af87650a06 0x96642e855305a5)) (q (w 0x217425e825510bd 0x9c42b885910ce 0xa212ac0410002 0x217c3cd83491702) (w 0x219c42e84bd1882 0x964419802710b2 0xa6000804104aa 0x974431812704a1))) (q (q (w 0x216442d861d0106 0x215c014885f10ce 0x49e0008041004e 0x7a4128c71d0fa9) (w 0x26c3eb87810d0a 0x9c66c81270a6a 0x10410b800110ce 0x145c009409b8052)) (q (w 0xa410b8859023e 0x49e02080270136 0x21430742558496 0x2163f38ba50bd2) (w 0xdd4220839f082d 0x145c5e689fb0a06 0x4c3af87650ab6 0x2184042807d174a))))) (q (q (q (q (w 0x97443185a504aa 0x187417387a1024e 0x219c013885910b6 0x442f8041042e) (w 0x604d83ed0052 0x26c00085350025 0x602082170052 0x25d2014c6ab1095)) (q (w 0x16fc4ea404185de 0x26e08a8858810b 0x49e3a88ddd034d 0x12b212ac0950c41) (w 0x164423e8b19167a 0x114c26a8a5484bb 0x9de26f851e84bf 0x6663ad82690331))) (q (q (w 0x2c8a140c9890391 0x32c433942a185e6 0x134431e809c8547 0x16d42c18136813b) (w 0x77209bc5b304d2 0x1dfc5e441dd83a6 0x248440442698ad6 0xaae25a84e3122a)) (q (w 0xb2216ac0730205 0x9ec5d6813b03ba 0xb861ee816c83bb 0xb8e3f588fb12bd) (w 0xb9623784d50721 0x772175c653151d 0x6cc07742f9827e 0x10045ee8bda860f)))) (q (q (q (w 0xa942d489908613 0x18d431884af0146 0x1f5c1808781061e 0xc3606a87750d96) (w 0x18d43188477089d 0xc560258886861f 0xaac0d78a41108d 0xa9418686bb096a)) (q (w 0x88c0ff86311b22 0x2c0413d8afd0afa 0x3943eb83010f02 0x1ea0d7c79101b6) (w 0x1b3c6ab8b15082a 0x5a03dc6b90d7e 0x132c13641ff898e 0xaae03b875c84db))) (q (q (w 0x1e42186c4290c45 0xa365aa8b79051a 0x230c20a837b0a51 0x303435f81450786) (w 0x2dc5ef827d0352 0xb9c3b584f7008a 0xf411f87d70f02 0x213c42880d318fe)) (q (w 0x1b341ab403d87da 0x51607480e501c2 0x1d413e827503ed 0x9f63eb86c50592) (w 0x89634580e90449 0x27fa197ca7d0d55 0x1bb41ad433788c2 0x1aac41c43398aba)))))) (q (q (q (q (q (w 0x17a42978b1c867b 0x6ee0dd882c867f 0x20b2109c2131059 0x70c41642118422) (w 0x71e0e3882c8387 0x20b2133c2671059 0x714416420f841e 0x6f60de882c838b)) (q (w 0x20b2132c2651059 0x81c41642498492 0xd064b9882c840f 0x20b21a8c7691059) (w 0x1c7c4164357935a 0xd6e4d7882c86b3 0x72a1b1cbdb1059 0x2fb441641cb847e))) (q (q (w 0x77e0ef882c86cb 0x20b21b5cc6b1059 0x2e9c416436d92c2 0xdde6ee882c86eb) (w 0x20b21bdc98d1059 0xf5441643838c0e 0xe26526882c870b 0x28e216cc2d91059)) (q (w 0x8fc00c438d847e 0xe3e11f89848033 0x20b21c8cc9d1059 0x31ec41643979892) (w 0xe8e38b882c8737 0x20b20adc15b1059 0x1b8c41643a59a76 0xeae585882c8753)))) (q (q (q (w 0x20b21d6cc791059 0x335441642fb85f6 0xede691882c876b 0x20b21ddc23f08bd) (w 0x8dc41643bd969a 0x8fe11f8798846f 0x20b21dfc6c71059 0xa1c41643c38c3e)) (q (w 0xf26626882c850f 0x20b21e5cbaf1059 0x2d1c41643cf94ee 0xf4e4a0882c87a3) (w 0x20b21eaca3f1059 0x19e441643b38766 0xf8e538882c87bf 0x20b2034c0691059))) (q (q (w 0x1cdc4164227844e 0x2de05b882c87e3 0x20b2130c2611059 0xf4416410b8216) (w 0x6660cc882c807b 0x20b2104c2091059 0x49c416430d861a 0x216042882c824f)) (q (w 0x20b2150c2a11059 0x6e44164037806e 0xc26184882c8373 0x20b209bc1371059) (w 0xee441641e583ca 0x85610a882c8773 0x20b20aac1551059 0x9c42c40498092))))) (q (q (q (q (w 0x1016260872887ef 0x32c206bc0d70e69 0x102633d8677160e 0x3bc39a800f1b55) (w 0x102626d8408882b 0x164c3b085a316c5 0x12c42568349087e 0x1dd438a82c901aa)) (q (w 0x1c6a20bc7d70f02 0x1d8432284b106ba 0x200427184ad087e 0x354522885901b6) (w 0x43ba8715175a 0x298c50f435d84f6 0x16341ae8857173e 0x12b421f87610c6a))) (q (q (w 0x35406d880109c6 0x29146168bad10b2 0x1c5417387a104f6 0x43eb83010eea) (w 0xe5220cc86310be 0x138c400439580ae 0xe5416080db082e 0x23d413d80d710b2)) (q (w 0xb7c42f80010eea 0x211442e84190583 0x216c0a185f8882f 0x2114342841987ee) (w 0xd7220bc417083b 0x1902160c8450582 0x64c5dc435d886a 0xb0442b86410847)))) (q (q (q (w 0x9ec20b8b99102e 0x43ba86cb108a 0x190427688568583 0x85c5dc82830857) (w 0x420b82c102fe 0x105e1c588d28583 0x10b626d87c10ae6 0x10c60bf8db10025)) (q (w 0x92a183c30710bd 0x1aac42d42c18582 0x2c35a4433973e 0x11241cc803b181a) (w 0x217428e856f1512 0x1d7c3b283f7004e 0x1f442d884507da 0x3a415544399882))) (q (q (w 0x12a155c3f710ba 0x1a14221c85b0c3a 0x1dd447a80d710b2 0x2c5c33d40d790ba) (w 0xc32228cb2105d6 0x1064422430d8322 0x11560128cca8833 0x92c06bc41d01ad)) (q (w 0x3a4364849088b7 0x117e69a87830e42 0xb1442c80d51409 0xb7c422827b08be) (w 0x1394245847f0cee 0x147c5e783471206 0x36bc0bf88eb136e 0x116c6b884251516))))))))) (q (q (q (q (q (q (q (q (w 0x1332162c0010582 0x92a168c19705a2 0x5fc3df42c5858a 0x147c12f834688b7) (w 0x20442b425f9632 0x74c049408190ba 0x291404c855f0976 0x2174074879b01de)) (q (w 0x1f1c441810507ee 0x9ec3ba871505ce 0x187428e81ea8127 0x1a1404cc85d10b6) (w 0x92c3428419058a 0x278430c889e83d7 0x10fc61687610352 0x9dc52a82df14ce))) (q (q (w 0x7ac16084db0812 0x1dd438a884504f6 0x416287d70602 0x1a145bd885a88bf) (w 0x1dd447a845f10b2 0xc1c42c445f908a 0x6cc61682df0812 0x1dd438a81eb10be)) (q (w 0x416287d70602 0x92c22f884504f6 0x216c69a85f8858b 0xfdc422853315a2) (w 0x40f582c502fe 0x520f5c24b0582 0x219c42e885b097a 0x205c3be8800802b)))) (q (q (q (w 0x69c5908de08583 0x10cc42e42c5900e 0x217428e811e860f 0x7ac0ae83948813) (w 0x20ba20cc419108a 0x10ce5908de7173a 0x85a20cc6850831 0x10c4314445f8862)) (q (w 0x3a417c873488c7 0x205c1ae88591896 0x1c5436580771732 0x215c13d877511ea) (w 0x35c0f5858b108a 0x136c42c40d78832 0x35e20e80d683d7 0x8c642e823110b5))) (q (q (w 0x1cd206bc0d70495 0x214c42680e9007a 0x216406b877511ea 0x7458c84a8807b) (w 0xbe65e383690f56 0x214c39381f306c5 0x35c15f884f10a2 0x138c19b436985f2)) (q (w 0x200406d80b6866f 0xda413d8009066e 0x11400080d705f2 0x1aea01ec03d05f3) (w 0x29143b8864b03a6 0xfa40f6873501de 0x23d415f88610e3a 0x2a1c3c787750e2a))))) (q (q (q (q (w 0x3ac05b41d384f6 0x216401e827b03a6 0xf606b804505f2 0x17a416a81f91629) (w 0x2174431885710c2 0xb9c3d0876b10be 0x35c01e8845016f 0xa453e8a0e807b)) (q (w 0x31fc4288853109a 0xf406b8a870f1e 0x21840d786128053 0x217c42e88630c3a) (w 0x35c3eb8301057e 0x264014803d04f6 0x6145224029807a 0xfdc3ba871501de))) (q (q (w 0x191c0f6864b04f6 0x15f43188a870f1e 0x41413d87d70602 0x218442f88451106) (w 0x2272014c0d70052 0x1a2c565403d934a 0x10fc27685350a2a 0x2e6431a8399102e)) (q (w 0x218c430871d141e 0x1f5c18087750d96 0xa406b8a870f1e 0x23c2075c84504f6) (w 0x40c39984070b4e 0x283c0888649073a 0x215c430871d07d2 0x1e3c15f885f10c6)))) (q (q (q (w 0x3ac42280d7150e 0x21645158a5c81d7 0x416318880d0c8a 0xfa4082864710cd) (w 0x217c42d88610e3a 0x3ac13d87d70602 0x211406b82bf0052 0x61626d82a2820b)) (q (w 0x215c42d835310c1 0x4140d7c85f10c6 0x35c543878f01d6 0x416231800081d7) (w 0x112c0ea81b71321 0x18d432588e10b1e 0xfa466c81ed0222 0x217c42b88610e3a))) (q (q (w 0x2a1c3c78781057e 0x4463eb830104f6 0xa4082802707ee 0xa606b80eb108a) (w 0x16dc645860b1935 0x217c43188610e3a 0x1dd437f8845057e 0x2a1c3c787d70f02)) (q (w 0x772014c02901ae 0x3a439a813f001e 0xe046ab400f81de 0x234458a80730206) (w 0x21741728857143e 0x218c17387a10ed6 0x129c1ae885681d7 0x205c42c8adf01d6)))))) (q (q (q (q (q (w 0x17a40008b99001e 0x162c2c4886310c2 0x1b2c38a88f50052 0x35c422827b0eea) (w 0x6a462a8092801f 0x162400080ef0cc2 0x35c3ba871507ee 0x3c42280290127)) (q (w 0x1bbc2d188f081d7 0x4218853d0806 0x5fc4318861042e 0xa42c480eb004e) (w 0x2182007c0d7001e 0xa642288630062 0x110a007c0d7001e 0x7a4118403183d2))) (q (q (w 0x2dc018885901d2 0x35c42e800f108a 0x21140ae8230816f 0x2de00781e9016e) (w 0xb5429383810e65 0x1ac458a87b50086 0x218c42280b710ae 0x1e843b5885d10c2)) (q (w 0x1c0205bc0d705ce 0x1a4c2d48323064a 0x158c2af88f11476 0x33640f4843881d7) (w 0x3c0c580eb0f36 0x21744308863108a 0x35c05b802707ee 0x116454940eb90be)))) (q (q (q (w 0x1ea4329853709d2 0x194425d87ea81df 0xe641cf83230802 0x289c34986370882) (w 0x216c30e851d0ade 0x4330800f01de 0x205c3af876507ee 0x211417387c7067e)) (q (w 0x3ac43180d710c2 0x2dc620885d1c4a 0xc8c19285ae81df 0xfdc2af84bb0d26) (w 0x159429586f88207 0x15240ec81030f36 0x215c5cf8a9b0f6a 0x4330884501de))) (q (q (w 0xfdc42e886110c6 0x2dc17387a10ed6 0x2de075858b01ae 0xa605b80d70051) (w 0x205c0f4813910b5 0x1f1c4308845001e 0x1d943ba86cb05ce 0x10aa05bc0d70ebe)) (q (w 0x427780b71412 0x2c4c0bd40b78052 0x2dc4008845001e 0x2ee465484ea816f) (w 0x118c0bf88570a7a 0xa400784e70002 0x191c36b400f816e 0x2eac400402990ce))))) (q (q (q (q (w 0x291406a80db10b2 0x113a05bc27b175a 0x2c4c39787910276 0x251c20a819f01b6) (w 0x18d421f80b703b6 0x1c74324864b03da 0x23d443086d710be 0x1e3c3c087750e2a)) (q (w 0xc0413d8661150e 0x442280b78fae 0x1a4464d40db81ae 0x218436b871d1366) (w 0x3ae13d8a870f1e 0x2fc462082150221 0x9c0bf800f057e 0x211406b80db07ee))) (q (q (w 0x36e06b884501d6 0x19140c2811110b1 0x2da075c2bf07d2 0xa421f80eb020a) (w 0x211438e827b0c6a 0x35c3eb830101b6 0x36e07986ea816f 0x2dba075c2550dd1)) (q (w 0x27f41fe83491672 0x4540bd40ef9342 0x2dc42e803110b2 0x2f3c40b4031908a) (w 0x28c43c88139044a 0x1094298861d10b6 0x1dd436582e70f8e 0x3c422875f0eca)))) (q (q (q (w 0x2dc00080d710c2 0x40c0f4800c8207 0xc601880b701ae 0x157c2b1873f02f5) (w 0x3a442b8cd91422 0x9c15f8c41061a 0x217442f886107ee 0x3c422803101ae)) (q (w 0xb7c1754103816e 0x220c6258b8901de 0x1f5c3c087750e2a 0x40c42f81b307ee) (w 0x35c05b800f0002 0x2b4400040ef8062 0x5fc05b800f09ce 0x2562018c0ef0062))) (q (q (w 0x215a05bc4370322 0x103c54c8b6f0f72 0x6444af87e70806 0x1e2c1c984b5090e) (w 0x6a461682df1bce 0x1c542d985891866 0x369434c40ef8eea 0x323420185e712be)) (q (w 0x40e17387c71426 0xf2c25a81e91509 0x1b52081c85d0206 0x3bc23d86390322) (w 0xc4000884510ba 0x379a088c0d7001e 0x6fc17182df096a 0x40c08888590102))))))) (q (q (q (q (q (q (w 0x23d4018800101de 0x3c42287750e2a 0xc2040c85d01ae 0x24e04088450126) (w 0x24c6208227026d 0x3c15f8081004e 0x7aa040c0010062 0xb7c5f18de70782)) (q (w 0x30cc0d48c2d0592 0x24e15f858904f6 0xb7c1a48aad058d 0x19541e0878b093a) (w 0x69c25a84ef10b2 0x99c1e58ab314be 0x6844d887cd138e 0x16cc15f80810126))) (q (q (w 0x1dd438a80310002 0x3c422875f0eae 0x26241fb408181ae 0x1a9434a88d50aca) (w 0xec0d581b10d82 0x2dfc12b885d048e 0x17bc54c8c8d0806 0x7b464d87950bce)) (q (w 0x7ec2bd85890666 0x1b2c3c78081071e 0x1dd4543876b0dfe 0xafc422886105ce) (w 0x401880d7001e 0x2714089825c801f 0xe4c63084db056a 0x290a018c5b314c2)))) (q (q (q (w 0xf2c018408196de 0x185c2838d9f09b6 0x20ca018cb030b12 0x12c04d4093801e) (w 0x26e422885b0c3a 0xd5206bc85d0d0a 0xc043af87651416 0x111c543878f0fae)) (q (w 0xff40b5885c81df 0x2ad425a8b19075e 0x42a980450012 0x40e06b82790126) (w 0x218c430871d141d 0xe64543878f0223 0x35c04985530d6a 0x26c42e41038206))) (q (q (w 0x44e1e983b48137 0x40c08ac1e90135 0x387417781b88207 0xa841b6889f0426) (w 0x40c0498553038a 0x13a409741378002 0xbd4067808d011e 0x2d0470e83e311e6)) (q (w 0x2e4c44f82071a4a 0x3084150804d06da 0x24c09b81c50b12 0xe42046c0010206) (w 0xedc14481a70c7e 0x2e4c1038b4105ea 0x7a40f2804d06da 0x40c04981c50496))))) (q (q (q (q (w 0x49a026c001011a 0x310444180091152 0x9c046cced0aa6 0x23e007804d1066) (w 0x1ba44548261034d 0x29ac42d81f31ca2 0x15f435a839901de 0x154c013888310be)) (q (w 0x28cc1eb40cf87ee 0x69c13083d30dd2 0xddc06781e9051e 0x218400085851882) (w 0x154c4228027011e 0x23e007804d1066 0x220c09382ed0779 0x2fc2077c5531882))) (q (q (w 0x9c0bf8c410092 0x126007883301de 0x296a026c04d011e 0x23e26d8a2b12ee) (w 0xdd414883110729 0x23c42c86b50bc6 0x1a140858009108a 0x24c000804d0706)) (q (w 0x3be02681050496 0x40e07b84611409 0x123c16582cf0179 0xe2c2e2871b059a) (w 0x143c28685711b32 0x1ad46c585c70a26 0x1145c980090206 0xa84077810904f2)))) (q (q (q (w 0x40e0498001009a 0x136c05386a30ae1 0x13b440089f110b2 0x15c09c80d5102e) (w 0x15e430861d10b6 0x15a053ccdd07ad 0x23d436587650f8e 0x1dd43af82e7108a)) (q (w 0x4077804d03d2 0x13602681050206 0x13402bc0fd0125 0x2c645af8346809b) (w 0x25dc1a340ef84ee 0xd1a081c2771632 0x108433a867b090e 0x1ad42f185d906ea))) (q (q (w 0x154c0ad82ef01de 0x31409541059516 0x3b45a1865d03de 0xbd45908a511152) (w 0x41508104818b 0x2172082c093009a 0x3140ce80c90816 0x144c1ff84030852)) (q (w 0x40c35a83730a1a 0x1140048b7d16ee 0x424026800104f2 0x9e45298093020a) (w 0x9e4298804d020a 0x31602681050002 0xe240d380f30225 0x170c00440c9809a)))))) (q (q (q (q (q (w 0x117411c4105814e 0x36c0b381a68213 0x87414981091342 0x412084c24b03d2) (w 0x92c0f4821d0192 0x13406280010aa6 0x3cc2fe40c58126 0x3ce61981a70b12)) (q (w 0x13400080690542 0x41604980c5038a 0xa1c000806907e1 0x24c06281c5020a) (w 0x116c04640c5809a 0x33c430408d804e 0x134046884508c6 0x31441980010542))) (q (q (w 0x1a4079408d801e 0x4150808d038a 0x1a60078833009a 0x118c02481090011) (w 0x92c0f4821d0192 0x20cc03480010aa6 0x126007804d018a 0x136467841f07fd)) (q (w 0x211442e818f10b5 0x370440b40698126 0x1ac4a987c50fce 0x1dd454387c70d96) (w 0x124000885b1436 0x23606b8685108a 0x2dd41a340c58496 0x382c016858711e6)))) (q (q (q (w 0x2407687a30182 0x9c0bf855319da 0x220c17a8c4117e2 0x216c20483f6805b) (w 0x92c06286850183 0x31600080c508be 0x217c43082dd0e4d 0x3264318049018a)) (q (w 0x2114430861d0519 0x33e0f48049001e 0x3ce0d6825b048d 0x324082c0c5019d) (w 0x12644a48dd48193 0xd2421f801d0176 0x2c340a484010a2a 0xcfc2ea88170732))) (q (q (w 0x11442c801b0bd2 0x16240348b1b0242 0x218c42280c90126 0x1e3c42e82dd10c2) (w 0x1d7c3ab8a87128a 0x33c0008049018a 0x5dc0bc401b818a 0xffc02a8bf2803b)) (q (w 0x2b0440b406991e6 0x1ac3f38dc11206 0x4024884505ba 0x24200dc01b018a) (w 0x11400480ed1c16 0xbd4620817f0aa6 0x30400d40919106 0x24440288628193))))) (q (q (q (q (w 0x4543878f0192 0x21840fd80930c52 0x6c4228049018a 0x27ec22480f28123) (w 0x2174513851d074e 0x2de414e832510c6 0x7a442d81430626 0x1dd449489530dfe)) (q (w 0x7ec1fb885f150e 0x11401740c990c2 0x27b4004402f9106 0x42a9801b1106) (w 0xbac03440f38126 0x220c17a8c4101e6 0x32404980010036 0x31402488450122))) (q (q (w 0x6c000845f0036 0x1f942148b568037 0x6c4278c7f00d6 0x12406b87d70f02) (w 0x106c08186b48123 0x241cc8b570aa6 0x154c42f871d0c86 0x7ec3eb8781008a)) (q (w 0x6c049809110c2 0x26c02480d70002 0x95c61587e6808b 0x12416e883700d6) (w 0x16cc2c48c330352 0x11434280918002 0x394c0ac409b8036 0x31642c884d1a82)))) (q (q (q (w 0x3141f682e910b5 0x24c024809b1bde 0x400d804508f6 0x11600d80450122) (w 0x106c3e540918496 0x11404880ce8137 0x2ea428f806e808b 0x19c4040406f884a)) (q (w 0x35f432140818b66 0x114024886105ba 0x4040808d0036 0x41400d8045084a) (w 0x2065148a6a808b 0xbc175821d13a9 0xb443081fb0102 0xbd45f8855310be))) (q (q (w 0x31046ed84291106 0x17c246816e805b 0x1fdc21981a70576 0xbc42788de70f16) (w 0x10a46ed802d0b66 0x2fc4620884505ea 0x6c02480931106 0x117c022817f0002)) (q (w 0x355a00dc001008a 0x1aac0808229013a 0x2bc423c80730bd2 0x23543a187570f1e) (w 0x257c3b587a1150e 0x217c38e8a1b0ebe 0x218442b886301fa 0x4330801b173e)))))))) (q (q (q (q (q (w 0x2114049885d1896 0xb608a801b01ae 0x2472017c2ef07e1 0x136c5028a5908a6) (w 0x215c1ae8170808b 0x1dd447a801b108a 0x24c150804501aa 0x2472022c001005a)) (q (w 0x281452c898708ae 0x24c1dc84db0542 0x114016801b0002 0x10ec658891c8093) (w 0x136c2488435140e 0x35407b801b005a 0x24c3ba88f50092 0x26e2022c0450002))) (q (q (w 0x6045088817096a 0x19041bf880101ba 0x216400d884510ae 0xb4022877511ea) (w 0x108c1bf880a8093 0xb4024886f1bca 0x4022877511ea 0x145c12940498036)) (q (w 0xb430e811f13e2 0x1143ba88f510b2 0x11600d86d50092 0x6c006404983d2) (w 0x114016824b0092 0xb600d8c4a801b 0x6c6258057001a 0x87c1ce8ae0801b)))) (q (q (q (w 0x7a403b807307ee 0x2844029885b0976 0x22bc0ba80770eba 0x1f643a0834f10ba) (w 0xfdc42f801b10ae 0x3c40e182da808b 0x116022800c8093 0x2cb46d0848b1b1d)) (q (w 0x2065dc8a2309de 0x20cc000817f008a 0xd1a022c00f001a 0xbd46548d15139a) (w 0x60c141853d09de 0x40bf801b1882 0x236007800d1066 0x240d3835919d1))) (q (q (w 0x270c130826501da 0x16ec23583b70092 0x114013801b038a 0x220c17a808d10c6) (w 0x4007800d1066 0x5fc0468081005a 0x3c00688330002 0x220c05b8282801b)) (q (w 0x3562022c17f001a 0x168c2c981a912aa 0x237c0e484b50cf6 0x7a404c40498fb2) (w 0x18ec42c8cd90092 0x20cc42e885f05ea 0x12600d800f10ae 0xbd4099890300b5))))) (q (q (q (w 0x3c4228833102e 0x4024800d0efa 0xd1401a81988093 0x97c13b87e70012) (w 0xa841c2806d0f62 0x124264885b03d2 0x20cc006801b10ae 0x72201ac001001e)) (q (w 0x7a401a8859097e 0x217442b84c910b6 0x217c00d80491002 0x10dc6cd8a66806b) (w 0x3403687e70322 0x400d8857006a 0x205c21187e680b7 0x16c42c818100da))) (q (q (w 0xd4000877511ea 0x1244008857108a 0xd600d8c4b0036 0xb601a802d00ad) (w 0xb6445d823d0011 0xefc0c380c10d0a 0x6c42b834f17e2 0xbd442f83f7001a)) (w 0x11405b800f1066 0xb40c3800102fe 0xd600d8c4b001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031802),(6,1966266),(7,1523767),(9,1013430876330237985),(10,614085967374745421759193399328),(11,7261360160768925175141195976376392),(12,126455045496879),(13,1695930),(14,284757040223115861970487869467),(17,1612416773058781282),(19,1761313),(20,1117021365884313650),(21,8634116677870652891271),(22,1523744),(23,1121498024323104814),(24,5050916749138885345496405552029742),(26,15436562547),(27,4746623651680835790566618598342662),(30,8855491124144945102947),(31,1396163716932059174),(32,1121514516997644435),(33,1585320400450592800),(37,968327252305772570),(38,74962256293718163254272198),(39,47834259308599),(41,47834259308566),(42,936862535705043083),(46,616566985867926131068355354738),(51,60149737269758787654810196241998233606),(52,1040448076047851659),(55,9187564039927309656179),(61,7139687984253374149156107569938438),(63,70730425570698803507068954),(65,4464630036425815547983),(66,75264524556531676421955630),(67,56523960509000859153277068),(68,7708187194238272985745134468104224),(69,63173310847859545213141137),(71,41377089716630811137409795305193496691),(74,1941675),(75,1085491219147202593),(77,132505044361355),(79,9150643529629887037555),(82,527426234951974958342899630214),(83,70730646931632093517660294),(85,1035928528602734689),(90,343),(91,1085491215993020462),(95,50029926727699),(104,123709018464416),(105,63229100089351),(108,11409866798),(109,9187564032779745599534),(111,96768432128039),(117,132505111232558),(119,75264524570040276549542003),(122,15033147483),(124,8486470648441726771297),(126,15503646766),(127,117659959230615),(128,13577312604388663763017),(129,75264524570040276482154611),(131,136901614207129),(134,127008023109785),(135,102815948431406),(136,13356523701934580719690),(139,98967925956654),(140,8892172917275247042606),(141,554663031952743786334015193110),(142,604180330333784201347477020825),(144,8523413695980551921847),(150,9150670556728431222991),(162,2878016373708214689802),(166,132502560841774),(169,119857237680263),(170,1085497266461089838),(171,123709286916303),(175,2878011856362208886794),(176,846820508149536170096974290966),(177,132502762373166),(179,1121528812326428718),(185,109412029908202684592807978),(188,284757040223115861970487869462),(190,157232310468630),(195,16174415905),(196,53332421566489),(198,8634058125025498710151),(200,132503030603822),(215,109416642166248092168994931),(218,27506272499037494252404765),(221,100616656707630),(222,127004935774254),(226,127005875298350),(227,127004801294382),(228,34760417780097321146114080),(229,8523413684433464639535),(230,109416273159295822887477290),(232,8892154881982526660654),(235,9150666050926625734753),(239,101716235460654),(241,74962256293718162583183475),(244,1794162),(248,8892371075658583056529),(250,3394610782210772672534),(251,32340684347767820887670790),(255,487304456113845770582258270127587676749896),(257,9187559539076259971189),(258,15533140412437671641110),(260,15906242606),(261,111234531356220838533414989),(262,8892389092256384262289),(263,102815813951534),(264,129205167022126),(268,66498779238556251163148428),(269,75264266383184935540662386),(277,1532018),(278,1053962173464789063),(279,108203325485551235583762470),(282,1842020077893992458),(283,1040455770146414638),(285,1058472921126330575),(287,8523413693780991590447),(289,19109822909804844224770099352256643098),(292,97318256042030),(293,1925234),(294,4665494005707380626330798604795936),(295,96768433111086),(296,108207716346633456483983430),(300,1117019166459158711),(305,72544035606949261717733408),(306,97318121644078),(307,132503030800430),(308,106394327545140722933628960),(309,560804450630298467830773527373399300587526),(310,544997683828957216),(313,846825948315481241548315213846),(315,1121528812796452979),(318,284758549830665695489943715862),(320,1010193832474650401088538771488),(321,10201727009),(322,9187564043223428407410),(330,70730204047590304023961654),(331,819754100241612915),(332,481935193277063238),(333,68009751716821545016410145),(339,57494912166266088324436146942078353434),(341,8264605265816579399713),(352,132506250870808),(353,1396146674501828646),(354,616560033880520178483312934936),(355,1396146674501730326),(356,1396146124410372118),(360,41377109986659805396471185349784305808),(361,1117019163707097185),(368,66498484158208914511577236),(371,413),(373,1121513417552896114),(376,1121528813870252205),(381,7896138809286270738478),(382,136351858450599),(383,136351858475160),(384,3449203),(387,1080987070502649888),(388,8486434630092149047342),(389,481935193209544730),(390,1085481321864765486),(391,916177787546131378791088799762),(394,69521278376587316397604890),(403,4422102624257213091369524367876211),(404,65894057930196371574030368),(407,932298455287160864),(410,508965587872505898),(412,3724370105957280796572412520803682689225408584),(413,517964540790104090),(414,8043600124601229033504),(416,102816149495854),(421,517972787127312463),(422,1085496716705276043),(424,64685206127272410330783790),(425,109412029935226482185691215),(426,12765664862997775466522),(427,12684992558),(429,11409891374),(432,1859771),(433,1035927981262946350),(434,1040428282355720238),(437,968374537145081902),(439,65894464010804413272228039),(442,70428415458710186940743726),(445,102815948218414),(454,1035925232282550319),(455,75264524655623515695136815),(456,1121523315976249390),(459,1040455773166034990),(461,127005405274158),(465,7932924208294592069678),(466,8486322025806873804846),(468,132506654679086),(469,1085494515199189038),(470,127005002620974),(472,117661637206151),(473,8707705471039519727662),(477,8486439136439615938607),(481,1035930730847363118),(484,842267148361449518),(485,9187564043225642967086),(486,132505043869767),(487,1040455772629164078),(488,132503701921838),(490,75264524655623515695046702),(491,1053962173465280650),(493,1085496168627699919),(495,8671005645374336581678),(496,752164366870962246),(499,132506252337312),(504,101716906524718),(505,12766687180113188610067),(506,826973266125263952599805714459),(507,704545),(509,1121499123834781831),(514,299608391316660265001536274438),(523,75264487744115471537545331),(529,136904298438801),(534,75264487744117670493290611),(537,9187564043224837619865),(538,123709487816849),(541,594279228978066643760893263987),(542,8855446083207043825808),(552,9187564028380088311922),(554,616555801459361739932842467463),(561,136904298848289),(563,981902380739747955),(567,127008090284239),(569,104580127140965141401460814),(573,1121528813870309583),(582,136904768463029),(587,1121499123901980838),(588,1540279456911474758),(591,1540278906820018198),(594,66196068168295132548989075),(599,61484056442545548688442607980019204146),(612,123155503603791),(614,9187523502580377649304),(617,127008694264015),(627,10469916705),(630,123708950945945),(632,1121523314298642585),(633,1117015867454570701),(637,114856808354500720858873916),(638,544998784078979163),(639,1558296054712647754),(640,136904701567183),(643,75264524642109967228846195),(645,121510196109427),(652,1747449987975569480),(655,1121528812863561843),(669,9187564044875917295823),(672,1103501769634365555),(673,1585329197751664657),(679,856757874586225719177231654945),(681,13893034119),(682,12765664862997775097882),(683,1540294300318351379),(686,117269752542751101043810383),(691,1585320401323098144),(708,15705333875),(714,9150638968851158327395),(728,891425031574052344718489616454),(731,108207494967663784778072111),(740,9150666051479267508390),(742,126034796857422979273547858),(749,129204227285038),(775,1657386792527921200),(776,1657386792527724592),(779,9187564043225978699891),(781,12765664863547799822362),(788,13892812833),(790,108203104070562660382826534),(801,1035891143395065898),(807,8043748803868984664179),(812,136355885252723),(813,136355884990579),(819,1080967826297389200),(822,103367400792108542871592982),(831,1121520016569049241),(837,10200997911),(847,114363102093451),(848,131953543487632),(851,66528171884636),(853,53332421509152),(856,508960090113040416),(857,213856219643910),(863,224851335921670),(868,3514655),(874,1687696),(876,8302016736099458162803),(880,1121530462063755417),(884,11812552750),(891,3186987),(893,17531121683048928624328710),(894,1540297598853333017),(898,3186995),(904,113643491678320666228826199),(906,3547447),(910,128658296430691),(915,517976086736068650),(921,224306009833544),(922,1288077325875019802),(929,3514703),(935,8892371099301170503857),(938,6107578397),(939,3514711),(943,428),(946,3514715),(950,995411530085949640),(953,544998783407841367),(954,432),(955,8264961050187745640480),(958,132506251927705),(959,1585320401255989280),(960,3449191),(962,3357699279667998572614),(964,59485386977857125768675234441385836614),(965,1121530463808970936),(967,3416427),(968,2147696662),(973,48384350666807),(978,3481963),(983,950359589014364275),(985,121510599155912),(992,1121520016703488160),(996,981870488794849340),(998,1085496168627437740),(1001,118211460325511),(1002,13208949747138566045766),(1003,420),(1004,424),(1006,70730425516595134570651674),(1021,8486475169637500330190),(1022,117659959230487),(1030,111829881547431942942285874),(1040,1693419988063158360),(1057,9150593984536427307062),(1059,53332488683552),(1082,7505070978810781986970028349177906),(1088,968376736571383955),(1089,15033630753),(1094,9187460449436949430387),(1099,30239925518358),(1103,11812519982),(1108,100617461899411),(1110,8855473049823051710520),(1117,1053968764359983142),(1124,1117015858729320480),(1129,75264487744115471537471603),(1130,53332488618016),(1135,3481959),(1136,517972787932479526),(1137,4243233075995502854223),(1139,127008023109782),(1140,119311240388806),(1141,136904298930380),(1142,123708950913169),(1146,3547423),(1150,1117024664687632444),(1151,61964384938171274156474513),(1152,13960339527),(1156,103371201177185291808202822),(1157,123708951281809),(1158,481935743771099215),(1164,66497856869814173953056908),(1166,1121523865061326963),(1167,3514721),(1168,53332421574688),(1170,616564264862611900152912478359),(1171,1121528813870080169),(1173,102814874558598),(1175,12986944724889504055321),(1176,74961702814824861489430680),(1181,103916399558813),(1183,53332421525578),(1189,213310893555784),(1193,3416411),(1198,1013423729370464327),(1199,53332220182560),(1201,132505983885488),(1202,50032745381907),(1203,12550070355),(1204,8043753311868605218931),(1206,8634112177563386011744),(1208,1008926173768187931),(1211,972895731307700371),(1214,842274297670213779),(1216,123159933321309),(1220,1837521980254511180),(1225,3416435),(1227,48384350666774),(1229,1666398390298755122),(1232,132505379938511),(1233,72544072590571531473723507),(1243,1085491220020134095),(1245,136351656902713),(1247,12986944727088460570656),(1248,118211594215559),(1249,8523413693231168536710),(1251,132506252378321),(1253,9187564043225978830963),(1255,1013428127752462486),(1256,1657386792460615728),(1257,119310837670039),(1260,47832447057946),(1265,75264635128894884081246356),(1266,981902930294153331),(1268,136905573990569),(1271,9187519000082476769395),(1276,1053962173465280683),(1280,63779392733266),(1282,1121520016703504534),(1287,1630365194696540234),(1290,1117019166458962054),(1292,1085496168627806416),(1297,10470228001),(1301,9187460451637516640371),(1306,7453250304037310570635),(1307,12987052816778052313120),(1310,7785513052),(1313,132506252337354),(1315,1013428677307007133),(1319,113813010128967),(1320,1121530462130856089),(1322,8486475169637500305608),(1325,75264487744112722489966707),(1326,75264635363109005894017224),(1327,1121520017039089872),(1330,10551947485560401297437),(1331,75264118786712700137881800),(1332,886401642377635721902182555727),(1338,436899196801646618),(1343,1121523865396904051),(1347,416),(1350,75264118786712700272099528),(1352,4462635249165255837419295248351370),(1353,73752592536779443454320793),(1356,1121528814205984976),(1357,508965588275159088),(1359,1053928081825964123),(1360,1103500118286458995),(1361,544988887064903712),(1362,14832754893),(1365,75263565195218960382132368),(1371,70730646877534465519370282),(1373,75264487744095128089059443),(1378,64987511238522682488291475),(1380,30830486416546749686562822),(1382,108203104088588605979287631),(1383,190221619183645),(1384,1121528813467205789),(1386,14020070494803673833564),(1387,69823509831548701609443443),(1388,1085497268072366281),(1397,123624987840968476690931730),(1401,127008761258150),(1404,569518312498405754068289568883),(1407,968382784086392978),(1415,9150593986729276547159),(1418,12987016787981905813536),(1420,136903762043084),(1421,1121523315976560841),(1423,8560329705974532849870),(1424,136903761952921),(1428,981897974974750798),(1432,17531343052985563827470346),(1433,1103481976277581939),(1441,1121523862913581171),(1444,13208918209852317950050),(1447,981904029939548275),(1448,8486475169637231820883),(1453,1044962122311327951),(1458,1008903082950590497),(1461,13577920662914648899632),(1462,129206509478033),(1465,981904030141407347),(1470,132506856317129),(1475,995415378779332723),(1479,127007553347719),(1482,1040449725315375251),(1487,131955220553809),(1489,34760011924705551143452694),(1496,1121528813870399686),(1497,569518312498405754068088193139),(1498,136355885195379),(1510,123709890822301),(1511,1013428677374443677),(1512,13355951674954057736271),(1513,7969808679346279465096),(1514,113261912653878),(1520,9187564045425740357849),(1522,1013430876330262673),(1523,8117409665079062012051),(1528,15033663521),(1535,119311441748175),(1537,972895730300936330),(1542,2877899250978227568646),(1543,98416425255046),(1550,1085496168560328873),(1563,1053963823470960778),(1564,1049465171377447046),(1565,1035947225669755014),(1568,15033565217),(1570,59487983428382150590640564383324520527),(1573,1687599),(1575,56826413423925238221193362),(1581,1080977166776803345),(1593,56826413423925238221193367),(1594,8634112154473641828406),(1598,127558852501670),(1604,12987016787981838319633),(1607,1085491220020134100),(1610,9039918025895102906524),(1612,131957033476281),(1632,1053962173465305226),(1635,8855364996965891448886),(1645,1630365194696540202),(1650,4543799540227452726747481758023706),(1658,981870491076845706),(1663,842273747646120104),(1670,6899906541816393212058),(1671,1950106471165780006),(1673,103367622207080622914215958),(1678,6936818046012461760659),(1691,8265123242997524987979),(1698,842273747645841542),(1703,4543799557155107736773363735101585),(1722,1121530462734844057),(1740,1013430876934668495),(1743,1121528813467697312),(1773,1121528812259319953),(1778,126453501706319),(1779,1121528813870317752),(1780,981902378725490711),(1796,1080992567254687822),(1798,1558304301049856011),(1800,1053962166686457949),(1801,128652524994639),(1804,127008760193063),(1823,1085494518219399318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1234065805f02dd 0x379c5a186171642 0x220c5f882f509e2 0x3c016883302fe) (w 0x400680350b66 0x367c5f089ca808b 0x6c2838589008a 0x16cc016802702fe)) (q (w 0xd600680350002 0x212022c1870019 0x1e412581e90436 0x10bc175801b10ae) (w 0x2b4444182f508a2 0x3c419817f09ce 0xb4022800d006a 0x7c40d3401b8002))) (q (q (w 0x220c00d828500ba 0x11401a84e715a2 0x4016817f1066 0x2a8a000c00d001e) (w 0x21c43f9800d881e 0x344c400400f914e 0x1d5c0b0401b90b6 0xb3c1f8402d8ebe)) (q (w 0x1161828000806b 0x2024c3df0001 0x7fc4af40578d0e 0x82c1fc84031192) (w 0x9b42d283990692 0x217c38e86430faa 0x2184433886310ba 0x1e9446f82e70f42)))) (q (q (q (w 0x202dc3ed0fb2 0x1c9c450405d8d12 0xa2c000405f9156 0x21619580008103) (w 0x2046c2110001 0x54400040918636 0x2660a780008127 0x204ec14b0001)) (q (w 0x51c00040c1863a 0x32618f8000818b 0x802065c04504fd 0x8ac00040cf808a) (w 0x37618b800081af 0x2076c10f0001 0xc6400040f1841e 0x416196800081e7))) (q (q (w 0x2084c97d0001 0x259c000410b8682 0x44e5f38000821f 0x208ac0450df5) (w 0x31cc000411f95fe 0x4ae6278000824f 0x2097cc7d0001 0x3434000413399fe)) (q (w 0x4e60228b30826f 0x209dcd1d0001 0x834000413f86f6 0x51e49580008287) (w 0x20a4c8810001 0x24ec000414b924e 0x54624b8000829f 0x20acc3c30001))))) (q (q (q (q (w 0xf2400041198232 0x5761e8800082b7 0x20b0c3b30001 0xfec000416b9a8a) (w 0x5c61b0800082df 0x2022c04500cd 0xd6c0d34001810e 0x8845cf861080cf)) (q (w 0x21e17387a10bda 0x2840518c750c69 0x21c08a40a181c2 0x28e1cc8308810f) (w 0x54206fc0df0591 0x2282070c2f30376 0x63444f41158b2a 0x300c5a789c082eb))) (q (q (w 0x16002889f0042 0x6ba010c7271079 0x13f20bdc7d90f4a 0x16c42d81110b9e) (w 0x1f6443088670f4a 0x191c388405b80ae 0x16c1fb886310be 0x217417388670f6e)) (q (w 0x60602b817a80b7 0xcf202dc05d00b6 0x16c06b4183998e 0x6161a489f880b7) (w 0x21ca0c5c18d01b1 0x63644e888b02e6 0x37a20c7c4b517a5 0x1d7c3c8876506aa)))) (q (q (q (w 0x9ac445419990b2 0xd2412b8053088e 0x29c1eb800b02ea 0x3a408d80390976) (w 0x26242a1403985ce 0x210460686bf14ea 0xec6f480e301ce 0x21640cc817d0e6a)) (q (w 0xb9c3b5877511ea 0x1ac41fa8b148077 0x1d0c173876b081a 0x1dc02240e38ebe) (w 0x28a0ccc8a302fb 0x15f43938a0f03e6 0x1e9444588871112 0xb22051c0570fb2))) (q (q (w 0xe640db893f0c5a 0x100c20983fd00f6 0x5dc1eb83490d56 0x1dac3ba871502b2) (w 0x15c3ec88df05ce 0x1ee0518141027a 0x147451e84b50405 0x67e44d85e91242)) (q (w 0x20fc63a832f141d 0x1f643d2819f00f6 0x1ee51580a300ae 0x1acc1a487870b61) (w 0x24841be80d307ae 0x227401e88a30d56 0x198409e814100f6 0x15c3ec88df02b2)))))) (q (q (q (q (q (w 0x1ee051804b0146 0x32c1cf87051295 0x18bc25d84b7053e 0x31d43bb880d141e) (w 0xe409e8841107e 0x216401d824d088e 0x5641f680a300f6 0x1f5c18087d90f4a)) (q (w 0x35c02d805d00ae 0xee4b280448073 0x15f403dc07300ee 0x252c37b80ce8147) (w 0x2a6c29381010442 0x2c5403987270bd2 0x222c44388890086 0xb9c3d0876b10d6))) (q (q (w 0x33e7048ab68197 0x33c206818d1145 0x4e42d48016831b 0x15f411182a50c92) (w 0x382443884fb147a 0x15c071841110de 0x1f6446f82e70f8e 0x5e0a0851d0d56)) (q (w 0x5c01e819910e5 0x124c025813d0282 0xf63ec87a500ae 0x13fc24f83ef02bd) (w 0x111c074813d0282 0x63401e8859054e 0x1aac28e8c5b06fa 0x1d943d282690196)))) (q (q (q (w 0x60c47a876b0eae 0x1dd4173875f0fb2 0x17401c80d700ae 0x12422a80668073) (w 0xf62ed808d16da 0x310401e82ab10ad 0x217c42d888317e2 0x20cc0bf805b00ba)) (q (w 0x63c3cd403d8072 0x941a4801f022e 0x56405383d702ea 0x220c62082ab10ae) (w 0x20cc01e885f10b6 0xe40bf802707ee 0xf6a00fc85d00ba 0x1aac20183d70046))) (q (q (w 0x237c42d885f0e3a 0x15c02e81590fb2 0x310442e80d7003e 0x11200fc01f061a) (w 0x1cc03b88e3089a 0x1e9442b871d10c2 0x216c06b80238fb2 0x7e02b801f00ba)) (q (w 0x29a012c34907c1 0x96400f40398aa6 0x12d413884ae807b 0x15f42d280f906d6) (w 0x223c4438c450d62 0xc043ec88df10d6 0x1160eb88630fae 0x5cc0398965010d))))) (q (q (q (q (w 0x1f643d288570742 0x1260eb800b10c6 0x2c5420684bd0671 0x12443782630742) (w 0x1d7c3a1876b04da 0xea024c2e710c6 0x21dc08a83a100e6 0x2c3ec87a50092)) (q (w 0x2c5201dc04503ae 0xec022c8711c22 0xee43182e70ed6 0x217c42b8a6910cd) (w 0x218c01d83f710c2 0x21fa01dc7d911be 0x3443c400f801e 0x2432006c86b0fda))) (q (q (w 0x1acc3998519088a 0x1cc51b89650d7e 0x3442b83a1137e 0x36173876b001e) (w 0xdac00282670265 0x34001c1190006 0x310405581d10016 0x17401d886703a2)) (q (w 0x2e01e8057003e 0x21b404183f700f5 0x224c44c896d1a6e 0x1e940058891110a) (w 0x17402b803d0fb2 0x9406c400b81ae 0x1c9c1cc81f30802 0x221c444857d141e)))) (q (q (q (w 0x3e02b8860801b 0x23841a480d3006d 0x69c17781510352 0x96070807d027e) (w 0xb9c3b58c890fcd 0xdd42464025804a 0x4cc07882fb0192 0x38409f81a7014e)) (q (w 0x4c406440378aa6 0x3201dc1f30642 0x218c3ec87a5004a 0x3642f800f00ae) (w 0x3e01380371881 0x960c8820902a9 0x163c22286270111 0x168c1cc834909fe))) (q (q (w 0x18241ed83fd07fe 0x1d9417387c70ed6 0x100c3ec88df0ebe 0x36c0d3403d91aa) (w 0x126070804112ee 0x16e1a2841b01b5 0x69c177809b01dd 0x56c03bc0e102c6)) (q (w 0x2224708803c80f7 0x15c007800d1136 0xf602e801f0016 0x2203ecb4907b5) (w 0x69a03dc55300f6 0x1ec020810300b6 0x15f403e405b81c2 0x16e02d800c80f7))))))) (q (q (q (q (q (q (w 0x2684497815d0589 0x1ec07084030836 0x237c173876b10f2 0x100c03d407d8fb2) (w 0x3402b807d0d56 0x3602d87d911be 0x14740bc81770675 0xfb4006888710fa)) (q (w 0x15c007803d00b6 0x217402e801f0016 0x3b40b7815a801b 0xa041f98aea801f) (w 0x10344df834f0cda 0x226c444887110fe 0x1d943ab87430ed6 0x5a01ec2e70ebe))) (q (q (w 0x3824067804b0202 0x2f4417387a10926 0x32c3ec87a50afa 0x5e173876b008a) (w 0x5c43780e30629 0xec30d40178196 0x2ca4067827109f6 0x1aca01dc86910ea)) (q (w 0x2c542ae89650022 0x1ac41d0829900e6 0x1d94180803b081a 0xf4065876b0f8e) (w 0xb9c3af87d7002e 0x15c006805d10c6 0x1844b183ea8023 0x40c0d3842f0bfe)))) (q (q (q (w 0x42c1e380090082 0x21ac03687ed0322 0xd200bc00301c2 0x2954007888d026e) (w 0x12d440c80490962 0x24842018131026a 0x9dc1b886ab0096 0xee02b80170006)) (q (w 0x12d408580490011 0x235442381910806 0x5f201ece110fe6 0x12d45a840458afa) (w 0xf41d08921127e 0x15c00b803b00da 0x722001c00304ee 0x15f4021834f0f12))) (q (q (w 0x21ac443888910f2 0x1f6446f82e70ed6 0x12d43228a50802f 0x111c49088031402) (w 0x21c4434857d0312 0x8d4140403b90de 0x226c43f866d07e6 0xd2c43e403d80e6)) (q (w 0xf41d08965008a 0x5c01d8073137e 0x1d5c3b287a50006 0xb9c3af87d90ed6) (w 0x4430480570cc2 0x3400f800b00ba 0x111c1d087848007 0x217c42d8857069e))))) (q (q (q (q (w 0x112005c3f710c2 0x25943ec87a500e6 0x22144498d3710da 0x3400580031122) (w 0xe06b805d00ae 0x3662005c1cd10c1 0x115c5ff81570eda 0x221c3938888801b)) (q (w 0x27e41a482508023 0x218402f87d911be 0x5e02e805703e6 0x7e42c87fd04e5) (w 0xc02b812d002d 0x46008888a802f 0x2a002c0f10009 0x7cc00b87d90f4a))) (q (q (w 0xd8a00bc05d00ae 0xa201dc1590316 0xc84014c0c904e2 0x15c00b803d91fa) (w 0x4b4011885a802f 0x1740018057002e 0x84420401781ae 0x30400b4021907e)) (q (w 0x8c02b803a8047 0x1740c0804380ba 0x73c3be8152808b 0x1ba45ea82670d16) (w 0xc3c8814d01b2 0x17402180450262 0x93a00bc0170046 0x35a011c1e703c2)))) (q (q (q (w 0x1cd44194017802e 0x10e42c875f0d92 0x127a024c4ed0505 0x12e0748447045a) (w 0x24c202dc0c10075 0x4c52384ed0ada 0x61a009c02702fe 0x11402fc17f016e)) (q (w 0x5e06b8003002e 0x1dd438a80df17a9 0x186419868b008b 0x1d5c008804b0041) (w 0x8642c81590ebe 0x2b142138a91032d 0xd142408a5f02b6 0x234c32b848f1542))) (q (q (w 0x28ac2168a5d14b6 0x3cc06e802109b6 0x15c0ac81f301da 0xec001801700ba) (w 0x2972010c05d00ae 0x27943fd8af90902 0xe1c4b4404b89b6 0x299c52f834314fe)) (q (w 0x6ba025c4db0096 0x15c54380210f1e 0x12c021402180ba 0x15c010813100b6) (w 0x8602e80170006 0x3cc061800d1589 0xc01d81a702b6 0x33d4502403b80ae)))))) (q (q (q (q (q (w 0xb445e7803b0a16 0x28ac52f87c10fa6 0x5640ae805d09b6 0xc2128167061a) (w 0xf1201dc021002e 0x10944db83fd154a 0x2164116879a8097 0x12c41984b502b2)) (q (w 0x84001815900ba 0xe9201dc0570076 0x27a430c86e9000a 0x2a345d984810ce6) (w 0x1626d851f14ce 0x18640d3867f0999 0x12e0ae86e904ce 0x271c02581f30015))) (q (q (w 0x15c01684b50006 0x37945668e128017 0x29fc0c884730b46 0x2c2b880eb179e) (w 0x1f6446f878f0a3e 0xb425a8a8712a6 0x216402b804302ee 0x5c02e8021000a)) (q (w 0x1606b803b0006 0x5fc2b984170aed 0xc00b800500be 0xb44ae89968017) (w 0x12d427788eb0ffa 0xc00b800b00ba 0x1401383f702fe 0xe8454f400581ae)))) (q (q (q (w 0x205a005c33b06aa 0x218442b885b0616 0x2640498008802f 0xb619088fc8043) (w 0x31c05e403b81ae 0x1b640dd8303001a 0x35c1d1814901ee 0x56c078800309da)) (q (w 0x3cc05380050aa6 0x154c02b805d01e2 0x35c01d8029000a 0xacc0d3402980ae) (w 0x52400681bb017a 0x29c66080d50746 0x56c00881350f22 0x7cc07680f101e6))) (q (q (w 0x17402b85530006 0x1406b8029102e 0x35c01680c8801b 0x35c006803c8023) (w 0x23c053400d80ae 0x154c00180f102b6 0x2812014c00501ae 0x150433d8657006a)) (q (w 0x28ac52e85c514b6 0x38406b84db011e 0x1740018039005b 0xd6002800d00ae) (w 0x32401a86670215 0xb401b802901c2 0x3402b805d0006 0xb2c55d4035800a))))) (q (q (q (q (w 0x34014803501b2 0x17400280d700ae 0xa60098628801b 0x36001800d08c6) (w 0x29a01ac12d0005 0x3c40ad81a70082 0x14070855301da 0x2f3c0b58aaa806f)) (q (w 0x136c51580770f82 0xdc01284250aa6 0x1406b800300de 0x1bc01c402580ae) (w 0xde00280d70006 0x9401b8b7d06a1 0xc0068425006a 0x35a006c057000a))) (q (q (w 0x15c006805d02f6 0x216c1d080a2804b 0x1e9442f886110ae 0x3402e80358fb2) (w 0x9406b805f00ae 0x195c4e3400d8006 0x9240548621057a 0x374177815105ae)) (q (w 0x3c0d3809501e6 0x14070800301da 0x96060800c801f 0x2434f840316d5) (w 0x142a986e904ae 0x12d425680a6806f 0x2e409d82df115a 0xc8401b80070162)))) (q (q (q (w 0xb9c3d0800d11fa 0x142a9805d00ae 0x29a012c02510ce 0x940d7403785f6) (w 0x15c3ec87a500ba 0x4b401a402581ae 0x9402f805d01ae 0xda012c00300ae)) (q (w 0xc2a9805d005a 0x1402b8025001a 0xb402e81ae805b 0x35c02b87d90f4a) (w 0x58c17781a6805b 0x4c43c880d505ae 0x17c007809101c2 0xc0068025005a))) (q (q (w 0x111c0274003800a 0x21644848b0f1086 0x614002c75f0eae 0x17402b858903c6) (w 0x299442d400d8006 0x9640b800f9066 0x26ec00f8e19058d 0x9441984ed0ffa)) (q (w 0x1dd436487570e2a 0xc0f188590ebe 0x3402e80570b12 0x2182006c00d0052) (w 0x3406b401f99b6 0x215c19a885a801b 0x218c012c05d10c2 0x15c00681f30053)))))))) (q (q (q (q (q (q (q (w 0x4602b8011001b 0x216a016c1250505 0x3a444b4035826a 0x20cc2c481e310b2) (w 0xc11b85c90352 0x1624006801104e2 0x1374094403780ae 0xb244dd80d5032a)) (q (w 0x273a01cc8330586 0x11421d806101aa 0xab418380390d42 0x1dd438a8271052e) (w 0xc2e482fd0352 0x1ac442e40398b12 0xb0c4dd885709ba 0x12b425a883310c6))) (q (q (w 0x9c401c80bb0166 0x17240d487750e2a 0x20ca01cc5890006 0x6a401c8859007e) (w 0x4413880030b92 0x1c54006805d0b12 0xde02b80370eea 0xc01b81bd01b1)) (q (w 0x6a401f4037801a 0x16243ba87150b92 0x44138800300ae 0xe601b883307ee) (w 0x99405680b30059 0xd940ef8023052e 0xdc0bf80390346 0x35c00680110006)))) (q (q (q (w 0x2341b389f8801b 0x227c2cc89f88023 0x2343e68023811a 0x2f4c3fe402d81da) (w 0x260442d8ba301aa 0xde42c84f30336 0x323c27a81230239 0x196448c803701a2)) (q (w 0xf141ee834507b2 0xd2430c83fd0732 0xb412489f9025e 0x37456c80110066) (w 0xc34078805d012a 0x56c07683a9034e 0x340468589079e 0xf3c0ad80810006))) (q (q (w 0x3400183a9034e 0xb6046858901da 0x20d2019c2671839 0x2ed40324037852a) (w 0x2f3417f8919057a 0xe606384350efa 0x132449f843f1589 0x217442d88570742)) (q (w 0x3c4063803910c2 0x3b40168033034e 0x25456c80dd00ba 0xc1cb815b001a) (w 0x5a019c08d0b12 0xcc01ac817006a 0xce046802d00ba 0x218442d834b10ad))))) (q (q (q (q (w 0xcc01dc8590073 0x3cc016808d00ba 0xc840a787c8805b 0xce00183ab10ce) (w 0x216c087852503e9 0x20cc074805d102e 0x32402e8032807b 0x38fa019c02d001a)) (q (w 0xe5c3a7810b181e 0x58c0d340418006 0x1040a686d4808b 0x15c2c48033005a) (w 0x43c4cd400d801a 0x3a4164870d1326 0x9c406c81a91066 0xcc006886710b2))) (q (q (w 0x304006c0d7005a 0x254c30d8b0e805b 0x3a436d86dd040a 0x21644c088330e6a) (w 0x1061d680088067 0x12e00180990126 0x102027c02d001a 0x1a9a020c0c5013a)) (q (w 0x20fc41c85e90a4a 0x10440b89d91082 0xc43381e310b2 0x1624016800d0262) (w 0x5a02dc04f00ae 0xa9c42c8397028e 0x162400681310006 0x1d7c3b286c9009e)))) (q (q (q (w 0x1ba202dc05700b6 0x16641ed405f805a 0xcc21280d907fe 0x12c02f874f028e) (w 0x16c0068131075a 0x15c2c48003005a 0x13c02080168067 0x4c400180570066)) (q (w 0x216a00bc02d001a 0x51c40b85550042 0x1d7c3b283f70262 0xb40068003075a) (w 0xc07e80d7002e 0x12d405a8908801b 0x8642c867b002f 0xacc07f83270999))) (q (q (w 0xf5c1a48021020e 0x69c04080f10046 0x17400880ed0722 0x2342c48003001a) (w 0x2f432b84668023 0xaf2010c081057a 0x12c4259866b015e 0x69c2cd803b0102)) (q (w 0x3b404685890722 0xc00680dd00ba 0x2c7c25080bc8047 0x166433a867b0576) (w 0xe440d380810046 0xc006808d0b12 0x25a401d402381da 0x4402e859b0cd6)))))) (q (q (q (q (q (w 0x16241c881a70cae 0x340768003011a 0x16644e9867a805b 0x8c05482bd005a) (w 0xe440d380dd0102 0x3407680030b12 0xda011c08d0022 0x12c2016c7751a1e)) (q (w 0x2472019c59b1932 0x115c019859906de 0x300a019c9ef017a 0x249201dc59b1932) (w 0x2164019803b0b32 0xb7c08382b3005a 0x20407881a90046 0x16241c881a700ba))) (q (q (w 0x340768003011a 0x460ad889f0022 0x1a8200bc01710b1 0x3fc32b834711fe) (w 0x31c0408021057a 0x2e1c17083c48043 0x3fc04580bd07fa 0x31c01081070d42)) (q (w 0x8606e805d0102 0x84011c03d10b1 0xe440d3815b01e2 0x16241248af301da) (w 0x440068501011a 0x2340f980290006 0x222c2f4860e8023 0x3a402984471112)))) (q (q (q (w 0xd2417387a1006e 0x17442c82570b46 0xe5c1cd859d0b42 0x162400181c7079e) (w 0x195c4f14021811a 0x31c04284a51a9e 0x2c6c5f888831882 0x204001800d08c6)) (q (w 0x218c012802982fe 0x7cc010815b0022 0x2342c48391034e 0x3040768003001a) (w 0x2b5c4d180fa8023 0x4ac1ab81a68043 0xc0088171046e 0x11c3d98218804b))) (q (q (w 0x19dc2cc840111d2 0x32459982a90cea 0x5c458d8237029e 0x94004802301b2) (w 0xc00681710042 0x10f2012c05d0022 0x1ba4119816d186e 0x162411b814f027e)) (q (w 0x8cc374402d80ae 0x2b40168bcd02da 0x2c6c0d3814f0192 0x3402b8589046e) (w 0x1c02e80110006 0x14040064007804a 0x1c011802d8006 0x5c1a488e8800f))))) (q (q (q (q (w 0x2dcc05e80ff09d2 0xac415c8677005a 0x1c04080c9056e 0x174008800d004a) (w 0x5e0a7812a800f 0x5b41f281610339 0x2c6426d806302ca 0x41400684ad09c6)) (q (w 0x9601f80368047 0x270c0d487750e2a 0x1ebc056802310b2 0x414064812704e2) (w 0x162411b8017034e 0x174008800300ae 0xd5c1984017800e 0x159c4b8807e8047))) (q (q (w 0x49c3d784ad096a 0x5c4c080230192 0x15c3af891f0022 0x2812016c05d000e) (w 0x8c06481270f5e 0x5c008800d005a 0x5c01180c8805b 0x9c401240178022)) (q (w 0x270c0d480170047 0x1dd4016871510b2 0x17400180570b12 0x28d41374017800e) (w 0x5b42cc87b3049e 0x2c6407d8059023e 0x19d42dc80090dc2 0xb6001800d0cee)))) (q (q (q (w 0x21644e181a90049 0xaa43ba8715005a 0x9c404082ad055e 0x17400180850192) (w 0x15c0b881a50346 0x5e0038011002e 0x1c00b80570069 0x2e54010400780ba)) (q (w 0x15c2c4805d0086 0x5e00381310006 0x5c02b81470069 0x19a003c00700ba) (w 0x118c6204017827e 0x32200bc00d002e 0x1c540d4814f0046 0x270c01a83f70eea))) (q (q (w 0x162411b805d002e 0xeb4003802700ae 0x216a010c0030022 0x1d940a384730016) (w 0x17402b80170ebe 0xfdc01380210262 0xc00883ad000e 0x310402880008017)) (q (w 0x118c31480091106 0xe4006817f0052 0x1c00583f700ba 0x16240018011075a) (w 0x32546ba400180ae 0x2fc451182f709de 0x2c000805d028e 0x441d6800702fe))))))) (q (q (q (q (q (q (w 0x606b8003001a 0x16241ea814b0089 0x1e001805701ae 0x2e15782a90f15) (w 0x109442c8ce510b5 0x1f72008c47b0a76 0x216c62089810652 0x4c40a380110062)) (q (w 0x64425a800b0192 0x69424687cd0796 0xf541a481c7000e 0x162402e8bb1025e) (w 0x406b85b300ae 0x542000c003001a 0x3400081c5005e 0x5945f840018006))) (q (q (w 0x23b43f3400382fe 0x312c00040078036 0x9d43a6830e8017 0x5140fb86bf06a6) (w 0x9f405080e501d2 0x23842d385a903fa 0x16dc38e81b30e4e 0x1f6446f885f10c2)) (q (w 0x2a1c4c9878f1066 0x36000886300ae 0x312c3f383cd1175 0x1ea008c1b300d6) (w 0x4441940178852 0x3402b885f0002 0x218400b87e6801b 0x215a008c06b1896)))) (q (q (q (w 0x1cd406a885911ce 0x1dd447a80790f22 0x6e28081e2802f 0x8ec280810d013d) (w 0x2172010c00d0016 0x3c0bc88170846 0x1b2403587e710b6 0x52007c0010ebe)) (q (w 0x1d5c1f68867000e 0x1ac1f6800f0ebe 0x8442c80078002 0x400b81770d0a) (w 0x3e006800b0b16 0x21640bb805d000d 0x3c2c4801b002e 0x34005858b0002))) (q (q (w 0xde405f8ac8800f 0x216408d8005161e 0x6d40c98816800b 0x3e42d87e7088e) (w 0x216407483ed0009 0x3a002c07500e2 0x1452183e70732 0xe3c2c5806b00ba)) (q (w 0x162411f8859000e 0x4006800b00ae 0x7040a840059066 0x74121400785e6) (w 0x2b3c40b842310ba 0xfb402e810f10b6 0x1f9c2c5875f0eca 0x140442c800100d6))))) (q (q (q (q (w 0x274200bc861001f 0x91412088bb149e 0x44442f83990e4e 0x1e840008863002e) (w 0x2184543878f05ce 0x3c008885e802f 0x15c0008861002e 0x3e00587d70f02)) (q (w 0xe64029817706a9 0x109c48583fd0692 0x216c00a87e7088e 0x1d7c3b283ed10b2) (w 0x16240f1806b00ba 0x2c000858b00ae 0x91400f4011801e 0x217c431871d045e))) (q (q (w 0x1f5c3c0886710c2 0x15c0008a870f1e 0x223a008c00f0022 0x208200bc8990efe) (w 0x11bc25a82e70f6e 0x6c26980168037 0x4845ad84b50b46 0x247c02b858908de)) (q (w 0x1bf416040178ebe 0x5442d8447159e 0xfb4433885900ba 0x1d7c3b287570b16) (w 0x440078005002e 0x4b450a40158016 0x54008805d0c9e 0x15c002800b001e)))) (q (q (q (w 0x6e1698898802f 0x25b4442877310f5 0x6e1d8801b0156 0x30e461d8a19136d) (w 0x17400d842507fe 0x5402b80170762 0x3c00580050022 0x3e17a8150800b)) (q (w 0x15c2c4802b0395 0x20cc07480530692 0x216c2238c410016 0x17400283f70002) (w 0x27406680028023 0x53c004806900a2 0x154c00382f50212 0x2fc4620800b0022))) (q (q (w 0x2b52001c0051106 0x1f1c02b886101ea 0xc433886305ce 0x1d52001c05d10b6) (w 0xfdc42d8817088e 0x291a003c00500ba 0x1f5c10284b502fe 0xfdc41980e9004e)) (q (w 0x1c002800b00ba 0x29454940158006 0x12d421381570506 0x126414d8bcd01aa) (w 0x5fc1a4835f00a6 0x111c3af87570016 0x5a200bc00507ee 0x196432d848f010a)))))) (q (q (q (q (w 0x5fc1af8017179a 0x51c002800b08c6 0x15c2c4885b009a 0xc003846300ba) (w 0x14013800b0762 0x1445b24003802a 0x3200ac019071a 0x5400440178006)) (q (w 0x154c17a800f0212 0xc0058001002e 0x144418bf11882 0x191c388885c802b) (w 0x217c431801510ce 0xfdc00182e70f6e 0x145c5f24003800a 0x5fc52384b50a9e))) (q (q (w 0xfdc3af87650eae 0xc003885b0092 0xe02e80050016 0x1541f281130011) (w 0x2a641788433034e 0x1e2148b8f1bb6 0xd3400488a9034d 0x264418bf10286)) (q (w 0x155c24c80e70809 0x24043af875700a6 0x38342e685210a46 0x111c3af8a870eca) (w 0x24430864707ee 0x17442d801103e2 0x5fc5c7800710ce 0xc00581870852)))) (q (q (w 0x1e002888317e2 0xeec0074009801a 0x1dca006c4291bb6 0x17442d805712da) (w 0x154c00688670156 0x444180070012 0xc0c3800b07ee 0x4c5114001800a)) (q (w 0x14000809708c6 0x6b800b0006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h32 h55 h59 h61 h62 h79 h95 h96 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3925 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1044 u17 17),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u7 Z362 7),Z4120,(R u7 Z362 7),(R u7 Z362 7)⟩,(R Z1259 u17 17),(R u98 Z2151 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R Z563 u79 79),(R Z1445 u96 96),(R Z2299 u61 61),Z3546⟩,⟨(R u15 Z778 15),(R u34 Z1813 34),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),Z2043,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4156,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1299 18),Z2198,(R u63 Z3236 63)⟩,⟨Z606,Z1500,(R u62 Z2335 62),Z3595⟩,⟨(R u82 Z906 82),Z1866,(R (R Z2646 u119 119) u123 123),Z3826⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4046,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u7 Z1132 7),Z2065,(R u125 Z2957 125)⟩,⟨Z486,Z1349,Z2231,Z3328⟩,⟨(R u15 Z633 15),(R u98 Z1735 98),(R Z2378 u126 126),Z3684⟩,⟨Z952,(R Z1900 u97 97),Z2692,Z3864⟩⟩,⟨⟨⟨Z289,(R (R Z4074 u32 32) u96 96),Z289,Z289⟩,Z1211,Z2103,Z3071⟩,⟨(R u15 Z524 15),Z1398,Z2258,Z3465⟩,⟨Z715,Z1779,Z2450,Z3737⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),(R u125 Z2744 125),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3931,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1053,Z2016,Z2859⟩,⟨⟨Z392,Z4128,Z392,Z392⟩,Z1265,(R u98 Z2158 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z575,Z1455,(R u125 Z2308 125),Z3560⟩,⟨(R u15 Z784 15),(R u98 Z1829 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3799⟩⟩,⟨⟨⟨Z176,Z3959,Z176,Z176⟩,(R u18 Z1094 18),Z2047,Z2921⟩,⟨⟨(R u65 Z434 65),Z4162,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z614,(R u62 Z1520 62),Z2342,Z3632⟩,⟨Z917,(R Z1874 u33 33),Z2654,Z3833⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4054,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,Z2077,(R u62 Z2971 62)⟩,⟨Z492,(R Z1367 u59 59),Z2236,Z3337⟩,⟨Z651,Z1746,(R u63 Z2388 63),Z3703⟩,⟨Z963,(R u34 Z1906 34),(R Z2699 u114 114),Z3874⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4103,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1218,(R Z2112 u97 97),(R Z3096 u59 59)⟩,⟨(R u15 Z531 15),(R Z1415 u32 32),Z2265,Z3491⟩,⟨Z720,Z1790,Z2459,Z3756⟩,⟨(R u82 Z1009 82),(R u98 Z1950 98),(R u62 Z2755 62),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1064,Z2025,(R Z2883 u55 55)⟩,⟨⟨(R Z400 u71 71),Z4135,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1274,Z2166,(R u62 Z3195 62)⟩,⟨Z595,(R Z1471 u61 61),(R u125 Z2321 125),Z3577⟩,⟨Z816,(R u98 Z1839 98),(R (R Z2616 u55 55) u59 59),Z3805⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4034,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1113 82),Z2054,(R (R Z2934 u59 59) u61 61)⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),(R u63 Z3272 63)⟩,⟨Z618,(R (R Z1552 u96 96) u126 126),Z2356,Z3639⟩,⟨Z934,Z1881,(R Z2673 u50 50),Z3840⟩⟩,⟨⟨⟨Z275,Z4060,Z275,Z275⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2088 u33 33),(R Z2989 u50 50)⟩,⟨Z504,Z1381,Z2247,Z3439⟩,⟨Z664,Z1764,(R u63 Z2396 63),Z3718⟩,⟨(R Z969 u81 81),(R u34 Z1917 34),(R (R Z2721 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4109,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1235,Z2117,Z3117⟩,⟨Z546,Z1428,Z2269,Z3500⟩,⟨(R u15 Z725 15),(R Z1795 u97 97),(R (R Z2482 u111 111) u128 128),Z3762⟩,⟨Z1021,(R u7 Z1965 7),(R u62 Z2762 62),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3949,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1071 u81 81),Z2039,Z2904⟩,⟨⟨(R Z404 u71 71),Z4139,(R Z404 u71 71),(R Z404 u71 71)⟩,(R Z1286 u81 81),(R Z2191 u59 59),(R u62 (R Z3199 u61 61) 62)⟩,⟨Z600,(R u125 Z1491 125),Z2330,Z3585⟩,⟨(R (R Z826 u79 79) u96 96),Z1852,Z2630,Z3813⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4040,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1120 82),Z2058,Z2946⟩,⟨(R u65 Z450 65),(R u82 Z1332 82),Z2226,Z3321⟩,⟨Z628,(R u63 Z1571 63),Z2364,Z3651⟩,⟨(R Z940 u17 17),Z1892,Z2681,Z3859⟩⟩,⟨⟨⟨Z282,(R (R Z4068 u32 32) u96 96),Z282,Z282⟩,Z1186,Z2096,(R (R Z3012 u114 114) u126 126)⟩,⟨(R u15 Z517 15),(R Z1391 u123 123),Z2254,Z3460⟩,⟨(R Z670 u79 79),(R Z1769 u33 33),(R u63 (R u15 Z2402 15) 63),Z3724⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R u125 Z2734 125),Z3884⟩⟩,⟨⟨⟨(R u15 (R u7 Z320 7) 15),Z4114,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,Z1247,(R u34 Z2128 34),(R Z3121 u123 123)⟩,⟨Z558,Z1440,Z2281,Z3521⟩,⟨(R u15 (R u7 Z738 7) 15),(R u34 Z1801 34),(R Z2487 u128 128),Z3773⟩,⟨Z1032,(R (R Z2005 u111 111) u119 119),(R Z2776 u50 50),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3928,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1046 u17 17),Z2011,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u7 Z363 7),Z4121,(R u7 Z363 7),(R u7 Z363 7)⟩,(R Z1260 u17 17),(R u98 Z2152 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R Z564 u79 79),(R Z1446 u96 96),(R Z2300 u61 61),Z3547⟩,⟨(R u15 Z779 15),(R u98 Z1826 98),Z2525,Z3789⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3956,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z1081 18),Z2044,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4158,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1303 18),Z2200,(R u63 Z3246 63)⟩,⟨Z610,(R u62 Z1507 62),(R u62 Z2337 62),Z3596⟩,⟨(R u82 Z907 82),Z1867,Z2647,Z3829⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4048,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u7 Z1135 7),Z2067,(R Z2962 u123 123)⟩,⟨Z488,(R Z1363 u59 59),Z2232,Z3331⟩,⟨(R u15 Z634 15),(R u98 Z1736 98),(R Z2379 u126 126),Z3686⟩,⟨Z960,(R Z1901 u97 97),Z2693,Z3866⟩⟩,⟨⟨⟨Z293,(R (R Z4075 u32 32) u96 96),Z293,Z293⟩,Z1212,Z2106,(R Z3092 u59 59)⟩,⟨(R u15 Z525 15),Z1403,Z2259,Z3467⟩,⟨Z716,Z1780,Z2453,Z3738⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),(R u125 Z2746 125),Z3901⟩⟩⟩,⟨⟨⟨⟨Z88,Z3934,Z88,Z88⟩,Z1057,Z2017,Z2872⟩,⟨⟨Z395,Z4129,Z395,Z395⟩,Z1267,(R u98 Z2160 98),(R (R u125 Z3175 125) u126 126)⟩,⟨Z588,Z1464,Z2309,Z3572⟩,⟨(R u15 Z786 15),(R u98 Z1836 98),Z2594,Z3800⟩⟩,⟨⟨⟨Z184,Z4018,Z184,Z184⟩,(R u82 Z1103 82),Z2051,Z2922⟩,⟨⟨(R u65 Z437 65),Z4163,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1319 82),(R Z2218 u111 111),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z615,Z1532,(R u62 Z2343 62),Z3633⟩,⟨Z922,(R Z1875 u33 33),Z2655,Z3835⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4055,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1176 u71 71) u95 95),Z2080,(R u62 Z2972 62)⟩,⟨Z497,Z1369,Z2240,Z3339⟩,⟨Z652,Z1751,(R u63 Z2390 63),Z3704⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),Z2700,Z3875⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z4104,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,Z1224,(R Z2114 u97 97),Z3111⟩,⟨Z532,(R Z1420 u32 32),Z2266,Z3493⟩,⟨Z721,Z1791,Z2460,Z3758⟩,⟨(R u82 Z1010 82),Z1955,Z2756,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1065,Z2028,(R Z2884 u55 55)⟩,⟨⟨(R Z401 u71 71),Z4136,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1277,Z2170,(R u62 Z3196 62)⟩,⟨Z597,(R Z1473 u61 61),(R u125 Z2322 125),Z3578⟩,⟨Z818,(R u98 Z1840 98),(R (R Z2619 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4035 u32 32) u96 96),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1114 82),Z2055,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u65 Z446 65),(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3317⟩,⟨(R u15 Z621 15),(R u63 Z1566 63),Z2357,Z3641⟩,⟨Z935,Z1882,Z2678,Z3848⟩⟩,⟨⟨⟨Z276,Z4061,Z276,Z276⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2091,Z2994⟩,⟨(R Z510 u66 66),(R Z1388 u95 95),Z2250,Z3445⟩,⟨(R Z666 u79 79),Z1765,(R u63 (R u15 Z2398 15) 63),Z3719⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),(R (R Z2722 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z4110,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,Z1236,(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z547,Z1429,Z2270,Z3505⟩,⟨(R u15 (R u7 Z726 7) 15),(R Z1796 u97 97),(R (R Z2484 u111 111) u128 128),Z3763⟩,⟨Z1023,(R u7 Z1971 7),(R u62 Z2767 62),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3950,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1072 u81 81),Z2040,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z405,Z4153,Z405,Z405⟩,Z1288,(R Z2193 u59 59),(R u62 (R Z3200 u61 61) 62)⟩,⟨Z603,(R u125 Z1492 125),Z2331,Z3589⟩,⟨(R (R Z827 u79 79) u96 96),Z1854,(R (R Z2641 u119 119) u123 123),Z3814⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4041,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1121 82),Z2060,Z2948⟩,⟨(R u65 Z452 65),(R u82 Z1334 82),Z2228,Z3323⟩,⟨(R u15 Z630 15),(R u63 (R u15 Z1572 15) 63),Z2368,Z3661⟩,⟨Z948,Z1893,Z2682,Z3860⟩⟩,⟨⟨⟨Z283,(R (R Z4069 u32 32) u96 96),Z283,Z283⟩,Z1189,Z2097,(R (R Z3013 u114 114) u126 126)⟩,⟨(R u15 Z518 15),(R (R Z1392 u95 95) u123 123),Z2255,Z3462⟩,⟨Z694,(R Z1770 u33 33),Z2435,Z3726⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R u125 Z2735 125),Z3885⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4115,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1248,(R u34 Z2135 34),(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z559 u79 79),(R Z1441 u96 96),Z2283,Z3524⟩,⟨(R u15 (R u7 Z741 7) 15),(R u34 Z1802 34),Z2488,Z3774⟩,⟨Z1038,(R (R Z2006 u71 71) u111 111),Z2782,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,Z2013,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z373,Z4124,Z373,Z373⟩,Z1262,(R u98 Z2154 98),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z565,Z1447,(R Z2302 u61 61),Z3553⟩,⟨(R u15 Z781 15),(R u98 Z1827 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3791⟩⟩,⟨⟨⟨Z172,Z3957,Z172,Z172⟩,(R u18 Z1083 18),Z2045,Z2912⟩,⟨⟨(R u1 Z423 1),Z4159,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),Z2205,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z612,(R u62 Z1509 62),(R u62 Z2339 62),Z3613⟩,⟨(R u82 Z910 82),Z1868,Z2652,Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4050 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u7 Z1141 7),Z2070,Z2965⟩,⟨Z489,(R Z1364 u59 59),Z2233,Z3333⟩,⟨Z643,(R u98 Z1739 98),(R Z2380 u126 126),Z3691⟩,⟨Z961,(R Z1903 u97 97),(R Z2696 u114 114),Z3868⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4076 u32 32) u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1214,Z2109,(R Z3093 u59 59)⟩,⟨(R u15 Z529 15),Z1404,Z2261,Z3488⟩,⟨Z718,Z1781,Z2456,Z3739⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R Z2749 u119 119),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3935,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1058,Z2019,(R Z2880 u55 55)⟩,⟨⟨Z398,Z4130,Z398,Z398⟩,Z1271,(R u98 Z2161 98),(R u62 Z3193 62)⟩,⟨Z590,(R Z1469 u61 61),(R u125 Z2310 125),Z3574⟩,⟨Z790,(R u98 Z1837 98),Z2598,Z3801⟩⟩,⟨⟨⟨Z185,(R (R Z4019 u32 32) u96 96),Z185,Z185⟩,(R u82 Z1107 82),Z2052,Z2932⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1322 82),(R (R Z2219 u111 111) u123 123),(R u63 Z3269 63)⟩,⟨Z616,Z1534,Z2344,Z3635⟩,⟨Z924,(R Z1877 u33 33),Z2656,Z3837⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4056,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1177 u95 95) u119 119),Z2083,(R u62 Z2977 62)⟩,⟨Z498,Z1370,Z2241,Z3341⟩,⟨Z653,Z1754,(R u63 (R u15 Z2392 15) 63),Z3706⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),Z2706,Z3876⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),Z4105,(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,Z1227,(R Z2115 u97 97),Z3112⟩,⟨Z541,Z1423,Z2267,Z3495⟩,⟨Z722,Z1792,Z2472,Z3759⟩,⟨(R u82 Z1011 82),Z1958,Z2757,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1069,Z2031,Z2898⟩,⟨⟨(R Z402 u71 71),Z4137,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1282 u81 81),Z2172,(R u62 Z3197 62)⟩,⟨Z598,(R u125 Z1480 125),(R Z2324 u111 111),Z3579⟩,⟨Z821,(R u98 Z1841 98),(R (R Z2620 u55 55) u59 59),Z3808⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4038,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1115 82),Z2056,(R (R Z2938 u59 59) u61 61)⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),Z2223,Z3318⟩,⟨(R u15 Z622 15),(R u63 Z1568 63),Z2359,Z3642⟩,⟨Z936,Z1887,Z2679,Z3854⟩⟩,⟨⟨⟨Z277,Z4063,Z277,Z277⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2093,Z2995⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),Z2252,Z3452⟩,⟨(R Z667 u79 79),Z1766,(R u63 Z2399 63),Z3721⟩,⟨(R u18 Z974 18),(R u34 Z1924 34),(R (R Z2724 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),Z4111,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,Z1239,(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z548,Z1430,Z2273,Z3506⟩,⟨(R u15 (R u7 Z729 7) 15),Z1799,(R (R Z2485 u111 111) u128 128),Z3764⟩,⟨Z1025,(R Z1979 u55 55),(R u62 Z2768 62),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1074 u81 81),Z2041,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z406,Z4154,Z406,Z406⟩,(R u18 Z1293 18),(R Z2195 u59 59),(R u62 (R Z3201 u61 61) 62)⟩,⟨Z604,(R u125 Z1493 125),(R u62 Z2332 62),Z3591⟩,⟨(R (R Z828 u79 79) u96 96),Z1855,(R (R Z2642 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4044,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,Z2063,(R u125 Z2955 125)⟩,⟨Z455,Z1337,Z2229,Z3325⟩,⟨(R u15 Z631 15),(R u63 (R u15 Z1573 15) 63),Z2370,Z3670⟩,⟨Z950,Z1894,Z2690,Z3861⟩⟩,⟨⟨⟨Z287,(R (R Z4070 u32 32) u96 96),Z287,Z287⟩,Z1192,Z2100,(R (R Z3016 u114 114) u126 126)⟩,⟨(R u15 Z519 15),(R (R Z1393 u95 95) u123 123),Z2256,Z3463⟩,⟨Z695,Z1777,Z2446,Z3733⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),Z2736,Z3886⟩⟩,⟨⟨⟨Z353,Z4118,Z353,Z353⟩,Z1251,(R u98 Z2145 98),(R Z3123 u128 128)⟩,⟨(R Z560 u79 79),(R Z1442 u96 96),Z2285,Z3538⟩,⟨(R u15 Z747 15),(R u34 Z1810 34),Z2499,Z3784⟩,⟨Z1039,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2783,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,Z2014,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z391,Z4127,Z391,Z391⟩,Z1264,(R u98 Z2157 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨Z569,Z1453,Z2307,Z3559⟩,⟨(R u15 Z782 15),(R u98 Z1828 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3793⟩⟩,⟨⟨⟨Z174,Z3958,Z174,Z174⟩,(R u18 Z1087 18),Z2046,Z2920⟩,⟨⟨(R u1 Z424 1),Z4160,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1308 18),Z2211,(R u63 (R u62 Z3265 62) 63)⟩,⟨Z613,(R u62 Z1510 62),(R u62 Z2341 62),Z3620⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1872,Z2653,Z3831⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4053,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1151 u55 55),Z2076,(R u62 Z2966 62)⟩,⟨Z491,(R Z1366 u59 59),Z2235,Z3335⟩,⟨Z650,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2385 63),Z3697⟩,⟨Z962,(R Z1904 u97 97),(R Z2697 u114 114),Z3873⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4077 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1215,(R Z2111 u97 97),(R Z3094 u59 59)⟩,⟨(R u15 Z530 15),Z1414,Z2262,Z3489⟩,⟨Z719,Z1789,Z2458,Z3741⟩,⟨(R u82 Z1008 82),(R u98 Z1949 98),Z2753,(R (R Z3903 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3937,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1063,Z2020,(R Z2881 u55 55)⟩,⟨⟨Z399,Z4131,Z399,Z399⟩,Z1273,(R u98 Z2163 98),(R u62 Z3194 62)⟩,⟨Z593,(R Z1470 u61 61),(R u125 Z2319 125),Z3575⟩,⟨Z814,(R u98 Z1838 98),(R (R Z2615 u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨Z186,Z4032,Z186,Z186⟩,(R u82 Z1109 82),Z2053,(R (R Z2933 u59 59) u61 61)⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),(R Z2220 u123 123),(R u63 Z3270 63)⟩,⟨Z617,(R (R Z1548 u96 96) u126 126),(R u62 Z2345 62),Z3637⟩,⟨Z926,Z1880,(R Z2671 u50 50),Z3839⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4059,(R Z244 u71 71),(R Z244 u71 71)⟩,(R (R Z1178 u71 71) u119 119),(R Z2086 u33 33),(R u62 Z2978 62)⟩,⟨Z501,Z1375,Z2242,Z3385⟩,⟨Z663,Z1763,(R u63 Z2394 63),Z3716⟩,⟨(R Z967 u81 81),(R u34 Z1916 34),Z2710,Z3878⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4108,(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1234 u96 96),(R Z2116 u97 97),Z3113⟩,⟨Z542,Z1424,Z2268,Z3496⟩,⟨Z723,(R Z1794 u97 97),Z2476,Z3760⟩,⟨(R u82 Z1012 82),(R u7 Z1962 7),(R u62 Z2761 62),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z3946 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1070 u81 81),Z2033,Z2901⟩,⟨⟨(R Z403 u71 71),Z4138,(R Z403 u71 71),(R Z403 u71 71)⟩,(R Z1285 u81 81),Z2174,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z599,(R u125 Z1482 125),Z2329,Z3582⟩,⟨(R (R Z824 u79 79) u96 96),Z1850,Z2623,Z3809⟩⟩,⟨⟨⟨Z194,Z4039,Z194,Z194⟩,(R u82 Z1119 82),Z2057,(R u125 Z2944 125)⟩,⟨(R u65 Z449 65),(R u82 Z1331 82),Z2224,Z3319⟩,⟨Z625,(R u63 (R u15 Z1569 15) 63),Z2362,Z3644⟩,⟨Z937,Z1888,Z2680,Z3858⟩⟩,⟨⟨⟨Z281,(R (R Z4067 u32 32) u96 96),Z281,Z281⟩,Z1182,Z2094,Z3007⟩,⟨(R u15 Z513 15),(R (R Z1390 u95 95) u123 123),Z2253,Z3458⟩,⟨(R Z668 u79 79),(R Z1768 u33 33),(R u63 (R u15 Z2401 15) 63),Z3722⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R (R Z2726 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u15 (R u7 Z318 7) 15),Z4112,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,Z1242,(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z554,Z1436,Z2276,Z3517⟩,⟨(R u15 (R u7 Z735 7) 15),(R u34 Z1800 34),(R (R Z2486 u111 111) u128 128),Z3769⟩,⟨Z1027,Z1985,(R u62 Z2773 62),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,Z2042,(R Z2908 u119 119)⟩,⟨⟨(R u1 Z411 1),Z4155,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1297 18),(R Z2196 u59 59),(R u63 Z3235 63)⟩,⟨Z605,(R Z1494 u95 95),Z2333,Z3594⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1860,(R (R Z2645 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4045,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,Z2064,(R u125 Z2956 125)⟩,⟨Z460,Z1341,Z2230,Z3327⟩,⟨(R u15 Z632 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2376 u126 126),Z3682⟩,⟨Z951,Z1898,Z2691,Z3863⟩⟩,⟨⟨⟨Z288,(R (R Z4073 u32 32) u96 96),Z288,Z288⟩,(R Z1203 u32 32),Z2102,(R (R Z3017 u114 114) u126 126)⟩,⟨Z522,Z1394,Z2257,Z3464⟩,⟨Z707,Z1778,Z2448,Z3735⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),(R u125 Z2743 125),Z3895⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4119,(R u7 Z361 7),(R u7 Z361 7)⟩,(R Z1256 u17 17),(R u98 Z2148 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨(R Z561 u79 79),(R Z1443 u96 96),(R Z2297 u61 61),Z3543⟩,⟨Z777,(R u34 Z1812 34),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3786⟩,⟨Z1043,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2795,Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
