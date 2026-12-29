import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2574050 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094042157) (lf 63228026200147) (lf 139104597409980)) (node (lf 114361021636748) (lf 4094107701) (lf 12765570287955625000986) (lf 3227973)) (node (lf 1269787) (lf 16980091053) (lf 1859683) (lf 3391869)) (node (lf 53328528777233) (lf 129207314784459) (lf 139104127393965) (lf 1294366))) (node (node (lf 891803995751907463) (lf 3154468903) (lf 1744981) (lf 3326211)) (node (lf 7748434236364146507923) (lf 11437260579666835849238) (lf 53332555816989) (lf 3408215)) (node (lf 102814874558603) (lf 1507504) (lf 15638257863) (lf 119856431841296)) (node (lf 96218610196615) (lf 15906480331) (lf 132506990543024) (lf 113262180548666))) (node (node (lf 11476885643) (lf 132503030849705) (lf 9003002018649834406036) (lf 3522847)) (node (lf 30238650327059) (lf 833265998702641304) (lf 139103322218709) (lf 3309923)) (node (lf 85837127663781805736280084) (lf 127007083520135) (lf 128108541313192) (lf 123155503644696)) (node (lf 15637749927) (lf 1712209) (lf 2007157) (lf 1687630))) (node (node (lf 5301985297) (lf 63225878470707) (lf 1777753) (lf 3473719)) (node (lf 118209782210711) (lf 1548349) (lf 6376087583) (lf 3285391)) (node (lf 2214846487) (lf 14564335817) (lf 129207784521898) (lf 128653330300956)) (node (lf 10994736874783114616842) (lf 114912858284177) (lf 1892567) (lf 128657893703776)))) (node (node (node (lf 9799024774) (lf 11879686315) (lf 63228026183699) (lf 1056831)) (node (lf 3422773267) (lf 12685058227) (lf 121510733439131) (lf 3342663)) (node (lf 50031738724379) (lf 9298010295745849426076) (lf 194621209395299) (lf 3383707)) (node (lf 1417385) (lf 129207314768011) (lf 1135039063399170220) (lf 123156980039726))) (node (node (lf 92919001391241) (lf 96768768688294) (lf 7852466261) (lf 3514795)) (node (lf 86321931657363) (lf 12416639127) (lf 68725987057693) (lf 3211609)) (node (lf 120407194820755) (lf 1745097) (lf 127008828350631) (lf 131951059927056)) (node (lf 127005875364007) (lf 14027432077) (lf 64329148555347) (lf 126456320278586))) (node (node (lf 24740957921293) (lf 11879686289) (lf 12617996333166656897046) (lf 3309863)) (node (lf 47832447049751) (lf 11584834534455804051498) (lf 139103322218653) (lf 3457383)) (node (lf 103914386186381) (lf 963883583378350214) (lf 1630362445917470794) (lf 133051108442136)) (node (lf 12416524425) (lf 62128917192783) (lf 1675407238955171892) (lf 126458199326806))) (node (node (lf 3154370567) (lf 102816619602099) (lf 12691760790363645214744) (lf 3309881)) (node (lf 7896026205551489900678) (lf 11658900734476825231388) (lf 1843297) (lf 3482023)) (node (lf 10671571094) (lf 14564270217) (lf 62129722712109) (lf 138548935098396)) (node (lf 129204361732267) (lf 132506252353741) (lf 2072701) (lf 138553498501216)))) (node (node (node (lf 581639) (lf 12685025453) (lf 133605361361107) (lf 8658067553)) (node (lf 10403094675) (lf 12416622741) (lf 990912328639266970) (lf 3440975)) (node (lf 50031738740763) (lf 4228309039) (lf 16242262243) (lf 3506559)) (node (lf 1368103) (lf 5436448843) (lf 13577380161132188991568) (lf 117659958689846))) (node (node (lf 900812294652502150) (lf 1450033) (lf 16443416787) (lf 3244303)) (node (lf 117108525703317) (lf 31339772813337) (lf 123709890977997) (lf 3490139)) (node (lf 120409073868947) (lf 47834058006599) (lf 62129454243913) (lf 85772107743256)) (node (lf 1384489) (lf 5302214727) (lf 1666395641519685682) (lf 138550948364346))) (node (node (lf 918828892453707914) (lf 16174686353) (lf 14564384967) (lf 3359023)) (node (lf 87421443301511) (lf 103916399648939) (lf 8265136760400524181660) (lf 3359083)) (node (lf 846763051944411276) (lf 5436416071) (lf 130307900334283) (lf 95667980976156)) (node (lf 32438747504683) (lf 53331750395921) (lf 139104664330421) (lf 123159932829786))) (node (node (lf 9961593097067841011718) (lf 133603213598867) (lf 123709622509721) (lf 3506491)) (node (lf 101715094462613) (lf 16980091067) (lf 106390194929471084095471648) (lf 3178869)) (node (lf 18144022470681) (lf 58829979639883) (lf 13429788193594314162220) (lf 113260301500446)) (node (lf 129204361715851) (lf 123709085524113) (lf 14020102025498824900668) (lf 138553901154406)))) (node (node (node (lf 13355786375) (lf 15906349229) (lf 133605361344659) (lf 3195139)) (node (lf 14161207443) (lf 16443154581) (lf 1810525) (lf 3162451)) (node (lf 87421711769739) (lf 12617973936) (lf 1612345848116297766) (lf 86871082516496)) (node (lf 56628540203047) (lf 7315529805) (lf 132507057660081) (lf 128655075131446))) (node (node (lf 614411) (lf 11879702701) (lf 14564368533) (lf 3359007)) (node (lf 1237015) (lf 12416639145) (lf 121510733455517) (lf 3375457)) (node (lf 8043618171440365453450) (lf 12027736546106405347334) (lf 132506789404873) (lf 102264782405656)) (node (lf 7046897705) (lf 114363102478534) (lf 16443662515) (lf 126457662455886))) (node (node (lf 3154255879) (lf 63225610018867) (lf 118211661586583) (lf 3522863)) (node (lf 100615985488019) (lf 103366643826858) (lf 6510338127) (lf 3178861)) (node (lf 990895282651824268) (lf 14027399367) (lf 129758144512202) (lf 117658213859356)) (node (lf 58827831894059) (lf 132505178595533) (lf 138554908508340) (lf 133055537627226))) (node (node (lf 5436219409) (lf 1089973376486105234) (lf 977398781112287384) (lf 3350935)) (node (lf 972878684850667668) (lf 139100906021021) (lf 15101296856) (lf 3449251)) (node (lf 53328528793625) (lf 12175328513094859710474) (lf 139104127639757) (lf 126454441230366)) (node (lf 1053944578930204810) (lf 8855378520966094717072) (lf 139104664527037) (lf 1966192))))) (node (node (node (node (lf 1138823) (lf 7315267629) (lf 63227623530515) (lf 139104597278908)) (node (lf 114361021636744) (lf 7852204085) (lf 12765570287955624935450) (lf 3293509)) (node (lf 17044376608779) (lf 16980091037) (lf 63229100089443) (lf 3416479)) (node (lf 53328528744465) (lf 129207314800843) (lf 1135039063399416012) (lf 138549069316126))) (node (node (lf 84122371432583) (lf 11142112670088899674150) (lf 5973385299) (lf 3350935)) (node (lf 15944596496403) (lf 11437260579116744491030) (lf 68725718605853) (lf 3424599)) (node (lf 120407060603019) (lf 630857) (lf 128108608413863) (lf 123154966773776)) (node (lf 100616656707719) (lf 13758980237) (lf 132506722107568) (lf 117660227125306))) (node (node (lf 13624369291) (lf 11879702673) (lf 1761367) (lf 3178789)) (node (lf 47830836371475) (lf 1531963) (lf 123709890928797) (lf 3342691)) (node (lf 85837127663781805736280076) (lf 127008023109831) (lf 131957033337000) (lf 126454038577176)) (node (lf 12416589993) (lf 53331750412365) (lf 68727329415253) (lf 138552290541646))) (node (node (lf 3154370571) (lf 63225610002451) (lf 53332287348821) (lf 3506487)) (node (lf 6715326495144419672198) (lf 68723570860085) (lf 6376054863) (lf 3375473)) (node (lf 2080595991) (lf 15638077641) (lf 1941613) (lf 131951865233436)) (node (lf 10994736881380184383498) (lf 132506252353743) (lf 1892535) (lf 131956428636256)))) (node (node (node (lf 1105927) (lf 12684992683) (lf 12470404365078758055954) (lf 778303)) (node (lf 5570256915) (lf 12148170901) (lf 121510733373595) (lf 3162443)) (node (lf 32437673615379) (lf 4228341815) (lf 133606435250403) (lf 3408255)) (node (lf 1482921) (lf 981897982156300426) (lf 1974385) (lf 1425454))) (node (node (lf 110512261177481) (lf 11812593834) (lf 6241820693) (lf 3547567)) (node (lf 99516071190675) (lf 12282290327) (lf 68725718491165) (lf 3359067)) (node (lf 102815008776331) (lf 1745101) (lf 15503777959) (lf 133050571571216)) (node (lf 127005338427527) (lf 15906611405) (lf 64329148424243) (lf 128655343566906))) (node (node (lf 95118293049483) (lf 16174686381) (lf 12617996333166656798742) (lf 3162411)) (node (lf 47832446984199) (lf 11584834534455804051482) (lf 139103053717661) (lf 3506535)) (node (lf 121506572230797) (lf 1035941177416278150) (lf 1630362445917470762) (lf 1245208)) (node (lf 15637881001) (lf 53331750412305) (lf 139104664576213) (lf 133055269191766))) (node (node (lf 5301854215) (lf 102816485367955) (lf 123709622509781) (lf 3391803)) (node (lf 7896026205551422750854) (lf 12685107381) (lf 53332555800609) (lf 3506545)) (node (lf 1302682) (lf 15638012041) (lf 68727060930637) (lf 95668115193886)) (node (lf 129205167038635) (lf 123709085556881) (lf 68727329366077) (lf 128658296356966)))) (node (node (node (lf 4765048839) (lf 11879686285) (lf 120410819158163) (lf 8657969249)) (node (lf 12013707411) (lf 16443187381) (lf 120960977617050) (lf 3457359)) (node (lf 50031738707987) (lf 4228309023) (lf 1892455) (lf 3539327)) (node (lf 30239724216359) (lf 6241755211) (lf 13577380161132188794928) (lf 119858981978166))) (node (node (lf 1138699) (lf 62125695688749) (lf 14295916693) (lf 3178773)) (node (lf 117110136316053) (lf 31339772715033) (lf 139103322218715) (lf 3539291)) (node (lf 120409073868939) (lf 56630687948871) (lf 62129454243881) (lf 86871619387416)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 1666395090623021106) (lf 117661569302606))) (node (node (lf 2080514059) (lf 8855234388183685070992) (lf 119311441649815) (lf 3408175)) (node (lf 100615985504407) (lf 103916399648923) (lf 9298154428528259072156) (lf 3391851)) (node (lf 990878240020267148) (lf 5973286983) (lf 130307900334251) (lf 100066027552796)) (node (lf 58827026571307) (lf 62128917192721) (lf 138554908754132) (lf 126458467762266))) (node (node (lf 9961593105863934033926) (lf 837769598330101906) (lf 119311441666201) (lf 3522875)) (node (lf 101715094462601) (lf 103916399665309) (lf 106390194929471083827036192) (lf 3309941)) (node (lf 18144022470673) (lf 50033081278475) (lf 139104396091627) (lf 117658348077086)) (node (lf 129205167022219) (lf 132505178546321) (lf 14020102025498824769596) (lf 131957099724906)))) (node (node (node (lf 11208417415) (lf 15906218125) (lf 981902380739747986) (lf 3227907)) (node (lf 12013756563) (lf 1499191) (lf 53332555817045) (lf 3277139)) (node (lf 102815008792731) (lf 12617973936) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 56628540137479) (lf 7315628109) (lf 132506789224625) (lf 131953610063926))) (node (node (lf 10403029131) (lf 97318524526737) (lf 16443482325) (lf 3408159)) (node (lf 30238650343447) (lf 12416639129) (lf 139103053766861) (lf 3490145)) (node (lf 8043618172539877081226) (lf 118211393167559) (lf 132506789404841) (lf 113259898847256)) (node (lf 11879653543) (lf 13960339658) (lf 134706483716307) (lf 128656685744206))) (node (node (lf 5301739527) (lf 63225878454323) (lf 14430134423) (lf 3309875)) (node (lf 118208171532435) (lf 103366643826842) (lf 6510338079) (lf 3244397)) (node (lf 1302559) (lf 14564270279) (lf 129758144512170) (lf 119857237147676)) (node (lf 58827026554891) (lf 114912858316945) (lf 1990887) (lf 1785946))) (node (node (lf 96766755176584) (lf 1482805) (lf 1794139) (lf 3547567)) (node (lf 7969822186296669536392) (lf 12685058205) (lf 15101296848) (lf 3187075)) (node (lf 53328528793617) (lf 12175328519691929477130) (lf 139104127639725) (lf 128653464518686)) (node (lf 4094009387) (lf 8855446076609772716176) (lf 139104664395965) (lf 138554572243056))))) (node (node (node (node (lf 1204359) (lf 7315365933) (lf 63228026216531) (lf 139104060407996)) (node (lf 3422740499) (lf 7852236853) (lf 12765570287405265141786) (lf 3342661)) (node (lf 32437673631771) (lf 139100905971869) (lf 194620672491619) (lf 3506557)) (node (lf 434221) (lf 120410416439435) (lf 1080994218401956012) (lf 100067235512366))) (node (node (lf 92918464454791) (lf 97318524510375) (lf 6241820755) (lf 3449251)) (node (lf 29139004497941) (lf 101717107957911) (lf 68725987057749) (lf 3490135)) (node (lf 120409073885339) (lf 178126521466952) (lf 15504007367) (lf 126453501706256)) (node (lf 127004935774343) (lf 14832771277) (lf 1085497268139327664) (lf 119859250413626))) (node (node (lf 13624500363) (lf 16174686383) (lf 48934106488855) (lf 3309861)) (node (lf 47832446984211) (lf 33539064422427) (lf 139103322218701) (lf 3408231)) (node (lf 103914386186389) (lf 118211393151111) (lf 1925227) (lf 128653061865496)) (node (lf 11879653513) (lf 44535523155985) (lf 68727329415221) (lf 119861129461846))) (node (node (lf 5301854219) (lf 11289920813158069854226) (lf 53332287348809) (lf 3522871)) (node (lf 7896026205551489900690) (lf 68723570860077) (lf 6376054815) (lf 3408241)) (node (lf 86441664369572614550798358) (lf 14027399305) (lf 68727060930667) (lf 133051376877596)) (node (lf 102816082665643) (lf 123709085573265) (lf 1761463) (lf 133055940280416)))) (node (node (node (lf 188423) (lf 11611234445) (lf 12470512453668838203410) (lf 210015311609918)) (node (lf 5570453523) (lf 16443154611) (lf 120410684874907) (lf 3244363)) (node (lf 50029859659795) (lf 4228341807) (lf 15705358563) (lf 3441023)) (node (lf 1482925) (lf 1053955576194228362) (lf 62129722695761) (lf 102266795671606))) (node (node (lf 110512261243017) (lf 11812593830) (lf 14564368595) (lf 3383707)) (node (lf 117108257235091) (lf 828762948696850582) (lf 105181121517887267174711324) (lf 3391835)) (node (lf 120407194820747) (lf 14228750536) (lf 1044962122311188646) (lf 1179664)) (node (lf 819750800968704134) (lf 15906480269) (lf 1666395641519816786) (lf 131953878499386))) (node (node (lf 95118293082253) (lf 11879653521) (lf 12617996332616565440534) (lf 3309867)) (node (lf 87421443301523) (lf 11584834534455803985946) (lf 139103053652125) (lf 3539303)) (node (lf 103914386137229) (lf 1035945575462789254) (lf 1630362445917274154) (lf 138548666662936)) (node (lf 15637749897) (lf 62127843434513) (lf 139104664576181) (lf 1753174))) (node (node (lf 5301985287) (lf 133603213615283) (lf 119311441764505) (lf 3440955)) (node (lf 1253401) (lf 12685107373) (lf 106390194929471084095537232) (lf 3391859)) (node (lf 1302678) (lf 1663051) (lf 68727060930605) (lf 100066161770526)) (node (lf 102816082649227) (lf 132505178579089) (lf 68727329235005) (lf 131956831289446)))) (node (node (node (lf 10134560903) (lf 15906250925) (lf 133605361377491) (lf 3162371)) (node (lf 10403111059) (lf 12685058197) (lf 120960977551514) (lf 3490127)) (node (lf 50031738707979) (lf 4228243487) (lf 57731273482311) (lf 83572547584016)) (node (lf 56628540153895) (lf 7315497035) (lf 132507057856721) (lf 123157516910646))) (node (node (lf 221195) (lf 62125695688745) (lf 14832836821) (lf 3375389)) (node (lf 954862087250813074) (lf 1405154423310975000) (lf 123709890977949) (lf 3342685)) (node (lf 6862900449933387776138) (lf 56630687883271) (lf 1621353597059530792) (lf 95667712540696)) (node (lf 3825606697) (lf 114912858300615) (lf 16443662563) (lf 119860592590926))) (node (node (lf 5301739531) (lf 1466419) (lf 14564384919) (lf 3440943)) (node (lf 118208171548823) (lf 103916399583387) (lf 6510338139) (lf 3441003)) (node (lf 990895282651873428) (lf 7047028807) (lf 130307900137643) (lf 102265050841116)) (node (lf 58827831877675) (lf 101553901283135817486237712) (lf 138554908754100) (lf 128657491050586))) (node (node (lf 1187857) (lf 1089973376620331187) (lf 123709622493337) (lf 3178813)) (node (lf 828746454143238280) (lf 139100906021045) (lf 123709890961617) (lf 3342709)) (node (lf 53328528793629) (lf 58829979607051) (lf 132507057873101) (lf 119857371365406)) (node (lf 837765199746654346) (lf 132506252353681) (lf 14020102025498287898684) (lf 1917034)))) (node (node (node (lf 13355901063) (lf 1433647) (lf 1089988771796639890) (lf 3260675)) (node (lf 14161240211) (lf 11437260579666835947558) (lf 53332555817037) (lf 3293523)) (node (lf 120407194837147) (lf 1540280) (lf 1612345298024710182) (lf 102264245534736)) (node (lf 10847144907794660253702) (lf 14027432139) (lf 132506990739664) (lf 1490998))) (node (node (lf 11476770955) (lf 132503030849709) (lf 14832803989) (lf 3440927)) (node (lf 47830836387863) (lf 12416622745) (lf 121510733389981) (lf 3514795)) (node (lf 1286173) (lf 127007486189767) (lf 132506789159081) (lf 117657945423896)) (node (lf 12416524455) (lf 13960339654) (lf 16309313715) (lf 131955220676686))) (node (node (lf 3154370577) (lf 63225475784723) (lf 14430036119) (lf 3408183)) (node (lf 100615985488007) (lf 103366643761306) (lf 6376087639) (lf 3309933)) (node (lf 18144022454295) (lf 15638012103) (lf 129758144315562) (lf 123155772080156)) (node (lf 58827831861259) (lf 123709085573321) (lf 1990871) (lf 138553095848026))) (node (node (lf 114358941221000) (lf 3825639475) (lf 51133398278171) (lf 3178821)) (node (lf 972878684850667656) (lf 16980091061) (lf 15101264080) (lf 3219847)) (node (lf 18143888220177) (lf 120410416455883) (lf 139104396091597) (lf 131951999451166)) (node (lf 3020251149) (lf 1728595) (lf 139104127525053) (lf 1982578))))) (node (node (node (node (lf 1204363) (lf 90673421238059478307651596) (lf 50033618214931) (lf 1139544861982818492)) (node (lf 5570224147) (lf 12416622771) (lf 121510733439179) (lf 3211591)) (node (lf 50029859676187) (lf 139100905906333) (lf 194621209362531) (lf 3359103)) (node (lf 160532187676712) (lf 129206509461643) (lf 1135037413930401964) (lf 102266258800686))) (node (node (lf 110511187370119) (lf 96768768688294) (lf 7852433491) (lf 3482023)) (node (lf 10182981059645284720658) (lf 12416639155) (lf 68725987057741) (lf 3539287)) (node (lf 102815008776339) (lf 1679561) (lf 15504007335) (lf 128652524994576)) (node (lf 100617059360903) (lf 15906513101) (lf 1990771) (lf 123157785346106))) (node (node (lf 15944059559947) (lf 132503030849681) (lf 12617996333166656897094) (lf 3326245)) (node (lf 30238650327047) (lf 32439015923739) (lf 123709890863261) (lf 3424615)) (node (lf 121506572230805) (lf 127007486173319) (lf 59930564976683) (lf 131951596797976)) (node (lf 15637815465) (lf 53331750412361) (lf 1675403390463148084) (lf 123159664394326))) (node (node (lf 5301985291) (lf 11289920815357093109778) (lf 53332287348761) (lf 3178809)) (node (lf 7896026202252887867526) (lf 68723570860061) (lf 6375989279) (lf 3457393)) (node (lf 10671571094) (lf 15638143177) (lf 62129722712141) (lf 1277980)) (node (lf 96218878664843) (lf 132505178595473) (lf 133056343752886) (lf 1835104)))) (node (node (node (lf 319495) (lf 15906218155) (lf 120410953392339) (lf 8658067569)) (node (lf 10134659219) (lf 12685090997) (lf 120960977617098) (lf 3342667)) (node (lf 32437673615371) (lf 4228341791) (lf 16242229475) (lf 3473791)) (node (lf 12081004712) (lf 1053962173263995018) (lf 62129722695729) (lf 113261912113206))) (node (node (lf 900812294115631238) (lf 11745444006) (lf 14832804051) (lf 3211535)) (node (lf 99516339658901) (lf 1515577) (lf 123709890978005) (lf 3440987)) (node (lf 120409073901723) (lf 1630279) (lf 1908841) (lf 138548129792016)) (node (lf 1035927981128999046) (lf 1695823) (lf 1666395641519816754) (lf 1523770))) (node (node (lf 918828891648401546) (lf 16174686377) (lf 14564384979) (lf 3457325)) (node (lf 118207768879251) (lf 11584834533905444192282) (lf 9298167940976811344076) (lf 3309929)) (node (lf 121508719730837) (lf 1646665) (lf 1630361895557480490) (lf 86871887822876)) (node (lf 1400875) (lf 62128917192781) (lf 134706483601589) (lf 138552827412566))) (node (node (lf 5301985311) (lf 133603213631667) (lf 123709622509769) (lf 3473723)) (node (lf 84122774184073) (lf 12685107357) (lf 106390194929471084095537184) (lf 3424627)) (node (lf 10671571094) (lf 50033081294923) (lf 13429734148749316948012) (lf 102265185058846)) (node (lf 129205167055019) (lf 132506252353737) (lf 14020102025498824900700) (lf 1884262)))) (node (node (node (lf 11208302727) (lf 12684992653) (lf 120410953375891) (lf 3187075)) (node (lf 12013723795) (lf 16443220149) (lf 120410617757850) (lf 3244369)) (node (lf 87421711769747) (lf 12685090993) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 30239724199943) (lf 6241787981) (lf 132507057856689) (lf 126456051843126))) (node (node (lf 352267) (lf 62125695688721) (lf 16443449557) (lf 3490077)) (node (lf 954862087519248530) (lf 12416639157) (lf 139103053766869) (lf 3318163)) (node (lf 8043492070650799079562) (lf 12027664488512367419398) (lf 1621357445551554600) (lf 100065759117336)) (node (lf 7046832169) (lf 114363102478534) (lf 16443662547) (lf 123159127523406))) (node (node (lf 2080514055) (lf 32439284441139) (lf 14430134471) (lf 3457327)) (node (lf 118207768879239) (lf 102816351084699) (lf 6510338135) (lf 3457387)) (node (lf 990895282651873420) (lf 5973352521) (lf 129207851638955) (lf 113260167282716)) (node (lf 32438747488267) (lf 123709085573325) (lf 134706416484532) (lf 131956025983066))) (node (node (lf 5436088337) (lf 1089971177462849682) (lf 123709622395033) (lf 3309885)) (node (lf 972861642219094152) (lf 139100906021037) (lf 123709823844560) (lf 3252619)) (node (lf 18144022437905) (lf 12175256455500821782538) (lf 132507057873069) (lf 123155906297886)) (node (lf 1053937981860438154) (lf 8265082710607389065360) (lf 139104664527069) (lf 138554169589866)))) (node (node (node (lf 13356032135) (lf 3288719403) (lf 1089990970819895442) (lf 3293443)) (node (lf 14161436819) (lf 11437260579666835947542) (lf 68725987057755) (lf 3342675)) (node (lf 102814874558611) (lf 1540272) (lf 15638257891) (lf 113259361976336)) (node (lf 100617059377319) (lf 14832738507) (lf 132506990739632) (lf 138550679928886))) (node (node (lf 13624254603) (lf 11879702697) (lf 16443416725) (lf 3490079)) (node (lf 47832447000599) (lf 12416524441) (lf 139103053766813) (lf 3162467)) (node (lf 85835946946058649289785356) (lf 113812943986823) (lf 131957033582760) (lf 119856968712216)) (node (lf 11342766217) (lf 13893189830) (lf 1099011914909499570) (lf 133054732320846))) (node (node (lf 5301854225) (lf 32439284424723) (lf 972895731106496662) (lf 3424567)) (node (lf 118208171532423) (lf 102816283967642) (lf 6376087631) (lf 3342701)) (node (lf 2214846491) (lf 13490512009) (lf 1062978719843958954) (lf 126454307012636)) (node (lf 10994520702001000833034) (lf 132505178595529) (lf 1990839) (lf 126458870415456))) (node (node (lf 936845489248239752) (lf 4094074931) (lf 12765570287955625001034) (lf 3195205)) (node (lf 972878684850651272) (lf 12684992669) (lf 123709823844560) (lf 3375485)) (node (lf 53328528777241) (lf 129206509478091) (lf 139104396091565) (lf 133051511095326)) (node (lf 7315234859) (lf 50033618231379) (lf 139104597410012) (lf 2064508))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20061e484d90765 0xeea401c3610659 0xd641dd48058782 0x1743924807877e) (w 0x18e638486389013 0xeea32ac6f90ca9 0x4443d3480b87b6 0x11ce239832c901b)) (q (w 0x1ea2328c7090ca1 0x1832407c7d30222 0x1ae2316c62d0e0e 0x1c2438348118e12) (w 0x13cc409c60d0d72 0x1fb41e98724902b 0x1a0c35b8644902f 0x1b2240cc325030e))) (q (q (w 0x206e28e86c98c4e 0x200a40ec383091d 0x20861de881f873a 0x1b8a411c39d0779) (w 0x209e38388258e12 0xf861ed83e10659 0x8ba414c62b0c81 0x664111482b83de)) (q (w 0x20be1e083bc905b 0x194611186510dc5 0x20c63eb84a10ec5 0x1c4a419c7110c19) (w 0x190441ac60d0c56 0x20de19783bc8c83 0x20e60b6809502d5 0xefa41dc0d102d9)))) (q (q (q (w 0x9c400448219042 0x20fe1f283bc907b 0x9ca420c23d0455 0x83c3004843850e) (w 0x15cc2ce48458416 0x13ec216881e908f 0x212624a849309f2 0x63a425c5730ab1)) (q (w 0x11dc27e484d857a 0x21461f184fc909f 0x5a2429c0d502d9 0x1af435d485581aa) (w 0x1a4e374869290af 0x13f242cc24f0641 0x1af434a485b87de 0x1896312865e8d2b))) (q (q (w 0x1aae35c87090d55 0x19aa384c6290ce1 0x217631d866b8e06 0x22384c7090d61) (w 0x218608b885f8232 0x1304431c3dd0659 0x13e427e8865898a 0x21a61a183b690cf)) (q (w 0x1832435c4b110c5 0xf5c27d470d8e1a 0x11dc23a832d098a 0x20d4332486d90ce) (w 0x1314260832c906b 0x21c610a831e90df 0x2132439c3010c0a 0xdf424a4875857e))))) (q (q (q (q (w 0x11b423948778976 0x137c27187c488e7 0x195e31386568f8b 0xcb243cc45d077d) (w 0x4b4004487b87ae 0x21fe314866290fb 0x123a440c63f0542 0x220e25984fb103e)) (q (w 0x18f4351c6f90d45 0x175c1d385fe8c7b 0x34c07a4885865a 0x18ac32c48878576) (w 0x1a4635186908cb3 0xc7a444c1e70455 0x2236180888b8472 0x1c02447c4bb0659))) (q (q (w 0x18a431f47018e06 0x18fe11f818e8c53 0x1e343c2889185d6 0x4ac0b548938422) (w 0x225e1768874912b 0x1e3244cc239031d 0x8e43c34897912e 0x226e3c688750622)) (q (w 0x63a44ec67d0649 0x188c323489f857e 0xe1424a4623830e 0x228606681688c8f) (w 0x82416c48a3824e 0xb6a452c2ed0636 0x49c00448a785e2 0x3840b648a98256)))) (q (q (q (w 0x22ae122831a81c3 0xb2c456c66b0cb9 0x142c2ad48af8546 0x22ce09481689163) (w 0x1a8445ac7030d59 0x22e619d83bc916f 0x22ee3e183e30ff5 0x1f9a45ec3ef10dd)) (q (w 0x184c3f348bf8c22 0x195632a865e9183 0xf5c1dd839f09f5 0x230e125831e8cbf) (w 0x53c05b48c58602 0x53e0478295087a 0x231e07f80fd09f2 0xa540488145016d))) (q (q (w 0x221c46381690872 0x231e15d831d01a6 0x8ba464c385091d 0x13843ed41a98352) (w 0x139c3e048cb8f02 0x13943e644e78f02 0x51c05b48cd8f02 0x15020a3c091087a)) (q (w 0x233e2d0859f06c6 0x67e0cf823f0459 0x1ea43bc81050ebd 0x1c4635e871091a3) (w 0xb62460c8c10ff1 0x168a469c2eb04d2 0x1b9a46ac36106ce 0x128c3e846278c4e)))))) (q (q (q (q (q (w 0x1622373c75d0fd2 0x70c18f48d7874e 0x21f246cc2930582 0x5b40b580d1019a) (w 0x23761a383bc91b7 0xb3246fc4d70fcd 0xb02470c2e703b2 0x117a471c189031a)) (q (w 0x9da472c32f07fa 0x239e16c82dd0136 0x19b4474c6f90ddd 0x23b601e807a91d7) (w 0x167a368c8250da1 0xe9c2c348258ac6 0x72c477c5a30b3e 0x1e4c0cc87d291e3))) (q (q (w 0x1f9c26d878091e7 0x23d6147830889b7 0x1b462c986d10a99 0x2247bc12f02d5) (w 0x23ee06f88f981b6 0x5ac04a80df10f9 0xa3c16d487d82da 0x37c45448fd850e)) (q (w 0x1f6a47fc16d02d6 0x135426d87cd10fa 0x8aa26dc8df0fce 0x82c0fb48df83ca) (w 0x1852480c2db05be 0x432189038df6 0x74c0ed8905830e 0x76e38186ec83a7)))) (q (q (q (w 0x1f32483c369005d 0x242e3f789098bc2 0x1f32486c36d0a91 0x24463fe890f8bba) (w 0x185630b86150001 0x178c30bc3590699 0xe1407383bf0776 0x22489c003000e)) (q (w 0x5aa48ac0dd01b2 0x19ac3624917823a 0x8bc11c81f89233 0x1c04372491b845a) (w 0x244e489816e8dcb 0xef248ec2e10639 0x4b4489491f803a 0x248609480089227))) (q (q (w 0x185e1df86170775 0xc6a491c7030ca5 0x6240c5824f0612 0x1ebc0ec878a924b) (w 0x24a61be83be924f 0x19ca495c3df0659 0x37c0b6462b8c56 0x24b604c81688ce7)) (q (w 0x5ba497c0db02dd 0x3640b749318172 0x24d600e816c9267 0x66428e4937877e) (w 0x24ee47d816c9273 0x24f602080430ac1 0xfda49fc383077d 0x25062cf85a106c6))))) (q (q (q (q (w 0x8aa4a1c5730ab5 0xbc416c494583de 0x25261708602928f 0x15cc2ff494b8b82) (w 0x253e020816a929b 0x25462ef85e30a1d 0x123c447c4b7111d 0x255600e800892a7)) (q (w 0x180a4abc4370bad 0x248c3764959851a 0x1ddc02e87228ddb 0x256e09884929247) (w 0x115c19d888f1191 0x223a464c385077e 0x25761df848f0676 0x17fa36bc6e90dad))) (q (q (w 0x8aa4afc605052e 0x258e10589618422 0x6ba4b2c1bb0455 0x8ac11781bb0036) (w 0xefc22b895c92cf 0x25a6020822e92bb 0xa5c2eb496b9236 0xb2a4b6c6050bfe)) (q (w 0x7642a6496f84c2 0x1b4e38186d292e3 0x104424749738cba 0x6c0b64975896e) (w 0x25e6178860292ef 0x1ea4bdc4310839 0x122c0b5497d849a 0x2606178860092ff)))) (q (q (q (w 0x1b524c1c5990b09 0xb2236ac6ef0df2 0x10ec30246ef8c56 0x1a6637d8698930b) (w 0x1bec34549878cfa 0x21ae257886a8d17 0x13da4c4c4f909fa 0xe0c24b498b87c6)) (q (w 0x263e1188592931b 0xef24c8c5650be9 0x15942c94993867a 0x1b1e37c86c6932b) (w 0xcb237cc343077d 0x10d419649978962 0x16840e385409333 0x11bc196499b8b3a))) (q (q (w 0xd6c196499d88d6 0x26862578996933f 0x8ba4d1c0430775 0x1b5c2a649a583e2) (w 0x26a61ad83bc934f 0x21c243dc3dd10f5 0xc82438c8d70432 0xa3c18f48d78462)) (q (w 0x94c4d6c3211357 0x1f24d7c18b031a 0x26c6040824d0062 0xc9400089030cf9) (w 0x9cc144831c8cfb 0x97c48249039086 0xa5c2ec49b384ae 0xbfc0a845d98bf6))))))) (q (q (q (q (q (q (w 0x137c3ed404b8096 0xbbc26945fb8f82 0x70c16049b585e2 0xcb24dbc31f063a) (w 0x4b40b549b987de 0x13f41d284f89377 0xc9c1958479137b 0x1ed426e87b2937f)) (q (w 0x2540b647b38f8a 0x270617682dc8f8b 0x270e19082110639 0x271627d836109f1) (w 0x123a4e3c4370bfd 0xd8c27e49c9885a 0xae015832c9397 0xeda1a4c35b0691))) (q (q (w 0x12cc30149cd8706 0x1e1402e871a939f 0x274e121822a93a3 0x275624b839f0925) (w 0x275e27280bd02c9 0x18ea294c5290a1d 0xfac27d47038e06 0x276e40984ee93b3)) (q (w 0x11fc4eec8b50e15 0x184424f847f8c1a 0x178428749df89aa 0xdcc33e49e18bba) (w 0x217416649e386de 0xe3242ec10513ae 0x2796249848f0086 0xb6a4f3c3ab0b0d)))) (q (q (q (w 0x93c2cf49e9825e 0x27b62b2854893d7 0x27be088830f02c9 0x27bc356c7030d59) (w 0x19f2381c1110906 0xcb24f8c40707fe 0x27d623b89f388ea 0x279a4dcc3e91371)) (q (w 0x27de2d1859d042a 0x27e6146829705b1 0x27ee187810502c9 0x27f638a81730e61) (w 0x8ba4ffc49f0905 0xdb41dd496592ca 0x280e0e4802e9403 0x5aa502c5790ab1))) (q (q (w 0x20d414f4a078236 0x21fe43f86a4906b 0x19040b24a09853e 0x283612683209417) (w 0x1a92507c3030639 0x1c46225860d0e22 0x1832508c64113dd 0x12a44ed470b8e16)) (q (w 0x285624f89da9427 0x1c42342c6850649 0x1e12388c0c90626 0xf8c1dd4a178626) (w 0x1c1c40884ec9433 0x1a9635e86a48e0f 0x1c4a408c93d02d5 0x18341678a1b8c56))))) (q (q (q (q (w 0x287e1578320943b 0x13e2332c67b0cc9 0xf041db467b90de 0xb9c16543b7865e) (w 0x288e127831e9443 0x168c512c1cb0641 0xabc18d4a27849e 0x28ae012807e9453)) (q (w 0x1aec35e87050be9 0x1c161e084fa8d77 0x13c2516c6650545 0x3240b246ab8d56) (w 0xeac1d384f6945f 0x209e413860c9463 0xeea340c6810649 0xdb42ae4a33870e))) (q (q (w 0xdfc1dd4a35839e 0x4441674a3790f6 0x28de51b832c9473 0x28ee1c084b1091d) (w 0x120a51ec0b902d9 0x1a0c1924a3f8222 0x1c3e387860c8d07 0xc92383c7070c19)) (q (w 0x1af43584987930e 0x286e50d860c8d63 0x1e1a520c0c9053d 0x12dc2ff47878616) (w 0x1564022838a9487 0x34c0b64a458ab6 0x292650d82ca948f 0x17fa3b5ca170ed5)))) (q (q (q (w 0x292e2e58a178982 0xc6a526c81309e1 0x27742404a4f85c2 0x10d427e49dd8c1a) (w 0x12bc40e4a5189f6 0x741fd83bc94a7 0x295e17782da94ab 0x27ac512c24f1449)) (q (w 0x296e43785fe94b3 0x200252ec3330765 0x10ec2ec48018666 0x225e15d88968bb3) (w 0x27fa4f7c4e113dd 0xaec44d49ff89aa 0x28be1898a2e9137 0x2172457c30b115d))) (q (q (w 0x135450a485d861e 0x187e30f8000942b 0x2310c6210001 0x186c00046198c32) (w 0x630e80008c37 0x61a30ec643030d 0x193c10341878c8a 0xc9633f8324840f)) (q (w 0x81a306c7130c19 0x1af431b42078dd2 0x190e37d86be8c6f 0x1862322c6fb0c95) (w 0x1bf419246198dfa 0x186e37b861a864b 0x2325c6f70d01 0x1adc34e40018dc2)))))) (q (q (q (q (q (w 0x187e35b861e8c9f 0x188233fc6b70d05 0xe9c4c146218cf2 0x1a062728a2e8cf3) (w 0x1c0a341c30d11c1 0x5c442e469d89c2 0x1af63088a148d6f 0x13e235fc4e50e21)) (q (w 0x2972370c42f085a 0x15042d146e986e2 0x1bde2c382150312 0x42451046fb9336) (w 0xa9615288428dfb 0x11fa381c8b50e15 0x1040fb447f86e2 0x1c04e89008e23))) (q (q (w 0x209e41385928e27 0xeea42ec61f0cb5 0x4040b548e186fa 0x285608386809307) (w 0x161a510c57d1335 0x28be2ce85a3042a 0x180c52ec2190b09 0x5aa50bca1714bf)) (q (w 0xbfc18f4a618232 0x299604c841a94c7 0x55c04782950169 0x1b0a05ac16902a6) (w 0x131c4ec4a678c42 0x29ae310869e94d3 0x4e2536c1011261 0x41c4eb4a6f800a)))) (q (q (q (w 0x29ce178860494e3 0x209a527c2af149d 0xff424948278aca 0x29de2248a758202) (w 0x275a53cc39d091d 0xb8418f46418c82 0x10244f149d78462 0x29f605c844c94f7)) (q (w 0xef2375c6b10dd5 0x29fe1c78003069a 0x17cc37e85ab0901 0x1bf643a831c8b57) (w 0x180a4c7c563131d 0x83c2c44a818862 0x2a162ac85611507 0x1b3a543c2311451))) (q (q (w 0xaa40b646cf8cfe 0x15bc33f86dc8553 0x5b236ec2050adf 0x20dc2254a8981ba) (w 0x15ac40c4a8b8d46 0x844129456d8ada 0xc7a40cc321063a 0x1642546c24b05da)) (q (w 0x297c2ff4a8f8aca 0x2a461c18a8494bf 0x16ae25181090b55 0xc7214bc2970c09) (w 0x8c418f4a938576 0x8440e28252952b 0x231c15d831d0642 0x2a5e1cf8558918f))))) (q (q (q (q (w 0x1c1a54cc3030c09 0x133419647078792 0x188c36f44cd8996 0x271e21a89c68dbf) (w 0x94418f4a9b92da 0xd741ac859c953b 0x16841b1859e953f 0x2a8e12885a29543)) (q (w 0x2472285c50b0ab1 0xe4c1d94aa5855e 0x21c2064aa7872e 0xe32554c4470896) (w 0x10c44b64aab8742 0x9340c74aad8bfe 0x1562558c2fd155f 0x63a559c5750702))) (q (q (w 0x9441904ab585f6 0xecc01c837a956f 0xe6c1c9854886f7 0x2aee17882dc9573) (w 0xb7455ec28904ed 0xd9c4234abf85be 0x48416e4ac186c2 0x125404e841c9587)) (q (w 0x12c41c08a3b158b 0x26e427d4ac78656 0x1c4e04f87129593 0x3fa565c5530b7d) (w 0x53e18e80fd029e 0x2b36564846b09f1 0x1252567cac110b5 0x1c04e8ad1871a)))) (q (q (q (w 0x143a569c9e5083a 0x15cc4238a450a72 0x3fc04780b695ab 0xff453e408f81fa) (w 0xcb253ec49302d2 0x2a0a25cc4bd0972 0x12f62ac85610756 0xdee1bd868b1139)) (q (w 0x20229ac6cf0a69 0x1aec278468b842e 0x200a35dc4a905ce 0x1672401c435074a) (w 0x4141664a838aea 0x2b16562848e95af 0x1812502c3811409 0x13ea56cc57b05ee))) (q (q (w 0x146a40fcac5103e 0xc1c3024adb8a5e 0x26e44234add8af6 0x10062008a7a95bf) (w 0x59253dc9b91505 0xe842474a838176 0xe941964ae18756 0x2a3e1e48a8e95c7)) (q (w 0x1802572c04d00f5 0x190c30e4ae78afe 0x16ae17385aa95d3 0x2a4425e832b1589) (w 0x2bb61c183ba95d7 0x2b12577c42d1039 0xc8c19c4af186fa 0x2bce10781f48647)))))))) (q (q (q (q (q (q (q (w 0x277c57ac36d077d 0x2be62bd860095ef 0x2baa578c32b15e1 0x9642d74aeb8706) (w 0x15e44b642598b8a 0x10d457745c5865a 0x2bee192868695df 0xc8418e82491561)) (q (w 0x2bf619484d09563 0x2ac2402c3831009 0x14841de4aff90ea 0x2c0e178831c9603) (w 0x145a582c35d0779 0x1bcc2e34b07865e 0xe7c4cc45c78cfe 0xa1421485c68cff))) (q (q (w 0x202a379c5f50bde 0xe842ce437f86fe 0x24ae1ec892a9017 0x15cc56089c70659) (w 0x2c26021816a9583 0x3244f74b0b877e 0x1bde1d086f6961b 0x28ba587c28904e5)) (q (w 0x1bdc4cd480b9016 0x2c4629d89ea8def 0x28be1de835d145d 0x25b2209c4130925) (w 0xcb2589c32b0afa 0xe9c52e4b15874e 0x161252ec6030bfe 0xcfc1de4b178656)))) (q (q (q (w 0x2c6e20284489633 0xb3258ec83d05b5 0x21bc2e247098e12 0x2c7e2e686028b8b) (w 0xb32590c5cd0c01 0xeac2ce4b238c56 0x27c20e4b25865a 0x2ca625984fa964f)) (q (w 0x1802595c2930639 0xa4c3004b2d842a 0x2cc6118831a965f 0x2cce1b381c70a85) (w 0x120259ac29501f1 0x7c42ae4b378212 0x2cee121822c9673 0xf6e1df83db071d))) (q (q (w 0x8aa59ec2e70be9 0x15ac2fa4b3f839e 0x1bc3c744ab8956 0x2d061f383ba8ad7) (w 0x2d0e085810f0c41 0x2d1626384c30659 0x2d1e16e828905bd 0x18125a4c05f0e35)) (q (w 0x49416e4b4b8982 0x2d3e02f878e969b 0x22825a8c2470455 0x10b420d4b538252) (w 0x25940d7822e96ab 0x2d6600f822e96af 0x265a294c5a70a51 0x2742474997886a))))) (q (q (q (q (w 0x91c1164b5b892a 0x10d4216849296bb 0x29962168a6496bf 0x2d8628685bf0bcd) (w 0xef41df839d071d 0x2d9613682d896c7 0x15842ad83a10715 0x2da61f284fa96cf)) (q (w 0x2dae0b5883b10c1 0x9345b6c2bf0641 0x2dc615e831c96df 0x9245314b7385f6) (w 0x9c613882da94c7 0xeec1de839f133d 0x13f45b48a51133f 0x2dde17d831c96eb))) (q (q (w 0x6ba5bcc2ff1569 0x8543024b7b8a56 0x11740734b7d8422 0x7040d74b7f803a) (w 0xbb4175818e9703 0xb7404d82d89707 0x55410b804e970b 0x4243414b8782a6)) (q (w 0x16dc21885d69713 0x2e360c0874e9717 0x152a5c7c88f0925 0xa3413b4b918ac6) (w 0x2e561ce83f69727 0x225cbc0db1165 0x10bc5714b99812e 0x7e2571c497092a)))) (q (q (q (w 0x246c5ab81af0312 0x24125cdcb570082 0x7b455f4b9d83f6 0x69e0d3891a973f) (w 0x59a5d0c2450455 0x36c0b64ba38232 0x24860968920974b 0x94c5d3c1c30639)) (q (w 0x158457985589753 0xeec1ac8ae295e7 0xff42d94ae3877e 0x23ae47585b09757) (w 0x15725d6c2610b61 0x18725d7c36d0ac6 0x2bec19b46458c8a 0xfee1d283fa95f7))) (q (q (w 0x88a2d8c1db0b61 0x98414e4bb18cb2 0x2ed636986c49767 0x39a5dbc2190b11) (w 0x10725dcc003000e 0x6643ef4bbb885e 0x28be1ef8a2e977b 0xca425b8a81171d)) (q (w 0x95c17182c89503 0x130c43d42e38616 0x225dfc4f909fa 0x5ba5e0c0cd01a2) (w 0xf945ba4bc38136 0x2f1626e87da96eb 0x21ba5e3c13902d5 0x2f2e4018bc99352)))))) (q (q (q (q (q (w 0x200c4cfc435133d 0x2f3e1ad834c979b 0x11e02380491209 0xb6410784c50b09) (w 0x15825e8c6010c06 0x1c625e9c55b0742 0x1c7a5eac06100de 0x2f545ebc77100ba)) (q (w 0xc54188876c97ab 0x2ef65de879497b3 0x1d5a5edc0c90891 0x2f763d08771020a) (w 0x1eb43be81050ec5 0x2f8625484ee97bf 0x1e2a5f1c5770ab5 0x2edc16e4be597aa))) (q (q (w 0x18325dbcbd30ab6 0x1aac24146ef8dde 0x1aae30586090942 0x77c326c61f0c99) (w 0x2f9e11f889883bf 0x1e123c3c3110f0d 0xaec3c38897061a 0x2fa6176818e912f)) (q (w 0x2fae15f8b83063d 0x225e5f58897063d 0x21d45f5c20b0455 0xc7a44bc897063e) (w 0x8e43c24bed97d6 0xaec185830d10ea 0x2fc6095800897df 0x2fc25f9c3710d55)))) (q (q (q (w 0xaf444c4bf19076 0x1daa44cc897057e 0x16e4300476b97b2 0x2fd641d800897b3) (w 0x228c3b58bf105b9 0x22643b5818f0412 0x225c18b8bef1136 0x1dae15f82bd0576)) (q (w 0x225e244842f083d 0x2266300843b0bad 0x6f4116489b8c0a 0x117a5f7c1c31147) (w 0xf2c3554bf1882e 0xa3c16c46ab86e2 0x70c0de822897ef 0x15ec44c8ad897f3))) (q (q (w 0xa9c16c489985ee 0x239a56cc20f054f 0x10bc20d4bfb85ee 0x26164c285d697fb) (w 0x89a422c845041e 0xa1c5fb4bff85aa 0x17564c285d497ef 0x26161e583d30f79)) (q (w 0x1da624f84a10ed1 0x233a600c8a90f4d 0x5fc39a4c038aee 0x26e42d147358ea2) (w 0x301603087a08ea3 0x301e3d384a10ea9 0x302611785e1035d 0x37c004804117f2))))) (q (q (q (q (w 0x1e140b6816b01b6 0x1e1618585e5061a 0x6ba605c5730b3d 0x26ac1604c0d837a) (w 0x303e36185069357 0x259a608c96b02d5 0x2ccc4e54c138082 0xa3c18f82450a86)) (q (w 0xb024e5c1cb0582 0x45c4974c1597de 0x1e1c3b58c14925f 0x305e2f287850f1a) (w 0x37c00480411811 0x62c0b6816b01b6 0x17943c68787182e 0x1040fc40db8f0a))) (q (q (w 0xc7a3c2c16b17f2 0x36a3c3c22b05aa 0xf245f940db91fe 0x125c4ea838c97e7) (w 0x3026022800893ab 0x1da43ad84a90fb9 0x1fd4355872c8ed3 0x2260bc7c10ece)) (q (w 0x26f42694c198ce6 0xc443ce4c1b89f2 0x8240c74c1d8f16 0x1e5a610c1c3183f) (w 0xea40284c238a06 0xc7a612c07b0106 0xbac18e4bff97fe 0x1d1c0c7876b184f)))) (q (q (q (w 0x30a6122823f0472 0xdbe1b9836f13e1 0xf3424186eb0b25 0x1cec1b9c3710aca) (w 0x8bc0f78b630e8a 0x8c41218c290e2a 0x7400d84a317fe 0x4bc39f87310e9a)) (q (w 0x5ac41d816d0202 0x3074001860b0c12 0x30a61d585848dd7 0x2fdc301860103de) (w 0x8e45f38c2b8526 0xbc45ff831d048a 0x1bac0b5816d0036 0x224c19046eb983a))) (q (q (w 0x6841164893863a 0x1cdc3b588928343 0x224e60e821d0586 0x2f9a5ffc1ab045d) (w 0x1ccc3b58321184e 0x1bac3b5c8930626 0x309c0c746eb983a 0x1dae3b58c1c9127)) (q (w 0x5aa613c8950011 0x309c3b54c2d824e 0x1bae3b58c2d0dd6 0x1bae3758a070ed5) (w 0x20aa3b5c1ef16cd 0x7bc2b04c2f92ee 0x30ce00d882a9863 0x2d82617cc2f0011))))))) (q (q (q (q (q (q (w 0x30bc3fa4c358bb6 0x30be0b5812b183a 0x1c8c3f486e706e5 0x182c30487b70fc6) (w 0x1aae0bf86aa86e7 0x18241b883cd0da1 0x144429685e68da3 0x306c19483f8986f)) (q (w 0x2f465e889bf09fa 0x2f4461b8a651869 0x90c37580ed1396 0x272e18e8c1d048a) (w 0x1d8c3de86ab0fc5 0x1bac0c18c168d57 0x299660e82430a8a 0x1edc30085630da1))) (q (q (w 0x1bac3558a6506e6 0x307412282430462 0x1ca40bf8bf286e7 0xdcc38b87230e3e) (w 0x8bc0e787db1396 0x5b400e801b16c6 0x4ac0808a070dd6 0x30bc2a2816b025e)) (q (w 0xa1c06d82450486 0x2f9c175831d0526 0x30740b58787183a 0x275206dcc2d184e) (w 0x134a1b9c007125a 0x1b9a355c3270652 0x1aac4e246d18ed2 0x36e06d87808d57)))) (q (q (q (w 0x1b9e3008c290c05 0xc4c3ce46eb8526 0xc7206dc0db0ed3 0x2ff23c3c2eb1856) (w 0x24b62df85dd0912 0xcb24e5c1ab0459 0x8b2532c3eb07e2 0x223c2684bd18036)) (q (w 0x10ec26683a510de 0x2fce0f48be289a3 0x13c21fbc32b07ed 0x1a441d94c178792) (w 0xbc418d4691888e 0x15cc14b894c984f 0x18042688604852f 0x30a64dc84f689a3))) (q (q (w 0x120a615c5730c01 0xfcc1964c2d86e2 0x30be092849287e7 0x150a61bc3050c05) (w 0x7642a54c3986ce 0x30f61f283ba9877 0x1c3a45fc8bf0ffd 0x1e0240dc5031036)) (q (w 0x31061878c3f82da 0xaac00489a51821 0x1e0462080d901ba 0xc3c186878b0f3a) (w 0x150a155c30b0586 0x864467430b86c6 0x1d2c23387e6861b 0x304615c8320861f))))) (q (q (q (q (w 0x3106194832b07f1 0x1fda621c30f0f99 0x73c1134c4586e2 0x31261b2802e988f) (w 0x216a625c1e90455 0x63a626c32713ea 0x31461278c4f8496 0xf8c629c3f517a9)) (q (w 0x71c0e0822c98ab 0x28be1938a2e8383 0x315e193838f100d 0x14d2541c1711505) (w 0xfc02843318662 0x316625a88488a6b 0x13ec62dc46b10f5 0x317e4ce84fc98bb))) (q (q (w 0x94a630c015005d 0x3fa631c9b914ca 0x18c3104c65815e 0x2d3c38d46858d0a) (w 0x19e610a8678969f 0x2dea44bc09d112d 0x172c5214b7b803e 0x13862708a3e9487)) (q (w 0x26424cac60f1329 0x13945ed49918c1e 0x137626e8b1a947f 0x29c2374c4df0dd1) (w 0x184c60b4a7182e2 0x22660c688989637 0x1e1a547c613151d 0x6246014787831a)))) (q (q (q (w 0xdce094837297b7 0x26c2198c3330661 0x184c38349b18006 0x12ae30784aa8e0f) (w 0x1902348c4e30d21 0x1407444e589ca 0x136458d40e581ca 0x19060038b9e81d3)) (q (w 0x11fa26cc4d90e0d 0x184435d447f89be 0x1c1e1938ad48d77 0x1ca56ac20f0b09) (w 0xe3a039c61b0c62 0x4d2318c0430916 0xc7258dc003000a 0x12642494b2f965e))) (q (q (w 0x300e2818518973f 0x2b8a537c00314dd 0x238c18d4c178706 0x244e464891298cf) (w 0x2e02634cbcd09f5 0x7e2291c01f0a46 0x2e062aa8045041e 0x63a635c2b70635)) (q (w 0x31be15c8c6d856e 0x8aa2c3c3270b0d 0xccc28d4c7183f2 0x31d60c8822c98e7) (w 0x24ca2c3c5870a81 0x315c1a64933822e 0x11430b4c7796c6 0x31ee33f84fa98f3)))))) (q (q (q (q (q (w 0x13da63ec4a10e41 0xca4195842f07f2 0x156402281f498ff 0x8240fa4c818ab6) (w 0x142e458850b008a 0x5b2458c0dd0011 0xf343db4915922a 0xbf418e4c838e46)) (q (w 0x321e1c18806990b 0x32262ad8bd30b11 0x31b2459c0d91165 0x185a645c1c30472) (w 0x1f1a646c003070e 0x1f1e3f287d109ba 0xd2a3f2c3710a9d 0x3640b64c8f8652))) (q (q (w 0x3246122894481b3 0x682649c1e51081 0xeb40284c95848a 0x325e04a82da875b) (w 0x634469871105b5 0xadc18e4c9985d6 0x327662a85a09937 0x2b9e2bf85d515cd)) (q (w 0xa9a64fc4c71339 0x8e446f42a78412 0x32860f7855a91bf 0x1f6a651c269031d) (w 0xc6a652c7670946 0x234e17588d3044a 0x2e1416e8043026d 0x32a605e84dc994f)))) (q (q (q (w 0x50405180a5008d 0x68c15640478286 0x264437289948147 0x50613782d8814b) (w 0x2262372c18d0dd5 0x50617681eb0282 0x1b9c44d8b170bad 0x1bac10a889a8dd7)) (q (w 0x322410a855a962f 0x161e2c388ee9957 0xeea5cfc3fd173d 0xf8c2d14cad808a) (w 0x13e40e2814e995f 0x98414f4cb18642 0x32d617a82da9967 0x32de15580db0e71))) (q (q (w 0xee265cc4fd09b5 0x23ac1674cbb890e 0x1254247810107fa 0x1743b848eb8556) (w 0x1ee40cc878e997b 0x3306082875a997f 0x140c61d86d50b5d 0x1bb411146d584c2)) (q (w 0xc30b46ed8b5e 0x3016602871c9987 0xa72660c1111981 0x140c0cc8c3b12e6) (w 0x1b3a4b9c2610622 0x6dc29b8395084e 0x153c2d985af06aa 0x25cc11185190a3a))))) (q (q (q (q (w 0x1b2432b850303b2 0x19740ed86610dae 0xc440cc8261053a 0x14de0c88c46853b) (w 0x197639580610f7d 0x1b3e06480bb0e79 0x1cae3c681d90f31 0x1cf60c0817f0e29)) (q (w 0x5640aa803b009d 0x2ece1558bb282ab 0x1d3a623c00318e1 0x1d52662c1090222) (w 0x2f43c84cc7820e 0x1c8a367c6cf0e6e 0x153239bc17702f2 0x18323c8c56306da))) (q (q (w 0x6643f74bb19762 0x1e02665c79d1993 0x168a666c72d00ba 0x183c3874ccf87ce) (w 0x3241504cd18556 0x88c01b8b9c99a7 0x33560828a82973b 0x2592524c2ab1491)) (q (w 0x70c0c74cd783de 0x336e12f82a299b3 0x61a66eccab0455 0x1f1a141c1b30506) (w 0x10145d647c78d4a 0x337e18a8780975b 0x174e2e9892b108d 0x30ea670c1990fd5)))) (q (q (q (w 0x90c18f4ce38aca 0x339e21b847899cb 0x2c62674c249063d 0xf344134b1990f6) (w 0x1c242414ceb8c1e 0x217e42f816a8e13 0x158259fcb3f0591 0x1b042834ced8712)) (q (w 0x33c608f800899df 0x152a08bc1171141 0x127c27848a18dae 0x33d61c283ba99e7) (w 0x286267bc10f0c29 0x15541dd4cf98706 0x15944508cd099f7 0x33f61fa85a099a3))) (q (q (w 0xef2591cb230c19 0x14bc4124a9f953e 0x33fe1f284fc904b 0x340627c84c314c9) (w 0x29a44fa8d0389fa 0x341e00f8b629a0b 0x34261178b570006 0x151e2fa85470905)) (q (w 0x63a685c245063d 0xbfc44f4d0d85fe 0x343e5b9831f0642 0x2382688c29102a9) (w 0x27d44c448e187ae 0x34560c882289a27 0x343e6878b7317cd 0x33ca68ac20b1a29))))))))) (q (q (q (q (q (q (q (q (w 0x2bb2679c60f07a6 0x31c30a4aed874e 0x34661eb89f49a2f 0x346e14482871155) (w 0x241a68ec92b0b45 0xa5407c80f5002e 0x2a844474295851e 0x347e1d389f4920f)) (q (w 0x2cda690c87b09ed 0x109c2e44d238942 0x29e21580a68b93 0x562215c2ab167d) (w 0xaac4b741598872 0x13ec23a8a6492df 0x9845244b3f89f2 0x349e15589da9a4b))) (q (q (w 0xfee40383fb0775 0x34a618d82930c05 0x2932695cbef0641 0x12845264d2d87a6) (w 0xc040c74d2f8556 0x34ce2978cce9a63 0x168446a83ab0659 0x34ce1288d3291ab)) (q (w 0xa8a69ac251199d 0x42c67b4d3782c6 0x65c0c9861d19ef 0xb241718d3705ca) (w 0x18343158665143a 0x30468b4d398556 0x31ee63d83ba9a2f 0x1bbe15581d90ddd)))) (q (q (q (w 0x34ee00885090a39 0x34f63128a3d0541 0x17262d785c90b65 0x34c237ac6f50a0a) (w 0xabc5074d3185fa 0x1a4031861e9a7f 0x350e2e586029a83 0x1682361c6c30de9)) (q (w 0xfd427d46f58ae6 0x1dce36787729a8b 0x23526a3c46109f9 0x35040c348d5886a) (w 0x16fc04e892c9a93 0x13e468f8a9a925b 0x2b8a68fc4b309f6 0x11a26a5c5610082))) (q (q (w 0xfca192c3250d52 0x76416443ed87da 0x11a62818cd087e7 0x1aa6149828f0c01) (w 0x217a36fc6df0ae1 0x14f41964d4d9266 0x25c61b889709a9f 0xab2500ca010a99)) (q (w 0x3546144818b052a 0x354e0c78d3119d1 0x1f6a133c85d04cd 0x1e0a42ec7ff093e) (w 0x7b45614d5580ba 0x13c41e587c09587 0x355e03787c28797 0x1e2a6acc05f0f6d))))) (q (q (q (q (w 0x2241334d5b845a 0x357624f85f284cf 0x1eea11dc23b0455 0xccc49c4d5f80de) (w 0x358e02e87289ac3 0x1cb26b2c05d0e2d 0x12a43ff43cb8796 0x35a61e58d678ece)) (q (w 0x261438f83c90e51 0x35ae1e987f8930b 0x1743964d6d89e2 0x35c630787e29adf) (w 0x1cca2b5c56b0ed9 0x35ce22186cf017e 0x108c1c880690d09 0xd5c24084830812))) (q (q (w 0x1c2c52689db116a 0x1d9c3fe81070942 0x1a161e488148813 0x1df26bac9851029) (w 0x15545554d7780de 0x127c3904555808a 0x4145054aab8e5e 0x1e84037876e9af3)) (q (w 0x1bc5ee8a0a9af7 0x35fe02e871c9afb 0x1b726c0cbdd1645 0x17be2f785f30732) (w 0x293445a83910905 0x55a1c8c49d0e16 0x1409b404d809a 0x4c400441378006)))) (q (q (q (w 0xa340c746dd8266 0x3616088878c9b07 0x1fd2026c3070099 0xa407a4307924e) (w 0x120c2008480924f 0x31ce0cc8c728803 0x361e21a843d01ed 0x1ef26c4c26d05b5)) (q (w 0x16ca6c5c7bb0aca 0x23ba6c6c261080a 0x187a6c7c59f0432 0xba2089c113022a) (w 0x76451c411593fe 0x364610c859e9473 0x300a60fc1c7183d 0x93c0c74d938332))) (q (q (w 0x365e17886eb1b2b 0x2eca573c30115cd 0x1843924d998322 0x367617e818e9b37) (w 0x1c5a6cfc24f1a61 0x1b9a6d0c17502f6 0x1ef26d1c18d05fa 0x2e243ed4d779aee)) (q (w 0x1ebc3fa87ff0ece 0x1e0408286829713 0x36963d787ff0ece 0x1fea6d3c17b0e39) (w 0x2dc26d4c6130c22 0x6341294dab85fa 0x2e3438c4dad8316 0x17c3c14b8d9b42)))))) (q (q (q (q (q (w 0x5cc3ae4daf8e5e 0x36ce1c480089b63 0x33a26aacd550e5d 0xf4c40a4db585da) (w 0x358e6b1877c9b6f 0x1c526dcc24b0635 0x9346364dbb80ba 0x36f618f831d0492)) (q (w 0x1cc26dfc249031d 0x1d3a6e0c17902ea 0x37066e0873302fe 0x35f26e1c5731621) (w 0x4443d74d7d99be 0x60c38b4dc58fb6 0x33a239ec73d0e62 0x12a43e14dc78602))) (q (q (w 0x12a43b14dc98eae 0x127c3ff4dcb8ff6 0x119c3e743cb8796 0x1bc3da47cf8e9a) (w 0x1f041e487f89b9b 0x204e4098dcf89e2 0x37460bd81830e65 0x374438c81790e29)) (q (w 0x216615c88589ba3 0x1d5a6e9cd8b0f85 0x1d326eac73b02fe 0x2aac0c1873f093e) (w 0x1d1c0bf87629557 0xc6226ccdd509b2 0x1a8c53b4dd58492 0x29de05e870d1416)))) (q (q (q (w 0x20541e08a8b0e19 0x276c24c8a769517 0x2b9a53bc46702f2 0x15cc6404ae7831a) (w 0x3766573850f1baf 0x337c53b4ddb8bc6 0x137431e89ee94ef 0x1bc3d087b50f7e)) (q (w 0x2f4233817914ee 0x323457947bf8bbe 0x119c0bc8a8a9bbb 0x1efe3df8cdf017a) (w 0x5e46ab86bd1b99 0x337c53b8a8b08ce 0x29de05e846702f2 0x9bc16d810109c9))) (q (q (w 0x63a137c2f102f2 0xbc457384e59936 0xbc444c84e49517 0x328c2c08ad489cb) (w 0x126455d82db14e6 0x139450589db0202 0x29dc178826f1516 0x119c0bc8cdf0f7e)) (q (w 0x2a04593426f817a 0x49425f8c2f05b6 0x1efc5818a7689cb 0x157a137c26f0572) (w 0xf2c3ed45818716 0x1c84088871c8797 0x2f523dfc16500ba 0x36943fa4899877a))))) (q (q (q (q (w 0x1246091849094ef 0x9bc540c5e50f99 0xc1c23487f884df 0x1ffc3fe87ef0fea) (w 0x9a464c44698f5e 0x2a2e1808db884d3 0x1ebc1838ad70ecd 0x256617e895895af)) (q (w 0x2be2581cb2d0dcd 0x256413c4af98602 0x15ec2ea8af8964f 0x14ec477457b8602) (w 0x1e022eac189049e 0xbec6e0426f84de 0x84438a8a0d031e 0x94a596c31d0642))) (q (q (w 0x2de418c4c2f842a 0x326e5bb818e9933 0x286e66f8a1b14ed 0x1fe46b38d2d0e59) (w 0xc8417f8d9494ef 0xe0c5794d2d863a 0x7d46468bd49aaf 0xc7419082ff1956)) (q (w 0x283464d4da5843a 0x1cc264dc9c3141b 0x326c62189db0952 0x337c274874d165a) (w 0x36046bd4b2d80ea 0x73c0fa8c8d00de 0xb845bc82491956 0x2dbc55b831d0642)))) (q (q (q (w 0x35bc2f28951165a 0x178c1378cdf043a 0x34341278468965b 0x2dcc18e8321043a) (w 0x2cb42ef874b1436 0x286e3c0826f0bc6 0x1d2a596ca631b75 0x286e1378a1b0576)) (q (w 0xadc15c8b2d031d 0x2cb45078a1a965b 0x9bc1818a930e66 0x17946ee4a939436) (w 0x1d2a596c5e30706 0x17c396426f84de 0x36826dcc7c11b03 0x27bc3ad4ab19562))) (q (q (w 0x2cb43e04da193f6 0x2a4c20487db00de 0x177c2f1850f19be 0x247456b4409843a) (w 0x874204860d0c56 0x9bc15d8a9319be 0xaec5498a1b1562 0xc72204c78104de)) (q (w 0x1743968b6f1706 0x9be13782bb0812 0x2b12204c8050da1 0xe061958381097a) (w 0x1ea402c2ed1ba9 0x2b6444d4a1b8076 0x9bc3c04a938bbe 0x1c9403087b884df))))))) (q (q (q (q (q (q (w 0x2b5e5bb8d2c9563 0x276a56cc2ab0f5d 0x1cf42748c431ace 0x179456b8b2d95b2) (w 0x1c5c1e9876295af 0x1ce423387a29a5b 0x20545098d2c8f47 0x1cbc6db87fa9427)) (q (w 0x119c3ac4a139426 0x310c50947598e62 0x7d2509c73d09d2 0x87423441f5929e) (w 0x25440fa8c89129f 0x87418e82ff0bc6 0x36de2ef8ad704de 0x36dc39e8ad714ed))) (q (q (w 0x13644ed4a7795b2 0x7d4644846895af 0x2544190824904a2 0x87453b85df0bc6) (w 0x29de1378a4704de 0xc7a6dbc0430c2d 0xc26c8c24b1b22 0xc603d808106ca)) (q (w 0x63c461c2ff1185 0x2cb453b82b9056e 0x3532596ca770576 0x1ebc1558a131512) (w 0xaec13780e1165a 0x85c01840e194ee 0x36606c826e9427 0x5ac01d8dbf0061)))) (q (q (q (w 0x38454480d90012 0xaec13782b70572 0x1843e040d994ee 0x18c253bc72d01c3) (w 0x86c1d64631873e 0xeb614d8d728437 0xb32165c2ab0595 0xaac16742cd8556)) (q (w 0xb2615582c8859f 0x348a372c28f0dc9 0x6342bd4b2d89aa 0x325e04b8c968af7) (w 0x32c2541c3131505 0xc4c66a4cb1857e 0x135626a8cf299ab 0x285a14ac18b0529))) (q (q (w 0x10b463f4a178982 0x1c26155870898ff 0x2872679c28f1aa1 0xaac5914a1d8556) (w 0x348e26b8d6c9647 0x16aa272c2f909c9 0x6243c245ab8556 0x2c661948b188f0b)) (q (w 0x34da26bc4d71ad1 0x5f40234d37862a 0x334e1898cd2808f 0x2902659c2ab1965) (w 0x18446ae4a418626 0x30b626f8c2c9a9b 0x285a1f9c2ab07e5 0xaac51c4a178b96))))) (q (q (q (q (w 0x234e15b88d29473 0xe02413c60f104d 0x137c20043819566 0xfde19483f68803) (w 0x1074217832b15a1 0x22a40b5441d93aa 0x3641378a8909bf 0x226c10a8d9681b3)) (q (w 0x31f2134c2f104d2 0x20544188d2d07a6 0x5040c7483193b6 0xc7c13482b9056e) (w 0x36410e82f1063a 0x9a66d68b168283 0x276a568cad91061 0x16145564b1795b2))) (q (q (w 0xaac40a898510ee 0x2c5c24c84930f5e 0xe0c6ba4aad95a2 0x20c46938499092a) (w 0x8746ed87af0556 0x28c0044b1781b2 0x2b44096812904f2 0x36cc2b040a38316)) (q (w 0x254413c82ad0346 0x2abc56841a38316 0xbf41908a0f0282 0x2abe06c831d0602) (w 0x2abc568ca471885 0x28a557c26f09d2 0x2ab409681291162 0x9bc5078141049a)))) (q (q (q (w 0x2abc18e83010642 0xc0417e818f01b2 0x2c9a051c0d9063a 0x5a41568091028e) (w 0x71439e888701a6 0xc84507824d0376 0x2460c7831d05fa 0xbf41808ad10146)) (q (w 0x36413784e9063a 0x21cc0c740a38282 0x310c56c89db0932 0x60c39c414789d2) (w 0x9a418f48878e3a 0x51c6a9873d0606 0x28c15c82b70576 0x28e0a080d9043a))) (q (q (w 0x4a46d980dd0345 0x24f4155883115e6 0x25441268b170f5e 0x3641378a0f043a) (w 0x28c2bd81f5031e 0x9bc56883210282 0xc7417e821d09d2 0xc7417e809101b2)) (q (w 0x28c2bd814104de 0x24613782a901b2 0x2a2c19082fd1b29 0x23140c740a3863a) (w 0x28c15c82b70283 0x24606c80910147 0x36617e8dad18d5 0x51e39380610f75)))))) (q (q (q (q (q (w 0x30420d1c20903ed 0xadc6424269849a 0x17942ef809084df 0xaa62b287e08123) (w 0x27ea274c1051afd 0x2443f34831817a 0x2941e08a509163 0x1fe465287f5065a)) (q (w 0x32240f98914814b 0x1aac170850f014a 0x1ffc47b8231137e 0xc7419082ed05de) (w 0xa9c12940a59162 0xae45f4831f054f 0x29610e80a5056e 0x2a2e27e8a5108f1))) (q (q (w 0x87446385e30149 0xfe454540a59162 0x37442f4aad937e 0xc244998279055a) (w 0x20641088dad0376 0x874052831d0642 0x874052846881bb 0x94c1048caa8377)) (q (w 0x23d4105855a84f3 0x2a2c4388279063e 0x9e615c88c70d56 0x94c61782090ab5) (w 0x6ec13c8d0d063e 0x87428780a51162 0x6ee06e82b70572 0x30bc104897f0ab9)))) (q (q (q (w 0x25fc2af427984a6 0xc7c47a820b0432 0x2ab44e284b504f2 0x231c0dd894f15d6) (w 0x143c052821d1162 0x1c0a052c0dd0572 0x178c05240dd8556 0x6ee4028892814b)) (q (w 0x2fa413ccce9031d 0x6ee13481bb056e 0x143c640455f814a 0x16242af821d08d2) (w 0x26fc18e83210422 0x2cda2afc8b1148e 0x32943d7840501ba 0x178c2af40dd8fb6))) (q (q (w 0x2a24509818e8abf 0x157c15b8279062e 0x2960528a4704d2 0x21645468c6d1125) (w 0xc7c15b8c4e84f3 0x29442c8317863a 0x84442c818e8abf 0x3743ff47038642)) (q (w 0x2ddc3e680dd8ece 0x29413c855f0e06 0x2a2c1f1865c8e07 0x1c0c0c78b770d56) (w 0x291c42c83210422 0x157e2af88b1014a 0x1f340c788c301b9 0x9e442c82b70ffa))))) (q (q (q (q (w 0x9442af465d814a 0x296052865d0642 0x26e22afc9bb0011 0x2a242af465d895e) (w 0x18445d47039166 0x224e1f18a76900b 0x13e2052c7030149 0xa9a0acc4c302b2)) (q (w 0xc7418f82b9043a 0xadc15c831f1b7e 0x5dc39f42a7863a 0x1d9245dc7750e42) (w 0x1d243e5877f14e2 0x1d960bb87168e93 0xbac6668269031d 0xa9e05282a705da))) (q (q (w 0xadc0c782491999 0x29418e831f0572 0x1f2e15c818e856f 0x372463c0a51999) (w 0x1d22499c7cd16f2 0x9a449987d916f2 0x20cc31482b7118e 0xade05282a719be)) (q (w 0x143c1848da508d1 0x84410e85e31b5a 0xadc15d831d0642 0x372234c0a5054e) (w 0x1f9c23487cd1a0a 0x1ff404882a7056e 0xade4fe8732854f 0x11a63be81710ec5)))) (q (q (q (w 0x207a0ddc1bb118d 0x32c423b8475132e 0x1f661778b4c8e93 0x2ad2499c17113f5) (w 0x2f4499876714c6 0x1d2c3d787811b7a 0x18a446382690f9a 0x29466f81bb1066)) (q (w 0x8443a482528377 0x94e15d831d0642 0x29943a4c9f509f9 0x231e59f84af0962) (w 0x24410e87e704a6 0x3202129c1bb054e 0x1d92153c18912a2 0x13ea3b2c2b702e2))) (q (q (w 0x11d4564494f98aa 0x2adc666497f89f2 0x94c05281bb0576 0x6ee4d48a8a814b) (w 0x94e2c28bcb1535 0x32344cbc8390011 0x2a242f1886704a6 0x9a453b831d0602)) (q (w 0x26a605288b1137e 0x158c2fe87050b25 0x2f5412988668e0b 0x1b8c6b18705054e) (w 0x337c4df821d0c5a 0xc0445882311352 0xc74178832104d2 0x221427d4253814a)))))))) (q (q (q (q (q (q (q (w 0x32c423b847510de 0x29413788b104a6 0x94e052831d1a62 0xa9e27c89570c05) (w 0x175c0c7857b1605 0xc7c3f382a70982 0x9bc04882530572 0x94c15c8d31014a)) (q (w 0x21640a04091814a 0x94e25988488283 0x29413781410121 0x2960dd84fc8123) (w 0x1f4a0a0c2191911 0x2420ddc75f0212 0x17c3dc40918bbe 0xaac6bc42a78e4a))) (q (q (w 0x1e0405e8b830f5e 0x2f63e687670e96 0xc722c3c587119d 0x1c1611f8b831916) (w 0xc7c19082ed0f95 0x36c43bb4885935a 0x63a458cb8d0e46 0x2443c5495796e6)) (q (w 0x1de2382c8850e0a 0x2f2442c75f02e2 0x1cb40be80dd0e06 0x1ff43e687670e96) (w 0x322c18e8243047e 0x2ad404887050f16 0x8e411f8c8b063a 0x3fa05ec0910f16)))) (q (q (q (w 0x35e206ec4fd1892 0x2e4069878102e6 0xaac17d8cf30ece 0xc743d7818f0e5a) (w 0x90c11c80bd0576 0x244382878b047e 0x1e2c4b187ca817b 0xc8418f89ad0122)) (q (w 0x26b40c740bd817a 0x21643c5824501a7 0x2f62ef80bc8577 0x1d0c3af88310ef1) (w 0x222a381c7c90f52 0x11a43a3470585fe 0x14640098afa88d3 0x1d1e0b8875c8027))) (q (q (w 0x1ef23e4c05f0e4d 0x1a2419b47cb80be 0x222e11c8c4a8d13 0x26a617381050595) (w 0x63a05ec5e50179 0x5f438c49fd84de 0xade3b282b70e9e 0x2463c585e50121)) (q (w 0x1d9617081cf0591 0x1c72509cd590e45 0x8fc1904a4780be 0x22340cf818e94e3) (w 0x24405e826f155f 0x2f625087da8123 0x1d7a55ac1911235 0x1dea568c77913f6))))) (q (q (q (q (w 0x19e430247c98f92 0x132418184fb063e 0x2c5e0f78cdc95d7 0x2c9e1c184bd16b5) (w 0x2d363d08a110f69 0x124a5e5c1f119d9 0x28841964be9897e 0x250c1058dd69443)) (q (w 0x241e2fe89069823 0x3ea617c92b0779 0x1f92624c35b06be 0xf9c67a4c4b8a06) (w 0x2a2654488cc98ab 0x1e2a635c347127d 0x1cb43e08c6d80c2 0x2a262f28a8898fb))) (q (q (w 0x296e193857914b5 0x22265f38889031d 0x104a642c5e51199 0x4b432344138252) (w 0xcac1d08ac48c8f 0x1f3427187c09917 0x22ce4598c8489c7 0x22cc00489bb1909)) (q (w 0x36dc0b548b39512 0x321448a8c851512 0x17943d949158bca 0xeea459c8b3122a) (w 0x13ec26d49158dee 0x321620b895a9513 0x2a6e4ce83a71535 0x19444ca4cab89f2)))) (q (q (q (w 0x178c459460b8c16 0x22ce53c89e48ca3 0x337e05c82af1965 0x33b64ce844f1475) (w 0x136a679c37d1339 0x2a241eb84f9133a 0x2a2646684db09ce 0x1dca67ac99d10cd)) (q (w 0x285c43d43ad875a 0x317a3b9c3e307ae 0x343626d8a890962 0x12c4693c8b90659) (w 0x21ac2734d2d895e 0x23346868a8909b6 0x2336653856089cf 0x28ea273c4e71195))) (q (q (w 0x11ac2e2899d082a 0x139c22a816c882b 0x2a2644b81689197 0x2792465c8cb1971) (w 0x13ea686c32b0822 0x232c3d984db1342 0x136c63d84fc9aa3 0x37c22f4c7b9aa2)) (q (w 0x32e26a8c4e7068a 0x136c63d87b308de 0x29463d88b90f67 0x1ecc63d84db109e) (w 0x20c10980508f67 0x232c271421380fa 0x232e65d84f69173 0xee265cc1bd0641)))))) (q (q (q (q (q (w 0x1ecc273816b0916 0x13f41ad89c51172 0x1e323d9cc7b09b6 0x1a0e3cc87530d06) (w 0x139a45cc5650a99 0x2a2422f4c7b82d6 0x1ecc26d84f509ce 0x19446098c7a9513)) (q (w 0x1ecc62d84da9827 0x31ee27c84da98b7 0x136c3d983e30ff1 0x19445cd816a9977) (w 0x356627384df09ce 0x8dc30584df060d 0x332c3fa872d0ffe 0x10bc6a88d590f16))) (q (q (w 0x194462d8c7b10f6 0x139c3d983e50782 0x17ec2f08cbb09b6 0x136c2fd83d719ea) (w 0x182e5e287cd0f66 0x2d5a65dc43718f5 0x39c0b64cf583da 0xe3c1df4d599072)) (q (w 0x31ec22788b29abb 0xe361ce838c9167 0xc8418f88e311e9 0x31f460980089ad3) (w 0x29941ac8a8901be 0x2e5c3d984af1342 0x178430584e709b6 0x182c3d988b30bba)))) (q (q (q (w 0x1ecc43584da9167 0x304c62d8c7a9827 0x138c459c60b1166 0xe9425788631827) (w 0x218e30587b309b6 0x10dc5b084131205 0x31ec2ed8479085a 0xf7445984e70ca2)) (q (w 0x182c3d984db1826 0xf5c6894c5b90c6 0x182c62d84db0f66 0x6c2964c5b9826) (w 0x5b459980e71adb 0x123c08e83b51ad2 0x11e42168b5f0826 0x139c3288c7b0bce))) (q (q (w 0xf8c43188b30c16 0x1ecc26d8c1307ba 0x31ea1dacc5b0a22 0xf741eb886313e6) (w 0xed426d87b31826 0xed630584e711ee 0xed452f8cbb10f5 0x218c60983d707c6)) (q (w 0x34321dac7b309b6 0x37c604460b9342 0x22ce2ee84e290c7 0x2a242ad88630979) (w 0xed42738b9713c2 0x26844dc835910e2 0x138c26d84af0f66 0x3062257c5fb1166))))) (q (q (q (q (w 0x33b463d4863972e 0x17ec1da84db09c6 0x104452944af895e 0x17743e68bc5146e) (w 0x136c25783dd076a 0x23e40b649f38f66 0x10bc25e8d51070e 0xed427384f910f6)) (q (w 0x26743d984db07c6 0x278426d87b307ae 0x23e65e287cd095e 0x191c5ad8c6b0011) (w 0xe0c548850f1342 0xed427389f311f2 0x12bc1ee83e307ae 0x243a257c7b309b6))) (q (q (w 0xa4405b4647978a 0x291205bc0f701fa 0x32ac3d940fd8ae6 0x16fa47cc4af09b6) (w 0x25d42a889cf161e 0x11e452585cb0822 0x13e4424812f0252 0x139c32885dd138a)) (q (w 0x12bc1da85fb0966 0x12cc47c44e789b6 0x17ec27384db095e 0x32cc456896e89cf) (w 0x347c27384e28ca3 0x12bc26d85fb1166 0x136c43287b289c7 0x31ea273c4e3095e)))) (q (q (q (w 0x139c3d986471536 0x2f143e684db095e 0x21ec5778c7a89cf 0x12bc27184e70966) (w 0xed626d87b3076a 0x183c3fc44af8c5a 0x284402f872089b7 0x138e1da8b4d076a)) (q (w 0x1ab41da81110901 0x1cdc3bb44e793de 0x26422fdcdd10e82 0xb9c384462d93ae) (w 0x191e1b883b50212 0x2d12316c62d1329 0xca4267470990b6 0xeac4cd44cf864e))) (q (q (w 0xfc427e43a5874a 0xa9604b82a48e6f 0x29323d9c20b03e9 0xaa43f14865876a) (w 0x22b62b289708553 0x22ce3da83c90fad 0x63c47cc2bf14e1 0x25d61b889ec921f)) (q (w 0x22061da888102c9 0x2a605480cf01ed 0x2bf2067c5731541 0x33942fd40f7864e) (w 0x275e237886e932b 0x1ffa4f9cc050f15 0x5c439d44db89b6 0x41c5414a4d8eae))))))) (q (q (q (q (q (q (w 0x1d2c3b387810f3a 0x66438d4a71876a 0x7940c74a898e4a 0x2b0c58e4afd84da) (w 0xb7457e82da963b 0x2b0c6788b1c95fb 0xaa615487e8963b 0x1e6a599c1ed0011)) (q (w 0x1fa25a6c7ed0332 0x1c325afcda91ae2 0xed4409470d876a 0x26be4d789b69027) (w 0x5924eec3b513b9 0xed42234165876a 0x13ce1da84f2888f 0x120a277c3b509dd))) (q (q (w 0xed42404483876a 0x13c61da84f08903 0x112a276c3b509d9 0xed4226444b876a) (w 0x11261da8448889b 0xeca242c3b50909 0xed44ed43b3876a 0x27ee1da89fa93b7)) (q (w 0x183241ac3b51069 0xed4385460d876a 0x20ce1da88328e17 0x2872387c3b50e1d) (w 0xed45544a1d876a 0x282e1da8a0a9553 0x2a9a2d5c3b50b55 0xed435d4aa7876a)))) (q (q (q (w 0x29f61da8a7c8d77 0x20521bdc3b506f5 0xed459b4815876a 0x206e1da881a966f) (w 0x2922541c3b51505 0xed466a4a49876a 0x2f161da8cea972f 0x151a604c3b519a1)) (q (w 0xed43774547876a 0x209e1da88268ddf 0x34ba609c3b51a71 0xed45d84c5b876a) (w 0xe461da83909763 0x373a591c3b51645 0xed46924c6b876a 0x32ae1da8da098f7))) (q (q (w 0x1c0a3dfc3b50f7d 0xed44994703876a 0x20c61da88309267 0xf2a5f0c3b517c1) (w 0xed46be43cb876a 0x2b5e1da8ad69977 0x1a12048c3b50121 0xed45084685876a)) (q (w 0xed61da8ad09423 0xf1402a805b13e1 0x1a9422540558dd2 0x1db21e2c6cb00b7) (w 0x11221d6c6cf075a 0xeea4f8c6091412 0x1bc3c54a099016 0x18f631e844c95a3))))) (q (q (q (q (w 0x6240e189e70b49 0x1d7c17387a899a3 0xccc1e28d6099ab 0x1de435b875e878b) (w 0x120235bc7430f52 0x2f52675c63b116a 0x27bc6634cf182d6 0x1f2c3944cc782ca)) (q (w 0x23360f788cc8f97 0x164a68fc8d509f9 0x1ae437184f10736 0x22c33e439b879e) (w 0x52c03e4d25884a 0x34be46a84fa8297 0x1bfa69cc8290c19 0x11dc39b4d51895e))) (q (q (w 0x35ce0ec8a1c9ae3 0x35d622f85e10695 0xd861b0835b1399 0x27724e6c1ef16ad) (w 0x14ec5104d79880a 0xc9c19583e914f6 0x2b7e6a78ade9afb 0x180a6bfc4050909)) (q (w 0x140c3fa4d95851e 0x1ab635684849b2f 0xeec03f803f0435 0x2cb645a8b2c807f) (w 0x7e463cc00318f1 0x31e663c81f69b43 0x1e2a6d2cbf711cd 0x9843764da9845e)))) (q (q (q (w 0x30d2376c6090332 0xb3261ac5bf12a2 0x2b4a102c20503fe 0x13145894ad38966) (w 0x27c613089f09b63 0x10026d9c4c909f1 0x984151440180d6 0x36f639b867a9b77)) (q (w 0x279233dc85b0cf5 0x1e2a6dfc57d0ae6 0x3736157829d17de 0x11326e7c4050901) (w 0x223c2094dd5880a 0x331c3d24413865a 0x15cc2684cab9956 0x35760018d5c998f))) (q (q (w 0xe762ac839d1489 0x282a056c0ad01fd 0x7a411d4ddb8192 0x8ee352844c83d3) (w 0x1c2a2f8cd510be1 0xec422645b18b62 0x41c54143b1890a 0x37761f385a09aa3)) (q (w 0x2e0a6efc231104d 0x269c3874de196da 0x378e17782dc934f 0x37966268b4512fd) (w 0x1c3a6f3c53b0b45 0x183c2f84de98dae 0x27c13b45f18aca 0x37b61e984f09bd7)))))) (q (q (q (q (q (w 0x2cfc6f7cd7110dd 0x37ce4228da49be3 0xcb26fac2bf0635 0x2da44ec8d0d138a) (w 0xbd44fc86009a1b 0x37de2cb822a93f3 0x1c426fcc6951065 0x1aa45fb88fd0ae6)) (q (w 0x269e1b889a69bf7 0x1c4616d871105b1 0x10bc244809d0835 0x37f624f88648913) (w 0x1212551c3f51545 0x1e646ffc40506e2 0x1dfa700c7930f1e 0x1dc43ba877b1bfe))) (q (q (w 0xaac06d878c8eff 0xeec1cf8a7e9bff 0x108c01c867c94ff 0xe4459b84e1010e) (w 0x282c419800d0d62 0x21944ed8357020a 0x19f66fc86e88723 0x1ba618f8c210639)) (q (w 0x14b2610c99d1315 0xc2a6fcc5db0a22 0x380e296859b0382 0x381630884a910c9) (w 0xccc02dc05b1065 0x13ec1d481529c0f 0x11bc20a4e09970e 0x382e3048090882b)))) (q (q (q (w 0x153a706c6e50dd5 0x13843aa4de99bd2 0x2dc2707c74f0eb6 0x1eb2708c18f05d6) (w 0x1ba2709c7d70222 0x17642494e1584da 0x16e62dc85b705b6 0x176610c85fd13cd)) (q (w 0x233a2feca2d0c19 0x22fc460857f0496 0x2872467c5db0312 0xd042964a2d84c2) (w 0x112c43f8cb29c2f 0x26042a9894690ff 0x176c2da85bd0a1a 0x1134211840c8b7b))) (q (q (w 0x31a442849818896 0x3866189878098d3 0x27526a5c3831a95 0x386e00381310e26) (w 0x387615580bb1421 0x387e37a81c7108d 0xb7450788fd0dd1 0xc7a17cc11b05f2)) (q (w 0x2ea62608a651752 0x388618e82870dd1 0x3d407c83691331 0x235640188d49333) (w 0x209a11ec23d031d 0x5e43a148278792 0x1122711c7790fbe 0x1c3435189db173e))))) (q (q (q (q (w 0x37561998dd4973f 0x107a1d1c3a30a69 0x320c3f145358862 0x1cd43c44985930a) (w 0x1e261558a108e6b 0x112a508c2430641 0x36a641c467017e 0x25dc004429b8536)) (q (w 0xa6e14d8ad89c4b 0xa6e14d8e0b1bfd 0x36da56cc0031b6d 0x29ca0d4c0410352) (w 0x247c1df86790c62 0xa3400482db003a 0x8bc1168da303da 0x2f9c1788c971056))) (q (q (w 0x19e42684c97845a 0x37fe40383bb1b6f 0x18c453983a115a9 0x2f9c14682db1bfe) (w 0x237c0f786e7045a 0x208c1df4a7385e2 0x9a41378d529047 0x37fe0488d5389b6)) (q (w 0x21ec5e4cbc909f5 0x28f43c04e0b90ce 0x1a8c41884491c4f 0x121435986af1052) (w 0x2bcc084840506da 0x1ff440e8c8d0fb6 0x177c2f1895114be 0x10b43e687af09b6)))) (q (q (q (w 0xcac2358437086a 0xc0c3b3817d1c16 0x219c18e819f08c2 0x2304436874b0572) (w 0x2443e0872d09b6 0x21ec052419f9bfe 0x136c460886d0982 0x27f426d85e510e6)) (q (w 0x67c04887c109b6 0x1abe1f18c68833f 0xcfc37b8a51146d 0x22fc1f183bb077a) (w 0xcfc5e78850867f 0x24445f83e3077a 0xcfe0cf85e50bc6 0xcfa2f2c8bf0121))) (q (q (w 0x219a0cfc19f0146 0x1f0219fc3e31792 0x325c156419f833e 0x8fc651818f11a6) (w 0x24426d88df184e 0x67c3e088df18de 0x63c1788a92855b 0x136c6a980d90572)) (q (w 0xbc4156831d0122 0x3660cf809109b6 0x36606c8279033d 0x2fea0cfc4bb15e1) (w 0x353c3a84279831a 0x12cc4ce8c28855b 0x2b5413c85848573 0x1d461a289288d67)))))))))) (q (q (q (q (q (q (q (w 0x2ca421b8a9b103d 0x9346fa443789f2 0x20c61958a7a903f 0x285a469c1eb17c5) (w 0x18445f049298656 0x27f625d8b1292a3 0x20b250bc4c909f5 0x184c6f6482d8622)) (q (w 0xeae1d58c8a94f7 0xe6a323c4a30c8d 0xc543df439b8c26 0xe065028380862b) (w 0xe92189c3131101 0x72c66843a5864e 0x22060c68dfa8f7f 0x35d22c1c6b30b05))) (q (q (w 0xbdc6f946b381aa 0xe46155839085ef 0x1a120d4c0030351 0x13d454d46138c26) (w 0xbde0c682f68d0b 0x24b22dcc5b90b7d 0xbc416d89790b7a 0x18142bf87108b7b)) (q (w 0x229647188a49527 0x2a6e4038b150775 0x1d7215cc40f0571 0x28c2f24ad58212) (w 0x136a051c0911182 0x14f42d24317862e 0x1d9c08287ae8b4b 0x10b456089e48bcb)))) (q (q (q (w 0x2bc65948ac907d2 0x63a579c2fd163d 0x2a7404089ad042e 0x354c13483f504a2) (w 0x18439640a38146 0x28c06c82bb042f 0x82c420878a84d3 0x2314396831700c2)) (q (w 0x28c06c885904d2 0x9bc557878a84d3 0x9a439684db00c2 0x2fb2051c0d90146) (w 0x28c04840d98472 0xc7c10c85a08123 0x4243b340a38496 0x32943ff42698fb6))) (q (q (w 0xc7c2eb8b0284df 0xaee43983010982 0x1cfa18bc8150f4d 0x13c423387cf093e) (w 0x1d023e7c44309e6 0x388a3a3cdc10e8e 0x1624522484191f2 0x168460f859c90b3)) (q (w 0x2abe5e98575073a 0x2c4e39f80bb0f25 0x1dc43da81110f41 0x2c7e70e873a962b) (w 0x269a5e4cc450fb9 0x1f443db87e10552 0x9f413342a996be 0x18144c7831a934f))))) (q (q (q (q (w 0xe462508390931f 0x3f2250c23f17c9 0x184c3fc4aaf955e 0x1e3c58f87a08c27) (w 0x180a58fc7710f6a 0x1ffa5afc7ff1a62 0x173461b4bd38b9a 0x8f6120823c97c3)) (q (w 0x125a120c333088d 0x22c2223c4951776 0x36a25ddc5fb16e6 0x23a5f1c1910332) (w 0x200c592402d805a 0x2fc3a14435886a 0x2c9612084490f2e 0x17ea1c9c39306f5))) (q (q (w 0x35c433f45fb91f2 0x2fb661e8cff167e 0x29a462f899d1a01 0x148e29183bc94d3) (w 0xada5fdc4051211 0x22344874c1f90da 0x30f66d5818e986f 0x21ba622c88d11f2)) (q (w 0x62c15f89f5005a 0xb626284c10992 0x1802634c0910f39 0x8540c685dd0bae) (w 0x2df65be84c10422 0x31be0838cc50ea9 0x1e92645cdc70e59 0x1d82637ccc118de)))) (q (q (q (w 0x20a64bc72702e6 0x592015c24d0056 0x3245a74ca399d6 0x7645914ca59416) (w 0x33161278de69983 0x19ac4b7894b1759 0xc0c4db494b83b6 0x292c56f4bad8122)) (q (w 0x36143c94adf8ae6 0x30e418584fc99a3 0x33ae418899c9873 0x3652009c0130a2d) (w 0x184c3f34d018526 0x22dc59b46138f82 0xb7245bc40509ba 0x336a6a7c2db1c2a))) (q (q (w 0x6cc28c40c5818a 0x132c6a141b98372 0x1eac28187a88997 0x308e611879899b7) (w 0xcb26a1c1d91059 0x15821b0caef06c2 0x2d1427d4aef93c2 0x15cc54b80fc9aa7)) (q (w 0x2a5e1758d8881fb 0x21325b2c2eb16c9 0x331c4234d758386 0x207625c881c908f) (w 0xca460b84111636 0x2c1e2978b069b0b 0x214237bc6f71431 0x14fe29f854106ce)))))) (q (q (q (q (q (w 0x1f1a6c4c01d16c5 0x1e023e3c833102a 0x1ff43ed874b1952 0x1a942244ca98f9a) (w 0x69e00181a69b2b 0x263259cc3871671 0x33d24c6c099012a 0x7342a14cf58006)) (q (w 0x5042ad4ded86d6 0x13ec68c84f88283 0x20b46a08cee8ab7 0x8d46a44cef83b2) (w 0x338e6718cef0466 0x1e2a4f8c40513e1 0x32e40d74cef9236 0x34660488243045a))) (q (q (w 0x2f9c66e8b650a1d 0x25160f78945048a 0x63a66ecde1063d 0x26b45468d498396) (w 0x18446fe4de18642 0x26b46a446118536 0x197462f4d498642 0xa1c18e4df3959a)) (q (w 0x23b64768c249beb 0x295a6fdc2ef1539 0x26844bf4dfd824a 0x7246124dff989a) (w 0x352c6ab4e0b8642 0x1c3c36b8a009aaf 0x385603489b29403 0x13ea697cd2f10a1)))) (q (q (q (w 0x21c2424d1f9a3e 0x20cc358810d1416 0x38a61b689fe9c3b 0x149c5dc893d02dd) (w 0xc0488b570bc2 0x380a4d2c1f1134a 0x2ffc46e83bf0aae 0x380e4e583470356)) (q (w 0x331a715c9071299 0x30c1d84cc7819e 0x1145b143b1880e 0x148c1164407877e) (w 0x331c37a45238b46 0x1c2646a8708998f 0x16ca716c69f1301 0x1854325825d0806))) (q (q (w 0x15c436f86d90db6 0x4410181b70b1e 0x300c5d883550072 0x1c2c0ed870f0d92) (w 0x80e2818de9072a 0x23ba12ec5dd0ff9 0x2441228d8f18ce 0x15c628189748807)) (q (w 0x163e30782e71491 0x14de5d985370591 0x1132182c305099d 0x176c3fe436f86de) (w 0x126c24e889c899f 0x183e5dc8ba2893b 0x338a36cc1d91825 0x1b5c130825704be))))) (q (q (q (q (w 0x183438786d90cb2 0x28b453a85b08db7 0x1e1c0c746df84c2 0xc7c122823f0472) (w 0x211244ec2f10f0f 0xbc40488279031a 0x8545ec82d8908b 0x634178831f0dd2)) (q (w 0x5ec3f34215908a 0x1f9a422c7810e5a 0x25d6460872d1a46 0x179a4d7c091135d) (w 0x26dc14982870b7a 0x29261788091063a 0x16f62e6826d0b79 0x1f6a515c24d1455))) (q (q (w 0x328a53ac44d080a 0x13bc3f34ba38932 0x1d1c34086390d72 0x13944f4878117b3) (w 0x16f41438c690f9a 0x25e424c88fd0202 0x22044608c430526 0xbc418e8091136e)) (q (w 0x35e43ba44e5913a 0x5b45bf8d6c9827 0x49c07b85430012 0x25e444081c305f2) (w 0x10418f81a30aa6 0x1aa45fb829311fa 0xbc418e8091136e 0x37b4185814a98cf)))) (q (q (q (w 0x2ec43c5414b8a5a 0x1332651c31f0462 0x52c29080091c2e 0x2f6408f8ca30322) (w 0x23042728c671826 0x31a452487cd1886 0x1ff40e781c301b6 0x40444089af0b7a)) (q (w 0xc7c44e81a30aa6 0x1aa45fb88fd0082 0x26dc14989790932 0x52e178831d0122) (w 0x14b439b833d0691 0x292409b81ad10de 0x1040d18553135e 0x13243548bf711fa))) (q (q (w 0x30e414989cf12f2 0x26dc440831f0386 0x2274178831d0122 0xd0400443498296) (w 0x25dc0d6434190de 0xd2409383410a5a 0x25e42a9814b1872 0x23f435480410346)) (q (w 0x2fdc0e188810526 0x292418e831f136e 0x1bf444e82f10122 0x282a0a5c2f1042a) (w 0x2b320d1cd6509d2 0x27c210ac67b13ae 0x12cc5784341817e 0xc1a1a4c33f0cf6))))))) (q (q (q (q (q (w 0x25407344cd843a 0x2440b58a6f02da 0x70c5be818e89cb 0xc7418f8da504da) (w 0x1334178814b128e 0xc72274c1cf0122 0x154e5c1852197ee 0xc82290c2eb0a41)) (q (w 0x14840c7824f0f7e 0x73c27a84db151a 0xfd453b44f589d2 0x13d427d84db07c6) (w 0x23c419044f589d2 0x2a7410b4521849e 0x2e0c354c7c10b7b 0x2a34274852110a2))) (q (q (w 0x1ebc27484db09ea 0x3362274c7f503b2 0xbc418e831f17ee 0x13344608a8d117e) (w 0x1d2a266c1cf09d2 0x6401744e98176 0x3ee22f80fb1892 0x1fba27ac9310545)) (q (w 0x17842a587fd0a06 0x1b4c30085630bba 0x8c430482230ca6 0xc741438c508a43) (w 0xa945e188429103 0x220426d42a58122 0x63c02e8c8a9087 0x1e0418e82870386)))) (q (q (q (w 0x2df443a41c39086 0x52c048831d136e 0x70c18e8287054a 0xc7c44088c11086) (w 0x146c5da854c8387 0x3240cc88ae854b 0x1ebc2f287cd0fde 0x176c0b4878118d2)) (q (w 0x9d404b809b0bba 0x2441788303161e 0x136c14482e104aa 0x5a464e451b8386) (w 0x86458780970136 0xa24048818f05da 0x38222f2c51b0386 0x24c513870907ea))) (q (q (w 0x2c3c18480070136 0x210e0c482890122 0x32bc440c06f0f81 0x1e0244ec3210396) (w 0xb4c44e893182d6 0x146c2f281c31086 0x146c0e1828918a2 0x1796259849285a7)) (q (w 0x25c0b4894f0a35 0x2441788b0f0136 0x3272421c2d30386 0x146c62888430bb2) (w 0x26c04b81690512 0x70c16982f1161e 0x2f3c44c42d38122 0x288403f84410bba))))) (q (q (w 0x7342ec85f90436 0x379c2d185a10a7a 0x1c04f809318a2 0x2c3c13a818f000a) (w 0x24417883030602 0x1cb203fc1c30512 0x1743e0821b87ce 0x22fc03f878100de)) (q (w 0x66427a407f85a6 0x19b431285db0fde 0x1e743d7809b0592 0x18241788b0f04ea) (w 0xa2417082550122 0xb4c460807f117e 0x3fc4cd0386 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,7261360160768925175141195976376392),(21,954877483903426705),(22,1139534415615303833),(24,6494010602255776055430),(31,71636529590043332133920904),(35,5760432126539666074735619711574022),(37,779209057533853835),(38,9335043388333347782801),(42,6774589757921262547334129345167377),(45,4722762847470307754006),(57,2877899250978227568646),(63,128654873993263),(71,65289816507438526236926088),(72,183),(81,16174940333),(82,1013427577862873240),(83,10183021592041931055122),(84,7969961800084342595720),(86,7969952807728494829704),(90,66498742214450520209424524),(91,65289816381322892860866696),(94,119853277749277),(98,93694961032858202682998803),(103,1139543212648112304),(105,11812569256),(108,1433773),(109,12550848575),(110,557138306461838821665126088838),(112,13824811025),(114,963870386419859607),(116,12987016787981905813536),(123,1008927827197239452),(125,4381532852081048213366829793575056),(126,76473450479738995382894798),(137,1824007880823758854),(138,57495520299320238845096499909224529946),(139,87421711753363),(155,981871590655615111),(160,9298240006267967348906),(163,1053955572166901807),(165,16980295867),(167,995414277253963912),(170,66498447197157976588845200),(172,1013427026764472460),(178,10551816850933027127318),(195,222104838832168),(207,9335142492817743012045),(208,96768768680071),(209,3772914467097519889358494768554006),(211,1053944579668435079),(212,7896138809287613046923),(220,1612345298024603689),(221,8486484144393913065499),(224,15637799081),(233,32340684347767820887670790),(237,3416435),(239,17531121683048928624328710),(244,129204361732241),(250,837765199746654367),(257,174245177230202167180350143428537725829158),(258,1414190210337841178),(259,128452353101016640017219596),(265,7674764354758795935880),(266,139104395993303),(267,9664323631),(269,132505178595344),(285,1932092074401251350),(286,132503232192687),(288,12618036865563303231567),(297,139103322202266),(300,13651153627726985224245),(302,1761394),(307,34456525915544701768908806),(308,119857236893723),(311,138553096110173),(312,1094478076094660755),(316,9335142475223409205418),(321,1819518574713471015),(330,6973684503214254375056),(331,1139543212648267957),(333,63),(334,284760062906653807818505117743),(338,267427391088703509488468312102),(339,1035941173657387039),(340,5111761502069503500065462410526762),(341,516155),(342,8892344070006086434985),(347,711654513233231905),(348,76473450434699150415782092),(349,76473487395749539253485741),(356,1414163272303001642),(357,1414163272303001626),(358,1414163272302936090),(359,1414162721943142426),(369,11585118260682304167978),(379,9335142475223610605741),(380,139100771573917),(386,67708000341195045775777949),(387,128655344123947),(389,131957033410728),(390,8892366575357960495272),(391,123155503587415),(393,16926990787607296603275286),(394,708167595791243854139286085654),(395,554653357373225287032911642656),(401,12027736546106740891654),(402,3283907800872843280408),(408,31737512876698645807292456),(415,139104395993295),(416,2616715592586410537187815752917017),(420,139104395993307),(432,1058466323519627468),(439,6936809415833072724191381408628742),(441,1053962723153666195),(445,6774587278111916776881606179225670),(447,129206509478033),(448,8929282601847367581901),(454,1053957225595887754),(456,38689205305878437075083293),(457,55497418989722276008234279252146061382),(461,15200626076826045120544),(462,8707921672962785812686),(465,111611974221965),(466,132506587996365),(469,1090001416650145997),(470,963870386419859479),(472,856757873700759479040140853267),(473,1504246261309063238),(474,708171221535739103332985470998),(475,113813010128967),(482,255045270022387708618862878742),(485,871585958027251672001020698656),(493,70730204169238078947467402),(496,116562259992721),(502,132505379938449),(505,11585037196439035723823),(507,1008923428546789520),(509,8855446083207043825808),(512,856689267197407851383156367386),(513,9298244509318241443992),(515,1053962173465280683),(516,76170997614356407949959249),(521,9335038901779036364947),(522,9335110970919221928151),(526,599233709255209296722970951818),(533,11585348008035310067762),(538,1085495068377948360),(539,9335156016261747146971),(547,8929210537655118545042),(548,1540279456911474710),(549,1540279456911376406),(550,1540278906820018198),(564,8855148809893817745441),(569,119311441690777),(575,38689574245281106435366974),(576,1558296054712647706),(577,1558296054712582170),(578,1558295504352788506),(580,121510397894811),(584,8117553796212875042955),(590,1747449987975569480),(592,927838841360072848),(597,14020088508100255383581),(599,27717009470),(604,121510733349021),(606,9298240006267967611082),(613,1139544310683238557),(614,128651517878315),(615,1892466),(616,1139540462124204220),(618,106390084321065885076029457),(619,7140032164530623563781103084560416),(620,4868288383326301690489291560960033),(621,16913399937),(622,12618090910408166268950),(623,12550660230),(624,12765561280205473407007),(625,36225641522074530447049402923450884118),(626,8043744288722874761368),(627,27808651527885493341773846),(628,83566574952471),(630,12987084341976316444752),(631,12987084341976316444704),(632,12987084341976316379168),(633,12987084341976047943712),(645,73450951463264431780536494),(656,42041784807012298425130172460652904486),(657,8892267506062165672111),(660,124807925784691),(666,1103514964244193426),(667,52178486817342868605389232924977979442),(671,1049465172115710120),(675,63145347830456800377835441619514777626),(681,102816485294248),(682,130305953980587),(685,123709823770777),(687,120407194747014),(693,927841589400092719),(694,37783101318056363772248104),(695,33853944816845430664527916),(696,896306371617738378730550288463),(701,139104463184045),(704,584378731273512068515273982090),(705,73148867591322213893497014),(707,76171219020333934464827560),(711,4612194957624229470234),(722,8892393607402762928297),(725,7708172398800220013494626989596701),(728,4722888963653842223154),(732,73450582456313818746601626),(734,132503768260655),(738,9335142501614574272712),(739,4317051569790144544820),(740,112443752373284640605503538),(745,74055635761024430757281999),(746,1135039612953878697),(748,130307833176253),(754,1139534415481421978),(759,63140926257732844179407098236942032968),(760,4612208498113751007292),(765,8264929567876005888033),(766,4722645736286467702806),(773,73450877631245545411035336),(774,28992077886),(775,7896026206101581267083),(776,563003285842821152),(777,8855446074952719515680),(778,213856219643910),(779,1035945575932575878),(780,216055242899462),(781,218254266155014),(782,213308745809960),(783,222652312666118),(784,224851335921670),(785,224853617901608),(786,3449143),(787,3481969),(788,3514655),(789,3547451),(790,114861530230040104836759632),(792,128657693171867),(795,3514653),(796,3383583),(798,1292580927314640918),(799,98967926202540),(800,8929066404873044705419),(801,3187043),(802,164380478373928),(803,37782879876059936313393181),(805,218258695880776),(806,164378196393990),(807,3318099),(808,34758831188952601950634006),(810,2548015),(811,3481903),(812,3547439),(814,1085491220087267537),(815,15101190349),(818,3547447),(821,3416379),(825,14429708423),(828,130307833077937),(829,139104395993304),(830,316944992623171196288982704190),(831,121510599155912),(832,10551929453568162258970),(833,6369256027706776000641441565368346),(834,9335142496116479287505),(836,15052930516600733884422),(837,936852638154465425),(840,26599578134329822517215302),(841,3481935),(842,3514703),(844,3187027),(846,27808651491856696322809878),(849,3449175),(850,3514711),(852,132504977113135),(853,1135030815786868892),(854,1292583126337929242),(855,16175079631),(856,3514715),(857,534855084482648927517646463110),(859,4665414770292824302502204343287850),(861,37782916796570231252451357),(862,4612122917624927993888),(863,4722762847470307696671),(865,1010270902270495160034423898162),(867,3449191),(868,3481959),(871,963870386016215063),(872,1135030266030686301),(873,3416427),(874,287236849716500806075570118703),(875,3481963),(876,316950432936789281927669866527),(877,2596457948433337445934637156524063),(878,120409073868934),(879,4462672369230480880070081273847850),(880,15101239507),(882,1139542662825058485),(883,9335151511563211866284),(884,12617941163),(885,76473487395749536770457772),(886,21436154476303134535663187721095340074),(887,4722848401019082522671),(889,7707632599820830025495640416026696),(890,1139543212648169648),(891,623994626214575618076318490824),(892,127008023109834),(893,76171219020333936612573384),(894,12617875609),(896,3416445),(897,5801338663746843266007961497813024),(898,11745468573),(899,626470808782878213465190285513),(900,1085491220086915229),(901,27918336062),(902,28186771518),(903,28455206974),(904,8633923006042299809964),(905,1053958323832209555),(917,8633913996085943459883),(922,8264925057129149480993),(923,123709555286161),(926,702645114417979425),(931,8264852999535111446559),(932,123709018439833),(936,986406529787338887),(940,7895909108658951888924),(946,1414234198319259698),(948,12214329375),(949,71032730812578761746538634),(953,9335147004664445804751),(959,7018312956572696246439134701535258),(962,8633913997743332073631),(963,139100838912175),(964,4722776342873476685846),(968,1630433370859986986),(977,7896044216647773003834),(985,851282595832750239),(991,76171219020328988810092713),(994,10671579283),(995,40213690672051462512053153896113373206),(996,1053929183887835215),(997,1080977169931173919),(999,7140032168157253376597763792961568),(1004,120409073991837),(1010,13355924648408021327914),(1024,100949475365906288218857546),(1025,14832836817),(1026,76170628611875306662649873),(1027,13893189833),(1028,1035907085977903135),(1029,9298244509318241714379),(1030,8264979067335235330075),(1031,8486484160886587252763),(1032,129207784169611),(1033,72543149811950203609530400),(1034,4722803380417380991008),(1035,8855473062466563088465),(1036,1080965077316993168),(1037,38689869460746876463071270),(1038,8670956118424497488029),(1039,103365435662481),(1040,119311240388806),(1041,13893214406),(1042,132502963200105),(1043,37783101309056311812931632),(1044,3547423),(1045,129205167055014),(1046,11142297321521979711530),(1047,13893156945),(1048,1085496718383653069),(1049,28723642430),(1050,4722645736836559159318),(1051,13960339527),(1052,1302675),(1053,10671562887),(1054,1094477525801844870),(1055,123708951281809),(1056,69521499557409053551149089),(1058,123155906691105),(1059,9335137998015416565948),(1060,123709823869082),(1061,1139543212648317130),(1062,101716369670297),(1063,123709018415257),(1064,132506252411087),(1065,14429708441),(1066,118208171557017),(1067,3514721),(1068,623994324019996184319509495980),(1069,132506252411081),(1070,138553095626845),(1071,87421711696006),(1072,87421711769734),(1073,120410952949898),(1074,4722803382616404246560),(1075,139103322177743),(1076,1040449725382910154),(1077,1013431426891784399),(1078,139103322103961),(1079,139103322218696),(1080,138554573168849),(1081,16980345005),(1082,12416549017),(1083,1139531116141191322),(1084,118211393175703),(1085,123709286916303),(1086,14698602655),(1087,284752808613717738307371589654),(1088,13824811039),(1089,9335065931624279081170),(1090,8486213928416270622745),(1091,6862873421734660751393),(1092,98967791927435),(1093,15772016813),(1094,16979976365),(1095,139103053766856),(1096,851283145789923500),(1097,1085491219281346607),(1098,12550660235),(1099,133055739748507),(1101,1139543762470928564),(1103,101716906573977),(1104,1914089222441812010),(1105,101716638163113),(1106,842273197823205528),(1107,139100771729562),(1108,102815008776326),(1109,132503769120943),(1110,896306371543924372040243961903),(1111,18136064257745605194104854),(1112,1008893188419747873),(1113,8855419053355559501905),(1114,3416411),(1115,284754017687192385712879280150),(1116,13356005721448724906026),(1117,8043492068451037167649),(1118,1139543211977187537),(1119,16913268865),(1120,16107962497),(1121,16174653597),(1122,16980517037),(1123,123709756219537),(1124,1139531116678078603),(1125,68010158000120707809927366),(1126,581900130816564151434351984796),(1127,133605696577665),(1128,8486340030308973068315),(1129,1085496717980688557),(1130,132505983983792),(1131,1507377),(1132,1103485275215413400),(1133,14698143897),(1134,127007553347719),(1135,12550791341),(1136,123709756661965),(1137,101717040799896),(1138,972895727079022663),(1139,8929070911221921120426),(1140,3449203),(1141,544759813427198308464242081834),(1142,6494028627100384239752),(1143,9298244509318241452204),(1144,76171219020309195453202601),(1145,8486484158686758821927),(1146,9298010295746184970396),(1147,14698373279),(1148,11745435801),(1149,118208171532426),(1150,102816753819802),(1151,14429937823),(1152,8633918497494601515146),(1153,102266796662930),(1154,1918659564040838266886),(1155,9335137990317962666160),(1156,1892438),(1157,835670),(1158,1630414672786972770),(1159,98967791960217),(1160,933974),(1161,9335038903425552285835),(1162,76171219020333936612597960),(1163,14698143901),(1164,2941243),(1165,1053944579131490442),(1166,1507389),(1167,114363102060679),(1168,120407194820742),(1169,1008893187614048303),(1170,9298244482926741102748),(1171,6789163011584847675537),(1172,9335147007963584798933),(1173,132505379938511),(1174,9003105606939358675099),(1175,118208171581587),(1176,1261598),(1177,10551803339584254976022),(1178,13355966599),(1179,113813010768007),(1180,13208332681418425950255),(1181,14429708426),(1182,129207784136843),(1183,129207314800838),(1184,72846488503903778604712080),(1185,1139543212648317098),(1186,1135036314150199471),(1187,139100771729578),(1188,139104597278781),(1189,8458391268877788209022059355234330),(1190,1139544862318485724),(1191,1085491220019658799),(1192,12987070831177165439005),(1193,1139531116342493384),(1194,109411541598346),(1195,94569275564185),(1196,139102986346675),(1197,990912328639144083),(1198,1139531116678078666),(1199,139104060407989),(1200,103915594293418),(1201,12685009069),(1202,11745444009),(1203,1035927981598785687),(1204,96218408771723),(1205,1053944579131490459),(1206,1139543762471190740),(1207,11585073225236054728730),(1208,109411771653779054783848495),(1209,284758853980834193189330411567),(1210,106394327572128235501838368),(1211,11208482951),(1213,1103514963975757970),(1214,92918464479368),(1215,132506252443801),(1216,846853145309220564801958363154),(1217,1302555),(1218,1080987069696835665),(1219,186372858675272),(1220,123709756735695),(1221,1085491220020134095),(1222,1058466322848080019),(1223,911200341589544677946864574544),(1224,14020088508102268911676),(1225,127007553347785),(1226,8264988117969696653345),(1227,10671440006),(1228,8154379716068944035988),(1229,1085497268005109960),(1230,123709622509772),(1231,121510599196879),(1232,123709890977992),(1233,114363102093451),(1234,1058442130371051659),(1235,34456525938062699905761286),(1236,11585118260681968443421),(1237,833265998434205848),(1238,1482928),(1239,1080967276340117648),(1240,7674746338161263214731),(1241,17833685210871661313736710),(1242,8154442781860312883387),(1243,103366308298904),(1244,132506252378321),(1245,14698143883),(1246,15101264077),(1247,123709421101208),(1248,102815948423322),(1249,1507501),(1250,15101296841),(1251,139104060383445),(1252,990912329109119178),(1253,127005405601927),(1254,8671005645374336917638),(1255,1139544861244612796),(1256,819750799357165599),(1257,11745443985),(1258,8634062630277010899082),(1259,1139534415615697111),(1260,123709823754385),(1261,4722803382616941117472),(1262,4722780864068645797914),(1263,4612122917624525439038),(1264,1859799),(1265,27506161805062804009533446),(1266,8634067138824709456076),(1267,1135037413930541228),(1268,986391685037965471),(1269,132506990739625),(1270,13356005721448725102666),(1271,10551947470165694996502),(1272,2616715592586410537187815752917014),(1273,927843789497827386),(1274,123709622419609),(1275,9298244509318241820880),(1276,1139540460647653546),(1277,10551803340134145040406),(1278,1139543762806726861),(1279,12765709902292852490266),(1280,62871780148527365951569962),(1281,900821639964467334),(1282,1139539913509396685),(1283,12550660253),(1284,9298244509318241714383),(1285,4722645723640808816662),(1286,101166613766289),(1287,16980050077),(1288,12349464721),(1289,1008919575893114911),(1290,86441553801710807428620317),(1291,139103322112157),(1292,132506252337354),(1293,792718756300284040),(1294,576493191252230170),(1295,1441849),(1296,9335137995265295384776),(1297,16174776489),(1298,16175145129),(1299,16174940329),(1300,12617908281),(1301,936841640957542535),(1302,4722884429266077171738),(1303,1135039612953682121),(1304,130307229155533),(1305,129206576603275),(1306,129758143275051),(1307,1058469621718966472),(1308,94904624852840169098043423),(1309,1058469622188753101),(1310,1302551),(1311,12617969311018801094687),(1312,11437373169657520209951),(1313,1139544312226996437),(1314,8707921672962785788108),(1315,837748700830187551),(1317,1139544312227045589),(1318,7600761203478323535903),(1319,11811659833),(1320,15101239504),(1321,8670983144970466771151),(1322,594278926340751841986398519431),(1323,102816283861146),(1324,16175169705),(1325,1139544861915750605),(1326,9335151511563212128465),(1327,9335151511563212128460),(1328,10671595659),(1329,11611119761),(1330,123709286916241),(1331,195164521971718),(1332,123709487816849),(1333,186368428949510),(1334,10670530583),(1336,10552357352165933776987),(1337,76473413460128614833283238),(1338,12618554794363857715222),(1339,13825605679),(1340,990912328639324365),(1341,12987016787981905428497),(1342,103371275130818966544113734),(1343,579425459774628592790428836040),(1344,1499222),(1345,10551785325185745502233),(1346,9298240006267967471818),(1347,12616933425),(1348,8486322008206566809616),(1349,1013427577862815896),(1350,16174768301),(1351,111225787599529900205940815),(1352,76171182131347190535807180),(1353,626470506293101322287468396718),(1354,1540145),(1355,133603213615258),(1356,139104060407965),(1357,130306356666570),(1358,16174776465),(1359,1085497266528706761),(1360,132506990485680),(1361,132506722246801),(1362,499769),(1363,1504253408134668358),(1364,846853145309220565352855535686),(1365,76170370100764090078830625),(1366,72543851175594503158562960),(1367,76473450479738995181469876),(1368,1035941173657387055),(1369,1085496717980950733),(1370,1053944579131260967),(1371,16174743697),(1372,1630361895557636173),(1373,139100771664026),(1374,1089975025887764626),(1375,8929066404872709161106),(1376,1139543212648243404),(1377,846779546028187787),(1378,8929215044004330766538),(1379,8929282601297611768013),(1380,132506252443860),(1381,73753441181594520896553131),(1382,132506252443863),(1383,1139543212648308937),(1384,11677589535),(1385,5132048863433349210006662137102540),(1386,8264843959346414444571),(1387,4868288383326301830103629057163326),(1388,1035945575932190859),(1389,1612416766616059942),(1390,1139539913106366621),(1391,76473524293741836055969961),(1392,130306826453197),(1393,120410416431258),(1394,792728652710289544),(1395,139104463233197),(1396,195166803951656),(1397,139103926231197),(1398,1067482319001608397),(1399,129207046324394),(1401,139104530170037),(1402,13893156939),(1403,62569216638713534616322110),(1404,139104597401773),(1405,25995004526041467670028294),(1406,8965964399368870363290),(1407,139099764891793),(1408,128108608487631),(1409,9335151511563211866289),(1410,128107064975561),(1411,1612416773058781282),(1412,13624402059),(1413,113812742332555),(1414,86441553801713007995387935),(1416,132506990731433),(1417,8043600154838469697559),(1418,8043708259925788049435),(1419,9298240006267967332527),(1420,123708951306375),(1421,837756402579759239),(1422,8965964399368870273158),(1423,4422075381114015667669158718980128),(1424,1139544312226742453),(1425,576493741612023834),(1426,846820506821127387566534443087),(1427,76171182131347190535807123),(1428,139103322202320),(1429,16443211957),(1430,15385021456670903459869),(1431,139104060145845),(1432,12617973809),(1433,842269349062525062),(1434,7969844721339317035158),(1435,12765561280206010277917),(1436,1062978718568669323),(1437,11745411217),(1438,114852675792881974466011165),(1439,123709823328401),(1440,132505044336785),(1441,1842004685268148230),(1442,123709890822301),(1443,102816485294234),(1444,819734302320672799),(1445,1139540463198052540),(1446,8855473083357954695207),(1447,927841588460568607),(1448,132502896590993),(1449,120407194804371),(1450,981904030141407378),(1451,1035927981598785670),(1452,109413152407687),(1453,120960977551507),(1454,132502896558225),(1455,134155183915132),(1456,73753109108664451860971698),(1457,1053962173465280650),(1458,133603213615274),(1459,8670987648019868237962),(1460,123709823770769),(1461,10671595673),(1462,11812544665),(1463,11342651537),(1464,12617949337),(1465,12147990681),(1466,15101190289),(1467,12349513885),(1468,12684951709),(1469,109413622153383),(1471,896316391606640786),(1472,130305752514731),(1473,12685107368),(1474,103366643761299),(1475,66498447057536491931697290),(1476,94909975052723711884099631),(1477,16443400372),(1478,711654512695975969),(1479,1139531116342476954),(1480,1630433364417462314),(1481,1103514961828012178),(1482,8265082710607321956496),(1483,10551803352778528759833),(1484,98416425255046),(1485,70730646787499311108415622),(1486,50179614501320403205255507223513284614),(1487,4442229027421021012352150330933270),(1488,16174669994),(1489,547197003452079583178667540502),(1490,14429708435),(1491,12617916585),(1492,626470203729609540447969329324),(1493,1666447868322136114),(1494,139100301795480),(1495,129204025663563),(1496,4722645732437975711782),(1497,11437499272096421175334),(1499,76171182131347188388020378),(1500,963870386017198219),(1501,1008905832937685025),(1502,8486511180284925698087),(1503,123709555335325),(1504,87421443301514),(1506,37783101309046415067316241),(1507,8043618173089700003978),(1508,9298212975317508284491),(1509,1058470171944280203),(1510,14832836815),(1512,96768768532615),(1513,134706483339388),(1514,113260302041135),(1515,927828394321231919),(1517,1085496718249033901),(1518,7600896314770914394139),(1519,8855274911783164182555),(1520,1139544311152943261),(1521,93465401024551),(1522,113261375897744),(1523,12081045679),(1524,1139531116342124698),(1525,103915661418669),(1526,123708950913169),(1527,12416573609),(1528,8080646800015084404883),(1529,1085496717980590253),(1530,87421443260554),(1531,102816753819818),(1532,101716571013289),(1533,127001311273043),(1534,995415378779332754),(1535,127005338452103),(1536,8264857502583775559738),(1537,13208386729564038815782),(1538,927843787483856943),(1539,8264979100320718872634),(1540,4612194984015730008106),(1541,1139543212648366256),(1542,1035929631335964806),(1543,224308023312483),(1544,76473450479738993235148974),(1546,833265998702698648),(1547,129207314800794),(1548,118208171491466),(1549,9298172442927037055132),(1550,12215238719),(1551,76472860057790459352842273),(1552,8892344074404871397580),(1553,8634112154473641828406),(1554,6494028618853308776584),(1555,139100771778736),(1556,1085491220020134100),(1557,1139544862318485692),(1558,12765628834750780792858),(1559,132505379922118),(1560,1058470170803527855),(1561,1058448728514551943),(1562,9003105611336935686322),(1563,139100301942937),(1564,131957033541800),(1565,13355929156955920621615),(1566,139099765014681),(1567,1228830),(1568,1080981022584717456),(1569,123159664853081),(1570,16979976345),(1571,8633913992795529773191),(1573,109412029908202684592807978),(1574,132506252288153),(1575,132503232192680),(1576,16174710961),(1577,8892344068356953063471),(1578,1085487920612253835),(1579,1053962173465305226),(1580,123709756252314),(1581,38689205305889983759122461),(1582,1013430877001801935),(1583,123709488234700),(1584,900812294585450633),(1585,68009899714159784504950952),(1586,7969822201690302128264),(1588,54),(1589,106394327491054646451732512),(1590,11677589521),(1591,8043618172539943247899),(1592,8633913992795529773194),(1593,108202698242195238399959087),(1594,11812593703),(1595,70730646931632093517660294),(1596,70730646913613844503167147),(1597,4722884429816101527578),(1598,13825851536),(1599,8855450582408893153424),(1600,8707921672960638042284),(1601,12618009843414642122777),(1602,990912328974688403),(1603,129207314800841),(1604,9298240006267967209642),(1606,1058472370632253579),(1607,1035945026109628550),(1608,132506923262127),(1609,132503701938349),(1610,132502896582791),(1611,8633778867209890963487),(1612,101166882291869),(1613,12349317265),(1615,1013431426757615773),(1616,1062978719843836079),(1618,4178627032052596250209971570204698),(1619,65893947393870761792094364),(1620,103372086783084846975746136),(1621,708167595791297905581151739926),(1622,114363102224523),(1624,123709555024025),(1625,11437499272096421175318),(1626,1139513522210095258),(1627,100065759191064),(1628,11812544679),(1629,4178636939805184104210838994542614),(1630,927828389891792913),(1631,8486430115490425069607),(1632,4722848401019082498074),(1633,1035945575932575883),(1634,132506654998697),(1635,1139543212648005808),(1636,126447528566823),(1637,126456051392551),(1638,10604380207),(1639,1085495067438088337),(1640,8043618185727237677083),(1641,11437373169657520111647),(1642,8486340029207381065789),(1643,129205167055017),(1644,101716906614956),(1645,8634112156672665083962),(1646,12550799513),(1647,11437814574651831443511),(1648,8634112112688173015079),(1650,12617900177),(1651,1103501220080320664),(1652,12617883793),(1653,8892389116998886039767),(1654,1058469622188810455),(1655,1053944578527281198),(1656,113260033605679),(1657,8302021240799134081227),(1658,1035930730847658123),(1659,1751932692720738310),(1660,1085496717913841871),(1661,1067482318263410859),(1662,1085497267669303441),(1663,123709555335313),(1664,139102986379445),(1665,123709554925713),(1666,123705595469969),(1667,8634058125025498710151),(1668,70730646931628243549544618),(1669,16174776495),(1670,8966171585845470650513),(1671,11745337497),(1672,544755279439176704206725947536),(1673,1013430326574809241),(1674,851277098341736487),(1675,1751930493697449994),(1676,126455582433414),(1677,132503299317935),(1678,1085495067773886640),(1679,132506252345520),(1680,1013430876934668495),(1682,28110587807869520008265734),(1683,968390482077540556),(1684,1139531664621740208),(1685,11812593833),(1686,8302030249097900458191),(1687,1085491219214753968),(1688,16980091048),(1689,132505043869801),(1690,132506722099345),(1691,93693780387187691532574747),(1692,19261292606),(1693,108211921663782136047779847),(1694,15532874616492813377574),(1695,16979828793),(1696,222654258995218),(1697,91277847448039477437923375),(1698,132506252443793),(1699,15101198425),(1700,15637807276),(1701,1058470171944542347),(1702,14020088509750865256508),(1703,133603280773274),(1704,10551947467966604615705),(1705,123709018407069),(1706,1134993977180651567),(1707,8670987648569691291822),(1708,963870386486968454),(1709,11812519982),(1710,8634058125027982229639),(1711,1053955569616281631),(1712,108202661326189092844003375),(1713,1080950781652107311),(1715,138548934877277),(1716,9297996782747675492504),(1717,131947905556497),(1719,9664061471),(1720,123708548259985),(1721,4722848400468722704410),(1722,101716705247385),(1723,1080977170870698031),(1724,38689869393186286123597850),(1725,927843788423381039),(1726,9335137998014946844841),(1727,12765664862997775466522),(1728,9664323615),(1729,134702188298408),(1730,601709891565230457882338902151),(1731,995412625906122888),(1732,8634058125024424968327),(1733,8855491110951476633678),(1734,111829881506892948957519927),(1735,9298244509318241558704),(1736,16175136941),(1737,108203104088588605979025455),(1738,1932092624492707862),(1739,128650578813027),(1740,11437733490063571353655),(1741,1035907085978165295),(1742,139100905898152),(1743,139104395698353),(1744,70730646913613845308473515),(1745,1139544862251368629),(1746,8929070911222122463402),(1747,6862837367096501084191),(1748,11409866798),(1749,16980025497),(1750,1080963428250927248),(1751,1134993977180651599),(1752,1139543762806776013),(1753,139103322177693),(1754,12550774929),(1755,9335106458522226229425),(1756,13825605663),(1757,93695994050526330417889302),(1758,139103322177681),(1759,76473450488742895968469198),(1760,711654513232846881),(1761,1139543212648358057),(1762,119859249930267),(1763,16979959953),(1764,9298086840441269624910),(1765,9298239962829606887517),(1766,458088895894725018737554448439),(1767,12765664863547799822362),(1768,711652313672720417),(1769,9298240005716868702286),(1770,103367400792108542871592982),(1771,76473450479738993033724076),(1772,76473487400253688972263598),(1773,38688836240390374667051034),(1774,1085497266461343889),(1775,6530710414176190857278),(1776,132506789044400),(1777,102815746990234),(1778,132506251927705),(1780,4722848421910810181674),(1781,1089987120515678387),(1783,1139534415615172753),(1784,139103321661585),(1785,1085491219953017036),(1786,12617949363),(1787,1085497817961980074),(1788,1053969871657287846),(1789,132503701790865),(1790,120409074057373),(1791,132506252435609),(1792,7018293144695921571928420030791706),(1793,1058472919918043271),(1794,4612122911575868964893),(1795,38689426653311919024750614),(1797,6494028626000872611978),(1798,76473487395749536770498732),(1799,856720400505552597449374777372),(1800,102815881298073),(1801,8855419042361449373723),(1802,146093549247474162482049966090),(1804,10603716663),(1805,8634062628076712738963),(1806,38688983868390008162607123),(1807,1139543212648169641),(1808,12617932971),(1809,8486511167094544711713),(1810,91819892424842),(1811,245783),(1812,12766061198457352970266),(1813,76473561187229983072297136),(1814,1010262439420710375717817466898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574050,get4 s2574050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70e3048d3d0cd9 0x2db44d6830d031d 0x238c47842758a26 0xa2614780910582) (w 0x1fba13ac32104ea 0x35a2169cb830baa 0x1d9c32387db1bfe 0x2443e08d4905fe)) (q (w 0x22fc16987af099a 0xb4e3fa82751b1e 0x22fc16983e31a5d 0x63c40280a285a7) (w 0x1754169858b135a 0x22fc13a872d0fde 0xfd4345818e8147 0x28e45f80a3135a))) (q (q (w 0x28c1908b6d0511 0x94410b40a3863e 0x1abc3e040a38146 0x28e45f80a304eb) (w 0x139465e4289867e 0x52c46a82510e3e 0x1d24144867b13ae 0x22f426484b3098a)) (q (w 0x314c27d42d38146 0x52c4fa84e4861b 0x2bac10a867b0692 0xa2427d83e9061a) (w 0x180a144c0a305a6 0x63c19682fd0ba2 0x63a169c57f0afa 0x18142d0895f0422)))) (q (q (q (w 0xc344c982d2861b 0x140c3fe430d998a 0xbf41288d288883 0xfa27acccd0146) (w 0x63c0e581cd141e 0x37741f3857f09ea 0x28c66682511a6a 0xcbc15244f58f82)) (q (w 0x6641dd83bd06da 0x331429785630fde 0x1fd426685a30b42 0x93c3e080910f3a) (w 0x300c48c82c8854b 0x694004451b84c2 0xcbc20989131bf2 0x242c4f8887f0fb6))) (q (q (w 0x23ac3ed41a58a26 0x112426e85a906da 0x1b5c352854b0a9a 0xb84164866f0ce2) (w 0x9840d282af0636 0x52c62180bf0f5e 0x158c3fe85e11216 0x144c29d8b110bb6)) (q (w 0x1d2c048879d0fea 0x2e420d2c24f16da 0x14bc337859f0dae 0xc6c170851b0592) (w 0x162c28182611b9a 0x2cb43504413849e 0xc0c22487db0ece 0x180c1fe8411017e))))) (q (q (q (q (w 0x172c61a87cd1886 0x1fd420987fd0bba 0x1f9c3a580910f3a 0x14ee17887108827) (w 0x1fbc66584130f5e 0xf641ef832d034a 0x6241278b6d054a 0x1fc266821d0122)) (q (w 0x13d405182890f82 0x63c5e987fc834b 0x17042b1857f0daa 0x1e742f48b5f0c0a) (w 0x1fd43f78d310122 0x6946988a930f5e 0xa96051821d00fe 0xc3430283df05a5))) (q (q (w 0x1f040518d31054a 0x231442641a5834a 0x23146ce42a5863a 0x170429042a5854a) (w 0xabc18d82310dda 0x1fbc0cc8503053a 0x1fd42c584cd0bc2 0x244051879d1a62)) (q (w 0xb4e2d385e6853b 0x1d9a186c091053a 0x310c45b89f11a7e 0x1e743a587cd017e) (w 0x6b429643d98122 0xcb446e8539067a 0x1f6c25b819f1256 0x144414e830d07b2)))) (q (q (q (w 0x1f0410e80910b4e 0xa2415281a50932 0x2a1c150419f8146 0x1a9c32c8665105a) (w 0x17345b083fd0892 0x233c0cc80bf031e 0x17743f787cd1886 0x1fc26686090bb6)) (q (w 0x1d2c69880910f3a 0x6b614480a3054a 0x67c3d788a50e21 0x24415281ad0ffa) (w 0x28c698807f043a 0x223c4958992833f 0x2b9c38841ad896e 0xa962ee814a853b))) (q (q (w 0x2d840e5842f1a39 0x2442ec85f70636 0x10bc5b0430d849e 0xc342d0892b0876) (w 0x93c04885dd0bb6 0xb8428d87ae861b 0x1fbc2688c270332 0x1684550852f0396)) (q (w 0x2443ce89eb1622 0xd043ed433d849e 0x17840d687cd1886 0x1ebc4b9874b0fde) (w 0xc6c38882af057e 0x1fd419e85630bb2 0x93c0c480910f3a 0x6940cf830d0ffa)))))) (q (q (q (q (q (w 0x1fc05182890f82 0x85a0cfc21d099a 0x10443ed41a587da 0x172c36985bf12e2) (w 0x14f46398a210d8a 0x2443ce85a30a5e 0x1f6a0d6c513049e 0xff4208869106e2)) (q (w 0x172c5b785bf1886 0x6b41e081a507ee 0x1fc2ee87cd0666 0x158c3fa819f075e) (w 0x144c28680a314b2 0x28c51182f10f5e 0x6942ed87ee834b 0x6b6197852c834b))) (q (q (w 0xc840e489bb1849 0x1bc03087810e5a 0x19bc36b89710fb6 0xc0c3d782610592) (w 0x2443ce82e105e2 0x1ff418f824f0312 0x93c52c8563034a 0x28c3fa819f099a)) (q (w 0x85e128872c834b 0x28c0d28d310b79 0x313c18f41a5833e 0x122467842899642) (w 0x173457985dd186a 0x15fc03f8251031e 0x28c0cf83af0512 0x8542724289863e)))) (q (q (q (w 0x19e46668a1716e2 0x87403f8711031e 0x69418f82510afe 0x1744569430d8146) (w 0x12cc4e784f7133a 0xc7c33c818f061a 0xebc051857f0afa 0x67e14481a5033e)) (q (w 0x2d2c3008b2f0bad 0x67c14480a3034a 0x16920cfc0a31a62 0x13042ec886f1372) (w 0x28c0cf824f034a 0x2db456684e48513 0x67c0d2894f049e 0x28c144830305e2))) (q (q (w 0x28e05181a50692 0xc7a0d2c60b0ff9 0x28e0cf824f0146 0x40408482530fb5) (w 0x2cac0c7419f9182 0x334c71382a084a7 0x20b41188321055e 0x19bc33686570c4a)) (q (w 0x1334304819f059a 0x17743e682a50f5e 0x6644608aeb0ece 0x28c63485db0fde) (w 0xc365d3831e8513 0xa263fe828905c2 0x1f0219ec5cd1b45 0x22d4616834190da))))) (q (q (q (q (w 0x1fbc3ed882d0ca6 0x26dc11884990966 0x67c18f88730bb6 0x1fd463484cd0122) (w 0xcf40c783010f5e 0xf6605188c1054a 0x23041ec8aeb0ecd 0xa2614487fd0146)) (q (w 0x1cb40378b750f81 0xf6605188c100ba 0x14b4030834116fd 0x1fbc12681c70e5a) (w 0xabc0c881990642 0x19b43128cb30546 0x5b408080b9059e 0x244304883902d6))) (q (q (w 0x9842d38511099a 0x1fc0c4853b0f5e 0x23046348289043a 0x1fe1ec87810146) (w 0xc7412982930575 0x169c18f8b031182 0x28c03f8d310512 0x71e41c8bc680ff)) (q (w 0x1fe051807f09b5 0x944396806104e9 0xc7a051c4db135a 0x2a7c383427585fa) (w 0x2d2c259886f1372 0x1fc2b982971642 0x3652144c0a305fa 0xa842df866307fa)))) (q (q (q (w 0x182418e82af050e 0xf143e042bb8f9a 0xaec28085510776 0x173459085db0fde) (w 0x2fc3d788b70ffa 0x317c23087cd0296 0x1f6c63187670e6e 0x12cc26084c910de)) (q (w 0x1fc0c68499098a 0x36b4634874b05fa 0x28c13a821d0512 0x180c4ce8ce68577) (w 0xaec27c89d9138a 0x8741448dad05fa 0x33f2051c0a304ea 0xfd468f427584a2))) (q (q (w 0x347a15dc2510513 0x2a2a1a0c5950b2e 0x26b42cc84fd06b6 0x29da1adc52d0bc2) (w 0xd6c2a88a191546 0x6643f7807f0322 0xd061a080a318d2 0x17844d6859b1515)) (q (w 0x31a40cc87ef0a72 0xd6c449859c86b7 0xd06051834104ea 0x22da1adc5e10295) (w 0x2ea405f87671a8e 0x1f343ed84990992 0x17844e786030ffa 0x63410e82530bb6))))))) (q (q (q (q (q (q (w 0xd6c3d7874b1a62 0x28c63481990fde 0x26da051c34109b6 0xd0604880a31a62) (w 0x16821e2c3e301c1 0x92c2bb82751126 0x28c1a084db031e 0xf1468f40a380fe)) (q (w 0x28c12782890e5a 0xc34051428989b6 0x158c4e385c4861b 0x126410389c509f2) (w 0x188c02381d10092 0x65c14f82b10d86 0x22bc31b862511d2 0x19bc338866d017e))) (q (q (w 0x1ff44b787cd04c2 0x1cb42ed819f0bc2 0x15143048231049a 0x1ebc28985e90362) (w 0xb84634874b06b6 0x370c18683030ece 0x12603f80a30512 0xc840cf82af0ca1)) (q (w 0x1f343fe80bf18d2 0xd6c3d785e10bb6 0x1d9c1708c690e96 0x370c024830d0606) (w 0x12603f80a30512 0xb340eb81d11c29 0x22bc5cb863b0cd6 0x1cb2103cc690332)))) (q (q (q (w 0xc8412689b300b2 0x75c63481b1055e 0x190c69d405983a2 0x1fc2a289b30c3a) (w 0x31a413082570332 0x198436481d103ae 0x6c430480590542 0x20b202ccc690332)) (q (w 0x70c32b82af11ae 0x1e0402c82cd0cde 0x6640d888af040e 0xb8463480490fde) (w 0x26dc17887af033e 0x62c5d687670122 0x30fa02cc2890146 0x31a402c80b90176))) (q (q (w 0x2b7c1788dd880b3 0x67e1278d7d198e 0x1240cf80590e95 0x1fc10e80a30512) (w 0x37c44368a768093 0x38202cc04909b6 0x12413a872d0ab6 0x2a3470840a380b2)) (q (w 0x1ac45fd848081c3 0x142c3fe896f0ce2 0x2dcc4d682e104d2 0x1ebc634821d16e2) (w 0x37fc3ed8b1101c2 0x28c24c807f00b2 0x164588818f0092 0x92c1e285a08147))))) (q (q (q (q (w 0x16413a872d0146 0x32c42cc80d28147 0x2db2069c9f50e92 0x15dc06940e1849e) (w 0x12403f80a30aea 0x5406e40a380b2 0x63c15e80f901fe 0x27d41968275087a)) (q (w 0x313407080d312fe 0x31342a088311b22 0x16407080a300fe 0x2e8c4a540498092) (w 0x4440648609080a 0x212a02ccb0d0c76 0x211c196839f0a3e 0x15cc3028c2b0876))) (q (q (w 0x1fc4608dc31a62 0x1aa2051c049117e 0x2c8405185390ba6 0x30ac125843b031e) (w 0x370c6988605198e 0x230403f88bf0ae6 0x120c3ed40a38092 0x229c45a81010916)) (q (w 0x20b46c18c810ca6 0x1264118824b049e 0x8743028cc71856 0x1fbc2b980910f3a) (w 0xdb44a181cf0146 0x12445f88c11096 0xbc460840d380fe 0x230403f821d01a6)))) (q (q (q (w 0x120a069c049117e 0x1f6c08482cd146a 0xa943d78499120e 0x18ac12782e10a1e) (w 0x146436586b10d9a 0x15cc69889eb0a5e 0x1e740cc88c100fe 0x1fbc06985010122)) (q (w 0x22fc18187670146 0x24ac53b40dd8092 0x3744a685cb07da 0x1fc45f8d311c3e) (w 0x34c28780491182 0x2c8462840dd8146 0x34c28780dd198e 0x230445f85730146))) (q (q (w 0x1e2a024c07f0092 0x1fe46080491a16 0x28e1498acb1641 0x34e02487870f15) (w 0x8fc0c786e50639 0x1e2c18f82450472 0x8fc12940dd8092 0x1243c5831f0472)) (q (w 0x1f340e78aee833f 0x1661308059059e 0x1643fe80a3045d 0xff41b681910cd6) (w 0x139c34e83130c76 0x126463480bb1266 0x36ac3a5817d01ba 0x1d9c08482430e5a)))))) (q (q (q (q (q (w 0x34c3d786030992 0x1fc0cf89cf0fb6 0x63c18e8287055e 0x1e2c18f8239047e) (w 0x26940e340598092 0x180c26480590f02 0x36ac06e819f139e 0x1fc11c823f031e)) (q (w 0x1243c5831f01a6 0xc844518d3080b3 0x1fe024878b00b2 0x1e2a051c5b50ff9) (w 0xbf418080490c7e 0x34aa02cc07f00b2 0x914695407f847e 0x164024878b09b6))) (q (q (w 0xc7c6f08d8e81a7 0x26b406c818e81bb 0x16426d819f848a 0x12606980490f16) (w 0x362202cc2391121 0x35640b6812b1866 0x27a43558aad02d6 0x16418e818f050e)) (q (w 0x24411f82390486 0x38640248d3880b3 0x37a2069c0910f3a 0x7bc3fa85dd0882) (w 0xdb414d87ef039e 0x70e0248345077e 0x2594115855317cd 0x19cc09d41c38386)))) (q (q (q (w 0xd140028003127e 0x170430387fe840f 0x15242d785630bd6 0x1c3438788e90dae) (w 0x140c63d804905c2 0x17743ce87fd04c2 0x1fbc3fa8631034e 0xefc1b681010536)) (q (w 0x81c02487af068a 0x2445ab41a78386 0x1cb20e1c513000a 0x5cc3a587e717da) (w 0x81e3b3817102ea 0x1f34125cddb0f39 0x70c3f785e10bc6 0x49c08f8781040e))) (q (q (w 0x49e024829b0202 0x81c3ce80d30d01 0x1e0409081a90f9a 0x2ffc45480090bc2) (w 0x24412540d38202 0x6a6024829b0202 0x143c40d8c310fe9 0x177c0c8832f0ffa)) (q (w 0x10c67a822f077e 0x70e02487ef0536 0x240d381a90f99 0x1832069c0d30386) (w 0x258c0c741a78092 0x2d1c4b0818e8353 0x49e4b28127170a 0x70e5a381a905b9))))) (q (q (q (q (w 0x81c069424b92ca 0x2594108818f05e6 0x34a108c1270456 0x90c39640d3824e) (w 0x3d43a5817704a7 0x2b0c004801b002e 0xa1c14580d3040e 0x8bc1158965031e)) (q (w 0x49c125821105b2 0x25dc117401791be 0x92c00b87811152 0x34e08683b0802f) (w 0x49e1c284b90921 0x28b413082210bf9 0x32fa108c0490622 0x1ff2030ca8900c2))) (q (q (w 0x173c3fe426d84da 0xa1e2df87fc84eb 0x1ff2144c5a70bad 0x169c288428b907a) (w 0xa962dd87fc853f 0x107a13bc5a704ed 0x12427942cf8b4e 0xc3602484ee85e7)) (q (w 0x1ff2188c4110ff9 0x1242c943138832 0xec602485908683 0x13c21e2c0490be9) (w 0x12427643d98092 0xfde02485f287bf 0x25ea208c5b70ff9 0x169c28744138b4e)))) (q (q (q (w 0x107e02489da8833 0x1ff221dc0491069 0x12435f44419496 0x122649487fc8903) (w 0x12ba248c5a712d9 0x12438644af8092 0x1336024870a8973 0x1c3a268c0491065)) (q (w 0x12423f44db8092 0x139e0248a1c88ff 0x282a276ca430ff9 0x1242d544ef8092) (w 0x13ce02486f289e3 0x2b1a27ac5a71589 0x12440a450b8b4e 0x14462d38abe8a1f))) (q (q (w 0x225a28dc5a70c81 0x24b43fe451f8b4e 0x14e6024881a8a43 0x2192138c2710ff9) (w 0x169c44d453d8092 0x154e2d386ea8a97 0x1bba2a3c0490a8d 0x12462d45758092)) (q (w 0x15f60248bb08aef 0x2c8a2bfc0490bdd 0x12426b45918092 0x164e0248c6a89af) (w 0x15ea2cac04918f5 0x169c573457b8b4e 0xf2e02483ca8b2f 0x32ea2cdc0491679)))))))) (q (q (q (q (q (q (q (w 0x12456b459d8092 0xe062d383808b3f 0xeaa2d2c0490f11 0x169c4fe43ab8b4e) (w 0x16ae2d386848b53 0x1ff22dacb1d0ff9 0x169c55e45b795fa 0x16f602489dc8b77)) (q (w 0x36c2271c04909c5 0x1246bc45bf8b4e 0x10762d3841c8b8b 0x239a2e5c5a71b49) (w 0x169c5c945cd8b4e 0x174e68687fc8b9f 0xbda2eac0491459 0x12470342f78b4e))) (q (q (w 0x17660248de88baf 0xe422edc5a70efd 0x12433e43918092 0x177e0248b9e8bbb) (w 0x16a2c1c5a70b05 0x1243e7405b8092 0x10de2d384368bcf 0x16c218bc049062d)) (q (w 0x16e43fe45b18092 0x14d62d385348b73 0x111a13cc5a704f1 0x12465244478b4e) (w 0x17be02488128bd7 0x1ff22f9caf30ff9 0x353c3fe45f597c2 0x17e60248d728bef)))) (q (q (q (w 0x263a2fec049163d 0x132c3fe46078092 0x182654b87fc8997 0x3302305cb650ff9) (w 0x169c654460d8092 0x18c62d38dea8c47 0x1ff231bc7730ff9 0x169c3e3463b9b0a)) (q (w 0x124500463f8092 0x190e0248e1c8c83 0x1b62101c0490405 0x12436d46478092) (w 0x194e02486de8ca3 0x68a330c5a71c19 0x2c843fe40498092 0xa762d3829c8347))) (q (q (w 0xb3a19ec33d0ff9 0x2f43f345a798fe 0x37612280dc817b 0xb72331c18911e1) (w 0xb32138c2711666 0x42425182e70a8e 0xc0f88b5685bb 0x151e2ca825c83e3)) (q (w 0x19b626d85031141 0x19be14d87b90f76 0x19c611682af1b31 0x19e63d585390f51) (w 0x1eac3d48d930f19 0x1a16339885e8cfb 0x3d601782bd01e9 0x972345c2610bf1))))) (q (q (q (q (w 0x1712348c45f0a3e 0x272427a41098212 0xcb41d480b489eb 0xea635184b8816b) (w 0x371c57f469d89ba 0x1aa65e0816c8d43 0x71a35fc6b907bd 0x10f44cc46c38006)) (q (w 0x21d418c46c58656 0x63c6288b6c8d97 0x3162366cb731186 0x317427c46d5823a) (w 0x131c1ee8c5e8db3 0x27d21eec6d9168a 0x2bac4db86050af2 0x131e264830309f2))) (q (q (w 0x13ba2bccd430fdd 0x2f43b346d98192 0x2b543e840bd8a7a 0x3e45018d868db7) (w 0x1264303443d887a 0x181e26d853d0c4e 0x52a313c245198d 0x367c61546df91fe)) (q (w 0x1f9a375cc0b0dcb 0x3fa376c76702ea 0x1e2a377c8750046 0xc0c08889950422) (w 0x132425f87d10f4e 0x22dc39f46f382b6 0x11843b381710e72 0x31a427482b70e6e)))) (q (q (q (w 0x56c0a587cd0e8e 0x1d1c259849910de 0x299462f470782b6 0x1d1c26084c50e0e) (w 0x2ef2383c15b056e 0xabc33282a10bc2 0x2ec0bc831d034e 0xc0c4ca878b18d2)) (q (w 0x1c1c26480910ed2 0x16f2385c74b02b6 0x1cfc39c84050222 0x52c1d686f302f2) (w 0x31a43b4870b0f9a 0x56c38384bf0122 0x29b421d46f38932 0x24465b873f0b8a))) (q (q (w 0x31a4157873904c2 0xbe639982f9141e 0x10ec34e82610f49 0x339444387a68e0f) (w 0x1c2e04882ab183a 0x1c1c65984670f4d 0x1c2c0d386651a7e 0xc0c0a58c69017e)) (q (w 0x132425f87cd05f2 0x1a1217cc4990de6 0x24bc60c4685925e 0x1bcc3c08a6105f2) (w 0x2ee401d816685f3 0xda44ce821300fa 0xbe44378dbd14ca 0x1f626284c10122)))))) (q (q (q (q (q (w 0x1d9a0b3c17d0e59 0x1d2c03e816705f2 0x1dda03ec6f30f02 0xabc21d41679b82) (w 0x1c1e17e831d06d3 0xfb426c470b98d2 0x1c2c0c7802b07c2 0x2fc3aa82ab04c2)) (q (w 0x31a43e6814b0eb2 0x218c194832702fe 0x371c24c80f71376 0x1bcc17c807d02ce) (w 0x1ec0e4832081ef 0x1c2c0c7824d09b3 0x2e43aa82ab04c2 0x5ac0b6812b0076))) (q (q (w 0x31a43398ba50012 0x287a386c17f1b8e 0x19940c78cb3049a 0xaac13086a70e16) (w 0x1d6405f875509ba 0x1d6c38687cd0296 0x31a40bf80f7111e 0xbe403e81671b8e)) (q (w 0xda419040f78de6 0x1c1c0c74369849a 0x1e9c155826106d2 0x31a43e6814b017e) (w 0xda603e80f71b8e 0x1a9e63482110e69 0x10460080b913a6 0x24ec0b5816d0202)))) (q (q (q (w 0x59c07b83690ce6 0x1d2c37982f900fa 0x1d040be875c81ef 0x3dc1b4c73d0e46) (w 0x1f4203ec2f900fa 0x1e9c15588db0212 0x1f424c87cd0296 0x3de03e88530eba)) (q (w 0x200c4cf85951809 0x53c0b5878b0202 0xbf40c788f9038a 0xc84170830105e2) (w 0x22c4634807d063a 0x1d540c0871c8557 0x1d840c0872685f3 0x40417c82610bf2))) (q (q (w 0x15ec17b878b02d6 0xafc15e818f111a 0x24463480f70556 0xc7a07bc07d1162) (w 0x2314180857b1606 0x63c016807c8557 0x13046d582890556 0x1f2016c07d01ee)) (q (w 0x1f42016c02d1bde 0x84203ec75b02ea 0xaa207bc16102be 0x98429b42898536) (w 0xbde1e085e68557 0x5440a98305005d 0x79c0c780af18ca 0x21743f3402f807a))))) (q (q (q (q (w 0x8ee11d84d082a7 0x9140f7830b1bf1 0x2ffc1a381ab047e 0x22544cb89cb11ba) (w 0x1b4462183de85f3 0x73c02c82a9130a 0x12bc5ff883b0d72 0x36c12282431152)) (q (w 0x5ac097811b0122 0x16461988a880b3 0x52c17c816b02da 0x8b40d584de80b3) (w 0x128c6e7405980b2 0xaa62b2866c81b7 0xaaa0f1c1ff03c5 0xc7a155c2af05c2))) (q (q (w 0x1d2415b42f985de 0xc2e1d48448860b 0x1e9c4f781110d59 0xa6c11d43a98fa2) (w 0x1f3419783fd0983 0x13fa26fc4590172 0x208c689453787ca 0x264075801d01ca)) (q (w 0x63413b457b8122 0x1ab6288890103ee 0x215c379c29b09a1 0xc02e8cee8e0f) (w 0x55c106804e8e17 0x52c6b38de305de 0x1cb43f383d90e16 0x6c38380030f02)))) (q (q (q (w 0xf04411857b127e 0xefc243848d123e 0x24404c80eb003a 0x1fe46ef87fe82af) (w 0x5ec3f0420d8642 0x283c106877b0e4e 0x2e1c05880f11256 0x39414d81571162)) (q (w 0xf04411857b0006 0xefc243848d123e 0x264075801d127e 0x237c35640b18122) (w 0x32cc3d780030dde 0x19943ce80ff055e 0x10b42198311034e 0x2e414d80b107c2))) (q (q (w 0x247c49f801501ca 0x3ac00e83bf091a 0x22c2058c0910132 0x2ff42ad4157970e) (w 0x24407280b10132 0xca404880eb14aa 0x264058841b0656 0x1ae442e83d8841b)) (q (w 0x9145e843298c72 0xc5419483a8890f 0xcac1fe813b02ae 0x106c218894d0866) (w 0x262c1df836d0f16 0x21d209dcb5517fa 0xf0409d80ff151a 0x39405c8487123e))))))) (q (q (q (q (q (q (w 0x2d5421980150006 0x74058841b041a 0x4ee048809901d6 0x2bda0abc01d1ab9) (w 0x1ddc3ba87830536 0x262c0ab894d0276 0x3ac00e83fd041a 0xcac5fe8b550122)) (q (w 0x264058841b0862 0x10cc57c86ee8277 0x106c195838f0862 0x4ec00e83bf0006) (w 0x3ac0588b5501ca 0x1ffa072c0910132 0x3943f387db13be 0xff414d83bf06da))) (q (q (w 0x2d545fe8537003a 0x26407580b10276 0x5ec39040b18122 0x2c622d80b081cb) (w 0x1c7439386510e5d 0x103c43d88ca8277 0x13f4217887a82af 0x1b8443d420d8ab6)) (q (w 0x13ec4d08b548653 0x264073884f09fa 0x39c22c83bc81cf 0x39e0488329123e) (w 0xca6195837d0835 0x2e414d8c430615 0x39e3e680e707fa 0x39a185c48d02d5)))) (q (q (q (w 0xe1c00440e788b6 0x2c407380d10132 0xca4584838e86fb 0x26405880e701aa) (w 0x266058830b06fa 0x26604c84df077d 0x3262058ca6312ad 0x90c116807b037e)) (q (w 0xf60f38875007a 0x21d401e88f9005d 0x17845ab804103ce 0xbe1ee80030122) (w 0xf6229846d1041 0x1144038127005d 0x24401e85e116ae 0x125a017c0990006))) (q (q (w 0x1e9a01ec3850246 0x66415182611b4e 0x18a440483150f3a 0x39e25c862509a2) (w 0x1db43b781991b75 0x12e431280e70ef2 0xc43c80ea81cf 0x2dbc05841278122)) (q (w 0x378c12e80e703cf 0x10c01e83dd0172 0x38c017878b008a 0x2642f081270536) (w 0xbe048800301d6 0x3aa01ec8f917c9 0x10e048800308aa 0x38c07981c50641))))) (q (q (q (q (w 0x972022c0910006 0x2de418e40e7859e 0xc07180f3008a 0x12c43a40458122) (w 0xc071804501fe 0x1282022c0430122 0xc644e1818f103e 0x11405780f1005e)) (q (w 0x12e048800301c6 0xc071802f0079 0x25f40258b790122 0x3bc0258b79029a) (w 0x24400180e3008a 0x7141138be4807b 0x21d407f8029037e 0x10417f8b79028a))) (q (q (w 0x207c2508318808b 0x8e437e404b857e 0xbc0228be50456 0x38c021803d0082) (w 0x12c05880910006 0xbc021803d008a 0xbe048800301c6 0x15f201ec29b08fd)) (q (w 0x542021c29b00c2 0x2d145644045815e 0x1832025c32b064e 0x2c617080af8202) (w 0x26b41908bef031d 0x7e2075c8c301c7 0x1fba077c22b01b2 0xbc406e40f18bc2)))) (q (q (q (w 0x103206ec245063e 0x8ec211808b14d6 0xd403583330bae 0x2dcc487408b89de) (w 0x2a44576855881ff 0xfb42d041278706 0x145c47285b2828b 0x6fe25a84fe829b)) (q (w 0x4d20e2c38312b9 0x9da09ac49516b6 0x335c0e1422792b2 0x349422441c383de) (w 0xd0c24087cc8477 0x27644ce42cf865e 0x26b460a83208617 0x100a18ac2450122))) (q (q (w 0x16ac27c43298382 0x3f607e82968687 0x69a14bc5550921 0xa6c25741a78536) (w 0xbce23382f286fb 0x2aba1c3c29b0a1d 0x231c39440fd81fa 0x11a40ba81730fc6)) (q (w 0x10ea1d4c7630efa 0x66c30f43ed8536 0x32452082a30506 0x12d42ad44038536) (w 0x106e28187f2881b 0x8a611487650631 0x2d12211ca110f15 0xa6c20f443188ee)))))) (q (q (q (q (q (w 0x10ce14d85c4883f 0x156a21dc8d9050d 0x13ea218cbbf0862 0x1b62229cc5f098a) (w 0xa6c27744558536 0x19402983d488b3 0x12743258d170d2e 0xa6c11140538936)) (q (w 0x59614d81648447 0xa8a150c29b0541 0xa6c35e42a38536 0x11a614d84b887ab) (w 0x136a236c29b0999 0xa6c29c447f8536 0x123614d853c890f 0x2f1224dc29b1739))) (q (q (w 0xa6c2be449d8536 0x12be14d859e8943 0x138a25cc29b0b79 0xa6c65544c58536) (w 0x134614d85d6899b 0x176226dc29b0be1 0xa6c70244df8536 0x13be14d85dc89c7)) (q (w 0x16a27fc29b0bbd 0xa6c18b405b8536 0x143e14d85b0862f 0x17aa28bc29b0c25) (w 0xa6c2f745378536 0x31614d80c48a73 0x190229ec29b0c7d 0xa6c32145558536)))) (q (q (q (w 0x15f614d86508af7 0x1222cfc29b104d 0xa6c10140498536 0x16ae14d86528407) (w 0xaa205ec29b0179 0xa6c34e42a98536 0x16f614d86068b63 0x19b2084c29b0211)) (q (w 0xa6c33c45c58536 0x4ee14d813a8baf 0xa82045c29b0115 0x1e2c5a681a70cca) (w 0x56c3a3429b8f36 0x17760ad8c6e8bb3 0x59a017c007005d 0x24448141678bb2))) (q (q (w 0x39e0738bfc8bb3 0x35622efc091136d 0xbc414e45eb8122 0xe460ba8390853b) (w 0x167202cc8ff00b1 0x2446b4459d82b6 0x131616184c48bdf 0xe1400184430c2d)) (q (w 0x2b8a2f8c5e31502 0xe146614607870a 0x6260c481ae8c27 0x27845718d4b1735) (w 0xe1400186f919ea 0x25a457146398be2 0x18e430b83bf0a56 0x1a02295c3850006))))) (q (q (q (q (w 0x130231cc0c90c7a 0x29ec38d463d8192 0x1c6231fc79b0f2a 0x123209dc7290276) (w 0x12c418246418782 0x2492182c4b510d6 0x2bbc64646438cc6 0x192e3038041070a)) (q (w 0x1ddc3a784e30f05 0x2a24243872489c7 0x254c271805d0e4e 0xf04495825d081e) (w 0x201c1dd8617065e 0x31541df8a191162 0x48c2f883850006 0x1e2c3258607025a))) (q (q (w 0x1a2c38e44e38a56 0x1e2c02e89d10e4e 0x194e12e8ad88ca3 0x159c1bb46638c0e) (w 0x188461d84df0d1e 0x1e643cd872b0f1a 0x1b4c06480c31846 0x23243cf40c388da)) (q (w 0x18ac09181010d06 0x17c43038133034e 0x19b6295878b0c96 0x18842988689090d) (w 0x1eb43d4867d0332 0x23243fb46798d16 0x1eac3b082611352 0x1f3433680c10cf2)))) (q (q (q (w 0x18ac363800d0186 0x198c0d3846908b2 0x404019847b075e 0x138c295878b0246) (w 0x17c430381330c96 0xcd400689808187 0x1f3430e89b30d32 0x97c10086a5046a)) (q (w 0x1bcc250825d04fe 0x66434584e70c1a 0x1de43b7877d03b2 0x19b623d876d0ef6) (w 0x66433c82630545 0x8443d487ab00d2 0x11a436381a70cca 0x198c309844302c2))) (q (q (w 0x138c33680c30f3a 0x17c401983af0c96 0x4cc080852b0f16 0x1e9a019c607025a) (w 0x1d5438e817507ca 0x22c2061c21100ba 0x48c1c28c551432 0x30a108c607025a)) (q (w 0x48c1dd81330202 0x1e74064852b0f16 0xe1401986f90f9a 0xca061c5f10c0e) (w 0x2eac4a94263899e 0x23a46a587830a02 0x984234877b0b1e 0x30c3a7876f0d16))))))))) (q (q (q (q (q (q (q (q (w 0x1e7410883a904c6 0x48c080852b0f16 0xe14403812d0266 0x11b2061c5f10c0e) (w 0x1aec3bb41db83b6 0xff44a98a530f06 0x158c54d81db0b66 0x1dec6a5855d0a02)) (q (w 0x14ac3c5868b04c2 0xf0440380410202 0x17c43b680c30776 0x1dbc091874f070a) (w 0x133c3038133025a 0x25242c841db8066 0x104c31c872b0f1a 0x1c4a9888f07fa))) (q (q (w 0x201c080852b0f16 0x76c06183bf065e 0xe1401986f90f9a 0x181c09982630be2) (w 0x1e7c17385908423 0x1e2c39587530f1a 0x404295821108aa 0x76c06181330246)) (q (w 0xe1401986f90f9a 0x352a061c5f10c0e 0xcc1df80c30a4a 0x7fc0ef4033870a) (w 0x30e1b887e50a92 0x4ce60186c908fd 0x76e4c48bcd1091 0x8461f185990739)))) (q (q (q (w 0x60e39281830e85 0x544290855107f5 0xb020a8ca61009e 0xc844d685a30396) (w 0x245c39e4263848a 0x1d041218dd106e3 0xe761fe881c870b 0x10ca101c2030b89)) (q (w 0x5840af84dd09d6 0x7e40c4891a82c3 0x73c4c185d48313 0xea625985f283f3) (w 0xf2422c80530801 0x1bcc35883c3078e 0xfee170859480a7 0x10063a581790f01))) (q (q (w 0x2eb2209c2510bdd 0x138e50784dd9a02 0x5fc3b386850801 0x165455283ec89d7) (w 0x3dc3ce452b84c2 0x13ac3a540f78122 0xb0c600816a89d7 0xb9c2a345a38ce6)) (q (w 0x151e3d386db0eba 0x1e9c36d86a704b9 0x62c018824309d6 0x1d2c3ae817d0e46) (w 0x336418e45f189d6 0x151c3f48dc7063e 0x19cc048879d0be2 0x5ac01d85a310fa))))) (q (q (q (q (w 0x5f4391816d0172 0x13ac3a586850eba 0x151c17e87e88be3 0x151e1268249031e) (w 0x17c42a384d90061 0x2443ce816b0076 0x1c8c2d1887d0ce6 0x1d2c342875d02fa)) (q (w 0xc2a018c93b09d6 0x1eaa26ccdbd13ae 0x1b8c37f862d15de 0x14ac1be87ad0f62) (w 0x267427c849904ba 0x26c41e083f507d6 0x10401d86ab0172 0x13640b681010256))) (q (q (w 0x2c2453089bb02d6 0xc4048879d1276 0x1c740be87548077 0xfac295825c87d7) (w 0x40408c816d0172 0xec3a580910f3a 0x21a429f411982d6 0x11bc21a867f049e)) (q (w 0xf8c4288acd1a3e 0x1cb40be876687d7 0x10d601d874b02fb 0x16440e881d71365) (w 0x75e0d3862b0596 0x1ebc0c7800b0362 0xb8417d82ff0012 0x12c05a89af0202)))) (q (q (q (w 0x11bc4ce8c9f1aa6 0x12e497821d08d6 0x39c1ac88fb08bd 0x13f42618b45096a) (w 0x10d4497804b09f2 0xc4048879d0232 0x5f201dc8ff0076 0x23d2025c74b0d0a)) (q (w 0x29a426c80b597d6 0x12c5088ce50486 0xc401d878b11fe 0xee12185ee8063) (w 0x5c43b3404b94d2 0x29a4018874b0f02 0x1fe03f8b7881cf 0x39c3a581770e59))) (q (q (w 0x13ac3f380310f02 0x20b432a82a08063 0x466237873681cf 0x1a1a0bec30b09f1) (w 0xbc00442ff8c32 0x2a42d3845f01ae 0x2d1412e835906ca 0x12d427e83dd1bca)) (q (w 0x1cb2017c47109f2 0xbc3b3878102e6 0x18ac5c440a98062 0x90c05a40d7834e) (w 0x35c3c58a1119ca 0x2d46da8e10816b 0x27845b78871148a 0xfd467f89bd118e)))))) (q (q (q (q (q (w 0xb405ac47109fa 0x11c4054825d09f2 0xc40548d050062 0x2a60f38030805b) (w 0x63a06bc0f70f15 0x5d43b341e796de 0x1e0401687e70152 0x1afa016c02d108a)) (q (w 0x1ecc37440a986fa 0xc4429802c8617 0xc65ae878a805b 0x1a421fdc10107f5) (w 0xd1c1ed434b8696 0x5b21edc00311ba 0x40427f44358132 0x199455a82a288d7))) (q (q (w 0x43422c446f834e 0x130e13082a2821b 0x88e0da81b30445 0x1e2a275c8df0f15) (w 0x22c3e941e583ca 0x151e2ee84588a7f 0x1d72200c4010fcd 0x32443c545a3897e)) (q (w 0x17c64a2878a8b4f 0x8ea0e1c1c30f15 0xd440088035072e 0x16c22c841f0d4a) (w 0x16c429e87d10de6 0xf1c4c38aa88023 0x1a8c3498aa7094a 0x11a423f841f070e)))) (q (q (q (w 0x8ee1e0838680b7 0x192202dc05b0e99 0x1f420cec19d0c3e 0x3242614351901a) (w 0x118c2328392878f 0x200419980e90792 0x171441281328727 0x3802099c1cf0322)) (q (w 0xf2427744a58d02 0x1f6c3fc87ef0fea 0x91c0a244c38f82 0x14f6064879c848f) (w 0x16c63f7808b0f81 0x1e2a303ca670a11 0xe443c946138456 0x18b63ca878d0ea6))) (q (q (w 0x18e638e8a690f99 0x2141328d410cb5 0x17e430685a504fe 0x9fe064890884cb) (w 0xf0e1e184a707b1 0x11620f0c64d03c1 0xb1c151446b88d6 0x10dc52e8b28894f)) (q (w 0xe32324c4b30692 0x13e462c84f50246 0x2ca2091c4b509f6 0x11c43e6438d8c6e) (w 0xc341ab857e89eb 0x2fa43ae43d987b2 0x12cc2d1457f8bca 0x192e5688b148b47))))) (q (q (q (q (w 0x253430282a51821 0x324488464d8ae6 0x196e1f08d268cab 0x123a331c86f1a41) (w 0x223c4dc8b950c9a 0x13b406786f5028a 0x28bc37b40cf8ae6 0x2ebc1e2414587c6)) (q (w 0xe5c1d8464d8906 0x188471643978ace 0x1ac2268065011a 0x11840df408d8d4a) (w 0xff4188844914ca 0x1f34080815d0926 0x28120aec4b5005a 0x6fe51d8a5b054a))) (q (q (w 0x22cc70980530f79 0xa9625e849480a7 0x250c6eb8209198d 0x28144a042099822) (w 0xabc50843b18ae6 0x11a431284c51966 0x19b653484c48acf 0x26820cec1b30339)) (q (w 0x31620d9c4f90e6e 0x11642ce86798202 0x1eec16e87568b3b 0x19fe6e284588cfb) (w 0x33943c5468384fe 0x644129822c8d13 0x189402f878b0546 0x1ebc130846900de)))) (q (q (q (w 0x94e26787c104fe 0x32cc085819d0545 0x94c3ce419d84c2 0x20bc1c342538122) (w 0x11bc13087ae8d1f 0xcc22c8101182e 0x1a3e167868e8d27 0x9fc341869304a5)) (q (w 0x1a5e23089888d27 0xff41f185e50275 0xb3c51f83bd107e 0x40460b87e70d2e) (w 0x1bcc22c86a500ba 0x17843e6825302b6 0x1a4c3c5827f0d06 0xa0433482b4859f))) (q (q (w 0x7642ba82231a82 0x119c1308cb30216 0x1fd434787cd0f5e 0x189432c8101182e) (w 0x94c23481a708b2 0x1e2c13f86830bc2 0x94e63482cf0d26 0x133a13fc4771341)) (q (w 0x1884607425384a6 0x292167c1d909be 0x19f223bc3e31bca 0x15d638088b50cd6) (w 0x1f34064815f0a55 0x244129879d005a 0x8e45dd818e84a7 0xc842f2c23f0486))))))) (q (q (q (q (q (q (w 0x10c40b987668c43 0x19ae0ad88bb0e42 0x5cc39c84310ea9 0x143a33ec71d02ee) (w 0x27141fc450f8b82 0x343c3aa468389f6 0x1a3e0bb81730e72 0x8a2129c2530f5d)) (q (w 0x64407b878b048a 0x189431582af078e 0x32423481a707da 0x1e74130802d0f9a) (w 0x52436543c78122 0x1a4e011807b15ca 0x39608880e506a1 0x35dc037857d0f85))) (q (q (w 0x644114469782b6 0x18941f682a3055e 0x8a60d3862b08d2 0x73c1508a4f0599) (w 0x324116822b0322 0x69c31584690c4a 0x2443ce802d0f9a 0x94e12984ce8d33)) (q (w 0x293234ec15b17c9 0x1a5c6af46a380de 0x53c63086c48d2f 0x1ab64c887b08d4f) (w 0x1e6c3958c090f3d 0x1fc235dcc230f32 0x1a2c69b81990c8e 0x11a431286bb04c2)))) (q (q (q (w 0x1af625f8a988d77 0xf84109835f0771 0x4d425b888f0976 0x158c1b6871b0d7a) (w 0x308c2e2854f00ba 0x11b436981d90f2e 0x56c04882530d76 0x1342c241358066)) (q (w 0x17425f86bd0e4a 0x4140cc88770ebe 0x9843458d370202 0x1aec2348625026a) (w 0x1363fa809104a6 0x4d60ad80910ad5 0x1a2c69b806f197d 0x1894026813504c2))) (q (q (w 0x24412987f508d2 0xba430f8676809b 0x1a4031808504b6 0x169451c860d040a) (w 0x1e4c66885c5027a 0x18ac0ec87970c5a 0x94c04880f7034e 0x4f64798d36826b)) (q (w 0x4d4130868b1472 0x18ac35d85e9009a 0x24423481a70c4a 0x1fc2026c7f504a6) (w 0x26cc15141358afa 0x350c0cc82350466 0xad2109c10f026a 0xb8c334825b88ce))))) (q (q (q (q (w 0x1fec6a084ff0446 0x24410987e30536 0x11a431287f503b2 0x3240d3862b0cb2) (w 0x1a4340810b0202 0x84e3c586f30c52 0x12fc35e87910929 0x8d411989b28447)) (q (w 0x6641518bdf0467 0x84c111875f1a86 0x27ec080810f00d2 0x56c63480c90d02) (w 0x9743e687f503b2 0x1bcc314878b009a 0x69c32c84690c4a 0x84e129846d0da6))) (q (q (w 0xa8209ac1350fd9 0x350c0cc82311452 0x18341708135046b 0x1964234862502be) (w 0x4d6048879d034e 0xb3c4c0832306ed 0x8d434d868d0d0e 0xb84000861b0c32)) (q (w 0x1834034806304be 0x3240af806f0bf2 0x189432c82130f3a 0x1bcc23481a70d4a) (w 0x24423d825d0f9a 0x84e3c5804d0fea 0x24466882650f25 0x84c3c5804d0fea)))) (q (q (q (w 0xa6e340891084cb 0x66469b80690465 0x203c0878e131a86 0x69c32c84690c4a) (w 0x99437986290536 0x1e2c02687f504a6 0x15a417442138426 0x1fb428381751876)) (q (w 0x8d436086770fbe 0x196436985e91a82 0x95c12f82e10c4a 0x11a40d3846d026a) (w 0x57c06485f90c1a 0x84c01687cd0f3a 0x94c048878b009a 0x2d645ab404d8fea))) (q (q (w 0x14cc4824213877e 0x16bc0a68087050a 0x23a436382cb0b66 0x2e40d3862b08d2) (w 0x16bc213840a829b 0x242c28182658b66 0x31c5a1869f0597 0x44423488e90192)) (q (w 0x1712174c2610216 0x16bc141856903aa 0x3c30f819d0a06 0x8741748cb30546) (w 0x43c23488e90c4a 0x6763fc82610216 0x13ca141c2530fdd 0x125424c848d079e)))))) (q (q (q (q (q (w 0xdf437f854d06da 0xba62b2846d0da6 0xb140ea840309b5 0x11a431282e9058e) (w 0x13fc232810b021e 0x1fd43ff81010192 0x1f3414187f90fce 0x1343fa819d04ba)) (q (w 0xb2a0cecdc518d2 0x17540ee80010d36 0x23a423d825d04c2 0x107a000c7cd08d2) (w 0x7740a6846102a6 0x9842ea850303f6 0x97422c80c70b2a 0x14a0a6c7e70fea))) (q (q (w 0xdb412e83c10776 0x1fec3eb89ff0c22 0x31c000890b029a 0x1a0422c87cd0182) (w 0x18a43f387f5033a 0x14e63486f30d62 0x12541d087050b09 0x23440a6c4bf0d7a)) (q (w 0x676080825302b6 0xe642c684030025 0x152424680e903aa 0xd3c1b684990a9e) (w 0x109c5c784970926 0x140c2d985af07fa 0x18941be86b904c2 0x1b4c23488e90d8e)))) (q (q (q (w 0x14541cb401388da 0x29ec4c084ad1572 0x2d0c039869f0d6a 0x1a941be86e30d72) (w 0x41423686d30de6 0x444045810b021e 0xb1c111876683ab 0x11a4312819b0546)) (q (w 0xb16080846d0da6 0x13fc162846303a9 0x4c12e87cd0192 0x414085810f0bd2) (w 0x5345ef40138202 0x8740ad819d0026 0x4e08887db0202 0xe440a6cd0f0ebd))) (q (q (w 0x17220cec7d30e86 0x16bc68b82850de2 0x9842ea850303ba 0x116423488e90b2a) (w 0x2ec000819d04ba 0x11643e680c1018e 0x14c2f480130d02 0x94c63486f30c52)) (q (w 0x602687e70fea 0x4e0ad814d1c45 0x1d9a029c0c90a55 0x5d40ad84011a1e) (w 0x602680010fce 0x13630183fd0a1d 0x12642d585ed0ffd 0x9840e782c90a72))))) (q (q (q (q (w 0x222c64481a70c56 0x106408082a50706 0x4443ed800104a6 0x16c20a6c0910f3a) (w 0x1f34064819d982e 0x7566e2825304ba 0x40a681110202 0x180a0a6c0910f3a)) (q (w 0x12fc5f48b731716 0x2ec3b3874b0606 0x16f20eec1050202 0x90c5f3898505fa) (w 0xabc0c88c17045a 0x18940ee8cb30546 0x1fe4130810108d2 0x2d3a0eec001029a))) (q (q (w 0x12fc67284950706 0x2440ee87530606 0x40a681050202 0x63c15f8b1283bb) (w 0x12641578d011966 0x1c841e98a7b0b7a 0x384c2ee830319ca 0x222c04881dd0f26)) (q (w 0x18941be86b90222 0x536000814d08d2 0x2440a681d50f39 0x53608881010002) (w 0x187415781951765 0xb84172831919ee 0xb8c164824300d6 0xe0c0e78a130f6e)))) (q (q (q (w 0x4043f482a51912 0x656048879504c2 0x168c2bf83030099 0x222c20c8261032a) (w 0x4143ae87950202 0x69c31584690c4a 0x305c3db404d8122 0x9743e680c90116)) (q (w 0x5343ca8351009a 0x40400082530122 0x782026c2830222 0x1754060803703f6) (w 0x1164634800d0b2a 0x42a2821d009a 0x65622182d2829b 0x75612e853d0f99))) (q (q (w 0x134048814d08b2 0x53632a8458809b 0x7760378cbf0545 0x1e2c0008d571101) (w 0x7861298419009a 0x1e2c04881110279 0x98412984690c4a 0xe441bc8114827b)) (q (w 0xa043fc87db0736 0x186c5d986750d1a 0x744110821f0c2a 0x175406080c700c6) (w 0x4f403784590b2a 0x1e2c000854503c2 0x189437986b106fa 0x20b208ac04d08d2)))))))) (q (q (q (q (q (q (w 0x1ef40e8c2c70466 0x1a460b81dd0f72 0x404087865500de 0x69c32c84690c4a) (w 0x78637986290536 0x58c151806903a1 0x43c4078e1311e6 0x11a431280910222)) (q (w 0xa6c12981a70cb2 0x4048811503c2 0x13437986290f16 0x13663487e704a6) (w 0x2de40c7804f0089 0x8fc12183851162 0x222c048879d0452 0x1140808052808b))) (q (q (w 0x3240ad8bcb0702 0x10640bc802d0f9a 0x35c048879d04c2 0x4e0ba8012808b) (w 0x90c199808d0451 0x3240ad88450f82 0x2443ce802d0f9a 0x1302009c0130de6)) (q (w 0x185c1978b1b073a 0xe0c60b8c87127e 0x3240ad8013011b 0x2443ce802d0f9a) (w 0x94c026804508f6 0x57c02640138002 0x19a40dc82b481af 0x31412b8d410c0e)))) (q (q (q (w 0x1ee465f82a30542 0x11a436386250122 0x324031806900de 0x114009878b011a) (w 0x42a2815b02f2 0xb43e680c904a6 0x1f9c048804d0f3a 0x8a412180e48027)) (q (w 0x98407b878b00a6 0x4c3ce87cd0192 0x4e048804d005a 0x6442c88a4f0541) (w 0x1894115822d039e 0x56c2f2804588d2 0x1e7401687cd0192 0x80424d40538122))) (q (q (w 0x6e40eb89b3011b 0xa8406282570c0e 0x18c3f781990546 0x35c029878b00d2) (w 0x189436386590026 0x42a28469034e 0xb43e680c904a6 0x602680910f3a)) (q (w 0x24fc196863b0699 0x343c3a14013990e 0x1a7c132850311a2 0x32406380bb1686) (w 0x444130825302b6 0x31d4151404d8216 0x11a431288e9009a 0x1fd4026c261048a))))) (q (q (q (q (w 0x73c27340538002 0x984029822b01af 0x137a029c001048a 0x6240e7801f15ea) (w 0x2d3c019822b045a 0x244611824519a2 0x111457d401f84a6 0xe1c210839506aa)) (q (w 0x171426f84871806 0x73c0c883c11256 0x2d3c115822d0a46 0x7c22c805f001a) (w 0x308c38d84690d8e 0x94c04880530f2e 0x7e00082450fea 0x22ac4b1825d1b41))) (q (q (w 0x8b40c882a1055e 0x11a43128db90456 0x7c32a8253048a 0x148a00fcc690002) (w 0x35c5a8405387ce 0x2d42026c261009a 0x1343cb8b5d0266 0x13612282530122)) (q (w 0x64415082af156d 0x1954234862516ba 0x400f804d18d2 0x88c3f8401f8fea) (w 0x23cc0cc88d10c8e 0x98408081111a6e 0x7640ad80910d16 0x11b436984690c4a)))) (q (q (q (w 0x35bc3c5404d84a6 0x11ac333825a81af 0xa8467b81b50f9a 0x32fc6a1825d04ae) (w 0x2443dc8b1503ba 0x1964234862502b6 0x58c034806f034e 0x1552072c253009a)) (q (w 0x3941f38ddd0ac6 0x35c14d825103b2 0x1e2c3798629009a 0x43fa801f18d2) (w 0x22ac170842a803f 0x413082450ce2 0x69c31584690c4a 0x16c460b87da809b))) (q (q (w 0x13432a825d0f9a 0x4440808253003e 0x456181862681cb 0x31a4072804d0299) (w 0xa8c6ab88f2809b 0x18940b1878b03ba 0x98420c811108d2 0xabc10b831a81cb)) (q (w 0xb8402e82211766 0x11a42ea85950c4a 0x13407280010f16 0x3960488253003e) (w 0x23cc3908d330a31 0x672099c80f162a 0x181c09987cd04a6 0x11a4363806900ba)))))) (q (q (q (q (w 0x1514129815b0122 0x42c12e810100de 0x19543c58111021e 0x400f804d01ca) (w 0x7e072865508b2 0x31a2026ce290775 0xf1c00fc7e7003e 0x2fbc0d440e58002)) (q (w 0x914310831f135a 0xdb45a0410b82b6 0x8d416787250f72 0x97c170806900c6) (w 0x57c2fc860d00de 0x11a40d386250cb2 0x43fa810b0f16 0xb43e680c904a6))) (q (q (w 0x7c0bd80910f3a 0x134439d410b81ca 0x17ec15f80531886 0x222c4d6818f1082) (w 0x3240ad82450c42 0x2443ce802d0f9a 0x43e0af801e80a7 0x6e418c82e103ad)) (q (w 0x3141508607055e 0x2f543dc8cbf04a2 0x11a436386250122 0xd74011834c8267) (w 0xf9c69a83bd0106 0xb4711872504a2 0x61c04681d68047 0x181c12b81b91a82)))) (q (q (q (w 0x66406282a30542 0x1a403181330046 0x1894363865900de 0x3240ad8469034e) (w 0x2443ce802d0f9a 0x1514029878b021e 0x5ec0bc80e50216 0x1f9c00f800104a6)) (q (w 0x38ac05183b08003 0x13b41228627048e 0x43d7401f8ae6 0x30417f83368003) (w 0xa82011c0c9018e 0x287c1504053934e 0x1a402982a28107 0x20a01ac0350332))) (q (q (w 0x592029c4690c4a 0xd64148665006a 0x117c35583450879 0x11c44c48c1b041a) (w 0x21b4218855b016a 0x2e406484e90f9a 0xaf459a40838002 0x23e4445818f16e2)) (w 0x3243e684710172 0x4048878d09d2 0x8d95a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033909279),(8,4543799557756877097648252462030870),(9,4766935775472798587275838187880562),(11,113812004266154),(15,626470506330012841877102256242),(17,23576710133417695275835402),(21,954877483903426705),(22,1761313),(23,8302003193961138823312),(24,132502292406318),(25,14698537099),(26,8782565639842110285384908540207126),(29,9297996778898042585233),(30,481935743771099215),(31,71636529590043332133920904),(33,69520835506133846121111594),(34,6494042076319836225558),(35,5760432126539666074735619711574022),(36,56220806644775441016283158),(37,76170628638930993516052625),(38,104579758174513935638290458),(41,96760714543126),(42,6774589757921262547334129345167377),(44,127006143799455),(45,343029883500660766960656528871417060786200),(48,8486430115494854254631),(57,2877899250978227568646),(62,8265123215508592926751),(63,12685009053),(65,932347381138317335),(69,282281462117727569246406565910),(70,8670807427608782037015),(71,65289816507438526236926088),(72,183),(76,14161666199),(81,16443531378),(82,1013427577862873240),(83,10183021592041931055122),(84,53332488683600),(86,7969952807728494829704),(87,698116770141528111),(88,851265548905308207),(90,9298172441273742598289),(91,65289816381322892860866696),(94,8265123215509063073824),(97,60149737269758787654810196241998233606),(98,11437373171306787553299),(103,5132046387855280674658694383124594),(105,104584701379487241093767187),(107,11678122015),(108,1433773),(109,104576695600647841765367834),(110,132506856153263),(112,16174620825),(113,11812593836),(115,255032575083620988169172074518),(116,12987016787981905813536),(117,132502963740829),(119,1053944579198673034),(120,1761382),(122,495230725806284813912507547782),(123,517946395895013407),(125,4381532852081048213366829793575056),(126,9335137998015014060238),(127,96218811441305),(132,4243165518152532975645),(134,409845160357314579),(137,1824007880823758854),(138,1139543212647899293),(139,87421711753363),(140,123709488177297),(145,70730462468694955982561395),(147,9298240006267967594703),(154,5111761500856260426177829046312982),(155,981871590655615111),(157,5111761502068101277265795230326800),(158,539798078599022764159997829147),(160,9298240006267967348906),(162,9298244509318107635919),(163,1053955572166901807),(165,16980295867),(167,995414277253963912),(168,12254373960559955087875172556066847569956777475165241195233394),(169,138553499271261),(170,66498447197157976588845200),(171,68010158000122907034509510),(172,1013427026764472460),(174,6937141223661031260738377006440475),(176,103367400765086945106993183),(178,1288047087694594070),(179,1008893188419813409),(190,123709823836305),(193,8486186900221437157409),(195,222104838832168),(202,126456051949655),(207,16174669992),(208,96768768680071),(209,1139540460714762354),(210,70730462468694406227099762),(211,432),(214,1044962122310926407),(217,123709756735633),(220,1612345298024603689),(221,8486484144393913065499),(223,9335110970919221829746),(224,15637799081),(225,129205166882862),(226,1139539913039601871),(227,981886984019738762),(233,32340684347767820887670790),(234,100063208792087),(235,18136064257743956060880902),(237,123709756661914),(239,17531121683048928624328710),(241,10994750418568285085706),(242,102815948431406),(243,98967590477969),(244,129204361732241),(248,1058472368484507787),(250,837765199746654367),(252,770202955172765751),(257,307043890308155370335036063782),(258,1414190210337841178),(259,113809922727967),(260,9335137998015013798062),(264,72846451619433276740608177),(265,8486434630092149088426),(266,139104395993303),(269,132505178595344),(275,9335043393282626437235),(281,279792282563706816537764642822),(282,6288294749739207790132232928485398),(285,114905475383328),(286,132503232192687),(288,12618036865563303231567),(293,102816082641050),(297,15503671327),(300,13651153627726985224245),(302,1761394),(305,1085481871620825240),(307,34456525915544701768908806),(308,119857236893723),(310,102816485367922),(311,138553096110173),(312,6936818041062712983666),(314,134704470073458),(315,819754100241612915),(316,9334894774494520754291),(319,1013431426891849881),(323,1099002567986659442),(324,623994323983093688972834766890),(325,842271545871089778),(330,6973684503214254375056),(331,76472675612894111827583091),(333,10552051050758101262362),(334,76473450475213952392740979),(335,15705333875),(336,1396146674501730326),(337,1396146124410372118),(339,1035941173657387039),(340,4612203994514123972650),(341,6369444195499552513718124802433079),(342,8892344070006086434985),(347,711654513233231905),(348,76473450434699150415782092),(349,16175079569),(356,1414163272303001642),(358,1414163272302936090),(361,126458199982195),(366,940939013525403961419945697309),(377,12986944724889504055321),(379,871585958027265187195868864544),(380,12550799517),(383,179771359182854),(386,68010231800605599151030305),(387,128655344123947),(389,837768498415755423),(390,1585320401323098144),(391,123155503587415),(392,120410819158130),(393,120410684416114),(394,16174669976),(395,8264979062936450842656),(402,3283907800872843280408),(404,9298244509314416189592),(408,31737512876698645807292456),(414,1139542662825025650),(415,139104395993295),(416,1657386792527724592),(417,9335065932173900652659),(420,139104395993307),(421,4665501443627175622582528554221702),(429,16980435131),(432,1058466323519627468),(436,1008892088639684641),(439,6936809415833072724191381408628742),(440,8080390060198083698721),(441,1053962723153666195),(445,6774587278111916776881606179225670),(446,413),(447,129206509478033),(451,53332220182560),(454,9335106467319594475634),(457,479173070185680136428511368532915827367968),(465,111611974221965),(466,132506587996365),(468,1139534415481184370),(469,1067473522573025395),(470,963870386419859479),(473,1504246261309063238),(474,708171221535739103332985470998),(475,113813010128967),(481,12987070831176561827872),(482,1711436585126035516),(485,106394770266998495117058080),(490,563003285842886688),(492,63145469517484062153582065170546065440),(493,8634116677870652891271),(494,123709488226461),(495,1585320401323098192),(496,116562259992721),(501,132506252402895),(502,30790016974870),(505,11585037196439035723823),(507,1711436585662906428),(509,851265549442179127),(512,123155906756641),(515,1053962173465280683),(516,76170997614356407949959249),(518,1013430326574424217),(520,16443400306),(521,9298244482924861915281),(522,9335110970919221928151),(524,15436898419),(525,8855491060922825105507),(526,579422134970316159343226077299),(527,53332488683552),(529,12349218862),(536,123708950945945),(537,517964540790104090),(538,14161666207),(539,9335156006915562758259),(541,559612373299330689999435923570),(542,547234787217611050929297162374),(544,1139540463198052466),(547,8080637785666051260531),(548,1540279456911474710),(549,1540279456911376406),(550,1540278906820018198),(553,139103322169552),(554,391843406298734618),(556,17594266632214),(564,420),(565,66192267688615845080326166),(566,416),(567,70729023424457031457062934),(569,119311441690777),(571,1085491219617407133),(575,424),(576,396364600662482975),(577,1558296054712582170),(578,1558295504352788506),(579,517972787932479526),(580,9335133493865563725938),(582,53332488618016),(584,1139540462862499955),(589,6125438744705404038538038238920710),(590,4612194984014454849553),(592,26391433527334),(594,470998320466051795553780915749505871372314),(595,93693927983656080322551830),(597,14020088508100255383581),(599,72543149938081230081458264),(604,50583642456090),(606,9298240006267967611082),(608,47834259308566),(609,72544183289052021440389207),(610,65894057876106442438860822),(611,1139534412998148253),(613,1139527816330846322),(614,86446239720617418101612566),(615,1892466),(616,463919145969901590),(618,106390084321065885076029457),(619,871585957584304634248542478368),(620,139103322169489),(622,1139531664420216984),(623,58830449360938),(624,12765561280205473407007),(625,139102986150040),(626,8043744288722874761368),(628,83566574952471),(629,12550774830),(631,3948067152569081397327),(632,940939013525403965817992208413),(633,940872212995096054234085949512),(634,123709622001750),(639,66194370657973198062354454),(645,8670983144970533838963),(648,6899902032168378056819),(651,1080987069696376864),(653,6899902034917157068915),(655,121510196109427),(656,9003029042994028437618),(660,124807925784691),(661,517946396431826966),(666,1103501769634365555),(667,62266394973562410019053594),(669,9335106446426121814188),(671,4665493985154719288114523450630166),(675,8043618171432110120982),(677,1139540460714754163),(681,76473413581726354863652979),(685,123709823770777),(687,120407194747014),(691,4422075377786997354113355542159382),(694,37783101318056363772248104),(695,33853944816845430664527916),(696,896306371617738378730550288463),(698,1032512722525215793708379258939),(699,3579078221850168524829),(700,91282385365096008497102895),(701,409868250168680467),(704,584378731273512068515273982090),(705,72544293987523164351414387),(707,76171219020333934464827560),(711,4612194957624229470234),(712,32989308600346),(713,12987588805058301231136),(714,517946946456313882),(715,139104395567219),(717,14020088505352482938909),(718,557139213967941278391618232342),(719,4612194984015663063088),(722,409860003831472150),(723,132506923261998),(724,1139543211574403187),(730,6936818041062914310258),(731,6936818041063652671602),(732,68312389427989571186147442),(733,851280397144834163),(734,76471494895121470444929056),(735,1139543211977056371),(739,4317051569790144544820),(741,6936818046562150465651),(742,6936818044912748806259),(743,1103481976277581939),(745,8634089657373205602418),(747,70730646787462470421659686),(748,12483715218),(749,7018293144695921463842028973703194),(750,981886983817388059),(751,12617941144),(755,871585958027008451779867836448),(757,117658415726726),(759,1135009372491186328),(760,1135036314150199342),(761,139102986346610),(762,1139531664151781490),(763,103366643630194),(764,481917599077490714),(766,539804123671144490682269941792),(771,4206335084793312657414),(772,102816485163122),(773,102816485294194),(774,481918149437284378),(775,7896026206101581267083),(776,563003285842821152),(777,11812552750),(778,213856219643910),(780,216055242899462),(783,222652312666118),(785,103371201321324123679252568),(786,3449143),(788,3514655),(789,3547451),(792,950359589014364275),(795,9335106467318923386994),(796,8301872589017423757328),(798,391858252256043039),(799,871582331471045670604538036256),(800,114905475416096),(801,76171219020309745208991900),(802,164380478373928),(804,1139539363686473843),(805,65894058065320857162735643),(806,7708172374925484602595248007774234),(807,3318099),(808,579412160151568597247408201754),(809,1035941724151701618),(810,62675854024727),(811,3481903),(812,3547439),(813,968390482010407057),(814,1085491220087267537),(815,15101190349),(816,76473413581726355199197299),(817,9335065929974676054216),(818,3547447),(821,68010121066063322184687647),(822,4564081967666117841130253271162902),(823,70730646877534465519370282),(825,14429708423),(828,123709756252187),(829,139104395993304),(830,68009715143118106252288031),(831,981886975495888918),(832,10551929453568162258970),(833,8855450586256848289936),(834,14429708445),(836,12617654318),(837,4243233054552609906714),(839,6862976957242795089937),(840,8154433776309922652310),(841,6493961064309679333511),(842,3514703),(843,623994323983012536758233849887),(844,6494042076318359871514),(846,113261375782943),(848,16979796113),(849,7600761203476243161119),(850,3514711),(851,547234787217611067972935426192),(852,10671562890),(853,1135030815786868892),(854,940910599046222491569233559610),(855,16175079631),(856,3514715),(857,534855084482648927517646463110),(859,4665414770292824302502204343287850),(865,981886984019738759),(866,995412627986522262),(867,3449191),(868,3481959),(870,16174522521),(871,963870386016215063),(872,1135030266030686301),(873,3416427),(874,123709756268701),(875,3481963),(878,120409073868934),(879,16980074655),(882,1139544862318485681),(883,9335151511563211866284),(884,12617941163),(885,1139544862318485736),(886,123155771564063),(889,428),(893,76171219020333936612573384),(896,3416445),(897,5801338663746843266007961497813024),(898,11745468573),(900,1085491220086915229),(905,1053958323832209555),(926,702645114417979425),(932,123709018439833),(936,986406529787338887),(949,71032730812578761746538634),(962,8633913997743332073631),(977,7896044216647773003834),(991,76171219020328988810092713),(994,10671579283),(996,1053929183887835215),(997,1080977169931173919),(1004,120409073991837),(1029,9298244509318241714379),(1031,8486484160886587252763),(1032,129207784169611),(1035,8855473062466563088465),(1036,1080965077316993168),(1041,13893214406),(1044,3547423),(1045,129205167055014),(1046,11142297321521979711530),(1047,13893156945),(1051,13960339527),(1052,1302675),(1053,10671562887),(1055,123708951281809),(1058,123155906691105),(1060,123709823869082),(1065,14429708441),(1066,118208171557017),(1067,3514721),(1068,623994324019996184319509495980),(1069,132506252411081),(1070,138553095626845),(1072,87421711769734),(1075,139103322177743),(1077,1013431426891784399),(1078,139103322103961),(1079,139103322218696),(1080,138554573168849),(1081,16980345005),(1082,12416549017),(1085,123709286916303),(1086,14698602655),(1088,13824811039),(1089,9335065931624279081170),(1090,8486213928416270622745),(1092,98967791927435),(1093,15772016813),(1094,16979976365),(1098,12550660235),(1103,101716906573977),(1107,139100771729562),(1108,102815008776326),(1110,896306371543924372040243961903),(1112,1008893188419747873),(1114,3416411),(1116,13356005721448724906026),(1117,8043492068451037167649),(1121,16174653597),(1122,16980517037),(1123,123709756219537),(1126,581900130816564151434351984796),(1129,1085496717980688557),(1132,1103485275215413400),(1133,14698143897),(1134,127007553347719),(1136,123709756661965),(1140,3449203),(1142,6494028627100384239752),(1143,9298244509318241452204),(1145,8486484158686758821927),(1146,9298010295746184970396),(1147,14698373279),(1148,11745435801),(1150,102816753819802),(1151,14429937823),(1152,8633918497494601515146),(1156,1892438),(1157,835670),(1158,1630414672786972770),(1160,933974),(1162,76171219020333936612597960),(1163,14698143901),(1165,1053944579131490442),(1166,1507389),(1167,114363102060679),(1168,120407194820742),(1169,1008893187614048303),(1171,6789163011584847675537),(1173,132505379938511),(1176,1261598),(1178,13355966599),(1179,113813010768007),(1180,13208332681418425950255),(1182,129207784136843),(1183,129207314800838),(1187,139100771729578),(1192,12987070831177165439005),(1194,109411541598346),(1197,990912328639144083),(1201,12685009069),(1202,11745444009),(1203,1035927981598785687),(1205,1053944579131490459),(1208,109411771653779054783848495),(1210,106394327572128235501838368),(1215,132506252443801),(1218,1080987069696835665),(1220,123709756735695),(1222,1058466322848080019),(1224,14020088508102268911676),(1229,1085497268005109960),(1230,123709622509772),(1232,123709890977992),(1233,114363102093451),(1237,833265998434205848),(1238,1482928),(1239,1080967276340117648),(1242,8154442781860312883387),(1244,132506252378321),(1246,15101264077),(1247,123709421101208),(1248,102815948423322),(1250,15101296841),(1251,139104060383445),(1254,8671005645374336917638),(1258,8634062630277010899082),(1265,27506161805062804009533446),(1266,8634067138824709456076),(1267,1135037413930541228),(1269,132506990739625),(1270,13356005721448725102666),(1273,927843789497827386),(1274,123709622419609),(1275,9298244509318241820880),(1276,1139540460647653546),(1279,12765709902292852490266),(1283,12550660253),(1284,9298244509318241714383),(1286,101166613766289),(1287,16980050077),(1288,12349464721),(1290,86441553801710807428620317),(1293,792718756300284040),(1298,16175145129),(1299,16174940329),(1301,936841640957542535),(1303,1135039612953682121),(1304,130307229155533),(1305,129206576603275),(1307,1058469621718966472),(1309,1058469622188753101),(1310,1302551),(1311,12617969311018801094687),(1315,837748700830187551),(1320,15101239504),(1323,102816283861146),(1324,16175169705),(1327,9335151511563212128460),(1328,10671595659),(1329,11611119761),(1332,123709487816849),(1336,10552357352165933776987),(1337,76473413460128614833283238),(1338,12618554794363857715222),(1339,13825605679),(1340,990912328639324365),(1342,103371275130818966544113734),(1343,579425459774628592790428836040),(1345,10551785325185745502233),(1346,9298240006267967471818),(1348,8486322008206566809616),(1349,1013427577862815896),(1350,16174768301),(1351,111225787599529900205940815),(1352,76171182131347190535807180),(1354,1540145),(1358,16174776465),(1360,132506990485680),(1364,846853145309220565352855535686),(1365,76170370100764090078830625),(1366,72543851175594503158562960),(1368,1035941173657387055),(1369,1085496717980950733),(1371,16174743697),(1373,139100771664026),(1376,1139543212648243404),(1380,132506252443860),(1382,132506252443863),(1383,1139543212648308937),(1388,1035945575932190859),(1389,1612416766616059942),(1390,1139539913106366621),(1392,130306826453197),(1393,120410416431258),(1396,195166803951656),(1397,139103926231197),(1402,13893156939),(1408,128108608487631),(1410,128107064975561),(1411,1612416773058781282),(1413,113812742332555),(1418,8043708259925788049435),(1419,9298240006267967332527),(1420,123708951306375),(1426,846820506821127387566534443087),(1427,76171182131347190535807123),(1428,139103322202320),(1432,12617973809),(1433,842269349062525062),(1435,12765561280206010277917),(1436,1062978718568669323),(1437,11745411217),(1439,123709823328401),(1442,123709890822301),(1443,102816485294234),(1444,819734302320672799),(1447,927841588460568607),(1449,120407194804371),(1451,1035927981598785670),(1457,1053962173465280650),(1459,8670987648019868237962),(1460,123709823770769),(1461,10671595673),(1462,11812544665),(1463,11342651537),(1464,12617949337),(1466,15101190289),(1467,12349513885),(1469,109413622153383),(1471,896316391606640786),(1472,130305752514731),(1474,103366643761299),(1475,66498447057536491931697290),(1476,94909975052723711884099631),(1478,711654512695975969),(1484,98416425255046),(1488,16174669994),(1497,11437499272096421175334),(1499,76171182131347188388020378),(1503,123709555335325),(1508,9298212975317508284491),(1509,1058470171944280203),(1510,14832836815),(1512,96768768532615),(1514,113260302041135),(1515,927828394321231919),(1517,1085496718249033901),(1518,7600896314770914394139),(1521,93465401024551),(1522,113261375897744),(1523,12081045679),(1527,12416573609),(1528,8080646800015084404883),(1529,1085496717980590253),(1530,87421443260554),(1531,102816753819818),(1532,101716571013289),(1535,127005338452103),(1538,927843787483856943),(1539,8264979100320718872634),(1542,1035929631335964806),(1547,129207314800794),(1549,9298172442927037055132),(1551,76472860057790459352842273),(1552,8892344074404871397580),(1553,8634112154473641828406),(1554,6494028618853308776584),(1555,139100771778736),(1556,1085491220020134100),(1557,1139544862318485692),(1558,12765628834750780792858),(1559,132505379922118),(1561,1058448728514551943),(1563,139100301942937),(1564,131957033541800),(1566,139099765014681),(1568,1080981022584717456),(1569,123159664853081),(1570,16979976345),(1571,8633913992795529773191),(1573,109412029908202684592807978),(1576,16174710961),(1579,1053962173465305226),(1580,123709756252314),(1583,123709488234700),(1588,54),(1590,11677589521),(1592,8633913992795529773194),(1595,70730646931632093517660294),(1596,70730646913613844503167147),(1598,13825851536),(1601,12618009843414642122777),(1602,990912328974688403),(1604,9298240006267967209642),(1606,1058472370632253579),(1607,1035945026109628550),(1609,132503701938349),(1610,132502896582791),(1611,8633778867209890963487),(1613,12349317265),(1616,1062978719843836079),(1619,65893947393870761792094364),(1622,114363102224523),(1624,123709555024025),(1625,11437499272096421175318),(1626,1139513522210095258),(1628,11812544679),(1634,132506654998697),(1635,1139543212648005808),(1636,126447528566823),(1637,126456051392551),(1638,10604380207),(1639,1085495067438088337),(1640,8043618185727237677083),(1641,11437373169657520111647),(1642,8486340029207381065789),(1645,8634112156672665083962),(1646,12550799513),(1647,11437814574651831443511),(1648,8634112112688173015079),(1650,12617900177),(1651,1103501220080320664),(1652,12617883793),(1653,8892389116998886039767),(1654,1058469622188810455),(1657,8302021240799134081227),(1658,1035930730847658123),(1660,1085496717913841871),(1661,1067482318263410859),(1663,123709555335313),(1665,123709554925713),(1666,123705595469969),(1667,8634058125025498710151),(1668,70730646931628243549544618),(1671,11745337497),(1672,544755279439176704206725947536),(1674,851277098341736487),(1676,126455582433414),(1677,132503299317935),(1680,1013430876934668495),(1685,11812593833),(1686,8302030249097900458191),(1688,16980091048),(1690,132506722099345),(1695,16979828793),(1697,91277847448039477437923375),(1698,132506252443793),(1702,14020088509750865256508),(1704,10551947467966604615705),(1706,1134993977180651567),(1707,8670987648569691291822),(1709,11812519982),(1712,108202661326189092844003375),(1713,1080950781652107311),(1715,138548934877277),(1717,131947905556497),(1720,123708548259985),(1722,101716705247385),(1725,927843788423381039),(1727,12765664862997775466522),(1728,9664323615),(1731,995412625906122888),(1733,8855491110951476633678),(1734,111829881506892948957519927),(1737,108203104088588605979025455),(1739,128650578813027),(1741,1035907085978165295),(1744,70730646913613845308473515),(1745,1139544862251368629),(1748,11409866798),(1749,16980025497),(1751,1134993977180651599),(1753,139103322177693),(1754,12550774929),(1755,9335106458522226229425),(1759,76473450488742895968469198),(1764,9298086840441269624910),(1765,9298239962829606887517),(1769,9298240005716868702286),(1770,103367400792108542871592982),(1774,1085497266461343889),(1777,102815746990234),(1778,132506251927705),(1784,139103321661585),(1785,1085491219953017036),(1786,12617949363),(1787,1085497817961980074),(1789,132503701790865),(1790,120409074057373),(1791,132506252435609),(1793,1058472919918043271),(1797,6494028626000872611978),(1799,856720400505552597449374777372),(1805,8634062628076712738963),(1808,12617932971),(1810,91819892424842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222c0d0828f031d 0x3464508824319ca 0x4e4708012818f 0x15644338a311521) (w 0x33b416940e58706 0x1064000809101ca 0x20c3ce40e584a6 0x39433f410b8122)) (q (w 0x56c00940e58216 0x4072825d04a6 0x4c085867e8027 0x1f3423889888027) (w 0x39600080c909d2 0x2da085c65518d1 0xfe41b2835917e2 0xbc27e89bd1882))) (q (q (w 0x13a43e688c708e2 0x2e4000815b0192 0x4ce048879d021f 0x23e44458c3d10b1) (w 0x5362748471137a 0x2f5c6828df10169 0x1f340a6878b00de 0x40ad80c909d2)) (q (w 0x4c12981330832 0x2440ea80910f3a 0x73c48e82c88267 0xa8c1578191045e) (w 0x11a431282611966 0x1e740a6c1a70c56 0x4048859d0f16 0x67604587568313)))) (q (q (q (w 0x44638c59054e 0x94c22c810108f6 0x31640ce87028353 0x41412e87cd0352) (w 0x1bcc22c86290202 0x56c000847b04a6 0x159c09e41058312 0x414048845919a2)) (q (w 0x4f63d780130266 0x2c54534808b0f99 0x169426285dd101e 0x4129815b08b2) (w 0x4cc082813d0313 0xa1a009c7af0026 0x17d426341338aa2 0x20209ec0910992))) (q (q (w 0x316438e805107ea 0x17c1228bf31796 0x1bc22c878b0202 0x37fc3c687a109d2) (w 0x2acc048800119f2 0x67600982530832 0x56c0488df30759 0x2acc0ce81051bfe)) (q (w 0x4c67c82530832 0x22c488419d8002 0x94c3d487a10117 0x40098cf908f6) (w 0x42c082819d0216 0x4c0008cf9033a 0x4c3578000820b 0x1c7402587cc8217))))) (q (q (q (q (w 0x133402f8dd51bca 0x1bc31486a50f16 0x1e843d286f3011a 0x106407e80010f52) (w 0x4c085810504a6 0x1b145ed88748097 0x11c427e8c1b0422 0x2e42748de512fe)) (q (w 0x2343368546811b 0x94c20c80fd0002 0x12c009810b020a 0x5343258458811b) (w 0x56c04687cd0192 0x1e74025810b020a 0x1c246a2404b8122 0x17c3c5871d048a))) (q (q (w 0x19543148035099a 0x1ea43d086f3034e 0x622046c2530002 0x414009808d0caa) (w 0x14da046c04b0216 0x4c12e87cd0576 0x4140008cd10096 0x4e048808d0216)) (q (w 0x17c23081b30e39 0x43d487a109a2 0xb43ce87cd0192 0xb4a025c2530122) (w 0x244009808d805a 0x23841b0410584a6 0x2dd433e410b9312 0x307a0c4c0130002)))) (q (q (q (w 0x2f34688419d827a 0x2efc5bb82fb137e 0x1a9a0d4c02d0862 0x156c15e8a37179a) (w 0x8fc0d482b70d56 0x19ac088804517ce 0x56c4458b75033a 0x2443ce87cd0192)) (q (w 0x112a0cec02d0216 0xf9467f8461106e 0x1e7401687cd0192 0x126c0eb41a98122) (w 0x181c13e82330372 0x2a2406282a10546 0x1a402e8d630e4a 0x6a4335811100c6))) (q (q (w 0x1994363819d0f16 0x69c23486a50cb2 0x3242a2815b0de6 0x42c048879d0f9a) (w 0x4c0828189005a 0x435782530002 0x16440ae86b68217 0x63c2688bf9039e)) (q (w 0x1f04230828f05c2 0x231c0d98a1119ca 0x1f34064800102b6 0x1bcc352804b0f3a) (w 0x5761298091005a 0xd9415b8875029d 0x13e44de83f9096a 0xada0a7c15b09fa)))))) (q (q (q (q (q (w 0x28ec34189f5096a 0x53c230844907fa 0x40ad888b02ba 0x4143ce87cd0192) (w 0xb408586f30d4a 0x22043c580910026 0x2e044f5415d8216 0x72c5fc8311091e)) (q (w 0x26b40c789b90cba 0x91444582630642 0x6260008dff0122 0x6243c582bb17a9) (w 0x414000815b02ba 0x94c06341058216 0x576347871c818f 0x12e427083ff13c5))) (q (q (w 0x34c1a7849900d6 0x1f0455686830222 0x1f340ad89bf1176 0x1bcc35886a5005a) (w 0x259c14a822e81a7 0x2dc41708591039e 0x3fc2ee804517ce 0x222c063815d01a6)) (q (w 0xb43e680c90002 0x41404880130f3a 0x2202009c10b04a6 0x4c3c540c78216) (w 0x222c0714013818e 0xaec5f28013048a 0x40ad810b0026 0x31e0b9875e8027)))) (q (q (q (w 0x10e422c8101170d 0x2dd404183d7020b 0x13ec27c887b0066 0x18e2085c001096a) (w 0x1e84087805f09a2 0x12d427c84610216 0x1e3412987a90002 0x15a448641118122)) (q (w 0x6e41978187077e 0x187c1338cdb0bae 0x9f4508871d00ae 0x246c0c882a1055e) (w 0x11bc22c80890206 0x69c33280330106 0x11b436984690d8e 0x2443c682530f52))) (q (q (w 0x311a02bc0130f56 0x2261218d1901b2 0x15c3d0805f0e3a 0x94c3d681110eaa) (w 0x19e422c40578026 0x43ce810b021e 0x4040ed41038122 0x1e74000808308b2)) (q (w 0x22c5ee410b8122 0x43c22c814d076a 0x1bcc314847b02b6 0x42c081805704a6) (w 0x15c0448b4e80af 0x24400982530216 0x10e403f815480af 0x13ec15b887b0e0a))))) (q (q (q (q (w 0x2624470830513ea 0x174a03fc15b16ea 0x284467282430556 0x1a0a044c62b0cca) (w 0x28fc1fe808914f2 0x69c27c84fb08c2 0xea044c6f30d4a 0x3640a7403b918e)) (q (w 0x12cc01d82b713ea 0x12c04484b1096a 0xb43e6879d00fe 0x244000815b00ae) (w 0x41423c404b8026 0x3944e28b69137e 0x12d42068bbf07ba 0xcc04880010f3a))) (q (q (w 0x45ba804880af 0x124072879c8093 0x12c3c580570122 0x4ec0bb87448093) (w 0x19f407b838d026a 0x94c009800102b6 0x1e7401687cd0192 0x1204197883f0122)) (q (w 0x2624470846113ea 0x12401687cd0f3a 0x12c3c580910002 0x126025878b1102) (w 0x13ec545836713ed 0x37fc1f589890692 0x4024801307c6 0x2b2409181a48097)))) (q (q (q (w 0x12425a8acd138a 0x15e009804b0002 0x104c5f282450bdd 0x1246ff815b0692) (w 0x12602b80010096 0x2d5a025c3e50149 0x2445b184070006 0x1204197804b01ae)) (q (w 0x2efc1ee84610f9a 0x4048879d0862 0xe00982530092 0x12e27480c909e9) (w 0x2443ce808308b1 0x15e00180490bba 0x383c4fa81710e7d 0xee41b6839f0906))) (q (q (w 0x118424c8481065e 0x56c1f28cff16d2 0x1f343ce80490bba 0x24401686f30d62) (w 0x3684109407f8002 0x1e2c24180d906da 0x21b42ad81350932 0x19ac15b8c970cfa)) (q (w 0x32437986b100fe 0x15c01687cd0f3a 0x2440ad80030bba 0x4c12980490002) (w 0x34141d6867e8007 0x244024815b14d2 0xbc3e640578002 0x1e740ad84e90192))))))) (q (q (q (q (q (q (w 0x2c52017c0010122 0xbc0b284c5148e 0xc024815b00ae 0x1a62017c6f30c52) (w 0x13443d78243101e 0x22043e084610f16 0x94c00180491a06 0xbc01687cd0192)) (q (w 0x15e00080910f3a 0x34a03fc15d13e5 0x15c03f869d1a1e 0xc0248001005e) (w 0x37c405a87cc805f 0x422c84e90192 0x1e74024802f0bba 0x223461e40578122))) (q (q (w 0x26f447c8c4109a6 0x12c32884f909fa 0x24422c865509d2 0x177400180130002) (w 0x2d3c02b8049005e 0x15e001809100ae 0xabc47a8d150541 0x20e5088ce50486)) (q (w 0x20c3c586971af5 0x3240d3866502b6 0x2443ce802d0f9a 0x23b45fc40838026) (w 0x223414782c10392 0x1e2c5088ce50486 0xc0418df10d46 0x40488057005e)))) (q (q (q (w 0x1ed42ba87c28107 0x1fc5f28c451b02 0x15c2368083056e 0x4c0ad8003005e) (w 0xa3c16040038092 0xc7c26487bf005f 0xfd41288d450642 0x11da02bcde50122)) (q (w 0x1314523407f87ba 0x572041c15b0bfa 0x2f543c58245008a 0x1fc041815f008b) (w 0x1e746f284e900ae 0x4048801302b6 0x2009c0030092 0x117a03fc0030576))) (q (q (w 0x10bc6c3843d0032 0x13e442d867b1836 0x2e402584e90f9a 0x177404884590a6e) (w 0x12400186af0026 0x1fc5a7807f0002 0x400186af0122 0x32415d80448033)) (q (w 0x6401687cd0f3a 0x4048815b0d5e 0x12400985dd0006 0x1c430c862e8003) (w 0x40400089308007 0x6612180ee8027 0x2dea022c0010f01 0x8b4211893f037a))))) (q (q (q (q (w 0x126048821d0486 0x140449c85250ef1 0x11a4363878b1aae 0x24fc024832f0002) (w 0x26344aa893e8093 0xcc024804b82da 0x26b40de818e8093 0x90c11681e90846)) (q (w 0x247c0044071843a 0x1fe18184cb07c2 0x66415082af1419 0x323409c8a630fde) (w 0x1ebc29584cf04ba 0x69c33280710f16 0x25405c80490026 0x126022816b02da))) (q (q (w 0x743d1882f062d 0x1e9c49080d10ce6 0xc746ba88d88107 0xb841438ce9063e) (w 0x1434041868b0c1a 0x643c587f50122 0x17640b680990066 0x8ea041c16b0252)) (q (w 0x34433988dd0f46 0x133c34587a71242 0x1140b6816b0106 0x4c01980190f16) (w 0x2222041c0490fea 0x646728bef051e 0x1ab200cc78b0846 0x63c5bb82fd180e)))) (q (q (q (w 0x93412482e10f5a 0x226190831d04a2 0x21844d18c070c81 0x6643d483db0012) (w 0x1e9404482af0542 0x1bfc0d386650f4e 0x2e400c87f506fa 0x2260b6816b012a)) (q (w 0x1534283820515d1 0xc0c9803909be 0x8d411884a1001e 0x95c12f82e1063e) (w 0x1a2c0ec85f90c1a 0x1140b680b90112 0xebc00080830032 0x69c31586650cb2))) (q (q (w 0x4c03a846d0da6 0x1232001c0490fea 0xcc025400f80f2 0x20e4712896a8027) (w 0x20bc179401982d6 0x7406f87390f9a 0xe6490883b02da 0xb8418f82310af1)) (q (w 0x1bcc42b80390c1a 0x643c581a70cb2 0x133c08080330026 0x215c01c816a8093) (w 0x337c18e40398de6 0xfcc08082e102d2 0x1e9a025c2610d16 0x18ac332804b0072)))))) (q (q (q (q (q (w 0x643c587f5034e 0x5aa01cc0330026 0xe400987f50092 0x1eba01cc7e7008a) (w 0x4040b680b90a56 0xfec0b4404982d6 0xa8c15780b9063a 0x332a03ac2611766)) (q (w 0x199403cc0750122 0x20e3c587af034e 0x1eba044c0490089 0x542045c7f50096) (w 0x138c0d182911046 0x283c181811511b2 0x20ec5e88be7003a 0x5b42ec80090272))) (q (q (w 0x5ac41c888b03e2 0x227a05ac4cf0122 0x310c50785f315ba 0x12341c380bd0932) (w 0x35e6b5872c81a7 0x15cc0518d310c01 0xf0406b8a270412 0x2d43f3825d01a6)) (q (w 0x22402280390006 0x1fe426a872c816b 0x1bcc42b87db0ffe 0x171c0c2856e81a7) (w 0x11941e883d909e6 0x1cb420f848d08c6 0x1bcc42b885d0ffe 0x34c2c5837d0dfe)))) (q (q (q (w 0x1f3405a87e70a8a 0x22401c800304ba 0x5ac3298018816b 0xa8469f813881a7) (w 0x5b456c80b9012a 0x69c3328cc902d6 0xe412e80d30f16 0x133c04480b5008a)) (q (w 0x10400c40d78112 0x1cb2020c16b1a12 0x19646a1885d001e 0x1fd43d787ef034e) (w 0x1f9c04880410f16 0x5ac058831e801f 0x2c60ec84a10462 0x22405a84cf001d))) (q (q (w 0x35c0018039008a 0x3e5a980088007 0x1c643be84d50f05 0x7c400440398eea) (w 0x91407140b59072 0x28cc4388b3881af 0x36641c8e030012 0x2d41228bd102d9)) (q (w 0x73c32640e38122 0x1ea466a81bb059a 0x2e427f40e58fa6 0xc63440ef82d2) (w 0x24443e82d28007 0x6340fa40f7808a 0x6640dd41038616 0x3e0078c42820b))))) (q (q (q (q (w 0x135c128883b0bdd 0xe24223410b922e 0x164a087c007025a 0x36343ed411182a6) (w 0x48e4088b66822b 0x1e2a096ca3d0a55 0xe4c3e6413581ae 0x28c372413b84ba)) (q (w 0x53e00187c0829b 0x54650782bf09c5 0x1a542a285770275 0x1bcc42b83c90f5e) (w 0x21cc0a8818e8277 0x245c0a941518be6 0x126409d876702a2 0x145c3f787f901d2))) (q (q (w 0x1140448003029e 0x133c3f386f310ae 0x534104413b8112 0x34c200fc01f019e) (w 0x3f40518c2b14b2 0x16a00fc573003e 0x7c40cf800f01c2 0x11ec12e84cf0122)) (q (w 0x9042128aa880b7 0x1b04007864f083e 0x358428085091022 0xccc641805b0f16) (w 0x1a9423d825d0a8a 0x1fbc23486c70de6 0x1bcc42b810b0f82 0x11412e87cd099e)))) (q (q (q (w 0xc044813b003e 0x1404091400f8fce 0x16e3c581031ac2 0x33e07082f7144d) (w 0x33c0cf805b0fdd 0x1b1c37988570f82 0x7c00787e708d2 0x4ec267825d0f9a)) (q (w 0x3e02280890006 0x7e1228d2b033d 0x8c402140cf8f16 0x2dbc3c580fd860e) (w 0x310c04888f916da 0x21cc19e8517031e 0x1bcc42b85930932 0x3c001825d099e))) (q (q (w 0x9461241238112 0x48e09187e6804b 0x1f0c6e4859b0ead 0x1e843e18d8b122e) (w 0xcc453e413b8006 0x167c1e1811d036e 0x118c3ff8d67151e 0x215c35283870ff2)) (q (w 0x12641be86e30de6 0xf2448b8dca823b 0x9743e68593023a 0x215c37f87810276) (w 0x1fd400086f306fa 0x22400781230006 0x1bcc42b8110823b 0x48c001811d0277)))))))) (q (q (q (q (q (q (q (w 0x664058411d8fce 0x30f20a6c78b0247 0x266a0a7c8c501c2 0x12646df89e5064e) (w 0xe1c20f83fd0782 0x1f040a78c43164a 0x9743e686f30d4a 0x18320a8c4cf0122)) (q (w 0x1ebc17080b1020a 0x17cc271878b0bbe 0x107c1e0849904c6 0x53c12e8c43070e) (w 0x1fd40488151008a 0x42c2af4105899e 0x97442b87cd0006 0x41402283730de6))) (q (q (w 0x224007811d0fce 0x104c1e5410b8006 0x1bcc42b868510a6 0x11f44794151808a) (w 0x3314058860d164a 0xa3c07582c10f16 0x2adc1e0841f05c2 0x179c6218a9d04a2)) (q (w 0x1ebc3e086cd0796 0x24437986a510ae 0x54e3e687e70fea 0x1ffc3ed82dd0ecd) (w 0x1ebc358862b0dfe 0x54c37981a706fa 0x41402287f502a2 0x3c08e810b0fce)))) (q (q (q (w 0x2443ce80890006 0xc3420483868007 0x1e2a007c6f310ae 0x3c462141059742) (w 0x42e6f88c0481e3 0x114048885305a5 0x12cc20a84f8823b 0x283c26484dc82a3)) (q (w 0x1ebc134812c82a7 0x11408e815302a2 0x97408ec09105a6 0x54636180b4825b) (w 0x4c09e8c8d038d 0x56e096811d008a 0x271c2168133091d 0x9cc4fa832d19ce))) (q (q (w 0x27144248129037e 0x24425983a909f2 0x4ce04881508253 0x314036c06d0c0d) (w 0x6646b087af00ce 0x1b1c3e081330f16 0x15140d384690cca 0x4f43f781338f9a)) (q (w 0x114096815b0252 0x4a6001811d823a 0x1d2096c6490719 0x18ac332804b19c2) (w 0x1e2c3d7815d834e 0x114096804102bf 0x114c05241658122 0x2960b2886d0c6e))))) (q (q (q (q (w 0x30dc3c5815d0215 0x59602280a51b56 0x1ebc03a81f917c5 0x114a0b4c1a70cca) (w 0x30b43f541778686 0x1f4c0dd87b9030b 0x5dc24c81690f52 0x29437986b10d0a)) (q (w 0x1d820b4c0450c92 0x36cc24c8109007a 0x2c9423087af09f2 0x1f343e087db080a) (w 0x1a94324816502d2 0xf605280910de6 0xcb41d384110bfd 0x2ca427c89c51106))) (q (q (w 0x972084c4890966 0xf342774165807a 0x184058814682d3 0x244622878b0216) (w 0x15459b40619be2 0x42e398873f0e2a 0x11343ed80550e59 0xccc3fa810b017e)) (q (w 0x1f4c0dd818480ab 0xfc4015818e8217 0x271424c810b00aa 0xc043d7832d069e) (w 0x1842ef89bf0f82 0x4240b287cd0057 0xf4244833d15d6 0x1a5435286b1014a)))) (q (q (q (w 0xc02281290de6 0x12ac214837a80ab 0xb9c1e684d107ee 0x1ffc3b3872d017e) (w 0xccc24c874b0ff2 0x2ab43e08683069e 0x151401d88db137e 0x1a543e686d508f6)) (q (w 0x1ebc1be86ff0de6 0x11400980f704ba 0x134406586068077 0x1f0423080671ac2) (w 0x6640628a770366 0x1f342a2803b0f16 0x11a436381a70cca 0x4c07b825d0f5e))) (q (q (w 0x15401dc7ef008a 0x1d43d740618006 0xbec0ac40cb8332 0x2f445f3804f065a) (w 0x197c0a88b1902da 0x1c405a888b03e2 0x114041804f8122 0x20e066800880e3)) (q (w 0x28dc5858475087a 0x10c42ad86ab069a 0x20b207bcb751076 0x8dc05f81d7094e) (w 0x1fe4396874b0a66 0x1ebc49c8519066a 0x69c33286590332 0x1fbc094c4690d8e)))))) (q (q (q (q (q (w 0x51e17081410a02 0x1f345ba80f7135e 0x1e2c081807104ba 0x1840018045009e) (w 0xd641fc407180aa 0x13e44de84fd0d22 0x35606a847110aa 0x1ebc3ff84f10fb5)) (q (w 0x59634281598ece 0x18ac37986b1008a 0x5de1be86ff034e 0x6bc3d781f9045d) (w 0x61604888f91076 0x7e42c4838b0ab9 0x7c40c287af137e 0x61602280911116))) (q (q (w 0x1fbc0c280cb0f15 0x69c332804502ee 0x3d20bbc25d0197 0x2cec066818f0156) (w 0x3fc0d780090d56 0x7c444588f91076 0xdbc1d940ab8122 0x1d2c3ed83cd017e)) (q (w 0x2ab41a787f90e5a 0x14740c8819b1676 0x14043f780f58666 0x2ac4df87c110b2) (w 0x1a9434a80451116 0x1f3423486c70de6 0x154030807102ee 0x16c3e040ff8006)))) (q (q (q (w 0x11a4363804500b7 0x3920c2c1770f9a 0x1ac459f8d050932 0x1bfc0d3862b0de6) (w 0x1ee43f88d9b06fa 0x3fc3c5818501cb 0x1c4001805500c2 0x14042c48580830f)) (q (w 0x4cc6b08a630c1e 0x11a4363809114ee 0x1f343e08045137e 0x1e2c08181870fde) (w 0x1c4065817701fe 0x1540308003008a 0x1e0400c815e80c3 0x9fc2ad40718002))) (q (q (w 0x66405887f48197 0x3354057816a8163 0x1ebc05887eb0fe2 0x11406986d50f16) (w 0x1fba038c03300e2 0x1043c587af0162 0x1c60488071008a 0x2be00088db0f01)) (q (w 0x1fe43ff849d0e59 0x3fe121878a81a7 0x17bc11880d30162 0x1ebc3e087f50daa) (w 0x2bc00080710f02 0x147c35940af8fde 0x5f408c825d0ce6 0x35606a847110aa))))) (q (q (q (q (w 0x3340798a1b0271 0x28440b58d050486 0x4543d740cd82da 0x3ce3e687f50a06) (w 0x2416e8a610ec5 0x20e43d687d70ff6 0x1f6c0b4872c8233 0x3343fa81190f82)) (q (w 0x18ac37986b11076 0x1f341be86ff034e 0x336000878101aa 0x1e2c06ac0b10f5d) (w 0x43c080af019a 0x343c3c540cd80e2 0x1fc416e88ad0ebe 0x1fb43e987b90fd6))) (q (q (w 0x1bcc35880cd0f52 0xdf437f81a70c56 0x2bc038846d0da6 0x1bcc3588164819b) (w 0xdf437f81a70c56 0x46407987ee8233 0x43c0846911d2 0xba079c25d015e)) (q (w 0x2445088ce50f0a 0x1c145308c70805f 0x2ab406986ab0462 0x43c080af005e) (w 0x33403887c10fea 0x1e043fa814d01e6 0x63f787af0002 0xbe02a800300c2)))) (q (q (q (w 0x2b3c56083e91335 0x1ce202ac5730cf6 0x1e84268814f017e 0x231406b878b0162) (w 0x110424c8ac880c3 0x25c409e85630216 0x1f4c3dc87eb02ba 0x35c3c580610f52)) (q (w 0x1bcc23686b10da6 0xd2419f84610f9a 0x154022867b042a 0x18601788c50006) (w 0xaec6ff831518f9 0x84442985ee815f 0x317c20c83ef168a 0x2c656683a504ba))) (q (q (w 0x2c4363805b0f99 0x7c35780af08d2 0x7c3c58ab100b7 0xc02282bb0d5e) (w 0x3f200fc061005e 0x245c3c585ef0826 0x1143578dff062a 0x2e243c540af8122)) (q (w 0x18ac0708de5033e 0x67a058c0af034e 0x2c406a878b0652 0x35c63640b1808a) (w 0x1d7c02b88c30e4a 0x1fac3f887d305ba 0x2bc05887a90f72 0xdf4358862b0dfe))))))) (q (q (q (q (q (q (w 0x15e35786f3034e 0x1840178003003e 0xbe0a984e4803f 0x1862f0801310da) (w 0x1652057c43102b1 0x26bc3ed82e10226 0x65c28286c1015e 0x23a43d78075022a)) (q (w 0x1ac4332862b0dfe 0x1bcc0d3837d08d2 0x18406c878b0f9a 0x144c0098b750bc2) (w 0x1eba030c4cf0a8a 0x180c08082e10b2a 0x133c2598849086e 0x34401380b68163))) (q (q (w 0x2462083f9122e 0x2d4c46389f50e92 0xd3c2e1856c804f 0x12644d083f70b36) (w 0xfb442482b30562 0x163c17380bf0202 0x9843fc87ff0e96 0x1f341be86ff0f5e)) (q (w 0x43c01389170ece 0x133c2f080b10a16 0x7e45b3402780c2 0x1ebc08a85011022) (w 0x11a447485e10f9a 0x9e267802700c2 0x1e2a058c1ef0f15 0x9143c540b78356)))) (q (q (q (w 0x33610e81f6817f 0x1e2a069c1ed0f15 0x8943c540d5847e 0x36611c878a81af) (w 0x1e2a079c96b0f15 0x25943c540fd92c6 0x43e10e87128217 0x1e2a089c21d1031)) (q (w 0x146c3c5411596ae 0x4ce5f3878a8233 0x1e2a09ec7850f15 0x20ac3c5414d8ed6) (w 0x5665e8878a82a7 0x1e2a0aec1c10f15 0x346c3c5415f8342 0x5a610e820882cb))) (q (q (w 0x1e2a0bbc88d0f15 0x16dc3c541878b6a 0x64e10e89008313 0x1e2a0cbc21d18f1) (w 0x23e43c5419b919a 0x686650878a833b 0x1e2a0d1c21d1c35 0x2ffc3c541a5992a)) (q (w 0x6ae539878a8353 0x1e2a0d7c23d0f15 0x33d43c541b59a12 0x6e658b878a836f) (w 0x26ba0ddcc330f15 0x87414e41bd843a 0x7066fb878a837f 0x1e2a0e3c24b0f15))))) (q (q (q (q (w 0x87429d4017802e 0x72e599878a8393 0x1e2a0e8cc930f15 0x7c43c541d584e2) (w 0x16602c878a83af 0x1e2a075c0eb0f15 0x27343c540dd81ba 0x76e68c878a83b3)) (q (w 0x40a0eec88b0f15 0x643c54103843a 0x2d605a878a8033 0x1e2a020c0410f15) (w 0x67c3c540e381c6 0x5460a8878a833f 0x1e2a027c04f0f15 0x3d43c540ab8156))) (q (q (w 0x61610e818481eb 0x10ea0f0c02d0f99 0x2442ec8b7705a6 0x5442ab82fb005a) (w 0x36a4099893f077e 0x20ec00d8159003a 0x20e421a80b502da 0x54602280030122)) (q (w 0x20ec0b68c8d0105 0x1fc09c4083805a 0x5ac0b68c8d012a 0xc0c39e407f8026) (w 0x1fc3f38083037a 0x1ebc0cc8075005a 0x1140a881a70cca 0xabc64d40838006)))) (q (q (q (w 0x2e404a82a10272 0x4c0b5816d191a 0x2dac0c0875e8273 0x1f7c03f81830e4a) (w 0xb4048808305a6 0x4a203fc003008a 0x6f417081410a02 0x32340cc81390d52)) (q (w 0x199403f8103005a 0x7840228151034e 0xc3a03fc7ef0006 0x25400484d101a2) (w 0x7840b5816d0172 0x19c0368d608107 0x66406284690d8e 0x199403c81a70cca))) (q (q (w 0x75c0414067834e 0x2443d787c100ce 0xc0f08545008a 0x1e63f7807f00db) (w 0x30ac3758a251a61 0xb4c07181690146 0x114001802d0122 0x524184407f80f2)) (q (w 0x26b404085a10432 0x5ac1f38251153a 0x45c0c087668103 0x20e41d80090e5a) (w 0x2aac1ef80770e59 0x3234041802d1886 0xdf435c8081005a 0x1fc02280790026)))))) (q (q (q (q (q (w 0x1fbc03687e70006 0x104019801880db 0x1de07f86128083 0x2fc0cf80eb0c85) (w 0x4f446d82c080f3 0x24407f8423135a 0x1fc46d837080ff 0xc022806d0fce)) (q (w 0x2065fa873c80ff 0x1f9c041c4c303c1 0x10603f80910082 0x1b40018177026a) (w 0x1e4020407f808a 0xc022806d00fe 0x11409187ae8007 0x1fbc03687f50006))) (q (q (w 0x10602484ce8007 0x12ba001c0450006 0xc3ce40499886 0x9c02240038122) (w 0xc3578003003e 0x12c079816a80db 0x18ac03a81910fea 0x11403681a70cca)) (q (w 0x1b600f87af099e 0x1d600c8a6109c9 0xc19f802702b5 0x51c0de4027808a) (w 0x2dd401686af01ee 0x13c08181e1004e 0x1b402280030026 0x4c35780608027)))) (q (q (q (w 0xa009c0450006 0x12c3fa402780e2 0x29404584ce809f 0xb4096886d00ea) (w 0x4c0d3862b0cca 0x186022806d0006 0xcc267804f0031 0x1140d3862b0cca)) (q (w 0x660098061004e 0x1fd402580af00e9 0x1ac41be86ff005a 0x69c31586650de6) (w 0x11403680030026 0x133c3d7801900c2 0x4e0098061004e 0xa00cc11d0005))) (q (q (w 0x392013c0190076 0x9c00180ab030a 0xee00980450032 0x216428080f50fdd) (w 0x1bcc352869503ba 0x1f040168003137e 0x78423486c70026 0x19c3f7404b803e)) (q (w 0x1ebc01d87c10096 0x1142a28013004e 0x6600c801f03c2 0x33c02d82bb1561) (w 0xc009801900aa 0x660228041008a 0x122408484c70055 0x4c022803d067a))))) (q (q (q (q (w 0x1bcc35886a50d2a 0xb400180910032 0xba009c01f03c2 0x4c1a48045029e) (w 0x4e00f802d0006 0xc00c80570001 0x1e7404484cf0026 0x88415140018122)) (q (w 0x4e20d87ec8007 0x12cc2d482b913c9 0xcbc56d880a8033 0x7e4958c2f0776) (w 0x9e368848d0fcd 0x2015c2c30001 0x89c4a3402f83b2 0xbc00285110916))) (q (q (w 0x106405885610372 0x122c113402f8002 0x455d89470136 0x412e814a8077) (w 0x106085818e807b 0x405884eb0c16 0x1582017c091005e 0x70c000403b8076)) (q (w 0x26142de87ca808b 0x3fc06b81ab0f02 0x1f9c0f28661184e 0x40a5802d05e2) (w 0x13e2e786e68097 0x12c13c8947170a 0x1242025c00105e2 0x1d441df85830916)))) (q (q (q (w 0x154c00485d1068a 0x79416a81310dce 0x12a02ac00101a6 0xaa43ff4057805e) (w 0x1fe40e7805b8fde 0x5d43c040618fea 0x16e02d87f880cf 0x200bc0170001)) (q (w 0x359c074406d8fb2 0x1d9c03387c10ff2 0x1ae43f3801700da 0xbc02b806106fa) (w 0x1c6099861280af 0xb7c08c863113a9 0x1e0a03ac001168e 0x9ac00040798552))) (q (q (w 0x226136800080ff 0x2045c2eb0001 0x7ac000409585ea 0x2960f980008147) (w 0x2055c0b10001 0x4c400040af8516 0x31609280008163 0x2067c12f0001)) (q (w 0xb5c00040d18256 0x396090800081c7 0x2075c11b0001 0x47c00040f385de) (w 0x3de16c800081eb 0x2081c2db0001 0x794000410985be 0x34e06980008217))))))))) (q (q (q (q (q (q (q (q (w 0x208bc2f10001 0xb44000411b85da 0x47e16a8000823b 0x2090c8a90001) (w 0x26d4000412391fa 0x4a65468000824b 0x2087c10f0001 0x2e14000412b92b6)) (q (w 0x4be5db8000825b 0x208cc1190001 0xac0ef41319576 0x4e644a8000826b) (w 0x209ec9c10001 0x54c0004147829a 0x5365fb80008293 0x20a7cca70001))) (q (q (w 0x1b740004151996a 0x5666da800082a7 0x20adc1870001 0x281c00041698312) (w 0x6060c9800082ef 0x20c1c5cb0001 0x66c00041858b9a 0x62647b8000830f)) (q (w 0x20c8c9f90001 0x295c00041939bc6 0x67e2d380008337 0x20d0c1a10001) (w 0x160c00041a38346 0x70e64280008357 0x20ebc5110001 0x16e400041d991a6)))) (q (q (q (w 0x77e13c800083bb 0x20f2c5f70001 0x182400041e99bf6 0x7b6305800083d7) (w 0x20f7ccdd0001 0x6dc00041f1914e 0x6e60dc8000836f 0x20f9c5f10001)) (q (w 0x6ec00041f59bfa 0x52e0a580008377 0x20dfc1bf0001 0x2d1c00041c7838e) (w 0x7260e4800083ef 0x78a0e5c1cb0001 0x74400041e38056 0x7560ea800083a3))) (q (q (w 0x20fcc8ff0001 0xbe4000405980b2 0x81636f80008403 0x206ec0dd0001) (w 0xac061400186b6 0xae01580348187 0x2140438c230b65 0x4cc0af40358182)) (q (w 0x56c0f58169010b 0x772043c0c501e6 0x2be0e580af0626 0x7ac0c780d502be) (w 0x1e020adc0d30216 0x9743e6879d0d02 0x1ffa0afc15b0202 0x57a0b4c7f51172))))) (q (q (q (q (w 0xbc28681a71052 0x7b4038415f80ae 0x57c0eec05700e3 0x2e3408f868882bf) (w 0x15c286808702b6 0x7743f3802f02be 0x574477402f8122 0x21e0d2818e80af)) (q (w 0x1fba0afc0bf0b0d 0x59413b41a59b2e 0x3740cf802e82cb 0x1fc2a9402f805e) (w 0x341c6ad419f823a 0x826022804a83bb 0x18620c81b900c1 0xaa43cf42098412))) (q (q (w 0x8240e3420d8f2e 0x1ce06080728413 0x31da060c2090079 0x354108c1dd04ba) (w 0x6dc01781eb031e 0x71c10480ab0216 0xbc060813a8413 0x2ac04180c18412)) (q (w 0x59a041c209005e 0x64c09e8b8d03ce 0x20e04180c103ee 0x3060e780ab0511) (w 0x12a041c0830fcd 0x1e6a030c0610156 0x18401e413b8536 0x4ee09d877c82cf)))) (q (q (q (w 0xdd426a800d00e5 0x5a43ff87db08b2 0xebc3fa87810f3a 0x1b5c1be86b9039e) (w 0x18409d816708fe 0x40405581a71052 0x1a4a030c02f0106 0x10041038c7701fe)) (q (w 0xb40558781108a 0x6dc041802f00c2 0x312c3c74061802e 0x1ef2039c7970f26) (w 0x4ee3f687d71896 0x3a20b3c93d028d 0x12c3fc87c110ba 0x10640b3837d0d72))) (q (q (w 0x12e017808300c2 0x20e096804f01ed 0xdf435c803d0221 0x12e0258061005e) (w 0x130c016814b03e5 0xbc030804b03c2 0x4640a3402f8fce 0x15ec061404b82ce)) (q (w 0x30e6e9866e80c3 0x102074c53f0f69 0x7cc05585730322 0x12a07bc02f03a2) (w 0x3dc06e404b8832 0x254020402f805e 0x2fc02b815e8083 0x2f24281806080af)))))) (q (q (q (q (q (w 0x11fc36b87f10fee 0x244017406180ca 0x39407a8008805f 0x282458383bc80cb) (w 0x2d8c49a8c76812b 0xb4a072c1f9036e 0x71a07bc02f03f2 0x33c022850d02b6)) (q (w 0x5b207bc02f01ee 0x4b605581150376 0xe843024147805e 0x7e41dd8a7f071e) (w 0x77462b8db718ae 0x1ffa0adc1f918ee 0xf0435887db009a 0x3ac08080bd0de6))) (q (q (w 0x740b7811f02b6 0x6d45b181f918ee 0xbc07b8147036e 0x814017401d8fce) (w 0x1ae406e8110809b 0x51c00e804d06fa 0xba00ec7e701ee 0x6ec05a404d82d6)) (q (w 0xc402440b581ca 0x7e4090883b0036 0x2d40b680eb0da2 0x3443e2808102da) (w 0x81407b804d01d6 0x5b200dc02f003a 0x6c3f3401d816a 0x20ec39f401b8122)))) (q (q (q (w 0x70c4358d2c805f 0x4540e582d30036 0x55c43584928063 0x2b8c6798345077a) (w 0xc600d803105a6 0x2ac0e5841713a9 0x1340228074809b 0x13601882d30232)) (q (w 0x1d625982970929 0x3602040c085031d 0x30c00d87810366 0x6c2078075039e) (w 0x2ac20e89d5089e 0x14018811903ae 0x35c0104085809a 0x279c4fb8aa106d6))) (q (q (w 0x2144dc8c291342 0x42c22d844f08ae 0x10744ea840f00ea 0x140eb81190156) (w 0x8600d8031009a 0x14340e380d3015d 0x202018c021008a 0xc4085804d83d6)) (q (w 0x282010c1c70042 0x297c302843f023a 0x1144690832b0356 0x101c437845708ba) (w 0x11416980d318ae 0x21ba018c0210036 0x16fc61083bd0676 0xd14203407587c6))))) (q (q (q (q (w 0xb4c03a80310396 0xc600d8021008a 0xab2042c19f03e1 0x63c0d7845f191e) (w 0x7c403f809f1732 0x2142df82d3133a 0x42c00d80450396 0x16ec027408581a6)) (q (w 0x544043404f83e2 0x1402781650216 0x42c0228031010a 0x35465c8d5a800b) (w 0x1de403c877a8063 0xc6018818e809f 0x1e6081810b0116 0x21618d8c0d1ab5))) (q (q (w 0x1f4c3ee82a90fa9 0x63c06a8084810f 0x72c03c807f023a 0xeb453a407f8216) (w 0x22c5b8409f8f9a 0x27c057c1330143 0x774203832f068a 0x11437986a500fe)) (q (w 0x2d2203fc0d30042 0x3cc3a587671aa2 0x18a40ed808503de 0x13c03f80c30de6) (w 0x73c00287f9010e 0x3602042c021008a 0x1fc061808501fe 0x73c00287f9009e)))) (q (q (q (w 0x15c43924085808a 0x1ac3e4805f00c2 0x212030c47f0dae 0x114002810b00ae) (w 0x22c091831a80d7 0x21c3eb40818102 0x2060858080810b 0x3fc3e480610275)) (q (w 0x30c23f86d70102 0x1143c081cf010a 0x1dc4625877480c3 0x182040c7790ef6) (w 0x1403f806b00ae 0x71c01080450216 0x34c0558210800b 0x17c0ed8716808b))) (q (q (w 0x3a422c81070f82 0x3cc12e87cd075a 0x2db4022878103aa 0x42c0f5818f01aa) (w 0x140268021000a 0x6aa002c1c70216 0x12cc30280550756 0x1e6a010c11f0156)) (q (w 0x117a022c799041a 0x1f34238834502ae 0x116405c868109d2 0x1df2026c6f30c52) (w 0x114026804f809e 0x6c05881cb0042 0x2ac0e780050202 0x315c22886628043))))))) (q (q (q (q (q (q (w 0xb4c06980ab16c6 0x6c37385530ba2 0x2ac002811f0216 0x2dc437440218042) (w 0x47c080845909d2 0x13c0e780ab008a 0x2ac0e780050042 0xb4c03a81448043)) (q (w 0x86055801b0042 0x2b841fe81a50b59 0x1b9c30285c10356 0x13623488e90966) (w 0x1ca439382a90e49 0x13a446380559b5e 0x30c027845900be 0x15a026c04d008a))) (q (q (w 0x6c02682d30032 0x47c08581cf0202 0x660558021000a 0x1e62030c09d0a69) (w 0x62c07d406b80e6 0x154c6f8829900c2 0x18623886e70cc2 0x2cfc6b881370695)) (q (w 0x17c02a847114d2 0x12943e680610186 0x2e437986b10c52 0x40422c806b09d2) (w 0x15623f86d70102 0x1f3402a821500ad 0x1b5c00c8081094a 0x1bcc23f86290d62)))) (q (q (q (w 0x2ac085811f0042 0x14080801b039e 0x8620c803a8033 0x16641698ceb09ed) (w 0x122c01081b90382 0x6c2b081a10c26 0x6400b40218832 0x32c4045818e8077)) (q (w 0x13a43e6847100ab 0x15e3ce80fd0d02 0x50c09f8a83014d 0x18cc0fd81fd0f3a) (w 0x13401b8615026a 0x15c0c2818d04f6 0x6c22c8035001a 0x18a41be86350202))) (q (q (w 0xec23488e90de6 0x3143b380190042 0x640828781000a 0xde08d80548043) (w 0xdc2748b710309 0x11643e684e908e2 0x40400d84a50f3a 0x1ac43148019000a)) (q (w 0x8401d804b0de6 0x1a043ce40198f02 0x18a412e87cd0202 0x1400c87810de6) (w 0xb41698070800b 0x1200cc0ab000a 0x46c0184021811a 0xc601081eb03ca))))) (q (q (q (q (w 0x1a2401bc0af056d 0xee062811f063e 0xadc4df852102a9 0xc745b882930522) (w 0x38c08f86890dd2 0x802025c02d0216 0x364309404d8266 0x13415b819d031e)) (q (w 0x6c02581ed00ee 0x8400c850d000a 0x660c480058062 0x7600c801d0009) (w 0x12010c12d0009 0x20ec090403182d6 0x17aa026c0050097 0x56407f8c25002a))) (q (q (w 0x8143558aad02da 0x6400d804d03f2 0xc406880eb003a 0x24401080dd000a) (w 0x360068458800b 0x1f6c3ce84050c79 0x5742a140198f9a 0xd1c1de852d06c6)) (q (w 0x1e4084401b816e 0x7408e8e20803b 0x11543ce401d838e 0x142f087cd0f02) (w 0xada010c01d0202 0x1f9c5ba831d10ea 0x3d43b380670216 0x47c002801b0396)))) (q (q (q (w 0x108a00dc0ab053e 0x58439f872110ea 0x784085817b02f2 0x30e40d6809e8063) (w 0xc7406b80d510ea 0x42c01880c1063e 0x176c055802d053e 0x1a9435880010076)) (q (w 0x840f0801b0de6 0x7408f8101000a 0x2ac06e401b8156 0x6e00284cf0036) (w 0x53c6d48529077d 0x77c0204021830e 0x6a40a980650042 0xc600d801d000a))) (q (q (w 0xc40a085271b51 0x6a40a980650042 0x8600d801d000a 0x140d481530039) (w 0x149c0a440318036 0x74010803102ce 0x6c00b4021800a 0x142528908802f)) (q (w 0x18a4018801d0202 0x8400b86f30d62 0xec2ed89088077 0xc400b86f30d62) (w 0x7408080050042 0x2fc00d8612802f 0x5345bb4017802e 0xda00ec6130266)))))) (q (q (q (q (q (w 0x6c00e861301fe 0x178c00284cf002e 0x1640024017800a 0x45c7104005802e) (w 0x41c4ff401783e2 0xe8c5158d550fb6 0x12341e083bb06da 0x1e043f386d102ea)) (q (w 0x6e37986b10ece 0x32c200eca710fb5 0xb4c010c01d08e2 0x1bcc314801b0063) (w 0x49c0cd8009031e 0x1420c80a50146 0x9a00dc277002e 0xcc01683c10042))) (q (q (w 0x6040cb818f195a 0x1bcc31480f30236 0x1413b801b0206 0x2b4047401b802e) (w 0x118400e88750052 0x1e043f38175001e 0x1bcc31480a3031e 0xe7c092402181e6)) (q (w 0xf945b48a51097a 0x2c9c07987670042 0xc92010c6e90832 0x3b450a85c30732) (w 0x353431f83c506ae 0x9c007801d0fb6 0x1e0445887e70da2 0x3cc6aa876710ae)))) (q (q (q (w 0xdf437f86f30c52 0x18a4079803105c2 0x3884081400f8de6 0x2c9c0c78021001e) (w 0x1ba2007c4190146 0x1c00780cd0416 0x3e00b80050036 0x63c052824d0049)) (q (w 0x294004819b0146 0x9dc002800f17aa 0x13c03780c28037 0x73c002801b0043) (w 0x1ba200dc00f002e 0x1c705402581e6 0x2f54051818f049a 0x14007801b004a))) (q (q (w 0x73c002800f0042 0x1064097400f802e 0x1ffa00bc00f0262 0xdf437f87f51322) (w 0x43c09584990037 0x8600287f905c2 0x6a012c2bf124d 0x841708b750da2)) (q (w 0x4c43fc8193030a 0x333400781d7002e 0x9400e401b800a 0x63c0d18093012e) (w 0x64c09e81d70212 0x6c66686f30c52 0x3e0078005002e 0x5e2a5820f0aa5))))) (q (q (q (q (w 0x6e0ff864503c5 0x9dc66380070199 0x7c408b859718a2 0x1e00780050262) (w 0x37740c781cd007d 0x1cb40f48ccf07ce 0x76440818f049e 0x10640ec800500ba)) (q (w 0x1cb2010c781001e 0x1bc02e87c11a6a 0x6640d285190a5e 0x96002847f0d92) (w 0x1c9451783e71229 0x94037805d0f72 0x843ce8781000a 0xc72003c007001e))) (q (q (w 0x2cc4416400f8116 0x3a010c47f0cae 0x368a003c0070246 0x3e0c681c9051a) (w 0x1282012c3550045 0xf9c67d40278332 0x65448540299bba 0x73c0a6831c8063)) (q (w 0xde002808b004e 0x2ec39d80290e29 0xa843c0806f00ba 0xc6c1578183057a) (w 0x11a431280370462 0x22c00280310332 0xf9c58285408053 0x1e3c02e871b1a6a)))) (q (q (q (w 0x14014876d00de 0x76400e40298316 0x1402e84190052 0x2cc07c401d8f02) (w 0xdfc32d82bd08e6 0xa63dc87250e86 0x82018c2bd0e95 0x22c0c68c89039e)) (q (w 0x2ec3e680290062 0x17403784190d02 0x1bcc31484590172 0x140038101003a) (w 0x1f7a010c7810f3a 0x120c4ff849902fa 0xdfc3e98a8506da 0x1fc43dc8725024e))) (q (q (w 0xc6c15f874a8053 0x28c0c780270462 0x502018c185039e 0xa420c8031023e) (w 0x106434080bb0f9a 0x1164358806f0042 0x74379862900ba 0x8600280070202)) (q (w 0x27fc24c8b690f29 0x1e4c542836d0906 0x1e3c38d812706fe 0x1ac402e80210f3e) (w 0x40420c86f300de 0x1e04002801d000e 0x1584507814e803b 0x9a010c1170306)))))))) (q (q (q (q (q (q (w 0x45c01081cf152a 0x10643e681c51216 0x1c08084590192 0x1cea010c005003a) (w 0x174010871f0d42 0x1403784590176 0x1e0400e80070202 0x1a04485401d8f3a)) (q (w 0x8608086f30c52 0xcac517821b0df5 0x66423f86c9003e 0x14c4011401f800a) (w 0x6643938d93090e 0x24e401285188047 0x66423f86c90026 0x96429981d28027))) (q (q (w 0x1fd42818d9300b6 0x1b2400f80130ffe 0x174006806f08fe 0x116423488e9006a) (w 0x74010810100c6 0x121a006c005000e 0x343dd8d93004a 0x11fc36480210332)) (q (w 0x74031845900de 0x1e0400280070202 0x1c943508742801b 0x26c6fa8276803f) (w 0x121a010c117037e 0x73c3a280258406 0x3c01181850d42 0x1b2408b80210026)))) (q (q (q (w 0x18c05d85e908fe 0x1bc05d801f0332 0x14080845900ba 0x45c0ef80828027) (w 0x66401281cf0042 0x17a400987790ef6 0x740028007001a 0x3c00b8184801b)) (q (w 0x1c0028021022e 0xedc28e4007803a 0x88410f834106da 0x1e6c022856513da) (w 0x11a4363837d0dc6 0x1e5c611846d0da6 0x252007c79f0f32 0x1e3c003800f07ce))) (q (q (w 0x1e5c02e806f0e36 0x1b1c0068c230eda 0x1e002801d08d2 0x69c41486811211) (w 0x60008006801b 0x1e04007c8810009 0x64c710819a8027 0x43417f8338802f)) (q (w 0x4400c87db06a6 0x2dd439640118f9a 0x305c2f080118022 0x144c006810102c6) (w 0x1740348063075e 0x7600380050026 0xdb412a80030a99 0x140198ae30302))))) (q (q (q (q (w 0x11b436981a70cca 0xebc28985650022 0x1fd4080806900c6 0x1784006816300ba) (w 0x400987ff003a 0x63fc8005000e 0x1cb41f38b011a69 0x14003801300ba)) (q (w 0x2443ce87810002 0x1b40798e208003 0x3cc00b400383ea 0x360ac818e800f) (w 0x4600186ed0001 0x32c3b381710e95 0x3c00889890006 0x2bd424240118002))) (q (q (w 0x10ca00bc6f30d62 0x1f43688767020e 0x35fc3ed401d83c2 0x1c08083bf06da) (w 0xcbc0f086f30d62 0x74048800f0032 0x4008802d0296 0x2845b7800c800f)) (q (w 0x6639f8721001b 0x41c260832f002d 0x5c40b98019080a 0x784048879d0192) (w 0x10c42308622802f 0x1a9400b8767177e 0x3c008802d0de6 0x63c08001000e)))) (q (q (q (w 0x2003c1cf0085 0x26ac190400f82d6 0x2008c09104a2 0x400786730242) (w 0x4090800e802f 0x1cfc23389508033 0x1ae43e887dd0eb6 0x6441d837d0866)) (q (w 0x40406780eb0da2 0x5c0a587cd001e 0x5fc01740178002 0x10cc09087d10eb6) (w 0x40406780eb0da2 0xb40f0814b001e 0x6f200bc001002e 0x52c08b84d9042a))) (q (q (w 0x1ffa00bc017000a 0x37c3e687db01b6 0x64379816d0d62 0x3ac08080170ece) (w 0x12c000800f019e 0x974000c001001e 0x5e00084ce801f 0xf200cc02b034d)) (q (w 0xf543e9401d8002 0x7e3f880f10fbe 0x310c015846b0fbd 0x412e87cd075a) (w 0x24400b8005034e 0xac12e86ce8043 0x140d38021003e 0x24400b801d0002)))))) (q (q (w 0x400c8004803f 0x1745ba87248033 0x1400f84e90032 0x1e743c080170026) (w 0x3bc3e6401f8122 0x107c368801f019e 0x3c0a58c430fce 0x3092010c01f02ee)) (q (w 0x9c3f74023849a 0x9340c781ed039e 0x5b400a8c250462 0x40bb8aad02b2) (w 0x960078017000a 0xc7c0f68231000d 0x24400080050bbe 0xf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,1794205),(2,46),(3,1035941176610586768),(6,1253521),(7,215),(8,132502426681489),(9,1687710),(11,231),(12,463901000336662550),(13,4021867618219371855882),(14,253),(15,10604445728),(16,15033630752),(17,6346441155464750252168),(18,4868335440161138446809844130308151),(19,463901001410535466),(21,1072090532207275337998464704534),(22,1761313),(28,7140032174808780489829781929721886),(35,5760432126539666074735619711574022),(36,594278926599015242028397895772),(41,96760714543126),(68,12148170866),(69,1548469),(72,183),(76,14161666199),(80,1482905),(84,53332488683600),(99,8486204891525571403793),(102,1053936882281431087),(104,10671579275),(112,16174620825),(115,255032575083620988169172074518),(121,1548445),(137,1080965076914143279),(144,10671579270),(148,1974445),(156,1302667),(165,2072790),(172,1417361),(187,1302685),(196,1794207),(211,432),(246,12148097138),(302,1761394),(311,138553096110173),(314,134704470073458),(323,1099002567986659442),(336,1396146674501730326),(337,1396146124410372118),(347,711654513233231905),(436,1008892088639684641),(446,413),(447,129206509478033),(470,963870386419859479),(482,1711436585126035516),(496,116562259992721),(536,123708950945945),(564,420),(566,416),(577,1558296054712582170),(615,1892466),(685,123709823770777),(751,12617941144),(776,563003285842821152),(786,3449143),(799,871582331471045670604538036256),(810,62675854024727),(818,3547447),(853,1135030815786868892),(870,16174522521),(872,1135030266030686301),(889,428),(896,3416445),(926,702645114417979425),(994,10671579283),(1035,8855473062466563088465),(1052,1302675),(1053,10671562887),(1058,123155906691105),(1067,3514721),(1090,8486213928416270622745),(1112,1008893188419747873),(1114,3416411),(1167,114363102060679),(1169,1008893187614048303),(1179,113813010768007),(1210,106394327572128235501838368),(1238,1482928),(1247,123709421101208),(1299,16174940329),(1348,8486322008206566809616),(1349,1013427577862815896),(1471,896316391606640786),(1569,123159664853081),(1588,54),(1641,11437373169657520111647),(1706,1134993977180651567),(1713,1080950781652107311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574050 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1d7c3f884a3008d 0xa840cc8a890e86 0xdf431a80b90fb6 0x5b400584690c4a) (w 0x6c41278321055e 0x1c170808b031e 0x24012812907ea 0x5ac08080d10f8a)) (q (w 0x2a2c00b8091000a 0x52c0bb81890d56 0x9bc2414007801e 0x4043ed83bf06da) (w 0x20e40b5816d16fe 0x624003846d116a 0x3c048814b02ee 0x2e49b81208013))) (q (q (w 0x1e7400f80090041 0x22143a1401f8122 0x73c15780e68043 0x26b40f6831d0462) (w 0xb41d680010116 0x24400f879d0332 0x9340294025800a 0x5640cc8025031e)) (q (w 0x1e7400282b70042 0x24400f802d075a 0x1fba010c001099e 0x8407985df004a) (w 0x122010c001099e 0xa1a012c02d0da2 0x2240f682750aae 0xf8403d824d031e)))) (q (q (q (w 0x247c0288015077e 0xdfc3e2812116fe 0x4e40b6816b0132 0x1f9c39e8159004a) (w 0x6240bb802d0296 0x4048801f0042 0xf0405487e6804b 0x6243688011144e)) (q (w 0x310c0a5802102ee 0xda4012801f005a 0x2400f802102ee 0x2601080910f3a) (w 0x8a008c1890041 0x4840f6818f002a 0x4e40b6816b019a 0x5dc1b48009000a))) (q (q (w 0x56400f80010042 0x7c010817706d2 0x4e41c7800a802b 0x54003816b137e) (w 0x1e7401080090022 0x1e048801f005a 0x2606480190fdd 0x5aa005c6550031)) (q (w 0x1c008c83b0242 0x360068006802b 0x1d7c3a980c90055 0x24400080050e9e) (w 0x142548d548033 0x69c42b801912ea 0x1f3400b89230de6 0x3400e8005001e))))) (q (q (q (w 0x355400240038006 0x18fc0058816801f 0xe43ed849f0c22 0x1bcc42b80030002) (w 0x3400b800f0122 0x340028923003a 0x22001c00d108a 0x412e87cd099e)) (q (w 0x22c43c0800998d2 0x2c36680068017 0x1c0088003001a 0x2e06387248007) (w 0x2840708129031d 0x159400d4011800e 0x9c1e28d6300c6 0x44c11882e10362))) (q (q (w 0xabc13e8321063a 0x2c0cc8cd30546 0x4c2ad84310932 0x1e740648017001e) (w 0x199438087810012 0x1f3400881a708da 0x14006825d0296 0x1c00180910002)) (w 0x2a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h60 h61 h80 h95 h96 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2574050 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1087 18),Z2070,(R (R Z3225 u125 125) u128 128)⟩,⟨(R (R Z403 u71 71) u80 80),(R u18 Z1299 18),(R Z2299 u61 61),Z3635⟩,⟨Z618,(R u96 Z1541 96),Z2488,Z3874⟩,⟨Z792,Z1886,Z2799,(R (R Z3979 u60 60) u124 124)⟩⟩,⟨⟨(R Z139 u71 71),(R u7 Z1141 7),Z2117,Z3327⟩,⟨Z455,(R Z1366 u59 59),Z2333,Z3718⟩,⟨Z652,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u123 Z2628 123),Z3908⟩,⟨Z949,(R u98 Z1937 98),(R (R Z2909 u119 119) u128 128),Z4053⟩⟩,⟨⟨(R u65 Z237 65),Z1215,Z2166,Z3467⟩,⟨Z524,(R Z1444 u124 124),Z2367,Z3773⟩,⟨Z694,Z1782,(R (R Z2697 u114 114) u124 124),Z3931⟩,⟨(R u82 Z1000 82),Z2011,Z2965,(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z310 7),Z1248,Z2223,Z3577⟩,⟨Z557,Z1500,(R u63 Z2398 63),Z3823⟩,⟨(R u7 Z729 7),(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R Z1046 u17 17),Z2044,(R u127 (R u123 Z3061 123) 127),Z4136⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1103 82),Z2083,(R u63 Z3236 63)⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),Z2309,Z3651⟩,⟨Z628,Z1551,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3881⟩,⟨(R u82 Z906 82),Z1898,(R Z2805 u114 114),Z4025⟩⟩,⟨⟨Z184,(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3337⟩,⟨Z486,(R u123 Z1377 123),Z2345,Z3726⟩,⟨Z657,(R u98 Z1736 98),Z2636,Z3914⟩,⟨Z961,(R u98 Z1944 98),Z2920,Z4059⟩⟩,⟨⟨Z261,(R u96 Z1222 96),(R Z2193 u59 59),Z3505⟩,⟨Z531,(R Z1469 u61 61),Z2371,Z3789⟩,⟨Z705,(R Z1794 u97 97),(R (R Z2721 u55 55) u61 61),Z3937⟩,⟨(R u82 Z1010 82),Z2019,(R (R Z2991 u50 50) u60 60),Z4118⟩⟩,⟨⟨(R u7 Z317 7),Z1262,(R Z2247 u60 60),Z3586⟩,⟨Z563,(R Z1526 u32 32),Z2435,Z3830⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1840 98),Z2757,Z3960⟩,⟨Z1053,Z2051,Z3177,Z4140⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u82 Z1113 82),Z2096,(R u63 Z3267 63)⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),(R Z2324 u111 111),Z3683⟩,⟨Z634,(R u63 Z1571 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3885⟩,⟨Z917,(R u34 Z1906 34),(R Z2880 u55 55),Z4039⟩⟩,⟨⟨(R Z191 u66 66),Z1182,(R u98 Z2151 98),Z3385⟩,⟨Z498,Z1397,Z2357,Z3739⟩,⟨Z663,Z1751,Z2653,Z3918⟩,⟨Z970,(R u7 Z1971 7),(R (R Z2935 u59 59) u61 61),Z4064⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1228 96),(R u123 Z2204 123),Z3536⟩,⟨Z543,Z1478,Z2377,Z3801⟩,⟨(R Z718 u80 80),(R u34 Z1800 34),Z2732,Z3943⟩,⟨Z1025,Z2026,Z3010,Z4124⟩⟩,⟨⟨(R u7 Z322 7),Z1280,Z2256,Z3595⟩,⟨Z594,(R u96 Z1530 96),Z2459,Z3842⟩,⟨Z778,Z1866,(R Z2779 u50 50),Z3969⟩,⟨Z1065,Z2055,(R Z3199 u61 61),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1120 82),Z2109,Z3319⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),Z2329,Z3697⟩,⟨Z646,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z2616 u55 55) u59 59),Z3897⟩,⟨Z935,(R u34 Z1917 34),Z2901,Z4045⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u96 Z1210 96),(R u98 Z2158 98),Z3460⟩,⟨Z512,(R u96 Z1425 96),Z2362,Z3758⟩,⟨Z669,(R Z1769 u33 33),Z2679,Z3924⟩,⟨(R u18 Z985 18),(R (R Z2006 u71 71) u111 111),(R u123 Z2942 123),Z4108⟩⟩,⟨⟨(R u7 Z306 7),Z1239,Z2211,Z3543⟩,⟨Z550,(R (R Z1495 u95 95) u125 125),(R u63 Z2390 63),Z3810⟩,⟨(R Z723 u80 80),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3950⟩,⟨Z1038,Z2040,(R (R Z3017 u114 114) u124 124),Z4130⟩⟩,⟨⟨(R u7 Z363 7),(R Z1286 u81 81),(R Z2273 u124 124),Z3613⟩,⟨(R Z614 u80 80),Z1536,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3861⟩,⟨Z784,(R Z1875 u33 33),Z2787,Z3975⟩,⟨(R Z1074 u81 81),Z2060,Z3221,(R (R Z4163 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1089 18),Z2074,(R (R Z3226 u125 125) u128 128)⟩,⟨(R (R Z404 u71 71) u80 80),(R u18 Z1303 18),(R Z2300 u61 61),Z3639⟩,⟨Z620,(R u96 Z1542 96),Z2499,Z3875⟩,⟨Z795,Z1892,(R Z2800 u114 114),Z3980⟩⟩,⟨⟨Z172,(R Z1151 u55 55),(R u34 Z2119 34),Z3328⟩,⟨Z460,(R Z1367 u59 59),Z2339,Z3719⟩,⟨Z653,(R u34 Z1719 34),Z2630,Z3909⟩,⟨Z951,(R u98 Z1938 98),(R (R Z2910 u119 119) u128 128),Z4054⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1216 96),Z2170,Z3488⟩,⟨Z525,Z1447,Z2368,Z3774⟩,⟨Z695,Z1789,(R (R Z2699 u114 114) u124 124),Z3934⟩,⟨(R u82 Z1007 82),Z2013,Z2971,Z4113⟩⟩,⟨⟨(R u7 Z314 7),Z1251,Z2224,Z3578⟩,⟨Z559,Z1507,(R u63 Z2399 63),Z3826⟩,⟨(R u7 Z735 7),(R u98 Z1837 98),Z2753,Z3957⟩,⟨(R Z1048 u17 17),Z2045,(R u127 (R u123 Z3062 123) 127),Z4137⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1107 82),(R Z2086 u33 33),(R u63 Z3246 63)⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),Z2311,Z3661⟩,⟨Z630,(R u63 Z1566 63),Z2525,Z3882⟩,⟨(R u82 Z907 82),(R Z1900 u97 97),Z2859,(R (R Z4032 u60 60) u124 124)⟩⟩,⟨⟨Z186,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2135 34),Z3339⟩,⟨Z488,(R u123 Z1387 123),Z2349,Z3733⟩,⟨Z658,(R u98 Z1739 98),(R u123 Z2640 123),Z3915⟩,⟨Z962,(R u98 Z1948 98),Z2922,Z4060⟩⟩,⟨⟨Z281,(R u96 Z1223 96),(R Z2195 u59 59),Z3517⟩,⟨Z532,(R Z1470 u61 61),Z2374,Z3791⟩,⟨Z706,(R Z1795 u97 97),(R (R Z2722 u55 55) u61 61),(R (R Z3938 u60 60) u124 124)⟩,⟨(R u82 Z1011 82),Z2020,Z2997,Z4121⟩⟩,⟨⟨(R u7 Z318 7),Z1267,Z2250,Z3591⟩,⟨Z564,(R u96 Z1527 96),Z2448,Z3831⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R u98 Z1841 98),Z2767,Z3963⟩,⟨Z1058,Z2052,Z3195,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1114 82),Z2097,(R u63 Z3272 63)⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),(R (R Z2325 u111 111) u125 125),Z3684⟩,⟨Z637,(R u63 Z1572 63),Z2594,Z3886⟩,⟨Z922,(R u34 Z1910 34),(R Z2883 u55 55),Z4040⟩⟩,⟨⟨Z194,Z1186,(R u98 Z2152 98),Z3412⟩,⟨Z501,Z1402,Z2358,Z3741⟩,⟨Z664,Z1763,Z2654,Z3919⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),(R (R Z2938 u59 59) u61 61),Z4103⟩⟩,⟨⟨(R u7 Z302 7),Z1231,Z2205,Z3538⟩,⟨Z544,Z1479,Z2380,Z3803⟩,⟨(R Z719 u80 80),(R u34 Z1801 34),Z2733,Z3944⟩,⟨Z1027,Z2031,(R (R Z3012 u114 114) u124 124),Z4127⟩⟩,⟨⟨(R u7 Z323 7),(R Z1282 u81 81),Z2258,Z3596⟩,⟨Z599,Z1532,Z2460,Z3848⟩,⟨Z779,Z1867,Z2781,Z3970⟩,⟨Z1069,Z2056,(R Z3200 u61 61),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1121 82),(R Z2112 u97 97),Z3321⟩,⟨(R u65 Z449 65),Z1341,Z2330,Z3703⟩,⟨Z647,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨Z937,(R u34 Z1922 34),Z2904,Z4046⟩⟩,⟨⟨(R u65 Z225 65),Z1211,(R u98 Z2160 98),Z3462⟩,⟨Z518,(R u96 Z1426 96),Z2363,Z3762⟩,⟨Z670,Z1777,Z2680,Z3928⟩,⟨(R u82 Z997 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2946,Z4109⟩⟩,⟨⟨(R u7 Z307 7),Z1242,(R u123 Z2212 123),Z3560⟩,⟨Z551,(R (R Z1496 u95 95) u125 125),(R u63 Z2392 63),Z3813⟩,⟨Z724,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3951⟩,⟨Z1039,Z2041,(R u127 (R u123 Z3055 123) 127),(R (R Z4131 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z1288,Z2276,Z3620⟩,⟨Z615,(R u96 Z1538 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3866⟩,⟨Z786,(R Z1877 u33 33),Z2788,Z3976⟩,⟨(R u18 Z1081 18),Z2063,Z3222,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1094 18),Z2076,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z420 1),(R u18 Z1306 18),(R Z2302 u61 61),Z3641⟩,⟨Z621,Z1545,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3878⟩,⟨(R u18 Z894 18),Z1893,(R Z2802 u114 114),Z4017⟩⟩,⟨⟨Z173,Z1156,(R u34 Z2122 34),Z3333⟩,⟨Z471,Z1370,Z2341,Z3722⟩,⟨Z654,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u123 Z2634 123),Z3912⟩,⟨Z953,(R u98 Z1942 98),(R Z2911 u128 128),Z4055⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1217 96),Z2179,Z3495⟩,⟨Z528,Z1455,Z2369,Z3786⟩,⟨Z703,Z1790,Z2700,Z3935⟩,⟨(R u82 Z1008 82),Z2015,Z2972,Z4114⟩⟩,⟨⟨(R u7 Z315 7),(R Z1259 u17 17),Z2228,Z3579⟩,⟨Z561,Z1509,(R u63 Z2401 63),Z3827⟩,⟨Z747,(R u98 Z1838 98),Z2755,Z3958⟩,⟨Z1051,Z2046,(R u127 (R u123 Z3063 123) 127),Z4138⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u82 Z1108 82),(R Z2089 u33 33),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),Z2320,Z3665⟩,⟨Z631,(R u63 Z1568 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3883⟩,⟨(R u82 Z910 82),(R Z1901 u97 97),Z2871,Z4034⟩⟩,⟨⟨Z187,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2145 98),Z3341⟩,⟨Z489,(R Z1388 u95 95),Z2354,Z3735⟩,⟨Z659,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2643 u119 119),(R (R Z3916 u60 60) u124 124)⟩,⟨(R Z964 u81 81),(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61),Z4061⟩⟩,⟨⟨Z287,(R u96 Z1225 96),(R Z2196 u59 59),Z3524⟩,⟨Z539,(R Z1471 u61 61),Z2375,Z3792⟩,⟨Z714,(R Z1796 u97 97),(R (R Z2724 u55 55) u61 61),Z3939⟩,⟨(R u82 Z1012 82),Z2021,Z2998,(R (R Z4122 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z319 7),Z1268,Z2253,Z3593⟩,⟨Z565,(R u96 Z1528 96),Z2456,Z3835⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z1852,Z2768,Z3964⟩,⟨Z1063,Z2053,Z3196,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1115 82),Z2102,Z3317⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),(R (R Z2326 u111 111) u125 125),Z3686⟩,⟨Z638,(R u63 Z1573 63),Z2597,Z3895⟩,⟨Z926,(R u34 Z1911 34),Z2897,Z4041⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1189,(R u98 Z2154 98),Z3451⟩,⟨(R Z509 u66 66),(R (R Z1420 u32 32) u60 60),Z2359,Z3749⟩,⟨Z665,Z1766,(R (R Z2671 u50 50) u60 60),Z3922⟩,⟨(R u18 Z981 18),Z1985,(R u123 Z2940 123),Z4104⟩⟩,⟨⟨(R u7 Z304 7),Z1235,(R u123 Z2206 123),Z3539⟩,⟨Z545,Z1481,(R u63 Z2385 63),Z3805⟩,⟨(R Z720 u80 80),(R u34 Z1802 34),Z2736,Z3945⟩,⟨Z1032,Z2034,(R (R Z3013 u114 114) u124 124),Z4128⟩⟩,⟨⟨Z353,(R Z1283 u81 81),Z2262,Z3598⟩,⟨(R Z612 u80 80),Z1533,Z2472,Z3849⟩,⟨Z781,Z1872,Z2782,Z3971⟩,⟨(R Z1070 u81 81),Z2057,(R Z3201 u61 61),(R (R Z4160 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1129,(R Z2114 u97 97),Z3323⟩,⟨(R u65 Z450 65),(R Z1363 u59 59),Z2331,Z3704⟩,⟨Z648,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z2620 u55 55) u59 59),Z3902⟩,⟨(R Z940 u17 17),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),(R (R Z4048 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z1212,(R u98 Z2161 98),Z3463⟩,⟨Z519,(R u96 Z1432 96),Z2364,Z3763⟩,⟨Z671,Z1778,Z2692,Z3929⟩,⟨(R u82 Z998 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u123 Z2953 123),Z4110⟩⟩,⟨⟨(R u7 Z308 7),Z1245,(R u123 Z2216 123),Z3574⟩,⟨Z555,(R (R Z1497 u95 95) u125 125),(R u63 Z2394 63),Z3816⟩,⟨Z725,(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3952⟩,⟨Z1043,Z2042,(R u127 (R u123 Z3056 123) 127),Z4132⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R u18 Z1290 18),Z2283,Z3632⟩,⟨(R Z616 u80 80),(R u96 Z1539 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3868⟩,⟨Z788,Z1880,Z2793,Z3977⟩,⟨(R u18 Z1082 18),Z2064,Z3223,(R (R Z4165 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1100,Z2077,(R Z3228 u125 125)⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),Z2307,Z3644⟩,⟨Z622,Z1546,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3880⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1894,(R Z2804 u114 114),Z4018⟩⟩,⟨⟨Z176,(R (R Z1176 u71 71) u95 95),(R u34 Z2125 34),Z3335⟩,⟨(R Z483 u2 2),(R u123 Z1371 123),Z2343,Z3724⟩,⟨Z656,(R u98 Z1735 98),(R u123 Z2635 123),Z3913⟩,⟨Z960,(R u98 Z1943 98),Z2912,Z4056⟩⟩,⟨⟨Z249,Z1218,(R Z2191 u59 59),Z3496⟩,⟨Z529,Z1464,Z2370,Z3787⟩,⟨Z704,Z1791,Z2710,Z3936⟩,⟨(R u82 Z1009 82),Z2016,(R (R Z2989 u50 50) u60 60),Z4115⟩⟩,⟨⟨(R u7 Z316 7),(R Z1260 u17 17),Z2230,Z3581⟩,⟨Z562,Z1510,(R u63 Z2402 63),Z3829⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R u98 Z1839 98),Z2756,(R (R Z3959 u60 60) u124 124)⟩,⟨Z1052,Z2047,(R (R u123 Z3068 123) u124 124),(R (R Z4139 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u82 Z1109 82),Z2091,(R u63 Z3266 63)⟩,⟨(R u65 Z434 65),(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3670⟩,⟨Z632,(R u63 Z1569 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3884⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1903 u97 97),Z2872,Z4038⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2148 98),Z3384⟩,⟨Z497,Z1394,Z2356,Z3737⟩,⟨Z660,Z1746,Z2647,Z3917⟩,⟨(R Z967 u81 81),Z1958,(R (R Z2934 u59 59) u61 61),(R (R Z4063 u60 60) u124 124)⟩⟩,⟨⟨(R Z296 u66 66),(R u96 Z1226 96),(R u123 Z2199 123),Z3531⟩,⟨Z542,(R Z1473 u61 61),Z2376,Z3799⟩,⟨Z716,Z1799,(R (R Z2726 u55 55) u61 61),Z3940⟩,⟨Z1023,Z2025,Z3001,Z4123⟩⟩,⟨⟨(R u7 Z320 7),Z1274,Z2254,Z3594⟩,⟨Z593,(R u96 Z1529 96),Z2458,Z3837⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1854,(R Z2776 u50 50),Z3965⟩,⟨Z1064,Z2054,(R Z3198 u61 61),(R (R Z4156 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1119 82),Z2103,Z3318⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3691⟩,⟨Z645,(R u96 Z1643 96),(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨Z934,(R u34 Z1916 34),Z2898,Z4044⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1192,(R u98 Z2157 98),Z3456⟩,⟨(R Z510 u66 66),(R u96 Z1421 96),Z2361,Z3756⟩,⟨Z666,(R Z1768 u33 33),(R (R Z2673 u50 50) u60 60),Z3923⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),(R u123 Z2941 123),Z4105⟩⟩,⟨⟨(R u7 Z305 7),Z1236,(R u123 Z2210 123),Z3540⟩,⟨Z547,Z1490,(R u63 Z2388 63),Z3806⟩,⟨(R Z721 u80 80),(R u34 Z1810 34),Z2745,Z3949⟩,⟨Z1037,Z2039,(R (R Z3015 u114 114) u124 124),Z4129⟩⟩,⟨⟨(R u7 Z362 7),(R Z1285 u81 81),Z2267,Z3603⟩,⟨(R Z613 u80 80),Z1535,(R (R Z2482 u111 111) u128 128),Z3854⟩,⟨Z782,(R Z1874 u33 33),Z2783,Z3972⟩,⟨(R Z1072 u81 81),Z2059,Z3220,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u7 Z1132 7),(R Z2115 u97 97),Z3325⟩,⟨(R u65 Z452 65),(R Z1364 u59 59),Z2332,Z3706⟩,⟨Z650,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u123 Z2622 123),Z3906⟩,⟨Z948,(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z4049⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1213 96),(R u98 Z2163 98),Z3465⟩,⟨Z522,(R u96 Z1437 96),Z2365,Z3765⟩,⟨Z692,Z1779,(R (R Z2695 u114 114) u124 124),Z3930⟩,⟨(R u82 Z999 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R Z2963 u125 125),Z4111⟩⟩,⟨⟨(R u7 Z309 7),Z1247,(R Z2218 u111 111),Z3575⟩,⟨Z556,(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3817⟩,⟨(R u7 Z726 7),(R u98 Z1829 98),(R Z2751 u125 125),Z3955⟩,⟨(R Z1044 u17 17),Z2043,(R u127 (R u123 Z3057 123) 127),Z4135⟩⟩,⟨⟨(R Z402 u71 71),(R u18 Z1293 18),(R Z2297 u61 61),Z3633⟩,⟨(R Z617 u80 80),(R u96 Z1540 96),(R (R Z2487 u80 80) u128 128),Z3873⟩,⟨Z790,Z1881,Z2794,Z3978⟩,⟨(R u18 Z1083 18),Z2065,(R (R Z3224 u125 125) u128 128),(R (R Z4167 u60 60) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
