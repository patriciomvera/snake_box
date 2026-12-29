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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369207836) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 44535523139655) (lf 1666395090623021106)) (node (node (lf 5301854219) (lf 138550143057966) (lf 5301854219) (lf 5301854219)) (lf 132503030800529) (lf 16443449557) (lf 3326229)) (node (node (lf 84022336846697872777953286) (lf 16912449622) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916399648923) (lf 139103053766869) (lf 3244363)) (node (lf 85837127537679366701088780) (lf 56630151012359) (lf 62129454243913) (lf 3252619))) (node (node (node (lf 4764917767) (lf 123155906297886) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 53331750412305) (lf 134155989614776)) (node (node (lf 114910844559497) (lf 13087752250) (lf 114910844559497) (lf 114910844559497)) (lf 837768498751226002) (lf 53332287348809) (lf 3244321)) (node (node (lf 119309428007063) (lf 835685) (lf 119309428007063) (lf 119309428007063)) (lf 12685107381) (lf 9298167940976408625308) (lf 3178841)) (node (lf 2214846491) (lf 15638012103) (lf 129758144512170) (lf 85771570872336))) (node (node (node (lf 110512261243017) (lf 13825064995) (lf 110512261243017) (lf 110512261243017)) (lf 8633913991695749628042) (lf 123709085556881) (lf 139104597409980)) (node (node (lf 12013707411) (lf 14630469699) (lf 12013707411) (lf 12013707411)) (lf 12416622741) (lf 50033349713947) (lf 3309875)) (node (node (lf 50029725442067) (lf 138554169589866) (lf 50029725442067) (lf 50029725442067)) (lf 12685090993) (lf 106389051217826615441096736) (lf 3162467)) (node (lf 18143888220177) (lf 99740291179273090748661770) (lf 110016824881924623227781164) (lf 138548129792016))) (node (node (node (lf 24740957921293) (lf 16912449571) (lf 24740957921293) (lf 24740957921293)) (lf 11745444006) (lf 102158438002440724053245970) (lf 3260675)) (node (node (lf 117108525703317) (lf 123159127523406) (lf 117108525703317) (lf 117108525703317)) (lf 12416622745) (lf 53332555817037) (lf 3522875)) (node (lf 120407060603027) (lf 11953940565911115726914) (lf 1876069) (lf 3309933)) (node (lf 1876137) (lf 7315497035) (lf 132507057856721) (lf 128653061865496)))) (node (node (node (node (lf 1597575) (lf 10469916700) (lf 1597575) (lf 1597575)) (lf 7046832169) (lf 12322848423588720623686) (lf 13724904574675183108148)) (node (node (lf 5301985287) (lf 13825065014) (lf 5301985287) (lf 5301985287)) (lf 32439284441139) (lf 48934106587207) (lf 3473689)) (node (node (lf 86871620378770) (lf 14630568026) (lf 86871620378770) (lf 86871620378770)) (lf 103366643826842) (lf 139103053766813) (lf 3440975)) (node (lf 103914386186389) (lf 113812943986823) (lf 16175145161) (lf 3375485))) (node (node (node (lf 13355786375) (lf 128653464518686) (lf 13355786375) (lf 13355786375)) (lf 58827831894059) (lf 62128917192777) (lf 68727329366077)) (node (node (lf 114361021636748) (lf 123157785346106) (lf 114361021636748) (lf 114361021636748)) (lf 3825639475) (lf 12691792317210304249880) (lf 3260709)) (node (node (lf 828746454143238280) (lf 16107044965) (lf 828746454143238280) (lf 828746454143238280)) (lf 139100906021021) (lf 6510338079) (lf 3490139)) (node (lf 10671571094) (lf 14027399305) (lf 129207784521898) (lf 9664118800))) (node (node (node (lf 221195) (lf 14630469667) (lf 221195) (lf 221195)) (lf 4094042157) (lf 132506252353681) (lf 1139544861982818492)) (node (node (lf 14161207443) (lf 1876163) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 12765570287405265141786) (lf 3506487)) (node (lf 32437673615379) (lf 1540272) (lf 123709890961617) (lf 3424615)) (node (lf 10625473221738958618640) (lf 113813212455051) (lf 139104396091597) (lf 10939990040))) (node (node (node (lf 112159850864778) (lf 11677491246) (lf 112159850864778) (lf 112159850864778)) (lf 26941189333009) (lf 119860928987282) (lf 3416479)) (node (node (lf 17044108140563) (lf 128656685744206) (lf 17044108140563) (lf 17044108140563)) (lf 1515689) (lf 68725987057749) (lf 3547567)) (node (lf 120407194820755) (lf 1679561) (lf 958565) (lf 3408241)) (node (lf 30239724216359) (lf 7315496973) (lf 132506990739664) (lf 86871887822876)))) (node (node (node (node (lf 1335443) (lf 95668115193886) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 13960339654) (lf 1135041811574325428)) (node (node (lf 1187857) (lf 827446) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 47834326425623) (lf 3391773)) (node (node (lf 1253401) (lf 138553095848026) (lf 1253401) (lf 1253401)) (lf 33539064504349) (lf 123709890863261) (lf 3277139)) (node (lf 121508719730837) (lf 5973286983) (lf 1925227) (lf 3359103))) (node (node (node (lf 891803995751907463) (lf 11677319203) (lf 891803995751907463) (lf 891803995751907463)) (lf 90068884478223274941366282) (lf 114912858316945) (lf 14020102025498824900668)) (node (node (lf 5570207763) (lf 128655343566906) (lf 5570207763) (lf 5570207763)) (lf 3825639445) (lf 15101272265) (lf 3162411)) (node (node (lf 972878684850667656) (lf 16912449637) (lf 972878684850667656) (lf 972878684850667656)) (lf 139100905971869) (lf 6376054863) (lf 3318163)) (node (lf 1302678) (lf 50033081294923) (lf 62129722712109) (lf 9664380944))) (node (node (node (lf 5033385995) (lf 835619) (lf 5033385995) (lf 5033385995)) (lf 3288719403) (lf 1728595) (lf 210015311609918)) (node (node (lf 7748434236364146507923) (lf 15705071722) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579666835947542) (lf 120960977617098) (lf 3277113)) (node (lf 50031738740763) (lf 614467) (lf 15101264080) (lf 3211625)) (node (lf 811043) (lf 129206509461643) (lf 1974385) (lf 13087473688))) (node (node (node (lf 5301739531) (lf 119858445107246) (lf 5301739531) (lf 5301739531)) (lf 62125695639569) (lf 7852433491) (lf 3547567)) (node (node (lf 47832447000599) (lf 14630469718) (lf 47832447000599) (lf 47832447000599)) (lf 33539064487963) (lf 68725987057693) (lf 3260741)) (node (lf 120409073868947) (lf 1876173) (lf 2007269) (lf 3539313)) (node (lf 56628540203047) (lf 13758980237) (lf 1085497268139327664) (lf 10469425180)))) (node (node (node (node (lf 188423) (lf 13087522846) (lf 188423) (lf 188423)) (lf 12416524425) (lf 62127843434573) (lf 1908921)) (node (node (lf 5436219409) (lf 16107044918) (lf 5436219409) (lf 5436219409)) (lf 92484965266054652776169490) (lf 12617996333166656798742) (lf 3440927)) (node (node (lf 84628054252200188107210772) (lf 128657893703776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 68723570860061) (lf 8265136760400524181660) (lf 3424599)) (node (lf 990895282651873420) (lf 7047159881) (lf 1630362445917274154) (lf 3473791))) (node (node (node (lf 92919001325703) (lf 12482723875) (lf 92919001325703) (lf 92919001325703)) (lf 129205167022219) (lf 132506252353743) (lf 139104664527037)) (node (node (lf 3422773267) (lf 13825065027) (lf 3422773267) (lf 3422773267)) (lf 12685058227) (lf 1008925627771322520) (lf 3440943)) (node (node (lf 17044376608779) (lf 933990) (lf 17044376608779) (lf 17044376608779)) (lf 4228341791) (lf 53332555800657) (lf 3473761)) (node (lf 53328528793629) (lf 50033081278475) (lf 68727060930605) (lf 9664512016))) (node (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (lf 96768768688294) (lf 63228026216531) (lf 3162371)) (node (node (lf 10182981059645284720658) (lf 1597554) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 31339772813337) (lf 990912328639266970) (lf 3391803)) (node (lf 87421711769747) (lf 1663171) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 1859747) (lf 8634058123378647646346) (lf 13577380161132188991568) (lf 123155503644696))) (node (node (node (lf 3154370577) (lf 11677777966) (lf 3154370577) (lf 3154370577)) (lf 16174686383) (lf 14832804051) (lf 3457297)) (node (node (lf 30238650327047) (lf 835670) (lf 30238650327047) (lf 30238650327047)) (lf 11584834534455804051482) (lf 123709890978005) (lf 3211591)) (node (lf 8043618171440365453450) (lf 47834058006599) (lf 1612345848116297766) (lf 3539315)) (node (lf 88859811084653856798556166) (lf 14832738445) (lf 63228563054643) (lf 10469687324))))) (node (node (node (node (node (lf 1138823) (lf 10469818396) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 5436465227) (lf 2007157)) (node (node (lf 5301985291) (lf 12482723894) (lf 5301985291) (lf 5301985291)) (lf 16174686353) (lf 14564368533) (lf 3162391)) (node (node (lf 84023517546404981246148614) (lf 123159932829786) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 103916399583387) (lf 121510733455517) (lf 3342667)) (node (lf 85837127663781805736280084) (lf 56630687883271) (lf 62129454243881) (lf 3449251))) (node (node (node (lf 4765048839) (lf 10604027934) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 62127843434513) (lf 2072701)) (node (node (lf 96766755176584) (lf 113262180548666) (lf 96766755176584) (lf 96766755176584)) (lf 102266662445218) (lf 53332287348761) (lf 3293473)) (node (node (lf 119307280490633) (lf 1876070) (lf 119307280490633) (lf 119307280490633)) (lf 12685107357) (lf 6510338139) (lf 3359067)) (node (lf 2214846487) (lf 13490512009) (lf 1062978719843958954) (lf 86871082516496))) (node (node (node (lf 900812294115631238) (lf 13825761358) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288703019) (lf 132506252353737) (lf 139104597278908)) (node (node (lf 14161191059) (lf 14631329882) (lf 14161191059) (lf 14161191059)) (lf 16443187381) (lf 12765570287955625001034) (lf 3408183)) (node (node (lf 32437539397643) (lf 16107061360) (lf 32437539397643) (lf 32437539397643)) (lf 12617973936) (lf 106390194929471084095537184) (lf 3309923)) (node (lf 53328528777241) (lf 99740291233316286277107722) (lf 139104396091627) (lf 85772107743256))) (node (node (node (lf 42333143965709) (lf 16912769148) (lf 42333143965709) (lf 42333143965709)) (lf 1450033) (lf 102158438020455122562727954) (lf 3293443)) (node (node (lf 954862087250813074) (lf 13825253454) (lf 954862087250813074) (lf 954862087250813074)) (lf 1515701) (lf 68725987057755) (lf 3244349)) (node (lf 120407060603019) (lf 1646787) (lf 827491) (lf 3342701)) (node (lf 1876149) (lf 6241787981) (lf 132507057856689) (lf 131951596797976)))) (node (node (node (node (lf 1204363) (lf 138548935098396) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 114363102478534) (lf 13724936101521842143284)) (node (node (lf 5301985311) (lf 704566) (lf 5301985311) (lf 5301985311)) (lf 63225610018867) (lf 48934106587159) (lf 3490073)) (node (node (lf 83573018345606) (lf 128657491050586) (lf 83573018345606) (lf 83573018345606)) (lf 103366643761306) (lf 139103322218709) (lf 3457359)) (node (lf 103914386186381) (lf 109964519030918) (lf 16175145129) (lf 3391869))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 58827026554891) (lf 62128917192721) (lf 68727329235005)) (node (node (lf 114361021636744) (lf 12483076154) (lf 114361021636744) (lf 114361021636744)) (lf 4094074931) (lf 15101272277) (lf 3309861)) (node (node (lf 972861642219094152) (lf 16108003440) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685058205) (lf 6376087639) (lf 3539291)) (node (lf 10671571094) (lf 15638143177) (lf 1941613) (lf 102264245534736))) (node (node (node (lf 352267) (lf 14631067738) (lf 352267) (lf 352267)) (lf 7315267629) (lf 8265082710607389065360) (lf 1056863)) (node (node (lf 12013756563) (lf 835651) (lf 12013756563) (lf 12013756563)) (lf 30239992635415) (lf 121510733439179) (lf 3522871)) (node (lf 50029859659795) (lf 1507504) (lf 123709823844560) (lf 3457383)) (node (lf 319523) (lf 129207314784459) (lf 1080994218402152652) (lf 95667712540696))) (node (node (node (lf 112160656171146) (lf 13087653934) (lf 112160656171146) (lf 112160656171146)) (lf 62125695688745) (lf 1744981) (lf 3449251)) (node (node (lf 30238247673875) (lf 131955220676686) (lf 30238247673875) (lf 30238247673875)) (lf 1515673) (lf 53332555767837) (lf 3178821)) (node (lf 102815008776331) (lf 1745097) (lf 1876195) (lf 3457393)) (node (lf 56628003282983) (lf 14027432139) (lf 132506990739632) (lf 10469269532)))) (node (node (node (node (lf 1597587) (lf 10603642910) (lf 1597587) (lf 1597587)) (lf 12416589993) (lf 13893189830) (lf 2007257)) (node (node (lf 1140957193) (lf 1876022) (lf 1140957193) (lf 1140957193)) (lf 63225878470707) (lf 52232641372183) (lf 3522845)) (node (node (lf 31338296188951) (lf 15033213024) (lf 31338296188951) (lf 31338296188951)) (lf 68723570860085) (lf 139103322218653) (lf 3342675)) (node (lf 846763051944411276) (lf 7047028807) (lf 59930564976683) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 11678277678) (lf 22541666230281) (lf 22541666230281)) (lf 102816082649227) (lf 123709085573321) (lf 14020102025498824769596)) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (lf 7852204085) (lf 123709622395033) (lf 3309867)) (node (node (lf 972878684850651272) (lf 16913309820) (lf 972878684850651272) (lf 972878684850651272)) (lf 1135011022429913244) (lf 6376054815) (lf 3375457)) (node (lf 10671571094) (lf 58829174317131) (lf 68726792478797) (lf 119856431841296))) (node (node (node (lf 5033517067) (lf 1335398) (lf 5033517067) (lf 5033517067)) (lf 3288719399) (lf 50033618231379) (lf 8658067569)) (node (node (lf 15944596496403) (lf 16107044931) (lf 15944596496403) (lf 15944596496403)) (lf 11437260579666835849238) (lf 990912328639266970) (lf 3309881)) (node (lf 50031738707987) (lf 680003) (lf 123709823844560) (lf 3228009)) (node (lf 1368227) (lf 129207314768011) (lf 62129722695761) (lf 113259898847256))) (node (node (node (lf 2080514055) (lf 123156980039726) (lf 2080514055) (lf 2080514055)) (lf 11879702697) (lf 6241853525) (lf 3383707)) (node (node (lf 30238650327059) (lf 15033172054) (lf 30238650327059) (lf 30238650327059)) (lf 33539064422427) (lf 68725718556701) (lf 3293509)) (node (lf 120409073868939) (lf 1876181) (lf 57731273482311) (lf 3391859)) (node (lf 56628003266567) (lf 14832771277) (lf 64329148555347) (lf 102265050841116)))) (node (node (node (node (lf 319495) (lf 113260301500446) (lf 319495) (lf 319495)) (lf 15637881001) (lf 53331750412361) (lf 1777849)) (node (node (lf 82209907429036952849055752) (lf 933942) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 3490079)) (node (node (lf 84628054252200188107210760) (lf 131956428636256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723570810909) (lf 9298167940976811344028) (lf 3473751)) (node (lf 990895282651824268) (lf 99135754527527676485877768) (lf 1630361895557480490) (lf 3506559))) (node (node (node (lf 92919001391241) (lf 12483584058) (lf 92919001391241) (lf 92919001391241)) (lf 837765199679471754) (lf 123709085573265) (lf 139104664395965)) (node (node (lf 5570256915) (lf 13826023502) (lf 5570256915) (lf 5570256915)) (lf 12148170901) (lf 1794139) (lf 3457327)) (node (node (lf 32437673631771) (lf 16912449638) (lf 32437673631771) (lf 32437673631771)) (lf 4228309039) (lf 53332555800609) (lf 3490145)) (node (lf 18144022437905) (lf 58829174300683) (lf 68726792233005) (lf 128652524994576))) (node (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (lf 96768768688294) (lf 50033618214931) (lf 3187075)) (node (node (lf 86321931657363) (lf 16913031292) (lf 86321931657363) (lf 86321931657363)) (lf 31339772715033) (lf 120410617757850) (lf 3440955)) (node (lf 87421711769739) (lf 1728707) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 10773348927599370633250) (lf 1679437) (lf 13577380161132188991536) (lf 10201374744))) (node (node (node (lf 5301854225) (lf 128654538260526) (lf 5301854225) (lf 5301854225)) (lf 132503030849681) (lf 16443416787) (lf 3522833)) (node (node (lf 47830836371463) (lf 15704342614) (lf 47830836371463) (lf 47830836371463)) (lf 11584834534455803985946) (lf 123709890977997) (lf 3342663)) (node (lf 1286173) (lf 56630687899719) (lf 1612345848116068390) (lf 3178869)) (node (lf 96218610196615) (lf 15906480269) (lf 1666395641519816786) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 128653330300956) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 5436465223) (lf 68727329415253)) (node (node (lf 3154370567) (lf 548918) (lf 3154370567) (lf 3154370567)) (lf 1080961229026295952) (lf 16443482325) (lf 3211543)) (node (node (lf 87421443301523) (lf 14630559834) (lf 87421443301523) (lf 87421443301523)) (lf 846779546229620890) (lf 139103053766861) (lf 3359055)) (node (lf 85837127663781805736280076) (lf 98530627489893313900199942) (lf 62129453998121) (lf 3187075))) (node (node (node (lf 10134560903) (lf 15369224222) (lf 10134560903) (lf 10134560903)) (lf 58827831877675) (lf 62128917192781) (lf 70926889558125)) (node (node (lf 114358941221000) (lf 12482953274) (lf 114358941221000) (lf 114358941221000)) (lf 98968060313746) (lf 53332287332377) (lf 3178789)) (node (node (lf 119309428007061) (lf 15704342629) (lf 119309428007061) (lf 119309428007061)) (lf 16980091067) (lf 6510338135) (lf 3391835)) (node (lf 2080595991) (lf 14564335817) (lf 129758144315562) (lf 10939924496))) (node (node (node (lf 900812294652502150) (lf 704547) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094009387) (lf 123709085524113) (lf 139104060407996)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 12685058197) (lf 12765570287955625000986) (lf 3424567)) (node (node (lf 50029725442059) (lf 138554572243056) (lf 50029725442059) (lf 50029725442059)) (lf 12617973936) (lf 106390194929471084095471648) (lf 3342691)) (node (lf 53328528777233) (lf 120410416455883) (lf 132507057873101) (lf 86871619387416))) (node (node (node (lf 86321394720907) (lf 11677384750) (lf 86321394720907) (lf 86321394720907)) (lf 26941189365777) (lf 981901281160872082) (lf 3326211)) (node (node (lf 954862087519248530) (lf 15369617486) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622745) (lf 53332555816989) (lf 3309885)) (node (lf 120409073885339) (lf 1679555) (lf 860261) (lf 3285391)) (node (lf 125356406538402) (lf 7315529805) (lf 132507057660081) (lf 10201481240)))) (node (node (node (node (lf 1335435) (lf 10603487262) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 114363102478534) (lf 16980549845)) (node (node (lf 9961593097067841011718) (lf 14630469686) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 63225878454323) (lf 48934106488855) (lf 3522841)) (node (node (lf 86871620378758) (lf 131956025983066) (lf 86871620378758) (lf 86871620378758)) (lf 102816283967642) (lf 123709890928797) (lf 3490127)) (node (lf 121508719730843) (lf 1646665) (lf 15638012073) (lf 3416479))) (node (node (node (lf 13355901063) (lf 10604134430) (lf 13355901063) (lf 13355901063)) (lf 58827831861259) (lf 123709085573325) (lf 68726792364093)) (node (node (lf 936845489248239752) (lf 15369453626) (lf 936845489248239752) (lf 936845489248239752)) (lf 7852171315) (lf 123709622493337) (lf 3326245)) (node (node (lf 972878684850667668) (lf 933989) (lf 972878684850667668) (lf 972878684850667668)) (lf 16980091061) (lf 6376087631) (lf 3244381)) (node (lf 10671571094) (lf 15638012041) (lf 68727060930667) (lf 13087408144))) (node (node (node (lf 614411) (lf 15033172003) (lf 614411) (lf 614411)) (lf 7315365933) (lf 8855378520966094717072) (lf 1056831)) (node (node (lf 14161240211) (lf 1597542) (lf 14161240211) (lf 14161240211)) (lf 34638307581975) (lf 121510733373595) (lf 3178809)) (node (lf 32437673615371) (lf 12617973936) (lf 15101296856) (lf 3506535)) (node (lf 352291) (lf 129207314800843) (lf 1135037413930598604) (lf 10200989720))) (node (node (node (lf 2080514059) (lf 113261375242286) (lf 2080514059) (lf 2080514059)) (lf 62125695688721) (lf 5973385299) (lf 3482023)) (node (node (lf 30238650343447) (lf 13825359950) (lf 30238650343447) (lf 30238650343447)) (lf 12416524441) (lf 68725987057741) (lf 3195205)) (node (lf 120407194820747) (lf 1876169) (lf 1908965) (lf 3482023)) (node (lf 56628540153895) (lf 14832738507) (lf 132506990543024) (lf 10940022812)))) (node (node (node (node (lf 873787397950750854) (lf 102265185058846) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653513) (lf 1712209) (lf 2007225)) (node (node (lf 3288604689) (lf 835638) (lf 3288604689) (lf 3288604689)) (lf 63225610002451) (lf 12617996333166656897094) (lf 3359007)) (node (node (lf 48932092846103) (lf 15369764960) (lf 48932092846103) (lf 48932092846103)) (lf 33539064438813) (lf 139103053717661) (lf 3359063)) (node (lf 990878240020267148) (lf 5973352521) (lf 1630362445917470794) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 442403) (lf 40133852274697) (lf 40133852274697)) (lf 129205167055019) (lf 132505178595529) (lf 14020102025498287898684)) (node (node (lf 3422740499) (lf 12483182650) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 15101272217) (lf 3326251)) (node (node (lf 1269787) (lf 15704342630) (lf 1269787) (lf 1269787)) (lf 4228341815) (lf 6375989279) (lf 3408225)) (node (lf 18144022470681) (lf 58829979623499) (lf 68726792478765) (lf 123154966773776))) (node (node (node (lf 10403029131) (lf 15704342563) (lf 10403029131) (lf 10403029131)) (lf 3154468903) (lf 63227757764691) (lf 8658067553)) (node (node (lf 29139004497941) (lf 16107724912) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579116744491030) (lf 120960977617050) (lf 3326265)) (node (lf 50031738707979) (lf 811075) (lf 1859683) (lf 3309929)) (node (lf 1400995) (lf 8043708269824413548682) (lf 62129722695729) (lf 10201251864))) (node (node (node (lf 3154255879) (lf 11677769774) (lf 3154255879) (lf 3154255879)) (lf 132503030849705) (lf 7852499029) (lf 3211535)) (node (node (lf 47830836371475) (lf 827478) (lf 47830836371475) (lf 47830836371475)) (lf 32439015923739) (lf 68725718491165) (lf 3342661)) (node (lf 6862900449933387776138) (lf 1026937276964864194) (lf 57731273482279) (lf 3424627)) (node (lf 56628540137479) (lf 15906513101) (lf 64329148555315) (lf 13087506460)))) (node (node (node (node (lf 581639) (lf 10603905054) (lf 581639) (lf 581639)) (lf 15637749897) (lf 62127843434569) (lf 16443580633)) (node (node (lf 97316510998665) (lf 16912449590) (lf 97316510998665) (lf 97316510998665)) (lf 92487031319405306755432466) (lf 1777753) (lf 3522847)) (node (node (lf 84122774184073) (lf 15033319520) (lf 84122774184073) (lf 84122774184073)) (lf 68723570745373) (lf 9298167940976811278492) (lf 3490135)) (node (lf 1302559) (lf 14027399367) (lf 130307900137643) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 1597475) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981793255562) (lf 132505178595473) (lf 139104127525053)) (node (node (lf 5570453523) (lf 704579) (lf 5570453523) (lf 5570453523)) (lf 16443154611) (lf 51133398278171) (lf 3522863)) (node (node (lf 50029859676187) (lf 131957099724906) (lf 50029859676187) (lf 50029859676187)) (lf 4228309023) (lf 53332287299617) (lf 3514795)) (node (lf 53328528793625) (lf 58829979607051) (lf 110016382146554406048989228) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 933923) (lf 13624500363) (lf 13624500363)) (lf 11812593834) (lf 63227757748243) (lf 3195139)) (node (node (lf 99516339626131) (lf 13825130574) (lf 99516339626131) (lf 99516339626131)) (lf 1405154423445291048) (lf 1810525) (lf 3473723)) (node (lf 102815008792731) (lf 1859779) (lf 106994141370980030466244642) (lf 3178861)) (node (lf 1384611) (lf 5436448843) (lf 13577380161132188794928) (lf 15369175064))) (node (node (node (lf 5301985297) (lf 131953073193006) (lf 5301985297) (lf 5301985297)) (lf 11879653521) (lf 14295916693) (lf 3178773)) (node (node (lf 47832447049751) (lf 16107044950) (lf 47832447049751) (lf 47832447049751)) (lf 11584834533905444192282) (lf 139103322218715) (lf 3490121)) (node (lf 51131384569883) (lf 56630687948871) (lf 1612345298024710182) (lf 3277173)) (node (lf 92370185240710) (lf 8707854109071898132620) (lf 1666395641519816754) (lf 123155772080156))))) (node (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 5302214727) (lf 68727329415221)) (node (node (lf 5301854215) (lf 1597494) (lf 5301854215) (lf 5301854215)) (lf 1466419) (lf 14832803989) (lf 3408153)) (node (node (lf 87421443301511) (lf 15369715802) (lf 87421443301511) (lf 87421443301511)) (lf 103366643826858) (lf 121510733389981) (lf 3408207)) (node (lf 85837127663781805736230924) (lf 98531217785703672605851654) (lf 13282160193960214593576) (lf 3219847))) (node (node (node (lf 11208302727) (lf 10604036126) (lf 11208302727) (lf 11208302727)) (lf 32438747488267) (lf 53331750395921) (lf 68727329366109)) (node (node (lf 936845489248239752) (lf 119859250413626) (lf 936845489248239752) (lf 936845489248239752)) (lf 1482805) (lf 53332287234073) (lf 3195173)) (node (node (lf 119309428007049) (lf 15705350250) (lf 119309428007049) (lf 119309428007049)) (lf 139100906021045) (lf 6510338127) (lf 3440987)) (node (lf 86441664369572614550798358) (lf 15638077641) (lf 1062978719843958954) (lf 95667175669776))) (node (node (node (lf 1138699) (lf 1335382) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 132505178546321) (lf 1139544861982818492)) (node (node (lf 12013723795) (lf 1597541) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 12765570287955624935450) (lf 3473719)) (node (node (lf 50031738724379) (lf 16912449650) (lf 50031738724379) (lf 50031738724379)) (lf 1540280) (lf 106390194929471083827036192) (lf 3408231)) (node (lf 53328528744465) (lf 129206509478091) (lf 139104127639757) (lf 10200834072))) (node (node (node (lf 112710479126669) (lf 102266258800686) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 116562394103954) (lf 3350935)) (node (node (lf 1237015) (lf 13825261646) (lf 1237015) (lf 1237015)) (lf 12416524441) (lf 68725718605853) (lf 3350935)) (node (lf 102815008776339) (lf 1745091) (lf 893029) (lf 3375473)) (node (lf 1368103) (lf 7315628109) (lf 132506789224625) (lf 138548666662936)))) (node (node (node (node (lf 1597579) (lf 10940039198) (lf 1597579) (lf 1597579)) (lf 12416524455) (lf 13960339658) (lf 16980549813)) (node (node (lf 9961593105863934033926) (lf 15033172022) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 63225475784723) (lf 52232641470487) (lf 3244315)) (node (node (lf 86871553228934) (lf 14630666330) (lf 86871553228934) (lf 86871553228934)) (lf 1548349) (lf 139103322218701) (lf 3162451)) (node (lf 103914386137229) (lf 5436416071) (lf 1080992018976014504) (lf 3506557))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (lf 90067113590792198824411146) (lf 132505178595533) (lf 14020102025498824900700)) (node (node (lf 1204243) (lf 12483084346) (lf 1204243) (lf 1204243)) (lf 4094107701) (lf 14564368537) (lf 3309863)) (node (node (lf 7969822186296669536392) (lf 1876082) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980091037) (lf 6376087583) (lf 3342685)) (node (lf 1302682) (lf 1663051) (lf 62129722712141) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 15033720928) (lf 2885902347) (lf 2885902347)) (lf 1433647) (lf 8855446076609772716176) (lf 778303)) (node (node (lf 14161436819) (lf 15704342595) (lf 14161436819) (lf 14161436819)) (lf 11437260579666835947558) (lf 120410684874907) (lf 3211577)) (node (lf 50029859659787) (lf 581699) (lf 15101296848) (lf 3178857)) (node (lf 417827) (lf 120410416439435) (lf 1135039063399366860) (lf 102264782405656))) (node (node (node (lf 3154255883) (lf 11677646894) (lf 3154255883) (lf 3154255883)) (lf 62125695672337) (lf 6241820755) (lf 3514795)) (node (node (lf 47830836387863) (lf 138552290541646) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 53332555702301) (lf 3227973)) (node (lf 120409073901723) (lf 1745101) (lf 1941733) (lf 3506545)) (node (lf 30239724199943) (lf 15906480331) (lf 132506722107568) (lf 95667980976156)))) (node (node (node (node (lf 1105927) (lf 10603749406) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 53331750412365) (lf 1908953)) (node (node (lf 5436088337) (lf 15704342582) (lf 5436088337) (lf 5436088337)) (lf 63225878437907) (lf 12617996333166656897046) (lf 3408159)) (node (node (lf 84628054144109948558278664) (lf 15033221216) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723570860077) (lf 139103053652125) (lf 3408215)) (node (lf 990895282651873428) (lf 7047094345) (lf 1630362445917470762) (lf 3441023))) (node (node (node (lf 84122371432583) (lf 1335350) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 114912858284177) (lf 139104664527069)) (node (node (lf 5570224147) (lf 138550948364346) (lf 5570224147) (lf 5570224147)) (lf 12416622771) (lf 14564270233) (lf 3408175)) (node (node (lf 17044376608787) (lf 16107044966) (lf 17044376608787) (lf 17044376608787)) (lf 4228341807) (lf 1843297) (lf 3440993)) (node (lf 18144022470673) (lf 58829979639883) (lf 68727060930637) (lf 15369109520))) (node (node (node (lf 13624254603) (lf 15704809578) (lf 13624254603) (lf 13624254603)) (lf 11142112670088899674150) (lf 63227623530515) (lf 8657969249)) (node (node (lf 46731190542357) (lf 933955) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 120960977551514) (lf 3359035)) (node (lf 85232590957988797898440714) (lf 1630403) (lf 63229100089443) (lf 3359083)) (node (lf 1466531) (lf 8634004080183119200394) (lf 70926084153393) (lf 119856968712216))) (node (node (node (lf 5301739527) (lf 15369355310) (lf 5301739527) (lf 5301739527)) (lf 11879702673) (lf 14564368595) (lf 3244303)) (node (node (lf 47832446984211) (lf 1876054) (lf 47832446984211) (lf 47832446984211)) (lf 11584834534455804051498) (lf 105181121517887267174711324) (lf 3162439)) (node (lf 8043492070650799079562) (lf 1630279) (lf 1612345848116297798) (lf 3506547)) (node (lf 88858040197222780681601030) (lf 15906611405) (lf 64329148424243) (lf 113260167282716)))) (node (node (node (node (lf 2617434119) (lf 119857371365406) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 62128917192783) (lf 16443449529)) (node (node (lf 114910844559501) (lf 12482797626) (lf 114910844559501) (lf 114910844559501)) (lf 102816485367955) (lf 53332287348821) (lf 3178785)) (node (node (lf 101715094462601) (lf 138553498501216) (lf 101715094462601) (lf 101715094462601)) (lf 11658900734476825231388) (lf 9298154428528259072156) (lf 3539287)) (node (lf 18144022454295) (lf 14564270279) (lf 129758144512202) (lf 83572547584016))) (node (node (node (lf 110512261177481) (lf 1597603) (lf 110512261177481) (lf 110512261177481)) (lf 1053944578863022218) (lf 132506252353741) (lf 139104597410012)) (node (node (lf 10134659219) (lf 1597526) (lf 10134659219) (lf 10134659219)) (lf 12685090997) (lf 51133398212635) (lf 3162419)) (node (node (lf 32437539397651) (lf 15704408170) (lf 32437539397651) (lf 32437539397651)) (lf 4228243487) (lf 106390194929471084095537232) (lf 3539297)) (node (lf 53328528793617) (lf 99739700883462732043010058) (lf 110016824868412175078228012) (lf 9664610320))) (node (node (node (lf 15944059559947) (lf 1335410) (lf 15944059559947) (lf 15944059559947)) (lf 11812593830) (lf 102157552558725185994768402) (lf 3227907)) (node (node (lf 99516339658901) (lf 119860592590926) (lf 99516339658901) (lf 99516339658901)) (lf 1405154423310975000) (lf 53332555817045) (lf 3506491)) (node (lf 120407194837147) (lf 630857) (lf 125359560868002) (lf 3244397)) (node (lf 1482921) (lf 6241755211) (lf 13577380161131920359472) (lf 10201382936))) (node (node (node (lf 3154370571) (lf 11677876270) (lf 3154370571) (lf 3154370571)) (lf 16174686377) (lf 14832836821) (lf 3277077)) (node (node (lf 47832446984199) (lf 933974) (lf 47832446984199) (lf 47832446984199)) (lf 103916399648939) (lf 123709890977949) (lf 3162443)) (node (lf 85835946946058649289785356) (lf 47834057990151) (lf 1908841) (lf 3309941)) (node (lf 1384489) (lf 1695823) (lf 1666395641519685682) (lf 10469810204))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25263da826d10e5 0x10224a5c5670b7d 0xdd24a6c41f0a4e 0xe74207494f874a) (w 0x1e43dc49518826 0x1a563c9869492a7 0x1d244aac7830d71 0x2566218840e92af)) (q (w 0x22a24adc1350611 0x544457495d82a2 0x1a54399495f9212 0x19cc3c8865092c3) (w 0x25963c9873292c7 0x194439987930f21 0x1b5a4b4c54712cf 0x10ac3dc496b8f26))) (q (q (w 0x10ac3d1496d926e 0x1cc4355496f9056 0x25c61b081db0de6 0x15f44b9c66d0e95) (w 0x25de1e684d092eb 0x25e61ac835d0b3d 0x253a4bdc3770825 0xfac208497d87d6)) (q (w 0x26063c9876692ff 0x10dc1ba49838f22 0xea401844318862 0x2616338869c8063) (w 0x16fc37787810ebd 0x8d413045bf86c2 0x26260f88256930f 0x19424c5c4150821)))) (q (q (q (w 0x19c43ce498d8f36 0x1a7634e898f8ca2 0x6ba4c8c3770821 0x6c24c9c1b1018a) (w 0x14944784995820e 0x14ac48149978a46 0x10424cbc99711e6 0x1e1435f49998876)) (q (w 0x266e2e185e88d7f 0x15342a7847712f9 0x167a4cec4d709aa 0xb840f2499f8b86) (w 0x268e25a81329343 0x26963c5878d0e69 0xc224d3c4390aa1 0x211c00a49a98652))) (q (q (w 0xcbc41749ab917e 0x26be39e873a935b 0x1542385c76d0e15 0x1cf438649b18886) (w 0x19ae33586c48e1b 0x207a4b0c9610a89 0xcd440a49b38a56 0x1c8e3c98722936b)) (q (w 0x19bc36f49b78e66 0x26ee3c686d89373 0x26e439449bd8d2e 0x230c42580149373) (w 0x26fe39187889097 0x270643188db0029 0x270e42788c50029 0x2716450883b0029))))) (q (q (q (q (w 0xdd24e3c333068d 0x143c28589c98866 0x27224e5c54d0aa2 0x1e5c32849c989f6) (w 0x2736216854e8f2f 0x12b44e7c3750a1e 0x1b2a4e8c9cb0966 0x142c1ba498f931e)) (q (w 0xb9c4d049d38a1e 0x14141e284d69343 0x14b429888f093ab 0x1aee33686ba93af) (w 0x2766293853111e5 0x23724edc42d06e9 0x5d24eec81b0a66 0x20724efc00f0026))) (q (q (w 0x27764ee85350a62 0x2786445852b1119 0x278e47b852b120d 0x13424f2c16d0029) (w 0x1b224f3c35906b6 0x1a6c16989e98cde 0x15bc2b8863e93d7 0x1c663c1871893db)) (q (w 0x1a624f7c7930e29 0x31408749f18cd6 0x221c41b801493e7 0x1af633886bc93eb) (w 0x1cca4fbc50506e9 0x27ee24c89f993de 0x1a6a4fec78d0f15 0x1e1c353466f8cde)))) (q (q (q (w 0x79234dc1db0d9e 0x21944ffc32104e6 0x28064418893106e 0x23dc42389ff10dd) (w 0x5ac0d749ff914a 0x22244e8889c9407 0x792502c8871126 0x2682431c93310c6)) (q (w 0x268241bc893106e 0x220241dc83b115a 0x792503c86304e6 0xd82504c8f7108e) (w 0x75c1834a0b8dd6 0x15c43204a0d83aa 0x28344d08a0f8ade 0x227419d8a069343))) (q (q (w 0x76c33386ac940f 0x1ab606484d48ccf 0x59c506c1050359 0x14cc29288209423) (w 0x285619283089427 0x285e45485251149 0x5bc0b581671095 0x286e13c83449433)) (q (w 0xbe450ec9bb0d85 0x14942a24a1f85aa 0x288e3c987049443 0x1c5c512c78d0e49) (w 0x268e17589a2944f 0x28a6427891503c9 0x153a362c9550d89 0x1f8a4aac40f07da)))))) (q (q (q (q (q (w 0x392515c7e70ca6 0x28b616284870322 0x23da1c5c3570715 0xdd2517c8250a66) (w 0x153c205835907da 0x2fc5164a31885a 0x26ce4d9881c9467 0x26cc299852f11e1)) (q (w 0x206429988be9367 0x28de22c8908946b 0x20ce419886b0029 0x210e45d88430029) (w 0x284c47985291039 0x28e62ab88289427 0x155c48c4a3b905a 0x1ff409e8902947b))) (q (q (w 0x2906119825c947f 0x22bc413813b1005 0x1e6e39e879a9487 0x29161d283ab0bdd) (w 0x240a3b5c66d0ed5 0x291e3fe891f09ce 0x29262b783f50b9d 0x2792525c7930ead)) (q (w 0x6c40d78107020a 0xc6411482fa93cb 0x1dd63c18774949b 0x17ac48d4a4f8db6) (w 0x17aa528c5ab0b5a 0x7c44844a538b56 0x1e343614a55911a 0x148252cc77314af)))) (q (q (q (w 0xd9c4f384db02be 0x296e1ac835b06ca 0x6ba52ec2bf0665 0x15bc2e64a5f82de) (w 0xadc15f830894c3 0x21bc13c85ea94c7 0x16ac2d681f111fa 0x1e243618635059e)) (q (w 0x1b5c36c86730cd2 0xc6414984f105f2 0x5bc0af8a170ff2 0x265c327864b026a) (w 0x222c0d788f31426 0x23e447f890111f6 0x1b66509861905ae 0x28a2532c293143d))) (q (q (w 0xb8c17486d90a4a 0x299e1098a088db3 0x1962534c23d0619 0x43528a6b8f0a) (w 0x88c1158a6d83b6 0x8ae3c687728447 0x193c2fe8a5905a9 0x1dcc3c6874694b3)) (q (w 0x123c24986010afa 0x124e24180e4891f 0x2537c3af0b29 0xe2a32cc65b0cb2) (w 0x2c085465b873a 0x57c0d74a718006 0x1d1e4dd874694e7 0x29d616a829311fd))))) (q (q (q (q (w 0x166253bc23f04c1 0x136c33983af0eae 0x29e631a80c90f12 0x23fa53dc1af1425) (w 0x98443781f114ca 0x193c073802b047e 0x26ac0b78135108e 0x240418c816d02d2)) (q (w 0x1da2532ca730ff2 0x29940d84a7d93fa 0x5bc50b888b11f2 0x29964cb8a1314f6) (w 0x16453fca710365 0x270c5288a789503 0x6cc0f2802b0422 0x2a0411f816f0642))) (q (q (w 0x97c12e8345043e 0x213c50989970c96 0x7f2528c919122a 0x166410f8261005e) (w 0x10542078411075e 0x19a43ab87690bba 0x18d43c4878b0ce6 0x9cc13c891b0b5a)) (q (w 0x213c3258a5104c6 0x1d5e4ec88e11232 0x1042528c30f068d 0x1ab40d94a79805a) (w 0x5b453f46ad82d2 0x6c40158a7694ff 0x1ab44e181af02de 0x279453f875709ba)))) (q (q (q (w 0x284c292884f132e 0x296c48f86d914a2 0x265c5098a650a4a 0x1b7435d82568eaf) (w 0xa4c48b82f703e2 0x149432783190452 0x22a44478525123a 0x29cc3fe826314be)) (q (w 0xd2c4cb8a130a4a 0x247c48c875710e6 0x1b6636c8a650a4a 0x196e209865b081d) (w 0x97a3abc78d0d6d 0x7541304027804e 0x299653b89e583a6 0x77c13f83330689))) (q (q (w 0x29fe21a837494ef 0x2a06327829305f9 0x167a338c6710dc1 0x23741e688f70abe) (w 0x13c418c86350b56 0x240429285270c96 0x1b6452d8a730ff2 0x7544cb8a130a4a)) (q (w 0x19ce36b86730f12 0x6b436bc0c908cd 0x1b8626d84d708f2 0x19cc540813514f5) (w 0x3240d64673843e 0xf340b786e09503 0x265c45f88dd114a 0x284c29285270db2))))))) (q (q (q (q (q (q (w 0x2a0e07381b28dc3 0x149444586730dc1 0x1b8601681b08ce7 0x19ce292867311fd) (w 0x2a161e6855f0b51 0x2372543c1f10af9 0x1b6447b8847150a 0x296c33985250a4e)) (q (w 0x15ac2af46739426 0x25ac3c44a5b83b2 0x19ce339899692d7 0x16a2542c66d0d8d) (w 0x1682544c05900b6 0xf342094a8b8b56 0xb44ec88e1151b 0x5a40b689c30db2))) (q (q (w 0x284c0d88673132e 0x135c23c86d6951f 0x265c33988c509b6 0x1b5e5478a130366) (w 0x1b5c1e689d911c1 0x1b5e36c8673132e 0x1b66470852511b9 0x2a3e4ec8997079a)) (q (w 0x1c12548c5c30b41 0x180c31f47059302 0x2a4e11a825c9303 0x4c254ac325060d) (w 0xc3c3214a97842a 0x28741674a998c06 0x2a762e1863e9537 0x180254fc3ad0c41)))) (q (q (q (w 0x1640d74aa18526 0x27de28089f69547 0x276436c4aa589a2 0x26ac29289c28db3) (w 0x104c36c49d9805a 0x6c40b6816913b2 0x265c5478a13035e 0x2a9e15e8642951f)) (q (w 0x26023abc7570ee5 0x1ed23b9c5fb0b56 0x13524c0c82100f2 0x18541a34aa982e2) (w 0x2ab63b6875a9557 0xb1c31f4aaf8dba 0x83412e4ab18c8a 0x83401581fc9567))) (q (q (w 0x982106c25d04c2 0x1d2a55aca6500b2 0x2ad4439474b950a 0x190a542c1e703e2) (w 0xa4c17c4ab7865a 0x2aee11485989573 0x1b0c55ec78d0eb1 0x5b44ec81b0957f)) (q (w 0x104c50986ad09ae 0x165a560c9970db2 0x2b0e11482fb155e 0x1b5c47b89f71581) (w 0x103c1ce8357132e 0x2b0a560c6d90826 0x2ad448b88730aae 0x18fc017830f0b56))))) (q (q (q (q (w 0x11ec00a8a170c86 0x119c09a816d02de 0x247426886ad09ae 0x213c48a891913ee) (w 0xd5c1ce8ac10a4a 0x1b5c3278413081e 0x1b644cb8a13151e 0x27640d88a129583)) (q (w 0x1b641e78a130d5a 0x6c24eccac1132e 0xc943214ac38056 0x1354233847b158b) (w 0x223a563c6ad02de 0x19b436e82f70526 0x21cc11485990eb6 0x8fc2e585e504ba))) (q (q (w 0x190c31f830f0b56 0xf141d786d70c9e 0x213c4cb8ac1079e 0x10445478919122a) (w 0x19b650b86d913b2 0x28a3adc47b08cd 0x123c52c484f84fa 0x245c1498a850aae)) (q (w 0x180c3ad84d5111e 0x24745638a170cda 0xd6450986d70d5a 0x149448c89971582) (w 0x13340d7448f951e 0x284c560848f0cdb 0xc94320448f932e 0x1b5e2f285ca8d5b)))) (q (q (q (w 0x27664cb8a5f1425 0x23e447f85570b35 0x19a636186690eb2 0x87c114820d10dd) (w 0x2a3c47d83af0cd2 0x2b0442389d9142e 0x7c447c4669891e 0x21bc3348a750eb3)) (q (w 0x5a400a802b14ca 0x193c073888b14f6 0x2b041e783591426 0x211c54789970db2) (w 0x6c44ec8a17091e 0x19c417b448f9426 0xd641ad84da8cd3 0x1c3e3c2870e8db3))) (q (q (w 0x1e1437f48478dd6 0xd841df86eb0dff 0x272627c89c8932f 0x152a4ecc54d0aa2) (w 0xf3426d4a138872 0xc340ea8a68942f 0x29a613185dc94b3 0x18d253dc1e705a5)) (q (w 0xb0c3244a858b5a 0x2b062d685dc951f 0xdd23a4c7830e91 0x2a8c12e478389f6) (w 0x2b2623f8374958f 0x95a565c05904b9 0x2b3616986c58d8a 0xdd2567c4b106e9)))))) (q (q (q (q (q (w 0x295c3924ad1873e 0x1e0e27c878294af 0x1652569c2870619 0x16c20747738ee6) (w 0x1d2e3a582d295ab 0x104256bc23704c1 0x2b6e2a88ad9873e 0x104a4edc43313b5)) (q (w 0x10e42054add86ae 0x212c29589aa95bf 0x1f443e4801495c3 0x1f461ac8adc8f93) (w 0x2b8e1a582bf0691 0xd840008a6b0dd5 0xa241488a6c8dd7 0x7760ee801494d7))) (q (q (w 0x6ba572c44306e9 0xfcc2a64ae782da 0x14ac46e4ae98aa2 0x6c24ebc9d711be) (w 0x14c44724aeb818a 0x5a40d74aed91ee 0x153c1d2854c95df 0x2bce240863e95e3)) (q (w 0x2bd645f85311175 0x2bde474853111f5 0x2be647e853111d5 0x242257dc6c505a9) (w 0x21c257ec8f90a56 0x243257fc86f0a56 0xdd2580c8fd0a56 0x147201fc1e1007e)))) (q (q (q (w 0x151a28dc51b06de 0x1cf43b7451d8856 0x2c161e6840a9607 0x2c1e43280790f51) (w 0x1352584c27704b9 0x69a585c4db07da 0x1a5a586c53301de 0x11042a74b0f8f1a)) (q (w 0x2c4e4b385429623 0x130c58aca250f29 0x19542718b178ca2 0x295c1684b198a46) (w 0xcd422c8293098a 0xec41dc86ea94af 0x2c344de82fa9637 0x16c1eb49bd8276))) (q (q (w 0x173258ec4d509a2 0x5bc18445cd87ee 0x166c17a8600963f 0x2c8e13f85ea9643) (w 0x112592c5ad0b29 0xa610c80290746 0x1160a88339034d 0x1baa10ccb0f0e49)) (q (w 0xdd2392c45b08a6 0x2b3a587c4b3095a 0x10fc5724acf8956 0xedc09e84c695cb) (w 0x2ca62e685e8964f 0x2cae15e82c7060d 0x2cb619c813b034d 0x2cbe3cf81b70f85))))) (q (q (q (q (w 0x2cc622a828b12e1 0x982599c4e3098d 0xebc2074ab39566 0x13144db8542966b) (w 0x19943738702966f 0x167a59cc0010782 0x2c0c39d4b3b8b8e 0x160421485d89607)) (q (w 0x2cfe0ae81ae967b 0x1c724c7c98f05a1 0x69a4f4c2d113d2 0x27c41684b418d3a) (w 0x17625a1c1a713e3 0x9f41a54b45883e 0x2d261978346968f 0x1e6e328879b0e39))) (q (q (w 0x1a740224b4b8932 0x2d363ca86508d3b 0x1fba5a7c4f11625 0x138c27288810652) (w 0x1e2c3c68b4c8653 0x2d4e2718b1296a3 0x1e525aac323068d 0xd823c5c78b0f1a)) (q (w 0xb3424c46f58dea 0x1e4c3a687150afa 0xb3639d87330e7a 0x1c5607e833d1695) (w 0x28a3a6c33d10c9 0x10e4207411f823e 0x1e444b2853e8f27 0x1c7639e871c8f23)))) (q (q (q (w 0x1e2e328878b0c69 0x10223caca89035d 0x1e724b2c551082a 0x194417e8b4b8ce2) (w 0x2d660d7881096af 0x98c5adc2d70695 0x2d7e0d6881096bb 0x1532365c6e90d95)) (q (w 0x10542054b6193a6 0xc6417c4b6386ee 0x2d9e207886c96cb 0xd2a5b4c02d0825) (w 0x9fc5b5c5ef0436 0x2dbe16b834696db 0x18d25b8c2d70689 0x1cee39d873d0f1e))) (q (q (w 0xb523c7c49d0a99 0x26dc2a24b738d96 0x2dd607e81a6936f 0x2dde1fb83f50a95) (w 0x125a4c1c9830ca1 0xd2a39bc7370e32 0x1bbc1b04b798bca 0x2dee1e8840e8ddf)) (q (w 0x16925bec4151669 0xf1c2074b7f875e 0x54417e4b8193b6 0x2e065c083749707) (w 0x2e161e584fb09a1 0x131a5c3c0e70361 0x27e429f4b8982a2 0x1bcc1b04b8b8932)))))))) (q (q (q (q (q (q (q (w 0x2e3612585be8de7 0x103a3ccc7990ca1 0x161a5c7c3c7085e 0x2e462bb857d040a) (w 0x19425c9cb8f06e9 0x211c1b047918f22 0x6fc14187a6908f 0x1ca639e8728972b)) (q (w 0xb425a5cb4b0ca1 0xcd44334b9781fa 0x167c02e83d49733 0x2d2c17c4b9b8b42) (w 0x1d363a688109697 0x15125cec0fd10c9 0xc3c1a2496792ce 0x2e8609a84c4973f))) (q (q (w 0x2c563288b150989 0x2e8e2a7847f0aa1 0x5745d2c3230611 0x2ea606381ac974f) (w 0x25325d5c37d0811 0xd7452d4bad86fa 0x19ce29b867294b7 0x1842232c35b08c9)) (q (w 0x75c15246118ae2 0x8ee0ea823a854b 0x8f211fc1d5047d 0xd641ea423d83aa) (w 0x119e1ad846687ab 0x7f2234c35b08d1 0x75c15141fd83a6 0xa860eb82a08547)))) (q (q (q (w 0xf62120c1d50481 0x15bc2e543d986b2 0xf5e1ac83d68b97 0x163a4bec35912f9) (w 0x15bc2e7458f8ada 0x1d6e1ad875a8b9f 0x8c22afc1d90abd 0xd441e14231839a)) (q (w 0xf061a883c08787 0x161a1dfc351077d 0x15a430545878aca 0x18262b486088c17) (w 0xa6a14ec1cf0539 0x73c14c429b839e 0x7de0e581f68533 0x16f22e0c5670b81))) (q (q (w 0xd4c23145bd8ace 0x117e1a9845e88c7 0x8ba230c35308c1 0x72c0fc422f839a) (w 0xe1e1a7838683f3 0x156a1c2c34f0709 0x7442ac455b83a2 0x15760e8855c8ab3)) (q (w 0x11236bc56f0dad 0x148c59940458a5e 0xc61c480309667 0x1472106c9e50419) (w 0xcf45ba451d8cae 0x29d619a8a7493cb 0x287a59cc3511671 0x7341114a1f866a))))) (q (q (q (q (w 0x2c6e1a88b1a8447 0x2d4a4dec3391379 0xd4c3924b538a46 0x2dd62928b8a8e4b) (w 0x28c259bc523166d 0x193c1664a3186d2 0x2cc61a98b30859b 0x2331c6630001)) (q (w 0x197400046658cca 0x197e32f80008cbb 0x76a000c6610001 0x1a9c0ed46618d4a) (w 0x1a9e35481da8d4b 0xd820edc6ab03b5 0x1bc41b046a98dda 0xe6e37e839a86c3))) (q (q (w 0x1a42328c79d0ca1 0x1db433c46918f1a 0x1a2e39e868a8cf3 0x19ea1cdc73d0735) (w 0x1ba4346467b8dd2 0x1a4e37486928d1b 0x1bda355c7850e81 0x1e1434146e98f0a)) (q (w 0x1ac63c286b08d07 0x1a9232ec7870cb9 0x1e1c35446a58f0e 0x1bb63c087528d53) (w 0x1bba32fc7810cbd 0x1d9400046ef8f02 0x1a9e3b286a68003 0x1a8a1b0c76506c1)))) (q (q (q (w 0x1cc433146a38e62 0x1bc639886f28cc7 0x1ad2340c6e70d01 0x1b9c36a46b58dce) (w 0x199637386648dab 0x520e9c1d30029 0x75400a41d983b2 0x75e0eb801483ab)) (q (w 0x52373c80f0029 0x217c00a46f390a6 0x1bf642d80148def 0x52398c7ed0029) (w 0x1e9400a473d90ae 0x1e00381e4802b 0x792006c00d03c9 0x20fc0f240118022))) (q (q (w 0x156e1aa855a83cb 0x15722acc3550ab1 0x158c2ad455d86aa 0x15662b185588ab7) (w 0x157a2aec5630ab9 0xd740ec455f86ba 0x79646481e483b3 0x1b9a36bc3f50dad)) (q (w 0x233437946e79032 0x1bde46c86f68de7 0x1cc237ec8d50df9 0x234439e47318fea) (w 0x563d680148e7b 0x27923a0c3251341 0xcdc52647538a66 0x1db60da89bc8ecb)))))) (q (q (q (q (q (w 0x1c523c0c65516a5 0xdc451847158a66 0x1e1e2958a568f0b 0x126a3c6c1cf1661) (w 0x289438c84c9034a 0x2eaa3cecb4d0f2e 0x1fb643687a5876e 0x1fb2407ca250e0d)) (q (w 0x2d923f6c4150872 0x1c0eb483f828e 0x51c3f74853801a 0x215e26e8511098a) (w 0x2c5a42dca251699 0xfdc2f6485f876e 0x26f602c823c9343 0x279600580cd14b1))) (q (q (w 0x1b02518c9830bb9 0xf142074a4d8cc6 0x2c5e09a81ae94af 0x29842f44b319022) (w 0x2c94556879896a7 0x6ba5c5c87b10fa 0x260c2ec4bab82b6 0x2c9e2738b269307)) (q (w 0x2c425d7c3ed081d 0x29f43184bb18a22 0x19943894bb38bba 0x440038832976b) (w 0xb9c1708bb7801a 0x2a0a5dcc877068e 0x140bc4bbb826a 0x21f42d6878a977b)))) (q (q (q (w 0x216c263478b90f6 0x2f0655e8594977f 0x2e7a5e1c3250c89 0x16b45184b9f85ae) (w 0x2f1602983be9463 0x153a5e3c3eb09a1 0xc3c1a44bc98872 0x130a5e6c2631797)) (q (w 0x11643f6880f901e 0x10e443683b70a5a 0x131451384968fdb 0x4d409e8b58979f) (w 0x2d443194bd1898a 0x2f4e073849a96a3 0x1e941db8bc10e0d 0x2e6c43d85570b5a))) (q (q (w 0x2f06438886b10da 0xd245eac2e90509 0xc0c5ecc34717af 0x2f625edc5a1035e) (w 0x21ec2d68635061e 0xcd4408886717b6 0x2f6e432887d067a 0x2f6c5a68a2517a1)) (q (w 0x22045248bc10876 0x21c4437845910fa 0x2f063f7841510fe 0x258c262833d1661) (w 0x13745e087890e46 0x21c4437845910ca 0x21e452d8ba310fe 0xdd427c850d0a16))))) (q (q (q (q (w 0x1dba598c86b10ee 0x2bfc5984bc18e52 0x21ac43b837509f2 0xb8c1748bb69663) (w 0x2f6e3108bd190ee 0x1fb443d8b9b0bc2 0x21e4438886b0872 0x13e426e886f1746)) (q (w 0x121423f8b3114b6 0x21fc435887706ea 0xc1c584109663 0x17dc2624bdd87b2) (w 0x18ca5efc633107e 0x16ac53445f78bee 0x2d0e1498b4297c3 0x125a5f1c5cf0b3d))) (q (q (w 0x2cc42a64be581e2 0xdfc1bc8b1a9663 0x2fa6378875497cf 0x2fae2de86f10ec1) (w 0x12542ca8aad0e35 0x11641db837d0aae 0x25ee4bd84948e37 0x2c325f6c4cf081d)) (q (w 0xf8459c4b0d8376 0x2fc6142834a97df 0x2fce0b681691065 0x21dc1ba84ab1661) (w 0x1bec1c34b3190d6 0x172c31f4bf58cca 0x13525fcc60d17ef 0x183431f4bfb826a)))) (q (q (q (w 0x11441d784d097fb 0x1c64386849b0812 0x2f8a5ffc797131a 0x51c5ef4c01879a) (w 0x139c2624bdf89ce 0xb1c3224c03827a 0x4d41438308980b 0x30262bf85e8980f)) (q (w 0x2eda605c3ed0b3d 0x211c2304bb790ee 0x13741948644908f 0x130c200853e8653) (w 0x1c6451289af092a 0x30363cb8b4d131a 0x16ac607c32f0c89 0x304e04386ea9823))) (q (q (w 0x30323c8c41f0f21 0x145c1ba4c0d88b2 0x199c3b145158a2a 0x2bce23f8af28ec7) (w 0x16f2590cb210991 0x16f63178633049a 0xcbc60ac2830691 0x71c0e187a70fde)) (q (w 0xb9c1708bb6982f 0x17b41d385ea9833 0x307614185ee9837 0x307e1bf80190931) (w 0x1992610c0490cb1 0x106c20b86f50102 0x309616b8a509847 0x309e1f183df0811))))))) (q (q (q (q (q (q (w 0x102402680190cc9 0x30ae53988109853 0xd2c196827d176d 0x7143d38c2d868e) (w 0x1bbc39684f6985f 0x17ec05e845e8e5b 0x1d0c2ac4c318bfa 0x17141e5859e9867)) (q (w 0x30de141834a986b 0xf0e204804d0785 0x70c6178c190f95 0x177c1f38b8c985f) (w 0xf7c2ca4b8d8bb2 0x1bb43af4c3987ce 0x18cc4d285428ddb 0x1bc43b085bc934b))) (q (q (w 0x1d861e984d68b7b 0x150a61dc3250615 0x30242bb47378e6e 0x30f615c82a49813) (w 0x69a61fc30d0616 0xeac4cd496192c2 0x3342334c41874a 0xf2c5c28c4389ae)) (q (w 0x15325c2c36f09f6 0x2b942a74c45961e 0x29a65348348988f 0x2c6a624c0870e49) (w 0xdf424a4c4b81f6 0x130c0a58c4a989b 0x2792625c4c50936 0x26f418449e5819e)))) (q (q (q (w 0x16b41878a68989f 0x1dac43e887b0f16 0x28cc0994a698f32 0x2cc2519c3470262) (w 0x31462a58443087e 0x334629c3d709ad 0x315658e84670016 0x4c409980bf01c9)) (q (w 0x28864d78a20817f 0x13540d6845117a5 0x1fbc1498b6497a7 0x4d40b7815f10ce) (w 0x1c644dd886517a6 0x20441be8797169a 0x2f4e440887f10f2 0x2e442f98b870935))) (q (q (w 0x105c37885bd0eaa 0x26bc24f84a10a8a 0x2c4c38c874913fa 0xdf43cb8b4d131a) (w 0x21a443a85d110f2 0x26322dec5911022 0x16f443e841f1442 0x141c28183748b7b)) (q (w 0x1f2c1758c369443 0x315e0e281c30f4e 0x316662b8a730fdd 0x220426e85bd1022) (w 0xfdc2e745bd90fe 0x41c5f94c5b8b3e 0x128c3e581af0362 0x13742de887d0f22))))) (q (q (q (q (w 0x21bc408887317a6 0x2edc2c48b228b7b 0x183430783cb06ea 0x21ac2e18a9d0b3e) (w 0x1bfc5054bd390ee 0xdf41ef8c5d8786 0x11cc20f8bad0942 0x107c2a2854710de)) (q (w 0x1c2c4d78bd310fa 0x21e452d8799131a 0x1644438886910ea 0x2f445a487ee97a7) (w 0x266a5e9cbd3185e 0x105420f887d0b12 0x31861758a3298bf 0x1e9c3e58c63807a))) (q (q (w 0x14fc0e281c3093a 0x26bc62f854518cb 0x27dc28487ef131a 0x21ac2de8bd309ba) (w 0x16f6438887310ee 0xd2a5e9c6270b29 0x10843d3828317a2 0xebc5e985fa98bf)) (q (w 0x57c26a84d708a2 0x21f2633c4f10fde 0x319c2a2841f18be 0x26343ba8abd135e) (w 0x21e42ab8797169a 0x220443d881110e2 0xc6439d854498bf 0x317c43f473b89e2)))) (q (q (q (w 0x21f262fc5bd10e6 0x3166408841f18b2 0x30ac3f78c5714d1 0x2d343ba8abd18ce) (w 0x316443c85570f2e 0x29a6440887b1022 0x2d663f7815f16b1 0x21c443f8a6918bd)) (q (w 0x1dca534c5bd10e6 0x135426b8451075e 0x317e14988648ee7 0x317c17c8a990bf9) (w 0x1dcc09a816f10ce 0x2d343ba89bb157a 0x21fc43c85570f2e 0x2044534887110f6))) (q (q (w 0x317c5b245bd8b7a 0x5bc0af88670fde 0x26ec44081af026a 0x3072534c811169a) (w 0x108443e87a70b12 0x13742a28415083e 0x31925b2c98d135e 0x26344d78b6518b2)) (q (w 0x29a44fb85090fde 0x21dc43585bd09ba 0x16f6438887310fe 0x126a534c45109a1) (w 0x167a62cc45d01ea 0x11546114c5f8b8a 0x307c62c84950812 0x127c29f4c1f86fa)))))) (q (q (q (q (q (w 0x12bc1ba4c2389d2 0x2fec3a94c65896e 0x2ffc24d853d08a2 0xdf443280fd0e2a) (w 0x19bc3cb871910e2 0xbac1a54bfb931a 0x21cc5fd886e97ff 0x304a5fdc8790b7a)) (q (w 0x316460f849f0102 0x304e20b841b06fa 0xfcc4a74c1f8806 0x307c437494f88fe) (w 0x21fc418886910ea 0x1e6438587970e32 0x6440994c1f90f2 0x288401e82eb069a))) (q (q (w 0x2e543f787a70f96 0x15140dc81bf037a 0x137443b886b183e 0x291201ec98d135e) (w 0x11fc2a18375172a 0x26344d7803d093a 0x21dc4358a5b186a 0x17142f4403d89ba)) (q (w 0x1f2c6318a208323 0x6fc0de87ef0f4e 0x12744d785450372 0x21f420f8791131a) (w 0x21cc43b886b007a 0x21c42de8bfb09ba 0xd3662184d0807b 0x2d925cac2eb068d)))) (q (q (q (w 0x27dc28487ef0372 0x181c14685fc96cb 0x21d435a8667045e 0x18143174c1f9062) (w 0x160c60f86f509d2 0x165c2ec85dd0486 0x16b41dd83b3167a 0x21d443e8b8b083e)) (q (w 0x1e243b3855710d2 0x2af43cb877512c6 0x30c2317c87b169a 0x2e441be840117a6) (w 0x1c3460984088803 0x1aba5e9c37d0e3a 0x81400f81f70cc6 0x316438a84990776))) (q (q (w 0xdf45e985770afa 0x155c418886910ea 0x1d545c841f78e3a 0xecc250849f0de2) (w 0x21d41be8bd303ee 0x21bc2ab883110d2 0x26343cb85d10e92 0x21ec43f88790c5e)) (q (w 0xf45fd8b651102 0x21cc438887710d6 0xf2c59d403d8b7a 0xc2c06582a483ef) (w 0xebc1a645bd860e 0xdf4598840906d6 0x2634386886f170a 0x18be2a5841510f2))))) (q (q (q (q (w 0x17ea59dc03d10e2 0x307c22886f50c0a 0x13442c085830486 0xecc2ee85d90b2e) (w 0x1dd455e83af0776 0x1e5c5a68b8b0ece 0x21d443c855712c6 0x152c20a887f10d2)) (q (w 0x220459d887b0b5a 0xf44388c5110fa 0x19b63368c5a8767 0x20404386650e05) (w 0x2cee1be8c590786 0x26c462d83af12c9 0x1c3452d886f06fa 0x13ec5988879131a))) (q (q (w 0x259601e88710766 0x2d9633086b1045d 0xc6418e83bb0b2e 0x1e2c5c585ad0636) (w 0x15f410289b110fa 0x20c443a837d0aee 0x13fc3f784dd1102 0x2d3455e87970e92)) (q (w 0x21e443f887b0aae 0x21c41d984fb1662 0xece4b2886f007a 0x21c41d984fd0c5d) (w 0xfac1a6462f807a 0x13f42a5836f0f17 0x259601e88710766 0x2f4e3cb87750bf5)))) (q (q (q (w 0x2594598836b18a9 0x21ac1d984fd0c5e 0xece438803d07fe 0x18be1a6897d0a9d) (w 0x2b3c27d89658956 0x21c4435887717f7 0x126a01ec03d0766 0x4d443c837d1506)) (q (w 0x263438e8729098a 0x21fc01e84e308b2 0x52c58d43b39022 0x1ca462584c506fe) (w 0x263458c83b30e3a 0x128422c883110ea 0x22042718c0d093e 0x21bc439887f007a))) (q (q (w 0x304e2bf857a8767 0x219260fc2c70c21 0x128437a8c2901ee 0xdf424a849b0a72) (w 0x20c4434887508b2 0x21cc43784df09c2 0xf44c6871d0e1a 0x266a621c87910fe)) (q (w 0x107c2bd887d0afe 0x2c6c614801f082a 0x127c05983b10dea 0x1314261849b0942) (w 0x21d422c837d181a 0x1c74386883110d2 0x1e5c3a4898d0e52 0x2eda00fc87f007a))))))))) (q (q (q (q (q (q (q (q (w 0x7c4374c0d8c1e 0x21cc1d988791886 0xdac1b78b30803f 0x6b426e8ba08767) (w 0x39c07e88110a9a 0x263438e87290936 0x116443c886506fa 0x21bc00f887f007a)) (q (w 0x2e8622c886e803f 0x21ec43f8c4390be 0x21cc440803d09c6 0xcc45db4c4b803e) (w 0x31461be886e8663 0xca44338ba11641 0x21e42ab85950b56 0x2d343948775157a))) (q (q (w 0xedc43f898d0f2e 0x21cc01e801f10f6 0x21ec43f8c431896 0x3022590c03d003e) (w 0x2b942ca85ab18a2 0x2d345c58749157a 0x220443c85570f2e 0xedc43f887710d6)) (q (w 0xecc01e801f10f6 0x1bb42e04b219642 0xf942e982471722 0x15dc2ca859b072e) (w 0x1c343a48abd0812 0x31444c68797169a 0x2c8431188790aae 0x21d400f887b076e)))) (q (q (q (w 0x313200fc87f007a 0x1c7443786ed88b2 0xf424e8879131a 0x64200fc01f10fe) (w 0x1e6c376403d95ca 0x190c19887ee8323 0x69a198c4dd09ca 0xfbc2684b2181da)) (q (w 0xfcc1ba4ba187ee 0x1aae35586609813 0xd325efc31917bd 0x310e6008c5b06de) (w 0x2d7a625c3cd081d 0x1314073819f026a 0x67e38e8729092e 0x21bc22c8781131a))) (q (q (w 0x2d665ac881096bf 0xdd2626c1bd0386 0x2d9a628c4af14ae 0x12745af4b67803e) (w 0x1f2c25b8c5096bf 0x21b443b886b189a 0x14fc20a8b13003e 0x2d7c43889630e66)) (q (w 0x2d7e24e887f1102 0x21ca4cbc053132d 0x11dc4bb4b5f96be 0x26340cf8b1298a3) (w 0x21cc437819f88b2 0x2c4a62cc49d10fe 0xf141a64c63989a 0x12bc4fb837518d3))))) (q (q (q (q (w 0x12746314c6b896e 0x31644388c6b0f96 0x7c436887710d6 0xe1a5afcb5f10e6) (w 0x1bfc1e0435f86be 0xab430543879416 0xdd21e0c5fb0c02 0x2cd42614c598c1a)) (q (w 0x121423d897698c7 0x2f962518be488f7 0x31a25fccbf906e9 0x2ff41ba4c6b86de) (w 0xf346214bfd93ee 0x2d345128c629887 0x318e22c801f10da 0x21ba636c6030c41))) (q (q (w 0x2f841a54c6398c6 0x1f2c1d782eb0b3e 0x28943b584a30986 0x21f45a68799033e) (w 0x18d44404c6f88b2 0x2ee42d585c3061e 0x130c3e583af0b3e 0x27bc39189fd17ca)) (q (w 0x31c62a287330e6a 0x4cc1a582150085 0x1f2c070899505d6 0x6fc0e387ef1022) (w 0x21dc2af8c7118ae 0xdd43d3886f10ca 0x31bc21e842f086a 0x21b44358c63082a)))) (q (q (q (w 0x116443b855f003e 0x3fc24d4c6390de 0xef450586590706 0x18042618295076a) (w 0x1dd451284a1093e 0x1e5c5a6819f0e32 0x1164631887b0aae 0x21e4418886910ea)) (q (w 0x1f2a0cfc86f10ca 0x14fc13184a317fe 0x258c3b587330bba 0x21f420a886f0f32) (w 0x31be58185dc98c7 0xf342cf85ab18c5 0x21dc2af801f10da 0x288651084d698e3))) (q (q (w 0x17841ba847b17b5 0x312c1fa8c71086a 0x21b443583cd0b3e 0x21c443b855f003e) (w 0x21cc43f8b5f033e 0x12243be83c088f7 0x174c24f857706c2 0x2fa3bec5450a86)) (q (w 0xcbc1968bb7042a 0x1f2c5ff82eb068e 0xdac1c6877d189a 0x22042d585af17fa) (w 0xebc1e28b8b0b2a 0x21d443b886b16ce 0x21bc00f886d10d2 0x1e5c3ba87490aae)))))) (q (q (q (q (q (w 0x258c3998b4d157a 0x21f443f887b10f2 0x181c14585fc8efb 0x22042d986f103b6) (w 0x2ff40f6837b08d6 0x16242bc857706ea 0x16ac12385e90afe 0xebc1e285950b36)) (q (w 0x21dc435877d081e 0x21b4418886910ea 0x1d242ab886f003e 0x2d3455e87970eea) (w 0x16ce43f887b10f2 0x10dc3f781c50f4d 0x114426889f70a12 0x2204378877f0782))) (q (q (w 0x21ac63185ad0b5e 0x21b4434887510ee 0x1e5c3ba8557003e 0x14fc24f84a10a8a) (w 0x21e44b18733082a 0x2d623bec87d10de 0x1e9c0e28b59837e 0x22042d58bfd086e)) (q (w 0xebc1e28b8b0b2a 0x21b443b886b0efa 0x2d3455e8557003e 0x258c39984150a8a) (w 0x1e9a21bc87b10f2 0x10dc21e8c5716b2 0x1ccc2d984150a8a 0x67c438847b12c6)))) (q (q (q (w 0x7c4368b5f10ca 0x31420cfc87f10e6 0x11444bd443788fe 0xf1c62f447b92ee) (w 0x25dc5f684d68b67 0xf3423d477d879a 0x25ee59a859488f7 0x2eda354c6a90df1)) (q (w 0x30646164b59865a 0x2d9e5ac864296bf 0x182260cc3770aed 0x2b22616c6f10efe) (w 0x2e744084ac987da 0x25625cec0e70362 0xfbc2f44959878e 0x29fe2178a7e98a3))) (q (q (w 0xdd421a858916a5 0x317e05c865898af 0x170c6208af306e9 0x310602d81ae95e7) (w 0xae41504c638826 0x31c616383468543 0x2ee2639cc5116a5 0x1f2c0e287ef065e)) (q (w 0x2cf44cb4bb9982e 0x2e2c55e876b0b2e 0x21d42ab8b4d0f32 0x21f42d6801f10d2) (w 0x15fc5a9499790f6 0x103c1bb83c50aee 0xddc4c54b538822 0x31de52d8c4298eb))))) (q (q (q (q (w 0x31de63b899710f1 0x13b4274801f10da 0x21cc0cf84e310e2 0x11ea63cc88110fe) (w 0x21cc2a3873313de 0x67c26e877d082a 0x16a223dc01f10da 0x58c52d8c7b8476)) (q (w 0x13741e684d702ca 0x138c43884f10fde 0x7c4368873033e 0x19641cb8a0a98fb) (w 0x3ec248804b0aee 0x114426a81351682 0x189c2fe85fb017a 0x103c1d7859b0b2a))) (q (q (w 0x8ac3a48547082a 0x2d343cb8733157a 0x21d443c855712c6 0x13a426e883110d2) (w 0x67c271887109da 0x21ec00f886d10e6 0x21fc4408c7d10de 0x2d040248c5e817b)) (q (w 0x122424683830c02 0x1e5c11587491722 0x1d5443c8557169a 0x2f42508a0b0de2) (w 0x174463e887b10de 0x20c4434887518f2 0x21cc0cf84ed09d2 0x166a05ec88110fe)))) (q (q (q (w 0x8ac6334c5f845a 0x21ec2ab8b4d157a 0x1fbc0af84d7079a 0x138c43884dd09e2) (w 0x7c4368873033e 0x21fc05e881110f2 0xebc5c540bd9102 0xf4411d4b8b881e)) (q (w 0x170c194859f0b42 0x1dde38e87768653 0x1c742a38c750929 0x21b44b1898d0e66) (w 0x21bc22c8873003e 0xcc2633c87110fe 0x36c4194331981a 0x1994023812d132a))) (q (q (w 0x3f407380ff1022 0x15cc432849b01ee 0x1c741158b8d0782 0x258c4c68b4d0ece) (w 0xcc419482ed10fa 0x7c43688310b22 0x116427287ef0c46 0x1bc43bf86f5017a)) (q (w 0x138426f886910ea 0xbb643c819f10e6 0x155c5a6822b0781 0x21e452d82ed10f6) (w 0x128c37887cb0efe 0x319c24e85390942 0x138426f886f08b2 0x21cc434887510e2))))))) (q (q (q (q (q (q (w 0x21fc05e8623033e 0x174c2f4887c85db 0x16ac1bb85770afe 0x151c2ca84150822) (w 0x1e5c3998abd0e92 0x21ec2ab8963169a 0x21cc2688977075e 0x7c436819f09ba)) (q (w 0xca643f887905da 0x151c3b9841517d9 0x2d343998abd0456 0xcc643d855712c6) (w 0xcc4176847b10dd 0x67c26e88730652 0x7c43682ed017a 0x190a194c87f10f2))) (q (q (w 0x33411d83030eb6 0xf3426b85a91512 0x7c43684dd12ee 0x67c52d80bd05da) (w 0x30c43c688648663 0x180c38785fb0bfa 0xe64102863f1416 0x15dc2be82470b56)) (q (w 0xebc1bb859b0b2a 0x21a443a840f0822 0x2af42ab801f10da 0x1e5c3a48b4d0456) (w 0xc45fc420590f2 0xf140f385d1020e 0x13442be8b9117e6 0x1d4c22884891022)))) (q (q (q (w 0x1d543bf88650782 0x128425186f10f96 0x1dcc09a820510de 0x2af411587491872) (w 0x26345a687970cde 0x21ac198887b0aae 0x21cc434887510ee 0x21b425d862309ba)) (q (w 0x21e405e82ed003e 0x67c194847310fe 0x18fc1fa85ca8063 0x8161c48410817b) (w 0x10ac28e8b030bbd 0xca60df8c2a85db 0x155c3cb874916a5 0x1df443d8879132e))) (q (q (w 0x21fc27684e909ba 0x67c44084e310e2 0xcc600f886d10e6 0x1e9c198843d18ed) (w 0xc400f886d0652 0x138c43884ed09d2 0x67c44084f10fde 0x1e9a198c87f10e6)) (q (w 0x116424b43298652 0x12264378b9d08f7 0x1252387cb5f0f95 0x14ec244475b88b2) (w 0x1c744398031033e 0x67e438887f131a 0x1c3a244c32f1729 0xc4198819f189a))))) (q (q (q (q (w 0x30bc3f7832910e6 0xcc40188873033e 0x67e4ed854e8063 0x7c43680310766) (w 0x2b6a194c86b10ee 0x7c43683b313b6 0x1444598886b10ee 0x126a194c0310652)) (q (w 0x1d6a198c4c3144e 0x1c3e20883770f36 0x21ba3b9cbaf0a3d 0xecc4ed849d0e1e) (w 0x21dc00f886d0062 0xbea387c87110d6 0x1dcc2a5477d9372 0x21dc1d989db0e1e))) (q (q (w 0xc400f886d10d6 0x13ec56743298652 0x21ac43b80310e1f 0x295c567478d8652) (w 0x276c3c6854e8f37 0x7c43680310766 0x2e2a3c6c86b10ee 0x296c621887b0aae)) (q (w 0x21dc1d989db10f2 0xc400f886d10d6 0x315a418c8810652 0x21dc43588759896) (w 0x1e342a584fb1062 0xc41d989db0652 0x21ac43b801f10da 0x13ec1a6432990fe)))) (q (q (q (w 0xecc4e7478d959e 0x21ac43b801f10da 0x276c56c80310652 0x7c43680310766) (w 0x276c2a8886b10ee 0x21b443588770766 0xd1a00fc031003e 0x2d64320403196b2)) (q (w 0x266c2e1858b0c3a 0x162c30e8b668653 0x2d6430786429063 0x20c42f7827f176e) (w 0x2d641fb86409063 0xeac2c5861d06ea 0x187623f887710d6 0x16ac437871b10f1))) (q (q (w 0x21ec418861d0bd2 0x195c43e849d0652 0x3162194c6551102 0x2d6432286430b92) (w 0x21dc43585890b16 0x2edc307862092ef 0x265e2f7827f17a2 0x266e5ac8c0d0c81)) (q (w 0x266c2f18bd10689 0x265e4cb858b16b2 0x21f44cb832910fd 0xca632a88810cae) (w 0x273e3228b2316b1 0x21bc43c871b10fd 0x273c2d585c310f6 0x21ac24e894f12ee)))))) (q (q (q (q (q (w 0x220432b887d10ee 0xdd2513c3290caa 0x2d641f98641090a 0xe9c2f0858b12ee) (w 0x19024bbc87710d6 0x2c8c4cd4adb8c1e 0x18e631c83449337 0x266c2f28bd10c42)) (q (w 0x21b41948a2712ee 0x1954440865710fa 0x219a194c87110e6 0x153c1a388570642) (w 0x11643768717144a 0x21ac24e8acf10de 0x2f4443f887910ee 0x194c43e858b176e))) (q (q (w 0x21ea42bc551003e 0x2b3c2e2886f0e36 0x21f443b886b093a 0x21b238dc5ab0ca6) (w 0x1c6c43c485790ae 0x215c2f4855110fe 0x21f4194886d10e2 0x1c6e00f88810ca6)) (q (w 0x2e6c43d87ed10dd 0x21e452d854d09ba 0x2b9425588710bc2 0x10fc43f887710d6) (w 0x194c43e83290e36 0x2f6a3f6c01f1102 0x12ac3f6854d090a 0x194c43e871b15ca)))) (q (q (q (w 0xca443b886b1102 0x12c44e9471b803e 0x21ac3f6c5510a9e 0x7c38d832910ee) (w 0x184e309863e90af 0x21ac567894f07ea 0x21ac5b04a2790ee 0x1e92581ca2710ee)) (q (w 0x2f6a407c3b7101e 0x21ec5cd8b318c6e 0x21e44378459101e 0x153426e855f10fe) (w 0x289c5818369074e 0x21dc4358857082a 0x7c194886d10e2 0x178431f43298e36))) (q (q (w 0x215e33882fa8e37 0x289e1ba83f70bd1 0x21dc4358ad90c3a 0x1954440883108fe) (w 0x2f92581c65710fa 0x2194399845913de 0x1fbc272854110fe 0x1f2c3068643065e)) (q (w 0x31941ba8bb910de 0x10bc21a894f0f4e 0x12745818415087a 0x2204438887710d6) (w 0x2c0e32b887d0caa 0x190c31082e916b1 0x3c43c34b5992ee 0x18344bb8bda8f0f))))) (q (q (q (q (w 0x265c217843506ea 0x195443e88811606 0x7c43b886b0cae 0x25545674b038652) (w 0x10e443b886b12ab 0xca400f865310fa 0x10e42a88b0310e6 0x2204194865310fa)) (q (w 0x2d7e5818873003e 0x12c456789d31399 0xca443b886b139b 0x2d9e5af8b0310e6) (w 0x272a5c5c293143d 0x21ac5af887716ce 0xca658188730652 0x15041be80f113f5))) (q (q (w 0x1e9c210887910ca 0x305c437849d183a 0x195444084b70f96 0x27dc30e865710fa) (w 0x21dc435883109ba 0x1954440865710fa 0xdd423b8b1c8a83 0x25dc4cd85c90b86)) (q (w 0x22042a083a5129e 0x21ac32b865510fa 0x21b4194801f10ee 0x12ac27d8c468a83) (w 0x21ac329887d159e 0x13f42a7461d90ee 0xca430e88810f4f 0x21b62a08873003e)))) (q (q (q (w 0x21b456784ab0f15 0x21cc30e888109fa 0x7c43b886b0a82 0x1e6c43945418652) (w 0x187643b886b0caa 0x21f44188ad913ed 0x220443b886b0cae 0x12ac27e8c688f17)) (q (w 0x22043c58873159e 0x7c43b886b0c3a 0x2b3a30ec5410652 0x2abc17c478b885a) (w 0x21942ab82930b2a 0x4d443c886710fe 0x13541878325075e 0x120423b864309a2))) (q (q (w 0x2bcc1ba85ab10f6 0x21f4440842f17fa 0x1e2c43986570caa 0x21ac30e83a5129e) (w 0x1504194801f10ee 0x21f44cb88808a83 0x21ca30ec6570caa 0x150400f861d0aa2)) (q (w 0x20c627c854c8f37 0x194c439887d15ca 0x21dc43588810caa 0x1e6c2a08329003e) (w 0x17242e18c5490db 0x21ac5ac860d139e 0x2cc44cd487992ee 0x195c43e897710f2)))))))) (q (q (q (q (q (q (q (w 0x1e6c2a0801f10e6 0x15323cdc32910da 0x1504194886d09fa 0x18345ac479b8f36) (w 0x10bc21a89f706ea 0x195430e887d1102 0x187643b886b0cae 0x2204329887510f9)) (q (w 0x152c27e84f909f6 0x1874439887710d6 0x21b441889da90db 0x21dc435861d10e6) (w 0x7c19485410f36 0x10ac637851c803f 0x15061d78bac8653 0x187627881c51349))) (q (q (w 0x13123cdc64d1765 0x5644fa4831828e 0x21b60e287f090d7 0x219243ac2350619) (w 0x57c446487980fa 0x9dc12f487b8fe2 0x265e18c863492ef 0x21ea4cdc21f04b9)) (q (w 0x21aa43dc4f109c6 0x22c444486b82b6 0x273e21e840e934b 0x27ee0a4814d0cc9) (w 0x2abe0a5814f0cc5 0x2c0e288850d06e9 0xc32598c16f09b5 0x27d25acc30b0572)))) (q (q (q (w 0x2d7e4498011001a 0x96a5b3c1650615 0x139459b4b8d84f2 0x2d7e0038b5e966f) (w 0x9725cdc07b1111 0x8d41854b9d84f6 0x2ece0b48a0c975f 0x2ee655981fd04c1)) (q (w 0x9825edc04d1671 0x3342684bed805e 0xf456740cd89ae 0x9ec12f403d8956) (w 0x104c1f583d897e7 0x59c4fa4bfd8822 0xfbc1ea4c0d82d6 0x27d260bc5a90b42))) (q (q (w 0x5bc0b48a650056 0x30ae432888d0362 0x153a5afc89316bd 0x26544354c2f8876) (w 0xb9c1a54c31835e 0xd1a62cc27d189b 0x31a61958c6785c2 0x103c20883ed15a1)) (q (w 0x30bc637cba315a3 0xcac1a34c758aa2 0x31e6251888a98ef 0x42a63ec32b16bd) (w 0xcdc6154c7f805a 0x22340b783cd1106 0x104c1d7805b098e 0x2c4c399872318fe))))) (q (q (q (q (w 0x31409a887b0a86 0x19cc32a81b1035e 0x8440fe46738c46 0x21ee03e88888423) (w 0xc1a615c32116bd 0x652640c30b0196 0x51c3b24c8380d2 0x226421187a8990b)) (q (w 0x31456a89f4990f 0x322e13c85ec9913 0x1fa2646c1e704c1 0x25ac5424c8f838a) (w 0x13524b5c3190eca 0x2afc1694c9193ee 0x325615e82a49927 0x247a64bc5ab0bb9))) (q (q (w 0x11fc26a4c99964a 0x11e46044c9b86ea 0x29b2604c4db09ae 0x8cc61f4c9d848a) (w 0x326e5858c9a993f 0x982650c27904b9 0x2462651c1d503a6 0x193c5664ca58452)) (q (w 0x329665288a8959b 0x302254dca9b05f1 0xe76209840f073a 0x329e0f981eb14d9) (w 0x1eaa4b5c4f112d5 0xa4c2ff4ca984da 0xb5410f8ad29957 0x1aa41c24ad384ae)))) (q (q (q (w 0x8ac2ff46a9869e 0x32be35e8256995b 0x1ed2658c293059d 0x18ec60f4cb380fa) (w 0x32d62158942983f 0x135a65bc1691501 0x7c448b4cb989ba 0xa2418982f69977)) (q (w 0x14344ed4cbd866a 0x212a65fc54d0aa2 0x2b82660c105020e 0x6bc208802d018a) (w 0x330e4d989d70362 0x31d2637cc6f0aa1 0x33162478c758876 0x634663c78b0a99))) (q (q (w 0x26cc24781af1986 0xd1c46189d713c6 0x2e8c3b9418d8a56 0x77c14284390a9e) (w 0x275c662848f0666 0x44570477393c6 0x6ba661c9e3000e 0x27344e54cc982f2)) (q (w 0x1dcc665c48f139b 0x278c4eb88c3049e 0x123c3c589548ee7 0x14ac4f189d71186) (w 0x333e2428620999b 0x33342a8854d13b6 0x1dcc1908cc3042e 0x123c1a3834b031a)))))) (q (q (q (q (q (w 0x14ac4f189d71186 0x1dce56c89d2831b 0x2b664eb89e31995 0x123c661c61b0a99) (w 0x253c23f8ad09997 0x278c4eb88c315a3 0xc3c5eb4ccd9996 0x2b043b489fd0c6a)) (q (w 0x10e4580826d0b5a 0x13746668551082a 0x242c56c89111996 0x1ecc127848f0c96) (w 0x278c4eb88c3198a 0x1dac64b85a08ed3 0xb4c56686c7043e 0x2bf40f881b101ce))) (q (q (w 0x10e4580826d0abe 0x123c327864b082a 0x275c4618cc50f66 0x31bc29589b313c6) (w 0x275c46182d7091e 0x123c661852b13c6 0x634295876913c2 0x15343c5854e831b)) (q (w 0xe2c206455f891e 0x123c56784b10792 0x15444eb800313c6 0xe2c63143c9891e) (w 0x123c1e484330c97 0xf264eb89b30006 0xf223b4c39f0715 0x6360c6852b1186)))) (q (q (q (w 0x6c466081070c95 0x123c219852b1366 0x29c40d843c993ae 0x3324286855e8c97) (w 0xb41308bfd046a 0xf24325884b0056 0x2bfc0d881af018a 0x230c4ed89b3031a)) (q (w 0x275c24789e30a56 0x2b54016884a831b 0x6bc062818d0822 0x275c4d9852b0362) (w 0x17c0308a6c831b 0xf262ab85fc80bf 0x1904321850f0b95 0x29b62c485e893c3))) (q (q (w 0x2b362d083ef0b51 0x23ac56ac07d0f79 0x1f404587a295b3 0x206c03c87ae95fb) (w 0x108c2ef4afd95fa 0xcfc19d881297af 0x3306045882098df 0x125a65dccbb111d)) (q (w 0x4ec3fb4cc381fa 0x201a662c8a31036 0x332e459882b0276 0x2d12666c4f10a85) (w 0x173c2d04b458cae 0x19a43284cd1959a 0x13944db84c68cd3 0x1aca4dbc64f0c9a))))) (q (q (q (q (w 0x1efa669c22f0cc6 0x1c37b4cd584ee 0x2f0a66bc92f001a 0x1a5e1c5ab09ba) (w 0x75412d4cd984e6 0x74c0f2800d000e 0x271266dc00d000e 0x3376456800d000e)) (q (w 0x337e0ea81d304b5 0x271266dc1e519b5 0x2232670c9f5066a 0x3382671c8a7066a) (w 0x33960d7899502da 0x2e624dac9b51025 0x26544124b998676 0x79466f4ce7800e))) (q (q (w 0x2d7c19e8ce71482 0x4450888249483 0xb845af833d1482 0xcec5db4a4185ce) (w 0x29041a48cdf9856 0x220a520c2e705c2 0x3372673c33d0672 0xcd4674c8ad0022)) (q (w 0xb9c1708a41106e 0x33ae19a88369483 0x5ac0ea81d7060d 0x79450881af132a) (w 0x3400886e683af 0xcf40eb882519b2 0xd0417382e116be 0x75e5208ceb1076)))) (q (q (q (w 0x20da3a6cc6f0e99 0xb840eb8bb70676 0x339c4da41d785ce 0x29060088cda9077) (w 0x2094003800d0dcd 0x298266dc8250022 0xfd62f585ef07ea 0x84c530c20f04bd)) (q (w 0xedc21089b699d7 0x33b615f8306936f 0x33b2677c30304b1 0x10ac4754ced856e) (w 0x13944054cf18842 0x59c4e14cf389c6 0x2cda67ac8a902d6 0x13742a54b378c9a))) (q (q (w 0x33e657285ee99ef 0x2d7a67dc07d1145 0x1fca66eccdd066a 0x22b267ec8a909ca) (w 0x33fe0088b5f066a 0x1022680c7450ab5 0x2ad40d74d03876e 0x97418183489a0b)) (q (w 0x136c58583d69a0f 0x20044db891487af 0xb8c1748006936f 0x342e271889c9a13) (w 0xb8c5af833b17a1 0x1f43d44d0d85d2 0x344643d87a89a1f 0x21c6438833b1119))))))) (q (q (q (q (q (q (w 0x344e419833b13e9 0x3456439833b111d 0x33cc3fd84f11221 0x345e03e87ba99e7) (w 0x147a68cc2a50619 0x2f3a68dc54d15d2 0xcec4374bcf8c9e 0x12745e74d1d9116)) (q (w 0x5743f78d1b09ce 0xecc44084bb026a 0x2f3c2518d150c9a 0x1fbc44084e7026a) (w 0x84c5af43b382ba 0xdf444447ef8692 0x347e2ab88949103 0x224c3a68d091819))) (q (q (w 0x3422690c74d035e 0xcec0b5883310ee 0x20ce3a68d2102ce 0x20cc43bc1af0e99) (w 0x337e1908cde9067 0x21fa690c1b10e99 0x21c43e583b308b2 0xece3a6887702de)) (q (w 0x139c5e784591135 0x34741d9833b0fe2 0x4d469080e7020e 0x5740b581671a26) (w 0xc94419834b140e 0x21dc0b788710642 0x333c2a647cb8e9a 0x12742518d151a36)))) (q (q (q (w 0x5bc10b8d1d0f96 0xd2c43b874d02ba 0x1f341928cdf1066 0x41c68e83b30676) (w 0x59c6898d2101ce 0x21dc192874d02d6 0x4c424981288767 0xd1a01cc1070072)) (q (w 0xd221d9c8330766 0xc841a3449399de 0x24ac00381d70f97 0x20ce13c82730fc6) (w 0xee61dc83b10e49 0x108c2638bc10bb9 0x1f843e983b70b5a 0x1e7c130823517fa))) (q (q (w 0x124c13182771066 0x1f9c016802b09ce 0x4d40b787d70f86 0x19340d789950362) (w 0x20ce1d980030c9e 0x8d4438c3f70b95 0xb0c67686430c82 0xd1c13c8cd910ef)) (q (w 0x1f7401583250926 0x20cc0d789950362 0x28041a544938766 0x7ec12f4833868e) (w 0x1f340eb88329403 0xecc12782ef140f 0x20943e58cd89783 0xcf43e281d70696))))) (q (q (q (q (w 0x124e1d984931782 0x336a5e0c1d70695 0x2f041398bcf8f96 0x2f061d987c503ae) (w 0xbbc5e0833d140d 0x792503c3b3049e 0x7946514bc184e6 0xd2c1a382730642)) (q (w 0x75c50883b31406 0x337e0b381ae999f 0x281c6678a030f91 0x124e5038cdf0926) (w 0x333e66d833d16bd 0x124e2498b3f140d 0x261a503c235182d 0x8d42d44cef9586))) (q (q (w 0x345601589869a27 0x7642d483591945 0xd1a677c23519de 0xc0c4938d1b9a12) (w 0x1cf40d8802b04c2 0x6bc0b583b319de 0x33641908d1a99df 0x103c4724d218766)) (q (w 0xdb422789b71a47 0x153a4dbc7b706e2 0x113418189e10a3e 0xb40158bfd04c2) (w 0xf640e089b70362 0xdcc40087b7120e 0x34841b6857106e2 0x2cfc249827704f2)))) (q (q (q (w 0x6bc0b7816b026a 0x341c1d98cef0b22 0x42a4dbc3b3035e 0x124e4db84930222) (w 0x6c24dbcaab0c85 0xf5a249ccdf0926 0x147a4f0c00b1502 0x291a540c36906d6)) (q (w 0x2a045784a4799e6 0x337e174834a9557 0xd2c107825f0765 0x124c1a48321199e) (w 0x341e2d6882899df 0xc84690c2e3068d 0x33bc1398ccf1a4b 0x190a677c4930766))) (q (q (w 0xb0c438c64110e2 0x93c17788329a4f 0x34a6171833d0766 0xecc1a48a611855) (w 0x93c1778833067a 0x333a419c33d0766 0xecc694883304e6 0x21dc1a343b38926)) (q (w 0x2af459244938642 0x110422283749067 0x333e015825e90ef 0x1462694c27519b5) (w 0x14541f989d313ee 0x107c2a24d2b890a 0x34be1408cda9a5b 0x2bf2698c3250689)))))) (q (q (q (q (w 0x301454e4d3394fe 0x34ac3224a9d8b86 0xb8c3104c058c82 0xc9e1938d209a57) (w 0x17bc31b82130c41 0x17ba69ac58b0bd2 0x209440c894f04fe 0x18346994d378b16)) (q (w 0x34a410988110c42 0x162c41288191a5e 0x34a617486208c1b 0x34d430685eb0c6e) (w 0x34c2306c58b1a6e 0x336c13f863785d2 0xba431c4327864e 0x34a42c58b2304fe))) (q (q (w 0x183c69546398b16 0x28ec2e186409a53 0x1dd417c8601061e 0x20c439587270ce2) (w 0x207c3f48459028e 0x206426e89f70a2a 0x149455b882d104a 0x274c38d854a8a2b)) (q (w 0x20b414985151042 0x162440989b5103a 0x336c30788271a52 0x205441288190c72) (w 0x145630b8327864e 0x253c690863d0bd1 0x336a31cc819104a 0x145419386390c1a)))) (q (q (q (w 0x145613f8cde864f 0x183c55b460d99b6 0xc9e193860d0c73 0x2d4238dc3b7098d) (w 0x59426a472b8c06 0x194c2d68982956f 0x34a611485969307 0x25c2695c4e3103d)) (q (w 0x103a4b8c0350066 0x25d43cc4d338876 0x116419849758aae 0xcdc0a38bbe8663) (w 0x5e42668c5a977f 0x9e41a38c7d065a 0x97c684827319b2 0x314651802b1a0a))) (q (w 0x296c0d881af14e2 0x223c2a688871126 0x21943e6883b18f2 0xcd419b82ef093a) (w 0xdac1b7844c9a6b 0x1a6f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(15,95663820357678),(19,96768768417927),(20,109413823348873),(24,1139511872472809518),(28,455616342354618254502495666311),(30,72846451646456524242100418),(31,7822338328240803946633),(34,10551947470165694996502),(47,16616688715103144019930474951534026758),(94,9335151511563212128465),(95,65289816507438526236926088),(102,120960977551507),(143,6826088024929725456524),(198,14630510679),(200,2596433186609757704566984049025086),(207,8412728728488221728962),(233,873790146729820294),(234,873792345753075846),(235,12416393279),(236,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(242,13087703208),(251,1139539913509396685),(252,10847144907794660253702),(254,11275657350),(258,114363102470279),(262,11745443991),(264,15637733510),(268,2842911),(273,2170465435547780508135207559380998),(277,3416435),(279,10994520702001000833034),(280,10994736874783114616842),(285,102266259726474),(286,128654538793098),(287,128655344099466),(288,1053944579064422538),(332,11289668611578937106450),(333,11289920813158069854226),(334,11289920815357093109778),(336,103916332540050),(337,12483723443),(338,12081062034),(358,874016801191291753827765051447),(374,2596428235151942711924780267995153),(403,139104395444254),(404,2596428236360868531539409442701329),(408,284754622187009191974774816790),(422,120960977633482),(431,12027736546106740891654),(432,14794739153262386675778),(450,12027664488512367419398),(451,2150183031385254387290908018622474),(453,13423403142),(461,129661131472797063147208712),(462,8412701699742960730266),(473,12549873695),(476,2028466291749516073564784185065478),(479,12175256455500821782538),(480,112443752373284640605765714),(481,6775141880085588885621298107613254),(484,13651113095330943262770),(490,981897982156300426),(491,8634062630277010899082),(492,1053962173263995018),(506,1135039612953886896),(512,1247046469598402444111371639101618338767916586560023041253658323443784),(536,8412670175645416308881),(539,1058466323519676623),(559,12470404365078758055954),(560,12470512451469814947858),(561,12470512453668838203410),(562,119860996235410),(563,14228807826),(564,14631461010),(573,103367400751576146292432918),(580,16979828889),(583,1835103),(585,1139542659670909103),(650,1974441),(653,1135030266232520860),(654,106389641527148872540094481),(672,100952795824878851417890895),(684,194620672491619),(685,194621209362531),(686,194621209395299),(687,1026941675212652639),(707,1621357445551554600),(711,131957033337000),(729,1085496717980852429),(734,103366643843242),(735,2515288693821595292415957181939756),(736,13429788193594314162220),(741,131957302051020),(742,1135037413930598621),(743,138554573168844),(763,940873120095320660024565923891),(772,1675403390463148084),(773,1675407238955171892),(774,132503232036894),(776,138554908508340),(777,139104060408025),(782,2596457949339663019895266176376849),(791,8412728728488691572948),(795,139100771713193),(796,16980345013),(805,10671554699),(808,237503102304318),(812,14351864145614343323654),(813,13893189766),(814,14499438098204019736582),(815,14647012050793696149510),(816,14315123789751604543522),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,38689094494810157191938090),(821,3449143),(822,76171182131347190670123167),(823,3514655),(824,3547451),(825,512555236673850317011276972064),(828,3481873),(829,3547409),(832,3350805),(833,3186967),(837,3514649),(838,3547417),(840,3416349),(841,3547421),(842,3383583),(845,11548112178695171801122),(846,316941063171404971189557518358),(849,3318049),(850,14499591230488700059682),(851,14794739135668052885538),(852,247614002861602096447494873094),(853,13097638680886774136866),(854,139104597409979),(856,3186987),(858,3350827),(861,3481903),(862,3547439),(863,3186995),(866,11474154063415671603238),(869,3547447),(874,3350841),(875,130307833077937),(876,14698438810),(880,13355966599),(883,711649014735487006),(884,3187015),(885,2028448957264014187361744988487686),(886,846785747288966696202599587919),(887,14647165200672710262850),(888,14942313105852063088706),(889,80273610948710),(890,15052993570294320398402),(891,80273610948722),(894,1080944184179867760),(895,3187019),(898,3023183),(901,3481935),(902,3514703),(903,8412728729038447386818),(906,4722762847470307696671),(908,3449175),(909,104576031423286146071388186),(910,3514711),(913,3383643),(914,2028466291749516060052333485178886),(916,3514715),(917,74051429380880543238307900),(918,2515266406971510306941989988876316),(920,702641815480746012),(923,2596388618048186536256528225402902),(925,2596457946921811380661609713369117),(926,1053922586415644778),(928,139100771786905),(931,2941243),(932,3449191),(933,13245041498890371907606),(934,11678236735),(937,10551929453568162258970),(939,3039535),(940,47282691366951),(941,103367400751576146292432966),(944,1058466873409224843),(945,13466573562360965169186),(946,94905289007684416478355482),(948,14564253830),(949,3481969),(950,26296350451642499535708185),(953,626466576952150700959834169538),(954,3449203),(955,3039575),(958,12802319643320634392602),(960,4612122917624927993888),(961,8412728729038447247554),(962,1013426478284120262),(963,2332704912893443004169322554933273),(965,8412728726838752960706),(966,68917073739274661890965698),(967,15101296729),(968,316946805790553202896428195902),(969,132506252337354),(970,129207784169611),(971,230906032537662),(972,233105055793214),(973,309520072839564486373655674928),(974,2596381189501071964794424459247647),(978,826976288808761382545797021775),(979,139103322202320),(996,684627416971264024),(997,12550865077),(1000,1695939),(1014,1139536065151500482),(1015,103366509625398),(1031,2170472871651972895427733620392015),(1048,104575551798932480008347677),(1049,15385147569556775780426),(1051,12416393270),(1053,12483543103),(1055,94905288935628472513347613),(1057,927821796849270862),(1059,2312442308819152052944432278290450),(1061,981864992377716826),(1063,92918464479368),(1065,8412589094907325776018),(1067,15975159623998677270554),(1069,190773858123838),(1071,316944992291134308760995618878),(1073,138550546071676),(1077,716158662817660982),(1078,702614871807893521),(1080,1139544862251368636),(1082,1058448728716075162),(1083,8412728724089973784721),(1084,95662813659153),(1085,113253321924625),(1088,927798153926205494),(1188,8264925050529462878257),(1189,13429788191944845393964),(1190,12322934001327489499206),(1191,1026942225639678146),(1192,13893189833),(1193,79171682689055),(1194,8412728726838685851842),(1195,2941231),(1196,129206509478033),(1197,103366643826715),(1198,8264979067335235330075),(1199,981886980193509403),(1200,21269615559050743809752956564605714454),(1201,227057741840446),(1202,1026944424864342233),(1203,38689205319407381120532512),(1204,38689205319405182097276960),(1205,2596457948433337603560623577473050),(1206,1080943082252017745),(1207,8855148803293056737310),(1208,16617053857904990317674203731435069449),(1209,3481959),(1210,316947410622438425180156444710),(1211,11745411217),(1212,15839617219),(1213,13356379571894910541922),(1214,1026940026280878283),(1215,113813212455110),(1216,1008893187614048303),(1217,37783101309060161110409278),(1218,3547423),(1219,129205167055014),(1220,91277699689437103546294314),(1221,13893156945),(1222,235304079048766),(1223,38689094494807957900247062),(1224,13960339527),(1225,1302675),(1226,10671562887),(1227,114852675792881974466011165),(1228,123708951281809),(1229,11812593707),(1230,8412728728488691384474),(1231,1139543212648317130),(1232,1085489020191482032),(1233,123705326993544),(1234,113253321924639),(1235,132506252411087),(1236,1139513522008596634),(1237,80273610948694),(1238,851267201528725534),(1239,3514721),(1240,132506252411081),(1241,14631026783),(1242,102265185099806),(1243,16980345020),(1244,2842939),(1245,3416379),(1246,128654538793115),(1247,3121499),(1248,1134987379708313724),(1249,1008886590141939808),(1250,837749804301860922),(1251,1135009373028253852),(1252,68917073748282960456048834),(1253,9335079445721628926146),(1254,1139536065151492290),(1255,132505044336785),(1256,9335079445721024839833),(1257,9335079445721964413122),(1258,1139531116141191322),(1259,14631419999),(1260,8412728727938734350530),(1261,8412728724089973891266),(1262,13825720415),(1263,878304192523108507),(1264,8634062628074833526931),(1265,15369715807),(1266,1053958323832209555),(1267,14765744323),(1268,12654745688531666354198),(1269,10588710352276196474902),(1270,16980418780),(1271,3383639),(1272,10588710352276196573206),(1273,86871821705350),(1274,80273610948662),(1275,9335079443522806939842),(1276,2892119),(1277,123615100291544634567647238),(1278,3416445),(1279,851277642123919406),(1280,96768768680071),(1281,12550660235),(1282,1013394037120024630),(1283,71032730812578761746538634),(1284,12080971862),(1285,14315123807345938333762),(1286,87421510426771),(1287,16980418748),(1288,102815008759955),(1289,1085491220020134095),(1290,139100771729562),(1291,1058466323049865370),(1292,842260551895662682),(1293,132503769120943),(1294,2580791),(1295,18136064257745605194104854),(1296,68916852301775236653883546),(1297,3383631),(1298,3416411),(1299,596757225045801650684908077250),(1300,123157383282784),(1301,1135039057694302232),(1302,121508719665298),(1303,15369224287),(1304,316950433158366405036788400176),(1305,995414277253963912),(1306,13087522911),(1307,981847947531182163),(1308,8633787858466026315806),(1309,1053929181136314398),(1310,8634085096041432768608),(1311,8265123215508995563547),(1312,1026919682899566760),(1313,837756402579324955),(1314,132505715417264),(1315,1135030266030686301),(1316,138554573168849),(1317,3383659),(1318,11326598117525976858630),(1319,3039547),(1320,1507389),(1321,132506721845357),(1322,119852807610407),(1323,120410483581133),(1324,8633918497494601515146),(1325,227),(1326,1135011022429954204),(1327,14698373279),(1328,101716638163113),(1329,102816753819802),(1330,1053944579131490442),(1331,101716906614870),(1332,120960977551443),(1333,16616688732438838669006218255830958086),(1334,132506990543049),(1335,1630414672786972770),(1336,10201784459),(1337,14698143901),(1338,11437368667707160182806),(1339,9298244482926741102748),(1340,114363102060679),(1341,11437733460926311882774),(1342,3121521),(1343,8892357580805304344770),(1344,1135028616763613340),(1345,10671570967),(1346,114852675792884724251983932),(1347,13208332681418425950255),(1348,129207784136843),(1349,129207784259693),(1350,129207314800838),(1351,9335115471767989592245),(1352,1139543212648317098),(1353,129205167063215),(1354,139100771729578),(1355,7969822199492084179094),(1356,139102985822269),(1357,153522700935649406041897353242),(1358,1139543212648267957),(1359,1098997069824589961),(1360,13651108582383788974135),(1361,11476918411),(1362,76472970792326687528386754),(1363,1139531664621740211),(1364,990912328639144083),(1365,1135030815786868892),(1366,3481963),(1367,122407096840658888262115334),(1368,139104060407989),(1369,11745444009),(1370,1053944579131490459),(1371,990912328639144093),(1372,94904919870141509616984090),(1373,13355929156954310008879),(1374,3416427),(1375,2974007),(1376,111225898334040836727767088),(1377,11208482951),(1378,139104597278907),(1379,96768768598155),(1380,8412710712439840768194),(1381,96768768565387),(1382,129207784546474),(1383,1026944424662892738),(1384,1026942225639661762),(1385,51513710587401913503921931202173648918),(1386,1080943082922958895),(1387,129204361674891),(1388,1080977169931173935),(1389,139104060145845),(1390,13893189827),(1391,1085491219147604166),(1392,981864992377716831),(1393,1482928),(1394,8892357587952331268290),(1395,14698143883),(1396,15101264077),(1397,10671579283),(1398,15369617503),(1399,14698143891),(1400,15101296841),(1401,76473450479740094625972418),(1402,13826023519),(1403,128656685744223),(1404,131955220676703),(1405,153521189446297461233054695446),(1406,113260302041135),(1407,119858445148206),(1408,131956025983071),(1409,8412728729037172129949),(1410,1058466322915647686),(1411,95667175735327),(1412,11745443985),(1413,120410617782426),(1414,86441406115155032525709329),(1415,8412728726838417309849),(1416,123709823754385),(1417,38689205319407381657403424),(1418,38689094629935189986885658),(1419,1302555),(1420,4612122917624525439038),(1421,2028466290842674116885172300431366),(1422,70730278001252019864174786),(1423,986391685037965471),(1424,708130114515642441741661061145),(1425,132506990739625),(1426,13356005721448725102666),(1427,856692290065372727563801321501),(1428,76171219020335037466517712),(1429,134702725243050),(1430,86441664356061815668711446),(1431,5756068777307792465944),(1432,986403780672577695),(1433,12765709902292852490266),(1434,13960339531),(1435,240187873930756292923244126234),(1436,262466865186225991416331452422),(1437,255945292832306852942358054504686526229012144997023775),(1438,111225898279994892151955529),(1439,12550660253),(1440,38689094494794762149904406),(1441,19109559139433307523521599230210949142),(1442,13577312604388730871887),(1443,12349415569),(1444,16980050077),(1445,38689094494810157191938074),(1446,228707009282110),(1447,316950432568012044583183843357),(1448,38690238436155800974508092),(1449,7261726632733512537842250461012066),(1450,12550865053),(1451,38689094494809606832078874),(1452,102816485294234),(1453,1441849),(1454,466993),(1455,12080971830),(1456,9335079445721628868802),(1457,113813010128967),(1458,2028384577127457100133599765872650),(1459,986391685037899933),(1460,113813010702471),(1461,132505111232681),(1462,16174940329),(1463,1540153),(1464,12617908281),(1465,15975159621249294188566),(1466,316941969902780279295553617942),(1467,130307229155533),(1468,132507057660088),(1469,129206576603275),(1470,13892198475),(1471,129758144053323),(1472,71032804631083553853604034),(1473,94904034426425421198606367),(1474,129207717552333),(1475,1302551),(1476,104575551798932479471476767),(1477,34758831188952051053969430),(1478,132502896591014),(1479,132506923425997),(1480,891425031278863905493223014470),(1481,72846451628433328431497410),(1482,1540249),(1483,93694961032856553415655455),(1484,102266258841655),(1485,113253321793553),(1486,132502896590993),(1487,11811659833),(1488,130306826453197),(1489,15101239504),(1490,102816283861146),(1491,102816283877533),(1492,98416962257043),(1493,10671595659),(1494,100949475365906288218857546),(1495,1058449279075868826),(1496,123708816728209),(1497,120407194804371),(1498,12507189738243388162054),(1499,98967724818478),(1500,11745443974),(1501,10670530583),(1502,8043618171440365387911),(1503,316941063208429071974319644701),(1504,107214464753839),(1505,139100771164253),(1506,12175256455500821782571),(1507,990912328639324365),(1508,132506252443855),(1509,1441853),(1510,499761),(1511,842274296663621662),(1512,12416565294),(1513,38689906390261073732845630),(1514,1080965627274182800),(1515,111225898279992691517685777),(1516,131954013225104),(1517,32039412254177977467813894),(1518,70730204164734479723225288),(1519,517286693199637728055689100903967705489437),(1520,13577871088677286715472),(1521,9298240006267967471818),(1522,103366736668787293322403865),(1523,2028466291749552967052931537059858),(1524,13318999627365622546498),(1525,2271899778577775247328590166507564),(1526,109413152407687),(1527,269902967976462551764787347462),(1528,1080965077316993168),(1529,132502896558225),(1530,2068998919981883390543564107759622),(1531,9335151511563212128460),(1532,626470204061682465020520759490),(1533,1026944424797216962),(1534,1053962173465280650),(1535,1441945),(1536,76171182131347190535807180),(1537,104576695506072249255059485),(1538,76473265980763713637466300),(1539,103366642786331),(1540,68916852333301533960061082),(1541,1062978719844114637),(1542,842260551895662646),(1543,139104060407965),(1544,139102986149997),(1545,1612416766616059942),(1546,16174776465),(1547,8670987648019868237962),(1548,1612398074985767010),(1549,132506990485680),(1550,132506722107537),(1551,134705007198397),(1552,14351864145614947368966),(1553,871548477895258300936702566480),(1554,499769),(1555,12322848430735546228806),(1556,67963555842068352477073370509482319890),(1557,103916399558710),(1558,289712427268365160154757873716),(1559,123709823770769),(1560,87421711753270),(1561,222108463186019),(1562,1085496717980950733),(1563,16174743697),(1564,1630361895557636173),(1565,139100771664026),(1566,12685041810),(1567,102815746965650),(1568,13624402059),(1569,9298240006267967594703),(1570,8412728728487684751513),(1571,8892357587952868163778),(1572,16617195862012035674647215643683971082),(1573,129207314809039),(1574,11812544665),(1575,8633923006042299809963),(1576,1085495067505434827),(1577,70730278001249820706291850),(1578,70730278001253119375802562),(1579,623994626214566603730171035842),(1580,11342651537),(1581,9298240006267967611082),(1582,3724368744495445259213762556098501381221564482),(1583,13355924648406880313355),(1584,121510531637384),(1585,113812742332555),(1586,1026940025743884441),(1587,12617949337),(1588,12147990681),(1589,120960977592525),(1590,127557845844085),(1591,10603716655),(1592,16443179189),(1593,9298244509318241714379),(1594,1026944423991722129),(1595,12349513885),(1596,53332287078425),(1597,8670987639222433071242),(1598,103915124400182),(1599,109411608748178),(1600,103366643761299),(1601,66498447057536491931697290),(1602,94905289007702009469853725),(1603,1080943080842584118),(1604,7674777865008324853814),(1605,132506990543023),(1606,11745443879),(1607,5829873742162616893457),(1608,76472970792326687394119834),(1609,13392615451480048320534),(1610,16443138194),(1611,13577871061738244931632),(1612,896344759033901351275193958474),(1613,68916852369334729025536154),(1614,16616688737389691836617105506075492358),(1615,842269347921674379),(1616,16174669994),(1617,873794544776331398),(1618,8634085135073625366571),(1619,17115838850114959986196219847254360074),(1620,6862837375892594237487),(1621,13651113095329265180727),(1622,1878064824006098994),(1623,15975159617400802197542),(1624,93695994050526330485137446),(1625,1008885487811289135),(1626,1080926589241925649),(1627,120410684514451),(1628,120410080493661),(1629,123151745146919),(1630,11585118260682304167978),(1631,8412728726288862822557),(1632,1008893184392683567),(1633,103366625961301253300871199),(1634,7600896314770914394139),(1635,8412728728488020402370),(1636,8043618173089700003978),(1637,8855274911783164182555),(1638,871548477895258300936769241117),(1639,96768768532615),(1640,1135039063265132714),(1641,1338782648789837784812605715595270),(1642,97318524043280),(1643,98967321985138),(1644,1026919682966675591),(1645,98967322083358),(1646,837768498012897343),(1647,1441961),(1648,837749804301860927),(1649,119859250413631),(1650,8080511661236917780543),(1651,12482764831),(1652,102266662355002),(1653,12416573609),(1654,102816753819818),(1655,1531967),(1656,1080977166776803345),(1657,1135026963334570077),(1658,8264857502583775559738),(1659,123709555343453),(1660,72846340947976033335263408),(1661,927843781712404497),(1662,8264979100320718872634),(1663,837768498012905535),(1664,224308023312483),(1665,100949253964441708053258310),(1666,1053944579131490463),(1667,8633787863964255625246),(1668,15302336647),(1669,1134960438653182006),(1670,12416565311),(1671,79170139242543),(1672,113259361779759),(1673,1058470170803527855),(1674,1058448728514551943),(1675,1053921484756082735),(1676,842272097774551186),(1677,15302361223),(1678,11677646911),(1679,63229100056630),(1680,1540277),(1681,125908041678926),(1682,1532085),(1683,9335133493863080468661),(1684,13355929156955920621615),(1685,8043492053604476100638),(1686,871548477452536443168008822816),(1687,8892141388778314014750),(1688,139100771778736),(1689,123708951314577),(1690,83568856916027),(1691,1080981022584717456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34e60b4816d03a5 0x237269dc3b71281 0x1f8269ec7d30946 0x247269fc9190946) (w 0x9626a0c7e50946 0x2a7c0214259843e 0x2d7c16282c70266 0x9dc4ca81d7093a)) (q (w 0x21941a3834b04e6 0x34d40eb8335066e 0x34d61d48042953f 0xd2c519827304ee) (w 0x75c4ca85510a9a 0x2a7c19c89b49a87 0xcac66d433985de 0x2a7e11b825c936b))) (q (q (w 0x35161b48b0f1361 0x2bf26a3c27f19b5 0x336a6a4c4390892 0x18026a5c2e905c6) (w 0x353622c847b0eee 0x353e1b483d912a1 0x2c826a8c58b07e9 0x4439e4b21836a)) (q (w 0xb8c4938d09001a 0xbac5aa4d5385d2 0x355e13f8b5e9aab 0x356644c841f1111) (w 0x2d7a6adc05700d5 0x13fc4ce4d5d84fa 0x358658388129abf 0x358e57288770509)))) (q (q (q (w 0x1ea26b2c0df0265 0xb946b24b9b9736 0x41c4fa4d6598ca 0x10b46444d67820a) (w 0x221c0018a71161e 0x2da44fa4d699126 0x2b3a5b4c0c51ad2 0x16c0bc8d69878a)) (q (w 0x224c443817b16d2 0x307a5b4c2ef018a 0xecc6734c1f890a 0x17362b785cc8767) (w 0x2b22673c02f03f9 0x14bc5c44ac986b2 0x2b063298ac09713 0x29b2429c01110a5))) (q (q (w 0x194c5424435886a 0x14ce2998cc294db 0x337223dc52b08f5 0x14b43d24a8599fe) (w 0x14be2978c028f4b 0x308a593c52d164d 0x14b43764c038a4a 0x308e32b8d2c8ddb)) (q (w 0x2c723c2c36f0f09 0xd4c4234cc393ce 0x30b62b48c2c908f 0x6421c3c351070d) (w 0x1b6460441918a5a 0x334e0e68cd29813 0xe24b5c65712d5 0x5a44f0403983be))))) (q (q (q (q (w 0x33760f18d6493c3 0xca23c8c6570f21 0x195430e43298cae 0x329e0e58ca68c3b) (w 0x1e3262ac9e718a9 0x1b6464d478d8956 0x1e7629a879c9937 0x43229ac5351675)) (q (w 0xf52084c109000a 0x4362cf85a100ba 0x2cf21eac1e510a5 0x195460148538cae) (w 0x14962928be49677 0x308a3adc52b0eb5 0x2c64f4b3d8a4e 0xe6002803897cb))) (q (q (w 0x217a293c5270f21 0x195439d47918a5a 0x203e298880e8e77 0x23a198c52b0661) (w 0xf6242fc65f0cee 0x2b3a601c05b099a 0x33843108b850012 0x16411f82c702f2)) (q (w 0xb8c106834718ee 0x9cc2ef8a850afe 0x1d9c449864d04c6 0x20ec0d881af018a) (w 0xbbc19a833710ca 0x75c015810a9847 0x226264fc34b04be 0x219464f82791846)))) (q (q (q (w 0x6bc0628335066e 0x308e177883b0362 0x6c40d780c5193d 0xcbc6854c9f9076) (w 0x9dc5398349111a 0x71c0e187a90fe2 0x1ea463e886c99ff 0xd2c1a3827704e6)) (q (w 0x151c67f87cd03ae 0x1ccc611888f0a7e 0x219419c864f0c9a 0xcd4177883b066e) (w 0xd842c286a690db 0x2c423880d90cfe 0xce40a38b370306 0x22644488835110a))) (q (q (w 0x9cc54282a704f2 0xbbc13b87a9038a 0x2c619a833710ca 0x2c46718bb319c9) (w 0x1ce4349876b0bbe 0x16e42db85470e7e 0x18740e2873b09e2 0x31f419687f1113a)) (q (w 0x4440eb8347061e 0x20ec19c864f0c9a 0x226413b87a904c6 0x21941398a8504f2) (w 0x2c61778335066e 0x22542cf85411111 0x225c52d888b0ce6 0x20ec196889d0b5a)))))) (q (q (q (q (q (w 0xca42d58273150a 0xce413187cd038e 0x226413b87a90c9e 0xbbc19b886504f2) (w 0x2a140588d21066a 0xbbc19b886504e6 0x327c4368a23066a 0xcd4177833710ca)) (q (w 0x1132058c335111e 0x2bc42a78a0b07b6 0x5fc01a84dd01ae 0x19ec349809b030a) (w 0xcb456d40358382 0x17742d585b9113a 0x17c18a80350ee2 0x20d4442864d0cc2))) (q (q (w 0x9dc3d482631122 0x2a1415382791132 0x6bc09a83ff04e6 0x2c419a833710ca) (w 0x225201ac2ef1076 0x19343b885df0b06 0x219413c889904c6 0x222a194c335066e)) (q (w 0x282c3b7839b06f2 0x18c10580d717ae 0x1a3404d811b022e 0xd401983290cf6) (w 0x221419c864d0cb2 0x22641318891106a 0x20ec0d880e704f2 0x1ea40e0807100ee)))) (q (q (q (w 0xcdc43282ef04ee 0x1a3408b4035866a 0x1ea419c80330652 0xcd419b886504ee) (w 0xb5c528817e8067 0x1a4c08b81190126 0xb7206bc1c10d1a 0x22742dc86a50d9e)) (q (w 0x20d416b8347065a 0xa9c13c88991122 0xcdc4328273150a 0x227216ec2ef066a) (w 0xc3c18c8347151e 0x1a440c0817f09ba 0x24c16e81190d0e 0x1ea40e08273150a))) (q (q (w 0xcd419b886504ee 0x24e2d5833905de 0x9cc0bfc2e31509 0xbbc19a833710ca) (w 0xf0c1c986f48303 0x227456084e709e6 0xd1c187832d0306 0x198433386ff0302)) (q (w 0x1a4404d806300c2 0x45c34486870cf2 0x1dc42ee85df0126 0xd4069803301ae) (w 0xce4327864d0382 0x288c4488835110a 0x9dc3d4826310da 0x2a1415382791132))))) (q (q (q (q (w 0x4d40d880e704e6 0xcd419b8865035e 0x21aa019c2ef1076 0x2a14449832b1a36) (w 0xcd419b886504e6 0xd6177883b035e 0x1f3401a80330fe1 0x2da44ec4033866a)) (q (w 0xcac53887f102f2 0x2a1444982e3068e 0xcdc43287d104e6 0x264c0d781b1066a) (w 0xcc44482ef1076 0x131a019c0b1066a 0x116c273888917ce 0x223409a8c6308a6))) (q (q (w 0x126467281af06ee 0x39c6b38105092e 0x222c3f88129113a 0x10c19582c5065a) (w 0x350c4ca83470966 0x9cc542803303ae 0x219419c864f04ee 0xcd44488835066e)) (q (w 0x2c4436872313de 0x219464f82ef1076 0xce19a82ef066e 0x15e201ac4dd09a9) (w 0xc5de40618aae 0x24e1e6839c80c7 0x10ac44789550aa1 0x9dc13c87a91132)))) (q (q (q (w 0x105444987d104be 0x9dc13c8c868137 0x26c444825f0163 0xcc19a833710ca) (w 0xcc0588c9e8137 0xcd4177833710ca 0x45e017821081af 0xbc0d88c89035d)) (q (w 0x26c06b88890822 0x105419a82ef1076 0xcb41a240338066 0x23bc21087c08137) (w 0x1e8421087f681af 0x84611f825c8303 0x97a16ec37d0af5 0x15bc086432983ce))) (q (q (w 0x17aa19ac56b06e2 0xe2a19bc56d0ade 0x196a19ccbfd1a9e 0x2b242a7439b80ba) (w 0x13ce2738a6c8787 0x16842cf805d0475 0x18761a086408b0b 0xcca339c3af0819)) (q (w 0xf34532467994e6 0x1ed421188e08cf7 0x1a1e4da83468cff 0x328a344c3cd12a1) (w 0x3364346c00d0022 0x1bca367c27303ca 0x9cc66c800d0022 0xc1e8865a8e47))))))) (q (q (q (q (q (q (w 0x240c23d88f287a3 0xedc2cd4739923a 0x103c2f2859e8edf 0x9e454945e5879a) (w 0x21b61fd806a8ee3 0x4324a8c3211481 0x11642fd495594b6 0x2b6e18e81da951f)) (q (w 0x76259bc2350b41 0x15ac003800d0022 0x1efc21188ec96d3 0x2024273890e977b) (w 0x308e2bf862097cf 0x5da058c0b11111 0x321e640830b00b6 0x17a41dccef1075))) (q (q (w 0x6140c180d301aa 0x4e409b866480bf 0x61613e8cda81a7 0x1e8c1a3834b0642) (w 0x29f45604c89838a 0x33bc40a4a7d94da 0x1ddc2ff4ce58066 0x33fe2118a7c8eef)) (q (w 0x136a685c26d0f45 0x114401a4d2d875e 0x350e02e840e806b 0x1f126a7c4390bdd) (w 0x1fa40e18c8905ce 0x32261908cdb0646 0x18826b2c37d1035 0x2c4a395cce50e56)))) (q (q (q (w 0x337a6b5c65519ca 0x35ac24e872b042e 0xc3c644865505d2 0x13c4247832119b6) (w 0x1fa4192882f1042 0x854519472b8646 0xb42644c34b0a9a 0x2b2420742d18526)) (q (w 0x3400887c89ad7 0x1f263ee80070fba 0x4400680070e79 0x1c0ea4d6d924e) (w 0x1c4214d6f8022 0x35c64728011001a 0x35ce47381f11111 0x219a6bac07d1085))) (q (q (w 0x1fea6bbc01f0066 0x1d5c12b4d798276 0x124430047578bfa 0x19ac3ba857d05aa) (w 0xbdc36e86db12e6 0x2e345db822903e2 0x1bcc5488d6d0aae 0x2da418781d303aa)) (q (w 0x33a4149803303ca 0xc9a548c32d064a 0x12e44ca8d7b80f2 0x9e42a487b70062) (w 0x27b431085e90506 0xdcc2b6856f066e 0xcb4003836d0ae2 0x43c0944d7d868e))))) (q (q (q (q (w 0x112c02184b918c6 0x18842f482830a92 0xcdc4f6838b01ca 0xdc41b9856d0ade) (w 0x2a44006836d0ae2 0x2d7c504832f19ae 0x3966be8347065a 0x146425c8bb31af5)) (q (w 0x9e42a487b70062 0x27b431085e90506 0xdcc2b6856f066e 0x441b6857106e2) (w 0xd1c196832f01ca 0x17f43ba86988063 0x112e001865a81cb 0x240a28cccfb0f55))) (q (q (w 0x220a631c8e1076e 0x1eaa67dc0330676 0x5446bc4d7b80fa 0xc628a80309af3) (w 0x33a469481f11925 0x155c1838bd11a1a 0x75454880f1171a 0x335c50481d30de6)) (q (w 0x35b45af87c903ca 0x341ea8011000e 0xb5c2b785ab0b86 0xc417482eb05c6) (w 0x74c30e85ea83a7 0xc601886190c2a 0x7c46948abf059d 0x74e149833b0aae)))) (q (q (q (w 0x161c1f0847117d1 0x18042fe83930412 0x95c2bc857d0b36 0x1aec2ab822903a6) (w 0x8ac3638aad12e6 0x7c414982cf0d86 0x79c12c41d38676 0x1efc03e88ec84b3)) (q (w 0x3f407687d48c33 0x220c11488968c3b 0x270c272884a8d87 0x440038a918e62) (w 0x71400a4abf801a 0x70c3cf4b8d8e62 0x1540344bd1838a 0x32c25f4c19b032e))) (q (q (w 0xc1084c938066 0x51c0a887e89963 0x35f609e87f29a1b 0x18743e680ef1115) (w 0x6ec0de87b49aff 0x360e00680149b03 0x3400880070de5 0x4466b4d859246)) (q (w 0x361e03c882899af 0x36262d583af0b31 0x207a6c3cd870f75 0x32bc3284d8b80f2) (w 0x362e6c587b2995f 0x20b26c6c0bb0c01 0x36463df8d8f80f2 0x1e626c9c43d0bdd)))))) (q (q (q (q (q (w 0xb4a6cac0330ca6 0x12c64e4d9781fa 0x4ec5904c9d84ae 0x2d2e0198b4a9b33) (w 0x2aca362c6c5059d 0x32cc4704d9b846a 0x330666088e09967 0xb52362c1f10d89)) (q (w 0x13c1184d9d8522 0x367e01982f705f2 0x15a410182b303b5 0x1ce638e87389b43) (w 0x6c2655c4591955 0x7c449a4da3820a 0x369e2d68d289b4b 0x228a6d4c2770691))) (q (q (w 0x8126d5c03319de 0x108c518420593b6 0x1df42634dad8ca6 0x222c6bf8b428efb) (w 0x1e440e4b438066 0x36c64378daf8f62 0xbda6d9c4e90de1 0x26442bd4db59336)) (q (w 0x13b427486f49b6f 0xf4e1e985a89b73 0x156a6d9c4ed1b65 0x91c4a54dbb8e86) (w 0x252e2ef85db084a 0x36f646e808b1039 0x2832032c0650325 0x11442fd4a0d82b2)))) (q (q (q (w 0x16fe1f385be9b7f 0x15126e0caad0b2d 0x13c43fc4dc389c6 0x3716187832314da) (w 0x1e4a6e3c14d0cb1 0xcc4b14dc9879a 0x16b46e08d949b97 0x215e42b86509b9b)) (q (w 0x2cca3c9c3af0f25 0xebc1e688f102a2 0x294e2bf8a529b9f 0x21da6e8c43b0aa1) (w 0x374e2a8854d0a1a 0x2d2a6eacbb1161e 0x207447889b302a2 0xbe0178bfc9baf))) (q (q (w 0x37661308bb90006 0x164e31a8593098d 0x31a41a582e71411 0x4ec6af87f89bb7) (w 0x377645f88f7026a 0x295a160c2c117d1 0x2c3c4ec4ddf885a 0xbec50e8a749bc3)) (q (w 0x97412f821f03ce 0x79c12d4a758066 0x379666f8a089bc7 0x376c6f3ca5d0695) (w 0x2ffc6bf4de98692 0x19bc13c80451bd7 0xbe432986df11fa 0x23c40a880331bae))))) (q (q (q (q (w 0x9cc5044dd7903a 0x376e6ed8c691bdb 0xb5c3298a1b11f9 0x376c6bf8b431682) (w 0x375c18783190ff2 0xcc47889b302a2 0x2d0e4458293103a 0x16e437a86b50461)) (q (w 0xbdc23984ed0732 0x259c56085df0bba 0x5343b5867112d2 0x2d2c6ca86510856) (w 0x23d445e848f11e6 0x276235ac6530066 0x27746ef8d95959e 0x194c35a8ddd1696))) (q (q (w 0x9e413b88fd0f62 0x93c45f88f704c6 0x222c40e8b430526 0xb5235ac8a511fe) (w 0x376c10f8d7f1bc6 0x1b2c33887f905ee 0x19545a586510276 0xa4c019848f11e6)) (q (w 0x69a6ebc88b11fe 0xbe436f866f1bd6 0x35fc53a46df8066 0x1b7c4ee8ddf1bc2) (w 0x23dc35a8dd71bba 0x20745a18293117e 0x1ad645288ff1116 0x1b7e1398d211411)))) (q (q (q (w 0x1ad41878349061e 0x29d61958a088d6b 0x2d0e1a4834b19d6 0x6dc3ea8c690ff1) (w 0x9dc3d88a090376 0x188c6f44dd784e6 0x378640e86b51bae 0x37760a88ddd11e1)) (q (w 0x6d43fc8a6114e9 0xd241a58de10faa 0x1ad635a881d1bae 0x23cc21584f112cd) (w 0x192c0bc4a75891e 0x2b5a6ebc1af1326 0xc6450f89ab03ce 0x1fe409a80e7020a))) (q (q (w 0x31a40d789950362 0x194c2158dc295af 0x29d63298a749b87 0x6c40f380e7143d) (w 0x2c5c0d78ad7156a 0x229463487f90632 0x37861718c7695af 0x28226f1ca750ff2)) (q (w 0x2b3c3104de99bc2 0x2f5c1a3857f058e 0x2a3416888dd05ae 0x34143b5866b170a) (w 0xbe401586dd0db6 0x39c09a810b18fe 0x375c0d881af1326 0x378c6f487f90632)))))))) (q (q (q (q (q (q (q (w 0xcc45f88f715ae 0x9dc3d882630d6a 0x23f432982731412 0x222c47f829304f2) (w 0x2d0c1994ad7914a 0x2d0e57183490c46 0x1646464ad795ae 0x4d407389ab143e)) (q (w 0x26540d781b11326 0x2f5e63487f90632 0x1f540e08de90ff1 0x23fc1498bd70f62) (w 0x222c13982771412 0x2d0c56b86b5114a 0x2b5e07c86588d6b 0x28225a1c42d161d))) (q (q (w 0xd241a38273056e 0xeb41d485ee97af 0x378e27288309a0b 0x36d267cc58919f1) (w 0x12ac2a64db58066 0xcc55c4de9988e 0x153c25688769573 0xa4c5a54deb8a9a)) (q (w 0x37c618a86609bdf 0x259a6f9c2c30c85 0x37926fac03309ca 0x16343104de5865a) (w 0xcb431d8a0905d2 0x23dc45f89d30962 0xcb46f68de48b1b 0x379436f83489bcb)))) (q (q (q (w 0x161a35ac6b51202 0x161e2bc857d0726 0xdd236fc57f1b25 0x29162f68a4507ee) (w 0x1ec26f2c55b1a51 0xa0c36f4ded80f2 0x364e1418d928dbf 0xe726fbc1a505a9)) (q (w 0x23dc04588dd1b9e 0x5444788135117e 0x37e603f86589b9f 0x19846e3c1491b8d) (w 0x37dc18b81ef03d2 0x1b2c5ab82f7197a 0x37ee01986510ce2 0x26343948dcf1571))) (q (q (w 0x23ec01986510ce2 0x19541498dfb0452 0x22f447a8845103a 0x9545b78c929b9f) (w 0x1b2c6fd8dcf061e 0x195447f82930ca2 0x23d445e848f11e6 0x21bc4458033108a)) (q (w 0x207445289010d6a 0x2b5e0798ad696df 0xa0c5d18a450a9d 0x352446e87b11ba2) (w 0x194c47e808b00f2 0x22fc47b89bb169a 0x2ec45674dcf903a 0x1e446e87b11ba2))))) (q (q (q (q (w 0xbec18c87f90116 0xcc45f88f71b9e 0x157a6e7c81d1bba 0x26cc6f68dd10e1e) (w 0x22fc47b8dcf13ba 0x7a4535470f903a 0x373e110822703de 0x1ec44ac8acf1ba1)) (q (w 0x23dc045807911ba 0x1c3c11488fb117e 0x2dbc40e890110de 0x103a387c8a50d6a) (w 0x18ca1e1cdd10786 0x8a43344b6f855a 0xba450446698066 0xc3c1a38ddd85c6))) (q (q (w 0x37f65c38a1e9bdb 0xb4a54dc0331535 0x2b3c4d84dff970e 0x380e56785509c03) (w 0x3816286851113b6 0x14445674e078abe 0x37f2704c54f0aa2 0x23fc14981f1162e)) (q (w 0x1c3c452886f1116 0x1c3e6f688f90d6a 0x39c0d281a91039 0xcb45044dfd826a) (w 0x2ae46fe82d49c17 0x26ec36588ff0526 0xcc0f88b4d0ca2 0xc447e86571116)))) (q (q (q (w 0x21bc24788a511f2 0x3836479870f0d6a 0x383e042807f0cc5 0xcc124822104ad) (w 0xcc6fe8b569c23 0x1d7437483849bfb 0x177c4a5841f0852 0xb7a374c6570af6)) (q (w 0x1a9c64e86d101d6 0x7c400c86e90b06 0x37f41148251055e 0x1d9c7088c9305aa) (w 0x258c35e86cb0e92 0x23f432b86510f2e 0x7c447f82930062 0xcc42288f5117a))) (q (q (w 0x1ad4437888b114a 0x23cc247870f0c46 0x17b2075c8f91c1a 0x11242a746a78b86) (w 0x252e6bf881c8dd3 0x76a522c47f1489 0x1f43d84dfd9c1e 0x222c58b8a9a9c1b)) (q (w 0x1ec421d87ec9c23 0x22fc47b8dbd00f2 0x187c2a64dbd903a 0x383446e461f8c86) (w 0x3842706c78b04fa 0x222c6de82930eb2 0x15323accded11fe 0xd1c2c68e0b1c1a)))))) (q (q (q (q (q (w 0x1fb43ac82d70696 0x21bc45288bf11ee 0x3ae075870f0d6a 0x16362d480590739) (w 0x180235ac22905ed 0x1d8c2e0470f8aae 0x2d3455e859a8eb3 0xedc55d47638aae)) (q (w 0x2cd659a85989577 0x11046decacf0a99 0x11144e94e0b8a9e 0x38463f68e0d9c16) (w 0x384e2868ae51c11 0x20ba526ca4d0539 0x1a3c0ab4e1580f2 0x1ec47041578cbe))) (q (q (w 0x2d7c2c588988d1f 0xd3c1a9849a9c2f 0x94c12f801e9c33 0x2932129c26303ce) (w 0x1d4a526c1cf0172 0x18ca4f8c0fd13e2 0x22c4744e1b89c6 0x387e1be8a869c3b)) (q (w 0x972710c0790f79 0x1e43d042ff85fe 0x38961d680429c47 0x33c43d7841f0f79) (w 0x38a61be8d709c4f 0x246a715c4590a5d 0x138c5a84e2d8ca6 0x162c14085ee96a3)))) (q (q (q (w 0x204a717c43d0503 0x3c43e24e31934a 0x1f43df4e339afe 0x38de045882c9c6b) (w 0x35be0f2800d1add 0x131271cc0790f7d 0x5da71dc7290916 0x19120bbc011001a)) (q (w 0x38ec5a045c98b92 0x125a71dcb13131a 0x2c4c5a0871d097a 0xdf44ba4e3d931a) (w 0x24bc66b4e3f83e2 0x390620f896899af 0x1eca721c08b1055 0x20ba722c7c109c6))) (q (q (w 0x35bc1864d2b9a56 0x24143964e4787aa 0x13bc27586f49c93 0x13be0a88e3a89d7) (w 0x205271dc07d0fed 0x2d02725c8a30116 0x1eaa726c08b198a 0x38ec3d04e4f80f2)) (q (w 0x23c407e888c9c77 0x28941ee84c69ca3 0x394e2708b4d12ce 0x360e00380111b05) (w 0x220a72ac7811139 0x1a140814e5782a2 0xb760f882dc8207 0x15f2342c4591631))))) (q (q (q (q (w 0x16b44754e5986fa 0x1f43e04e5b91d2 0x1c00887309cbb 0x1f43d14e5f801a) (w 0x12bc070812c9cc3 0x1c00886fc9cc7 0x11643004e65801a 0x138c4854e678526)) (q (w 0x5543314e699282 0x1a6c16f4e6b82a6 0x136626e84d88d37 0x11543754e6d875e) (w 0x180452782fc9cdf 0x8a45c14e718c9a 0x39ce10b8d6e9707 0x18273ac1b90fe5))) (q (q (w 0x79c6494e7783e2 0x2504018893c9cf3 0x2da61968b689cf7 0x39f60dc81bf0f41) (w 0x23aa73fc32d10e1 0x342c4154e439c86 0x3a0609d87649a17 0x2512741c1bf0f55)) (q (w 0x24f2742c6570caa 0x319a743c8b30452 0x77c1424e89865a 0x39f464787a29d17) (w 0x32a665488b2991f 0x33ee6778cfb1aed 0x20ba73ec1b91659 0x1eba746c7c100f6)))) (q (q (q (w 0x1ff2747c81b037e 0x155c7384e91836e 0x385670a87c09ce3 0x38f2710ce211055) (w 0x212a71ec4a301de 0x3a4e008800d000e 0x1f0a74ac1bd0f91 0x1fa274bc1bd0372)) (q (w 0x3a5e74b87c50386 0x3932732c92b1cc9 0xdf449b4e4d98de 0x3a4e4838e929d33) (w 0x360a74dcd6f1529 0x71c3d04d838f6e 0x24025e8cbd10f86 0x337a74ec7e70946))) (q (q (w 0x71c3e24e9f84fa 0x6f43cf4ea1837e 0x1f7a750cea10f46 0x396c4774ea38946) (w 0x1f4c0e187f69d4b 0x1f5c27187e69d4f 0xc2a754ce45038e 0xcac66b4eab82ba)) (q (w 0x3abe04588e69d5b 0x31ea758c5c30b09 0x22c6624eb387a2 0x9fc6a84eb5834e) (w 0x22dc0a889109d6f 0x1ecc0a887aa9d73 0x2bf275dc1a700f2 0x31bc75a4ebd8822))))))) (q (q (q (q (q (q (w 0x23b421087be9d6b 0x22dc11489409d7f 0x2a9e1968aa69d83 0x35b2761ccfd114d) (w 0x30dc3dd4ec598d2 0x3b2601d884e9d8f 0x1fea765c3cd18f5 0x612766cb2d008a)) (q (w 0x6161a3834b065a 0xd1272fc8011cbd 0x316c1a64ecf8642 0x239a768c36f0796) (w 0x602769c7b900fa 0x23f206bc0d709e2 0x23ea0c0c7e30946 0x128c4524d3f9a7e))) (q (q (w 0x2a8c11d48a58f9e 0x300e1f68c028477 0xbe26d0c1cb1b41 0xcc17d42f98066) (w 0xbf601982fc85f7 0x20fa17bc03305ed 0x248c391483f8066 0x349e15f8d268e47)) (q (w 0x378a681c52d1a05 0x14a473e4de38a46 0x2c8619e8b209cfb 0x32226a2c3631a89) (w 0xcf46cc4c8985ce 0x370e2918dc29b33 0x2faa5b2c1cd16c9 0xcc3be4beb8ace)))) (q (q (q (w 0x33e61b58cf88efb 0x373a2dfc5670b7d 0xcf44f84dcf839e 0x23064608e4893e3) (w 0x28823acc5670eb1 0xcc5ab4a218db2 0x14a6294896096af 0x29aa176c65705d9)) (q (w 0x19545a84961839e 0x215e019885694d7 0x2f7a5a8c5311c7d 0xdac1024bdf8066) (w 0x37de19f8df6840b 0x17a5a9cc4b16a5 0x193c67d405f8382 0x33ee1b68d448c9f))) (q (q (w 0xb426a2c33d1b2d 0xcf45cb42d18066 0x365e32a8e1a972f 0x1ad2296c52d0e35) (w 0xd8c67c46b58066 0x2e0e0198b828e37 0x28c2295c52b1a99 0xcdc5224a318ca6)) (q (w 0x148e2918a6a948b 0x3b42535c33b16a1 0xdbc6294b51986a 0x11e61eb846708f2) (w 0x1f3a629c3d51d35 0x23a267cc7ab038e 0x24626a6c7bb00fa 0x35944134e1b8b5a))))) (q (q (q (q (w 0x38fe09d8e4e9acb 0xc12724c0ef1659 0x1fca182c135050e 0x1f5a727c8a709ce) (w 0x3a6e40f87b30376 0x1f12768c1bb0f41 0x6d44034b2f965e 0xc8466b4ed59056)) (q (w 0x2d9e1918b669daf 0x2cb276cc32b1451 0x2c3c2a84edb836a 0x13e427d88771dbb) (w 0xcac1a14edf9bd6 0x2cbc0da8ed09dc3 0x15342568c469da3 0x11ec1be89089dc7))) (q (q (w 0x386445e4ee58932 0x200c0a389089c33 0x1ee403d88e69dcf 0x341668280429dd3) (w 0x323c3da8e911041 0x154469a8132991f 0x200c72488269a6b 0x392647c88af0fbe)) (q (w 0x246a748ced50fc5 0x8c3544ed59292 0x6d43fe40238af2 0x2d960298b649dd7) (w 0x20b2722c42b1c89 0x3a0449f4eed80f6 0x1e8a740c809116a 0x3b4459787e90382)))) (q (q (q (w 0xc3c10f82f6965f 0x1a3e34787b49da3 0xd2a777c07b0f55 0x79c5324ef184e6) (w 0x34346bc881e9de7 0x209c59688029deb 0xd2436b86449def 0x3be6289832f0a9e)) (q (w 0xd0a77dc1bf0a39 0x7546684efd84fa 0x3c0611a8cd09dff 0x191a781c7d11945) (w 0x57439846478b56 0x1a7446f4f0582ce 0x137439b4f079146 0x1cde26d84d708a2))) (q (q (w 0x13521e9c23707a5 0x26443ad4f098a12 0x73c0e886009e17 0x1c3e22c870e9e1b) (w 0x1042787c41111d9 0x1b5c31f4f1194fe 0x20a4296881a9e27 0x3c5e1e284d29e2b)) (q (w 0x264278cc5570edd 0x11747374f1b887a 0xf346048b049cdf 0x3c7e03e88e49e3b) (w 0x3c861b783ef0699 0x3c8e2b6856f0bd1 0x2c726b4c3591ad1 0x293c55c4f25978e)))))) (q (q (q (q (q (w 0x39c16b82d0949f 0x27744f3855e9e4f 0x252a794c9b3145e 0x36544ee494b9c66) (w 0x123c79484fb145e 0x321c2d449dd946a 0x26ce4ee89b2945f 0x524eec8790f51)) (q (w 0x1e0c2a74a359aea 0x35d65768af5190f 0x23ba6caca730fed 0x300c2074e338a62) (w 0xf62794c9b3035e 0x3bfa795c40f0006 0x5b43b04eff83b2 0x38ce71989008ec3))) (q (q (w 0x3cb63fc85310fed 0x33da797c06b0149 0x83c1a54cf7893a 0x46c06a89709e63) (w 0x1d9444140d58232 0x315a08cc8970fe2 0x278c6b5411b9e46 0x15442a784b113ae)) (q (w 0x12c46ba4971891e 0x3ca462bc48f0aa2 0x35ae247854f12e2 0x35ac4b88c4b18ad) (w 0x315e2a6848e92e3 0x35ae0b3816b0df9 0xd2457f8a6112a1 0x278c131826d0696)))) (q (q (q (w 0x1ec421c8b0101d6 0x6344b8848f0876 0x8ce1198bb894c3 0x6c257fce07091d) (w 0x29f26bac9930216 0x10542738a611bda 0x10e458088fb11e2 0x2bfc3fc8971091e)) (q (w 0x6344eb89e3117e 0x24044e98bf894c3 0x10cc4f188bf14c2 0x6344eb842d0872) (w 0x1bda4f1c971091e 0x23541ba4a6195ce 0x27242af4aff9256 0x10e44f1892b11aa))) (q (q (w 0x35c22afc971091e 0x29f41318ae319be 0x2b947968af90632 0x105426e84f909fe) (w 0x2bd424789e312e2 0x15324e4caed15ee 0x38cc45189c912ca 0x3ac29889e315da)) (q (w 0x98c53e4531891e 0x200419983190692 0x78c4938933115a 0x152427f87d113b2) (w 0x278c4b8841509ba 0x2b722afc48f0abe 0x25c44f189db1ad2 0xd224b2c48f0956))))) (q (q (q (q (w 0x29cc4e346798cf2 0x15344b281e30c36 0x278c4d985310abe 0x278c4d98a5f091e) (w 0x1534267878c8a63 0x27b44b88f25133a 0x123c29884fd13ce 0x10cc5fc455f93c6)) (q (w 0x27b44b8842d0872 0x278c24784fd13ce 0x2902298c5310abe 0x2596571855f99be) (w 0x2bb45728a5b0cd9 0x123c4eb84f915ea 0x272629889711366 0x279c5c28acf18ad))) (q (q (w 0x275c576848f0a62 0x63407549c99392 0x278c52d8c0093c7 0x272421c842d0a62) (w 0x26ca4f1c971091e 0xc0c68d4add9406 0x59c5708a490b42 0x2b7447b8a5b035e)) (q (w 0x10e44f189b3031a 0x14c44e48971091e 0x30042b58c0895bb 0x278c56e816f079a) (w 0x272421684390866 0x14c44b889b3091e 0x27264ca8efe9367 0x36f24f1c5c30219)))) (q (q (q (w 0x13f44f689e7170a 0x123c4d9853113ae 0x23dc4e98c5693af 0x275c4b88433117e) (w 0x2b760c689b3091e 0x274c56e84811589 0x22fc47b80eb13b6 0x275c21989b3031a)) (q (w 0x315a0c6c971091e 0x279c4f689db086e 0x26cc4eb818d09fa 0x63624789710a62) (w 0x14b4488448f92c6 0x14b2298c94111de 0x1ec3d9485b90b6 0x634783818d0d3a))) (q (q (w 0x6340a884c492c7 0x208210cc0450432 0x25c675087d91b02 0x14b24d9cbcd14d9) (w 0xc643be49d7962e 0xedc3bec18d028e 0x26ce4d98ac095bb 0x336a570c9b11605)) (q (w 0x2682576c5ef0b16 0x216c48c49a187e6 0x25c242dc18d11c2 0xa0c5714af585d6) (w 0x2be6222855095ef 0x14b2580cbab0e79 0x372a4dfca6d137e 0x341c4154bcd831a))))))))) (q (q (q (q (q (q (q (q (w 0x259e0c6896697f3 0x337a604ce1b1235 0x16b455d4c5784e6 0x378474f8d849577) (w 0x36061738ef09a0f 0x69a6e5c3b71649 0x306a4f5c18d13d6 0x107c4154c1b8b86)) (q (w 0x36a44b84ded9036 0x386e28c8d769c0f 0x38ce3dc81f10f51 0x1a3270dc18d1c35) (w 0x1954477468d800e 0x396c2cb4f0791c2 0x20aa72dc8ef11d2 0x3c9641788291b96))) (q (q (w 0x2262604cc09123d 0x247a794c93703e2 0x1e5a716ce851c5a 0x63458a4797831a) (w 0x17e349805e962b 0x12520d3c18d034d 0x6342a34495831a 0x150e0c685428a8f)) (q (w 0x1312263c18d098d 0x63426144c5831a 0x15160c685448987 0x126229fc18d0a7d) (w 0x63424d4499831a 0x125e0c684968937 0x1022264c18d0991 0x6345894409831a)))) (q (q (q (w 0x14760c6851c9627 0x263a596c18d1659 0x634328498f831a 0x2d360c68b4c8ca3) (w 0x1e624c6c18d1319 0x6346144799831a 0x2d5e0c68b569853 0x2f7a5a0c18d1681)) (q (w 0x6346134bdf831a 0x1cee0c6873a984f 0x7a62ec18d18b9 0x6344b4401f831a) (w 0x2efe0c68bbe92d3 0x260a418c18d1061 0x6344ba4983831a 0x2f4e0c68bd292eb))) (q (q (w 0x35da590c18d1641 0x6341764d77831a 0x2d2e0c68b4a85db 0x36b26ccc18d1b31) (w 0x6346e64dad831a 0x164e0c685929b9b 0x28c2334c18d0cd1 0x6346fd4a31831a)) (q (w 0x37d60c68df49bf7 0x32ba3b1c18d0ec5 0x6342774caf831a 0x94e0c6825289df) (w 0x215a729c18d1ca5 0x63471e4857831a 0x37be0c68dee9c7b 0x3b32742c18d1dc9))))) (q (q (q (q (w 0x63475d4ecd831a 0x39260c68e489d77 0x333276dc18d1db5 0x6347264ccd831a) (w 0x3ad60c68eb49c9b 0x38625a7c18d169d 0x6347204e19831a 0x1a760c6869c9c83)) (q (w 0x3bea39bc18d0e6d 0x63477b4ee5831a 0x3bde0188946831b 0x20b477dc07910fd) (w 0x12c42a84f2d8f7e 0x2b244d34f338872 0x185c6284f35925e 0x284a628c439159e))) (q (q (w 0x3ccc2078c511e6a 0x284e21c88d9125e 0x21fa628c21319ad 0x291414182790c32) (w 0x284c46c85510a9e 0x3cd66f08cd69e67 0x1f479bc25d003d 0x2b8c28a8cd69e73)) (q (w 0x1efc03e801f04f2 0x23b43268f330892 0x1c7424c4f339426 0x35fc4a588129e77) (w 0x103c7918d689297 0x27a424b4d698872 0x139c3be49e98c9a 0x3cf6639840e8efb)))) (q (q (q (w 0x17c279fc08b003d 0x20622f8c2130b9a 0x277c36c4f418116 0x3d164f38de89e87) (w 0x154460f85e70c41 0xd1c1a58f451e8f 0x2ca41908c7a9e93 0x2b242a481e5001e)) (q (w 0x3d1428a82790f06 0x12c4018834b068e 0x2ca652d8f490c2e 0x3d144d881e50f05) (w 0x2ca430d82e905c6 0x1edc78f801e9653 0x3c8c14182790872 0x2ca63268b29066e))) (q (q (w 0x131278fcf411175 0x29027a0c697144a 0x35f27a2c2e905c6 0x391a6bec1a7008a) (w 0x194c431417782ee 0xba41718e479cca 0x18dc1718a089e93 0x28ba31bc9011a62)) (q (w 0x129c37a4a2f846a 0x29142a844a5894a 0x15141f385dc894f 0xf9e21287330ece) (w 0x3d2e20b84e10a89 0x1baa074c0e90cc9 0x335a7a6c46f0176 0x41437b4f4f8436)))))) (q (q (q (q (q (w 0x3a7c79a4f51820e 0x213e4278cd69ea7 0x1efa0c5c32b0316 0x3d443f281c71ea6) (w 0x47c61b4f539756 0x105429f411f8506 0x24fc4c68b7b135e 0x149c476865512d6)) (q (w 0x1284616496b8066 0x18d4319896b0b6e 0x235c187832d128e 0x195c2478789054e) (w 0x2c542298c670066 0x9f443f865719ae 0x47c4a18bff04ee 0x15427288b50066))) (q (q (w 0x6bc487813502d6 0x1efc7a888ff15ce 0x20240e181c50fca 0x37c42745b79ea6) (w 0xc4f9484f823a 0x27ce1708cd692d7 0x66c4a7827d0266 0x24bc42780a50146)) (q (w 0x337466b40a591b2 0x19c46c827d19bb 0xb9c4f94f539012 0x2947a9834313e7) (w 0x25ac37b80250316 0x20243df87e5018a 0x62e4f9834a814b 0x62c13e809d19b9)))) (q (q (q (w 0x25ae40488d900ce 0x64c1958ec919ad 0x294404896b109e 0x6fc0dc87e50f7e) (w 0x2962db882d037a 0x37c2dbcb4719ad 0xec756484f93e6 0x27cc42781290326)) (q (w 0x25ae77e8cd6909f 0x63e4f980df031e 0xec04e8ee119ad 0x27cc427818f0252) (w 0x6fc0dc87bf1012 0x27605281ad105a 0x4a401d8c6919ad 0x37c4b5418f93e6))) (q (q (w 0x6264f9818f0312 0x4ae095894f0159 0x6e43df81891011 0x27604e80a5037e) (w 0x2740c4c1b11059 0x6f40c4409d814a 0x276052809d0fca 0x153a052c09f0335)) (q (w 0x2b3c6e9418f948a 0x2364497819b9762 0x3822427c09d123a 0x27448e892f11b2) (w 0x378462b8cd692d7 0x24743c5861899bb 0x24bc46c896b013a 0x25ae4278cdd10fe))))) (q (q (q (q (w 0x7a6e9c27f1489 0x22d266ec61919ba 0x3374756c03319de 0x15342a88b030866) (w 0x2364497884f12d6 0x24fa427c09d123a 0x1d9c3c489b312aa 0x110420a8ead091e)) (q (w 0x137431185d11492 0x236443b854d09f2 0x213c40481c10f7e 0x27448e892f0fca) (w 0x236449788770956 0x7043df809d123a 0x11063f2884f1012 0xee43928145098d))) (q (q (w 0x126424b837906fe 0x3c44c6871d0e52 0x13ec487889b1d5a 0x137456788ff07b6) (w 0x11042a8854f093a 0x217449688d9125e 0x1f94404809d123a 0x1fb2220c8ed109e)) (q (w 0x24744aac8d9125e 0x23644978e0d013a 0x7043df809d123a 0x251c3f2884f1012) (w 0x38444a344418882 0x247446c892f0ca6 0x31d4220496b813a 0x247446c892f12d6)))) (q (q (q (w 0x20240e087bf013a 0x335a220c7e5109e 0x1ba457185511ba6 0x11044a182830892) (w 0x213c40481c10f7e 0x27448e88d90fca 0x21fc20786188883 0xfdc2f6828304f2)) (q (w 0x15442a78b0f1592 0x247467d88d9125e 0x34d2427c441013a 0x27cc524c12d020e) (w 0x20240db882d1912 0x12b42a68b03090e 0x213c2248ae50f7e 0x247446c892f19f6))) (q (q (w 0x1102256c441013a 0x123c3c4484f85d6 0x28b40508a4895cb 0x15342a88c891466) (w 0xd1c1a58105096a 0x27448e844113e6 0x10b430c4c758362 0x25645874cdd8a9e)) (q (w 0x3a0404588ed1ba2 0xcb432889470ce2 0x21fc66b8ed7067e 0x1efc66a896b04fa) (w 0x23644978809036e 0x20b425689430882 0x213c1a5834718ea 0x3372256c09d123a))))))) (q (q (q (q (q (q (w 0x9cc587887f0a22 0x37546348cd71912 0x24bc427834b095a 0x110404e891d11b2) (w 0x11062598af8813b 0x2b2256cf510361 0x2b603381950246 0x2c12091c22916ad)) (q (w 0x38f2427c3a5073e 0x250a4b5c65718de 0x2c1632b86551dee 0x130a637c2351771) (w 0x2c5263ac717144a 0x4ec4f84cdd88b2 0x11642644d358526 0x383615f86429ba7))) (q (q (w 0x167a527ca4f1955 0x15c4364e81875e 0xe6a02bc40f014e 0x21b611f839b8006) (w 0x3b2651281350989 0x2e4a1cdc39b0479 0x296c2d04435886a 0x3b8614988b29727)) (q (w 0x7a172c2e50c41 0x3cac3b44f5184c2 0x1ca42964f2b8822 0x7c414987569ea7) (w 0x91c17d47578c9a 0x13f462a424d849a 0x27a614989e898ab 0x18827aac29305a9)))) (q (q (q (w 0x26c45b04f57874e 0x2c02e8d189363 0x3c009801496c3 0x3d6622c84c49a33) (w 0x2d027adc4590935 0x35f44534f5d826a 0x25e46024d7d9d9a 0xfac0864ecd8b86)) (q (w 0x123c3b34f5f8b3e 0xdec2bb4f618bbe 0x3d8e32988ee86f7 0x18c27b2c71d0935) (w 0x32b45a64ae595ca 0x7340e8859a995b 0x1324203849a9ecf 0x2c8609e8b20880f))) (q (q (w 0x17b27b4c3231b51 0x2f5c1834f6b887a 0x3dbe01b80aa9edb 0x28227b8cd2501d5) (w 0xc2a7b8cf711d3e 0x376c6d8430b8646 0x20726d8cf71132a 0x36c43fc81b7132a)) (q (w 0x3aa6d8cf710f62 0x6ec3fc881d167e 0x1ec46d887d50382 0x35bc2de4db19ee2) (w 0x84c07588f705c6 0x1fe4755881c9ee7 0x1f546b781c10376 0x1ec447b82eb05c6))))) (q (q (q (q (w 0xd1c10980eb1ee2 0x280c4d548f78692 0x70440e87d51422 0x23dc19187f9036e) (w 0x36c47b887b101d6 0x36c6271854291ef 0x282206dc0db0329 0xb8c1a241958642)) (q (w 0x3dc655687989d57 0x2b962d6865315c9 0x3dd65a38195068d 0x2b4e35e86cb15a5) (w 0x194c273805f0ca1 0x17c192890080bf 0x7fc47889950faa 0x5bc3fc89ab061e))) (q (q (w 0xd1c5f8813502d6 0x1d40d78b3f1326 0x23d47ba87b11b5e 0x21bc2e888bd108a) (w 0x2cf202fcd1d01d6 0x33c15247d589c6 0x21be2158544908b 0x22f66f5844113a5)) (q (w 0x17a478c3250691 0x337c0ca405f9bba 0x36be27284c69a3b 0x3ac6ed8ba71295) (w 0x37761928b1e974f 0x2e527bac4b50a99 0x2e527bbca6d061e 0x13747ba4f79864a)))) (q (q (q (w 0x23ec7bc89011eee 0x37146d487b09eeb 0x29d647988f714ea 0x10ac4378bc30bb9) (w 0x34c413182770f62 0x23cc53a89010e82 0x1fe40d8894b1eea 0xb4c14380e7174e)) (q (w 0x222c47b80eb059e 0x1dac3cb866b00be 0x23ec4c689af0f32 0xb52167c48f0f12) (w 0x27fc1a34741980e 0xd2c075824f05de 0xb3e02f82cf05ae 0xc9431b8f73068d))) (q (q (w 0x18de07586531202 0xb3a479ccef01d5 0xb3e075863719de 0xd1c1a4849314cd) (w 0x2e9e173834494cf 0x33425e1ca671201 0x8d41928c0794b6 0x174416782351eda)) (q (w 0x17a167c0eb00be 0xb3c0f380eb130e 0x3dd453a8bc2859f 0x1e244a58ddb0ff2) (w 0xcf431b848f1682 0x174444588f7103a 0xb3c47d80eb00be 0x36b446e4637826a)))))) (q (q (q (q (q (w 0x2ff43d882631202 0xb46d4834914ce 0x26ac0b788fb0ba2 0x23cc0d8816702d6) (w 0x17c31b80eb059e 0xb3c5eb8308859f 0x3472167c05f01d6 0x17c12782cf13fe)) (q (w 0xf2202fc0eb05de 0x183c43842cf8c06 0x18de386898c8793 0x34823d8c135098d) (w 0x3ac28a8a09032a 0xc1a02fc05f11fa 0x259a075c309137a 0xedc264419589c6))) (q (q (w 0x2234444889708b2 0x23ce3c1854c8ff3 0x24060198cef1105 0x26f620783ed17b9) (w 0x2dc236804d0dd5 0x1ca472988311712 0x4ec5a0898d0032 0x1bae4b38b13072a)) (q (w 0x1bd24ffc21f0b49 0x1e92533c49f0942 0x84c6b74a758c6e 0x22725e1c349068e) (w 0x2f5e32a88990062 0x11ea5eecc0d035d 0x3036251854713f2 0x5e233dc16f0cf5)))) (q (q (q (w 0x8d466c8d1d9bc2 0x984209867b17fa 0x224c015802d199e 0x6c40d780050006) (w 0x195427889668cf7 0x2ee4551823e9a63 0x2ee2551c67b17ba 0x2bac4fa4bdd8cf6)) (q (w 0x19ec5518bdd046e 0x51c6d7467b835e 0x2f7610f8bb89547 0x6bc0d880590419) (w 0x22726d7c99313ea 0x261c24988971462 0x215a6e2c8991202 0x376e09a83190ca6))) (q (q (w 0x227419684fd136d 0x371444181791bb6 0x336413c80b11132 0x333c1308263043e) (w 0xc33d88930056 0x1fc40d78daf000a 0x224c4b240b18362 0x36be79d898c936f)) (q (w 0xdf444a4dc586fa 0x346a6edc4590936 0x1c7c33882fb061e 0x98410f889b1bb6) (w 0x6c4073802b00be 0x4d4435815f111a 0x22244498883035e 0x2c459f80b10cf6))))) (q (q (q (q (w 0x26dc13c88988163 0x2634058888f0cae 0x22246ed871d1202 0x195c5eb49b78cf6) (w 0x9ec720889897af 0x1f340e18ccf18f2 0x3146b387f113ea 0x6bc57381b114e6)) (q (w 0x223c5eb867b1112 0x25a268dc9010162 0x1ea4210890117ae 0x223c33d88891a36) (w 0x29cc3f8467b8162 0x2c444781c517af 0x3cee57389f49bb7 0x1f347b6cbb3132a))) (q (q (w 0x376c33d8c791ee7 0x2c44478d1b0f52 0x22345c389b68163 0x2c644d888b0162) (w 0x104433dc39f1591 0x1c6424c49b7881e 0x243426388fd0e4e 0x137449588d50f06)) (q (w 0x101420184b1093a 0x39c09a89b711d6 0x6c40d7854f0aa2 0x2592393c4151256) (w 0x1ef443e8d1b84ee 0x21f6495807b0116 0x10442a7867b0aa1 0x24ac43e88eb081e)))) (q (q (q (w 0x246c20a87271056 0x1c9e1f087588cf7 0x207a43ecf710b35 0x376e3ad84991ca2) (w 0x1fca7b8c9b70a9d 0x2e263f487fb1712 0x3dd648681511165 0x19625b9cb730ca1)) (q (w 0xa4c5ab4f77809a 0x3df6329898c9ef7 0xd441aa8595119d 0x126c23684629eff) (w 0x171421a4f818932 0xfc1d280a6886b 0x3ccc4a140a786ea 0x3dc44d343a58ca6))) (q (q (w 0x3e0e19e8ce49ee3 0x1a722c6c3cd0b19 0x335a7c2c03301da 0xd241a382130586) (w 0x142c43b8bd89f0f 0xd1c15b8bc29f13 0x29164a78a449f17 0xd1a7c6c41f1461)) (q (w 0x125a7c7c1af0602 0x1c3c46e47778eee 0x237c47688e911ce 0x245c0de87de91bb) (w 0x28f448b4f91904e 0x1e7e251879e947b 0x125a2d2c4cd0b49 0x1e5c38c8b13006a)))))))) (q (q (q (q (q (q (q (w 0x2c0c5d88dbc806b 0x36f61be8f5a9763 0x246a6adc3f11ab5 0x3a1446f41818302) (w 0x34ae69588209d0b 0x19fe713867f1235 0x1a72713c279066d 0xc4783469d8066)) (q (w 0x3e5632a882e9f27 0x3822277c4e309dd 0x3e5e443888913b6 0x2ee27ccc2770695) (w 0xb46518f9b80b2 0x1f440d781b1018a 0x3c424c4ca38826 0x328c6724f9d8946))) (q (q (w 0x3e7e56189c49947 0x6c402d802b1389 0xb027d0c033035e 0x6bc0bc8c770656) (w 0x17411f83cd078e 0x22b43678fa104c2 0xb064c9803304ee 0x6bc266805b1a39)) (q (w 0x22b436782c11326 0xcc7cf42c18066 0xb0412e805d04be 0x33946518cef1326) (w 0x33bc433405d9b56 0x2404019833b00ba 0xb0613b8ac680bb 0x104a02ec3b300b9)))) (q (q (q (w 0x291c53643b392fe 0x219e71187e8878f 0x153a4bfcf6311d5 0x3c8c7b847738ee6) (w 0xe944a34ac78872 0x3c8c3b989ca874b 0x9e41a547738872 0x347621c8f229947)) (q (w 0x5c60b881730ded 0x5ce2a684810c5d 0xe261c484310821 0x2e9a317c56f1add) (w 0x2b9c39e4ba784fa 0x3c126d5cbb3132a 0xdb438d4f0582d6 0x333632a8ccc8e37))) (q (q (w 0x21ba4c4c33b1311 0x19546d8486f8cae 0x3c861fb8f209b63 0xf9a56ec4e715b9) (w 0x1b646af43e78cae 0x291619b8a449ec7 0x812602ca0f1809 0xcfc75d420586c6)) (q (w 0xd8e0ce8eb4867f 0x27aa5a8c1f716a1 0x86c2f8433d867a 0x27ae0f2868c8be3) (w 0x38f25b0c05b16c1 0x19545a74e3d837a 0x25ae0ce896a969f 0x29a75ac3531e99))))) (q (q (q (q (w 0xd4c73740a783c2 0x3aee4498f969cdf 0x3521c4c36b0711 0xcc37540d58382) (w 0x3d36127864e8dd7 0x8123b4c02d0ed1 0x3c2c6420586da 0x390632b8e408b1b)) (q (w 0xe224b5c1bd12d5 0x31a45e1438986da 0x11dc5798b1c9ee3 0x279c4f68c47087e) (w 0x1ec66d443f8f4e 0x283c6294b1d9b06 0x6dc3fd4c47864a 0x202c329880698a7))) (q (q (w 0x39763298e5c9f2f 0x2bf46bb4ad595aa 0x107c2d6873a9f3f 0x3e864b488a88e77) (w 0x35e4b480d71625 0x128c74e84e30fad 0x1f6274ec5470a8a 0x17a274bce971dd6)) (q (w 0x17147af85ed1ce6 0x3b44464acd959a 0x5444514e738fae 0x1fc2775c81b11be) (w 0x34ac4b34fa3827a 0x34ec4884fa59076 0x3e567ca88209a77 0x2f863228be10689)))) (q (q (q (w 0x278a375c4e50dd5 0x3e944104fa7959a 0x3ea61be84949f4b 0x3eae4b88c69191d) (w 0x16a256dc2af15b5 0xf0a7d6c59f0c5e 0x350a1e1caab0876 0x2f9c4a34d438872)) (q (w 0x3a6674c88ea97cf 0x3ebe44a80fd104d 0x3d460f381f11ea1 0x26e13b82e30135) (w 0x289a020c041017d 0x1f7a05fc47f129e 0x3ea424b889501e2 0x289e20f88b288ff))) (q (q (w 0x317213ac27516d5 0x102462ec3df06a2 0x14cc4408fae9f63 0x12546b28497092a) (w 0x151c20d8db8892b 0x5946af45438a86 0x321e2208c869103 0x10427d9c0e7131d)) (q (w 0x26e455c4117822e 0x20c618c8d0d1062 0x207422c8e810985 0x29b431a88290b56) (w 0x123c3c48f7d0e52 0x3a06672882b0ca6 0x20744a5874119b9 0x7c0f8881319ca)))))) (q (q (q (q (q (w 0xc3c5ca86cb145e 0x13744098a5b1d02 0x3df43948bdf102a 0x207c2478789105a) (w 0x339432886710f06 0x274c417882b0ca6 0x206458187e9104e 0xc143874741904a)) (q (w 0x165c10f881d19ba 0x1d044148bf91476 0x2f7c40a8e81061e 0x1e243388abd0456) (w 0x123c3288b4d0e52 0x339441586531efa 0x20bc3c1881f09ba 0x206458187e913a6))) (q (q (w 0x209c52d882d104a 0x14546a58bce860b 0x207422c8831102a 0x20bc3c1881f09ba) (w 0x206458187e913a6 0xc14409882d104a 0x1d060db8e5e860b 0xb9c587804113a5)) (q (w 0x142c28981df03c2 0x179c2c740418a1e 0x20c62a885e7874e 0x1fca517cb1d1ae1) (w 0x274a51dc13d1a1a 0x2c7628988010fea 0x2f3e45688a113a5 0x28ee6bc8a3b114d)))) (q (q (q (w 0x33963dd81b71009 0xfe13e803f0155 0x2e6a6bccf41034d 0x215a740cb4101fa) (w 0x2e7c55c4f418452 0x19ac34b89bb05a2 0x2046244f7d8d32 0x2ae454c8caa9893)) (q (w 0x223254cc22b1376 0x35947ad4e579cae 0x24da7adc81f105a 0x250c486893d0e1e) (w 0x8c2bb4fb591fa 0xb0e1618e0c8047 0x275a706c0f11b89 0x2c9c3d1898d0e52))) (q (q (w 0x275e273898d0e52 0x1ef428a8d251b05 0x275e67789d70ca6 0x26fc00f8ca10f79) (w 0xc640a3821f0452 0x275c3d5803315ba 0x3dc6ce49bf89ce 0x12ac2588b8093af)) (q (w 0xf741f285949b3b 0x82c101857887bb 0x10d61b784349f6f 0x22ba566cc351599) (w 0x225a7dcc8b10aae 0x8a44c44d1f9a3e 0x10dc42783749f77 0x170c60589e2886f))))) (q (q (q (q (w 0x2d2c6e788568b87 0x278e10e8e24909f 0x1322605c57f1831 0x326260cc45902a2) (w 0x326648d8919147a 0x24144968a8f11e9 0x331a47ac5690ac6 0x1c3c4144a8f9c0a)) (q (w 0x2ff26e7c827103e 0x25a439c4e25805a 0x31450b4739931a 0x11bc2304fbd8192) (w 0x2ce439484c9098e 0x17432b8e53131a 0x11be32a8e7a88c3 0x23ca119c0030465))) (q (q (w 0x2d0c2a648f38882 0x383c6dd4b438a9e 0x37f26ddc2291312 0x369c6dd826704d6) (w 0x27a622c89e89b77 0x1e82022c0ed0089 0x423d0c7b3137e 0x3a8c48b49bf8656)) (q (w 0xcc61be83309bfb 0x1bb22d3c5ab0b4d 0x2e644804ea393f2 0x41c03181a89733) (w 0x3f0613b8bfe9f7f 0x33bc4574fc38f56 0x2cec58d4fc58066 0x288c51287330986)))) (q (q (q (w 0x2cea7e3c4e30e0e 0xec458d8a671d46 0x1741be8fc70812 0x27e429f43b188b2) (w 0x19941d884a10dda 0x1934210807700e2 0x1eaa038c4e300ba 0x3f1432780711a36)) (q (w 0x22b444f88ab1072 0x2be057805f0066 0x9dc12f8f3103f9 0x2dd21d8c00503fb) (w 0xcc3e788a501e2 0x30a43a249f98c9a 0x2dd4399855d1446 0xdf4326853f059a))) (q (q (w 0x2bc45a42cd80ba 0x278c31040af8066 0xb1c7df81331447 0xd1c3678de1058a) (w 0x346e456849d17fe 0x2dd407b80710599 0x10844fc81d71a36 0x20ec32684bb0122)) (q (w 0x22ac41c84e30b22 0xdf40198883113e 0x193c02e8fc500be 0x7ec5718ce880e3) (w 0x9dc54f825f19c2 0xcc05780710f56 0x9e460340718c9e 0x188c03882351526))))))) (q (q (q (q (q (q (w 0x319c53840718c9e 0x10c4d1810a815f 0x8dc559815b1556 0x6c405782c504ee) (w 0x264c4e28acb0d9e 0x22b4454883b035e 0x188c25d807119de 0x18a038c64f0066)) (q (w 0x1c46678cd91bc2 0x33bc0d881af115a 0x12ec41d864f0066 0x2be174817e80e3) (w 0x1eaa0bfcef11509 0x98c13b830f19fe 0x3784727834b068e 0x2bc65188b302fe))) (q (q (w 0x22c4327805d0976 0x33bc038c03300e2 0x7443b7885482ff 0x86c52041d7839a) (w 0x86e19b834b15c6 0x5fc0cac6550329 0x69c0398dc6859b 0xb8c62849f98066)) (q (w 0x335a549c3470692 0x2b8c1a58a9f85d2 0x177420a8e089567 0x23644978ab304c6) (w 0x3ab43cc876b0b5a 0x2dd64a38943074a 0x2ea2628ca5b1e01 0x23fa0b3c2a502ce)))) (q (q (q (w 0x33865898ca39a82 0x33fe48e8b051d5a 0xc8468dc2b7068d 0x7c449c416782ce) (w 0x3a8e44d8ead195e 0x16da0b3c1671e59 0x59e14f8167153e 0xa9415b8c3d068d)) (q (w 0x3ab4328416782ce 0x2a7e13e86188b6f 0x27cc1a38b471dad 0x30f643f80790f7e) (w 0x20b40d7816b0959 0x14dc67044ad987a 0x34845e14c3d9d5a 0x243c6ee894699c3))) (q (q (w 0x20226eec4e509e2 0x27461e8ddd167e 0x3e1c5624c3d960a 0x377626e8be7064a) (w 0x2dba778c3251525 0x18ca14ec29d0636 0xb6416d8adb0c12 0x1dec360829d131e)) (q (w 0x116c02686590cc6 0x27f426284c708a6 0x21744c68b4d0e52 0xe94756892d11ae) (w 0x5c6ee8ef1128e 0x39c40488ff121e 0x4d40b7816b0dee 0x6bc4c981b1167e))))) (q (q (q (q (w 0xbbc44d8c3d123a 0xa7625687e502ce 0x2024191895b1681 0x3ab432889851642) (w 0x27444d80ed02ce 0x12b43f2829d105a 0x27344a3431b921e 0x24bc5828653123a)) (q (w 0xe244fb445391b2 0x28547c38171158a 0x5c646c892f064a 0x18d21c4cead1eb9) (w 0x16b45b089fd1972 0xc8449f8a59169a 0xe241848093061e 0x114c18d8171128e))) (q (q (w 0x59c75688d9125e 0x1efc44d80ed1286 0x22c04e88ed00f2 0x1f9443f829d105a) (w 0xa40554171895a 0x3052014c4110696 0x3ab44b3429d8646 0xe2420a8b6a8713)) (q (w 0x26dc2a84389923a 0x256e7568b128c13 0x328c4ad84f11ded 0x12b404e8171123a) (w 0x3b5c27d803e92b7 0x112460a854f1746 0x236414e880912b6 0x21fc30c831b02e2)))) (q (q (q (w 0x256e0b28ba4807f 0x247404e84f10711 0x28544a3895b1012 0x59c1848ed704fe) (w 0x29621c4c1710636 0xfc6a184391896 0x5c40b3830d0712 0x26142db403f8636)) (q (w 0x226c07681a70713 0x5bc41681b51d5a 0x256c40484ad0fca 0xfc09a81670636) (w 0x2c14799891c807f 0xfe0b8803f02cf 0x190a0b8c1af1059 0x12d4644431b9f0e))) (q (q (w 0x114c54f8cde895b 0x250c43f832d19ae 0x2c1448e83a502ce 0x29661718cd682cf) (w 0x37920b3c1671525 0x2584331824d0e86 0x6bc09a8b570522 0x7a403c806f105a)) (q (w 0x21746578fbb03de 0x8a444d892d11ae 0x2ab42db86710d7a 0x2582549cead0f32) (w 0x19a47a0815500ea 0x9a41328349061e 0x24b446b8a9304c6 0x17c43744ac59136)))))) (q (q (q (q (q (w 0xcbc5ba8cd70892 0xc3c7a081471012 0x16441a48ae30696 0x5c22f8cac50f7e) (w 0x24e20b8c13502a2 0x226c2f882631f76 0x16dc35e88b5121e 0xb5c42782d28be3)) (q (w 0x2b161a4834b061e 0x81453c8b03198d 0x264c0d88bab0dee 0x364446c892f0c32) (w 0x6459c420590fe 0xa4402983e105a6 0x265c16b8857109e 0x271c18c883f177e))) (q (q (w 0x235c42e894717ce 0x51c2f8889b125a 0x1b2c48788b51012 0x2d344fe86510ce2) (w 0x284c74589cd1d5a 0x81443f88d9125e 0x14e1ff8167007e 0xc3c16b884f1bfd)) (q (w 0x24b446b83490696 0x22d440481471136 0x3ab432886cb121e 0xfc0b38d9100a6) (w 0x21fc30c820510fe 0x19443658ac480a7 0x176c52d85a6840b 0x8844b082d30416)))) (q (q (q (w 0x1b2c42b8b4b109e 0x98c3cc876b0ca2 0x24b4756889b040a 0x319c08545a791ae) (w 0x250c66b85a7061e 0x16c102828304fa 0x6c4031817900b2 0x22404181af1326)) (q (w 0x3ab449688d7170e 0x51c2f8893f1136 0x38dc48788b51012 0x39c045818880c7) (w 0x81413e8f348217 0x42c44d892d11ae 0x22d403181711d5a 0x26dc6174063921e))) (q (q (w 0x23b4085c43b1ba2 0x21fc497805300c6 0x250a029c167007e 0x98c1418fbb08c2) (w 0x217400087111136 0x1f9449c818b11ae 0x6403f80fd01e6 0x19445a08f850d7a)) (q (w 0x54444d8ead013a 0x14c48e816710fe 0x243c01f88b5105a 0x18e43f882d1c72) (w 0x35040b8c4891011 0x2474215851d1bea 0x335c1968d208313 0x39c09a820504fa))))) (q (q (q (w 0x6243df81b1035e 0x26344d780311286 0x21fc756892d11ae 0x243c01f88b51136) (w 0x18c04e805302ce 0x85c1538cd680c7 0x180c1f28621185a 0xd1c1878d970c6a)) (q (w 0x350424f8bff05d6 0x259c4fe849d0942 0x3ab446b8b4d0f02 0x251c0c4c91d09c6) (w 0x14c0b3890f00c6 0x25a2031c8ff013a 0x1f946a08f9d080a 0x3ab44c6871d1136))) (w 0x230c91d11fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(15,11677450286),(17,59485062437019639940397353020015870024),(19,96768768417927),(20,936862533758943377),(23,8634058125025498710151),(24,2072817),(25,516155),(26,4442229027421021012352150330933270),(28,6789163014883785252999),(30,72846451646456524242100418),(31,12550783090),(32,9335065932722246852761),(34,86441553675610017862246425),(41,123709689282674),(43,71636529590043332133920904),(46,639039),(47,86),(48,13208386729564038815782),(49,119858445303886),(50,6936682921528617214091),(56,102262970736703),(73,8670996655768946098330),(77,139100369051793),(78,933921),(82,66498631664601462463430801),(83,537330057645439991822052106380),(86,4462667441652123926058495919726737),(87,12483764287),(88,11745353782),(94,9335151511563212128465),(95,72846340947973834647601346),(102,120960977551507),(105,123615100178952994481725446),(106,25577393810344079191474197003519500690074068238353),(107,5111677298569826727285816451121184),(109,8117274542246364078220),(114,1292596872448065586),(116,1012654900665982928595003195398),(117,1053945679448522926),(129,118477903405421912725274630),(132,10604445847),(133,125359426756753),(134,8707921672962785788108),(139,128107064975527),(140,777497073694557694128294322202),(141,623994626214494543937109852354),(143,1085451632970440844),(145,4722848400468722704410),(149,37887480772766443021092091777892057224),(171,1825580289944514897476308764278790),(179,11677999218),(184,139098489503772),(185,1103507268132634843),(187,68916815340722097963122844),(191,8389353535),(192,1080987066072694873),(194,1139511871398879262),(196,67704568827914735120474144),(197,11812413554),(198,86444025976190899132301334),(199,8892344072755134087344),(200,316947410474810426097557692478),(202,4612122917624391122976),(205,1026944423119003793),(207,8412728728488221728962),(211,10551816850933027127318),(233,19109924334234076596652248870003597359),(234,873792345753075846),(235,1630431714076123171),(236,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(242,13087703208),(251,1139539913509396685),(252,10847144907794660253702),(254,11745239174),(258,29245612303305374038459724693263040534),(262,11745443991),(264,1053944579198673034),(268,27808651527885493341773846),(269,132506788954287),(273,2170465435547780508135207559380998),(277,3416435),(279,10994520702001000833034),(280,10994736874783114616842),(281,12550791307),(285,102266259726495),(286,128654538793098),(287,128655344099466),(288,1053944579064422538),(294,1414190210337841178),(297,4161151015),(300,96768767647783),(314,132505111224489),(320,132505111175313),(332,11289668611578937106450),(333,11289920813158069854226),(334,132503701790865),(336,103916332540050),(337,12483723443),(338,12081062034),(352,96217938927755),(353,139102986379445),(358,563003285842821152),(359,13651694059682874056754),(360,11437499272096421175318),(366,108202698242195238399959087),(370,1099005866924220569),(374,34155991763778151360233489),(379,1414163272303001642),(380,1414163272303001626),(381,1414163272302936090),(382,1414162721943142426),(383,851283145924149423),(386,1013431425616298014),(389,102815746990234),(397,139102986403954),(403,139104395444254),(404,11812593703),(408,284757342270103324890753482774),(410,129207985979598),(411,16175112368),(412,1053962173464789126),(414,16926990787607296603275286),(415,708167595791243854139286085654),(422,120960977633482),(431,12027736546106740891654),(432,14794739153262386675778),(433,708163969013839053447290413078),(445,13208337187768711700553),(450,12027664488512367419398),(451,262473514573395310948597170186),(452,19261292658),(453,13423403142),(461,128656753410219),(462,8412701699742960730266),(466,138553565651058),(472,11745255569),(473,13893214406),(476,2028466291749516073564784185065478),(479,12175256455500821782538),(480,112443752373284640605765714),(481,76170739364449026380628113),(483,7707939638875323974224144726057020),(484,1139542662825083061),(488,15772278923),(489,1058470171944280203),(490,125356406628520),(491,8634062630277010899082),(492,1053962173263995018),(494,1630361895557537869),(499,15200626076826045120544),(506,1135039612953886896),(512,1247046469598402444111371639101618338767916586560023041253658323443784),(515,856757873700759480692629520406),(516,1504246261309063238),(536,8412670175645416308881),(538,8892389114798654726338),(539,71032804604064704868483266),(543,76473450434699700440080590),(544,123708548259985),(549,13893189771),(553,113808111452273),(559,12470404365078758055954),(560,8264825962541634674720),(561,12470512453668838203410),(562,119860996235410),(563,14228807826),(564,14631461010),(567,1053913238821748833),(572,8634062628074497917066),(573,12618090910408166268950),(575,12618257541945044385871),(580,16979828889),(583,27717009470),(585,1139542659670909103),(586,12618500774807896514642),(587,1540279456911474710),(588,1540279456911376406),(589,1540278906820018198),(594,123314123386405014953541657),(595,8892344074954157342896),(598,15100879001),(609,1558296054712647754),(610,1558296054712647706),(611,1558296054712582170),(612,1558295504352788506),(620,986403780672307293),(629,123314123386407213708361757),(631,2596457943597043984257401972064287),(633,114852565058373786857340957),(650,1974441),(652,927843787483856943),(653,1135030266232520860),(654,12987016787981636993041),(657,4612208489316584243260),(658,12618009843415447429145),(659,4169401060405654708286),(660,2596388617443280787467614304813078),(661,34760233285634986286137366),(662,12765628834750780792858),(663,12765709898993713274909),(664,856730678146176996341057290266),(665,12617969311018801094687),(666,31243321878943707634555287773012210295862385197087),(671,12987084341976316444752),(672,100952795824878851417890895),(673,67797767510161627584789409332214644768),(674,12987084341976316379168),(675,12987084341976047943712),(684,194620672491619),(685,194621209362531),(686,194621209395299),(687,125356406603951),(706,1062978719843827886),(707,108816532138533191453835302),(710,8670996659618042208395),(711,131957033337000),(713,63145347830456800377835441619514777626),(722,8707921670214073532571),(729,1085496717980852429),(731,28992077938),(734,103366643843242),(735,307042076882487431396084695084),(736,13429788193594314162220),(737,76473450479738995382894798),(740,1139543211641512124),(741,131957302051020),(742,138554371817693),(743,138554573168844),(754,8892389113699948421297),(755,128107131838632),(763,940873120095320660024565923891),(772,1026944424931360975),(773,1675407238955171892),(774,132503232036894),(776,138554908508340),(777,139104060408025),(780,113259362271279),(782,83566574952471),(783,1139534415548350649),(791,130304208887976),(795,22482518078),(796,16980345013),(803,1139544860908814445),(805,10671554699),(807,1425471),(808,28992077886),(812,14351864145614343323654),(813,13893189766),(814,14499438098204019736582),(815,14647012050793696149510),(816,14315123789751604543522),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,4722848401019082522671),(821,3449143),(822,76171182131347190670123167),(823,3514655),(824,3547451),(825,114363102445643),(828,9298145403734670573727),(829,131948912312401),(831,1080987069696835665),(832,3350805),(833,3186967),(834,37783175050993312379519038),(835,828754701017391134),(836,129207314800841),(837,3514649),(838,1026927379749396648),(839,1008919575893114911),(840,3416349),(841,3547421),(842,3383583),(845,30225248653401504820248600),(846,4722776342873476685846),(849,3318049),(850,14499591230488700059682),(851,1139543212648169648),(852,247614002861602096447494873094),(853,13097638680886774136866),(854,139104597409979),(856,3186987),(858,11585037196439035723823),(861,3481903),(862,3547439),(863,3186995),(865,1053944571010342955),(866,255034388509275425107414999082),(869,3547447),(871,125356406612143),(874,3350841),(875,130307833077937),(876,14698438810),(879,132505043869801),(880,13355966599),(883,711649014735487006),(884,132506252443793),(885,21269676413706892252499262635289862173),(886,103367400792108542938767439),(887,14647165200672710262850),(888,14942313105852063088706),(889,80273610948710),(890,15052993570294320398402),(894,1080944184179867760),(895,3187019),(898,3023183),(901,3481935),(902,3514703),(903,111829881547431942942285874),(906,4722762847470307696671),(908,3449175),(909,132506252288176),(910,3514711),(913,98967926202470),(914,2028466291749516060052333485178886),(915,307042983687451524422865059874),(916,3514715),(917,1008910232930467870),(918,2515266406971510306941989988876316),(920,702641815480746012),(923,4442347877523953975019148354519062),(924,554663028779782204066309079062),(925,309519165923789306371334471709),(926,1053922586415644778),(928,6641584557036958638097),(931,2941243),(932,3449191),(933,13245041498890371907606),(934,11678236735),(937,10551929453568162258970),(939,21436154476303134535663187721095340074),(940,307042983687456028022492430370),(941,12618090910408166268998),(944,1058466873409265803),(945,38689869460746876731506730),(946,94905289007684416478355482),(948,14564253847),(949,3481969),(950,26296350451642499535708185),(951,13355924648408021327914),(952,132506923262127),(953,1139543211977072834),(954,3449203),(955,35063091916325800731099158),(958,4612095886679368613917),(960,4612122917624927993888),(961,8412728729038447247554),(962,123708951339206),(963,2332704912893443004169322554933273),(965,8412728726838752960706),(966,8412728727938801418434),(967,15101296729),(968,38689574245281106435366974),(969,132506252337227),(970,129207784169611),(971,28186771518),(972,28455206974),(973,309520072839564486373655674928),(974,2596373760651725951946609912168479),(975,5608458770086332391440),(976,65892213201735360400973840),(978,100949254004974105169363023),(979,139103322202320),(984,1558330689396105290),(996,98967322034200),(997,12550865077),(1000,1695939),(1002,106390084321065885076414496),(1014,1139536065151500482),(1015,103366509625398),(1020,856725237389638826925274611738),(1031,264950301641537240492568870991),(1048,1049462422732415144),(1049,15385147569556775780426),(1051,12416393270),(1053,1294399),(1057,927821796849270862),(1058,14161445043),(1059,282280555275775397087943393298),(1061,981864992377716826),(1065,13577312604388663763017),(1067,576493741612023834),(1069,4746638506656493238599231621021722),(1071,193138595101796551330933850118),(1073,138550546071676),(1075,711654512695566364),(1077,716158662817660982),(1078,128656753508523),(1079,12987016787981905428497),(1080,1139544862251368636),(1082,1058448728716075162),(1083,8412728724089973784721),(1084,95662813659153),(1085,113253321924625),(1086,4722848421910810181674),(1088,8412728727937257791645),(1106,837753100084912186),(1118,9335079445720152088721),(1120,539779337260333621221463228444),(1134,13651644576718465384498),(1144,16980074672),(1145,68917073739274110926790801),(1146,24832065637),(1147,704545),(1152,516150),(1188,8264925050529462878257),(1189,10604445719),(1190,12322934001327489499206),(1191,1026942225639678146),(1192,8412566580757278351528),(1193,79171682689055),(1194,139103322112114),(1195,2941231),(1196,129206509478033),(1197,120409074057373),(1198,8264979067335235330075),(1199,981886980193509403),(1200,2028404386284037923462673126735878),(1201,36225641522074530447049402923450884118),(1202,15302262959),(1203,4722803382616404246560),(1204,4722803380417380991008),(1205,34155733482338971839356953),(1206,1080943082252017745),(1207,8855148803293056737310),(1208,1008893188151312417),(1209,3481959),(1210,38689869460746876463071270),(1211,11745411217),(1212,15839617219),(1213,13356379571894910541922),(1214,1026940026280878283),(1215,1135039061318180942),(1216,1008893187614048303),(1217,4612194984016132833342),(1218,3547423),(1219,129205167055014),(1220,11142297321521979711530),(1221,13893156945),(1222,28723642430),(1223,4722645736836559159318),(1224,13960339527),(1225,1302675),(1226,10671562887),(1227,114852675792881974466011165),(1228,123708951281809),(1229,11812593707),(1230,8412728728488691384474),(1231,1139543212648317130),(1232,132505983885488),(1233,123705326993544),(1234,113253321924639),(1235,132506252411087),(1236,1139513522008596634),(1237,80273610948694),(1238,851267201528725534),(1239,3514721),(1240,9335137994166656237762),(1241,114861530230040104836759632),(1242,851272699154243614),(1244,2842939),(1245,3416379),(1246,8634071641874446803144),(1247,1026924630164873363),(1248,1134987379708313724),(1249,1008886590141939808),(1250,837749804301860922),(1251,1135009373028253852),(1252,623994324019852036692283375754),(1253,9335079445721628926146),(1254,1139536065151492290),(1255,132505044336785),(1256,9335079445721024839833),(1257,9335079445721964413122),(1258,1139531116141191322),(1259,93694961032858202682998803),(1260,8412728727938734350530),(1261,8412728724089973891266),(1262,95667175940150),(1263,878304192523108507),(1264,1053962723153666195),(1265,128102769434758),(1266,1053958323832209555),(1267,14765744323),(1268,2616715592586410537187815752917014),(1269,125356406595752),(1270,16980418780),(1271,3383639),(1272,26296202859679909463449626),(1273,12416393330),(1274,80273610948662),(1275,9335079443522806939842),(1276,7890565457472423925014783756255249),(1277,123615100291544634567647238),(1278,3416445),(1279,129758144315435),(1280,96768768680071),(1281,12550660235),(1282,1013394037120024630),(1283,71032730812578761746538634),(1284,12080971862),(1285,14315123807345938333762),(1286,87421711753363),(1287,16980418748),(1288,102815008759955),(1290,139100771729562),(1291,1058466323049865370),(1292,842260551895662682),(1293,132503769120943),(1294,2580791),(1295,18136064257745605194104854),(1296,8412701696994047139994),(1297,9002983986654507769990),(1298,3416411),(1299,8855274878243026100282),(1300,123157383282784),(1301,1135039057694302232),(1302,121508719665298),(1303,927840490560405648),(1304,4612194984014522073136),(1305,995414277253963912),(1306,7600716163088030679087),(1307,981847947531182163),(1308,8633787858466026315806),(1309,8043618172539943247899),(1310,1053965465825337440),(1311,8265123215508995563547),(1312,1026919682899566760),(1313,837756402579324955),(1314,1085489020795371696),(1315,1135030266030686301),(1316,557138306461838824963996549264),(1317,3383659),(1318,282270278373146871828672757766),(1319,287236849089221411937397956634),(1320,1507389),(1321,132502963200105),(1322,119852807610407),(1323,120410483581133),(1324,12416516210),(1325,227),(1326,1135011022429954204),(1327,14698373279),(1328,986375739367538802),(1329,102816753819802),(1330,1053944579131490442),(1331,123314123386405015691821122),(1332,120960977551443),(1333,316947410622438421332469669935),(1334,14020088508102268911676),(1335,1630414672786972770),(1336,10201784459),(1337,14698143901),(1338,316944992623171196288982704190),(1339,9298244482926741102748),(1341,11437733460926311882774),(1342,37783101309053563100954672),(1343,8892357580805304344770),(1344,1135028616763613340),(1345,10671570967),(1346,102266662355007),(1347,13208332681418425950255),(1348,129207784136843),(1349,129207784259693),(1350,129207314800838),(1351,8412728722440572125341),(1352,67707889381477186628796509),(1353,38689832567234538311639057),(1354,139100771729578),(1355,7969822199492084179094),(1356,8458391268877788209022059355234330),(1357,18136064262251954405949466),(1358,1139543212648267957),(1359,927838841359712303),(1360,13651108582383788974135),(1361,12765583798203610259485),(1362,76472970792326687528386754),(1363,139102986346675),(1364,990912328639144083),(1365,1135030815786868892),(1366,3481963),(1367,122407096840658888262115334),(1368,139104060407989),(1369,1441906),(1370,1053944579131490459),(1371,990912328639144093),(1372,11585073225236054728730),(1373,896306371543924372040243961903),(1374,3416427),(1375,68917036841262570926211165),(1376,13577366650333239574576),(1377,11208482951),(1379,16175079631),(1380,1026942225639629000),(1381,96768768565387),(1382,72846451628441024945823924),(1383,1026944424662892738),(1384,1026942225639661762),(1385,8782746394501797724944706228764694),(1386,9298239956233677824047),(1387,117570471175457090184601610),(1388,1080977169931173935),(1389,1000293334364073784938147889181),(1390,37782879876059936313393181),(1391,1085491219147604166),(1392,72846193360510446021918877),(1393,1482928),(1394,4612208498113751007292),(1395,14698143883),(1396,15101264077),(1397,10671579283),(1398,8892267491218355896350),(1399,14698143891),(1400,15101296841),(1401,76473450479740094625972418),(1402,1008908031960940577),(1403,16174719121),(1404,123709555286161),(1405,153521189446297461233054695446),(1406,113260302041135),(1407,1080980472493310064),(1408,8633792385158283837546),(1409,8412728729037172129949),(1410,8657977441),(1411,95667175735327),(1412,11745443985),(1413,120410617782426),(1414,86441406115155032525709329),(1415,8412728726838417309849),(1416,123709823754385),(1417,4722803382616941117472),(1418,4722780864068645797914),(1419,1302555),(1420,4612122917624525439038),(1421,2028466290842674116885172300431366),(1422,1139534415615557660),(1423,986391685037965471),(1425,132506990739625),(1426,13356005721448725102666),(1427,104576695564619044209549341),(1428,132506252435585),(1429,134702725243050),(1430,10551803340134145040406),(1431,711654513233231905),(1432,986403780672577695),(1433,12765709902292852490266),(1434,13356379571894910541866),(1435,1062978719843836079),(1436,262466865186225991416331452422),(1437,12987070831177098764368),(1438,12987016787981905813536),(1439,12550660253),(1440,4722645723640808816662),(1441,8412728728487886078105),(1442,13577312604388730871887),(1443,12349415569),(1444,16980050077),(1445,576493741612089370),(1446,27918336062),(1447,4612122915973915475997),(1448,129207784661197),(1449,886441239347285044675279118434),(1450,12550865053),(1451,576493191252230170),(1452,102816485294234),(1453,1441849),(1454,466993),(1455,12080971830),(1457,113813010128967),(1458,247610677356250354299502420008),(1459,120409073991837),(1460,139103456174248),(1462,16174940329),(1464,12617908281),(1465,4722645736286467702806),(1467,130307229155533),(1468,132507057660088),(1469,129206576603275),(1470,13892198475),(1471,129758144053323),(1472,71032804631083553853604034),(1473,94904624852840169098043423),(1474,129207717552333),(1475,1302551),(1476,856720400505552597449374777372),(1477,34758831188952051053969430),(1478,47153494062834282639663137),(1479,132506923425997),(1480,891425031278863905493223014470),(1481,15839617194),(1482,1540249),(1483,11437373169657520209951),(1484,12483674175),(1485,113259361779743),(1486,132502896590993),(1487,11811659833),(1488,130306826453197),(1490,102816283861146),(1491,103365435662481),(1492,98416962257043),(1493,10671595659),(1494,100949475365906288218857546),(1495,1058449279075868826),(1496,8412728717491897082001),(1497,120407194804371),(1498,12507189738243388162054),(1499,98967724818478),(1500,11745443974),(1501,10670530583),(1502,927820695726858321),(1503,38689020838445948128845853),(1504,107214464753839),(1505,125356943507627),(1506,12175256455500821782571),(1507,990912328639324365),(1508,132506252443855),(1509,1441853),(1510,27717009467),(1511,9335065932722649645114),(1512,702645114417979425),(1513,4722888963654916128830),(1514,1080965627274182800),(1515,120407193993244),(1516,131954013225104),(1517,32039412254177977467813894),(1518,11745148971),(1519,7708172398800220013494626989596701),(1520,911200341589544677946864574544),(1521,9298240006267967471818),(1522,102816082509963),(1524,8117486230120816607376),(1525,277331515939597768003812868140),(1526,109413152407687),(1527,269902967976462551764787347462),(1528,1080965077316993168),(1529,132502896558225),(1530,2068998919981883390543564107759622),(1531,9335151511563212128460),(1532,8855491084563197567006),(1533,1026944424797216962),(1534,1053962173465280650),(1535,1441945),(1536,76171182131347190535807180),(1537,128657693171867),(1538,9335115465721481019580),(1539,138554573152426),(1540,9298240005718076661856),(1541,1612416773058781282),(1542,2596433184796258276661797782233110),(1543,139104060407965),(1544,139102986149997),(1545,1612416766616059942),(1546,16174776465),(1547,8670987648019868237962),(1548,104576326557677776622018591),(1549,1139543212648112304),(1550,132506722107537),(1551,16443482301),(1552,14351864145614947368966),(1553,134154915610729),(1554,499769),(1555,1504253408134668358),(1556,8296332496021207130562548075782162),(1557,103916399558710),(1559,123709823770769),(1560,87421711753270),(1561,222108463186019),(1562,1085496717980950733),(1563,16174743697),(1564,1630361895557636173),(1565,139100771664026),(1567,102815746965650),(1568,13624402059),(1569,9298240006267967594703),(1570,8412728728487684751513),(1571,139100771745960),(1572,2028466291749516073565333940879391),(1573,129207314809039),(1574,11812544665),(1575,8633923006042299809963),(1576,1135039063264813231),(1577,8043483027159472398353),(1578,76473192180282118280691916),(1579,1433769),(1580,11342651537),(1581,9298240006267967611082),(1582,454634856505789181738788928763192979030086),(1583,13355924648406880313355),(1584,121510531637384),(1585,8265123242997524987979),(1586,1026940025743884441),(1588,12147990681),(1589,120960977592525),(1590,127557845844085),(1591,129205167054982),(1592,16443179189),(1593,9298244509318241714379),(1594,1544785255830536266),(1595,12349513885),(1596,53332287078425),(1597,8670987639222433071242),(1598,103915124400182),(1599,109411608748178),(1600,103366643761299),(1601,66498447057536491931697290),(1602,94905289007702009469853725),(1603,68917073739269712880279697),(1604,123709555024025),(1605,132506990543023),(1606,11745443879),(1607,1008893188419747873),(1608,76472970792326687394119834),(1609,11437499272096421175334),(1610,16443138194),(1611,13577871061738244931632),(1612,896344759624742161511382515786),(1613,8412701705241055789210),(1614,27586958531725566733702461551460960173513735553030),(1615,102266393976895),(1616,16174669994),(1617,123155503792217),(1618,8634085135073625366571),(1619,2089335797133173826439968242941962),(1620,8855274904080005603375),(1621,111829918476942290041921591),(1622,4722888963653842223154),(1623,4722645732437975711782),(1624,1053944579198673031),(1625,1008919575893114927),(1626,1080926589241925649),(1627,120410684514451),(1629,123151745146919),(1630,11585118260682304167978),(1631,8412728726288862822557),(1632,1008919576832639023),(1633,8634067138824709456076),(1634,7600896314770914394139),(1636,8043618173089700003978),(1637,8855274911783164182555),(1638,12987070831177165439005),(1639,96768768532615),(1640,1135039063265132714),(1641,163425616307353245215308726278),(1642,97318524043280),(1643,12080971890),(1644,1026919682966675591),(1645,98967322083358),(1646,38689869393186286123597850),(1647,1441961),(1648,15302361259),(1649,119859250413631),(1650,8633778867209890963487),(1651,13356040359),(1652,102266662355002),(1653,12416573609),(1654,102816753819818),(1655,1531967),(1656,1080977166776803345),(1657,1135026963334570077),(1658,8264857502583775559738),(1659,123709017530457),(1660,6862873421734660751393),(1661,132506252288153),(1662,8264979100320718872634),(1663,1008889887065866272),(1664,224308023312483),(1665,12322906976431257542726),(1666,8892123369431062618246),(1667,10537279590),(1668,15302336647),(1669,8855148803289835233310),(1670,711654509138894875),(1671,79170139242543),(1672,113259361779759),(1673,1058470170803527855),(1674,1058448728514551943),(1675,1053921484756082735),(1676,107212048482320),(1677,12617949363),(1678,132506520920271),(1679,128650578780214),(1680,1540277),(1681,125908041678926),(1682,1532085),(1683,1139542662825058485),(1684,13355929156955920621615),(1685,9298167939323516395550),(1686,120410617364555),(1687,8892141388778314014750),(1688,4612122911575868964893),(1689,123708951314577),(1690,284752505349182113926925770781),(1691,1080981022584717456),(1692,8080547694432385982598),(1693,9298212975317508284491),(1694,927825092632322126),(1695,1053965468308422745),(1698,11437373169657520111647),(1699,1085466478122352670),(1700,1085491219281461295),(1701,12416434206),(1702,1053955572166901807),(1703,1085495068646301872),(1704,1135039612953428137),(1705,15704989802),(1706,12550643865),(1707,132503232192566),(1708,1080977166776803382),(1709,13624377485),(1710,98967925956662),(1711,8412728727937257545882),(1712,95668115996726),(1713,564568667813847574484555776168),(1714,927828390495969310),(1715,716156463526002742),(1716,1085491219953033423),(1717,8855279415932480438384),(1718,128654941421674),(1719,125356406562984),(1720,113261778632782),(1721,113254932537383),(1722,10671554694),(1723,12483674158),(1724,227808473316451472254693490710),(1725,837748700830187567),(1726,708167595791297905581151739926),(1727,10200801303),(1728,11745435801),(1729,98967321968656),(1730,12080971878),(1731,1053929183887835183),(1732,1630433370859986986),(1733,981871589849776175),(1734,13651108582381641228307),(1735,86869069389841),(1737,132506722099345),(1738,986401578762747932),(1740,10551803352778528759833),(1741,129205167055017),(1742,8670996659068152176834),(1743,777516413555760094553181634604),(1744,1819518574713471015),(1745,10671562899),(1746,1053900590612340775),(1747,109412398870107956040917039),(1748,12617900177),(1749,1053962719999500394),(1750,37783101309046415067316241),(1751,4722762847470307754006),(1752,12987070831177367224352),(1753,122408351372412926619615298),(1754,11585348008035310067762),(1755,13208805619304965660710),(1756,123315045737123898500644930),(1757,2219279537822230558385116416974771931246406522015295201298),(1758,103367400792108542871592982),(1759,1666447868389384290),(1760,1914089222441812010),(1761,106390084321065885076029457),(1762,38689426653311919024750614),(1763,117570471193471488694116358),(1764,1085496717913841871),(1765,109412398870107956041179215),(1766,4612194984015730008106),(1767,916146359275120907338318757918),(1768,123709555335313),(1769,12765664862997775466522),(1770,8412728714190879137937),(1771,981886984019738776),(1772,1053962173465092266),(1773,103371201069098900751310918),(1775,123709756661965),(1776,1482909),(1777,12765583798204147130397),(1779,1135011022429880476),(1780,1085492869623152834),(1781,8412728728487013326993),(1782,8855364983771751915550),(1783,4722884429816101527578),(1784,960671695881713977011655163933),(1785,1139531664621772981),(1786,38689205305889983759122461),(1787,93693780387187691532574747),(1788,117570471139428293165596678),(1789,174245343079359018887799839951105105870879),(1790,1008889886260535383),(1791,11437697432129292918822),(1792,8892357587951794331842),(1793,1026944424058912962),(1794,8412728729037641891997),(1795,8264988117969696653345),(1796,1026944424058831005),(1797,1026944424864137361),(1798,316943783143931240650757300249),(1799,14942159963120948469778),(1800,1139536065151385745),(1801,8892357587952935125149),(1802,1134993977180651567),(1803,128105185148982),(1804,22951780374),(1805,927843789497827386),(1806,1053955569616281631),(1807,108202661326189092844003375),(1808,1080950781652107311),(1809,702640709861367836),(1810,8634058125024424968327),(1811,16175112367),(1812,7600869298667151614023),(1813,104576695600647841765384221),(1814,138554573062273),(1815,132505044066449),(1816,113260301303855),(1817,79167991635984),(1818,79172488257583),(1819,86869069652015),(1821,927827294809350172),(1822,38689205305893832251138073),(1823,6862837339606898417691),(1824,4169401058206027333664),(1825,1080977170870698031),(1826,76170370064718250629636177),(1827,1135039059573670017),(1828,86445059002895919177580576),(1829,927843788423381039),(1830,4178636939805184104210838994542614),(1831,8043618171438351753274),(1832,119852807479319),(1833,38689205305888334693007386),(1834,76165905713947886423031840),(1835,981886976972283931),(1836,13208332681419566997542),(1837,896344759624742151614636867626),(1838,9297807602422039306287),(1839,98967322066972),(1840,711647911263723550),(1841,959367886237016214),(1842,131953476305008),(1843,111829881506892948957519927),(1844,9298212975316300472413),(1845,122407096840672632358789126),(1846,986403777450582091),(1847,2332724718724998253256490438705158),(1848,2616715597422667195450545198678042),(1849,981868287690530839),(1850,6862891410292029530143),(1851,108203104088588605979025455),(1852,11437733490063571353655),(1853,128651182866538),(1854,10551974491763392094230),(1855,1139544862251368629),(1856,510074822237841130032963248154),(1857,6862837367096501084191),(1858,846816880928945627130434871318),(1859,8855491099955487432747),(1860,16980025497),(1862,1134993977180651599),(1863,7600770206280807202849),(1864,8855148809893817745441),(1865,119858848399450),(1866,6641584554842230366239),(1867,8264852999535111446559),(1868,1080977167783485511),(1869,8043492068451037167649),(1870,7140032168157253376597763792961568),(1871,1384593),(1872,711652313672720417),(1873,576523427687817258),(1874,9298240005716868702286),(1875,7600761203479598972961),(1876,76170370100764090078830625),(1877,12617949360),(1878,933951),(1879,113256543150111),(1880,9335137998015013798062),(1881,8670987641972285980846),(1882,2028471242300489109506482273075206),(1883,138554640253097),(1884,9298140900131283918875),(1885,1013426474927636534),(1886,936857584748593199),(1887,927820695726727249),(1888,9298212957725321977899),(1889,8265123232005697019962),(1890,1053934682318774378),(1891,1085496165405638672),(1892,1878086262939410514),(1893,71032730817082911062605962),(1894,76473450479740094089068732),(1895,102816686710960),(1896,1414234198319259698),(1897,113259362172975),(1898,8855446057364291846193),(1900,1008910231655391328),(1901,10551803339584254976022),(1902,8412728721890614984857),(1903,8412728727937257513105),(1904,8855274888140710928435),(1905,8892357587952868016281),(1906,12987016787981636984849),(1907,981870487519322139),(1908,113259362172959),(1909,8043708259925788049435),(1910,86869069651985),(1911,837748700830187551),(1913,1053944579131260967),(1914,981871590654828571),(1916,139103926231197),(1917,95665162280977),(1918,103366442426513),(1919,76171182131329593450250374),(1920,9298240006267967332527),(1921,932341339932147846),(1922,842260551895662620),(1923,1135030265225158734),(1924,1139531116342124698),(1925,103370832354893808502767703),(1926,203417369329699),(1927,114362497777742),(1928,8892357580805170053314),(1929,9335151508263737630897),(1930,856725236946700783730016108570),(1931,8117553796213210980506),(1932,109412029908202684592807978),(1933,132505043869767),(1934,71032804604059206840533146),(1935,113262785183791),(1936,15906595021),(1937,16175112400),(1938,7342856270845887489854323978526750),(1939,11437814574651831443511),(1940,131948911910951),(1941,8634058130525808877772),(1943,7674764354758795935880),(1945,132506251698290),(1947,96768432259118),(1948,792726998207676433),(1949,986375739367538742),(1950,9298244509318241714383),(1951,95662813724703),(1952,4722848401019082498074),(1953,986395533261389980),(1954,125356742148271),(1955,72846082662028854664036529),(1956,138554572742785),(1957,106390194929469433955590176),(1958,516143),(1959,128105521250418),(1960,765668565663014951),(1961,15827788350986566361114),(1962,93695994050526330417889302),(1963,1098997070361600184),(1964,12765664863547799822362),(1965,103371201285295322297516054),(1967,8707921672962785812686),(1968,4722875446807511941168),(1969,1026944424796725402),(1970,1932092074401251350),(1971,199018785882147),(1972,102816082534545),(1973,1085497266461343889),(1974,120407194804278),(1975,936845489785151623),(1976,1026924080610386073),(1977,120407193993240),(1978,8855419042361449373723),(1979,14351904695604249509894),(1980,16980074649),(1981,4722884429266077171738),(1982,86746921329209985479163926),(1983,199027308986435),(1984,846853145309220564801958363154),(1985,10603716663),(1987,16443211890),(1988,5132043909859803348068068046110894),(1989,125356943499435),(1990,37783101309056311812931632),(1991,102816686694559),(1992,1008893188150968353),(1993,1085490669324083278),(1994,1135030262003933214),(1995,1135039057962737692),(1996,12349464721),(1997,96217670443142),(1998,12618009843414642122777),(1999,927843789497942160),(2000,554653357373225287032911642656),(2001,702611573272993819),(2002,623989487689222133035544346654),(2003,626470506330030860124707995828),(2004,12618036865563303231567),(2005,1008905832937685025),(2006,1058470170803470504),(2007,86868264411159),(2008,55497419007054343473973257905663180870),(2009,5571493205101207019570),(2010,13651671607113128214578),(2011,1612345298024603689),(2012,1053944575104409658),(2013,91277847448039477437923375),(2014,1058466322848080019),(2016,11745304721),(2017,837765748226474000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3afc4a189f3186d 0x5c22d3c3ff083e 0x251c23085a71bea 0x18c47f809d0312) (w 0x243c0b38053123a 0x335a029c03f116a 0xd1c1a5832d153e 0x29cc404406393e6)) (q (w 0x21fc031894709e2 0x259c4b48ca300a6 0x2c1404e853707fe 0xa0466b40639d5a) (w 0x3afc4a1828315c6 0xffc0318415083e 0x3b8a031c87f1c6e 0x1e0a0b3ccfb0f06))) (q (q (w 0x5c66f484fb1c02 0x1e0c5678af90c31 0x62649788d909f6 0x24bc0c48e0b1c69) (w 0x18c48e83ff11b2 0x3b2a031c87f00a6 0xa0652d81898b1a 0x18c476803f125e)) (q (w 0x114c549446180a6 0x163649f88b504da 0x2c1445a82291d45 0xbda2d3c93f123a) (w 0x258440482fd02fa 0x99403a806f14e6 0x2d344dd85a704d2 0x235c48e8cff160a)))) (q (q (q (w 0x44444d8ead125a 0x1be45a893f0452 0x29141d282631525 0x10e42a887730a9e) (w 0x23642c6894300de 0x118449f809d116a 0xfc43f8efb105a 0x1be03188ed00a6)) (q (w 0x251c7c38e7f19ad 0x8143b2830f04fa 0x4d440489bb05f6 0x6bc5398b4d01ce) (w 0x24b446b84530362 0x24fc114889b1d5a 0xcbc18d42059286 0x32f46dd42698a12))) (q (q (w 0x5244048269128e 0x1aec55689bb0276 0x114c3cc8b4d1682 0x250c102882d01da) (w 0x3ab449688d710ba 0x24fc114809d1136 0x1e645568b3484d3 0xe9427e8c2e8637)) (q (w 0x3d3a229cb05123a 0x30546c98c370656 0x4d4404809304d2 0x236449781a71b32) (w 0x9a604e889b1d5a 0x81421e82830051 0xfc45a887f08c2 0x44403188ed00a6))))) (q (q (q (q (w 0x9a2014c06f0f7e 0xa441680ed0712 0x21fc03787bf08a6 0x14c01f88b51136) (w 0x62a014c06311da 0x1af449c898904c6 0xa0449f85b70452 0x226c43f892f08a6)) (q (w 0x18c476803f116a 0xfe01487e500a6 0x363c4ca8bb314c1 0xa43f2805310fe) (w 0x153a014c03f0f7e 0x2dc264403f894e 0x2634394814b1682 0x18e1d78b3280a7))) (q (q (w 0x1be11b80031771 0xd247c3827910e1 0x62e01483a5064a 0x81658283a51239) (w 0x215a134c41f1a61 0x2962140c623040a 0xc3c1a4834704e6 0x3b32140c0290502)) (q (w 0x3d420343899836 0x9e465a440788b6 0x328a229c02919aa 0x3a4252445b8a6e) (w 0x199c2c1893881d3 0x226c45a8d9f0512 0x177431685b918a2 0xa4127892d10ba)))) (q (q (q (w 0x2d344dd848f0ece 0x251c2c885d11d5a 0x25a45ff845a88c3 0x116e04e8b051d5a) (w 0x251c2308ac1127d 0x282c37a8ab10d62 0x17741f383990b56 0x9cc4a18cd70bbe)) (q (w 0xa449688d704f2 0x11cc26e848f0ece 0x2c14756896912ce 0x27622d8263013a) (w 0x116e20a841f1e1d 0x17b412e8ae30c5d 0x1186014827584ea 0x116c12f8e9f19cd))) (q (q (w 0xa43df84611286 0x116e04e8453082a 0x116c21582751285 0x27422984150052) (w 0x17bc08b825e813b 0x9d61c486a6822f 0x1c940aa804b0501 0x36bc24b837f06f2)) (q (w 0x243c496885d01e2 0x3ab43cb8719128e 0x29145704281840a 0x251c1968c0486ff) (w 0x9cc4a18cd71462 0x236413186d704f2 0x105449f80291d5a 0x114e70688ec8713)))))) (q (q (q (q (q (w 0x63a1c4c3891565 0x9e404e891d11b2 0x17320c7c3890052 0x17b40c7854b13a6) (w 0xa446c892f04f2 0x63e1c4809d123a 0x116e04e85511239 0x103c5de44618712)) (q (w 0x29b41878da91366 0x81424787670f12 0x13744e98ac9128e 0xa475688d9125e) (w 0xe2449f809d123a 0x153c230818f1286 0x63e04e891d0712 0x116a102c2790e35))) (q (q (w 0x63c1b48389959e 0x24bc46c809d123a 0xd3426e89b288b7 0x29d4204890f075e) (w 0x10cc47688ff06fa 0x8144a1845b082a 0x27448e8029128e 0x63c1b5893f1272)) (q (w 0x1c3424787890ece 0x23fa102cead131a 0x116e49c890f0f4a 0xdac1b4893f18aa) (w 0x814756898d0e1a 0x63c21988ed082a 0x114a102c09d123a 0x12741cf88ff0822)))) (q (q (q (w 0x1f9449c8ead0aa2 0x27448e83691dba 0x63c102892f11b2 0x24744aa83a4840b) (w 0x51c45a439f813a 0x1c1c512818b0a5a 0x13f4404890f08b6 0x23b457884dd0a26)) (q (w 0xe941cf84150866 0x247449f818f040a 0x18f4670418b813a 0x2bc427e8c17021a) (w 0x296c49783a500de 0x247421983690052 0x4d458a418f813a 0x1dc20481af0772))) (q (q (w 0x23fc4c6837d0e1a 0x3ab4496885d121e 0x19b2102c38d1272 0x105452d820509fa) (w 0x1efc21988ed0886 0x2bc426e818f088a 0x23b4776809d123a 0x247422287bf0866)) (q (w 0xda41c4818b013a 0x27448e88d9125e 0x9cc31c8cd6831f 0x236449789d31566) (w 0x81604e891d0052 0x2e143f2828111d9 0x2b3c25a8d9d07b6 0xb1c47f8621093a))))) (q (q (q (q (w 0x335c45a82e3068e 0x9e41398c510b1e 0x62c01488d9125e 0x2acc04e891d031e) (w 0xa644d818f040a 0x180204ec6290bf9 0x1964377828f08ae 0x17043ac875d0ebe)) (q (w 0x7412582090baa 0x1846578393009a 0x2d34115879912e6 0x62e2ab887d07c2) (w 0xf020c7c6371a05 0x155c6e542058efe 0x92e650801e8413 0x966649825905ed))) (q (q (w 0xa0629d848b0989 0x14ec26180891635 0x282a147c4a1093e 0xa021c4c4df09c2) (w 0x3ea4147849b0166 0x8a46fd428186fa 0xa241488dba851f 0xa3c35e8aad0526)) (q (w 0x1f8a1cfc6510f32 0x19543f386570062 0x9cc2498c46874b 0xee6192834904f2) (w 0x110e1ae83591a25 0x114e44c8657111d 0x16f21d2c3a50fb1 0x346c1928a0f1786)))) (q (q (q (w 0x33841834457864a 0x115e1928a0f08ae 0x116e48686571205 0x2262230ccb310e5) (w 0x252a249c7e301e2 0x131607384a78362 0x13867118e3f1681 0xc474386571949)) (q (w 0x195c237454b9aee 0xd2c7a3834688df 0x11bc48c84b505d6 0x11bc48c84b50a9a) (w 0x287c078805e8b1b 0x384c40281470632 0x1f8449a81f11bd2 0xa4c0b8858d1216))) (q (q (w 0x234444b8f331cf6 0x24f42378919124e 0x26c427e843e8b1b 0x1634458443f8ee6) (w 0x35b46a987ca8b4f 0x169e49e85a70a2a 0xcb46b6827d1a2d 0x2734474834b068e)) (q (w 0x194c4a088d1124e 0x169c6a9846f1232 0x22a432a8ec08b4f 0x169c114824f0a96) (w 0x142c43b8d7a8a97 0x35ea285c8ad1142 0x1fb4451850b1c16 0x8a445088ad139a))))))) (q (q (q (q (q (q (w 0x2b4a285c4570b4e 0x11ec38f87171d92 0x7c45948e9308b2 0x355c3e48d8501e2) (w 0x13743268f330a2a 0x26f44bf45b784c6 0x137402f8459101e 0x24342d389370052)) (q (w 0x1f44bf45b98ca6 0x19ec3c185b88b83 0x152429b865311aa 0x25fa2dcc50b0962) (w 0x16e44a28e5d081e 0x391c0f0827d1592 0x17c24e834b0b6e 0x142c25884b50a92))) (q (q (w 0x3a4a2dbcd250c36 0x387c23d8d711ad2 0x1b1c36489730e3a 0x36140f8855705a6) (w 0x3ccc3e48b5f01e2 0x16e625a849d0c9a 0x1e2c57f865311b5 0x12c44bf854f085a)) (q (w 0x175656a85cd8956 0xb5c17485b91c8d 0x142c02f8d250b4e 0x78413e85d48b73) (w 0x2f246b845d59c8e 0x145461b8d8300fa 0x142c2db8d250baa 0x387a2dbc5b90696)))) (q (q (q (w 0x155c0f880f10e96 0xbac5af8d850f92 0x16e632682d705c6 0xd2c60f88310c41) (w 0x1f46c145d5868e 0x16e41a38c370642 0x34946b845f19e66 0x142c2d38eb70be2)) (q (w 0x17c602f85b7134e 0x175460f82170c41 0x18667a4834b068e 0x186e3e086530f79) (w 0x18a644e86531131 0x17c4316c6190a99 0x269a2dbc50b0b6e 0x387c23d88a3093a))) (q (q (w 0x1b1c36489730e3a 0x88c03a87aa8be3 0xb6416d8295186e 0x17c416982d505ae) (w 0x227c455864d01e2 0x14622f8c1f10452 0xbac25a8c37134e 0x5c445385f10f9e)) (q (w 0x22bc79988a1115a 0x3ccc7dc805f0452 0x1b0c76086531166 0x169c114850b0b6e) (w 0x28a432a88628a17 0xc428a8d250b4f 0xc941e485bc8b6f 0x142c2a585b71c5a))))) (q (q (q (q (w 0x194c46a450b843e 0x194c415454b91b6 0x155c2c345f1905e 0x245c32a893a8c6f) (w 0x1f0432a87b48c73 0x19b619085a68ccf 0x246233dca8305a9 0x255c73b446f88de)) (q (w 0x195444e46a79312 0x124402f46d7911e 0x8ac2ab86010afa 0x19ac16a87490d6e) (w 0x7c432689890d72 0x1bd63268afa8923 0xadc6ab86c51b09 0xa1c285864d05ae))) (q (q (w 0xade1a3827f04c6 0xd1a362c6530fcd 0xade15b86f79e92 0xa8a383c07d0b99) (w 0xadc22b871b9a42 0x155c01442b78692 0x1d6619282a28e97 0x3d241a5475d8572)) (q (w 0x24da3b2c75d0ebf 0xada3b9c93b0ca6 0x1d7415b47658eca 0x1e9615c82a28ebb) (w 0x186c03c8f8f0be1 0x1d74723827d0f4a 0xadc15c87650682 0x7c409e833c8683)))) (q (q (q (w 0x3a4c4a582d7036a 0x1f2472f8cdb1b0a 0xd2c59481ad1856 0xc04063851517fe) (w 0xae415182a50646 0x3612151c341056e 0x355c6b68f330922 0x142c151826304fe)) (q (w 0xd0415b82b9050e 0xc0627e84d48547 0x3c1c3338e2f0b4d 0xc47ca808b00f2) (w 0xcf615182b70572 0xd064548655116d 0xae615c87591c59 0xbdc50e864d0cf5))) (q (q (w 0xa1c15083410196 0x19b2065c6d7061e 0x18e40f880cb1d6e 0xae419e80310dae) (w 0x32e28582b70546 0x19ac4c48b5d1925 0xbdc36e86db0d76 0xa4150c1f10526)) (q (w 0xd0418786d70a16 0x348431c8eb70cda 0xa8c75b85a68547 0xade03c86668547) (w 0xae640586550ff9 0x37a215bc283056d 0x361219ec337148a 0x1b6e190867b8a2a)))))) (q (q (q (q (q (w 0x17a19ec33d134d 0xcf41a58d710b72 0xa8c0f28d6d1e66 0x239a19ec51515c6) (w 0x200c56e877d0f26 0x24d445783470656 0x9fc6c282e31276 0x16e6151850b067a)) (q (w 0xb8c0b88a550f96 0x9fc6c288cd1246 0x22223acc33d0546 0x1fc456e877d0f26) (w 0xd1c190832b1106 0x22740b882e314aa 0x224c44388971aae 0x142c19e875903e2))) (q (q (w 0x2b7c44447598546 0x22341d783b706ee 0x347c0b8859b0afa 0x224c4438897112a) (w 0x1f2c458475d9e66 0x16366b68d530b1a 0x34946b8876f1d25 0x2fc6f447659652)) (q (w 0xa8431088a10962 0x3ccc1a3830f058e 0x1d5a05fc2e303c6 0x2fc4318ce90c4a) (w 0xebc1bb8adf0eca 0x166c2cb857d0afe 0x2af479985570d4e 0x95c35c87490d6e)))) (q (q (q (w 0x1b6c1a340bf8c9a 0xb8c0b889090b72 0x2fc6c288cd1246 0x2af43a4875d0b1a) (w 0x1d6412b86b70d72 0x98c13f85d10c9a 0xc4285833d0546 0x1843a382f6817f)) (q (w 0xc9407542a38526 0x207c6868f1481d7 0x163627e89e6867b 0x22a22dccc4f1529) (w 0x1ff2312c8b30cae 0x24f2353c8070cae 0x391a35cc9410ca6 0x1b6e1908f49168e))) (q (q (w 0x34ec3a3c6531219 0xa23abc6b9076e 0x3c436247598bf2 0x28a2249c6290926) (w 0x2732362ce650cae 0x27323aec5f11032 0x1d7403c861b0f5a 0x9f4362475d95fa)) (q (w 0x1df666f86c48ecb 0x24da248c2930921 0x12443c9c9170cae 0x2fc5ea83468f7f) (w 0x12446c247cb849e 0x9f41a382e319d2 0x98c01485b90f96 0x32e065850b049e))))) (q (q (q (q (w 0x3b40a88f7d0089 0x32e0658348808b 0x274c5678af917b1 0x249c468824f0a1e) (w 0x143e065846f017e 0xd241a38e0b17a9 0x2344493846f0a1e 0x32e05f824f0196)) (q (w 0x221c2298e1117b1 0x2fc12780cb1126 0x1ea44e6887a8197 0x224c44384531c22) (w 0xd346eb450f817e 0x16e62a684b512fa 0x375c3e5c2eb0c41 0x18ec4e98549074e))) (q (q (w 0xcbc19285b909fa 0x1d744e687ed1a6e 0x248a1d3c0cb017e 0x1edc13680290922) (w 0x142c493892b115a 0x143c0658325017e 0x228415088cc8b73 0xc94187850b074e)) (q (w 0x32c2dc80290a1e 0x99416c8726874f 0x12440e9859b0b2e 0x234c3de87930aae) (w 0x2fc28588591252 0x1efa0e9c1ff08de 0x93c0e986571292 0x74e23780bf0a16)))) (q (q (q (w 0x1e4c24882631899 0xe9423780bf0a16 0xbdc36e8aad03a6 0xe9c31286c50526) (w 0x188c05f850b0052 0x32c192832d061e 0x1d9466f41d38a1e 0x32c19680bf0d8a)) (q (w 0x175c151426583a6 0x2334151c1f10922 0x142c46a88d11142 0xa8c49142d9817e) (w 0x3844493892b115a 0xc3c05f850b05b2 0x74c28780cb064a 0x25fa065c02904ca))) (q (q (w 0x1e430d808b0216 0x42e05f80cb1c5a 0x42a0e9c6db0ded 0x42a132c0cb1266) (w 0x2fc13286531256 0x3d2463b8e468217 0x1842151ce9f04cb 0x85c2a686210a1a)) (q (w 0x1c1a1d3c34b05b3 0x78470483a70a92 0x38b42a5824f17e2 0x2fc0658de10122) (w 0x143e4ed85c088df 0x2fc0658f4908dd 0x16e63c18dd688df 0x175e05f80cb1e91)))))))) (q (q (q (q (q (q (q (w 0x170605f80cb0b81 0x38b42a48ac9081e 0x2fc2eb8bf103c2 0x18640658091049e) (w 0x184606580bf1c5a 0x17c43088a5f1501 0x11bc1a383330216 0x2fc2eb8bf103be)) (q (w 0x42e0658091049e 0x15342a7878b0b81 0x175c5f881e10216 0x38b42a5824f0122) (w 0x391a085c0bf0196 0x229a237c1e303c2 0xa43b984910662 0x1d5c35c86290a16))) (q (q (w 0x124c4bf80bf0196 0x2b2402f87831a66 0x382c26e84b50962 0x98c2a58e2d08de) (w 0x42c30d834b03a6 0x175406580bf1e92 0x186c2378e0b1e92 0x32c2a58e2d0216)) (q (w 0x264c6644331817e 0x186c74f83308923 0x2fe05f80cb0216 0x32e4598653116d) (w 0x2fc085c24f18f5 0xcc61ac800f06ba 0x794285c32119c1 0x23241ae85150b52)))) (q (q (q (w 0x115c2a545c186b2 0xcc605f83310b82 0x36822e0c7471221 0x5540a982210cc6) (w 0xbe417b8cab03de 0x19c4115830f05aa 0x7441aa83470d96 0x14ac16b871f0e2e)) (q (w 0xa4c32689e908f6 0xcac1d382848a57 0xd2c0a38f970546 0x7c43b942a3868e) (w 0xd1c18782a3143e 0x14ac24e8293049e 0xa42498f490c52 0x74c56a42a38b82))) (q (q (w 0x12ac2588b8112fe 0x2fc198846f0c5a 0x74e02f82a30196 0x2b3c2a6863d1f11) (w 0x1fb44e68f5f0b8e 0x2fc1988a5b049e 0x311c2c242a383a6 0xa8c0f181e10ade)) (q (w 0x2fc12781d314b6 0x11bc27e863e83a7 0x1e32151c5710ade 0x27342a68d3712fa) (w 0xa8c27e87a71c22 0x17347058ad4874f 0x143c30d44938a9a 0x13e42588af91c06))))) (q (q (q (q (w 0xe9c249878309f6 0x74e19881d30546 0xb8c317800d182d 0x269c57485d5021a) (w 0x43652d8b290a2a 0x37a408686170079 0x3c8c21c8334807b 0x2fc0e98b29007a)) (q (w 0xa3417c403d8662 0x112401f410d8622 0x137454c403f8506 0xcc613f8c4c83a7) (w 0x140128a2d0259 0x28cc05083a90086 0x2ffc644854d0aa2 0xf417584b5172a))) (q (q (w 0xcd617186c4807b 0x240a249c2831ed5 0x31c2255c9110caa 0x195446d450f85c6) (w 0x14542d3452b918a 0x170601e8031058e 0x173617482e30b4d 0xd1413f850f0b4d)) (q (w 0x170401e80310b9a 0x2d447af85e88a1f 0xd1a2e0c5c5171e 0x93c59185850cda) (w 0xf401885cd14b6 0x17345bc85d7817e 0x11ea308c03d0062 0xebc255845918ea)))) (q (q (q (w 0x10dc2078de1148e 0x199c2d3807d1f26 0x18442f78c1d04fe 0x15bc63283a501e2) (w 0x17c01485c10bae 0x2fc310849d14b6 0x1b5c28785cd0a56 0x185c287c03d0062)) (q (w 0xb1409683a48a57 0x1b5c073834701e2 0x2ffc2f185848b83 0x143c05f824f0b6e) (w 0xd8a2dbc03d14b6 0xcac255866f1896 0xb541a280450d92 0x161414985e10bc6))) (q (q (w 0x2fc127864d0682 0xf436b863903e2 0x11415b8ece808b 0x3a5a022c03d0b4e) (w 0x169c7ca804518ee 0x12aa022c03d074a 0x51c7c983771e3a 0x287c16e857b026a)) (q (w 0xd14363830f12e6 0x161414985e305aa 0x2fc127864d0682 0x15fc01e86d703e2) (w 0x291c26342b78ada 0x2c7c51281350956 0x95c14386b70612 0x167c10f83af0dea)))))) (q (q (q (q (q (w 0x3b3c13185e31726 0x378415c82b70cda 0x17c2e085b7008a 0x169c2958a5b0052) (w 0x7c428785890b16 0x2fc32685cd0c72 0x11601e80310dae 0x2b6215bc2e90669)) (q (w 0x1a6a15cc4610cae 0xacc0e6822103fe 0xa8436280f10ad2 0xcb450f8a9b149e) (w 0x1a9c1a38147061e 0xa4c02f81f11692 0x115c31282b70052 0xf402284531c5a))) (q (q (w 0x116c01e80450f26 0xae2150c045007a 0x1b143b281e10312 0x93c1a3834b065a) (w 0xadc7168457017e 0x296c150803d008a 0x127423d805e807b 0x2fe01883c8808b)) (q (w 0xa860a3878700bd 0x7c17186cf1e89 0xd1c507864d007a 0x193401e8f368573) (w 0x1f241508028866b 0x397c5af8ce91d26 0x337c5ff82b7074e 0xc94196832f0062)))) (q (q (q (w 0xae431e897909ba 0x157a150c34b05ae 0xf400f82a113da 0xa8615c832d0c9a) (w 0x51c55c89b91ba5 0x3a4c01483af00be 0x33a436283a71f5a 0x2f045b48e5f16be)) (q (w 0x7c150827904e6 0xcbc187864d007a 0xa8615c8325065a 0x180c3d384fd1e25) (w 0x155c38785fd1d26 0xa846b6805f0e46 0x9e413986c50052 0xcb4326803d003e))) (q (q (w 0xa8c4ce42b78572 0x4d40a38e9309fa 0xadc3bc86711572 0x2f0418780290526) (w 0x9cc362832f1cbe 0x193401e801f04f2 0x39c215bc2b9065a 0x361410f8459028e)) (q (w 0xa8c12e805f1d26 0x35b41978e5f0062 0xae41968a410542 0x193401e801f0052) (w 0x337c15b80290526 0xadc3be42a1856e 0xae419682a10062 0xa8462b8b5e8543))))) (q (q (q (q (w 0xcb4326803d003e 0x315c67442a18572 0xae419683250542 0xa86326803d003e) (w 0x292210dc21b07e9 0x391c25a8b95058a 0x9cc13b8e2d0be2 0x7c1758bff04f2)) (q (w 0xa8e150864d007a 0x6c46ba802b04c1 0xf400f82790be2 0xcd415182a10c9a) (w 0x193401e824a8547 0x32c09d8b8a8497 0xc3c19583211f2e 0x391c7a48629068e))) (q (q (w 0xf400f833504e6 0x38b425a8d7f0c9a 0xade15182a10496 0x9cc12582a104c9) (w 0x193401e801f066a 0x1dcc7a8862884cb 0x19341508029056e 0x39476d42b78496)) (q (w 0x3f451585570526 0x17c5ca86b90196 0x180c1638cd11656 0x3d2431482a30c42) (w 0x7c19a82731c8e 0x9947cb864d007a 0xa4150824b0ee6 0x154a072c2b714b6)))) (q (q (q (w 0xadc07285e70baa 0x38b419a82731e92 0x193401e801f0496 0x18b471640e58542) (w 0xcdc4b2424b8542 0xf400f826584f2 0x92e12582a38c9a 0x32c3b68dd70be1)) (q (w 0xc3c19583211f2e 0x28ac02f80e5043e 0xa841258e2d096a 0xa84151875e856f) (w 0x8fc57385f08547 0xadc7cb8b850eda 0x32c1a3830f0656 0x3941398d6f043e))) (q (q (w 0x11bc2a58acf1e92 0x38b425a8a2b00be 0x7c15182790496 0x142c150864d007a) (w 0x9e4139846f1ade 0x7c15080e50546 0x343a01ec64d007a 0x147a065c8891aba)) (q (w 0xf0c617837106e6 0x92e01e865081cb 0x2c92150c2d50d96 0x17da151ca6d1cda) (w 0x123c5a58b150f12 0x1c445b42b7807a 0x204a038c03319c6 0xf47b042b99736))))))) (q (q (q (q (q (q (w 0xcde0a58406866b 0x2dca1a0c03d1f65 0xcec7bd829304aa 0x4d40738363807a) (w 0x1eac1d2c1af0362 0xe961d288a2874f 0x308a1e1cde11d4d 0x107c2938f61093a)) (q (w 0x16921e4c03d09e2 0x18d445888a70b56 0x382c26e8a6d19ba 0x22cc45083c91152) (w 0xa445188b70fe6 0x93c327848f0f12 0x380a1fac03d026a 0x382c27d84f91ac6))) (q (q (w 0xf245ef888f111a 0x221c44c87f1113a 0x17c1fa83631112 0x6c411d813501ce) (w 0x77c0148263035e 0xb1c1878de103c6 0x2634394848f0f12 0xc8419686510ce2)) (q (w 0x193c14182e3068e 0x17a0efc03d049e 0x33141b183c981fa 0xfd67188e4b1036) (w 0x38c41498a511695 0xf41718d251c96 0x19046f68c96880f 0x3844196860f1982)))) (q (q (q (w 0xf44158f1f03c6 0x3b7c20f8cc088a7 0xb6c10587c5066a 0x9541108c9303b6) (w 0x114c417831905ee 0x101c77a813f0cc6 0x208c40b880d0fd2 0x20c044808b1056)) (q (w 0x19ac3388de107ea 0xa4c3cb86510ece 0x78c6928e4b179a 0x38c4127874d054e) (w 0xa0c0ef803d1e3e 0x1ea20efc02904c6 0xe9444442db874e 0x349457e82db00fa))) (q (q (w 0x151a0efc02903be 0xf42ee42db807a 0xe9e01e85d8874b 0x176a1fac03d0c69) (w 0xf43184407807a 0x116e01e854488a7 0x18ca237c03d0a7d 0xf42ef44ab807a)) (q (w 0x142e01e8b1289f3 0x1c52287c03d131d 0xf43ce452b807a 0x123e01e848e8a7f) (w 0x2d322a2c03d0f2d 0xf44c64547807a 0x154e01e87988a97 0x2d5a2afc03d0f21))))) (q (q (q (q (w 0xf45a0457b807a 0x162601e8bde8b0b 0x2f320c8c03d0321 0xf44b445a5807a) (w 0x16de01e8bbe8b4f 0x2f4a2e0c03d12e9 0xf44b345cd807a 0x14a601e85288bab)) (q (w 0x164a2ebc03d1695 0xf43344593807a 0x176e01e8df48bb3 0x32ba2eec03d0ec5) (w 0xf472945df807a 0x178e01e88568bc3 0x38f22f8c03d14d5 0xf46f745f7807a))) (q (q (w 0x184601e89968c1f 0x1a7230bc03d1c99 0xf439b4619807a 0x189601e8b148c37) (w 0x3d2a314c03d12c5 0xf466e462d807a 0x18c601e8f7a8c5f 0x3712319c03d1819)) (q (w 0xf443e4635807a 0x18ee01e86ea8c73 0xd2326c03d14e9 0xf46d74035807a) (w 0x13be01e84ee8ca3 0x35a329c03d1d39 0xf47d040d7807a 0x195e01e8cac8cab)))) (q (q (q (w 0x48a333c03d1d01 0xf42a14123807a 0x19a601e8fa48a87 0x3d02336c03d17c1) (w 0xf442d469d807a 0x1ade01e87388d4f 0x14a18dc03d0635 0xf40c54053807a)) (q (w 0x63e01e818e8317 0xe7a147c03d051d 0xf4270439f807a 0x86e13c821a807b) (w 0x152a270c48f0f11 0x1ae60bf84e71ea6 0x139c18c859305f5 0xa4c28742fb828e))) (q (q (w 0x154c2ab8dc08b27 0x17447388e90d8b 0x17d62fa84528d8f 0x1b2612f82d71cf1) (w 0x1b5e45885c1115d 0x209c4148a391a51 0x1ad415a86568db7 0x1b761258671051a)) (q (w 0x22c44578e771105 0x1bd626e850a8dd7 0x22cc4548e411145 0x1c1e72088888def) (w 0x1c5640281b91051 0x18ba38bc2930245 0x70c5a7471f828e 0x1c9e22b88828e47)))))) (q (q (q (q (q (w 0x1cde0e08b110f51 0x226239cc21f0c71 0x357405347479c82 0x172c6ad8ab116be) (w 0xd344438bf70902 0x31ac21b8bf70902 0x390428e88890f52 0x240444388930ba2)) (q (w 0x1fc4272888d09ba 0xc444c40a7893a 0x123c39940a7814e 0x3cea053c901014e) (w 0x3dcc40944819766 0x29c3abc1b90386 0x29e3f884e5111a 0x1fc424e87570a15))) (q (q (w 0xd323aec0a71202 0x1d7e1b783cb0a0a 0x1d74446871f0e4d 0x17c48087f1014e) (w 0x11ec25a84c4814f 0x1274446854b0e3a 0x29c447805f1202 0x2b3c7908612898b)) (q (w 0x29c44784c509fa 0x2fea053c8871126 0x11ec4468893110e 0x1274480854b0e3a) (w 0x3db440944c580be 0x1c8c5a787cd0372 0x11ec44684c5111e 0x152c38e87f1093a)))) (q (q (q (w 0x240402f80a7113a 0x6e40d88812898b 0x1fc424e888f169e 0x12d42534613913a) (w 0x29c26280e70c26 0x20473740a79202 0x4d478b8888894f 0x2ec43d48b0d00f6)) (q (w 0x11ec24b888d08a2 0x1f342a5866f0e3a 0x12d402f8d7f0a22 0x224c41d8acf0962) (w 0x204c053849d110e 0x1c745c38496898b 0x127402f854b08b2 0x29c539888d1202))) (q (q (w 0x1c642a244c5898a 0xaec184461388f6 0x5940cb80c301c6 0x2adc1918477014e) (w 0x1f340de86f5014e 0x2404262888f093a 0x119c1f880da8187 0x12bc58585071442)) (q (w 0x5940618c65096e 0x30e05388871126 0x17a06dcd55014d 0x30c44687cd0bee) (w 0x36c262888f1202 0x2e543e640c39026 0x31f41a440e3837a 0x37846ae43f19d3e))))) (q (q (q (q (w 0x1ea43f8832f0692 0x1ea2257c1c70386 0x144c3f881c11c22 0x224c3e684af111e) (w 0xcb46ae44af910e 0x12de41b834b068e 0x223c0208e8916bd 0x221c25b87a9038a)) (q (w 0x12242574041895e 0x223a020c0410fe2 0x224c3f881c31c22 0x122625b87cd110e) (w 0x2d241a48df31ab9 0x12262448041065e 0x1f32257c32f0c3d 0x12bc44744b7906e))) (q (q (w 0x1ea402084b7038e 0x2192257cb490912 0xd2c6c080cb8196 0x2d0c744883716be) (w 0x7040e287cd111e 0x12243d484af0fe2 0x10644388930082 0x2ba439b84b50f99)) (q (w 0x2dfc2db44898fe2 0x29b444185ab112e 0x30ac432823b07ea 0x2d1c13b8899061e) (w 0x20dc1a58c37068e 0x1ea40dc881309e2 0x223c0e187cd038a 0x10444e848f0f12)))) (q (q (q (w 0x2654240888d1202 0x1f340dc88130903 0x1fc4244888f0386 0x37ac24087f08913) (w 0x223a240c8871126 0x12043e681c31c16 0x12063f888871126 0x7143e68c45111d)) (q (w 0x224c24087a90382 0x120624487f1110e 0x1f344478deb0f51 0x204c0da81b9036e) (w 0x1fc444388930902 0x223c3ab851a8903 0x12263f884810082 0x121c5ff80a11345))) (q (q (w 0x221c2208edd06ea 0x12d457440a19126 0x28624484810142 0x122457484c50051) (w 0x2b8c66f8b5e8883 0x12be0018490890f 0x380c69284450b71 0x28422084871aba)) (q (w 0x122424088871126 0xea44ca80428143 0x12d417585511466 0x7043e68043895a) (w 0x120424480a10f52 0x18bc44d40a18fe2 0x253c479888d027a 0x137448088871126))))))))) (q (q (q (q (q (q (q (q (w 0x1f340db87a900be 0x12042a881c1836a 0x28440987f10912 0x4644ff85e28883) (w 0x30aa08cc89d1106 0xc3c4328119168e 0x2a0456483471f32 0x19c409e8b0f07ee)) (q (w 0x321c44684410496 0x1ea444984810382 0x204c0da87cd036e 0x122444387f10142) (w 0x4aa08cc9010082 0x48409281271aba 0x2c3c1fc811905c2 0x6dc3e687a90882))) (q (q (w 0x12240508813036a 0x1fc444388930902 0x2846348d5c8143 0x48606f8d5c8233) (w 0xd2a08cc1190155 0xcac6ae409f813e 0x224c099894f014a 0x28c09080a1110e)) (q (w 0x20dc0508119013e 0x2844438dd4813f 0x21ac0d740a39126 0xec63e80a0814b) (w 0x1946b3403b813e 0x28443581ab023a 0x19601d809f006e 0xec44780e31025)))) (q (q (q (w 0x4a201dc0a300ca 0x31345d582151ace 0xd1c63e8d811ac2 0x19641b803b0142) (w 0x28204fc5111db9 0x28e01d82b91862 0x3844498887033d 0x27c05180a100ca)) (q (w 0x384443889313b6 0x19605180a100ca 0x223c0df8c311025 0x28401d87a900ca) (w 0x224c443819a8077 0xd2466f8c7c80cb 0x32a051c0a1013f 0x38243c58b5f04e6))) (q (q (w 0x28444388930146 0x2d7c10982d88197 0x28c06580a10082 0x1ea46ae83f08147) (w 0x284051888f038e 0x28201dc03b0f9a 0x3aea01dc03b1bc2 0x153428680b110f2)) (q (w 0x1943d4889b098a 0x15347028b9a8143 0x204c443889300ca 0x3822032c4c50142) (w 0x19401440a1951e 0x32e31385d48147 0x183a071c9730aa5 0x3eec48b41198276))))) (q (q (q (q (w 0x4860718578823b 0x19b2092c0fd0b09 0x154c2ea876b09ba 0x4a613c8274824f) (w 0x4ae0198457115d 0x11ba0cfc5bb07e9 0xb9c00641ab884a 0x6e439841c185c2)) (q (w 0x6fc00a42139386 0x185443840159386 0x856018832f068e 0x381c13acd8119b5) (w 0xcbc4088da91f56 0x39ac03a81c88573 0x205c2ac87430d46 0x206a03ac591101a))) (q (q (w 0xebc03a82811d66 0x399c29284c30aaa 0x205447b862f08b2 0x2034411817b09ba) (w 0x1ca438e824f103e 0x3e0c2a287750a96 0x85401482b908ae 0x22a2020c5090082)) (q (w 0x71c3db407599f2 0x397a10ac9150fba 0x1eaa140cd83038a 0x28a215cc7f3038a) (w 0x6841b142d9865a 0x10bc52b41a38346 0x189c6df8ab686c7 0xebc2ee85950d86)))) (q (q (q (w 0x13743ba8abd081e 0x347c28585450a8e 0x29c24e803b112a 0x10dc44b84c5111e) (w 0xd8e449888706c6 0xd8c1f8c4150b4d 0x223c24e803b1132 0xec1f84363898a)) (q (w 0xfc6262888f093a 0x1b142ca822d077d 0x2adc44188951a3e 0x12ec053837508ee) (w 0x221c21b88970b5a 0x151c55e84dd1126 0x13a42148a0b0dfe 0xec2d3850b07c6))) (q (q (w 0x223c1ff805d093a 0xfe64428891098a 0x347c3628bc50b29 0x16b444b805d112a) (w 0x46c50588990dfe 0x2214448836b071a 0x225c4448623110e 0x225468f8b528237)) (q (w 0x10dc08d83f91132 0x169c1f183f11112 0x151c55e85450e92 0x13a431188871126) (w 0x223c3c0888d0a16 0x46e01d849d098a 0x18d44a5815f1935 0x17c0538893112a)))))) (q (q (q (q (q (w 0x31941ba8477093a 0x1e0444688871126 0x223c24e803b0236 0xeac60e436b898a) (w 0x108444c87a906d6 0x169c1f8811b083e 0x1314447849d0076 0x1bb422a872c8237)) (q (w 0x2214448889508fe 0x29c0bd849d0836 0x31941f184c5111e 0xdae449888700be) (w 0xfc421b8f0b1119 0x2224443889300be 0x151438c811b06d6 0x1314447850b0b4e))) (q (q (w 0x3caa1d5c03b093a 0x11d42e643f98976 0x1164102444188aa 0x347c220872d0de2) (w 0x221444884290756 0x142c1f180a702f6 0x223c24e803b0b4e 0x17c2a28775098a)) (q (w 0xe5c1bd42058236 0xfe468f84410e5a 0x2254102889915e6 0x46c44e836b1112) (w 0x221c442889100be 0xfc4053817b1126 0xec2d3850b07c6 0x1c64262888f093a)))) (q (q (q (w 0x46e48085450e92 0xdbc1b480db0971 0x182a06dc4c50236 0x17fc2eb8205856a) (w 0x40215ac29702a6 0x1dfc34182b51bf2 0x841c786f11416 0x184c22c875b09be)) (q (w 0x1dd438c85a70a16 0x177444a41018a8a 0xd3444b86c3075e 0x220c080888d0ebe) (w 0x12e40888f4d01b6 0x20d4448849d00be 0x1314447803b110a 0x21941ed836f06d2))) (q (q (w 0x46c053889d0a2e 0x46c52b870681b7 0x105406d8781111a 0x223c24e803b0b4e) (w 0x30d468f4101898a 0x1e04446811b0aaa 0x127406d84c5111e 0xad608088990076)) (q (w 0x1d2444b84011129 0x151c55e85450eea 0x1c446d98755056a 0xd8c444841b06c2) (w 0x1e0444688650202 0x142c27488910b4e 0x1314447803b093a 0x221408d83db01b6))))) (q (q (q (q (w 0xf2c2e283fc856b 0x10843d48067056a 0x40444c83631112 0x169c44684dd082a) (w 0xec24e87810a16 0x46c262888f014e 0x1d32033c0db10ca 0x29c0338b99167e)) (q (w 0x5840b189f480cf 0x1ea413d80ad1ede 0x137472084211132 0xec2d384150a16) (w 0x295c44440ad893a 0x12e403380a7015a 0x105408d836f06d2 0x1274480803b0b4e))) (q (q (w 0x374a056c4c5111e 0x8407a8a0b1eee 0x184c26f8151071e 0x2894056888d1bb6) (w 0x15142a385a70e32 0x224424e805f0a16 0x223c01d8885106a 0x240408d83db098a)) (q (w 0x2c406188831026 0x304152402180ce 0x19e18481970576 0x9a2056ccef00e1) (w 0x1fcc45188b30572 0x1d1c44740c3916e 0x223a06dc03b1112 0x2afc38f41019caa)))) (q (q (q (w 0x46e72f8e9319d2 0x223c45480f105a1 0x65e3ba854482c7 0x1fc212cc29304b1) (w 0x33f42728cf31532 0x9ee2a3862f09ba 0x169a15ac79f0f69 0x3d942a542bb880a)) (q (w 0x5a40b689c486c7 0xd1c16389c682db 0xdee2738f5886d7 0x183c317862b0cad) (w 0x29b21cbc29308b2 0x18d46c243ab89c2 0x7840f189150946 0x2e9445643cb8fba))) (q (q (w 0x18bc1438293026a 0x137428980ad0a1e 0x1c7a056c9071126 0x147c22b8bcf150a) (w 0x78c48380ad1002 0xdcc1b881e106da 0x2d9436240ad89ba 0xeac2d68b25063a)) (q (w 0xc762ab8547157a 0x249c18e8e271255 0x7c40f6801f166e 0x143c365828b05a6) (w 0x20042c988ad0496 0x15bc2b0856b09fe 0x7840f188631b0a 0x8542d3431d89ba))))))) (q (q (q (q (q (q (w 0x15b42f48d93082a 0x22b210ac9150ade 0x143c143829312b6 0xdcc1b8831d0a42) (w 0x1f74078802905ae 0x15c42b6862105d6 0x151c2ab8832863b 0x8541e6892b124e)) (q (w 0x24541e584a311ca 0x78c01488631b0a 0x15341d787dd03c2 0x1f74078831d069a) (w 0x15b4310837305d6 0x2b42a642158ae2 0xbac10a87dd01e2 0x188416b889300be))) (q (q (w 0x2b601485710ada 0x7840f18cef1509 0x1c7c22b88ac863b 0x2c7426e84fd120e) (w 0xa41b680ad13da 0x241a056c31d00be 0x13f44f643cb8c26 0x13442a4840e87e3)) (q (w 0x16b42ab8595075e 0x3004228892b124e 0x2af447284971a3a 0x15142a386350e32) (w 0x3c41e583f110c6 0x2b424e84b50fba 0x361402f8893063a 0x7842b581e30052)))) (q (q (q (w 0x6bc41240ad86e2 0xc3c30781350276 0x15c4320832f1002 0x22b401488930ade) (w 0xfc60f181e1188e 0x241a1fcc5ad0d89 0x2eb44728c010d0a 0xdc42b58fad075e)) (q (w 0x1c2c43180ad122a 0x7840f183f10aa6 0x85448343719256 0x24542d38195093a) (w 0x28241f88863015a 0x65644981e103c6 0x2c941d7841f1a45 0x24ac1b889270aae))) (q (q (w 0x361443180ad122a 0xfc42a38abd1412 0xdc620a81e103c6 0xa40ca84151e46) (w 0x30dc1b8846e832b 0x2454400828109e2 0x1ccc0ca8863015a 0x78c1f88029091e)) (q (w 0xbac310849d03c2 0x24aa0cac5710ada 0x241c22882790546 0x3eec3878601003e) (w 0x87c2d089270aae 0xa4c30782f7026a 0xc3c0ca8d55115a 0xbac5ff834704c6))))) (q (q (q (q (w 0x3614431856f0ad6 0x19c435e88931412 0x2af42a287750496 0xfc4014854713fa) (w 0xf2a0cac1e103c6 0x12e407884a3042a 0x282444981950fba 0xdb40f183f10052)) (q (w 0x2b448a837303c2 0xc3c12c40ad863a 0x13fc4f3419585ae 0x1741b141e193be) (w 0x17c1bb845107fe 0xbac09941e381ce 0xd6c0848c65004a 0xb41d9846708fa))) (q (q (w 0x9605680c9021e 0x1eca087cccb0b09 0x543734215837e 0x20540de87ce802b) (w 0xdbc1e2846484b3 0x3241e684688503 0xc7626781ae8547 0x941408c4107b1)) (q (w 0x9418e82a30192 0x940f18412804b 0xa4c74188a8804b 0xcfc01d81f105aa) (w 0x19ac2a5866f12a6 0x7c47aa40c98a8a 0x3244138813102a 0x2902064c5450cd6)))) (q (q (q (w 0x2b456641e3815a 0x1a1474942818b66 0x31cc2c588631452 0x17c2078031075e) (w 0x31ac1ff805d085e 0x5fc2af42a38052 0x218c6b8845909c6 0x5fe5148d6d1d26)) (q (w 0xc7602f80311d6e 0x2eda19fc32f0b91 0x36146b68d710be2 0x17b42c58e1704f2) (w 0x3c841a683eb18e6 0xdbc2e88029063a 0xa8e151833f00be 0x37841518a5b0501))) (q (q (w 0xa46f0817e8503 0x9fc2838517137a 0xda41f9805f1342 0x5fc52d859e82ff) (w 0x2ba414083f707da 0xa06056837482ff 0x274a151c0ad1395 0x2b44ce431d815a)) (q (w 0xd3605689d8867f 0x276a1b4c0ad13ed 0x2b4567436d815a 0xdc60568b0e86df) (w 0x32008c0ad0021 0x2b4003400d815a 0xdce05687ec800f 0x1e321bac0ad18c9)))))) (q (q (q (q (q (w 0x2b43c543c5815a 0xfc60568ad08797 0xf521cec0ad0739 0x2b455243d5815a) (w 0xfde0568c9087e7 0x33621fec0ad13a1 0x2b453f4401815a 0x10be0568d08880b)) (q (w 0x2542232c0ad0d9d 0x2b46b74467815a 0x11de0568a2088d3 0x2c0a23ec0ad0f05) (w 0x2b4346447f815a 0x121e05689ea8903 0x3d120bbc0ad02ed 0x2b47044489815a))) (q (q (w 0x12e60568f62896f 0x10c2270c0ad1179 0x2b47b84431815a 0x14360568d5e8a0f) (w 0x27320b9c0ad02e5 0x2b44404511815a 0x66e056819a8a27 0x24a21ac0ad0869)) (q (w 0x2b47d34093815a 0x146e05686088a2f 0x26fa2a4c0ad1e21 0x2b45a14561815a) (w 0x59e05681668ad7 0x3e2a0c4c0ad0311 0x2b40b8456d815a 0x10de056843682e3)))) (q (q (q (w 0x382a2b7c0ad19c1 0x2b46f44571815a 0x16e60568e108b67 0x10fa2ddc0ad1dbd) (w 0x2b41bf443f815a 0x17160568e0286ff 0x32fa2e4c0ad1c25 0x2b405045ed815a)) (q (w 0x4a605681288143 0x46a0e0c0ad0381 0x37c0c940ad815a 0x8a465d85de8237) (w 0x24641318279003e 0x37c20c9c8a90066 0x4fc2ec86590622 0x7bc38b82930286))) (q (q (w 0x32ec00f413f83d2 0x4d434e41438066 0x2e7c2ec4311861e 0x50c48e82931926) (w 0x1514335801f1232 0x29ea0a1c88f0066 0x8fc565825f1506 0xb5c2a2866b04ba)) (q (w 0x22a40a1888f0066 0x50e0c9834b0326 0x19ac55a81e71bfd 0x223c45480330a8a) (w 0x8fe71281b08327 0x33d44818a470d4e 0xee40ae816b02de 0x64c09a82ef19de))))) (q (q (q (q (w 0x9cc16c4193835e 0xb5c16cc34b068e 0x17fe10d83b98326 0x18260198cef1151) (w 0x104431087690361 0x28a420a857f058e 0x9dc51884070cfe 0xd2c1a3826304e6)) (q (w 0x3024304848f0ece 0xee448f85ff1236 0x64e48c819305ae 0xd2c1a382731db1) (w 0xb8c1748a288773 0xa408c88a8880f 0xc3c3fe8a290642 0xd2c1a383b904e6))) (q (q (w 0x64c410888f080e 0xd24192821a8233 0x2ed4231419384f2 0x18d41b1846d0176) (w 0x1614024808706fa 0x20744a586328177 0xa44b78b950f8a 0x207c19780a11042)) (q (w 0x370c05088208437 0x207c3d1821b105e 0x174415848f0e66 0x31a413a421b87fe) (w 0x101e6a583468773 0x18e2231c8150e56 0xcc1aa83511336 0x360463481e28bff)))) (q (q (q (w 0xd54550460984f2 0x15f20cbc19706a6 0x21a4071c1f101c6 0x1d24194857c8c17) (w 0x9e41aa834f0a8a 0xd541a7860b1196 0x1dc4434460b9196 0x182c019833b113e)) (q (w 0x227a30ac1930c17 0x233c13c86150bfe 0xcec07145ff8c16 0xd3c46585ff10d2) (w 0xd3c54340e386aa 0x15143a488cb06aa 0x386219dc8690676 0x1dd42be86010596))) (q (q (w 0xd3c2a287190e92 0xffc02e835306aa 0x65a1a9c8cb0052 0x65e44f80290066) (w 0x79c2e989871efd 0x2ab42bb857d0812 0x15142a987490e16 0xcec1aa8351069e)) (q (w 0x22e407188d31196 0x65c677819706a6 0xdb47af40e3910a 0xcee2908cc2832f) (w 0x1f6441080ed0b09 0x135c0668174869f 0x5d655382a4819b 0x8d46cd8b59090d)))))))) (q (q (q (q (q (q (w 0xd4e75a849686a3 0x1e042858e451289 0xd56247873305b6 0x194c0c0842b0569) (w 0xad6247873306aa 0x2fd21aac4150ce5 0x1284024814b003a 0x1164309858506c6)) (q (w 0x9e464f452181c6 0x2a122bbc64f19de 0xd2c19685ff84e6 0x1c141d2460b868e) (w 0x16841d785ab0812 0x15ba30ac05d0b52 0x1eac2118615065a 0x4ac1be826304ee))) (q (q (w 0x22cc52d805d00be 0x115c5cc85770066 0x2a12095c32d0692 0x17fc22b861599be) (w 0x4ae22b8b990256 0x18542ffc5ff1731 0x4ac693461588ae 0x2e6430585770c2a)) (q (w 0xeec737412b88ae 0x12642f98379164a 0x1dc2a6849d092e 0x13c44f78a4b1152) (w 0x1e6c3b384dd09ea 0x20e42d68ac114fa 0x3c409588b71156 0x174211888300be)))) (q (q (q (w 0x1de2bb80331166 0x3e7424c878f1151 0x133420487090e32 0x173c2cf81af075e) (w 0x296c4578b5106fa 0x108c3f980771162 0x9dc2ff87ab18ee 0xd1c1a5830f04c6)) (q (w 0x15dc4598b9900ba 0x3c441d812b00e2 0xcc441805f0f9e 0x26540b6405d815e) (w 0xcc038805d035e 0x22d4677812b1076 0x2a72019ccef0066 0x3084390405d8b86))) (q (q (w 0x38c58d84a90992 0x74472c885080e3 0x37f447c40778396 0x4860198120815f) (w 0x19bc095c0330a95 0x92e019824a86f3 0xb6a254c033091d 0xcc2d344c98946)) (q (w 0xe241c8818e89eb 0x14e607180330a72 0x1ce202ec05d0a2d 0xcc0148c810aae) (w 0x1d4c09a83508a2f 0x169e0198b188aef 0x20ac09a812511f9 0x496019889902d2))))) (q (q (q (q (w 0x6dc48d85bb0f79 0x201c4158e910372 0x5a400981250b87 0x170c087412582c2) (w 0x5867848944821f 0x19422e1c0330a1d 0x1c6a15dc0330576 0x7d433145f38f4a)) (q (w 0x3f45cb82d51b42 0x18da2ffc03301c6 0x1a9449b8f290ea2 0xfd425585b50c0e) (w 0x8f40ff85bd061e 0x1e2449488591cca 0x24f44a2801f091e 0x7fe019855312e6))) (q (q (w 0x7fa247c517126d 0x49450b80290016 0x24f41d7848e83ff 0x399413982ff091f) (w 0x2c2c2e586ad03fe 0xa7c26d8aa909ba 0x33c0928a170be6 0x7c5d48e4283ff)) (q (w 0x2c1eb8235053f 0xbfe0198125019e 0xa7e0198125053d 0x2c2c2e782ff1725) (w 0x494067800b07ae 0x17cc22b85f303fe 0x24c0d78e4285ff 0xbfc0098875003e)))) (q (q (q (w 0x126a28bc033024a 0xb2e01985c10596 0x1804165839d1d31 0xebc26d88fd08a2) (w 0x151c31c871d0456 0x226449b85570a96 0xa40098517127a 0x49417f830d043e)) (q (w 0x132c1ce42cb8066 0x18042ab89368997 0x24f422885470456 0xa409280130126) (w 0x177449b45178066 0xa4c459830d043e 0x33c1d785171132 0x4940098093127a))) (q (q (w 0x132c26b80330052 0x582265c1250026 0x21644158ccb051e 0x58607188b31252) (w 0x58428bc125035d 0x7c44c82930e2e 0x132c50b893d0052 0x58601988b3024a)) (q (w 0x39c53281e70541 0x132c50b800b0366 0x22cc1498161024a 0x39920d9c0330052) (w 0x49406880dd18ae 0x3460b085f30996 0x37606881b30211 0x4261a38d810ac1)))))) (q (q (q (w 0x164c0b082d701ba 0x22cc01480d101ce 0x2f742bd40d18066 0x34466588b30526) (w 0x58401480050366 0x307c24740d19132 0x136c5548a1703fe 0x37606881250996)) (q (w 0x132c5548c1f0595 0x34409280dd0612 0xf5a06ec29f01a3 0x34406780dd175e) (w 0x49418481250016 0x6bc0688e4281bb 0x21d41eb4161824a 0x3440058161003e))) (q (q (w 0x3cfa005c033024a 0x3a6424d41618066 0x1144415889901fa 0x152c38e800b11fa) (w 0x2c65b803301a2 0xbfc60f84d48017 0x49406e800b019e 0x33e2ab893c8017)) (w 0x23ac03d819b0f79 0x4c44c80fd021e 0x23f4415800b01a2 0xdd8066))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,12080971911),(5,1080984319642722416),(6,12080971915),(8,12080971923),(10,67705675727151245697269793),(15,11677450286),(16,14563565622),(17,59485062437019639940397353020015870024),(18,14161666199),(19,96768768417927),(20,114),(23,8634058125025498710151),(24,2072817),(25,63),(26,542264284430116438528821035030),(28,6789163014883785252999),(29,442401),(30,460560848034067975046206578710),(31,132506252230801),(32,626465367878473373971659366430),(33,1013431422864793744),(34,1540350377290588182),(41,3357640721874572009491),(43,71636529590043332133920904),(46,9335137998015014060238),(47,86),(48,13208386729564038815782),(49,12766061198457352970266),(50,123705595158582),(51,990895284665163930),(55,15772016779),(56,31606088075224252808746638118886206336143609446406),(58,8264979098125117898785),(59,196818420490275),(73,1058466322848432282),(77,139100369051793),(78,111830250518345513156714546),(79,11812446262),(80,123708951249053),(81,15100780598),(82,87421711597622),(83,119307481538614),(86,4543799549296794797401339392090174),(87,123155503693913),(88,11745353782),(93,155185874952025959905368638676399080857622),(94,9335151511563212128465),(95,139103925928117),(97,5111761493605620530956194571337786),(100,4543799549295983032553161569460246),(101,37783248892016100811194400),(102,66499000662538279307149450),(103,8855491060922825105507),(104,1080984320984899696),(105,123615100178952994481725446),(106,25577393810344079191474197003519500690074068238353),(107,623984045235574534627597467680),(109,8855446074952719515702),(110,8855450585703870783600),(113,67),(114,9298172442926432616593),(116,136129065463146919049809389030130734678022),(117,1139539361136001198),(128,76170591186942608649142304),(129,118477903405421912725274630),(132,828758549240946835),(133,8670987639222432776239),(134,11585073224685896048666),(139,1085481873298555055),(140,128657894269024),(141,6936791009569344266380),(142,747783487522303715050210590767),(143,1085451632970440844),(144,57181517660198),(145,481917599077490714),(147,626454486180835085884859072544),(148,1139543212648005807),(149,428),(159,19109822904843713711790809726998298653),(161,8892384608998594437216),(171,1825580289944514897476308764278790),(176,11677589535),(177,767590531065540951830738436121),(179,1085491219952844953),(182,8080511661237051899962),(184,132506252435650),(185,134705275699419),(186,139102986330258),(187,8043622688235004870812),(191,132505648341149),(192,1080987066072694873),(194,1139511871398879262),(196,8670987648569691291822),(197,11327920130544305618217787722030965290764719144994),(198,86444025976190899132301334),(199,3948013103325702045758),(200,34760417753075723381891134),(201,132506856153263),(202,6369444195499552513718124802433079),(203,584378731273543600310272532674),(205,123708078530705),(207,14020088496555383291949),(209,4243016879570935881759),(211,10551816850933027127318),(213,12987016787981905887309),(224,12416393355),(233,8458391237142673787398800298926106),(234,873792345753075846),(235,1630431714076123171),(236,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,113261845815343),(240,8302021228702559617179),(241,98967859093672),(242,13087703208),(251,1139539913509396685),(252,10847144907794660253702),(254,11745239174),(258,1675407238955171901),(260,896306371617738378730550288463),(262,11745443991),(264,1053944579198673034),(265,67705601940171652054917151),(266,8043428987816059871263),(268,27808651527885493341773846),(269,4868318109302598540959917875134494),(273,2170465435547780508135207559380998),(277,3416435),(279,10994520702001000833034),(280,10994736874783114616842),(281,12550791307),(285,102266259726495),(286,128654538793098),(287,8634058125024961839239),(288,1053944579064422538),(293,432),(294,1414190210337841178),(297,4161151015),(300,6862900447730471485473),(306,1974447),(308,37783101264010418793480221),(314,810744150798573598),(317,37222805907832087469773487139587604506),(320,116561924391106),(327,20771357899574858552920570202153041951),(332,11289668611578937106450),(333,11289920813158069854226),(334,132503701790865),(336,279253416822489110),(337,1139534415280070850),(338,12081062034),(346,343044507239979057666865563815405536395296),(347,309519769833269760531089547290),(348,6862891436133170233377),(349,3579064714900919287830),(352,96217938927755),(353,139102986379445),(358,563003285842821152),(359,13651694059682874056754),(360,11437499272096421175318),(364,1139533863376511072),(365,1585320401054597152),(366,108202698242195238399959087),(370,1099005866924220569),(374,34155991763778151360233489),(379,1414163272303001642),(380,1414163272303001626),(381,940939013525403961419945697309),(382,1414162721943142426),(384,1139534415481421978),(386,1013431425616298014),(389,102815746990234),(392,851265548905308207),(397,7674777839166848221226),(398,1139534415615557826),(403,139104395444254),(404,11812593703),(408,16174620825),(410,508963937866727472),(411,104584701379487241093767187),(412,1053962173464789126),(413,5111746643766533032005462230925468),(414,7018293144695921463864569297854494),(415,1013430877135847578),(416,680077632351952946),(422,1013430327178813634),(423,554644895777967719067691515930),(424,129205167055002),(425,3813563557349565451057300626683036591835922438),(426,113812741693515),(431,12027736546106740891654),(432,14794739153262386675778),(433,391858252256100374),(436,1139532216458084546),(437,1135041808755523740),(438,1013426478418354370),(439,123709622419650),(440,1013429226861772953),(441,139103322112194),(442,119310703411353),(444,287),(445,104576695600647841765367834),(447,8892344074953217671325),(450,12027664488512367419398),(451,262473514573395310948597170186),(452,117269494288334069109948482),(453,13423403142),(459,309519769796358257985093820442),(461,128656753410219),(462,986402131405193370),(463,170159960976375129216541567057085384114207),(466,1657386792527724592),(467,1657386792527921232),(469,4612194984015327379516),(472,11745255569),(473,13893214406),(476,788216806745776158),(479,12175256455500821782538),(480,112443752373284640605765714),(481,7600873793470283235361),(482,1013430327245881538),(483,7707939638875323974224144726057020),(484,3691241495),(485,1013429227197423810),(488,15772278923),(489,1058470171944280203),(490,12081062056),(491,8634062630277010899082),(492,1053962173263995018),(494,1630361895557537869),(499,15200626076826045120544),(504,121510599188674),(505,9335038905077705801922),(506,1711436585126035516),(507,9335038905077571535002),(508,37783175123059703584112682),(510,1139534414675984537),(512,98967926202503),(514,1085484072456282306),(515,12617760798),(516,1504246261309063238),(535,1515655),(536,954878033860771985),(538,1085496716705767618),(539,8670956122272788218050),(543,1139543211977171138),(544,4243192540849809039422),(545,129205704024239),(549,13893189771),(553,1711436585663037500),(555,2072763),(557,1585320401323032608),(559,12470404365078758055954),(560,1008919577906774112),(561,123155905986590),(562,12081045679),(563,851283145722814632),(564,12080996520),(567,1585320401323098192),(571,986399382491603098),(572,8634062628074497917066),(573,12618090910408166268950),(574,1013431426891710658),(575,1013431425616593053),(576,106664708923560),(579,12081029288),(580,12416581807),(584,981886984019738762),(585,132506990534801),(586,12618500774807896514642),(587,1540279456911474710),(588,1540279456911376406),(589,1540278906820018198),(594,123314123386405014953541657),(595,19109680895795185801375669406971191302),(596,413),(597,1711436585662906428),(598,15100879001),(599,981886984019738759),(603,123709018357917),(604,123709756252314),(609,1558296054712647754),(610,123709621690422),(611,1558296054712582170),(612,12986944724889504055321),(620,986403780672307293),(624,1139534413803233425),(629,123314123386407213708361757),(631,309514329630169992153807454239),(633,114852565058373786857340957),(634,53332220182560),(636,1657386792259289136),(643,103365569912985),(645,436899747295903776),(646,1013430325702008986),(647,279253966913945622),(648,139103322104002),(649,1013430325702254749),(650,1974441),(651,1080984317763674224),(652,927843787483856943),(653,123709890887887),(654,12987016787981636993041),(656,156546838408197013808908361227100949307414),(657,4612208489316584243260),(658,12618009843415447429145),(659,4169401060405654708286),(660,240188175866973202366140203030),(661,396364600662482975),(662,12765628834750780792858),(663,12765709898993713274909),(664,856730678146176996341057290266),(665,12617969311018801094687),(666,31243321878943707634555287773012210295862385197087),(668,960673812940915499691307376719),(671,225331384312137681361747558431),(672,100952795824878851417890895),(673,8276094665860160089353458796740640),(674,3440702),(675,3407934),(676,1085484072321990850),(677,3506238),(681,3473470),(684,194620672491619),(685,194621209362531),(686,194621209395299),(687,3948017612972844769342),(693,1013430876330541209),(694,12617932971),(695,1540267),(696,123709823664273),(699,708172733763010338040922243103),(701,32438948806682),(706,279240771163602966),(707,108816532138533191453835302),(708,940939013525403965817992208413),(710,139103322202307),(711,131957033337000),(722,3383355),(723,563003285842837578),(729,132506252443842),(731,3394610777814538248221),(732,139103321997457),(733,1013430325701976209),(734,103366643843242),(735,307042076882487431396084695084),(736,4243233078742872473638),(737,30790016974870),(738,123709018439874),(740,1085491220087062685),(741,131957302051020),(742,522480785270915134),(743,138554573168844),(746,436899746759032864),(747,32989308665882),(748,481918149437308975),(749,3579078221850168524829),(750,4243233078743140909098),(751,279249568330498086),(752,3579078220201102409754),(753,32989308600346),(754,8892389113699948421297),(755,128107131838632),(758,1013428677307285661),(760,34760565381070958293868591),(762,114852565067381536404766771),(763,3579078225698660540441),(767,421969577030705656456758333513648002187274),(772,132502896484505),(774,132503232036894),(775,517946946456313882),(776,14020088505352482938909),(777,4243161012903638188054),(779,510087517066062468189822115862),(780,409860003831472150),(781,542278793642921171429886263318),(782,83566574952471),(786,414381199000584218),(788,4422075381112613282722858831962134),(790,12986944727088460570656),(791,4243165518152533000218),(792,517946396431958042),(794,3800425643785434152982),(796,481939041164967978),(797,2028481148238286038349670804348957),(803,1139544860908814445),(805,10671554699),(806,32342566113845914806902846),(808,396364600662540310),(809,871585958027008451779867836448),(810,67706708483575405571686432),(811,522480784197009458),(812,14351864145614343323654),(813,13893189766),(814,14499438098204019736582),(815,14647012050793696149510),(816,14315123789751604543522),(817,14942159955973048975366),(818,15089733908562725388294),(819,62264992764293885437665306),(820,76170591758938245439946782),(821,3449143),(823,3514655),(824,3547451),(828,9298145403734670573727),(829,16174710886),(831,1080987069696835665),(832,3350805),(835,828754701017391134),(836,129207314800841),(837,3514649),(839,1008919575893114911),(840,3416349),(841,3547421),(842,3383583),(845,30225248653401504820248600),(846,481918149437284378),(852,247614002861602096447494873094),(853,13097638680886774136866),(856,3186987),(858,11585037196439035723823),(859,67707889075196122982776854),(860,4612167953620597448730),(861,3481903),(862,3547439),(863,3186995),(865,1053944571010342955),(866,4243237584543737692202),(867,8634004031248475471914),(868,93698577108170782976466999),(869,3547447),(874,3350841),(875,70729023154203670889316390),(876,14698438810),(877,896339316432751875460639875102),(878,34760565286481620881547311),(879,132505043869801),(880,13355966599),(883,711649014735487006),(884,132506252443793),(885,108207494769468566795665455),(887,14647165200672710262850),(889,80273610948710),(891,594278926303777227467062198304),(894,1080944184179867760),(901,3481935),(902,3514703),(903,111829881547431942942285874),(906,8633787881006215995425),(907,4243233054552609906714),(908,3449175),(910,3514711),(914,2028466291749516060052333485178886),(916,3514715),(917,1008910232930467870),(920,702641815480746012),(925,309519165923789306371334471709),(926,1053922586415644778),(928,6641584557036958638097),(932,3449191),(933,7181492323),(937,10551929453568162258970),(940,6644457523),(944,1058466873409265803),(951,13355924648408021327914),(954,3449203),(955,35063091916325800731099158),(960,4612122917624927993888),(962,123708951339206),(970,129207784169611),(976,65892213201735360400973840),(979,139103322202320),(984,1558330689396105290),(996,98967322034200),(997,134155989614745),(1000,1695939),(1002,106390084321065885076414496),(1015,103366509625398),(1020,856725237389638826925274611738),(1051,12416393270),(1057,927821796849270862),(1058,14161445043),(1059,282280555275775397087943393298),(1061,981864992377716826),(1065,13577312604388663763017),(1071,193138595101796551330933850118),(1073,138550546071676),(1075,711654512695566364),(1078,128656753508523),(1079,12987016787981905428497),(1080,1139544862251368636),(1106,837753100084912186),(1120,539779337260333621221463228444),(1134,13651644576718465384498),(1144,16980074672),(1146,24832065637),(1147,704545),(1189,10604445719),(1190,12322934001327489499206),(1196,129206509478033),(1197,120409074057373),(1198,8264979067335235330075),(1199,981886980193509403),(1200,2028404386284037923462673126735878),(1205,34155733482338971839356953),(1206,1080943082252017745),(1207,8855148803293056737310),(1208,1008893188151312417),(1209,3481959),(1211,11745411217),(1213,13356379571894910541922),(1216,1008893187614048303),(1217,4612194984016132833342),(1218,3547423),(1220,11142297321521979711530),(1221,13893156945),(1224,13960339527),(1225,1302675),(1226,10671562887),(1228,123708951281809),(1231,1139543212648317130),(1234,113253321924639),(1236,1139513522008596634),(1237,80273610948694),(1238,851267201528725534),(1239,3514721),(1241,114861530230040104836759632),(1242,851272699154243614),(1245,3416379),(1248,1134987379708313724),(1249,1008886590141939808),(1250,837749804301860922),(1252,623994324019852036692283375754),(1255,132505044336785),(1258,1139531116141191322),(1259,93694961032858202682998803),(1262,95667175940150),(1264,1053962723153666195),(1265,128102769434758),(1266,1053958323832209555),(1267,14765744323),(1272,26296202859679909463449626),(1274,80273610948662),(1276,7890565457472423925014783756255249),(1277,123615100291544634567647238),(1278,3416445),(1280,96768768680071),(1281,12550660235),(1282,1013394037120024630),(1283,71032730812578761746538634),(1285,14315123807345938333762),(1286,87421711753363),(1288,102815008759955),(1290,139100771729562),(1292,842260551895662682),(1293,132503769120943),(1297,9002983986654507769990),(1298,3416411),(1299,8855274878243026100282),(1300,123157383282784),(1303,927840490560405648),(1304,4612194984014522073136),(1305,995414277253963912),(1306,7600716163088030679087),(1307,981847947531182163),(1308,8633787858466026315806),(1309,8043618172539943247899),(1310,1053965465825337440),(1311,8265123215508995563547),(1313,837756402579324955),(1315,1135030266030686301),(1318,282270278373146871828672757766),(1320,1507389),(1321,132502963200105),(1322,119852807610407),(1325,227),(1326,1135011022429954204),(1327,14698373279),(1329,102816753819802),(1330,1053944579131490442),(1331,123314123386405015691821122),(1332,120960977551443),(1334,14020088508102268911676),(1335,1630414672786972770),(1336,10201784459),(1337,14698143901),(1339,9298244482926741102748),(1347,13208332681418425950255),(1348,129207784136843),(1349,129207784259693),(1350,129207314800838),(1352,67707889381477186628796509),(1354,139100771729578),(1355,7969822199492084179094),(1356,8458391268877788209022059355234330),(1361,12765583798203610259485),(1364,990912328639144083),(1365,1135030815786868892),(1366,3481963),(1367,122407096840658888262115334),(1370,1053944579131490459),(1371,990912328639144093),(1372,11585073225236054728730),(1373,896306371543924372040243961903),(1374,3416427),(1377,11208482951),(1379,16175079631),(1387,117570471175457090184601610),(1389,1000293334364073784938147889181),(1390,37782879876059936313393181),(1393,1482928),(1394,4612208498113751007292),(1395,14698143883),(1396,15101264077),(1397,10671579283),(1398,8892267491218355896350),(1399,14698143891),(1400,15101296841),(1402,1008908031960940577),(1403,16174719121),(1404,123709555286161),(1406,113260302041135),(1408,8633792385158283837546),(1411,95667175735327),(1412,11745443985),(1413,120410617782426),(1416,123709823754385),(1419,1302555),(1421,2028466290842674116885172300431366),(1425,132506990739625),(1426,13356005721448725102666),(1427,104576695564619044209549341),(1430,10551803340134145040406),(1431,711654513233231905),(1432,986403780672577695),(1433,12765709902292852490266),(1436,262466865186225991416331452422),(1437,12987070831177098764368),(1438,12987016787981905813536),(1439,12550660253),(1442,13577312604388730871887),(1443,12349415569),(1444,16980050077),(1448,129207784661197),(1449,886441239347285044675279118434),(1450,12550865053),(1452,102816485294234),(1453,1441849),(1455,12080971830),(1457,113813010128967),(1459,120409073991837),(1462,16174940329),(1464,12617908281),(1467,130307229155533),(1469,129206576603275),(1470,13892198475),(1473,94904624852840169098043423),(1474,129207717552333),(1475,1302551),(1476,856720400505552597449374777372),(1478,47153494062834282639663137),(1480,891425031278863905493223014470),(1482,1540249),(1483,11437373169657520209951),(1485,113259361779743),(1486,132502896590993),(1487,11811659833),(1488,130306826453197),(1490,102816283861146),(1491,103365435662481),(1493,10671595659),(1494,100949475365906288218857546),(1497,120407194804371),(1500,11745443974),(1501,10670530583),(1504,107214464753839),(1507,990912328639324365),(1509,1441853),(1512,702645114417979425),(1515,120407193993244),(1517,32039412254177977467813894),(1521,9298240006267967471818),(1522,102816082509963),(1524,8117486230120816607376),(1525,277331515939597768003812868140),(1526,109413152407687),(1527,269902967976462551764787347462),(1528,1080965077316993168),(1529,132502896558225),(1531,9335151511563212128460),(1532,8855491084563197567006),(1534,1053962173465280650),(1535,1441945),(1536,76171182131347190535807180),(1537,128657693171867),(1539,138554573152426),(1540,9298240005718076661856),(1541,1612416773058781282),(1543,139104060407965),(1544,139102986149997),(1545,1612416766616059942),(1546,16174776465),(1547,8670987648019868237962),(1548,104576326557677776622018591),(1551,16443482301),(1554,499769),(1555,1504253408134668358),(1556,8296332496021207130562548075782162),(1559,123709823770769),(1561,222108463186019),(1562,1085496717980950733),(1563,16174743697),(1564,1630361895557636173),(1565,139100771664026),(1567,102815746965650),(1569,9298240006267967594703),(1572,2028466291749516073565333940879391),(1573,129207314809039),(1577,8043483027159472398353),(1579,1433769),(1580,11342651537),(1581,9298240006267967611082),(1582,454634856505789181738788928763192979030086),(1583,13355924648406880313355),(1584,121510531637384),(1585,8265123242997524987979),(1588,12147990681),(1590,127557845844085),(1591,129205167054982),(1593,9298244509318241714379),(1595,12349513885),(1596,53332287078425),(1597,8670987639222433071242),(1598,103915124400182),(1599,109411608748178),(1600,103366643761299),(1601,66498447057536491931697290),(1602,94905289007702009469853725),(1605,132506990543023),(1606,11745443879),(1607,1008893188419747873),(1609,11437499272096421175334),(1610,16443138194),(1612,896344759624742161511382515786),(1614,27586958531725566733702461551460960173513735553030),(1616,16174669994),(1619,2089335797133173826439968242941962),(1620,8855274904080005603375),(1621,111829918476942290041921591),(1624,1053944579198673031),(1625,1008919575893114927),(1629,123151745146919),(1630,11585118260682304167978),(1632,1008919576832639023),(1633,8634067138824709456076),(1634,7600896314770914394139),(1637,8855274911783164182555),(1638,12987070831177165439005),(1639,96768768532615),(1640,1135039063265132714),(1641,163425616307353245215308726278),(1645,98967322083358),(1647,1441961),(1650,8633778867209890963487),(1651,13356040359),(1652,102266662355002),(1653,12416573609),(1654,102816753819818),(1656,1080977166776803345),(1657,1135026963334570077),(1659,123709017530457),(1662,8264979100320718872634),(1664,224308023312483),(1666,8892123369431062618246),(1667,10537279590),(1669,8855148803289835233310),(1672,113259361779759),(1674,1058448728514551943),(1676,107212048482320),(1679,128650578780214),(1682,1532085),(1684,13355929156955920621615),(1685,9298167939323516395550),(1686,120410617364555),(1687,8892141388778314014750),(1688,4612122911575868964893),(1690,284752505349182113926925770781),(1691,1080981022584717456),(1692,8080547694432385982598),(1693,9298212975317508284491),(1694,927825092632322126),(1695,1053965468308422745),(1698,11437373169657520111647),(1699,1085466478122352670),(1700,1085491219281461295),(1701,12416434206),(1702,1053955572166901807),(1703,1085495068646301872),(1704,1135039612953428137),(1706,12550643865),(1707,132503232192566),(1708,1080977166776803382),(1714,927828390495969310),(1717,8855279415932480438384),(1718,128654941421674),(1720,113261778632782),(1721,113254932537383),(1724,227808473316451472254693490710),(1726,708167595791297905581151739926),(1727,10200801303),(1728,11745435801),(1729,98967321968656),(1730,12080971878),(1731,1053929183887835183),(1732,1630433370859986986),(1733,981871589849776175),(1734,13651108582381641228307),(1737,132506722099345),(1738,986401578762747932),(1744,1819518574713471015),(1745,10671562899),(1746,1053900590612340775),(1747,109412398870107956040917039),(1748,12617900177),(1749,1053962719999500394),(1750,37783101309046415067316241),(1752,12987070831177367224352),(1754,11585348008035310067762),(1755,13208805619304965660710),(1756,123315045737123898500644930),(1758,103367400792108542871592982),(1761,106390084321065885076029457),(1763,117570471193471488694116358),(1764,1085496717913841871),(1765,109412398870107956041179215),(1766,4612194984015730008106),(1767,916146359275120907338318757918),(1768,123709555335313),(1769,12765664862997775466522),(1771,981886984019738776),(1772,1053962173465092266),(1775,123709756661965),(1776,1482909),(1777,12765583798204147130397),(1779,1135011022429880476),(1782,8855364983771751915550),(1787,93693780387187691532574747),(1799,14942159963120948469778),(1802,1134993977180651567),(1805,927843789497827386),(1806,1053955569616281631),(1807,108202661326189092844003375),(1808,1080950781652107311),(1812,7600869298667151614023),(1813,104576695600647841765384221),(1815,132505044066449),(1816,113260301303855),(1817,79167991635984),(1821,927827294809350172),(1824,4169401058206027333664),(1825,1080977170870698031),(1828,86445059002895919177580576),(1829,927843788423381039),(1831,8043618171438351753274),(1832,119852807479319),(1835,981886976972283931),(1837,896344759624742151614636867626),(1839,98967322066972),(1840,711647911263723550),(1841,959367886237016214),(1842,131953476305008),(1843,111829881506892948957519927),(1844,9298212975316300472413),(1845,122407096840672632358789126),(1847,2332724718724998253256490438705158),(1849,981868287690530839),(1850,6862891410292029530143),(1851,108203104088588605979025455),(1854,10551974491763392094230),(1855,1139544862251368629),(1858,846816880928945627130434871318),(1860,16980025497),(1862,1134993977180651599),(1863,7600770206280807202849),(1865,119858848399450),(1866,6641584554842230366239),(1868,1080977167783485511),(1869,8043492068451037167649),(1871,1384593),(1872,711652313672720417),(1874,9298240005716868702286),(1876,76170370100764090078830625),(1877,12617949360),(1879,113256543150111),(1880,9335137998015013798062),(1882,2028471242300489109506482273075206),(1884,9298140900131283918875),(1886,936857584748593199),(1889,8265123232005697019962),(1890,1053934682318774378),(1891,1085496165405638672),(1896,1414234198319259698),(1897,113259362172975),(1898,8855446057364291846193),(1900,1008910231655391328),(1904,8855274888140710928435),(1906,12987016787981636984849),(1907,981870487519322139),(1908,113259362172959),(1909,8043708259925788049435),(1911,837748700830187551),(1913,1053944579131260967),(1914,981871590654828571),(1916,139103926231197),(1918,103366442426513),(1919,76171182131329593450250374),(1920,9298240006267967332527),(1921,932341339932147846),(1922,842260551895662620),(1924,1139531116342124698),(1926,203417369329699),(1932,109412029908202684592807978),(1933,132505043869767),(1935,113262785183791),(1938,7342856270845887489854323978526750),(1939,11437814574651831443511),(1940,131948911910951),(1943,7674764354758795935880),(1948,792726998207676433),(1950,9298244509318241714383),(1953,986395533261389980),(1960,765668565663014951),(1963,1098997070361600184),(1964,12765664863547799822362),(1965,103371201285295322297516054),(1967,8707921672962785812686),(1971,199018785882147),(1972,102816082534545),(1973,1085497266461343889),(1978,8855419042361449373723),(1980,16980074649),(1984,846853145309220564801958363154),(1990,37783101309056311812931632),(1992,1008893188150968353),(1996,12349464721),(1997,96217670443142),(1998,12618009843414642122777),(1999,927843789497942160),(2001,702611573272993819),(2004,12618036865563303231567),(2005,1008905832937685025),(2007,86868264411159),(2008,55497419007054343473973257905663180870),(2010,13651671607113128214578),(2011,1612345298024603689),(2012,1053944575104409658),(2013,91277847448039477437923375),(2014,1058466322848080019),(2016,11745304721),(2017,837765748226474000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60407781bd0575 0x23f441588eb0fc6 0x42400f40ef9236 0xbda084c0331c86) (w 0x3b441a1410f861e 0x424403412584b6 0x143c33782d71cfa 0x374077891b0a96)) (q (w 0x2c459829301a2 0x20ac47e80fd0052 0x145c005c8990066 0x376259847e81a3) (w 0x18ba077c0330a15 0x13742a641098066 0x17b406e856a8303 0x6ce1bb878481bb))) (q (q (w 0x18740ffc0330b09 0x95e019825684b7 0xb4a0d3c033034d 0xcc16a429f8066) (w 0x88e07182228597 0x14fa169c0330f01 0xcc29342d58066 0x11fe019854485ff)) (q (w 0x154a247c0330a8d 0xcc2af44b38066 0x142e071865e8997 0x198a000c0e30001) (w 0x38c332450f81c6 0x149e07186ee8a2f 0x282a1b0c0e306c1 0x38c32c453f81c6)))) (q (q (q (w 0x151e071865c8a8b 0x14d22a5c0e31851 0xcc0c8453581c6 0x7e019801e8323) (w 0x27ea2a9c0e3155d 0x38c669455f81c6 0x16160718ca68ac3 0x17022c9c0331305)) (q (w 0xcc2e645c18066 0x175601985d48b9b 0x34a294c0330a51 0x38c5f540d381c6) (w 0xcc0718c9c8bdb 0x182e0718db88be7 0x28c230ac0331b59 0x38c707461f8066))) (q (q (w 0x18be0718ad68c57 0x371a319c0e312c1 0xcc2ee463781c6 0x16fe07185be8bbb) (w 0x148a2efc0330bbd 0x38c27545238066 0x55e071815689d7 0x1782129c03304a5)) (q (w 0x38c52645e18066 0x17de01985f68c83 0x3902327c0e31cd5 0x38c06a46598066) (w 0x1896019862481ab 0x35f2314c0330c51 0xcc79c465d8066 0x129607184a48cbf))))) (q (q (q (q (w 0x2b9231ac0330c69 0x38c53346638066 0x18e601986388ccb 0x34c231dc0e30c75) (w 0xcc326466d8066 0xd601980348c9b 0x13ba328c0330ca1 0x38c42f44ef8066)) (q (w 0x35e01980d68ce7 0x195a32ac0330ca9 0xcc33346578066 0x1a0e0198d788ccf) (w 0x150a342c03313ad 0xcc7a8454381c6 0xcd601983348d1b 0x27e2351c0330d6d))) (q (q (w 0xcc18d46a581c6 0x14e01980528637 0xada134c03304d1 0xcc1cf42b78066) (w 0xcc7c6439f81c6 0xf6019803c8d4f 0x62e07180330315 0x3a21c4c0e30711)) (q (w 0xcc1a040e981c6 0x63e019818e8683 0x2b2147c0e3051d 0xcc06440ad8066) (w 0x30e01980c28193 0x9ea1fcc03307f1 0xcc1b1427b8066 0x184e019861286c7)))) (q (q (q (w 0x1bda093c033024d 0xcc1d546ad8066 0x1ade01986c48757 0xa82362c0330dad) (w 0xcc36e42a18066 0x36e01980da8d9f 0xe5a065c0330195 0xcc22043978066)) (q (w 0x4fe071813e8883 0x2ee07180330175 0xad2071c033069d 0xcc08042b58066) (w 0xce01985208203 0x6c21a7c4a90f11 0x1b2c14f43418682 0x226400f8f290496))) (q (q (w 0x1b5e0ce8a3a8a43 0x2fa21fc58d087d 0x17242d940bf865a 0x18ee0dc863a8b93) (w 0x18a230bc19d0c2d 0xa5c091462985de 0x187e20a861e8dbb 0x1ea21e7c3cf0895)) (q (w 0x112e44c888f10de 0x20843f4866d105d 0x1eec38b87aa8ddb 0x1bbe00f8079160e) (w 0x16542b0c2470ac1 0x12ca378c3b70ede 0x199237ac06112e6 0x3dc246854b184e)))))) (q (q (q (q (q (w 0xd341f8833e8def 0xe3c1f18eb4867f 0x1bfe38e812a87e3 0x317a382cf5b1039) (w 0x9341fa47078776 0x71c3ef4709862e 0x1514330471b8f72 0x3a845398bd08e3f)) (q (w 0x3c0a390c7d904ee 0xac77f47239586 0x1c9e63484648057 0x1cb617082e71b05) (w 0x90239bc32b1b05 0x62c35b424198f6 0x138c5e583f48e73 0x1d1e13184a90f12))) (q (q (w 0xd9c59f851f0dd1 0xd641ad8b3106ca 0x1d365c38dbc8a3f 0x212c28f87471385) (w 0x1f4478f8a351662 0xd6c4cf89c10bbe 0x167c2d5801f03e2 0x23c228fc35903b2)) (q (w 0x7c400f85df04c6 0x76428f8be3003e 0x27d411e835906ca 0xd6412086f3043e) (w 0x22ea11ec1d903aa 0x2c6a120c1d50fa2 0xcdc16a84a1093e 0x1c741be819108b2)))) (q (q (q (w 0x18c219bc12b0e52 0x18c4014451f962e 0xa46de89aa8e8f 0x904095871d1096) (w 0x8f23a8cb870de6 0x1b9c03d87ad03fa 0x1d4612081d50ea2 0x1b9c03d81fd0f59)) (q (w 0x8f60ea823d0482 0x27d20f0c1e10db1 0x87c36c81350e8e 0xd6c11e8b31138a) (w 0x8f60ea875106b2 0x57c2f183190e61 0x14247a14241826a 0x87c28f46e793ce))) (q (q (w 0x1cc677088988a3f 0xe223a3c0130479 0x102400e83910a8a 0xe26040814b097e) (w 0x183a081c5470205 0x39d440a4751861e 0x324c08982ca8eaf 0x3e6400f41138526)) (q (w 0x1a1e74f86868eb7 0xa4c3078c250b85 0x1a1e6a586868ebb 0x18ca0d1c1a30075) (w 0xbe42f18221044e 0x2c223afc24b0ce2 0x3c0098009047a 0x1d9676c83428ec7))))) (q (q (q (q (w 0x1be23b4ccbb0541 0x2d6c168476b8a8e 0x336c0dc8a288edb 0x68c00f476f9cbe) (w 0x1c00680148ee3 0xe65a48038802b 0x183a3b9cb9d003d 0x80c34d47799dea)) (q (w 0x1d4609a87508efb 0x133e02d84cf07b1 0x4160d481051601 0x4140ad81590e79) (w 0x31646b64105932a 0x2e9c762415b8656 0x184c014415b82b6 0x6f44148a731216))) (q (q (w 0x34fc47b889701e2 0x56e0ad87e10a6e 0x10ac2378a731cd1 0xcac6b68331127a) (w 0x2d2409589af068e 0x6fc41481c70fc2 0x12aa0d4c15b0f76 0x3b14187821718da)) (q (w 0x127429d8bff068e 0x1f845a489410352 0x1eec24789fd038e 0x71c3f082eb02b6) (w 0x35b20adc15b0f76 0x6a674481c1168e 0x11bc0d58429070d 0x16dc29189af08e2)))) (q (q (q (w 0xb0400f812b0c4a 0x1394492893d05fe 0xc640238dab1216 0x70c3f081a91282) (w 0x201438a81c50f76 0x5ac458811f02b6 0x6bc0d8813500aa 0x1f840e287bb0e2a)) (q (w 0x1560ad88050386 0x15408fcda30e79 0x1c540e187e1132a 0xb9202ac15b100a) (w 0xcd46b6857f058e 0x30dc1318347127a 0x14f41758bff1d3e 0x1eec3f08055093a))) (q (q (w 0x56c40281c50386 0x242c27285d500ab 0x2844501873c82b7 0x17b430841ab932a) (w 0xe1c4a0841f0e12 0x139449280470352 0x242c0d588b1028e 0x1784236811f1b56)) (q (w 0x1ca44dd8aa31bc6 0x12a4095848f0f12 0x265402a815b072a 0x242c0d588b1028e) (w 0x3bc08288051b56 0x242c082880509ca 0x35b2023c0551b56 0x1cf2082c3311d12))))))) (q (q (q (q (q (q (w 0x4147348bb3079e 0x10ac474893d132a 0x15427a80ef0842 0x17a208fc0470f76) (w 0x10542d5810713c6 0x13c4308812d0266 0xd1c40282c50cda 0x1546b682e118d2)) (q (w 0x4144a08331008e 0x1274082c4a90f12 0x15d41654133823e 0x180c14989350bfa) (w 0x13e42bf86210052 0x122c1758bff04c6 0x10ac08f849d112e 0x11c3dd8133127a))) (q (q (w 0x123c11584a90ece 0x4ce47d824b0d96 0x13e432b857f18d9 0x2ffc01482630526) (w 0x41449e842b05d6 0x12a408f8767093a 0x11c3dd88970266 0x11c0d588b0808f)) (q (w 0x4f46aa8804808f 0x15422b8e690d06 0x11c414889701fa 0x23ec485802908b2) (w 0xb5c5a48804820b 0x8644f88e6909ca 0x414458829302a2 0x154485802908b2)))) (q (q (q (w 0x20a444b88fb01fa 0x1540ff4105808e 0x11c41488fb01fa 0xc42e5411f912e) (w 0xcbc0cc864507f6 0x47c09a813b100a 0x47e45880471052 0x43416583150ef9)) (q (w 0x1a644dd866b1572 0x4ec73e8d350d2e 0x215408f8509100a 0x3f40888055124a) (w 0x414023882911f6 0x41644b88b10526 0x1b4418b819f06c1 0x12aa086c2df0d36))) (q (q (w 0x434157811f8566 0x181424f8776821b 0x1284077413388aa 0xa8209ec8fb00aa) (w 0xd3c09e810d0406 0x4144a081330222 0x23ec07e88b10526 0x249444b80471052)) (q (w 0x22c414985c310aa 0x11c414889701fa 0x3f0400f413d91f6 0x2140ccc7bb02b7) (w 0x199429f855f0d4a 0x15449288550942 0x20a444b88fb01fa 0x7475a419f808e))))) (q (q (q (q (w 0x1d4a0d4c2db071e 0x20a444b8055033e 0x4cc1bc88fb008e 0x225c07e88b10526) (w 0x13b447d80471052 0x4ce0828941027a 0x26bc29981a90931 0x1d4c0a6812b0e3a)) (q (w 0x3f402a813306f2 0x2154023882911f6 0x13b444b88b1124a 0x4160828941027a) (w 0xabc0c141339aaa 0xb2c10182df0562 0x1a5c34880fd13e2 0x4f63a986990cd6))) (q (q (w 0xa2c06c8a510305 0x1a0436a813d052a 0x1d4c34b86910222 0x24f209ec2eb112e) (w 0x60e21284271d8e 0xbac0c1813d0cc9 0x33342788529093e 0x1a543998133100a)) (q (w 0x3f402a89250ea6 0x11c414889711f6 0x4ce08284571282 0x80c16f8adb023d) (w 0x47e07e8b970596 0x4f604280730331 0x21546aa880501a6 0x4cc08280471052)))) (q (q (q (w 0x66602a80ee81a7 0xc3c0c383e907e9 0xa1c145830901b2 0x143c33e86cd023e) (w 0x1b2c4fe813d0a8a 0x116c39f87350d26 0x66424f86650306 0x35544028139026e)) (q (w 0x249442a80d305d6 0x20a4088889700aa 0x115c4a088fb008e 0x11e0998135020a) (w 0x13c4402832300cd 0x4cc09a804709ba 0x11e08284571282 0xa2033c1350069))) (q (q (w 0x3bcc1654047808e 0x3e72069c24b0d96 0x13d438e84151322 0x1f8444b80550256) (w 0x14dc0238d3f11f6 0x36611085be80ab 0x34fc07886351269 0x1f8444b853711f6)) (q (w 0x11e02a88e9008e 0x7fa02ac25f003d 0x742e041058296 0x14431c41118036) (w 0xa4c165404f809e 0x47e25187c880a3 0x4ce103820304ad 0x4de07a848d0a95)))))) (q (q (q (q (q (w 0x7c470f87590595 0x22340c88894827b 0x14243fe41839112 0x6662bb801e830f) (w 0x7fa0cfc351003d 0x6a6051888d1f46 0x7402483e306a5 0x7fc077871d071e)) (q (w 0x1a8c481812b0ca2 0x6ae3098849120a 0x13d4471884107e1 0x12400e82bb01de) (w 0x4ac38e849703fe 0x18d438e88e10932 0xaec48b41c18256 0x19ca0e0c1c111ce))) (q (q (w 0x3594328401d803a 0x184c74241c18382 0x11fc0788719038f 0x129c7d441838306) (w 0x1c643858c270836 0x12cc07784f501f6 0x81e1be863508fe 0x7e60fc850f0d5d)) (q (w 0x374a10bc95d1205 0x4ac39485e117b6 0xd6411e85a88433 0x3f402842a18026) (w 0xdf4613853480a3 0x3172158cb3d083e 0x2cf420f849f0942 0x22ac3568bad06fa)))) (q (q (q (w 0xace45988af1146 0x3f441a82071111 0xca160c0fd1122 0x209c42889091f5e) (w 0x70616081c08067 0x3ed2160c3e71cdd 0x8ae247822b0e62 0x79c35b8a530de9)) (q (w 0x38ac3f842c7843e 0x5216dc0a3111a 0x1d4c3fc40118022 0xb967378362802b) (w 0x226217fce61003d 0x220c3f888970e76 0x3f444d43159112 0x4de09b86648663))) (q (q (w 0xd3e2ae85170e89 0x22321a8c25d003d 0x20d444187f10c76 0x1b021a9c88f1122) (w 0xaac05a829b0c56 0x48c34e86190537 0xd8603287f08557 0x116a18dc4150635)) (q (w 0x1aca1bcc41709da 0x143a118c2310a1e 0x18042ac8743010e 0x164426e84d508a2) (w 0x157c1bc8664871f 0x12a40ff80870e66 0x78415142bb8576 0xfc6332854287d3))))) (q (q (q (q (w 0xfee2b285671689 0x1e9a033c06703fd 0x13f421f8173017a 0x3d41ef8bda817b) (w 0x5ce00c81091832 0xf7e11285b50b2d 0xf761ee85af074d 0x2cf220bc4df0a4d)) (q (w 0x1ff220dc41f0712 0x61a180c3011e12 0x584775418789fa 0x109e07e88fe884b) (w 0x10fe2b4856708a5 0xe9e2d783e3074d 0x35b4749818f1ae1 0x229c16688b687c7))) (q (q (w 0x116e51388a288a7 0xe0402980810a89 0x63c2ea83b70a72 0x228c22d88b109ea) (w 0xe064558839115e 0x107620e84190e49 0xfc224bcc5b09ad 0xaec1bc80fb0abe)) (q (w 0xfc642c8929128a 0x18fa24cc665040d 0x180c2288bf71742 0x2182253c5fd0c02) (w 0x7340e888551b9a 0xaec1bc81368957 0x20d444e80db1ab2 0x1ccc44488911106)))) (q (q (q (w 0x4de095870d0952 0x18a416882d71f31 0xc7215dc47f0cd6 0x2e6c2a6889d15f2) (w 0x80c0e581f8863b 0x153457c847c83f3 0x1432291cb9b09db 0x7fc30b8527826a)) (q (w 0x1fda294c19d03c2 0x7a29ac8e905f6 0x3f043e645378232 0x150e6d4801e8a7b) (w 0x21643f586090f8d 0x5240fc82ca8a97 0x7a0fcc29305a2 0x31f41a3455d8a7a))) (q (q (w 0x145c680456785d6 0x2af41148f670c72 0x26ec29a4577891e 0x1d7229ac9fd144a) (w 0xd322cbc0fd0342 0x153a21bcb85086e 0xf2e1a6847d0796 0x9cc13b8fab0021)) (q (w 0x9dc0f145af8696 0x16de6348d810022 0x146e617843b0a35 0x6dc3e780dd0fe5) (w 0x37645087ab0376 0x1b5c0a888c30141 0x1ecc0508c528bd3 0x195a302c8c30bdb)))))))) (q (q (q (q (q (q (q (w 0x12c423e46178c06 0x113231dc4ed0ae2 0x33a231fc54f15e2 0x1f3c3f98d8118d2) (w 0x4920dbc1bb036e 0x79c0d1801f04f2 0x19ac33882d700a2 0x3f423f824b0b86)) (q (w 0x6ee01d829311ee 0x8560a88215042d 0x12ac471839f11dd 0x19f60ce8e430116) (w 0xb2c16b81e70249 0x19c423f866b0b86 0x316467441258496 0x6fc3d585c398d2))) (q (q (w 0x3742340c75704b2 0x6747cf4683893a 0x19f633e8e1c8d23 0x2272349ca6d116d) (w 0x225c44c86c31b9a 0x11c48c46959a3e 0x2484147893a808f 0x1c5c6fb81cb03e2)) (q (w 0x11fc33586950526 0x1a662848c0e8d2b 0x10c479783a30819 0x33428083690a0a) (w 0x16ac1d787a90d32 0x347c35b859b00f2 0x123c55e8229112a 0xf3c0ce86950dce)))) (q (q (q (w 0x200c2e5869886d3 0x4d409d81f113aa 0xda414987171bee 0x11c34a847f0cd6) (w 0x37dc0458d7286d3 0x269414987170747 0x11c23f866b06d2 0xc7c28786e486d3)) (q (w 0x21403f80b5051a 0x18645c1869d049a 0x223472b86b702f6 0x8a444a883506a6) (w 0x2d60d1824b0ce2 0x2e0c218ca551bed 0xda405a82930e2e 0x19ac33886950c46))) (q (q (w 0x2d6023847f0496 0x24ea1b4c01f1136 0x24c21cfc921073e 0xb2c1788633087e) (w 0x3eec0f8826b04ce 0xbc60a684ab073e 0x32f436984a305bd 0x251431580350266)) (q (w 0xbc442c891b0a42 0x12a43c480470452 0x19c435e847f0cd6 0x52409a80fd0496) (w 0x4ac33780850ea6 0x362426b42f1803e 0x18ca21fc5090d32 0x332c133c26b04ce))))) (q (q (q (q (w 0x1ffc7dd81f10596 0x214178843f1006 0x1d4c5968135029a 0x8a40ce836901fa) (w 0x19bc00f805f008e 0x1af423f866b0256 0x9ae2478abd0496 0xa7a178c39f126d)) (q (w 0x3eec0f8826316e2 0x73c18782f106d3 0x19ac0d081230d3a 0xec12586bd08fe) (w 0x3e041af83be85e3 0x1c4438086f90aee 0x4285854706d2 0x1fc0e78291061e))) (q (q (w 0x22c091869d010a 0x9ac01d80fd0342 0x92c38e866b0d7a 0x12ec02f812b08fe) (w 0x600f80b5008e 0x395c44688350555 0x400f80b5008e 0xaae3a988fe84d7)) (q (w 0x24146fb808504cd 0x5347ba8fbb03e2 0x11fc335895f02a2 0x19bc155824b0d7a) (w 0x2d4023826b0256 0xc7a000c001003e 0x156c0dc8d290b62 0x1d0c3728917126e)))) (q (q (q (w 0x2af4311862b06d2 0xa44187866b0d7a 0x123c17881cf0512 0x48c34e847f0496) (w 0x23dc01d81a101fa 0x11c00f80b50002 0x29b422884d88003 0xbd417983af0c02)) (q (w 0x225468f83f9164a 0x2264023889b026a 0x11fc3ba84a90f12 0x2d644e848f157a) (w 0x6e62098bed1771 0x2e6c1bc80e90a79 0xebc0dc888901b6 0xfe4592821f045a))) (q (q (w 0x408c80471a3e 0x226441a8891112a 0x123c55e84a90e66 0x2d40ff889b0032) (w 0x195c44d40b5913a 0x190c22882f50c06 0x14241978f09087e 0x2af409a813b0fe2)) (q (w 0x1994077426b891e 0x134322851709ba 0x17742d583e1061e 0x812179c6b70bc6) (w 0xbe430085fd08aa 0x19941768672840b 0x1bd41ee82010932 0x81414686610b06)))))) (q (q (q (q (q (w 0x8942a285170ef6 0x1d9c07a82f3045a 0x19c423f87750952 0x188c2478abd0496) (w 0x347c02f81ff0032 0x20d44488895049e 0x11c05a826b1136 0x2d644c80010232)) (q (w 0x46444e84ef1115 0x80605a888d0002 0x1f3463484650691 0x1ea4772806d01d2) (w 0x64100832f1b52 0xd4c30c85e10e66 0x224400081190952 0x395c4468899106a))) (q (q (w 0x11c422f406d816a 0x155c05ac6010bfa 0x3e42af871311f2 0x54423f877501fa) (w 0x80625582930292 0x36842d882250d6d 0x143c0fc85570bfa 0x80416882cb0036)) (q (w 0x1dd4335824f0956 0xa4c0a4814d08fe 0x17f42ff805e83f3 0x21644a2855707be) (w 0x19ac14981f9126e 0x123c55e847f0eea 0x11c0148149029a 0x23a0fcc06d0002)))) (q (q (q (w 0x19dc3058b3d10de 0x17a047c50b0a2e 0x19bc0fc82018ea6 0x172a0fcc06d0256) (w 0x142434c84d707de 0x4d40ce8a43040b 0x174c2ff802284d7 0x175459e822507ca)) (q (w 0xebc26e859b0b2a 0x136c26a87eb071a 0x15a42388f0907ee 0x155c30085fd08a2) (w 0x19ac25487330526 0x2af423f87750e92 0x15cc1d34023891e 0x21bc7c084f71872))) (q (q (w 0x157c33987130e5e 0x1c7425487670e66 0x4ec2478abd0256 0x54405d8149029a) (w 0x15f43ac8362844b 0x19ac0fa83830596 0x1faa176c47f0e92 0x892179c1cd087e)) (q (w 0x3f401a82ed093e 0x534311802300be 0xbcc0ce86e70292 0x123c55e81350276) (w 0x8c1028cca8047 0x4d4127819d04d6 0x23043a58c388047 0x11cc32285ab10a6))))) (q (q (q (q (w 0x1ecc4378ee509ba 0x3dd436b832f1b52 0x4ec0a8802312be 0x2af425487670e66) (w 0x7e41008623091e 0x11c036812b0cde 0x1d72011c0010232 0xb8c3e4403581fa)) (q (w 0x6742d782eb05d2 0x8c08c81bd00db 0xe3c59e40018002 0xa4c24b83cd11ce) (w 0x5240a6813514b6 0x12a4399893710a2 0x185a011c47f0eea 0x3c240fcc64308a2))) (q (q (w 0xa4c011832f0a12 0x67452181350052 0x448b895f112a 0x238c250808e8047) (w 0x7040e5801b11de 0x67402f8051175a 0x8c0a4814d049e 0x4ac38685a50e66)) (q (w 0xf341d7847f0cd6 0x452d8135092e 0x23ac1f888fc8383 0x424b83cd0382) (w 0x16943998a5b026a 0x128400d808e8383 0x17c72881ab00a2 0x3dd475c8849120a)))) (q (q (q (w 0x5340a8824f0382 0x19ac2d287330292 0xe4404741c188fe 0x222406d8087129a) (w 0x227424b83af079a 0x224441a88991cae 0x4ac399870d0382 0x41278a5b0b4a)) (q (w 0xa40a4814d026a 0x1b3415382de8383 0x128c12f863708ca 0x79c0e5801b0406) (w 0x3f40288b9700ce 0x11fc335829300be 0x135c1e68b9a80a3 0x1fc419785091b52))) (q (q (w 0x70409d813500a2 0xb9c73940518002 0xb5c16182d11d26 0x10ac437812709ba) (w 0x1b5c1978da90f66 0x544028888d1eea 0x11fc33584a90e66 0x324a028c0290382)) (q (w 0x18dc33082d703da 0x21c18783170686 0x238465e82f704ee 0x33441e6821f0d1e) (w 0x244c09a891f092e 0x19e4478293109a 0x61c180832f03f1 0x4d452d829300ce))))))) (q (q (q (q (q (q (w 0x19ac09d87fd111e 0x19e125867108fe 0x3f405d809311c1 0x213410b806700be) (w 0x402888c5111e 0x8e0118151026a 0x73402582450461 0x64307863101e6)) (q (w 0x222c621813680a3 0x8c0ff805114b6 0x19e0008591049e 0x3f04344844f1895) (w 0x222c158894b1112 0x20d444c806703ee 0x1c3438e8051112a 0x169409581ff0e66))) (q (q (w 0x93c2c8819d14b6 0x19e25d80230002 0x7fc093c33100bd 0x7fa033c02300ce) (w 0x19c44781378792 0x14444540678046 0x61e2c8824f03fe 0x61c07a83370431)) (q (w 0x224441a888f111a 0x7fc00c8051112a 0x8c12780010b22 0xb2a011c02900ce) (w 0xe8a028c08b1ae6 0xa4c0008a5b0312 0x8c00f847f0cd6 0xd0c0ef8d7080cf)))) (q (q (q (w 0xc3c6498ba705ae 0x183c6b987d30f5e 0x3b4033808b00f2 0x7c000818900a2) (w 0x296c011847f0cd6 0x54421840678526 0xa4c23f866b003e 0x19bc0338201030f)) (q (w 0x2622033c0230256 0x23ac0e0c2f504ce 0x24c02888e711c6 0x1b64213808b010a) (w 0x11fc3358135029a 0x19bc155824b0d7a 0x2140e041df8256 0x295448281a50596))) (q (q (w 0x5440a6895f1eea 0x92c35e847f0cd6 0x7460e8834e8383 0x19c0ef81c10555) (w 0x4ac337801f0002 0x62471840678046 0x7c0e0c19d1cae 0x22340b9888a83bf)) (q (w 0x22c0ff88890312 0x296c095872903be 0x226c41a801f0b22 0x8e000802300ce) (w 0x1cdc00880690235 0x9cc13b8721191e 0xd2008c03b024a 0xf4c5a88011026a))))) (q (q (q (q (w 0x6fc47b80fd033a 0xec1498a5b037a 0x401180290ee2 0x9dc621868e8023) (w 0x7c16b812505b2 0x296c14981a305a2 0x19ac01d88f701fa 0x4008891d08fe)) (q (w 0x9dc10a40018046 0x68c00f8035024a 0xec47b80fd0526 0xa7a000c0230002) (w 0x87c0f385e3173e 0x11fc335825d04be 0x8e12485f28023 0x1f7a000c0010051))) (q (q (w 0x2d42ab8a430c12 0x3b42a5855f0e26 0x17440ce80fd01f2 0x5240a8813b0526) (w 0x1a619482ca80cf 0x11fc335877500ce 0x11c033c29304f2 0x87c2bd40b58002)) (q (w 0xa4c05a825d0237 0x84205ac00104f2 0x9e472b8b9b079e 0xe4c24686a88293) (w 0x18427a846b07c2 0x101435b86390b82 0x45c10f81e7082a 0x645cd825d04be)))) (q (q (q (w 0x1d240a481ff00f6 0x224468f87a908fe 0x11c05a8895110e 0x2d6014800104f2) (w 0xa4c033811b1739 0x46e52986b680cf 0x22545f982c71739 0x30da033c27900ce)) (q (w 0x79c0a4c29f05ae 0x109c23f866b17e6 0x405a80671136 0x10fc49d4067808e) (w 0x7c44908a43051e 0x5446fb81cb14aa 0x67438b8293026a 0x2af423f866b0452))) (q (q (w 0x7c01480b5891e 0xa3418985d882e7 0x38c436f8b068397 0x77e00f819d00c2) (w 0xefa074c0e90205 0x5342af87030116 0x1adc1f0883502a2 0x2222081c229112a)) (q (w 0x40c04586ef0926 0x16ac3a481df03e6 0x347c35b847f0c72 0x5cc44a801f0452) (w 0x40c0b9889a8207 0x1a7414d81fe8207 0x19c081414d8246 0x36d2033c001008e)))))) (q (q (q (q (q (w 0x9e43648a1b061e 0x11fc33580010526 0x1a2081c24b0ce2 0xa2034c47f0cd6) (w 0xcbc09441038206 0x186c1e6888882e7 0x67402f894b040e 0x4d441a8891112a)) (q (w 0x1fc430487cd18f2 0x19c44d8e570276 0x34120efc1030002 0xccc162812f004e) (w 0x286c304827914ee 0x39c4a58837186e 0x8401881ff033a 0x77c010c1030002))) (q (q (w 0x2952013c1031136 0x7c02882cb0312 0x54423f866b034a 0x19c09b829314b6) (w 0x702028c029004e 0x103a081c01f14b6 0x62421e888d00c6 0x22c03c88890f52)) (q (w 0x4ac44e87290206 0x14400f8a5b1d62 0x9e0008067004e 0x11c08c80b5003d) (w 0x3b40344051911e 0x223c13c86090fb2 0x7c0c48cc080c7 0x4ec10b87fd00c6)))) (q (q (q (w 0x223c1498a5b033a 0x18e000802700a2 0x2e9c3b240218042 0x1ff43da82d70506) (w 0xc3c18c80791926 0x11fc2eb80e30cd6 0x7c7588cbb123e 0xa4c02880630042)) (q (w 0x223c000819d14b6 0x6ec010c029004e 0x12242d740278002 0x273a028c19d04f2) (w 0x15dc3dc88e7075e 0xc3c042807f06d2 0x48c34e808b0522 0x92c33586bd0342))) (q (q (w 0x11c028801f08fe 0xec47b80fd0002 0x18e0138021037e 0x1d7a033c1a10041) (w 0xb5c7db8343061e 0xa0c342829f03a2 0x2bf447388e31ae6 0x1a623f87490cd6)) (q (w 0x2ac1d080370715 0xa0c21e8d930822 0x1d7a01bcf910f72 0x18ac2b281db0046) (w 0x73c1448fb70242 0x1a14165829f03a2 0x1fc034803703e2 0x1d2435e808b010a))))) (q (q (q (q (w 0x67423f824b0cd6 0x8e01d88f701fa 0x1644036801f00ce 0x6fc0de802700c6) (w 0x178a013c0210002 0x8a40d08369061e 0x92c00f866b0d7a 0x3f4023811908fe)) (q (w 0xde48b803b11ee 0x1da414980790045 0x16440338051003e 0xec07e8027006e) (w 0x6000802111ee 0x18e42ca82950ac1 0x135c22883af0c02 0x2cf445384dd09aa))) (q (q (w 0x22a444188a30702 0x11fc3ba84a90e66 0x3ee4459848f157a 0x445788b10222) (w 0x21bc1c984ea8043 0x145c0ab86c500c2 0x299414a81e70ce6 0x22ac25d83cf01a6)) (q (w 0x1d2425487331072 0x3ee4027824f08fe 0xffc45788b10222 0x12f426f83c08047) (w 0x1dfc339886f1b86 0x8c4538553020a 0x694088802107fe 0x22bc41c8fb9009e)))) (q (q (q (w 0x1ccc45888a91106 0x22cc23f87750952 0x8609a824f0002 0x22d2011c0011169) (w 0x220a010c0010042 0x4ac33780210402 0x1dac1c240218002 0x9e07e80f901e6)) (q (w 0x88a01bc3f90e71 0xb2c04282950516 0xdc1e4847f0cd6 0x22ac37586c50b06) (w 0x11fc3a488b11072 0xa4457888303e2 0x44598021003e 0x13e15486408043))) (q (q (w 0x67412c85c30ead 0x22a401081bf0f56 0xe0c11140218002 0x160c14a828b006e) (w 0x7c437582cb0d8a 0x220c45788391156 0x11fc3a4866b1162 0x13e027829e806f)) (q (w 0x1e42bf8d930f55 0x1460ce86eb1c96 0x79c10f811b00c1 0x7c13c825f04ba) (w 0x22c4457802900a2 0x84000847f0e92 0x1465ad829e8043 0x7c4042804f0595))))))))) (q (q (q (q (q (q (q (q (w 0x19ac0a4404f8092 0x18600f81f108fe 0x4031c3c91105 0xcac28387ce80cf) (w 0xf9c2328ee5094a 0x97c13086730a2e 0x22ac0f381f504a6 0x22a444188af1072)) (q (w 0x1a612787330002 0x2d2445b8dc31f85 0xa7c16b87331152 0x1974453810500d2) (w 0x2284049812b0cde 0x1241ff8021026a 0x19ac45984a903fe 0x19c000888308fe))) (q (q (w 0x1f3c2fb805e80d3 0x24c45388a900d2 0x7fc09a88a10042 0x17a034c0670002) (w 0x3242e187cf12d6 0x229c32e8069003e 0x22a4450819d0126 0x19bc45980230042)) (q (w 0x19c0ff81350256 0xacc02f40238002 0x228c356841b00d3 0x22ac03381ff0046) (w 0x842c888a91072 0x1c3425487331166 0x22a434080010256 0x332011c001033a)))) (q (q (q (w 0x175426e8ec3079a 0x97408b8237082a 0x22a40ce82790c12 0x3b43e780210046) (w 0x2ce2033c0011106 0x22dc2f08b3300fe 0x62475881a5114e 0x20e41ff8067003e)) (q (w 0x296c01085911152 0x3e409587290046 0x86000888301e6 0x1eac62c8ae30901) (w 0x8c450827900f6 0x228c44180ed0f9e 0x228c0b080010042 0x142010c0010042))) (q (q (w 0x220c13c825f03ce 0x8423f866b0046 0x15fc6db40218002 0x1e43d58d93087a) (w 0x8400f81f11c96 0x22bc0ce847f0e92 0x8601180011106 0x16dc07e80610f55)) (q (w 0x23dc0df875704b2 0x22bc0ce80230042 0x600088a91106 0x2614365804f034d) (w 0x24c050865c8043 0x403181ff026a 0x8e095866f1142 0x36a450082bf03c5))))) (q (q (q (q (w 0x13e0fe8f9904ee 0x22c03d801f0f56 0x3002011c0231146 0xf342cf83e916ee) (w 0x6741e681e1078a 0x2272030ca5b0002 0x1ca433885890546 0x12a4095824b0f12)) (q (w 0x1314032888d0fe2 0x8c00083c9110e 0x17a40ff406780c2 0x19c03080230002) (w 0x131429140618052 0x40ce81e10792 0x1fc42c4831c80cf 0x221c2628065111a))) (q (q (w 0x1ca433880670792 0x1694095824b0f12 0x49c03080230002 0x87c52882f680cf) (w 0xb2c16b81e704c2 0x11fc335829305a2 0xd84055c24b0ce2 0x14a40ff801f0276)) (q (w 0x1fac05d40b58002 0x12e477480cd8fee 0x4d425d80010b76 0x33472440e383fe) (w 0x4ec02f80e30a1a 0x4ac0ff866f026a 0x67400081e10976 0xaec0c340b5816a)))) (q (q (q (w 0x19c05a81ff1cae 0x17a066c02300c2 0x3bac42480bb8176 0x6740ff861912be) (w 0x19c05a80cd01c7 0x2a2011c02300c2 0x14343d5806b0892 0x4d403d827907a6)) (q (w 0x187404581ff003e 0x37240b388831146 0x30d40ce800103c2 0x35fa030c02314b6) (w 0x372403080b502ce 0x674000802303c2 0x19e50d801e80c3 0x8c035cac70001))) (q (q (w 0x1c746de805e8153 0x228c453812b00c6 0x2d60548061115e 0x3f4055842503fd) (w 0x2a4030819d00be 0x139c15b40cd816a 0x395c3f8889d0632 0x2d40668065111a)) (q (w 0x18452d805d0002 0xa82032c0230152 0x1ba205ac009001e 0x7c3d5827906fe) (w 0x19bc010865d00f6 0x228c095824b084e 0x38a010c001115e 0x1840118021084e)))))) (q (q (q (q (q (w 0x199a010c0650152 0x395c011805f007e 0x8405480610002 0x8e1ae80b48043) (w 0x1a0c30940218042 0x18647b88a701ba 0xec47b80fd0bd2 0x1843ae80010042)) (q (w 0x23dc07e8001086e 0x1eaa030c0210076 0x18d403d849d09da 0x3f400088af1146) (w 0x1882032c03b11ee 0x307c1b785c50bce 0x3e641a382730c7e 0x68c16b801f024a))) (q (q (w 0x2e14032829305a2 0xec47b80fd0002 0x84030824b0d96 0x229c6de88a28153) (w 0x2a42cb80b5915e 0x3f4030812b0e3a 0x186010803b11ee 0x2a603081710001)) (q (w 0x6ec066c6ff0169 0x3f4030806b0152 0xa4010803b11ee 0xb843a0872c8043) (w 0xea45978a331b02 0x1534574844d09fe 0x2030c19d0aa2 0x1ae0ce8afd0c76)))) (q (q (q (w 0x82054c1b70f55 0x4d464140218046 0xf24216848303fe 0x15341b683cf0a36) (w 0x38e00084ff0a9e 0x228c1e4863500bd 0x13fc2a6849d01c6 0x38e44188af0002)) (q (w 0x76c20985b114dd 0x3ee43628fb706ee 0x1eac039850f0c82 0xa7c16b82a91f32) (w 0x2e409c8a6503ce 0xf3c1e480d303fe 0x11fc3a4824b0d96 0x20e4455848f157a))) (q (q (w 0x844588883115e 0x9dc65881fc80e7 0x228c03d87ab01a7 0x22cc07187f300e6) (w 0x149c0ff40738042 0x38e00080a30792 0xf240ff8135067d 0xdc44a540f98002)) (q (w 0x3e43f88ddf165a 0x4ac337819d069a 0x3e607180730002 0x63466287eb0175) (w 0xf240ff8b2d0156 0x4ac33784bb033a 0x1ce07c80e300e6 0x3e403980d31735))))) (q (q (q (q (w 0x377c1b740738042 0x65401440ab869a 0x1b2c7cc8da904ee 0x2f1c31f40bb8ce2) (w 0x127429984510176 0x1c74125854d0a9e 0xdc403040bb8256 0x13ec27f863b165e)) (q (w 0xec05580650176 0x40ce807311ee 0x196050800080c3 0xf6000851b0079) (w 0x1fc4262813b0299 0x18c1e48835112e 0x84000834d007a 0xf6030801f00ca))) (q (q (w 0x406e81a30051 0x127429583771332 0xf447b803b069a 0x1ac030801f0002) (w 0x125201ec061003e 0x18fc24e83eb14d2 0xf2030c54d0a9e 0x252a01ec00102e2)) (q (w 0x22343f882fb140a 0x1e240318137112e 0x12a40ff87290ce2 0x840ce812b0496) (w 0xf436b83ff0002 0x6d43eb406380ca 0xfb42638b8906e2 0x14ac1bb840d075e)))) (q (q (q (w 0x3744617849d09ba 0xf436b819d0876 0x4ac39488f70076 0x21b40dc406b8002) (w 0x137400f84c7075e 0x3741fe856b05e2 0x1ac2f68b2f19ca 0xec07e812b0e52)) (q (w 0x19436b806311ee 0x8401e8001033a 0x1960cd800080c7 0x1ae00083c90145) (w 0x69c3148eef1dd5 0xf40ce806500d6 0x1ae095866f00c6 0x28ba039c0a91c35))) (q (q (w 0xa205dcd8118d2 0x2ec74d8151006a 0x23dc03280730d22 0x40ce80a300d6) (w 0x4da01ac063007a 0x19601e80350dae 0x1ae444e84e11295 0x223444487f10352)) (q (w 0x40ce8065112e 0xd436b80630042 0x1945cd406b807a 0x36a2032c06300d6) (w 0x392a035cf9914ba 0x674035801f0cfa 0x18c2dc80210076 0x1ae0008065006a))))))) (q (q (q (q (q (q (w 0x2ee6c08e89145d 0x34e46f853511dd 0x34c03d87a11d19 0x33940398f9f0176) (w 0x194247806b165e 0x840ce8063006a 0x440544021807a 0x4657e801f04f2)) (q (w 0xd601085c90001 0x18e010803f0001 0xd436b866700bd 0x401e8021158e) (w 0xfc008406380c6 0x18c47b803b01fa 0x84000819d158e 0x601e80350dae))) (q (q (w 0x2c243d640118fa2 0x8f4045807b003e 0x8600780090026 0x401080111175) (w 0x2342a386748003 0x1a1a010c0190023 0xd609a8001035e 0xf600081af1029)) (q (w 0xf404980351de9 0x3bd201ac135035e 0x9dc108403f8d0e 0x124059802080c7) (w 0x7c47dd826300a2 0xf41e78063003e 0x20a440683ff0122 0x4d40d78001104e)))) (q (q (q (w 0x92c36586bd007e 0x6bc0008035007a 0x83c6734021826a 0x9dc12f875b151a) (w 0x2a1c4134035849e 0x1d2400f81890aaa 0xd41bb800108fe 0xb477f4035951a)) (q (w 0x1a2454683f3087a 0x6c40128fbd1896 0x961e783cd006a 0x1b8c2638853082d) (w 0x168418f83af0b56 0x884157882b0b52 0x18c46498eb1043e 0x20544118a5b0c1e))) (q (q (w 0x4413801f03e2 0x1ca40bd80290c46 0x1d9c12586cb0256 0x17a01ac04f0952) (w 0x378c27280ef0916 0x4ac39480350fd2 0xd600085e1102a 0xe1c42382270c61)) (q (w 0xe54245846d016e 0x19a45998db10c4a 0xffc01a882f1a56 0x164409589af0e52) (w 0x20842f088151046 0x7c0108025103e 0x2cca01ac001009e 0xa4c014403d96fa))))) (q (q (q (q (w 0x209c0f880350596 0x7c40a824b0d96 0x5e201ac001009e 0x9f46748c7707a2) (w 0x7c414f82d70696 0x6c406280e7115e 0xfe027801f035e 0xf645b803d08a5)) (q (w 0x9412586cb007d 0x1d740144025806a 0x6c40738021004a 0xbac1a14025806a) (w 0x3eec1b482631296 0x92c36586bd104e 0x1a741878001102a 0x8401ac001102a))) (q (q (w 0xf3c031801f008e 0x262c32a403f804a 0x5b4083802d114a 0x1c5c014404f9152) (w 0x18c00f8047009e 0xfc0d781b1079e 0x3201fc0250042 0x18c6d48ceb057e)) (q (w 0x11a027c01f0eb6 0x1a4a01ac04f006a 0x33a463b832d19fa 0xa0c13e830f1166) (w 0x22ba028c34b068e 0x14416b829f03e2 0x1e2412586cb114e 0x39c02780470952)))) (q (q (q (w 0x93435540638362 0x18e42cc85630ab6 0x6c00881e9009a 0xd241b482630bbe) (w 0x73c1448291061e 0x1c5c11481230d3a 0xd40d880e700c6 0xffc000803f009e)) (q (w 0x92c33886cb0d7a 0x84048848f157a 0x16a2008c025008e 0x2054318821f14b6) (w 0x24c09a8029079a 0x322c4b7401b8002 0x16542ea85ab082a 0x136c26a83af09ba))) (q (q (w 0x11fc3ba860108a2 0x209a010c48f157a 0xa4c00f80211472 0x1752010c001102a) (w 0x4fc0be82570132 0x8a435a843f0fd2 0x92c33886bd0042 0x2034411848f157a)) (q (w 0x205414981350f46 0x2d4c4b740218002 0x11fc3a485d5082a 0x134a012c001104e) (w 0x9426e862714de 0x155c2fe860108a2 0x2af423f8775104e 0x2084000882f091e)))))) (q (q (q (q (q (w 0x440a8293008e 0x1b6c2ab809c804b 0x840124035904e 0x4d402380011042) (w 0x6e008801b0052 0x86307830f080d 0x440a801b0052 0x31fc0838f028037)) (q (w 0x7c0d889930826 0x5a47de81ac804b 0x6c463f8a8c807f 0x62401f81d9132a) (w 0xf3c1e68025049e 0x264c3918ab4804b 0x262c264403f835e 0x6c401687cf00be))) (q (q (w 0x472031c16d132a 0x19645481431daa 0x4ac4d78063035d 0x6b4793834680c7) (w 0x1c5c35a8135061e 0x18c454406b8526 0x92c33886cb00d6 0x9401f801f008e)) (q (w 0x6e00d8029079e 0x176c187812912dd 0x18e40f87e90ef2 0x7c0b980010435) (w 0x400f881500c6 0x9e45718aec80c7 0x370c166882b082a 0x26bc00f8063105e)))) (q (q (q (w 0x43d1881f0256 0x1fa426e8c1080c7 0x342c2ed85d5074a 0x12a43b3896f1056) (w 0x207c4108815064e 0xeb42f740738002 0x38406f82811a8e 0x4543e28131025a)) (q (w 0x7c40738c9305ae 0x440a88270192 0x1fa40bf808d893a 0x1624415849d082a) (w 0x20bc6e18db1059a 0x26bc394806300e6 0x92c33886cb0256 0x208440a84a90f12))) (q (q (w 0x43d1801b103e 0x101a031c0290022 0x128c02f4073865e 0x1cc4178db10127) (w 0x208400f83b90f8a 0x2a1a039c001103e 0x155c0f880998316 0x11fc3a488270db6)) (q (w 0x2034411848f157a 0x180c323409d8452 0x12f425f86570b32 0x2a62478abd09ba) (w 0x2a42ea832712dd 0xa4c35a830f0452 0x440a824b0ce2 0x2a401a882e8153))))) (q (q (q (q (w 0x8477a80730d6a 0x19c409589af0526 0x2af423f87750496 0x207c4108815091e) (w 0x18c01480470002 0x2d22010c01b0022 0x5e4667840105c6 0x18e106806f047a)) (q (w 0x3e6a01ec03d114d 0xf4031803f0006 0x6c4073875d1152 0x1ca40d78993026a) (w 0x2a2c1d240038256 0x22cc4c4842b043e 0x296c4578eb11952 0x92c35e87ab003e))) (q (q (w 0x36201ec4a90ece 0x11cc4c483a50942 0x10ac437826d0a3a 0x18e48487b3121a) (w 0xebc0318b171ba5 0x3ac402f83d118f6 0x4ac4d7872914b6 0x12a43b3824b0d7a)) (q (w 0xf43118591003e 0x2e1c3b4403d8006 0x18e4548293003e 0x169a01ec003007a) (w 0x31ec1d7805f08b2 0x114c45b841516f6 0x24ea039ca5b114e 0x7c47198f291b86)))) (q (q (q (w 0xd1c3a881ac8153 0x324c16582d701ce 0x37846c240b38526 0x2a42c485151006) (w 0x2cc0f8893b14aa 0x4ac4d7872900e6 0x1e2412586710d96 0xf4001801f0952)) (q (w 0x1ce008801b0042 0xe5c733864f1865 0x2cc0f881ef00be 0x22a44268903123e) (w 0x1b2c2c8803d00e6 0x4423f87750496 0x6c0108003003e 0x1aa40738036807b))) (q (q (w 0xf9c08884df0362 0xc465488b310de 0x1bac4578a870726 0x26bc25483ff1f72) (w 0x22ac23f87490256 0x7c03587ab114e 0x22a412586cb0ce2 0xc00f804700d6)) (q (w 0x1ce12586cb0ce2 0x15fc1bb8c730815 0x3ee437588af150e 0x114c20a842b1166) (w 0x1ac45487ab00e6 0xc00f803d008e 0x1d2412586710d96 0x8400d801108fe)))))))) (q (q (q (q (q (w 0x16401f40038052 0x11a008c1af1bb2 0xd2200dc01f00ca 0x177c13181af0622) (w 0x1bc78140218452 0x333c0d8403d9326 0x132202cc03d04f2 0x1f34206805f082a)) (q (w 0x27d44ca81b1005a 0x4409888f15de 0x347c44d402d879e 0x26bc01683af0c72) (w 0x7c36180470256 0x204c01283cf007e 0x1fc2016c0030002 0x31ec1d78aa3014a))) (q (q (w 0x440980b11106 0x39c251847a80cb 0x26540d8805f0f9a 0x223452d879500ca) (w 0x223c44d80011026 0x19609587290e3a 0xa3436784c105f9 0x1b72039c24b0ce2)) (q (w 0x1cc0ed85850c9e 0x1adc2cd85b1077a 0x2af441a88911a3e 0x22540f981eb091e) (w 0x7c36180211136 0x220c03280470022 0x226444680011026 0x1ce2b387cc80cb)))) (q (q (q (w 0x1fc46f0851516bd 0x1ca4338889d0b12 0x4ac12587891d62 0x223444184a914b6) (w 0x204c02c889b014b 0x1ca02cc0650002 0x1fc402f84a30a2a 0xc444e82d305f6)) (q (w 0x12a439486710f12 0x194447812b0496 0x220c4468059008e 0x16fa001c003005a) (w 0xcd41d282470732 0xd2c187826305ee 0x19c43118d4b068e 0x19642ea84730496))) (q (q (w 0xee404987c4805b 0x2a5c4da40598002 0x4541a3834b0f8a 0xb2c64980e705ae) (w 0xa4c02c801f03e2 0x412586cb102a 0x1d9c01686ed093a 0xa4c2d28ded0cb2)) (q (w 0x208440d88271056 0x1662c88001102a 0x4ac4d7870d00d1 0x210c5d98d3c80cb) (w 0xdf41fd8fb080d3 0x128424f841f167a 0x34f4083806880e7 0x26543f140698362))))) (q (q (q (q (w 0x1bca049c0d10dfa 0x1f7c054cbb3132a 0x128c034809300e6 0x3a7c24340698976) (w 0x1a427a867f0136 0x296c2c883d300be 0x1d9c09589af0e1a 0x3612034c0030952)) (q (w 0x3a2417586f30072 0x13743b080af1766 0x3ca40f88659167a 0x2cc034801f1ae6) (w 0x92c4d786cb00ca 0x16425d85910256 0xb5c1a040398006 0x2cc65d801f05b2))) (q (q (w 0x22a4149824b0d96 0xe600180590072 0x1662b78293021d 0x334410f805f0566) (w 0x1c3425d8a5b0b22 0x92c338812b135e 0x2ca032c0030072 0x1a637989c503e2)) (q (w 0x334410f810f0add 0xa4c125867114b6 0xe601c80651152 0x2ffc13c828305fd) (w 0x17c6b28f9d0f8a 0x208440d812b0e3a 0x2b8c33c40658002 0x2654452409b84f2)))) (q (q (q (w 0x7c44ca80ae816f 0x92c36580b70166 0x30541418de6816f 0x2de53980b701ae) (w 0x1b2c05b8aef00d1 0xc4132801f0496 0x7a05bc06515ce 0x1b2c0598cbb0136)) (q (w 0x19405b88a90496 0xe600180390062 0xa4c6f6802d0cd1 0x2054410881b1056) (w 0x12a43b385910002 0x1e5452d8c16805b 0x116c229409b8476 0xcbc62b80ac816f))) (w 0x296c60b856f065a 0xad80be 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,1008920129005109280),(3,12080971911),(5,1080984317696565360),(6,12080971915),(8,8634058125026774081695),(10,57494912166266088324134390370190745626),(13,6125867123947898896929132416598071),(14,23576673127328011427905546),(15,1425454),(16,716131168583802918),(17,1925315),(18,1058466322848366751),(19,193140409412957761349448032266),(20,114),(21,623994324019852041090195669130),(22,39881606794467365987579514625454432288),(23,8634058125025498710151),(24,2072817),(25,539789613941511135155760775200),(26,4126130629478590607025139479771821361496186910),(27,579412157679430140453152219158),(28,581899526390574853311164768288),(29,442401),(30,1058459723630895238),(31,8634008573885262585994),(32,626465367878473373971659366430),(33,1013431422864793744),(34,1540350377290588182),(35,15705309290),(39,128655343886382),(40,940902136565804965630281736250),(41,409868250168680467),(42,11812519982),(43,71636529590043332133920904),(44,11585325457051757240362),(46,9335137998015014060238),(47,86),(48,6937178363677923174638813495558231),(49,67706708870928407791927351),(50,8892339563106716074039),(51,132503769120814),(52,6288007538886820393407366830678063),(53,777520042288821534622306721839),(54,1008902526013267992),(55,15772016779),(56,31606088075224252808746638118886206336143609446406),(57,4103816289599820338179000673535831432927764512),(58,8264979098125117898785),(59,196818420490275),(70,1900474828747189706145342522880618484289024012792174665775),(71,3925101314902224063746449958468928378324992006),(73,8855423531119415263256),(76,32702481938029263378989359484063194180006952878114),(77,71032730812578761679421599),(78,4746475073787848700478581949980702),(79,11812446262),(80,123708951249053),(81,15100780598),(82,72846451583383036291342390),(83,119307481538614),(84,986375739837333606),(85,123709756661954),(86,5132031529250226352667017876684915),(87,123155503693913),(88,11745353782),(89,11437697461266552381478),(90,846816880929265396447806177302),(91,623994323392716796221335224352),(94,139103926231259),(95,16980459701),(97,623994322949904849970238595130),(101,4612212999513684181024),(102,65894058065288416805208086),(103,8855491060922825105507),(106,3122240455364267479424979806590255961794068497),(109,1080987069696376886),(114,9298172442926432616593),(116,1115169304274302409716920557152235135409668102),(117,1139539361136001198),(128,9298167869499830091808),(132,517964540790104090),(133,8670987639222432776239),(134,517249968935729370497337886444454754402328),(136,63229100089351),(137,93695994037013331371630617),(140,128657894269024),(143,6641584554842230825047),(145,481917599077490714),(149,428),(153,1360118426701742121),(155,30238717501466),(158,7261870192064704909931283600498710),(173,10268844078),(177,767590531065540951830738436121),(182,8080511661237051899962),(184,132506252435650),(186,139102986330258),(187,8043622688235004870812),(192,15101263965),(193,8043708220888427716633),(194,1139511871398879262),(196,8670987648569691291822),(199,481935193277063238),(200,4243215057748501389391),(201,132506856153263),(203,584378731273543600310272532674),(204,708172733762614003680923615263),(205,123708078530705),(207,129205166882862),(211,1288047087694594070),(213,554663028300166861996138160150),(217,123708951339079),(220,113813010899114),(227,103371201285271682865094678),(229,4612203991212367454255),(232,4206335084793312657414),(233,8458391237142673787398800298926106),(234,873792345753075846),(235,1630431714076123171),(236,124804368777350),(238,873791246241448070),(241,98967859093672),(242,13087703208),(255,17594266632214),(260,896306371617738378730550288463),(265,67705601940171652054917151),(273,264949393471234821048244518918),(277,8855491117552640090224),(279,10994520702001000833034),(281,12550791307),(285,102266259726495),(286,94018043199622),(287,8634058125024961839239),(288,4442241414983471154678693907357738),(293,432),(301,684577382077816858),(306,1974447),(308,4612194978516896579613),(314,810744150798573598),(317,4543799549295909114962583879344154),(332,11289668611578937106450),(334,132503701790865),(335,1396146674501730326),(338,12081062034),(346,41875550200192756062849800270435246112),(347,37783175028475312430604314),(348,6862891436133170233377),(352,37634949607943912820396177889016576816700924706822),(353,139102986379445),(357,1396146124410372118),(358,563003285842821152),(359,13651694059682874056754),(360,11437499272096421175318),(362,27506272499040244306853919),(364,1139533863376511072),(365,856722517306179902439814512671),(366,108202698242195238399959087),(370,19109680895793069922909884284691103750),(379,1414163272303001642),(381,940939013525403961419945697309),(386,1013431425616298014),(389,102815746990234),(394,4868357723081329061295083405885472),(397,932304503674904618),(410,62129386946608),(412,1053962173464789126),(413,5111746643766533032005462230925468),(414,7018293144695921463864569297854494),(424,11812552750),(426,113812741693515),(433,47834259308566),(437,1135041808755523740),(438,1013426478418354370),(439,123709622419650),(441,139103322112194),(442,119310703411353),(444,12987070831176561827872),(445,104576695600647841765367834),(450,12027664488512367419398),(452,454633859523945114543345161980447652306971),(459,37783175023969513712836634),(461,128656753410219),(462,986402131405193370),(466,1657386792527724592),(469,563012083009683516),(472,11745255569),(473,13893214406),(476,788216806745776158),(480,112443752373284640605765714),(481,7600873793470283235361),(483,7707939638875323974224144726057020),(484,3691241495),(485,1013430326574776514),(487,14698537099),(488,15772278923),(490,12081062056),(491,8634062630277010899082),(492,1053962173263995018),(495,13356005718149585920045),(497,70730204155712434644582470),(506,1711436585126035516),(508,4612203994514123972650),(509,1657386792058101839),(514,1085484072456282306),(516,1504246261309063238),(526,18777373906753686220848848906372595718),(535,1515655),(538,1085496716705767618),(539,1058469622188728514),(544,517967839459205205),(545,129205704024239),(549,106394327572128235501568032),(555,2072763),(557,8855364999164914704442),(560,1008919577906774112),(561,123155905986590),(562,12081045679),(563,851283145722814632),(564,12080996520),(567,1585320401323098192),(571,986399382491603098),(572,8634062628074497917066),(574,1013431426891710658),(575,420),(579,12081029288),(580,12416581807),(583,416),(584,981886984019738762),(589,1540278906820018198),(595,7505118023555179703296150748282930),(596,413),(598,15100879001),(599,981886984019738759),(601,424),(603,123709018357917),(609,1558296054712647754),(611,1558296054712582170),(613,481935743771099215),(615,1053958324973297819),(624,1139534413803233425),(633,114852565058373786857340957),(634,53332220182560),(636,1657386792259289136),(645,1787947744971800582),(648,139103322104002),(649,1013430325702254749),(650,1974441),(651,1841990940500246534),(652,927843787483856943),(653,15101190289),(655,770202955172765751),(658,12618009843415447429145),(662,12765628834750780792858),(663,12765709898993713274909),(664,856730678146176996341057290266),(667,128657893621806),(668,960673812940915499691307376719),(671,1747451636638908488),(672,100952795824878851417890895),(673,12617654318),(674,1751918947952836614),(676,1085484072321990850),(684,194620672491619),(686,79718217269272),(694,12617932971),(695,1540267),(696,123709823664273),(706,255045873156951779398740230154),(707,108816532138533191453835302),(708,940939013525403965817992208413),(710,139103322202307),(711,131957033337000),(713,563012083009781840),(722,3383355),(727,1008907483346092065),(729,132506252443842),(732,139103321997457),(733,1013430325701976209),(734,103366643843242),(736,517972787932479526),(738,123709018439874),(740,132506252230813),(742,63779392733266),(743,138554573168844),(746,53332488618016),(748,481918149437308975),(749,3579078221850168524829),(750,517972787932512298),(751,26391433527334),(752,436899196801646618),(754,8892389113699948421297),(760,34760565381070958293868591),(762,114852565067381536404766771),(770,68010121066063322184687647),(773,15053106169082507141192),(774,132503232036894),(776,14020088505352482938909),(777,517963990832963606),(778,4612194984014454849553),(783,941321049181347888),(789,1823983689890258962),(790,12986944727088460570656),(791,14351814606019314769930),(794,463919145969901590),(796,58830449360938),(797,123709756555409),(799,8855450586256848289936),(805,10671554699),(806,3948067152569081397327),(807,14942272559708702466054),(808,48384350666774),(809,871585958027008451779867836448),(812,508960090113040416),(813,13893189766),(815,96768432398353),(817,563013732679901244),(818,15052993577442018517068),(819,7600707124545580163098),(820,76170591758938245439946782),(821,3449143),(822,563003285104230429),(823,3514655),(824,3547451),(825,23575750736072334194589702),(829,16174710886),(831,1080987069696835665),(834,11437373171306787553299),(835,86871955873822),(837,3514649),(838,93465401024551),(851,4612194984015663063088),(854,72543814246066556087255072),(856,3186987),(858,11585037196439035723823),(859,517973337956999210),(860,4612167953620597448730),(861,3481903),(862,3547439),(863,3186995),(866,8633913959253377761318),(867,8634004031248475471914),(869,3547447),(880,13355966599),(884,132506252443793),(886,76170591488721168286089246),(888,60149737269758787654810196241998233606),(889,80273610948710),(891,454633859523945113938808465196839636058135),(894,1080944184179867760),(898,12618554844396401180694),(899,13355924648407215857675),(902,3514703),(903,111829881547431942942285874),(908,3449175),(909,684626315043414049),(910,3514711),(911,247603725516224686323537100806),(915,97318524395673),(916,3514715),(917,1008910232930467870),(924,20605366676720917908702815054700265506),(926,1053922586415644778),(931,107213860454534),(932,3449191),(934,103369024159636822178848847),(936,851265549442179127),(937,10551929453568162258970),(941,12349218862),(942,517946396431826966),(945,13087662225),(950,11437774022460217679894),(951,8264952085324387024929),(953,132502560841774),(954,3449203),(956,65892287042749350055206967),(970,129207784169611),(984,1558330689396105290),(997,134155989614745),(1000,1695939),(1002,106390084321065885076414496),(1015,103366509625398),(1057,927821796849270862),(1058,14161445043),(1065,13577312604388663763017),(1073,138550546071676),(1075,711654512695566364),(1080,1139544862251368636),(1134,13651644576718465384498),(1146,24832065637),(1147,704545),(1189,10604445719),(1196,129206509478033),(1197,120409074057373),(1206,1080943082252017745),(1208,1008893188151312417),(1209,3481959),(1211,11745411217),(1213,13356379571894910541922),(1216,1008893187614048303),(1218,3547423),(1226,10671562887),(1236,1139513522008596634),(1238,851267201528725534),(1239,3514721),(1241,114861530230040104836759632),(1242,851272699154243614),(1248,1134987379708313724),(1250,837749804301860922),(1252,623994324019852036692283375754),(1262,95667175940150),(1264,1053962723153666195),(1266,1053958323832209555),(1267,14765744323),(1283,71032730812578761746538634),(1286,87421711753363),(1290,139100771729562),(1292,842260551895662682),(1297,9002983986654507769990),(1298,3416411),(1300,123157383282784),(1305,995414277253963912),(1306,7600716163088030679087),(1307,981847947531182163),(1308,8633787858466026315806),(1310,1053965465825337440),(1311,8265123215508995563547),(1315,1135030266030686301),(1322,119852807610407),(1325,227),(1326,1135011022429954204),(1327,14698373279),(1329,102816753819802),(1330,1053944579131490442),(1334,14020088508102268911676),(1336,10201784459),(1337,14698143901),(1347,13208332681418425950255),(1348,129207784136843),(1352,67707889381477186628796509),(1354,139100771729578),(1356,8458391268877788209022059355234330),(1364,990912328639144083),(1365,1135030815786868892),(1366,3481963),(1371,990912328639144093),(1373,896306371543924372040243961903),(1374,3416427),(1379,16175079631),(1390,37782879876059936313393181),(1393,1482928),(1395,14698143883),(1396,15101264077),(1397,10671579283),(1398,8892267491218355896350),(1400,15101296841),(1402,1008908031960940577),(1403,16174719121),(1406,113260302041135),(1413,120410617782426),(1416,123709823754385),(1419,1302555),(1425,132506990739625),(1426,13356005721448725102666),(1427,104576695564619044209549341),(1431,711654513233231905),(1432,986403780672577695),(1437,12987070831177098764368),(1438,12987016787981905813536),(1444,16980050077),(1450,12550865053),(1452,102816485294234),(1455,12080971830),(1457,113813010128967),(1459,120409073991837),(1462,16174940329),(1470,13892198475),(1474,129207717552333),(1475,1302551),(1478,47153494062834282639663137),(1480,891425031278863905493223014470),(1482,1540249),(1490,102816283861146),(1493,10671595659),(1494,100949475365906288218857546),(1497,120407194804371),(1500,11745443974),(1501,10670530583),(1504,107214464753839),(1509,1441853),(1512,702645114417979425),(1515,120407193993244),(1521,9298240006267967471818),(1522,102816082509963),(1524,8117486230120816607376),(1527,269902967976462551764787347462),(1528,1080965077316993168),(1532,8855491084563197567006),(1534,1053962173465280650),(1535,1441945),(1537,128657693171867),(1539,138554573152426),(1540,9298240005718076661856),(1541,1612416773058781282),(1545,1612416766616059942),(1547,8670987648019868237962),(1551,16443482301),(1555,1504253408134668358),(1564,1630361895557636173),(1565,139100771664026),(1567,102815746965650),(1569,9298240006267967594703),(1572,2028466291749516073565333940879391),(1579,1433769),(1580,11342651537),(1584,121510531637384),(1585,8265123242997524987979),(1591,129205167054982),(1593,9298244509318241714379),(1600,103366643761299),(1602,94905289007702009469853725),(1606,11745443879),(1607,1008893188419747873),(1609,11437499272096421175334),(1610,16443138194),(1612,896344759624742161511382515786),(1616,16174669994),(1621,111829918476942290041921591),(1625,1008919575893114927),(1629,123151745146919),(1632,1008919576832639023),(1633,8634067138824709456076),(1638,12987070831177165439005),(1640,1135039063265132714),(1645,98967322083358),(1647,1441961),(1652,102266662355002),(1654,102816753819818),(1656,1080977166776803345),(1657,1135026963334570077),(1659,123709017530457),(1667,10537279590),(1669,8855148803289835233310),(1672,113259361779759),(1674,1058448728514551943),(1676,107212048482320),(1679,128650578780214),(1682,1532085),(1684,13355929156955920621615),(1685,9298167939323516395550),(1686,120410617364555),(1687,8892141388778314014750),(1691,1080981022584717456),(1692,8080547694432385982598),(1693,9298212975317508284491),(1698,11437373169657520111647),(1699,1085466478122352670),(1700,1085491219281461295),(1701,12416434206),(1702,1053955572166901807),(1703,1085495068646301872),(1704,1135039612953428137),(1706,12550643865),(1707,132503232192566),(1708,1080977166776803382),(1714,927828390495969310),(1717,8855279415932480438384),(1718,128654941421674),(1720,113261778632782),(1721,113254932537383),(1728,11745435801),(1729,98967321968656),(1730,12080971878),(1731,1053929183887835183),(1733,981871589849776175),(1734,13651108582381641228307),(1737,132506722099345),(1738,986401578762747932),(1746,1053900590612340775),(1747,109412398870107956040917039),(1758,103367400792108542871592982),(1765,109412398870107956041179215),(1767,916146359275120907338318757918),(1769,12765664862997775466522),(1771,981886984019738776),(1772,1053962173465092266),(1776,1482909),(1777,12765583798204147130397),(1782,8855364983771751915550),(1802,1134993977180651567),(1807,108202661326189092844003375),(1808,1080950781652107311),(1812,7600869298667151614023),(1815,132505044066449),(1816,113260301303855),(1817,79167991635984),(1821,927827294809350172),(1831,8043618171438351753274),(1832,119852807479319),(1837,896344759624742151614636867626),(1839,98967322066972),(1841,959367886237016214),(1842,131953476305008),(1843,111829881506892948957519927),(1847,2332724718724998253256490438705158),(1851,108203104088588605979025455),(1855,1139544862251368629),(1860,16980025497),(1862,1134993977180651599),(1863,7600770206280807202849),(1865,119858848399450),(1866,6641584554842230366239),(1868,1080977167783485511),(1871,1384593),(1874,9298240005716868702286),(1876,76170370100764090078830625),(1877,12617949360),(1879,113256543150111),(1886,936857584748593199),(1896,1414234198319259698),(1897,113259362172975),(1906,12987016787981636984849),(1907,981870487519322139),(1914,981871590654828571),(1916,139103926231197),(1918,103366442426513),(1919,76171182131329593450250374),(1920,9298240006267967332527),(1922,842260551895662620),(1926,203417369329699),(1932,109412029908202684592807978),(1933,132505043869767),(1935,113262785183791),(1938,7342856270845887489854323978526750),(1940,131948911910951),(1950,9298244509318241714383),(1963,1098997070361600184),(1964,12765664863547799822362),(1967,8707921672962785812686),(1972,102816082534545),(1973,1085497266461343889),(1980,16980074649),(1998,12618009843414642122777),(2011,1612345298024603689),(2012,1053944575104409658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577394 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c4538a550165 0x10bc03440bb8496 0x4d413d8b4902b2 0x32605d824b0d96) (w 0x296c056823b182d 0xb452d8795005a 0x2ffc3938cf281a3 0x25dc33f85d50ca6)) (q (w 0x4ac4d780b303ce 0x2dc02f824b0d96 0xc01c80d1005a 0x3ca43ea893a81a7) (w 0x2cc05d81f11ae6 0x92c365812b135e 0x34c00f40b7816e 0xe401680d1016e))) (q (q (w 0x1d3402f40b78006 0x2dc481891711c2 0xc095871d005a 0x1a1c3f4402d8072) (w 0x19c43c487a30b12 0x92c25484210e52 0x206c41786690256 0x2de0008815103e)) (q (w 0x2dc52d82650135 0xd8a04dca5b00ba 0x11641be83971776 0x240c48b88e1123e) (w 0x17c04d88211152 0x401c802d00ba 0x1d72016ca5b0006 0x34ac2ea4039962e)))) (q (q (q (w 0x444737405d9bda 0x30e4300805f0942 0x196459e8a390e0e 0x206c413882b0526) (w 0x26bc411880d102a 0x2af423f87750256 0x1d4423c409b891e 0x2de573887113c2)) (q (w 0xf7c303822d0e3d 0x117405b88ef1cb6 0x23742fe86010c06 0x2cc2ab81ed03ea) (w 0x239c47188410526 0x1dd412586cb1146 0x17c2478abd08fe 0xeec08882e481a3))) (q (q (w 0x2cf425086f7184e 0x1ab422d837d175a 0x1c3445588af1166 0x1d2403b812b135e) (w 0x1bdc01c40d388fe 0x196420f83fb167a 0x1d9c09589af0e1a 0x2b9c04940398952)) (q (w 0xe474c822b1f3a 0x17c068807701a6 0x1c7402380010136 0xc23f87490256) (w 0x2646944039805a 0x7c65d82291b4e 0x246c08c8917147a 0x11c48988a9109a))))) (q (q (q (q (w 0x123c55e847f0e92 0xd2a01cc02d0072 0x1ad203bc2791a96 0xa4c03b801f006a) (w 0xc40008815105e 0x3284571846880ef 0x17c402f409384f2 0x24c00f88a3115e)) (q (w 0x24c00f806b0a2a 0x1dd455e851500ee 0x11fc24786cb0ce2 0xb400180470496) (w 0xd404e402d8072 0x11fc3ba82930bb2 0xa201ac48f157a 0xac0d8402d805a))) (q (q (w 0xe66c08a288057 0xe42308c591451 0x265442140399d12 0x4f41b140779766) (w 0x20c34281d101fe 0x16440f8837d1c3e 0x11fc3a4824b0d96 0x26e0f880208133)) (q (w 0x2766428d071005 0x1d9c02f80731129 0x4ac254870d135e 0x22642c8888901b6) (w 0x12ec0168003111e 0xcbc16187ee80e7 0x22342ed87f11692 0x220c2ea807309ba)))) (q (q (q (w 0xb4001888f1ab2 0x223c1348bd680e7 0x2232069c8991112 0x227406980d7859a) (w 0x3564000881300e6 0x1ce001802d111e 0x2d7a069c66d17ad 0x10845b687a915ee)) (q (w 0x440980d3082a 0x24c05240d3911e 0x226c44480d30a2a 0xc0398031113a) (w 0x9cc4ee4073805a 0x2fc5af8cdf1d3e 0xc01680731112 0x1a9c131809e814b))) (q (q (w 0xc5444788991112 0xc0398047111e 0x27e01680a5113a 0x161414b8d8d0245) (w 0xf7c38380210396 0x24c44a8d1f003e 0x11fc3ba88910a2a 0x227404f848f157a)) (q (w 0x204c4448883014a 0xb403980470002 0xe016889b0006 0xb44016c6f700bd) (w 0xe94131834b05ae 0x175438686cb0ece 0x1964095824b0952 0x107c45088c7107a)))))) (q (q (q (q (q (w 0x8c00140739176 0x29612084da813f 0x19245e082c917d1 0x16ac197834904ee) (w 0x1ac0398a91003e 0x3c1ad80091986 0x19c436583650026 0x22ec59e84dd0496)) (q (w 0x4ac4d788c50fa2 0x11c45080011032 0x34e00188d5013e 0x34c46d85ad00e5) (w 0x27c02388c50fa2 0x1ce014800311aa 0xcea04fc7d10005 0x792069c3d702be))) (q (q (w 0xbec28a87f51bc2 0x19c43c480d31186 0x4ac12584a90e52 0x16a4023803111b6) (w 0x228411e8073013e 0x4c1ac83651032 0x241ad8367001e 0x1ce000800306ba)) (q (w 0x27e057896d09e9 0x18042288d2d0c71 0x7a057c47f0eea 0x87c11480d39942) (w 0x36e257803c81b3 0x3c009823d182d 0x74206ec35d0012 0x369405940df8112)))) (q (q (q (w 0x92c33886cb00d6 0x2cc28f8c8c81c3 0x3be296893481c7 0x3ba07cc0211a99) (w 0x17a077c9091dce 0x20642dc851100c2 0x4ac38e84fd0002 0x252c196827480c3)) (q (w 0x7c6a58705068e 0x20642dc851115fa 0x4160e981088207 0x3bd402f810f8052) (w 0x1c740308102822b 0x1442030c0010256 0x2e1431f41038fa2 0x45e2c6863b09fa))) (q (q (w 0x10e25a80430a99 0x34dc31f85c7032d 0x305c31e856e8233 0x42208dc06f1ebe) (w 0x6bc05d811d826a 0x137408d801f0243 0x17c08b8a5b0232 0x1842dc83730206)) (q (w 0x40c08b80dd0052 0x28e414984a680c3 0x440a84fd0052 0x123c050811481bb) (w 0x37440f88151032 0x18423f8775104e 0x193402f41158002 0x207c08a881b0846))))) (q (q (q (q (w 0x20a42dc87a301ba 0x440c882b104e 0x376030847f0eea 0x1f3c3eb81471531) (w 0x153424e81830f86 0x1f3c07880b4822b 0x137434680ee816b 0x1ca42478ef9022a)) (q (w 0x92c28f86cb0166 0x17c05a829311ba 0x1dd438e85b90086 0x144401480bd08fe) (w 0x376030812b01ba 0x2344149870f00bd 0x37445088cd1186 0x11fc3ba8029017a))) (q (q (w 0x2aac182406180c2 0x2ecc57389c8817b 0x8f42e785a281df 0x3c009835906ca) (w 0x164a08ac35d0012 0x7c407c41178846 0x46613b801e81f3 0x22dc45181170f55)) (q (w 0x2ba42268550822f 0xc141d48a328237 0x12d417585510a9a 0x4963bc80288247) (w 0xa4c1a38ed119a1 0x20540148d4b14b6 0x49e000824b0ce2 0x4963f483190249)))) (q (q (q (w 0x146c02180a11bad 0x3d5a094c127086e 0x113427f8a5d183e 0xdbc2e2863f0ade) (w 0x296c31d8b8519a2 0x7c40598518825b 0x4e6094812c8263 0x2d209dc19b0921)) (q (w 0x4ec021805f01c6 0x4ac38e812700de 0x4e4094824b0d96 0xbac1b5862081c7) (w 0x2d402f413f896a 0x3a7c555858f027e 0x1464095871d0336 0x38c00f81f10166))) (q (q (w 0x4a412586cb024e 0xe5a05ac0290272 0x49c02f81af026a 0x24ec09c8909115e) (w 0x2d608a8029016a 0x207c26e8af10795 0x2843f482fb0c22 0x11d44a580d481c7)) (q (w 0x198c3f483db093a 0xc3c4da863f0a9a 0xd2466f84dd05ae 0x98c13789b30696) (w 0x208c3d186150846 0x206c3e2882b101a 0x18ec26e833c81ab 0x38c06a819b0ae2))))))) (q (q (q (q (q (q (w 0x20bc5fc88290246 0x1ca43458001102a 0x1d9c12586710256 0x38e05a84a90f12) (w 0x39c2a6849d0c69 0x26cc0d884dd00be 0x228c45887ab0846 0x23a208ac8b3116e)) (q (w 0x2b9c53240d181a2 0x384059801f03ce 0x2ac08a824b0d96 0x1d9c3c480e30c76) (w 0x1db2070c0b50952 0x1f7c30a80f104c6 0x24dc49a893b0f72 0x38402f80d1115e))) (q (q (w 0x18ec02180ab0052 0x38c05a824b0d96 0x2c941aa89b281a3 0x22c47dc8e4f06ee) (w 0x2cc36288b3116e 0x1d9c12586cb0052 0x123c55e84a90f12 0x24ec17d880281c3)) (q (w 0x7c452a88af126a 0x284008801f01c2 0x92c338812b0e52 0x38c05a84a90f12) (w 0x192c09d40e181a2 0x3a7c555858f027e 0x45606880e30336 0x372c2b984230811)))) (q (q (q (w 0x22c408b87ab076e 0x22cc45b88a71146 0x12dc20a83e2822f 0x315c7148c571bc2) (w 0x3e400f8dd71bc2 0x454021811700be 0x123c55e812b0e1a 0x38406880e3016a)) (q (w 0x378462b8d8481f3 0xbec55d8803003e 0x242447389351276 0x38407c88af126e) (w 0x19c4095872901a2 0x2af425487890496 0x26ca068c0b5091e 0x18fc3d684dd0846))) (q (q (w 0x16cc0b880bc81c3 0xc400080bd8b92 0x1374090805e81f3 0x16cc0b88029003e) (w 0x7a07cc0f904ca 0x7ec00f4115846a 0x48613c801e822f 0x2792093c24f0509)) (q (w 0x93c5f84129849e 0x4ee5dc801e8273 0x7a09fcbe5003d 0x78c00f4143940e) (w 0x536232801e8293 0x6220a8c467003d 0x93c1cd4157849e 0x586243801e82b3))))) (q (q (q (q (w 0x7a0b3c489003d 0xec400f41699ed2 0x5f66ec801e82e7 0x7a0bfc233003d) (w 0x345400f41879e02 0x62e221801e8313 0x7a075c24f01d5 0xb6400f406f80de)) (q (w 0x64e0c9801e831b 0x7a0cac3b9003d 0x1d8c00f419798de 0x2c6058801e8337) (w 0x6a031c24f00c5 0x25dc00f401b849e 0xfe01f801e833b 0x7a01ec03d003d))) (q (q (w 0x2b400f41a18372 0x1b6036801e815b 0x7a0d1c265003d 0x16bc00f40118022) (w 0x24e049801e834b 0x7a06dc0db003d 0x3c3a3401f98ae 0x352c0d241a98012)) (q (w 0x2bf416b8184836b 0x205452d81571926 0xa4000882703e2 0x1cc12586cb036a) (w 0x182c08641858002 0x1a142c185810a2e 0x7c416e80891926 0x1343e282eb034a)))) (q (q (q (w 0x37b45d68f9d1676 0x296c621881b1aca 0x1ccc4138823101a 0x92c36584a90f12) (w 0x1c3423f87490e32 0x20ac47b88210256 0x20540c28029105e 0x190a044c0730002)) (q (w 0x180c77a89ad0082 0x208447b8cab020a 0x123c0148623103e 0x13e2020c47f0eea) (w 0x7242c182710856 0x142c36986a105be 0x324c16580ff0c9e 0x181c3e2819503e2))) (q (q (w 0x32ac292815502a6 0x23dc1498459072e 0x494014817b101a 0x22440f8041105e) (w 0x1d9c41388151056 0x1c6412586cb0952 0x4410847f0eea 0x55c032404180e6)) (q (w 0x19602081a314b6 0x11bc21a84050119 0x24403e80971d1e 0x1514731869f0392) (w 0xb5c3e280e701fe 0x324c08982cb02aa 0x20644068293072e 0x7c434284a90e66)))))) (q (q (q (q (q (w 0x92c36588270346 0x4940bd8d2b103e 0x20bc410881500ca 0x1cc47b80410062) (w 0x692020c0290002 0xa2027c04f15ea 0x104414804f006a 0xd60008073102a)) (q (w 0x1065068bab1389 0x522027ca91098d 0x46469c8117065a 0x1960d7819d0a86) (w 0x1f63d781c51b29 0xaa044cae70151 0xae0b9819d0046 0x5e4107832b02c1))) (q (q (w 0x5cc0ce85430eb6 0x387a046c06f035e 0x11fc3a4808301be 0x92c36581f10d0a) (w 0xae037802a8107 0x23dc454808311c1 0x37840b0409180e6 0x25e012801f01b6)) (q (w 0x6b429d80e70c25 0x11641d780c90986 0x25c05d810b00c6 0xa452d848f144a) (w 0x1cc47b83d1004a 0x8c0324063806a 0x22cc2a088a280cb 0xa452d80b30216)))) (q (q (q (w 0x4ac386824b0d96 0x262054c03103e2 0x2a445488e10166 0x92c365803503e2) (w 0x26603988f700c6 0x22440181c30fbd 0x264044c9171a0e 0xd40398ae700ca)) (q (w 0x5847448bd080cb 0x58a054c01f14e6 0x63401c87d905ae 0xe601480a911ee) (w 0x2a612586cb0261 0x3261758b491c75 0x2a43dc871b038a 0x19401c8cb30052))) (q (q (w 0x18c12586cb006a 0x2b4014403980e6 0x3a24006406580de 0x43a006c1b114e2) (w 0x22bc4848d071dce 0x123c74f800d0132 0x18c01c806511ee 0x322006c073006a)) (q (w 0x28dc457871b1bc6 0x32cc01480bb0152 0x289401c8065001a 0x1cc47b8063091e) (w 0x87c02c400d806a 0x92c66880750ce2 0xa40118a5b01de 0x1cc00681a30056))))) (q (q (q (q (w 0x41c0b6402b806a 0x3e740d781b10f9e 0xe645488a306fa 0x20c03b83c31ae1) (w 0x1b2c01c80b30122 0x23dc23f87190496 0x7c40398e9f15ce 0xac04480250b22)) (q (w 0x1f202cc03500e6 0xe465980a90106 0xac23f87190b22 0x1cc47b8035004a) (w 0xac02c8ed300b2 0x33a2015c035004a 0x18e06180599bc2 0xc3c17b821f182d))) (q (q (w 0x92c33882eb068e 0x378408f40658526 0x1947548bd108de 0x23dc254873300c6) (w 0x2542ba833480c7 0x240c0598e67122e 0x18c454891b0f6a 0x92c23f86cb0eea)) (q (w 0x25c014867f14b6 0x1bc0d1801f011a 0x3401a807311ee 0x1d7402c40638056) (w 0x4d406280e702f2 0xac0d781b11d3e 0x16601a802907a2 0xae44ca8a0d00d1)))) (q (q (q (w 0xa41e8806300ea 0x92c3658059006a 0x193c1cb405980e6 0x7bc2ac893b0e86) (w 0x1960598e6703e2 0x3c3403280591151 0x2ec365877508b2 0x1cc47b824b08fe)) (q (w 0x18c015800d0b22 0x6b202cc0350052 0x22dc07384e3023a 0x11647868065019a) (w 0x1dd412586cb0176 0x242032c02908fe 0x22a448b8cbb0166 0x92c3658591006a))) (q (q (w 0x164032806300b2 0x1644006802b00c6 0x3601a807311ee 0x4600883cf007d) (w 0x2e32015c039115d 0x361201ccbd1132a 0xa405b8293059e 0x1dd400f8093017e)) (q (w 0x297201fc01108fe 0x6bc2a1875b02be 0x2784539803880b3 0x1c64015803f00b2) (w 0x11c47b8ae708fe 0x1cc01a80110a6e 0x1d74066402b801a 0x6bc0d8813501ce)))))))) (q (q (q (q (q (q (q (w 0x4447b802b0052 0x460068073006a 0x1ac4598b87006d 0x19c436580310052) (w 0x70c3e7402b8496 0x22a40b687f3132a 0xdc0358028806f 0x1b2c01a81af14e6)) (q (w 0x11c008824b0ce2 0x14201bc073001a 0x26c14f88a705ae 0x12a43c4803503e2) (w 0x11c008824b0d96 0x242201cc037001a 0xfe457893b013a 0xdc01f8b870071))) (q (q (w 0x44015824b0ce2 0x23dc01a800d008e 0x2654020402b80e6 0x1bca01bc0750572) (w 0x26544018a0d1756 0x26c719871b038a 0xac00d80370042 0xd4039824b0d7a)) (q (w 0x3600680470022 0x3401d88870005 0x360218dd68007 0x38a008c5110005) (w 0x460088003158e 0x146c05080ab0019 0x363e880030022 0xc07c80dd0169)))) (q (q (q (w 0x37400140118046 0xc07c800301a2 0x8603080028037 0x235445d836501c1) (w 0x2aec05288c28057 0x236c015819b0452 0xd6c00488d50042 0x22841ac8013001e)) (q (w 0x2064468800d1176 0x12a43c487670002 0x4400d848f157a 0x26c069400d8006) (w 0x2064468800d119a 0x4400d81a91142 0x3444058400d8002 0x204c44381030b72))) (q (q (w 0x4600680030002 0x162444680250259 0x92c3c487290ce2 0x221c44185a50256) (w 0x440980a30fe2 0x34008889d0006 0x51c15b40018052 0x227426e888d0632)) (q (w 0xc42d981710052 0x1fc444388830002 0x600680030146 0x29c2a684dd0755) (w 0x220c18c80290146 0x4444e80a30fe2 0x3400088971132 0x2b7444640118006))))) (q (q (q (q (w 0x5c4444889d01b2 0x225c0088ac70062 0x1fc444388830002 0x6001800d0146) (w 0x24da001c1f10595 0x206405e400d819e 0xddc6098c728023 0x6e2028549081e)) (q (w 0x1f7a010c0d71139 0x963e987d71b7a 0xae095871d038d 0x201ac2ef0001) (w 0x5d454a4037832e 0xdc0028c3f099a 0x296c08a85a9030e 0x115c00040378002))) (q (q (w 0xfe0cf80008073 0x18e2020cc9510e1 0x1ada021c66d0806 0x2028c9171812) (w 0x155c057405996ce 0x256c0b48287013e 0x18600081651aaa 0x22743a981350739)) (q (w 0x17c2ee83f9075e 0x16b418d866c80c7 0x184031893b1006 0x11c231824b130a) (w 0x422b80370a6e 0x6f40364063806a 0x19b45be85dc80cb 0x18c4038937128a)))) (q (q (q (w 0x14dc032804700c2 0x422b8463006e 0x5341a84063806a 0x43a9813516b2) (w 0x128c2ae844a80d3 0x22743f88ccd09e2 0x18c10f805900d2 0x12a4399805f08ae)) (q (w 0x14dc032824b130a 0xd40008463006e 0x14dc030804680c7 0xc0c2b74061843e) (w 0x137431c83af09ae 0x23bc49d8b3d0aae 0x410f84a90e66 0x239c134880280d3))) (q (q (w 0x87c034806b87f2 0x34021880680d3 0x18403488eb128a 0x194023821f0072) (w 0x18c23180370a6e 0x18bc3bd400d806a 0x4d422881ff0782 0x18e41d784d709a2)) (q (w 0x2042ab84dd08e6 0x23bc49d8659167a 0x12a4399889d10c2 0x10e035847f0eea) (w 0xc3409f884507ad 0x1f9a030c00116b2 0x23bc0768e8d02b6 0x3cc0474069913a)))))) (q (q (q (q (q (w 0x643f887ff00d7 0x2224471806a80db 0x6600c806d04d2 0x214c214866d1005) (w 0x73402585ad0032 0x12a43b387330086 0x1f8c0ad87bc8033 0x226447580ed00f6)) (q (w 0x4d40ff80690032 0x3402c803900c2 0x11c29b806500c6 0x3601a803708c6) (w 0x246200cc3f9105d 0xc84000403780a2 0x12e11c80008087 0x2028c1150001))) (q (q (w 0x5bc000406182ca 0x1a60b5800080c7 0x2035c15d0001 0xc1c000406d8646) (w 0x1d6184800080e7 0xa6203bc30d0001 0xd4117407d806a 0x22619280008107)) (q (w 0x2046c3030001 0x298c000408f9432 0x25609480008123 0x204bcaa90001) (w 0x4fc00040999902 0x27661d80008137 0x204fc1430001 0x33b400040a5956e)))) (q (q (q (w 0x2a66aa8000814f 0x2056c1510001 0x2d5400040af8e56 0x2ce78280008163) (w 0x205acd6b0001 0x16f400040b782ee 0x2f652f80008177 0x205fc30b0001)) (q (w 0x2cc400040c3974a 0x32661f8000818b 0x2066c5130001 0x285400040cf853a) (w 0x35e0bf800081a3 0x206cc1870001 0x62400040db92b6 0x37e692800081bb))) (q (q (w 0x2070c18b0001 0x3de400040e381d6 0x3be0c9800081d7 0x2079c03508c5) (w 0xd437840f98332 0x64d48000806b 0xa2081c3af0341 0x152006c1a3001a)) (q (w 0xfe444e402f805e 0xfec4714055912a 0x866ac8020820b 0x24dc4868f1911d5) (w 0x436544809e8217 0x10604c804100e5 0x7fc3948dd31ca1 0x2432039c05f0256))))) (q (q (q (q (w 0xd8c22c88490582 0x5c017837704c6 0x124250833917fa 0x23d425480fd0356) (w 0x3b92017c47f0eea 0x19cc28b85e10cca 0x3d407d88351132 0x69c3a9804d1ca2)) (q (w 0x92c4c2805f00e6 0x1dd447a84a90e66 0x26c04f404988fe 0x75c1c44099821a) (w 0x1ccc20f8659167a 0x2ab4095870d0952 0x12a43b381050966 0x3d610f81028137))) (q (q (w 0x24442ab83f9164a 0x2ab448689091216 0x3ee52d80d90966 0x18bc013874f1721) (w 0xed435f853e804f 0x128424f82ad00fa 0x4043878b250bf6 0x226444b8d1f113a)) (q (w 0xcc22c802f0296 0x3ec02f88f50092 0x12cc55680d707fe 0x296c06c847f0eea) (w 0x28e420a897a805f 0x20bc334882917f2 0x3642598aad104e 0xe4006802f14b6)))) (q (q (q (w 0x14c01a402f8052 0x34ec2ab8081010e 0x244449d894111de 0x12cc5568a5b01b2) (w 0x14fc35880828067 0x1a9c27488530486 0x2cf404083f90b5a 0x2434484890b06f2)) (q (w 0x1d9c39988df120a 0x3a9436340498952 0x107c085893c80fb 0x100c00e408380fa) (w 0x52c0a784c30936 0x17c00a845901fa 0x138c6788083039a 0x2ab40198049059a))) (q (q (w 0x844c2871d0e52 0x364125812b0966 0xbc0148a5b00ba 0x3ca00ac00d0072) (w 0x3e200ac01500ca 0x223c02f824b130a 0x200ec0151042 0x1c3c09a8a3f050e)) (q (w 0x223c014805f0ea6 0x3d464c40019206 0x20840008029006e 0x2ab44c28919122e) (w 0x92c23f87750966 0x600a800d003a 0x14c01a8a3d0051 0x23846318081010e))))))) (q (q (q (q (q (q (w 0x24642598aad0002 0x544818821003a 0x296c06c4001801a 0x1164014401d8072) (w 0x35c5fe837706c6 0x1064624402191ee 0x193431a82d5072a 0x844708c6306fa)) (q (w 0x23dc07e801d1232 0x244c42689030002 0x223c48d8821122e 0x60d1800d002a) (w 0x19a006ca5b0131 0x4846a88167015a 0x3cf46058410802b 0xce2017c5570043))) (q (q (w 0xce06b8bfd0dc2 0xf201ac0dd0361 0x210a019c03301ba 0x4d4059808f0d72) (w 0x6c201bcaeb00d2 0x288c09740338066 0x942518182807b 0x23c5488f58804b)) (q (w 0x2bac034806b026a 0x39c08380248093 0x1764ca87d6804b 0x3dc1ca844100e1) (w 0x132c39480ff01e2 0x4ac51e8363031e 0x3422c81911232 0x240c4268913111e)))) (q (q (q (w 0x19648b88e106fa 0x6c2033c0bd0001 0x1ca40d78049004a 0x17c032812b0e3a) (w 0x403380290066 0x209c00c88288003 0x4ec00280c88033 0x22745938888804b)) (q (w 0x223405188970fe2 0x225c02a88988093 0x6600c882a80ab 0x252a032c3f90f71) (w 0x17c33381ff0b76 0x252c270804880cf 0x19bc33381ff0ea6 0x12602f812b0e52))) (q (q (w 0x1c606f801f08d1 0x206c40f8a391e49 0x1c40124083904e 0x6412d8054804b) (w 0x23401c8b95002a 0x9409a821f00a2 0x1460d1801c802b 0x20ba04cc0ab0001)) (q (w 0x19c414812301aa 0xe409a80010c76 0x1e243b3812b0d16 0x9402880990952) (w 0x72028c05101de 0x540be801d81a6 0x124041406780a2 0xe42598aad00ce))))) (q (q (q (q (w 0x14400e81350002 0x740778025002a 0x2cba00ac029002a 0x11f41d4844518c2) (w 0x7606685510a9a 0xdbc23e8b11165d 0x33400e84b1096a 0x12142c787ca803b)) (q (w 0xdb4219801f165e 0x154405084390a36 0x9600080150a9a 0x7c03880bf016d) (w 0x26cc485404981be 0x4d40848531121a 0x105447b80390092 0x1ca42a684dd0aa2))) (q (q (w 0x12a43c487670256 0x74012800d01de 0x1942006c001002a 0xdbc4a5802b0366) (w 0x3400e849d096a 0xa400a88f70002 0x2006c0bd0003 0x76200ac00d0066)) (q (w 0xfc04f8aeb006a 0x54006800100de 0x560d78000801b 0x39946b8820910c5) (w 0xa47498d851ada 0x24c01984b3155a 0x18c01c80df003e 0x600a800d0002)))) (q (q (q (w 0x15b2006c109011d 0x1f200ac0d10112 0x5045f7401d8116 0x130c78683f5028a) (w 0x362c22c84e706f6 0x5c1878e1510ce 0xa9477f80750186 0x17c1ff804b0b22)) (q (w 0x12a43c4812b0e52 0x310c74f847f0eea 0x42348a5b002a 0x362c15a8980802f) (w 0x405480a112e2 0x139c261401f80be 0x38544338d8b08b2 0x1432d83af003e))) (q (q (w 0x4ac3948e9f002e 0x452d8c4300be 0x2bf200bc469002a 0x423480171d3e) (w 0x388403c8064802f 0x5c0ac401f9b0e 0x5c00c801d0002 0x56000821f002a)) (q (w 0x11a00bc09d180d 0x252c001401d878e 0x2c536889d1276 0x2e1ba803c8007) (w 0x307c00580031b0d 0x1e2404b8b0b09ba 0x423f866b0952 0x7a001c005061e)))))) (q (q (q (q (q (w 0x373c16d82cb04aa 0x1ca4256894b00be 0x11fc3ba866b0256 0x1400e8e20800b) (w 0xba474f80031c2a 0x25414380c1018e 0x32403b83d5061e 0x1e2404e80bf0176)) (q (w 0x400a80170952 0x3a4c2798e5e8007 0x3bf2002cd6d10c6 0x38bc757400b85d2) (w 0x566c280790f72 0x15a00bc0310005 0x13438f401d843a 0x1adc31c81110b6a))) (q (q (w 0x23bc71787c0803f 0x16ac2fa402590c6 0x4cc2c58b230b0e 0x1d54187821f08d2) (w 0xa1c315807500ee 0x1d4c6a282cb0172 0x7c42e8805f01fa 0x12a43c4812b0cde)) (q (w 0x19ac25989730d76 0xf24165402b88fe 0x423f866b03e2 0xe141058d448067) (w 0x2a1c2bc85870726 0xd8c02f403583e2 0x1e40158024807b 0xcc0e780010116)))) (q (q (q (w 0xc00b8001002a 0xd146a780ae804b 0xae2c582e91a8e 0x33042ea802d09e9) (w 0x34bc57684151a92 0x20340158afd1036 0x4ac3868cdb1046 0xb60008003004a)) (q (w 0x19a403b859d08ed 0x10546a484470dda 0x2bf46978aed0bd6 0xb416582870056) (w 0x7c42c5847f0cd6 0x4012882719b6 0xf2012c003002e 0x155c2fc87bb1e36))) (q (q (w 0x145c3aa86fb006a 0xcc0e782950c56 0x12cc4b985d10792 0x22c042847f0cd6) (w 0xae000807900fe 0xaa47db8223003d 0x7fc14f82cb0172 0x39dc2e08393004e)) (q (w 0x23bc47188410aae 0x22c03f802b11d2 0x25cc2e881f1010a 0x423f866b0966) (w 0x173200ac001002a 0x140c06584d508a2 0x19a441086ed0b2a 0x104c20a8d49075e))))) (q (q (q (q (w 0x2ab44b9801b005e 0x20bc41480010966 0x17a00dc8271472 0xddc00d801f9aca) (w 0x209c51c81f1150e 0x942598973002a 0x5600180170002 0x1e43d48e2f1c61)) (q (w 0x400a881316be 0x9fc6c140158006 0xb5c03c834b0506 0xec07e81f1053e) (w 0x423f866b11ee 0x183400a80030cf6 0x10c1a340038006 0x39fa001c0030122))) (q (q (w 0x177a00ac0e3057a 0x28448b401783e2 0x14bc7ac880309c6 0x28942f28909146e) (w 0x296c3a9869715c6 0x4d4000808b11ce 0xc413893b11f2 0x87c05383468037)) (q (w 0x960008043002e 0x6c01282631d55 0x2bdc3d4401b8086 0x400d881300f2) (w 0xc09a81368037 0x10f400e8f6a804b 0x22243d48d93019e 0x1e40128b5f1aae)))) (q (q (q (w 0x76000801b0116 0x2bb41a28d49015d 0x746a38cdb05d2 0x1ca00dc01b0002) (w 0x310c4ac8be3075e 0x1e401288890f52 0xc09a8a5b0116 0x35c200ec0010036)) (q (w 0x2c68540279d3e 0x87c046801708d2 0x744098cd1104e 0x296c000801b01be) (w 0x4f424d400b8006 0x2e01c800a802f 0x133c1ec80a50dd9 0x105421c805b1806))) (q (q (w 0x364c75e84130766 0x12cc4b98e770afe 0x7c441485c106ee 0x94430f840c8037) (w 0x20ac00c8b25075e 0x12cc55680030036 0x17041bb882f1472 0x209c0f8800b1052)) (q (w 0x170400f8001004a 0x209c0f8800b1052 0x1f7a00cc001004a 0x1ce42e0401b81d6) (w 0x1f843ed87c7003b 0x5405d80eb043e 0x3b431180890062 0x7fc076801b03e2))))))))) (q (q (q (q (q (q (w 0x10200ac001026a 0x7410f80310112 0x2034411882903e2 0x643118015104e) (w 0x5600580010006 0xe941d78b630af9 0x16b4592825504a2 0x12a43b3889900aa)) (q (w 0x123c55e847f0e92 0x227444b88951a3e 0x6421e80208033 0x22c3d488890072) (w 0x347c409889500f2 0x2c23f8749002a 0x37c013400b8002 0x560008afd0116))) (q (q (w 0x36c02c806d0ad9 0x6e17581388033 0x1dbc0548e951451 0x12b400d401d81be) (w 0x6e000863b165e 0x323c00fce9f0039 0x2c00180610156 0x37c7494021802a)) (q (w 0xba40588c8e804b 0x9200ec01d003e 0x60200fc6051d3e 0x3f400f8f59008a) (w 0x4d400e88f70076 0x4ac38e87290006 0xe00a800b0042 0x37c6478e9f0edd)))) (q (q (q (w 0x1a1c0548970802b 0xc142b84015802a 0x48c00d8b2f1556 0xc00a80390022) (w 0x28438240118016 0x4ac38e80110032 0xc00a81231296 0x2e0d780038016)) (q (w 0x17a008c0e7002d 0x1ac5238135001a 0xe4001800b00c6 0x1f5c2518ccc801b) (w 0x1ccc48189110ff6 0x344ca84a90212 0x4d4031806b148e 0xc01c805f0016))) (q (q (w 0x1fec0e1805c801b 0x291c084808f1206 0x2c09a806300d6 0xc00688f70072) (w 0x7640ea8c16801b 0x2c0318aeb00d2 0xdc4e040158006 0x5e57580690e7a)) (q (w 0x1a474f8469182d 0xc06f800b00c6 0xdec3f3401994b6 0x12740c18e3b0fae) (w 0x1ca4555811b00be 0x1454003401b8256 0x6400a801b003b 0x1ac03181350002))))) (q (q (q (q (w 0x3406f80390016 0x3a7c00340198006 0x6c000400781be 0x5c003806b026a) (w 0x2c03180390032 0x5c00e8003001a 0xc00580df0032 0x265400a40078072)) (q (w 0x5a00ac0070006 0x1c01c8015132a 0x15ba003c0030016 0x49c5e54015811a) (w 0x1a40ee80b5000a 0x12a43c48aeb00d6 0xc00580630002 0x3940348c07047e))) (q (q (w 0x37c031806b000e 0xc005800d002a 0xe4003800d158e 0xe00480018052) (w 0x2002c35b0001 0x3c000400786ae 0x2e00980008013 0x2006c3590001)) (q (w 0x231c000400f907a 0xc005823c8027 0x3c7c00040158012 0xd4408c8d18802f) (w 0x22ec40c801700f6 0x6600a80030002 0x13a00dc0230001 0x1ca40d7813500d6)))) (q (q (q (w 0x6c46883b70256 0x6406288c31176 0x400580030012 0x175200ec00d000a) (w 0x279c03084dd0426 0x2c00188c509b6 0x1400680010012 0x14e431780e8803f)) (q (w 0x18b404d81a700a6 0x193447b86590baa 0x21c00f88c3076e 0x4ac33789af0102) (w 0x1bf445d88c5083e 0x3844688819119a 0x4009800f002e 0x7e00580030012))) (q (q (w 0xeac68c830f0a85 0x279c46d84dd00f6 0x407088d10b1a 0x10741b140218006) (w 0x17c07e837d0c9a 0x3844688081010e 0x4c40c80211186 0x7c4438001001e)) (q (w 0x233437e88bb002e 0xc004800b0002 0xdf400881b0801f 0x1c7400788bb00be) (w 0x1d2412586cb0256 0x221c00088cd08fe 0x33dc29640118002 0x6bc07381350c6a)))))) (q (q (q (w 0x2eb420a88c50362 0xedc326870d0e52 0x38446888bf0256 0x3c06288c30022) (w 0xc45d86fd119a 0x34004800b0002 0x13743d8400f800a 0x7451a86e9035e)) (q (w 0x230c1db812b0e52 0x234445d8019018a 0xc004800f0036 0x3400280010016) (w 0x3464090865e800b 0x22ec00780050ee6 0x104c00180150002 0xd000e))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h55 h59 h60 h61 h80 h86 h95 h96 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3954,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),Z1959,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u7 Z315 7),Z4033,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1227,(R u98 Z2157 98),Z3420⟩,⟨⟨Z533,(R Z4123 u107 107),Z533,Z533⟩,Z1479,Z2361,Z3665⟩,⟨Z693,Z1765,Z2653,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3972,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,Z2020,(R (R u124 Z3123 124) u128 128)⟩,⟨⟨Z398,Z4052,Z398,Z398⟩,(R Z1282 u91 91),Z2228,Z3471⟩,⟨⟨Z601,(R Z4141 u115 115),Z601,Z601⟩,(R u96 Z1527 96),Z2381,Z3725⟩,⟨(R u7 Z726 7),(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨Z187,Z3993,Z187,Z187⟩,Z1075,Z2052,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4083,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1328 82),Z2294,Z3560⟩,⟨⟨Z625,Z4161,Z625,Z625⟩,(R u96 Z1643 96),Z2457,Z3765⟩,⟨Z788,Z1875,Z2779,Z3917⟩⟩,⟨⟨⟨Z261,Z4015,Z261,Z261⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2088,Z3323⟩,⟨⟨Z498,Z4105,Z498,Z498⟩,(R u96 Z1432 96),Z2331,Z3596⟩,⟨Z651,(R u34 (R Z1729 u2 2) 34),Z2541,Z3816⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),Z2897,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3958 u121 121),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z983 18),(R Z1979 u55 55),(R Z2989 u60 60)⟩,⟨⟨(R u7 Z319 7),(R Z4038 u91 91),(R u7 Z319 7),(R u7 Z319 7)⟩,Z1236,Z2172,Z3436⟩,⟨⟨(R (R Z561 u91 91) u107 107),(R Z4127 u115 115),(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,(R (R Z1496 u95 95) u125 125),Z2365,Z3683⟩,⟨Z703,Z1779,(R u124 Z2690 124),Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3976,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,Z2028,Z3195⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z4056,(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,(R u18 Z1290 18),(R Z2249 u60 60),Z3493⟩,⟨⟨(R Z612 u80 80),Z4145,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1536,(R u63 Z2392 63),Z3739⟩,⟨(R (R (R Z771 u71 71) u80 80) u95 95),(R u98 Z1838 98),(R (R Z2752 u119 119) u125 125),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3997,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1087 18),Z2057,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z447 65),Z4090,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),(R Z2302 u61 61),Z3578⟩,⟨Z630,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2472,Z3787⟩,⟨(R Z798 u32 32),Z1882,Z2793,Z3921⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4020,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1188,(R (R Z2116 u107 107) u121 121),Z3331⟩,⟨⟨Z513,Z4109,Z513,Z513⟩,(R u124 (R u96 Z1438 96) 124),Z2341,Z3620⟩,⟨Z657,(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨Z922,(R u34 Z1924 34),(R (R Z2906 u119 119) u128 128),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z3016 u121 121)⟩,⟨⟨Z353,(R Z4042 u91 91),Z353,Z353⟩,Z1247,Z2185,Z3452⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,Z1506,Z2370,Z3703⟩,⟨Z716,(R u34 Z1801 34),Z2700,Z3880⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3981,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1046,Z2041,(R Z3199 u61 61)⟩,⟨⟨(R u1 Z415 1),Z4060,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1302 18),(R u124 Z2266 124),Z3517⟩,⟨⟨(R Z616 u80 80),Z4151,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1545,(R u63 Z2399 63),Z3756⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z1854,Z2757,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4005 u115 115),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u7 Z1132 7),Z2064,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z455,Z4094,Z455,Z455⟩,(R Z1364 u59 59),(R (R Z2323 u111 111) u125 125),Z3585⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3794⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,Z2859,Z3927⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4024,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1201,(R u34 Z2125 34),Z3339⟩,⟨⟨Z522,(R Z4114 u107 107),Z522,Z522⟩,Z1453,Z2345,Z3637⟩,⟨Z663,(R u98 Z1740 98),(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨Z935,(R u98 Z1938 98),(R Z2911 u128 128),(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3968,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1010 82),Z2014,(R u124 (R u123 Z3106 123) 124)⟩,⟨⟨(R u7 Z363 7),(R Z4046 u91 91),(R u7 Z363 7),(R u7 Z363 7)⟩,Z1256,(R Z2195 u59 59),Z3463⟩,⟨⟨Z588,Z4136,Z588,Z588⟩,Z1510,Z2377,Z3719⟩,⟨(R Z721 u80 80),(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z175,Z3985,Z175,Z175⟩,Z1069,Z2045,Z3221⟩,⟨⟨(R u1 Z423 1),Z4079,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1319 82),(R Z2271 u107 107),Z3539⟩,⟨⟨Z620,(R (R Z4155 u115 115) u121 121),Z620,Z620⟩,(R u63 Z1569 63),Z2446,Z3761⟩,⟨Z781,Z1867,Z2768,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4009,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1176 u71 71) u95 95),Z2076,Z3317⟩,⟨⟨(R Z483 u2 2),(R Z4098 u121 121),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1397,(R Z2327 u125 125),Z3591⟩,⟨Z645,(R u98 (R u65 Z1692 65) 98),Z2511,Z3803⟩,⟨(R u82 (R u65 Z866 65) 82),Z1903,(R Z2880 u55 55),Z3931⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4028 u115 115),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u96 Z1217 96),(R u98 Z2148 98),Z3395⟩,⟨⟨Z529,(R (R Z4118 u107 107) u115 115),Z529,Z529⟩,(R Z1470 u61 61),Z2356,Z3644⟩,⟨Z669,Z1751,(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨Z940,(R u98 Z1949 98),Z2932,(R Z3950 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3955 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u7 Z1962 7),Z2965⟩,⟨⟨(R u7 Z316 7),(R Z4034 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u96 Z1228 96),(R u98 Z2158 98),Z3422⟩,⟨⟨Z536,Z4124,Z536,Z536⟩,Z1481,Z2362,Z3670⟩,⟨Z694,Z1766,Z2654,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3973,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,Z2021,Z3177⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z4053,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,(R (R Z1283 u91 91) u121 121),Z2230,Z3473⟩,⟨⟨Z606,(R Z4142 u115 115),Z606,Z606⟩,(R u96 Z1529 96),(R u63 Z2385 63),Z3733⟩,⟨(R u7 Z729 7),(R u98 Z1829 98),(R Z2749 u119 119),Z3897⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3994,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1077 18),Z2054,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1329 82),(R Z2297 u61 61),Z3574⟩,⟨⟨Z626,(R Z4162 u121 121),Z626,Z626⟩,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2458,Z3773⟩,⟨Z790,Z1877,Z2781,Z3918⟩⟩,⟨⟨⟨Z262,Z4016,Z262,Z262⟩,Z1182,Z2089,Z3325⟩,⟨⟨(R Z509 u66 66),Z4106,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u124 (R u96 Z1433 96) 124),Z2332,Z3601⟩,⟨Z653,(R u98 Z1730 98),(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),Z2898,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3960,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),(R Z2991 u60 60)⟩,⟨⟨(R u7 Z320 7),(R (R Z4039 u91 91) u107 107),(R u7 Z320 7),(R u7 Z320 7)⟩,Z1239,Z2174,Z3437⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z4128,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,(R (R Z1497 u95 95) u125 125),Z2367,Z3684⟩,⟨Z705,(R (R Z1796 u107 107) u115 115),(R u124 Z2691 124),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1039,Z2031,Z3196⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z4057,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,(R u18 Z1293 18),(R u124 Z2261 124),Z3495⟩,⟨⟨(R Z613 u80 80),Z4146,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u96 Z1538 96),(R u63 Z2394 63),Z3741⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R u98 Z1839 98),Z2753,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3998,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1089 18),Z2059,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z449 65),(R Z4091 u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1355,Z2307,Z3579⟩,⟨Z631,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2482 u111 111) u128 128),Z3789⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,(R Z2802 u86 86),Z3922⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4021,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1189,Z2117,Z3333⟩,⟨⟨Z515,Z4110,Z515,Z515⟩,(R u124 (R u96 Z1439 96) 124),Z2342,Z3632⟩,⟨Z658,(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z924,(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3964 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1007 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u124 (R u123 Z3100 123) 124)⟩,⟨⟨(R u7 Z354 7),(R Z4043 u91 91),(R u7 Z354 7),(R u7 Z354 7)⟩,Z1248,Z2188,Z3458⟩,⟨⟨Z571,Z4133,Z571,Z571⟩,Z1507,Z2371,Z3706⟩,⟨(R Z718 u80 80),(R u34 Z1802 34),Z2710,Z3881⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,Z1063,Z2042,(R Z3200 u61 61)⟩,⟨⟨(R u1 Z417 1),Z4061,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1303 18),Z2267,Z3524⟩,⟨⟨(R Z617 u80 80),Z4152,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1551 u86 86),(R u63 Z2401 63),Z3758⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1855,Z2761,Z3908⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4006 u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u7 Z1135 7),Z2065,(R u63 Z3266 63)⟩,⟨⟨Z460,Z4095,Z460,Z460⟩,(R Z1366 u59 59),(R Z2324 u111 111),Z3586⟩,⟨Z637,(R u34 (R u1 Z1668 1) 34),(R (R Z2487 u80 80) u128 128),Z3795⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,Z2871,Z3928⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4025,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u96 Z1213 96),(R u34 Z2128 34),Z3341⟩,⟨⟨Z524,(R Z4115 u107 107),Z524,Z524⟩,Z1455,Z2348,Z3639⟩,⟨Z664,(R u98 Z1742 98),Z2597,Z3835⟩,⟨Z936,(R u98 Z1942 98),Z2920,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3969,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1011 82),Z2016,(R u124 (R u123 Z3107 123) 124)⟩,⟨⟨Z379,(R (R Z4047 u91 91) u121 121),Z379,Z379⟩,Z1259,(R Z2196 u59 59),Z3465⟩,⟨⟨Z590,Z4137,Z590,Z590⟩,Z1519,Z2378,Z3721⟩,⟨(R Z723 u80 80),Z1824,(R (R Z2726 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨Z184,Z3986,Z184,Z184⟩,(R Z1070 u86 86),Z2046,Z3222⟩,⟨⟨(R u1 Z424 1),Z4080,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1322 82),Z2276,Z3540⟩,⟨⟨Z621,(R Z4157 u115 115),Z621,Z621⟩,(R u63 Z1571 63),Z2448,Z3762⟩,⟨Z782,Z1868,Z2773,Z3913⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4010,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1177 u95 95) u119 119),Z2077,Z3318⟩,⟨⟨Z486,Z4102,Z486,Z486⟩,Z1402,(R (R Z2328 u111 111) u125 125),Z3593⟩,⟨Z646,(R u98 (R u65 Z1694 65) 98),Z2512,Z3806⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,(R Z2881 u55 55),Z3932⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4029,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1218,(R u98 Z2151 98),Z3399⟩,⟨⟨Z530,(R Z4119 u107 107),Z530,Z530⟩,(R Z1471 u61 61),Z2357,Z3651⟩,⟨Z671,Z1754,(R (R Z2619 u55 55) u59 59),Z3842⟩,⟨Z949,(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),(R u7 Z1965 7),Z2971⟩,⟨⟨(R u7 Z317 7),(R Z4036 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1231 u86 86),(R u98 Z2160 98),Z3424⟩,⟨⟨Z539,Z4125,Z539,Z539⟩,(R Z1494 u95 95),Z2363,Z3680⟩,⟨Z695,Z1768,Z2666,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3974,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1032,Z2025,Z3188⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R Z4054 u107 107),(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,(R (R Z1285 u91 91) u121 121),Z2236,Z3488⟩,⟨⟨Z607,Z4143,Z607,Z607⟩,(R u96 Z1530 96),(R u63 Z2388 63),Z3735⟩,⟨(R u7 Z735 7),(R u98 Z1836 98),(R (R Z2750 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3995 u107 107),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1081 18),Z2055,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1331 82),(R Z2299 u61 61),Z3575⟩,⟨⟨Z627,Z4164,Z627,Z627⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2459,Z3774⟩,⟨Z792,Z1880,Z2782,Z3919⟩⟩,⟨⟨⟨Z275,(R Z4017 u91 91),Z275,Z275⟩,Z1185,(R Z2112 u107 107),Z3327⟩,⟨⟨(R Z510 u66 66),Z4107,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u124 Z1436 124),Z2333,Z3603⟩,⟨Z654,(R u98 Z1731 98),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u34 Z1917 34),Z2901,(R Z3937 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3961,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R (R Z2006 u71 71) u111 111),(R u124 Z3003 124)⟩,⟨⟨(R u7 Z322 7),(R Z4040 u91 91),(R u7 Z322 7),(R u7 Z322 7)⟩,Z1242,Z2179,Z3439⟩,⟨⟨(R (R Z563 u91 91) u107 107),Z4129,(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,(R (R Z1499 u95 95) u125 125),Z2368,Z3686⟩,⟨Z707,Z1799,(R u124 Z2693 124),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3978 u121 121),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1043,Z2039,Z3197⟩,⟨⟨(R Z405 u80 80),Z4058,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u18 Z1297 18),Z2262,Z3496⟩,⟨⟨(R Z614 u80 80),(R Z4147 u121 121),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u96 Z1539 96),(R u63 Z2396 63),Z3745⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1841 98),Z2755,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3999,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1094 18),Z2060,(R u63 Z3236 63)⟩,⟨⟨(R u65 Z450 65),(R Z4092 u115 115),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1358,Z2311,Z3581⟩,⟨Z632,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3791⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R Z2804 u86 86),(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4022,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1192,(R u34 Z2119 34),Z3335⟩,⟨⟨Z518,(R Z4111 u121 121),Z518,Z518⟩,(R u124 Z1440 124),Z2343,Z3633⟩,⟨Z659,(R u98 Z1737 98),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z926,(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3965,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1008 82),Z2011,(R u124 (R u123 Z3101 123) 124)⟩,⟨⟨(R u7 Z361 7),(R (R Z4044 u91 91) u115 115),(R u7 Z361 7),(R u7 Z361 7)⟩,Z1251,(R Z2191 u59 59),Z3460⟩,⟨⟨Z575,Z4134,Z575,Z575⟩,Z1508,Z2374,Z3716⟩,⟨(R Z719 u80 80),(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨Z159,(R Z3983 u91 91),Z159,Z159⟩,Z1064,Z2043,(R Z3201 u61 61)⟩,⟨⟨(R u1 Z420 1),(R Z4062 u121 121),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),(R u124 Z2268 124),Z3525⟩,⟨⟨Z618,(R Z4153 u115 115),Z618,Z618⟩,(R u63 Z1566 63),(R u63 Z2402 63),Z3759⟩,⟨Z778,Z1860,Z2762,Z3909⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4007,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u7 Z1141 7),Z2067,(R u63 Z3267 63)⟩,⟨⟨Z471,Z4096,Z471,Z471⟩,(R Z1367 u59 59),(R (R Z2325 u111 111) u125 125),Z3587⟩,⟨Z638,(R u34 (R u1 Z1669 1) 34),Z2488,Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),Z1900,Z2872,(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4026,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1215,(R u34 Z2134 34),Z3384⟩,⟨⟨Z525,(R Z4116 u107 107),Z525,Z525⟩,Z1464,Z2349,Z3641⟩,⟨Z665,(R u98 (R Z1745 u66 66) 98),Z2598,Z3837⟩,⟨Z937,(R u98 Z1943 98),Z2921,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3970 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1012 82),Z2017,(R u124 Z3111 124)⟩,⟨⟨Z391,(R Z4049 u91 91),Z391,Z391⟩,Z1260,Z2223,Z3467⟩,⟨⟨Z593,(R Z4138 u121 121),Z593,Z593⟩,Z1520,Z2379,Z3722⟩,⟨Z724,(R u98 Z1826 98),Z2736,Z3886⟩⟩,⟨⟨⟨Z185,Z3990,Z185,Z185⟩,(R Z1072 u86 86),Z2047,Z3223⟩,⟨⟨(R u1 Z426 1),(R Z4081 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1323 82),Z2283,Z3543⟩,⟨⟨Z622,Z4158,Z622,Z622⟩,(R u63 Z1572 63),Z2453,Z3763⟩,⟨Z784,Z1872,Z2776,Z3914⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4011 u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2080,Z3319⟩,⟨⟨Z491,(R Z4103 u107 107),Z491,Z491⟩,(R (R Z1416 u32 32) u60 60),Z2329,Z3594⟩,⟨Z647,(R u98 (R u65 Z1695 65) 98),Z2513,Z3810⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),(R Z2883 u55 55),Z3933⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4030,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u96 Z1225 96),(R u98 Z2152 98),Z3412⟩,⟨⟨Z531,(R Z4120 u107 107),Z531,Z531⟩,(R Z1473 u61 61),Z2358,Z3658⟩,⟨Z681,Z1763,(R (R Z2620 u55 55) u59 59),Z3847⟩,⟨(R (R Z967 u91 91) u115 115),Z1955,(R (R Z2934 u59 59) u61 61),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),(R u7 Z1971 7),Z2972⟩,⟨⟨(R u7 Z318 7),(R Z4037 u91 91),(R u7 Z318 7),(R u7 Z318 7)⟩,Z1235,(R u98 Z2161 98),Z3433⟩,⟨⟨Z543,Z4126,Z543,Z543⟩,(R (R Z1495 u95 95) u125 125),Z2364,Z3682⟩,⟨Z697,Z1769,(R Z2673 u60 60),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3975 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,Z2026,Z3194⟩,⟨⟨(R Z402 u71 71),Z4055,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1288,Z2241,Z3489⟩,⟨⟨Z611,Z4144,Z611,Z611⟩,Z1533,(R u63 Z2390 63),Z3737⟩,⟨Z747,(R u98 Z1837 98),(R Z2751 u125 125),Z3900⟩⟩,⟨⟨⟨Z194,(R Z3996 u107 107),Z194,Z194⟩,(R u18 Z1083 18),Z2056,(R Z3228 u125 125)⟩,⟨⟨(R u65 Z446 65),Z4089,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),(R Z2300 u61 61),Z3577⟩,⟨⟨Z628,(R Z4166 u121 121),Z628,Z628⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2460,Z3786⟩,⟨Z795,Z1881,Z2787,Z3920⟩⟩,⟨⟨⟨Z288,Z4018,Z288,Z288⟩,Z1186,(R (R Z2114 u107 107) u121 121),Z3328⟩,⟨⟨Z512,(R Z4108 u115 115),Z512,Z512⟩,(R u96 Z1437 96),Z2339,Z3613⟩,⟨Z656,(R u98 Z1732 98),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z917,(R u34 Z1922 34),Z2904,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3962,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z998 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u124 Z3004 124)⟩,⟨⟨(R u7 Z323 7),(R Z4041 u91 91),(R u7 Z323 7),(R u7 Z323 7)⟩,Z1245,Z2183,Z3445⟩,⟨⟨(R (R Z564 u91 91) u107 107),(R Z4130 u121 121),(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,Z1500,Z2369,Z3697⟩,⟨Z714,(R u34 Z1800 34),(R Z2696 u115 115),Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1044,Z2040,(R Z3198 u61 61)⟩,⟨⟨Z406,(R Z4059 u115 115),Z406,Z406⟩,(R u18 Z1299 18),(R u124 Z2265 124),Z3505⟩,⟨⟨Z615,(R Z4148 u121 121),Z615,Z615⟩,(R u96 Z1542 96),(R u63 Z2398 63),Z3749⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),Z1852,Z2756,Z3906⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4000,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1129,Z2063,(R u63 Z3246 63)⟩,⟨⟨(R u65 Z452 65),Z4093,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1363 u59 59),Z2320,Z3582⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3793⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,(R Z2805 u86 86),Z3924⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4023 u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1198,(R u34 Z2122 34),Z3337⟩,⟨⟨Z519,Z4113,Z519,Z519⟩,Z1447,Z2344,Z3635⟩,⟨Z660,(R u98 Z1739 98),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨Z934,(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128),Z3943⟩⟩⟩,⟨⟨⟨⟨Z88,Z3967,Z88,Z88⟩,(R u82 Z1009 82),Z2013,(R u124 (R u123 Z3105 123) 124)⟩,⟨⟨(R u7 Z362 7),(R Z4045 u91 91),(R u7 Z362 7),(R u7 Z362 7)⟩,Z1254,(R Z2193 u59 59),Z3462⟩,⟨⟨Z587,(R Z4135 u115 115),Z587,Z587⟩,Z1509,Z2375,Z3718⟩,⟨(R Z720 u80 80),(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨Z172,(R Z3984 u91 91),Z172,Z172⟩,Z1065,Z2044,Z3220⟩,⟨⟨(R u1 Z421 1),Z4064,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1316 82),(R u124 Z2269 124),Z3538⟩,⟨⟨Z619,(R Z4154 u115 115),Z619,Z619⟩,(R u63 Z1568 63),Z2435,Z3760⟩,⟨Z779,Z1866,Z2767,Z3911⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4008,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1151 u55 55),Z2074,(R u63 Z3272 63)⟩,⟨⟨Z472,(R Z4097 u121 121),Z472,Z472⟩,Z1394,(R (R Z2326 u111 111) u125 125),Z3589⟩,⟨Z643,(R u98 (R u65 Z1689 65) 98),Z2499,Z3801⟩,⟨(R u82 (R u65 Z864 65) 82),Z1901,Z2877,Z3930⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4027,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u96 Z1216 96),(R u98 Z2145 98),Z3385⟩,⟨⟨Z528,(R Z4117 u107 107),Z528,Z528⟩,(R Z1469 u61 61),Z2354,Z3642⟩,⟨Z666,Z1746,(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨Z938,(R u98 Z1948 98),Z2922,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3971,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z2019,(R u124 Z3113 124)⟩,⟨⟨Z395,Z4051,Z395,Z395⟩,Z1267,Z2224,Z3469⟩,⟨⟨Z599,Z4140,Z599,Z599⟩,(R Z1526 u32 32),Z2380,Z3724⟩,⟨Z725,(R u98 Z1827 98),(R (R Z2747 u119 119) u125 125),Z3895⟩⟩,⟨⟨⟨Z186,Z3992,Z186,Z186⟩,(R Z1074 u86 86),Z2051,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4082 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1325 82),Z2285,Z3553⟩,⟨⟨Z624,(R Z4159 u121 121),Z624,Z624⟩,(R u63 Z1573 63),Z2456,Z3764⟩,⟨Z786,Z1874,Z2778,(R Z3915 u121 121)⟩⟩,⟨⟨⟨Z249,(R Z4012 u121 121),Z249,Z249⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2086,Z3321⟩,⟨⟨Z497,Z4104,Z497,Z497⟩,(R (R Z1420 u32 32) u60 60),Z2330,Z3595⟩,⟨Z648,(R u34 Z1719 34),(R (R Z2538 u115 115) u121 121),Z3813⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R Z2884 u55 55),(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4031 u121 121),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u96 Z1226 96),(R u98 Z2154 98),Z3417⟩,⟨⟨Z532,(R (R Z4121 u107 107) u121 121),Z532,Z532⟩,Z1478,Z2359,Z3661⟩,⟨Z692,Z1764,Z2647,Z3848⟩,⟨Z970,Z1958,(R (R Z2935 u59 59) u61 61),Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
