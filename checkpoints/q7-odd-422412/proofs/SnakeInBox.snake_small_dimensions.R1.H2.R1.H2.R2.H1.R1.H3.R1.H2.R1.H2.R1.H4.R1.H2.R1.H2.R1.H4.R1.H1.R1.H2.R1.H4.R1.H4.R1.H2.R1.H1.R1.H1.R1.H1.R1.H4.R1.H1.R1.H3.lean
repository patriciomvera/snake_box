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
private def s2577394 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 92487031301390908245950482) (lf 105181121517887267174711324) (lf 3309929)) (node (lf 3422740499) (lf 614467) (lf 62129454243913) (lf 138548666662936)) (node (lf 32437673615371) (lf 5436448843) (lf 134155989614776) (lf 14630469686)) (node (lf 56628540137479) (lf 6241820755) (lf 3440943) (lf 128657893703776))) (node (node (lf 11208417415) (lf 1515577) (lf 139103053652125) (lf 3178869)) (node (lf 10182981059645284720658) (lf 1630279) (lf 68727060930667) (lf 138548935098396)) (node (lf 120409073901723) (lf 5436465227) (lf 1139544861982818492) (lf 128655343566906)) (node (lf 10994736874783047434250) (lf 47834326425623) (lf 3440955) (lf 16107061360))) (node (node (lf 5033517067) (lf 103366643826842) (lf 6375989279) (lf 3539327)) (node (lf 47832447049751) (lf 7047094345) (lf 62129722695729) (lf 11677319203)) (node (lf 2214846487) (lf 53331750395921) (lf 3416479) (lf 16107044931)) (node (lf 1433647) (lf 15101272265) (lf 3162443) (lf 1433647))) (node (node (lf 3154370567) (lf 16980091037) (lf 63229100089443) (lf 9664610320)) (node (lf 119309428007049) (lf 50033081278475) (lf 1666395641519685682) (lf 13087653934)) (node (lf 53328528777241) (lf 132506252353681) (lf 3408159) (lf 15033172054)) (node (lf 16174686383) (lf 990912328639266970) (lf 3244381) (lf 16174686383)))) (node (node (node (lf 1204363) (lf 1466514) (lf 123709890977949) (lf 3244397)) (node (lf 5570453523) (lf 1663171) (lf 16108036296) (lf 10469425180)) (node (lf 50031738707979) (lf 7315529805) (lf 68727329235005) (lf 15704342582)) (node (lf 3288670247) (lf 14564368595) (lf 3408183) (lf 835685))) (node (node (lf 22541666230281) (lf 1515673) (lf 9298167940976811278492) (lf 3449251)) (node (lf 116558702747794) (lf 47834057990151) (lf 13429788191944845590604) (lf 102265185058846)) (node (lf 1286173) (lf 13960339658) (lf 210015311609918) (lf 13825065027)) (node (lf 129205167055019) (lf 12617996333166656798742) (lf 3244349) (lf 129205167055019))) (node (node (lf 86321394720907) (lf 33539064504349) (lf 53332287299617) (lf 9663963152)) (node (lf 87421443301511) (lf 15638012103) (lf 13577380161131920359472) (lf 13825064995)) (node (lf 10671571094) (lf 132505178595533) (lf 3547567) (lf 16912449603)) (node (lf 96768768688294) (lf 1794139) (lf 3457359) (lf 96768768688294))) (node (node (lf 9961593097067841011718) (lf 4228341791) (lf 1859778) (lf 95667712540696)) (node (lf 972878684850651272) (lf 99740291179273090748661770) (lf 68727329415221) (lf 123156980039726)) (node (lf 319523) (lf 50033618231379) (lf 3178785) (lf 16107044950)) (node (lf 1450129) (lf 120410617757850) (lf 3408225) (lf 1450129)))) (node (node (node (lf 1105927) (lf 3825639445) (lf 121510733389981) (lf 3375473)) (node (lf 10403111059) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 10469687324)) (node (lf 102815008792731) (lf 14832738507) (lf 14020102025498824769596) (lf 12482797626)) (node (lf 7046832169) (lf 16443449557) (lf 3522871) (lf 16912449637))) (node (node (lf 109960827576454) (lf 32439015923739) (lf 6510338135) (lf 3391869)) (node (lf 30238650343447) (lf 98531217785703672605851654) (lf 16175177963) (lf 119857371365406)) (node (lf 121508719730837) (lf 53331750412365) (lf 3162371) (lf 14630469699)) (node (lf 1548459) (lf 53332287348809) (lf 3178821) (lf 1548459))) (node (node (lf 2080514055) (lf 1423205656064065564) (lf 106390194929471084095471648) (lf 13087408144)) (node (lf 31338296188951) (lf 14027399305) (lf 132506990739632) (lf 835619)) (node (lf 10671571094) (lf 114912858284177) (lf 3178773) (lf 123159127523406)) (node (lf 11745444006) (lf 12765570287955625001034) (lf 3342675) (lf 11745444006))) (node (node (lf 5436219409) (lf 12685090993) (lf 958565) (lf 113259898847256)) (node (lf 32437673631771) (lf 129207314784459) (lf 16913440980) (lf 131953073193006)) (node (lf 1315106070263562274) (lf 50033618214931) (lf 3260709) (lf 14630559834)) (node (lf 32439284441139) (lf 68725987057755) (lf 3162467) (lf 32439284441139)))) (node (node (node (lf 2617434119) (lf 11437260579666835947558) (lf 139103322218701) (lf 3506545)) (node (lf 14161240211) (lf 1679561) (lf 129758144512170) (lf 10469818396)) (node (lf 102815008776339) (lf 15906611405) (lf 139104597410012) (lf 119859250413626)) (node (lf 58827831894059) (lf 48934106587207) (lf 3309881) (lf 16912449638))) (node (node (lf 352267) (lf 11584834533905444192282) (lf 6376087631) (lf 3408255)) (node (lf 47830836371475) (lf 5436416071) (lf 16980517101) (lf 128653464518686)) (node (lf 990895282651824268) (lf 62128917192783) (lf 3260675) (lf 835651)) (node (lf 1941681) (lf 53332287234073) (lf 3293509) (lf 1941681))) (node (node (lf 5301985297) (lf 16980091067) (lf 15101296856) (lf 123154966773776)) (node (lf 84122774184073) (lf 50033081294923) (lf 64329148424243) (lf 16912449571)) (node (lf 18144022437905) (lf 132506252353741) (lf 3244315) (lf 131955220676686)) (node (lf 62125695688721) (lf 121510733439179) (lf 3490135) (lf 62125695688721))) (node (node (lf 114361021636748) (lf 1540272) (lf 1612345848116297766) (lf 10201382936)) (node (lf 50029725442059) (lf 8043708269824413548682) (lf 1908921) (lf 548918)) (node (lf 56628540153895) (lf 102158438020455122562727954) (lf 3162411) (lf 14630666330)) (node (lf 32439284424723) (lf 53332555767837) (lf 3424615) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 92487031319405306755432466) (lf 123709890978005) (lf 3391851)) (node (lf 5570224147) (lf 680003) (lf 62129454243881) (lf 86871887822876)) (node (lf 50029859659787) (lf 6241755211) (lf 2072701) (lf 15033172022)) (node (lf 88858040197222780681601030) (lf 7852433491) (lf 3457327) (lf 131956428636256))) (node (node (lf 13355901063) (lf 31339772813337) (lf 9298167940976811344076) (lf 3277173)) (node (lf 86321931657363) (lf 47834058006599) (lf 62129722712141) (lf 10603487262)) (node (lf 6862900449933387776138) (lf 12322848423588720623686) (lf 1056863) (lf 131953878499386)) (node (lf 12550791339) (lf 52232641372183) (lf 3473723) (lf 138554572243056))) (node (node (lf 11476885643) (lf 103366643761306) (lf 1843297) (lf 83572547584016)) (node (lf 47832446984199) (lf 7047159881) (lf 13577380161132188991568) (lf 442403)) (node (lf 2080595991) (lf 62128917192777) (lf 3449251) (lf 16107724912)) (node (lf 3288719403) (lf 123709622395033) (lf 3244363) (lf 3288719403))) (node (node (lf 5301854215) (lf 16980091037) (lf 106993846205060452603936802) (lf 138548129792016)) (node (lf 972861642219094152) (lf 58829174300683) (lf 1666395090623021106) (lf 113261375242286)) (node (lf 53328528777233) (lf 8855378520966094717072) (lf 3440927) (lf 827478)) (node (lf 11879702673) (lf 120960977617050) (lf 3342685) (lf 11879702673)))) (node (node (node (lf 1597579) (lf 4094074931) (lf 139103053766869) (lf 3309933)) (node (lf 10134659219) (lf 1728707) (lf 1925227) (lf 102265050841116)) (node (lf 85232590957988797898440714) (lf 7315628109) (lf 68726792364093) (lf 16107044918)) (node (lf 3825541159) (lf 14832804051) (lf 3424567) (lf 15704342629))) (node (node (lf 40133852274697) (lf 1531963) (lf 9298154428528259072156) (lf 3187075)) (node (lf 1237015) (lf 56630151012359) (lf 13429788193594314358860) (lf 13087522846)) (node (lf 51131384569883) (lf 13960339654) (lf 8658067569) (lf 13826023502)) (node (lf 129204361715851) (lf 12617996332616565440534) (lf 3309885) (lf 129204361715851))) (node (node (lf 9731940491) (lf 68723570860085) (lf 106390194929471084095537232) (lf 95667175669776)) (node (lf 83573018345606) (lf 13490512009) (lf 132507057856721) (lf 704547)) (node (lf 10671571094) (lf 114912858316945) (lf 3383707) (lf 16913031292)) (node (lf 96768768688294) (lf 51133398278171) (lf 3490127) (lf 96768768688294))) (node (node (lf 9961593105863934033926) (lf 4228309039) (lf 827491) (lf 10200989720)) (node (lf 1269787) (lf 99740291233316286277107722) (lf 13724904574675183108148) (lf 11677769774)) (node (lf 352291) (lf 63227757764691) (lf 3244321) (lf 933974)) (node (lf 1974449) (lf 1810525) (lf 3490145) (lf 1974449)))) (node (node (node (lf 188423) (lf 7852204085) (lf 139103053766813) (lf 3408241)) (node (lf 12013723795) (lf 1646787) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 120407194837147) (lf 15906480331) (lf 14020102025498287898684) (lf 13087752250)) (node (lf 7046897705) (lf 14564368533) (lf 3178809) (lf 15704342630))) (node (node (lf 109961364447366) (lf 11584834534455804051498) (lf 6510338127) (lf 3416479)) (node (lf 47830836387863) (lf 113812943986823) (lf 139104127639757) (lf 123155906297886)) (node (lf 846763051944411276) (lf 62127843434573) (lf 3187075) (lf 14631329882)) (node (lf 1941675) (lf 53332287348761) (lf 3195205) (lf 1941675))) (node (node (lf 3154255879) (lf 1548475) (lf 106390194929471083827036192) (lf 113259361976336)) (node (lf 48932092846103) (lf 15638143177) (lf 132506990543024) (lf 15704342563)) (node (lf 18144022470681) (lf 132506252353743) (lf 3326229) (lf 13825253454)) (node (lf 1450033) (lf 12765570287955625000986) (lf 3359063) (lf 1450033))) (node (node (lf 114910844559497) (lf 12617973936) (lf 57731273482311) (lf 10201251864)) (node (lf 50029859676187) (lf 129207314800843) (lf 2007257) (lf 11677876270)) (node (lf 1368103) (lf 63227757748243) (lf 3309861) (lf 14630568026)) (node (lf 63225610018867) (lf 53332555816989) (lf 3309923) (lf 63225610018867)))) (node (node (node (lf 4765048839) (lf 11437260579666835947542) (lf 123709890863261) (lf 3391859)) (node (lf 14161436819) (lf 1745097) (lf 129758144315562) (lf 128653330300956)) (node (lf 120407194820755) (lf 14832738445) (lf 139104597409980) (lf 123157785346106)) (node (lf 58827026554891) (lf 48934106587159) (lf 3326265) (lf 131957099724906))) (node (node (lf 614411) (lf 103916399583387) (lf 6376087583) (lf 3441023)) (node (lf 47832446984211) (lf 5973286983) (lf 16175177933) (lf 131951999451166)) (node (lf 1302559) (lf 53331750412305) (lf 3293443) (lf 1597542)) (node (lf 1548429) (lf 15101272277) (lf 3342661) (lf 1548429))) (node (node (lf 3154370571) (lf 139100906021021) (lf 15101296848) (lf 9664512016)) (node (lf 101715094462613) (lf 58829174317131) (lf 63228563054643) (lf 11677384750)) (node (lf 53328528793625) (lf 123709085556881) (lf 3391773) (lf 13825359950)) (node (lf 62125695639569) (lf 121510733373595) (lf 3359067) (lf 62125695639569))) (node (node (lf 114361021636744) (lf 1507504) (lf 1612345848116068390) (lf 128653061865496)) (node (lf 50031738724379) (lf 8634004080183119200394) (lf 1777849) (lf 1597494)) (node (lf 30239724199943) (lf 116562394103954) (lf 3309867) (lf 138553095848026)) (node (lf 63225878470707) (lf 68725987057741) (lf 3457383) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 12483715218) (lf 123709890977997) (lf 3457387)) (node (lf 3422773267) (lf 811075) (lf 13282160193960214593576) (lf 10469269532)) (node (lf 50031738740763) (lf 7315497035) (lf 68727329366109) (lf 827446)) (node (lf 88859811084653856798556166) (lf 6241853525) (lf 3522863) (lf 15033319520))) (node (node (lf 13356032135) (lf 31339772715033) (lf 8265136760400524181660) (lf 3309941)) (node (lf 117108525703317) (lf 56630687899719) (lf 68726792478797) (lf 95668115193886)) (node (lf 8043492070650799079562) (lf 114363102478534) (lf 1056831) (lf 12483182650)) (node (lf 15772016811) (lf 12617996333166656897094) (lf 3506491) (lf 16912449650))) (node (node (lf 13624369291) (lf 102816283967642) (lf 53332555800657) (lf 85771570872336)) (node (lf 84023517546404981246148614) (lf 14027399367) (lf 13577380161132188991536) (lf 12482723875)) (node (lf 86441664369572614550798358) (lf 62128917192721) (lf 3482023) (lf 933955)) (node (lf 3154468903) (lf 15101272217) (lf 3342667) (lf 3154468903))) (node (node (lf 5301985287) (lf 4228341815) (lf 106994141352965631956762658) (lf 85772107743256)) (node (lf 972878684850667668) (lf 58829979607051) (lf 2007157) (lf 11677646894)) (node (lf 53328528744465) (lf 8855446076609772716176) (lf 3490079) (lf 835670)) (node (lf 16174686383) (lf 120960977551514) (lf 3318163) (lf 16174686383)))) (node (node (node (lf 1597587) (lf 7852171315) (lf 121510733455517) (lf 3342701)) (node (lf 10403094675) (lf 1859779) (lf 59930564976683) (lf 13087506460)) (node (lf 87421711769747) (lf 7315496973) (lf 14020102025498824900700) (lf 933942)) (node (lf 7046766631) (lf 16443416787) (lf 3473719) (lf 16107044965))) (node (node (lf 84122371432583) (lf 33539064487963) (lf 9298167940976408625308) (lf 3219847)) (node (lf 17044108140563) (lf 56630687883271) (lf 139104396091627) (lf 113260301500446)) (node (lf 85837127663781805736280084) (lf 13893189830) (lf 8658067553) (lf 704579)) (node (lf 1053944579064422538) (lf 1777753) (lf 3350935) (lf 1053944579064422538))) (node (node (lf 10537279629) (lf 68723570860061) (lf 106389051217826615441096736) (lf 9664118800)) (node (lf 86871553228934) (lf 14564335817) (lf 132506789224625) (lf 14630469667)) (node (lf 1302682) (lf 123709085573321) (lf 3211535) (lf 13825130574)) (node (lf 11812593834) (lf 51133398212635) (lf 3162451) (lf 11812593834))) (node (node (lf 1187857) (lf 4228309023) (lf 860261) (lf 102264782405656)) (node (lf 17044376608787) (lf 120410416455883) (lf 13724936101521842143284) (lf 11677777966)) (node (lf 417827) (lf 63227623530515) (lf 3178789) (lf 16912449622)) (node (lf 16174686353) (lf 53332555817045) (lf 3514795) (lf 16174686353)))) (node (node (node (lf 319495) (lf 7852236853) (lf 139103322218709) (lf 3457393)) (node (lf 14161207443) (lf 1679555) (lf 1630361895557480490) (lf 123155772080156)) (node (lf 120407060603027) (lf 14832771277) (lf 139104664395965) (lf 113262180548666)) (node (lf 1400875) (lf 16443482325) (lf 3211577) (lf 16107044966))) (node (node (lf 1138699) (lf 11584834534455804051482) (lf 6510338079) (lf 3359103)) (node (lf 47832447000599) (lf 109964519030918) (lf 16980484331) (lf 10604027934)) (node (lf 990895282651873428) (lf 53331750412361) (lf 3195139) (lf 15033983072)) (node (lf 1548465) (lf 48934106505241) (lf 3227973) (lf 1548465))) (node (node (lf 3154370577) (lf 12685107357) (lf 123709890961617) (lf 9664380944)) (node (lf 84628054252200188107210772) (lf 15638012041) (lf 132506722107568) (lf 16107044899)) (node (lf 18144022470673) (lf 123709085573265) (lf 3211543) (lf 13825261646)) (node (lf 26941189333009) (lf 12765570287955624935450) (lf 3424599) (lf 26941189333009))) (node (node (lf 96766755176584) (lf 12617973936) (lf 57731273482279) (lf 119856968712216)) (node (lf 32437539397651) (lf 120410416439435) (lf 2007225) (lf 138550143057966)) (node (lf 30239724216359) (lf 102157552558725185994768402) (lf 3326245) (lf 128657491050586)) (node (lf 63225878454323) (lf 68725718605853) (lf 3342691) (lf 63225878454323)))) (node (node (node (lf 10134560903) (lf 11437260579666835849238) (lf 139103322218653) (lf 3424627)) (node (lf 7748434236364146507923) (lf 1745101) (lf 129207784521898) (lf 131951865233436)) (node (lf 102815008776331) (lf 1695823) (lf 139104597278908) (lf 12483076154)) (node (lf 58827831861259) (lf 48934106488855) (lf 3359035) (lf 15704408170))) (node (node (lf 2885902347) (lf 846779546229620890) (lf 6376054863) (lf 3473791)) (node (lf 30238650327047) (lf 7047028807) (lf 1974385) (lf 10604134430)) (node (lf 18144022454295) (lf 62127843434513) (lf 3326211) (lf 15704342595)) (node (lf 1941693) (lf 123709622493337) (lf 3162439) (lf 1941693))) (node (node (lf 5301854219) (lf 1548445) (lf 15101264080) (lf 128652524994576)) (node (lf 119309428007063) (lf 58829979623499) (lf 1666395641519816786) (lf 102266258800686)) (node (lf 53328528793617) (lf 132506252353737) (lf 3522845) (lf 138552290541646)) (node (lf 1450159) (lf 120410684874907) (lf 3391835) (lf 1450159))) (node (node (lf 936845489248239752) (lf 12617973936) (lf 1612345298024710182) (lf 131951596797976)) (node (lf 32437673615379) (lf 8634058123378647646346) (lf 16443580633) (lf 13825065014)) (node (lf 56628540203047) (lf 1744981) (lf 3326251) (lf 15033213024)) (node (lf 63225610002451) (lf 53332555702301) (lf 3506535) (lf 63225610002451))))) (node (node (node (node (lf 1597575) (lf 1523891) (lf 139103322218715) (lf 3178861)) (node (lf 5570256915) (lf 1630403) (lf 16175145161) (lf 95667980976156)) (node (lf 50031738707987) (lf 6241787981) (lf 68727329366077) (lf 835638)) (node (lf 1368198) (lf 7852499029) (lf 3309875) (lf 138553498501216))) (node (node (lf 891803995751907463) (lf 1405154423310975000) (lf 9298167940976811344028) (lf 3252619)) (node (lf 116558434312338) (lf 56630687948871) (lf 13429734148749317144652) (lf 10603642910)) (node (lf 8043618171440365453450) (lf 114363102478534) (lf 778303) (lf 138550948364346)) (node (lf 15772115115) (lf 12617996333166656897046) (lf 3522875) (lf 15772115115))) (node (node (lf 13624500363) (lf 1548349) (lf 53332555800609) (lf 86871082516496)) (node (lf 87421443301523) (lf 14564270279) (lf 13577380161132188794928) (lf 1597475)) (node (lf 10671571094) (lf 123709085573325) (lf 3514795) (lf 1597554)) (node (lf 11142112670088899674150) (lf 14564270233) (lf 3408207) (lf 11142112670088899674150))) (node (node (lf 5301985311) (lf 4228341807) (lf 106994141370980030466244642) (lf 86871619387416)) (node (lf 972878684850667656) (lf 99739700883462732043010058) (lf 68727329415253) (lf 119858445107246)) (node (lf 10625473221738958618640) (lf 1728595) (lf 3522847) (lf 15704342614)) (node (lf 132503030849681) (lf 990912328639266970) (lf 3375457) (lf 132503030849681)))) (node (node (node (lf 106662426919046) (lf 4094107701) (lf 139103053766861) (lf 3285391)) (node (lf 12013707411) (lf 630857) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 87421711769739) (lf 14027432139) (lf 14020102025498824900668) (lf 16912449590)) (node (lf 3825606697) (lf 14832836821) (lf 3506487) (lf 933989))) (node (node (lf 110511187435657) (lf 33539064422427) (lf 6510338139) (lf 3375485)) (node (lf 30238247673875) (lf 98530627489893313900199942) (lf 132507057873101) (lf 10603905054)) (node (lf 85837127663781805736230924) (lf 1712209) (lf 8657969249) (lf 1597526)) (node (lf 1450155) (lf 53332287348821) (lf 3547567) (lf 1450155))) (node (node (lf 3154255883) (lf 68723570810909) (lf 106390194929471084095537184) (lf 102264245534736)) (node (lf 1253401) (lf 15638077641) (lf 132506990739664) (lf 15033172003)) (node (lf 1302678) (lf 132505178595529) (lf 3244303) (lf 119860592590926)) (node (lf 11812593830) (lf 50033349713947) (lf 3277139) (lf 11812593830))) (node (node (lf 5436088337) (lf 4228243487) (lf 893029) (lf 13087473688)) (node (lf 17044376608779) (lf 129206509478091) (lf 16980549845) (lf 128654538260526)) (node (lf 811043) (lf 63228026216531) (lf 3195173) (lf 123159932829786)) (node (lf 1466419) (lf 53332555817037) (lf 3539297) (lf 1466419)))) (node (node (node (lf 581639) (lf 30239992635415) (lf 123709890928797) (lf 3482023)) (node (lf 12013756563) (lf 1745091) (lf 129758144512202) (lf 10469810204)) (node (lf 120409073885339) (lf 15906513101) (lf 139104127525053) (lf 12482953274)) (node (lf 32438747488267) (lf 14832803989) (lf 3277113) (lf 933990))) (node (node (lf 221195) (lf 11584834534455803985946) (lf 6376087639) (lf 3383707)) (node (lf 30238650327059) (lf 1646665) (lf 139104396091597) (lf 10604036126)) (node (lf 990895282651873420) (lf 62127843434569) (lf 3227907) (lf 1597541)) (node (lf 1450125) (lf 53332287332377) (lf 3260741) (lf 1450125))) (node (node (lf 5301854225) (lf 16980091067) (lf 123709823844560) (lf 119856431841296)) (node (lf 84628054252200188107210760) (lf 1663051) (lf 64329148555347) (lf 933923)) (node (lf 53328528793629) (lf 132505178595473) (lf 3490073) (lf 128656685744206)) (node (lf 62125695688745) (lf 12765570287405265141786) (lf 3473751) (lf 62125695688745))) (node (node (lf 114358941221000) (lf 1540280) (lf 1612345848116297798) (lf 123155503644696)) (node (lf 32437539397643) (lf 129206509461643) (lf 1908953) (lf 12482723894)) (node (lf 56628003282983) (lf 102158438002440724053245970) (lf 3309863) (lf 131956025983066)) (node (lf 63225475784723) (lf 68725987057749) (lf 3408231) (lf 63225475784723)))) (node (node (node (lf 13355786375) (lf 11437260579116744491030) (lf 139103053717661) (lf 3506547)) (node (lf 29139004497941) (lf 116561924391106) (lf 1941613) (lf 10469916700)) (node (lf 120407194820747) (lf 44535523139655) (lf 139104060407996) (lf 12483084346)) (node (lf 10994520702000933650442) (lf 52232641470487) (lf 3391803) (lf 138554169589866))) (node (node (lf 5033385995) (lf 103366643826858) (lf 6376054815) (lf 3506559)) (node (lf 47830836371463) (lf 5973352521) (lf 62129722695761) (lf 138549069316126)) (node (lf 2214846491) (lf 62128917192781) (lf 3350935) (lf 15705071722)) (node (lf 1941645) (lf 14564368537) (lf 3211591) (lf 1941645))) (node (node (lf 5301985291) (lf 2072765) (lf 1859683) (lf 131951059927056)) (node (lf 119309428007061) (lf 58829979639883) (lf 1666395641519816754) (lf 11677491246)) (node (lf 18143888220177) (lf 123709085524113) (lf 3359007) (lf 14630469718)) (node (lf 11879702673) (lf 120960977617098) (lf 3490139) (lf 11879702673))) (node (node (lf 1812127763) (lf 581699) (lf 1908841) (lf 10201481240)) (node (lf 50029859659795) (lf 1679437) (lf 16443449529) (lf 704566)) (node (lf 56628003266567) (lf 5973385299) (lf 3408175) (lf 15033221216)) (node (lf 63225878437907) (lf 68725987057693) (lf 3228009) (lf 63225878437907))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc8a3d3c46f0951 0xa7a3d4c3390866 0x15432d47ab859a 0x157e31b855e8f5b) (w 0xca23d7c6290b01 0x3ac12047b18696 0x1ed6082871a8f67 0x1ede3b981050e3d)) (q (w 0x14a23dcc55f0bcd 0x179a3ddc54b0c6a 0x18dc31a47bd8c6e 0x114c3dfc5290bce) (w 0x1aec1a286468f83 0x16e42f285728f87 0x17ea3e2c29102e2 0x1f2623e87c78a8a))) (q (q (w 0x125a3e5c2f307bd 0xcb23e6c289051a 0xc3c3d547cf8542 0x1f4e187832a8fa3) (w 0x1f5631a86370c21 0xd2e1a58351053d 0x159a013c2d1004d 0x189c30447d78a92)) (q (w 0x12a614884a90b6a 0x71a3ecc1a903a1 0xcbc19547db82fa 0x1f7e31f85288fbb) (w 0x1f8629485490c81 0xa8419545678ace 0x53c048814c8fc7 0x1f9e064814e8fcb)))) (q (q (q (w 0x1fa621784310ebd 0x1fa43b084370edd 0x1fae1aa832a8fd3 0x6940f0c1e10399) (w 0x1fbe25684ce8fdb 0x116422d83890fa1 0x3a23f8c3e507c6 0xd4c22e47f3878a)) (q (w 0x1fde397800e8feb 0x17223fcc5ed0bd5 0xd7422e45c98c2e 0x172e2f685ca8ff7) (w 0x11422a1c5430b15 0x10dc35847b98f72 0x1ffe13286a88ffb 0x16922edc6370bb5))) (q (q (w 0x18cc2cf48018a8e 0x200640085de9007 0x18ba402c733001d 0x1cd400748078bb6) (w 0x202e389800e9013 0x203613b81b504f5 0x1054407c34d053d 0x204622c845d0832)) (q (w 0x14a2407c405101d 0xd1c22d463b8c76 0x205614f84191027 0x205e40883c3077a) (w 0xa7a3f0c7e10b21 0x9e220cc419082a 0x206e28f88198372 0x10f43af481d84be))))) (q (q (q (q (w 0x15142c1481f8872 0x10cc21e87608b07 0x208e1a3829e9043 0x2096356843f0e99) (w 0x209e005800d0245 0x2094220843d0d5d 0x1bfc21b87008883 0xa2414583de904b)) (q (w 0x175631485d49053 0x158a2e9c6370ba5 0x24406646378a86 0x20ae37d800e819b) (w 0x9e22c2c5490b09 0x20be12f882d83ba 0x179a207c40f053d 0x20ce1d488318ba6))) (q (q (w 0x159241ac6330c61 0x18b42b745478a8e 0x5322b2c1710b2a 0x205c387456f823a) (w 0x1bda2cac6fb0dfa 0x77436e483784a6 0xa4241cc6f704d6 0x14fc2ba483b8b62)) (q (w 0x2541f1453f82e2 0x20f6063814a8aeb 0x10c4359483f8232 0x10c438b4841887e) (w 0x46440248438e36 0x1622422c121023a 0x87c11a88479006 0x212e21884509093)))) (q (q (q (w 0x1fca426c6330bb9 0x1ebc2c547f38452 0xca4188845a8b17 0x213e0f582788f5f) (w 0x14ac33e485184be 0x4c405448538d02 0xa1c15a40a9872e 0x22e04580a8856b)) (q (w 0x1d7a3fec7fd0d5d 0x1ff63fe843f0876 0x2156355843f0e5d 0x3a42bc6e1001d) (w 0x10d435748598e56 0x1ae2420c8410ec2 0x217635e885b88c2 0x1a6242fc4610f01))) (q (q (w 0x218638f86b701e2 0x135231fc5ed0c7d 0x1852431c2cd05a6 0xfd43b746158a8a) (w 0x126a432c6950f0e 0x8da433c1b1037a 0x822434c24d0332 0x21ae11f8243012e)) (q (w 0x1e0a30ec6290c39 0x21b624f84a109a2 0x1dca437c49f09a1 0x1622438c70102fa) (w 0x21d630d88738c66 0x20a41f481130859 0xa241458295052e 0x21e6090814c90ef)))))) (q (q (q (q (q (w 0x1da437281e509a1 0x86424f84a102fa 0x150431785890a26 0x8d42ce859f0a96) (w 0x1a4412681fb07fe 0x3ac09081131086 0x21043f485270a46 0x1d9c37f814d0ec2)) (q (w 0x8843b2876b0eda 0x1ba22cfc84109f2 0x21ee0b9817d039e 0x123c23e82d70f9d) (w 0x15042a286030bf6 0x21ec10e85890b1a 0x21222a2c52710da 0x5f434a824d03f6))) (q (q (w 0x1ba407581130e36 0x6bc0ee814d10d6 0x118405a854504e2 0x1dfc3c287510cee) (w 0x10c43c387810e06 0x88429382290b3e 0x21043f4882109f2 0x9040d882448a8b)) (q (w 0x17ee31585308b3f 0x21b60b880010ada 0x18cc30d419b8336 0x137c43a821e90f7) (w 0x18cc2fb48758a4e 0xe8c271847d0c36 0xb5c247439f873e 0x14cc29880008747)))) (q (q (q (w 0x14ce16282b48a63 0x17de00180090195 0x1daa30dc1130299 0x73a43ec21f03f6) (w 0x534420487f83ba 0x220e41a86129103 0x61a2a2c5451019 0x221e0e88885804a)) (q (w 0xcaa444c24704ed 0x15d40a8488b8046 0x14cc19445758236 0x18cc2bf4533865a) (w 0x223e1a7829e911b 0x224629381fb0471 0x125a2a4c5490b4d 0x127c3a682f308d2))) (q (q (w 0x148c1ff824d0a26 0x1a443b684310866 0x10c42a288770c36 0x152c31787e91082) (w 0x2541bd454b8b3a 0xf941c5814b0b3b 0x3ac44045a787d2 0x152e0ca854b1122)) (q (w 0x169a448c0950295 0x1d3438b82f30242 0x10cc2a287e90e5e 0x5422d3c8410862) (w 0x152c2d348938156 0x10c43b584310dfe 0xbcc234849c8a97 0x22560be847c8b4f))))) (q (q (q (q (w 0x10cc2a285a70e99 0x210443b854b0862 0x11424e454b8fd2 0xbcc19645a78086) (w 0x8c410875110ef 0x46c08f88090a8a 0x21040a7854b0fd2 0xf941c5859c912f)) (q (w 0x1fa42a5873507d2 0x167644b884102a2 0x167417988210ea1 0x15162a2854b0fd2) (w 0x152e3a884310e99 0x167641087e905e6 0x146244bc4ad0931 0x6a40e6489989ca))) (q (q (w 0x1394123851c9137 0x211e4238218913b 0x103a44fc1fb09c5 0x20842a5440f8816) (w 0x1fdc21888088a97 0xcb42a548218046 0x53c08f811b1042 0x1fa42ce8841029a)) (q (w 0x137424f88988b3b 0x181630b86049133 0x228624a86178b46 0x228e0e88021030d) (w 0x5cc0be887f0dd1 0x229e0fd8234914b 0x180a454c1990925 0x22b62c488ab8c66)))) (q (q (q (w 0xf9408f8821029d 0x152c19688410aea 0x1fa42a2840f0fd2 0xcb419482c5050e) (w 0x840a748218a96 0xe3412b851c915f 0x15d409083e306f6 0x14740de8518871b)) (q (w 0x21d2458c5450aeb 0x7ec4528461073e 0x22c427287030efe 0x15143c2838d1086) (w 0x1fa441082891082 0xe362ce84310f02 0xe341cfc3db0299 0xe363f488411042))) (q (q (w 0x15163f488791081 0x1d943b584610929 0x15062c485410c06 0x6540cc88a30dc9) (w 0x16743b382d70a82 0xe3441085451086 0x16760be87648a83 0x21fc372854110fa)) (q (w 0x220408d800f0042 0x210429380ab0dfe 0x152c41082f50512 0x1514421838d0fd2) (w 0x8ca1c6c841029e 0x223430145418a92 0xa2414583e88a8b 0x173631585cc8a97))))))) (q (q (q (q (q (q (w 0x18ac2e046038b62 0xa4417385b10b83 0x203e201880e8fd3 0x115a410c45908ba) (w 0xbcc1f4484186a6 0x21d60e984c69087 0x131a43ec4a10a25 0x18a42fc48818942)) (q (w 0x18a6202829e8bf3 0x732446c38f053d 0x162c0e348a58086 0xd4c269458b843a) (w 0x22ce1e0829e9163 0x177245ac2c7053d 0x100c314487390e6 0x226644c848e8c53))) (q (q (w 0xcaa45bc0450651 0x22ee22e88b9858e 0xcb2411c34d1045 0x6f440c48bd850e) (w 0x19be337800e9033 0x16c245fc2891179 0x16c614880010bf6 0x17ee0f881f910d9)) (q (w 0x532460c35d053d 0xc5422c48c3823e 0x10dc3a648c588ba 0x53a40fc81f0e9e) (w 0x46c0a648c78122 0x232e12982429193 0x1162466c1b504ed 0x1462467c45b059a)))) (q (q (q (w 0x10f439548d18722 0x10f43b348d38e5e 0x10f432948d58eae 0x10f437248d78caa) (w 0x10f43ac48d98dc6 0x10dc38c48db8ed2 0x10dc3b948dd8e2e 0x10dc37348df8eca)) (q (w 0x10dc3bb48e18dca 0xa7421448e38ed2 0xd142294427884e 0x18662f686188853) (w 0x1932472c2f30649 0x732473c6db00aa 0xc441f148e983c6 0x2cc0a248eb87d2))) (q (q (w 0x18cc2b048ed887e 0x23c61ad845a91df 0x18e2479c7bf089d 0x14a41e888f5909a) (w 0x10bc29683f111ef 0xf4c439821a91f3 0x21ce132836f03f6 0x23ee16c82e10b61)) (q (w 0xf8c1ef804505f5 0x23fe090824091fb 0x240624a823109c5 0xca481c4a1091d) (w 0x51200fc01f0596 0x1772482c10504d2 0xda42d845dd91de 0xef414f48ef86e2))))) (q (q (q (q (w 0xeec45949078786 0x23061ac88c09167 0x242616f80f307a9 0x242e13480f10289) (w 0x243632181550cc9 0x243e1b581f30f89 0xca2488c3f107a9 0x16b42e2491385ae)) (q (w 0x245600082e90a7a 0x130a2f5c6190bd5 0x53230cc4810686 0x1f8410d49178222) (w 0x24662b381448fc3 0x130a31bc6370435 0x98413b491b8672 0x14a431f85d8923b))) (q (q (w 0x241248fc3a90c7f 0x18e429445678ace 0x248e1ff88f29243 0xfcc37a825b0d0d) (w 0xfc4479425b87e2 0x249e12a8276924b 0x18c631886330c71 0x247a2ddc5bb0521)) (q (w 0x1b6a31cc0c104da 0x1ef4225491f84da 0x17b42ec46358c6a 0x14a431885128bb3) (w 0x169e2d3814c8c63 0x1ef622e832f0645 0x8e4494c5490c81 0x534352492b8a52)))) (q (q (q (w 0x24be110827a925b 0x52c352493183a6 0x16462d785909267 0xc9249ac41908b1) (w 0x8d2192c2a1065e 0xca43714937849a 0x24ee11082769273 0x87a49ec22104e9)) (q (w 0x3040a2493f8b22 0x1f563ea85289283 0x8e22dac5b50521 0x10141ef4943820a) (w 0x2ac0a7494585e2 0x252608283d4928f 0x14a22dcc5b90521 0xd24194463d8c7a))) (q (q (w 0x634242494b85de 0xa7a4a6c47708fa 0x18d4294494b9296 0x180e30182908c6b) (w 0x253e0ae81ed0c95 0x14a22efc5ed0bbd 0x30410d49299252 0x254e13286dc92a3)) (q (w 0x126424b804705f1 0x24a6494823492ab 0x114248fc91f0d49 0x91c13a47bf8f7e) (w 0x256607583d292af 0x23d629488f507a5 0x256e22d838f08b9 0x13424aec2550481)))))) (q (q (q (q (q (w 0x24c0a5495f88fe 0x258e153832292c3 0x11a23d4c2a70f51 0xa2417c4469851a) (w 0xdee145837a85f3 0xbea17ec28905f9 0xa243e842fb8512 0x6860b581a08fa3)) (q (w 0xba2175c28105d5 0xa0417342e98502 0x1216236848485cf 0x13aa276c47109d9) (w 0x5b410144eb88e2 0x8060b682008407 0x12aa0c1c1690305 0x11bc25344ab88de))) (q (q (w 0xde61418378894f 0xdda1bac28306e9 0x5ac0cf43778506 0x6160b48184833f) (w 0xaba158c27f0561 0x5bc23242af84fe 0x118e0b7846288cb 0x2412233c16f08cd)) (q (w 0x10bc48849058876 0x9e15980269223 0x2502214c52f0851 0xa0448a494184da) (w 0x21261328848922b 0x23ea0cdc16b0335 0x10bc49248fb8502 0x23be14188ee924b)))) (q (q (q (w 0x2487c283121d 0x14f4000453b8a76 0x14d629a80008a7b 0x229bc5370001) (w 0x15b40b840018a72 0x15b62b881708a73 0xa420b8c57302e1 0x16dc14845718b66)) (q (w 0x14a632085288523 0x155a2adc6330ab5 0x16bc2ae45578bda 0x15ce31585f08abb) (w 0x15e22d7c62b0b79 0x18b429a45798c56 0x15c631685708a6b 0x14da2d9c6270bfd))) (q (q (w 0x189c2da45378c4e 0x630780008b6b 0xa422b6c60f0ad9 0x179429d42918c1e) (w 0x16de2f285b88a77 0x15f22a9c5ad0aa5 0x16b42cd457d8b5a 0x14f62d6853c8b37)) (q (w 0x118a232c28508c9 0xa142334463850a 0x1196235846488cf 0x119a231c46b08c5) (w 0xa34007446788d6 0x16e6355800e8b5b 0x3a2dec73b001d 0x1d0c00745e58e8e))))) (q (q (q (q (w 0x17c6346800e8bdb 0x3a2ffc73f001d 0x10fc4a0460f8ca2 0x18ae13388688c4f) (w 0x18e2316c52d1249 0x10dc4394633887e 0x19060b6890e8c73 0x1b8c434c2df12c5)) (q (w 0x171e42685c690e7 0x21ce197835310e5 0x2482487c0fb126d 0xb7c47b4925909a) (w 0x25063ea84c691ef 0x5324b1c2ed0651 0x259e352896581d6 0x25a626781b909a9))) (q (q (w 0x1bc448186050c79 0x43c0a6496b8dde 0x25be12e827892db 0x24223eac7d50985) (w 0xc44194490987ea 0x25ce20d88f092e3 0x224a4bac53d0ba1 0x1284318497781d6)) (q (w 0xf52318c6ef0de2 0x8844ab4979924a 0x2506250894092af 0x9e24bdc30f07bd) (w 0xf424bec1d3048e 0xdbc43985c78b8e 0xd4c37182df0872 0x3ac079892c90e7)))) (q (q (q (w 0x2ac1d5497f87a6 0x260e0d384989303 0x90c11f81190411 0x91c4c2c279035e) (w 0x260c37784a10a26 0x9b413286a50dba 0x25fa4c3c6db0de2 0x20644c38921109a)) (q (w 0x1b9c372836f0dea 0x259a4bfc6870de6 0x176c3dd83d304da 0x1b6c1f5897f0c5e) (w 0x1bcc37386e506de 0x100c20b841508d2 0x100c47086e1053e 0x25524b3c6e1053e))) (q (q (w 0x21ce43986ef0962 0x1bb437386e106a6 0x100c1f586e512b6 0x1b8414f896708d2) (w 0xad419549678de6 0xf4a4bfc2fd0006 0x1366288890f09b2 0x12724c3c49f10e9)) (q (w 0xe9a4c4c4970366 0x259c22c498b816a 0x26362db860092cf 0x263e25385b70c15) (w 0xe9424786050bad 0xdbc16f82a708c2 0x1f3e3e783a48baf 0x23b24c8c3dd0651)))))))) (q (q (q (q (q (q (q (w 0x46c42b48ed82b2 0x94c13c4993823e 0x259a4cbc1eb132b 0x259e370829f0776) (w 0xf8a4ccc4ef0ae9 0x13bc28c499b81d6 0xd9c16b83de933b 0x17542e583ab0646)) (q (w 0x26224cfc63b0fbe 0x12c426849a185e6 0xfd407d84d89347 0x3ac0f7824089b3) (w 0x269e0e98278934b 0x4e409b808d014d 0x29e23f84ce811b 0x147a1bbc60306ed))) (q (q (w 0x112a12dc3eb04b6 0x1fe41d283d1063e 0x24843ef85d5109a 0x98428f431f8c76) (w 0x16c24d4c49f0c07 0xce431a49ab80c6 0xc7e1b7831e8c6b 0x107e20f8421053d)) (q (w 0x2342210c53f0c19 0x24041eb460d871e 0x129e253850c91a3 0x984480c1ed04f1) (w 0x5940b0864b0d0e 0x134c16784d0935b 0x26c60f684d4935f 0x26ce15480130751)))) (q (q (q (w 0xcc42dd805d0a79 0x88444449b5866a 0xc1c1818322936f 0xec009853c9373) (w 0x186c35249bb8646 0x16d42f08400937b 0x137404483748bc3 0x17cc23149bf89be)) (q (w 0x12bc17884969383 0x27160f6827a9387 0xbae191803b05d5 0x271e1858303091d) (w 0x129a2d9c5b30c11 0x11da253c5b70c16 0x1ee40a240a7814e 0xb3416987ee8c17))) (q (q (w 0xf9404c837a8f73 0x101417889451393 0x241c22c42f1853a 0x272e460845a928b) (w 0x23ea43ac87504f1 0xa9c1d249cd817e 0xf4407f89cc939f 0x21d24e6c3d30756)) (q (w 0x1bbc31884a1048e 0x21d631e86150de2 0x3a24e8c1a70939 0x22e13b80e70116) (w 0x274e12981a70485 0x115c1ae835912cd 0x26417d83e486bb 0xdee47e837b0012))))) (q (q (q (q (w 0x2602425c7f91095 0x26061f1814b06ce 0x1b7434381fb126d 0x260407581210226) (w 0x24842ea88030db6 0x1bb435282a70c76 0xeaa4c0c6f50de6 0x18044a684d7128e)) (q (w 0x114419885b7094e 0x20d43fc83af0762 0x1f7c47985d50bf2 0x1bb4153863b1242) (w 0x1a9436f86eb097a 0x212c3ef44a78916 0x129e25386f10672 0x1036208840d053d))) (q (q (w 0x192c33482291389 0x1a1a208c16302c2 0x1a9426bc4110c36 0x1bcc37a83eb094e) (w 0x53c0648992894f 0x18d41d98669029a 0x26041f584a70de2 0x129e37286a50dd2)) (q (w 0xbae17585c11075 0xce437884870fdd 0x8a4045484b865e 0x19a44eac02f1303) (w 0x58c0b083ad0c96 0x212c22889d78896 0x104c34387df0ff2 0x129c40e83eb081e)))) (q (q (q (w 0x129e37386e90dc2 0x1e2425c505091d 0x7b413c89d98376 0xcbc19d864b13b7) (w 0xb5c42584dc93bb 0x44c1f183e506ce 0x1bc2425c3ff0d0e 0x212c228833913ba)) (q (w 0x1f7c30e88ab0ff2 0x1bb4230863b1242 0x1bd437786a50dce 0x277625386e90de6) (w 0x1a9419c84d70de1 0x1a1c208887489af 0x1874455884b137a 0x1bb4230863b1242))) (q (q (w 0x1bd437786a509ae 0x1a1c089892c90eb 0x1bcc43a89dc925b 0x21d625386e90dce) (w 0xf941b382d71131 0x7ec36d489987c6 0x8d444e84de93bb 0x3ac09086dd13ba)) (q (w 0x187440188ab1132 0x1bb4230863b1242 0x21d437386ef0de6 0x24da253c4a70d4a) (w 0x44c36e868713ba 0x1bd40a680eb0242 0x21d635289211006 0x1bc432584871361)))))) (q (q (q (q (q (w 0x114419783390676 0x24de3ef87f907d6 0x1fe449b84d713ad 0x103c20986870fbe) (w 0x1b8425383eb10ea 0x129e37386e90de6 0x135e1b980b90755 0xe94191836b1369)) (q (w 0x21d615389b309ae 0x11241b3899b0c4d 0x304319899f0756 0x175437382a70db6) (w 0x11263ef85470c76 0x1b924cdc22904f5 0x1bb425386e90892 0xebc02e89aa8893))) (q (q (w 0xcd415384d710ea 0xc8619088758662 0x1eae1c783150f55 0x1b7c37583210dc9) (w 0x18ec2ea86f30d82 0xc86376863d0b92 0x8a413e813101d1 0x192c334840d005e)) (q (w 0x5740ad894f0d0e 0x1b84190845102ae 0xbe3ef87f907d6 0x113c14f894f10c5) (w 0x1fe401783ad071e 0x1b8423489c30fbe 0x12bc267402f87d6 0x19a44ea840c8263)))) (q (q (q (w 0x5740ad86870c96 0xeb43fc845102ae 0x1bc419c86350fbe 0xfac37486e1005e) (w 0xbe37384a70892 0x147a13ec9c907bd 0x9da190c4b510ce 0x55c49b440d8452)) (q (w 0x18d620784130d0e 0x67c27481f509bd 0x1b04375857d0a7e 0xfdc273850c8a7f) (w 0x130c241853f0b76 0xb8c16d86190922 0x1bc44b583390942 0x184423086df0dd6))) (q (q (w 0x18ec30e87bb0c5e 0x143637789211156 0x17642e588750645 0x14ec2bb457d854e) (w 0xb8c0c680190306 0x11f426b86330752 0x1bac153857d08ee 0x176423086c10dbe)) (q (w 0x16dc300894c8307 0x60c16d83b1075e 0x1b7c37582a70afa 0x17e437284610d82) (w 0x14343ef863b097a 0x1bd437786f30dda 0x1b8401784490c6a 0xbe25386e90dce))))) (q (q (q (q (w 0xc8c14d82d704f9 0x1b9417882a712ce 0xcbc37687df0b96 0x60e01786e708ae) (w 0xd9c2dd84e709b9 0xf7c24084830a7e 0xb8c16d84c30922 0x184430e88ab05ae)) (q (w 0x1eec31d892112d6 0x1b7c37586ed08c2 0x128422b832f0de6 0x1bc437a81830dde) (w 0x60e01786e706ba 0x1ef216dc39f1311 0x1b94153898905ae 0x1bb43ef85cb08d2))) (q (q (w 0x15e40cf435d805e 0x93417184910a72 0x18c44b584a1049e 0x11f40c687fb0de2) (w 0x1b0437582a708ee 0x102434383eb0dea 0x2484455863b0bf2 0x1bb437986ef08c2)) (q (w 0x1b9c0c1840512ce 0x60e1ae86e5005e 0xa741cfc30f04f9 0x1b9c0c1840708ae) (w 0xa6c1bd4449805e 0x101c1ae844912ce 0xbc18e86e10306 0x1f4422d41838dce)))) (q (q (q (w 0xdee1dd835d84fa 0x1b84224c8b3080a 0xbe01781830dce 0x1bb415388930755) (w 0x17642ef83d301d6 0xbc1f8836f0fbe 0x23ea0c1c6a50de6 0x27341e982a901fe)) (q (w 0x23e40c185d90bbe 0xdbc36086eb0fbe 0xfc418f83af0762 0x1ba4379802f0dea) (w 0x12d430141838dca 0x26ec05d86da894f 0xeac22283b10b76 0x1bac1b782a7074a))) (q (q (w 0xfb41f786c10dbe 0x17642e586e90dca 0x1bb4379802f0fbe 0x1bc423f87ee89af) (w 0x64197833908f6 0xb642dd88fb1376 0xeac1d883af00fe 0xa9c18f83d307a2)) (q (w 0x1b0436f86eb06de 0x1f7c2ef85d90b96 0x1bcc017863b0bf2 0x60c37684d70dca) (w 0xa744b340198dd2 0xfac4ac41838536 0x30435284590296 0x17642ef83ab0156))))))) (q (q (q (q (q (q (w 0x1bb436d82a70fbe 0x64379802f06de 0xdbc37240198dca 0x1bcc26bc8f7063f) (w 0x1bd401783f10dde 0x1b92286c0190dd2 0xc7c468453f854e 0x123c24f825b0dba)) (q (w 0x187445586ed08c2 0x1f7c31d89210bbe 0x6437782df0de6 0x135c28686e9005e) (w 0xbc00c86ef0de6 0x127c29f80a684b7 0x17e445588c1091e 0x118431d892112d6))) (q (q (w 0x1bcc37086f50dda 0xbc00c86ef05be 0x12aa053c25b0306 0xc2425f894d0b66) (w 0xc8c23b848f0582 0x24842e585f91156 0x118429f87df0c76 0xb7c05385030dda)) (q (w 0xbc37580190dde 0x129c34340198de6 0x273a053c3eb07e6 0x1764372825b86de) (w 0xbc1d686ed0fbe 0x4c200cc0190de6 0x18fc12d402f9182 0x96e05881448263)))) (q (q (q (w 0x9d218fc315053d 0x15cc29c44a784a6 0x136612684d889af 0x24ca286c2f30651) (w 0xf4c055813d01d6 0x4f62ec85df074e 0x1b941b7862d0fbe 0x15ce49686a48a7f)) (q (w 0xa7a2bcc15b02c2 0x24e22bec3bf12c6 0xeb429f45b38032 0x19a41e3857c8a7f) (w 0x6437186e10af2 0x179c225832f11e6 0x1bd429f86e70f76 0x1fa229fc3ad0de6))) (q (q (w 0x14fc374457d8082 0x18c61c487ca8a7f 0xdbc3ef813d11e5 0x1bcc37486e5027b) (w 0x15e44794635875a 0x1fa6176827c8f7b 0xf1c1df840f053e 0x19a41d687bc8fdf)) (q (w 0x1b8431a86e70fde 0x14fc37480190dc6 0xa3e14782b08a7f 0xba2158c2d70659) (w 0x13b2174c83b0b82 0x170626e84e3041a 0xf42277c4ef053d 0x12d428d46359226))))) (q (q (q (q (w 0x1fbe1d9898a8f7b 0xa7a433c999053d 0x18d243ac40f133a 0x643718921109a) (w 0x1394280463586de 0x18d631a86e49127 0x8a424b898704f5 0xecc1e8866905ae)) (q (w 0x18f409e884d0c2a 0x23461b786f11242 0x12b412385130de9 0xb5c24b884f093e) (w 0x17a42ed883507a2 0x3a22edc4510bce 0x2943f382290062 0x59434386a50cd2))) (q (q (w 0x11a42ed841102ba 0xd241a7829f0c96 0x18d419788d106ae 0x11a400c86e30dc2) (w 0xeaa074c6e506de 0x20ec29882ad0186 0xf440fe82dd05ca 0x21341d883af09c6)) (q (w 0x248409e85d50c3a 0x3a437784610c76 0x1b0436f86eb06de 0x3a637286db0dda) (w 0x74c1d9899b0cd1 0x18542f384c70896 0xcbc372863d0f76 0x2684371413d8de2)))) (q (q (q (w 0x3a437384690032 0x176e37486f30a7e 0xa441cc86230b81 0x113c25f83af08ee) (w 0x97c13b429188a2 0x15e433482290c47 0x128c43a82b70522 0x25ac24786f5093e)) (q (w 0x1b842d982d705da 0x6437186df0dd6 0x18742fc84610dca 0x179c49088ab0c76) (w 0x1bcc37786ed0f76 0x7cc26f42918de2 0x12942db817109d2 0x5e4152837d0dea))) (q (q (w 0x11e423b829f10ea 0x127c267847f090e 0xca416b82ed091e 0x1b7c37586e10522) (w 0x1b9400c86e30d82 0x18ec30e85f908c2 0x1bbc37689211156 0x58c32542918de6)) (q (w 0x103c20983510d0e 0x18942e0836707be 0x128425186f50b6e 0x1b7c37586e1027a) (w 0x187423080190dc6 0xebc1d884510c76 0x1eec2f3832f0896 0x4f637886e50dda)))))) (q (q (q (q (q (w 0x58c152c15d0ae5 0x127c43a83510c96 0xbb44b5848f0dea 0x1b8c370813d05ae) (w 0x248445584610032 0x1eec2f3832f08a2 0x192a09ec6ef0dda 0x4f41ab8411054a)) (q (w 0x179c148832f08a2 0x3a437385db0f76 0x64371853f0db6 0x18c2074c6f30dd2) (w 0xd9c3e7413d871e 0x26441f242918f96 0xa42152c2f30f96 0x15c42df429185e6))) (q (q (w 0x1046188888c86a3 0x1ec2252c1e904f1 0xc4c26742ef85de 0x15c61a4888e8a7f) (w 0xa7c1a7848712d1 0x21604285308ae7 0x12b43dc860d053d 0xcb4022814c8af3)) (q (w 0x124430c857c8b67 0x18f44b588ab0c2a 0x1b7c37584611242 0x1bbc37884a10032) (w 0x176e23f89688afb 0x183619582a108ee 0x2682318c2a10fb9 0x15f4376463588d2)))) (q (q (q (w 0x6437187b18c6a 0xfc437383fb07ee 0x1bd437986e901d2 0x179c2e982908f73) (w 0xa9419786e908a6 0x6437180e907d6 0x11a425884968523 0x3a41f886e705e6)) (q (w 0x174e00c86e30dd2 0x11dc29882c11075 0x246405f83a10072 0x2241b383e301d6) (w 0x123c28284df09ba 0xcbc19482d7092a 0x22ac43d85f908a6 0x1eec490863b0bce))) (q (q (w 0x1b7c37586ed08c2 0xfec1fb83eb0d82 0x1ba407483f10dce 0x1b9437780190dc6) (w 0x1bcc3dc86f50ba6 0x246401b80848113 0xe641ce82ad09c6 0x18ec43d85f9129a)) (q (w 0x180437684611242 0x2241d8883b0b6e 0x12f42e986ef0dca 0x1b0436f86eb0f72) (w 0x1ba407483fb07ee 0x1252042c6f50de6 0x21ec4254089833a 0x1bbc23089211156))))) (q (q (q (q (w 0x1a1c08983e505e6 0xfc437383eb07fe 0x6437186e901d2 0x1bcc04286a50dda) (w 0xb5c4b540858dea 0x176430f42c18652 0x114c31883a48ba7 0x1eec3ef85e70bb2)) (q (w 0xdbc37480190dc6 0x180637386f30dca 0x3a437480a70109 0x248443d85c0814f) (w 0x1bb405386ef08c2 0x18041d885b70c4a 0xfbc1f686e506de 0x1ba436f86eb0dce))) (q (q (w 0x1bcc042850301d2 0x12fc26786f0814f 0x127c150847708fe 0x114c247832f0656) (w 0x18ec2f388ab0bf2 0x1bbc23087bb1242 0x1ba41ef87cb05ae 0x6437180e907d6)) (q (w 0x180637986ed014e 0x114c44c832f1321 0x24842f388ab10f6 0x18c637784610f76) (w 0x18c405382910dc9 0x3a41f586e90c02 0x6437180a7010a 0xc82148c6f30dda)))) (q (q (q (w 0x6437183eb05e6 0xc860748085014e 0x137c4df86410db5 0x20ec27285cd09ba) (w 0x127c161818d0a32 0xa84247847708fa 0x1bac194832b05ae 0x118400c86e30dbe)) (q (w 0x17e4490887b1156 0x219a0c6c6ed0c76 0xbb40b980c9004e 0x1a941ef847d1326) (w 0x170431383670732 0x16dc33486250db6 0x63437283b10766 0x17e44e3889901d6))) (q (q (w 0x18ec2a388ab10f6 0x1bbc23087df1242 0x1b7c37586e10642 0xf2428183eb0dd2) (w 0x21405380190dc6 0xa441c286f30dda 0xacc195402781d2 0x10a42f584c8810b)) (q (w 0x5744de40a7868a 0x18ec2fc860c831b 0x1bbc376857d08c2 0xfec1fb83eb054a) (w 0x1bd41f886e70de6 0x6437186e901d2 0xa441ab87b08523 0x64371818d0c96))))))))) (q (q (q (q (q (q (q (q (w 0x1b9c1fd83f7004e 0x1bd41ff868707e2 0x9e37986e901d2 0xe920c6c36f074d) (w 0x984206429186de 0xfac40e8026854b 0x208c22d402781d2 0x1b8c013818301d3)) (q (w 0x22ea159c6e10032 0x6437181831046 0xacc20d89670dc2 0x18fc14842b3804e) (w 0x10aa148c32b0542 0xa4437242c392e2 0x9c0c18823075a 0x1b9c37080190dc6))) (q (q (w 0xc8640082368523 0x208c14882c308ad 0x6437186e10306 0x22ca148c2b3004e) (w 0x1b8401382b3880a 0x258c45942c38522 0x208c161845a8733 0x6437180270306)) (q (w 0x118416042c38dc2 0x1bb423489a10dde 0x1b8c37081831046 0x1bd414880270032) (w 0xb0437085728583 0xa441618457080a 0x1b8c01381831046 0xa4637986e10032)))) (q (q (q (w 0xb06459840504f9 0x6437181831029 0x22e401382910dc2 0x1b8c01381831046) (w 0x208c22e86e10032 0x6437186e10306 0x13f42ba4019804e 0x9c25c84ce804f)) (q (w 0x97c18c851a804f 0x1b8416984fd053e 0x12dc2774183871e 0x121c12f851f0a3a) (w 0x7ac26942918dc2 0x1bd429786f10972 0xe5414f42c38a5a 0xa4412f83150a36))) (q (q (w 0xa4637082cf0996 0x12e4169c1eb09a1 0x1bc416184b98522 0x132e29686f50a5e) (w 0x7ac37844dd8dd2 0x1bba277c0190a56 0x22cc25786e50bae 0x14ac37886e1075a)) (q (w 0x13bc269845d093e 0x1bc437186ed0de6 0x137437380190a56 0x21ca277c0190dea) (w 0x1bb4372845907d6 0xd641dd86f308d2 0x14ac37884ef1182 0x137437386e10dea))))) (q (q (q (q (w 0xf0420c43598032 0x1b84277c45d08b6 0x13f600c835909ba 0xc5c279c4f30a31) (w 0xc5e37088b30f56 0x146618b86e11269 0x15ce16f85c710d1 0x15cc37784b512a9)) (q (w 0x1bcc37686e506de 0xa6422c83eb08d2 0x13f419783170a32 0x137437186e70dc2) (w 0x8da18bc3590032 0x132c00c43598a92 0x1b843d788b28997 0x6429586f106a6))) (q (q (w 0x117426586e9062e 0xc5c29586f106a6 0x132c37480190dea 0x22cc20c881289bb) (w 0xc5c37084fd8782 0x204426e84cb0dd2 0x1ba418b86e109ba 0x2d441943178996)) (q (w 0x1bb436d844d054e 0xeb44d8864b0676 0xf1c33489ad0dca 0x14bc378852d0dea) (w 0x9c1f5840f0306 0x1bd429786f10dc2 0xe2447e41838a5a 0xb4c25b84ad053e)))) (q (q (q (w 0x60c16687ab0522 0x14bc29686f10dea 0x1b8c18b80190dc2 0xeec20289ca8307) (w 0x1b8429586f11166 0xb4e203845a8523 0x6418b82910dea 0xe7a1e3c1830dd2)) (q (w 0x101c1e388b30776 0x60c37482910dea 0x60e18b80190dc2 0x1b8429683990dd1) (w 0x9c45c840e8523 0x1bd4370852f0de2 0xeec20387e8804f 0x1bd401386e91166))) (q (q (w 0xc5c00c86e10522 0xd1c45940278306 0x123c30b82348523 0x1bcc36d846103f6) (w 0xb5c07586ed0dba 0xf7c1f1824704ae 0x1bbc1c883890a3a 0x21d42bc829f093e)) (q (w 0x14b437886f50692 0x1eac14886e90a5e 0x643708027059a 0x1ba2013c183062e) (w 0x9c00c82c308ba 0x230420184588307 0x14b429586e90de2 0xc5c00c86e10dea)))))) (q (q (q (q (q (w 0x1bc2161c183004e 0x64374852f0972 0x116200cc2c30306 0x9c18b82c3080e) (w 0x3ec1e940198032 0x60e086882a804f 0x1b6a161c1a90489 0x934289431780b2)) (q (w 0xe260ca81cc8693 0x1bf20c1c10f0305 0xd5c194439980ce 0x3f4080853c873f) (w 0x3fc081853a878f 0x106c20b829e8207 0x12de09083e8889b 0x1bf225cc1170485))) (q (q (w 0x79c0e644cb80ae 0x146608d883c89bb 0x24522b9c18703a1 0x2641ef45798076) (w 0xbc459409987ca 0x79c0e7402f8776 0xcb418782fc83cf 0x46441543df8656)) (q (w 0xc4c17c457d823a 0x116a2dbc49d0932 0x1f9c0c145c786aa 0x7a44b745cd829a) (w 0xcac18888b48baf 0x18064ad85eb8652 0x32a30bc45d0b8e 0x16437e40cb8046)))) (q (q (q (w 0x90c04b823e8c63 0x190607d862a8c7f 0x742325c1e509a5 0x58c341466982e6) (w 0x1a9620783e28d0f 0xc7a360c49f098d 0xc7e1f483e50716 0x162a1c5c1990f01)) (q (w 0xe2c38d458b8a4e 0x1b8642382348717 0xcb419482c5063d 0x5fc0bb886c858b) (w 0x1b8e0ec864e863f 0xaba373c1fb09c1 0x13821a8c27f06a2 0x16140e346eb90f6))) (q (q (w 0x1bbe0fd82188ddb 0x13c2378c0590cb1 0x5f43bf44f18a2a 0x7c412582328a2b) (w 0x105c41146f584ca 0x1ec622c845d0f5f 0x1ee606380c91009 0x117204bc09702a1)) (q (w 0xd5430b46018c02 0x11623e5c38d0c2f 0x49c0a647cf8522 0x13f627e88108fd3) (w 0x22e420c4813871a 0x204e409881e902b 0xe3427dc4fb08b1 0x1eac1c785ea9067))))) (q (q (q (q (w 0x17ae419881f0e66 0x211e13c81af10d5 0x144c123824d11ba 0x22043498613106a) (w 0x238c20b81d90942 0x117419783531046 0x1dec41983eb0bd6 0xe3429187751026)) (q (w 0x207c39987cb0cae 0x185436084988bd7 0x8742c5858d032a 0x237c0be814f0156) (w 0xd4c47181d908d2 0xe342938523065e 0x207c39987cb0cae 0xe3430084370ffa))) (q (q (w 0x10dc40f87330442 0x17ac412838d09f6 0x116a27dc80d086e 0xe3422c85238522) (w 0x32415a85b28b17 0x10dc3fe814f0f72 0x16ce40f838d069a 0x162a2f5c5f7029d)) (q (w 0xf7c0d487e9082e 0x2014010802303a2 0x53404885b30bd6 0x1ff427d88e1029e) (w 0xe3421b87331046 0x8c40244fb903e 0x24427d832b116e 0x1ff421b814f029a)))) (q (q (q (w 0x121c26744fb903e 0x1264189849c899f 0x180602c865e8b67 0x19c32346138eb2) (w 0x15432946c180b2 0x1a9a360c6c10d5a 0x1aca3dcc26f04d6 0x145438147cb80ce)) (q (w 0x204e06083a68a2b 0x1c5435680f10d1d 0x1aec078869c904b 0xffc22748338e46) (w 0x213e25884989097 0x14a2439c52f1235 0x14ec2bd45418a82 0x1ffc353419f833e))) (q (q (w 0x21d613589528fff 0x21d441b82670db5 0x1bda41bc99504f2 0x732134c26d04d2) (w 0x20dc43ac2790362 0x99c0ee86da906f 0x77441b488d84ca 0x22663dc891e911f)) (q (w 0x90c08e87e710ad 0x22640d7883f1132 0x90c3f3857c90af 0x226442b826b035e) (w 0x9c44468839111e 0x9a43ff4271906e 0x96612c886a8afb 0x1ffe1f883f30d41))))))) (q (q (q (q (q (q (w 0x1c6c08e81191011 0x115e1f58456906f 0x1c5241cc8c109a9 0xfcc345485780b2) (w 0x17d4232488d8e36 0x22d616f8322911f 0xbee1f488eb05f5 0x193245bc0590c99)) (q (w 0x9ac38146318c62 0xffc3bd48b98dd2 0x10aa3ffc7ff0d26 0x1b9245dc459118a) (w 0x9e2468c6ff04d6 0x118438348dd835e 0x94c4c2889891bf 0xb8416c88ee9133))) (q (q (w 0xb860ee827a85b3 0xbea470c1a90939 0x10aa448c0091122 0x2192215c2990536) (w 0x10ac46747ff8ffe 0x23ae25086b890cb 0x226447bc1dd1329 0xd6c1af829e9133)) (q (w 0x244e01081ce91f7 0xc5420c840f0849 0x114220fc395083e 0x107c28f44258672) (w 0x13e413a441f8a36 0x247e16f83d49237 0x1f52496c11707c5 0x12423eac52b0942)))) (q (q (q (w 0xfc435849338332 0xac01487c4926b 0x11843e4863c8053 0x99c07d89788057) (w 0x1f26010887e8f8b 0x5342fb8091001e 0x1b6c2be86fb029e 0x17de13282670456)) (q (w 0x24de14d829d06c5 0x24e63c083b30cf5 0x253633f83b30f09 0x253e0ee825f04e9) (w 0x99413382e10db5 0x732132c5f704e2 0xd8436041a5834a 0x54c12d426786a6))) (q (q (w 0x9c6114892684b7 0x17de38583390df9 0x1932493c4090fe1 0x32441544cb8996) (w 0xbb44594953818e 0xe561ca84f092ab 0x1042134c89904d1 0x10ec4a444118512)) (q (w 0x13c629588808877 0x21f21a7c34f099d 0x10fc40944cf8a56 0x63621b818c887f) (w 0x242221bc43910d1 0x14bc21248138872 0x21a641488fc884b 0xba21bbc28306ed))))) (q (q (q (q (w 0x10e409842e98502 0x67e0b5819e8263 0xc7a43ec11b1121 0xeec160431f82d2) (w 0x126402382f88583 0x14bc30c42f9892e 0x10c621887ee8c33 0x1aa212c4330849)) (q (w 0xbf2035c5370a9e 0xf8a1edc04507b6 0x118423c443387d6 0x1fbe17982c48a9f) (w 0x22063ae833b0cc5 0x2246322833b0d1d 0x73a484c2a708f5 0xb5c193494982e6))) (q (q (w 0xc17b853292b3 0x259e16f849485ef 0xbe244dc1e51135 0xfd43bc496988d2) (w 0x114092496b8d3e 0x15f2092c63f0486 0x3b429e457d9132 0x220c278497181de)) (q (w 0x22643544883899e 0x174c270497984ca 0x174e0dc849889c3 0x10ca4c2c1d90c8d) (w 0xa9c356443386ce 0x262e0fd821a930f 0x1bf24c8c4110651 0x21624c9c75502fa)))) (q (q (q (w 0x99436e499980b2 0x3c4349499d8032 0x87c1d084e2933f 0xc29943a188fa) (w 0x215e42b864e8a67 0x26ae132826b0ded 0x267a4d6c0590c9d 0x22b410c499f820a)) (q (w 0x9ac230817d1266 0xe0c4c648ad83f6 0xaf40c88485060a 0x11f424a84e309be) (w 0x66445681c708f2 0x18143e3858308c2 0x8642c4887b0b1a 0x1216135817d03f6))) (q (q (w 0x1d6a456c187039d 0x19ca4c6c66100b2 0x1c224d8c0c10162 0x20124d9c6f70332) (w 0x26d62f8880907e6 0x26f62f881630c1d 0x26fe0b181610c85 0x1a0a377c2650ddd)) (q (w 0x1a2a4e1c0fb020a 0x2cc37f49c981e6 0x19624d8c9b10cd6 0x124a4e6c15902b6) (w 0x14a24e7c49f05ae 0x21c27146ed8dda 0x275e02a86bc93ab 0xd5c26a49dd8cc2)))))) (q (q (q (q (q (w 0x994295863c93bf 0x71c01c886c93c3 0x278e078825a90db 0x1d42494c2651251) (w 0x1bc43a849e5865a 0x1f2e3e587508de3 0x5c24f3c1f9043d 0x27a6238818b0426)) (q (w 0x53a373c36f0dcd 0x5f43c949eb818e 0x27be250893293db 0x1c524f8c1e304f1) (w 0x2124f9c2651132 0xcf44a040859046 0xc841ea49f58a56 0x195402a86ae8643))) (q (q (w 0x1f8c23d49f78dca 0xfec1fb85ba93f3 0x27ee2f9846487ef 0x1324262833f0f4d) (w 0x1d3403386ae898b 0x12602481328f4f 0x114241ec10d1079 0x12a2285c4c70a16)) (q (w 0x181424844a98616 0x27fe1f8845093fb 0x1eea500c1010a61 0x27f44f04a0384ca) (w 0xd642944a058942 0x1d7c082891086b3 0x21ba503c2d705e6 0xd5422e486f88fe)))) (q (q (q (w 0x116420b88fa9413 0x25cc4838a0b88ba 0xc01283de941b 0xf52507c1d10ae6) (w 0x1a42246c513091a 0x1cbc07580f1124e 0x258e1a389629423 0x25ba509c1730395)) (q (w 0x22cc4104a1583ba 0x285e220896392c6 0xd1430a87f90a15 0xe343b089e10fbe) (w 0x20b2285c52b04ca 0x6c45094615848e 0x284e0ee887493c3 0x28460828a110ebd))) (q (q (w 0x5343f285eb024d 0x14ac1a289fe9433 0x286e05e853093ff 0x9a50ec347120d) (w 0x121c41c4a1f87e6 0x272c1dd8458890f 0xe4e1c981389073 0x23ea453c265114d)) (q (w 0xef622c845b077a 0x1efa4e5c1fb1251 0x277a510c26507e6 0xc6414f4a2388fe) (w 0x1952431c4d310c6 0x7b45114a2580aa 0x277e0f689de9447 0xb12513c143043d))))) (q (q (q (q (w 0x1cbc033874d140e 0x281e082875f01d6 0x14e4500c0fd1401 0x1bd4513817b02ea) (w 0x14a42a485911256 0x281c4534a2984ca 0x14a42a487df0bbe 0x28a40cc876704ca)) (q (w 0x1b2c357852d03f6 0x1bba503c72d0ec6 0x281c12381c51276 0x7ec29485911452) (w 0xe343b0852d0ed6 0x99436587630e5a 0x1db450986e50dfe 0x286a49dc6af0e2e))) (q (q (w 0x218c22d4a07816e 0x195450481ed12b6 0x19c02a82670e9a 0x200c490852b0ed2) (w 0x22ca133c6af0e5e 0x1d3432a8a0912e6 0x934348806700aa 0x9943978267046e)) (q (w 0x162a133c6af1422 0x1ff45128a090566 0x1abc39782670882 0x5ec0ba85fa84cf) (w 0x22cc5044441832e 0x1543a6865505de 0x6643b3872f00ce 0x1abc3b686e504ce)))) (q (q (q (w 0x99e38b8a131276 0x1442177c1eb12dd 0x6642a0420d841a 0x24fc294454184ca) (w 0x52c055876502fa 0x1dac0fd826501d6 0x24a41c687610a5a 0x7ec3b0852d071a)) (q (w 0x594285493b8ed6 0x8a433981e90caa 0x9e413b876903a6 0x91c126869105de) (w 0x1bfc38b87611276 0x99c3b68a130dca 0x24ee4a388488a17 0x872370c2650dc1))) (q (q (w 0x22cc3fd495b928e 0x2846459845c8ff7 0x286e20b841b1046 0x106c459458b8b16) (w 0x24ea512c45b08ba 0x1dac0fd817d12ca 0x99c38b86e50dfe 0x1d32133c7651426)) (q (w 0x164429480590b16 0x1674132872f0dde 0x1da40f4852b0caa 0x9dc348822105de) (w 0x99c123824d04f2 0x1c5c3b6850b0ed6 0x99e50986e50dfe 0x2ac0a181470d5d)))))))) (q (q (q (q (q (q (q (w 0x229c10f850b81d6 0x200c2c8876b03f6 0x9940be89210a52 0x21443b4852f0dfe) (w 0x1b941c687170eca 0x24ee3b082671426 0x28ae030805b0a75 0x142e132850b1255)) (q (w 0xd0c30385af055d 0x11ec26484c50672 0x2bc11343438a5e 0x120c2b6886d0b2e) (w 0x83c0be80130686 0x87c28581990386 0x16442fc86110dde 0x14a431d87bb0b0a))) (q (q (w 0x7ec42887690a5e 0x1d8c396817d0ed6 0x1bfc38b82650d96 0x99c2818a130dca) (w 0x1d9449d8761071a 0xd0e25684d2815f 0x1aba23dc36108b5 0xe3c43144c59362)) (q (w 0x142e5158170871f 0x1b822b6c0590ca9 0x13ba2cbc6ff12ca 0x1e9c02a865506aa) (w 0x11622d7c6af0e5e 0x1d3227fc51d09fe 0x16742cb456d8ada 0x1dac37f85af03f6)))) (q (q (q (w 0x7a41a6856c8b2f 0x9e413b84ff0832 0x1cbc2778597048e 0x15b6110862289ff) (w 0x284c372871709fe 0x126a057c0af04ce 0x66411942678372 0x165e23084e289ff)) (q (w 0x1252210c4210955 0x16be23089211156 0x1162311c2df1151 0x116c1ad86cb9166) (w 0x1b841af84188dc3 0x28923d3c4ef0ec7 0x42a431c4171182 0xeaa085c5370ab2))) (q (q (w 0x189a2acc27f0506 0x1d5a31bc0c10c6e 0xa9c44a486d80ce 0x24ee02a86449153) (w 0x1a9a516c52b0f05 0x2d43334a2f8732 0x1643304a319362 0x28d603386bc9467)) (q (w 0x24642ef839b07a5 0xe9a51bc8f30fbe 0x23cc48c85d90796 0xa9c0154a398fbe) (w 0xce43e04a3b82fa 0x28fe03386ba947b 0x178249ac9350d7d 0xfe42dd45e18ee2))))) (q (q (q (q (w 0x41451b43f987fa 0x28de02c868e87fb 0x290638a80670d51 0x209603388251231) (w 0x1912521c0550c9d 0xc041ea4a37946e 0xfbc49087bf109a 0x291e0268136948b)) (q (w 0x291a524c1050ded 0x1554062426384c6 0x15560be8908818b 0x1d62484c2a708f9) (w 0x198a523c7570942 0x1643234a4b80b2 0xefc05280e4949b 0x7ec1b784e2877f))) (q (q (w 0x29460de84d0949f 0x294e3cf83f10ee9 0x295608381090a75 0xf9a2b2c565044d) (w 0xdac2d843e787d6 0x250e0cc894294af 0x153a52cc1570d15 0x21443cd4a5b82fa)) (q (w 0x5743224a5d8f3e 0x28fc3ac4a5f82ae 0x26164c286ba947f 0x193a530c0f10c55) (w 0x14b43d14a6382ba 0x6643cd4a658a5e 0x1a1c3234a678e46 0x1b8c391468794be)))) (q (q (q (w 0x22644d5899c8dc7 0x297e0ab890a9357 0x29a633180570d7d 0x29ae356815d0ca5) (w 0x1292536c1550d29 0x2cc51c4a6f84a6 0x55c3324a398766 0x5843414a7182b6)) (q (w 0x2092538ca710cce 0xa9c3ca47b98f72 0x19940b28644904b 0x97c25249bf937e) (w 0x5740b2866694e7 0x191c0ad864294eb 0xecc33c464394ea 0x19c40b0868e94eb))) (q (q (w 0x90e08882428ce3 0x193a53bc1e904e5 0x51402a8657020a 0x29ee19586c094f3) (w 0x29f63ad833b0cc1 0x29fe39381990f3d 0x1c623dec25f0f79 0x271432e488d911a)) (q (w 0x242c48286929503 0x2a1602c87549507 0xffc4484a878cb6 0x24e43b348819102) (w 0x19b41d987169123 0x7ac52882788e2f 0x1e416880329273 0xc441ed403380ea)))))) (q (q (q (q (q (w 0x27a60b489e887b7 0x8da11ac2650469 0x99411c423784ca 0x8ce13282328473) (w 0x22d2487c265121d 0x10bc50f48b58872 0x297e21a8a5e943f 0x278a12dc26d04b5)) (q (w 0x10bc4ff49e384da 0x263e237898e885f 0x121a190c2650641 0x11bc25444878536) (w 0x11060b684408953 0x178231bc26d0c6d 0x11bc21045e18e62 0x1cc6132892a8843))) (q (q (w 0x29a21ac4350c15 0x5b42fd40a78a5e 0xd6613283588bf7 0x1362305c43d1475) (w 0xa6c04244d984ca 0x24ae1378a26810b 0x262a293c5271355 0x9b44a8498b84ca)) (q (w 0x10e621c891e92a3 0x121a27fc26509fd 0x9944a144878526 0x25062958940923f) (w 0x19ba305c26b0c15 0x19b2337c5f102c2 0x1d5a4a1c64f02ca 0x1ada4d5c65d00b2)))) (q (q (q (w 0x3c45214987930e 0x2ce059890a93ff 0x8f607581ef0479 0x1a2a513c0fb0d41) (w 0x116251dc71907ea 0x19121c9c4170726 0x24343334a4382b2 0x1aec0a9869c921b)) (q (w 0x12e612a84b89513 0x23ec545c90708b9 0x2a361de8403080a 0x290e48681531485) (w 0xea40c682a70ee5 0x15662ac872c951f 0x1cb634c80fb0ee5 0x2a4632d80570ea9))) (q (q (w 0x1a1c32c8a6d0d65 0x1a6405986b68cb3 0x2ce3b2871f0cf2 0xd42343ca890cf9) (w 0x1a5200dc4790036 0x7740d24a6d82a6 0x9740ee8274834b 0x1c94530879c9513)) (q (w 0x57c3234a618d3e 0x2436521890d0d06 0x290e12381950465 0x1ac2549c17310fd) (w 0x206a54ac9c3133e 0x10a240dc41d04c2 0x22fc0074a9782ba 0x148624f85209533))))) (q (q (q (q (w 0x2a6e38a85670e9d 0x138a54ec41307c5 0x165a54fc16d02de 0x6c444b459786de) (w 0x1ae421c86ac9543 0xbb617683e09547 0x9f252bc37314ad 0x255213ec29d0626)) (q (w 0x25ec47e49558512 0x2ac110898a91fb 0x131651884c492f7 0x215642a8a170719) (w 0x1ff2092c1250939 0x266430747fd90aa 0x2666314845a90ab 0x186c3474a1791a6))) (q (q (w 0x2a9621e875c9463 0x1ff40a683db0651 0x2a96552876c954f 0x2aa6348843d0d1d) (w 0x1de03b81b700f5 0xa222bc3ad08ad 0xa606a80d7013e 0x1c24344862b0ded)) (q (w 0xf044c8881e813f 0x3561c6845d08b6 0xe3422e83c1142d 0x116c06a8aa701af) (w 0x143406b462b871a 0xe3206ac62b01aa 0x74c4ca40d788b2 0xe32286c4fb015e)))) (q (q (q (w 0x91c423458b8b16 0xcbc1fa850d1106 0xd4c47187670ebe 0x1a4405780d5071a) (w 0x13ec40f872f0b16 0x1db420c88668a1b 0xd1c1a6872f0a1a 0x3541c684fb103e)) (q (w 0x162e46185e48a1b 0x22b2315c743053d 0x76446c814f1226 0x235c126888303a6) (w 0x230447d8aa911b6 0xcbc1f584030812 0xe343fe850d01aa 0x11623afc8d511a6))) (q (q (w 0x2a9438a875f06f6 0xe34057843d0a1a 0x115445f882086f7 0x10f61c6850d01aa) (w 0x143441189551179 0x11641c683bb01aa 0x21e41c6837b087a 0xb021bdc50d0ffa)) (q (w 0x23f43f8845907ba 0xdec203882901aa 0x219a21ec50d071a 0x20a406a8347069a) (w 0x10f4286838d080e 0x11a416d40d586f6 0xb6e06a87fd103e 0x20a417888b301ad))))))) (q (q (q (q (q (q (w 0xb6c40f838d01aa 0x18d427d80ae81af 0x260a06bc0d701aa 0x35c16dc4691032) (w 0x12b417c40d581aa 0xdee06a87ba81af 0x10e21c6ca270ef5 0x15c32b443d924a)) (q (w 0x35454d80d50ace 0x35408283d288ab 0x1aca27dc9050bba 0x14363218677139a) (w 0x10e22eec97d099d 0x934190464392ca 0x1d7e16f80d501f6 0x108a278c5dd09e1))) (q (q (w 0x134a14cc2990536 0x10f43c0429b8962 0x1172211c0d50ea2 0x25b42ff443d86be) (w 0x24e04982048bbb 0x1eee26788070871 0x1aea3f8c0d51405 0x3543df47fd91d6)) (q (w 0x188e25086228f7f 0x26ba403c2df1205 0xce435d481f895a 0x215c4ce48678d5a) (w 0x196c0be864c90f3 0x21e606a88789107 0x1d743ab8a470921 0x1e540be870a917b)))) (q (q (q (w 0x299451687869183 0x18ee06a863a91a7 0x51246ac0d511e9 0x3541d2414581aa) (w 0x114e06a8452874b 0xf52227c0d5089d 0x3541e943d581aa 0xf4606a83d087a7)) (q (w 0x112a228c0d508a1 0x3541d4444b81aa 0xeae06a83aa8753 0xf5a1d3c0d5074d) (w 0x35419143d781aa 0x235e06a88f28647 0x242a214c0d50851 0x3543f048d981aa))) (q (q (w 0x14a606a85288fc3 0x1f7a46dc0d51241 0x35431e47df81aa 0x238e06a89ba8c7b) (w 0x2462398c0d50e61 0x35426c48eb81aa 0x23ce06a89b889b3 0x62175c0d505d5)) (q (w 0x3543e0401981aa 0x1f1606a87c48f83 0x1f52013c0d5004d 0x35401547d581aa) (w 0x96e06a825a8057 0x29a47ac0d51339 0x35449440a781aa 0xc8606a832091fb))))) (q (q (q (q (w 0x27d2485c0d513c5 0x354502491381aa 0x123606a848c9233 0x25022a0c0d50a81) (w 0x354514492181aa 0x24a606a8a20924b 0x1bb22d7c0d50b5d 0x3541fe46ed81aa)) (q (w 0x250606a8a4487fb 0x28e21acc0d506b1 0x3544e5495581aa 0x260e06a8a8e92fb) (w 0x29e24c8c0d51505 0x354059499581aa 0x212e06a884a8167 0x248a3dcc0d50f71))) (q (q (w 0x3542ac492381aa 0x267606a8a3c8ab3 0x2a5a2b3c0d50acd 0x21443d240d581aa) (w 0xca4189897e935f 0x1bca189c35309a6 0x198435e897f80aa 0xd4c1e0845c9373)) (q (w 0x272e20887f49377 0xd4c45984f70a7d 0x14fc4e588408a7f 0xd4c3a389bb0652) (w 0x7944c686f28a7f 0x117422d838f03da 0x62420c53f0e8e 0x272e02c89bb839a)))) (q (q (q (w 0x644e6c1e510e9 0x21041b0866100b2 0x14fe29f875b0a4a 0x1a9a420c5d90751) (w 0x62262c9b1098a 0x209c2a549e380ce 0x280e414883893eb 0x11741ca84cd0a01)) (q (w 0x9dc13d8a03140b 0x280c27b89389407 0x280c27c89389407 0x9d427c84d09407) (w 0x158442683d2942f 0x51448289c89443 0x21ac0d984d0920b 0x68c12c49c989f2))) (q (q (w 0x4960d48124944f 0x6a61db83b90b75 0x131a1dbc38f08b9 0x179c30884510616) (w 0xfbc228430b867e 0x2b429e43b98662 0xe0404385b0815b 0x32406385e48703)) (q (w 0x5942eb86609453 0x28b64b68a290cfe 0x198451cc1e91335 0x1a7c0b081630cfe) (w 0x36c4064a2d945a 0x33600180cc81b7 0x13403ac1e900e9 0x24406685e5003a)))))) (q (q (q (q (q (w 0x1a7a066c69f0cc2 0x9740994a3d809a 0x33434f8a3d01b6 0x5740ab867f0cc2) (w 0x33651686bd02b6 0x198406dc5d70d3d 0x1f2099c15d02ae 0x1af203ec0e30f56)) (q (w 0x33409980e3829e 0x25cc4598a0a819b 0x3343c287470267 0x1e143a38a24945b) (w 0xa444c64a3d819a 0x1d1c51e80cd0f0a 0x28f65168a150de6 0x29164c68a150031))) (q (q (w 0x291e13288990e49 0x1174226834d148a 0x1d1c5168a3d08b2 0x1e721a6c0cd0f0a) (w 0x184431784f112d2 0xd6c1978a4706f6 0x116420183eb1032 0x57c330874711f6)) (q (w 0x1e1433f834d0d3e 0x1d1c47d83bb019a 0x57c33080cd0f0a 0xd6e33f834d0d3e) (w 0xb6447780f907a9 0xea41d382a30552 0x2d43ef85d90bbe 0x10143bc870d148e)))) (q (q (q (w 0xfac459876b05fe 0xd6c22e845b075a 0x1e1436b878f0e8e 0xd3433f869f019a) (w 0x1d1c27740f98eb6 0x1d1c3b180cd0f0a 0x57c33080cd0f0a 0x1e9433f834d0d3e)) (q (w 0x1e9c3d240f981f2 0x3343c287470a56 0xa8c30b80f88547 0x198406687850e8e) (w 0x19fc1a6869f02be 0xd844ec890081f3 0x198407c87a103da 0x19fc1a6869f02be))) (q (q (w 0x33611480cd0f0a 0x203207cc37b0c5d 0xf0c21e40cd819a 0xaa6514814e8547) (w 0x239216cc1990e61 0x1e82166c2cd058e 0xd36297852d135e 0x18da1adc36f11a9)) (q (w 0xf5a30bc1fb01e2 0xb5c24b476386de 0xd3e1a7894a9033 0x1c8a472c4690931) (w 0x74400c490183f6 0x25a62ef84389297 0x195a4d7c1fb043d 0x17f42e584371396))))) (q (q (q (q (w 0x149423082a708ee 0x2c006860e8bfb 0x28a61b783d28c1f 0x23aa516c36f0755) (w 0x241438c4a3d81d6 0x1f3420f49059322 0xc3c17c441f895a 0x14ac3ae430f892e)) (q (w 0x12b62ec83aa892f 0x143a3e6c5910a51 0x1bac46d40f981f2 0x5ac0b784948dd7) (w 0x96e079825a9323 0x2ba522c35709a5 0x28544fb4a6594de 0x1aba4fbca650fce))) (q (q (w 0x27dc34881550fce 0x2ba4fbca650caa 0x56434886af122e 0x19544fb867302be) (w 0x90c35749f794ca 0x6bc0af81590d22 0x299432a82290ce6 0x90e13c8277015e)) (q (w 0x19cc41f856f0fed 0x1a440aa815f0d5e 0x1954057824304aa 0x113a121c9f714ca) (w 0x181431e444f87e2 0x128429580f88cab 0x19ce1a2845081f3 0x1a461de82a30831)))) (q (q (q (w 0x2bc423c257108d 0x8663e6821893ef 0x1b9446889a70dd9 0x1f364fb876d0a56) (w 0x1676372859d0dfd 0x7bc10c46e58f9a 0x88446886ff047e 0x27dc3b6852b101a)) (q (w 0x1b940ca859d015e 0xf5210cc0af04a6 0x95c47f459d87e6 0x1db64d2821e8dcb) (w 0x8623e6c2211019 0x1f7a10cc0af11ee 0x3ac1ea48d18b96 0x1da44cb80ae91ef))) (q (q (w 0xfc43df40af8432 0x23fe31484588433 0x269613288990ded 0x20c1bf803b0b61) (w 0x177c4a080270876 0x3c447587df0026 0x16c63df88d7057e 0x16ea4d3c1950935)) (q (w 0x10da2ddc3af0762 0x20c40c6443791a2 0x1efa418c3b308a6 0x16724fbc52d07fe) (w 0x6542b9459d81f6 0x53c02188a294cb 0x1f243f2882b029a 0x21043ef48a3829e)))))))))) (q (q (q (q (w 0x186c3444841854e 0x1f9c461882a94f3 0x2a3e3358a838a32 0xca419582c70821) (w 0x195632a8494858f 0x1a2a54bc2c708b5 0x10ee34186930876 0x2a6e3bb81050e45)) (q (w 0x13fa49fc93f0a51 0x7ec37481991142 0x1dfc2308703039a 0x6d40d882530e36) (w 0x1e1416b8781048e 0x774552c2791143 0x12542a287da954f 0x99455386e90332))) (q (q (w 0x21ac3bf871b08c2 0x2a940e981af0e06 0x1e0416b87851142 0x150c2fc83a08a8b) (w 0x5f42bf858110f6 0x1dfc3b081fb0fb6 0x21ac38d81990e06 0x6bc0da81d30f02)) (q (w 0x15fe15089e48743 0x1dfa1d0c3a10f09 0x22e41d0878508c2 0xe860ee87810dd2) (w 0x257c52d458184f2 0x168c12f87c711a6 0x7ec374854109fe 0x6c438181cd0efe)))) (q (w 0x1e042c08247037a 0x146c46945818742 0x21ac4e484f50366 0xaa450c253094e) (w 0x22e40be860b0afe 0x68e0d1857f8dd2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(12,11677450286),(13,487301631484064890391735115939970007236679),(15,13355909257),(19,12765561280206010277917),(20,25577393810344079191474197003150556801400622465041),(21,38689869460746876463071270),(23,8892389116998886039746),(25,792717107032850566),(36,6936682921528617214091),(53,193138595101796551330933850118),(58,9731932296),(59,13959831688),(62,4482892896340643333590559902236808),(66,1013423729102307463),(68,13355924648406880313355),(69,995414277253963912),(70,8117522258917835604108),(73,12483715223),(75,98416962224275),(76,120960977551507),(79,777497073694557694128294322202),(83,34155991763778151360233489),(84,121508719665298),(86,1012654900665982928595003195398),(87,86),(89,86445059002895919177580576),(98,118477903405421912725274630),(101,109411608748178),(102,933921),(106,12987016787981636984849),(107,76473450479738995181469900),(109,9731719196),(113,10067263518),(116,1013430876666192066),(124,4612208498113751007292),(129,122407096840658888262115334),(133,1825580289944514897476308764278790),(146,581900130816564151434351984796),(152,316947410474810426097557692478),(153,123708078530705),(158,1058466323519676623),(162,10551816850933027127318),(184,1819509228529057826),(193,716158662817660982),(194,10847144907794660253702),(198,12618090910408166268950),(205,2170465435547780508135207559380998),(207,19949416053143155257720838),(208,1342130966160039946),(209,304926567561288442455141899466166095241271),(210,1925295),(212,123314123386405014953541657),(240,16174669994),(243,132502896558225),(256,11289920813158069854226),(257,11289920815357093109778),(262,114852675792873176225456179),(268,38690238350585757981720608),(281,1414163272303001642),(282,1414163272303001626),(283,1414163272302936090),(284,1414162721943142426),(286,846779545691775003),(289,704545),(300,16980074666),(301,10551947467966604615705),(305,1139531662541144209),(306,516155),(307,129206173704362),(308,516127),(312,12550643865),(318,130306893635789),(327,12027736546106740891654),(328,1013429227197423810),(332,1135030266232520905),(333,132506923434160),(337,123708548259985),(338,16979828889),(340,87421443194994),(343,12027664488512367419398),(344,13893156939),(345,1013431426891849922),(346,13423403142),(352,1013430327245881538),(353,1058448728716075162),(354,986402131405193370),(355,121510599196879),(358,1058466323519627465),(361,139103322202320),(364,4722848400468722704410),(365,1925307),(368,1507503),(371,12175256455500821782538),(372,262473514573395310948597170186),(373,454634856505781752285016908601761049657410),(374,8117553796213210980506),(375,1974429),(376,129207717552333),(379,15772278923),(380,8707921672962785788108),(381,8634062630277010899082),(382,1053962173263995018),(389,124524082295749764014538784),(391,8707921672962785812686),(393,72846414721437680665166000),(395,95662813659153),(399,255045873673483133110011969546),(400,27808651491857247890653210),(401,1504246261309063238),(402,113813010128967),(417,1139543212648169648),(420,114852675792881974466011165),(421,954878033860771985),(422,8657977441),(423,8892393622246908354754),(424,247614002861602096447494873094),(428,576493741612023834),(429,38689869393186286123597850),(430,1013430877136036052),(442,12470404365078758055954),(443,282280555275775397087943393298),(444,12470512453668838203410),(445,27717009470),(448,16617236416925606785221221818539524102),(452,11812593707),(453,8634085135073625366571),(454,9298140883638609731611),(455,8892326058356624605360),(457,1013427026764472460),(458,16443482301),(460,113253321924639),(463,132505044336785),(464,128657894285408),(465,1630414672786972770),(466,1540279456911474758),(467,1540279456911474710),(468,1540279456911376406),(469,1540278906820018198),(475,8892344074954157342896),(476,106390194929469433955590176),(478,1013430875457790097),(479,959367886237016214),(483,123615100291544634567647238),(488,1558296054712647754),(489,1558296054712647706),(490,1558296054712582170),(491,1558295504352788506),(493,128657693171867),(495,1053962173465280650),(499,986403780672307293),(507,123315045737123898500644930),(508,123314123386407213708361757),(510,2596388617443686728443721152725023),(518,1540249),(519,1139532216458084546),(520,121510599155912),(524,1139534415615557826),(527,9335137998013873062076),(528,37480832969660159670681634),(529,4746638506656493238599231621021722),(530,12987016787981905813536),(531,1135030266232520860),(532,12987016787981636993041),(533,1135028616763613340),(535,106390084321065885076029457),(536,12618009843415447429145),(537,120406858768467),(538,2596388617443280787467614304813078),(539,316944992623171196288982704190),(540,12765628834750780792858),(541,856720400505552597449374777372),(542,123709555286161),(543,12617969311018801094687),(544,247607957310063223079140941863),(548,123709756743874),(549,12987084341976316444752),(550,1013431425616593053),(551,106390195055573522862243872),(552,12987084341976316379168),(553,12987084341976047943712),(554,36225641522074530447049402923450884118),(555,123709017530457),(561,194620672491619),(562,194621209362531),(563,194621209395299),(564,227),(573,132506252443793),(578,19109924334234076596652248870003597359),(579,132506252288176),(582,63145347830456800377835441619514777626),(587,1135020364452995150),(594,1540241),(595,12550865072),(596,37480722275694266527842370),(597,1639378441600868428),(598,1932092074401251350),(603,986403780672577695),(604,120409073991837),(610,10604445719),(613,113259361779743),(615,14020088508102268911676),(619,1598832846787903522),(620,7708172398800220013494626989596701),(622,132502896590993),(624,1544798451580682290),(629,1675403390463148084),(630,1675407238955171892),(631,139103322112194),(632,114861530230040104836759632),(633,139104060408025),(637,27808651527885493341773846),(638,139103322104002),(639,11585037196439035723823),(645,247607957051772771202001788946),(646,1008893188151312417),(650,123151745146919),(652,120407194804371),(656,1139544860908814445),(657,1013430877001736386),(659,1425471),(660,28992077886),(664,14351864145614343323654),(665,13893189771),(666,14499438098204019736582),(667,14647012050793696149510),(668,1747451634491129890),(669,14942159955973048975366),(670,15089733908562725388294),(671,132506251698290),(672,4722848401019082522671),(673,3449143),(674,128657894498400),(675,3514655),(676,3547451),(677,14698438810),(679,13208386729564038815782),(681,3350805),(682,108202698242195238399959087),(683,3514649),(684,22951780374),(685,3416349),(686,3547421),(687,3383583),(690,3689605548510657396760),(691,38688983814345163366719510),(694,2072633),(695,12550660235),(696,1085484072456282306),(697,11745443974),(698,16980541660),(700,32039412254177977467813894),(702,1294399),(703,37222481359559405619505317575712759863),(704,1053965465825312827),(705,3481903),(706,3547439),(709,986375739367538802),(712,3547447),(714,1013394037120024630),(715,111829881547431942942285874),(717,3350841),(718,12765583798203610259485),(719,12550815898),(723,129207784169611),(726,124804368777350),(727,38689869460746876731506730),(728,1427383821771483912344348945554979221552750621),(729,129207784546474),(730,14647165200672710262850),(731,8670987648019868237962),(732,711649014735487006),(733,123314123386405015691821122),(734,80273610948710),(736,112443752373284640605765714),(739,123709823770769),(740,3481935),(741,3514703),(742,87421711753270),(745,129207784317098),(746,3449175),(747,1286289),(748,3514711),(749,16174940265),(750,8633792385158283837546),(751,3514715),(752,539779337260333621221463228444),(754,80273610948722),(757,10671554699),(758,1080944184179867760),(760,702641815480746012),(763,1080977166776803382),(764,3449191),(765,247607957310063223078670909446),(766,2431020813675166159941350348202946082640625743),(767,1053922586415644778),(768,1080943082922958895),(769,139104060407965),(770,3481963),(773,316947410622438421332469669935),(774,13208954238649336914018),(775,107212048482320),(777,1080977169931173935),(778,1433661),(779,284752505349182113926925770781),(780,13577312604388663763017),(781,14698143901),(782,3449203),(785,896306371543924372040243961903),(787,10551929453568162258970),(788,1013431426891710658),(789,1080980472493310064),(790,4612122917624927993888),(792,113259361779759),(793,4722762847470307696671),(794,15772377295),(795,26296202859679909463449626),(796,2332704912893443004169322554933270),(797,28186771518),(798,28455206974),(799,103366643761299),(800,94905289007702009469853725),(801,12765863030177808474191),(805,132506990543023),(810,4722848421910810181674),(812,1008893188419747873),(820,11745443879),(823,47153715432770366409023521),(824,7600761203479598972961),(825,106390195001530327400448017),(835,8855148809893817745441),(840,1139534413803233425),(850,9335038905077571535002),(864,113260302041135),(869,123709823746242),(880,123709823664273),(881,8855274904080005603375),(882,1139531114798792863),(883,111829918476942290041921591),(885,4722888963653842223154),(886,4722645732437975711782),(887,11437499272096421175334),(888,1008919575893114927),(890,11585118260682304167978),(907,837753100084912186),(918,981870487519322139),(920,576493191252230170),(943,309517351981630540618521722909),(945,12765664862997775466522),(950,767579650769819194992057606166),(979,139103321997457),(980,100949475365906288218857546),(981,121510599205058),(982,79171682689055),(983,8302030243599805333661),(984,1013428677307285661),(985,103366643826715),(986,8264979067335235330075),(987,981886980193509403),(988,4178636939805184104210838994542614),(989,309519165923766794971609792538),(990,16980541675),(991,4722803382616404246560),(992,4722803380417380991008),(993,8855148803293056737310),(994,38689020838445948128845853),(995,3481959),(996,11745288327),(997,1008919576832639023),(998,57),(999,1013430876464865474),(1000,119311240405195),(1001,113813212455110),(1002,4612194984016132833342),(1003,3547423),(1004,129205167055014),(1005,91277699689437103546294314),(1006,13893156945),(1007,28723642430),(1008,4722645736836559159318),(1009,13960339527),(1010,1302675),(1011,10671562887),(1012,8043618173089700003978),(1013,123708951281809),(1014,16175161519),(1015,1058466322848432282),(1016,27717009467),(1017,123705326993544),(1018,132506252411087),(1019,80273610948694),(1020,3514721),(1021,1085491218946269378),(1022,8855491084563197567006),(1023,1135030266030686301),(1024,2842939),(1025,3416379),(1026,981864992377716826),(1027,109412398870107956041179215),(1028,1008886590141939808),(1029,837749804301860922),(1030,184),(1031,8302030249097497796802),(1032,1139534415280070850),(1033,104576695564619044209549341),(1034,76472860120873293219225794),(1035,1139534414675984537),(1036,129758144512075),(1037,16980385949),(1038,2072796),(1039,1139543212648112304),(1040,1013430327178813634),(1041,1013426478418354370),(1042,1080925489059192903),(1043,878304192523108507),(1044,14765744323),(1045,80273610948662),(1046,1540271),(1047,2072751),(1048,2596433184796258276661797782233110),(1049,8855274911783164182555),(1050,3416445),(1051,8264857502583775559738),(1052,132506252443842),(1053,14315123807345938333762),(1054,87421711753363),(1055,102815008759955),(1056,38689426653311919024750614),(1057,1058466323049865370),(1058,842260551895662682),(1059,2072763),(1060,18136064257745605194104854),(1061,106390195055573522660458525),(1062,3416411),(1063,132506923581610),(1064,2072817),(1065,1135039057694302232),(1066,7600716163088030679087),(1067,927843787483856943),(1068,927821796849270862),(1069,8633787858466026315806),(1070,1053929181136314398),(1071,8634085096041432768608),(1072,837756402579324955),(1073,1085491220087062685),(1074,1135030815786868892),(1075,8855364983771751915550),(1076,8634067138824709456076),(1077,12617998506),(1078,1053955569616281631),(1079,132502963200105),(1080,119852807610407),(1081,13577312604388730871887),(1082,1441967),(1083,129207314800838),(1084,927843789497827386),(1085,3416435),(1086,1053962723153666195),(1087,1433766),(1088,76169927396920719559073873),(1089,79167991635984),(1090,1630375),(1091,13356097706),(1092,1507389),(1093,114363102060679),(1094,8265123232005697019962),(1095,224308023312483),(1096,1053965468308422745),(1097,127557845844085),(1098,13208332681418425950255),(1099,1139543212648317098),(1100,1531967),(1101,132506923262127),(1102,139102985822269),(1103,13651108582383788974135),(1104,123157853110401),(1105,11745353782),(1106,96768768565387),(1107,11585073225236054728730),(1108,108202661326189092844003375),(1109,3416427),(1110,11812593798),(1111,11208482951),(1112,1085497267669557424),(1113,123709622419650),(1114,12322906976431257542726),(1115,79170139242543),(1117,9298172442927037055132),(1118,896344759624742151614636867626),(1119,1695939),(1120,131948911910951),(1121,14698143883),(1122,15101264077),(1123,10671579283),(1124,14698143891),(1125,12550750362),(1126,1507505),(1127,15101296841),(1128,22482518078),(1129,138554573062273),(1130,4722780864068645797914),(1131,4722803382616941117472),(1132,10551803340134145040406),(1133,27918336062),(1134,1540267),(1135,63229100056630),(1136,1058470170803527855),(1137,8296332496021207130562548075782162),(1138,15839617194),(1139,95667175735327),(1140,11745443985),(1141,4722645723640808816662),(1142,86441406115155032525709329),(1143,2028466291749516060052333485178886),(1144,123709823754385),(1145,1504253408134668358),(1146,12483674158),(1147,1558330689396105290),(1148,4612122917624525439038),(1149,1013426478418247825),(1150,576493741612089370),(1151,1013430327178756290),(1152,8855274888140710928435),(1153,13356005721448725102666),(1154,708167595791297905581151739926),(1155,1013429226861772953),(1156,13208332681419566997542),(1157,10551803352778528759833),(1158,711654513233231905),(1159,11585118278274758623261),(1160,12765709902292852490266),(1161,37783101309046415067316241),(1162,262466865186225991416331452422),(1163,12550660253),(1164,4612194984015730008106),(1165,15637905584),(1166,16980050077),(1167,94904624852840169098043423),(1168,4612194984014522073136),(1169,38690238350584107506073629),(1170,174245343079359018887799839951105105870879),(1171,1013430325702008986),(1172,38689205305889983759122461),(1173,93693780387187691532574747),(1174,990912328639144093),(1175,1441849),(1176,466993),(1177,13355929156955920621615),(1178,9298140884736309698590),(1179,1080981022584717456),(1180,1974504),(1181,702640709861367836),(1182,12617908281),(1183,4722645736286467702806),(1184,38689205305888334693007386),(1185,6862873421734660751393),(1186,1013430876129214617),(1187,1302551),(1188,11812593703),(1189,93469628940334),(1190,1008889887065841751),(1191,16980050095),(1192,11437373169657520209951),(1193,716156463526002742),(1194,316941969865882273801390252057),(1195,11811659833),(1196,114363102445643),(1197,11437697432129292918822),(1198,102816283861146),(1200,98416962257043),(1201,123709756661954),(1202,1302555),(1203,13355924648408021327914),(1204,15827788350986566361114),(1205,981870489063276637),(1206,10671595659),(1207,1441949),(1208,123615100178952994481725446),(1209,123708816728209),(1210,12507189738243388162054),(1211,10670530583),(1212,10603716638),(1213,11437814574651831443511),(1214,4722884429816101527578),(1215,95665162280977),(1216,121510531637384),(1217,103371200875429273300230166),(1218,8855148803289835233310),(1219,927828390495969310),(1220,15772434634),(1221,11437499272096421175318),(1222,113259362271279),(1223,33853944816845430664527938),(1224,199018785882147),(1225,113254932537383),(1226,5801308944721869720671272428625942),(1227,1974459),(1228,1013430326641885378),(1229,1441945),(1230,38689795628726339617931296),(1231,981870484633411611),(1232,129207784661199),(1233,132506923630768),(1234,516150),(1235,129758144315435),(1236,139102986149997),(1237,1053955572166901807),(1238,837748700830187567),(1239,93695994050526330417889302),(1240,10200801303),(1241,1053944571010342955),(1242,67707889381477186628796509),(1243,499769),(1244,95668115996786),(1245,96768432259118),(1246,47153494062834282639663137),(1247,702645114417979425),(1248,222108463186019),(1249,711654509138894875),(1250,16174743697),(1251,1630361895557636173),(1253,792726998207676433),(1254,1974447),(1255,1630433370859986986),(1256,129207784521915),(1257,15772115098),(1258,13651108582381641228307),(1259,86869069389841),(1260,114361894305937),(1261,16174940305),(1262,86871083204655),(1263,132506722099345),(1264,103915661418535),(1265,95662813724703),(1267,93694038682141518159069203),(1268,222109201014823),(1269,10671562899),(1270,1053900590612340775),(1271,109412398870107956040917039),(1272,12617900177),(1273,13825065023),(1274,986395533261389980),(1275,4612122911575868964893),(1276,13208805619304965660710),(1277,222109000056931),(1278,1914089222441812010),(1279,6862837339606898417691),(1280,117570471193471488694116358),(1281,16175079643),(1282,72846082662028854664036529),(1283,117570471175457090184601610),(1284,123709555335313),(1285,1013428676434567313),(1286,1013416579323601041),(1287,1053962173465092266),(1288,123709018439874),(1289,175),(1290,1433757),(1291,132506990379184),(1292,981886984019738776),(1293,1013431426086355101),(1294,8302012229201295851673),(1295,12765583798204147130397),(1296,1292583676697788442),(1297,132505043869801),(1298,123709018357917),(1299,16980074671),(1300,12765664863547799822362),(1301,14942159963120948469778),(1302,12618090910408099020822),(1303,113260301303855),(1304,986401578762747932),(1305,79172488257583),(1306,86869069652015),(1307,927827294809350172),(1308,1253521),(1309,8043618171438351753274),(1310,5719067157689272623126),(1311,1080977170870698031),(1312,927843788423381039),(1313,1414234198319259698),(1314,1085497266461343889),(1315,933951),(1316,837719562094108699),(1317,1134986279256711215),(1318,711647911263723550),(1319,111829881506892948957519927),(1320,132506721951920),(1321,9298212975316300472413),(1322,122407096840672632358789126),(1323,19109680895795185690677187267669344262),(1324,6862891410292029530143),(1325,108203104088588605979025455),(1326,128651182866538),(1327,10551974491763392094230),(1328,777497073694557694132320854047),(1329,6862837367096501084191),(1330,11745148971),(1331,8855491099955487432747),(1332,1134993977180651599),(1333,7600770206280807202849),(1334,8264843959342521901081),(1335,1532049),(1336,711654513232846881),(1337,2072721),(1338,684603224963620951),(1339,12617973905),(1340,120407193993244),(1341,936857584748593199),(1342,927820695726727249),(1343,9298212957725321977899),(1344,1085496165405638672),(1345,120407194804278),(1346,113256543150097),(1347,113259362172975),(1348,12349464733),(1349,1013424279059447961),(1350,1013430325701976209),(1351,120407193993240),(1352,113259362172959),(1353,1433639),(1354,981871590654828571),(1355,123709622452431),(1356,113809252499590),(1357,8855419042361449373723),(1358,1139531116342124698),(1359,203417369329699),(1360,1139543212648317117),(1361,856725236946700783730016108570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22840d181cd0afd 0x1c6c381877f0ec2 0x1e042a283a10b02 0x7ec39841a38f0a) (w 0x151629587de8743 0xa04142848f0e79 0xeac1bf83788aff 0x12bc1a745818752)) (q (w 0x14ac29f87a0869f 0x228654b87f48ec3 0xe3a136c26d12f1 0x13841d3438f8f56) (w 0x1d542cb874c89c3 0x1d363a7875b0eae 0x1adc3bf815b0cf1 0x217e42f877e9173))) (q (q (w 0x175446b8433074d 0x25cc36544338c76 0xa9c51646cb889a 0x25ce4c1874e92bf) (w 0xca49ac9350d65 0x159a019c0030096 0xfc41fe404b84ca 0x1bf44118a2487fb)) (q (w 0x78c13d45678df6 0x3c02185729307 0x5340a780910046 0xea24e4c32d117e) (w 0x25e24f2c3b3016a 0x22bc40549c99392 0x73402381cf04ca 0x272444c87e503ba)))) (q (q (q (w 0x1b72023c9f312f2 0x99413580471132 0xcb2023c269134a 0x125c3ac42698fa6) (w 0x1b7640a845a892f 0x1e923e9c3531141 0x1b7440847618ec2 0xe441ae46dd86a6)) (q (w 0x230c2ff435d88b2 0x212a1c8c5190fce 0x9ac3ed48158a5a 0x19ce29786728fb7) (w 0x9f2227c52d089d 0xfd43af427d8632 0xc2e297830a8ebf 0x212425c54b124d))) (q (q (w 0x9bc4ca40858526 0xa4e0ad895484df 0xe02450c52d1245 0xa0c52b43818506) (w 0xa60af80289247 0x26722d8c2650b61 0x55434949558a5e 0x1a84295869c932b)) (q (w 0x18042958a4a8d43 0x267636088f48c03 0x22063e0888111ad 0x27265388a6d0ced) (w 0x12bc18781af09a5 0x41438a44af8b66 0x1a222d9c6ad0e9e 0x24d43df49f381e6))))) (q (q (q (q (w 0x2c44754a4b8afa 0x16c233bc7030cee 0x12bc06b45b187e6 0x12be52586b281af) (w 0x5c21d2c2a70749 0x25ac3d24a4b841e 0x2096412875892d7 0x252e0b9817d1295)) (q (w 0xbaa52bc3390e45 0x249a175c3030502 0xa8c4cc4a6d822e 0x29c605587e09333) (w 0x229a54bc8850655 0x9344e180271002 0xdbc40c83d09003 0x144c35c849f0d5e))) (q (q (w 0x18bc2a285df099e 0x25e435d852b06f6 0x13143b6835a9033 0x5f435389790d5e) (w 0x10342c881250032 0x1a9c2348819048e 0x177c26c86a907d6 0xdec31786bd0a8a)) (q (w 0x14a42a486290d62 0x1afc35d852b12f2 0x113434186b70832 0x8f42cb41258d56) (w 0x12440ca86af06b6 0x49435c87fd10ba 0x13643548819048e 0x18bc2a488ab10f6)))) (q (q (q (w 0xdec29488db0bbe 0x25e435d852b0a8a 0x1afc31486b107d6 0x1aac22686830832) (w 0x49635b84690d7a 0xdbc40089970d51 0x18a435883eb0d5e 0x113434184190d7e)) (q (w 0x49435386bd0d56 0xb3c2668488824b 0x6e427a851a847b 0x1a2a167c80d036a) (w 0x267c38c80f31386 0x19740aa869a8913 0xb3e16782788923 0x28840a244cd84be))) (q (q (w 0x23ac06084ca89eb 0x1db60cc83588a37 0x200c4c58957114d 0x20062b185430ac2) (w 0x200c453889d0dcd 0x2924380481990f6 0x1af44c38a2c90bb 0x165c3ca489d8d62)) (q (w 0x1da43d087770f36 0x6e00d847692f3 0x191c3ef85df0c85 0xfd43ef85df1026) (w 0x14ac4cb865e8c87 0x197a321c8990c86 0x6643dd801903c2 0x1d7c12680fb032a)))))) (q (q (q (q (q (w 0xfd4321864f04ca 0x1eee05d89e68c87 0xc061808309091d 0x64e0c9818b08f1) (w 0x1c7a14ec29d069d 0x1c221a7c72108c2 0x6643ed481391be 0x4f4166829e91bf)) (q (w 0x23f42208358827b 0xdbc08283d6859b 0x23f650d87ce8883 0x210a1efc02307bd) (w 0x297204ac0950122 0xa8c47f499f8a5a 0x279e0de849891ff 0x287622d8a1d08b1))) (q (q (w 0x6643ed8a2b13f5 0x27ec0eb850a93f7 0x190c322450b93de 0x29d43bf46438cae) (w 0x27ee0f1899a8c8b 0x78c4564a218c9e 0x22960ee88a4915b 0x15f40a687e51016)) (q (w 0x1f2429382651132 0x149e2be8527029e 0x5ac0b789670da5 0x149c29682188f93) (w 0x5140288a008433 0x4644b0496784ca 0x25343b541198412 0xd34523896191ae)))) (q (q (q (w 0x5f43cb4a018f0a 0x28b63868a470dda 0x46653781191371 0x19824dcca470a51) (w 0x2926379805514de 0x1af40a6811d0551 0x110c4b042a99492 0x1b943d24961948e)) (q (w 0x1b961f983ff0ef2 0x258437289170d3d 0x25aa372c34d019a 0x8324b0c3eb103a) (w 0x1442101c203049e 0x88c1128a4b09d6 0x18842c382030fc2 0xdc401d85310a76))) (q (q (w 0x20d41e983d506d2 0x1b5c3ef88db0bbe 0x1d84523878f0e8a 0x444b088470f4a) (w 0x2ac34f876b0ef2 0x3ac090811d0bca 0x5343f2814f122e 0x8ac38686e50f0a)) (q (w 0x46154867f0232 0x1a7c12a87b311d5 0x291c29487d704b6 0x33438680b10232) (w 0xaa433f80110d7a 0x13f43d242038ef2 0x1d1c1a6852b0f0a 0x167c5238a3c841b))))) (q (q (q (q (w 0x2c43d08119041a 0x19c066875b0e1a 0x19fc37980110d7a 0x7c03d40118552) (w 0x45c4ae401f8656 0x96e08c859e849f 0x5141b4c7d71371 0x54c523870d0162)) (q (w 0xaa433f81210d7a 0x464101824f0d3e 0x1e1208cc25b01d6 0x464101c34d0a7e) (w 0x29cc4c640118022 0x1d8410187a1041a 0x466379834d0f0a 0x53407585fb0e61))) (q (q (w 0x5d402a804f0d7a 0x1e3c3a286ed02f6 0x80e52381990e1a 0x1db408480530bf5) (w 0x75413c82470a82 0x1e3c3a2820303a6 0x3ec06d424f8e1a 0x198413c82470eda)) (q (w 0x237c3cb424f849e 0x1de4386824f03a6 0x93e4dc85850e4a 0x91c11082cd0439) (w 0x1f3a12dc27904f6 0x1794042888b089a 0x26343f2814f12da 0x21637989dd0e8e)))) (q (q (q (w 0xc1410e80131229 0xd6416681f90082 0x243c3e283490442 0x1e944b5880d049a) (w 0x1c343c787450dae 0x1c9434f80fb049e 0x14a42a485910ef2 0x13f452388db106a)) (q (w 0x4404286f30e8e 0x1bcc4c6831d0232 0x14a42c8825a8083 0x1d144a3808583d2) (w 0x3ec3868a470f1e 0x28d43bc87250d3e 0xb1c2e3424f8bae 0x1d6c12dc3551412))) (q (q (w 0x443798041049e 0xa9434f40418232 0xd142148929129a 0x29cc330424f8f0a) (w 0x1fe442887a1049e 0x443928a470fbe 0x33402081190ef2 0x266c11488cc8233)) (q (w 0x291c316894d049f 0x1de408c87a50f0a 0x1063b580cd0082 0x1e941ff861b0d3d) (w 0x1efc1f58041103a 0x466523834d019a 0xce453e89db0f41 0x28d418e8119065e))))))) (q (q (q (q (q (q (w 0x1fec31441198de6 0x2632154c839080a 0x101431488b3087a 0x1b8451942c78e8e) (w 0x1e1418e8747058e 0x46637980410232 0x10408c86350eb5 0x7641068202858f)) (q (w 0x28b2166c79d0e4a 0x1e141a687250332 0x4ac11943718f3a 0x186c2fd869f0472) (w 0xdc40ea8053009e 0x28041a688db1006 0x291c3c787450f0a 0x1e740cc80cf0e1a))) (q (q (w 0x74c101404f8e4a 0x1b7422d838f0ec2 0x1e84027835308ba 0x3343928747059a) (w 0x25fc35e82c70f3a 0x1d6c02080110de6 0x3ac042404f8232 0x8340a7814d0156)) (q (w 0x1c34523878f0e8a 0x101c2e340858f42 0x3361a687850ec2 0x36e386890b01b5) (w 0x2141ab81ed003d 0x1d6c00887250de6 0x13c33080cf0232 0x1af41b480da803f)))) (q (q (q (w 0x13c33080cd003e 0x1d6c02080110e4a 0x2984071401f8232 0x29cc2eb80ab0f4a) (w 0x74c13d8221043a 0x15243cb817d0fb6 0x26e40cc85850b22 0x291c06686350f3a)) (q (w 0x44392870d0de6 0x4602081190eb6 0x275c3f385190b15 0x7c33f80410de6) (w 0x116a008c0110cc2 0x20c1eb401f876e 0x1f7c2ef80ff11d6 0x13e16b89108083))) (q (q (w 0xe0d580030ae5 0x42042c33913ed 0x207c20f40cd90ea 0x2b605681a881b7) (w 0x73a008c1dd0021 0x36c1a140e3952e 0x4600880cc81b7 0x137a066c51711b9)) (q (w 0xdb427141198a0e 0x182429885b503ee 0x130425584210c0e 0xaf401d80170322) (w 0x18f43e3854f0dda 0x195418288db10f6 0x234445a419188c2 0xfb41f7883a8353))))) (q (q (q (q (w 0x7de0cc892483ab 0x7ec0f881f90a15 0x18f40fb85850c0a 0xa2447042038a52) (w 0x14bc381420d851a 0x14bc3b742c78e16 0x1bc437442cd8eee 0x19f405a870a8687)) (q (w 0xda60a784c4869b 0x27fc475436d8156 0x14bc1c543719276 0xe2e47a885114ce) (w 0x9da1dbc52f133d 0xf14114827b140a 0xf1422c83b70f02 0x2ba1e9c3b70f02))) (q (q (w 0x3ec1268849016a 0x5f441c88630d36 0xf4c3ba867b0f26 0x14fc52e81fb0552) (w 0xedc3c0873f0e12 0x265c39083b78f36 0x13343cf43d38f36 0x29fa1e9c3d30a56)) (q (w 0x7041c5871b0a5a 0x26b21c5c3d30332 0xf5e389841511f6 0x1c541eb86e11359) (w 0x66438984fd09de 0x125a1ebc84707a6 0x14ac3a543ef80b2 0x116c1a382910c56)))) (q (q (q (w 0xa461dd83c1092e 0x197a1a3c25310d5 0x1c2a20ac6630a56 0xd1a20fc70f0a56) (w 0xeb43fa4421832a 0x1764454818d0e2a 0x12ae2c6858f0f8e 0x27140cd80530c9d)) (q (w 0x884111822503fa 0x2d4255821d043e 0x664388871d0a4a 0x1fd442b422382fa) (w 0x19b411483c5138a 0x1c4c15487190446 0x2bc0cc871f0a7e 0x14ac391853f069e))) (q (q (w 0xf5c21089b314fe 0x234a111c3d30332 0x88c1c5899704b2 0x14ac3a14223832a) (w 0x14ac3c842258e96 0x14ac35d438b8f1a 0x14b43cc43d38d7e 0x14b438743d78efe)) (q (w 0x14ac34044218e06 0x24c04b82048957 0x1541e981af068e 0x24e0f581e9082a) (w 0x25e22c80590521 0x9e40498847040d 0x81623080108127 0x1e521a3c253040d)))))) (q (q (q (q (q (w 0x24a275c7990a56 0x14b43934093868e 0x24c437743478e36 0x16842c185430fb6) (w 0x5f40fd82330b46 0x108411180110a0f 0xf5c1298347048e 0xd1c0f5891a868f)) (q (w 0x22c437e43479272 0x6f434487010ebe 0x1bec387825d0552 0x88c29f83b70a0e) (w 0xede1238347097a 0xc4c19785fd0e29 0x121c269847f015e 0x6f429f872114a2))) (q (q (w 0xedc38982a90362 0xe3c41c4313868e 0xc4e1298312871f 0x1cec542838f0fe9) (w 0xc4e1a383130cb6 0xd1c189836113b1 0x512189c1eb04f2 0x214418943479002)) (q (w 0x1ac44e18aa28627 0xede2038828871f 0xf5e391852f0e35 0x10863cf852b0f35) (w 0x42243c52b0eed 0x2d425544bd89b6 0x125a1a6c41f069a 0x15420a806704b6)))) (q (q (q (w 0x125e18984cd11a6 0xe4c255c82307dd 0x9745128279036e 0xc4c26688d3044a) (w 0x133404b88d289b7 0x121427540978626 0x10841c5841f0022 0x12161898741099a)) (q (w 0x8941e086291431 0x13ae18984cd11a6 0xb742d285570051 0xe343bd82370642) (w 0x141e36c87490e4e 0x88429584850e45 0x177c01344858626 0xed42d2805311de))) (q (q (w 0x8dc19082dd05ca 0x1c9c1c6877b0a0e 0x2bc1a684850db2 0xe2c11188bb06fa) (w 0xfac11086a10842 0x94c275824710a6 0xf4c26d8229012e 0xc4c26688d3092e)) (q (w 0x14e40783ee804f 0x94c275845d004e 0x234c24b83d3044a 0xc4c266822909b6) (w 0x8940294027812e 0x1334469845d012e 0x18e400840538626 0xe343bd80af069a))))) (q (q (q (q (w 0x13ac02984850e4e 0x88424b83d3083e 0x136c114809707d6 0x237411f84cd0626) (w 0x9e4068093004e 0x18a4029c7e50fd1 0x6ec019807906be 0x12940f48a6f0452)) (q (w 0x105409986e1101a 0x125c1e98225004e 0x9e266831311a6 0x1e6391852b0e4d) (w 0xa241468989004d 0x25e243877a8127 0xb5c0ca826704f1 0x229c3b18239048e))) (q (q (w 0x5341e941bb83f6 0x200c0dd80eb020a 0x86c2c785890bbe 0x14940fd880d0442) (w 0x441a6841f004e 0xb6c0134097812e 0x1e6057809700f2 0x13bc27e84b5061d)) (q (w 0x1e4013809308d2 0x24dc3e882c080f3 0xb4c3d384fd08b2 0x1b843004097880e) (w 0x10520ddc4590522 0xf0421e8a110956 0x6ec31484050806 0x1e60498079012e)))) (q (q (q (w 0x1fd446284b105f1 0xba04bc4691406 0x9c03c809709ee 0x7d411a402f8126) (w 0xd8400f40798492 0xfac40c401f83da 0x7405480e48127 0x1cc1688031000a)) (q (w 0x266c22c845d0116 0xbc11483c5081a 0xbe0f68a44803b 0x213a04bc1eb1345) (w 0x7ac01382750362 0x9c04b84f908d2 0xd0c2978612812f 0x25c00e81c103d2))) (q (q (w 0x9c23489a104f2 0x25c00e88d304be 0x9e40d7849a8153 0x187c2ef83d105ae) (w 0x2a4166836f0dce 0x139428f801107d6 0xb1c12f87bd096a 0x211c1eb80af004e)) (q (w 0x7604b801d11a6 0x9e1d6818d015d 0x774292801d1375 0x76292801d0032) (w 0x7404bc1b111b9 0x1bf40f488b6803b 0x6ee00e85288153 0x272210dc21f0b22)))))))) (q (q (q (q (q (q (q (w 0x232111c13b142a 0x29c2046c1b7036a 0x71449f4225803a 0x7413583a103f6) (w 0x53c07580ab047f 0x21ac3278267829a 0x6d40d780590022 0x9d60f486c10152)) (q (w 0x4443582670e29 0x2a40da81af0d82 0x2ba054c1e904ea 0x7422942758182) (w 0xb0600e84c68523 0x144a163c01d0985 0x7428742cd803a 0xb6e00e845085a7))) (q (q (w 0x144216ec01d0895 0x7426442f9803a 0xc8600e88d68627 0x18ca1a1c01d0fc1) (w 0x741bd434d803a 0xdee00e863a86c3 0x1f7a1bec01d11b5 0x7431e438b803a)) (q (w 0xed600e8730871b 0x13621e9c01d11d5 0x7409843d7803a 0xfbe00e87f08263) (w 0xaa201c01d0f81 0x743df402b803a 0x105600e8434880b 0x150220fc01d0919)))) (q (q (q (w 0x744944421803a 0x112e00e85ae886b 0x2502228c01d0dd9 0x741ac4453803a) (w 0x121600e860a86b3 0x25f2149c01d0525 0x741a44487803a 0x123600e87b88693)) (q (w 0x2352025c01d0095 0x7422a4497803a 0xee600e83b888ab 0xe821adc01d06b5) (w 0x7441843a1803a 0x12ae00e88408937 0x16c2258c01d0ca9 0x7421b44b5803a))) (q (q (w 0x10ce00e8432886f 0x22021fec01d07f9 0x7437544c3803a 0x132600e851a898f) (w 0x12ba16cc01d05b1 0x7433b44af803a 0x136e00e876c89b3 0x102211c01d0845)) (q (w 0x740c84041803a 0x6a600e81a88323 0x80a0fbc01d03ed 0x741b84203803a) (w 0xdc61b0862e803b 0x149c1fa89690715 0x93420f823689d7 0xd0a11bc0fb07ea))))) (q (q (q (q (w 0x11844fe441f83f6 0xac38f44f7871a 0x216c49944f98e42 0x131a283c6b70d72) (w 0x15240fa84ff042a 0x296c37b450b8376 0x1c52287c7210e3e 0x1446391871b12aa)) (q (w 0xd6a289c1fb05b1 0x584450451781f6 0x149642386f68a37 0x14a60af88f10c99) (w 0x1c2a295c1950961 0x29cc326452d92aa 0x1c2a297c3ad0852 0x179a297c52f10a2))) (q (q (w 0x14be4d2852f06c2 0x55c0b08a8f0d4d 0xfcc380852f0a7f 0x14fc190452f8d12) (w 0x14bc4d28689075a 0x1c0428b85248a83 0x2694344852f0a82 0xf141b64517815e)) (q (w 0x1c041c585d9031a 0x1c0c05789a5075a 0x9f4279436d8a2e 0x1c0c1b684071166) (w 0x112213ec6fb0a2e 0x17640c687010df6 0x2bc1d689a50716 0x55c54186a686db)))) (q (q (q (w 0x1c0c28d88a10cd6 0xeb40c6870106da 0x1c3c1c585d90d12 0xdb64d280af04fa) (w 0x22840ab814f0d4d 0x1c3c34483ad0e06 0x11241e283688893 0x269413e836d0156)) (q (w 0xda602e892284fb 0x15c07582ed0df9 0xd9c365864d11da 0x17640c683a70e02) (w 0x106c335838b0a8e 0xf041e280af1362 0xeb437d857d1166 0xe9a176c6a704fa))) (q (q (w 0xe2c1b785d9128e 0x1c044d283ad015e 0xbb6176827d0c36 0xdb60c685d506f5) (w 0x56e0ad840d0cd5 0x193434482610949 0x19321d3c16502c2 0x1074344815f0f4e)) (q (w 0x1bec33583a70e06 0x9e405486da874f 0x1c0c40b825f105e 0x1bec539864d02c6) (w 0xa941d340a9874e 0x53a054c0a90d12 0x2a440e425f92a6 0x14a41e2866a8153)))))) (q (q (q (q (q (w 0x19aa152c689118a 0x7a438181611336 0x1c0c0b1864d074f 0x1a22152c689054a) (w 0xe9e37d83bd074e 0x19ac0b086e10e05 0xe9e34486fb074e 0x58c33589450e05)) (q (w 0x1bec1d3864d02be 0x109a152c2a50d12 0xa9405487030a7e 0x1cc3f943a78d12) (w 0x2a2c14f83971336 0x2312039c6fb0546 0xe9c1528073078a 0x2314176801080e7))) (q (q (w 0xcc02942a3874e 0x28441af82530c52 0x1cc1d382a50df6 0xce0f482790546) (w 0x22c16887e70061 0xc61e2822908ba 0xcc326815f0cd6 0xce34482a5074e)) (q (w 0x1c04079835b0e19 0x269437d87ab11fe 0x55432680af07d6 0x1174039c1530cd6) (w 0x1a9c34483a7054a 0x269c1ac415f8066 0x94c38786f7013e 0x9dc4c182470db6)))) (q (q (q (w 0x241c18c842b0822 0x57c0dd854901e6 0xa9403989990e02 0x54c33581550c9a) (w 0x1bec34480330d4e 0x1ce4d280a9074e 0x37c07081e900f9 0x241c18d807301ba)) (q (w 0x554335864d02be 0xe9c01986a702a6 0xce34486fb054a 0x2832026c075009a) (w 0x532039c0330df6 0x97401940758306 0x364024895280fb 0xb401981830292))) (q (q (w 0x1a9a024c07d009a 0x12403e870302b6 0x97413b404980e6 0x4e40db8278809b) (w 0xc5a039c03304ba 0x1243268033142a 0xbbc019407d8dfa 0xa6430d86a6813f)) (q (w 0x2a4381836502ba 0x193404f83150066 0xcc37d807d0f5e 0x2a2a04fc0730092) (w 0x25b435340d98836 0x27c06c870302ba 0x193437d803300e6 0x574353825f0092))))) (q (q (q (q (w 0x1cc04f80d90e06 0x12432680330df6 0x29437d80e880e7 0x36403e803300e6) (w 0x1cc05286fb1046 0x1a9a039c07d0066 0x1cc381815d0b9a 0x12601980490c9a)) (q (w 0xca039c6fb0265 0x1134046407d92de 0x1bec03e83c10776 0x2392046c0490066) (w 0x159a04fc1b9035e 0x269404f87091226 0x6d41c981d30e1e 0x282c32680a9036e))) (q (q (w 0x27e04686fb0066 0x116404f88630e15 0x1f404680330df6 0x5942eb864c80fb) (w 0x19ac019807d0e06 0xc5c2b340338092 0xbb422c84171146 0x126039864d0e1a)) (q (w 0x1cc22c8a1b0995 0xbb402486a70df6 0x1ce47e8a248093 0xe3203ec0490021) (w 0x27e23c808d8f8e 0x36a054c0c107a5 0x55c2f840d983ca 0x98416740dd9012)))) (q (q (q (w 0x3864a1871a81bf 0x3a634581630c9d 0x4e60a0813f047d 0x8220a0c21509d9) (w 0x23e1208135011e 0xcc37e852d0e05 0x52630e837a826b 0x202a0adc4ad0715)) (q (w 0x28a208fc11b023e 0x1424263415f87ea 0x7ec1b7848706b6 0x6d61b884ce8307) (w 0x20a20dbc4a109ed 0xf4a0dcc8270812 0x298c38d42099066 0xcc0be821f03f6))) (q (q (w 0xe2c2a387ad04de 0x26ba10ac37b0a86 0x1adc35386a902fa 0x8561bd8543042a) (w 0x7ac12e84bb142d 0x14c41248538847f 0x7ec07b80f50842 0x3d60ba817b0a26)) (q (w 0x3de12380eb09b5 0x150c43f817312b5 0x1c0c38d826506f6 0x97e1ef814e8493) (w 0x20dc3b787ff0846 0x289c088811d0242 0x924075822b1132 0x8841704249829a))))))) (q (q (q (q (q (q (w 0x3c426c42498492 0x9e434a82530e36 0x8a40ee8a150446 0x1acc381826d05c2) (w 0x25d41bc41dd8492 0x12ac0ad837f010e 0xf4c01b8063054e 0x1abc262849a810f)) (q (w 0x443e1840d0cce 0x1ac413080730d66 0x10bc03986b28493 0x1ac432382490d7e) (w 0x11c35d83610bce 0xe242584249863a 0x9b613282850502 0x5241418285113d))) (q (q (w 0x5f4046847c8293 0x11f2137c6df011b 0x9fc1bd85f91292 0x9bc39c81e5050a) (w 0x9be39c828504fe 0x9ac388889b0dbd 0x1c42137c26f04ca 0x1cf40f2899704da)) (q (w 0x9ac046426d84de 0x9fc39c826d0dbe 0x9fc44a408d850a 0xdec2fc8739050a) (w 0x1562135c6df04d6 0x187423e84e3042e 0x9fc1bd85d50bf2 0xc740238283050a)))) (q (q (q (w 0x522023c7390022 0x526388801104ca 0x5cc25f87d90afd 0x181423b847d0646) (w 0xdec1c685f90b92 0x9ac142828104fe 0x1ca404687410e72 0x52444c8149008e)) (q (w 0x208c18740478df2 0x5262168868811b 0x48a0e4c1df0391 0xd1a04cc3e50132) (w 0xcbc4ac412384ca 0x5bc48486d083bf 0x19143b2426582d2 0x27e293809e84d7))) (q (q (w 0x151c136c5270715 0x6ee29381ba84df 0xa4213fc52706c1 0x149c20142818766) (w 0x75415d81a88507 0xa160238527088a 0x4431f84610a55 0x149c47c42998a4e)) (q (w 0x3ac05487688547 0x149c385811b0d76 0x1e0c546865e8153 0x1aec343815702aa) (w 0x3405482a58d3a 0x822054c1150236 0x2a743d14115854a 0xa9629383428413))))) (q (q (q (q (w 0x87c4f481810a75 0x149c02380c112a2 0x94c14c8794859f 0xb5c05488430f36) (w 0x26c054820707d2 0x244e982fa84a7 0x81c12980a90136 0x1fbc0a68a3e8013)) (q (w 0x2400682c30032 0xeaa129c5270152 0x85e293802b042e 0x138c10b82c51049) (w 0xb5c1f4876906ce 0xdf425885d910f6 0x1c2c3ca84610716 0x4400682530f36))) (q (q (w 0x2a40048245032a 0xf6416240098a4e 0x138c2308794842f 0x1e6c1b3837d10f6) (w 0x44054800d0fde 0x112c3ca42538a4e 0x7ec3918245032a 0x26c16b82530e16)) (q (w 0x2a400687ef0f36 0x85c1f285270022 0x82204dc0a9001a 0x1b5435d883303ee) (w 0x82602387230f1a 0x82410bc0a90299 0x6438581fb0a26 0x26c421879b0022)))) (q (q (q (w 0x82629387230152 0x2ac43f81730435 0x7ec10480a902a2 0x54629380110e46) (w 0x2c4391841f0021 0x81c04e80a30cfa 0x54435d80a90136 0x884544409b8a4e)) (q (w 0x13204dc2090136 0x2ac20f809d8442 0x149c39180110136 0x7ec53283b48137) (w 0x54404d88330e46 0x1c2c1048011000a 0x149c4f140058012 0x28e230879a8137))) (q (q (w 0x1d6402b81330cbd 0x3438580c1022a 0x1da435d8009000a 0x91c11940058a4e) (w 0x72c52182728153 0x297c026869c8163 0xe2c1a185470442 0x1c8c0fd80050f06)) (q (w 0x1da406080110012 0x85c38585270d76 0x261e1844c800b 0xd6a08ac5270641) (w 0xfac22c41518a4e 0x1ec40048a1c840f 0x82629383d28013 0x5120e3c527038d)))))) (q (q (q (q (q (w 0x149c10e41458a4e 0x876293821e842f 0xdea0cdc0470335 0x149c1be421f8a4e) (w 0x94e293838c848b 0x214cc0470a6d 0x11c29d4001808e 0xb16023853c8587)) (q (w 0x20ea18ac0470b69 0x11c2984317808e 0xc6e02385348633 0x4c2190c04711c5) (w 0x149c00c41318a4e 0x40e02381028033 0x67a1a1c047078d 0x11c18f419f808e))) (q (q (w 0xd1e29387d4863f 0x1012015c5270055 0x149c20a435b8a4e 0xd96023897086c3) (w 0xfda1b8c047131d 0x149c4894379808e 0xdf6293892086f7 0x281a1c4c0471455)) (q (w 0x11c2fd438b808e 0xe4e293844a871b 0x11421cbc0470951 0x11c1fc43a78a4e) (w 0x42e023810a8777 0xa4a1dec52708a5 0x11c52a42938a4e 0xf1e29389548787)))) (q (q (q (w 0x125a014c0470051 0x149c22a43d38a4e 0xf7e293890487b3 0x12aa1fac5271395) (w 0x149c07c43f78a4e 0xfe602385ba81f3 0x12d2201c5270961 0x149c2a24405808e)) (q (w 0x103629389f68813 0x10ca208c527086d 0x149c1fe44158a4e 0x1ae023806a87fb) (w 0x131a20bc5270985 0x149c264441b8a4e 0x107e29384f4883b 0x252a211c5270f75))) (q (q (w 0x11c4b344278a4e 0x10629380408857 0x80a042c5270109 0x72101c0470a4e) (w 0x149c0c8401d8a4e 0x11c0ea4191808e 0x2b602380ac83ab 0x6a2112c5270449)) (q (w 0x11c0fb41a98a4e 0x856293821483ef 0x56a0dbc527036d 0x149c1b6415b8a4e) (w 0x10b6293851086db 0x13da0dac5270369 0x149c27c44338a4e 0x86e293821a886f))))) (q (q (q (q (w 0x4d2222c5270a15 0x149c0c141358a4e 0x3d602380f48307 0x11e0238527010d) (w 0x53a043c27f0c5d 0x164410b4225844a 0x1c2c00c88c10376 0x112e0f782a48893)) (q (w 0x20e2226c13b0911 0x55c202445190c6 0x114e09d848c880b 0xb62115c22b07b1) (w 0xcbc1be43d983fe 0xbd617a853286fb 0x1acc341840d0d7d 0x1974289864e88ab))) (q (q (w 0x11de00c805511ce 0x12262a787c704a5 0xe7419088f307f1 0x176413640bb8176) (w 0xe7644e86ae8643 0x2220e5c5d30395 0x59433c408985c6 0xc6429c448d8cb6)) (q (w 0x126e4578a98892f 0x10ca0d6c9890359 0x13443a144a58322 0x6cc1d3847f0982) (w 0x17fc0d784330912 0x20ac0be800f032a 0x27420d9c0190b7a 0x6b40d982890b5a)))) (q (q (q (w 0x442d6800f0512 0x3c45f872a835b 0x61e0c3887e8367 0x42254c9650741) (w 0x257c3fb44ab8742 0x9b42ec88050022 0x12b64a385bd0366 0x15c32888ad0359)) (q (w 0x6cc00784ad0b72 0x15c4568650895b 0x3c0d681b30b72 0x6ce0dc854a835b) (w 0x152c07584ab1055 0x6b425b880b032a 0x3c25682890516 0xd6412685f0835b))) (q (q (w 0x27d20dcc0eb0226 0x12a2255c8290826 0x240438544a9832a 0x12c600681ac895b) (w 0x5c15d831903a9 0x17407f83cd0646 0x31618d80c483ab 0x1aa215dc247090d)) (q (w 0x34410e44b594b2 0xa92068c1fb0dde 0x12ee0fd8487136e 0xe3209cc1390065) (w 0x152411a8359032e 0x6b447444c18376 0x130e005800d000e 0x16fa263c5150435))))))))) (q (q (q (q (q (q (q (q (w 0x24bc4c544c98636 0x136609c801889a3 0x121a276c4dd0031 0x62c2b244f3952a) (w 0xaee07582ba89eb 0xf7602283dd05f9 0x31e0a380c70bb9 0x31c087810d0bfd)) (q (w 0x8a402640c78fce 0x19740b2867b009b 0x27ac2ff410d8bae 0x197451c867a821f) (w 0x43434d816302c2 0x1dd41f9835b021b 0x20fc2b785fe828f 0xdc41a441658fce))) (q (q (w 0x29cc174879f0672 0x1c841f9878b006a 0x43c1c8877502ca 0x167450f83bd06fe) (w 0x9fc136862f0bbe 0x1f9c0868147057e 0x1dd40b2872101f6 0x454063869b0722)) (q (w 0x1dd4063869b07e6 0x17fa01ac10d0722 0x2144529851905ea 0xd143ab879b0fce) (w 0x43414181150676 0x1032063c0350cba 0x6f434d84d3065e 0x1e7c086827904ba)))) (q (q (q (w 0x872087c1eb10a2 0x7ec3c984df08ea 0x11fc280801109ca 0x8a44cd81d30626) (w 0x31c1d687090736 0x1974087879b068a 0x21ec13f8611006a 0x1d9c0dd8591048a)) (q (w 0x106c23f8892828f 0x440e981fb0626 0x1e6c1a282291336 0x31c30883ad021e) (w 0x1974384814704fe 0x5943904035806a 0x9c434d4035806a 0x211c529841f01e6))) (q (q (w 0x1ae438480c1021a 0x1dd4008836f006a 0x247434d40c78ece 0x18dc52983f30442) (w 0x1c840fd810509f6 0x1dd4008836f018e 0x1c243b380c1021a 0x822063c0350d72)) (q (w 0x1ae43b380c1021a 0x147a079c709006a 0x1a6c1308137037e 0x1ae407980eb01e2) (w 0x872079c721006a 0x200c2a1807909ea 0x297c30b85610ac6 0x3cc209869b01e2))))) (q (q (q (q (w 0x33c086878b0da6 0xd435c87670182 0x1c2439081fb018e 0x31e10982f880f3) (w 0x1382079c565041e 0x43e1b584e7075e 0x21c079818b0435 0x7ec03c879f019e)) (q (w 0x1ae43b380c10e42 0x1b4c3c58709006a 0x30439081fb054a 0x1d9c01a86b90e12) (w 0x4de4fd8018810f 0x10ac03081478cba 0xec41fc83170686 0x304086878b0da6))) (q (q (w 0xd435c87090ece 0xae400b838082cb 0x59431341bd8522 0xd435c8709021a) (w 0x7ec087826f0ece 0x1ae438480c10e42 0x21c1fd8767006a 0xea2087c0790f3e)) (q (w 0x17643fc843f037a 0x9bc313810104da 0x1d9c060810d021e 0x1e2c36980350d72) (w 0x21c1fd87090e42 0x9c403cc0790f3e 0x844107812c810f 0x18dc10e818b044e)))) (q (q (q (w 0x150c2b0855b0182 0x4b2087c6270ac6 0x7f40f980a11112 0x33c2a9859b021e) (w 0x1c2431385610ab6 0x2a043cd410f8452 0xfe2096c33f0682 0xebc114812d021e)) (q (w 0x1a6c40a83ff06c2 0x189c2af85e7010e 0x1d9c060810d0f16 0x1e7c01a86b90e12) (w 0x31a043c079108e 0x8740c582271496 0x51a063c0c112a2 0xd94028c06100a2))) (q (q (w 0x1ae436982710d36 0x43e0438079006a 0xb320a3c10d0229 0x284123812f061a) (w 0x31c0f781f30482 0xc6416185510b26 0x15742c8883500a2 0x4b416d85ef0bd2)) (q (w 0x3b40a383af07f2 0x8a4138869b01de 0x4343c586d3021e 0xd435c80cf0e12) (w 0x1e4423879f0ece 0x23a01ac08701d6 0xfac1ff869b04aa 0x1e7c04380eb006a)))))) (q (q (q (q (q (w 0xd60088079108e 0x6ec2c88a930439 0xcbc3f189e480a3 0x43413682830bb2) (w 0x22443b3867b0e12 0x1e4a03cc443006a 0x1d9c44880b507ee 0xd433d87090886)) (q (w 0x82201ac0790eae 0x5c015407981fe 0xfc2014017802a 0x7ec10e403d807a) (w 0x63c0c581c6807f 0x22a425e821c810f 0x4c4383408f82fa 0x822050c6fd0e02))) (q (q (w 0x31e03e870113e6 0x2d42ea836d12e5 0xe92050c0a1043e 0x1724479833506d2) (w 0x45414180bf0baa 0xa9c1fb821f04a6 0x6141618576817f 0x3b63da876e819f)) (q (w 0x3414481ad0939 0xfe060803e81df 0xce41d783b105d5 0x10b43d482a7084a) (w 0x1c8c38f87150e3a 0x21ec256897881ff 0x21bc244410d848a 0x43e0ca81730866)))) (q (q (q (w 0x62096c92302b5 0x304386412f949a 0x119c16285f48263 0x1a242028700828f) (w 0x1c0c38286c30dee 0x8041c4858682cb 0x12c0c2c20b0102 0x1a220c7c2d909b6)) (q (w 0xfec16d41bd8092 0xb0c2bd41bf8662 0x11bc43941a18342 0xd742ba41ef88da) (w 0xc0c2bc4201880e 0x4c0a884410172 0xc0425182c68417 0x84e1f683148423))) (q (q (w 0x86e19c81d50849 0xb4a137c0c10ed5 0xb1a138c47108de 0x1c9a148c4a3060e) (w 0x1c5215cc7190432 0x17418c42c794ae 0xb7c14282ab0082 0x1c8414181a906b6)) (q (w 0x1b1438f8715058e 0xccc47741a98e3a 0x6bc06d42ab866e 0x2fa06dcaa1112e) (w 0x13942ba40bf87f2 0x246436c42cd89be 0xb4e0b5816f0da6 0x8ac4c582211305))))) (q (q (q (q (w 0x1062115c21f0a86 0x132c22c870f087a 0x62c0b480ce85b7 0x116421e8628819f) (w 0x249a175c4cb0317 0x6cc104845301d6 0x8dc34742f98276 0x77400c43018eae)) (q (w 0xc1e4fd866a8607 0x1a12186c9f10031 0x33c10e4315942a 0x33e0fd898b01fa) (w 0x264420182c5111d 0xc5e12288ab0332 0x20d442688030601 0x30409f84ba8603))) (q (q (w 0xbc409e88208663 0x20843148522827b 0x19b4004868a8667 0x1c4c327815902aa) (w 0x41439980728013 0x1cc4ca4159889a 0x1b8219ac7330cae 0xd8a159c18b0566)) (q (w 0x1a2a19bc45b119e 0x2c20aac155142a 0x5cc09c801903ca 0x150c2a48221007e) (w 0x30410f81bb054a 0xfe01981fb0486 0xb4c3a982030eb9 0xcfe09d8a3f00ce)))) (q (q (q (w 0x87411081730161 0x152410f8543054a 0x175c32740b18376 0x2822152c4b502ba) (w 0x4ec4ce4341875a 0xcfe19f886c86bb 0x1c2c4d989190e1d 0x1e021b0c8130e12)) (q (w 0x7dc3cc4035806a 0x24ac0b4817d0f12 0x150c1b081fb0a26 0x104c3014361843e) (w 0x1dc165832686cb 0x264205840f0696 0x127c16b864d06ca 0x204c219849500aa))) (q (q (w 0x91445581990e0e 0xbd409d83610956 0x104c131865a80ef 0x3c40be869900aa) (w 0x7ec289892b01d6 0xd8410f854300ee 0x19c4c94077806a 0x7ec28982639256)) (q (w 0x87c2a180770732 0xb0c2d54077806a 0x16c04081f504a2 0x12c48f84db00c2) (w 0x594380885d0252 0x4e40dd85490d86 0xb2e438892a8103 0x2040fd8513123e))))))) (q (q (q (q (q (q (w 0x15241b0850300ee 0xd410f81bb0a86 0x20600c870d00ef 0x80e3c482030f31) (w 0x8b41c682710f21 0x237c0be81d7043a 0x8b608082d30406 0x1bd42cc83b3044d)) (q (w 0x1e8c1c48415010e 0x8b436a87830892 0x9fc31780350332 0x15242c2821f0a86) (w 0x3f407580c10376 0x9b42a380610c4e 0x273c1f240878032 0xe32116c41306ca))) (q (q (w 0x87441981d783ae 0x1a6434b88df02fa 0x4040308087045a 0x30431388d901d6) (w 0xd40cc813b0102 0x9b42a38019015e 0x6ec2c2821f0a86 0x1e52040c2451156)) (q (w 0x24f410b40878406 0x80e46f817d03a6 0x136c0b68247010e 0x87c2a1813f05b2) (w 0x21e01981bb0b0a 0xc5c2c0828f05cd 0x80c2e785c30b7e 0x91c00082990636)))) (q (q (q (w 0x18402d816d03f2 0x4fc03382d909b6 0x161404080330182 0x87c0dd85d90a86) (w 0xd41e480af04da 0x63a000c01900ee 0xd442e87010d86 0x206000801900ee)) (q (w 0x75a0c7c6270ed5 0x5f43b8892b00c2 0x4140808a9b11be 0x161410f85430f6e) (w 0x9b42a3818f0376 0x6403b80350102 0x55c12840018002 0xe2410185ab0efe))) (q (q (w 0x91c2a185850a06 0x21c0b681f103f2 0xb6426d821f0376 0x90c019813f0182) (w 0x601a80190002 0x138c267836707cd 0x240c118822f05ae 0x3ac3838813036e)) (q (w 0x18bc38580350e1a 0x22ac10f861d04fe 0xcb203bc70f048a 0x2b41834081910e) (w 0x1bf409a84cb037e 0x6540ce82d70102 0xd440981b71206 0x1c14383800103ba))))) (q (q (q (q (w 0x9fc2f3870b0d86 0x1c3400982451156 0x1de38780770412 0x8c4272841b0e19) (w 0x2a74116851d06ce 0x3c4344841304c2 0x20612288ab01d6 0xb141f583f90229)) (q (w 0xc14123803b0a3e 0x10cc1ac8393093e 0x137c1b58140826b 0x1aa0a0c23509c6) (w 0x62405f83f9014e 0x14e424184890422 0xb14310814103ea 0x2e409a819d0632))) (q (q (w 0x87c30e827f0c22 0x91445581bb0a92 0x2bc10480130a06 0x1c1438381c11026) (w 0x1dc040870d0d86 0x1c2c00081dd006a 0x1c3c1fe86fe80ef 0x1dc380800103ba)) (q (w 0x204130882c8103 0x1de03b800102ca 0x138c26f838306e9 0x17443b284610103) (w 0x187406080bd0686 0x7ec07e8105043e 0x27a426f40a785a6 0x5416180cf08c2)))) (q (q (q (w 0xb4c053898b043a 0x87c30e85430382 0x29e0fd80fd0202 0x118426f82cf015d) (w 0x7ec05387950daa 0x40410f861d0a86 0x401a801101fa 0x189c05740a780ee)) (q (w 0x9b42a380a70173 0x285443040a780ee 0x6a067c13b017f 0x109418484bf059e) (w 0xb5c1f5848f06b6 0xfa41f18685056e 0x11c41c18a9d0d4a 0x118427184df06ce))) (q (q (w 0x150c13f85e703f6 0x22ac10f861d0bf2 0x11cc148401b848a 0x19cc2c08401138e) (w 0xd0c03585d10bc6 0x176413f86110bce 0x3c412288ab04da 0x41402380fd0202)) (q (w 0x11f425e815a826b 0x150c0c082ad043a 0x1a120a0c21f0bf2 0x4d20abc16b045a) (w 0x30420a8141075e 0x404281801b015e 0x55c09d84ab01fa 0x91445580eb01e2)))))) (q (q (q (q (q (w 0x6c50a88328037 0x6e0e0813b019e 0x18642f08205138d 0xfac1c2851f093e) (w 0x27c432b867301aa 0x1edc54d844d04c2 0x179c07881050036 0x914455827f0c22)) (q (w 0x151c05380b90a06 0x77401a807704da 0x8a4111401b8002 0x400d807785c2) (w 0x68200dc1a50003 0xe8405b816b0072 0x4c405740398026 0x33e13a8208814f))) (q (q (w 0x35603389930439 0x423489a104c5 0x6410f854303f6 0x88453b41318036) (w 0x264c32982470dde 0x4c40338055090e 0x150c00c80011342 0x4c6234801b043e)) (q (w 0x150c00c81050595 0x2e409ac1fb043e 0x6c13685470262 0x8c40eb87da8263) (w 0x1d543a987590283 0x19c03087ef01aa 0x3ac080854b04de 0x6ec2c2821f0a86)))) (q (q (q (w 0x55e1368547031e 0x50c10e80610281 0x1edc54d88710ee2 0x87c2a181050202) (w 0x51a0a0c1bb0b0a 0x5040c7414782de 0x64000813102ae 0x4c600d826d0a8e)) (q (w 0x4ec42e89a1145d 0x1bfa0abc0190283 0x1bf44d087010416 0x177c0ab80670412) (w 0x64245846904da 0x6c098870d0d86 0x69426c401b8002 0x6000801b0022))) (q (q (w 0x5cc1ac8957042d 0x150c0e681cf032a 0x118405f401b843e 0xc541a185d10102) (w 0x7ec09d80c1017a 0x20607e810501e2 0x187404089490439 0x7ec0f2821f0a86)) (q (w 0x2fe00080350103 0x73407ec1950769 0x40f281fb017e 0x941588402817f) (w 0x7340e78187032a 0x2fc40981e50996 0x960088001006a 0x7ec04080fd09b9))))) (q (q (q (q (w 0x2fe43784328103 0x1c1c0f3810f09b9 0x2712040c1e50102 0x5cc07ec2170442) (w 0x9bc10f854303ce 0x401280810e1a 0x8b43cc4025806a 0x5f43c4886103ee)) (q (w 0x414495816910e2 0x4ec28981fb01d6 0x22ac10f85430332 0x640088081848a) (w 0x7d41258420821f 0x28bc51188e68263 0x55e00c813b0a9e 0xb9a056c0ad0189))) (q (q (w 0x4041a185c500ce 0x10cc18286c3020a 0x1bf2062c1990e0e 0x3140338477005e) (w 0x127c2fc815702fe 0x204c219821f0806 0x43c38380190332 0xbc087870c805f)) (q (w 0x136c0c28208805f 0x9401740c585b2 0x362012c001006a 0xe4091402f84c2) (w 0x4060d280248073 0x35410e89a110e1 0x87c2a181430032 0x33c0fd8469020a)))) (q (q (q (w 0x3560088101004a 0x41600c84690281 0xd5c380804f0651 0x15437e864d1342) (w 0x1c3c2ef810500ce 0x6423480db04da 0x4012810101aa 0x7740408018804b)) (q (w 0x1f2a027c703006a 0x1a5450a80191342 0x11a409d80f101da 0xe2040c025009e) (w 0x122c38181c103ca 0x2040008025009e 0x150c3e686ee8073 0xe400c8515043e))) (q (q (w 0x9600880250e06 0xe7a01cc001007e 0xc5c32d875505ae 0x91c030805b0406) (w 0xb6426d806703f2 0x6ec2a18585027e 0xd44e68019043e 0xcc12180c10002)) (q (w 0x13e01c802502ba 0x1302040c13f0049 0x8840c98273048e 0x7b42118217028e) (w 0x1b043aa87531326 0x35610f85f90a86 0x1ec164802d0569 0x7b41ab89df0656)))))))) (q (q (q (q (q (q (w 0x5c2016c8b90cb6 0x64c04f838908da 0x85c0a3816d03e2 0xb40be8423043a) (w 0x19c030805b01aa 0x4ec10f85430bf2 0xb601982430182 0x122c03b80190102)) (q (w 0x40ae8039009e 0x91c1ac4039804a 0x16140cc813f0406 0x87c0dd80190a86) (w 0x90c060803503ba 0xb2027c77f0066 0x6426381fb00aa 0x13c2458081034a))) (q (q (w 0x90c01980c10072 0x67a000c001004a 0xb5c271840303fa 0xfac1f183e506ce) (w 0x1c540d484250e32 0x9fc2f3871b0dee 0xd3c391821f0c3a 0x438f8721002e)) (q (w 0x19cc15e83ba804b 0xb1408584370a9e 0x21fc0fe817300d6 0x1b1438e83c900a2) (w 0x87c2fc827f0bce 0x5c1a7803d0382 0xb618e871f0e42 0x10bc1e583ed0b81)))) (q (q (q (w 0x1e4312806b0ce6 0xc7401687190206 0xf40a18017004a 0x1bdc38f86c5069e) (w 0x9fc2f387210e36 0x4391821f0c3a 0x1c92012c0eb0382 0x94392402d8002)) (q (w 0x2e437b40258002 0x41368547004a 0x2dc26482ae804b 0x129201cc0c1017a) (w 0x7cc0cd403d836e 0x150c10e806103fa 0x120c01e8275043e 0x1b1438e850f086e))) (q (q (w 0x5f410f85f90e42 0x64008871f0dee 0x960008723004a 0x193c09d85d70969) (w 0x438d802502ba 0xf4156819a804b 0x10dc24181fd03e6 0x1c740be850f043a)) (q (w 0x1c8437b871f0d8a 0xf610f85f90a86 0x15423f89df0c9d 0x13e09d850f1482) (w 0x5cc0ca80bf0a9d 0x640f281cf039a 0x1c8438f8011009e 0x94000821f0bf2))))) (q (q (q (q (w 0x13e4978216804b 0x5f410f854301f9 0x9d437b40518032 0x2882035c00100c3) (w 0x1c6c48e8727085e 0x2a4c10b82210bce 0x9b42a383df0e32 0x9407587130fde)) (q (w 0x150c391827f0412 0x1ac00086f7043e 0x19b414980ae80ef 0x1fbc38c871b00ee) (w 0x8240758713004a 0x85203bc06b0002 0xf7c03b80190bae 0x94389813b0fde))) (q (q (w 0x3ac1368547005a 0xb6000806b0412 0x86c03bc0ff015d 0x8240168715085a) (w 0x1c6c362871d00d6 0x179c39180250916 0x413685cb04fe 0x409d871b054a)) (q (w 0x22341798098805b 0x6ac197835b07d6 0x79450a81cd01c6 0x94016871b0276) (w 0x16c48a406b8002 0x1c6439383bd1222 0x644d080db0286 0x1c6c362831d00d6)))) (q (q (q (w 0xb423480250916 0x2dc05e826d0bbe 0x92035c0010dee 0x1c5404d802d0fda) (w 0x13a012c00100d6 0x1bdc0f281cf02e6 0x9410f8543005a 0x11fc4fc40258002)) (q (w 0x15432789df06ae 0x9400c817d1482 0x1c7c09d821f0bf2 0x9601680010dee) (w 0x285406080510c9d 0x94121815d096a 0x1bdc38f813b005a 0xf7a000c0010e36))) (q (q (w 0x82407587ef00e6 0x151c389800100c2 0x69400c402584da 0x9438a8067005b) (w 0xf5c408870e804b 0x6ec31785df0a92 0x1c04344827f04da 0x9d437d82ed0092)) (q (w 0x14631a80250002 0x9400081590411 0x14600880510c6a 0x6cc13a82ed05d5) (w 0xb6a035c0010276 0x124380868907ae 0x1ac13a86fb05da 0x6ec31785df0a92)))))) (q (q (q (q (q (w 0x9400083ef04da 0x8ca024c0a700a2 0x5cc0e881951112 0x7ec4c5821d0442) (w 0x6ec2a4821f0a86 0x82400c80f1037a 0x11a035c00105f2 0x2a4403cc68f0d0a)) (q (w 0xf240008a8d1096 0x2ca03dc20901d6 0x2bc03d892700f2 0x8242a380eb01e2) (w 0x40d983c904da 0x4d2035c06b0276 0x1ac104885d0456 0x1e601280510092))) (q (q (w 0x16cc3668047015d 0x4ec104804b0f6e 0x144024806b00f2 0x1f4c0004025804a) (w 0x1c00580ee808f 0xd041b64049851a 0x12e12187190012 0xcc12180c102b2)) (q (w 0x12c25d8001004a 0x90c0608001027a 0x193a025c0250066 0xfdc02b83ad0316) (w 0x304000871f0e2a 0x1402028c0330486 0xe544598a11047a 0x2c44c18277066e)))) (q (q (q (w 0x262c09c82210032 0x4178805103f6 0x164401982430182 0x146012804b0376) (w 0x1c7c38c895f0e29 0x1764028833100d7 0x90c060804b04da 0x2025c0250066)) (q (w 0x1aa028c04b0552 0x14401f80798642 0x90c060804b008e 0x9600880250066) (w 0x4ec36082b30001 0x11e0aa864e807f 0x2012c0490049 0x96c00e404b80e6))) (q (q (w 0x3c4062401d8002 0x1b0c384868905da 0x208400e806104ea 0x6402580250002) (w 0x4e4008401d9426 0xa843f580010012 0xcc41083ad069a 0x64000801d0486)) (q (w 0x284c00c803f1426 0x8dc2ca84c4803b 0x33c38487010d12 0x177c2a4862f00c2) (w 0x9b40dd827f0412 0xc7400080250276 0xfe025801d089a 0x10ec48381530ce9))))) (q (q (q (q (w 0xc9c16b831107aa 0xeb41f5834d0542 0x4ec1aa8a090b8e 0x90c019801d089a) (w 0x146000826d0bbe 0x21c030ca130031 0x24342488009102e 0x90c01980c100a2)) (q (w 0x409d804b007e 0x4cc0004009804a 0x12e0238878807f 0x2401f8a1506b9) (w 0xfc22680ce807f 0x1a442624051803a 0x1a2406384eb0e1e 0x14438487010dfa))) (q (q (w 0x2401280010276 0x1ee00e803f089a 0x2403d80510995 0x8844f0821680a3) (w 0x1ee4c189f103c6 0x1ec00c833f1481 0x3040dd85910276 0x1e9c01280330486)) (q (w 0x1ee00080510012 0x2063a783010eb9 0x20402b864314d1 0x1244025899d105e) (w 0xfc028824500f6 0x74012813b0012 0x79400d80468013 0x200dc6c10032)))) (q (q (w 0x2012c00908a2 0x2ba01fc009003e 0x1f4c012844d083a 0xfc000801d0012) (w 0x30400f801a807f 0x1f4c01f82430066 0x113400480010276 0x22fc000c01d004a)) (w 0x6447486508013 0x340d6806700ae 0xdc00b000e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,13020643359),(1,15772016779),(2,131956093378672),(4,13893058591),(8,114),(11,63229100089351),(12,1425454),(13,13086875679),(19,1540350377290588182),(20,381132868086458432546994560257916783476753),(21,517972787932479526),(22,1925166),(23,1139543212647899293),(24,1013431422864793744),(25,442401),(26,15705309290),(28,193140409412957761349448032266),(30,579412157679430140453152219158),(32,409868250168680467),(36,1925315),(38,1286297),(39,1396212645199396886),(41,981886984019738762),(48,46),(53,846816880929265396447806177302),(57,123708951249053),(58,87421711597622),(59,479173072761838341074668309702906768474144),(60,65894058065288416805208086),(62,15100780598),(66,4612194978516896579613),(68,13355924648407215857675),(69,995414277253963912),(70,584378731273543600310272532674),(71,7261870192064704909931283600498710),(73,8458391237142673787398800298926106),(74,1058466322848080019),(75,171),(78,1286201),(80,8043708220888427716633),(81,8855491060922825105507),(84,1414234190802993194),(86,1115169304274302409716920557152235135409668102),(87,86),(93,454633859523945113938808465196839636058135),(101,109411608748178),(102,139104127525035),(103,30238717501466),(104,93695994037013331371630617),(107,9335137998015014060238),(108,1139543212648005807),(109,139104396075234),(110,67705601940171652054917151),(111,2072733),(112,8264979098125117898785),(116,6862891436133170233377),(121,940872212478515143331438411800),(122,2332742053813671624023010051375133),(123,851265548905308207),(124,563013732679901244),(127,3925385812064979690083682793086212249286557728),(134,8855491117552640090224),(138,53332488683552),(140,111830250518345513156714546),(143,8080511661237051899962),(146,1013431425616298014),(150,19109680895793069922909884284691103750),(151,783713206245384222),(152,4612203991212367454255),(153,123708078530705),(155,10268844078),(158,1058469622188728514),(162,1288047087694594070),(163,4206335084793312657414),(164,5111746643766533032005462230925468),(168,517964540790104090),(173,47834259308566),(175,104576695600647841765367834),(184,1819509228529057826),(193,37783175023969513712836634),(198,12618090910408166268950),(200,168799163856272483143475468774585410043938),(209,15705309280),(210,1925295),(214,94018043199622),(218,563012083009683516),(219,4612203994514123972650),(220,4442241414983471154678693907357738),(221,432),(227,1360113478899417126),(228,96218677297297),(229,1058470168991449254),(234,454633859523945114543345161980447652306971),(238,128657894269024),(239,113812741693515),(240,16174669994),(247,1657386792058101839),(256,16980386011),(257,6288294749739207790132232928485398),(259,15101263965),(260,17594266632214),(262,129205704024239),(265,119989577382466984753070152),(266,554663030919919803778461982742),(267,1396146674501730326),(268,563003285842821152),(270,1396146124410372118),(271,420),(274,87414932955186),(278,109417121713999877736587306),(283,940939013525403961419945697309),(284,1414162721943142426),(287,16174915741),(289,704545),(290,416),(292,4868318109302598540959917875134494),(295,153),(297,424),(300,16980074666),(301,15101190289),(303,8634058125024961839239),(306,196818420490275),(307,716135566630379567),(308,13893214406),(309,123155503693913),(310,428),(318,119307481538614),(319,413),(320,12986944724889504055321),(321,53332220182560),(322,960673812940915499691307376719),(332,1787947744971800582),(333,132506923434160),(334,1085496716705767618),(337,563003285842837578),(340,132506252435650),(341,18777373906753686220848848906372595718),(345,123709756555409),(348,76170370253860637745037344),(349,851265549442179127),(352,1657386792527724592),(354,1841990940500246534),(355,8855364999164914704442),(358,13651730146204790308914),(364,481917599077490714),(366,1585320401323098192),(368,1507503),(372,262473514573395310948597170186),(375,1974429),(376,129207717552333),(378,14698537099),(379,15772278923),(381,8634062630277010899082),(382,1053962173263995018),(385,128657893621806),(389,15200626076826045120544),(390,12617654318),(391,8707921672962785812686),(393,1657386792259289136),(396,1751918947952836614),(397,1769933346462318598),(399,31133529438104464922918922),(401,1504246261309063238),(402,113813010128967),(409,1013430326574776514),(410,68010121066063322184687647),(411,8855450586256848289936),(419,563012083009781840),(420,14020088505352482938909),(423,1053944575104409658),(424,247614002861602096447494873094),(429,53332488618016),(438,517963990832963606),(443,282280555275775397087943393298),(444,15053106169082507141192),(445,4612194984014454849553),(446,941321049181347888),(453,14351814606019314769930),(455,7018293144695921463864569297854494),(459,4575283480919710269512),(462,12618554844396401180694),(464,517946396431958042),(465,1630414672786972770),(467,26391433527334),(469,1540278906820018198),(475,139103322202307),(476,12986944727088460570656),(478,436899196801646618),(479,959367886237016214),(481,14942272559708702466054),(483,508960090113040416),(488,1558296054712647754),(489,50583642456090),(490,1558296054712582170),(491,940939013525403965817992208413),(492,4243233054552072863763),(493,128657693171867),(494,1053958324973297819),(503,3383355),(506,96768432398353),(507,463919145969901590),(513,58830449360938),(516,28723617905),(520,3948067152569081397327),(523,76169927396920719559032864),(525,63779392602162),(528,481918149437308975),(529,11437373171306787553299),(530,12987016787981905813536),(531,93465401024551),(532,12987016787981636993041),(534,72543814246066556087255072),(535,106390084321065885076029457),(536,12618009843415447429145),(538,3579078221850168524829),(539,8633913959253377761318),(540,12765628834750780792858),(546,4243233067197262110767),(549,98410049232918),(551,12987070831177367224352),(552,132506252230813),(554,76170591488721168286089246),(555,123709017530457),(561,194620672491619),(562,194621209362531),(564,227),(573,132506252443793),(578,34760565381070958293868591),(579,517946946456313882),(582,684626315043414049),(587,30225064131912073161555974),(589,932336942758117514),(594,20605366676720917908702815054700265506),(595,12550865072),(596,770202955172765751),(599,76170591758938245439946782),(600,107213860454534),(603,986403780672577695),(604,120409073991837),(605,517946396431826966),(609,13087662225),(610,10604445719),(611,8264573720826032283670),(614,253),(616,11437774022460217679894),(619,1598832846787903522),(621,481918149437284378),(630,132502560841774),(631,139103322112194),(632,114861530230040104836759632),(633,65892287042749350055206967),(638,139103322104002),(639,11585037196439035723823),(643,896339316432751875460639875102),(646,1008893188151312417),(647,108207494769468566795665455),(649,4243233054552609906714),(650,123151745146919),(652,120407194804371),(656,1139544860908814445),(675,3514655),(676,3547451),(682,108202698242195238399959087),(683,3514649),(694,2072633),(696,1085484072456282306),(706,3547439),(712,3547447),(715,111829881547431942942285874),(718,12765583798203610259485),(723,129207784169611),(726,124804368777350),(731,8670987648019868237962),(734,80273610948710),(741,3514703),(746,3449175),(747,1286289),(748,3514711),(749,16174940265),(751,3514715),(757,10671554699),(758,1080944184179867760),(763,1080977166776803382),(764,3449191),(770,3481963),(774,13208954238649336914018),(775,107212048482320),(778,1433661),(780,13577312604388663763017),(781,14698143901),(782,3449203),(785,896306371543924372040243961903),(788,1013431426891710658),(792,113259361779759),(800,94905289007702009469853725),(805,132506990543023),(812,1008893188419747873),(820,11745443879),(823,47153715432770366409023521),(824,7600761203479598972961),(825,12987016787981905428497),(864,113260302041135),(880,123709823664273),(881,8855274904080005603375),(883,111829918476942290041921591),(887,11437499272096421175334),(888,1008919575893114927),(907,837753100084912186),(918,981870487519322139),(934,13651644576718465384498),(943,37782879876059936313393181),(945,12765664862997775466522),(979,139103321997457),(980,100949475365906288218857546),(993,8855148803293056737310),(995,3481959),(996,1630431714076123171),(1001,16175079631),(1006,13893156945),(1010,1302675),(1011,10671562887),(1015,1058466322848432282),(1020,3514721),(1022,8855491084563197567006),(1023,1135030266030686301),(1027,109412398870107956041179215),(1029,837749804301860922),(1033,128650578780214),(1034,12987070831177165439005),(1036,8458391268877788209022059355234330),(1037,16980385949),(1038,2072796),(1042,1080977167783485511),(1044,14765744323),(1045,80273610948662),(1047,2072751),(1052,132506252443842),(1054,87421711753363),(1058,842260551895662682),(1062,3416411),(1063,132506923581610),(1064,2072817),(1066,7600716163088030679087),(1067,927843787483856943),(1068,927821796849270862),(1069,8633787858466026315806),(1071,1053965465825337440),(1074,1135030815786868892),(1075,8855364983771751915550),(1077,12617998506),(1080,119852807610407),(1083,129207314800838),(1086,1053962723153666195),(1087,1433766),(1089,79167991635984),(1090,1630375),(1098,13208332681418425950255),(1105,11745353782),(1106,11745321099),(1108,108202661326189092844003375),(1109,3416427),(1113,123709622419650),(1118,896344759624742151614636867626),(1119,1695939),(1120,131948911910951),(1121,14698143883),(1122,15101264077),(1123,10671579283),(1124,14698143891),(1125,12550750362),(1127,15101296841),(1134,1540267),(1135,91277847448039477437923375),(1144,123709823754385),(1145,1504253408134668358),(1147,1558330689396105290),(1153,13356005721448725102666),(1158,711654513233231905),(1160,12765709902292852490266),(1166,16980050077),(1169,2332724718724998253256490438705158),(1174,990912328639144093),(1177,13355929156955920621615),(1178,9298167939323516395550),(1179,1080981022584717456),(1187,1302551),(1191,16980050095),(1201,123709756661954),(1202,1302555),(1206,10671595659),(1207,1441949),(1211,10670530583),(1213,11437814574651831443511),(1216,121510531637384),(1218,8855148803289835233310),(1219,927828390495969310),(1220,15772434634),(1221,11437499272096421175318),(1225,113254932537383),(1227,1974459),(1229,1441945),(1232,129207784661199),(1236,139102986149997),(1237,1053955572166901807),(1241,1053944571010342955),(1242,67707889381477186628796509),(1246,47153494062834282639663137),(1247,702645114417979425),(1248,222108463186019),(1251,1630361895557636173),(1254,1974447),(1258,13651108582381641228307),(1261,16174940305),(1263,132506722099345),(1266,12618009843414642122777),(1267,129207784415402),(1270,1053900590612340775),(1271,109412398870107956040917039),(1287,1053962173465092266),(1289,175),(1290,1433757),(1292,981886984019738776),(1295,12765583798204147130397),(1300,12765664863547799822362),(1304,986401578762747932),(1307,927827294809350172),(1309,8043618171438351753274),(1319,111829881506892948957519927),(1325,108203104088588605979025455),(1333,7600770206280807202849),(1334,1013430325702254749),(1335,1532049),(1337,2072721),(1340,120407193993244),(1341,936857584748593199),(1347,113259362172975),(1353,1433639),(1354,981871590654828571),(1359,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x400d80090e55 0x1a418d854c8003 0x1aa2009c0130013 0x2a5200dc001029a) (w 0x53400d87ef0bae 0x1fc009401d81d6 0x237c0e9804f006e 0x6c509801902fa)) (q (w 0x1ae4351831d00da 0x3ac0a680010d6e 0x740dd85910b0a 0x73c44288768027) (w 0x225435b401b83c6 0x17e400c89a108be 0x6c1508001043e 0x8c007401b90ee))) (q (q (w 0x6c0a7809510ee 0x1864109401b85ea 0xb5c24f85a907aa 0x1aec24e849904a2) (w 0x1bbc06d8195041e 0x1ad423484870742 0x1adc00c817d0d52 0x4a400885030002)) (q (w 0x6ec2c8826d0bbe 0x760d2827f0c22 0xfcc08a839b015d 0x177c00e8683143e) (w 0x41de86a904da 0xddc0cb83a0803b 0xe6c1bf808305d2 0x244422783d3057e)))) (q (q (q (w 0x7435f8935095e 0x9b43fc85df063a 0xef435486b50916 0x4c00d86b10d66) (w 0x6e00081a50032 0x6c10e81fb0021 0x6ec2c886b702fa 0x40d280190d52)) (q (w 0x8840f4827a8037 0x1c7c00ec17d042e 0x640a780ab003f 0x6c0dd8591034a) (w 0x9425d8010804b 0x6c0a780ab0026 0x131411482728037 0x1adc46f820303a6))) (q (q (w 0x1aa40dd85910b0a 0x1aa426d82470002 0x9603080350002 0x1840dd8591003d) (w 0x119200fc14f0156 0xec201846b09ae 0xe9c00a800902ea 0x91c13c820303a6)) (q (w 0x136c0b681f103f2 0x7c289819905b2 0x184012814f0156 0x16442c2831d0002) (w 0xd4009806d0376 0x11a424e40098036 0xbcc35483a1032a 0x43f780eb0022))))) (q (q (q (q (w 0xcbc32587c28027 0xfac247835b093e 0xd9c1f483e305ae 0x22ac10f861d09c6) (w 0x216c35b4015848a 0x1aa40fd8019002a 0x1c41ad40158002 0x1a0c07a812b038e)) (q (w 0x540cc84ff045a 0x22ac0dd85490b0a 0x191c35186b5048a 0x435481fb01d6) (w 0xcbc30687c2802b 0x1adc10f85f906b6 0xe8c1f0401b8002 0xd9c00d83eb0a0a))) (q (q (w 0x1adc23084df09c6 0x914455821f0c3a 0xd435980010d7e 0x6e00086a903f6) (w 0x1adc28384610231 0x1acc00a801a803f 0x4407580350002 0x6200ac0090026)) (q (w 0x6e28984870c2a 0x4c01a80150022 0x52a009c0010d52 0x21da00ac11b012a) (w 0x16b43f3814f0196 0x5617a89a1002a 0x963f2849b10fd 0x19b405787dd0501)))) (q (q (q (w 0x47c3f3814f0046 0xde13687f9029a 0x91c0a5897b04ed 0x7ec28984ff01d6) (w 0xfc01b871a807f 0xd40dd85490b22 0xbd400a80250032 0x1f0a009c0130022)) (q (w 0x13cc21a824701b2 0x92201bc6b10d06 0xdc00c802f0002 0xbe00080190d52) (w 0x1aec19781e50535 0xbc35f842f0432 0x1ac413687f90032 0x26a2017c0010c8e))) (q (q (w 0xd6c160868307d6 0x1f0c35d8985086a 0x1aa4428827f0c22 0xde00086b10d66) (w 0xa7c0f582d509a9 0x199c07380e5014a 0x2ac377822101a6 0x1aa435b821502fa)) (q (w 0x8fc023c3ad0002 0xf5c35d832f0d06 0x1afc217844f0432 0x1fe42ef802f006e) (w 0x6ec2a4859104da 0x1acc354827f0c5e 0x432380130d62 0x62017c0110012)))))) (q (q (q (q (q (w 0x64444a4037942a 0x141c230817d0097 0x22ac10f85f90d6e 0x66435186b5048a) (w 0x124c2728520809f 0xfac1e583cd0836 0x1f0a028c2451156 0x664028835b10a2)) (q (w 0x15240fd84ff048e 0x14600086a90376 0x13fc028801f0d7d 0x7ec00d8a95006e) (w 0x87c30e81bb0a92 0x1acc35482451156 0x4401a80010d62 0x6e0098009005e))) (q (q (w 0xbe0a688a50049 0xe1416083b1072d 0xd1433981d90852 0x1d8a028c6570eee) (w 0x262416b805112ca 0x177c23480db015e 0x9fc308826d0ff2 0xbc281848b0032)) (q (w 0x644a384c680a3 0x144034c71b03f6 0xdbc1514051805e 0x1c9c4c482d7015e) (w 0x1e62038c4690e32 0x5f444188c1085e 0x9dc15d814a80f7 0x1bbc10e82210156)))) (q (q (q (w 0xbbc34c407f83f6 0x1e64438807b07ae 0x177c038807f02fa 0x15242c8826d0ff2) (w 0x6413f862f0376 0x4c00d8051005e 0xf0c4e040718012 0x5ec0578183149e)) (q (w 0x1dbc3c3807f02fa 0x144038871b0d9e 0x18740dd85910916 0xbc00c8009043e) (w 0xf2028c0130036 0xfb40a783510156 0x1c8c339830b002e 0x225415e88510dc6))) (q (q (w 0xc741a7850f0e3e 0x17e413687f904fe 0x193c38c871d043e 0x16442a48019007e) (w 0xd401f871b0376 0x16442a4802f0032 0x176c28740718376 0xae419783450e46)) (q (w 0xfc38d864f00e2 0xbc00c8051006a 0x17e40dd85490b22 0x6c0098009043e) (w 0x10c01240098022 0x9e2009c14d141e 0xe9c0e9814d01ee 0xcbc140401b8332))))) (q (q (q (q (w 0x8c3358327015e 0x232441587e7029e 0xbd400086a70e06 0x100c409870c8047) (w 0x9b43fc802305ae 0x9400c89b3006a 0x4353801505ea 0x1d434440238012)) (q (w 0x1bdc4c482d70b3a 0x632017c0010d4e 0x2bc33580ab0766 0x11a401787e7029e) (w 0x1c3400086a70e02 0x9b42ef85d90e06 0x11141e78238805f 0x10e0dd854903ea))) (q (q (w 0x5c418f83c307b1 0x204c24a82e50086 0x91445586c30e0a 0x1c34383817f02ee) (w 0x4c00c89b30036 0x1a9c37b802f006a 0x2401187010002 0x8e1f5881c8013)) (q (w 0x274377402f86b6 0x1aa450a801902fa 0x115400081bb0b22 0x1acc35b8867005e) (w 0x172c03b40438002 0x19f2028c26d0ff2 0x1600285ed0fce 0x1c628c87e70b79)))) (q (q (q (w 0x264c46080230849 0x14403f882f0032 0x9b40dd87f90b22 0x2402183c90916) (w 0x253c110822480a3 0x164403f85150032 0x14438d81fb0376 0x1fa028c0090086)) (q (w 0x1d62de880b02fa 0x1e64042861b0d31 0x1fc0be89931182 0x69400c80af01fe) (w 0x1fe42e583c90916 0x1440dd859104da 0x2372028c0090086 0x640e581950152))) (q (q (w 0x11a403f81730a2a 0x7ec0dd85490b22 0x10c02880778e36 0x7b409740438012) (w 0x2794333899b03ca 0x9b42ec80af130e 0x14600086b30d5a 0x9aa03dc7e70e2d)) (q (w 0x1ec03f817d0fce 0x276a03dc1bb0b22 0x1ec1418417065e 0x232403a407b8c36) (w 0x640dd859100f6 0x1444618851034a 0x24021805100ee 0x219c01784ae8087))))))) (q (q (q (q (q (q (w 0x16da03bc0010d66 0x1ee04b85a708d2 0x164438c887100fd 0x8c51440818376) (w 0x20413685df01d6 0x1ee234807a8047 0x1de004804300ee 0x191c1eb85d70d05)) (q (w 0xcec2ef85490c5e 0x12bc13681bb04fe 0x1aa435886ad0d7e 0x11a406b807b0002) (w 0x60c4bb815a80f7 0x1d443c3836f054e 0x1acc38d876f0efe 0x1dc06b80af00f6))) (q (q (w 0x11a400480010086 0x1de4b284ba8087 0x2bc1d880171245 0x216c04489c709c6) (w 0x1aec0fd83c7084a 0x1a8c35486ad0d6e 0x187413687f90d6a 0x1ee12288ab043e)) (q (w 0x22f4274819d092d 0x138c1b9882f0eba 0x5e40c0801909be 0x7ec01f807f08c2) (w 0x1c543aa87530d92 0x18740dd85490b22 0x2bc12288ab043e 0xb8c00b812c8107)))) (q (q (q (w 0x10941d880bb11e6 0x10b416382a70f52 0x172c38e871f0e46 0x17e4132826d0ff2) (w 0x2ec03b4017843e 0xf1c19c81ef084a 0x184413687f90b96 0x230c002407784fe)) (q (w 0x1dc412810d13ca 0x2bc0418265002e 0x176401a800100f6 0x2410f85f904da) (w 0x12c49940058086 0x6428a819913de 0x1e0c0ee877f10be 0xd43be871b0d9e))) (q (q (w 0x914455821f0bf2 0x13fa002c043000a 0x7ec4e68019003e 0x214400086a90d7e) (w 0x1c7c24280ae802f 0xfc4e680190e2a 0x22ac00b89cd0032 0x9142c885490c3a)) (q (w 0x2401a81bb043e 0x13a002c0050086 0x18740fd8421003e 0x5e12288ab043e) (w 0x2162002c0050021 0x6a00fc5190fce 0x175c34c404382fa 0x17dc017404b8c82))))) (q (q (q (q (w 0x14004802f8e06 0x1c0c0428a78809f 0x1c0203bc70b0dfa 0x13c38780770432) (w 0x1c0c2fb80010d4e 0x213a027c009000a 0x1de0278469012e 0x240028851005d)) (q (w 0x7fc4ea82d8805f 0x22400d8131063e 0x273438388130032 0x22ac10f861d0e0a) (w 0xbc387804f048a 0x435386fd0dee 0x240028077006a 0x2ba002c0050e1a))) (q (q (w 0x9ec110898b0176 0x164430882c103a6 0x6ec13f835b0b96 0x1cdc36383c704da) (w 0x2639583390e26 0xfa2017c0490009 0x20bc00c404f8372 0x15242c8803f00ef)) (q (w 0x1c4c00086ab0376 0x1ee002802f006a 0x1ec3a584a10011 0xbc01a8735117e) (w 0x2600880050e86 0x522017c8bf0009 0x1a3203dc2fb0226 0x1ec399823705de)))) (q (q (q (w 0x9fc2ef85490c5e 0x21443a5826d0376 0x24017849d006a 0xa543558713035a) (w 0xa5c005800d0512 0x1414680070516 0x78400c40098002 0x1ee0ca8199005f)) (q (w 0x2c00681ad0b6d 0x51a042c28d000e 0x27b403f408780ca 0x6ec2a48591007e) (w 0x1fc25486688113 0x26621c8792812b 0x26204dc01b1355 0x1da04cc7730e5a))) (q (q (w 0x1aac3d384fd0d82 0x24e0498150813b 0x27e54a80af0022 0x13f204ec0010139) (w 0xbc419b40a5917e 0x29e1db82b3080e 0xc61e2803108b1 0x24dc19b84b30119)) (q (w 0xc3c06685b6811b 0x3ac0a840a98006 0x2ce0a680810163 0x2341f580a90032) (w 0x29405780a708d2 0x4404e87a709de 0x21605280a7010a 0x4442d81fb0599)))))) (q (q (q (q (q (w 0x23600086a9080e 0x1aac1228073013d 0x1adc04686b10d52 0x4042821f0c3a) (w 0xcf420880ae813b 0x234358809d0d5a 0x1adc35c87a70c8e 0x187400086ab0d76)) (q (w 0x2062046c085043e 0x1994336867501f6 0x27622c83ad0142 0x1ae33680b500d5) (w 0x2741f584270131 0x1fc2ef82451036 0x1d340dd84a90b22 0xc4057806b03f6))) (q (q (w 0x87c30e85d90f4e 0x23427e80110402 0x2ba046c08504da 0x1ccc39f81fb0b2e) (w 0x80404687130e76 0x21410f861d0022 0x2664328124810b 0x26a04ec33d068d)) (q (w 0x274327409b82fa 0x117204ec7270e2a 0x22a04fc8c506c6 0x117422c812505a2) (w 0x42045c3c50452 0x93409e80a789e6 0xb2054c0730d06 0x2e615980b78d82)))) (q (q (q (w 0xf5c3418133016d 0x4405c86b10d7e 0x10242ef86a90152 0x18bc0dd85490d7e) (w 0x2a600086bb04fe 0x29e341824d014d 0x96c01880731431 0x215a05bc0a9027a)) (q (w 0x6405cc17d00fe 0x2dc0dd8591034a 0x2ee00880a90566 0x1c7c0d282670031) (w 0x4405d80bd8152 0x14e09980528177 0xc4057809500d5 0x1764054800300a6))) (q (q (w 0x2dc0dd859104da 0x1ac05740038176 0x1fc13685d9049e 0x2a4001801902fa) (w 0x2ec05b81bb0b22 0x12400880bd0022 0xfac46783328007 0x1a0c11b83490d62)) (q (w 0x1314014406b80e6 0x1a0c17f83ad070e 0x97419b845901f2 0x9e41f58221048e) (w 0xcf40e984f104f6 0x1a8c35a864706f6 0xa635686670d76 0x1b8415983eb071d))))) (q (q (q (q (w 0x22c03580290266 0x1aa435f87fd0d72 0x9b42ef85570002 0x18bc30881bb0a92) (w 0xfda014c00304fe 0x2bc0558459075a 0xcf4278814f07d6 0x1c9c38a87210c9e)) (q (w 0x20c3ab406b8e46 0x1fc54980188107 0x1ac0dd85910112 0x18bc01482b312c6) (w 0x1ae001827f0c22 0xdec05a81d309a1 0x1e4c3cc865b0cf2 0x2bc041871f0f2a))) (q (q (w 0xc44b1801100d6 0xc0dd85910566 0x77c278406b8052 0xd3c51d82a11206) (w 0x10dc39187270e42 0x6ec2c8801100fe 0x22ac13f862f0c22 0x8dc34c4083848a)) (q (w 0x21c438f87930f32 0x4c00c808302fa 0x152413685df00e6 0xc13f862f0376) (w 0x14a041c06b0052 0x1ac014824f0bd6 0x11cc19e832280a7 0x27432782df100e)))) (q (q (q (w 0x1c9c38c87150e42 0x285450c40898e46 0xc4044809b0032 0x22ac13685cb00a6) (w 0x1ac0148003048a 0xdc34c40538106 0x1e4c3cc82370c46 0x1c7c3ca87730eaa)) (q (w 0x177c035808300a6 0x18bc0dd854904da 0xc12288ab04fe 0xfac19e84f080a7) (w 0x262035c3370ca2 0x422888390552 0x2cc057408390a2 0xaa4008801907d6))) (q (q (w 0x20e04189cd1072 0x62044c1e50031 0x72400c4095841a 0x26e26180188133) (w 0x1a204ec8a30031 0x9400c40698382 0x4e0098018804b 0x12c200cc2e10031)) (q (w 0x1bba054c0070016 0x1adc0be86a90ada 0x164403b80110002 0xde407940778376) (w 0x108c2418481058a 0x5f42aa80650dde 0xec33382290032 0x1ab44c387a913ca)))))))) (q (q (q (q (q (q (q (w 0x1ad435184691342 0x164413f862f0d6e 0x87c2fc85d50376 0x90c359826d0b96) (w 0x1dc00886bf0d76 0x6600480010d52 0x90c04980df1529 0xee12280110d62)) (q (w 0x120c0ed83450625 0x16642b5822702ce 0x87406183c30532 0x13a401b817d0dde) (w 0x1b9c2188109020e 0x90c0fd836f0306 0x29c00881290d46 0x64358803b0d7e))) (q (q (w 0x184435b86a90d76 0x17540dd859104fe 0x4359821f0c3a 0x268402840198012) (w 0x11a01bc01908d2 0x29ac16e829d0ae2 0x59c036805900de 0x30c18c83bf0ad2)) (q (w 0x42411086670156 0x60c37780d1043a 0x179c35586a303f6 0xb40be842304fe) (w 0x1ac40dd85910d6e 0xdc0538129126a 0x214435f86b30d52 0x400482430032)))) (q (q (q (w 0x5c00840198022 0x1aa400c86b900c2 0x25b440540178002 0x26d41ea4019907a) (w 0x194c0b18a30806f 0x11e46180708077 0x17e402f80871151 0x16440be8423043e)) (q (w 0x1c6c3a880518376 0xdb202cc0090486 0xf440a584470156 0x1a41b782d70046) (w 0x213401680811312 0x540088469048a 0x8e00b80090486 0x11c34c81610cf1))) (q (q (w 0x2e2023c77f0bae 0x28da02fc1bb0b22 0x12340b18229123a 0x1bc4008805f0cb6) (w 0x8c00b8a73005a 0x32408f40238012 0x27940a6814f0cda 0x19638d8715054e)) (q (w 0x14400f85d70ce1 0x1644032807f00b2 0x90c10f85d50376 0x122c0be80091186) (w 0x240168047002a 0x14401d401f802e 0x122c03286f100be 0x54016821f0baa))))) (q (q (q (q (w 0x7c0048243002e 0x54016801f150e 0x175c093401f802e 0x7c0a6814f0122) (w 0x1d201dc01705ee 0x38407487e7107a 0x5c00882f7005a 0x240dd85910076)) (q (w 0x17cc1e181828077 0x5f40bd84630f32 0x1c6a023c07f149e 0xdbc54f80470076) (w 0x87c04085910c3a 0x122c00482430376 0x44016801f0046 0x2c40a5403b802e))) (q (q (w 0x1e439380ab07e2 0x2041b78a9f008e 0x87c30e81bb0b22 0x1fc02c40478022) (w 0x5c38d877f0a2a 0xec0dd85910916 0xb401d8047005a 0x90c2458023003e)) (q (w 0x9200fc0170012 0x26f2009c01305ea 0x262011c9bf0fce 0x53c33781b10042) (w 0x534186811b0226 0x8a010c8c3026e 0x230c010887d0c36 0x2400b80130606)))) (q (q (q (w 0x12ec03c4021803e 0x5340a780eb0156 0x4c12180210022 0x4e00f8009002e) (w 0xfc39189470079 0x15242c888510022 0x58433640218376 0x1c6c08f868b0fce)) (q (w 0x8c01f80108047 0x164400b814d0c36 0xd400981bb0a92 0x72011c009003e) (w 0x7600981bb0b22 0x1c7c3cc804b0ee5 0x944a3801c804b 0x840dd85490046))) (q (q (w 0x5c00f80350026 0x6200ec0090486 0x6607080e90fce 0x1a6441e896d0b79) (w 0x220c24681630fce 0x68c00c801b0086 0x4c00b8009003a 0x12004c01f006a)) (q (w 0x1600480330df6 0x12004c0311431 0x1f4c014401389fa 0x22009c013000a) (w 0x4c12d807312c6 0xa004c8bf000a 0x1240028083011a 0x14c04680048007)))))) (q (q (q (q (q (w 0x4e0028083000a 0x1aa00bc0850009 0x663a1872b052a 0x664311804f0e65) (w 0x5c3a580190136 0x2c14580070e86 0x1cac3898289001a 0x4355873f0012)) (q (w 0x22ac13f862f0c22 0x140018013048a 0x1cec021802e8013 0x1c4c355873f0012) (w 0x400180130152 0x1e9c318809c8007 0x435386fb014a 0xb2004c003000a))) (q (q (w 0x1c0400a82b30c62 0x18bc2ef854907ae 0x1bdc1f7826d0376 0x1a9c03e86890df6) (w 0x2438780050002 0x6d2000c0110006 0x1f413e845907d6 0x1a2437b824d0022)) (q (w 0x1c2c004870f00fa 0x1400180010e12 0x1ec3af87008013 0x214415486fd0e1e) (w 0x438480090fa6 0x1f434486fb0dee 0x1e52000c0050006 0x12e400040038146)))) (q (q (q (w 0x260db86be800b 0x2009c1a70001 0x4840004015822e 0x6608e8000802f) (w 0x200dc1110001 0x904000401d84aa 0x8612b8000803f 0x2011c23b0001)) (q (w 0x265c0004025908a 0xb625380008053 0x2017c8cb0001 0x29bc0004031925a) (w 0xee4358000806b 0x201ec4b70001 0x29b4000403f84b2 0x604a80008087))) (q (q (w 0x11e38381b70e1d 0x752024c1ef0ea5 0xce41e384250f92 0x9b42e5827f0bce) (w 0x184402482530c0a 0x1f9c33a404984fe 0x1adc00486b88097 0x1c24023870a8013)) (q (w 0x2600486ba808f 0xb441af89811219 0x10c22e84590c52 0x18a4478890c8087) (w 0x10c1e083c51166 0x13e0a880248087 0x112a010c02111b9 0x6c4016801f0442))))) (q (q (q (q (w 0x11c05780c1035e 0x4c01081950012 0x261c057401f805e 0x7e014801e8043) (w 0x33a016c2bd0071 0xea017c01f01d6 0x11a4009803b93ce 0x14604783aa8027)) (q (w 0x296c01584810071 0xe60be865d0c92 0xc44a802d08f1 0x5f412987c70daa) (w 0xbf401884548007 0xd4c02283db07ba 0x29ec1968269065e 0x1f1c52d847f13be))) (q (q (w 0x1ae401582a104a6 0xdf4193402d82fa 0x2448182d70386 0x181400f802d0d76) (w 0xa8435f885b04a6 0x5f400986b90056 0x84030802f0d6e 0x5f400986b90056)) (q (w 0x26030802f0d6e 0xaa010ca730cb5 0x29cc01c402b894a 0x94c3e388510006) (w 0x154033802100b6 0xe03080eb0412 0x5f40158195007d 0x1adc35186b50d72)))) (q (q (q (w 0x7c00485030006 0x11f2001c01300c2 0x70c16082d7064a 0x11c2508903038a) (w 0x17e413f86110e16 0x204c12288ab043e 0x2638787090e0e 0x133400483570c19)) (q (w 0x154033864d0dfa 0xc40986a70e0e 0x184009821f0bf2 0x2601a86c08007) (w 0x7446e402180c2 0xd432c4005800a 0x25bc0f4850c803b 0x258c00ec01d009a))) (q (q (w 0xcd2015c0210006 0x9c103402d806a 0xcc060802d1452 0x7c075801d0486) (w 0xac13685d90bbe 0x1b8200fc0210006 0x10c4868865024a 0x7c00e84cd0116)) (q (w 0x1cc1ce40278006 0x9b42ec8027000a 0x7c00e808b098a 0x160a680038006) (w 0x2ba00ec0ab00a1 0x6c3ff80eb009e 0x13340018005002e 0x19d41d98814803f))))))) (q (q (q (q (q (w 0x179c3b7877b0d26 0x7c3f3827f02a2 0x3ac00b801b0ffe 0xc26680af000a) (w 0x1a4c0b0804a803f 0x1ffc0a880250ede 0x1407580170036 0xc00f8243099a)) (q (w 0x231c00c800e803f 0x1a02007c003000a 0x28451b867502be 0x219404f80af075a) (w 0xd4014826d0bbe 0x6c00b80eb00c2 0xc00f84cd000a 0xc3f3800e803f))) (q (q (w 0x8c46e401f803e 0x96234803a8047 0x64012825f001d 0x140118017003e) (w 0x1c001c0110006 0x1e1458002800b 0xa007c2870005 0x34001400b8016)) (q (w 0x461448002801b 0xa00bc6c70005 0x6c01b40198e6e 0x9b42ef814d01d6) (w 0x1cac009873f05be 0x2c010803d0e66 0x1c001800d000a 0x3741ad401b8022)))) (q (q (q (w 0xfa4414801507d6 0x2c00680050e6a 0x5600380110006 0x104142838b0159) (w 0xd6c1dc8049028a 0xb7c2088243078e 0x17403180150e66 0xce413685470ff2)) (q (w 0x1cec2f6872b0e6a 0x24000873f0d56 0x2c0018019002e 0xc3200ac00d000a) (w 0x15c0da860f048e 0xedc414874b07d6 0x1400180010e7e 0x1044155815a803f))) (q (q (w 0x18c05780c1054e 0x1ccc000873f00ba 0x5c00c86ab003e 0x2400a86fb0006) (w 0xc39d85ed0e56 0x26002800b001a 0x2bc153801d029d 0x9b42ec80090e56)) (q (w 0x87c2fc81bb0b22 0xc37d80030e76 0xfdc22b8438802b 0x53c0a680ab01d6) (w 0x177c3d4832f0e6a 0x9b416f84110b96 0x54000873f0e5e 0x1cec004803d0e66))))) (q (q (w 0xc002872b0bda 0x1c008800b001a 0x5341f588f68003 0x177c00d885508f6) (w 0xf439982df04da 0x4c39f872b0042 0x34002800b0002 0x1e00880070006)) (w 0x13b4307808907e9 0xc3958001000e 0x3c1968005012e 0x22)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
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
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1259,Z2354,Z3799⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1666 1) 34),Z2653,Z3939⟩,⟨Z632,(R u34 Z1906 34),(R (R u124 Z3123 124) u128 128),(R Z4040 u91 91)⟩,⟨Z937,(R u34 Z2122 34),Z3539,Z4136⟩⟩,⟨⟨(R u65 Z128 65),Z1394,Z2375,Z3842⟩,⟨(R Z483 u2 2),Z1746,Z2755,Z3960⟩,⟨Z660,(R u7 Z1962 7),(R Z3228 u125 125),Z4060⟩,⟨(R Z1046 u22 22),Z2185,Z3593,(R Z4162 u121 121)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1496 u95 95) u125 125),(R u63 Z2402 63),Z3886⟩,⟨Z531,(R u34 Z1811 34),Z2872,Z3981⟩,⟨(R u7 Z729 7),Z2026,Z3331,Z4095⟩,⟨Z1129,(R u124 Z2266 124),Z3661,Z1129⟩⟩,⟨⟨(R u7 Z317 7),(R u96 Z1542 96),Z2499,(R Z3915 u121 121)⟩,⟨Z611,Z1867,(R (R Z2935 u59 59) u61 61),Z4021⟩,⟨Z790,Z2057,Z3462,(R Z4115 u107 107)⟩,⟨(R u86 Z1212 86),(R Z2324 u111 111),Z3745,(R u86 Z1212 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z1285 u81 81) u90 90) u91 91) u121 121),Z2359,Z3813⟩,⟨(R u1 Z426 1),(R u98 (R u65 Z1692 65) 98),(R (R (R Z2696 u84 84) u114 114) u115 115),(R Z3944 u91 91)⟩,⟨Z638,(R u34 Z1917 34),Z3196,(R Z4045 u91 91)⟩,⟨(R u18 Z971 18),(R u98 Z2145 98),Z3574,(R Z4141 u115 115)⟩⟩,⟨⟨Z158,(R u124 (R u96 Z1439 96) 124),Z2379,Z3861⟩,⟨(R (R Z510 u66 66) u90 90),Z1764,(R Z2778 u22 22),Z3965⟩,⟨Z671,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4079⟩,⟨Z1064,(R Z2195 u59 59),Z3601,Z1064⟩⟩,⟨⟨Z275,Z1506,Z2453,Z3898⟩,⟨Z543,(R u98 Z1828 98),(R Z2884 u55 55),Z3993⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),Z2040,Z3339,Z4101⟩,⟨(R (R Z1176 u71 71) u95 95),Z2276,Z3684,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u7 Z322 7),(R u63 Z1569 63),(R (R (R (R Z2538 u81 81) u114 114) u115 115) u121 121),Z3922⟩,⟨(R Z617 u80 80),Z1875,Z2972,Z4025⟩,⟨(R u18 (R u1 Z833 1) 18),Z2065,Z3469,(R Z4120 u107 107)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z2328 u111 111) u125 125),Z3759,(R u96 (R u86 Z1222 86) 96)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1302 18),Z2364,Z3826⟩,⟨(R u65 Z443 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),(R Z3950 u107 107)⟩,⟨Z647,(R u98 Z1936 98),(R Z3200 u61 61),Z4051⟩,⟨(R u18 Z983 18),(R u98 Z2157 98),Z3579,Z4151⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1464,(R u63 Z2388 63),Z3874⟩,⟨Z518,Z1769,(R u86 Z2783 86),Z3971⟩,⟨Z716,Z2013,Z3317,Z4083⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2228,Z3632,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1526 u22 22) u32 32),Z2459,Z3905⟩,⟨Z571,(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128),(R Z4005 u115 115)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z2044,Z3412,Z4105⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2297 u61 61),Z3706,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z363 7),(R u96 Z1643 96),(R u34 (R u18 Z2561 18) 34),Z3928⟩,⟨Z621,Z1886,(R (R (R Z3016 u90 90) u114 114) u121 121),Z4030⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2077,Z3493,Z4125⟩,⟨Z1236,Z2332,Z3765,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1363 u59 59),Z2369,Z3831⟩,⟨(R u65 Z450 65),(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),(R Z3955 u115 115)⟩,⟨Z656,(R u98 Z1948 98),(R (R Z3224 u125 125) u128 128),Z4055⟩,⟨Z1038,Z2172,Z3586,(R Z4157 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1473 u61 61),(R u63 Z2396 63),Z3882⟩,⟨Z525,(R u34 Z1800 34),(R u86 Z2794 86),Z3976⟩,⟨(R Z723 u80 80),Z2019,Z3323,(R Z4091 u115 115)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2241,Z3639,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u7 Z310 7),(R u86 Z1535 86),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3909⟩,⟨Z593,Z1854,Z2922,Z4015⟩,⟨Z782,Z2051,Z3445,Z4110⟩,⟨Z1192,Z2307,Z3722,Z1192⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z2616 u55 55) u59 59),(R Z3934 u115 115)⟩,⟨Z627,Z1900,(R u124 (R u123 Z3106 123) 124),(R Z4036 u91 91)⟩,⟨Z926,Z2089,Z3517,(R Z4130 u121 121)⟩,⟨Z1247,Z2342,Z3787,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1260,Z2356,Z3803⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1668 1) 34),Z2654,Z3940⟩,⟨Z633,(R u34 Z1910 34),Z3177,(R Z4041 u91 91)⟩,⟨Z938,(R u34 Z2125 34),Z3540,Z4137⟩⟩,⟨⟨(R u65 Z129 65),Z1397,Z2376,Z3847⟩,⟨Z486,Z1751,Z2756,Z3961⟩,⟨Z665,(R Z1979 u55 55),(R u63 Z3235 63),Z4061⟩,⟨(R u86 Z1051 86),Z2188,Z3594,Z4164⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),Z2435,Z3895⟩,⟨Z532,(R u34 Z1813 34),(R Z2880 u55 55),(R Z3983 u91 91)⟩,⟨(R u7 Z735 7),Z2028,Z3333,Z4096⟩,⟨(R u7 Z1132 7),Z2267,Z3665,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z318 7),(R u86 Z1546 86),Z2511,Z3917⟩,⟨(R Z613 u80 80),Z1868,(R (R Z2938 u59 59) u61 61),Z4022⟩,⟨Z792,Z2060,Z3463,(R Z4116 u107 107)⟩,⟨(R u96 Z1216 96),(R (R Z2325 u111 111) u125 125),Z3749,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1293 18),Z2361,Z3816⟩,⟨(R u65 Z434 65),(R u98 (R u65 Z1694 65) 98),Z2700,Z3945⟩,⟨Z643,(R u34 Z1922 34),Z3197,(R Z4046 u91 91)⟩,⟨(R u18 Z972 18),(R u98 Z2148 98),Z3575,Z4143⟩⟩,⟨⟨Z159,Z1447,Z2380,Z3866⟩,⟨Z512,Z1765,(R Z2779 u22 22),Z3968⟩,⟨Z681,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u63 Z3266 63),Z4080⟩,⟨Z1065,(R Z2196 u59 59),Z3603,Z1065⟩⟩,⟨⟨(R u86 Z276 86),Z1507,Z2456,Z3900⟩,⟨(R (R Z562 u91 91) u107 107),(R u98 Z1829 98),Z2897,(R Z3995 u107 107)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2041,Z3341,Z4102⟩,⟨(R (R Z1177 u95 95) u119 119),Z2283,Z3686,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z323 7),(R u63 Z1571 63),(R u34 (R u18 Z2551 18) 34),(R Z3923 u91 91)⟩,⟨Z618,Z1877,(R Z2989 u60 60),Z4026⟩,⟨(R u18 (R u1 Z836 1) 18),Z2067,Z3471,(R (R Z4121 u107 107) u121 121)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2329,Z3762,(R u96 (R u86 Z1223 86) 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u18 Z1303 18),Z2365,Z3827⟩,⟨(R u65 Z446 65),(R u98 Z1730 98),(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨Z648,(R u98 Z1937 98),(R Z3201 u61 61),Z4052⟩,⟨(R u18 Z985 18),(R u98 Z2158 98),Z3581,(R Z4153 u115 115)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1469 u61 61),(R u63 Z2390 63),Z3875⟩,⟨Z519,Z1779,Z2787,Z3972⟩,⟨(R Z718 u80 80),Z2014,Z3318,Z4084⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2230,Z3633,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u7 Z306 7),(R u96 (R u86 Z1528 86) 96),Z2460,Z3906⟩,⟨Z575,(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),Z4007⟩,⟨Z778,Z2045,Z3420,Z4106⟩,⟨Z1182,(R Z2299 u61 61),Z3716,Z1182⟩⟩,⟨⟨Z398,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2597,(R Z3929 u107 107)⟩,⟨Z622,Z1892,(R u124 (R u123 Z3100 123) 124),(R Z4031 u121 121)⟩,⟨Z917,Z2080,Z3495,(R Z4127 u115 115)⟩,⟨Z1239,Z2333,Z3773,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1364 u59 59),Z2370,Z3835⟩,⟨(R u65 Z452 65),(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z3956⟩,⟨Z657,(R u98 Z1949 98),(R (R Z3225 u125 125) u128 128),Z4056⟩,⟨Z1039,Z2174,Z3587,Z4158⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1481,(R u63 Z2398 63),Z3883⟩,⟨Z528,(R u34 Z1801 34),(R u86 Z2795 86),Z3977⟩,⟨Z724,Z2020,Z3325,(R Z4092 u115 115)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u124 Z2261 124),Z3641,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u7 Z314 7),Z1536,(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3912 u115 115)⟩,⟨Z594,Z1855,Z2932,(R Z4017 u91 91)⟩,⟨Z784,Z2052,Z3452,(R Z4111 u121 121)⟩,⟨Z1201,Z2311,Z3733,Z1201⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2619 u55 55) u59 59),Z3935⟩,⟨Z628,Z1901,(R u124 (R u123 Z3107 123) 124),(R Z4037 u91 91)⟩,⟨Z934,(R (R Z2114 u107 107) u121 121),Z3524,Z4132⟩,⟨Z1248,Z2343,Z3789,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1282 u81 81) u90 90) u91 91),Z2357,Z3806⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1669 1) 34),(R Z2673 u60 60),Z3941⟩,⟨Z634,(R u34 Z1911 34),Z3194,(R Z4042 u91 91)⟩,⟨Z940,(R u34 Z2128 34),Z3543,(R Z4138 u121 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1402,Z2377,Z3848⟩,⟨Z498,Z1754,Z2761,Z3963⟩,⟨Z666,(R (R Z2005 u111 111) u119 119),(R u63 Z3236 63),(R Z4062 u121 121)⟩,⟨(R u86 Z1053 86),(R Z2191 u59 59),Z3595,(R Z4166 u121 121)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),Z2446,Z3896⟩,⟨Z536,(R u98 Z1826 98),(R Z2881 u55 55),Z3985⟩,⟨Z747,Z2031,Z3335,(R Z4097 u121 121)⟩,⟨(R u7 Z1141 7),(R u124 Z2268 124),Z3670,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z319 7),(R u63 Z1566 63),Z2512,Z3918⟩,⟨(R Z614 u80 80),Z1872,Z2965,(R Z4023 u107 107)⟩,⟨Z795,Z2063,Z3465,(R (R Z4118 u107 107) u115 115)⟩,⟨(R u96 Z1217 96),(R (R Z2326 u111 111) u125 125),Z3756,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1297 18),Z2362,Z3817⟩,⟨(R u65 Z437 65),(R u98 (R u65 Z1695 65) 98),Z2710,Z3948⟩,⟨Z645,(R u34 Z1924 34),(R Z3198 u61 61),(R (R Z4047 u91 91) u121 121)⟩,⟨(R u18 Z974 18),(R u98 Z2151 98),Z3577,Z4145⟩⟩,⟨⟨Z172,Z1453,Z2381,Z3868⟩,⟨Z513,Z1766,Z2781,Z3969⟩,⟨Z694,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u63 Z3267 63),(R Z4081 u107 107)⟩,⟨(R Z1075 u81 81),Z2223,Z3613,(R Z1075 u81 81)⟩⟩,⟨⟨(R u86 Z287 86),Z1510,Z2457,(R Z3901 u91 91)⟩,⟨(R (R Z564 u91 91) u107 107),(R u98 Z1836 98),Z2904,Z3997⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),Z2042,Z3384,(R Z4103 u107 107)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2285,Z3697,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z353,(R u63 Z1572 63),(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z619,Z1880,(R Z2991 u60 60),(R Z4028 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2074,Z3488,(R Z4123 u107 107)⟩,⟨(R u96 Z1228 96),Z2330,Z3763,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u18 Z1306 18),Z2367,Z3829⟩,⟨(R u65 Z447 65),(R u98 Z1731 98),(R (R Z2726 u55 55) u61 61),Z3952⟩,⟨Z651,(R u98 Z1942 98),Z3222,Z4053⟩,⟨Z1023,(R u98 Z2160 98),Z3582,(R Z4154 u115 115)⟩⟩,⟨⟨Z194,(R Z1470 u61 61),(R u63 Z2392 63),Z3880⟩,⟨Z522,(R (R Z1796 u107 107) u115 115),(R u86 Z2788 86),Z3973⟩,⟨(R Z720 u80 80),Z2016,Z3319,Z4086⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2232,Z3635,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u7 Z308 7),(R u96 Z1529 96),Z2472,(R Z3907 u107 107)⟩,⟨Z588,(R u98 Z1841 98),(R (R Z2910 u119 119) u128 128),Z4009⟩,⟨Z779,Z2046,Z3424,(R Z4108 u115 115)⟩,⟨Z1188,(R Z2300 u61 61),Z3719,Z1188⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2598,Z3930⟩,⟨Z624,Z1893,(R u124 (R u123 Z3101 123) 124),Z4033⟩,⟨Z922,Z2086,Z3496,Z4128⟩,⟨Z1242,Z2339,Z3774,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1366 u59 59),Z2371,Z3837⟩,⟨Z455,(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z3957⟩,⟨Z658,Z1958,(R (R Z3226 u125 125) u128 128),Z4057⟩,⟨Z1043,Z2179,Z3589,(R Z4159 u121 121)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1494 u95 95),(R u63 Z2399 63),Z3884⟩,⟨Z529,(R u34 Z1802 34),Z2859,(R Z3978 u121 121)⟩,⟨Z725,Z2021,Z3327,Z4093⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2262,Z3642,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u7 Z315 7),(R u96 (R u86 Z1540 86) 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3913⟩,⟨Z601,Z1860,(R (R Z2933 u59 59) u61 61),Z4018⟩,⟨Z786,Z2054,Z3458,Z4113⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2320,Z3735,(R u96 (R u86 Z1210 86) 96)⟩⟩,⟨⟨(R Z405 u80 80),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2620 u55 55) u59 59),Z3936⟩,⟨Z630,Z1903,(R u124 Z3111 124),(R Z4038 u91 91)⟩,⟨Z935,Z2117,Z3525,Z4133⟩,⟨Z1251,Z2344,Z3791,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z1283 u81 81) u90 90) u91 91) u121 121),Z2358,Z3810⟩,⟨(R u1 Z424 1),(R u98 (R u65 Z1689 65) 98),(R u124 Z2690 124),Z3943⟩,⟨Z637,(R u34 Z1916 34),Z3195,(R (R Z4044 u91 91) u115 115)⟩,⟨(R (R (R (R Z967 u81 81) u84 84) u91 91) u115 115),(R u34 Z2134 34),Z3560,Z4140⟩⟩,⟨⟨(R Z139 u71 71),(R (R Z1420 u32 32) u60 60),Z2378,Z3854⟩,⟨(R (R Z509 u66 66) u90 90),Z1763,(R Z2776 u22 22),(R Z3964 u91 91)⟩,⟨Z669,(R (R Z2006 u71 71) u111 111),(R u63 Z3246 63),Z4064⟩,⟨(R u86 Z1058 86),(R Z2193 u59 59),Z3596,(R u86 Z1058 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1500,Z2448,Z3897⟩,⟨Z539,(R u98 Z1827 98),(R Z2883 u55 55),Z3990⟩,⟨(R (R (R Z771 u71 71) u80 80) u95 95),Z2039,Z3337,(R Z4098 u121 121)⟩,⟨(R Z1151 u55 55),(R u124 Z2269 124),Z3682,(R Z1151 u55 55)⟩⟩,⟨⟨(R u7 Z320 7),(R u63 Z1568 63),Z2513,Z3919⟩,⟨(R Z616 u80 80),Z1874,Z2971,Z4024⟩,⟨(R Z798 u32 32),Z2064,Z3467,(R Z4119 u107 107)⟩,⟨Z1218,(R Z2327 u125 125),Z3758,Z1218⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u18 Z1299 18),Z2363,Z3823⟩,⟨(R u65 Z440 65),(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨Z646,(R u98 Z1932 98),(R Z3199 u61 61),(R Z4049 u91 91)⟩,⟨(R u18 Z981 18),(R u98 Z2154 98),Z3578,(R Z4147 u121 121)⟩⟩,⟨⟨Z185,Z1455,(R u63 Z2385 63),Z3873⟩,⟨Z515,Z1768,Z2782,(R Z3970 u107 107)⟩,⟨Z697,Z2011,(R u63 Z3272 63),(R Z4082 u107 107)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2224,Z3620,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u7 Z303 7),Z1519,Z2458,Z3902⟩,⟨Z565,(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z3999⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z2043,Z3385,Z4104⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2294,Z3703,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z362 7),(R u63 Z1573 63),(R u34 (R u18 Z2560 18) 34),Z3927⟩,⟨Z620,Z1881,(R u124 Z3003 124),Z4029⟩,⟨(R u18 (R u1 Z840 1) 18),Z2076,Z3489,Z4124⟩,⟨Z1235,Z2331,Z3764,Z1235⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1355,Z2368,Z3830⟩,⟨(R u65 Z449 65),(R u98 Z1732 98),(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨Z654,(R u98 Z1943 98),Z3223,(R Z4054 u107 107)⟩,⟨Z1037,(R u98 Z2161 98),Z3585,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1471 u61 61),(R u63 Z2394 63),Z3881⟩,⟨Z524,Z1799,Z2793,(R Z3975 u115 115)⟩,⟨(R Z721 u80 80),Z2017,Z3321,Z4089⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2236,Z3637,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u7 Z309 7),(R u96 Z1530 96),(R (R Z2482 u111 111) u128 128),Z3908⟩,⟨Z590,Z1852,Z2920,(R Z4011 u121 121)⟩,⟨Z781,Z2047,Z3437,Z4109⟩,⟨Z1189,(R Z2302 u61 61),Z3721,Z1189⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z2615 u55 55) u59 59),Z3931⟩,⟨Z626,Z1894,(R u124 (R u123 Z3105 123) 124),(R Z4034 u91 91)⟩,⟨Z924,Z2088,Z3505,Z4129⟩,⟨Z1245,Z2341,Z3786,Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1367 u59 59),Z2374,Z3840⟩,⟨Z471,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2753,(R Z3958 u121 121)⟩,⟨Z659,Z1959,(R (R Z3227 u125 125) u128 128),(R Z4059 u115 115)⟩,⟨(R Z1044 u22 22),Z2183,Z3591,Z4161⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1495 u95 95) u125 125),(R u63 Z2401 63),Z3885⟩,⟨Z530,(R u34 Z1810 34),Z2871,Z3980⟩,⟨(R u7 Z726 7),Z2025,Z3328,Z4094⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u124 Z2265 124),Z3644,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u7 Z316 7),(R u96 (R u86 Z1541 86) 96),Z2488,Z3914⟩,⟨Z607,Z1866,(R (R Z2934 u59 59) u61 61),Z4020⟩,⟨Z788,Z2055,Z3460,(R Z4114 u107 107)⟩,⟨(R u86 Z1211 86),(R (R Z2323 u111 111) u125 125),Z3739,(R u86 Z1211 86)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R u1 Z1663 1) 34),Z2647,(R Z3937 u121 121)⟩,⟨Z631,Z1905,(R u124 Z3113 124),(R (R Z4039 u91 91) u107 107)⟩,⟨Z936,(R u34 Z2119 34),Z3538,(R Z4135 u115 115)⟩,⟨Z1254,Z2345,Z3795,Z1254⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
