import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2526919 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117660227125306) (lf 90119) (lf 90119)) (lf 12685025453) (lf 1744981) (lf 66528305946681)) (node (lf 11745222795) (lf 12416622741) (lf 51133398212635) (lf 3375377)) (node (lf 48929945346069) (lf 68723570745373) (lf 194620672491619) (lf 3391835)) (node (lf 1482925) (lf 1679437) (lf 13429734148749316948012) (lf 3441021))) (node (node (node (lf 11208351879) (lf 2031736) (lf 11208351879) (lf 11208351879)) (lf 792729753094504590) (lf 48934106587159) (lf 2072819)) (node (lf 1204243) (lf 828762948696850582) (lf 53332555817037) (lf 3309867)) (node (lf 32437539397651) (lf 1745097) (lf 127558852821190) (lf 3408231)) (node (lf 127005875364007) (lf 6375956551) (lf 13577380161132188794928) (lf 119856431841296))) (node (node (node (lf 5033385995) (lf 126458870415456) (lf 5033385995) (lf 5033385995)) (lf 797232803100295312) (lf 53332287348821) (lf 14020102025498824769596)) (node (lf 7748434236364146507923) (lf 101717107875993) (lf 139103322218709) (lf 3522871)) (node (lf 14698111115) (lf 126457260597382) (lf 132506789404841) (lf 3342701)) (node (lf 12416589993) (lf 62128917192777) (lf 1666395641519816754) (lf 128653061865496))) (node (node (node (lf 112711552966797) (lf 136355548954736) (lf 112711552966797) (lf 112711552966797)) (lf 133603213631667) (lf 136904298930391) (lf 8658034785)) (node (lf 47832446984199) (lf 11584834533905444192282) (lf 778331) (lf 3162443)) (node (lf 1269903) (lf 14564270217) (lf 15906726115) (lf 3277173)) (node (lf 102816082649227) (lf 63227757748243) (lf 68727329415221) (lf 138548935098396)))) (node (node (node (node (lf 1204363) (lf 128655343566906) (lf 1204363) (lf 1204363)) (lf 8707709976289488486540) (lf 7852499029) (lf 13872528070710125068344)) (node (lf 44531361898509) (lf 1499191) (lf 12765570287955624935450) (lf 3522841)) (node (lf 10330573028832560988180) (lf 139100905906333) (lf 16242229475) (lf 3539291)) (node (lf 56628003282983) (lf 6241787981) (lf 132507057873101) (lf 3383707))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 96218677297294) (lf 12617996333166656798742) (lf 1990891)) (node (lf 5570256915) (lf 100617260679318) (lf 51133398229021) (lf 3457327)) (node (lf 50031738724379) (lf 5839069255) (lf 127008761233574) (lf 3539303)) (node (lf 1035923583082487942) (lf 1504246260973486094) (lf 132506789224625) (lf 131951059927056))) (node (node (node (lf 10403045515) (lf 136354475212896) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 53332287348761) (lf 16980484317)) (node (lf 810733705035423890) (lf 136901614182553) (lf 139103322218653) (lf 3440955)) (node (lf 33537051025429) (lf 4899528713) (lf 136905372803241) (lf 3441009)) (node (lf 15637749897) (lf 132506252353737) (lf 16443662547) (lf 138548666662936))) (node (node (node (lf 918828892453732493) (lf 138555109113976) (lf 918828892453732493) (lf 918828892453732493)) (lf 1089973376486105234) (lf 136903762043033) (lf 3227907)) (node (lf 12282175639) (lf 102816351084699) (lf 70925010313297) (lf 3457359)) (node (lf 1286289) (lf 7181279307) (lf 130307900137643) (lf 3375481)) (node (lf 1053944579064430763) (lf 12470512453668838203410) (lf 139104933028083) (lf 131953073193006)))) (node (node (node (node (lf 2617368583) (lf 138550948364346) (lf 2617368583) (lf 2617368583)) (lf 11142049619144025096206) (lf 14295916693) (lf 136905641238713)) (node (lf 9731956877) (lf 11437260579666835947542) (lf 14832853147) (lf 3178789)) (node (lf 14563877015) (lf 1135011022429847708) (lf 57731273252903) (lf 3408225)) (node (lf 56628003266567) (lf 14832738507) (lf 139104396091565) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 138552827412566) (lf 40133852274697) (lf 40133852274697)) (lf 11216124826914795126824) (lf 119311441649815) (lf 1925307)) (node (lf 12013707411) (lf 31339772715033) (lf 68725987057693) (lf 3162419)) (node (lf 10404368996933625331722) (lf 6912794631) (lf 62129454243881) (lf 3391851)) (node (lf 7046766631) (lf 1712209) (lf 132506990543024) (lf 85772107743256))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 63225878470707) (lf 53332287332377) (lf 1056863)) (node (lf 954862087519273109) (lf 1116994424628641944) (lf 8265136760400524181660) (lf 3162431)) (node (lf 51131384569869) (lf 14027399367) (lf 1925227) (lf 3359091)) (node (lf 32438747488267) (lf 1080978823225868432) (lf 16309313715) (lf 117658213859356))) (node (node (lf 1140973575) (lf 4094107701) (lf 136904298930377) (lf 3326211)) (node (lf 14429642899) (lf 846779546229620890) (lf 12987084341976450662480) (lf 3277139)) (node (lf 1843345) (lf 12175328519691929477130) (lf 68727060930667) (lf 3473785)) (node (lf 7315234859) (lf 133605361377491) (lf 139104933028021) (lf 1490998)))) (node (node (node (node (lf 9597689991) (lf 1884262) (lf 9597689991) (lf 9597689991)) (lf 97318524510375) (lf 16443482325) (lf 136905574121656)) (node (lf 11879456909) (lf 101717107957927) (lf 14698504347) (lf 3326245)) (node (lf 14564139161) (lf 4228309039) (lf 1612345848116068390) (lf 3539297)) (node (lf 127005338443943) (lf 14027432077) (lf 1974385) (lf 95667175669776))) (node (node (node (lf 1138699) (lf 131956025983066) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 972895731106496662) (lf 68727329235005)) (node (lf 14161207443) (lf 66524279021593) (lf 123709890978005) (lf 3408183)) (node (lf 14698127515) (lf 118210990497927) (lf 66528037642281) (lf 3539307)) (node (lf 11879653543) (lf 5436416017) (lf 64329148555347) (lf 117657945423896))) (node (node (node (lf 15944059559947) (lf 133056611369066) (lf 15944059559947) (lf 15944059559947)) (lf 102816619602099) (lf 123709622509781) (lf 8658067577)) (node (lf 30238247673863) (lf 32439015923739) (lf 6510338139) (lf 3227973)) (node (lf 10537361549) (lf 14564335817) (lf 1630362445917470794) (lf 3506547)) (node (lf 102816082665643) (lf 63228026200147) (lf 68727597867123) (lf 128653330300956))) (node (node (lf 9731956875) (lf 12685058227) (lf 9150562459341049888920) (lf 3482023)) (node (lf 14429905047) (lf 33539064438813) (lf 15101272273) (lf 3473751)) (node (lf 123155772539024) (lf 128657491853515) (lf 68726792478765) (lf 3219847)) (node (lf 11879686315) (lf 981902380739747986) (lf 1135041812513849524) (lf 128655075131446))))) (node (node (node (node (node (lf 141838208024582) (lf 119859250413626) (lf 141838208024582) (lf 141838208024582)) (lf 11879686285) (lf 6241820755) (lf 66527500640313)) (node (lf 11745222791) (lf 16443187381) (lf 50033349713947) (lf 3522833)) (node (lf 31337759301641) (lf 103916399665309) (lf 194621209362531) (lf 3440987)) (node (lf 12081004712) (lf 5436448843) (lf 13429788191944845393964) (lf 3473789))) (node (node (node (lf 13355835527) (lf 2064508) (lf 13355835527) (lf 13355835527)) (lf 96768768688294) (lf 48934106488855) (lf 2072811)) (node (lf 3422740499) (lf 101167352135846) (lf 68725987057755) (lf 3359023)) (node (lf 50029725442067) (lf 1745101) (lf 127558852821158) (lf 3424615)) (node (lf 127005338427527) (lf 5033746447) (lf 13577380161131920359472) (lf 123154966773776))) (node (node (node (lf 9597722763) (lf 128657893703776) (lf 9597722763) (lf 9597722763)) (lf 1080961229026328720) (lf 48934106603545) (lf 14020102025498287898684)) (node (lf 15944596496403) (lf 136901614297257) (lf 123709890928797) (lf 3211577)) (node (lf 14698373275) (lf 5436416071) (lf 136904835915977) (lf 3285391)) (node (lf 15637815465) (lf 62128917192721) (lf 1666395641519685682) (lf 131951596797976))) (node (node (node (lf 774704907479523466) (lf 138554572243056) (lf 774704907479523466) (lf 774704907479523466)) (lf 133602945163411) (lf 123709622509721) (lf 8657969249)) (node (lf 10268893331) (lf 12685107379) (lf 778327) (lf 3359055)) (node (lf 1237135) (lf 15638012041) (lf 130307900334251) (lf 3309941)) (node (lf 129205167055019) (lf 63228026183699) (lf 68727597867093) (lf 1425454)))) (node (node (node (node (lf 9799024774) (lf 131953878499386) (lf 9799024774) (lf 9799024774)) (lf 1433647) (lf 14564368595) (lf 13872496542763149099064)) (node (lf 10035244958226898321416) (lf 34638441930803) (lf 12765570287405265141786) (lf 3162395)) (node (lf 10330573028832560988168) (lf 851282596235411612) (lf 16242262243) (lf 3244381)) (node (lf 56628540153895) (lf 7315529805) (lf 132507057873069) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 128657222615126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 12617996332616565440534) (lf 1990875)) (node (lf 82814444134824463330082835) (lf 1515577) (lf 68725718605853) (lf 3506479)) (node (lf 50031738707987) (lf 6912811079) (lf 1908841) (lf 3211625)) (node (lf 1035927981128999046) (lf 1504253957957566478) (lf 132506990739664) (lf 133050571571216))) (node (node (node (lf 11476787339) (lf 138553498501216) (lf 11476787339) (lf 11476787339)) (lf 32439284441139) (lf 48934106505241) (lf 139104664527069)) (node (lf 954848893111279762) (lf 833265998702641304) (lf 139103053717661) (lf 3473723)) (node (lf 51129237069837) (lf 5973352521) (lf 1080992019110232232) (lf 3457393)) (node (lf 1400875) (lf 132505178546321) (lf 16443662515) (lf 95667980976156))) (node (node (lf 1171471) (lf 1482805) (lf 136904298930389) (lf 3260675)) (node (lf 14429659287) (lf 12550824107) (lf 106390194929471084095537232) (lf 3490127)) (node (lf 1843357) (lf 7181393995) (lf 15772442795) (lf 3408249)) (node (lf 1053937981860438154) (lf 120410953392339) (lf 136905641320661) (lf 133052584837166)))) (node (node (node (node (lf 4764852231) (lf 1753174) (lf 4764852231) (lf 4764852231)) (lf 11142112670088899674126) (lf 14832836821) (lf 136905641107641)) (node (lf 114908697059465) (lf 11437233557518980268054) (lf 14698569931) (lf 3195173)) (node (lf 12416393365) (lf 1135011022027194524) (lf 56631493189671) (lf 3440993)) (node (lf 56628540137479) (lf 15906480331) (lf 132507057627309) (lf 3539327))) (node (node (node (lf 900812294115631238) (lf 123159932829786) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524526737) (lf 118211661586583) (lf 1794235)) (node (lf 14161191059) (lf 66524279136297) (lf 68725718556701) (lf 3309875)) (node (lf 10537361555) (lf 56630687883271) (lf 66527500755017) (lf 3441003)) (node (lf 3825606697) (lf 6510223437) (lf 132506722107568) (lf 100065759117336))) (node (node (node (lf 13624500363) (lf 136354877866086) (lf 13624500363) (lf 13624500363)) (lf 63225610002451) (lf 66526963769417) (lf 1056831)) (node (lf 1237015) (lf 1116994424494424216) (lf 9298167940976811344028) (lf 3350935)) (node (lf 10478164980977407000588) (lf 14564270279) (lf 59930565173323) (lf 3391859)) (node (lf 58827831894059) (lf 1728595) (lf 16309182643) (lf 119857237147676))) (node (node (lf 3154255887) (lf 7852204085) (lf 136904298930329) (lf 3350935)) (node (lf 118209782145171) (lf 1548349) (lf 12987084341976316444752) (lf 3359063)) (node (lf 10537345169) (lf 129207314784459) (lf 62129722712141) (lf 3506553)) (node (lf 4094042157) (lf 120410953375891) (lf 136905641074869) (lf 119858981978166)))) (node (node (node (node (lf 11208302727) (lf 1917034) (lf 11208302727) (lf 11208302727)) (lf 97318524510351) (lf 16443416725) (lf 136905573990584)) (node (lf 11879456905) (lf 101717107957911) (lf 990912328639266970) (lf 3211559)) (node (lf 119309428007049) (lf 1432179320012849198) (lf 1612345298024710182) (lf 3309923)) (node (lf 100616656707719) (lf 15906611405) (lf 62129722695729) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 133055537627226) (lf 1812062219) (lf 1812062219)) (lf 132503030849681) (lf 118761685827734) (lf 68726792364093)) (node (lf 12013756563) (lf 11511308765289616048152) (lf 123709890977997) (lf 3424567)) (node (lf 12550627475) (lf 127008023044231) (lf 13282196226605859799080) (lf 3178861)) (node (lf 12416524455) (lf 7584096337) (lf 64329148424243) (lf 119856968712216))) (node (node (node (lf 24740957921293) (lf 136355146301546) (lf 24740957921293) (lf 24740957921293)) (lf 100617462112403) (lf 136903762043093) (lf 8658067569)) (node (lf 47830433718279) (lf 11584834534455804051498) (lf 6510338135) (lf 3293509)) (node (lf 14832345243) (lf 15638077641) (lf 1630362445917470762) (lf 3539315)) (node (lf 96218878664843) (lf 63227623530515) (lf 66528306159701) (lf 131951865233436))) (node (node (lf 96216999387275) (lf 12148170901) (lf 9150593986187708924056) (lf 3514795)) (node (lf 118209782145159) (lf 68723570860077) (lf 123709823844560) (lf 3490135)) (node (lf 160532187676712) (lf 119860459298954) (lf 59930564993069) (lf 3375485)) (node (lf 12684992683) (lf 1089988771796639890) (lf 1135043461982617780) (lf 136351656640566))))) (node (node (node (node (node (lf 1138823) (lf 123157785346106) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 7852433491) (lf 13872528070710125199448)) (node (lf 783705509597364358) (lf 16443220149) (lf 12765570287955625001034) (lf 3522835)) (node (lf 48929945346057) (lf 103916399599773) (lf 133606435250403) (lf 3473755)) (node (lf 1368103) (lf 6241755211) (lf 13429788193594314162220) (lf 3506557))) (node (node (node (lf 11208417415) (lf 119861129461846) (lf 11208417415) (lf 11208417415)) (lf 96768768688270) (lf 12617996333166656897094) (lf 2072795)) (node (lf 5570224147) (lf 101167352135830) (lf 53332555816989) (lf 3408175)) (node (lf 32437539397643) (lf 14228750536) (lf 1044962122311188646) (lf 3457383)) (node (lf 127005875298439) (lf 1504253957957566534) (lf 132507057856721) (lf 126453501706256))) (node (node (node (lf 10403029131) (lf 131956428636256) (lf 10403029131) (lf 10403029131)) (lf 1080961229026295952) (lf 53332287348809) (lf 16980549869)) (node (lf 46731190542357) (lf 136901614297241) (lf 139103322218701) (lf 3359035)) (node (lf 8043618171440365453450) (lf 5973286983) (lf 136904835915945) (lf 3375473)) (node (lf 12416524425) (lf 132506252353741) (lf 1666395090623021106) (lf 133051108442136))) (node (node (node (lf 918820095555379338) (lf 136355683172466) (lf 918820095555379338) (lf 918820095555379338)) (lf 133603213598867) (lf 136903762043081) (lf 3162371)) (node (lf 100615582834835) (lf 12685107371) (lf 1843297) (lf 3408207)) (node (lf 10335993998) (lf 1663051) (lf 15906726091) (lf 3342709)) (node (lf 129204361715851) (lf 12470404365078758055954) (lf 13724918087124272185396) (lf 119858445107246)))) (node (node (node (node (lf 1105927) (lf 133053390143546) (lf 1105927) (lf 1105927)) (lf 26941189316623) (lf 14832804051) (lf 13872528070709319761976)) (node (lf 10035389073414974177288) (lf 31339772796951) (lf 14832853203) (lf 3244315)) (node (lf 10330573028832560971784) (lf 1135011022429913260) (lf 1892455) (lf 3318163)) (node (lf 30239724199943) (lf 7315628109) (lf 130307900154029) (lf 3441023))) (node (node (node (lf 13745036271623) (lf 131955757547606) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688721) (lf 119311441748167) (lf 1990843)) (node (lf 10134659219) (lf 31339772813337) (lf 68725987057749) (lf 3522863)) (node (lf 50031738707979) (lf 6912925767) (lf 66528037642343) (lf 3309929)) (node (lf 1035927981531652230) (lf 1504253957957533710) (lf 132506990739632) (lf 136349106503696))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 63225475784723) (lf 66526426882073) (lf 139104664395965)) (node (lf 954862087250813074) (lf 1116994424628740264) (lf 139103053652125) (lf 3506491)) (node (lf 51131384569883) (lf 7047094345) (lf 1117020816129196200) (lf 3482023)) (node (lf 32438747504683) (lf 132506252353681) (lf 134706483716307) (lf 102265050841116))) (node (node (lf 1140973579) (lf 3825639475) (lf 123709622493337) (lf 3285391)) (node (lf 118209782161559) (lf 12550824091) (lf 12987084341976450695256) (lf 3539279)) (node (lf 1253521) (lf 6107521035) (lf 1062978719843958954) (lf 3424633)) (node (lf 1053944578930204810) (lf 133605092925651) (lf 136905641320629) (lf 138550143057966)))) (node (node (node (node (lf 2617434119) (lf 1785946) (lf 2617434119) (lf 2617434119)) (lf 11142112670088899641358) (lf 16443449557) (lf 136904835801273)) (node (lf 11879456911) (lf 11437260579666835849238) (lf 120410684874907) (lf 3260709)) (node (lf 119309428007061) (lf 4228341815) (lf 1612345848116297798) (lf 3490145)) (node (lf 10846928735012546469894) (lf 14832771277) (lf 1135039063399415980) (lf 83572547584016))) (node (node (node (lf 900812294652502150) (lf 126458467762266) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030849709) (lf 118761685926086) (lf 1135040162709586106)) (node (lf 10403111059) (lf 66524279136281) (lf 68725718491165) (lf 3326259)) (node (lf 10537361547) (lf 12027736550504451858438) (lf 66527500754985) (lf 3457387)) (node (lf 7046832169) (lf 5436448785) (lf 1085497268139327664) (lf 102264782405656))) (node (node (node (lf 7453250302387237781643) (lf 138553901154406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878437907) (lf 53332287234073) (lf 778303)) (node (lf 30238247673875) (lf 1531963) (lf 9298167940976811278492) (lf 3547567)) (node (lf 10478164998020038606868) (lf 15638012103) (lf 59930565173291) (lf 3424627)) (node (lf 58827831861259) (lf 50033618231379) (lf 1099011914909499570) (lf 123155772080156))) (node (node (lf 3154239499) (lf 7852171285) (lf 136903761928345) (lf 3416479)) (node (lf 12282159239) (lf 33539064504349) (lf 15101305049) (lf 3408215)) (node (lf 15100780697) (lf 120410282221707) (lf 62129722712109) (lf 3539321)) (node (lf 7315267629) (lf 133605092909203) (lf 1135043461982863572) (lf 123157516910646)))) (node (node (node (node (lf 13355786375) (lf 1966192) (lf 13355786375) (lf 13355786375)) (lf 97318524477583) (lf 9003002018649834406036) (lf 136904768684216)) (node (lf 14027202705) (lf 101717107859607) (lf 1810525) (lf 3326247)) (node (lf 7969822186296669536392) (lf 178126521466952) (lf 128108608643271) (lf 3342691)) (node (lf 127005875314855) (lf 15906480269) (lf 13577380161132188991568) (lf 1179664))) (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 118211594469526) (lf 14020102025498824900700)) (node (lf 14161240211) (lf 101717107974297) (lf 139103322218715) (lf 3473719)) (node (lf 14698111123) (lf 126458200129735) (lf 136905372803303) (lf 3244397)) (node (lf 11342766217) (lf 6510223377) (lf 63228563054643) (lf 123155503644696))) (node (node (node (lf 42333143965709) (lf 138554169589866) (lf 42333143965709) (lf 42333143965709)) (lf 133602945179827) (lf 119311441764505) (lf 8658067553)) (node (lf 47832447000599) (lf 11584834534455804051482) (lf 794719) (lf 3342661)) (node (lf 8117414155484147122316) (lf 14027399305) (lf 1630362445917274154) (lf 3178869)) (node (lf 129204361732267) (lf 63228026216531) (lf 66528306159669) (lf 133051376877596))) (node (node (lf 9731956871) (lf 16443154611) (lf 1794139) (lf 3547567)) (node (lf 7896026202252887867526) (lf 68723570860061) (lf 1859683) (lf 3539287)) (node (lf 1417385) (lf 128656552321162) (lf 68727060930637) (lf 3391869)) (node (lf 11611234445) (lf 1089990970819895442) (lf 2039929) (lf 138550679928886))))) (node (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 6241853525) (lf 13872528070710125199416)) (node (lf 1187857) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3490073)) (node (lf 10330428896601853558792) (lf 139100905971869) (lf 15705358563) (lf 3490139)) (node (lf 30239724216359) (lf 7315497035) (lf 139104396091627) (lf 3359103))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 96768768655502) (lf 12617996333166656897046) (lf 2072763)) (node (lf 3422773267) (lf 101167352037526) (lf 51133398294557) (lf 3440943)) (node (lf 50029725442059) (lf 1630279) (lf 127558852591782) (lf 3506535)) (node (lf 819750800968704134) (lf 12322848423588385046542) (lf 132507057856689) (lf 128652524994576))) (node (node (node (lf 11476770955) (lf 133055940280416) (lf 11476770955) (lf 11476770955)) (lf 1080961228892078224) (lf 66526963769431) (lf 16980549853)) (node (lf 99516339658901) (lf 136901614280857) (lf 123709890863261) (lf 3391803)) (node (lf 1286173) (lf 7047028807) (lf 136905372803273) (lf 3408241)) (node (lf 15637881001) (lf 132505178579089) (lf 16443662563) (lf 136349643374616))) (node (node (node (lf 918828892453707914) (lf 138554706460786) (lf 918828892453707914) (lf 918828892453707914)) (lf 1089971177462849682) (lf 119311441666201) (lf 3187075)) (node (lf 10268893319) (lf 12685107355) (lf 53332555800657) (lf 3440975)) (node (lf 1286297) (lf 6107537483) (lf 15906726059) (lf 3252619)) (node (lf 837765199746654346) (lf 12470512451469814947858) (lf 13724936103172250435636) (lf 126455514972206)))) (node (node (node (node (lf 1543626759) (lf 136351925076026) (lf 1543626759) (lf 1543626759)) (lf 11142112670088899674150) (lf 16443416787) (lf 136905641238745)) (node (lf 10035389090457605750792) (lf 11437260579666835947558) (lf 121510733439131) (lf 3522845)) (node (lf 12416393367) (lf 1135011022429913244) (lf 57731273482279) (lf 3375457)) (node (lf 56628540203047) (lf 14027432139) (lf 139104396091597) (lf 3473791))) (node (node (node (lf 22541666230281) (lf 136353804124246) (lf 22541666230281) (lf 22541666230281)) (lf 62125695639569) (lf 119311441748119) (lf 1925339)) (node (lf 10403094675) (lf 66524279136309) (lf 68725987057741) (lf 3211569)) (node (lf 10404224881745549475850) (lf 5839052807) (lf 62129454243913) (lf 3359083)) (node (lf 3825541159) (lf 1504253957554880526) (lf 1085497268139327664) (lf 138548129792016))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 32439284424723) (lf 66526963769429) (lf 1139544861982818492)) (node (lf 954862087519248530) (lf 1116994424628740248) (lf 9298167940976811344076) (lf 3522875)) (node (lf 51131384569877) (lf 7047159881) (lf 1117024664621220008) (lf 3506545)) (node (lf 58827831877675) (lf 1008921229187940496) (lf 134706483585203) (lf 1277980))) (node (node (lf 25839664226311) (lf 7852171315) (lf 136903762026649) (lf 3293443)) (node (lf 12282159251) (lf 12550758555) (lf 12987084341976450695248) (lf 3162451)) (node (lf 1843353) (lf 7181262859) (lf 1941613) (lf 3449251)) (node (lf 1417261) (lf 118211795902611) (lf 139104933028053) (lf 102266795671606)))) (node (node (node (node (lf 4765048839) (lf 1835104) (lf 4765048839) (lf 4765048839)) (lf 11142112669538808283150) (lf 14564368533) (lf 136905574121688)) (node (lf 14026940559) (lf 11437260579116744491030) (lf 14698569883) (lf 3309861)) (node (lf 14563877001) (lf 4228341807) (lf 1612345848116297766) (lf 3514795)) (node (lf 100617059377319) (lf 15906513101) (lf 1135037413930401964) (lf 85771570872336))) (node (node (node (lf 900812294652559497) (lf 128657491050586) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524493969) (lf 118761685926038) (lf 2072701)) (node (lf 12013723795) (lf 66524279119897) (lf 105181121517887267174711324) (lf 3359031)) (node (lf 12550643867) (lf 127008023060679) (lf 66528037642313) (lf 3506539)) (node (lf 7046897705) (lf 6510223433) (lf 1990771) (lf 1245208))) (node (node (node (lf 1155085) (lf 131957099724906) (lf 1155085) (lf 1155085)) (lf 11289668611578937106450) (lf 66526963769369) (lf 210015311609918)) (node (lf 47830433718291) (lf 33539064422427) (lf 9298154428528259072156) (lf 3178821)) (node (lf 10478164998020038606860) (lf 13490512009) (lf 59930564976683) (lf 3473779)) (node (lf 10994520702001000833034) (lf 63227757764691) (lf 2007157) (lf 126454307012636))) (node (node (lf 3154239495) (lf 12416622771) (lf 8265118743802991411352) (lf 3449251)) (node (lf 14429642887) (lf 68723570860085) (lf 15101305041) (lf 3424599)) (node (lf 15100780689) (lf 129207314768011) (lf 68726792478797) (lf 3187075)) (node (lf 7315365933) (lf 1089990970954121427) (lf 1117027414004367540) (lf 126456051843126)))) (node (node (node (node (lf 10134610055) (lf 1982578) (lf 10134610055) (lf 10134610055)) (lf 96218744414351) (lf 1761367) (lf 1121530463204868280)) (node (lf 7674638247921714299016) (lf 100617327796375) (lf 53332555817045) (lf 3244331)) (node (lf 1269787) (lf 1679561) (lf 128108608413863) (lf 3359079)) (node (lf 100617059360903) (lf 8707854109071898132620) (lf 13577380161132188991536) (lf 117657408552976))) (node (node (node (lf 2885902347) (lf 138553095848026) (lf 2885902347) (lf 2885902347)) (lf 132503030800529) (lf 1777753) (lf 14020102025498824900668)) (node (lf 14161436819) (lf 136901614297269) (lf 123709890977949) (lf 3506487)) (node (lf 12550627467) (lf 117661167575174) (lf 132506789404873) (lf 3309933)) (node (lf 15637749927) (lf 7583965201) (lf 1666395641519816786) (lf 126454038577176))) (node (node (node (lf 112711552835723) (lf 133057014022256) (lf 112711552835723) (lf 112711552835723)) (lf 102816619585683) (lf 123709622509769) (lf 8658034801)) (node (lf 47832446984211) (lf 11584834534455803985946) (lf 6376087639) (lf 3162439)) (node (lf 1269911) (lf 15638143177) (lf 1630361895557480490) (lf 3228021)) (node (lf 102815948431499) (lf 50033618214931) (lf 68727329415253) (lf 136349911810076))) (node (node (lf 11745239183) (lf 12685090997) (lf 51133398278171) (lf 3383707)) (node (lf 1253401) (lf 68723570810909) (lf 63229100089443) (lf 3359067)) (node (lf 1482921) (lf 128657491845258) (lf 68727060930605) (lf 3416479)) (node (lf 15906218155) (lf 1089990970954113170) (lf 66528306077785) (lf 1523770))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ae3ce822d0fc5 0x1c7a436c3590649 0x1dbc353486f8f12 0x21ce22b87be90e3) (w 0x218442284570f85 0x214c43988408f87 0x21d63b7876c90e7 0x21de3b6876f0e91)) (q (w 0x119c19248798b46 0x21ee3c486a288cf 0x1db443ec76f0e25 0x1824440c4f110ff) (w 0x221629686049107 0x221e33f87870cad 0x1e1a444c7890ed1 0x195c387888b8f12))) (q (q (w 0x1b12447c4f1111b 0xf0c3d248918f12 0x19e43924893909e 0x1da244ac51b0e4b) (w 0x225e32b888b9116 0xa9244cc8890d6d 0x6fc2a7489b8556 0x227e1c7886c913b)) (q (w 0x1e1c450c7890e89 0x1dce33d87728f0f 0x160c36c87670e79 0x78c1144583863a) (w 0x22960c7820e9147 0x1d1243cc8791109 0x1e4432b487b90f6 0x195c33e8792914f)))) (q (q (q (w 0x22ae1e184f09153 0x2092456c3170fc5 0x84a457c4d909b6 0x59c3e848b183a6) (w 0x115c41287b9094a 0x22ce27884ef088e 0x592358c7770d61 0x147c2a648b581f2)) (q (w 0xa0c2fd48b786aa 0x16cc1cb85ac8bf7 0x6e00d80349173 0x22ee1a883590875) (w 0x22f601483370351 0x14642ce88a10e3d 0x1c7e32c85710a5a 0x16b245fc3510681))) (q (q (w 0x12f441148c1846a 0x16aa461c815102e 0x14f42d648c58b0e 0x23260d08522918f) (w 0x1f8c3f888190a7a 0x1c42465c821103a 0x2a466c77d0efe 0x19fc3bd48cf8102)) (q (w 0x234e38b871491a3 0x1baa374c74d0dd1 0x1aae35586eb8e2e 0x1bfa46ac6770d75) (w 0x235e38786ff8f12 0x1b1a46cc67b0d99 0x236438348db8efe 0x237637f877a91b3))))) (q (q (q (q (w 0x1a6418e86730db9 0x1e363c6865691bf 0xc92454c8a90d81 0x119a470c4c50982) (w 0x19e4354445d88ba 0x4f40a0800a88cf 0x1ade3c486b691c7 0x1afa3b9c7730c11)) (q (w 0x1dbc37b48e58cf6 0x23a63c486f291cf 0x1d343c748eb8ed2 0x854354c6570d52) (w 0x1ab633e86ac91db 0x1dcc37d48ef842a 0x23c647386e68ee7 0xaa2479c3ad0852))) (q (q (w 0x23a438748f58342 0x23e63bf877c91ef 0x205247dc1bf0305 0x2f4243800b0282) (w 0x1de434948fd87a6 0x13ba361c17b0d86 0xc9233dc67b0e2a 0x1b5c18e48ff8972)) (q (w 0x5ec33986989203 0x1a6637984288ce7 0x186c30e85ed11f5 0x23ee0f0800a8de7) (w 0x2a481c3f3086d 0x241e09f89058276 0x4fc484c08102c9 0x243618c87e29217)))) (q (q (q (w 0xb74487c8db0d71 0x136c2774911852e 0x24563c486e29227 0x24661d689178e1e) (w 0x1bd4380c77f0e01 0x208248ec4871237 0xf1427d491f8cb2 0x17bc2a388e1064a)) (q (w 0x248e30d861d1243 0x2082492c5e90c2d 0x198441049278cbe 0x1c9437c4929902e) (w 0x24b6214892b8a32 0x1b9a438c8710d75 0x684293492f8ede 0x24ce0d082289263))) (q (q (w 0x24d642883dd1069 0x24de40a83dd103d 0x24da49cc6330c5a 0x146249dc62f0c52) (w 0x23cc409493d8a5a 0x24fe27f884291e7 0x15b213dc27b019d 0xc240ae458d8b1a)) (q (w 0x164c2d54941899a 0x25161f784369287 0x16c42d6835b0a99 0x9f42e58268928f) (w 0x1e4638b87909293 0x3944a5c25f0549 0xd641af85b2929b 0x19e633c874a929f)))))) (q (q (q (q (q (w 0x1f5442584ab1065 0x1f562ec86088e97 0x1832397c7890e5d 0x74c16f487790ee) (w 0x5fc167495185fa 0x1b1c16d42cf85a2 0x254e43d859e85a3 0x1d424aac76f0ea9)) (q (w 0x60416649578f12 0x19f43ad495982fa 0x25760e0824092b7 0x257e3a9877f0d71) (w 0x170432088d10ea1 0x2346328825105fa 0x1832279c87f09e5 0x19dc3c049618ed2))) (q (q (w 0x2a3b6c76d0c82 0x258e07b878181e2 0xa3a4b2c8f90ed5 0x9440e9821710e2) (w 0x1ddc33248718caa 0x5ec001869112cf 0x25ae2ed860892d3 0x1d4a4b6c4570c11)) (q (w 0x8ac2d8496f8efe 0x25ce0e9821692e3 0x1c824bac1850a35 0xa824bbc7530efe) (w 0x199400149798492 0x23e43a346658cce 0x25f62ec85c292f7 0x1a924bfc1f903d9)))) (q (q (q (w 0x19f436749818efe 0x13cc15a896c8cfb 0x34c0b244f388ae 0x25b60c7851a8d9f) (w 0x1b8a448c8910ef5 0xf0c2d148a19142 0x21dc2d149838a5a 0x243e487828e90ef)) (q (w 0x17da4a9c9530425 0x1d3439a4985882a 0x7ec1008224930f 0x262e0dc82249313) (w 0xb724c6c04f0451 0x74c2ae498f84a2 0x264e3bf87309323 0x1dbc39949958d72))) (q (q (w 0x265e2df85590eaa 0x16aa4ccc67d05b5 0x21ec109499b8a7e 0x26064c0873090f7) (w 0x267636b87770ddd 0x1b824cfc52b0a29 0x15c432146e18eee 0x268e29586169343)) (q (w 0x3424d2c2b51041 0x3460608281082e 0xd0220bc4e31025 0x26a621b89a786a6) (w 0x26b60d089ab887a 0x5c4005808507e6 0x3e44718165009a 0x205c20b84e1102a))))) (q (q (q (q (w 0x12540b249af89ba 0x10f427088151363 0x26bc01080250052 0xe8428d49af882e) (w 0x19dc39887230abe 0x85c35286a70cea 0xe8632a84ff03a6 0x138440a849702c9)) (q (w 0x840128029087a 0x15c42d046a7882e 0xf1440e886b0e63 0x22f427d83250762) (w 0x10dc21d83eb091a 0x189441184170ca2 0x11843ea8820917b 0xa9415588bd087e))) (q (q (w 0x208c17e82db0492 0xe8440c819d0c4a 0x19d43a287690d8e 0x85c35186a50cfe) (w 0x195432887e303a6 0x5c40b2806b030a 0x18bc40d816b0f9e 0x207c26e881701f2)) (q (w 0x205435388e30c56 0x10da1d0c41709c2 0x1ffa351c49b09ea 0x2041d088bd8c66) (w 0x59435183f30016 0x205c40a80f911c6 0x26bc20b84dd09c2 0x1dbc39143a18d4e)))) (q (q (q (w 0x1a9e25d83248d47 0x10f23b7c2fd0f9d 0x22524d7c0250052 0x206435e89b389fe) (w 0x34c1938337052e 0x195422f8437086a 0xe843f88417030a 0x206c3ff825111fe)) (q (w 0x207c31786330976 0x26bc471862b0936 0x13742708817102a 0x23fe1d087f1082e) (w 0x13fc360895b0b89 0x14840698819052e 0x19541a8835b1176 0xe843f88417030a))) (q (q (w 0x26d6270881492b7 0x1ffc27d825112b5 0x142c4da8633091a 0xf4c1d087f1103e) (w 0x18bc40d841708be 0x105c270881507e2 0x2043f1495b91fe 0x8415a800b10e2)) (q (w 0x5943db882100d6 0x614217846308c2 0x26de1d087f1082e 0x6ec15a861d1041) (w 0x2043f181a710e2 0x8c1a0800b0a3e 0x6140b2843b00d6 0x21c61d087f1082e))))))) (q (q (q (q (q (q (w 0x1ae40e5867505a1 0x258c0b1829700aa 0x1f3c17e887101a6 0xe640b7816b0f6e) (w 0x61432a89b709f6 0x125c1f9895b064a 0x206c3128823091a 0x18cc3ff82510c5e)) (q (w 0xfc440f83a10fe2 0xb464da841711fe 0x105c16883eb1369 0x137440b42d191fe) (w 0x592168c2d110e3 0x256e01488ff91c6 0x6b44dbc98b0355 0x176430b88209373))) (q (q (w 0xf942e189bb8bae 0xc335866d0de2 0x1d4c37383a900e2 0x244433a86770242) (w 0xa5c17e86b90d76 0xec412887cf0f3a 0x208c3ff816b02e2 0x189431984fb103e)) (q (w 0xc9420084b90c56 0xdd44dc83370a3e 0x258c218803900a6 0x205c40a895b01a6) (w 0x61432a84dd09c2 0xe843f88417083e 0xa419382d106ca 0x2c1f989a88cd7)))) (q (q (q (w 0x1b8a336c029009a 0xea430486bb9112 0x208c3ce83bf0bb2 0x18940b8881d103e) (w 0xad41c985ab0c56 0x1edc410889f064a 0x10fc231846108b2 0x19b419b851f086e)) (q (w 0x205c40a896307e6 0x13400584dd09c2 0xc9c014866b00d6 0xe843f884170ca2) (w 0x10f21d0c2d106ca 0xe8420b83f301e2 0x592335c00b136a 0x124c21a466d827a))) (q (q (w 0x138440b881508be 0x105c16883a109ba 0xfac22c84348de3 0x138440a8375064a) (w 0x205c37883a1082e 0xe86168866b09ba 0xb4420b89b1135d 0x20541d080250042)) (q (w 0x8a43f142d189c2 0x16c40e1854c8743 0x12641bf466b8b56 0xdcc4da449980a2) (w 0x116422f832486e7 0x205c40984370de3 0xdec26e84e3092a 0xdce24c837300a2))))) (q (q (q (q (w 0xaac15a82a70fe1 0xdce1b98164892b 0x25c224cc4710649 0x5f416948898ade) (w 0x2054249843c913f 0x124e271881309c2 0x92412882a90fe1 0x1bbc1f285c312b7)) (q (w 0x12cc18e86d70cce 0x1df41d486410772 0x19fc33a86e30ea2 0xbf430487690ed6) (w 0x207c41187ff0bb2 0x18cc3e784950f3a 0x5ac0b8862b0c4a 0x11841c087b71042))) (q (q (w 0x10dc21f86f108c6 0x8c00580a107e6 0xb443288493064e 0xdcc026806b06ca) (w 0x138440a84dd102e 0x16fa1b9c4e31026 0x1da427f867f0ea2 0x176429486091032)) (q (w 0x18bc411881b0a16 0xb4432884950c4a 0x74c3ff43e5903e 0x10fc1e983e48927) (w 0x118c23088210f6e 0x105c21e83f10876 0x17e21f2c9b510e2 0x199e30b861d0506)))) (q (q (q (w 0xb72371c42d082d 0x1da433f86c512b6 0x208c2ec82fd0c12 0x1edc4108495103e) (w 0x118c230862b0c4a 0x19543288437087e 0x10b427d467f85a2 0x50c3ff811f0cfe)) (q (w 0xf9440a81390f9e 0x1a9a216c4e31026 0xce421686a78972 0xf94271881311c6) (w 0x123421b4339902a 0x12ec19283e506a6 0x10b640a84170972 0x10b424d86e309f5))) (q (q (w 0xf941b988150672 0x15c440e433989c2 0x1b162268608885b 0x90e122817d0485) (w 0x1ffc3e784970cfd 0x205408f81430272 0x916271881309c2 0x14ac2b881d312a5)) (q (w 0x148c40e87e310d6 0xd0404b83c50102 0x142c3ff83250016 0x1ac01188231036) (w 0x18bc31983eb07e6 0x126c0b2862b0c4a 0x138c40a8813048a 0xb4432a865109c2)))))) (q (q (q (q (q (w 0xf9419c835106e6 0xc9425c89b4848b 0xce41a88245072a 0x206a122c87107ca) (w 0x234219cc81909fe 0x18cc40d87ff09fe 0x127440f89bb0c5e 0x1f3c272847d1186)) (q (w 0xcdc40c862b097e 0x1fc4246843506aa 0x12ec19286f101f2 0xdce43882450972) (w 0x1b921f2c9630489 0xb6c1d486c70efe 0x1e7412882fd00e6 0x5ac0b887f10f9e))) (q (q (w 0xec419381d301f2 0x1ffc27d84350fc6 0x1bc4114881b1046 0x1341bb86250c66) (w 0x126c1b2837500a6 0x21c412282d10caa 0xf94315881f06e6 0xe821b9c3e50282)) (q (w 0xa5c16d818f0396 0x19d433b86b90d92 0xbf42e287530eaa 0x58c3f887cf04a2) (w 0x206427f80f902d6 0x206c28587ff0a52 0x189431786331046 0x21c406982d10caa)))) (q (q (q (w 0x10cc1e9862b103e 0xb2a122c373048a 0x175c30b42d18382 0x152a1bbc52b06e7) (w 0xea630b861b038e 0x91c0e081c30c39 0xf96113822903b6 0x26d2246c1e50451)) (q (w 0x261c2ae4245848a 0x91612284168973 0x105e15281bb0351 0x259c36b44bb8552) (w 0xb425fc31d0006 0x42c06280c30062 0x93c4b440c58212 0xf2419241098496))) (q (q (w 0x194613082a88217 0x208a33ac8df02f5 0xd4c19f46778cba 0x134c19184d48cff) (w 0x135638b874e89a7 0x1b2630b81c70c35 0x182236bc25b0549 0x1764371c6571116)) (q (w 0x1d4644684ec8ddf 0x12143a9c7010f15 0x197425187558cae 0xdb425f487189b2) (w 0xd44293436786ce 0x118421b488b86b6 0x23461cd85969187 0x237e2af82d90b89))))) (q (q (q (q (w 0xd24a9c5710ab1 0x71400ec01d06ae 0x259e29e85b292b7 0x23de21488f709e1) (w 0xf561ef83d5097d 0x12621efc52b0b65 0xf14085449988d6 0x16ac10288d08217)) (q (w 0x1d3438249a98b66 0xdac2af84850e6a 0x16b42c983248e6b 0x18a41fe474d929e) (w 0x220430649b18c5e 0x1222440c52d08ae 0x262c11449b58946 0x121c46b84ec9317))) (q (q (w 0x16fc38b87589373 0x135438a49bb8e0e 0x1c561dd84ee89ab 0x1bea454c8a90521) (w 0x195a472c29111ca 0x21f4276478f8f1e 0xeec2ce46f78dee 0x26f6252875090fb)) (q (w 0x26fe0ce85410a45 0x13b24e0c3b709e1 0x12743a849c388ae 0x271e0dc81a8938b) (w 0x1e4632b87910df5 0x1d424e4c78b0cad 0x1e2434c49cb8962 0x1e2625187508d33)))) (q (q (q (w 0x195c3be877f0f15 0x1b7636e831c8efb 0x185a3c5c77b0c7d 0x1c5c37d49cd8b4a) (w 0xb8433e87928df7 0xd0421a49cf8cae 0x274e3bd863c93a3 0x22a2360c6d50d81)) (q (w 0x10da4eac0dd056a 0x186a4ebc435004e 0xbf416e49d9858a 0x27464eb89d093b7) (w 0x13ea4eec2c30c39 0x225c44249df88c2 0xa9401281a8912f 0x235c27749e18546))) (q (q (w 0x2796196842493c7 0x279e1cd839709f5 0x14523c3c7870cad 0x70415349e98a5a) (w 0x27b605c82a493d7 0x151429181bb0c39 0x27c60ce852293df 0x18f236cc6d90639)) (q (w 0xcfa4f9c59d12f6 0x27d629085230052 0x2276290889d0a51 0x1b1e363877f1391) (w 0x13ba3bfc53d0c2d 0x11844e849f78e1e 0x27ee0df854a93f3 0x1b6c18e49fd8c3a)))))))) (q (q (q (q (q (q (q (w 0x160e0fa85828db7 0x14ea4ffc87f0c09 0x280628a851b0362 0x280e1d5891709dd) (w 0x13c218ec99d0639 0x1c5c38349199232 0x1dae3b586048e0f 0x1c8a363c6c705b9)) (q (w 0x22342774723925e 0x195c3a98486925f 0x267619683a48ea7 0x592502c53d0b55) (w 0xc9c1d64a07810a 0x6e0de801a9413 0x221213dc0b104f5 0x1844a048858cbe))) (q (q (w 0x1236040848c80c3 0x22aa4a0c4d91369 0x22bc45948ab8cc6 0x22ce18a8910915f) (w 0x23da279c66109e5 0x13643c448f789b6 0x244626c89b88f13 0x220247ec24511f9)) (q (w 0x91447948818cc2 0xf9604083e491e7 0xa337c66f0005 0x19a400146718ce2) (w 0x2ae34280aa8007 0x5ea334c69102f5 0x1a540bd46858d26 0x5ee34b817a8d23)))) (q (q (q (w 0x195a18dc6d10635 0x1c5c34346578f26 0x1a0e36a86828d0f 0x1a3a344c6d50d11) (w 0x1b54055468f8daa 0x1a4e3bb86de8157 0xc6a345c7770d15 0x1de4342431b8eee)) (q (w 0x1a563b3875e8d0b 0x1b62001c7670005 0x1d0c34846978ece 0x19be386866e8d23) (w 0x1a72368c70d0db5 0x1b4c35a469d8da6 0x19c636986708d6b 0x2542369c1bf116d))) (q (q (w 0x198445746d5862e 0x1b6e32e87888db3 0x267236fc11f11f9 0x1c04372470d86d6) (w 0x5f42a685b28e2f 0x1d0e3358597040a 0xaa23afc12913b5 0xdac24547678042)) (q (w 0x1de638089c88eef 0x16c23aac36b0ea9 0xd2c33a47898736 0x14cc29a86748697) (w 0xa8c07a89c68f27 0x2e425d48af854a 0x1e1c2d048b7800e 0xb5e16b855c91fb))))) (q (q (q (q (w 0x254630488eb084d 0x19aa4cec8f1075d 0x246c245466b8b1e 0x16cc1028596936b) (w 0x237424449b98b56 0x12ac0948643138f 0x17ac3bf49db85fa 0x2836077800a9417)) (q (w 0x1e1c2ce4a0f81ea 0x284e05c83f89423 0x25ee2d0897b0c7d 0x14ac50ac1850a4d) (w 0x1c0a24a17864e 0x286e3bc84889433 0x287613180ef0549 0x276a50fc53d1351))) (q (q (w 0x264c2ac49db86d6 0x23f62b888fc9443 0x282a511c33b0879 0x25543734a2588d6) (w 0xcc41d64a278b7e 0xf8c1b34a2980e2 0x28b638b84849457 0x121a517c8f90e41)) (q (w 0x246c21348dd91ba 0x1c1c2434a31890e 0x3744a84a338eb2 0x1214383872692a3) (w 0x28d61b5832d0a2a 0xbf409488dd0c81 0x16fc2a9863c91bb 0xeba51bc8f9090a)))) (q (q (q (w 0x16ec2434a398dd2 0xe922ddc6410ebe 0x16c251dc59d1142 0x3742134a3d8b16) (w 0x2906010800a947f 0x18224a8c2b512a1 0x1b44396476d8eda 0x1604368873e8e5b)) (q (w 0x261c37c458183ee 0xcb427f84250ab2 0x47239fc3dd06d6 0x12ac46e4a438066) (w 0x15fc2be867491bb 0x29162b8859c8afb 0x10da523c53d13e9 0x162c2d64a4987a6))) (q (q (w 0xaac2eb861a9497 0x12ac09485ba949b 0x293e05f88b68b77 0x1212528c9550e05) (w 0x14ac2d549bb9376 0x29561e9843494a7 0xcd21f3c31d07cd 0x3ac21b43358026)) (q (w 0x132c266832494af 0x296e27e85c494b3 0x18f23a0c6730e81 0xc9c52a4a5d8ae2) (w 0x2e41fe4a55890a 0x148252fc43b086a 0x298e19b8a618a7e 0x10ea532c3370a41)))))) (q (q (q (q (q (w 0xd442d54a6781d6 0xcd41d24a6986aa 0xe141d243358756 0x3c3384a6b8712) (w 0x29b61d683a5007a 0x109421480a507d1 0x29be1c9837c87d3 0x223a538c28d04ad)) (q (w 0x1c2c25b4a738776 0xf41b844b78d2e 0x288a1b8c3ad074a 0xe342c1470b81f6) (w 0x160e296859d0b46 0x1562511c3270875 0x13b253ac38d070a 0x297253bc641119a))) (q (q (w 0xd542914a5d8bb2 0x294c28a4a798a52 0x29f619d843a94f7 0x297a53fc0bb0549) (w 0x297a540c32106a2 0x26e2541c321066e 0xa8a29fc31f0a7e 0x3dc53e4a8584c2)) (q (w 0xdc43708900950f 0x1b86466864286e3 0x233625882fd09de 0x148c2908029034d) (w 0xa9c13b82689513 0x3d40d28a8b8552 0xcdc232843a951b 0x2a4621f861a951f)))) (q (q (q (w 0x1ac5044a938556 0xc92504c1650876 0x116c1924a958a8e 0x150c5324a9788ca) (w 0x14841a989f494cb 0x11d423783249533 0x11d620c866688df 0x21b254dc53d0efe)) (q (w 0x199a436c413072a 0x16aa54ec3210a8e 0xaac4bc4a9f8b12 0x17c415f861892f3) (w 0xc841ad86669543 0x1e344aa85be9547 0x1482553c4ff154b 0x97c1544aa98a56))) (q (q (w 0x2ab615f861a9557 0x1872557c54513b9 0x161c2a485ad0382 0x2ace1d884fa9563) (w 0x1222515c3d91455 0x16ca55ac4ed11ae 0xf744f24ab78762 0x2a7e0858a9e93cb)) (q (w 0x12fa3c8c79113c9 0xec42d84ab9894e 0x2ab62f68aac9577 0x291255ec9ef1511) (w 0x14145324a458776 0x16ee17e85ba957f 0xea2560c5890649 0xc921d4c3210bde))))) (q (q (q (q (w 0x14f40d44ac3881e 0x9bc2f34ac58a92 0xc92563c5bf0b8a 0x112451f4ac98bde) (w 0x2b2e1e184ee947f 0x190230fc5d70c3d 0x21fc2764acd8bb2 0x2b3e1e9843c90ff)) (q (w 0x145a268c32109a1 0x1792568c5350316 0x149a2f2c6d10ec6 0x3cc21b46d18a56) (w 0xe4c2d54ad387ea 0x2b5e0e085b295ab 0x10a256ccad51371 0x150c30b4adb864e))) (q (q (w 0x2b7e22384f095bb 0x2272570c40b07f9 0x13c244ec52106be 0x14c40ca49ff93fe) (w 0x2b8e26a85a28a63 0x109a572c3c31156 0x11745334ae787ba 0x299e1ee842488bb)) (q (w 0x2542574c52d0b45 0x10aa4a8c5d907ba 0xb7a575c4851236 0xfec24d4aed91b2) (w 0x95c35a86dc95df 0x2bc62f8861a8d6b 0x2bce1b58a2d0e19 0x1cda57ac64b0c2d)))) (q (q (q (w 0x9444594af78dd6 0x2be629e85209167 0x233257dc60f0b55 0x1b842764afd8786) (w 0x10542fc46e18962 0xa9c077826895ff 0x12c453b4b018546 0x25ee329897a94ef)) (q (w 0x95a43cc52d10f1 0x16fc2e083db0516 0x19a438e86b10a02 0x1db212bc57d0ce6) (w 0x95a145c6530bb2 0xbfc17e85390a6e 0x182430288850602 0x17643208a5d0c7a))) (q (q (w 0x23e438789570ca6 0x95e38988750e22 0x194c29c82b90c19 0xbfe09484868573) (w 0x14de01280b90015 0xeb229cc20b0109 0x115c36d457d922a 0x297617e86428d63)) (q (w 0x13ba581c36b0911 0x130c1924b05877a 0x129448844c3898e 0x2c1e27e8aa8898f) (w 0x892584c23b0449 0x38c0b24b0b846a 0x128c2754b0d827a 0x299c1ee891c89d7))))))) (q (q (q (q (q (q (w 0x89c4bf8228923b 0x2c460f68222961f 0x2a7e2358a9f0931 0x16c2589c1990a45) (w 0x102c5094b158ace 0x2c5e1b5855e9427 0x235e27688d70909 0x2676196899d13c9)) (q (w 0x26d61ee89b513c9 0x246e245891b0849 0x6aa48bc9170755 0xda42ae4b19837e) (w 0x2c760cc82229637 0x1e1258fc2010b61 0xbf42ec86410cf6 0x614114467b8962))) (q (q (w 0x46c0e280368f0b 0x1b5444889a08237 0x1c9453d4b2185fa 0x1ccc351851694f7) (w 0x11d623a86169647 0x146c4bbc9770b7d 0x2c9e13e8266964b 0xa52594c56f0b41)) (q (w 0x175c15585bf12be 0x10ea4afc6170c3a 0x251a29bc4350a6e 0x2c8a595c17d046a) (w 0x74c43d4b23830a 0x3c4336487b8e62 0x2cb6570843a8cdb 0x18fa597c0b70015)))) (q (q (q (w 0xfcc4d54b318af2 0xdf61be849a9667 0x16b259ac1a1054d 0x6fc0d34b3783fe) (w 0xb720dfc5210a52 0x26042ae490f921e 0x6ec13482a49303 0x2ce654581a902fe)) (q (w 0x6260c8818912d1 0x170a0c8c2510b85 0x1ab41074b3b92de 0x2cfe128828e967b) (w 0x10ea5a0c3650abd 0xb2a5a1c35f06aa 0x2d1630d86c904fe 0x269a526ca4d0b85))) (q (q (w 0x2d1e21e84370046 0x2d2659c80211515 0x14a25a5c43f1445 0x181a5a6c0210046) (w 0x2e40b24b4f8bb2 0x2407e40b9827a 0x283c0b24b51800a 0xa8c07a8b2e96a7)) (q (w 0x259431f4b55854e 0x2d5e0c7884092cb 0x1db25acc53d0a45 0xf7a3b6c5d908ae) (w 0xbdc16d43df8762 0x2b0217bc3150496 0x16c4b44ac1929e 0x13fc2e0405980b2))))) (q (q (q (q (w 0x2d6e2a385aa80b7 0x168a5aec32d0759 0x1aa410b4b5f877e 0x243648687f08d53) (w 0x2052476c18f11d9 0x2d5c3fa4b618db6 0xeec48b84f096af 0x272c3ed49178cc6)) (q (w 0xeec27847db90c6 0x135a5b2c66316c7 0xeaa0adc4fb02b6 0x198c43e4b678776) (w 0x26664cc865690fb 0x194c25289e30911 0x19bc35049e38caa 0x1c5c1d546a183ae))) (q (q (w 0x78404082248e2f 0x88c0248a4096d3 0x10341fe4a41844a 0x22841d5448f891e) (w 0x2dae1df836b0e62 0x194c1b589c71341 0x259430349c78caa 0x7640c149658ca6)) (q (w 0x2dbe11a8a4096db 0x2dae32a865316d5 0x25962b8852d12c9 0x1f8a5b8c0830015) (w 0x19443ff83170446 0x251c40e4b7381d2 0x2dcc40f85d912ca 0x7ec41082f31032)))) (q (q (q (w 0x2dce0c182070402 0x165a5bac167061d 0x2dde2d685b3072e 0x70418682e50445) (w 0x9fc48682cd12b2 0xc341608b72861b 0xc3613f86370556 0x176440f862d16e9)) (q (w 0x81c4a3881d12ca 0xc340dd81830402 0x206431b82ab1042 0x2622186c27f05e6) (w 0x6ac11149598106 0x60c0fd820112b2 0xc3416282c9121a 0x18cc40a430d84fe))) (q (q (w 0x1e7440e8b6b12b3 0x8ac119823500d6 0x60c5b682230452 0x1fc418a87ff121a) (w 0xcac2f184be96e7 0x28a4303836906de 0x245443a8b67075a 0x14b443e87450e92)) (q (w 0xef432a86530ae2 0x178c5bb881c8bc7 0x1e74050816f102e 0x1ac041807f0016) (w 0xaac111822703c2 0x1ffc48685510c6e 0x7040be87f1062a 0xb261648821038e)))))) (q (q (q (q (q (w 0x178e071813b02c9 0x20623a4c36b1029 0xef44f142c98592 0xbbc1144b6786d6) (w 0x1fc418a87ff16eb 0x2c0738165121a 0xc543ff822903c2 0x2dc25bcc90d0fe2)) (q (w 0x24345bc8b7b8102 0x13fc251873496f3 0x18b4319881f102a 0x205c17883d30396) (w 0x5bc071813b0182 0x2dcc13b828116f2 0x1fc418a87ff0592 0xb2618688190caa))) (q (q (w 0x8d411181ff128d 0x1da4303852d103a 0x176427f85c112ae 0x194c1248263103e) (w 0xaf40c188190556 0xb2416288210582 0x1ffc18b87e30552 0x2dce16480e91556)) (q (w 0x2dc25bcc0e90551 0x8d4111822703b6 0x2df65bd816496e3 0x1e7440b84b11609) (w 0x59c0b6816f0f9e 0x13fc2e0875911a6 0x1ffc328881f0bb2 0x194c5be87e3062e)))) (q (q (q (w 0x28ca5bec0e90caa 0x20543e785c30956 0x19440a18137103e 0x274a519c11f0caa) (w 0x121c40e86ff0ae2 0x1f8c40a8b710946 0x1ffc545831707e2 0x204c52b83d31466)) (q (w 0x1954329843f088e 0x1dba4e9c11f01d2 0x2dc440e896502ce 0x207a4b2c3170fc6) (w 0x25943ff865100b6 0x274c304876912ae 0x25965be80e90ca6 0x5b43e78afd0f39))) (q (q (w 0x2dc440e857102ce 0x19443ff83170fc6 0x194c4b285d9103e 0x205a4b2c0e90caa) (w 0x9244b289d382de 0x60c4108b7316f2 0xb2415e82c50582 0x1462164c8190556)) (q (w 0x17fc39288131446 0x121c4888705088e 0x1f3c40b84ab0252 0x20540b3816f0232) (w 0x18b431583d30ffe 0x194c07482990baa 0x207c2eb81850caa 0x18b43ff49658bb2))))) (q (q (q (q (w 0x25943f883151467 0x141c40c85d9103e 0x20524b2c2c90aa2 0x1f3c3ce881716ce) (w 0x5b40b7811f0286 0x39c041816502ce 0x1fc40d583150ffe 0xb240dd8afd921a)) (q (w 0xcb41ee8b2496e7 0x26ec25189d2964b 0x269c52b4b798caa 0x2de41e9843d135e) (w 0x206427f8b251026 0x2d9a4d3c36b030a 0x1f3c3ce88170252 0x2c960b3816d02de))) (q (q (w 0x269c40f862d0ffe 0x25941648b7301d2 0x21fe43f8608934f 0xc5c5bcc19f0fc5) (w 0x50c0a087ff0016 0x2c360748b0d02ca 0x29dc5bec4471025 0x205c06082fd07e6)) (q (w 0x5bc08987ff0f9e 0x2dec09e82f102ce 0x2c3401081a9043e 0x3a414c89a7102a) (w 0x1954329896516e6 0x44e16481bb061a 0x44c41082c515f9 0x2a089c2c90376)))) (q (q (q (w 0xc5c3ff42c9827e 0x6840d287e3120e 0xc5448387fe861b 0xc3448687f10346) (w 0xeac1b58958861b 0xef4277870f122a 0x205c0b284b100d6 0x43c3ff87cf0f3a)) (q (w 0xc540b3816d02de 0xc3432a86530fe2 0xdac50149658226 0x269e32a8653077a) (w 0x1ffc2588633102a 0xc5c3e7879d102e 0x1ac0b3816d02de 0x3a40d081650fc6))) (q (q (w 0x2596089830d12ca 0x1f8a501c8ad0ffd 0x1ffc18b8a77961e 0x2d9c40a81430282) (w 0x1e740b28551023e 0x205c0b387cf02da 0x98c2854afd82de 0x1f8c5bd85290552)) (q (w 0x2c3618a83170fe2 0xeb440a8327117a 0x245457e806b134e 0x12c41de84ef0e1e) (w 0x43c3e7879d102e 0x194c0b3816d02de 0x259408985510caa 0x259653c833e8227))))))))) (q (q (q (q (q (q (q (q (w 0x1ffa57ec5d9103d 0x1f8c18b8b738c62 0x274a5bfc1131036 0x2df430449d38962) (w 0x1c4c48a88751412 0x205c1de84ef0e1e 0x1954329816f0232 0x1fc3ce89d30556)) (q (w 0x59c3e7411996fe 0x207a08cc11913a7 0x2e0e2ec8b818c52 0x466089881b0232) (w 0x2e1640c832d1025 0x2e1e3f8831516e5 0x206c08c8821058a 0x1fc208cc1650226))) (q (q (w 0x1ffc0c18315057a 0x78c0ee81c11713 0x2e225c5c229044e 0x19ea5c4c1e303ba) (w 0x208411a881d0786 0x1fc415e82c50306 0xc543e7879d102e 0x207c0b3816d02de)) (q (w 0x89431886290ffe 0x194c5c581bb1712 0x44c40d8b7f0caa 0x2e1a08cc11902c2) (w 0x44c40d811901d2 0x7040dd82228227 0x19ee31188228233 0xc9c2944b7f8226)))) (q (q (q (w 0x20644b28b0c970f 0x2e2e44a87049713 0x18943ff8b251029 0x206c08988230c4e) (w 0x189c3ff411396fe 0x2dfe3838776964b 0x2e3611481dd161d 0x2caa5c7c4a5134d)) (q (w 0x20c0b24b2b8b22 0x7040dd82209723 0x128c25287e09727 0x1f345b388028fc3) (w 0x5045cac8090f36 0x2e525cbc11f027e 0x2c08f813b027a 0x1c2c5a34b95972e))) (q (q (w 0x2e5e04182268e17 0xaa45ccc30d0975 0x2e6e07c800b0176 0x2e760bc846105a5) (w 0xd4c5cd81a10681 0xaa405e843d086e 0xd4e07c800b0176 0x2d1c5cdc1a10109)) (q (w 0x2e6607c8b98973f 0x188440d89db1045 0x13d41cf856f1362 0x1f3c32a865309f2) (w 0x194c26349b18816 0x205c4d886f0898f 0x10fc20583fd098e 0x26c640a87cf07a6))))) (q (q (q (q (w 0x60a0adc62102b5 0x8cc4108ba1857e 0x5e4263809f08ae 0xd441fe815b102e) (w 0x256c1a0831f0642 0x1f3c40a89b10876 0x47c08987b70ffe 0x11409a80510012)) (q (w 0x6ec1a980490282 0x2e640d089ab07a6 0xf3a0adc0f90532 0x115c3dd495b8646) (w 0x8a450149b1907a 0xd4c024804f02b6 0x185c323866682b7 0xd045408b4309f6))) (q (q (w 0xb4c0bc8b9d0876 0x22061df888086a7 0x16ca5cccb430a99 0x188c2854ba38216) (w 0x194c1de8918974b 0x188c40d49198caa 0x146c41184ff174f 0x207c40a88190946)) (q (w 0x2454351870f09de 0x194c1de8a090dce 0xc9c1f98ad30caa 0x2fc15481850876) (w 0x1e7440b80f9086e 0x10dc05f82a90342 0x22d4040800b00fe 0x1fc3ce4ba981f2)))) (q (q (q (w 0x2eb60ad88b51757 0x10f45d7c3271231 0x10fc0d082a9017e 0x22044a7881c9763) (w 0x11ec3db88191042 0xfbc08982ab0caa 0x11ee07c88b5168e 0x245c31a83650b19)) (q (w 0x1d34192881d00c2 0x185423281790306 0x87c10e847b057e 0x2cc28482a90376) (w 0xfcc1fa83ef017e 0x44c32a8bb1168e 0x22d403f80f900d6 0x2ea45d68817087e))) (q (q (w 0x56c45a80810016 0x148c2b581ec80c3 0x5f40e081c7163a 0x684154827705a6) (w 0x129c255858288f7 0xeb4243836b0656 0x245437f86790756 0x14b430687690ee2)) (q (w 0x2e645d1881d077e 0xaa409481bb043a 0xf4c1f980bf102a 0x208423d8b471032) (w 0x194c21f845908c2 0x1ac08982ab0caa 0x22d403f879d0102 0x163607c816b0f9e)))))) (q (q (q (q (q (w 0x14b438287250a31 0x2e8c24e881d090e 0x1dc6094865509f6 0x1dc441082bf06a5) (w 0x20641a08a811686 0x6140dd81a1043a 0x2fc19388150552 0x2b4c1e983f307de)) (q (w 0x1f3c2c684370876 0x2c3ff806102d6 0x22d4089807f0102 0x18650180f902b6) (w 0xb4c0cf82770551 0x280a0adc1131406 0x16360e081bb172e 0x1842c680f902b5))) (q (q (w 0x20c5c681828ee3 0x1dc415f8a03033e 0x18603080050b1a 0x1dc6040898d02c9) (w 0x1ffc440c3150fe1 0x201425287cc922f 0x10f421f8bae931b 0x24541d54b97886e)) (q (w 0x20c0dd81aa9733 0x3125d4c2250446 0xdac1d240c581b2 0x2eb61fa89aa81b3) (w 0xbc25d7c061122d 0x2e4c165827704fe 0x57c00581e11727 0x2ebc08980f701f2)))) (q (q (q (w 0xa45964bb196f6 0x18b41148bb3935e 0x2c17781650286 0x2dec5d88165027e) (w 0xc140c14bb1975e 0xfd41f9827f06a6 0x87c5cf82f107de 0x97c15481bb0342)) (q (w 0x10da1a9c009000e 0x2eac0b240d181a2 0x2ebc5d8813b01e2 0x2ed607b8b909757) (w 0x3c408982eb01a1 0x2ebc0f08bb50016 0x2ee608982ce976f 0x11845ddc6c90595))) (q (q (w 0x44c2fc8bb902f2 0x2ee65d78627010e 0xdac1df85711475 0x194c40a8823103a) (w 0xd043bf881b0caa 0x10ec2958b43064e 0x44c0bc84610c2e 0x269a51dc283010e)) (q (w 0x28e43824bbd8946 0x2efe24283271473 0x189c5dc8a3b059d 0x18cc0f18bab0226) (w 0x87c15480f1175e 0xfbc05f80f102ca 0x2ed40058bb707ea 0xaa251dcbaf03c2))))) (q (q (q (q (w 0xd8408d4bb7833e 0xd861de84f08237 0x28ee5d782ef1475 0x208a3c0c78102c9) (w 0x189c40b8815177a 0x2ed43c0881b00d6 0x2eac51d816b026e 0x2ebc31981e303c2)) (q (w 0x20445a8b9283c7 0x2e5c40b4781827e 0x2e7c5554a3b80d6 0x118451d4b93800e) (w 0x21c21b8b93059e 0x5940f187811756 0x2ec40788baf0276 0xd4c16547818226))) (q (q (w 0x2fc178827f0232 0x4ec07881650f02 0x2eac04381e31762 0xc920f1cbaf0226) (w 0x81c1cf80d107de 0x24404b831309a6 0x2141bf816902e2 0x6a40b282f114ca)) (q (w 0x189c00380090276 0x18b4318850b0c66 0x185a048c1bb05a6 0x103c205843b0a3e) (w 0x2e7421b435387fa 0x6a4005835300f2 0xb9c18281650042 0x6ec169862d0c66)))) (q (q (q (w 0xd4e5d9800a85cf 0x60c17382f1027e 0x6ec07c81130122 0x18cc0f1890d0532) (w 0xd4a048cbaf0c5a 0x9fc178813f0276 0x2ebc319862d0122 0x78c486829901f2)) (q (w 0x1e403e800a8123 0xaa41718bae85cf 0xb8e0f1890d01f2 0x2d1c5ce81c70a45) (w 0x71c1694353886e 0xd041e885230efe 0x102c206843b09f6 0xff41908323081e))) (q (q (w 0x1c2a1a9c00506a6 0xd4c0058023165a 0x5ac31886330a16 0xb9c15482770ca2) (w 0x44c07c80911556 0xd4e0f1890d175e 0xd4c385c2ed1169 0x243407c82a9175e)) (q (w 0x2eba1a9c09103c6 0x3e404882a90e16 0x5e2385c1e3121a 0x2c09f804302ba) (w 0x1044206843b0046 0xff417380f90816 0x71c30a82d28f03 0x2d1c318850b0a46))))))) (q (q (q (q (q (q (w 0x1c2c3198781086e 0x2aac13b82e306a6 0x2ebc04886510552 0x78c48680f90226) (w 0xb8e011800a8123 0x26bc15443538096 0x22d409f82e90016 0xba607c843d06a6)) (q (w 0x3440b28169173d 0x2409d825f1556 0x34607c82e9000e 0x5c404b84d3073d) (w 0x7f4042837f02d2 0x7fc1698a65064a 0x18c428581eb0302 0x22dc0b281bb0c4e))) (q (q (w 0x2aac1f983ef07ea 0x1c004813b04be 0x243404880d101f2 0x3460898baf03c6) (w 0x84174c2eb0551 0x3e40b2804b0016 0x2ebc0f1890d0122 0x2ebc04882ef01a2)) (q (w 0x34631683fc8123 0x78e07b802302c9 0x10f421d840b01a1 0x195451683ae81a3) (w 0x1f4c258883e86a7 0x17643d5437f8fc2 0x194c43f470b8f5e 0x1e0622b85d90caa)))) (q (q (q (w 0x113432a865312a1 0x21fe32a8a308fc3 0x2b9a45bc32d11ed 0x13fc3fb46f78dee) (w 0x195451c848892a3 0xc7c19084d6945b 0x28c61df881c89af 0x89a3a5c37f0e95)) (q (w 0x148a51ccb4d0346 0x28ee318862d0a16 0x2cb600f8025044d 0x2e4e2b686290a11) (w 0x186430d835f13f5 0x105419089fc972f 0xd2a4fecb970bf2 0x7cc0d982710712))) (q (q (w 0x167c31f863d0b3a 0xc844ad41f38cb6 0x89c02581ec8697 0x7040dd817d0232) (w 0x109447883a492b7 0x9b40518a70973b 0xc84085853e84db 0x29c608584fa8a7f)) (q (w 0x17c4327827f0c31 0x27243808b029757 0xf2e1e58324975f 0x14525d8c7230a29) (w 0x1c1a0497792ee 0x28425dcc3fd14be 0x153a508c65b0ae2 0x2ef630a81c706be))))) (q (q (q (q (w 0x148a5e0c1d30ab5 0x1d145af45458a8a 0x19e02380669787 0xc3e18781810621) (w 0x193a188c677102d 0x1e3a5e2ca590612 0x286a44ac4ff112a 0x14da50dc3170252)) (q (w 0xd6c2a74bc78052 0x3d40cf802a9793 0x11343de4bcb8106 0x11244244bcd888e) (w 0x1ee25e7cbcd0f8e 0x9a23dcc82708ae 0x173e13e85cf017e 0x206a5e8c2d51291))) (q (q (w 0x2f5627f8bd39276 0x1c844b785c10b86 0x287440f832d0a32 0x6140d0881917a2) (w 0x175c15282a70492 0x15c417e897a97a3 0x206c1158823077e 0x123411085e9103a)) (q (w 0xb5414f826916e2 0x3bc00581db0bae 0xd6c4fd422181ea 0x14624fdc4fb14e2) (w 0x2f664378bd7865a 0x27ec24e86410ef6 0x17ac41182fd17b7 0x5ac3e786530bd2)))) (q (q (q (w 0x20640c2852b0bae 0x106432385f897bb 0x16a41124bdf8c36 0x13ea5f0c35b0a96) (w 0x6845ee8be117be 0x60c0ed82210546 0x2c0b181710f3a 0x14ac5e880f501de)) (q (w 0x5ac3e7861b0c3a 0x2f6c40c42219026 0xa8c17e81850342 0x17c413e85f31046) (w 0x1f3c40986530442 0x14ac30d85d702d6 0x3bc4a442218c3a 0x8840cb82a70546))) (q (q (w 0xf92110c2d50c36 0x3bc07a800b16e2 0xb0c15f81831293 0x2f2c3b8800a97a3) (w 0x2dc42a5835506c6 0x2f4415481650176 0x1dc616182bf0306 0x207440a85470d4d)) (q (w 0xec41df836b09f6 0x1c9c37583ad075e 0x2f4629584ff0a2a 0x4a45c983651459) (w 0x208c40a82050956 0x774311862f0446 0x98c40f8bd11036 0x2dec0b182a9065a)))))) (q (q (q (q (q (w 0x195440c877100d6 0x1e740b587cf1026 0xb0c15f818302e2 0x19e45af47718442) (w 0x88c2e2822b0eae 0x77449d84fd103e 0x2c34294824904c6 0x2dec0b1833f0552)) (q (w 0xf9440e8b8d0106 0x14ac3b8853d0a86 0x1e74409865305aa 0xb0c15f818302e2) (w 0x237440a47718442 0x188c49d862f1046 0x148c2e3850b11bb 0x171e2eb86550ca6))) (q (q (w 0x237632a865311b9 0x195440a81290eed 0x230440e4a2d9036 0xbf431f856f0ae2) (w 0x1dec51686251046 0x16fc3ac89570e0e 0x206c40f85d70ca6 0x20742b8897a9183)) (q (w 0xdf24bdc22b046a 0x25ec113808102c2 0xbf427d83230762 0x189441184750cce) (w 0x23041e983dd102a 0x175c46e881b09fe 0x185c2e38819103e 0xf422e3c16b0f9e)))) (q (q (q (w 0x13ec460c3210646 0x1c3246ec4750cce 0x13fc32a83dd144e 0x204c2e3881692f7) (w 0x172c4a482a88b8f 0x5c43b886170b8e 0x88416182bf0306 0x12ac4e345cb902e)) (q (w 0x18a440a881b0252 0x207446e82fd0c56 0x1ac2be47719046 0x18fc112832d0ef6) (w 0x16b41d8856f03fe 0xbf43b882350b66 0x204c32a86531046 0x25ea2bec5d71032))) (q (q (w 0x13ec40d88150762 0x191c3118625103e 0x175c308857d0bd2 0x1c9a3b8c8191026) (w 0x4a41ee851716fe 0x206c40a881f09fe 0x195431186250c42 0x2f4057841c91bb)) (q (w 0x2f840b281db0016 0x13dc1d689fb00d6 0x1792057c6550762 0x9d402e848707ba) (w 0x12440aa8157102a 0x28c202ec49d023e 0x1ac10e83ad0b62 0x190c2b7805d02ca))))) (q (q (q (q (w 0x2bc27d849d0c82 0x1a3c375870711f2 0x146439487270e42 0x237441182fd065a) (w 0x194c3b886170a56 0x1f3c41088130caa 0x6140b8879d02d6 0xa740cf805d9032)) (q (w 0xafc0c185cb0342 0x208440b82210586 0x113422184490896 0x1edc440843f1026) (w 0x9d61908340815f 0x22d40a085d307fa 0x6840cf8b7b0016 0x10dc15282a7017e))) (q (q (w 0x2bc07c80610876 0x18644082d5087e 0x2be5e787b9105d 0x2742248c27d0545) (w 0x145a2e5c43506aa 0x12c11145e5945e 0x1ee61a0843a8ee3 0x18616a80611405)) (q (w 0x2084223845d1025 0xc7c1b183570c3a 0xa9c0cb819f0066 0x20821abc0e9087e) (w 0x106c52b861b16fa 0xd5c08e827b0822 0xa9421f816d02ce 0x44c48b881701d2)))) (q (q (q (w 0x5bc03082d51406 0xd0421c406180c2 0xd5e3b8822684f7 0x2ddc30c84151581) (w 0x241c45a44398c3a 0x1dc62a48b7688bb 0x122a417c0ef1295 0x19541b584ff1716)) (q (w 0x252e48381649293 0x123a4e3c42f1425 0x196c398448f817a 0x27ee32c8acc8e63) (w 0x2b9a4d0c65b1341 0x2dec4864a1389be 0x28be0ee8b0a945b 0x1c32518c0fb176d))) (q (q (w 0xd64540470d89c2 0x279627089e49503 0x2a3238ac6630e29 0x198c5224a8d800e) (w 0x1e462708790948b 0x1dc2560c65b1641 0x197c44b477182fa 0x1bbe32c86ee912f)) (q (w 0x27ca39ac4e10e69 0x13844da49f38cb6 0x246e26f891a936b 0x2e72566c4df15d5) (w 0x19844ff4ae789c6 0x2bae0108b9e93ff 0x2d9251ac4e31469 0x136c51f4b2189ba)))))))) (q (q (q (q (q (q (q (w 0x299e26f8a66947f 0x1c52068c63301a1 0x13843aa471589ba 0x233632e88cc8eab) (w 0x267248ec4df1239 0x138c579499d89c6 0x1db632c876c95e7 0x21ea39fc4e30e7d)) (q (w 0x197c2c1487b8cb6 0xef403983ac8b07 0x2a2a5b2c4db065a 0x17643b94b7f833e) (w 0x1b442d1477394ce 0x2e2e329822b043a 0xeb2263c3dd098d 0x2e7632a8071065e))) (q (q (w 0x246447b806b0d9d 0x13fc28b4b9f8ca6 0x28660028a18976f 0x2c66014851f1631) (w 0x1b8632a86530dc1 0x1e5a5e7c3bd0f5d 0xbf43704797877a 0x2f6e0ff81ec97a3)) (q (w 0x2f425eec3d30935 0xd5c5ed4bd180c2 0x18bc26b4bdb8446 0x207c39f881297bf) (w 0x18415286210122 0x189440a4be19102 0x3bc12d8be117c7 0x2f8640d88810016)))) (q (q (q (w 0x13c45a88dd1025 0x20640c28081044a 0xb5450188810342 0x15bc0b58be10f9e) (w 0x68440c85b30a56 0x67c2c881970306 0x22041d885b117b6 0x6a46ec2d51406)) (q (w 0x27c1b1801b82da 0x1fc11281ed008e 0x237440b83bd0f3a 0x16c42d98bdb0b22) (w 0x237616a8a030762 0x165c04f831f0035 0x8940ff81ed008e 0xa1a00dcbdb00fe))) (q (q (w 0x1534065860f061e 0x5bc0b5829d053e 0x59418f832313ce 0x7fc02785970306) (w 0x6840048081044a 0xa92187cbdb032e 0xc7c12d854d057e 0x8825f0c5970306)) (q (w 0x1264200853700ba 0x153419283410bfa 0x2c07781970342 0x220416a8a03033e) (w 0x13fc2f289fa80bb 0x28743e7881f05fa 0x2084169816b093a 0xd7c2a3816f14e2))))) (q (q (q (q (w 0x6042c9805d0642 0xc3c00580ef17c2 0x1e741de83b9102e 0x65c0cf88190036) (w 0x14ac5ed81850342 0xec444085b30b62 0x208c40d82d51406 0xef43ce401b91ba)) (q (w 0x7f40b4806680bb 0x15341b1809f063e 0xef43ce807f044a 0x19e1d881a1032e) (w 0x19c113807f00b9 0xec458a822280cf 0x7f600d82d51406 0x253c538816b17bd))) (q (q (w 0x6840cb854d0642 0x205c2d8858703fa 0x280c1d8888100ce 0x1b5a033c01b05aa) (w 0x79400541fd81de 0x2dec1138225033e 0xc3e51e81828443 0x240fe8b55032e)) (q (w 0x15342c58ba08a9b 0x2adc03385490b62 0xec4501801b0442 0x153200dc88105aa) (w 0x162c2d985491742 0x2f5c40c40678b62 0x21bc15481850342 0xc3c409876904b6)))) (q (q (q (w 0xaac04881c70c1a 0x3bc03086530a9a 0x19c41085b30a56 0x19e44082d51406) (w 0xc3e0358185044d 0x16b22a6cafd0c11 0x9dc0c181c70ace 0x88c5aa82a903ba)) (q (w 0x3bc00482d51406 0x14ac52545e59102 0x1c9415f85190306 0x10943b986f91042) (w 0x61403086550ca6 0x22040d08819032e 0x204c15582d51406 0x205440f832d0122))) (q (q (w 0x208c31786291276 0x206404888130c46 0xb5450188810342 0x2e4c1c7837a8daf) (w 0x60c2c581dd0c5e 0x6840cb86d703fa 0x2416a8a030bca 0x2672033c0671102)) (q (w 0x1b5e03585e586d6 0x145c39386eb0e19 0x205440c881b0a56 0x61440d84ff0b5a) (w 0x59246ec819044e 0x184451ec5d5017a 0x98c08982d30b5a 0x2372525c0ef143a)))))) (q (q (q (q (q (w 0x7fc525881f11fe 0x65c0f685070302 0x6c11382250342 0x2400382d51406) (w 0x2376033888101de 0x6142958bdb0b59 0x206c27f851b0a2a 0xeb437386a300ce)) (q (w 0x2374196801b00d6 0x292e32a82d51406 0x18445d184eb102d 0xb4c41188150bd6) (w 0x256c14186210c56 0x287413185d50226 0x10941e98a4b103e 0x1b9c48a88e70e1e))) (q (q (w 0x2064283832d075a 0x220403086550ca6 0x237403580670036 0x29e2275c2d51406) (w 0xaa419f82630a16 0x237427581a1161a 0x1c16a8a03083e 0x19e033888101de)) (q (w 0xa945aa80bf1359 0x3bc03388130122 0x280c44080070012 0x18945bb406785aa) (w 0x1c3428c88150a56 0x10a437c86e90e4a 0x1954196816501a6 0x88440d801b00c2)))) (q (q (q (w 0x76c0d08819030a 0x2c02788b51026 0x22041128227033e 0xb54501806716f6) (w 0x19e2958b768037 0xa9400580bf1355 0xf4c4d544eb8122 0x9a400381a891bb)) (q (w 0x292e2e8850a935b 0xa9a55bc32d10a9 0x65c4a34afd82c6 0x7c1534b0d8342) (w 0x2e5e0d08b969743 0x2bf65cb8afd044d 0x2c2f681db0305 0x8940cb819f172e))) (q (q (w 0x2f7e50e8b7b044e 0x2f443e7813302c9 0x15f43e74bd18ae2 0x2f4440b816b02e2) (w 0x2c41182d51406 0x8940ee81db1036 0xafc0c18091103a 0x184c30885e90586)) (q (w 0x2f7c14e819f0342 0x220400d82d51406 0x2f860b587ce97a3 0x1c3c45588170afa) (w 0xcb41df83ad122a 0x2f44035807f0f3a 0x18432a81a11032 0x60c0488813103a))))) (q (q (q (q (w 0x18442f482c3057e 0xb545018bdf0c26 0xaa22bec8810036 0x184e5bd80ef04c6) (w 0x13f42ea4bd1844e 0x1a8c212851b07a6 0xefc1d686e711ce 0x1ac03f879d065a)) (q (w 0xb5450180610caa 0x141c51e800a97cb 0x2f9411281dd03b6 0x60c14c829d0afa) (w 0x24415f82c31026 0x61400d881d17be 0x2f440d08819033e 0x15f644082d51406))) (q (q (w 0x98c0c181db0015 0x2f5428d4a3d84ba 0x1b9c47386a3084a 0x2064409832d075a) (w 0xa940c281a10122 0x1ac03086550552 0xefc4408b7b01de 0xb54501807f0f3a)) (q (w 0x208c2b8855a97a3 0x205437286251326 0xcb427f86d7075a 0xefc03580610caa) (w 0xb54501807f0f3a 0x206c2858b8917ab 0x60c11181dd0396 0x24416182991026)))) (q (q (q (w 0x3bc12d808315fa 0x15f440f8bd11102 0x280c5bd801b103a 0x25ec40d4afd85aa) (w 0x18943118813102a 0xa6440c89fd15d6 0xefc07780810342 0x220412d807f0f3a)) (q (w 0x207440f8bd1017e 0x27f616a8a0316f6 0x142c2918bd51031 0x204c0c181dd1036) (w 0x72c04882c30c22 0x220412d82231602 0x20742be881f17a2 0xb545018b7b0036))) (q (q (w 0x2bf42eb89fd15fa 0x60a4fec57d0036 0x206c15f8aeb83ba 0x2ec1ee8949054a) (w 0x13c471800b102a 0x65c0c28165023e 0x68440c832d033e 0x2bf616a8a031102)) (q (w 0x88437c89b31035 0x2bf406980ef0852 0x207c0308655065a 0x20640c282250afa) (w 0x22044fe82270342 0x13aa110c2d51406 0x204c07c88b5009e 0x67c0d082250442))))))) (q (q (q (q (q (w 0x280c44089fd044e 0x2e5c153422185aa 0x2d542c6815a8afb 0x4f4005819f01ea) (w 0xb5450188810282 0x26ce027800a8b1b 0x2ec0cf89fd9482 0x290604882a5054e)) (q (w 0x89c112819f1365 0x1da24d9c0bb16f6 0x2064296860d17b2 0xa940c2830d0556) (w 0x208403086530552 0x207452088131366 0xb5450182210036 0xd9448d49b39102))) (q (q (w 0x2bf649589e49483 0x26cc07a80ef13f9 0x26ce16a8a031102 0xcb4496c6551259) (w 0x6140d088190a5a 0x3bc4098b7b044e 0x220403080d301f2 0x207441082d51406)) (q (w 0x5944fec2210036 0x44c23d4bd19366 0x2f440408881054e 0xb54501822113fa) (w 0x40c02c808c88f7 0x183415c80db04e6 0x21d43e787b70c0a 0x1b9c0b5816f0d06)))) (q (q (q (w 0xeb447988170dda 0x14b4409832d173e 0x1954329881909d6 0x1661df888100c2) (w 0x1e7402c81a108f5 0x1fc04180810142 0x27f45e8806b16f6 0x207450188211366)) (q (w 0x88400d888105aa 0x1662b5850a8037 0x40e2918a790a9d 0x88629583271261) (w 0x60a15cc653116d 0x14b443441fd83fa 0x12943d0447b90aa 0xff447188b48a9f))) (q (q (w 0x10ec275840b0102 0x6840cf80f91356 0xb4038808e916f 0x26ce29e8618805b) (w 0x2a4fec25b0541 0x2ad253ccb55033e 0x3d40ad4ab5894a 0x29e20adc88105aa)) (q (w 0xefc3ce4b9f83fa 0x2f560b8881697a3 0x246a5ecc3bb17a2 0x9f41524bdf87ba) (w 0xbf44fd4be58c32 0x2144296886497cf 0x184329887890cb 0x21e65ec801b0456))))) (q (q (q (q (w 0x8ac030865310ed 0x2e3243bcbd90036 0x220416a800b033e 0x2f4a5f4c8ad16f6) (w 0xbf425582ff1342 0x4d40a087cf102a 0x1d1c47c87450dfe 0x2f4e14e82288e8f)) (q (w 0x2fae456888102ca 0x208c31089e5103d 0x2fac0a08747102a 0x18432a874511d2) (w 0x2dec499881917d2 0xafc0c188ad03f2 0x204c00d81c11102 0xcb44a447478122))) (q (q (w 0x188c40a881b07ba 0x2fa45f5811f0282 0x24440989331032 0x2dec0fc8229030a) (w 0x60c310881f115a 0x6c0e08881057e 0x2e4c02881649293 0x252441187311036)) (q (w 0x2fa41028bd90456 0x22b40fc8b7b1266 0x70444082bf0306 0x2dec5e987470036) (w 0xafc0c181f9115a 0x1d1e00d81c11102 0x1d144a4c7311045 0xeb440a89150c4a)))) (q (q (w 0x18432a832d0dae 0x1ac5ec801b0456 0x204c2858b891036 0x259429446d7903e) (w 0x255c49d85c492cb 0x204c5ec8b8b0e8a 0x98c36b881f0492 0x259427e80ef0552)) (w 0x60c16a8009171a 0x6c45681c1057e 0x2443a380071102 0x1713)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(13,11811676219),(14,109412682498185),(22,10035389090458142646279),(44,16242204843),(45,13651113095330943262770),(46,9664471121),(48,5973205051),(51,9298244509314483322985),(72,14429921343),(85,130869245464505973024653331),(87,1117015867252736089),(92,120410684416142),(98,46524764892700989860755427303318700039),(104,968382784086392978),(108,12322906978081263190086),(129,9150666051479267508390),(132,17833685210871661313736710),(133,132506252378321),(137,12416393279),(140,101716571013289),(141,119309427933321),(173,9150418318859038089275),(189,222104838832168),(196,31131758528153741401669642),(200,13651113095329265180727),(223,8523413684433464967302),(241,118210855911559),(249,63145794036037720617211347521329856569),(254,828762948294213779),(272,1040432130981437511),(289,131953275027600),(290,95),(299,7160000111673110308158931550593053),(310,1378133375638200343),(314,126458133012614),(317,69521204589670402100478086),(325,309521584070553927758970847288),(348,31133418919791602235334678),(356,102814740267142),(359,136351858475160),(360,833265998702715032),(363,109411771653769707727052827),(369,109411206029450),(371,9799082127),(372,842273747109200022),(379,11585118260682304167978),(383,104575551798932480008347677),(390,127004801458239),(391,96768767614991),(392,16913268865),(397,1751934893556154414),(398,186372858675272),(410,827042477460491792596444201032),(412,128658296430691),(421,123159598211216),(425,27808651527893742229381134),(427,96768768655499),(432,12987084341976450662417),(435,3357685765020355543046),(440,6774587279321063975440068133847110),(441,136904768684149),(443,136903694131305),(446,70730278001252019729547402),(447,1135026963334570077),(464,93469629595694),(468,9335174029561080512725),(485,1085484072456257681),(490,27506272503542194532073478),(495,132502963167313),(498,75264487681039784630943883),(499,34457559077345613054541842),(500,6937420966373282454330931436748870),(523,69519986937908557633470598),(534,131949784834155),(540,623997044324500793410673049772),(558,968376736503939206),(563,3481903),(567,136903761952921),(570,9298280542513307295960),(573,9298276032309361516649),(582,129204361674891),(583,133055739748507),(584,1103483076057931942),(585,102261762416683),(586,747680009636225049),(588,136904298930380),(603,37480131907821365445066780),(604,1914089222441615402),(605,8486326530506415587462),(607,3099395317538511470598),(609,123709890822301),(611,284755528844466903999616098330),(616,8265136760399987286172),(617,1135030266232520860),(618,3023201),(619,1135028616763613340),(629,69521167552034077095804991),(633,36574286124867379909812249),(664,727942899128487870845396770822),(667,972895730300936330),(668,648596970684858415),(671,9298244509318174744777),(674,1121523315976249510),(678,113647955844436297746415672),(679,8043428987816261165072),(702,75264635363083714307678358),(704,33853944816845430664527933),(705,61147003124512628533347499552801423432),(710,1117013114513514555),(733,517286693199637728055689100903967705489437),(739,338961451306181086142823760822593972068411),(741,1049465171511795922),(743,134704335896755),(753,102814606057614),(754,34760565381073157921366030),(765,1135043461982617785),(777,1094475326510383247),(783,1121523865061097589),(808,1094477526070509718),(811,237503102304318),(818,213856219643910),(819,9298280542513307254996),(820,213308745809960),(821,76473708761179823231574216),(822,120410952851598),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,3099395317540793450536),(827,16912490593),(828,3481969),(829,1925244),(830,3547451),(831,119311374540934),(833,3547409),(834,216057524879400),(835,3514649),(836,3547417),(837,3186971),(839,3547421),(840,220455571390504),(841,3187015),(842,3252597),(843,218258695880776),(844,15237433991633413128214),(846,3350823),(848,17531121683048928624328710),(849,3449191),(851,123709890977992),(852,38689094494803009225408526),(853,2744623),(854,3547439),(856,4612231007314721095705),(858,207996898847108949220239237138),(859,3383607),(861,3088719),(864,3547447),(865,172077059768360),(866,113643749955257344492765209),(867,38689094494810157191938074),(868,136905573990569),(871,10335928343),(872,127006881923177),(873,136355079839911),(874,94905289007684416478355482),(875,40213893486229472416543442532299169851),(876,12987489730266156245072),(877,563003285842886718),(878,224306009833544),(879,1558361479949893724),(880,37782916796574629567627293),(881,38690090862203211029659704),(884,3481935),(885,3514703),(887,37783396492988639521259576),(888,123709622509772),(889,9187573042176412975271),(891,2596433184796368979650289248952342),(893,3514711),(895,3383643),(896,3416411),(899,3514715),(901,9298248963432396005392),(902,12322906983029065572432),(906,193521630584924),(907,1562800753113382926),(911,309521583996834513706021339174),(913,2941263),(914,3481959),(918,198467486580808),(919,3383659),(920,13577366650333239574576),(922,3948044635120968810538),(927,34760602292582301121052759),(928,200664362090536),(929,623996742093032377856596476104),(931,9187311794910352891963),(932,14630608971),(933,1135030266030686301),(934,8892375597952793968813),(936,4722803383716721393726),(937,38689094629935189986885658),(938,4722848418613416312894),(943,94905288935628472513347613),(947,824256598411174023),(949,15348267596606889328728),(950,309521584070576447955929595929),(951,85770296074299),(952,9298280541963685331113),(953,2596457950851484363689409118781496),(955,12765628835850292445210),(956,190773858123838),(958,209465555796030),(959,1121530463808970968),(960,309521584070576447956130922521),(962,96218677100583),(963,202868486029374),(964,1085489020191482032),(965,15200693646216236204092),(966,230906032537662),(967,233105055793214),(968,38689869442725882091987006),(969,36573880323514957748928556),(971,702640713217220636),(988,8486475169636828758150),(993,9150666047626010296409),(1002,113643749973274493660627000),(1005,5111761478491907765276557250854974),(1008,309521584070549423609587621913),(1047,102816686727315),(1074,9150675058121249792105),(1077,95667176218673),(1078,14832836817),(1079,3383655),(1080,4612122917624525439038),(1081,9150621011629736509529),(1082,3449209),(1083,4464621029774437343288),(1084,4464634545523806167099),(1085,2535581007247054731934273276076046),(1086,1657386792527921249),(1087,227808473537925018619830550550),(1088,12214329403),(1089,316949224343182218854134317112),(1090,13872496542763753201752),(1091,227057741840446),(1092,132505110683697),(1093,127007620407462),(1094,194072393007166),(1095,4722803383716452892734),(1096,3121467),(1097,8855473062466563088465),(1098,316947410622438425180156444710),(1099,36574286196931022201487422),(1100,3088695),(1101,100617260548153),(1102,9150666051479267909830),(1103,1116994424494465176),(1104,3023183),(1105,1058448728514674830),(1106,91277699689437103546294314),(1107,235304079048766),(1108,38689094494807957900247062),(1109,12987016787982040104977),(1110,11677458491),(1111,8486331036855090684078),(1112,91277847263391892245962766),(1113,34758831188952051053969430),(1114,118209782169742),(1115,599227966082663247508583628863),(1116,132506722082992),(1117,118211527385238),(1118,1794106),(1119,126457864577158),(1120,131955691233424),(1121,1121520016703504534),(1122,1139543212648366288),(1123,1121528814205984944),(1124,1044962122311065775),(1125,8338468814851498491950),(1126,37782916796577929243353117),(1127,96217066496134),(1128,1135037413930541228),(1129,3514721),(1130,3449143),(1131,316941969976585272188461531210),(1132,2842939),(1133,3416379),(1134,1035946121862627411),(1135,7505387856700126030729720984199195),(1136,139103322218696),(1137,14698111110),(1138,12654745688531666354198),(1139,3449175),(1140,3383639),(1141,3088727),(1142,316943783365179566349508534286),(1143,15975159617400802164750),(1144,2810191),(1145,7895602824300059607054),(1146,1040432131183337622),(1147,38689205292383034577305622),(1148,3416445),(1149,842269349062525062),(1150,316950433158366405036788400176),(1151,120406590734470),(1152,213310893555784),(1153,986407080079573139),(1154,102814740201606),(1155,12550627462),(1156,96217603424395),(1157,102816082477195),(1158,12215238719),(1159,153522700935649406041897353242),(1160,38689205310399632647012378),(1161,12987084341976316436560),(1162,3383631),(1163,12483739711),(1164,3579064705553996587022),(1165,27506309415048039130251290),(1166,34760011924706101771681818),(1167,16644055165),(1168,76473745672688418151997656),(1169,9335174030110500782264),(1170,1139547611231748312),(1171,16644055153),(1172,16644833409),(1173,1544791853705510950),(1174,257522661258232982507863982102),(1175,4722803383716721328190),(1176,1044962120432017583),(1177,1040432130981970062),(1178,8929260079443331440723),(1179,133055537406035),(1180,12550070355),(1181,15771295827),(1182,13208413754460270542886),(1183,8634085096041432768608),(1184,12765709902292852490266),(1185,1085495067505434797),(1186,972895731307430035),(1187,9150670557827942449320),(1188,13577938607485915627568),(1189,102814404690054),(1190,842274297670213779),(1191,132505715417264),(1192,8486321992267675230262),(1193,13356005721448725102666),(1194,3449203),(1195,3383667),(1196,1531994),(1197,1053944579802652841),(1198,833263249520951440),(1199,41376927422658410936198717563786805270),(1200,15200693644016407478328),(1201,14429642890),(1202,1040455773099180166),(1203,1121528813870252208),(1204,1918659564040838266886),(1205,113643749955256794804297784),(1206,13208332681418425950255),(1207,3416435),(1208,132506990542897),(1209,91277847263391892178780174),(1210,1612380482732572742),(1211,35063091988392191936053318),(1212,824250001340702771),(1213,287236849679589296934451019839),(1214,13651153631026661179442),(1215,1053944579265749130),(1216,1364650067902414890),(1217,911162559004888579686309167121),(1218,1117027414004408500),(1219,3481963),(1220,103915594293390),(1221,96218677321870),(1222,8264979100320718872634),(1223,94904919870141509616984090),(1224,13355929156954310008879),(1225,3416427),(1226,2974007),(1227,35063092006408789468790858),(1228,38689094494810157191938090),(1229,1085497268072218825),(1230,34760417753075723381850126),(1231,1612416766616289350),(1232,14020088508102268911676),(1233,136905573990505),(1234,136343267500057),(1235,32342344757422827801550862),(1236,9298244509318241820880),(1237,1035946125889290374),(1238,599232499111751435999570624679),(1239,118211594215559),(1240,9150566928848098377817),(1241,1121530463808970936),(1242,34760417753075723381850138),(1243,69519950030907412308934790),(1244,9298244509318241714380),(1245,287236849347507371761057022026),(1246,38689205319406831901589533),(1247,1085494518957400233),(1248,12987084341976450662473),(1249,106390195037559124554121241),(1250,8154037394664548139070),(1251,119861331779735),(1252,228707009282110),(1253,38690238350587407786033181),(1254,9187577559523492823249),(1255,38689094494809606832078874),(1256,1035946675981140168),(1257,1253404),(1258,316949223531480426020239458329),(1259,118761685926023),(1260,1121530462130856089),(1261,316950432973898964300431056925),(1262,1121523865061089449),(1263,1121520017039089872),(1264,8486331036855090659496),(1265,29319808793404828972982298),(1266,12618090917005437370455),(1267,130307229155533),(1268,13208413754460270772294),(1269,824256049930616982),(1270,950360688727310483),(1271,1121523315976634537),(1272,1044962122311065769),(1273,37783212016548400826384464),(1274,1044962122311319752),(1275,15200693630821596889168),(1276,9187514500331140169928),(1277,14020088512500852293692),(1278,6789226077373867409555),(1279,36574286156395327020269648),(1280,891425031574052344718489616454),(1281,12483674175),(1282,1121528814205984976),(1283,6420160574466575908998),(1284,100953275899619970961358928),(1285,9187573055923462799573),(1286,100615448510598),(1287,12282159242),(1288,37783101309060161110409278),(1289,12618090910408166268950),(1290,127558852591655),(1291,127000640020519),(1292,981886983818403975),(1293,316941063208429071974319644701),(1294,133603012305043),(1295,76171514199766513923891408),(1296,1878060425422848074),(1297,118761685434439),(1298,9187573055923462873301),(1299,1508769654561849426),(1300,12322888963682014994439),(1301,4243161010154053894150),(1302,100065357193279),(1303,1085496714558021774),(1304,968374537145409671),(1305,1990714),(1306,264950604278852041718247383122),(1307,4650209049288385189583074884517069763633700946),(1308,1040455770549117063),(1309,127558852501670),(1310,73448995856160252103032966),(1311,12618009843415447429145),(1312,61356343049228447222644762),(1313,4381495706021261461097490666356870),(1314,13577366650333239771233),(1315,9187564043226314358984),(1316,118761685434451),(1317,15705333939),(1318,111834825765742652951044146),(1319,1035943925054292115),(1320,3039579),(1321,132506990542953),(1322,856719797112265680849350508615),(1323,118761685926041),(1324,139103053611165),(1325,1666456664415027250),(1326,114852675792881974466011165),(1327,8929206035155875692742),(1328,1085494518957547718),(1329,1085494518957662409),(1330,1121523315976626377),(1331,12618090910408166268998),(1332,132506990485703),(1333,1504253958830006342),(1334,123624987904019421229932562),(1335,130307833028746),(1336,1085491220020134100),(1337,4722875442960160981054),(1338,1630361895557636173),(1339,8633913987295756763182),(1340,828762948495360138),(1341,128457260727661745998151750),(1342,1040450275608019079),(1343,828762947153215635),(1344,1089990971021205705),(1345,8929264583050610270409),(1346,1094477526137757862),(1347,127008090284167),(1348,8560329705972183711912),(1349,8929061901822569136274),(1350,1089998115900416135),(1351,1121523315238314134),(1352,136905573728345),(1353,136905572950073),(1354,1121528814004502732),(1355,136903762043084),(1356,1044962122311344342),(1357,76171514204273961841959128),(1358,9298280542513911234761),(1359,9187564045425740357849),(1360,1139547610493149365),(1361,9298280542512233455817),(1362,38689906390261073732845630),(1363,316947713149059253364725530686),(1364,127008761233513),(1365,842273746773524627),(1366,1121529912375042229),(1367,1121523315305275561),(1368,9335174030111171870889),(1369,123709823844433),(1370,316941969976580766938626760730),(1371,1135033558256771143),(1372,230284353173706338266110836742),(1373,132506990280785),(1374,75264192600716640590938286),(1375,9187573052624927908041),(1376,309519165923766777377276010522),(1377,134704336044232),(1378,9187564044322335940742),(1379,921139219441970303187357958226),(1380,1139547611365736648),(1381,106390195001530327535157265),(1382,27808651550416138681237526),(1383,118210788769875),(1384,13208413748962376736809),(1385,1094493471136735379),(1386,1085495067505434827),(1387,1085495067505270953),(1388,9298244509318241714379),(1389,12618469214426132832278),(1390,1121530463137759433),(1391,106390195037559124554080336),(1392,1089990971155439762),(1393,13023977838920633810992),(1394,316946806048821131826755403793),(1395,3247018815225808371782),(1396,111225898316026437949849648),(1397,1058444880224018600),(1398,12802319643320634392602),(1399,599229478014840648822615654546),(1400,1139547609419415733),(1401,32342566118351713927315536),(1402,9335174027911947329752),(1403,2974031),(1404,1121528813870399686),(1405,9187582063123053093072),(1406,284757644907386598719949946918),(1407,1135041812513890484),(1408,8929061902373466046630),(1409,12765628835850359627802),(1410,12987084341976450695185),(1411,127006881423459),(1412,1085463728873414798),(1413,1085463729074946190),(1414,74962293209700666021634215),(1415,8633913992245169733770),(1416,70729023428980979902234762),(1417,1044962122311000233),(1418,1085496716772638891),(1419,1630361895557619754),(1420,128106460790951),(1421,1630362445917298730),(1422,1040428282691272873),(1423,1085497266528559277),(1424,193521630584920),(1425,1634898480936575074),(1426,2072634),(1427,1103514961828012178),(1428,13577871061738244931632),(1429,9335169526511208620205),(1430,96768768532615),(1431,98416425255046),(1432,114852675792886373519163437),(1433,8486488680432355401862),(1434,1040432681274695830),(1435,1085495065357689003),(1436,599232499111764944048062873734),(1437,1878064824006098994),(1438,15975159617400802197542),(1439,93695994050526330485137446),(1440,1630414672719790122),(1441,128107534688406),(1442,9187577545776375971992),(1443,1035946125889290383),(1444,599232499111764944048062873743),(1445,118207567044679),(1446,127008760782983),(1447,113643749973274493660758072),(1448,963870386017198219),(1449,100615649869962),(1450,101167352037514),(1451,8486511180284925698087),(1452,1121528813870399654),(1453,1121528814205796553),(1454,12322888963682485272590),(1455,13577380161131920097297),(1456,981853444753784894),(1457,12987084350772745060440),(1458,12322888965331752443921),(1459,32342344752903832729763857),(1460,102816149790859),(1461,309519165923762275976738906126),(1462,842272098110234792),(1463,8892118868581959295122),(1464,1085463729074913426),(1465,1925178),(1466,842269348727054478),(1467,9298244509318241452204),(1468,100616522227758),(1469,11745247375),(1470,117655865139289),(1471,73146875099735434166681735),(1472,1925234),(1473,129201005863029),(1474,15436791879),(1475,127008760971335),(1476,616563962335946032121698050107),(1478,6862977020473640075402),(1479,32342344752903832729690126),(1480,96217603424391),(1481,1062978720112394410),(1482,579403092211662194060695167034),(1483,75264635363083714307678375),(1484,1860038328519835662),(1485,69822218343256124740944006),(1486,12322816898390254821383),(1487,6789226074075735326858),(1488,828762947891355783),(1489,1085495068646342832),(1490,16980525283),(1491,2072682),(1492,8486335539904828006570),(1493,9335174027362191507637),(1494,8966153565944704819334),(1495,38689574254288856049762330),(1496,1508763056686776390),(1497,73148055835466941607329927),(1498,118209245298823),(1499,13208386729564038815782),(1500,599232500292505206097327055048),(1501,75264635254997872939532440),(1502,131957033476281),(1503,60147527928094857838018574),(1504,13355929156955920621615),(1505,15200693639618360639505),(1506,9335151509361906786461),(1507,972895728220323975),(1508,1117024664621293736),(1509,891813343278465159),(1510,1008889887535603799),(1511,1134986279256858705),(1512,9664602193),(1514,1187936),(1515,1612345848116207654),(1516,925777),(1517,8744810635517526139046),(1518,990912328102002771),(1519,34759975017706604842237978),(1520,1843228),(1521,2072666),(1522,9187523484988258820246),(1523,114852565094406981989916701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526919,get4 s2526919 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526919 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147433f89190b8d 0x1844b28b89064e 0x1c119879d0122 0x3bc154826300d6) (w 0x60c16a8009171a 0x22b400d81c1057e 0x2b9a28ec8810e8e 0x2e4c19683651276)) (q (w 0x18436b851d1032 0x7e4048881317b2 0xaa41318007040a 0xb540048b8d01de) (w 0x1d1c0e082bf0306 0x147645688810036 0x207c3a286211291 0xdac3868bdf122a))) (q (q (w 0x2f6400d822b00c2 0x24ec52045c7865a 0xcb42e3881b1726 0x47c09e881500c2) (w 0x8740d0881902ca 0x8143a380ef0a3a 0x204c15f818303f2 0x220404881c11042)) (q (w 0x29fa28ec8ad0036 0x17a42be45c781de 0x10a439880d31046 0xf744738745103e) (w 0x1c3457386e7122a 0x22040308655065a 0x1664456801b0456 0x2e5a2bec36b17b2)))) (q (q (q (w 0xa9c0cf89ab0b9e 0x220416a80f9054a 0x2d522e7c599115a 0x2ca22f4c21903ca) (w 0xd9437c856d0cf2 0x24ec2848ae7084a 0x15f440d85e90c52 0x14342e78813065a)) (q (w 0x220403086550ca6 0x2f64456801b0456 0x2b6c498457d902a 0x28f439981c311ce) (w 0x259427e850b0abe 0x6c030865506d6 0x204c45688810342 0x123449981cb1036))) (q (q (w 0x34c07a80f90102 0x68459a82a316aa 0x220440a857d1032 0x5fc580457d915a) (w 0x205c0b8862b048e 0x292c4b288190572 0x1445a80d31026 0x25fc02782a70546)) (q (w 0xb5410d821903f2 0x16642be8bd900c2 0x173e440801b115a 0x16841d285530a35) (w 0x1be433c86e90e4a 0x5940c280d30852 0x194c04081410452 0x6c11580610caa))))) (q (q (q (q (w 0x16861968bd9115a 0x87447180ef02c9 0x29e22f4cb550016 0x20622f4c5e9000e) (w 0x204c2e789330b42 0x17a40408141116a 0x22b4440801b0afa 0x20842be862f1036)) (q (w 0x284c413451d8a3a 0x141a2bec8471066 0x1dda2d0c5d50c52 0x2e4c21e881b07a6) (w 0x91c19682051026 0x13c4028881702e2 0x16342e3881514f2 0x24f41938165023e))) (q (q (w 0x1d3c37f886f11a6 0x86429685a30e8a 0x20640c2821d032e 0x19543298b35054e) (w 0x6c115888100c2 0x17f45ec8599115a 0x68440c40518a3a 0x21dc13b852d0552)) (q (w 0xaac08981c105a6 0x22b400d888100a2 0x23da028c51d0bfa 0x5c44988817064e) (w 0x14ac29682471032 0x70416988770302 0x6c03086530556 0x17f40698bd90b32)))) (q (q (q (w 0x204c45680e90a3a 0x1636440805101f2 0x171e51e850b0205 0x70c13485d10a45) (w 0x6c16a85c702fe 0x8a42c682a30b32 0x12345bd851d0bfa 0x14407780f50016)) (q (w 0x1d122c6c8ad1102 0x14b42d1832d0d32 0x1954329858d1032 0x2f6400d822b00c2) (w 0x3e4409851d01a6 0x207a2c6c88100a2 0xf4c2dc84fd0baa 0x23a443784270a2e))) (q (q (w 0x14b42eb85a30e8a 0x68414f881910f2 0x194c409858d030a 0x6c11580610caa) (w 0x34c28e8bd9115a 0x146440805101f2 0x283228ec32d10a1 0x9dc15f82a902b6)) (q (w 0x8d40c1888116aa 0x22b4028881d0472 0xcfc498415b8036 0x16360d085a91116) (w 0x261c2ad856f1335 0xc9c19f84290df2 0x14440e80610caa 0x16e644088b51026)))))) (q (q (q (q (q (w 0x1da440a872f162d 0x24c4295860d0c56 0x206c03086530b72 0x259427e81cb091a) (w 0x34c15f88210556 0x60c13b82a90b1a 0x13c45a8239046a 0x56c00280810452)) (q (w 0x22b4028881d0342 0x97415188810036 0x13c45a89650a16 0x14040848d0452) (w 0x8d411c818302b6 0x6c44081a1103a 0x26e22c6c051115a 0xae21cec5ab073a))) (q (q (w 0xec438642b9877a 0x2054314881b073a 0x1be437486210c56 0x24b402a84290a56) (w 0xa940c2821901a6 0x287412e800b0546 0x8d40c180610caa 0x22b4196801b0472)) (q (w 0x163440c8051103a 0xe7644088b51026 0x1a40b582b9102d 0x20640308b930b12) (w 0x8ec3ce82350b1a 0x6c4568051103a 0x1a644088b51026 0x7940058a0f13f9)))) (q (q (q (w 0x1a402a42b98432 0xae40b280d3141e 0x6c11c82350306 0x14440e88ad1102) (w 0x15e4312882280d3 0x2e740ca869b0d0a 0xdac2d588150762 0x72c2ad855f0ade)) (q (w 0x6140d8852b0452 0x1c944c3851b0a2a 0x195421486f90dd2 0x1e7418a8061062e) (w 0x8d40c1826b0476 0x22b4028881d0472 0x22d4409832d0036 0x163440c84ff1102))) (q (q (w 0x1a440d86cf032b 0x1d0a034c39d103e 0xc8c38682b98762 0x18ac1fc88150642) (w 0x207c37485d50c42 0x3bc21481950df2 0x206c283816501a6 0x206419680610caa)) (q (w 0x9dc45a88130b1a 0x220403482bf0506 0x207411c82350306 0xc5600d88ad00a2) (w 0x594507829d0919 0x22044568069062a 0xec42b285aa80d3 0x1be429586e9074a))))) (q (q (q (q (w 0x6141968429125a 0x20740308655091a 0x22d440988ad00a2 0xd940b280d31102) (w 0x2b5218ac58d1032 0x14ac3158379071e 0xcb40ca892d103e 0x204c028881d00c2)) (q (w 0xc5440d80d3116a 0x283c0298229030a 0x20640348165115a 0x2ad2034c8810b1a) (w 0xa920cac6550ca6 0xa0c2d043158122 0x206a18bc25b143a 0x24741b584ab0cf6))) (q (q (w 0xc5a1cec06117be 0xcb41ce881f017a 0x4cc40988150f9e 0x220400584eb027a) (w 0x8d40c1858d1032 0x22b4028881d0472 0xc5e034811f0036 0xdac2ea83d31235)) (q (w 0xcb4314881b0a0e 0xa9418a82831026 0x2064440806104ba 0x8e411a81830b1a) (w 0x6c4568051103a 0xff413a88b687f3 0x9d6456888107fe 0x204a2b2c32d0739)))) (q (q (q (w 0x207c13a85651356 0x8a440a87cf07f2 0x240278141026a 0x163440c88ad062e) (w 0x175213ac069023e 0x12ac32086df0bae 0x13f4310882305fa 0x1c9438088f90a36)) (q (w 0x1bd40c2829f103e 0x20543e7839d0df2 0x4d419684290452 0x283c409804f0282) (w 0x47c13a80d301f2 0x18432a865300d2 0x22b42c688191102 0x3bc12d82a880c3))) (q (q (w 0x22040308b7b043a 0x207411c82350306 0x6e00d88ad00a2 0x56a028c4a31045) (w 0x220400d8005033e 0x103c21b401b915a 0x1a607682a480c3 0x60a0adc3bf0e61)) (q (w 0x103c2fc427584b2 0xe761df87aa862f 0xfe643185d910bd 0xa1a2b2c3bf13e5) (w 0x17643fd45898196 0x19543298aca8b1b 0x16e612b84ec8b43 0x98454280250549))))))) (q (q (q (q (q (q (w 0x173e318850a8b8f 0x17a632a86531385 0x2e8232ac44d1425 0xf7451a46998042) (w 0x1b5e07982a48d37 0x9d236fc1a10545 0x9d615282a7033a 0x1d0e32c877d13f5)) (q (w 0x18643a3caff0c39 0x1df607c8b348e9f 0x142c54681a112c9 0xa4612882908f57) (w 0x1a6a437c25b0545 0x2604458469b89fe 0x2a2243bc01b03a6 0x179440048798a7a))) (q (q (w 0x202440688071006 0x220627f88348bcb 0xa3a445c36b1065 0x13fc0c78bc1132a) (w 0x1cb2456c2510632 0x6d429d8387080a 0x157c2e285c1068e 0x22b410785170a36)) (q (w 0x1c9423384ff03a6 0x1ae44b786bd130e 0xc640c78251051e 0x22b606984368e5b) (w 0x24ba45bc395079d 0x1984447492d8cc2 0x252600d8b3e9277 0x3624bfc005178d)))) (q (q (q (w 0x1aac1d540d989c2 0x2cf432b49818426 0x6c32d878e932b 0x1b1e00d86c69387) (w 0xa5a4fec4150bf5 0xf740c84a1d849e 0x29062eb8a908323 0x24e1ae80930065)) (q (w 0xeac196836b1099 0x21ac40e435d875a 0x1fe40c7884c9497 0x2c2253fc2151162) (w 0x60444f4a8580fe 0x196c1df88fc913f 0x2ad657684889523 0x2b2e25784ad0db9))) (q (q (w 0x2c024e0c4531381 0xd444fa4ad58b6e 0x7343394adb8a42 0xacc157867295db) (w 0x156a2bfc57f15ff 0x6c4434b29930e 0x6660cc8544967b 0x2dda2a2c52b0a45)) (q (w 0x59259fc8c703fe 0x155c2444b89823e 0x289408545578c86 0x260e4c1879e8c87) (w 0x179a5c5c4a505fd 0x151c5d14b97880a 0x263e00d898e973b 0x19a2363c2510d8d))))) (q (q (q (q (w 0x12944974ba185f2 0x10fc3bf4bc78036 0xd1c29d4bd38bae 0xc9229dc5170a36) (w 0x61c1474bd98736 0x15c42cf4bdf8566 0x6c0e989988b3f 0x243e00d890e9333)) (q (w 0x2e5e2e08b970b89 0x2a52367c11f0d9d 0x2a562d885b30b26 0x2a541e3c3c70795) (w 0x2fa60e982da8797 0xa8c1ab8b2d165d 0x1712596c1a1166a 0xd5c5884beb89fe))) (q (q (w 0x1274179864e9623 0x2fbe0578a7297db 0x27c25f8c6210a15 0x1d042c249f1838e) (w 0x9e413f82a28e83 0x26461b5899084f3 0x16b25f9c1971601 0x2d8441144398872)) (q (w 0x2fd636d87f296c3 0x1f8a5fbc3270a4d 0x1ac0c2820d044e 0x10fc488420d8456) (w 0x2fee196896c97f3 0x2ff61038201118d 0xca422283b711ed 0x13b422387ac97ff)))) (q (q (q (w 0x1e5c56f4b05960a 0x2f3c56f4c018fbe 0x2c1460084b110d2 0x2c161b1803295bf) (w 0x30061de83bb0f51 0x1682601c3bd0f49 0x1eda12bc4b104ae 0x8cc11245a18892)) (q (w 0x26943db4c0583b2 0x2fd65fa87fc934b 0x1e825fbc18517ed 0x1b6c4478c07877a) (w 0x30245e7888e9813 0x302e0dc8a889813 0x30360c7832d1129 0x14e029856914dd))) (q (q (w 0x1e722b4c3bb1039 0x303e10a8a6f80e6 0x205440d870d1031 0x1fac4f287e69823) (w 0x128c3aa47e58fca 0xeec57187148fcf 0x1ebc25187a095c7 0x304e332873a8f5f)) (q (w 0x187260ac19d1601 0xe2c2c04c178a7a 0xd022c0c63d0c82 0x9740344c19800a) (w 0x1a340974c1b857a 0x1a36054812f8006 0x18725ebc18f17ad 0xf742e2499f933e)))))) (q (q (q (q (q (w 0x175c0c84c1d84a2 0x21742518836983f 0x308e2f689b29843 0x3096095812d0cdd) (w 0x21f61938aa910f9 0x2d0215dc6c30575 0x6145c346c383a6 0x2d061eb84be9553)) (q (w 0x1f3a4f9c57113e5 0x163c5024b87894a 0x30a60fc8182984f 0x1b8a615c18f176d) (w 0x13fc5e046e3888e 0x30be22b880e985b 0xef43d684570f29 0x2bc2618c4ed09de))) (q (q (w 0x153c3cb4af1857e 0x115c434454f877a 0x1d2c3a848698f92 0x30bc3da4c3389ca) (w 0x13b42518bce985f 0x22364468c3589e2 0x30de61884a310d1 0x30e63e484491061)) (q (w 0x1efa61acc371869 0x26c41b04c378892 0xd866188c350f5e 0x27a267c395099d) (w 0x1bbc42f47af803a 0xa459c49b190c6 0x3052618ca4f1516 0xc9c5674c1582fe)))) (q (q (q (w 0x26c64d88860959f 0x224c3d4870b1109 0xef45cc47a98f5a 0x221c4b048858e1e) (w 0x200a4b0c52d1127 0x1842fb498d931a 0x15045bb4061930a 0x9c218867e9733)) (q (w 0x30d6600893a8cff 0x1e1e116878716bd 0x26b64f089ad1601 0x1f6a572c22d15c9) (w 0x1f6e443870f16c6 0x2d8e0ce81c30a45 0x1e5a61dc4110239 0x1f423cbcbcf0962))) (q (q (w 0x2d523e8c7b10892 0x225a0d2c00b034a 0x6c36d48978bb2 0x30fe1768164987b) (w 0xc5200cc0190125 0x82c525409381f2 0xb7600d82dc862b 0xb8216fc01b05bd)) (q (w 0x6c16d42e18036 0xc6e00d831a85b7 0x22c23afc01b0ebd 0x138c5ae48b18036) (w 0x2d7626c8b8a9497 0x27025c5c2bf17c9 0x3e427544dd89ba 0x21ee00d887a89d7))))) (q (q (q (q (w 0x2e724e0c01b1569 0xc644764ab58642 0x273e00d89ce91db 0x29fa441c6611105) (w 0x137c1ae4a7f8036 0x136626c86f686bb 0x16ea26fc4e31819 0x6c5ca44e38036)) (q (w 0x136e26d8ade8b77 0x1372148c01b0521 0xc645ef44dd8cc2 0x13862708b028def) (w 0x2a8a56fc01b17d1 0x198c5714aa386b2 0x1dce32c877295c7 0xf2a47ec65b11f9))) (q (q (w 0xc6426f43cb847a 0x2c0e1de8a4a89bf 0x11723d4c3c30f51 0x3e40b081431766) (w 0x2e760ff8182972b 0x28da572c52d15c9 0x16d251bc70112de 0x2ece11583b10a56)) (q (w 0x11ea5efc49d1565 0x1d0a5f2c8930dde 0x2124423884b0e96 0x284c196883497d3) (w 0xefc5254c0d8852 0x21ee1df887a9883 0x20d2621c1291581 0x2a622c7d70252)))) (q (q (q (w 0x17644324c4784be 0x220c43a860d08f6 0x11ee45583c30e26 0x2012455c1a10205) (w 0x2192400c801088e 0x181a432c89317ca 0x2adc44a4be583e6 0x219c418885d10aa)) (q (w 0x219643289b09893 0x17460d085d10545 0x29e40cf808108b9 0x24c048825f054e) (w 0x97404949b181f2 0x15b61b2856c9897 0x14b422b83c313fd 0x1ed4402879b0bb2))) (q (q (w 0x2fca4ffc80d100e 0x8b443d4bf382fe 0x21ee35688b0845b 0x2f9a626c43f1491) (w 0x1c1c2704be78956 0x31460e989ce989f 0x1e1a02fc05f073d 0x260c4144c538a5a)) (q (w 0x111c4224983888e 0x1e6a416c861105a 0x129441e48459232 0xc9c0c2893c90c3) (w 0x315e0c28bb698ab 0x16e262cc25f0dad 0x1ea444745b98962 0x202a3d4c78d10ea)))))))) (q (q (q (q (q (q (q (w 0x27fe407881113fe 0x1b5a62dc19706ad 0x14b45a74c5d84c6 0x21a43e187690f8a) (w 0x2194443845710e6 0x21ce079890290cb 0x1f6a481c3bb1495 0x2b943ce47db82d2)) (q (w 0x1f8c572c819103a 0x207c2dc87ce969f 0x317e0b4881d1046 0x2bc61a4b4f969e) (w 0x6f40d44c3589ca 0x208c44b881e98c3 0x2d3c3ed8c34912f 0x20723edc4e5015e))) (q (q (w 0xbc244bc819112e 0x8a4123829f060a 0x2040f08b691316 0x4fc0b28179027e) (w 0x1f6c272800b0102 0x13940578c5e96d3 0x11ec1fc4b6996d2 0x1fc60088830e16)) (q (w 0x3bc09d82ab02ca 0x13940578b69105e 0x1c2e61a847b8fb6 0x1c2c0b486331865) (w 0x11ee23d84e5015e 0x27fc2dc81690f99 0x6c408880b101a 0x225c23d84e5015e)))) (q (q (q (w 0x194223dc4e5015e 0x11ea2dcc261082e 0x6c3ff447b8c5a 0x1c2c539881c8e17) (w 0x1394057847b0fb7 0x1edc22b8b4e88f7 0x7ca23dc47b1362 0x21a43e187c10ae2)) (q (w 0x180c3008457089e 0x219444b87450ef6 0x11ec31884e5110e 0x1eda0f9c7db0c5a) (w 0x7ce0f9847b88ae 0x1fb43f482570fd5 0x59c57287990f96 0x2044a5425782da))) (q (q (w 0x44c4a6800b01d2 0x95e0f982570c03 0x295c36c84d51305 0x21ac2088c010c66) (w 0x4740b68167019e 0xa94153825918c2 0x3a421f8113129a 0x7cc12b8601103a)) (q (w 0x7cc0b687a8819f 0x18cc41c4257819e 0x33c12b88630db6 0x17642b88be484af) (w 0x208c40f881b0a5a 0x1d1422786311032 0x1046443877b0ed2 0x10dc42b83d3154d))))) (q (q (q (q (w 0x217c416863101da 0x10fc208884f07f2 0x7cc27280cf04ae 0x6144bc40cf8c5a) (w 0x24f42ec85c30c0e 0x2064411881f0a5a 0x33c385889684af 0xaa405f8a8a87f3)) (q (w 0x25bc35182568823 0x221c4e4878d0ed2 0x10dc21d832707a6 0x111c40980ed087e) (w 0x33c1fc81f30e16 0x1c2c5394257903a 0x18ac41c43f9819e 0x1c2c1fc88630db6))) (q (q (w 0x30021fcc257019e 0x20240c2871f02da 0x202c4038629054e 0xc9c00d81131022) (w 0x206a26ac0ed0876 0x18a441188150fce 0x3b421b83f107a6 0x10fc223881309aa)) (q (w 0x7cc067825707f2 0x97c20b8aaa819f 0x95e1b5881a83e7 0x5e21fcc4a509b1) (w 0x44c034441780fe 0x111c22b88130f6e 0x135631380ce80d3 0x29ca300c01b0ffe)))) (q (q (q (w 0x592301c7b708ae 0x23da38fc90700f2 0x204c06983bb170a 0x139407c80af01f2) (w 0x204c2238a728f33 0x1e66300879901da 0x1f8c40c8c530f39 0x18043cc816500f2)) (q (w 0x2140b686028f33 0x180400580ef02ca 0x2b4c00546038f32 0x1e6621f84471026) (w 0x139c2ce85530b05 0x113c296848b090e 0xfc459c44e788a6 0xf4c28a84e7102a))) (q (q (w 0x3b421d8437064e 0x111c22b88130f6e 0x1c1c3518a73087e 0x221c453878d0e8a) (w 0x2440c852d0c6e 0x10dc40943f1823e 0x29cc273c43f088e 0xfc400580b5017a)) (q (w 0x33c30084d50c06 0x135605a800a87e3 0x2fba1f8c3f11039 0x2040b288b501d2) (w 0xfc61f8860109ca 0x1f3c40a877916b9 0x3e427383d30ffe 0x50453984471026)))))) (q (q (q (q (q (w 0xfc4300813f026a 0x10ec62a841087e3 0x204c0798ad309ce 0x2c539843f088e) (w 0x189c40c878d0d46 0x33e1f88601019e 0x1d441f8cb871029 0x206c3bb88148b07)) (q (w 0x2084067881c8c03 0x180e04088b4819f 0x1c1c3a88c4d090d 0x4541694777914e) (w 0xaa406081970502 0x98c1fa8c5d15a6 0x10fc456411581e6 0x175431089fc8f53))) (q (q (w 0x1e745b287e48f87 0x1c7c485891511d2 0xfe427680d30e1e 0x205440f8819094a) (w 0xef41b58ae68e3f 0x1e7440983dd170a 0x1f3c318881b02d2 0x205440984470e3e)) (q (w 0x1ee238fc62d103e 0x102e1fe83210816 0x180c07c85b9168e 0x16e638f8009116a) (w 0x204c3e784471379 0x1ee603d8b088e3f 0x17642768a370e21 0x206c411806907ba)))) (q (q (q (w 0x7ca034c81f1026 0x1ad20f9c00b01de 0x2a942e283430bba 0x13fc1ee84250142) (w 0x20c443388550016 0x1b6c24f84a11842 0x229c37d87511276 0x2faa35ac78d12aa)) (q (w 0x16e40f947cb87ba 0x128c2c0892e83e7 0x97c25180688fb7 0x16e4313800b1046) (w 0x1ad2034c1f31362 0x18c4034862716fa 0x7ce14482d50b72 0x97e40f86ef1045))) (q (q (w 0x206440f88951035 0x10fc21d832705ab 0x3cc555818504be 0x2c3138c590556) (w 0x16e4318806903e6 0x299a034c8150c5a 0x7ce37d8867156e 0x34c509851d0851)) (q (w 0x1bec004851d9672 0x1c2c4098447114e 0x1b6c41145b980d2 0x2407c8b388d6b) (w 0xf522dcc0690b72 0x10a421383330686 0x26aa199ca1310a2 0x1f9607c840b8816))))) (q (q (q (q (w 0x128419980d31211 0x229c3a8893b0df6 0x180c40984470072 0xcce2dc80690e16) (w 0x280c36d86211045 0x1f9e40984470b73 0x12ea3f4c0690b71 0x1f9c07c84e70ba6)) (q (w 0xccc3f480690666 0x19ae33583248fcf 0x111c3f4cc3d1045 0x1fac30188128fd7) (w 0x1a43f386210ffe 0x8e462d43338666 0x1fae52789aa8fcf 0x5a438f47ed81e6))) (q (q (w 0x14740778165010a 0x280c45386fb1026 0x2a28ec0690666 0x1476199851d0fda) (w 0x3e421d8c3109cd 0x147421f84471026 0x1a42dc851d80d2 0x293c3e18ad28b73)) (q (w 0x98e0058c5d04c6 0x147419987990b71 0x229c36d81f28a3b 0x1ac2f241f3888e) (w 0x6c00580ef02ca 0x207c3c888188b73 0xccc40984470b72 0x1c2c0f945b980d2)))) (q (q (q (w 0xdea2f2c0691026 0x188c2f2437b8722 0x1c2c35a45b98b72 0xdac46f86008bcb) (w 0x206c27f89ab07a6 0x2554453870701e6 0x6c4e489930f1a 0x1ffc3118819103e)) (q (w 0xccc2dc800b0bca 0x162c2d745e580d2 0xaf44048183046a 0x30bc27588bf112a) (w 0x13ae1938807101a 0x1f6a35ac01b05a9 0x17fc41188870ef6 0x1a8c229844f0a32))) (q (q (w 0x154440c801b0f1a 0x10ec19385990d6a 0x1ad606780f3087e 0x6c35a862305a9) (w 0x6140cb86d309d6 0x2fc20883270dae 0x179421f84e70876 0x1a42dc800b01e6)) (q (w 0x65e067851d0666 0x1ac03f832d1089 0x204c36d80ef02ca 0x201c0058811022a) (w 0x18843f444eb8c42 0xccc28e819709d6 0x454005406980d2 0x204c2238068822b))))))) (q (q (q (q (q (q (w 0xccc28e8197022a 0x25d41534069902a 0x2a943ab81130e4a 0x206440d84ff0b7e) (w 0x65e3198068822b 0xf4c2958ad90935 0x12741d88aa50c0a 0x1d4444784ff0ed2)) (q (w 0x2064317881b110e 0x208c2ec87ff0036 0xc9c31781148667 0x3b4273843b07a6) (w 0x111c22b88130f6e 0x208c2ec8333087e 0x2fc4f640ed903e 0x1a40cb80ec822b))) (q (q (w 0x189403440ed819e 0x1a6034862b01da 0x3b6034813f120a 0x111c27380f91025) (w 0x204c05e87e4832f 0x280c5b08447032e 0x31220cbc06901da 0x2054199c70b0db6)) (q (w 0x124114818501da 0x1f94034804f032e 0x1f9440940498012 0x240248197888e) (w 0xa840c283328093 0x2ec385825f0556 0x3b4024800b016a 0xaac36b42a180d2)))) (q (q (q (w 0x2ec40a825f0542 0x3b4034870b0016 0x2f4273425f8092 0x97c150c00b09aa) (w 0x1f3a024c0690092 0x12212fc8230962 0x18c4024c06911c6 0x13563dc888c8667)) (q (w 0x1c2c40981f31029 0x7ce00487e50666 0x13943a881330e95 0xccc0f9800b0e16) (w 0x1a40f982a100d2 0x16ea024c0490c5e 0x13c50181f38f72 0x33c03481450b06))) (q (q (w 0x4d400542a181da 0x65e0cb80690542 0x203440184c70f99 0xa8640985830036) (w 0xa8405e80b51355 0x2f4273811f0266 0x3b40348197016a 0x207a0cbc0490c46)) (q (w 0x206c40c87ff185a 0x12431281968543 0x2c09a837e8093 0x263462887d8832f) (w 0x65a199c249026a 0x111c50187510c42 0x226c37141979026 0x2d405e85d50bae))))) (q (q (q (q (w 0x141c50181970176 0x13c0f941979026 0x13520f9c00b026a 0x7ce0f9800b009e) (w 0x220c19083230571 0xa942eb82ab0bf6 0x2ec05a80bd0baa 0x111c0cb862103e6)) (q (w 0x1a406788151026 0x65e07685070092 0x3e413183330975 0x12943f18507023e) (w 0x1a408f80f90eee 0x205450184e5032e 0x60a076c0ed0092 0x306c43441f39896))) (q (q (w 0x128c3bb42638306 0x302413180f9102a 0x1f9c3dc8b6f03e6 0x1a408f800b009e) (w 0x1240768621032e 0x1f0c36b40cf819e 0x33c05d80bd15a6 0x141c0248069032e)) (q (w 0x12431480490c56 0x1a620989d08093 0x206c067c4ff162d 0x2082076c81f102a) (w 0xf845a041978092 0x98e21f843683e7 0x22d215cc2ed0551 0x14a2176c9af092e)))) (q (q (q (w 0x3340ae43338a16 0xdfe0798b32819b 0xaa2209c6470c2d 0xaa226ac8b51736) (w 0x10dc21d85d30a3e 0x13ae5de8b3489cf 0x59228ec9f11829 0x2d41be4583853a)) (q (w 0x226414840b58012 0x8b6039822c86fb 0x312022c04500c5 0xd5420940018002) (w 0x14f454c40c594be 0x148c0dc87708b73 0x25222ddc8790a7a 0xfb44fc45e5830a))) (q (q (w 0x18721f6c4611416 0x27bc29e85f30596 0x19643aa45fb8efe 0x206c41188210036) (w 0x188424e87ff102a 0x10dc1e9862d0c52 0x208c560881c8d6b 0x1f8c3ff87cf1036)) (q (w 0x185c2738b1907ca 0x141a086b50efe 0x10ec1fa85c9028a 0x5c40af84d7086e) (w 0x18a4310849d02d6 0x221a1f2c11f0c5a 0x26943f846b5848a 0x5941fa82e28da7)))))) (q (q (q (q (q (w 0xf944b184370876 0x1b8e1c8837885c7 0x208c32c8129175d 0x1ffc40a87cf1036) (w 0x1c2e12289171042 0x18a4310849d01f2 0xbfc3e7471f8c5a 0x1a9438087ff102a)) (q (w 0x26a40c28315042a 0x280c38584e70552 0x174c1a0806b0fc6 0x10ec0b2890907a6) (w 0x18a424e871f086e 0x135c0b880050c5a 0x139e12284f70c42 0x1a3c02a805702ad))) (q (q (w 0x13844e087090396 0x208c09482fd06d6 0x1ffc40a87cf1036 0x1b8c3168621093a) (w 0x91417183e50c52 0x208c621881c80af 0x1ffc40a87cf1036 0x1f8c2e483410efe)) (q (w 0x58c04084370876 0x18b4314849d00ae 0x139c31084d7000a 0x15e0b583e505c6) (w 0x10ea0abcb190a6d 0x276a00fc023003e 0x206c41185710cb6 0x91440e87cf102a)))) (q (q (q (w 0x1edc358881685c7 0xf9640a801b1042 0xd02273c01b0ea9 0x3e445a843b003e) (w 0x2054273881a8a6f 0x287c2a389d107a6 0x18a424e89a907ca 0x15c26981670622)) (q (w 0xd2c26743e58c42 0x15c269816907ca 0x295406c43e58c42 0x9141b589150dfe) (w 0x91418884ee899f 0x12745e784cf0e1e 0x5a441f885d1096 0x15c269862907ca))) (q (q (w 0x133c4fb43e58c42 0x91440b8c0109cf 0xc440b488151036 0xf942698629093a) (w 0x139a1f2c0570c42 0x1e6a273c3bd048a 0x134c24e84e702d2 0x197431488091006)) (q (w 0xf944088057100a 0x13d402bc62d0c42 0x9143bc43e5902e 0x4a417e89c089a7) (w 0x17261b584e7848a 0x19dc00d843f1389 0x18841f28057048a 0xf96039898080af))))) (q (q (q (q (w 0x1bfc1b582d709c1 0x3dc59742d78e5e 0x18b402b87fe8cef 0x1cc44284ee80af) (w 0x1aa2352c245077a 0x1e22354c245031e 0x2dc13d4395872a 0x15244ee427b800e)) (q (w 0x29141938b068d63 0x1cbc33c80d90ab2 0xeec3bd8783122a 0x1c2e1b589a10ae2) (w 0x2cf238fc65b1039 0x9144974771848a 0x1de6493881c8eef 0x91436988a90fe1))) (q (q (w 0x51460c843a8f07 0x134229bc53701f2 0x198c40e44d1863e 0x1d4612287508f13) (w 0xeba3ccc91f1045 0x206c3ce836b00e6 0xefc1f247c3848a 0x206c40e879d06d6)) (q (w 0x1a921f2c245062a 0x5f45cc46a586d6 0xec038868c8fb7 0x1bfc1d5848509c2) (w 0xef4277870f122a 0x1e72346c24506d6 0x2efa352c81b0d4a 0x91421b843b07a6)))) (q (q (q (w 0x1c7e38f88228fcb 0x1e32034c40d00d1 0x9143a9478d848a 0x105e20b81648ea7) (w 0x12123f3c5490b55 0x1c5e122836b0e2e 0x2ee23f4c9c70549 0x1a602b89d100d2)) (q (w 0x1fb65f388910ebd 0xaa451880f30015 0x109612284249017 0x13b2278c24509e1) (w 0x91424444ed848a 0x121e12284868913 0x13ba242c2450909 0x91421444ef848a))) (q (q (w 0x10ae122842a8853 0x122a213c245084d 0x9141d5448b848a 0xeb612283ac8757) (w 0xe921d3c245074d 0x9141d743a5848a 0x1bbe12286ee875f 0x2752416c2451151)) (q (w 0x91432b482f848a 0x20c612289c88caf 0x1e3a422c245114d 0x9144dd478f848a) (w 0xcd612283349097 0x273a42bc24514d9 0x9141f44863848a 0x138e12284e287d3))))))))) (q (q (q (q (q (q (q (q (w 0x29aa432c2451451 0x9145044867848a 0x220e12288cc90d3 0x223a1b8c24506e1) (w 0x91450d4885848a 0xbfe12282fe910f 0x2252446c2451421 0x914552488f848a)) (q (w 0x225612289809123 0x2a423a1c2450e85 0x91449d4897848a 0x226e122892c9133) (w 0x155a453c2451385 0x9144cc4557848a 0x22b612288fc9153 0x2652466c245178d))) (q (q (w 0x91447648f7848a 0x1b1e12286c691db 0x1e1a47ec24512c1 0x9145f44787848a) (w 0x247e1228c0c920b 0x224a1b0c24506c1 0x9144e54893848a 0x24b61228a36924f)) (q (w 0xb52024c2450091 0x91430042d5848a 0x24be1228a728c03 0x65a46bc24511ad) (w 0x16443a34197848a 0x91646389b30a7a 0xed4036807107a9 0xcb41b5870d075e)))) (q (q (q (w 0x1a635380688e8f 0x8943f1493b9536 0x10a24a6c06b00e6 0x37439389618df6) (w 0x1edc3f888190a2a 0x5640224975970a 0x16c41cf80990406 0x194c4728426808b)) (q (w 0x56406e87b682b3 0x10920acc8130fe2 0x1ba41d748e59256 0x1fa63f485d49257) (w 0x56437c82d90971 0x17541e984251236 0x15bc0c18277057e 0x2e8c2d582050382))) (q (q (w 0x11cc21f82ab0c2a 0x56608584611026 0x72c3e784ab09cd 0x1f8c0c2822902d6) (w 0xebc5eb851900d6 0x10a437c86e90e4a 0x21ec37644e781ba 0x8d43f187c300e6)) (q (w 0xf2c54a879d0456 0x1fc43f4825d0306 0x1864295854909ce 0x10fc5c2836b02b2) (w 0x42c40a84611026 0x141c40d84730f6e 0x10a20acc7ff1032 0x1b04473829517ee))))) (q (q (q (q (w 0x13f42ac87390e66 0x1fc406e85b906d6 0x15bc2c98183057e 0x28145d182ab0382) (w 0x206c0ac853d1366 0x11cc21f86530f6e 0x1184409862d0c52 0x1264085862b102a)) (q (w 0x21da0acc6211046 0x1e742b7836b00e6 0x8e411f85ab0fc6 0x206c3ff81830216) (w 0x8fe5bb822b102a 0x8fc08589430931 0x188431586290c5a 0x5660ac860f0bda))) (q (q (w 0x8fe1968bb1075d 0x13ea0acc15914e1 0x322273c15908d6 0x175620e85d50162) (w 0x1fa6374870d1035 0x1c9c37583670749 0x112c15481850a32 0x109406980db01ae)) (q (w 0x174c3f486f90856 0x18a428385d507a6 0x185c2958401155a 0x5ac40c832d0bd6) (w 0x141e235816f0f6e 0x18a421587e90df1 0x374140841d07a6 0x1edc28387f10596)))) (q (q (q (w 0xec430d86c902de 0x204c5128819065a 0xc841f685eb09ce 0x56640f815908d6) (w 0x207c0ac862b1029 0x16ac2f58bd882b3 0xb442da43218c2e 0x1ffc17e8ade85a3)) (q (w 0xfb6411881b0f9e 0xebc28c806b0f09 0x138438286e90e4a 0x74c3f18b8506d6) (w 0x1ffc09485c90396 0x2064411881b0f9e 0xc8450f852b09cf 0x207c26186290c5a))) (q (q (w 0xc8640a8159093a 0x564190816b09ad 0x18a431684e68643 0x130c2d5852b102a) (w 0x2814238881f093a 0xc840ac84990736 0x13dc0ac881f00ae 0x8140c1432182b2)) (q (w 0xf2455a8b5b0382 0x151c30b861d0bda 0x207c19086a708e2 0x207c310815982b2) (w 0xe6e01081aa8643 0x1fca273c8d905fd 0x141e41a882517ae 0x41e158802f020d)))))) (q (q (q (q (q (w 0x1dfc60b8283062d 0x114422a86dc8ba7 0x115614182ca88a3 0x175629383270759) (w 0x17ae1b581d31129 0x7042858561118d 0x309a2fdc2cb0bf6 0x124430d46c9878a)) (q (w 0x96c36b4785857e 0x1fa607989448daf 0x187430d85471585 0x17e2c9805e90ef) (w 0x12861d984a109dd 0x152a43dc4310c39 0x7045f948959686 0xafc24889b291b3))) (q (q (w 0x25162c88b1e9287 0x259a4bcc5ef0efd 0x1faa4c0ca05040a 0x162c46347eb800e) (w 0x26560408b0a9307 0x218a4ccc56f0c9d 0x129440b49a183a6 0x26ee0b481710f9e)) (q (w 0x26f6196836b159a 0x5ac3e781231571 0xef41dc8071102e 0x180401d89bd0f3a) (w 0x1c0406c83af10ce 0x2b3437c86f50dd2 0x11f42a8836b0856 0x1f0c18d49bd865a)))) (q (q (q (w 0x112c38289010dd2 0x1edc300891b01ba 0x11f40b2816f023e 0x414046431b81a6) (w 0x13ec0b783b10f6e 0x1804212814b087e 0x1b9c341870111ce 0x1ac1d786ed0dca)) (q (w 0x127425484a70636 0x4165f0847d010e 0x128c3e1c6271045 0x6c3ff8105102e) (w 0x26f4196855106d6 0x4144dd879c820b 0x5b42d08816820b 0x1c0c473842502e2))) (q (q (w 0xcb41b58105090a 0xc6c22187b68b43 0xed41de881702de 0x239c21285a10f3a) (w 0xd4c579870300d6 0xdac4de8105090a 0xe92082c32d0aa2 0xd9c0a983530112)) (q (w 0x239c21580d70202 0x1c14381868f0dd2 0x112c22184870e12 0x54e55983a48113) (w 0xdac18dc6311035 0x16863b384ba8887 0x27923b3c62d103d 0x121c38188e70112))))) (q (q (q (q (w 0x204c40c8b8507ba 0xf74044891c9237 0xdc1b185248113 0x14963188aaf0a16) (w 0x20842928b751219 0x6c3ff843f089a 0x149416949bb81fe 0xaa408d81c504b2)) (q (w 0x21fc06e87f1034a 0x224193802b1376 0x3407f891b061a 0x57c08f801b0ffe) (w 0xf74003800502c2 0x21c40a8813103e 0x205c1de84ee810f 0x194c04387b702de))) (q (q (w 0xf7424386ff0e1e 0x205408f8813103e 0x1edc22484c6810f 0x5c40b688170113) (w 0x47c40f80870f3a 0x122a043c8151026 0x207208dc6e50e02 0x294424541c596d6)) (q (w 0x412292c5c504b3 0x3ec005487f87ba 0x23ae47586c49237 0x24e440a81051035) (w 0x6c3ff86330c62 0xf74082831a9377 0x208a082c01b0ffe 0x176447549bd8bb2)))) (q (q (q (w 0x41440c48eb8caa 0x20724e0c815020b 0x8ac295853d0b3e 0x167e32982270a46) (w 0x205c4e1c4ab17c1 0x1c1c51f8485138b 0x271e399873711ce 0x15bc2b888c71039)) (q (w 0xdac10c89c70aba 0x18c40e5881b12ca 0x189c13f882305e2 0x107c4e081990596) (w 0x6c3ff890d0fe2 0x20541ee82cf0f6e 0x6c3ff881f0b9e 0x4ec003862d0c66))) (q (q (w 0x1ffc07780e3016e 0x8ec21645cf8036 0x205c0bc84490dc2 0x22f2216c7cf0f6e) (w 0xdac24246e18036 0xf7445ec6f50e02 0x10b40b88246938f 0x208414283031366)) (q (w 0x8944e087e10306 0x262440f88231316 0xbcc316862705ca 0x206c40a87b70fe2) (w 0x6c3ff890d0c62 0x271625189c4885b 0x20743ce85710ac9 0x187460b81710a56))))))) (q (q (q (q (q (q (w 0x109c51f843f102e 0x175c4e2892d0dea 0x20840cc8183050e 0x207c4e088230fc2) (w 0x76402c86271272 0x206c21682f10c5a 0x173c37088150c62 0x1fc448687b702c6)) (q (w 0x3bc05b80ad01c6 0x6c3ff86530276 0x19e42cf40e381a6 0x121440c88210e0a) (w 0xf7443f87e10a16 0x76640d836b0b6e 0x207c216c01b1465 0x28b43f889c503b2))) (q (q (w 0x39c3db8025102a 0x1f0c48680e30016 0x75a012c01b0ffe 0xf5458b85590af6) (w 0x1cbc38684850a06 0x1a7c38d89150dfe 0x244c001866f0e1e 0xef45ff80710246)) (q (w 0x6c1b58b8f16ce 0xe42db84a50ca6 0x207460089f28007 0x186c60b852b0bae) (w 0x208c41081ab0c3a 0x189c22382291316 0x1294001881f07f2 0x4443ce87cf102e)))) (q (q (q (w 0x44c0b6816702de 0x9400281e116a2 0x34c20f8653102a 0xc640718a2d121a) (w 0x206c00d87ff0fe2 0x18c400d87ff0c66 0x712001c01b0ffe 0x1f8c60b8a6f062a)) (q (w 0x107c4b281a1053a 0x10b4285881b01ea 0x5c43ce843f0c62 0x189c4118633102a) (w 0x112440b844d1042 0x1ffc00180e90f6e 0x26ec40c40038036 0x27144e340038006))) (q (q (w 0x18c440d80d31426 0x207c3e1801b0ffe 0x10b431988150006 0xeaa001c01b0ffe) (w 0x29bc1df87311142 0x9640e879d062a 0x1ffa071c21f12c9 0x12fa088c01b12b2)) (q (w 0x23457380db0692 0x12a4253844d0caa 0x1edc093814b0246 0x205c0b5816f0f9e) (w 0x1c3c242848b0db2 0x2454341870111ce 0xeac37686e50dce 0x4441ee847d083e))))) (q (q (q (q (w 0x48c06d84be811b 0x122c50984a7024e 0x1b9c38088e7090a 0x1daa093c3dd0dca) (w 0x27142ec852b125a 0x206c28588230a42 0xebc19386310c4e 0x1edc4ce8819024e)) (q (w 0x5ac0b7843f0f9e 0xee41de881709f6 0x194c04683b1076a 0xf742db801b0ffe) (w 0x110c088408d8222 0x2792093c01b0ffe 0x170a0a5ca4b11e2 0x25ac2ed86b304da))) (q (q (w 0x194c00d83670cde 0x110c04641c586da 0x23600d87ff0222 0x75e3db80dd0ca9) (w 0x2e140ecc1a10a51 0xca40e2426d864e 0x23a44ab887514ce 0x235c276870f0e26)) (q (w 0x131c252812301b6 0x1edc5e687cf07f2 0x5c40b68169102e 0x48e08883dd0ca6) (w 0x252a082c1050221 0x2dd40b241c58346 0x4140e2c1c50653 0x2340358a6f0fc6)))) (q (q (q (w 0x6c3ff81230f3a 0x44c044408d8006 0x4fc09b81a50f9e 0x6c3ff811f0276) (w 0x4bc48840898222 0x49c1d540d781ae 0x1124278870f122a 0x44c3ce87b7077a)) (q (w 0x205c329869900fa 0x35c26c411380d6 0x208c48c84a3065e 0x1edc01c86270892) (w 0x5a40b3879d010a 0xf7400d87ff028e 0x205c0b2806b0222 0x235a06bc0030ca6))) (q (q (w 0x1ffc3db84490886 0x1f3c25286530036 0x1a92093c8170222 0x49c0b6812f8c62) (w 0x44c06b87cf094a 0x6c3ff808902ca 0x1f8c08883dd0006 0x4144868653102e)) (q (w 0x11f420f80868113 0x241c2db80878222 0x6c3ff81370f9e 0x1ffc09b87cf094a) (w 0x35e40b81110036 0x1c5c089c9c50f85 0x6c3ff86311036 0x1e741de806b0222)))))) (q (q (q (q (q (w 0x205c08883dd00fe 0xc06b81650112 0xefc57c881c81af 0x27141a98717064e) (w 0x142c0e2806b06d6 0x189c31888231036 0x444001801b0ffe 0x5c43ce8105024f)) (q (w 0x35c08883dd0b6e 0x208a09fc08d1042 0xcfc57c41a5938a 0x189c41180250a7e) (w 0x2d340b8841f06d6 0x4443f186311036 0x142c0e2c01b0ffe 0x6c3ff81050c62))) (q (q (w 0x35c09f808d1042 0xc3415c408d8b6e 0x2434082808d02ca 0xc00d87ff027e) (w 0x23600d87ff0ece 0x47c09b81950f9d 0x206206bc01b0ffe 0x206c285887f038a)) (q (w 0x22640f80890222 0x107c136836b06a5 0x207c1ee808d093a 0x18c4285881b0222) (w 0x1ac216801b0ffe 0x84209fc00302ca 0x6142aa856f12e2 0x1dec012884b0c7a)))) (q (q (q (w 0x48c2ec89650d5a 0x20845a687090dfe 0x22440c84850762 0x194c4dd836b0e2e) (w 0xf74046849d083e 0x189c4118111103e 0x1ffc318850b1036 0x2263f1806b0036)) (q (w 0x2220cac5d90d89 0xc2168165027e 0x2245c8890c8113 0x252c3ff413f8006) (w 0x75a0e2c0030036 0x205c381816f11ce 0x12741b589a7090a 0x4441ee87f1011a))) (q (q (w 0xc6c04481230f3a 0x1ffc09f81c500d6 0x1e72091c81f0036 0x2e440e2807f024e) (w 0xf7408281231042 0x2244868111103e 0x6c3ff862d0006 0x23424e80868007)) (q (w 0xc09b87cf120e 0xe216801b0ffe 0x204c48380f701a1 0x6c3ff813b0006) (w 0x171c5ca82a6810f 0xca2044c0f70276 0x584043802901ee 0x2444838089121a))))) (q (q (q (q (w 0x6c3ff80031026 0x1bc427c805e810f 0xdac01287e509ea 0x9d4026806b0fc6) (w 0x102c3138823138a 0x1a6404280f9085a 0x5c40488c591362 0x204c40a8087116a)) (q (w 0xc6c00d87ff0006 0x1ffc319801b0ffe 0x258c40940258036 0x1b4c3ea404d8006) (w 0x10fc23088751042 0x271424287e50e06 0xdac40f86271046 0x5940358a2d07ea))) (q (q (w 0x1b8440a816f0ca6 0x204c04386311036 0x6c3ff80250006 0x16a427d405f87a6) (w 0x91c0d5840d0a42 0x8a44c5850b07fa 0xbc431682251312 0x134217843303c2)) (q (w 0x17c07b80f102c6 0x21c31886e102e2 0x9448680031026 0x26a202fc01b0ffe) (w 0xdac26781530762 0x245421a83270a3e 0x27ec145877b087e 0xa144d988210da6)))) (q (q (q (w 0xc4c12381ab138a 0x8a44c5881f1046 0x189c17982251312 0x1340f082f10c5a) (w 0x5ac04880f702c6 0x1b8440a817102de 0x204c04386311036 0x1ffc012890d0006)) (q (w 0x1532044c05f0036 0x1b9c316882310ea 0xebc41086d30c4e 0xc9c21f846106d6) (w 0x59421e843700d6 0x18c440d805f0112 0x204c043816f0ca6 0x9400d87ff0006))) (q (q (w 0xeba02fc6e1102a 0x17641b586090d76 0x207c31888231036 0x99441086d30c4e) (w 0x28b4193843f08c2 0x59421e843700d6 0x204c043816f0ca6 0x9400d87ff0006)) (q (w 0x22602f86e1102a 0x1b740a481070ce5 0x154c2bb834f0912 0xf6430386090602) (w 0x1da42e089fb0c7a 0x1c1c4b788f9125a 0x1afc35c86b70d0e 0x208436985d90526)))))))) (q (q (q (q (q (q (w 0x9ac4e282471366 0x206c0c281ab0302 0x207c59382671046 0x18c411282291316) (w 0x244329862d0c4e 0x5c43ce816b0f9e 0x20543f8816f0f6e 0x3dc06982490dc2)) (q (w 0x19dc0f0816301e2 0x1ffc001881300be 0x236012890d0036 0x2340b240898112) (w 0x17c04480bf145a 0x1e02012c087004a 0x9440b88210da6 0x14ac571405f8f6e))) (q (q (w 0x17c4d98619103a 0x205411581ab0946 0x262c40f8b271046 0x189c31982250452) (w 0x19dc48681e10c5a 0x3dc07880eb02c6 0xc409809101f2 0x9440b801b0ffe)) (q (w 0x128c4d3831a80bf 0x205c00d87ff102a 0x1fc3ce8633004a 0x6c3ff890d00d6) (w 0x17c00d87ff187e 0xf4c5fc40879046 0x22601489af0876 0x1b8440a84a3025d)))) (q (q (q (w 0xa9c5ca816505ce 0x26c462c82610fc6 0x2443298823010e 0x6c3ff80031026) (w 0x17e02f8025102e 0x17e02f801b1649 0x205c32981130d19 0x51c318881b004a)) (q (w 0x6c3ff81690f3a 0x1fc5c7879c810f 0x206c012881700d6 0x205404387cf0c62) (w 0x17c049890d0c66 0x6c3ff80031026 0x208c38581aa811b 0x189c179898b0452))) (q (q (w 0x7843dc82f1103a 0x3dc075804d02f2 0x1f3c252808d02ca 0x206c3198815010e) (w 0x205c00d87ff0c62 0x17c049890d004a 0x3b2026c0031026 0x30140e582270de6)) (q (w 0x2064542823b1042 0x1edc543881d0bd2 0x10fc1dd89870e1e 0x278c38286ff02da) (w 0xdac270879d01ae 0x2434048855116ce 0x241c08f805f0126 0x1294001881302c2))))) (q (q (q (q (w 0x50c40a81370f9e 0x205c00d87ff009a 0x2244514087804a 0x205425280871036) (w 0x50c0af81610f9e 0x13408f8907026e 0x205c02f8093121a 0x1ffc0018813004a)) (q (w 0x1d4a001c01b0ca6 0xf74245402587ba 0x17e27f8a34809b 0x126c0c28afd1029) (w 0x20402383fb0452 0x26403182410012 0xe7c29585490406 0x16dc2d580450b62))) (q (q (w 0x204c235843f02b2 0x1e6424c83c508c2 0x1612022c3110e3e 0xbfc5f040639826) (w 0x1c0431887ff1386 0xf7440c89e50dea 0x18bc54f88150a7a 0x1184409843f02b2)) (q (w 0x208c188871f0f32 0x10942dc8b84810f 0x16dc043850b087e 0x564230881307ba) (w 0x22f418887990e3e 0x21c411881b1386 0x564230881307ba 0x22618887990e3e)))) (q (q (q (w 0x22ca046c0b907f5 0x6140cf87f101ba 0x50409e8b0f0016 0x1ffc17e849b023e) (w 0x2e7c4ba40918c66 0x14ac30a8549046a 0xe4c1ba8ad90b62 0x29bc3f1808d0122)) (q (w 0x11ac21f85b700d6 0x11cc3db84611026 0x1a9c0b587cf02e2 0xf142388089102a) (w 0x206c40c84ff0932 0x1c7c0ac8823010e 0x8fa046c3110f32 0x2461b2839314a6))) (q (q (w 0x22c428a822b00cd 0x1ce439986ad0d46 0x206427f85b70542 0x1c7c0ac80871036) (w 0x19e3ff83110f32 0x34c06e8b8b0fe1 0x1cac0d886848133 0x145428d834d1402)) (q (w 0x1c944c3855b039e 0x26421488f30df2 0x22e411c818304d6 0x1f8c3ff85fd0b32) (w 0x1142b7859300ce 0x206c27f80910c66 0x21c0b5881902b2 0x204c23987b7078a)))))) (q (q (q (q (w 0x1a9c38f843f0932 0x2342388089102a 0xc443cc8461170a 0x7f44718aee8133) (w 0x15244ba80371796 0x1f8c04c852b0c2a 0x1142b7859300ce 0x13fc04680910c66)) (q (w 0x16dc40c8b85067a 0x204c235843f02b2 0x21c40d847308c2 0x2054353816b02e2) (w 0x12641e284710112 0x16e4188871f0f32 0x16dc043850b08c2 0xc443cc871f02b2))) (q (q (w 0x3740b787b6808b 0x4a43e740678622 0x1c0424387ff010f 0x1fc4033842b0dea) (w 0x60c0f382190f0a 0x1f9c3188b9303f2 0x2a6c24e89e7072a 0xf742db804509f6)) (q (w 0x1e6438f8159102a 0x27643db40898622 0x263c21581010fe2 0x1a3c33e88e702aa) (w 0xbf448e87090e06 0x208c3e7812905fe 0x1c7c0ac83dd008a 0x23640a83110f32)))) (q (q (q (w 0x224192841916e6 0x2064196849d06f6 0x13ec26b85b71536 0x1c7c0ac8813008a) (w 0x232044c3110f32 0x25bc31887ff183e 0xf74033842b0dea 0x1e6438f8159102a)) (q (w 0x79445740918622 0xe541c8827d1726 0x184419285f913ce 0x11d43ff808d0832) (w 0x22404887f10c62 0x2064196849d09ae 0x5642db84fb1536 0x1e6438f80450622))) (w 0x2a7435340899026 0x5642db84fb0112 0x1e6438f80450622 0x113))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(1,63),(12,114910240563337),(13,516155),(14,109412682498185),(15,118761685377159),(18,38689869393186286123597850),(22,10035389090458142646279),(34,16913211521),(36,74961887142613322904313953),(38,12765664862997775466522),(40,138544975421531),(41,15906463915),(43,133605495619799),(44,16242204843),(45,13651113095330943262770),(46,9664471121),(47,284758551638698843234070356050),(48,9150688575523980214422),(49,307042983687456023622700843014),(51,1134978030436278295),(52,8486515705333084250312),(67,85768014356507),(68,9298217476723750174849),(73,118209782366271),(85,130869245464505973024653331),(87,1117015867252736089),(90,70730278001252019729522835),(98,5132066197011603266104679483474121),(102,4462655056206179551408873255616652),(103,13355960682153648021546),(104,968382784086392978),(108,1504261105521393734),(113,69823804974932690558115974),(129,9150666051479267508390),(130,126451555426367),(132,17833685210871661313736710),(133,132506252378321),(138,116010826260627),(140,101716571013289),(141,1508755908451713050),(165,34760417753075723381899278),(171,8597155634077878247562),(172,9298280541963080966258),(173,13577366650333239312401),(189,222104838832168),(196,31131758528153741401669642),(200,111829918476942290041921591),(202,930969599781064652067789275161),(203,9150620989088540393569),(204,1121523315976298665),(210,16912195675),(223,8523413684433464967302),(236,1040455772025577647),(241,118210855911559),(249,34759827421229969580310534),(262,3288653839),(272,1040432130981437511),(278,4612194984013112664081),(289,131953275027600),(290,616567288468577138173910843565),(299,15704219723),(300,1670885495037050906),(303,138548934877277),(305,118211594076249),(314,8523238036351483216022),(316,103916131229862),(317,69521204589670402100715667),(328,11437499272096421175318),(349,4427475311459307946008),(356,102814740267142),(359,136351858475160),(360,596758434119136656263451410584),(362,73148646198809848877400102),(363,124825575853866127322488891),(365,1414163272303001642),(366,1414163272303001626),(367,1414163272302936090),(368,1414162721943142426),(369,9298240005717674393659),(372,842273747109200022),(374,8080642278821190549639),(379,11585118260682304167978),(391,96768767614991),(392,16913268865),(394,131951059410991),(395,1135041812513841332),(398,186372858675272),(400,1121528813466951794),(404,842269348727013518),(409,1089999768187879590),(410,100957333674372041076719688),(412,128658296430691),(421,123159598211216),(427,96768768655499),(430,100953940049925980071526414),(432,871585959134110364018242748513),(435,3357685765020355543046),(440,826975986097646090927729082438),(441,136904768684149),(443,136903694131305),(446,13909362977973501091862),(447,8486488680434569994374),(461,1035927981128999055),(462,1089950282312196177),(464,93469629595694),(466,183623811153990),(467,1504246260973486094),(468,9335174029561080512725),(469,183623811153934),(470,183623811121166),(471,183623408467982),(483,132505379938449),(485,1121528812594897041),(495,132502963167313),(498,72544182901672624834076714),(499,34457559077345613054541842),(500,846853145309220565352855535686),(502,94909975052706117683920943),(504,119857237205085),(517,73148498570861897797746822),(520,8929174493463661822102),(521,1139547610493460696),(523,8264929560728911937686),(530,1540279456911474758),(531,1540279456911474710),(532,1540279456911376406),(533,1540278906820018198),(540,76171514199765411257778348),(552,1837521980254421017),(554,1103483625746530456),(558,968376736503939206),(563,3481903),(567,136903761952921),(570,9298280542513307295960),(573,83571004678233),(578,1558296054712647754),(579,1558296054712647706),(580,1558296054712582170),(581,1558295504352788506),(582,129204361674891),(583,133055739748507),(584,1103483076057931942),(585,102261762416683),(586,747680009636225049),(588,136904298930380),(592,1585337444088897613),(603,37480131907821365445066780),(604,1914089222441615402),(605,8486326530506415587462),(607,3099395317538511470598),(609,123709890822301),(616,1008927827197239452),(617,23287824446),(618,4685768987975352563346362665615494),(621,871585959133831136442225270871),(622,193522167455817),(623,38689869460746877603864623),(624,1558304301117038618),(625,7708172398800220013494626989596701),(627,11621863147636018077725),(629,72544146400066922349977750),(630,1585337444088905816),(631,1585337444088905808),(632,1585337444088873040),(633,36574286124867379909812249),(643,886434589406704404525478527023),(654,8929264587446643253417),(658,34760233285631686878838810),(664,727942899128487870845396770822),(667,4665494015986939883271586692956306),(668,648596970684858415),(669,891425031574052344718489354278),(671,9298244509318174744777),(674,127008760971369),(679,8043483056850581823569),(683,63145347830456800377835441619514777626),(692,16106922065),(694,1062978719843696715),(702,846824135148410040490903928854),(703,123617277286611945135743031),(704,63140926257732844179407098236942032968),(705,833266547585925262),(708,4949432886693967323635782427803794),(710,9150404784419448447030),(720,8486326530506415587471),(732,9187564043226314383574),(733,623997044324487282064853745838),(740,37782879880570133010530333),(741,1049465171511795922),(744,8966158076143683952815),(745,76171514204273961841918163),(746,12323470003356264169486),(753,102814606057614),(754,11437733490063571353655),(757,264946674421225919051377008654),(765,41377130308686512619962435602451169432),(768,1558374128561045530),(769,968374536943911051),(777,1094475326510383247),(783,1121523865061097589),(801,9187573055923462873297),(808,1094477526070509718),(811,28992077886),(818,213856219643910),(819,9298280542513307254996),(820,213308745809960),(821,76473708761179823500034248),(822,120410952851598),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,3099395317540793450536),(828,3481969),(829,1925244),(830,3547451),(831,14564253847),(833,3547409),(834,216057524879400),(836,3547417),(837,3186971),(840,220455571390504),(841,3187015),(842,3252597),(843,218258695880776),(845,34760565385583354886971479),(846,3350823),(848,17531121683048928624328710),(849,3449191),(851,123709890977992),(852,38689426536200734379425806),(853,2744623),(854,3547439),(856,1121528812863414441),(858,27717009470),(864,3547447),(865,13356356998920520818735),(867,4722884429816101527578),(868,9335174030110903509197),(871,9529679895),(872,127006881923177),(873,136351656902713),(874,94905289007684416478355482),(875,968375087236817043),(877,563003285842886718),(878,224306009833544),(879,1040432681274720431),(881,128657693294795),(884,3481935),(885,3514703),(887,4612231017210124419128),(888,123709622509772),(891,11437526291494759424041),(893,3514711),(895,3383643),(896,3416411),(899,3514715),(902,12322906983029065572432),(906,193521630584924),(907,3948017612972844777486),(911,16913399937),(913,2941263),(914,3481959),(918,2434173912501107104681488659439663),(920,13577366650333239574576),(922,3948044635120968810538),(927,34760602292582301121052759),(928,37480832969660159670714408),(929,4612231017210392854588),(931,826976288808747869547623153681),(932,14630608971),(933,1135030266030686301),(934,8892375597952793968813),(935,9298280542513306992820),(936,576514084792107070),(938,4722848418613416312894),(943,11585118278274758623261),(947,1532018),(950,309521584070576447955929595929),(951,85770296074299),(952,27717009467),(953,309521584070549424160954171448),(955,576514084792041534),(956,16644964481),(958,1040449723772100783),(959,1121530463808970968),(961,74960116115567355374223382),(962,1121515066753458342),(963,4722875446806303858705),(964,16107184225),(965,15200693646216236204092),(966,28186771518),(967,28455206974),(968,38689869442725882091987006),(969,36573880323514957748928556),(971,9297861653862831333457),(972,16913465473),(980,118211593576471),(981,73148646203360735290384559),(983,515043206896254624415253381260),(997,111829881547431942942285874),(1000,7895909108658951888924),(1005,9298244509318174343337),(1012,972895731307700371),(1013,8486470648443270512787),(1014,37783396492986988307562525),(1024,8265105217604838694970),(1029,7932924208295196278922),(1046,4722645736836559159318),(1047,38690090731581227435180057),(1048,27918336062),(1058,28723642430),(1061,35063091961364546388115530),(1067,15090940898555117887506),(1072,9150566911255912357917),(1073,576493191252230170),(1074,1504258905759424519),(1075,183624683593798),(1076,12323397936965328486480),(1077,95667176218673),(1078,14832836817),(1079,828762948898177171),(1080,4612122917624525439038),(1081,986407080079843475),(1082,3449209),(1083,9187564034978970435768),(1084,75264524642109965081100456),(1085,9187523502031762817175),(1086,111229698818183583327068231),(1088,8486484121854260568154),(1089,4612172460518827057181),(1090,576514084523606078),(1091,38689020838445948128845853),(1092,132505110683697),(1093,1008926170479853643),(1094,4612194984016132833342),(1095,38689869460746876463071270),(1096,4722888963654916128830),(1097,4722911475605067776056),(1098,8855486620552029077654),(1099,4612194984013313998865),(1100,544988887132012606),(1101,544988887400448062),(1102,9150666051479267909830),(1103,136351858401432),(1104,3023183),(1106,91277699689437103546294314),(1107,233104854622267),(1108,4722848401019082522671),(1109,74962256293718160435437736),(1110,4612194984014522073136),(1112,11142315338119512449038),(1114,118209782169742),(1115,1008927826593251472),(1116,132506722082992),(1117,118211527385238),(1119,126457864577158),(1120,131955691233424),(1121,1121520016703504534),(1122,1139543212648366288),(1123,1121528814205984944),(1124,1044962122311065775),(1125,8338468814851498491950),(1126,4722803382066648408093),(1127,96217066496134),(1128,1135037413930541228),(1129,3514721),(1130,3449143),(1132,8929061901823307538601),(1133,3416379),(1134,1035946121862627411),(1135,7505387856700126030729720984199195),(1136,139103322218696),(1137,14698111110),(1138,31435871735624144177905702),(1139,3449175),(1141,2596457950851484363688857282224150),(1142,4722830383871055749134),(1143,15975159617400802164750),(1146,1040432131183337622),(1147,4722645732437975711782),(1148,3416445),(1149,842269349062525062),(1150,38690090848697359949873208),(1151,120406590734470),(1152,213310893555784),(1153,12322934004627232448526),(1154,5111781311527983705351631355232316),(1155,12550627462),(1156,96217603424395),(1157,102816082477195),(1158,12215238719),(1159,18136064262251954405949466),(1162,3383631),(1163,12483739711),(1165,968374535333232778),(1167,103371644061172647422779414),(1168,76473745672688418151997656),(1169,9335174030110500782264),(1170,1139547611231748312),(1171,4722929486155286560797),(1172,16644833409),(1173,233651187531790),(1175,576522881220673598),(1176,1044962120432017583),(1177,1040432130981970062),(1178,8929260079443331440723),(1179,133055537406035),(1180,12550070355),(1181,5111783787408689496971626852049096),(1182,13208413754460270542886),(1183,8634085096041432768608),(1184,12765709902292852490266),(1185,9187564043223428407462),(1186,1139543210836074669),(1187,9150670557827942449320),(1188,11437499272096421175334),(1190,96768431890447),(1191,132505715417264),(1192,8486321992267675230262),(1193,13356005721448725102666),(1194,3449203),(1195,3383667),(1197,1053944579802652841),(1198,833263249520951440),(1199,41376927422658410936198717563786805270),(1200,1932092624492609558),(1201,14429642890),(1202,1040455773099180166),(1203,1121528813870252208),(1204,1918659564040838266886),(1206,13208332681418425950255),(1207,3416435),(1209,91277847263391892178780174),(1211,35063091988392191936053318),(1212,9335174030110903435477),(1213,287236849679589296934451019839),(1214,13651153631026661179442),(1215,118761685573767),(1216,1121528813870252205),(1217,9187564045425672847533),(1218,1117027414004408500),(1219,3481963),(1220,103915594293390),(1221,96218677321870),(1222,8265123232005697019962),(1223,11585073225236054728730),(1224,13355929156955450859567),(1225,3416427),(1226,1085463729074946187),(1227,35063092006408789468790858),(1228,1139544860908814445),(1229,1085497268072218825),(1230,34760417753075723381850126),(1231,108208048306936699987705926),(1232,4722848400468722704410),(1233,136905573990505),(1234,136349642858551),(1236,9298244509318241820880),(1237,1035946125889290374),(1238,599232499111769452597506064552),(1241,1121530463808970936),(1242,34760417753075723381850138),(1243,69519950030907412308934790),(1244,9298244509318241714380),(1246,138546586230899),(1247,1085494518957400233),(1250,8389369947),(1254,9187577559523492823249),(1256,1035946675981140168),(1257,1253404),(1259,118761685926023),(1260,1121530462130856089),(1263,1121520017039089872),(1264,8486331036855090659496),(1266,12618090917005437370455),(1267,130307229155533),(1268,13208413754460270772294),(1269,824256049930616982),(1271,1121523315976634537),(1272,1040455771153162409),(1274,1044962122311319752),(1276,9187514500331140169928),(1281,12483674175),(1282,1121528814205984976),(1283,6420160574466575908998),(1285,9187573055923462799573),(1286,100615448510598),(1287,12282159242),(1289,12618090910408166268950),(1290,127558852591655),(1291,127000640020519),(1292,981886983818403975),(1294,93694038682141518159069203),(1295,76171514199766513923891408),(1296,1878060425422848074),(1297,118761685434439),(1298,9187573055923462873301),(1299,1508769654561849426),(1301,4243161010154053894150),(1303,1085496714558021774),(1306,264950604278852041718247383122),(1308,1040455770549117063),(1309,127558852501670),(1310,73448995856160252103032966),(1312,136901546647641),(1313,4381495706021261461097490666356870),(1315,9187564043226314358984),(1316,118761685434451),(1317,1504258906229702670),(1318,111834825765742652951044146),(1323,118761685926041),(1324,139103053611165),(1325,1666456664415027250),(1326,114852675792881974466011165),(1327,8929206035155875692742),(1328,1085494518957547718),(1329,1085494518957662409),(1330,1121523315976626377),(1331,12618090910408166268998),(1332,132506990485703),(1335,9664061455),(1336,1085491220020134100),(1338,1630361895557636173),(1339,8633913987295756763182),(1340,828762948495360138),(1341,128457260727661745998151750),(1342,1040450275608019079),(1343,747786514375139103323181146126),(1344,1089990971021205705),(1345,8929264583050610270409),(1346,132502896590993),(1347,127008090284167),(1348,8560329705972183711912),(1349,8929061901822569136274),(1350,1089998115900416135),(1351,1121523315238314134),(1353,136905572950073),(1354,9187564032779745624237),(1355,136903762043084),(1356,1044962122311344342),(1357,76171514204273961841959128),(1358,9298280542513911234761),(1360,1139547610493149365),(1361,1135044011537080521),(1364,127008760193063),(1368,9335174030111171870889),(1373,132506990280785),(1374,75264192600716640590938286),(1375,9187573052624927908041),(1378,9187564044322335940742),(1379,921139219441970303187357958226),(1380,1139547611365736648),(1381,1837537373954220104),(1383,118207566995527),(1384,13208413748962376736809),(1386,6863017558368784269427),(1387,1085495067505270953),(1389,1044962122311319761),(1390,1121530463137759433),(1392,1089990971155439762),(1395,3247018815225808371782),(1396,111225898316026437949849648),(1397,1058444880224018600),(1398,15089702393262884872232),(1400,1139547609419407541),(1402,9335174027911947329752),(1403,2974031),(1404,1121528813870399686),(1405,9187582063123053093072),(1407,1842038771873669164),(1408,8929061902373466046630),(1409,12322888965331752198158),(1410,1049431081818857606),(1413,1085463729074946190),(1414,74962293209700666021634215),(1415,8633913992245169733770),(1416,8633913992795529773222),(1417,1044962122311000233),(1418,1085496716772638891),(1419,1630361895557619754),(1420,128106460790951),(1421,1630362445917298730),(1422,1040428282691272873),(1424,193521630584920),(1425,1634898480936575074),(1426,2072634),(1428,1914089222441812010),(1429,9335169526511208620205),(1430,1040432681274704047),(1431,98416425255046),(1432,114852675792886373519163437),(1434,1040432681274695830),(1435,1085495065357689003),(1436,599232499111764944048062873734),(1437,1878064824006098994),(1439,623997044324487282614945054891),(1442,9187577545776375971992),(1443,1035946125889290383),(1444,599232499111764944048062873743),(1445,118207567044679),(1446,127008760782983),(1448,963870386017198219),(1449,100615649869962),(1450,101167352037514),(1451,8486511180284925698087),(1452,1121528813870399654),(1453,1121528814205796553),(1454,12765583798204147130397),(1455,13577380161131920097297),(1456,1135026959375073342),(1457,1040455771018895529),(1462,842272098110234792),(1464,1085463729074913426),(1467,9298244509318241452204),(1468,100616522227758),(1469,11745247375),(1471,73146875099735434166681735),(1472,1925234),(1473,129201005863029),(1474,15436791879),(1476,10067492891),(1477,1121523862846480534),(1478,6862977020473640075402),(1483,921139219441970303187357696050),(1486,130304208887976),(1488,14314948153214964662301),(1490,16980525283),(1491,2072682),(1492,8486335539904828006570),(1493,9335174027362191507637),(1494,8966153565944704819334),(1497,1085497259615461425),(1498,118209245298823),(1499,13208386729564038815782),(1500,599232500292505206097327055048),(1501,75264635254997872939532440),(1504,13355929156955920621615),(1505,15200693639618360639505),(1506,9335151509361906786461),(1508,1117024664621293736),(1509,891813343278465159),(1512,9664602193),(1513,1121528813869506649),(1514,1187936),(1517,8744810635517526139046),(1518,990912328102002771),(1519,123709554401361),(1520,1843228),(1521,2072666),(1523,114852565094406981922807837),(1526,1139544861981777981),(1528,16980459747),(1529,8929061902373466005673),(1530,76170370235846239772459062),(1533,13208332681419566800943),(1534,1121528813870096557),(1537,1035907085978312785),(1539,981863890114265169),(1541,70126220951324129169359015),(1543,11142481972954992599078),(1544,12323479010009252814928),(1547,1121528813870317752),(1550,111829881506892948957519927),(1553,9187573055923462537397),(1554,1824007880823758854),(1556,98967926169768),(1557,108203104088588605979025455),(1563,8486186877131357364311),(1564,9298122867041077305433),(1565,65289853522526062416937096),(1568,12322934004626560786446),(1570,8486484144393913065499),(1571,842273747645841542),(1575,1932103070188789786),(1579,13208620921142909927527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526919 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ec0448a9d0985 0x11418881590b6e 0x206a044c7990e3e 0x1a9c40a83dd00be) (w 0x204c4d4852b0a8e 0x13ec54d8819093a 0x11418881590b6e 0x22604487990e3e)) (q (w 0x564046c5b708e9 0x1c7c18880450f32 0x3045e588ce8123 0x170c0b082490b42) (w 0xafc2eb83170836 0x1ac430e86170032 0x10ac06980670fe2 0x1b94373896f11ce))) (q (q (w 0x206419e832d1496 0x204c3cc81590b6e 0x1c7c08583c90762 0x66188804500d6) (w 0x8d404cc2150fc5 0x60c2c585ad0456 0xc9c29381850376 0x1d5c35686e9075a)) (q (w 0x27d427e85bf0eb6 0x1dfc2eb85f30c3a 0x1e640ac86530032 0x42c1e483b1008a) (w 0x1ac188871f0112 0x2e631788148033 0x1c7c0ac801907ba 0x6640983110f32)))) (q (q (q (w 0xaa430880b10839 0x1fc415384111516 0x5642db84f700ce 0x1c7c08580450f32) (w 0x18c421580d30622 0x614317881507ba 0x1b9c47386a30a32 0x14f440c832d1496)) (q (w 0x56403580190a56 0x2241d888130f32 0x10aa00cc3110e3e 0x1c0447384870d9e) (w 0xa42060c6e50dce 0x1bd4360896f149a 0x19c128842b0dfa 0xc443cc871f02b2))) (q (q (w 0x28bc0c14067808a 0x186c2f989ad01af 0x3b63588631182e 0x29bc1d681a50181) (w 0x3b415f80d70fc6 0x16dc03387f10d62 0x2241e6810b0762 0x18c43ff80450032)) (q (w 0x204c317881507ba 0xc443cc871f02b2 0x8ac53788ee80cf 0x16fc2d687e30eb6) (w 0x15840c281bb01ae 0x149c2eb85f309fa 0x14f43bf89f5182e 0x19c193832d1032))))) (q (q (q (q (w 0x64317881507ba 0x1143cc81590ca6 0x42c1e483cd1026 0x66188871f0112) (w 0xc9c1968af91031 0x204c3cc871f00cf 0x1ffc361849a8183 0x2054154863302be)) (q (w 0x16fc2e083dd0492 0x24430b85d7081e 0x146c29587f1030a 0x11427f851517f6) (w 0x264c40d810b1026 0x1b9c35186e512de 0x6428580c1075a 0x29bc3cc81590b6e))) (q (q (w 0xec4188871f079a 0x2dc40c140918112 0x6143f882a9016a 0x170428d824904a2) (w 0x1b94373896f0d46 0x206c27f80c1078a 0x103c2f985d708ea 0x1ffc08580450c2e)) (q (w 0x2443f1863312b6 0x642858a471032 0x2241e481590b6e 0x2d638f87990622) (w 0x60c11a8b371615 0x256c05a83ad00d6 0x1f8c06083b10c66 0x142c52388190122)))) (q (q (q (w 0xf240ac85b70032 0x1e6402286170be6 0xc4438f80890216 0xf7451380d8816b) (w 0x185c2eb80b5102a 0x3041d88813008a 0x142c523881909fe 0x206c04483c90b6e)) (q (w 0x1e6438f81590032 0xa7447f40b58622 0x6144a487f1033e 0x1ac31982270ffe) (w 0x1bac06c83ad102a 0x145439487270d82 0x1f8c05a852b0b52 0x3041d882ab0122))) (q (q (w 0x142c523881909fe 0x206c04483c90b6e 0x1e6438f81590032 0x29e43f840918622) (w 0x126c12881db027a 0xd943ff87e30306 0x17043198a6f129a 0x25bc40a83ad074a)) (q (w 0x1c9c39083dd0dd6 0x10642f9851512ee 0x14ac2a485a90bae 0x24430e88770c36) (w 0x304523881909fe 0xf141d88813008a 0xf343ce810b0792 0x5642db850b0112)))))) (q (q (q (q (q (w 0x206c18887990e3e 0x23ec31a40198032 0x1f8c113894d12fe 0x5642db806b14de) (w 0xfbc1f583cd0f3a 0x42c20786170b52 0x1143cc80190622 0x62435040898e3e)) (q (w 0x7c4053826f0662 0x145428b88df007e 0x2c5c2ac85bf0b8a 0x264c4b786a30916) (w 0x13fc37286e70e02 0x2241d5409186d6 0xec42a8836b0122 0xfac40a83d31032))) (q (q (w 0x27e420786170a56 0x42c0ac85b7153a 0x1e6400c83110e3e 0x2d4c0ab4089808a) (w 0x794113816b028a 0x1ac537894d0fc6 0x16a41f783cd0f3a 0x103c1f586310c2e)) (q (w 0x16dc54e810b13f2 0x1e64022801902b2 0x22440d83110e3e 0x7940ab8226814f) (w 0x15b205acba916f6 0x1ba410b83ab0396 0x63c4a486bd08ce 0x14dc3f880b50fc6)))) (q (q (q (w 0x20641d8865302d6 0x16a443b82ab07de 0xfac31887ff0c2e 0x42c4fc840f139a) (w 0x16dc54e8509078a 0x1e64022801902b2 0x22440d83110e3e 0x3e42fd4089814e)) (q (w 0x305c2f98437021e 0x16dc044877f0ba6 0x1e64022801902b2 0x226188871f0216) (w 0x2a74044893b09f5 0x5642db80450032 0x66188871f0f32 0x1fc2022c789102d))) (q (q (w 0x206440d881f0e5a 0x62053c7e30113 0x261432740b58c4e 0x9043108181128a) (w 0x16440fd864e8183 0x251413f818281af 0x256c05340ed8032 0x62053c2ab0ffe)) (q (w 0x4a45f041018c42 0x6406085b0820f 0x3063bc85ab0a82 0x27942b78a7b0df1) (w 0x44627f832d0e7e 0x13a434b83b90f45 0xb64270848b0806 0x1a540c1826b172e))))) (q (q (q (q (w 0x1f8c39e823b046a 0x2c5c0e781d30b0a 0x1c1c4c9896f01b2 0x145439387210dd6) (w 0x24a42fe80190c6e 0x13fc1b580450b32 0xf8c12a85248227 0x7540e780628247)) (q (w 0xb7c5f684e080c7 0x1cdc33e8707024f 0x48c0318b170e72 0x16fa097c36b0c6e) (w 0x1ccc39a89550812 0x18c4808b1707b2 0x4bc096812b0cca 0x18dc089832b0662))) (q (q (w 0x13fc02285990032 0x2b1c204899680c7 0x1564399895508fe 0x4b40ea8126825f) (w 0x48e0958122824f 0xf64245812f0909 0x48c33887650dba 0x145400b832b024e)) (q (w 0x19f435187070a2e 0x156439c87330e6e 0x14ac307854900c6 0xe042c785b10b56) (w 0x13fc0888813152e 0x11421f80190c6e 0x5e1b589290bfa 0x5c031c621103d)))) (q (q (q (w 0x206c3128019102a 0x6431180191032 0x2a6200bc019164a 0x23142c78a9717e2) (w 0x6400b853d140a 0x205200bc0451252 0x188c312881b0bd6 0x1ffc091c0190ca6)) (q (w 0x5c11583b1016a 0x207c0a58814824f 0x231c31086251032 0xec402289290032) (w 0x264c4c88b248257 0x20541b583ab0dca 0x64311881b0762 0x116c409812b0ade))) (q (q (w 0x10fc0938929078e 0x643128017008a 0x4b631280188257 0x4be327860f1171) (w 0x74c1d58af70abd 0x188c40d84ff06d6 0x205431380190ffe 0x207c4638819025a)) (q (w 0x4ac1e78621072e 0x1144948019024e 0x49e00b83590762 0x207c1ee806715cd) (w 0x204c1d8843f0c42 0x20541b5892908b6 0x188c40d83c70c4a 0x19e0228019002e))))))) (q (q (q (q (q (q (w 0x188c03381010a15 0x640938a6f00cf 0x19e0338018824f 0x2eac095c2350305) (w 0x6429e88c70332 0x60a09fc0451252 0x16a411a82391756 0x52602289290032)) (q (w 0x6141d587230a2d 0x26240a9c22300d6 0x54c112415581ae 0x2c5c591835682a7) (w 0x5540a981cb03da 0x189427f881506d6 0x183c31180b51036 0x52409785ad0a56))) (q (q (w 0x207c5d2813f1032 0x19c1e78621072e 0x21b41ac81270fc6 0x24a402280170762) (w 0xc3c1d540178032 0x1cdc35186eb0a2e 0xdac27f8b170e66 0x19c0e5815280cf)) (q (w 0x5a033c36b09fe 0x3743f8412789f2 0x41c592412f8f6e 0x1bd4380848b02a7) (w 0x207c1ee881b06d6 0x205422c88130202 0x5c00c86230c4a 0x83c444899082ab)))) (q (q (q (w 0x1c2438286ad130e 0x1ffc08381d30916 0x6140d087e30c4e 0x206409783270a52) (w 0x5544f28a1314ce 0x40440f850b07ba 0x206c312881506d6 0x116423686231026)) (q (w 0x5c21f80190ca6 0x5c40604155824e 0x30609380170416 0x9e432782830921) (w 0x7c416f41578342 0xc9c1d7415983ee 0x1b2c0c286e90a52 0x586128898f121e))) (q (q (w 0x1bfc045815109c1 0x182c3ba87690d06 0x193c3a085d7005e 0x18dc0b082f303ee) (w 0x30c055418986d6 0x19943ba80d507c6 0x16142eb873b0c16 0x18dc17981f70c9e)) (q (w 0x10c402789088157 0x30e2948b0f0452 0x1b4055890f030a 0x9440c4806b00e2) (w 0x20843db87cf0fe2 0x5ac0b784790da6 0x206c3ff8599087e 0x266c19283810a56))))) (q (q (q (q (w 0x8d40c1826b02aa 0x8ec3ce85ab0386 0x49c00c85b10456 0x1ac061406d802e) (w 0x9444878161030a 0x25a4017810c80e3 0xb840a780d503aa 0x19f416b80010522)) (q (w 0x1dd43b486890d82 0xbe432785d70c16 0x5ac3e7807105e6 0x20843db87f104a2) (w 0x1ffc00b843f0032 0x11e4369881b06d6 0x266c19283810a56 0x8d40c1826b02aa))) (q (q (w 0x8ec3ce85ab0386 0x5bc03681270b62 0x1f8c11a818302ae 0x16c42d581c30182) (w 0x188c31288150c4e 0x600b81270032 0xc94378835f1531 0x163c083800080db)) (q (w 0x55400b806d098a 0x189440a86270ffe 0x44440940018032 0x4335845f1032) (w 0x189440d850b102a 0x49c21f80190c46 0x600b881f02aa 0x1fe2036c0170932)))) (q (q (q (w 0x61433e8279131e 0x1f6447286fd0252 0x4441ee89e51012 0xc1c40a832d05e6) (w 0x251440c81830032 0x14ac0e1860f0c9e 0x13142c785b10b56 0x204c285806d0b72)) (q (w 0x118431386230c4a 0x10fc00c881f0002 0x29ba000c127002e 0x1884000406d82e2) (w 0x74c1f240018032 0x194c0b880b50ffe 0x1c60008551002e 0x5c055c1530031))) (q (q (w 0x109c37a87010916 0x40440f83dd087e 0x1de4230881306d6 0x2e22060c001002e) (w 0x30e4ce89b500d6 0x206409784eb1531 0x142c06080d30186 0x204c21f8101103e)) (q (w 0x5c3bc847308c2 0x61b585510002 0x1f8a00bc0b50ffd 0x645f1800100e2) (w 0x1c631180188003 0x303a000c0011036 0x15400540b58ca6 0x275c078816302be)))))) (q (q (q (q (q (w 0x122c0e583d3086e 0x1b9433e870105c2 0x206c1b580d90dda 0x1ffc09482510c46) (w 0x1f3c1d888150032 0x297c193881f02d6 0x4b454083250732 0x11427d81711182)) (q (w 0x6431086270002 0x15c06240558fe2 0x400c88e10982 0x3063bc812d008a) (w 0x2fc05e84d50681 0x18841fe80070012 0x230421d88bb086e 0x13ec02a817101f2))) (q (q (w 0x11400080190182 0x189c5464055825a 0x3061a8833f067a 0x30e00c86230665) (w 0x29bc05a86ab0755 0x6140d087e310d6 0x188c40d836b0186 0x2d63ce83bf0032)) (q (w 0xf7438684ff144d 0x30c1bb80908187 0x2064038881b0e1a 0x1e741df87790002) (w 0x204c40f83dd103a 0x30e096881500aa 0x6427d80c10169 0x205440e80450002)))) (q (q (q (w 0x23243f140b5825a 0x238438b854314de 0x206c28580b5093a 0x1143bc80190c46) (w 0xf7440e879d077e 0x4b440a8813103e 0x23842a18412816b 0x1143bc80010032)) (q (w 0x4a412c81908183 0xf742eb86270ffe 0xdac022816b0f9e 0x207c3f886231036) (w 0x31609688150032 0x5bc0628b450c9d 0x6406180b50182 0x204c02287790002))) (q (q (w 0x191430b405580aa 0x6427d83d10a86 0x402289e70ef2 0x23843258adc816b) (w 0x1de40008019016a 0x191400c40b5808a 0xd6c32484fa8183 0xea419280c10c2e)) (q (w 0x6402a89e7016a 0x188402287790002 0x15602281710032 0x4b400c86230dc5) (w 0x188c1bc40b580aa 0x13ec02a838f025a 0x640008045016a 0x1560b782ca808b))))) (q (q (q (q (w 0xb4205ac0db06cd 0x172c30b40c18c96 0x2af2062c77f0187 0x29c44e8853d027e) (w 0x17bc322864714d2 0x421a8019018a 0x3645ef84e0821b 0x1af435f86e90e0e)) (q (w 0x1ffc40d86d30522 0x3e408689290fe2 0x295c21b832701a6 0x188c409850b086a) (w 0x11400080190c4e 0x4461ee85b707a6 0x302055c0ab1251 0x248c0858a710c22))) (q (q (w 0x642f785f10002 0x400c89231776 0x31432380188183 0x142c08641278002) (w 0x10dc07c80190c46 0xf7408880ab1026 0xf4c02280010b6e 0x43603180188157)) (q (w 0x2f8c00c40ab8156 0x17bc30b40ab8156 0x24a400084128223 0xf1c537413f8032) (w 0x1ffc40d85ef0bd6 0x1f8c31386230c2e 0x16b41d8822b0292 0x64329813f0b56)))) (q (q (q (w 0x205449480450002 0x2ee41fb413f825a 0x2241f78536829f 0x1c3418487e31026) (w 0xec42d4818300ce 0x193c15580ed04fe 0x53c19185ef10ee 0x188c3ff881b0122)) (q (w 0x2ac2cc80010c4e 0x14ac09688150bfa 0x14f440c85490a8e 0x188440f8045027e) (w 0x53a033c0191252 0x14f4033840d0c42 0x400c813f0a8e 0x19e0968929008a))) (q (q (w 0x145424583311849 0x179c35187070ec6 0x15644cb87330e6e 0x1ffc080881f09fe) (w 0x2064200826b0c4e 0x152429e83250306 0x6431b852b0a8e 0xdac49485fd008a)) (q (w 0xdcc4cb40899036 0x249440f836b09fe 0x3b600c89290002 0x1484192833707ed) (w 0x142c076881912f2 0x161c40d8089124a 0x19c2b785910b1e 0x2ac02280010032)))))))) (q (q (q (q (q (q (q (w 0x19e09688151252 0x5a044c6450efd 0xec440a881b0bd6 0x8d43f18a6f0456) (w 0x14f430e81c10306 0x194c463877f0be2 0x4b40448a05078e 0x400c892912f2)) (q (w 0x5e00c8623008a 0x14540898a210e41 0x1c341968a350712 0x14ac2e580911026) (w 0x189c2d585b10ffe 0xdac05580010032 0x1c440d84ff102a 0x19c08680171032))) (q (q (w 0x204a044c045025a 0x14ac2e580910e1a 0x48a048c8190002 0x17bc3f183cb14de) (w 0x185c11581490306 0x1ffc04885ad1756 0x11400080190c4e 0x2ac04483b11252)) (q (w 0x5c038881b102a 0x2260968067021a 0x6431380a70c39 0x1ac449485fd0002) (w 0x166400080890a92 0x4342db801700e2 0x17a044c0451252 0x212c40985d71346)))) (q (q (q (w 0x13fc044849d024e 0x4038881b06d6 0x5c40c88150156 0x4b44948067021a) (w 0x3144094071808a 0x1ccc3518515065a 0x265c2ac852b0bae 0x206c1b584ff01da)) (q (w 0x2064038856f0b0e 0x2054033810d002e 0x400c8929025a 0x13ea00bc0ab008a) (w 0x19e2a385a511c2 0x1140338af514e1 0x44400b80190002 0x4022801700ce))) (q (q (w 0x44453840678032 0x402280170c8e 0x1c600086170032 0x1072044c10b1409) (w 0x24629b80c907fe 0x1c34525894d0f41 0xcb428a87270dd6 0x46c1ae40a789fe)) (q (w 0x20d4094894d06d6 0x29c3eb87a5100e 0x122c05a842a814f 0x1b9c225870111ce) (w 0x2534525814b0dca 0x1f044048129065a 0x1f6441b884d0f4e 0x2843f48813014e))))) (q (q (q (q (w 0x30418580d70122 0x1004313862504fe 0x193c0b783b10b52 0x238427d8a710c46) (w 0x16dc0b5861b02e2 0x248429e85470a56 0x5c190806700e2 0x6400080450156)) (q (w 0x14ac02f881280cf 0x29a42d5881914be 0x192447084f71336 0x4055849d0982) (w 0x189440a86231036 0x11400c8621103e 0x4bc14a4045802e 0x17e32987f10da6))) (q (q (w 0x17c3d5806d0fc5 0xcb440c8529030a 0x1884285816f1026 0xc9c1d587090d82) (w 0x11427d83b101b2 0xdac24587050dd2 0x205431387ff020e 0x2ac00b80010c4a)) (q (w 0x19c00c86231036 0x1fc4369829080bf 0x17c21d80d301f2 0x13ec1d880d9064e) (w 0x1c1436086e9008a 0x41c1b5848b0e12 0x1ffc40d8815103e 0x189c31186250c42)))) (q (q (q (w 0x2ac00b806702de 0x142a000c0010032 0x152449289ef1562 0x664bc8088802f) (w 0x21425d80bb02c9 0x1160778009000e 0x29fc40388ed0fdd 0x19e1ee848680bf)) (q (w 0x2a2a036c3dd0855 0x1e32038c00701ea 0x1e3a042c5c112aa 0x1bec21540898cf2) (w 0x29e59d88308123 0x1e3a055c6e90f1d 0x128c27640b58972 0x185c22a861c8177))) (q (q (w 0x3164c3878e8183 0x15c432d86b50f15 0x35e1dd88ac8193 0x3b6112839b0445) (w 0x40628b87250f1d 0x122a083c0010d69 0x4361b58b170b7a 0x1dda05ac36b0169)) (q (w 0x24dc30041138946 0x110422286dc8237 0x49e055870c8247 0x4b632e84b10eed) (w 0x211209fc9b70451 0x1a20a4c32d12c2 0x121a034c9df08c2 0x2d34499414b9492)))))) (q (q (q (q (q (w 0x8a403d824682a7 0x10fc4cf407b86ae 0x316062855e82ab 0x55e0be8591128d) (w 0x21120afc25110c5 0x13fc04241618cb6 0x58e49f8840810b 0x1b20c4c4490f29)) (q (w 0x2242d1406d865a 0x67e07a8c468113 0x16e41d805b106d 0x6963d281490f3d) (w 0x6ae00080031089 0x4140a441c592c2 0x41640c881f0002 0x16e2e183dd00b5))) (q (q (w 0x20c20ebc6fb123d 0x175c02d896f0006 0x79e13082490002 0x79c30d843f0209) (w 0x984069829b1032 0x144b28261103e 0xa7c0cf80f90a16 0x18c407c881304c2)) (q (w 0x103c1fe41058c66 0x206a0cfcae10c36 0x42ce88230ae2 0x7c6321898083cf) (w 0x308a0fbc3bf0759 0x2d345c641fb857e 0x7f60d08965000a 0x10544a7810b08ed)))) (q (q (q (w 0x80e4d98c1712ce 0x84634286af0461 0xa9a118c0dd0851 0x1f2c40a423f820a) (w 0x206c40c8813103e 0x2064042881e84b3 0x13b2042c0011036 0x8fc1514261888e)) (q (w 0x9962a485b2847f 0x2652133c00706fd 0xc6445241db83b6 0x2ee32e80ba84db) (w 0x1722024c6610091 0x11ac088426f8956 0x65632c81948223 0x65a13cc00305a9))) (q (q (w 0x196447541978002 0x2fe05f827a84ff 0x21213dc65d124d 0x43c140858006) (w 0x1262fe80488517 0x9e2149c65f11f9 0xc6435442798002 0x9160c082448537)) (q (w 0x1faa14ec663125d 0xc14540f381e6 0x2a1c19d889c8517 0xa862e68434853f) (w 0x14a215cc2fb1661 0x4b43e842d180b2 0x310216ac8851872 0x58c08042d78156))))) (q (q (q (q (w 0x1d42080c841108e 0x24d20b1c8850f2e 0x16e053896f00b6 0x112461c84a30f75) (w 0xb6620f84f109de 0x69e0d381b90fb5 0xb9e58981c31639 0x2c3a17fc1b913d5)) (q (w 0x14440a43018346 0x4ae11c812a80a3 0x72183c32d0849 0x305a00ec09f02e6) (w 0x111c3db8821021e 0x1872087c43f0892 0x8e413241738932 0xc2e1b1811c84cb))) (q (q (w 0xc361d2838506e1 0x2b2a03dc1e500f5 0xc3e27684f1076e 0xc462d586491351) (w 0x152a189c2510fd9 0x207218cc35b0b52 0x43c786790b46 0xc6e48b80c10a56)) (q (w 0xc64308877d03f9 0x25ec40341fd82fa 0x6c4048803101a 0x1e3c3748c108633) (w 0x27e418cc8130632 0xc6c0fe88c9029e 0x8ac000824302de 0x18942eb862702fa)))) (q (q (q (w 0xc7c04e83b10a16 0x188432783230bee 0x81431184fb0302 0x2b245e441fd8402) (w 0x230218dc17d06b6 0x5ca190c4fb013a 0x60419085f700aa 0x7f418d862102fa)) (q (w 0x804102864f09f6 0xc94540831880ab 0x5ce00083b10bae 0x207440c8ae91041) (w 0x23040b943198002 0xc6c02a82431192 0x1894327862703fa 0x27431086230a16))) (q (q (w 0x156100820509f6 0xb4c4d68a6f00bd 0x60432b86ad02de 0x1f8c0008a0302fa) (w 0x2a2407c806080bf 0xf24088805f13ea 0x15453885a9046a 0x193c0be81810456)) (q (w 0x1884311850b0c4e 0x80410284fb013a 0x17e000889080ab 0x2762a188e100a9) (w 0x8ac5af81710f49 0x1c1433c884f0002 0x14ac1b5869b090a 0x127404e88e10a8e))))))) (q (q (q (q (q (q (w 0x2022088c3dd00aa 0x7f600d81738c4e 0x920b9c12902e5 0x7f40b980258002) (w 0x127426481110fb2 0x1ad45e1411180aa 0x8ac0b887a10002 0x23842a388390a56)) (q (w 0x5ce02a84bd0222 0x5cc00d86271005 0x44602a84bd0222 0x122409486271019) (w 0x5c41ce41738e0a 0xdac0b986e90e1a 0x12f441d885f093a 0x216402a84c90fba))) (q (q (w 0x151c088862110a2 0x27602a809d11c2 0xd5404e8a5f1025 0x12f431084c111c2) (w 0x43c7409d80aa 0x104c311809c8223 0xefc18c409d80aa 0x19e40b8881d0f3a)) (q (w 0xd5431183110f1e 0x8ac52f8a811506 0x27400088e1097a 0x12f402b80550982) (w 0x24ac3c7405580aa 0x2761b583aa80af 0x46a0b9c473182d 0x156208dc00109a6)))) (q (q (q (w 0x206c1b5878f130e 0x56a0fec001102a 0x56e40e879d062a 0x2212102c0071759) (w 0x2a72121c7510a9e 0x1d414d43198b6e 0x37c50e41d183a2 0xe0c1c585588637)) (q (w 0x6dc0d785168643 0x231c1cb8966836f 0xcce4a887f8865f 0x9b219bc4471109) (w 0x2b3c1d7426d83a6 0x271438086eb090a 0x208c1b58831108a 0x431886271036))) (q (q (w 0x20540b2806b0006 0xd2607c833d8c66 0xc0008b8500ad 0xd3615e818280af) (w 0x205440d836b00ad 0xfc19884be869f 0xd0c1f183d9162e 0x13fc27083af0642)) (q (w 0x1ba41b5809d0eaa 0x2114383878f130e 0x231c0dc88788687 0x724582435396b2) (w 0xd5658682268393 0x146315862100a1 0x1cc21adc3bd1109 0x20c21aec81d062a))))) (q (q (q (q (w 0x1c5bf405b80b6 0x148c0e3810286c7 0xdac094804c8207 0x1363dd87c50f6a) (w 0x2761df80730139 0xc941a882a114c5 0x24941928abf1372 0xcbc54b8a0b0efe)) (q (w 0x2b5c30e42a18a7a 0xba454543258a92 0xb444b28007004e 0x30dc420405980b2) (w 0x148433f80c085a3 0x1ac10e85d485d3 0xdc64508b5e86db 0x9a2089c65d0225))) (q (q (w 0x6a405f827d047e 0x2fe60b89e10c36 0x221424f83b70db9 0x234c25084510ea2) (w 0x8645bb427d908a 0xdd615a829486e7 0xa92118c44d0461 0x14f456d42a5858a)) (q (w 0x3a459a43779302 0xdee29e8b3e86f3 0x6e60e181b90a4d 0x36606c86e90221) (w 0xdb21a4c9070691 0x2dec499436d8a56 0x283a1bfc8f501de 0xdfe47a837f03ca)))) (q (q (q (w 0x2074055c0ab03ed 0xcfc3ce83510b5e 0x24c4035807f064e 0x71c08c8563044e) (w 0x9dc16989f105fe 0x2a342468b2f16aa 0x68400180010bfa 0x3fe07f863106fe)) (q (w 0x1d14374836d0b45 0x8ac1df87710f1e 0x8cc40e81198f3a 0x2e34111812b038f) (w 0x2c04161818303ba 0xc000800904b6 0x18c41bf87ff0342 0x29e2169c0ff1042))) (q (q (w 0x60415f894300f6 0x2084169826902fe 0x18c41bf81a101fe 0x24cc119811880f7) (w 0x4ac6148183103a 0x1ffc001800104b6 0x1f8c31888d906fe 0x3fc0748a8a81ff)) (q (w 0x18c403d87b70342 0xb0457540ff8fc6 0x3fc596822304ee 0xdfc0d0807b0f6e) (w 0x96c5bd407b8fc6 0x71a07fc37f0306 0x449980ff046a 0x18a446c87ff0006)))))) (q (q (q (q (q (w 0x246c54540ff8c62 0x3fc0f28c2904b6 0xdfc31881a111b2 0x15ac4f840ff8c52) (w 0x88c13b81dd0306 0x18a403d80ff165a 0x1ee3f181a106fe 0xeb207fc7731029)) (q (w 0x40c3c786e91576 0xc9c0d080030002 0x1ec285806b03b2 0x1d22081c7e3165a) (w 0x6844b283af10e6 0x764193807b1036 0x18543c786e90fc6 0x232400180010206))) (q (q (w 0x1ec2858b4d00d6 0x2f6c00587e3165a 0x68410d804b169a 0x40e3f1807b0a16) (w 0x13c08cc8b512c9 0x6840818b0f000a 0xbac3f1807b0a16 0x113407f88228207)) (q (w 0x20843db86270c66 0x202c15f82bd1026 0x3fe15581e116da 0x7b400580e5113d) (w 0x394025811881cb 0x1b7c01389f101fe 0x764193810311ea 0x68440f807b0a16)))) (q (q (q (w 0x202c4b241198fc6 0x68415f8c2906ae 0x27c40ec88f5004e 0x1ec28581030dbe) (w 0x13c08c41c78fc6 0x27c407f81c701ca 0x40c47a86df004e 0x764193881f0342)) (q (w 0x9e3f1807b0a16 0x1f8c01380811265 0x1ec2858153141a 0x7da072c7e3004e) (w 0x8cc40e879d06e2 0x23d413b81830256 0x1ac11580e5166a 0x9c499822305ce))) (q (q (w 0x23240ec852b064e 0x1f8c0d080010a16 0x884214402780f6 0x3fe309802681cb) (w 0x2aa081c7e30342 0x24c419380030002 0x1e7440e82470386 0x40c113893303f2)) (q (w 0x312055c7e30342 0x259427e862b0e92 0x4002804f116a 0x1ec0e5881b0006) (w 0x9c0d081031266 0x97447a8a0f0fc6 0x7e405582390306 0x6840818933044e))))) (q (q (q (q (w 0x1942055c0270fc6 0x40e0358b0f141e 0x10a208cc1c10699 0x13f437d80c50746) (w 0x1edc2268965108a 0xc00080d301d2 0x40c00281cb1036 0x1ac49981a1004e)) (q (w 0x204c03d87e30156 0x23d417f8a3c8257 0x6841138933004e 0x7ec12341538fc6) (w 0x7042e841c38306 0x4ac41081c316c6 0x1ec081800502a6 0x89c49981f9004e))) (q (q (w 0x1f8c0d080ab00d6 0x89c07c82fe80f7 0x23d2081c1a100d6 0x60c095c25d01f2) (w 0x89c0fc807b0206 0x684055806b1266 0x9a03dc0270fc6 0x8cc11b81830256)) (q (w 0x392055c07b0fc6 0x113442288930df6 0x1edc41080ab1026 0x34c1558119057e) (w 0x60c12e88f50dbe 0xc0008233046e 0x9e03d80270fc6 0x9c0d080ff044d)))) (q (q (q (w 0x11340e240278fc6 0x205c2b4888280f7 0x1e740b481710f9e 0x2ae40e8571045a) (w 0x2ac087825f09d9 0x47c0b28171102e 0x29bc0b487cf0daa 0x1c3c0e9821700d6)) (q (w 0x61400080030d6a 0x27143aa40ab9046 0x189c49c88151046 0x206c00188130c66) (w 0x5a404340e58002 0x189453788150236 0x25940c280ab042e 0x1ab4409850b000a))) (q (q (w 0xc00086570cfa 0x3943ff881b03a6 0xf6c2e240ab804e 0x1cf43328697049a) (w 0x166c2c287410e76 0xf400981f5036a 0x2edc10b88f7068e 0x1e3c39286570d5a)) (q (w 0x3141c3883112de 0x18ac40f40e589fe 0x40e17e874281ff 0x29a064c5d90191) (w 0x9443a186c708fe 0x113441e410f8bb2 0x10a421583dd0f76 0x1ef406e857c8233))))))))) (q (q (q (q (q (q (q (q (w 0x54e5a381648257 0x2a220dac5b70c69 0x42416d41c18a16 0x70e60585228213) (w 0x7160ea836f0abd 0x5920a4c0010291 0x81440f41c780fe 0x206c064881c83bb)) (q (w 0xc4c41040c99046 0x7e617187fe83eb 0x2220fdc0011089 0x188c0e040898002) (w 0x8162db82688383 0x207a10dc5ed103d 0x16dc2fa42218a0a 0x8b62db85f68447))) (q (q (w 0x142a126c5b70bf1 0x16dc1fe425b8b6e 0x9a600084f084bb 0x183213bc00109d9) (w 0x430242c18002 0xb9e000860685a7 0x207a17fc5b707f5 0x42ce433f87ea)) (q (w 0xd36000863e868f 0x19021abc00109dd 0x42d1436d8002 0xdc62db850886df) (w 0x199a1bfc5b71309 0x43a843818b6e 0xe16000882c8707 0x297a1c3c001105d)))) (q (q (q (w 0x289440f43898b6e 0xe3e00086568717 0x20c21c8c0010f19 0x43aa43938002) (w 0xe6600084e2872b 0x2a8a1cdc5b71519 0x16dc540439d8b6e 0xe8e0008790873f)) (q (w 0x2ce21d4c0010ee1 0x16dc54543ab8b6e 0xee60008884876b 0x123a1e2c5b71691) (w 0x444343c78b6e 0xf2e000888e8793 0x1dda1e6c00116bd 0x42ab43d18002))) (q (q (w 0xf6600088a887ab 0x23da1edc0011199 0x447643e38002 0xfd6000858087cb) (w 0x137a1fbc00109b5 0x436343f98002 0x1862db806087f7 0x24121fec0010f0d)) (q (w 0x41b043ff8b6e 0x1006000889286c3 0x2fca201c00114b9 0x16dc13c44098b6e) (w 0x10462db841084f3 0x1472205c5b70815 0x414d44138b6e 0x10562db85d28537))))) (q (q (q (q (w 0x912038c5b700e1 0x16dc0a742458b6e 0xc5e2db8316829f 0x3120afc00102bd) (w 0x405a40c58002 0x49e0008126816b 0x692130c00104c1 0x416c41a58002)) (q (w 0x9662db825885b3 0x67a20cc5b70e9d 0x16dc042419f8b6e 0x7c60f8881e810b) (w 0x2b8216ac00105a9 0x16dc080441b8b6e 0x40b141018002 0x29e00080a682c7))) (q (q (w 0xae216bc00105ad 0x412142b98002 0x46e2db811a8487 0xc3a20ec0011341) (w 0x40e8430f8002 0xd0e000834283a3 0x16a028c051103d 0x9f202dc5b70002)) (q (w 0x16dc1b1427d8002 0x1362db804c86c7 0x2fa20fc643103d 0xa8440f40bf8b6e) (w 0xd6e000835a8543 0xcda02cc5b700b1 0x16dc05543378002 0x39600080e48157)))) (q (q (q (w 0x4aa000c001021d 0x16dc0e0410f8b6e 0x26643580988257 0x4740de816d0065) (w 0xa6405b80b1000e 0xcc058830a8067 0xb14578861d040a 0x2c646a83908067)) (q (w 0xa406840b7852e 0x20c07b80070652 0x6f6430884881a3 0x33e40c80cf1029) (w 0xffa0e0c3f109c1 0x313c0fd42058006 0xb2214cc0030956 0x2a09dc13b01a2))) (q (q (w 0x176417340d181a2 0x4ec078833c8593 0x1b4c3b640d181a2 0x9ea185c7b71042) (w 0xc0c30d87cf087e 0xbc44c48183050a 0xa5c14a82490556 0x205c4e2830b0162)) (q (w 0x3ac06988151046 0xc3b3898b1216 0x18cc09d86030c4e 0x2040f08229030a) (w 0x4ec30187f101a2 0x67c21a428581a2 0xa5406082ab1632 0x2c60c280b108c2)))))) (q (q (q (q (q (w 0x271405887431041 0xa143f888151046 0x242c07580d30012 0x189c00187671316) (w 0x8a409d86030c66 0x2c6068808103c2 0x34409d86030fe1 0xbcc1788249016e)) (q (w 0x8a400181850162 0x784040890b01a6 0xb8a058c13b01a2 0x2c43ff824702d2) (w 0xb7a05bc18102fe 0x4a425582fd07aa 0x4ee1de835681a3 0x1f3c0b589c5102e))) (q (q (w 0x1dec38388db01a2 0x41c0fd83930e1e 0x67e05887ff122e 0x205405b823b0f3a) (w 0xba205bc81b1046 0x94412d828b0a7a 0x3ac3ff80ff01a6 0x35c5ea42298162)) (q (w 0x2dc114881d048e 0x208c48b817f0302 0x2de115881b0162 0x35e11b82330305) (w 0x225c40e82390451 0x8ac40d80b1122e 0x8a40cf88148453 0x208c05b80d70f3a)))) (q (q (q (w 0x15c405a40b79036 0x3fc1508815103a 0xa5c14a82510da6 0x72c0c2839111aa) (w 0x3ac05b8225044e 0x1ffc411891701a6 0x2de040881b0162 0x4d440a82990f9d)) (q (w 0x2dc484811f0282 0xc0205bc81b1046 0xf4206bc00b16f6 0x67e40b8141877a) (w 0x5a44e2816b0f3a 0x41c3bd80d10f9e 0xe4c46d81fb0e0e 0x205a112c0b10ffe))) (q (q (w 0xd941de849b09ea 0x1e7419383af075a 0x71c035843d086e 0x205409e866d07e6) (w 0x7ec37580d7044a 0x245c40d80b712c6 0x13ca05bc0b11046 0x208440b87b71706)) (q (w 0xc45158a5a81af 0x874047802d0a46 0x14f454b88b90456 0x1f3c0b387b701ae) (w 0x255c47c8399074e 0x1a0c33e89150dfe 0x1c643878711103a 0x205c13b83bd053a))))) (q (q (q (q (w 0x1fc3ce89c500d6 0x10fc21e832702ca 0x1ffc5c08251086e 0x7d43e7402d8162) (w 0x2e04016816b08c2 0x2c43ff8823086e 0xc6273875e805b 0xc43e7816b033d)) (q (w 0xb41e9833f04a2 0x59403f89c50f3a 0xb605887ff1046 0x234c46180bb102d) (w 0xc4c21f86cd1042 0x1f3c12884370ebe 0xb40998b81017a 0x1ffc411862f102a))) (q (q (w 0xda016c9630162 0xd7c0dc81170136 0x2a1c113802b0a4e 0x2c5bd81a30676) (w 0xfea015c963005a 0x47c09a87cf05fa 0xb605887ff1212 0x208c3e7875f0171)) (q (w 0x4ea018c0b10ffe 0x205c3178815138a 0xc40b4816b0f3a 0x1ae446988db1046) (w 0xb406982970d7e 0x2c43ff882304a2 0x2e04015848d030a 0xae0588917016e)))) (q (q (q (w 0x1404081e5027d 0xc609a8908805b 0xde5da89090015 0x2ca202cc1a100b1) (w 0x156a040c11109fe 0x4444c380b51102 0x2c4049890c811f 0x20cc223883c8127)) (q (w 0x15bc001808e8137 0x180c48b408f8396 0x156c27f8818816f 0xbfc05b8111130e) (w 0x24027849b0646 0x7b40f488d10b2e 0x15bc04786330c4a 0x14c0ff85670396))) (q (q (w 0x2de0a789d0811f 0x23e2b3808f1035 0x165c24d832305fd 0x7fc2b3862511a2) (w 0x22aa05dc04f0012 0x10c45ce85a70f0a 0x7642098227076a 0x2412d81a11192)) (q (w 0x159c0ff81e90096 0x45e2b3881a81af 0x1660d0880b00b1 0x4ee5ac821906f5) (w 0x208209ec3730a45 0x25543f8825112fa 0x208c48b87ff0722 0x126c06b83d30276))))))) (q (q (q (q (q (q (w 0x6d446885950176 0x13c047825b00a6 0x14e2b381ff03d2 0x1ffc00d80b51029) (w 0x189408b81cb0ade 0x5ac445401b80a6 0x31c00e805386c2 0x118c27d401d82ba)) (q (w 0x35e33f81648177 0x35c52b87af02f1 0x2ec167858881af 0x74111825d01ae) (w 0x7ec46986330c4e 0x2e7408889870aba 0x25942a085a70126 0x16ec0d381bf0a46))) (q (q (w 0x23c12d81cb0ade 0x13c0048005022e 0xbac172804b008e 0xe5c19188d103c2) (w 0x6c31385950b2e 0x9d200ec1ff0ace 0x26fc5ce82bd01d2 0x1654047825b003a)) (q (w 0x7fc2b3801b0c4e 0x96c2c189648127 0x189c111828708ba 0x2fc33f8b8a8177) (w 0x14f457c8a47057e 0x32c05d40bf937e 0xb94025804f0126 0x2fc004832305d6)))) (q (q (q (w 0xc7c00e89bf173a 0x7fc31385950b2e 0x23c002801b03c2 0x1572049c56704b6) (w 0x8ac4c3809f00a6 0x6ac46983e30222 0x18cc3f18003030a 0xa0401a82a30c4e)) (q (w 0x2fc049815d018e 0xe5c00e89bf173a 0x23442cb8595063e 0x189c17282eb03c2) (w 0x13c023804b0036 0x7fc0e5856f000a 0x45c047856704b6 0x259413182c08037))) (q (q (w 0x2b40b2821f1042 0xb3c36982870166 0xbbc1728a3905d6 0x2c407185e2803b) (w 0x88c1c88875003a 0xbac02c813b0646 0x169c51c800b0a56 0x7ac09e8541173a)) (q (w 0x165c2ca808f04b6 0x159c00d81ed0c4e 0x1f3a00dc00303fe 0x205200ec81b04de) (w 0x6e00d803581fe 0x15bc00180b51035 0x6e00d85670396 0x11e4248b5d0fbd))))) (q (q (q (q (w 0x20244038c2b0fdd 0x1fc412880848097 0x14e61587f0809f 0x166402898d0705) (w 0x14e40c80531035 0x92047c2510839 0x41c38740258252 0x27e0b786d28127)) (q (w 0x2b650988e70721 0xf4205acafb0c9d 0x29a05dc805131a 0xc4432740bf84a2) (w 0x2f14184835f06b2 0x31e0c0837f0b22 0x17bc08580b514e1 0xc242c884c90c9e))) (q (q (w 0x210c13688408197 0xe3c1dc86ad100a 0x8ac11a87e30256 0x183c05a874d0762) (w 0xc0be8289087e 0x18c313864f0bde 0xe7c05b40b58b22 0x200c093880681af)) (q (w 0x204c02d82511012 0x21e202dc3b101ae 0x35e0be88c7046a 0x1f8c28381910095) (w 0x2dc11a852b1026 0x16c42d586a312aa 0x35c02d839116b6 0x175c2f7825b016a)))) (q (q (q (w 0xa24313864f0c46 0xc242c880630006 0x2962025c0cb0c4a 0x16e025859116b6) (w 0x1c3419383891025 0x20cc421884101b2 0x188c08883d10dd2 0x2d6265849d00c6)) (q (w 0xec405a86470efd 0x32c001862500b6 0x239c087405b8096 0x11bc40983910706) (w 0x133402d843f152e 0xc065804b093a 0x31a025c62500c6 0x298202dc04b0c46))) (q (q (w 0x188c12d8a5914d2 0x295c4d240b58b22 0x34c1288003070a 0x1ffa063c4370ffe) (w 0xc31383dd017e 0xc2405a864f0bae 0x2fe31288150b22 0x189c05f80c71025)) (q (w 0x604116840f00b6 0xc2405a864f0096 0xf74053405b8b22 0x1ffc1368818816b) (w 0x8ac1c786ad1036 0x16c59581570fc6 0x12c31386230006 0x30ec21b404b80c6)))))) (q (q (q (q (q (w 0x47202dca7d0392 0x16c12e80b30392 0x16e0758a57150e 0x16c21f83b9102d) (w 0x55c2d885ad0762 0xb3400186250b22 0x18c0c0817d0512 0x10fc121881680b7)) (q (w 0xf1c0f18a42817f 0x10ec206825d0166 0x193c26880bf14ae 0x3ac030805b0402) (w 0x18942c8816f02da 0xb3403180030096 0x16e0be82890302 0x166407880100b1))) (q (q (w 0x20f2030c3f10705 0x111c2108047808e 0x205c02c829100c2 0xe3c1c986c10e02) (w 0x18940b788130006 0x16c03186270096 0x2054612817a80b3 0x84c4b981b3031a)) (q (w 0x1f4a030c1d30006 0x5ec3328c250242 0x34c14b81af0cd2 0x1ac01d806f02ca) (w 0x1ab4360879d00c2 0x47c1c7827102da 0x944001841d07b2 0xcdc0de87de8077)))) (q (q (q (w 0x8d42d883b107a2 0x16c409803b0fc6 0x1ffc0b788171036 0x18942c881ef00b2) (w 0x18c31380030096 0x4a4047403b8c46 0x1f8c40a87cf0ffe 0x1343d84059846a)) (q (w 0x4645548294809b 0x1640ab804d01ba 0xe4c36088e70e02 0x1894409838f0722) (w 0x96c31380030096 0xec369862300c6 0xa443ff404d8512 0x16e001838f0d82))) (q (q (w 0x14a419380d91029 0x13e45114061830a 0x252440180bb01b2 0x96c02d80d300c2) (w 0xe3c36082890da6 0x55c2d883b10006 0x12c312859100b2 0xec31180630c4e)) (q (w 0xee311881b009a 0xc0888987019d 0x18940be80ed0396 0x18c12d803b01ae) (w 0x16445d382890c46 0x31143518c2a809b 0x1343f1808f0722 0x12c31285ad0a56))))) (q (q (q (q (w 0x96c01d80d70006 0xa242c8862300c6 0x63c1f1404d974e 0x1f8c04781d3188a) (w 0x1894026822b046a 0xec06b80030096 0x1644311806304b6 0x189c3ff8ba70512)) (q (w 0x12e04388148077 0xd3a026c8d306ad 0x149c40c405994de 0x14ac04c81f70a22) (w 0x7ec04486ad0dd6 0x166418a8003071e 0x1ac3ce83bf0fc6 0x1f45bd80210046))) (q (q (w 0x206431880aa8043 0xd243b3881305ae 0x61451d405b8006 0x224356852b0132) (w 0x166418a8003071e 0x1e43ce83bf0fc6 0x1ac5bd80210016 0x1841f2881880c3)) (q (w 0x1e7418a805b0fe2 0x1f8c010800b00f2 0x86035859916f6 0x20fc41e82b50ddd) (w 0x29a02dc0dd015a 0x2b42ec86ef051a 0x1eec3e487c707ba 0x129401240618f66)))) (q (q (q (w 0x1ec43de87bb0f6a 0x1360268758804b 0x60a037c1890f45 0x8d460b877f0506) (w 0x32441040878472 0x20544e283948113 0x204c411881b1272 0xc62055c0030c66)) (q (w 0x2aa059ca470b72 0x208a055c6270c62 0x12ac03340bb8ede 0x2fe07d836280cf) (w 0x2082048c09103f5 0x1ffa063c817066e 0x1ec41040bb8176 0x11c407407b8f6e))) (q (q (w 0x16c5fa87f4808f 0x2e8202dc00300c2 0x4841ec866505ea 0x6340478251024a) (w 0x3741ba4061830e 0x32e07c82a88193 0x2a4a071c64b09f5 0x29c1c280ad0bae)) (q (w 0xc19c80c4815b 0x144c4b940fb8aa2 0x18a087ca6f075e 0x45e1b581d301f6) (w 0x1bac3568169021d 0x740d5838f018a 0x154400181171046 0x43e1b581d31032)))))))) (q (q (q (q (q (q (w 0x7408bc0631045 0x204a00ec55103a6 0x1f40b241198236 0x46e22b838280fb) (w 0x240038169140d 0x1992077c0ef0266 0x126a03ac07700ea 0x2c43f1411d8822)) (q (w 0x4ae0b383f68163 0x20a2049c0030125 0xef4037413b85a2 0x4f600182d502c6) (w 0x41a09fc003071d 0x112413441078006 0xee20aec3bd02af 0x21bc56a41798006))) (q (q (w 0x64600188708313 0x4b20cfc20b0975 0xc10a412d8006 0x6be00182128347) (w 0x85a0d9c003041d 0xc14a41b58006 0x6f6001828e8373 0xe0a0dfc003052d)) (q (w 0xc37741c78006 0x76600186da8393 0xe420f0c003070d 0xc1c941e58006) (w 0x446001811083d3 0xe8a0f5c0030729 0xc4af41f58006 0x7fe001888c83f7)))) (q (q (q (w 0x17a107c0030795 0xc1e8405f8006 0x85600188968427 0x226a10bc0031131) (w 0xc14942198006 0x89600183fc8447 0x9ea113c0030801 0xc14e42298006)) (q (w 0x8ce0018b60845b 0x3120a4c0030291 0xc0b040c58006 0x49e001812682c3) (w 0xb520d2c0030349 0xc08042378006 0x58e00181628203 0xb5a053c003014d))) (q (q (w 0xc12142478006 0x7f600181fc8487 0x15212ec0030635 0xc1a140558006) (w 0x9a6001827c84c7 0x2136c00306b5 0xc07240018006 0x36600180d881cb)) (q (w 0xcda04cc0030131 0xc063426f8006 0x5060018140818f 0x242081c0030205) (w 0xc08940918006 0x9600180248227 0x25ca040c0030101 0xc04442718006))))) (q (q (q (q (w 0x32600180c88113 0x462056c0030159 0xc08d41198006 0xe00180b48237) (w 0xaa05ac1a70359 0xafc43d402b8512 0xfec3f841a79716 0xec410941ad8ffe)) (q (w 0x4065ab810084eb 0x18740c4852b18ad 0x88c5a5893c8313 0x215c43381228447) (w 0x68a06fc0df0846 0xfc16e42778456 0x124c40d427b85b6 0xa06220836684fb))) (q (q (w 0x1dfa141c50f0b81 0x10e2142c32f152e 0xb82122c53d048a 0x1ea4148410d821a) (w 0x106c21e42878392 0x2ec1fd428d8876 0xa4e54287e2851f 0x1f3c41081031045)) (q (w 0x176416942958ffe 0x8ee11d87e2852f 0xeb203ac0750cd1 0x205c2b4822d1696) (w 0x217214ec1ab0dd6 0x12742eb864d06da 0x1b4411342a185e6 0x3c421b42a3830a)))) (q (q (q (w 0xf7c11342a987e6 0x4c10742b582f2 0x10406240118022 0x14fc4fa4013807e) (w 0x10611a87e2807f 0x8d63f981f50fed 0x12b41db831d07d1 0x5e447386e910ce)) (q (w 0xaf60f28111038e 0x79406e88e7123d 0x9943f140dd846a 0x9960fa8c06846b) (w 0xde2160c3c102f1 0x12bc1ab42cd858a 0x48c18742cf8766 0xe3443e886685a3))) (q (q (w 0x1b74227830e85ab 0x1f8a16bc2cf09ba 0xaac11142dd86aa 0x102c2088115030a) (w 0xfd2111c0bf1356 0x44c0ec844f08a6 0xb7e083877b0946 0xb860e785790ab5)) (q (w 0x19c2171c1410f39 0x21c4ae425584aa 0xddc2dc8967182e 0x2042172c53d15b6) (w 0x1b5a174c8030226 0x6c2d842eb857e 0x2a5c18b843685df 0xc62142c32f050a)))))) (q (q (q (q (q (w 0xb0c20442ff88ca 0xc0e2c881828603 0x68c1e68a1703ed 0xb0622982c08347) (w 0x2662072c0e512d9 0x1204053855d0bae 0x7a44c9849d08fe 0xb7e2ec82de8613)) (q (w 0xeec38a832d0619 0x8b2185c4450882 0x2bfc143430d888e 0xf4c40985010e3a) (w 0x25f400185c105f6 0x94428685d90002 0x7944aa813f0d82 0xe0728bc08003))) (q (q (w 0xbe4090807504e1 0xf64047806105ea 0x1d609f86ad04a2 0xaf2072c67305ad) (w 0x115c136412183b2 0x15c4258840284db 0xa1e1e980c284e3 0xbf41148a4106d9)) (q (w 0x8a6083877b0962 0x1e6c3e683bd0259 0xa0c173412d9022 0xa0e12885d91292) (w 0x10d215ec7470f59 0x20c3f142e7913a 0x8e611c87e28107 0x1f8a120c20b0481)))) (q (q (q (w 0x1fc3f141a18342 0x87e10f87e280ff 0x6a210ec21d0fc5 0x82c1d541a98416) (w 0xbf610583c485eb 0x1f8a187cb2b0fc5 0x82c562431396f6 0xc6e1058878862f)) (q (w 0x16ea18ec9090fc5 0x105c3f143238416 0x6660cc87e28653 0x112079c20b01e5) (w 0x76c3f140458416 0x3b607687e283b7 0xd4a05ac20b0169 0x2ed43f1432f8416))) (q (q (w 0x70e10581c2866f 0x1f8a04cc20b0131 0x21c3f14037806e 0xae01587e2810f) (w 0x1f8a016c02d0fc5 0x2c443f140318062 0x3be10580ee8677 0x1f8a105c2cd0fc5)) (q (w 0x88c3f142cd8602 0x2fe05f87e28447 0x186a056c3dd0159 0x882180c5431592) (w 0xa8a110c4fd183a 0x15fc14142a3864e 0x255456583471702 0x86433c87690d82))))) (q (q (w 0x41c09f81e50582 0x15a4411852d114e 0x1ffc40c8817103a 0x2e210cc8210c46) (w 0x8642cc855105be 0x8663118823102e 0x8cc0a2816708f5 0x77418980ff02ca)) (w 0x4820a2c02d12c6 0x5144098b85088e 0x208c40b82890432 0x1218c46))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,571966081546338682240187719735),(1,4036922185888840249218562394648995687376961574),(8,517972787932028935),(9,58830448975883),(11,9335174030110903435433),(12,76473745654671270729228504),(13,1941675),(14,5755897620184879816751),(15,118761685377159),(16,102814136262769),(18,554663030919910800977254080536),(19,15503646766),(21,1135034114119229486),(22,1058472368484212782),(24,86321730248750),(25,42041886221535592520729387290466631795),(26,933978),(27,968358592347521070),(29,139104395567159),(31,623994626214584628575316222166),(32,132503030833198),(34,1035928529475338287),(35,856729468851422489244722987090),(36,1035928528602734689),(37,119857236893723),(38,203965917266000),(39,8634112154473709068347),(40,7651205213),(41,108207494967663784778072111),(42,9335065929974877135021),(43,126458199097358),(44,8634112174271495274543),(45,5111781306087595994025131221123159),(46,9664471121),(47,63779392733266),(48,34760565182894980355907613),(49,2072690),(51,104576695600647841765367834),(52,9187514500331140153544),(54,12618090917005437362198),(55,8264825971336050040848),(56,837770147146031219),(58,34760565182894980355915805),(61,1116976276310638614),(62,84672462856327),(63,9731956782),(64,517973337956999210),(65,9597673518),(66,1053968764427460658),(67,9187564043225642967086),(68,9298276037814301646908),(70,9298280537015010918515),(71,4243233054552609906714),(72,47834259308566),(73,353),(76,11142482000992471924750),(77,9150593986729276547159),(78,12322934006825852723217),(79,136354542829625),(83,63779392602162),(85,1753275),(86,75259875432023017860251670),(87,1117015867252736089),(88,14429937710),(89,76171514199764864320847987),(90,76171219020307545581469743),(91,69521278381153046150840435),(92,1925210),(93,138550948626493),(95,7932937721840172687406),(96,9187523502580377649304),(97,9187577553474769576146),(98,58830449360938),(99,136354474942544),(100,11437526309087280939033),(101,118209782366374),(102,4462655056206179551408873255616652),(103,13356478657134496407594),(104,940939013525403961419945697309),(107,75264524664630714949877933),(108,58829979648070),(110,69521278227975674916429849),(111,826973266125254944301039149079),(113,9335156013512968044752),(114,106390084357094679477846056),(118,8486322025807008301102),(119,100615851237423),(121,1035946124077326383),(125,1035891143395065898),(127,1794162),(128,579425459885146873213295001647),(129,4612231017210392829981),(130,1121499123834839191),(131,413),(132,6368825186185023938097789209231366),(133,132506252378321),(134,7343089025934010249439670438281242),(135,1035886744274690095),(136,424),(137,68725987041360),(138,116010826260627),(139,1015922),(140,1053962173934362650),(141,66526963793945),(142,4462672391598191393412995985096819),(144,614089292363962158299606343726),(145,1837521980254511180),(147,481941791085092944),(149,106394770402077346880036951),(150,9297996768451876364346),(151,100065759387671),(157,8486511197880870289497),(158,623989487541639186445048225879),(159,432),(160,6510313489),(164,56630755123222),(165,104580053358461655569883162),(167,69521278381151396816289907),(169,1035946125889323158),(170,108208048162776981355307078),(171,1585320400987488281),(172,1414190210337841178),(173,13577884581334025592879),(174,1585320400987037713),(175,517946396431958042),(176,28723617905),(177,1134992877668802648),(185,9187564043226247004313),(188,6510280784),(189,222104838832168),(196,59488003666212613389503346504907972711),(200,563003285842837578),(202,113643639274792352479641625),(203,1117019163707097185),(204,1121523315976249390),(207,8486326530504804843567),(208,127005875298350),(209,7464753769372479635635926917586958),(210,8486466123397393989648),(211,9187523502031762809013),(212,1035920284480225327),(213,428),(214,837769593967050778),(215,1360113478899417102),(217,1360113478899417126),(218,1360112928808026126),(219,1612345298024603689),(220,1396146674501730326),(222,1396146674501828646),(223,1396146124410372118),(224,104580126879701933228777498),(225,8560329705972183736367),(226,1630361895557357579),(227,6510313560),(228,563016481593032760),(232,463903200903553035),(235,129665780637790831972638742),(236,68725987041368),(237,132502762119214),(240,544983387359035417),(241,118210855911559),(242,420),(243,13577938674006771957840),(244,416),(245,58830046847058),(248,9187564043226246914162),(249,34759827421229969580310534),(250,517970588104065111),(251,1504264402646474766),(252,9298240005717674639516),(253,5050894460773731803735194545209366),(254,128657491066978),(255,563012083009781840),(257,75264524642103368145567896),(258,623996741465770981068261556284),(261,1121523313090437166),(262,3288653839),(263,517972787932479526),(264,4132304886632685076520),(265,6510313552),(266,563012083009323025),(267,66526963761232),(269,136905640812658),(270,97317987409966),(271,94019452526638),(272,916146661986501892092209881143),(273,3992146486540372869494031026189837432487993390),(274,62129386676241),(275,66527433523256),(276,9187307279764779655197),(278,7584096344),(280,12618117929805699014681),(281,138553095626840),(282,1121528812326428718),(283,9298122869241979609168),(284,132503030800430),(285,132503030603822),(287,1121499123901980838),(288,797231703320035375),(289,981870490338205784),(290,76171514199764861501964403),(291,508963388580306958),(294,1135041810500321395),(298,15089954598690576482310),(299,15704219723),(300,111834272426527470155358258),(301,15705333875),(302,11437373171306787553299),(303,138548934877277),(304,1585333595798208599),(305,4243233078744349106190),(306,539785382701146987553343856721),(307,1035948325248360595),(308,224306882371609),(310,66526963245073),(311,66526963753040),(312,114852565058373787259985949),(314,14026547292),(315,1360184397399375886),(316,1053968764359983142),(317,1414163272303001611),(318,128655343083563),(319,309521584070549423609117614102),(320,240187873967672305668554113030),(321,62481221061005004897964556338986418231),(322,5111783787106089062127956420378739),(323,9187577553474769576019),(325,1116992773346967574),(326,8043748798918967836787),(327,76169189527141825707958298),(328,11437499272096421175318),(329,132502560841774),(330,9298276008122253205596),(331,13872514559911175979096),(332,563008783400542234),(333,463901001343385614),(334,8855446079904683008014),(335,9150666051479267893383),(336,14020629006585658056810),(337,8522940745992001486887),(338,1121496924475826326),(340,120411020517523),(346,8892123343589384847416),(348,14020088509751536082989),(349,4427475311459307946008),(350,55500299218164946344844194300293701704),(356,13872514559911175979064),(358,9187316318854703898670),(359,193522435891277),(360,15054128499941815541836),(361,1693419988130267224),(362,911224822743391341560359264333),(363,1837662170403250273),(364,106394770266968805148909648),(365,1414163272303001642),(366,74962293209700666021363758),(367,37783396492998536334155867),(368,13356005718149585920045),(369,9664471132),(370,9187564043226314358928),(371,74962256293718162583208134),(372,9298140900129472380986),(373,1121514516997644435),(374,8080642278821190549639),(375,132505111232683),(378,569508639874070957905364803631),(379,11585118260682304167978),(382,569508639874070957905968783407),(383,9298280541962410467443),(384,76473745618639723924390072),(385,1139543212782157992),(387,1540287703315832914),(388,5131915129939209256279175743225883),(389,7140235158587696201034059651686487),(390,66528037576791),(391,9335169526511208603694),(392,1085496168627806416),(394,131951059410991),(395,9187564044321865908271),(396,9298280541962477576307),(397,75264524642109965081051183),(398,84672462807086),(400,1630361895557537869),(401,623997044324487282064853745711),(402,1121528812863619241),(404,8264843991236346036270),(407,75264524664630714949877807),(409,8634112154473641828406),(410,100957333674372041076719688),(411,118207835856942),(412,128658296430691),(413,8633913992795328397358),(420,118210050842758),(421,123159598211216),(422,1711436585663037500),(423,1053968771273375758),(427,193520556802128),(430,111230030490288337657135151),(432,106394770402113081545195617),(438,1711436585662906428),(439,1657386792259289136),(440,15436898419),(446,13909362977973501091862),(448,9298280537014675341427),(452,8043753311868605218931),(453,9187564043226247241842),(460,940939013525403965817992208413),(461,1040433780785995891),(462,1135044009322422387),(464,93469629595694),(466,183623811153990),(468,3383355),(474,6863013045421294633075),(484,3394610777814538248221),(492,481918149437308975),(493,436899197003194397),(499,34457559077345613054541842),(502,94909975052706117683920943),(504,119857237205085),(507,106394770402078996147478615),(508,4243233078744013266991),(509,517946946456313882),(517,69521278376613707965841523),(520,7785363769252576936051),(522,76171514199764863649734771),(524,9298280537012527595635),(527,9187564043226247209074),(532,1540279456911376406),(552,1837521980254421017),(563,3481903),(567,136903761952921),(578,1558296054712647754),(586,747680009636225049),(588,136904298930380),(603,37480131907821365445066780),(622,193522167455817),(624,1558304301117038618),(664,727942899128487870845396770822),(668,648596970684858415),(669,891425031574052344718489354278),(674,127008760971369),(692,16106922065),(710,9150404784419448447030),(753,102814606057614),(754,11437733490063571353655),(768,1558374128561045530),(783,1121523865061097589),(818,213856219643910),(820,213308745809960),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,3099395317540793450536),(828,3481969),(829,1925244),(830,3547451),(834,216057524879400),(837,3186971),(840,220455571390504),(841,3187015),(846,3350823),(849,3449191),(854,3547439),(856,1121528812863414441),(864,3547447),(868,9335174030110903509197),(873,136351656902713),(884,3481935),(885,3514703),(891,11437526291494759424041),(893,3514711),(899,3514715),(906,193521630584924),(914,3481959),(933,1135030266030686301),(943,11585118278274758623261),(947,1532018),(969,36573880323514957748928556),(1012,972895731307700371),(1074,1504258905759424519),(1076,12323397936965328486480),(1098,8855486620552029077654),(1112,11142315338119512449038),(1114,118209782169742),(1115,1008927826593251472),(1116,132506722082992),(1117,118211527385238),(1119,126457864577158),(1120,131955691233424),(1121,1121520016703504534),(1123,1121528814205984944),(1125,8338468814851498491950),(1129,3514721),(1134,1035946121862627411),(1136,139103322218696),(1137,14698111110),(1152,213310893555784),(1153,12322934004627232448526),(1184,12765709902292852490266),(1188,11437499272096421175334),(1193,13356005721448725102666),(1194,3449203),(1202,1040455773099180166),(1203,1121528813870252208),(1204,1918659564040838266886),(1206,13208332681418425950255),(1216,1121528813870252205),(1217,9187564045425672847533),(1219,3481963),(1225,3416427),(1237,1035946125889290374),(1241,1121530463808970936),(1246,138546586230899),(1256,1035946675981140168),(1257,1253404),(1260,1121530462130856089),(1263,1121520017039089872),(1268,13208413754460270772294),(1282,1121528814205984976),(1287,12282159242),(1290,127558852591655),(1292,981886983818403975),(1295,76171514199766513923891408),(1317,1504258906229702670),(1323,118761685926041),(1330,1121523315976626377),(1335,9664061455),(1336,1085491220020134100),(1338,1630361895557636173),(1339,8633913987295756763182),(1351,1121523315238314134),(1354,9187564032779745624237),(1355,136903762043084),(1356,1044962122311344342),(1360,1139547610493149365),(1384,13208413748962376736809),(1389,1044962122311319761),(1398,15089702393262884872232),(1404,1121528813870399686),(1407,1842038771873669164),(1409,12322888965331752198158),(1418,1085496716772638891),(1421,1630362445917298730),(1424,193521630584920),(1443,1035946125889290383),(1446,127008760782983),(1448,963870386017198219),(1449,100615649869962),(1452,1121528813870399654),(1467,9298244509318241452204),(1468,100616522227758),(1472,1925234),(1474,15436791879),(1477,1121523862846480534),(1483,921139219441970303187357696050),(1497,1085497259615461425),(1504,13355929156955920621615),(1512,9664602193),(1513,1121528813869506649),(1518,990912328102002771),(1520,1843228),(1521,2072666),(1523,114852565094406981922807837),(1528,16980459747),(1534,1121528813870096557),(1537,1035907085978312785),(1547,1121528813870317752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526919 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x146414d853515d9 0x92c3388331001e 0x1b040de81b90146 0x63c0f286a3027e) (w 0x93c338400f83a2 0xbec14d82db00ee 0x7440078aff039a 0x1c3c33e82d70242)) (q (w 0x205c4118107027e 0x208431187ff1032 0x1da41418b80801f 0x255409f86c1020e) (w 0x27c41187ff03ca 0x188c144800f1032 0x14ac30f400f9042 0xc9c1e98519014e))) (q (q (w 0x6fc069843b086e 0x794351813f0d82 0xcdc154800a80ef 0x205418581391026) (w 0x1c54089843f04be 0x20744118569045a 0x41c3878819102e 0x188c2a881ab0dd6)) (q (w 0x204a016c289005a 0x10fc18582ab00ee 0x63c11681131292 0x206440e88230ad2) (w 0x1b04083870f04a2 0x1ffc0d586eb027e 0x3c2a8802d102e 0xe645f0402d8c46)))) (q (q (q (w 0xb404fc62f102a 0x20740b087070ffe 0x41c3bd86231046 0x19d2016c13f0cfa) (w 0xb45c040a38a5e 0x15a40898814805b 0x5b409640a79046 0x2c54149412182ce)) (q (w 0xec41de879b0476 0x18bc311880505d2 0x5a43ce402d805a 0xe640a087cf025b) (w 0x205c40a88230946 0x4fc33e81070ef6 0x188c01681ab0e0e 0xb42016cb810c5e))) (q (q (w 0xb3c12e80e10ce2 0x10fc3178232828b 0xaac0a2881300ee 0x63c0e881bf1292) (w 0x206440b882304a2 0x1b04083870f0ffe 0xb4311800f027e 0x27c411400f9702)) (q (w 0x1dec33e87070c46 0x1ffc083813f0356 0x1eda007cb81001e 0x1de3e7802d82ce) (w 0x205411683db08ae 0x208440b881d0ad2 0x205c186881c813f 0xdf40ca41459042))))) (q (q (q (q (w 0x5bc36987b7025e 0xa24411802b1026 0x208c00080b882c3 0x1ffc00785510c46) (w 0x2d42000cb811042 0xc0430e40b982da 0x10fc0e341bd88de 0x1ffc1108814839b)) (q (w 0x29c40b41d1801e 0x7763178623014f 0x305c0c182c70181 0x7641d8843f064a) (w 0x14f440b88150226 0x400782890cf6 0x132060c1dd0c5e 0x208c40a81d10946))) (q (q (w 0xb2c2348813102e 0x18bc1c0824d1366 0xec406b823d0696 0x14f44c0858b1306) (w 0x3c000828903ba 0x3040be81810c46 0x20543af8be08003 0x94409f867d0c5e)) (q (w 0x431187ff1046 0x3e23088128003 0xa1a000c0011701 0x2c842e285d7087e) (w 0x207419c804f04b2 0x41c3878817013e 0xa2431281e512aa 0x1363ff82510002)))) (q (q (q (w 0x30608f8139051d 0x17141b2849d17b9 0x206c19c89530e2a 0x1c3c40b8823103a) (w 0x264c0f28955020e 0x94400080c103d2 0x134053804d0ffe 0x7fc11780a2809b)) (q (w 0x177c1df821506d2 0x1e7417089530bc2 0x207440d8339009e 0x7a44c988191046) (w 0xa243ff862502e2 0x30a051c04d0002 0xcac33a40c188c2 0x20844f48ad10bba))) (q (q (w 0x15cc1e984050182 0x9642e285d70aea 0x206c19c804f03fa 0x1a8c1448819103a) (w 0x40f2895504a2 0x1363ff80a3009a 0xf840d8819312d1 0x17142f0820f0a2a)) (q (w 0x13c5c282e1038a 0x2064411881b0672 0x7a44c986a30512 0x28e0f2895504a2) (w 0x238c075831d0015 0x115c14f87b70552 0x27c5908813087e 0x1c3c40e8817028a)))))) (q (q (q (q (q (w 0xb9a04fc821020e 0xe94300832707a6 0x1e741b58129077e 0x5c43e78be30c4a) (w 0x30e40e881b02d6 0x189406bc04b0231 0x204c0f087b702ce 0x96c410809f0186)) (q (w 0x1bac3ff8251009a 0x27e00081ab0e0e 0x30e1a280d917c5 0x143419a836b17c5) (w 0x37c0568be28227 0x30c48086930226 0x2c8438a840705aa 0x1c3c12888170ad2))) (q (q (w 0x6ac37581070e8a 0x4bc05640df903a 0xe2419380d8815b 0x5c44608be30c4a) (w 0x118447084fb0762 0x2b206cc0df14ca 0x3644098be302de 0x96c144809f01be)) (q (w 0x206c3ff8251009a 0x55c3db409f8002 0x9c43e7856902ce 0xac40d88171026) (w 0x27c0268823103a 0x4083877b0e1e 0xb405d40ad8ffe 0x4410808903c2)))) (q (q (q (w 0x23427d402d813e 0x7fc2958adb1532 0xb40b8879d077e 0x2074015881b1026) (w 0x134000825b1046 0x2b43ff8251013e 0x12dc2b98b1a805b 0x30c2038309029a)) (q (w 0x205c2b48b210e2a 0x7a44c981070e1e 0x23c0e9881d0c6e 0x440d83d905e6) (w 0x13601687ff04a2 0x12c04e81770f39 0x23c0268625102a 0x6ac375881d1036))) (q (q (w 0x1363ff8001005a 0x20743ce83c306b9 0x41c3a2881702d2 0x94409f867d07da) (w 0x1ffc40d804d1046 0xfb40b5802d0002 0x4016813f0cfa 0xb602687ff04a2)) (q (w 0x3fc053404d80c6 0x2f82044c04d005a 0x3fc047c81501a2 0x206c04487ff005a) (w 0x19f4083877b1046 0x40d58707027e 0x1f3c0688034805b 0x8c201ac81b02ce))))) (q (q (q (q (w 0x1b4c064844d0546 0xb201ac0350f6e 0x1b4c2f2402d809a 0xa2411d816d0676) (w 0x13601687ff0002 0x2260e782f905b5 0xabc0b382110f9e 0x6144a486d30566)) (q (w 0x1664144822b0676 0xb441080011036 0x19f436087ff04a2 0x84c31283f0813b) (w 0x1b04026879d077a 0x27e016803b027e 0x2b60b3826d0f6d 0x1b04026879d013e))) (q (q (w 0xb4410803b027e 0x22a04fc063102e 0x19940358669005e 0x5440e581d50742) (w 0xfec0af84e105f2 0x9ac31288150096 0x1f3c19d82390306 0x5ac00a80d5030a)) (q (w 0x1343ce828b1292 0x1a04360809d0e0e 0xec1d4813f0356 0xa2436982511036) (w 0x1ffc04f816f0f6e 0x560318001005a 0x1b0437b807513a5 0x1ffc1288821027e)))) (q (q (q (w 0xbe000881b002a 0x63c11385451031 0x1edc4a48457030a 0xa2412d802f0da6) (w 0x4fc36088210ffe 0x205c0318001002a 0x5ac03087ce805f 0x13609f86c11292)) (q (w 0xbc0b786d300c6 0xa243ff881b002a 0x2a5c10140158002 0x163c00b81bb037a) (w 0x148c197831b0386 0x2d1c53b40178a7a 0x34c09780311026 0xa244a48291030a))) (q (q (w 0x4c2017c1670002 0x57c24180130152 0x1a2c34881cf01f6 0xac45cb875d0ec2) (w 0x59c3db802f055a 0x1b042fe8637028e 0x17141e9881b027e 0x255412880010672)) (q (w 0x2e5a009c01503ca 0x71413586650eba 0x29419d82390306 0x252414881850326) (w 0x1b042fe803b0c6e 0x206c0f48993027e 0x255412885c50002 0xbe00a802d03ca))))))) (q (q (q (q (q (q (w 0x2e5c3b080890d21 0x1f3c0178273036e 0x21440c83390026 0x17f431b80011036) (w 0x944351813f0cfa 0x1ffc00a81e512aa 0xaac4d9401380c6 0x60c0c285f11292)) (q (w 0xec12d81990a46 0x400980630a7a 0xb43ff813f0d82 0x63c0014013802a) (w 0x206c40c833903a6 0x7940f489930d46 0x4c3ff86370002 0x2fc400b400380c6))) (q (q (w 0x414480130006 0x212001c015005a 0x944009c821137a 0x5600080030ffe) (w 0x62c05281c512d1 0xb844a482910326 0x4001881b1046 0x9ec054866e805f)) (q (w 0xee1288289035a 0x71c1ab832108a1 0x14ec0c9803b0c72 0x5ec34286730e56) (w 0x171401781b70576 0xce441185e105c2 0x206c40b80851032 0x1b04083870f0b32)))) (q (q (q (w 0x264c351813f0cfa 0x255412885fd03d2 0xc00a87ff03ca 0x204a00ac001005a) (w 0x13c2eb80c10146 0x171400983d30512 0x543ff833904a2 0x400181e512aa)) (q (w 0xbe0208a94802b 0xee11a82ef01d9 0x205422b80d100ed 0x5407f88230466) (w 0x4fc33e81070ef6 0x206c3ff81ab0e0e 0xb8a020c0030002 0x84c1d8803b0476))) (q (q (w 0x205c020882100a2 0xee01680150512 0x23c00ac01501fd 0x1dec09f867d1036) (w 0x6ac3838823020e 0x1ffc01d80010006 0x5408788148077 0x401d87ff1036)) (q (w 0x97c1de812c802b 0x1c3c40b80c704c2 0x208201dc821020e 0x204c01d803502c2) (w 0x1ffc41188210056 0x19f4360877b002a 0x6ac38386fb027e 0xa240008003020e))))) (q (q (q (q (w 0x1bdc15c80e4806b 0x1dec38782510bb2 0x74c17b86c1020e 0x208c3ff813f0cfa) (w 0x2a427040418006 0x113c22381eb07ce 0x3fc40a82330946 0x1c3c02082cf09ba)) (q (w 0x208c0d58707020e 0x5d41f640418006 0xa2402682510da6 0x1363ff80010006) (w 0x3fc40a816b0039 0x20840208817009a 0x206c09f867d0ffe 0x5e200ec0350002))) (q (q (w 0x91421f823b00ba 0x6144a482ab182e 0x4fc360825b16b2 0x5e45e9834c806b) (w 0x259c46383b10ade 0x8ca020c1070ef6 0x104043843f01fe 0x52020c8171046)) (q (w 0x8ca015c0030056 0x59c07f87b70892 0x10405d802b1026 0x1ffc00a801d006a) (w 0x205c0008003005a 0x305c097800e8057 0x25240df82ab02e6 0x96c1288b59030a)))) (q (q (q (w 0x28540dc400f8512 0x26cc21482ab064e 0x11cc409821b025e 0x287c4ef8183087e) (w 0x2ddc0858239010e 0xac00781f10716 0x5400e853d0512 0x6ac37d813f0d82)) (q (w 0x4001802d0ffe 0x42431d8212801f 0x6cc01e8187031a 0x107c11588171162) (w 0x15bc50288c70762 0x96c1708bc1018a 0x3c19181d309fa 0x7a4356867d1326))) (q (q (w 0x1ffc40d8823027e 0x4001802d0512 0x1fc4000c01d002a 0x1f40b48a188007) (w 0x238c300400f81ea 0x26ac43483d3023e 0x1c1c37580bf01f2 0x43f880270356)) (q (w 0x1a740088530802b 0x48c48182790a2a 0x29d400a8813170a 0x10fc0ee881b0672) (w 0x84c37586a31326 0x6ac0f281e9045a 0x1fc42b480271032 0xed2008c001103a)))))) (q (q (q (q (q (w 0x560038b7901ea 0x3e413388e3006d 0x3e41da81a10816 0x4440b401d817e) (w 0x10dc24b83f08023 0x29bc21f88b502d2 0xa74116871500d6 0x6ac469800301f2)) (q (w 0x59c12f40118022 0x3a415282a70066 0x10fc22487b7058a 0x15a411681450426) (w 0x207400888130006 0x18c0534011902e 0x72008c01101fe 0x83428c402b84ce))) (q (q (w 0x91c3a2872506de 0xea4088852d077e 0x2064410879d170a 0xac016c8130ffe) (w 0xd600881710006 0x3e440c82231041 0xd408887250006 0xd40b8802c806b)) (q (w 0x1fc2016c81d0022 0x24201ac0010056 0xda40b281f301a6 0x91c43283a500d6) (w 0x238c0b8879d077e 0x71428a80710a5e 0x206c13c8339030a 0x1c943748813170a)))) (q (q (q (w 0xc3178111130e 0x206401a80110ffe 0xde0b88010806b 0x87c03282a10411) (w 0xc7c4ef80e3041e 0x188c02a8185116a 0x53c30b832706a2 0x10ec1c08411017a)) (q (w 0x60c3f488c3112a 0x3e4004816b05d6 0x41c3bd8461003a 0xe64411403d859a) (w 0x206c0b586230f9e 0x20543ce83bf024e 0xdc01e88130ffe 0x1dec33e87070006))) (q (q (w 0xb4083813f0356 0x207440c80350022 0x4201ac0ff005b 0x18c0fc403d82d6) (w 0xd40168b81007a 0x26428881f6805b 0xd63ce8a6f044a 0xa3420580290769)) (q (w 0x2062014c0f901e6 0x1ba401b881d006a 0xb6016811108ce 0xa01ac003004e) (w 0x29bc0d14037804e 0x440b883150f3a 0x19e40d586eb005a 0x207401a811108ce))))) (q (q (q (q (w 0x12f42a3808c8023 0xfac0858a7100d2 0x62016c4610022 0x1b2424c86b10606) (w 0xad200cc53d1542 0x1fec36987b308ae 0xd600880010fea 0x8ec008801b05b9)) (q (w 0xd4008829300fe 0x6e008816d0476 0x41c38783f7102d 0xac0b38813006b) (w 0x2fc0cb403d8006 0xd410288130083 0xc01e81670176 0x1c3c1b08816806b))) (q (q (w 0xd43178107007b 0x9ba01ac01b0c46 0x13642d87a7077a 0x26c42982bd008d) (w 0x204c0268447088a 0x44437482430082 0xe82020c1ab0e0e 0x145bc808303da)) (q (w 0x140cb8816800b 0xd40018011061e 0xac01d8812808f 0x104102403b8006) (w 0xec01e81670176 0xc01a8107008e 0x71412a401b8036 0xce4009881b05ae)))) (q (q (q (w 0x4444c387ff1046 0x20840248625001a 0x18bc0d588d3102e 0x3c0cb400d8006) (w 0x994601400f8006 0x2084223826f0027 0xa44098817001e 0x3600d8003001a)) (q (w 0x97c14a400f806e 0x18940b4801b902e 0x1e74056801a806b 0x205c01a86251042) (w 0xf243118256806b 0xfc440a801b0f9e 0xd40b4801b8ffe 0x21a201dc817001e))) (q (q (w 0x204c21f813501f2 0x31c10b86e90016 0x6c1de811101de 0xd400788210f3a) (w 0xec00680030736 0x3e0b8800d902e 0x1e4c0f9812502b1 0xd3425a82b70a66)) (q (w 0x176408181c905a6 0xf5c31288230176 0x11340a4830701b6 0xdc01588191026) (w 0x19f43b4816f0f6e 0x1f3c0d586fb027e 0x1ffc1d4877b02d6 0xbb41da401b9042)))))))) (q (q (q (q (q (q (q (w 0xd607c82f505fa 0x16d40cd81ef0481 0x125417a852b0f26 0x34c16983b1056e) (w 0x1ec2268a4b032a 0x11401a8813170a 0x1da43db80111032 0x44437487ff0752)) (q (w 0x20842ec879d00e6 0x61406589648077 0x9f41f681b50492 0xec1cd862f04b6) (w 0x12d4259834d0ade 0x208c14a80bb0bb2 0x1f3c00d80730c4a 0x1dec356867d02d6))) (q (q (w 0x20843ce83a9027e 0x5bc001800f0ffe 0x5ac006400f801a 0x180407c88dc801b) (w 0xc3c31180050232 0x1f3c0258be71046 0x3400887ff102a 0x41c3bd81ab0e0e)) (q (w 0xc013800f0006 0x43440d40059042 0x2f9c411862304fa 0x1ffc40a87cf0096) (w 0x19f44c38707001a 0x4fc08881ab0ef6 0x20840078005020e 0x1edc0ae879c800b)))) (q (q (q (w 0x2c0c3df400d902e 0x1c3c006400f8f2a 0xac006c813020e 0x5ac0018167006e) (w 0x185445c401b82d2 0x22fc45d83cf0876 0x60c5a9821d005e 0x4cc08a83ef0822)) (q (w 0x7401889ab05d6 0x54166803701f2 0x14008816b0006 0x4c0ab402782d2) (w 0x594035800f0892 0x283c00588170266 0xc00a816702d2 0x1ba4083870f1026))) (q (q (w 0x5ac01b801b0222 0x1b43df4013804e 0x75c0d5402b8f76 0x112403688328077) (w 0x34c015803b0276 0x6ac37d80130062 0x59c00d80271026 0x332009c16b006e)) (q (w 0x26045fe834b116e 0x5945c580430306 0x4d429e8a8f033a 0x3e400582f5076a) (w 0x6e077801102d2 0x3a013c06f0349 0x9c03983bd02ae 0x1ba4083870f02d2))))) (q (q (q (q (w 0x34c40b88130222 0x3e00d80ef05ea 0xe741a584770701 0x96c2b08623140a) (w 0x3c29e816905ca 0x440b581670036 0x3e0098003000a 0x59c09c80290019)) (q (w 0x3d40b482fd02ca 0xc077800f0736 0x1f62006c16b0026 0x10fc00587d70312) (w 0x208c0b1831d0452 0x189431788e30242 0xb14074816d002a 0xc10581110e4a))) (q (q (w 0x208a007c005001a 0x175c3a580bb06da 0x90c21f89d90066 0x5b4083877b001e) (w 0x5bc07482a5054e 0x140068003058a 0xca2007c16f102e 0x3e400e89ab017a)) (q (w 0x544714013802a 0x8ec17740158006 0x90c00dc3b10526 0x44012844902ae) (w 0x96083870f09ca 0x189411b801b0279 0x204c2728011004a 0x3400184e50026)))) (q (q (q (w 0xba007c817001e 0xbac3f481830216 0xb34008801d08c2 0x472009c0050006) (w 0xec40c2852b0622 0x292c1b282790a2a 0x232c02b8b850672 0xdc400885990002)) (q (w 0x44439286e91026 0x17f400a816500d6 0xc317800f0026 0x5540a44015800a) (w 0x44658b850672 0xdc400885fd0b32 0xafc08887251026 0x34c50781db0306))) (q (q (w 0xb34008862f002a 0x3c00980050006 0x12c03388228003 0x563ff87cf102a) (w 0x6ac3838813001a 0x6e000800f0026 0x7631180d70ffd 0x4c000800d0036)) (q (w 0x204a000c037001e 0x188c3178029002a 0xd2007c1ab0e0e 0x97c13a401381e6) (w 0x145429586250b56 0x33c2b78013170a 0x9f419c881b0ab6 0x1c9400888171032)))))) (q (q (q (q (q (w 0x340078111130e 0x230a007c0030002 0xc00280f9005a 0x6bc2b78bb28027) (w 0x2e1404085151496 0x9f419c881b14de 0x4fc35680111032 0x204c08887250dd2)) (q (w 0x3c0b8862f0026 0x7400a400f8002 0x3c01480139026 0x400681ab0e0e) (w 0x1ac13b400f8006 0x3e435688b5050a 0x4fc0c288e3034e 0x96c5ac8af90166))) (q (q (w 0x14f4000862f0c4a 0x4400780050736 0xfc40e6814a8003 0x1ffc40b88150096) (w 0x407c81ab0e0e 0x4a00ac00d0006 0x1052009c1ab0e0e 0x5400c88c308c2)) (q (w 0x4008801301f2 0x14006800f0006 0x206c14c81168003 0x1ffc40a87cf0096) (w 0x5a402540039702 0x504383879d1282 0x208c02887ff0356 0x3fc40a836b00c6)))) (q (q (q (w 0x205c0008b811036 0x5ac0008002800b 0x600080ff000a 0x18cc00040038c4e) (w 0x363188000800b 0x2007c1430001 0xbc40004011826e 0x563b380008027)) (q (w 0x200cc1df0001 0x178c000401b860a 0x9611f8000803b 0x2013c1050001) (w 0x2c400040298692 0xbe0558000805b 0x16fa000c0210001 0x8619987fd0b1a))) (q (q (w 0x20aa018c2530ce1 0xb7c42e4033809a 0x2bc0e3403590b6 0x14542ff805e806f) (w 0x13fc39283dd03ea 0x20cc4218111002a 0xee4138841065a 0xac01ec44901b9)) (q (w 0x10606980e70057 0x20543e782991045 0x8543ce40439036 0x11640d881d1046) (w 0x29a016c02d005d 0x5fc20c402f800a 0x9601283170352 0x11e41082971045))))) (q (q (q (q (w 0x592017c003005d 0x210a024c0790172 0x440e404b87f2 0x5b429c801c8003) (w 0x14ac0fd401d8012 0x206419c8053031e 0x5c191404d8fe2 0xc41344017805a)) (q (w 0x25b43db81bf0662 0x1a8c40c8339031e 0x205409f81e50d82 0x34c07588170fe2) (w 0x3412d80170816 0xbc016800b0072 0xb9402c4031800a 0x2c024800d04b6))) (q (q (w 0xbc01680050062 0x10fc0e381008017 0x1d2c2d980b70a56 0xfbc006800305fe) (w 0x25c4b3815307e6 0x59429c809502d2 0x1212018c00901e2 0x7d41ee84a30502)) (q (w 0x1eec3e480e1076e 0xac16c87b30f7e 0x234c38386fb007a 0x12c420402b8356) (w 0x5c001802b0fea 0x204c002800d04b6 0x2c050801d0062 0x1eda005c02f005a)))) (q (q (q (w 0x5a43a588210236 0x760d588d306c2 0xf4c40a81eb1035 0x1d2c0e3843f14ae) (w 0x14001801d02ce 0x7640b800d0016 0xae00180b512c9 0x840c883f910a9)) (q (w 0x20541ee803506d6 0xac40b81e512aa 0x96c00e88130006 0x16640168005001a) (w 0xa32005c00b005e 0x7600380f703c6 0x8640980af00b5 0x204c010816d0255))) (q (q (w 0x76002801c8063 0x1bec020807d00b1 0x96c01780170356 0x3400e8813000a) (w 0xc200bc00b005a 0x1400e80170126 0x59200bc00b0006 0x2cc5a6802101ce)) (q (w 0x7440983f91082 0x96c4218003000a 0x2c00b87f5001a 0xd82005c02f005a) (w 0xec42440178256 0xc6014800a8043 0x1d2c2d88275102d 0x4c00d8201040e))))))) (q (q (q (q (q (w 0x9c50781830032 0x67c12482588027 0xb0c0f289550026 0xb40598025057e) (w 0x34002800304b6 0x4e018802f0016 0x234c40b80171025 0xdc40b40198356)) (q (w 0x640b4816d0e96 0x1400180310026 0x96c059834e8027 0x20a43a582628033) (w 0x5c0198167104a 0x840d588d306c2 0x8c1468019169a 0x3d403e816500d6))) (q (q (w 0x140018013000e 0xbc005800d04b6 0x20540e0881a8017 0x340d58707102e) (w 0x2c0078011023e 0x4e29c81648017 0x4bc40a827f1041 0x5e36987b71046)) (q (w 0x277a00cc1710015 0x118404683811182 0x20745e881e68037 0x6c29581070e8a) (w 0x34c026401b8016 0x79421d83d30d46 0x2d6418c834113a2 0x2c230801b016a)))) (q (q (q (w 0x64016800d04b6 0x56c411401b8006 0xb2441040219036 0x148c40c40239046) (w 0x8c255852b04c6 0x208c537881b102a 0x8405a80050f9e 0x1b4c08387450ed2)) (q (w 0x3412d80190036 0x2c0b58003005a 0xd3c01580008037 0x3f40b2806b000a) (w 0xb4006825b0036 0x3c40b880128037 0xac01040098012 0x1d1400c800300b2))) (q (q (w 0x6c0028009020e 0xb4006825b0016 0x4e18a80448013 0x2cc00cc00500b1) (w 0xb400dc25b0026 0x4e0b880128043 0x11c295803f0031 0x1edc4098821089a)) (q (w 0x66083876904b6 0x5c400180210026 0x2c00680090052 0x118400f4009805a) (w 0x7e00e80088027 0x6e00680030035 0x7c0058171005a 0xc00280168043))))) (q (q (w 0x1600f88130042 0x5940b880130035 0x64000401381ea 0x4c006801d0006) (w 0x5c400280f502ca 0x2c0168009000e 0x40b7800a8003 0x3400180428003)) (w 0x4008800f023e 0x2a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  intro h32 h39 h55 h59 h61 h79 h80 h95 h96 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2526919 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4054,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1113 82),Z2117,Z3087⟩,⟨(R u79 Z340 79),(R u82 Z1328 82),Z2285,Z3392⟩,⟨Z569,Z1520,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3735⟩,⟨(R u82 Z910 82),Z1905,(R Z2776 u50 50),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4077 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1176 u95 95),Z2174,(R u127 (R u125 Z3151 125) 127)⟩,⟨Z406,(R Z1388 u95 95),Z2331,Z3524⟩,⟨Z624,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3786⟩,⟨Z961,(R u39 Z1969 39),(R Z2883 u55 55),Z3908⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4135,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1229 u96 96),Z2224,(R Z3200 u61 61)⟩,⟨Z455,Z1428,Z2367,Z3579⟩,⟨(R u79 Z659 79),(R (R Z1795 u97 97) u103 103),Z2680,Z3817⟩,⟨(R u82 Z1007 82),Z2028,(R (R Z2934 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨Z293,Z4163,Z293,Z293⟩,Z1274,Z2255,(R u63 Z3270 63)⟩,⟨Z532,(R Z1473 u61 61),(R u63 (R u39 Z2396 39) 63),Z3661⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1840 98),(R u125 Z2731 125),Z3847⟩,⟨Z1063,Z2080,Z2972,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1126,(R u34 Z2134 34),(R Z3094 u59 59)⟩,⟨Z357,Z1341,(R Z2300 u61 61),Z3439⟩,⟨(R Z588 u16 16),Z1546,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3741⟩,⟨Z924,(R u34 Z1916 34),Z2782,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2195 u59 59),(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),Z2338,Z3540⟩,⟨Z628,(R u39 Z1751 39),(R (R Z2646 u119 119) u123 123),Z3792⟩,⟨(R Z966 u81 81),(R (R u39 Z1981 39) u55 55),Z2904,Z3914⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4139,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,Z2230,(R u125 Z3211 125)⟩,⟨(R Z506 u66 66),Z1440,Z2371,Z3593⟩,⟨Z677,(R u34 Z1803 34),Z2691,Z3828⟩,⟨(R u82 Z1012 82),Z2054,(R u125 Z2944 125),Z3939⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4167,(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1286 u81 81),Z2259,Z3321⟩,⟨(R u79 Z544 79),Z1490,Z2449,Z3684⟩,⟨(R u80 (R u79 Z805 79) 80),(R u39 Z1855 39),Z2736,Z3858⟩,⟨(R Z1071 u81 81),(R Z2089 u33 33),Z2992,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1152 u55 55),(R u98 Z2152 98),Z3112⟩,⟨(R u80 Z381 80),(R Z1364 u59 59),(R u125 Z2312 125),Z3488⟩,⟨(R u80 Z598 80),(R Z1550 u96 96),Z2604,Z3759⟩,⟨Z936,(R u98 Z1936 98),Z2794,Z3885⟩⟩,⟨⟨⟨Z159,Z4123,Z159,Z159⟩,(R Z1204 u32 32),Z2205,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R u65 Z440 65),Z1402,Z2345,Z3553⟩,⟨(R Z640 u15 15),(R u39 Z1765 39),Z2654,Z3803⟩,⟨(R u18 Z974 18),Z2011,(R (R Z2909 u119 119) u128 128),Z3918⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1248,Z2236,(R u63 Z3235 63)⟩,⟨(R Z511 u66 66),(R Z1445 u96 96),Z2377,Z3606⟩,⟨Z691,(R u98 Z1826 98),Z2700,Z3833⟩,⟨Z1037,(R Z2060 u103 103),(R u125 Z2956 125),Z3950⟩⟩,⟨⟨(R u39 Z307 39),(R u18 Z1299 18),Z2266,Z3327⟩,⟨(R u79 Z551 79),(R Z1494 u95 95),(R Z2460 u16 16),Z3703⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z1877 u33 33),Z2755,Z3862⟩,⟨(R u18 Z1083 18),Z2102,Z3004,(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4073 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1156,(R u98 Z2160 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u80 Z393 80),Z1369,(R u125 Z2322 125),Z3496⟩,⟨(R u80 Z610 80),(R u63 Z1571 63),(R (R Z2619 u55 55) u59 59),Z3764⟩,⟨Z950,(R u98 Z1944 98),Z2859,Z3900⟩⟩,⟨⟨⟨Z194,Z4129,Z194,Z194⟩,Z1215,(R Z2220 u123 123),Z3196⟩,⟨(R u65 Z447 65),Z1414,Z2356,Z3574⟩,⟨(R u79 Z648 79),Z1781,Z2665,Z3809⟩,⟨(R u82 Z997 82),(R u39 Z2018 39),Z2920,Z3929⟩⟩,⟨⟨⟨Z249,Z4159,Z249,Z249⟩,Z1262,Z2250,(R u63 Z3265 63)⟩,⟨Z520,Z1464,(R u63 Z2385 63),Z3635⟩,⟨(R u80 Z699 80),(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3840⟩,⟨Z1051,Z2070,Z2966,Z3956⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1319 82),Z2273,Z3335⟩,⟨(R u79 Z557 79),Z1508,(R u80 Z2479 80),Z3721⟩,⟨(R (R u80 Z829 80) u96 96),(R (R Z1899 u97 97) u103 103),Z2762,Z3868⟩,⟨(R u82 Z1103 82),(R Z2112 u97 97),(R Z3016 u114 114),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4055,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1114 82),(R u34 Z2122 34),Z3091⟩,⟨(R u79 Z343 79),(R u82 Z1329 82),Z2294,Z3399⟩,⟨Z573,Z1532,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3737⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1906 34),(R Z2778 u50 50),Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4078 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1177 u95 95) u119 119),Z2179,(R u127 (R u125 Z3152 125) 127)⟩,⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),Z2332,Z3536⟩,⟨Z625,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3787⟩,⟨Z962,(R u39 Z1971 39),(R Z2884 u55 55),Z3909⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4136,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1232 u96 96),Z2227,(R Z3201 u61 61)⟩,⟨Z460,Z1429,Z2368,Z3582⟩,⟨(R u79 Z660 79),(R u34 Z1800 34),Z2681,Z3823⟩,⟨(R u82 Z1009 82),Z2031,(R (R Z2935 u59 59) u61 61),Z3936⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4164,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1277,Z2256,(R u63 Z3272 63)⟩,⟨(R u79 Z539 79),(R u125 Z1480 125),(R u63 (R u39 Z2399 39) 63),Z3680⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1841 98),Z2733,Z3848⟩,⟨Z1064,Z2083,Z2977,(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4061,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1129,(R u98 Z2145 98),(R Z3095 u59 59)⟩,⟨(R Z374 u16 16),Z1342,(R Z2302 u61 61),Z3441⟩,⟨(R Z590 u16 16),(R Z1547 u96 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3745⟩,⟨Z926,(R u34 Z1917 34),Z2783,Z3882⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,Z1182,(R Z2196 u59 59),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z429,Z1394,Z2339,Z3542⟩,⟨Z637,(R u39 Z1752 39),Z2647,Z3794⟩,⟨(R Z967 u81 81),(R (R u39 Z1982 39) u55 55),(R (R Z2906 u119 119) u128 128),Z3915⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4140,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1236,Z2232,Z3220⟩,⟨(R Z507 u66 66),(R Z1441 u96 96),Z2374,Z3594⟩,⟨Z680,(R u34 Z1810 34),(R Z2696 u114 114),Z3829⟩,⟨Z1023,Z2056,(R u125 Z2945 125),Z3943⟩⟩,⟨⟨Z300,Z1288,Z2261,Z3323⟩,⟨(R u79 Z545 79),(R u125 Z1491 125),Z2456,Z3686⟩,⟨(R u80 (R u79 Z807 79) 80),(R u39 Z1866 39),(R u125 Z2744 125),Z3859⟩,⟨(R Z1072 u81 81),Z2091,Z2994,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4068 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1153 u55 55),(R u98 Z2154 98),Z3113⟩,⟨Z386,(R Z1365 u59 59),(R u125 Z2319 125),Z3489⟩,⟨(R u80 Z603 80),(R Z1552 u96 96),Z2610,Z3760⟩,⟨Z937,(R u98 Z1937 98),Z2795,Z3886⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4124,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1211,Z2211,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u65 Z441 65),Z1403,Z2348,Z3560⟩,⟨(R u79 Z645 79),Z1766,Z2655,Z3805⟩,⟨(R u18 Z981 18),(R u39 Z2013 39),(R (R Z2910 u119 119) u128 128),Z3923⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1251,Z2240,(R u63 Z3236 63)⟩,⟨Z512,(R Z1446 u96 96),Z2378,Z3613⟩,⟨(R Z693 u16 16),(R u98 Z1827 98),Z2706,Z3835⟩,⟨Z1038,Z2064,(R u125 Z2957 125),Z3951⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1303 18),Z2268,Z3328⟩,⟨Z554,Z1500,(R Z2461 u16 16),Z3716⟩,⟨(R u80 Z814 80),Z1886,Z2756,Z3863⟩,⟨(R u18 Z1087 18),Z2103,Z3007,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4074 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1158,(R u98 Z2163 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u80 Z396 80),Z1370,(R Z2324 u111 111),Z3500⟩,⟨Z611,(R (R Z1574 u15 15) u32 32),(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨Z951,(R u98 Z1948 98),Z2872,Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4130,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1218,(R (R Z2221 u111 111) u123 123),Z3197⟩,⟨(R u65 Z449 65),(R Z1420 u32 32),Z2357,Z3575⟩,⟨(R u79 Z656 79),Z1792,(R Z2673 u50 50),Z3810⟩,⟨(R u82 Z998 82),(R u39 Z2019 39),Z2922,Z3930⟩⟩,⟨⟨⟨Z261,Z4160,Z261,Z261⟩,Z1264,Z2252,(R u63 Z3266 63)⟩,⟨Z521,(R Z1469 u61 61),(R u63 Z2388 63),Z3639⟩,⟨(R u80 Z701 80),(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3841⟩,⟨Z1052,Z2074,Z2968,Z3957⟩⟩,⟨⟨Z329,(R u82 Z1322 82),Z2275,Z3337⟩,⟨Z558,Z1509,(R (R Z2482 u111 111) u128 128),Z3722⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1900 u97 97) u103 103),Z2763,Z3873⟩,⟨(R u82 Z1107 82),(R Z2114 u97 97),(R Z3017 u114 114),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4056,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),(R u34 Z2125 34),(R Z3092 u59 59)⟩,⟨(R Z349 u103 103),(R u82 Z1332 82),(R Z2297 u61 61),Z3410⟩,⟨Z574,Z1534,Z2525,Z3738⟩,⟨Z917,(R u34 Z1910 34),(R Z2779 u50 50),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1179 u95 95) u119 119),(R Z2191 u59 59),(R u127 (R u125 Z3153 125) 127)⟩,⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),Z2333,Z3538⟩,⟨Z626,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2644 u123 123),Z3789⟩,⟨Z963,(R (R u39 Z1979 39) u55 55),Z2897,Z3912⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4137,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1233 u96 96),Z2228,(R u125 Z3208 125)⟩,⟨Z472,Z1430,Z2369,Z3589⟩,⟨Z669,(R u34 Z1801 34),Z2682,Z3826⟩,⟨(R u82 Z1010 82),Z2051,(R (R Z2938 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4165,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1280,Z2257,Z3317⟩,⟨Z541,(R u125 Z1482 125),Z2435,Z3682⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1852,(R u125 Z2734 125),Z3849⟩,⟨Z1065,(R Z2086 u33 33),(R Z2989 u50 50),Z4024⟩⟩⟩,⟨⟨⟨⟨Z88,Z4062,Z88,Z88⟩,Z1135,(R u98 Z2148 98),(R Z3096 u59 59)⟩,⟨(R Z375 u16 16),Z1344,(R u125 Z2308 125),Z3445⟩,⟨(R Z591 u16 16),(R Z1548 u96 96),Z2594,Z3756⟩,⟨Z934,(R u34 Z1922 34),Z2789,Z3883⟩⟩,⟨⟨⟨Z146,Z4120,Z146,Z146⟩,Z1192,Z2198,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u65 Z434 65),Z1397,Z2341,Z3543⟩,⟨Z638,(R u39 Z1763 39),Z2652,Z3799⟩,⟨(R Z969 u81 81),(R (R u39 Z1983 39) u55 55),(R (R Z2907 u119 119) u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1245,Z2233,Z3222⟩,⟨(R Z509 u66 66),(R Z1442 u96 96),Z2375,Z3595⟩,⟨Z681,(R u34 Z1811 34),(R Z2697 u114 114),Z3830⟩,⟨Z1025,Z2057,Z2946,Z3945⟩⟩,⟨⟨(R u39 Z304 39),(R u18 Z1290 18),Z2262,Z3324⟩,⟨Z548,(R u125 Z1492 125),(R Z2458 u16 16),Z3688⟩,⟨(R u80 (R u79 Z808 79) 80),(R u39 Z1867 39),(R Z2749 u119 119),Z3860⟩,⟨(R Z1074 u81 81),Z2093,Z2995,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4069 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u55 55),(R u98 Z2157 98),Z3117⟩,⟨(R u80 Z387 80),(R Z1366 u59 59),Z2320,Z3493⟩,⟨Z607,(R u63 Z1566 63),(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨(R Z938 u17 17),(R u98 Z1942 98),(R Z2801 u114 114),Z3895⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4127,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1212,(R (R Z2217 u111 111) u123 123),(R u125 Z3175 125)⟩,⟨(R u65 Z443 65),Z1404,Z2349,Z3561⟩,⟨(R u79 Z646 79),(R Z1770 u33 33),Z2656,Z3806⟩,⟨(R u18 Z983 18),(R u39 Z2015 39),(R Z2911 u128 128),Z3924⟩⟩,⟨⟨⟨Z244,Z4157,Z244,Z244⟩,Z1254,Z2241,(R u63 Z3246 63)⟩,⟨Z515,Z1447,Z2379,Z3620⟩,⟨(R Z694 u16 16),(R u98 Z1828 98),Z2707,Z3837⟩,⟨Z1043,Z2065,(R Z2962 u123 123),Z3952⟩⟩,⟨⟨(R u39 Z316 39),(R u18 Z1308 18),Z2269,Z3331⟩,⟨(R u79 Z555 79),Z1506,(R u80 Z2474 80),Z3718⟩,⟨(R u80 Z816 80),Z1887,Z2757,Z3864⟩,⟨(R u18 Z1089 18),Z2106,(R Z3012 u114 114),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4075 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1161,Z2166,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u80 Z399 80),Z1375,Z2329,Z3506⟩,⟨Z615,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2623,Z3774⟩,⟨Z952,(R u98 Z1950 98),(R Z2880 u55 55),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,(R (R Z2222 u111 111) u123 123),(R Z3198 u61 61)⟩,⟨(R u65 Z450 65),Z1423,Z2358,Z3577⟩,⟨(R u79 Z657 79),(R (R Z1793 u97 97) u103 103),Z2678,Z3813⟩,⟨(R u82 Z999 82),(R u39 Z2020 39),Z2932,Z3931⟩⟩,⟨⟨⟨Z262,Z4161,Z262,Z262⟩,Z1265,Z2253,(R u63 Z3267 63)⟩,⟨Z522,(R Z1470 u61 61),(R u63 (R u39 Z2390 39) 63),Z3641⟩,⟨Z722,(R u98 Z1838 98),(R (R Z2724 u55 55) u61 61),Z3842⟩,⟨Z1053,Z2076,Z2969,Z3958⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1323 82),Z2276,Z3339⟩,⟨Z562,Z1510,Z2488,Z3724⟩,⟨(R u82 Z906 82),(R (R Z1901 u97 97) u103 103),Z2767,Z3874⟩,⟨(R u82 Z1108 82),(R Z2115 u97 97),Z3071,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1120 82),(R u34 Z2128 34),(R Z3093 u59 59)⟩,⟨Z353,Z1337,(R Z2299 u61 61),Z3437⟩,⟨(R Z586 u16 16),Z1545,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3739⟩,⟨Z922,(R u34 Z1911 34),Z2781,Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4115,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2193 u59 59),(R u127 (R u125 Z3154 125) 127)⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),Z2336,Z3539⟩,⟨Z627,Z1746,(R (R Z2645 u119 119) u123 123),Z3791⟩,⟨(R Z964 u81 81),(R u39 Z1980 39),Z2898,Z3913⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4138,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1234 u96 96),Z2229,(R u125 Z3209 125)⟩,⟨Z497,Z1436,Z2370,Z3591⟩,⟨Z671,(R u34 Z1802 34),Z2690,Z3827⟩,⟨(R u82 Z1011 82),Z2053,(R u125 Z2943 125),Z3938⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4166,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1285 u81 81),Z2258,Z3318⟩,⟨(R u79 Z543 79),(R u125 Z1483 125),Z2446,Z3683⟩,⟨(R u80 (R u79 Z804 79) 80),(R u39 Z1854 39),(R u125 Z2735 125),Z3854⟩,⟨(R Z1070 u81 81),(R Z2088 u33 33),(R Z2991 u50 50),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4063,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1151 u55 55),(R u98 Z2151 98),Z3111⟩,⟨(R Z378 u16 16),(R Z1363 u59 59),Z2309,Z3458⟩,⟨(R u80 Z597 80),(R Z1549 u96 96),Z2598,Z3758⟩,⟨Z935,(R u98 Z1932 98),Z2793,Z3884⟩⟩,⟨⟨⟨Z158,Z4122,Z158,Z158⟩,Z1201,Z2200,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u65 Z437 65),Z1398,Z2343,Z3546⟩,⟨(R Z639 u15 15),(R u39 Z1764 39),Z2653,Z3801⟩,⟨(R u18 Z972 18),(R (R u39 Z1984 39) u55 55),(R Z2908 u119 119),Z3917⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1247,Z2235,(R Z3229 u128 128)⟩,⟨(R Z510 u66 66),(R Z1443 u96 96),Z2376,Z3596⟩,⟨Z690,(R u34 Z1813 34),(R Z2699 u114 114),Z3831⟩,⟨Z1032,(R Z2059 u103 103),Z2948,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨Z306,(R u18 Z1297 18),Z2265,Z3325⟩,⟨(R u79 Z550 79),(R u125 Z1493 125),(R Z2459 u16 16),Z3697⟩,⟨(R u80 (R u79 Z810 79) 80),(R u39 Z1868 39),Z2753,Z3861⟩,⟨Z1076,Z2094,Z3003,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4070 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1155 u55 55),(R u98 Z2158 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u80 Z388 80),(R Z1367 u59 59),(R u125 Z2321 125),Z3495⟩,⟨(R u80 Z609 80),(R u63 Z1568 63),(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨Z948,(R u98 Z1943 98),(R Z2804 u114 114),Z3896⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4128,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1214,(R (R Z2219 u111 111) u123 123),Z3177⟩,⟨(R u65 Z446 65),Z1410,Z2354,Z3572⟩,⟨(R u79 Z647 79),Z1780,Z2664,Z3808⟩,⟨(R u18 Z985 18),(R u39 Z2016 39),Z2912,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,Z4158,Z247,Z247⟩,(R Z1256 u17 17),Z2242,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z516,Z1455,Z2380,Z3632⟩,⟨(R Z695 u16 16),(R u98 Z1829 98),Z2710,Z3839⟩,⟨(R Z1044 u17 17),Z2067,Z2965,Z3955⟩⟩,⟨⟨(R u39 Z319 39),(R u82 Z1316 82),Z2271,Z3333⟩,⟨(R u79 Z556 79),Z1507,(R u80 Z2476 80),Z3719⟩,⟨(R u80 Z818 80),Z1898,Z2761,Z3866⟩,⟨(R u18 Z1094 18),(R Z2111 u97 97),(R Z3015 u114 114),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4076 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1167,Z2170,(R Z3123 u128 128)⟩,⟨Z402,Z1381,Z2330,Z3521⟩,⟨Z618,(R u98 Z1735 98),Z2630,Z3784⟩,⟨Z960,Z1955,(R Z2881 u55 55),Z3907⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4132,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1227,Z2223,(R Z3199 u61 61)⟩,⟨(R u65 Z452 65),Z1424,Z2359,Z3578⟩,⟨(R u79 Z658 79),(R (R Z1794 u97 97) u103 103),Z2679,Z3816⟩,⟨(R u82 Z1000 82),(R u39 Z2021 39),(R (R Z2933 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨Z283,Z4162,Z283,Z283⟩,Z1273,Z2254,(R u63 Z3269 63)⟩,⟨Z528,(R Z1471 u61 61),(R u63 Z2394 63),Z3642⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z3845⟩,⟨Z1057,Z2077,Z2971,Z3959⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1325 82),Z2283,Z3341⟩,⟨Z565,Z1519,Z2499,Z3733⟩,⟨(R u82 Z907 82),(R (R Z1904 u97 97) u103 103),Z2768,Z3875⟩,⟨(R u82 Z1109 82),(R Z2116 u97 97),Z3085,(R (R Z4050 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
