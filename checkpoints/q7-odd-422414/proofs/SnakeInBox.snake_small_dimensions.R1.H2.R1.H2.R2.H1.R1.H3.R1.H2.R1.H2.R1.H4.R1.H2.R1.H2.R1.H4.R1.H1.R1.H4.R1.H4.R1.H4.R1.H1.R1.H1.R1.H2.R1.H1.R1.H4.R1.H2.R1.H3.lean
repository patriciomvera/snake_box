import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2570768 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128658296356966) (lf 90119) (lf 90119)) (lf 129204361732267) (lf 14430150867) (lf 3408183)) (node (lf 7674638256168252850312) (lf 12282405043) (lf 1810525) (lf 3195235)) (node (lf 50029859659787) (lf 33539064422427) (lf 128108407095464) (lf 9664503824)) (node (lf 10805829785) (lf 5839052807) (lf 1693419987324829752) (lf 102266258800686))) (node (node (lf 92919001391241) (lf 11611234445) (lf 16443449557) (lf 3211583)) (node (lf 12147990677) (lf 12416622771) (lf 121510666338460) (lf 3539307)) (node (lf 51129505521691) (lf 68723570860077) (lf 8389501035) (lf 10201374744)) (node (lf 1876141) (lf 15638077641) (lf 3326211) (lf 15369420854))) (node (node (lf 112711552966797) (lf 97318524510351) (lf 118761685827734) (lf 3457357)) (node (lf 118208171548823) (lf 11437260579666835947558) (lf 133056343867619) (lf 3252619)) (node (lf 1302559) (lf 4228341791) (lf 1990771) (lf 15369207836)) (node (lf 127005875364007) (lf 14631403723) (lf 3408159) (lf 14362001475))) (node (node (lf 11678122127) (lf 97318524526737) (lf 119311441764505) (lf 3359067)) (node (lf 101715094446217) (lf 66524279136281) (lf 128108608643271) (lf 3383707)) (node (lf 87421510402190) (lf 811075) (lf 68727329415253) (lf 128653464518686)) (node (lf 12416589993) (lf 15906480269) (lf 3424553) (lf 15369715802)))) (node (node (node (node (lf 1006706695) (lf 133056611369066) (lf 1006706695) (lf 1006706695)) (lf 128654538801323) (lf 14698602707) (lf 3522871)) (node (lf 1466517) (lf 16308936883) (lf 6241869853) (lf 3408231)) (node (lf 10671595675) (lf 11584834534455803985946) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 10805813393) (lf 14362935495) (lf 68726792364093) (lf 11677769774))) (node (node (lf 109962438312073) (lf 15906218125) (lf 16443416725) (lf 3178821)) (node (lf 17044108140551) (lf 12416622741) (lf 23623073880) (lf 3375473)) (node (lf 85837127663781805736230924) (lf 11658617006051033448476) (lf 68726792478765) (lf 133051108442136)) (node (lf 30239724216359) (lf 15638012041) (lf 3514795) (lf 12214796342))) (node (node (lf 1140973579) (lf 96768768688294) (lf 5973401673) (lf 3457359)) (node (lf 14429905047) (lf 101717107957927) (lf 860261) (lf 3449251)) (node (lf 18144022421519) (lf 11732412989545260630046) (lf 1666395641519816754) (lf 10469965852)) (node (lf 1384489) (lf 6241755211) (lf 3522847) (lf 16241279043))) (node (node (lf 10035244958226898321416) (lf 11879686289) (lf 1794139) (lf 3490139)) (node (lf 7969714099905612644488) (lf 12416639157) (lf 1044962122311188646) (lf 3506559)) (node (lf 18144022437905) (lf 1745097) (lf 68727329169461) (lf 11677319203)) (node (lf 15637749897) (lf 22414966798) (lf 3326251) (lf 14630715482)))) (node (node (node (node (lf 2617434119) (lf 16241361010) (lf 2617434119) (lf 2617434119)) (lf 4094009387) (lf 6241820755) (lf 3326265)) (node (lf 1728663) (lf 16308986035) (lf 6241820701) (lf 3211625)) (node (lf 14698127515) (lf 103916399583387) (lf 130307900334283) (lf 86871619387416)) (node (lf 417827) (lf 7047028807) (lf 1711436585126035516) (lf 133052584837166))) (node (node (lf 5033287691) (lf 34637904994343) (lf 1540279456911474758) (lf 3293509)) (node (lf 47832447000599) (lf 9002857885867424759956) (lf 193520221224992) (lf 3482023)) (node (lf 103914386137229) (lf 12685107357) (lf 130307900154029) (lf 10469269532)) (node (lf 56628540203047) (lf 5167996939) (lf 3375377) (lf 119859250413626))) (node (node (lf 3154255887) (lf 1450033) (lf 66526426882073) (lf 3293523)) (node (lf 84628054144109948558278664) (lf 101167352135830) (lf 1908965) (lf 3219847)) (node (lf 10551816850933027094542) (lf 1548449) (lf 134156727894226) (lf 100066161770526)) (node (lf 3825606697) (lf 14832738507) (lf 3227941) (lf 14362124374))) (node (node (lf 97316511015053) (lf 32439284441139) (lf 1558296054712582170) (lf 3375457)) (node (lf 7969822190145161560200) (lf 12416622745) (lf 8121032807) (lf 86871082516496)) (node (lf 2214830105) (lf 125358554317000) (lf 134706416615604) (lf 14630469667)) (node (lf 58827831877675) (lf 50033618231379) (lf 3506479) (lf 15704342629)))) (node (node (node (lf 13745036271623) (lf 4094009357) (lf 14564368595) (lf 3522875)) (node (lf 29139004497941) (lf 3557187605) (lf 105181121517887267174711324) (lf 3391851)) (node (lf 120409073901723) (lf 103366643761306) (lf 129758144512170) (lf 102264782405656)) (node (lf 1417385) (lf 14564270279) (lf 3195139) (lf 12214362166))) (node (node (lf 1155085) (lf 11142112670088899674126) (lf 118761685926086) (lf 3342663)) (node (lf 10671562903) (lf 31339772796951) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 8117414157133615939732) (lf 12684992669) (lf 202317388120112) (lf 10469531676)) (node (lf 88859811120682653817520134) (lf 7181262859) (lf 3522841) (lf 128655343566906))) (node (node (lf 2080497671) (lf 3288702993) (lf 8120901705) (lf 3408215)) (node (lf 84122774184073) (lf 31339772813337) (lf 1612345848116297798) (lf 3441021)) (node (lf 720663361889681550) (lf 103366442483872) (lf 133605831098546) (lf 119857371365406)) (node (lf 11879653543) (lf 15906513101) (lf 3162407) (lf 133055269191766))) (node (node (lf 114910844690577) (lf 11289668611578937106466) (lf 120960977617050) (lf 3490145)) (node (lf 50029859676187) (lf 34638710399027) (lf 8121032777) (lf 102264245534736)) (node (lf 88521357631641) (lf 4899528711) (lf 66527500640313) (lf 16241279011)) (node (lf 90067113590792198824411146) (lf 12470404365078758056002) (lf 3244337) (lf 983141))))) (node (node (node (node (node (lf 286727) (lf 133056342933606) (lf 286727) (lf 286727)) (lf 129205167038635) (lf 133605361361107) (lf 3424567)) (node (lf 7674638256168252833928) (lf 133602945179827) (lf 6241869909) (lf 3309923)) (node (lf 50031738740763) (lf 32439015923739) (lf 1925227) (lf 15369109520)) (node (lf 10805829777) (lf 6912794631) (lf 68727329366109) (lf 11677491246))) (node (node (lf 110511187435657) (lf 15906218155) (lf 14564368533) (lf 3326271)) (node (lf 99516339658901) (lf 12685058227) (lf 121510666272924) (lf 3244397)) (node (lf 33537051025429) (lf 68723570860061) (lf 7315742797) (lf 15369175064)) (node (lf 1876149) (lf 14027399305) (lf 3350935) (lf 126456051843126))) (node (node (lf 112161729937549) (lf 97318524477583) (lf 118211594469526) (lf 3359055)) (node (lf 118209782161559) (lf 11437260579666835947542) (lf 133056612303075) (lf 3375481)) (node (lf 18144022454295) (lf 4228309039) (lf 64329148555347) (lf 126454307012636)) (node (lf 100067236446375) (lf 15705145547) (lf 3440927) (lf 1876035))) (node (node (lf 1187857) (lf 11879702697) (lf 119311441666201) (lf 3391835)) (node (lf 119309428007061) (lf 66524279119897) (lf 127008828350631) (lf 3408255)) (node (lf 1318945) (lf 696393) (lf 68727329415221) (lf 133051511095326)) (node (lf 11879653513) (lf 5033746447) (lf 3162411) (lf 126458467762266)))) (node (node (node (node (lf 1543626759) (lf 15704457322) (lf 1543626759) (lf 1543626759)) (lf 128655344107691) (lf 16309215443) (lf 3211577)) (node (lf 1728661) (lf 12550856883) (lf 68725718605901) (lf 3424615)) (node (lf 102815008792731) (lf 11584825526706189451290) (lf 1630362445917470762) (lf 9664659472)) (node (lf 10805780625) (lf 15436677319) (lf 1711436585663037532) (lf 15369355310))) (node (node (lf 5033271307) (lf 8707709976289488486540) (lf 1761367) (lf 3195205)) (node (lf 30238650343447) (lf 16443187381) (lf 193520221224992) (lf 3408241)) (node (lf 86322065875085) (lf 11658900734476825231388) (lf 8389501005) (lf 10201530392)) (node (lf 56628003282983) (lf 1663051) (lf 3547567) (lf 12214829110))) (node (node (lf 1140973575) (lf 96768768688270) (lf 8120901719) (lf 3490127)) (node (lf 118209782210711) (lf 101717107859607) (lf 893029) (lf 3473785)) (node (lf 17044242358287) (lf 1548473) (lf 1666395641519685682) (lf 10469998620)) (node (lf 3288670247) (lf 7315628109) (lf 3211553) (lf 983107))) (node (node (lf 10035244966473436872716) (lf 11879653521) (lf 51133398212635) (lf 3244381)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 127558852591782) (lf 3539327)) (node (lf 2214846489) (lf 1876169) (lf 112434528969722038816768052) (lf 12214255651)) (node (lf 1400875) (lf 22414934030) (lf 3359023) (lf 14630748250)))) (node (node (node (node (lf 4764917767) (lf 1015928) (lf 4764917767) (lf 4764917767)) (lf 7315234859) (lf 7852433491) (lf 3359035)) (node (lf 1466523) (lf 1482805) (lf 8389369933) (lf 3309929)) (node (lf 120409073885339) (lf 102816351084699) (lf 130307900137643) (lf 10200834072)) (node (lf 811043) (lf 7047028745) (lf 3129406) (lf 11677925422))) (node (node (lf 2885902347) (lf 26941189316623) (lf 1540279456911474710) (lf 3342661)) (node (lf 30238650327047) (lf 1499191) (lf 1859683) (lf 3506545)) (node (lf 121508719730829) (lf 103916399665309) (lf 130307430383788) (lf 95667980976156)) (node (lf 56628540137479) (lf 58829040082955) (lf 3490065) (lf 12483076154))) (node (node (lf 25840603750411) (lf 3288719405) (lf 8120901717) (lf 3342675)) (node (lf 84628054252200188107210772) (lf 101167352037526) (lf 1941733) (lf 3375485)) (node (lf 10551816850382935736334) (lf 1515697) (lf 134156727894194) (lf 102265185058846)) (node (lf 7046832169) (lf 15906480331) (lf 3260709) (lf 15369683030))) (node (node (lf 97316511015049) (lf 63225610018867) (lf 1558295504352788506) (lf 3408225)) (node (lf 1269787) (lf 12416524441) (lf 7047274569) (lf 9663963152)) (node (lf 2214830097) (lf 1630279) (lf 134705476960436) (lf 1876003)) (node (lf 32438747488267) (lf 63227757764691) (lf 3522863) (lf 15705350250)))) (node (node (node (lf 22541666230281) (lf 7315365933) (lf 14832804051) (lf 3244349)) (node (lf 46731190542357) (lf 4094107701) (lf 121510733455517) (lf 3441003)) (node (lf 14698373275) (lf 102816283967642) (lf 129758144315562) (lf 10201096216)) (node (lf 1482921) (lf 15638012103) (lf 3227907) (lf 117659958689846))) (node (node (lf 42333143965709) (lf 11142112670088899641358) (lf 972895731106496662) (lf 3424585)) (node (lf 12282175639) (lf 34638441930775) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 8117414157133615939724) (lf 851282596235411612) (lf 24696946736) (lf 117658213859356)) (node (lf 100617059377319) (lf 58829979607051) (lf 3244315) (lf 133053390143546))) (node (node (lf 3154370575) (lf 3288670225) (lf 5973286937) (lf 3424599)) (node (lf 101715094462613) (lf 66524279136309) (lf 1612345848116297766) (lf 3473789)) (node (lf 87971601793174) (lf 581699) (lf 2007157) (lf 10604027934)) (node (lf 12416524455) (lf 14027432077) (lf 3211559) (lf 14362280022))) (node (node (lf 6493974569610265067656) (lf 11289920813158069854242) (lf 120960977551514) (lf 3514795)) (node (lf 50029725442059) (lf 34638710399019) (lf 8121032745) (lf 9664225296)) (node (lf 88521357631633) (lf 56630687899719) (lf 1693419988130267224) (lf 983075)) (node (lf 90068884478223274941366282) (lf 12470512451469814947906) (lf 3162419) (lf 1876088))))) (node (node (node (node (node (lf 548871) (lf 15436021862) (lf 548871) (lf 548871)) (lf 129205167055019) (lf 16309199059) (lf 3473719)) (node (lf 1237141) (lf 12550840499) (lf 6241869901) (lf 3342691)) (node (lf 10404224882845128286218) (lf 11584834534455804051498) (lf 59930565173323) (lf 126453501706256)) (node (lf 88521223381137) (lf 98531217821732469624815622) (lf 68727329366077) (lf 117659421818926))) (node (node (lf 110512261243017) (lf 15906250925) (lf 16443482325) (lf 3350935)) (node (lf 117108525703317) (lf 16443154611) (lf 121510263619740) (lf 3342701)) (node (lf 51129237069837) (lf 68723570810909) (lf 7315742765) (lf 126454038577176)) (node (lf 125356406571176) (lf 15638143177) (lf 3449251) (lf 128655075131446))) (node (node (lf 112161730035853) (lf 96218744414351) (lf 1777753) (lf 3408207)) (node (lf 12282224791) (lf 11437260579666835849238) (lf 1876069) (lf 3408249)) (node (lf 18144022454287) (lf 4228309023) (lf 64329148424243) (lf 128653330300956)) (node (lf 126455515512999) (lf 15705260235) (lf 3473695) (lf 15435874371))) (node (node (lf 26940249612303) (lf 97318524493969) (lf 119311374647496) (lf 3440987)) (node (lf 119309428007049) (lf 66524279021593) (lf 127558852821190) (lf 3441023)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 68727597867093) (lf 10604183582)) (node (lf 15637815465) (lf 22414966854) (lf 3244331) (lf 128657491050586)))) (node (node (node (node (lf 2617368583) (lf 15704490090) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 16309248211) (lf 3277113)) (node (lf 1269911) (lf 133603213631667) (lf 68725718605853) (lf 3457383)) (node (lf 120407194837147) (lf 11584834533905444192282) (lf 1630362445917274154) (lf 9664692240)) (node (lf 319523) (lf 1646665) (lf 1711436585663037500) (lf 126455514972206))) (node (node (lf 1812062219) (lf 1433647) (lf 48934106587159) (lf 3227973)) (node (lf 47830836387863) (lf 16443220149) (lf 23623073824) (lf 3441009)) (node (lf 103914386186389) (lf 12685107381) (lf 8389500973) (lf 10201563160)) (node (lf 56628540153895) (lf 6107537483) (lf 3383707) (lf 12482797626))) (node (node (lf 25840603766799) (lf 96768768655502) (lf 5973401625) (lf 3162451)) (node (lf 1253401) (lf 100617327796375) (lf 958565) (lf 3506553)) (node (lf 10551816850933027127318) (lf 12685025441) (lf 1666395090623021106) (lf 10603487262)) (node (lf 3825541159) (lf 12249124504285601153036) (lf 3178789) (lf 1015875))) (node (node (lf 10035244966473436872712) (lf 797232803100295312) (lf 1558296054712647754) (lf 3342685)) (node (lf 7969822186296669536392) (lf 12416639145) (lf 127008761233574) (lf 83572547584016)) (node (lf 2214846481) (lf 1745101) (lf 134706483601589) (lf 12482723875)) (node (lf 32438747504683) (lf 183623408467982) (lf 3440943) (lf 15435874405)))) (node (node (node (lf 4765048839) (lf 4094042157) (lf 6241853525) (lf 3391803)) (node (lf 1728667) (lf 3825639475) (lf 6241755165) (lf 3342697)) (node (lf 12550660251) (lf 103366643826858) (lf 129207851638955) (lf 95667712540696)) (node (lf 434221) (lf 12101532535098123534344) (lf 3162371) (lf 11677958190))) (node (node (lf 5033385995) (lf 25841409253391) (lf 1540279456911376406) (lf 3162439)) (node (lf 47832447049751) (lf 34638441930803) (lf 63229100089443) (lf 3539313)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 7315726385) (lf 100066027552796)) (node (lf 88858040197222780681601030) (lf 7181393995) (lf 3522833) (lf 15369453626))) (node (node (lf 2080497675) (lf 3288719401) (lf 5973385241) (lf 3391829)) (node (lf 84628054252200188107210760) (lf 100617260679318) (lf 2007269) (lf 3391869)) (node (lf 88521357615255) (lf 1515681) (lf 134156727763122) (lf 10603749406)) (node (lf 7046897705) (lf 13758980237) (lf 3309861) (lf 126458199326806))) (node (node (lf 97316510998665) (lf 63225878454323) (lf 120960977617098) (lf 3440993)) (node (lf 17044376608779) (lf 833265998702641304) (lf 7047274537) (lf 95667175669776)) (node (lf 2214797329) (lf 5839069255) (lf 66528306077785) (lf 15435874339)) (node (lf 58827831894059) (lf 63228026200147) (lf 3178801) (lf 16241279077)))) (node (node (node (lf 40133852274697) (lf 11879686315) (lf 16443416787) (lf 3277117)) (node (lf 10537345173) (lf 7852204085) (lf 121510733389981) (lf 3457387)) (node (lf 1286173) (lf 1548349) (lf 129207784521898) (lf 117657945423896)) (node (lf 1876137) (lf 13490512009) (lf 3260675) (lf 119858981978166))) (node (node (lf 95118293082253) (lf 11142112669538808283150) (lf 118761685926038) (lf 3162443)) (node (lf 14429659287) (lf 30239992635415) (lf 133606435250403) (lf 3506547)) (node (lf 8117414155484147122316) (lf 4228341815) (lf 24696913968) (lf 119857237147676)) (node (lf 127005338443943) (lf 99740291233316286277107722) (lf 3522845) (lf 12483231802))) (node (node (lf 96217938927759) (lf 11215841098488869093392) (lf 8120901657) (lf 3473751)) (node (lf 101715094462601) (lf 31339772715033) (lf 1612345848116068390) (lf 3506557)) (node (lf 87971601793166) (lf 614467) (lf 68727597867123) (lf 15369224222)) (node (lf 11342766217) (lf 15906611405) (lf 3309863) (lf 14362312790))) (node (node (lf 7674566190327676371080) (lf 11289920815357093109794) (lf 990912328639266970) (lf 3539297)) (node (lf 50031738724379) (lf 34638710399003) (lf 7047028777) (lf 117657408552976)) (node (lf 10805829789) (lf 56629748359175) (lf 1693419988130267192) (lf 1015843)) (node (lf 90068884532266470469812234) (lf 12470512453668838203458) (lf 3309875) (lf 1015909))))) (node (node (node (node (node (lf 1161964990027087878) (lf 15436054630) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 102266259734699) (lf 133605361377491) (lf 3506487)) (node (lf 1269909) (lf 133603213615283) (lf 8389369947) (lf 3359079)) (node (lf 10404369013426366930954) (lf 11584834534455804051482) (lf 59930564976683) (lf 128652524994576)) (node (lf 10805813401) (lf 127008023060679) (lf 68727329235005) (lf 119858445107246))) (node (node (lf 109962438246537) (lf 15906349229) (lf 14832803989) (lf 3547567)) (node (lf 1237015) (lf 12685090997) (lf 6241853473) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 68723570745373) (lf 68726792478797) (lf 128653061865496)) (node (lf 1368103) (lf 14564270217) (lf 3482023) (lf 133053121708086))) (node (node (lf 1171471) (lf 792729753094504590) (lf 5973401685) (lf 3440975)) (node (lf 14429708439) (lf 11437260579116744491030) (lf 827491) (lf 3424633)) (node (lf 34636831121435) (lf 4228243487) (lf 1666395641519816786) (lf 133051376877596)) (node (lf 126456052383911) (lf 1679437) (lf 3490079) (lf 15704342595))) (node (node (lf 26939175837705) (lf 11879702673) (lf 119311240331416) (lf 3473755)) (node (lf 6789122479188201341064) (lf 11511025036863824265240) (lf 127558852821158) (lf 3473791)) (node (lf 2214846493) (lf 1679561) (lf 68727597867061) (lf 10604216350)) (node (lf 15637881001) (lf 183623408467982) (lf 3309867) (lf 133055537627226)))) (node (node (node (node (lf 4764852231) (lf 16241328242) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 5973385299) (lf 3309881)) (node (lf 1466519) (lf 16308953267) (lf 8389369941) (lf 3506535)) (node (lf 12550643867) (lf 103916399648939) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 352291) (lf 5973286983) (lf 1711436585662906428) (lf 128654538260526))) (node (node (lf 2885804043) (lf 26941189349415) (lf 48934106488855) (lf 3260741)) (node (lf 30238247673863) (lf 16443154581) (lf 23623041056) (lf 3457393)) (node (lf 103914386186381) (lf 12685107373) (lf 110016824868412175078228012) (lf 86871887822876)) (node (lf 30239724199943) (lf 7181279307) (lf 3211529) (lf 117660227125306))) (node (node (lf 2080514063) (lf 96218677297294) (lf 66526426882121) (lf 3277139)) (node (lf 31338296188951) (lf 101167352135846) (lf 1876195) (lf 3187075)) (node (lf 10551816850933027127310) (lf 1548465) (lf 133605898215603) (lf 95668115193886)) (node (lf 7046766631) (lf 14027432139) (lf 3195173) (lf 119861129461846))) (node (node (lf 79724190736521) (lf 1466419) (lf 1558296054712647706) (lf 3318163)) (node (lf 7969822190145161576584) (lf 12416639129) (lf 1908841) (lf 85771570872336)) (node (lf 18143888220177) (lf 1876173) (lf 134706416615636) (lf 14362001443)) (node (lf 58827026571307) (lf 1728595) (lf 3457327) (lf 15436914790)))) (node (node (node (lf 1122313) (lf 7315267629) (lf 102762974726248130400632852) (lf 3506491)) (node (lf 1728691) (lf 4094074931) (lf 8389369885) (lf 3359083)) (node (lf 14698143899) (lf 103366643826842) (lf 129758144512202) (lf 100065759117336)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 3187075) (lf 102266795671606))) (node (node (lf 5033517067) (lf 11142112670088899674150) (lf 1540278906820018198) (lf 3211591)) (node (lf 10256777044238889312262) (lf 31339772796967) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 8117288054694580748428) (lf 12685058205) (lf 24696946792) (lf 102265050841116)) (node (lf 88859811084653856798556166) (lf 6107521035) (lf 3211543) (lf 126456320278586))) (node (node (lf 25840603750407) (lf 3288719377) (lf 66526426865689) (lf 3359063)) (node (lf 84628054252200188107194376) (lf 1515577) (lf 1892455) (lf 3416479)) (node (lf 88521357615247) (lf 1450145) (lf 1099011914909499570) (lf 117658348077086)) (node (lf 89464347826477860678582280) (lf 14832771277) (lf 3326245) (lf 128657222615126))) (node (node (lf 114910844559501) (lf 63225878470707) (lf 990912328639266970) (lf 3473761)) (node (lf 32437673631771) (lf 1531963) (lf 66527500754985) (lf 100065222246416)) (node (lf 10625473221738958618640) (lf 6912811079) (lf 66528306077753) (lf 15704342563)) (node (lf 58827831861259) (lf 63228026216531) (lf 3211569) (lf 16242221170)))) (node (node (node (lf 9740205143287027277830) (lf 12684992683) (lf 14832836821) (lf 3309885)) (node (lf 14295441557) (lf 7852236853) (lf 121510666338508) (lf 3506539)) (node (lf 33537319477275) (lf 68723570860085) (lf 1941613) (lf 119856968712216)) (node (lf 1482925) (lf 14564335817) (lf 3293443) (lf 12214640694))) (node (node (lf 112710479126669) (lf 97318524510375) (lf 972895731106496662) (lf 3342667)) (node (lf 100615985504407) (lf 34638307581975) (lf 128658297356515) (lf 3309941)) (node (lf 8117414157133615890572) (lf 4228341807) (lf 202317388120112) (lf 10469810204)) (node (lf 127005875314855) (lf 129207314784459) (lf 3359007) (lf 12483264570))) (node (node (lf 10604380303) (lf 11879702701) (lf 66526426767385) (lf 3490135)) (node (lf 119309428007063) (lf 66524279136297) (lf 1612345298024710182) (lf 3359103)) (node (lf 87971601760398) (lf 680003) (lf 66528306159669) (lf 126454441230366)) (node (lf 15637749927) (lf 14832738445) (lf 3326247) (lf 14630559834))) (node (node (lf 7674638256168252850316) (lf 102816619602099) (lf 120410617757850) (lf 3162467)) (node (lf 32437673615371) (lf 33539064487963) (lf 108807751456828358694338600) (lf 119856431841296)) (node (lf 88521357598865) (lf 6912925767) (lf 1693419988130136120) (lf 100067235512366)) (node (lf 102816082665643) (lf 133605092925651) (lf 3359031) (lf 1876092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba40ac4070871 0xd8426c48178996 0x64c26d481986b6 0xe7c1b8481b831a) (w 0x207e0268238903b 0x16fa410c6e10d0d 0x1b242f645bf8dc2 0x1c92411c68b0bdb)) (q (w 0x209e278882588ba 0x1b1a412c8251009 0x1b2435648298d92 0x12f4272482b8d8e) (w 0x20be2318370905b 0x19d22f5c6e10bd5 0x20ce36388318d92 0x20de2bf8835895e))) (q (q (w 0x1eda41cc4f10af5 0x19c241dc7e30206 0x20fe0a8883d8b7e 0x21062d686df0b25) (w 0x19c2421c6e10d85 0x1b8436f48458dc2 0x164c424c671108f 0x1b0a426c4af1097)) (q (w 0x13c441c84d91042 0x184e3708612909f 0x137c428c5a70d19 0x211e42386c290a7) (w 0x210c2ff48558b26 0x215e0ef85008bff 0x1aa21e7c3cf1039 0x216e36f88598dc2)))) (q (q (q (w 0x217605d828f05a1 0x1a8a42fc5ab0b91 0xd94297862d0d82 0x16ce33d85b28a5f) (w 0xb42351c1b1046d 0x17ac3544861851a 0x2196146831490c7 0x1baa433c6e90b25)) (q (w 0x17262e485930b56 0x21a62f786b10b89 0x21ae0af808d02b9 0xa44436c115062d) (w 0x1d3c102875290df 0x21ce05382d090e3 0x53a43ac175095d 0x7d411c48778206))) (q (q (w 0x21ee3a7875310f3 0x17342fdc6cf0bf5 0x15ca43ec19704f6 0xc7c2c6487f8556) (w 0x13ec29c48818ace 0xe7c220488384aa 0x21643434397872e 0x21a6434814e8d0f)) (q (w 0x139a442c35502bd 0xcc43df48878382 0x1b5436b86729113 0x2236060815e9117) (w 0x1d3c3c280c102b5 0x22462d686d2911f 0x1922449c67b0cf1 0x19ec32548958d62))))) (q (q (q (q (w 0x225e2d286028c97 0x1d4a44cc83d0959 0x1b84330489b867a 0x185244fc671113b) (w 0x4443d848a18dae 0x168c31948a3821e 0x164a452c5d706ca 0x118441746e58dca)) (q (w 0x229e2d385ee905f 0x196a454c26f060d 0x1b8432b48ab8d92 0x170a457c6c3115b) (w 0x1ac437345c3912e 0x17be2c985ef1163 0x16ac2f948b38476 0x1e6c22587a88be7))) (q (q (w 0x22de4568670916b 0x171a45cc6d70da9 0x97c0d245a98b52 0x1e522e3c7ff0f2a) (w 0x6922e3c5c704c6 0x18a41b248bb8fa6 0x22fe3ff81a4917b 0x168e0cb85a30bad)) (q (w 0x56a2ebc6570869 0x230e08a88c18172 0x231626784d50aa5 0x231e11d85eb0ce1) (w 0x10f2464c8c30f2d 0x81428d48cb8812 0x222e44584b0919b 0x56a467c4bd0a31)))) (q (q (q (w 0x1b8432148d1822e 0xfac46ac67111a7 0x198a46cc4ad11af 0x237632c88db8dae) (w 0x171246fc4bd0ab1 0x214432e48e1912a 0x180a471c43509ba 0xd043c045ed8bda)) (q (w 0xcfc3a946038e9e 0x13aa301c603068e 0xfdc3f148e58382 0x13c426e48e79006) (w 0x14f2475c75f11d3 0x1d7c27888eb0d0e 0x23b625a876091d7 0x23ac3b248ef8ec6))) (q (q (w 0x133c26a855091d7 0x1184200843c91e3 0x23ce33d86e88803 0xc5247ac5c902a1) (w 0xb4247bc32d04fe 0x23ee05d88f98516 0x1e4a47ec5a70d5d 0x1a5a47fc7850896)) (q (w 0x20ac2c049018dc2 0x7d418449038a6e 0x67c17a49058646 0xfbc23f49078332) (w 0x1b2435d49098756 0x243642c86969217 0x1f8a487c6e10d6d 0x1b4a488c79d0362)))))) (q (q (q (q (q (w 0x243c35449139202 0x180636b8600922b 0x12c235bc8910d6d 0x1b0c2c048919066) (w 0x14ec486850c922f 0x163c2d286d8921b 0xa9c18b45a58d8e 0x22e436242a78542)) (q (w 0x17b62f6823c8d8f 0x173448cc6cf0b29 0x15fa48dc197000e 0x15743b2491d88ba) (w 0x1ae636b86b8923f 0x24862a4890f0d85 0x1632491c1f50479 0xe9c0134925863a))) (q (q (w 0x247e48f8766924f 0x16562cb8595000d 0x165e2d686970a15 0x16022d6c55d0a95) (w 0x82a34bc2c50bfe 0x106c2524929843a 0x1ef40fa87929257 0x24be1b9843a925b)) (q (w 0x1862498c2e10e21 0xb8448e45ab8b56 0x247622e88910c33 0x1302499c0a702c1) (w 0x184c36944c1899e 0x24d624b858a8c27 0x16022d3c5a70c09 0x1602258c4b11066)))) (q (q (q (w 0x2164321460589e2 0x69c0f5824e90b3 0x24e6048815a926f 0x24ee41780bd0875) (w 0x65c32686cf0b99 0x24fe08d8478927b 0x92a34ec6b10d39 0x169c346494183b2)) (q (w 0x250e13b83068b4f 0x1c7234cc6d70d31 0x1a6a4a2c2e10302 0xc1235dc6bb0d92) (w 0x218c11c49478b56 0x25260d882c090c7 0x18a4326c6cf0c99 0x12c627884b09297))) (q (q (w 0x1fa231ec6cf0c79 0x94429d494d822e 0x25462908590929f 0x11fa4a9c8ad0d51) (w 0x148429d4955880e 0x1a2e364868a92af 0x10f24acc41f06e1 0x210c321495b8732)) (q (w 0x25761e884789087 0xdc2300c6010cc5 0x1b5c32c46638836 0x2586228857e92bf) (w 0x7124b1c69d0a19 0x259616a82d103b6 0x259e062815b0126 0xd9400389190c51))))) (q (q (q (q (w 0x26c00e80191233 0x34e0b780d301aa 0x15ca06ac2711235 0xa3416a4969855a) (w 0x25b6197831892d7 0x12fa452c8a5032d 0xdb425144bf899e 0x19ec35944a18942)) (q (w 0x25be203843c8947 0x11e44b8c4250aa1 0x256c22149738806 0x25764ae847e92b7) (w 0x15624bac0ad0299 0x138c2604977851a 0xa0614082d092f3 0x211e2c988470afd))) (q (q (w 0x212c255497b8aba 0x25fe46d86e292fb 0x121c4c0c59308da 0x11bc30082c29307) (w 0x180619e83f704ee 0x26161d683b71231 0x5424c3c3c308e9 0xc5a2e1c2c30b86)) (q (w 0x145418d49898232 0x12a24c5c11908fe 0x14224c6c3e911aa 0x22dc257498f8a42) (w 0xd040a64991886a 0xfc448c49938206 0x20f641e84ae87e3 0x3dc0a64995829e)))) (q (q (q (w 0x20d42c049978682 0x93a41ac4f108ba 0x227c25549419282 0x5fc0af499988de) (w 0x128e25186789337 0x14da4cec28d0aa5 0x4340ae499f89e6 0x12bc46a83e49343)) (q (w 0xaac15085549347 0x269e2448732934b 0x20c632d88310955 0x13624d4c45d0955) (w 0x1c524d5c6830976 0x23cc32f49ad82d6 0x26be21a88f38b26 0x164a4d8c5c91325))) (q (q (w 0x125c4be49b38dc6 0x1e0430189b0936b 0x1b842eb49b78e9e 0x26e6243897c8baf) (w 0x1b8e36a86d70dc5 0x26f62c589bb8b26 0x1c52319c63306c9 0xb5c067816301d6)) (q (w 0x19642bf84ab086a 0x1b5436b86c50ce6 0x10a43ca84870b16 0x10d2067c55b0842) (w 0x162c05386d512be 0x156c3ca8487019e 0x137c15f8434819f 0x19ec370868f0cae))))))) (q (q (q (q (q (q (w 0x1dfa15fc6790ce2 0x5ac4db4429868a 0x22c4346495f8e9e 0x1a3627884d90b26) (w 0x1dfc17084f11205 0x257a458c7150a3e 0x1e4c458828d0196 0x108423085550e2a)) (q (w 0x110c21c80a7088a 0x211425448b18f1a 0x1a1c26c46df8dbe 0x197a343c4f10a6e) (w 0xd144d7465f8cf6 0x1b8c2c84845816a 0x12cc34349038b26 0x147c1bf80cf0aa2))) (q (q (w 0x1e4c3c288ff019f 0x1e343c3838b1162 0xc342d586ea9163 0xe2c21c430d8b26) (w 0x1094049855492bf 0x22c6458847f08ea 0x1e1c3c680cf0f25 0x11e2067c78511fe)) (q (w 0x257c06789b78126 0x15442ac8421084a 0x14da067c8b10a22 0x189c30445119056) (w 0x164c16186eb0c13 0x1b5c36288389163 0x156c243858b0daa 0x1632362c7950f26)))) (q (q (q (w 0x1642371c5930dc6 0x26fe33c867b0dba 0x128c25449c18956 0x14da4e2c5371387) (w 0x14ca4e3c3e510b2 0x19141f249c98446 0x121c2c586d50dae 0x272428e83ab0a3e)) (q (w 0x1e2c1b6843906e6 0x15443ca84210ab6 0x13924e4c0cf097a 0x66428089cb8712) (w 0x182416349cd897a 0x27244e68532939f 0x33c3c5836d0f0e 0x272404989729393))) (q (q (w 0x33e06784bd0ab2 0x2726254844512bd 0x58c128807f0de9 0x14ec032c04700ca) (w 0x1e141bf83eb095a 0x19cc32286ab1392 0x156c2c586d50dae 0x27263c687950aa2)) (q (w 0x27141b984450871 0x1e343c984f10d0e 0xdfc34387928873 0x121c3c684390f0a) (w 0xf6428f89c90966 0xdc43ca848707c2 0x20e221cc78b019e 0x71416749c990aa))))) (q (q (q (q (w 0x10e423a8786939b 0x33c1b883dd07a6 0x23fc4e244398f16 0xa942b949d1890e) (w 0x12f44e9c5510ab2 0x1e2c067843913ab 0x10e644f84ac819f 0x3cc0b18147111d)) (q (w 0x19dc2c9846f095a 0x1ac438a86e70cce 0x271421586af08ba 0x121c3c989d10a6e) (w 0x33c1f7851f0f2a 0x51e3c6879309e2 0xdfc29b89530861 0x199e3c988ff09e2))) (q (q (w 0xfaa357c37f0861 0x191c257853b00ca 0x1b8436486710d52 0x19621886570cb6) (w 0x1e12323c0b50299 0x51c3c384070cce 0x1e3406783ef0a3e 0x196e42d8592828f)) (q (w 0xd9433f86cf0c51 0x199e27884d88c53 0x216e33a88ab0865 0xd92447c2ed059d) (w 0x19cc254462d8c5a 0x162c36ac6d50dae 0x1e54243855b113f 0x1e0417e859292a7)))) (q (q (q (w 0x1984148859108de 0x19ec37086e90dba 0x154c25486790ce2 0x121c25e83ef12a6) (w 0x102c47f42fd8f2a 0x51c067851f05fa 0x198627789ca85fb 0x1ba6272885709d9)) (q (w 0xdc41ec83e100c9 0x101c201878511fe 0xfbc28f82fd0f0e 0x12f43748373019e) (w 0x26ca032c78b028e 0xc24067c6150dae 0x2f44d6874e828f 0xeac28d42fd818e))) (q (q (w 0x19bc4d543d983d6 0x1c1f8859f09e6 0x10c421a83b70016 0x190c32b83e507d6) (w 0x19c433d86e10d1e 0x18561bf84a90cf2 0x12a232bc10308e1 0xd9242bc435116e)) (q (w 0x19bc1bb86318c62 0x65c25985d509b2 0x15942b381d10aa2 0x20e42c0853d0ab6) (w 0x19ec366868f0d66 0x2714254852d0cf2 0xefc23a467989e2 0x19e424084870f0e)))))) (q (q (q (q (q (w 0x1da43c1895f088a 0xdc41e3878d0f12 0x19e2347c7930f16 0x1da43c188ff090e) (w 0x1e343c983c70f12 0x254e347878b06e2 0x11d424088ff0cf1 0x1a3c4a98787077e)) (q (w 0x1e343c487690f06 0x1e4c3c58371078e 0x85c297468f8f2a 0x20ce419857a8a5f) (w 0x117421e80bd0e29 0x1b7c2c94953888a 0xfa446a84ac8dbf 0xd924d6c04f1357))) (q (q (w 0x235c257494b9296 0x19a633d866893a3 0x1ac433dc6e70b25 0x2d416146498c92) (w 0x121c29586148dcf 0x1a36346878c8c2b 0x210e1f288431071 0x1a1a4ebc52b1389)) (q (w 0x1da43c188ff0c2a 0x1e141bf87930f12 0x276e19e878093b3 0x140c3c6854113b1) (w 0x27663ca85510966 0x18524eec3c10a2d 0x140c3c487690f06 0x27643ca88ff0d8a)))) (q (q (q (w 0x18563c2878d0a82 0x1e32362c0cf060d 0x275c33c49d98cce 0x1da43c1867989e2) (w 0x121c3c687930f12 0x185630a895f088a 0x257a214c4290e9d 0x18543ca49d78842)) (q (w 0x1a1c2c1884e8c2b 0x1da43c1837f0cf2 0x1544259878d0f12 0x1e543c9878511fe) (w 0xdfc47f88428cf3 0x156c21284750756 0x1e343c9868f0cf2 0x19e63c286150f0e))) (q (q (w 0x19e44af841f136d 0x155434786150f0e 0x1856347867913ae 0x19e62c988490959) (w 0x25fc2374687890e 0xcc418b468f8b26 0x56a424c10b1087 0xdfc1f2484f811e)) (q (w 0xc3c10f820692ff 0x23fc277857a936f 0x10f24ebc7931396 0x1b0c4eb89df811e) (w 0xeac1f286430dc2 0x10843c586e906e6 0x145c2ac85510ab6 0x278630a8065097a))))) (q (q (q (q (w 0x224254813d134d 0x1b0c4eb89530126 0xf9432186e10ce2 0x1e2c3c986e906e6) (w 0x15644db85510ab6 0xefc1e883d50f0e 0xeac3c589e106e2 0x185446784bd0a2e)) (q (w 0x69c26d461580ca 0x1b861b983ea8c87 0x15c22b7c4d50add 0x135443f457189aa) (w 0x15ce26a857290ff 0x14ca280c4d10a01 0x10944b4453389a6 0x7ee0c781fa92a7))) (q (q (w 0xef21c2c35b0709 0x63c0fe43bd86ba 0x13fe26484fe83fb 0x9f22b5c4cd0ad5) (w 0x64413d427d8322 0x9e60c8827884f7 0xff20dac18d0369 0xd7c1fc43fd86be)) (q (w 0xfee1af83fa87f3 0x6e20fcc18f03f1 0x6340db41b9831a 0x12e60c984b8836f) (w 0x12ea25bc193096d 0x2f420044bb8326 0x25164a287da8803 0x21f2323c3450c8d)))) (q (q (q (w 0x180c43d487d8322 0x170e1a285c290f7 0xfc24b4c35d1309 0x5a44c943f186be) (w 0x167e2cf800682d3 0x1a2d0c5a1000d 0x166c00345998b32 0x1e2ce80068b37)) (q (w 0x65a2cec5cd032d 0x17440cb45cd8b9e 0x17462e981968b9f 0x75a0cbc5d5032d) (w 0x188c1a441d78bc2 0xd2631083488ba7 0xd922eac62b06c9 0x18ec1ca43658c5e))) (q (q (w 0xf3632083cc872b 0x164a20bc655082d 0x1b5c20b45938dd6 0x75e36481d6882f) (w 0xf321cac6c90729 0x189c2da43cd8d62 0x16e631385b88b6b 0x19fa2dec6270b79)) (q (w 0x1b3c31a45e18d9e 0x176636785d88c43 0x1a022f1c6cf0bc5 0x1b442cc46238da2) (w 0x173636885cc8b33 0x166a2eac6d10ba9 0x1b042e7459b8d82 0x189e360862c8b9f)))))))) (q (q (q (q (q (q (q (w 0x1742003c6a7000d 0x1a9c1b245d18d4e 0x18ae337865086cb 0x18c22cfc66f0b3d) (w 0x18942ef462d8cde 0x17a631285e88bbf 0x1682308c6250c21 0x18942e945a18c4a)) (q (w 0x12e61b084b88ba7 0x12ea25bc361096d 0x131c25c44bb86c2 0x12de26384b68973) (w 0x130a25dc4c70975 0x13544a944c3899e 0x18be19f89048c4b 0x25fa318c5830a6d))) (q (q (w 0x236c3224635876a 0xcf4065877e8c77 0x19161da84728c83 0x2602328c8db1365) (w 0x2444b24655876a 0xc5c10f82088cdf 0x14ea33fc0950636 0x167c2fe46818cb6)) (q (w 0x15fc45784328d4f 0x1b0620d89708d63 0x10762a9841d0ab1 0xfb4364c8e1029d) (w 0x263c34e867a8d9f 0xdd448c46d18f1e 0x196c29b46d78702 0x22be2d086528dd7)))) (q (q (q (w 0x532470c3ef0aa9 0x148448149058b92 0xa3c06282d09207 0x1a06290868092a7) (w 0x11e24b2c3ef0865 0x25c621980f307de 0x163a4c0c40b0885 0xe0c1f549859172)) (q (w 0x22e434449938096 0x11bc46e8432934f 0x275e0538436936f 0x180a358c0b10d61) (w 0x14142c546418c82 0x141645c846d0a8e 0x14ca320c6410f01 0x278e28e89e18446))) (q (q (w 0x22924f2c0b10865 0x220427c84fb042a 0x1b4c29b853b0b1a 0x9bc43949e78d52) (w 0x1ac617086b090e7 0x1a4a2d2c5a50afd 0x23421e46938c5a 0x10f4046847893d3)) (q (w 0x1b8e29086e293d7 0x27b6296852b1149 0x10f24f7c5210a6d 0x123423749f187de) (w 0x25c33749f381f2 0xd8e1b183fa8cdf 0xfea4fac78b0349 0x3c1c243fb9296))))) (q (q (q (q (w 0x27de0d384e69297 0x30421e49f989de 0x27ec0a2874e93f7 0xfbc23883e9095a) (w 0x195446d864b1126 0x27f61da89b310ce 0xfbc28b83ab08d9 0x252a4ffc615097a)) (q (w 0x17541f483e50c6e 0x15744de463788b2 0x147c03287911403 0x14f40e8857c80cb) (w 0x13c425b4a0389f6 0xa5c14d85490afa 0x18b43418a03032e 0x162c2c7852d0a56))) (q (q (w 0x22e447e845908a6 0x19ec36f890b1052 0x28162ae86e51366 0x12ec346838312d1) (w 0x27fc316878d0d06 0x236c22c8453075a 0x1944d986df1306 0x28143c8861507de)) (q (w 0x1e243c18769090e 0x14842c540658f1e 0x121c2ae8a051307 0x1e4c3ca89b31172) (w 0x27fe3c487830ed2 0x1522503c4b30a91 0xe1c2724a09896e 0x13bc278878d097a)))) (q (q (q (w 0x27f447e878f0a6e 0xb6c2be4a0b8cf6 0x72c0da81970ace 0x13c41c184db0a7a) (w 0x1da43c4878d0d1a 0x23f437288290d16 0x12cc25e85db0cf6 0x14ac4ee85d50c5a)) (q (w 0xd9c505851f0a5a 0x1e244fe878f00ca 0x11143ca84690f06 0x1e4447f845308b2) (w 0x1e4c22e871513fe 0xfa44a583e480cb 0x19603286de8d1b 0x1e524a5c4bd0a2d))) (q (q (w 0xf92032c065090e 0x2c2d049fd8792 0x27fe1f583e50062 0xd92505c3fd0861) (w 0xfbc3278615071a 0x1e0c3c484311416 0x24e423c46158f22 0x14ec10a858c9417)) (q (w 0xa540cb852d141b 0x18b434184b70a92 0x25ec501857b09f2 0x1b94414890b0aba) (w 0x19ec47e89b31172 0x28462c1857a941f 0xdcc4164a138a6e 0x140c50787910c2a)))))) (q (q (q (q (q (w 0x22ac3b487830f12 0xca230ac78d0dca 0x16344f3829b042a 0x7e24f3c55d12f6) (w 0x83c0cb8a159102 0x12e4368850b0772 0x1e3c290853b13ce 0x1da43c187890c2a)) (q (w 0x26cc45c86991082 0x13c4341867b11fa 0x189c31685e50c36 0x284c27784fb09f2) (w 0x1e2424b8493091e 0x23f437288290f06 0x19ac24c43b98cf6 0xee43ca46158c4e))) (q (q (w 0x1943c9878511fe 0x19ae1fc85468773 0x27a2368c683096d 0x11d423c83bf105e) (w 0x102423a49e98f16 0xf9401883bc9427 0x44423c4a1787d6 0x1ccc24084071433)) (q (w 0x279c29d4a1b892e 0x283c31385210c36 0x15742bd883909f2 0x124c2478a1b0f22) (w 0x1da43c18789092e 0xee403287870f26 0x22e437288291082 0x1e5433d88fd1366)))) (q (q (q (w 0x18dc1d58a128c4f 0x114c21587830f12 0x10244f446378902 0x1c5431b84b50f1e) (w 0x124c3c3848108ba 0x219c485864b0cd6 0x157445e864d0dca 0x10ac3c187890926)) (q (w 0x14ba31bc45308b2 0x13c429b853d0796 0x19361b984408a5f 0x19ae1e583c90a11) (w 0x1941dc86370f29 0x27aa31bc7930c4e 0x18dc3c849e7880e 0xee4313844513ce))) (q (q (w 0xee603287870902 0x1b7a313c5a30d29 0x222c2c746378772 0x140c50287948d2b) (w 0x1e4c3b487830f12 0x260a4f4c7910772 0x1e3c3ca89838aba 0x22e43c9879113d2)) (q (w 0x10f24f4c3b91366 0x12b44f4840705fa 0x11141dc88671126 0x18dc032878711fe) (w 0xbf61d583e880cb 0x156c2a943b9808e 0x13b41cd84e68c6f 0x216e42d84aa93d3))))) (q (q (q (q (w 0x15ca4f5c3690ae5 0xf444ee4a05855a 0x12b2507c4bd1296 0x25423d4a1382ce) (w 0x287604982d09437 0x22a250fc9bb0b1d 0x288623c855501e6 0x19fa511c2d7108d)) (q (w 0xc742c7467f812e 0xcbc1018318944b 0x28a62958536944f 0x152a4f8c0a713e1) (w 0x11ea515c26f07de 0x12dc2a34a2d8756 0x28c614682ce945f 0x12b231bc4b30c6d))) (q (q (w 0x124c3194a33892e 0x56c1f789d6946b 0x126c1b849d788f2 0xf744f04a37893a) (w 0x22f24f0c5170a3a 0x13fa50bca170c7a 0x5ec50546938d26 0x26fc256417b821a)) (q (w 0x139a4dfc4970646 0xee40ae4a398386 0x11c37043b988f6 0x111c2544a3b8882) (w 0xf5c40e4a3d891e 0x286c23a481d883e 0xc5404983189437 0x5ac0568990947f)))) (q (q (q (w 0x16742f181f89483 0x1b9448585469487 0x291627784e48a8f 0x1aba523c3f512d1) (w 0x3cc0ad4a4987ee 0x29364798a489497 0x532527c5211389 0x224c34f414d8156)) (q (w 0x294e1eb837094a3 0x154a314c6290975 0x273252ac551012e 0x17842ce4a57851a) (w 0x81a52dc4bb14b3 0x17342fb4a5d8446 0x298601e813494bf 0x12b24f2c44d13c9))) (q (q (w 0x128c29d4a6382e6 0x299e51b847a94cb 0x29a62b182730a91 0x1ba2535c55d0b1d) (w 0x6b426d43a18742 0x2d40a841ad89ee 0x29b61e8895889ef 0x40c433866908e1)) (q (w 0x102c064843c94df 0x103408d847e94e3 0x28962ad8a2494e7 0x119253ac40b0879) (w 0x1cca53bc36706da 0x156c2aa4a7982fa 0x29f6148831a94f7 0x1552331c3d10cc5))))))) (q (q (q (q (q (q (w 0x12ba512c317144a 0x12ba53fc5370946 0x103450c4a818896 0x20ce41984ae9433) (w 0x342541c65f0d79 0x128c29e40d18032 0x10ca543c4af150b 0x13c429e4a8987ee)) (q (w 0x2a3614883169517 0x1ac2547c0c502b5 0x4d2548c55d07ee 0x2ac2e14a93866e) (w 0x2a56325869e8b87 0x14f24e0c4971381 0x29942574a979386 0x25fe1d5897e94cb))) (q (q (w 0x1a5254cc4970d29 0x14ea54dc49702e6 0x9e254ec6db11fa 0x17ec25b8549056a) (w 0x9e62d1859d0d0a 0x16922fdc8fd0a79 0xecc0fc4a9f8aba 0x28ac18b43b38a16)) (q (w 0x27b2515c11308f2 0x10a550c5670aca 0x13ec13c43d587aa 0x20e419383250646) (w 0x163c4c1857f0af6 0x22e4338890f0aba 0x9e633a88290ce6 0x27b42f082951411)))) (q (q (q (w 0x124c27c8521117a 0x15ec41c858d091e 0x243c2ae858f0afe 0x20a433988b90ce2) (w 0xb942c04a098cea 0x13e429e4aa389f6 0x2a9e44984ac954b 0x12f43744aa98dba)) (q (w 0x15cc0cf85329557 0xedc1f88432955b 0xeac23f879d075a 0xfac1f483750702) (w 0x12bc33888d3115a 0x1562557c79f0ed6 0x146c3d2498b9316 0x2302558c51f0a42))) (q (q (w 0x5e60bc8ab38212 0x1e9a55ac7170e6a 0x2ae62ad8ab78aaa 0x1e7255dc3751541) (w 0x15744b487a714e6 0xeac3cf876b0aca 0x2afe10287a4957b 0x1ac24785350b15)) (q (w 0x15ec1d8802b0baa 0xdd41c08abd0b32 0x22e441483eb07d2 0x19cc33a85b511a6) (w 0x1e64257867d0ce2 0x1c5a015c79f0ed6 0xac0b181751192 0x18c030822d0692))))) (q (q (q (q (w 0x1ea43d580470282 0xae17b842b116a 0x212455781710e69 0x29c048808f0e2e) (w 0x1bdc0c1815b1192 0x22d402381150056 0x2aba015c2f70856 0x2e4048871702ea)) (q (w 0x2ae21a4c15b014e 0x5cc4cc8a9b07ee 0x1cd43ce84970646 0x42408b8093012a) (w 0x2a8c55d48c981e6 0x234c4148a9b07d6 0x19c433a8323137e 0x60425787350e2e))) (q (q (w 0x23241a4816302fa 0xcfc3bf805d0dee 0x1dac3cc802b0f2e 0x1ea43d580470f3e) (w 0x2ad2015c42b116a 0x1b7c338849710ea 0x10ac45a87ab1082 0xee43ce43498056)) (q (w 0x1b7c44a8481090e 0x22d43d581090cf6 0x1bdc0c1802b0856 0x125c36f43498692) (w 0x1eac1a487350773 0xae015842b116a 0x56c1a4c1090e69 0x182464c16302e6)))) (q (q (q (w 0x25f24dfc22d00c6 0x1cd43cb8497067e 0x60c0ad8109022a 0x2ad646b84a8955f) (w 0x1cd4221849706e6 0x58c0ad8109012a 0x11c4df86f7155e 0x26fe015879b018e)) (q (w 0x1eaa557c29b032d 0x117438b49bf937e 0x18255cc1810f52 0x2ae40ad4abb845a) (w 0x26fc222843d012a 0x26fe015879b018e 0x1cd255cc0c10e2d 0xdcc46c4abd82e6))) (q (q (w 0x1cd43ce84430912 0x11c0848117012a 0xac3cd80c71192 0x26fc3bf805d0dee) (w 0x11141b989d091b3 0xc6a560c43d0886 0x1e943cb8ac3840a 0xfa423783b501fa)) (q (w 0x12b433888d3113a 0x5f439a4ac58912 0x25c204879d158a 0x1bdc4648ac107de) (w 0x23640ad804700ba 0x1e6c4df877f018e 0x11743d4402b8056 0x236622e89b89193)))))) (q (q (q (q (q (w 0x26fe39a810d0f39 0x1ea445a845d1571 0x2b16133824c9573 0x1eaa563c4870dbd) (w 0xc8c2c84ac9890e 0x2b361da84709597 0x2ac62908abf1561 0x2340af81830ded)) (q (w 0x121c4df4abf8056 0x13ec4f649bf892e 0x151443e4acf89f2 0xc2c093858f0532) (w 0xed43d241278646 0x7ac0938797040a 0x96412d877f0496 0xac3cf825104ae))) (q (q (w 0x22e433e85ab0b7a 0x1e7423784710ce6 0x19c444e80f3022e 0x1eac4df8abf095a) (w 0x1e9c1fa8ace824f 0x1e8c2c7894b064a 0x147c27c84f11542 0x1dac3cc853b0a7a)) (q (w 0x13ec4ab87a50f3e 0x23f43d481270a7a 0xeac33988b90cee 0x45c3ce846f08e2) (w 0x12b4338889d01e6 0x49e1a487ab137e 0x2afc09381091579 0x156c2ae8ab6824f)))) (q (q (q (w 0x1e5c1918a9b0533 0xd44048808f062e 0x60c37b87a90f56 0x2ae40ae817d0e6a) (w 0xae015812702c2 0xc6a093c0ff0b41 0x692151c3190546 0x44c18c430b8f42)) (q (w 0xfd624489988693 0x15422a2c4b31489 0xc6243ec4210832 0x12f443e4999840a) (w 0x934494824e937f 0x29160de84e69253 0x143a55bc02b0ea1 0x1241f84ab9876a))) (q (q (w 0x2afe1438314957b 0x147428c83d30781 0x235646a83e895a3 0x5d425783950ce9) (w 0xcdc185401d803a 0x21c09f43958672 0x12f44f14ad38276 0x15d42c549e39296)) (q (w 0x2b5e0de824895ab 0x2b66197832d0615 0xc5418e8a031411 0x1e9c2ae854904de) (w 0x1dac3cc84b3097a 0x20a4338890f0f3e 0x2b6e44986b30cea 0xc2a56ec0fd0c5d))))) (q (q (q (q (w 0x53a56fc2f105e6 0x5cc3974ae181f2 0x2544489850a95c7 0x18bc30989509227) (w 0x222c4a84ae58646 0x2ba613b854895cf 0x1a5a575c51f0a75 0x139427684ef034e)) (q (w 0x2bb620f84788d2f 0x218a577c5f30471 0xdc2431c95703ea 0x294a576c95d15da) (w 0x294e23f847b0836 0x1632578c1990415 0x31c4684af38a52 0x10f41cc838a91a3))) (q (q (w 0x101c2ac4af58886 0x1544152855895ef 0x262c1e14af9880e 0x262e08c895d0522) (w 0xb4a57dc45d0961 0x77c0e14afd8382 0x145a57fc4e509da 0x56a52ec51d14ba)) (q (w 0xb8457d4b01818e 0x2c0e35c854a95f7 0xb02582c5f3046d 0x131c48d4b0784ee) (w 0x6c425b491b86c2 0x143c484854c9613 0x2c2e4f0847a9213 0x1932586c2270a65)))) (q (q (q (w 0x15742be464d888a 0x10f41c38aec961f 0x2440b04aed8886 0x23c1674b11822e) (w 0x163258ac2d31627 0x2442aa46c78d8e 0x2c660d38236962f 0xcf4138831f0609)) (q (w 0x2c76290858c9637 0x2c7e2cc85db0371 0xf4e28c83d30a39 0x2c86028805b0de1) (w 0x1d42591c37f07d5 0x23d2592c3470686 0x23542574b2780b6 0x2ca605a843291ab))) (q (q (w 0xc624a4c94900c9 0x2c361e98519161a 0x11c24a3c9470b25 0x179a21cc4890872) (w 0xc6a0fcc1f90b3e 0xcf43ce4b2b8232 0x226c3a84b2d8f62 0x230608b88c09137)) (q (w 0xfa24edc34313b5 0x1e5a31dc4710c76 0x10a2597c3450682 0x278c3dd4429964a) (w 0x12c413c85310f6e 0x1ee422582010a36 0x12b41d583b50f5e 0x1cdc0b9863b1582))))))))) (q (q (q (q (q (q (q (q (w 0x42404a86f9090e 0x11c02e8b2d01e6 0x2e443588c102b6 0x1ef44ed87bf034a) (w 0x230c3da87b30eda 0x226a298c02b067a 0x7fc51f463b965e 0x2cce3ae81a51663)) (q (w 0x2ccc1a28b3115bd 0xd5429884290c76 0xbbc17882f30696 0x10f43ab453185ae) (w 0xfa2598c4450896 0x21661da895710b2 0x15f259ac75d0349 0x1d8c477891f1242))) (q (q (w 0x24863b2826f051a 0x1d8a59bc6c70af9 0x2cdc2ad891f0aa6 0x14844908315063a) (w 0x1d9427887610ece 0x154c20e887e9243 0x152435b8a6a966f 0x2cee08a81609673)) (q (w 0xed421c4b3d8172 0x2246448857e967f 0xe225a0c3b51355 0x24c5474b4393d2) (w 0x12f42764b4585aa 0x2d2625e84e6968f 0x7860f081db0491 0xf0a5a5c82109b5)))) (q (q (q (w 0x2d025a6c47f12ba 0x1d2c4068b4f8912 0x79c2744b518fd6 0xdfc261830b0f46) (w 0x1e6c10281ff048a 0x29cc04b84090636 0xfa41b983ab08fe 0x13a6153804707d6)) (q (w 0x2d4e24384890e95 0x1ee439b8b3f0f61 0x2cfe0798115022e 0x12aa442c0cb1109) (w 0x1ec446bc48911ae 0x1cca5aac0470e6e 0x2d5419f878711ae 0x5c438a48d7808e))) (q (q (w 0x5c439b4b558e66 0x2d5419f8b578e32 0x45c084844511ae 0x7042988373087a) (w 0x24c16a888515ea 0x221606580950886 0x235e3a4845d0e1d 0x2d663f4845d0e3d)) (q (w 0x32c5adc35502b5 0x11743de4885910a 0x2d7e0ba883496bb 0x1e4c38a86f50f1a) (w 0xc2c19e87b496c3 0xcf40154b63834a 0x2bc0694b65910a 0x252c1d987b881a7))))) (q (q (q (q (w 0xca401d83cd0756 0xf1c24985330b22 0x17942f0862d0972 0x173c2ce81970c3a) (w 0x2b3c53282590ba2 0x15742b284f90f76 0x18642c08aa30ace 0x19d448088b91052)) (q (w 0x1edc33886770ce6 0x11743df883510ea 0x1ecc3d6890705ae 0x1ef429887190eda) (w 0x22145b287970686 0x2d9e34284b88767 0xed41f24b698b46 0x2db60848b0096d7))) (q (q (w 0x14c438c81750765 0x102c57a43b396ca 0x174063815e96df 0x276c1d986f90306) (w 0xece4428b650f2e 0x2422442c1151601 0x1532484c901121e 0xeac1f7850f0d76)) (q (w 0x12b4240847b08f2 0x1aee25a89090ce2 0x464484c4091699 0x157448e49db840a) (w 0xd5444283b29603 0x1e1c1a1879c8767 0x1cf424b87ea96cb 0x15744044b5396a6)))) (q (q (q (w 0x1c342ae870896e3 0x11742ae889096e7 0x2a462288a9096eb 0x2dde3cd83430f09) (w 0xc5a5bcc3430055 0xdfc2eb4b7b811e 0x20c64188a888baf 0x1c543c88b7d889a)) (q (w 0x2e0625a87a296ff 0x1ec04083db0089 0xb842288a9e808b 0x1c542408793153f) (w 0x1e4404880b9127e 0xc743bf842902b6 0x2444c58a729707 0x1e542148b8302b6))) (q (q (w 0x2e0e44284289317 0x2e0c5bb8b791315 0x262e214815b16f6 0x2d545bf8a7b0b49) (w 0x12343c982e108a2 0xd0c39987950e2a 0x2dec424831d0056 0x22145bb898b16ca)) (q (w 0x2e4048808f014e 0x1696214815b0852 0x262e37a83430ded 0x169621481150b49) (w 0x2d961db83ad07e1 0x14643d1845315b5 0x13c4567851f040a 0x255c29e853b0f4a)))))) (q (q (q (q (q (w 0xa4c256867711fa 0x15ec27784e695b7 0x1d8c477891f0ebe 0x27c04589d31662) (w 0x27e25987650eba 0x111437881730955 0x27c07380eb0042 0x27e3b384970a62)) (q (w 0x1d643b1844b1511 0x2f423f85590eae 0x12cc04f80a70122 0x20a4286850b0756) (w 0x1b6445689011126 0x14844a886d30dba 0x21c4188830f0ec2 0x8b417b824903d6))) (q (q (w 0x1d9c24b8765063a 0x1b4c4778596813f 0x12fc29089510ab2 0xc6c56181eb0ec2) (w 0x1d7c0468091011e 0x244a36ec767092e 0x7ac3b088ef0a42 0x22c18d8ac30aaa)) (q (w 0x108c0448573010e 0x1d7c36e80ef01ce 0x125c04f81bd03ba 0xcbc1968767166a) (w 0x1cbc2d28359063a 0x9e43b1409f8a62 0x114c4388519097a 0x2b3c3b0851f0ebe)))) (q (q (q (w 0x14f44ab853b09e2 0x5cc256867711fa 0xa4c3b28767092e 0x99c12f86f1166a) (w 0x1c4404f825104c6 0x1d343aa875b0e5e 0x27e2d2822d05ee 0x98c12f8adb0615)) (q (w 0x1e7c3b5879904a2 0x23404380e68847 0x147c28c84c114fa 0x1b6c47e8536810f) (w 0x1e8c27880870b22 0x8141248ad703ba 0xc742d287ab0f52 0x2542043c35915b2))) (q (q (w 0x21c3d286dd9552 0x125c2118359063a 0x14c43d487ab02ce 0x27c1a287350e2e) (w 0x2e40ac40878b4a 0x2b0c5738726813f 0x23c225849702e6 0xc740ad872b0e5a)) (q (w 0x221438e811506b2 0x98c15181a48847 0x2d3a438c24104be 0xd2c18b491382e6) (w 0x1c8c08a88710846 0x454427805d0dda 0x21c461870f0b4a 0xc5a043c08710d6))))) (q (q (q (q (w 0x42c1988423909e 0x21c38b83450e22 0x2aa61bf89d090e3 0x2b6e59a83450615) (w 0xcc41ac8241147d 0x21c429880870b4a 0x4e41ef80428483 0xa1456d43df826a)) (q (w 0xcc41ac825f04c6 0x21c43885a50a62 0x2cc6087831690e3 0x21c6043833110e2) (w 0x904438810b02b9 0x8145684087810e 0x21c6102851c8483 0x2432470c55b11c1))) (q (q (w 0x2b46290890d876a 0x5725a7c44d10ad 0x24e45a64b7b822a 0x2e0e08a842296ff) (w 0x2a7c45c8a251011 0x12b43eb880b0ce6 0x28960ba8b511682 0x1bf41da844d1319)) (q (w 0x2d4c0238a250e0e 0x5bc2268ae6944b 0x1f943f586ff0f9e 0x2445a98a250e7a) (w 0x2214043802b02b6 0xc3c198831d00ba 0x2dec1028b7f1706 0xc6a0b7c1150b4a)))) (q (q (q (w 0x5be08a816f109e 0x213e1f48a950a19 0x11fc512c097062d 0xed43ac8a958236) (w 0x1d84290884f0756 0x2a7e51f81eb0ece 0x1e74469811b09d1 0x213c25783b50ce2)) (q (w 0x1eac3d4852108ba 0x2a7c1a2816b0f4a 0x8140f58359010e 0x11c0b785a5147e) (w 0x5c448f889089d3 0x1d94397876308ba 0x1ea45ba87a6909f 0x213c1a2816b0f56))) (q (q (w 0x25408d855516a6 0xa9c15082ab021e 0x13a412681db15b6 0x16941ac82d7120e) (w 0x13a60b78087019a 0xfbc20689f30f39 0x156c1488555068a 0x22e4535858f0f4e)) (q (w 0x12ac3388673113a 0x21c0b2831d08ba 0xd1439a87ab092e 0xd143d484e90662) (w 0x16445678580953f 0x15942b388b91052 0x12ac44886730cea 0xb8424b845d02e2))))))) (q (q (q (q (q (q (w 0x1d6c3b287670e5e 0x2a7c3a8874d0eaa 0x21c274831d0662 0x14843b044e982de) (w 0x11740ba8a65153f 0x1d9c51f8765040a 0x2b6c1968251010e 0x99c378825f04c6)) (q (w 0x21e0b785a509d2 0x46c3d28ad10f39 0x28fc18b81eb040a 0xcb412883450f56) (w 0x98c56d8087050a 0x16940b784e904be 0x11740ba8a64810f 0x6640cf8b3282df))) (q (q (w 0x169626d875e89d3 0x29464c78a510959 0x7860cc820b03c1 0x3a2105c4f10a71) (w 0x192c1f44ad18046 0x2d461da8b4190ce 0x2dd64d986990a15 0x11e25c1c3b50eb1)) (q (w 0x14843754b858226 0x2e1e0fa850a8dd7 0x20b25c4c4870eb1 0x274a1d2c3a50732) (w 0x2e2e25e89bf0eba 0x66410085011471 0x3b4498857c971b 0x156c4208b8b0d86)))) (q (q (q (w 0x7a43b284bd0aa2 0x6f427384ef03ce 0x7a625e8b35040e 0x80451c839b1719) (w 0x1d4444d81e90332 0xa241478089011e 0x7a614884bd012e 0xe241b3840d13b9)) (q (w 0x144c0f485590816 0x10341e041e9897a 0xf4c3ae836913a6 0xe221cdc4bd03d2) (w 0x100c049808f15da 0xf4c1cd8371083a 0xf0425e875d03d2 0x7a625e81e907a6))) (q (q (w 0xb421cdc36d13c5 0xe6c4e94aed966e 0x7a425e875d0816 0x114435841e98712) (w 0x1ac416887508737 0x22c076871108a2 0x21fc1f780970122 0x1d5c52a855b13a6)) (q (w 0xda41cc8387073a 0x12f43ae876503d2 0x14041b389e283d3 0x12f427681df0a26) (w 0x11b21c3c1e9105a 0x112c2bd4513890e 0x1d5c28986651052 0xfbc206840b0eb2))))) (q (q (q (q (w 0x156c2b689d30ece 0x12f43ae8a550eca 0xeac0f4882d09de 0x15ca1c3c3871296) (w 0x25c289c553083a 0x2bfa2b6c4bd070e 0x15b42ac46b1851e 0xe1c59a82010d62)) (q (w 0x20b425e84ed03be 0xda4555438783d2 0x7a43ae809713a6 0x107455641e9897a) (w 0x14641e981e90aa6 0x19ea0f4c4bd070e 0x3aa1c3c4b510a6 0x114438c456d8a62))) (q (q (w 0xac31d46b18f7a 0x1caa429c33d05ee 0x1c724f1c44b089a 0x3145a24aad88ba) (w 0x20841bf84dc968b 0x278c55687da9717 0x2e3e1da880c971b 0x16325c8c6a90a6d)) (q (w 0x269c26d46b78d6e 0x2e4e2268726934f 0x2e325cac44d0e51 0x25c1684b978766) (w 0x2e6e0658b99887a 0x1c445cec45d0ec9 0x2e5c5cd8b8c973f 0x214c1a08b9f088a)))) (q (q (q (w 0x604044856c972f 0x111401580bf05a2 0x15b619e8b970a62 0x1cba5cdc38b087d) (w 0x28ce0b181871466 0x1d5c5ccc0c31731 0x15b444d87650896 0x11141a08b970a62)) (q (w 0xcdc59a456d85ee 0xf643b0489b8672 0x2c8443d823907d2 0x1d8a1ecc6030e9e) (w 0x77c126487b83d2 0x5940a64b9783ca 0x12fc0de81a4829b 0x11e45a94165899e))) (q (q (w 0xdc11c4ba18902 0x18f433d83bd114e 0x28f425488bd090e 0x1324295884b06ba) (w 0xdd432d853d0a76 0x18f632483e907d6 0x13241ad83750d25 0x212e1ce80268d27)) (q (w 0x18f251ec44101de 0x9ac185463d8d02 0x28c078430b84d2 0x2e9602d81509747) (w 0x2b7a597c087165d 0x112c5564adf85de 0x246e0c9891a955b 0xfea4e9c8f113a5)))))) (q (q (q (q (q (w 0x113452043fb86be 0x2bee0ba8afa9483 0x2dfa0fcc18f03f1 0xdfc3494b7f822e) (w 0x27b626589ec8d27 0x2a82567c4c9159d 0xd0443b4aa18996 0x13de1a284f690ef)) (q (w 0x28ca00ec45b0039 0x59c3a54a338302 0x2ea63da81a4974f 0xf7a5d5c3f707e9) (w 0xf7e19b80a10212 0x2eb6025838107d5 0x27444c880471265 0x2ebe24084789267))) (q (q (w 0x6d25d8c4b509b5 0xc8c4e04bb3802a 0xba40d24bb58ada 0x134c4ee4bb785da) (w 0x2bd25dcc4cf06de 0xecc5ddc2d1012e 0xbb417489f4977b 0x2f061bf8806977f)) (q (w 0x25425e1c05f0499 0x4245474bc59172 0x16045c586c2978f 0x27a42804b8b89e2) (w 0xa3c261450189ce 0x14042678bb70402 0x214c16982d505da 0x14843b34bc98492)))) (q (q (q (w 0x2f2e36189010a16 0x15b42aa855b0afe 0x130c3b083410eca 0x2cd428082010966) (w 0x24416b82ed05d2 0x2f2404782cf018a 0x214c1a0824903d6 0x8045db8b149793)) (q (w 0x2f3612484cf097e 0xa3c16a80910ab1 0x214c5e48bcd179f 0x13c45e58580979b) (w 0x1d943af88ef0ec2 0x23be16b856d0682 0x31416a809316b5 0x2f2410088ef10a6))) (q (q (w 0x23be5e6824903d6 0x1fec02e8b5f0e05 0x2edc59a87230fde 0x14c417682e911de) (w 0x2f24429834105ae 0x23be4298b15049a 0x1f6a5adc2fd0a2d 0x182c1734aa99552)) (q (w 0x8041154bc98b9a 0x148444d803d0ec2 0x1bc40b887670e5e 0x14dc28f8875095e) (w 0x224c36588fd0ada 0x1d7c3b284f10d9a 0x2cd429887110382 0x214c47781bb05d2))))) (q (q (q (q (w 0x13c42b685810682 0x23bc0e0875f0eca 0x12a2115c34110a6 0x226c3b3872f092e) (w 0x1b34449822b06b2 0x13c40dd856d0b02 0x23bc0e0875f0eca 0x2962115c34110a6)) (q (w 0x163c25d81d1053a 0x23f445c84db0a7a 0x9e4290852d1042 0x271433886770ce6) (w 0x1d9c39784970952 0xb5c1ac831d1136 0x1d943af84f10456 0x15b41a0874d0eb6))) (q (q (w 0x23bc0e081bb034e 0xa7452d422b90a6 0x19d441488391412 0x201c27888129413) (w 0x31450e8a8e94b3 0x2f2e1158853143b 0xc8c2c884f91541 0x201c2c0857f1546)) (q (w 0x1dd440287250e86 0x2aa23e2c56d0f8a 0x12c2554c171106a 0x2aa4376872b02e6) (w 0x12c430287488963 0x19d445c88290f8a 0x1745a984a90ce6 0x57c08b8109008e)))) (q (q (q (w 0x14c416583b302b6 0x7042b68bcb05ae 0x8ae115885311de 0x24ca165c0c51779) (w 0x10c447488e7022e 0x12bc3388821115a 0xc8c2ae8a9a8963 0x1c1440188070ada)) (q (w 0x12c62b684b106fe 0xdfc524894d1265 0x60c2588805101e 0x7042578671115a) (w 0x15b447781a710a6 0x254a258c22b02c6 0x8ac42984b106aa 0xfa41d888168963))) (q (q (w 0x1f6402486a5096a 0x2a844a9891b0b46 0x14dc16b82e3042e 0xddc4c984db0a7a) (w 0x20e427888e9106a 0x1f543ed86fd1546 0x1dbc3e087d10e3a 0x208447e88290962)) (q (w 0x19c433b867511a6 0x69c2b682cb095e 0x58c42988ef0382 0xb2e11581830302) (w 0x23a41bb8aa10e95 0x29fc17286711042 0x13c441a84af1066 0x1ce4398870f0e86)))))))) (q (q (q (q (q (q (q (w 0x5f40c082cb0e92 0x23bc0e081a70ada 0xb2e115816310a6 0xddc0e88aa10ecd) (w 0x20a4474853d0b02 0x19dc33a882111fa 0x12bc4198a7f0ce2 0x1d540b181a70ada)) (q (w 0x1d7c3b284f10e9a 0x8ac42988ef0382 0x2d2a115c3410596 0x148429686711412) (w 0xc8c24b8bb50956 0x2a82165c4f10ada 0x12a21d8c53706f6 0x5ec3c344b18ada))) (q (q (w 0x120424b84870e66 0x43405f815a82f7 0x1ccc3c38b6102fa 0x12c424b848702f6) (w 0x13c42c086cd1126 0x180c429856d09ae 0xcfc115879305ee 0x1a960868a8e8c0b)) (q (w 0x121c399878702fa 0x5f41ac47c5892e 0x139c2a987330592 0x164425e831d0646) (w 0x156c2ae8aa10f22 0x15fc27784fb09f2 0x19d445c88290b02 0x1da42b684b10ce6)))) (q (q (q (w 0x18143c687930f06 0x8ac17b86030f8a 0x2da240bc33f10a6 0x2404414850b1546) (w 0x12a4477c6710cea 0xc841ac85310e2a 0x2544440831d05f6 0x1e243b4856d1306)) (q (w 0x5f419f85210f26 0x1b5417b822b0c06 0xbdc30187c50ada 0xbee19f88530456) (w 0x58c5aa85311439 0x148417d8733176a 0xbdc30188170f1e 0x214c115833f0c0a))) (q (q (w 0x35c033812885f7 0x8ac17d879480cf 0x81c28c4129867e 0xdf42ed81b485f7) (w 0xb2c2e6801d036b 0xb8c54c852d1542 0x1bd41918bb505ca 0x6040c187330e2a)) (q (w 0xcf42b6816302fa 0x1e543c187890ed2 0x13c417b86030252 0xb2e19f822b0f26) (w 0x17344ec81b509b5 0xcf42b68aa11412 0x13c43c187890ed2 0x19c4410852d0f26))))) (q (q (q (q (w 0x19cc45c858f053a 0xd6418e85210962 0xb5c3e2878d0596 0x8ac17b86030f2a) (w 0x6d6094833f10a6 0x74426d8aa50c51 0x163c2b281b5039a 0x208447e88b914d6)) (q (w 0x12c433886770ce6 0x1e0c3c4852b0a42 0xbdc30187950f8a 0xc743c984f110a6) (w 0xcfc3c682cb06b2 0x271409482d70456 0x1e4c2b6878d09e2 0xbdc30187950f8a))) (q (q (w 0x6d619f88530456 0x97417383730039 0xe342fb860b1556 0x157455085cd0f22) (w 0x14f42bd81d1053a 0x2714290852d0f1e 0x1e243b4878b067a 0x19dc47e87930f06)) (q (w 0x6d425486751052 0x4a442987950f8a 0x8ac19f82f70c06 0x29e41ac401d8ada) (w 0x15dc2c7831d0646 0x12a433988b9003a 0x4a416b87950f8a 0xbdc11586030f26)))) (q (q (q (w 0x76429856d067e 0x1e44467821d040d 0x16742f084b70a92 0x163c3c782f90536) (w 0x1da417b89570a5a 0x147c26b833f0f12 0x4a600e82510a76 0x6600c804b00d9)) (q (w 0xcfc2bb81290f29 0x19cc45c8671121e 0x15b4254867711fa 0x2a843ca412989f6) (w 0x13ec27c81290afe 0x20a419f87830ed2 0x19dc47e853b0cea 0x74128856d0952))) (q (q (w 0x6d631384fe8253 0x4a619f81290f25 0x13aa0bdc17b0f29 0x1c540ba899106e6) (w 0x29c32080bf0f0a 0x2efc13681d905a6 0x7417b86030ada 0x8ae19f86f510a6)) (q (w 0x8ac0cf87c50b8d 0x74429812902f6 0x13bc19f82f70c06 0x74128853c8253) (w 0x1e543e289c30252 0xbdc30188530ada 0x15b454b4129867e 0x1e543e2801d04a2)))))) (q (q (q (q (q (w 0x13c442982f70c06 0xcfc094878d0f26 0x69c0e088ea8253 0x2cd4174825105a6) (w 0x74094826304be 0x1d7a0bdc8530682 0x8ae1b9837f11ca 0x2bf43af837f02f5)) (q (w 0x98c12f8b3505d2 0x214c1a0801d0252 0x5d405d871082f7 0x1bc4429856d1322) (w 0xd0400e812904ce 0x247c2a442cb814e 0x9bc141890f0ec6 0x14f416784b30d52))) (q (q (w 0x1d7c27781c109da 0xb2c1b9837f0456 0x2cd4174825102f6 0x74094826304be) (w 0x1d920bdc8530682 0xba4140422b89e2 0x4a4131825f166a 0x3244298341003a)) (q (w 0x214c1a0817b0eae 0x14641e9853282f7 0x200c278880e8597 0x97c13181a485f3) (w 0xcfe3fd81a4867b 0x57a1a0cb4309d9 0xd4c1ab82d30486 0x5ec094801d10a6)))) (q (q (q (w 0x1f642ae87dc803b 0x5ec062801c8253 0x81451f401d90a6 0x90e22e889082f7) (w 0xdf6197832d0349 0x23da1e9c08d062d 0x2292258c19f0412 0x30c16842e585ca)) (q (w 0x180e1468b368adb 0x181628981bf097d 0x2242313c81d08f1 0x125c448464194f6) (w 0x269c2c646d588ba 0x28c240bc521096a 0x2eda429ca5703b2 0x15743ff48a5899e))) (q (q (w 0x694472c7fb0fee 0x24ce26781a491d7 0x14e213fc27f0349 0x12d42788549122a) (w 0x25361088a42922b 0x186e2e7861b0651 0x269e39783450e69 0x61c0b18b9f14c9)) (q (w 0x1aa4e1c63b010e 0x14ec35a85b5009e 0x6244e183450dee 0x14b41938219134e) (w 0x18ec0438163042a 0x44c5128b848433 0x12b424084870f3a 0x1ad618e808702c6))))) (q (q (q (q (w 0x260c1c685630369 0x120451b86bb0a96 0x11fc23d87a707de 0x14dc1d5825b12aa) (w 0x1e94290850d12ae 0xc5c0f5820504de 0x21c0b181130632 0x6d63d0879f0ed6)) (q (w 0x162c12d829f0c35 0xe3600e852112ae 0xe342b1c17b0f49 0x6d43ce84870d77) (w 0x1e7c3b5831d0852 0x23f4338890f1202 0x1ad433988b90cee 0x269c04381890dee))) (q (q (w 0x1e924e1c63b0432 0x7ac10283ab0a1a 0x1e74089831908fa 0xc7424084870b12) (w 0x2b421983ef0d76 0x22e44e1879b089a 0x19cc456890111fa 0x1c5c35a86710cee)) (q (w 0x1d443b5879f0dee 0x62410c831d0852 0x18ec04389a7030e 0x1aee0bd87608d6b) (w 0x19cc47e88b9071a 0x58c21484ad0cee 0x1d6c3a68219063a 0x62435a83450de2)))) (q (q (q (w 0xe3631d8087134e 0x11ec1ea80890279 0x44c18c831703fe 0xe3424084870eb2) (w 0x269c0c486b5068a 0xc7431d80870852 0x1d641a2879c827b 0x1ad624b813c871b)) (q (w 0x1e9c4e1c55d0f51 0x276648f8762938b 0x15f24e2c9c5068a 0xebc3d24a0989e2) (w 0x1e8c0cb882d0c5a 0x13c427d89c50aca 0x4f419282190f52 0xdcc3cf876b0f32))) (q (q (w 0x13bc33988b90b16 0xeac55885370722 0x19dc47e842907d2 0x12b433888d307d6) (w 0x1ad431d808702c6 0x20b61a286f7009e 0x14ec0e98a5f04b9 0x14842b149c58a6e)) (q (w 0x1e7c4168063138a 0x2c9421483450ed6 0x4f41928219063a 0x58c256867711fa) (w 0x158e35a863b010e 0xc7421485210d75 0x18b235dc5630c76 0x159427c8a51075e))))))) (q (q (q (q (q (w 0x1d9448f84b90ec2 0x168c342822b02f6 0x14ec2c581d3032e 0x1d343ad86bb0a6e) (w 0x23f445c85630eaa 0x10a425686770ce6 0xc7431d808702c6 0x1ad409e83250432)) (q (w 0x1d841a287a4827b 0x46c21c838c8433 0x2b5c2608a7d01e6 0xcc41a68adb134e) (w 0x21c0b1832f065a 0x23341d582050a32 0x81451f84290c76 0x10a428f85210432))) (q (q (w 0xd44043422b8c76 0x158e31d8a3f069b 0x1ad604381630db9 0x168235dc4070aa1) (w 0x4f435a40f581ea 0x18ec2b182050432 0x28b428646b58852 0x259236ec6d31202)) (q (w 0xeac3cd847d015a 0x243c47e850d036a 0x19dc12c88ad1202 0x23242578a650ce2) (w 0x44c37b87170dba 0xe341988189030e 0x120424b8487134e 0x8ac04381630d6a)))) (q (q (q (w 0x158c102821903d6 0x6d63a884290c76 0x11ea054c0a90b41 0x121c1c6847d8226) (w 0xe362408497134e 0xd1431d8a33010d 0x2e7c25746b5836a 0x18ec04381630dbb)) (q (w 0x20b606681b5068a 0x14344a883ab0719 0x19c433989011172 0x7ac115813d105a) (w 0x18ec2b182050432 0x125c5e2422b8852 0x61c35a89a70ce6 0x6d41a2822b0e22))) (q (q (w 0x4f42b182050432 0x4f631d8429010e 0xc6c18c833504fd 0x86629888fa836b) (w 0x743a9813d0e22 0x9a4135827e8457 0x158e13c84aa871b 0x7a411884b30b49)) (q (w 0x13e4552828d0aa6 0x2a8441088fd0ec6 0x19c433b82790ab6 0x4f422e84ab1532) (w 0x1d3c3ad874d0eaa 0x2cd40e48171063a 0x14843b0832f065a 0x1d4a118c01d0ea6))))) (q (q (q (q (w 0xc6a2d2c01d147e 0x2cd417682d1011a 0xa2c2d2832d065e 0x270411887648b4b) (w 0xb440648757089a 0x1cbc59a817105da 0xc74198832d065e 0x743a9813d0516)) (q (w 0x213c22e86408463 0x4f416882d70eca 0x254046872f02e2 0xa2c1158317021e) (w 0x8c400e8753027a 0x24843af422b8456 0x219416b84c30a02 0x2cd419783150592))) (q (q (w 0x8c600e875305d2 0x147c48f85110af9 0x135c27884c10a32 0x14043af87630eca) (w 0x1b0c48785490966 0x8c448f8b9f0afe 0xb5c18a826f0592 0x21943b187650a62)) (q (w 0x1d4c1748b35065e 0x168c51a4231803a 0x1d9c2b285670456 0x15fc2c08aa309f2) (w 0xb5c3ad874d0eaa 0x7fc5cf820d0e22 0x14c43b2801d0ea6 0x1d6423e872e8c83)))) (q (q (q (w 0x120424384970756 0x1d9c290822b0a1a 0x1b0c480801d0ea6 0x7fc10187610c82) (w 0xba459a823103d6 0x2562118c01d0ea6 0x190621e84430732 0x8c235ac4511511)) (q (w 0x117441b423185da 0x8c41aa8086905b 0x1d9a118c01d0ea6 0x1d4c2d2884f827a) (w 0x148448a45a5803a 0x8ae5d0822a9193 0x205e2ae84f1102d 0x1462490c9ef0ecd))) (q (q (w 0x2e7a4b2c2cb044a 0x95c37849c59466 0x28d604682d0944b 0x8c400e87530626) (w 0x11fa189c5a5109e 0x3241684a438756 0x1d4c189831694a3 0x19bc1154313803a)) (w 0x6ec0df8767109e 0xc44198832d166a 0x743a98313043e 0x115c5a5109e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979736741068806),(12,10035244966473973768199),(14,516155),(21,12215115830),(34,53199082463666751791022216),(50,11677450286),(51,3167086949730206889318536343312767618132377617),(67,102816552321087),(79,720663361889706126),(84,123615100178952994213257226),(103,2580542),(104,693273019548548698589418889223),(105,25577393810342749760629556947743772732714110763015),(106,16616688732438838669006218255830958086),(122,123615100178952994481725446),(147,123615100291544634567647238),(148,1089988765688963158),(158,100066162352191),(163,279256166205571098),(166,86440483746426149857869849),(178,8634098642579275219111),(180,86441553675596823252877329),(183,544994931761160209),(188,10671595673),(189,129205234262191),(203,14905419600110310195234),(214,13208413748962376736809),(218,68915671624569631903293594),(219,10847144907794660253702),(220,10847144912192706764806),(235,127243279689435022388150280),(240,1053944579802652841),(244,1094503917570736158),(252,19949416053143706691256326),(253,10994736874783114616842),(254,10994736881380184383498),(261,1657391190574424112),(268,102816619372607),(277,801732553496584222),(280,101715429285918),(288,1058470171877269679),(289,4464634533975779704857),(316,58654720914826119164822621346009989149),(317,1378164161762459699),(318,1378164162030895155),(319,8412557571359201657000),(320,101167352160406),(332,63475320946320323218677814),(337,102816485294234),(339,102816753819802),(351,874016801191291753827765051447),(357,129207784276138),(370,164713282643592123120496281013406914592793),(380,133056342933609),(381,8707921672960638042284),(382,22416023566),(389,819754100107386934),(390,279255615845777434),(414,125356406612143),(415,98967590600824),(416,127008761364646),(420,986391685037899933),(422,103916399673407),(433,1522279351986053193),(434,14794739153262386675778),(446,125357010673832),(450,12027736550504451858438),(451,4243233078742872473638),(454,8412557571359201697937),(458,851280396406726710),(459,118211527385238),(461,4464634531228745654297),(464,8597223195222067519686),(466,1094503917571219657),(472,500916415749516828975518175518570871848994),(473,118209916428351),(476,68725382823965),(478,12175328519691929477130),(486,15680218901995577753612),(487,1026940026280878283),(489,103366643826839),(490,111611974123661),(492,6775072594736872621056168506556446),(495,6678496061790367228048),(504,2028466291749516060052333485178886),(506,3357703783264471457818),(508,1522266157846528083),(509,34458075595187426402336840),(510,1522279352254496851),(512,14430150809),(523,126034796753829742013726740),(526,133605831123122),(529,846779545021571226),(532,100067236364351),(540,409868250168664090),(574,990912328102273181),(592,14832844956),(593,3023201),(600,1053945129424298158),(603,194620672491619),(604,194621209362531),(605,194621209395299),(607,15705358563),(608,16242229475),(609,16242262243),(628,6936818041063988248606),(635,10551929453568162258958),(639,13282196222757367775272),(640,127008760987814),(642,69293514628534381390676508779802746962),(648,25300926568),(649,133605830852786),(663,61147003124510512802469198710606200898),(664,12416393279),(665,15906472108),(674,127006881423459),(675,522480785270915134),(689,20771641890457787941968372857116557341),(693,13724918087124272185396),(694,968375087236792473),(695,16443654356),(696,16443654324),(697,16443408564),(713,3539006),(714,1751936541212622854),(715,1860046026913366058),(716,1769950939722104838),(717,1787965338231586822),(718,14315123789751604543522),(719,1823994135250550790),(720,1842008533760032774),(721,15089887040847405711394),(723,2941239),(724,3514655),(725,3547451),(726,13651153631026661179442),(729,3514641),(730,3547409),(732,3547417),(734,3547421),(735,3383583),(737,16926990841650492131713038),(739,98967925784622),(740,2351166),(742,14499591230488700059682),(743,14647165183078376472610),(744,14794739135668052885538),(745,15089720410960399024158),(746,14499591248083033849922),(747,1860043276859138070),(748,3186983),(751,3350823),(752,3187043),(753,3186987),(756,3350827),(757,3383599),(758,11474154062865580212238),(759,2482238),(761,3547439),(765,28522119216),(767,3088695),(768,2332704912893443004169322554933270),(769,1094498966815842487),(770,73450877442072918235619495),(772,3547447),(776,3350841),(777,3121467),(778,2515266406971510306941989988876316),(780,1693419988129865753),(781,247606446115881701997610811420),(784,3187015),(785,3219811),(786,16443482301),(787,8412701705241055862938),(788,282282369181081207639739269186),(789,3318099),(790,14942313105852063088706),(791,94905289007684416478355482),(792,1657393390201667677),(793,15052993570294320398402),(794,1504261106326790231),(795,133602609111139),(797,102266796490815),(798,37782178881761390253957134),(800,8412710711340798935190),(801,1612380482799722594),(802,1558304301049856026),(803,10551929453568162258970),(804,2744382),(805,3514703),(806,118207567044679),(808,2842686),(810,481935743771099198),(811,12765561280205473407007),(813,3022910),(815,3514711),(816,1040455773099458665),(817,1026942225236975816),(819,1612355193965133894),(820,3514715),(821,1630361895557636173),(828,6174523424),(829,3473470),(831,128657021952174),(832,68726657892400),(835,68725584150560),(837,3449191),(838,12323893270797368246344),(839,414381199000584218),(841,36271648796553706417479720),(842,4612208486567603830816),(843,4685796227187585439156907138277398),(844,3416427),(846,3481963),(849,91277699689437103546294314),(850,986388934446801053),(851,1382641371768242182),(855,1540287703315832914),(856,837753099548024890),(858,103367622207080622914215958),(859,1670904189016703036),(860,3416435),(861,1099011914909573335),(864,133605831188693),(866,279256166205636634),(867,1697925786780926012),(868,12359597770156563185678),(871,22367710486281730232893454),(872,222108463186019),(874,37783396497471344669335577),(875,247614305093047990156351782922),(878,1585353940453818398),(879,6174736446),(880,22415990798),(881,563013732276879420),(882,3440702),(883,93694961032856553415655455),(884,1040456873416392902),(885,68726658236478),(994,6752292044732422135854),(1034,1094495120471548102),(1035,37783396492995787353456678),(1036,196819561537603),(1037,196819561537571),(1038,125359158403281),(1039,91276186993368266130579473),(1040,3383655),(1041,2941231),(1042,126454038577241),(1043,1035911485299957849),(1044,3449209),(1045,3088753),(1046,544999330344599577),(1047,1026940026482163865),(1048,34760011924706101771370518),(1049,544999333566283808),(1050,544992183519019033),(1051,544999332492279840),(1052,1693419988130259032),(1053,8486484160886587252763),(1054,19260964896),(1055,13023680556810107011086),(1056,3383358),(1057,102816283861146),(1058,396364600662482975),(1059,544999332492329016),(1060,102816283877533),(1061,109412682432649),(1062,5906087968),(1063,100066161844254),(1064,3481959),(1065,73450729886136926427553966),(1066,3088446),(1067,414379550068752406),(1068,563008783400697870),(1069,3394597274164025098262),(1070,133603012305049),(1071,3547423),(1072,1094477526137757846),(1073,37782879745444551265214478),(1074,1094478076094898346),(1075,3506238),(1076,11179006149439151882254),(1077,10738720910),(1078,103366643826847),(1079,133603280773279),(1080,1058470170803527855),(1081,101167351095319),(1082,193519952273425),(1083,10551947470165694996494),(1084,91277847263391892245962766),(1085,1058472916629209118),(1086,133605831155925),(1087,16443408569),(1088,14020088512500382261301),(1089,1657391190573965353),(1090,118210050654367),(1091,1044962122311065775),(1092,103914385932346),(1093,209463139827744),(1094,968361891486441614),(1095,100617260703910),(1096,4464634533977927385120),(1097,3514721),(1098,3481935),(1099,3449143),(1100,19260997664),(1101,851272699154243614),(1102,3383643),(1103,563013732344234072),(1104,3416379),(1105,86322065391674),(1106,124806986391724),(1107,3481903),(1108,11585361456711785209882),(1109,3449175),(1110,3383639),(1111,1526756559844098054),(1112,279253966913945622),(1113,279249568330465294),(1114,117659958714422),(1115,2892119),(1116,3416445),(1117,963869287847886934),(1118,14315123807345938333762),(1119,98967590600828),(1120,120407261962393),(1121,102815075917977),(1122,16309330098),(1123,13023680565607273906190),(1124,309521584107551009145864208432),(1125,120411020517526),(1126,1062978718233223343),(1127,1094504467595583658),(1128,120410952958111),(1129,3383631),(1130,48383477940238),(1131,85772108242972),(1132,4612231004014239809561),(1133,3416411),(1134,2842967),(1135,1094503917571162290),(1136,133602609111123),(1137,31435871735624143372337174),(1138,16242221173),(1139,8929260079443331440723),(1140,1612355193964904486),(1141,1089970077414260853),(1142,8633787858466026315806),(1143,32245729223884262799930292821476816203740468232217),(1144,16309330130),(1145,2809918),(1146,279240771163570190),(1147,102816619602090),(1148,102816686727318),(1149,102816686727321),(1150,3481969),(1151,117659421843502),(1152,3383659),(1153,563008783467921468),(1154,279240771163602966),(1155,101717040799896),(1156,128657559052442),(1157,3449203),(1158,486447589735399466),(1159,3383667),(1160,8486484158686758821927),(1161,481935189854003214),(1162,299616552599068435315392135216),(1163,1855549573910167608),(1164,247613398103517356855681695750),(1165,3652689537967054733318),(1166,4464634533975712595993),(1167,86869271273502),(1168,1657411531472437278),(1169,91277847263391892178780174),(1170,1711471770639171692),(1171,119308287082633),(1172,1053944579131490446),(1173,121510196510876),(1174,837765196256469035),(1175,972895731106103367),(1176,5829855740959857762334),(1177,124806650757288),(1178,1711436585663037469),(1179,96216797241383),(1180,116009215451290),(1181,8412683686993852940441),(1182,12507342870528068485154),(1183,120960977617083),(1184,96218677321870),(1185,94904919870141509616984090),(1186,7895931630504640978999),(1187,279256166205636650),(1188,93698170950976262201860146),(1189,1094504467595583690),(1190,2028392006581302911773276692037642),(1191,24697512044),(1192,1711436585058926652),(1193,133603012305055),(1194,1094495120404332698),(1195,202318528995376),(1196,1026942225639637192),(1197,118211594494102),(1198,120410617782426),(1199,1035946675981140168),(1200,13872496542762007986201),(1201,1914089222441615402),(1202,129207784317098),(1203,1035928531287408799),(1204,30226503176130749723328518),(1205,1094477526070509718),(1206,102815948423322),(1207,1094495120471548054),(1208,103371275130779929384542230),(1209,1094498968963555482),(1210,86441406115155582617075737),(1211,1094498968359362743),(1212,133056142303399),(1213,4612231017210124419128),(1214,50583440965664),(1215,183632065781847),(1216,133605092802710),(1217,14020088512500852416604),(1218,1878069771875614780),(1219,1053963273782313164),(1220,986391685037965471),(1221,819750799357239312),(1222,50583441063950),(1223,1630371791766306890),(1224,396364600662294550),(1225,183625354190855),(1226,3246906197744044687374),(1227,10551803340134145040406),(1228,1058449279075868826),(1229,716156463458951310),(1230,1099011914909311159),(1231,202317388111945),(1232,986376289995956366),(1233,48383478251552),(1234,133604757151925),(1235,819742004069523484),(1236,1585333595462172697),(1237,50582501195790),(1238,414371849796050961),(1239,396364600662540310),(1240,3357586677029776121878),(1241,3407934),(1242,562998336093945885),(1243,27808651554922487624187926),(1244,562999987106463776),(1245,3121214),(1246,563013732344234046),(1247,1094503917571219669),(1248,4612172455569682333725),(1249,819723859510845494),(1250,12987232994301338918942),(1251,59380607828038),(1252,544999333499174974),(1253,1044962122311319752),(1254,8486331036855090659496),(1255,15975159621249294188566),(1256,48383209504782),(1257,133605831114962),(1258,8966176092744169717970),(1259,846817485871673480282282582086),(1260,133051511119902),(1261,8080642281020750913695),(1262,1062978719844090060),(1263,118761685926067),(1264,129207784677578),(1265,10201276503),(1266,1540278906819895321),(1267,1094495670428696791),(1268,127008761258150),(1269,16443318452),(1270,309517956149306867213540851746),(1271,202318528995432),(1272,118761684885527),(1273,12765709898993713274909),(1274,810743601982406702),(1275,127558852821031),(1276,127008760471591),(1277,972895731106177177),(1278,183624683593798),(1279,15090940893057291403287),(1280,4612231017211466842174),(1281,1693555778151940137),(1282,16443408573),(1283,1666456664482406450),(1284,1693419988130259000),(1285,990912325283471514),(1286,14021182889409393819693),(1287,8966180598543021744346),(1288,113643639274789055085912152),(1289,193520220758045),(1290,63144374267366975972841018894749884426),(1291,6774587281134452704859812604198978),(1292,133605428519069),(1293,14765744330),(1294,101167351988383),(1295,563013731270246460),(1296,6369280803736156874078513518837819),(1297,833232459302371390),(1298,711647909250457630),(1299,129205167038618),(1300,202318528970829),(1301,916142128071780891859564265587),(1302,120960977158219),(1303,111838699131638170830815314),(1304,1094477526137757862),(1305,1585355589789130782),(1306,101167352135835),(1307,1026942225773822109),(1308,8560329705972183711912),(1309,1504321037227180175),(1310,534855083523247076908274466960),(1311,12617998506),(1312,47833453682713),(1313,120410617364555),(1314,1044962122311000233),(1315,284756435538809090376894529542),(1316,12618090917005437370455),(1317,87971601760283),(1318,4243215057748501389374),(1319,563008784273473624),(1320,118209849516210),(1321,8412701700842472407194),(1322,16376553698),(1323,73450729886136926427529384),(1324,15436054633),(1325,282282369181081190045405478946),(1326,1058470170803519662),(1328,56825896815999337094086801),(1329,193520220741649),(1330,59379533873184),(1331,8412701696994047139994),(1332,13651153627726985224245),(1333,14020088512500852293692),(1334,1026942225639629000),(1335,3394610777814739673119),(1336,133605160050871),(1337,133605361270971),(1338,133605160050838),(1339,14564376781),(1342,133603213525146),(1343,59380607942688),(1344,193522167373856),(1345,3039575),(1346,23690281008),(1347,57180510617632),(1348,12618090910408166268950),(1349,202318260527152),(1350,133603280773274),(1351,100616052662426),(1352,37783396492986990186651673),(1353,6678442016945235722380),(1354,120410080772283),(1356,4612208484366701297693),(1358,25569361968),(1359,1053929182612791326),(1360,309521584144417456451582492706),(1361,1693419986250702873),(1363,28790456352),(1366,117657945710681),(1367,122105197404643204859756578),(1369,87971601817753),(1370,50583441031182),(1371,12214255646),(1372,1630361895557619754),(1373,9664847919),(1374,16617195862012035563948715911055269894),(1375,1094478076094881962),(1376,968389378672164878),(1377,1058448728716075162),(1378,96218408689806),(1379,68725584363582),(1380,100061799997494),(1381,14020088505352482938909),(1382,1558304301117038618),(1383,309521583849251543470790049826),(1384,65289410570967669760229521),(1385,990895282853224588),(1386,114852565094403134571905113),(1387,1040428282691272873),(1388,851283146125410358),(1389,6715425585332479049791),(1390,94905289007702009469853725),(1391,101716369547318),(1392,86441553689108172293513230),(1393,711654505246343185),(1394,37782879880552540019073050),(1395,4612167954170957496352),(1396,13651113095330338922551),(1397,24698003504),(1398,1094498966547349654),(1399,15975159617400802197518),(1400,128655344099497),(1401,14020088509751536091181),(1402,126458267320470),(1403,1094498968963571890),(1404,1094498968963571893),(1405,4464575987180556722193),(1406,1040432681274695830),(1407,1040455772025569454),(1408,37783396492987537794793497),(1409,1878064824006098994),(1410,15975159617400802197542),(1411,93695994050526330485137446),(1412,13060772240176380764199),(1413,1058470171944501402),(1414,1058470169796755610),(1415,13872514559911175979064),(1416,120410684514446),(1417,101167352037527),(1418,12349530278),(1419,134156727500951),(1420,11142585555746422120490),(1421,11585118260682304167978),(1422,1711436585663029308),(1423,252559717282669742849288912902),(1424,86871082655759),(1425,183625354764302),(1427,279249017567961110),(1428,12617969311018801094687),(1429,986391134678106271),(1430,981886985562701887),(1431,100066296061983),(1432,103366643826845),(1433,56826413414915290053197854),(1434,810742502202261534),(1435,133605830893746),(1436,309521584107551004197323767858),(1437,102815008735374),(1438,102815008759950),(1439,8633792384609131380768),(1440,4966563854),(1442,100616455323807),(1443,1094503917571063974),(1444,1094503917638443174),(1446,128657559011482),(1447,414378999171719190),(1448,58829979500558),(1449,14631010397),(1451,837755302798901281),(1452,119856968712281),(1453,1504332033686257678),(1454,102260554547225),(1455,544992183518961681),(1457,6863008549519725232191),(1458,247615514129579596624601300998),(1459,224308023312483),(1460,282281160255261575416230772770),(1461,183625623232582),(1462,118208238706845),(1463,133606099574934),(1464,8929278042715825545322),(1465,1089950282781990928),(1466,486447590205276202),(1467,963870387493060671),(1468,100066228953135),(1469,102815075917966),(1470,34760011924705548324511766),(1471,128657558601887),(1472,8486321992267675230262),(1473,981871587366625310),(1474,990912328639144093),(1475,13355929156955920621615),(1476,981871588574732318),(1477,4464575984983681204262),(1478,14362542169),(1479,128651182694475),(1480,27649736808),(1481,1053925882802675799),(1482,1089954680358510679),(1483,128104850071694),(1484,972895729361543321),(1485,8486475169637500256406),(1486,86867391528985),(1487,86871619870750),(1488,115459191160925),(1489,65288783476248604570755208),(1490,10551816859179431485462),(1491,85770228736031),(1492,837768498281513018),(1493,34759975017706602023329818),(1494,183624280449031),(1495,120410617364573),(1496,13208386729564038815782),(1497,10847005300604660940839),(1499,125356742205612),(1500,15772459226),(1501,1035946124144730262),(1503,833266548055834670),(1504,126452159406151),(1505,792729752826003600),(1507,100616052662429),(1508,247605237042488134778759692312),(1511,133605830877350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570768,get4 s2570768 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570768 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3a189c3ef175d 0xa2c42782310456 0x8ae00e8753109e 0xb4416981bf04fd) (w 0x16964dd8a6a8463 0x19be23788e10b1d 0x219c42086690da6 0x26ee1318ad691c3)) (q (w 0x163a26fc37f09bd 0x1b4c22c85371542 0x297e42086df0d52 0x1d543af876509e2) (w 0x72418e822b0e9a 0x125c197832d166a 0x29e6198872f0ece 0x29ee3b181e90ec1))) (q (q (w 0x8ac0f489030ec1 0x16943b24a97892e 0x29e454b87631537 0x1cbc18e822b092e) (w 0x26ea53cc7670662 0x113c2bd4a97840a 0xb0a227c9ed159e 0x1adc2a44aa584ee)) (q (w 0x2aa658982308d6f 0x2aae0df84e703ce 0x2ac600e80870e31 0x692592c7230349) (w 0x24cc2894b438fe6 0x1e025aac2ed1697 0x1f8a3c0c065003a 0xd0c3cb4b61896a)))) (q (q (q (w 0x2c45be4baf803a 0x2d4055871c96fb 0x1e5c0fa87a4976b 0x5cc0b886ec977b) (w 0x2c1e00e8b06978b 0x1c643a980ad0f5d 0x1c5c056879a9797 0x11742544bb5976a)) (q (w 0x2f463f781a4979b 0x164a5e9c3ab0a19 0x190423c4b05960a 0x20fa5eac40712ba) (w 0x19ea41fc4ad00b6 0xb5c1ac4bd7803a 0x1b1600e86c497b3 0x2d545edc20310c9))) (q (q (w 0x16325eec34b05d2 0x1a142ad85a30a5a 0x2f7e25984bb0aa6 0xc14183803303f5) (w 0x2c5c1684be1803a 0x23c58b4be3851e 0x2f961f08532962f 0x13340e6829d032d)) (q (w 0x2fa6210856e97cf 0x4e409a803f093d 0x2fb61a3822a97d7 0x9225f7c521170d) (w 0x15525f8c3150592 0x25c4ef4bf3851a 0x2fde0d3850097eb 0x26125fcc04d029d))))) (q (q (q (q (w 0x21542be4bfb9542 0x2ff628f89bc90ab 0x296e2ae856714b5 0x2ffe2c78591042e) (w 0x1f6a600c48f0c59 0x300e33d88fd1516 0x114c22c855d0c51 0x1eba314c5810afa)) (q (w 0xd6414a8331060a 0x2e3422c818713da 0x160c28c89c903d6 0x123c39d85370a3e) (w 0x12cc3b78bff092e 0x22e42c985ab0fae 0x74416b82511366 0x19ec47e8a290c52))) (q (q (w 0x13c43ee86e51052 0x300c3e087d10fb6 0x114c22c862c980b 0x8540cb8a5b1392) (w 0x18a40e88c050536 0x23f44148c031452 0x1f443e0867b0dca 0x1f743ed84f10ede)) (q (w 0xb2c1138a3e94b7 0x4a2602c2050a32 0x2e324cec55b133a 0x15f441c82d711f6) (w 0x1cea603c7db09e2 0x121c24b87cf0d4a 0x1bf40c189668d4b 0x1b2c47e853d04ae)))) (q (q (q (w 0x2ddc5f6899d180e 0x13c426b8c050f0a 0x296c00e87af0fb6 0x1e6a365c4b30fae) (w 0x7ac5e949678582 0x2f4e37587dc94b7 0x301e3ed84f10d96 0x2e3409e8181010d)) (q (w 0x2444304c09933a 0x2514043497792ee 0xb5c4bb879b027a 0x302e3ee801d0f5e) (w 0x1f6c2be8c090b01 0x30263ee801d0f5e 0x14842788c0b0a22 0x12d43ec8c070fba))) (q (q (w 0x144625987db0d96 0x255a365c02f03f9 0x123c3194c078d52 0x7ac1654c0b8926) (w 0x2f841828c0d841a 0x8dc365823a981f 0x25de30189768d97 0x3002608c459095d)) (q (w 0x7045e74c018926 0x2f3e28887d50966 0x2da2609c6830971 0x9225b4c55d0ace) (w 0x2aaa578c50115e2 0x30560e085010332 0x8dc11c800d0371 0x43c14283168373)))))) (q (q (q (q (q (w 0x11ec52d8318982f 0x30046094a5b8226 0x306e00881b69833 0x4a24fcc9f9046d) (w 0x221c277857d179e 0x1f6c28887d50966 0x139c5cb8500979f 0x14fc2958628972f)) (q (w 0x2b5656a84a8983b 0xc842d14c1f9802 0x9bc13887d917be 0x139c0d382c1160e) (w 0x307434284ef09f6 0x1f54259876f096e 0x1b0c36985930c12 0x14443ed88410d52))) (q (q (w 0x30863ee87c10fa2 0x1b0c5e7879b12ae 0x308e3ee88410d52 0x7b428c8b6917f9) (w 0x30042ef81b903d6 0x1a0c34284f909f6 0x1f5c25b8c1d1842 0x2f5c45384b30ede)) (q (w 0x1f6c42086a90d86 0x1f743e087d10a22 0x14e25fecc230f0a 0x2ff429081f513f2) (w 0x2f5c4538c230f0a 0x1f7428887d50966 0x14fa4fcc8410d52 0xc84296858d0aee)))) (q (q (q (w 0xb7c16d85a28a7f 0x2bf65898afc97fb 0x220c2d14b138382 0x7ac28c851f1102) (w 0x1e1458a81a7046e 0x1e6c5eb88a71626 0x12dc342853f17fa 0x12cc3b787d10fae)) (q (w 0x1f6c3ee85110faa 0xb5c42086d30d52 0x30044de453f93f2 0x1aa44ab853e93f3) (w 0x18b229fc7dd1082 0x15fc22989bd0a56 0x1f7460087db133a 0x2c12610c7c10fa2))) (q (q (w 0x6641658c2383d6 0x139c0d38c211472 0x1b0c60e84ef09f2 0x1a0c3c288410d52) (w 0x1f043eb84b7180a 0x14443ea84b30fa2 0x14fc3d787db0fba 0x308634087dc983b)) (q (w 0x1e6c29c852d17f9 0x1f442738b1509de 0x14443ea84b30ede 0x309616b87db0fba) (w 0x17bc11b8c0d0d95 0x21043548c25034e 0x301434287850bd2 0x30843eb84b7183a))))) (q (q (q (q (w 0x1444259853f0f5e 0x3036600858a8a7f 0x26f2314ca290c51 0x14d460084a90aea) (w 0x12dc341862909f2 0x1f7428887d10f82 0x1aa4338853f0fb6 0x27e2314c8410d86)) (q (w 0x1a0c2a984f90ab6 0x1f6425c826f0dd6 0x2bc40d38b070582 0x12cc3e887c10f5e) (w 0x9443ed85110faa 0x182429085030a7e 0x1e6c3ee86290b26 0x27e642086c3179e))) (q (q (w 0x1cec5a98a130ead 0x22ec60b8b3b0236 0x28fc18b81ff048a 0xb141be826f014e) (w 0x1e6c4fc81bd0582 0x69c33887d3179e 0x18245e984ef09ce 0x210436186290b26)) (q (w 0x27e628887d50966 0xd6414b82ef12cd 0x300418e818b032e 0x211c4de858d171a) (w 0x94c12b8b690dfa 0x139c0d389f90f0a 0x2f4c27784f909f6 0x18a429085930c12)))) (q (q (q (w 0x12cc3b787d10f82 0x1f6c3ee85110faa 0x2104369853f04a2 0x9dc5ef81288c53) (w 0x14b4607858d04de 0x16ac16d8bfd042a 0x2c4c3d785930f36 0x1dbc3e8822d180a)) (q (w 0x1f6c3ee87d50966 0x74416b88410da6 0x17a43eb853f0c52 0x17a628884b70d0a) (w 0x259e60084590af5 0x27e64408bff0a6a 0x1c744fc88fb0f5d 0x168c3cd829b05c6))) (q (q (w 0x1e141298bfd16d2 0x12dc34186850bd2 0x14443b787d10f82 0x1b4c36187db0fba) (w 0x18a40e882d71082 0x27bc3ee45e98a7e 0x300410a8aae93f3 0x13e42bb89bd0b1a)) (q (w 0x14844fc8a1383a2 0x1dbc3e887c10bd2 0x1b4c35487db0fba 0x14fe29f86291082) (w 0x31445d82e90461 0x1f4c28c82031556 0x1ebc28887d50966 0x1e145f68b77003a))))))) (q (q (q (q (q (q (w 0x20ac29e45e98a7e 0x18a629f84b31812 0x300454eca9d0b15 0x147c3148aab89f2) (w 0x2ddc3ed899d0bd2 0x12cc3e887c1180a 0x1f5c29f801d0f5e 0x18a628884b70d06)) (q (w 0x20a42bf88c31719 0x60c352858b0db2 0x1f7431482570dfa 0x26742f4851f17da) (w 0x30145bb87850fb6 0x14fc00e87af0fae 0x259c2c546298966 0x1aac35688b91052))) (q (q (w 0x1f743e887c10a7a 0x147c28884b70d06 0x2ddc3ed899d0bd2 0x743d787d7180a) (w 0x1f0455584b30a7e 0x12dc34187dd0fa2 0x26742f4851f0a22 0x1f5c6028b770fb6)) (q (w 0x12cc29f801d0f5e 0x2fc19782308bd3 0xb8c0c1871d06b2 0x94c12b85a30dfa) (w 0xb5c2f4825104aa 0x2ddc5f687db0c52 0x12dc60286850f0a 0x1dbc3e987d10fae)))) (q (q (q (w 0x1ebc28887d50966 0x1bf22f4c53f003a 0x6040c1871d02de 0x743d7813d010e) (w 0x7410c87ae8c53 0x60c3528a9c8433 0x86438e816f0dfa 0x30544ce878517da)) (q (w 0x1f5425987d30c52 0x14fc00e87af0a22 0x1f742f485210fb6 0x96c12c8b688c53) (w 0x60c38e86fd105a 0x21c0b189450302 0x1dbc3e8879b027a 0x1aae3ed801d0f5e))) (q (q (w 0x227a356c8930951 0x1bf455681830d4a 0x1e145f682570432 0x18a43558c15133a) (w 0x12cc3e985e90a42 0x743d785110faa 0x14463ed87dd0a7e 0x70428081e715f9)) (q (w 0x2954094453f910e 0x161429c45e98ab6 0x16742ec81b88a73 0x1f640948ae88373) (w 0x1766089873a8b0b 0x15f2314c40d127d 0x17a637288290bd2 0x136a352c05d02b9))))) (q (q (q (q (w 0x1aae27886671766 0x125c3e78a190e75 0x19e2443c481090e 0x165c361489f8912) (w 0x259e18e83588b2f 0x14442c286b91365 0x15d44c2499d8fb6 0x1f6c36f89b30bd2)) (q (w 0x1e6c4ce87dd110e 0x298445d45e98a7e 0x2cdc15080930112 0xc8c39d818906b2) (w 0x297a4c2c7dd063a 0x17a416f86df0af2 0x1dbc3e08887130a 0x26743ee81bd0fb6))) (q (q (w 0x17a61a0853f0f36 0x2dd24c2c69d0a15 0x17ea4cec52103d6 0x121c2564a5f89e2) (w 0xdcc1d583e494c3 0x13bc28f84e50a2e 0x23f444a853d0a76 0x1f5c60187d50cf6)) (q (w 0x1f5a54ec7dd0d02 0x114c5114aab8d02 0x2a5c1be8a3e9447 0x288c1674aaf840a) (w 0x9bc13a89ed0382 0x16142a484f90f36 0x20a429e853b1406 0x26cc37288fd0d72)))) (q (q (q (w 0x4a455787af0cf6 0x1f4c3e084bd0fb2 0x1f6c3ee85110ede 0x288e3ee8aab153a) (w 0x97c18a82871175 0x69c124834f04c6 0x14f4354882109b6 0x297c5eb87af040a)) (q (w 0x1f5425f84c109e2 0x1f6c2888a9d1446 0x1cec55987569447 0x58c0b9816d171a) (w 0x161444386790dbe 0x1e6c37e89b30d72 0x1f6c288853f0bd2 0x288c1288aaf0f5e))) (q (q (w 0x2eda2f4c7dd0fa6 0x70416782490402 0x16142a4879b04de 0x1f6409489b30d72) (w 0x2abc3d785e9097a 0x9443ed85110fa6 0x18e41c245859446 0xfac00983858b42)) (q (w 0x704023879b058a 0x7ac124824b034e 0x142c50984f9006e 0x1a7445c89f9131e) (w 0x26cc30488fd112a 0x1f5c29085930cf6 0x1dbc3e887c10b0a 0x9443ed87dd0a22)))))) (q (q (q (q (q (w 0x1aaa2c2c4d71446 0x27b431982db0bbe 0x2a844e4857d08a6 0x136c0e5853706ee) (w 0x21444148a290cce 0x1f0433d86e511fa 0x1f74288876f0fa2 0x1f542788a23045a)) (q (w 0x14f20e5c7db0b0a 0x14622c2c4e709de 0x69c11b81eb15d6 0x23f42c985f30b0a) (w 0x17a60e587850cf6 0xb5c1778aad0afd 0x114c25446ab859e 0x14ec50184f913da))) (q (q (w 0x123c56748878a7a 0x9cc29e853b110e 0x23f43ee876f0f82 0x224c37288290cf6) (w 0x1ae43ec854910ce 0x14443ed81291366 0x60c062815e910f 0x14402d86fd0eae)) (q (w 0x1aac0d3823b008e 0x152413788870f36 0x17a425e87d90252 0x164c2f987db0a22) (w 0x1b9441489b30d72 0x2022f4c1cb0f0a 0x1ba40c183a10752 0x16c1b9875709ca)))) (q (q (q (w 0x1f4c1f483e5008e 0x14dc1b386608743 0x145c111851f0a66 0x23f41d083ab0a3a) (w 0x95c37e867b112a 0x88e0e587850bd2 0xa54229845913d9 0xe8629a857d0af6)) (q (w 0x123c14b893d07f1 0xe844de858d090e 0x1f6409485470a92 0x9541298223097a) (w 0x1ae445c88290bd2 0x1f443e089b30dca 0x1f6c3ee85110ede 0x2d6a111c1cb0f0a))) (q (q (w 0x14dc29e851f0466 0x23f444a885109b6 0x72c3c285110cf6 0x18ca1d4c7db09e2) (w 0xea43ea451797fa 0x1ebc14d83048753 0xe84229828d13da 0x2a844e4857d0d56)) (q (w 0x2a2c117853706ee 0x69c0d881ab0f36 0x2144414866709b6 0x19ec37285ab11fa) (w 0x14443b787c10b26 0x13c40e587850fba 0x1f541d484c10fb6 0x1cea111c2230743))))) (q (q (q (q (w 0xc741988951092e 0x125c2ec87ce8753 0x1bac56a8533890e 0x1ebc0f583a90632) (w 0x22e44498bef0a16 0x19ec4d988670d3a 0x1f6c3ee85110a42 0x2c622a3c1cb0f0a)) (q (w 0x9444b2858503d6 0x17cc2a387d70446 0x1e1433d88fd0b26 0x3143ab45858396) (w 0xb440d3823b00b6 0x15243cd826f0d56 0x161425e87d9110e 0x14ec27d84f91542))) (q (q (w 0x14443b787c10a7a 0xd4c12887db0fba 0x17cc2a387d70446 0x1ae433d88fd0b26) (w 0x1e1437288291366 0x151c3eb83a10396 0x2e4427c8c1e8397 0x22040cb42238da6)) (q (w 0x224c36982230743 0x14845f7869f1202 0xd4451f422384a6 0x2b0c04688608a8f) (w 0x13022c2c28d17ba 0x151c0438585155e 0x21822c2c205180a 0x17661468bdd018a)))) (q (q (q (w 0x108a2f4c1711531 0x1986198810b02fa 0x4a42f486e98e76 0x86438e8aad0bb2) (w 0x16143c28b7717da 0x72c00e87af0fa6 0x125c57345d98fb6 0x5f40c0873b155a)) (q (w 0x1ebc09e808702c6 0x59412445e9803a 0x2194289834f065e 0xc5a0b2c28d11ee) (w 0x1b4c1d485910a66 0x5940f5850b1202 0x743d78511051a 0x17643eb85e90a42))) (q (q (w 0x1aaa0b2c1cb0fb6 0x9bc40b8829034e 0x163435b87d50db2 0x1f6426181290a7e) (w 0x17a4290851102ca 0x72c3ed85d90fae 0x1ba40b889c082cb 0x2fb410c871d155a)) (q (w 0x14842f481650f0a 0x1ebc3ed85d90fae 0x23ba0b2c1cb003a 0xc9c1928b5f0aba) (w 0x7ac2908875105a 0x1bf439d871d155a 0x25142a387d70fb6 0x58c0c1817d0302)))))))) (q (q (q (q (q (q (q (w 0x2ddc09e80870b0a 0x1dbc3e987d10f36 0x5940e5801d0f5e 0x2edc51a43a98fba) (w 0x1f4c18a831703fe 0xc740e5801d0f5e 0xa2c1d487dd02ca 0xea40e5801d0f5e)) (q (w 0x7443687ae8a67 0x2fb43ee8165063a 0x16160e585330f0a 0xb5c1c6818306b1) (w 0x1b0c43a857f0dfa 0x152435e890f1126 0x9bc14687d90252 0x1c745c687db0b0a))) (q (q (w 0x14cc3c28bed0432 0x1f740b2831d0752 0x14440e5801d0f5e 0x3fc2ca41658fa6) (w 0xea605388f48433 0x2f5a288c0f70e75 0x19e2299c521130a 0x176639d8585892e)) (q (w 0x17a62c8850708e1 0x19be45c88db0cdd 0x1652355c8fd17ad 0x2a9c30b46b78166) (w 0xc8c07b8497060e 0x744a14617803a 0x1ba600e889e8d7b 0x1c7616f81a90581)))) (q (q (q (w 0x1dbe11e814b058d 0x18de5c386370b19 0x6bc0d482190b39 0xc1458d876f0642) (w 0x16ac30485f3061a 0x3523c2c01d0b26 0x7b40f981af0352 0x1f4622c84a88f37)) (q (w 0x1f4e00e81f5128d 0x12da40bc2551541 0x1522416c59d0bc2 0x1a0c0cb84b70abe) (w 0x15c029859e8abf 0x221e5da875690db 0x19be24381030cdd 0x19ba477c4bd0681))) (q (q (w 0x19be00e81031152 0x14ca454c1f50609 0x16c17e48f7896a 0x24f625a854c85fb) (w 0x143a4a1c8731209 0x12d44a2c9b30d32 0x27e600e8840928f 0xb4a509c1bb1629)) (q (w 0x8f40a881a7014e 0x1d1c2ae874a9447 0x9f6353827c94bf 0x1a9e40984870fd1) (w 0x41e2cd85bb020d 0x2a761bf83871015 0x2a9e1ad835f086d 0x69c119824d00c9))))) (q (q (q (q (w 0x9f2119c251008e 0x121c2c7427d8322 0xdd422489909557 0x2ace5408748955f) (w 0x2acc24b8a811025 0xd143d54ab3895a 0x27ca427c13d109e 0x9e453149f387ee)) (q (w 0x121c50f4ae7892e 0x2ba602d823c943f 0x1c42575c05b0ea1 0x2bc62158bb50162) (w 0x11ba57ec0ad1749 0x14f2216c669085a 0x6c4459465b8cb6 0x219c21689049633))) (q (q (w 0x23c43fb442d92fa 0x2c6e3fb81a491e3 0x20125adc0510e11 0x1e3254ec80f153a) (w 0x29263c387911492 0x128e25684a30a6d 0x1bfa542ca850959 0x1d9a5bac70d090e)) (q (w 0x12443194b779712 0x40c2164491892a 0x125613786c4885b 0x15ea5c4c1bf1629) (w 0x1e725d9c4cd0992 0x19e25dbc7cf016a 0x8403d4bcf890a 0x2f7e081879697a7)))) (q (q (q (w 0x1fa440984870859 0x24b6496880a885b 0x2da411c8230479 0x17bc11e40b78b6e) (w 0xbac141856c8b6f 0x17b62f682c685d7 0x39a2f7c2770d89 0x16ec0824bff8042)) (q (w 0x22407541058b36 0x300e1bf86668b77 0x30262388a4708dd 0x2cd2607c287062d) (w 0x153219ac3350666 0x1f9260ac27707ee 0x277260ec80d090e 0x50c23749dd897a))) (q (q (w 0x11ca610c3f71512 0x1cda239c1010776 0x6c45d84c2582ce 0x17662ec87dc984f) (w 0x2b82614c44b108d 0x1bba570c4891132 0x1fa2615c16702da 0x202c409874915ba)) (q (w 0x3dc3174add8f7a 0x1ef440987490eca 0x30be0b686f8985b 0x1bc25d3cba70ecd) (w 0x1d4a571cc2b15c6 0x218c3b34c2b80b6 0x2ebc3c04c318ea6 0x60461ac0871867)))))) (q (q (q (q (q (w 0x134c0d24c378852 0x30ee0b389969873 0x2e1a288c5110f5d 0x9a45924c3d896a) (w 0x30fe0b6816b0dda 0x31060b581670e1d 0x310438881710e5d 0x13ec0c68b1e9887)) (q (w 0x2c7e12b853d0476 0x31163f481030f79 0x692623c7e10349 0x5d437747038e06) (w 0x204a5e2cbc50e1e 0x1c62624c72d08ba 0x125c3a44b5d96ba 0x12b42438c489897))) (q (q (w 0x1cb422687dc989b 0x312e6258812989f 0x1d5a626cc4d095d 0x1d625fcc6fd17f2) (w 0x31460798113029e 0x314e0b681750e21 0x314c378816b0dd9 0x315e164850098ab)) (q (w 0x1c7c62cc4870e59 0x1f9a5bacb7502ea 0x1cf43f5877104f2 0x29c41f4c5b8fd2) (w 0x317e134835898bb 0xcdc58d4c618312 0x2414455897098c7 0x14ea4b8c0ad0dca)))) (q (q (q (w 0x25c2632c53d159e 0x11340b5897d0902 0x319e25e897692e3 0x2732634c32f17b5) (w 0x23c1694c6b871a 0x13412b886298db 0x31345ac84ae90c7 0x318619c8c60989b)) (q (w 0x155a637c4e30885 0x40c3f545578842 0x30ec46b4c718f7e 0x29845ac4c7396ba) (w 0x223a63ac0cd1892 0x2d52302c19b0c0a 0x29440e5488f85d2 0x2d561468c69111e))) (q (q (w 0x3244b584e31301 0x72c28984bf12d7 0x26061468b550962 0x2b9624b80f715c9) (w 0x1d225aacc2d1015 0x30b63de88130c2e 0x202a46ac05b11a9 0x1ef4409870b10c6)) (q (w 0x297c41c874298d3 0x1efc0fa880c98ef 0x202c49688f698f3 0x1ef4409880f100a) (w 0x31f60b5884c98f7 0x2fb44264c7f97da 0x1be42908c3c9903 0x30f638387090e1a))))) (q (q (q (q (w 0x320e198818906b1 0x29c642c6e10881 0x5ac593805b190f 0x192c0668b8d088a) (w 0x31fe63f8bed10ce 0x119a48bc841122d 0x119e21e84430732 0x4e2644c4f1122d)) (q (w 0x9ac6354c8b8312 0x14cc27c8c1898d7 0x7d460cc6eb0dbe 0x2fb426b81e90ec2) (w 0x1d943b3875b0eaa 0x160c5c84c8d8a82 0x13c44e486df1082 0x2e44646875e9723))) (q (q (w 0x2fb43b387530eca 0x315c59b4c8d98fe 0x2b3c4a7835898af 0x1b0c5c4857b1136) (w 0xb5c171848f0d52 0x247c4bd86df1082 0x2e443af8c8d0ec6 0x32040b18c430eca)) (q (w 0x1d343aa80cd17da 0x31fc5ce8c7f0ece 0x162c1908b68929f 0x22e45f7888312a2) (w 0x19dc339890111fa 0x2e7629084ab0ce2 0xa3453c8a35062d 0x2fb45cf884c946b)))) (q (q (q (w 0x2cd2646cc7f019a 0xd64134826b182e 0x310c62983310de2 0x31fc0668c8d02c6) (w 0x26743b040cd929e 0x180c63388650966 0x1d9c5f6897b0ec6 0xba459a832f05ae)) (q (w 0x1d9422e894f05da 0x180a4cecc7f019a 0x1d8c301cbdb097e 0xcbc22e899d12f6) (w 0xba41768b350eca 0x2fb43b380cd05ae 0x310a066c94f18fe 0x231a4a7cb25066e))) (q (q (w 0x231e02684af04ae 0x12f44cec2070595 0x1c3c137861697b7 0x2f6c0cf8c610a26) (w 0x14040d388c70dda 0x1c645f6822d097a 0x286438f4c7f8e5a 0x2e743878481090e)) (q (w 0x135c63f872715ca 0x1cb438c87130e42 0x2e765c480cd0e56 0x69c11b85eb180d) (w 0x1c9c12882cf03ea 0x2c945ed83590506 0x1cb45f6822d129e 0x31840b180cd0e32))))))) (q (q (q (q (q (q (w 0x1f4c39345eb9886 0xd64137831d17b6 0x17ac0df826b059e 0x5b462186ed18c2) (w 0x8b438c8b9d02c6 0x89413645eb819a 0xb4c0d388c6844b 0x1d221d4c04d0752)) (q (w 0x2fda463c80b15ca 0x7d42998b050966 0x4fc24086de973b 0x1a64137863697b7) (w 0x21044d987d30da6 0xd6231bc359063a 0x21742f54bf78676 0x2fb42888bf88bd7))) (q (q (w 0x9d4290855e8a23 0x65617381951102 0x13e427d8c010c1e 0x1b0c36986b90af6) (w 0x25ec42089b30dbe 0x1cb4394872b0aba 0x1c84389871b0e32 0x24cc61c82fa8c1f)) (q (w 0x8ea5fcc3370672 0x2f5c0d388a71642 0x9445f686f9162a 0x1d405d80e6980f) (w 0xa0605d82809873 0x301c0518c3917b5 0x2fe41ac8c8102da 0x135c3078187045a)))) (q (q (q (w 0x2e241598bed019a 0x308c4b24bdb8bd6 0x2f6c58a8933034e 0xd641288c0718c2) (w 0x61c1168b8917f2 0x33426b85eb0c1e 0x32040b682b317da 0x1bbc1dc870c97b7)) (q (w 0xea65f68ae30752 0x210424786a918c9 0x69436f82930773 0x1d243a087310e72) (w 0x9a46408167174e 0x62c5c4835904a2 0x17ac3078bdb0752 0xacc5f680cd09ae))) (q (q (w 0x9d613a855e980f 0x13e42968acf1802 0x1ae42bd8a030b1a 0x26cc35486c30da6) (w 0x297c2d2848f1082 0x1cdc398873f0e72 0x59c5d387490e8e 0x17ac603831d1902)) (q (w 0x2f6c2818bed09ae 0x23ac37188be97b7 0xc7419b83391686 0x1be45ce8706980f) (w 0x2e745d44c238e1a 0x318463c82811686 0xd641288b051846 0x2e242618501034e))))) (q (q (q (q (w 0x3204603816d030e 0x135c2f5860f1712 0x2f6c1598bed019a 0x1b4c4928358980f) (w 0x14845ce884104a2 0x1d243a2873714be 0x62c6408167174e 0x183c5ed8c070752)) (q (w 0x2fb415985eb1712 0x28f22f5c4d7019a 0x134511460f8186 0x33c5aa492582da) (w 0x228431740cf97da 0x29c45c645c18b82 0x4458f462f888a 0x249447a823b03e6))) (q (q (w 0xacc0b6804d04ae 0x16a442086a909ae 0x462c985f310ce 0xcdc1ac825118c9) (w 0x31840c48b250526 0x210435480110dda 0x2fb45c4872b08a6 0x1cb438d87130bd6)) (q (w 0xb42008c0cd0e32 0x125c30b826f18ba 0x1cb40088c410e1e 0x460668bed0e32) (w 0x112c385804d1165 0x2c540d3860f02ca 0x8b45fc835904a2 0xcfa307c187088a)))) (q (q (q (w 0x2e640b2844b0502 0x11145c4860f18c2 0x22ce42e80108c1f 0x72a511cc4b0cf1) (w 0x2b8c511844b1732 0x17ac008860f088a 0x3dc4a141cb97da 0x250e3de8749185a)) (q (w 0x2c7e06185bb0ad9 0x112c3a481671285 0x72c0c58b1f02ca 0x11145f680110c1e) (w 0x218c3d740118bd6 0x218c37641cb8fba 0x183e38c872d0e4e 0x72e3eb81cb0df9))) (q (q (w 0x1bf640988c70f79 0x1cec3ee8ae50f5d 0x2c7c37e844b0fae 0x112c5cc81ca8dfb) (w 0x72e2228c690c1e 0x94c3698c010741 0x2e7442089bd04aa 0x1ca429084590aba)) (q (w 0x1c6439687270e56 0x2fb439087130e36 0x231e12883588743 0x24b419f8b05066e) (w 0x594280844b034e 0x8b42228c611732 0x1bf40c584c31712 0x2e240e583a10316)))))) (q (q (q (q (q (w 0x17ac22280111166 0x14f2008c0cd17da 0x1aa40e5c4f104ae 0x1cac37687251082) (w 0x21741d0c0cd17da 0x8744b245eb8022 0x9b65fc835904da 0xb2c0d381eb15d1)) (q (w 0x61c1368199162a 0x17cc26083a10752 0x442f58bed0b26 0x112c51143a9845a) (w 0x14465f68ae30a22 0xb2c38581eb1249 0x9b40b281990896 0x11145cc8511030e))) (q (q (w 0x164c2d485f30752 0x8b42f584c110ce 0x9b600883a117da 0xe864e682831649) (w 0x17441b2852d133d 0x15942b382e70c1a 0x28a43618839122e 0xd9642086a909e2)) (q (w 0x31841d081c90c5e 0x1c6c38987210566 0x30ea1d4c72b0e4a 0x3104387861710e6) (w 0x14dc28f82fa8a23 0x31841d484c109e2 0x219c35485a90a22 0x1cb439587251082)))) (q (q (q (w 0x3345f6822d0e32 0x196a17dc26d0022 0x59c61643a989e2 0x217417d45658e92) (w 0x6641358bf68bd7 0x71458a460d8336 0x1304630899c8c5f 0x1836306862e8cb7)) (q (w 0xbec0c585eb0cb6 0x9b61368011045a 0x3341368bed0c1d 0x1484135863685f7) (w 0xbec63081890742 0x1cb438c8bed045a 0x44066826d0e4e 0x144407b85c085f7))) (q (q (w 0x23dc39443a18e1e 0x1c940fa83a105f6 0x33438c872d0e4e 0x1c1217dc01104da) (w 0x1edc403880110c6 0x1446290820a8743 0xbea2e0c70d0e0e 0x185c3a145eb90ba)) (q (w 0x2002307c7b7100e 0x59230bc80712ae 0x18de222844b1732 0x18ba32dc52116e1) (w 0x72c61e462f845a 0x157458e43a18742 0x1bf640388031002 0x136c1b285431021))))) (q (q (q (q (w 0x1a2c27888391036 0x21043618bb30dca 0x29c0b28aa70866 0x197c15982d10ada) (w 0x274073436590ce 0x18dc37e8365059a 0x7641ac831d18f6 0x72458a81a703ba)) (q (w 0x61c42086d30c5e 0x9b40668bed045a 0x7662f582fb0022 0x26cc35486990741) (w 0x9b45f680cf1082 0x33e0ec85eb0022 0x764067818b0c19 0x46008822d05f6))) (q (q (w 0x2fb45128b211861 0xb4c0df81a4819f 0x3062061c0c305d6 0x318406187570896) (w 0x1d745f68765019e 0x1d6c06687110eaa 0x7d42a084d70ece 0x443a981e90ec2)) (q (w 0x125c19189028187 0x7a43b080c30e5e 0x443a9876717da 0x8b411283d88187) (w 0x1d4c5eb8895114e 0x226c0c3835904a2 0x4406687111712 0x31841408b34819f)))) (q (q (q (w 0x440668711019e 0xc8c54d40cf9712 0x1d8c067872f092e 0x1d4c3b38bed0186) (w 0x217438840c38022 0x2722067c011019a 0x1c443b2891f0c6e 0x2fb40678763019a)) (q (w 0x4600880c30ebe 0x220c44082230371 0x24042f986a90da6 0x7d42908bef0d42) (w 0x315c25984bd0e4e 0x1c845f682b309ae 0x834395871b0e26 0x1cb417682e9164a))) (q (q (w 0x33400882ef0e32 0x8ec004801e8187 0x65c0d5825503ae 0x175431685670b5e) (w 0x11640e58a290afa 0x1aa436185f308a6 0x21042c986e5122e 0x2fb4061872509e2)) (q (w 0x1c6c389872105ae 0xba4592820d0e56 0x44177872d05da 0x9d44f64009819a) (w 0x15742d2858d1802 0x26cc35c88410da6 0x65c4f68c0c803f 0x2204290801e8187))))))))) (q (q (q (q (q (q (q (q (w 0x13c427d80c3063e 0x116436186d30afa 0x15744bd884108a6 0xb5c5f680090e52) (w 0x1cac38d87130e42 0xbb41748b25041a 0x4417787190e5a 0x3343954009819a)) (q (w 0x7e29089bc8023 0x22067cc4b0959 0x4600882ef11f6 0x320a0d5c2ef11f5) (w 0xa3459841b998d6 0x31440f581b483af 0x2fb40268a61124a 0xe341e98230836b))) (q (q (w 0x1bb464181d998c2 0x6d61988723036a 0x6d40cc81bf1551 0x16a442086710e46) (w 0x242c985f310ce 0x25f20dac0cd17da 0x2fb4116898113c6 0x161438741bf8012)) (q (w 0x1cb45f681b503d3 0x6e437641b5819a 0x8b442086a90396 0x1c94391800917da) (w 0x6d40f481b9819a 0x334396801117da 0x1c7c089870e836b 0x6fc18b8487092e)))) (q (q (q (w 0x2c94197872d051a 0x3340da82e905da 0x80c51f41bf8012 0x7a645183168397) (w 0x7c28084870592 0xbdc0e587270986 0x125c19285a48397 0x13ec06181cb0e1e)) (q (w 0x116436186d30afa 0x15744bd884108a6 0x445f681bf0e52 0x1cb438d87130e42) (w 0x2c94197820d05ae 0x240da82e905da 0x157442a40c3819a 0x13c40dfc6030e52))) (q (q (w 0x2c9419780c30e4a 0x6d416b82e905da 0x1cb4008800917da 0xcc40eb40c3819a) (w 0x7641ac41b59882 0x72c59241d78662 0x15740eb82e905da 0x1cb439181b50e52)) (q (w 0xcc40b1816d0dda 0x6fc59241b59882 0x6e416b82e905da 0xcc40da872509e2) (w 0x2fb439680c31882 0x6ac0088009019a 0x2acc2ec40118012 0x8e2061c8410ce2))))) (q (q (q (q (w 0x1d040d241b590d2 0xefc4f08a1a8373 0xcc40c38358837f 0x7661978c5e8397) (w 0x2406681ab0e21 0x125c46b40098022 0x2f1442684ad1892 0x5ba008c8410ce2)) (q (w 0x2e4c3eb40cd8a42 0x1c6422687ae82df 0x1c3c226873a8357 0x1ef412b80cc8447) (w 0x1efc38c86f90f72 0x1ef45ae8ae6819b 0x89600e87b30eda 0x2132118c9530011))) (q (q (w 0x5f45e3426d82ea 0x44169c00904eb 0x89413a873685f7 0x743df86f90f76) (w 0x896004823105f6 0x2e34118cb530dbd 0xbee0c18bc684eb 0x89400481831439)) (q (w 0x8940c08a1c844b 0x12f462b42258012 0xe3600e884c86cb 0x138c2ab40cd819a) (w 0x8921d0c44308ce 0xd9406643d986aa 0xb4c5e282ed171a 0x57a066c22505de)))) (q (q (q (w 0x334169c0cb00c2 0x3361ec8009045a 0x3340e2c1c51689 0xbb4004822d07b2) (w 0x45c54740cd844a 0x5c444843658306 0x7438c87bd0e6e 0x2542aa855b04ea)) (q (w 0x60c16b828f151e 0x33417d836516a6 0x8941778b8d0012 0x1fc1d1802884eb) (w 0xe845a2402980f6 0x32c147840b14e2 0x60c11282ef04ea 0x60c0e28009019a))) (q (q (w 0xbb4004822d019a 0x157436a40cd844a 0x1efc3dd87bd0e6e 0x440e2c01d0e32) (w 0x240be82d702c6 0x4611282ef019a 0x2f1c5e281c51099 0x2411682d3171a)) (q (w 0x33411282ef05ae 0x2d5c0e240118022 0x45c11841c5803a 0xbec0e28183151e) (w 0x2e3416b80090022 0x336066822505de 0x10f41b984451569 0x11c5a980950886)))))) (q (q (q (q (q (w 0x32c0ad815f11a2 0x440c182fb019a 0x8a45f240118012 0x8960c68be6819b) (w 0x2bc2114c333182d 0x7418342318566 0xb4e00e830884eb 0x174a17dc01d0609)) (q (w 0x7443c4305803a 0xc263f7833c860f 0x532199c08f07a5 0x67c1ef414d868a) (w 0xe860c7894c86cb 0x2da21d1c1710da9 0xa345ee43d98326 0x138e0c8879a87bf))) (q (q (w 0xc322a1c3431631 0x64406a430d803a 0x51e00e814681ab 0x2cfa2abc3430bd9) (w 0x74510456d803a 0x174e1a3876e8b5f 0x15422ecc7df18b5 0x60444645eb897a)) (q (w 0x18360be89a08bdb 0x2a921b2c17d06c9 0xd0c38e462f803a 0x1a861a286e68c6f) (w 0xf6236ac01d1151 0xd1c57e43d9899a 0x1bb61a3883e8dcf 0x2b8238ec347164d)))) (q (q (q (w 0x59c44f476f82ce 0xd4414583168f37 0x2400881150022 0x20fe08a8a8e9007) (w 0x2640180110012 0x2a1a008c119151d 0x5d438c480389e2 0x1ae428248558df2)) (q (w 0x44c421450591b6 0x21a6228872c90c7 0x2962439c0ad132d 0xcfa43cc91712f6) (w 0xcb419f48838672 0xcb458d489b865e 0xcc41a4489f865e 0x228e19b83588693))) (q (q (w 0x10d4544837f0fc5 0x22ce11382ca9153 0x23de3eb84510e4d 0x249645686b50f0d) (w 0x20ae105882b1071 0x1fba363c6c71071 0x23943ff87f71192 0x20aa3ffc26f04fe)) (q (w 0x1fca415c5210aba 0x14023ffc27f0ffe 0x200c3db48c98382 0x1eba496c01d1007) (w 0x7449689438896 0x21340c38aac925b 0x165a061c1630186 0xbe22cbc521096a))))) (q (q (q (q (w 0x1c9243cc91710f2 0x20aa48bc7d508a2 0x1efc3dd87b708a2 0x20ae3dc87190f5e) (w 0x1d9c39680f712e9 0x82c4e485210252 0xc8c37e494d803a 0x196c4064975900e)) (q (w 0x25d410589c9129a 0x1f7232dc01d18ee 0x245c105852110d2 0x1b4c2d4865b11ee) (w 0x210443386a90d86 0x241232dc82b003a 0x1b0a415c01d01ee 0x11442ae88390bae))) (q (q (w 0x1efc3dd87b71796 0x175e3de87190f5e 0x1db437c8ae70e6d 0x743df87bb0f66) (w 0x22fc2258a9890d3 0xcbc0dc88bb11d6 0x245e18e8331065a 0x1cdc225855d1531)) (q (w 0x245c3d787bf0f76 0xb2a48bc31d003a 0x1cb24a6c32f040a 0x31dc4da876710e6) (w 0x210443386c30b52 0x20a441c8bd092eb 0x1484228858d0db2 0x22ec47588bf164a)))) (q (q (q (w 0xc74196832f1686 0x1ac42ae86c68db3 0x1efc3dd87b70a42 0x2762358c7b90f5e) (w 0x173430582e710e6 0x4a45b9829d04b2 0x27245d98c7703a2 0x16a442086c310f2)) (q (w 0x1a2c278881b10ce 0x199a12cc01d0dca 0x1ca44cb84b5085e 0xb9e228870f0e22) (w 0xb9c0948b1d0fb9 0x2104369825911ee 0x219c2d486e50d16 0x210436986fd003a))) (q (q (w 0x1b6432d86b1003a 0x20ac3de4129863a 0x1cac3b280ad1136 0x4a609487db0e92) (w 0x1e04196832f13e9 0xb9e54e87da84b3 0x1d7a305c6d91135 0x1edc392874310e6)) (q (w 0x21cc3b2465b8faa 0x1f6c39587bd0e92 0x1efc4da87368d63 0x1b6622587dc8d8f) (w 0xb3a37ec3391751 0x1aa413788210c86 0x12fc25885128c87 0x14445a147af851a))))))) (q (q (q (q (q (q (w 0x97c13182510612 0x15f42788bd08a23 0x1aac28847d591d6 0x98c1168ba90b8e) (w 0x190c105451184be 0x12d42788521122a 0x1eec3dc87b70aba 0x1d9a105c01d0f7e)) (q (w 0x1cb405380cb02d2 0xbac38682d10fd6 0x1444133828315f2 0x1c32065c7bf097e) (w 0x31d20b4c767009e 0xcfc3598af91126 0x97c131895714ca 0x171e409852104a2))) (q (q (w 0x15f429e88170a6d 0x190e27888191036 0x1574278845d1065 0x1ace3dd87b70e32) (w 0x1e523eec40708e9 0x6ec16748198012 0x20ae1768a129043 0x1d943af822b1391)) (q (w 0x7449687bc90e7 0x245625a8c0291ef 0xbea401c8030f79 0xcfa496c31d03d6) (w 0x196a4c0c8bb0896 0x1ef24cbc6b11912 0x12243f449439286 0x268647d8714933b)))) (q (q (q (w 0xd540b1883308ba 0x284e1458a50939b 0x1e44278855d1399 0x206400487930f1a) (w 0x1f142b18732939b 0x1da43c4816302fa 0x1c541b98a409443 0x1ccc277818709ca)) (q (w 0x1940b18ae71066 0x288e2ae87690f12 0x7a22b1c4970ac5 0x243c2a486b504de) (w 0x2b433884b3115a 0x1bd438a84af1446 0x158c3998189030e 0x1e442ae8a210e9e))) (q (q (w 0x1e4c03287890ed2 0x20640b2800911fe 0x27341a8816305ee 0x27341aa8a12939b) (w 0xa341e98860939b 0x27361a88355139a 0x288645680111491 0x158a511c16d095d)) (q (w 0x31ac0e5456382ce 0x20cc0b5871505de 0x288c37a85630e66 0x1b344498a210e9e) (w 0x1e3427888390d86 0x1e2447f8165139a 0x157403287690f16 0x206400487930f22))))) (q (q (q (q (w 0x243c2828a2e9443 0x1a14338867307ee 0x4418284a90f0e 0x206415981410f8a) (w 0x135c032879102ca 0x299416b88c68023 0x7a2182c16d106e 0x2b416488ad0d6a)) (q (w 0x15fc38a85010d86 0x75c16b82ef05da 0x1e3c29083050dea 0x15743c582f70986) (w 0x1e442b187330662 0x1e4c03287890ed2 0x10cc1f98ace83d3 0x22b44d080ad05c6))) (q (q (w 0x20dc419867105ae 0x1da40b68a23060a 0x2492164c55d0f06 0x289c36180ad0226) (w 0xbbc5df857f0e2a 0xb2437a81d705ae 0x158c399833103d2 0x157451080110e9e)) (q (w 0x1e243c587690f22 0x2447f879300ca 0x464e6881902ca 0x2c7a056c3b31439) (w 0x111422e871505de 0x121c515878683af 0x5ac121890f0902 0xbbc2bf87150d86)))) (q (q (q (w 0x1ccc1988a1305ae 0x15743b487890ac6 0x2b43a788190f22 0x243c981d700ca) (w 0x2702008c9cd0022 0x1a2424b816717f6 0x238c26d873306f6 0x69c0e4831d0662)) (q (w 0x12cc1ac80a7146a 0x21844a98a3114ae 0xf7c4bb84f110a6 0x1da43c987af0f1a) (w 0x307c0cb41d78f06 0x15fc2c0856709f2 0x224c36987151546 0x240416b82ef1052))) (q (q (w 0x142c1ac869b0d3e 0x12cc10681eb043a 0x144c4fa852110ca 0x1814258878f04b2) (w 0x1da43c181d718ce 0x2447f87930f12 0xa344e6881902ca 0xf7c52841d78022)) (q (w 0x75c008828d0f5e 0x12c44b5851283d3 0xa340eb81e918ce 0x9ac1ac40118022) (w 0x44004878083af 0x247c22588728023 0x23e20f4c7650ec6 0x8361a883550666)))))) (q (q (q (q (q (w 0x1ffc3fd421d907e 0xa2c410424384fe 0x4a615983330252 0x2534102896506b1) (w 0x23ec571812884b3 0x13041068259043a 0x6ec30541298022 0x99c1ac88fb162a)) (q (w 0x130410682590252 0xc52094c8f90022 0x98c12182cf047e 0xcc41ac825104be) (w 0x83426082590252 0x165c3ea41298022 0xcfc5a18bd1117e 0x2fc40f581ff1636))) (q (q (w 0xd4c176834b02f6 0x4a4106c2d705d2 0xcbc5a541298022 0x28c40dd83d3065a) (w 0x223a10ec28d10c2 0xa3410e834b0c06 0x8745098128843b 0x87410641298022)) (q (w 0x2fc2094c0110252 0xd4c1a588a503fe 0x44094853f1626 0x7410587bc8253) (w 0x204c4ab880a8417 0x2e7c4ec8872841b 0x8345458616843b 0x82e105867b11fa)))) (q (q (q (w 0x82c4b2823f18d9 0x82a121c4c104a2 0x90c167823f0596 0x97c12881290982) (w 0x144419f420b8022 0x1eda121c26304be 0x23f4433801d1516 0x112c219865d0cbe)) (q (w 0x1ef4355820c84b3 0x156405383ef04b2 0x594121828315da 0x82c00882510252) (w 0x2154401420d897e 0x2a2c400425996ba 0x16a447e80cb12ae 0x32e12888670cf6))) (q (q (w 0x1c2c3958c530b8d 0x96400e80cb1016 0x83450e824305d6 0xd5c1288129097e) (w 0x32e105801104ce 0xcfc27885fb17ad 0x9441418ba90612 0x8aa106c26304be)) (q (w 0x1be412c816d017e 0x4e205fc01d11ee 0x12040628ae3011a 0x1554157884d0952) (w 0x197c449843307de 0x2fc121c0a710ce 0xb44133835704a2 0xb3c11f82cb1266))))) (q (q (q (q (w 0x32c094820b041a 0x112c008826304be 0x13d44f640bf82ca 0x111c224853b0a7a) (w 0x745eb824311fa 0x1f2c40988050f7a 0x24cc14980bf0ef6 0xb44167823f0596)) (q (w 0x9440948165041a 0x98c133825f06ae 0x2fe065820b0022 0x82c05f820d14a1) (w 0x21a205fc1290022 0x1efc4a186b3030e 0x32e0b1801d0f7a 0x82e5c681871895))) (q (q (w 0x224c06184af095a 0x32e065816310ce 0x1574419844517e9 0x1efc3db87bb09e2) (w 0x1114426420d8f7a 0x83400e8bf5047f 0x2fc1ac81630196 0x158c39b420d8252)) (q (w 0x1efc3d9876d0f76 0x25d43634243803a 0x9660b28b8d0486 0x90e00e8b5d0485) (w 0x13741b9823f0881 0xb3412186e50d16 0x13c412c8b15034e 0x62c10e85650c1e)))) (q (q (q (w 0x9bc10681890306 0x4a405f835902c6 0x82e1058678841b 0x2fc1ac8a510195) (w 0x12ba065c20d0252 0x219c2d4889318e6 0x7412187bc84b3 0x60c0c5821d04b2)) (q (w 0xb4405380cb0312 0xd640b18129041a 0x82c42640cb817e 0x32a105c7bd003a) (w 0x23f41d8420d851e 0x13c433b88e31066 0x1edc37c84af04b6 0x23dc3df87ad0eda))) (q (q (w 0x4a4061844b003a 0x29c05f835902c6 0x83416781a705a2 0x58c094820b02ca) (w 0x83452880bf06b2 0x196c41c86b08187 0x19f433a885f1052 0x2342ad8ba10956)) (q (w 0x62c5c68be30122 0x6240c1828f05a2 0xd640b180cb0186 0xa3c5288129017e) (w 0xcdc0d240bf8196 0x245c3da80c38672 0x32e225884d003a 0x82e19c83370e05)))))))) (q (q (q (q (q (q (w 0x1ef2106c3390349 0x16ec1684243871a 0x1cac12184450176 0x740f4842d12e2) (w 0x20ac06587bd143a 0x4405f83510252 0xce439b40cb82ca 0x156c1568a991752)) (q (w 0xc7400e87bf17c6 0x2132121cb150376 0x90c0b282598896 0x2fc06581650896) (w 0x1caa121c0110252 0x74216897110ba 0x287412187bd0eca 0xd4409481650196))) (q (q (w 0x3245dd40cb817e 0x23ac4e48bd08487 0x32e12180ca84ff 0x1c6439b82810df9) (w 0x253c140827e8507 0x297c4e4874284ff 0xa0c00e827f0672 0x28740f4816b02ce)) (q (w 0x20ac06580bf06a2 0x59422580110252 0x1d24140888284ff 0x7a40b581670e56) (w 0xd44415827f143a 0x5940658011017e 0xab41068c4283d3 0x6ec5f1885d09aa)))) (q (q (q (w 0xd440f48a1d162a 0x90c0658011017e 0x2fc5898010817f 0x7145e385d6817f) (w 0xd5416b8129003a 0xb5c43c80bf05de 0x32e05f82ef171a 0x6ee00e8b8b0f6d)) (q (w 0x2545478c551099 0xb5c614855b0aaa 0xbbc5c6816506aa 0x69c0dd828f017e) (w 0x2cdc25f82010492 0x2e341a9828f111e 0x2fc16b82ef02ca 0x265a0f4c0110252))) (q (q (w 0x2540458beb1886 0x16a42aa8405081a 0x2e3461488670ab6 0x69c0dd81e900ba) (w 0x12fc10082490496 0x32c1478b37111e 0x4a40088165171a 0xbbc1aa835305ae)) (q (w 0x2c3a065c0bf0696 0x3124361872909e2 0x21e4420845d104a 0x15740b588328377) (w 0x1c645ae875309e2 0x2b43df87b70f76 0xb5c09481bb003a 0x32c05f82ef06aa))))) (q (q (q (q (w 0x15542108466815b 0x102c538828f0192 0xbbc06580ad0377 0x69c17340ad817e) (w 0x12d429981eb0492 0x203c00e88051016 0x8044bf851c8197 0x192c26081650196)) (q (w 0x201400e881310ce 0x31d406488ca8197 0x1c2c43a8175088a 0x19c405f82ef0e56) (w 0x4a43de801d1082 0x92c110802883d3 0x5ac34387e88053 0x17457a821d0812))) (q (q (w 0x32c0f480c90052 0xcfc1aa83530022 0xbbc39582ed05d2 0x4a43de801d017e) (w 0x2c8a064c0ad1026 0x21d43858029008e 0x210443386710c96 0x20143958165171a)) (q (w 0xcfc00e80c90376 0x4a400880ad0f7a 0xbbc1aa835305d2 0x2242014c0bf05da) (w 0x4d42ad8c431742 0x2440468085162e 0x6ec5a282d5171a 0xbbc1aa82d7051e)))) (q (q (q (w 0x80426182210696 0xd4c0e08249114a 0xbb400880291192 0x14cc40540ad817e) (w 0x80405688130f7a 0x92425988a503d6 0x4401481c11192 0x2fc17683530252)) (q (w 0x2b604a8af48053 0x27b205fc17f1185 0x266a064c7770f8e 0x222c55540cb80ba) (w 0x12244184129890e 0x2740c280e682ff 0x112c21e81648377 0x61409a41c1888a))) (q (q (w 0x3ac49380e683d3 0x8764b2824a841b 0x1562110c3f71279 0x257a121c093012a) (w 0x2b343b0427f883e 0xa0e25a8ab88503 0x24fa146c6c1093d 0xfbc2d6428f8812)) (q (w 0xb2607986bc855b 0x18ba118c231110d 0x198c4f042cd8bfe 0x322167c6c113a6) (w 0x406940c98a42 0x34e08c84228003 0x261a168c0c10195 0x29d216ac36d0806)))))) (q (q (q (q (w 0x2b343f542e7818e 0x40c23742e9901a 0xbb6537876685d7 0x2542177c6511599) (w 0x1b4c2868acd0602 0x219c420869d0cd2 0xed4290801d17ae 0xd4e1708696860b)) (q (w 0xd5600e849511c1 0xdee1b38369093d 0xa321d8c1b10b6d 0xa3650784bd07ba) (w 0xd521e9c08f1735 0x28ea1aac32301fa 0x2f3439385ed0182 0x224c32583051016))) (q (q (w 0xfea1efc01d10ce 0x195c1758453075a 0x202c3b086df0fa2 0x224c1ef83050fe2) (w 0x10ac4d9886711b6 0xc16240801d0a82 0x1b7c00f85750dd5 0xc143f487e507bf)) (q (w 0x257a182c01d0902 0xa341f9c37b0816 0xdcc2a24305860a 0x23f45b5850913de) (w 0x1b4c36d88d31202 0x100e1da89510a42 0x1bb2202c8a10cdd 0xbb2216c16b0156)))) (q (q (q (w 0xa3440683b505ce 0xc143f5801d0902 0x17443542e787e6 0x111400e86de85db) (w 0x263a173c48105ce 0x2d644be4305876a 0x6742688a3887e7 0x2f40744495899e)) (q (w 0x3e40a644b1813a 0x1cac3a487650f52 0x1c140d886f6829b 0xa1c0ff81a489bb) (w 0x1446055871c8a0b 0x141618c8505062d 0x82229fc3ef125d 0x2b544f74545807a))) (q (w 0x240444986a90da6 0x2a322b1c5210d3e 0x102c4e94565821e 0x158c4c784b30d82) (w 0x1ee43df87bd076a 0x5818902 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,1805979736741068806),(4,1499183),(8,1499310),(12,10035244966473973768199),(14,516155),(15,563013732277125182),(20,183),(21,12215115830),(34,53199082463666751791022216),(50,11677450286),(51,3167086949730206889318536343312767618132377617),(67,102816552321087),(79,720663361889706126),(84,123615100178952994213257226),(86,126458266869910),(91,14462634693044667080710),(95,102815008759953),(97,125357010518173),(100,70726772624412777812230184),(101,788217356233130129),(102,1941645),(103,193524516454432),(104,693273019548548698589418889223),(105,986391685037818015),(106,2028404386284037923462673126735878),(122,123615100178952994481725446),(130,163425615864568328805763072006),(131,222849156487367541195838406662),(147,123615100291544634567647238),(148,4612208486017848016928),(158,100066162352191),(163,32989308600346),(166,86444911428943329501315163),(178,1753174),(180,86871083286543),(183,1053959970750283865),(188,10671595673),(189,129205234262191),(191,34759975017706602023329814),(202,2476797177598539945268245632101397246910517682602154147864),(203,14905419600110310195234),(213,963872585039945786),(214,13208413748962376736809),(218,153519073715405641344901922830),(219,10847144907794660253702),(220,810742502202245148),(221,6789108968389319205000),(223,129207784661197),(224,115458788237401),(226,8929061886978221924408),(229,842274297200484505),(235,846777896358117521),(236,842274296999182481),(240,1053944579802652841),(244,56825306493165181198278796),(252,19949416053143706691256326),(253,10994736874783114616842),(254,10994736881380184383498),(261,851272699087028240),(262,55616786528941771532173456),(268,117570471193471488694116358),(270,1058470168991449230),(272,111829881547431942942285874),(273,963856092365529116),(274,1819518574713471015),(276,12550840477),(277,10603716638),(280,7896026205551489114135),(281,34088149114895),(287,14563131424),(288,1058470171877269679),(289,16309305499),(300,66526292459552),(310,48382672576529),(314,1414163272303001626),(316,58654720914826119164822621346009989149),(317,1378164161762459699),(318,34456821090472030252384262),(319,8486497687635838517448),(320,104580717184511244448808986),(321,13355960682153648021546),(326,1094503917571252442),(327,120960977658043),(332,63475320946320323218677814),(337,102816485294234),(339,102816753819802),(342,13651540942794041221170),(351,874016801191291753827765051447),(356,11585253399457786454071),(357,129207784276138),(358,13909362977973501091862),(359,8966176091094768132296),(360,968370137823649937),(361,1414163272302936090),(362,1094503367077224661),(370,164713282643592123120496281013406914592793),(371,1094496220117393467),(372,12766200861174904094746),(373,12765561280206010277919),(374,96218006151313),(375,481935743770935322),(380,133056342933609),(381,1414163272303001642),(382,183632065323039),(386,1630371791766306907),(387,11142315338119512449038),(388,1035926882221416550),(389,819754100107386934),(390,32438948806682),(393,120406858768467),(409,12617998487),(410,6973711525362110013470),(414,125356406612143),(415,98967590600824),(416,127008761364646),(420,120409073991837),(422,103916399673407),(425,4685796227187585439156907070922774),(426,8965680620359905665053),(433,1522279351986053193),(434,99516473909392),(445,14832845001),(446,125357010673832),(450,252565762575990229080561762310),(451,4243233078742872473638),(454,5906063392),(458,851280396406726710),(459,118211527385238),(461,4464634531228745654297),(464,247606446115881703097323814922),(465,4612231017757732479001),(466,1094503917571219657),(468,66527366201392),(472,3800308532600788828174),(473,118209916428351),(476,309521583258780080631049486370),(478,12175328519691929477130),(486,15680218901995577753612),(487,1026940026280878283),(489,8486475169637500256435),(490,111611974123661),(492,37783396502000237560561704),(495,563016481056194622),(504,2028466291749516060052333485178886),(505,8043465013864300003360),(506,3357703783264471457818),(508,1522266157846528083),(509,34458075595187426402336840),(510,1522279352254496851),(512,14430150809),(513,8522958770837281005628),(514,126039482375444899532595231),(523,126034796753829742013726740),(526,133605831123122),(529,846779545021571226),(532,100067236364351),(534,414361405442220057),(540,409868250168664090),(551,511805451490984385436834557390216818393122),(563,968390482211307670),(569,12765628834200420605963),(574,990912328102273181),(584,15052993575241854238749),(586,127008962429102),(592,14832844956),(593,59380607975456),(600,7969961801733878521992),(603,194620672491619),(604,194621209362531),(605,194621209395299),(607,15705358563),(608,16242229475),(609,16242262243),(622,8486322008206566809616),(623,1612345298024849446),(625,247607957310063223079140941863),(628,6936818041063988248606),(635,10551929453568162258958),(639,13282196222757367775272),(640,127008760987814),(642,73450656103665879947215002),(648,247723820176367641),(649,133605830852786),(651,20106601885204116591857456178595725346),(663,61147003124510512802469198710606200898),(664,12416393279),(665,563008783870550058),(668,13577366652532061347888),(671,972895727079022663),(673,463901001410535438),(674,8633859946850014077069),(675,12550750369),(683,16624574905800796888285198),(687,549957784193497929607120731413282958934050),(689,1634875392333275228),(690,133603280773277),(693,13724918087124272185396),(694,8633792384609131421728),(695,16443654356),(696,16443654324),(697,16443408564),(704,73450877613228946065416250),(706,68723637747741),(713,3539006),(714,1751936541212622854),(716,1769950939722104838),(717,1787965338231586822),(718,14315123789751604543522),(719,1823994135250550790),(720,1842008533760032774),(721,15089887040847405711394),(722,4612231017210392854588),(723,2941239),(724,3514655),(725,3547451),(726,13651153631026661179442),(727,777500098112323837167787278395),(729,3514641),(730,3547409),(732,3547417),(734,3547421),(735,3383583),(736,111229809129357253850562576),(737,16926990841650492131713038),(740,2351166),(742,14499591230488700059682),(743,14647165183078376472610),(744,14794739135668052885538),(745,6288294709540321106910483858055195),(746,14499591248083033849922),(748,874058815791048187406661124159),(751,3350823),(752,3187043),(753,3186987),(756,7708172341677700124820318760296474),(757,1099011915513651410),(758,118208171548814),(759,517946946456313882),(761,3547439),(768,2332704912893443004169322554933270),(772,3547447),(774,120407194837134),(776,3350841),(777,3121467),(778,2515266406971510306941989988876316),(780,1693419988129865753),(781,247606446115881701997610811420),(784,3187015),(785,3219811),(786,16443482301),(787,8412701705241055862938),(788,133605428519099),(789,3318099),(790,14942313105852063088706),(791,11437499272096421175318),(792,1657393390201667677),(793,15052993570294320398402),(794,1504261106326790231),(795,11437526291494759424041),(797,102266796490815),(798,37782178881761390253957134),(800,8412710711340798935190),(801,7627097243045415205806415356035119),(802,1558304301049856026),(803,10551929453568162258970),(804,2744382),(805,3514703),(806,118207567044679),(810,481935743771099198),(815,3514711),(816,12550660253),(819,1612355193965133894),(820,3514715),(821,1630361895557636173),(828,6174523424),(829,3473470),(831,128657021952174),(832,68726657892400),(835,68725584150560),(837,3449191),(838,12323893270797368246344),(839,414381199000584218),(841,36271648796553706417479720),(842,4612208486567603830816),(844,3416427),(846,3481963),(848,11437373169657520209951),(849,91277699689437103546294314),(850,788217906391629969),(851,14630715485),(853,3022907),(854,28790456408),(855,1540287703315832914),(859,117570471175457090184601610),(860,3416435),(861,1099011914909573335),(866,32989308665882),(868,12359597770156563185678),(869,6126025544605040431963892701560870),(871,22367710486281730232893454),(872,222108463186019),(874,11585037196439035723823),(875,247614305093047990156351782922),(876,117656066662489),(878,1585353940453818398),(879,6174736446),(880,22415990798),(881,563013732276879420),(882,3440702),(883,10551929449170115747865),(884,50031738748957),(885,68726658236478),(910,25840670990358),(951,409861653031788558),(960,12483674158),(962,20771215838525594552040946039781605407),(973,50031940067357),(1000,193522167414857),(1001,481918149437308975),(1006,1094495670428688586),(1034,1094495120471548102),(1035,2535600817311067803251364384333858),(1037,196819561537571),(1038,125359158403281),(1039,91276186993368266130579473),(1041,13245041493941697167374),(1043,1035911485299957849),(1044,3449209),(1046,262474119626695491017844785186),(1047,1026940026482163865),(1050,544992183519019033),(1051,544999332492279840),(1053,8486484160886587252763),(1054,19260964896),(1056,3383358),(1057,102816283861146),(1058,396364600662482975),(1059,544999332492329016),(1060,102816283877533),(1061,109412682432649),(1062,5906087968),(1063,12215107647),(1064,3481959),(1066,837753103238774817),(1067,414379550068752406),(1068,563008783400697870),(1069,3394597274164025098262),(1071,3547423),(1073,120409074057373),(1075,3506238),(1077,10738720910),(1078,14942159963120948469775),(1079,133603280773279),(1080,1058470170803527855),(1083,10551947470165694996494),(1084,8929260026116077764664),(1085,1058472916629209118),(1086,133605831155925),(1087,16443408569),(1088,14020088512500382261301),(1090,118210050654367),(1092,103914385932346),(1094,968361891486441614),(1097,3514721),(1098,3481935),(1099,3449143),(1100,19260997664),(1101,103916399558776),(1102,3383643),(1103,1089975026223218802),(1104,3416379),(1105,828761849050955933),(1107,3481903),(1108,103371644061172647422779414),(1109,3449175),(1110,3383639),(1111,1526756559844098054),(1112,279253966913945622),(1113,1067482319471222954),(1114,117659958714422),(1115,2892119),(1116,3416445),(1117,963869287847886934),(1118,14315123807345938333762),(1119,98967590600828),(1120,120407261962393),(1121,102815075917977),(1122,16309330098),(1125,120411020517526),(1126,1062978718233223343),(1127,1094504467595583658),(1128,120410952958111),(1129,3383631),(1130,396357452293210143),(1131,85772108242972),(1132,4612231004014239809561),(1133,3416411),(1134,2842967),(1135,1094503917571162290),(1138,16242221173),(1139,8929260079443331440723),(1140,1612355193964904486),(1142,8633787858466026315806),(1143,1094503917571195046),(1144,15369650290),(1145,2809918),(1146,279240771163570190),(1150,3481969),(1152,3383659),(1153,563008783467921468),(1154,279240771163602966),(1155,101717040799896),(1156,128657559052442),(1157,3449203),(1158,486447589735399466),(1160,8486484158686758821927),(1161,481935189854003214),(1162,13208413755560050876503),(1164,247613398103517356855681695750),(1165,3652689537967054733318),(1166,4464634533975712595993),(1167,86869271273502),(1168,1657411531472437278),(1169,91277847263391892178780174),(1172,1053944579131490446),(1173,121510196510876),(1174,1414234198319259698),(1175,972895731106103367),(1176,5829855740959857762334),(1177,124806650757288),(1178,1711436585663037469),(1179,96216797241383),(1180,116009215451290),(1181,8412683686993852940441),(1183,120960977617083),(1184,96218677321870),(1185,117660227149882),(1186,481939041164967978),(1187,4243233078743140909098),(1188,93698170950976262201860146),(1189,1094504467595583690),(1192,1711436585058926652),(1194,1094495120404332698),(1195,202318528995376),(1196,1026942225639637192),(1197,118211594494102),(1198,120410617782426),(1199,1035946675981140168),(1200,13872496542762007986201),(1201,1914089222441615402),(1203,101166882226237),(1204,30226503176130749723328518),(1206,102815948423322),(1207,1094495120471548054),(1209,1094498968963555482),(1212,133056142303399),(1213,4612231017210124419128),(1214,50583440965664),(1216,963869287847886937),(1217,14020088512500852416604),(1218,1914089222441812010),(1220,986391685037965471),(1221,819750799357239312),(1222,50583441063950),(1223,1630371791766306890),(1224,396364600662294550),(1225,183625354190855),(1226,3246906197744044687374),(1228,1058449279075868826),(1230,119854821253149),(1231,202317388111945),(1233,48383478251552),(1234,133604757151925),(1235,819742004069523484),(1236,1585333595462172697),(1237,50582501195790),(1238,414371849796050961),(1239,396364600662540310),(1240,3357586677029776121878),(1241,3407934),(1242,562998336093945885),(1243,27808651554922487624187926),(1244,562999987106463776),(1245,127005338452137),(1246,563013732344234046),(1247,1094503917571219669),(1248,4612172455569682333725),(1249,819723859510845494),(1250,12987232994301338918942),(1251,59380607828038),(1252,544999333499174974),(1253,1044962122311319752),(1255,15975159621249294188566),(1256,48383209504782),(1257,133605831114962),(1258,8966176092744169717970),(1259,846817485871673480282282582086),(1261,8080642281020750913695),(1262,8966180598543021719756),(1263,118761685926067),(1264,129207784677578),(1265,10201276503),(1266,1540278906819895321),(1267,1094495670428696791),(1268,127008761258150),(1269,16443318452),(1270,309517956149306867213540851746),(1271,202318528995432),(1272,118761684885527),(1273,104576695600647841765384221),(1275,127558852821031),(1276,3383355),(1277,972895731106177177),(1278,183624683593798),(1279,15090940893057291403287),(1280,4612231017211466842174),(1281,1693555778151940137),(1282,16443408573),(1283,1666456664482406450),(1284,1693419988130259000),(1285,990912325283471514),(1286,14021182889409393819693),(1288,113643639274789055085912152),(1290,63144374267366975972841018894749884426),(1291,6774587281134452704859812604198978),(1292,133605428519069),(1293,14765744330),(1295,563013731203137596),(1298,711647909250457630),(1299,129205167038618),(1300,202318528970829),(1302,120960977158219),(1305,1585355589789130782),(1307,1026942225773822109),(1310,534855083523247076908274466960),(1311,12617998506),(1313,120410617364555),(1314,1044962122311000233),(1315,284756435538809090376894529542),(1317,87971601760283),(1318,4243215057748501389374),(1319,563008784273473624),(1321,8412701700842472407194),(1322,16376553698),(1324,15436054633),(1325,896335087443214807461178212459),(1326,1058470170803519662),(1327,1089956879851757596),(1328,193522435842080),(1329,193520220741649),(1330,59379533873184),(1331,8412701696994047139994),(1332,13651153627726985224245),(1333,14020088512500852293692),(1334,1026942225639629000),(1337,133605361270971),(1339,14564376781),(1340,103916399476766),(1341,1040418382992457758),(1342,133603213525146),(1343,59380607942688),(1344,193522167373856),(1345,3039575),(1346,57180779053088),(1348,12618090910408166268950),(1349,202318260527152),(1350,133603280773274),(1352,37783396492986990186651673),(1353,6678442016945235722380),(1354,120410080772283),(1355,1058472918575866025),(1359,1053929182612791326),(1360,309521584144417456451582492706),(1367,47833655017494),(1368,819743103312715800),(1369,193524516184096),(1371,12214255646),(1372,1630361895557619754),(1373,9664847919),(1374,16617195862012035563948715911055269894),(1375,1094478076094881962),(1376,968389378672164878),(1377,1058448728716075162),(1378,96218408689806),(1379,68725584363582),(1380,100061799997494),(1381,14020088505352482938909),(1382,1558304301117038618),(1383,309521583849251543470790049826),(1384,65289410570967669760229521),(1385,990895282853224588),(1386,114860939934234144244834396),(1387,1040428282691272873),(1388,851283146125410358),(1389,6715425585332479049791),(1390,94909310897861870102708271),(1391,101716369547318),(1392,3357586662186302021646),(1393,86871888756769),(1397,819741997224288271),(1399,15975159617400802197518),(1401,14020088509751536091181),(1402,126458267320470),(1403,1094498968963571890),(1405,4464575987180556722193),(1407,1040455772025569454),(1408,37783396492987537794793497),(1409,1878064824006098994),(1410,279249568330498086),(1411,11437499272096421175334),(1412,13060772240176380764199),(1413,1058470171944501402),(1414,1058470169796755610),(1416,120410684514446),(1419,16376553623),(1421,1089970077414260850),(1424,86871082655759),(1425,183625354764302),(1426,810742502202212376),(1428,12617969311018801094687),(1429,986391134678106271),(1430,981886985562701887),(1431,100066296061983),(1433,56826413414915290053197854),(1434,810742502202261534),(1436,309521584107551004197323767858),(1437,102815008735374),(1438,102815008759950),(1440,4966563854),(1441,1053941280395296874),(1443,1094503917571063974),(1444,1094503917638443174),(1446,128657559011482),(1447,414378999171719190),(1448,58829979500558),(1449,14631010397),(1453,1089950282311655439),(1454,102264782659642),(1455,544992183518961681),(1456,8486484121854260568154),(1457,6863008549519725232191),(1458,247615514129579596624601300998),(1459,224308023312483),(1461,183625623232582),(1462,118208238706845),(1463,133606099574934),(1465,1089950282781990928),(1466,981868291314917409),(1467,119857371389982),(1468,100066228953135),(1469,102815075917966),(1470,34760011924705549868072985),(1471,128657558601887),(1472,8486321992267675230262),(1473,981871587366625310),(1474,990912328639144093),(1475,13355929156955920621615),(1478,14362542169),(1479,128651182694475),(1480,563016480787726398),(1482,1089954680358510679),(1483,1040455770481934478),(1487,86871619870750),(1488,115459191160925),(1489,65288783476248604570755208),(1490,10551816859179431485462),(1491,86871888592929),(1492,837768498281513018),(1493,34759975017706602023329818),(1494,183624280449031),(1495,102266795712559),(1496,13208386729564038815782),(1498,963870386016215063),(1499,8043744286519219970071),(1500,15772459226),(1502,8633913996085943459883),(1504,126452159406151),(1505,792729752826003600),(1506,85772108693537),(1508,247605237042488134778759692312),(1511,50032946954272),(1512,1035926881885814886),(1513,53198971783200660266270860),(1514,8966144560948835467414),(1515,3473467),(1516,103365905481785),(1519,6863008500583537827867),(1520,777516413555760094553181634604),(1524,16443654361),(1525,539805937133561809179447034001),(1526,10603716655),(1527,13356005718149585920047),(1529,1099011913835569335),(1534,123617129618052973334986786),(1535,55616823422429918951276689),(1536,14942425704639981224002),(1538,129207784399023),(1540,7017998479299053705291418459914246),(1541,15053106169082238533698),(1543,1094478076094881946),(1544,193522167259168),(1545,222109000056931),(1546,111829881506892948957519927),(1549,10847144907794660253719),(1550,128657491050589),(1552,7018560508610361091499881717309471),(1554,837755296490463263),(1555,108203104088588605979025455),(1556,544999332425220152),(1557,837756396002205711),(1559,837748699420696607),(1561,102266796621887),(1562,100067236380735),(1563,100067236323391),(1567,6641625096038660710431),(1569,86871888822305),(1570,981886981401468955),(1571,981883686357368922),(1572,10201563225),(1573,10469965917),(1574,193528677466144),(1575,117657945735257),(1578,86871620321313),(1580,83569125580824),(1584,101166680875153),(1585,8929075406574271570034),(1591,8523418197380820164758),(1592,981886981669904411),(1598,48382672625689),(1601,842274297200484497),(1602,1504321037227180046),(1603,1504321037226139662),(1604,544992185666748472),(1605,8117414155484147122321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570768 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16042cbc3310ac9 0x1ec22c0c4a105ce 0x128417385810b2e 0x16de0b689ac8b03) (w 0x1c620e5c2f30395 0xbb437c8afb02f2 0x17dc12e45bb82fa 0x14f40d685d50a5a)) (q (w 0x114c22c8a290a6e 0x1b7c0b686a90d16 0x4f434388410dca 0x1ecc3cb85bb0ea6) (w 0x13c411687bf0f5a 0xb3c3db84b30052 0x1284240837b051a 0xb9c3de87b50b02))) (q (q (w 0x9fe20d827e827b 0x190c22982530a2d 0x127c1e386df0752 0x1b0c34587d104fe) (w 0x210437288930d52 0x243cb8baf10ce 0x1e041bd828d0f6e 0x1eb43df87bd027a)) (q (w 0xb9c240876d0f66 0xf44466413d8b02 0x165c09e451787ba 0x10945f9413d8942) (w 0x111436f441b8836 0x16c41184da8b2f 0x146c3c381eb0362 0x127c1ee83d10a2e)))) (q (q (q (w 0x1f8c13f84f10966 0xa341678759109e 0x12843f4866106f6 0xb9c3d887e10b02) (w 0x1e1a13fc13d0f3a 0x106c24f85170012 0x160409e87b104fe 0x36c09a400985ce)) (q (w 0x9fe5c18760827b 0xa3613a861314d5 0x8c65da82310ea1 0x542167c37f086d) (w 0x116c31942e7809e 0x16c1f543d188aa 0x106e24284ac87bb 0x168207bc0f7029d))) (q (q (w 0x12b41f48c0b006a 0x127e41e8ba488b7 0x56a250c4111231 0x112c36f45178212) (w 0x1e441a186de8b03 0x11e43f345bb80ba 0x16ec2408811090e 0x1f643d3815d172a)) (q (w 0x31c04880c5011a 0x2e439481750e12 0x16c0a940c582c6 0x31841358b1a8b77) (w 0x36406d80a300f6 0xbcc1788b1a8b8f 0x3c10980d48baf 0xb4c23885910062))))) (q (q (q (q (w 0x227445c815304ea 0x19c4339885f0b56 0x121c25488570cfa 0x11e43ec87e70206) (w 0x24405e84450f4e 0x7401080f10176 0x4cc58d88110392 0x1eec18e83370262)) (q (w 0x1f243fa8c8306b2 0x2ee01e85d7014e 0x107c2b7808f0561 0x28c19b8ba31916) (w 0x2ec13580751636 0x1d1c3b1803d0bae 0x2c6c1358bd28177 0x171c09a8339066e))) (q (q (w 0x3c205dc7470176 0x2142e3c137103a 0x54a2fdc7f70106 0x1f9c08185ff8b92) (w 0x17ec099809108f2 0xcdc00e8b1b0042 0x29c64183590f76 0x2a4a2fdc5d7008e)) (q (w 0x1c41358b1b0146 0x4f463045fb8bf6 0x2ec2fd803d0672 0x1ca43848747011a) (w 0x1d8c0b5816d02ce 0x1f6205dc163018a 0xdc41cb80c58b02 0x384407808307ae)))) (q (q (q (w 0x4d42988481084e 0xf419c8c610276 0x1f9a09ec7f704d2 0xf3c4088a53158e) (w 0x20c00e8445073e 0x72c01087bb01de 0x2940518b1b04d6 0x29609e85d70fee)) (q (w 0x39c09a802118c5 0x29609e85d7014a 0x4c40ebc1d71635 0x2c6a1cbc5d70146) (w 0x39c01080751146 0x4f42eb80a5072e 0x5b40b387090e8e 0x2ec0b1815b0ec6))) (q (q (w 0xd6403a80e6814b 0x1b7a095c12f0256 0x99c2408011165e 0x2c6c19b8359027e) (w 0x39c0758021088a 0x28c0eb413d8bae 0x175c095813d025a 0x3a440e80828257)) (q (w 0x39421e80c4825b 0x4fc2408095025a 0x3184298880f013a 0x4ac134803d0672) (w 0x2ffc58d40c58fee 0x1c2406287468257 0x2ec0b1816d02ce 0x205c11d40c5814a)))))) (q (q (q (q (q (w 0x1b4c27187d11596 0x1b1450f88930be6 0x164c42087a7028e 0x203c008832310ce) (w 0x1de43e487f51022 0x1f9c244801d0f22 0x32c08a81170f76 0x4243a381730e12)) (q (w 0x3143b1815f008e 0x2ec0b180a501e6 0x1d8c28b87468023 0x44394816b02e2) (w 0x4fa008c1630176 0x8144a040a580ee 0x3160fa830c8177 0x56a09ec6e10875))) (q (q (w 0x95c40f41d78302 0x10ca1cbc14117da 0xf3e36183ef115a 0x10ee08d80911699) (w 0xfa2271c3f70d1d 0x120425645178d92 0xd5624683548bf7 0x143a301cb031365)) (q (w 0x19ea302c18f0326 0xcc418c460b92c6 0x7fc1978a3e8c1f 0x185e02d814e8c27) (w 0x182a328c1c70491 0x2cc07a460b876a 0xc5207ac14f02a2 0xfdc32246578412)))) (q (q (q (w 0x196e3ce87a50c8b 0x1d643b086450ec5 0x7404387968c8b 0x111c22486328cbb) (w 0x18d632486348cc7 0x113425788b71511 0x19d61bf89ae8cdf 0x1a2619283270b39)) (q (w 0x1e9c3b1801109ed 0xd36014834c8d2f 0x152234dc9cf0b25 0x9dc186469f8aba) (w 0xd8428487c6861b 0x103c1fe436186ba 0x8aa358c435086e 0x19fc5a646b3868a))) (q (q (w 0x614568467f8236 0x3ac1d38958830b 0x43c09a43a781ce 0x1af619981608d6b) (w 0x1cb203cc0790149 0x58c0b88ba71182 0x24ac23f40a58e96 0x5ac39246c188f6)) (q (w 0x24843b046c58ebe 0x25f418984328d8f 0x1462364c6e51156 0x172443b46db840a) (w 0x1bb61c885368dc3 0x1bd60a086b30bfd 0x1bf622680b10869 0x1c0e0ab81551675))))) (q (q (q (q (w 0x12aa3a7c22d0cfd 0x13c38547818896 0x15641e789608f5f 0x12fa1e7c5530ab6) (w 0x1f1657b840718de 0x62c13582f306b1 0x1f561a38ba48f97 0x3da351c3430d45)) (q (w 0xd1c0da40f7803a 0x1ffe00e89b0836b 0x12821e9c09707a5 0xd1407a44a186be) (w 0x6001800081eb 0x92a001c3470f35 0xd0c1d84345840a 0xd1e1a3849e8763))) (q (q (w 0x224fc2051619 0x121c2014001800a 0x100e225880a800b 0x2bca167c0b5059d) (w 0xfdc2d6479b8642 0x313c2c282229007 0x121c38f4223909a 0x12bc256844d189e)) (q (w 0x26a43b248178856 0x207e46c87649033 0x1d9a410c029109d 0x207e3888759103e) (w 0x208e38f80ab0f39 0x3b4075818b004d 0x1c7c0b583f281db 0xb8442343f38eb2)))) (q (q (q (w 0x29140f28ad6904b 0x1946100865083cb 0x20ae20582910ab1 0x20c64278b770cf1) (w 0x20ce1f48b8f0fd5 0x165241cc14507d1 0x209c2be483f801e 0x209e3728829108e)) (q (w 0x214e3af8a090ec9 0x185a42ec05b0b85 0x15ca430c8670b52 0xa431d48658842) (w 0x21ce05e81ba90d3 0x20d2258c82f0961 0xb8c172483585c2 0x1d7a171c45708be))) (q (q (w 0x2d3a172c7a3016a 0x2c439244578162 0x117e35784330f46 0xf941e4835d142d) (w 0x10c41bf82e48d5f 0x99459a42e58866 0x29e43e5426184c2 0x25ec2b287628863)) (q (w 0x1d941ac8b9f05ae 0x98411581631886 0x310a130c4310ece 0x114433a48758662) (w 0x982228c7570462 0x8a417a42618336 0x9840b1802906b2 0x8a6621826710ea))))))) (q (q (q (q (q (q (w 0x9861ac82f11665 0x984196832f1669 0x58c11482670862 0x98604e86b48453) (w 0x10c6388822b08a1 0x51a228c3b507d1 0x2f7c3ce46b583ea 0x1f3c48a87e290eb)) (q (w 0x1cd23e7c7e90fca 0x2243bc2e10052 0x21dc387488392aa 0x12b4092806a90ef) (w 0x90a035c5b31126 0x118421e4125897a 0x21f44ef446187fe 0x1eda2d9c3ff083a))) (q (q (w 0x1e9243ec7b9096a 0x7d435148879702 0x7f62f381fc9117 0x2b0a447c8f3086d) (w 0xcb460748918522 0x22961968abe9147 0xdc2463c64b08a1 0x16021d2c9bf074a)) (q (w 0x42449c48c9890e 0x1c2c401870c919b 0x247c42948038dfe 0x20e641c847090a7) (w 0x2366240847b16a5 0x18e432983630d19 0x1b7a1b1c46d0b42 0x1bb231cc48f08a6)))) (q (q (q (w 0x1f4422c84f91422 0x10344b989d28ddb 0x237417547d18486 0x1cdc0eb872f1652) (w 0xe6c451844b0e1e 0xa439a851316a6 0x1f4439e82430e92 0x102c39d809107de)) (q (w 0xbae04b85530ab6 0x1d2c39e88c90e91 0x1f441488737003a 0x15442b985b30e76) (w 0xa2617585590512 0xbae27381e70a01 0x15462408a1b16a5 0x2a842968bfd1411))) (q (q (w 0x28a429b81ad0c66 0x1aa4361868b08b2 0x21043728b910c72 0x1cfc25e874309e2) (w 0x12cc3a487390e62 0x237601487350512 0x168c39d85671851 0xeac10787dd17fa)) (q (w 0x2d4c605898f0a16 0x74c27c869d0902 0x1a04375867b07be 0x1cd446e87450a42) (w 0x1ce4398873f0052 0x1d2c14484b30e92 0x21c0c089a68513 0x1cee00e87370052))))) (q (q (q (q (w 0xa41a6886f134d 0xa26144801d0e6e 0x1cf439d86870e95 0x59405e81c10812) (w 0x23763a4844b11ae 0x27b2470c3ef0c05 0x1aa436182971406 0x21042d28a010c06)) (q (w 0x59405e843d07de 0x112c2298459094e 0x1cc446b874b14be 0x1d2414487470e72) (w 0x235a46ec8dd088a 0x21a46ec8dd0e76 0x7439b81630052 0x21dc52f883691c7))) (q (q (w 0x238c46e87490512 0x28345fe473b8e76 0x1b7c31c8c0b159e 0x13e436986a905b6) (w 0x21de42086c30af6 0x1d2c52f88e392f6 0x237439d80290e6a 0x1cfc3a482890e8e)) (q (w 0x1462144c7390e62 0x21b460947319166 0x1cee0fa83070d46 0x178443683b10971) (w 0x94c12a859d032e 0x1cee0fa8bef0e76 0x65a39fc0c103ad 0x13cc27a86330ad2)))) (q (q (q (w 0x8061008ba889e7 0x115404d8561082d 0x264c1bb8a4712d2 0xa45bc8820882f) (w 0x1dfc41a879288ab 0x115461b87150052 0x15860148c3502c6 0xd8c2a084c315fd)) (q (w 0x2dac07d804b06e6 0x1e3c1da8acd08a2 0x1e0c338889d11a6 0x262c25687330ed2) (w 0x11a40be8b530306 0x1e344108c3502c6 0xd8e22a80290ac2 0x9e43c884bd1055))) (q (q (w 0x1e341b1879308ba 0x2d4c25681650ac2 0x1e24619816308d2 0x1ccc61b87150ed2) (w 0xa461a817d08aa 0x27743c742799042 0xec1e6851f0a4e 0x10e407d83f1078e)) (q (w 0xdd43c8878d16ca 0x1bf44f28b7d06fe 0x1c543998279175a 0x11543bf87890ed2) (w 0x19c433b88d3115a 0x60c5a9898b095a 0x30dc61a816302fa 0xee014882108d2)))))) (q (q (q (q (q (w 0x6f436d8201119d 0xdcc2c58b470a3e 0x156437e855b054a 0xfbc45688b90bd6) (w 0x12ac42d86710ce6 0x740b8844d0162 0x24c0ad4201897a 0x9e625e85590172)) (q (w 0x1474122809102b1 0x11b423783ab01e6 0x56625e827907de 0x56c05389430865) (w 0x19941f788ab024a 0x6041a0815904f2 0x12f4215801d0e32 0x9e625e824082b3))) (q (q (w 0x9e43cb820102b1 0xa4410801d08d2 0x216a0acc4870076 0x8060b8844d0162) (w 0x47c45c8a6b0f79 0x2a240bf89b70cb2 0x5fe00e848707ee 0x1be40b98a4b1755)) (q (w 0xec0bf80a70196 0xfdc10087190302 0x7424380290f2e 0x743dd89431042) (w 0x1c0c18c417f8856 0x81454b8bb906fa 0x11a40ac817f010e 0x56601d80291042)))) (q (q (q (w 0xc244d580470689 0x239c1c088a516ca 0x2c41008aaf1322 0x58c0c08725089a) (w 0x1edc3f68087040a 0x7423481590f46 0x121c01d80291042 0x21c102854682b3)) (q (w 0x1c620bfc03b0052 0x1e5c0b18181123a 0xb840e243098052 0x743de87971562) (w 0x2540b98ac0838b 0xb440eb80470df2 0xc240e280c10bda 0x47401487bd0aba))) (q (q (w 0xec00e87bb1042 0x102c4ea41c5890e 0x1edc0e284bd0b66 0x5640b2817f0f6a) (w 0x5fc3b64159803a 0x1d1a0acc01d02b2 0x1cd4387827916fa 0x58c0be81810e86)) (q (w 0xa44108469010e 0x2a2454185ac838b 0x9e61fb82bb056a 0xad62bf86ad0d99) (w 0x1ef44a1855d04f2 0xa43cb8165090e 0x743dd8279803a 0x56c04788de8577))))) (q (q (q (q (w 0x5f415d8109119a 0x5940e287370f6e 0x121c01d8821003a 0x5f45b641c582b2) (w 0x5fc168c7370577 0x208400e8159038a 0x31c056816082b3 0x3cc0eb40ad9042)) (q (w 0xddc20b8c090e32 0x234c44e899307d6 0x26ac25686710ce6 0x1db4243882102e6) (w 0x1eec168801d0f66 0x11c02e86f916de 0x208400e80c7015a 0x2b60ac84d70076))) (q (q (w 0x60c435417f84f2 0x27fc34241c580ba 0x215c33884bb11a6 0x250c1bf84a9057e) (w 0x1db4243850302fe 0x59400e87970f5a 0x2b60ac8029015a 0xcf410e88a50981)) (q (w 0x22420bfc205068a 0x5fc12084c102ae 0x135c05680871772 0xa4410846902b2) (w 0x31c22040ad8076 0x271c222894306e6 0xed44108487149e 0x7405687b90a42)))) (q (q (q (w 0xc220acc4ef02af 0xc74108835907b2 0x1edc4c7850d000a 0x13c427d84870ac6) (w 0x1ef41da882102ae 0x7405687b90a42 0x93c27281c6800b 0xdcc25982630052)) (q (w 0x234c48083e5131e 0x255c02381eb0d52 0x141288859121a 0xed401d852102b2) (w 0x1600e80ad0f72 0x12cc24385630609 0x2a443dd87b9079e 0xb5c0f082f50542))) (q (q (w 0x1e5c38c80b10356 0x1ef441083b302ca 0x14c401d80ad003a 0x2462002c0050052) (w 0x1b406b80490136 0x1324000801b09fa 0x12622e880a8037 0x4140e983250741)) (q (w 0x14ec2c8800f005e 0x2b3430283610a1a 0x23f445c8b6b08a2 0x19cc469889d1202) (w 0x50400e86710cee 0x2d4c056803b045a 0x14043846902fa 0xed426488210052)))))))) (q (q (q (q (q (q (q (w 0x1b6256803b8a42 0x2d4c0b180ad0092 0xa4002808702fa 0x128a04dc4691042) (w 0x5f45a981630a42 0xa4002808708d2 0x2b402481059042 0xec082409b8136)) (q (w 0x58c0568727095a 0x11a40be8b530302 0x20840148005010e 0x165405780d08077) (w 0x2d4c0b1806c815f 0xa4002808702fa 0x20fa036c4691042 0x10e44d1898d01f6))) (q (q (w 0xfac025859481a3 0x132420986330722 0xfd409180ae8097 0x3441d683b70096) (w 0xc940e9859d0b46 0x2704532858b064e 0x132401d809b02c6 0x16e43e387770f4a)) (q (w 0x22e433888d30cfa 0x1c1c3a28a630ce6 0x2d4c056806d0306 0xa4002808702fa) (w 0x13fa025c4691042 0x35c27985670726 0x1a2416c80990252 0x167c2d086910b3a)))) (q (q (q (w 0x2be26485990b2a 0x3461db80fb0871 0x1ddc3d2809b015d 0x14ac29685b90f8e) (w 0x16d402585350032 0x11a45a98a630cfa 0x1d14068803b0e0e 0x60c056817d00da)) (q (w 0x1404381631042 0xb7400d40198052 0x12c29585350032 0x298c33e85b50b72) (w 0x1ddc3e387450e0e 0x58c056806d0f4a 0x60c234817d16a6 0x20840148005010e))) (q (q (w 0x19a00cc03b0136 0x16542ce86890132 0xb8440540018002 0x96c2dc85bd0002) (w 0x2a1433e852d0a56 0x1c1c5318a7f01a2 0x1ddc3e387f10e8a 0x26c00c81050f4a)) (q (w 0x60c0b180ad0076 0x14043817d16a6 0x623488210052 0x63c0c98ab90eed) (w 0x6e1bf81648033 0x63c01b8a150b9d 0x178c25c850b0a12 0x9742fa85f90bc2))))) (q (q (q (q (w 0x8540e984c909e2 0x1a04375869d1172 0xde290867b1366 0x130454b889f02f5) (w 0xd3418b403b980a 0x2d32025c01d0f76 0xd0c3c8803b012e 0x43f380290f4e)) (q (w 0x743dd804b1022 0x1f9c00088108097 0xa43d386b30232 0x12e00e87bb0096) (w 0x19e02586871021 0x18408a818302b5 0x18608a808f02c2 0x11fc24083ab0b6d))) (q (q (w 0x1d1c3b787e708f2 0x1c740558729030e 0x13401487a70096 0x24c3b1879102c6) (w 0x1b60308709012e 0x170c04cc2e1101d 0x3aa04dc0290f4e 0x1f9a056c04b047e)) (q (w 0x202433f8867118e 0x1ca405685d7144e 0x13403680110136 0x9bc3c8804b0e12) (w 0x23c04980610ec6 0x70443c406d8112 0x70c40784c305d6 0xb5c2eb82f3144e)))) (q (q (q (w 0x4aa04dc0290096 0x26e0c5809b03b2 0x9ac6418ba10859 0xa43d381d91636) (w 0x443ea40ad8e52 0xb0c30385a90156 0x2ac02580ad05ae 0x2b601487a70e52)) (q (w 0x2b40b1809910b9 0x224036809b0e52 0x24c0478285012e 0x9bc01487a70f22) (w 0x17c2030c0610ec6 0x95c1cb81b500d6 0x12c2c9406b809a 0x4430b406d90be))) (q (q (w 0x1b603687910096 0x3bc417840912b9 0x1a5c0a887d9014e 0x440a0804b0fee) (w 0x8402280471132 0x1ac07c87090fce 0xd2c1a781eb092e 0x1d1c197889f06a2)) (q (w 0x4442183170636 0x1e4403680f31022 0x230a030c0610052 0x18603087630302) (w 0x12c407845d1099 0x18600880610e52 0x19e3f3801100cd 0x1174407406b9182)))))) (q (q (q (q (q (w 0x44426806b0e52 0x554220406b8096 0x12041b9847b0fb2 0xfac1d58445172a) (w 0x1ca41f4826d0cf2 0x60c0c0870916b6 0x12c433864b00d6 0x19e03380110f22)) (q (w 0x10541e4838f1179 0x21341f484ad07ba 0x2cc0a7821900b6 0x23d42d4864b1126) (w 0x1d8c02d801110ce 0x1fd43e4877900ce 0x1eec01487a70096 0x2132030c79100c2))) (q (q (w 0x219c449841b07a2 0x120451683e880cf 0xdfc225843480d7 0xeac24089aa80db) (w 0x11d204cc47f08f2 0x16fc1d586710bf6 0x264079814f0a2e 0x26e02383e88133)) (q (w 0xdc3b1804f07d5 0x1ca4371837302f2 0xbe422e857509ca 0x1bac3a384ef101e) (w 0x130c40488110b0a 0x19ec44a8061045a 0xde008804b109a 0x5ec0cb831f0f75)))) (q (q (q (w 0x14d42c6831d042a 0x1843fa877903a6 0x9c4567880e815b 0xec3d387bb17c2) (w 0x14ec2c4852d0052 0x18411687c90ef2 0x26cc45088410d52 0x2be40885030096)) (q (w 0x2bc0568575101d 0x213420a88410da6 0x1f2460085e7006e 0x1fd4008804b0cf2) (w 0x9c45f040ad9022 0xa401d87a70f76 0x22842818061045a 0x203a01dc04b1366))) (q (q (w 0x160c01d85a31406 0x14dc29e8589042e 0x300460585e7015a 0x20a43fa87c90ef2) (w 0x19e442086a90dca 0x204401b80110096 0xdc22c880e806f 0x46008804b109a)) (q (w 0x301410289790491 0xee32986b0806f 0x12e090811f14d5 0x18639680010e3d) (w 0x44056c4070b5d 0x34619185a4815f 0x2daa06bc55d0dc5 0x321c17340ef8c92))))) (q (q (q (q (w 0x2d941f240fb809e 0xdfc33a84370892 0x416433865f0c96 0x48624184851179) (w 0x2552091c1f50f09 0x219c325811105fa 0x9dc138873a8253 0x19ec09185f30d3a)) (q (w 0x2bdc008412b8b26 0x12cc17e8a5c82ab 0x1b94325890b0a92 0xd620abc71510ce) (w 0xa40b18c3f05ea 0x225417e851a82b3 0x81c0958bd70e4e 0x1c6413380cd0e2a))) (q (q (w 0xabc4318359027e 0x1c4c0cf82a50556 0x2ac438b87210e36 0x15c2066c72d0052) (w 0x1c4406681ab9432 0x6aa066c16316da 0x1c52066c0cd066e 0x15bc1ac82670252)) (q (w 0x33424d862510fe 0x2db438880291562 0x165c4ef40cd82c6 0xa455884070aaa) (w 0x102423341298902 0xb5c45841ab811e 0x28432082b1014e 0x6ac24e87230812)))) (q (q (q (w 0x4424d871904ee 0x23844ef40a18e2e 0x284089831704de 0x4a4008855d0b2e) (w 0xa4395872d1562 0x2b3c56a40a18902 0x25ec2be84a708a6 0x1b4c36186710aba)) (q (w 0x9dc0ab41299082 0x174430e832905ee 0x16944de87270436 0x4743908713003e) (w 0xee42ae80290e2e 0xb7c1ac825104ce 0x1c6c389812905ae 0x1c5c0b1872d1562))) (q (q (w 0x28450c80110052 0x3345b687110e56 0x1902050c29302c6 0x28640abc49d162e) (w 0x139a0d5c723080e 0x209c4858273140e 0x442ae86e50252 0xb5c0ed81e70356)) (q (w 0x1cac0ac826b06b2 0x1c5c38d87130142 0x1c4439680291562 0x286066816316da) (w 0xc7420381570159 0x152c0798312815b 0x157413b85ef0b4a 0x16ac48580ad0022))))))) (q (q (q (q (q (q (w 0x1c6439585930dca 0x334050831d0662 0xa455887170e46 0x3152050c1630e5a) (w 0x2860b180a111a2 0x58c05088d11885 0x192c222813c8143 0x11c04a88670dbe)) (q (w 0x1224063815f02b6 0xa4558870f1886 0x2b6050871f02c6 0x1114053892f07b9) (w 0x1b7c37a83ef0c96 0x1c5c02d868f10ce 0xa455887110052 0x28438f810302c6))) (q (q (w 0x58c0568b6d0e22 0x4f62028010819b 0x14e20abc1030bde 0x1c94413825d09e2) (w 0x7842e68b490bee 0x1c4c0e481e703b6 0x1c5442086a90e42 0x2694592415985ae)) (q (w 0x241c094801102b2 0xc8418f835905ae 0x1a3c1f78157063a 0x1c54133872d090e) (w 0xbdc031871b0e26 0x26cc5b687110206 0x2b439580a10e3e 0x58c0148ab10e2e)))) (q (q (q (w 0x55c62c80cc82af 0x1c2a066c0a10e3e 0x5920abc76502da 0x1564008415987ee) (w 0x6d6133870a8357 0x70e4058b510fd1 0x23c1108af50fb5 0x29f40088805012e)) (q (w 0x71e13786e51216 0x202c0e38b4d0fd1 0x164440941c7812e 0xdfc3ed828f0902) (w 0xcfc05d804707da 0x1b6c1d5851f044e 0x1b4c0e388710482 0x201443388410c96))) (q (q (w 0xc741428a7d0982 0x147c36d41c7947e 0x1fa445c8591169a 0x204c25680010ce6) (w 0x21c0b183311896 0x25c51f831d038e 0xc6c53e84c10516 0x81444d8318838f)) (q (w 0x78454b81c683c3 0x59c0a741e1840a 0x43c3a488670b52 0x4543b280f3008e) (w 0x78408a882103c2 0x1acc01487a883c3 0x1f6c6258200842f 0x1fa45a683ef0812))))) (q (q (q (q (w 0x6043a4872b1226 0xa43d4808702fa 0x1c2c10b880b008e 0x78410b805d022a) (w 0x2d3404b8b2a842f 0x10240b182228437 0x2d345bf866103ae 0x11c08a81c30876)) (q (w 0x23d20ebc21703c2 0x210c05a874902ce 0x46c20480970fb6 0x46c5a680290f52) (w 0x75c3b28217008e 0x11c0e1421d83c2 0x70e0f0821d042e 0x2a320f0cb6f0021))) (q (q (w 0x90c2a9841d140a 0xed441c42178522 0x2cb400287be843b 0x6342ab4005803a) (w 0x26f2110c18f0322 0x1a6a111c48b0a56 0xd0c1868277046a 0x14602884dc846b)) (q (w 0x42127c4070021 0x1554008425b850e 0x9b625e801084bb 0x130a138c2910021) (w 0x153c00842798a82 0xa2e1ff8010850f 0x42147c40d0021 0x21bc00842918816)))) (q (q (q (w 0xabe4aa8010854b 0x4215fc5410981 0x274c00842d192e6 0xb764ea801085b3) (w 0x42173c94b0021 0x295400842f5902a 0xbf6539801085f3 0x42182c9bf0021)) (q (w 0x2a3400843099432 0xcfe2a08b728653 0x421a7c5130021 0x150447243618d76) (w 0xdde4b7801086c7 0x421c9cbd50021 0x15042ec43a18c52 0x90e1218010875b))) (q (q (w 0x42004c0090021 0xb5400843b38aca 0xed63ee801085ab 0x421dbc5050021) (w 0x237c008435586aa 0xf1e5a480108773 0x2fa21e6c5410c89 0x1f1400843cf8a82)) (q (w 0xf66462801087a3 0x421f6c9e70021 0x20ac00843f19106 0xffe451801087eb) (w 0x42202c8a50021 0xe940084125824a 0x101e4488010874b 0x42205c5b30021)))))) (q (q (q (q (q (w 0x1f44008440d88c2 0xde2a08036882f 0x4220ec8ef0021 0xafc2034011842e) (w 0xa8c3098933152e 0x301410bc205022a 0x1e7400087aa885b 0x10de1a88328886b)) (q (w 0x86e21689db0435 0x11c0eb8b011065 0x586063816083af 0x313433888d303ae) (w 0x2d4c33c843500c2 0x58c21680290436 0x221421b818102fa 0x1f94000880c83af))) (q (q (w 0x424682ee8437 0x75e08a81d685df 0x123419185e905a5 0x12d44c240fd81fa) (w 0x2d8428544378cf6 0x10e633d869d0c16 0x1e1a22ac44b0fd1 0x11763ca80650002)) (q (w 0x1d82230c4f11761 0x312237c74502ce 0x1640a9447584ee 0x122e0b889b48907) (w 0x25f224dc02b109d 0x1eaa251c49b088a 0x128e39a84a3092e 0x1d4438b81150e7d)))) (q (q (q (w 0x1cd4251816702e2 0x34624b80d08947 0x128c3cb87a90f56 0x1e72251c49b0e6a) (w 0x1e5c3a8831d01a6 0x59c02585a509c6 0x26d424b80d102c6 0x21043698735088a)) (q (w 0x128c0b2849b0f56 0x23cc544404b8f52 0x1b7c2408b848947 0x1eac13785ad07de) (w 0x12c22287a910c6 0x12e32e86e51216 0x19742228ac90dbd 0x2f22025c04b0f3a))) (q (q (w 0x15ec0ea8321063e 0x1e7c4e1897b0b4a 0x1eac3d484450ed6 0x25f436184ab82d6) (w 0x197422284811082 0x12ee02587970ea2 0x1b0c22284ab12f9 0x31f2255c65d1082)) (q (w 0x18440ca44bd888a 0x272427c86330c5a 0x123c2bd81d5097a 0x1eac4e1897b0926) (w 0x1e643b5879f0956 0x1b4c36187a9088a 0x1974372890b1082 0x12e02587970ea2))))) (q (q (q (q (w 0x20f20cac16b156d 0x2ada0eac6e7089a 0x59c3a844ab82da 0xe9a015c7350056) (w 0x18f21b6c36d084e 0x594133877f15d6 0x39c222882f0172 0x58c32e87a101e2)) (q (w 0xc2a213c2510f56 0xfc21384bd8146 0xac0b1807d0102 0x58c098835880fb) (w 0x4bc31340818056 0x232420c879d06b2 0xe7c0b287a906e2 0x1e8404080f1105e))) (q (q (w 0xf6c3d581630cba 0xc2a03bc0770056 0x207403c839f866e 0xac0b187a101e2) (w 0x1f403b807b097a 0xaa03cc02b02c6 0x234073407d813a 0x1e8403b807d0b8e)) (q (w 0x7a203bc02b02c6 0xac0b18083073e 0x12c09e89b280fb 0x1d443d581630cba) (w 0x4cc3cb84790f3a 0x1c41ac8c83063a 0x2e4048808d00fa 0x39c07880770056)))) (q (q (q (w 0x20a025c07902c6 0x12c03b81630102 0xac02580a30616 0xe54096813e8097) (w 0x1e8417882f30616 0x38c06f802b02c6 0x1de049825c80e3 0xac56f803d00e1)) (q (w 0xf456f40718096 0x4d203cc04b0056 0x58c1798395011a 0x1e402580db0056) (w 0x12c04e80e88097 0x12e015816300e2 0xac0b1809d0269 0x15ca038c02b072a))) (q (q (w 0x308403cc25d084a 0x15fc36188ad113a 0x10f414c8165116a 0xb5c07282f10902) (w 0xe541ac813f0f3a 0x23404a81110126 0x1c40848751013a 0xac3d581630f52)) (q (w 0x12c03780730042 0x841ca802a80df 0x42404f40718096 0x1ce037802b02c6) (w 0x1dfc0798aeb0bfd 0xd6403a8267026a 0x197405380dd01b2 0x1c40b180730ea2))))))))) (q (q (q (q (q (q (q (q (w 0xad203ec04b0056 0x3ac16b843d116a 0x1eac25d80951386 0x1f424080730f52) (w 0x58c038802b026a 0xdc4212807680e7 0x2b7c134807f07ae 0x1192040c1630f42)) (q (w 0x25404080ed06da 0x58c01581350f42 0x1bc01080730012 0x1e840158a3700e2) (w 0x1be03e804b0046 0xfc01e8adf074d 0xac0b187a100de 0xc2c1ac406f80fa))) (q (q (w 0xac0b180a301c2 0x1d456f835880e7 0x1cc037813f007a 0xac0b1804b00e2) (w 0xac25586f68057 0x12e137825c8057 0xae01581950e2d 0xb62037c2310e39)) (q (w 0x9b4602407187de 0x136026854280e7 0x1f61618c1b0581 0x1e5c3ce86e10ea1) (w 0x27e11a86f48103 0x8ea06cc1670e79 0x1adc2ce81a904aa 0x85411c40db8292)))) (q (q (q (w 0x376180829b0656 0x37e25b82250a91 0x37417d87d303da 0x6bc2cf86830c3e) (w 0xb1c07f81450362 0x17cc13b809f1162 0x242c2c985ab0c12 0x2c242a440dd8dca)) (q (w 0xa6c14f8b0701c3 0x7cc2cf80db0d06 0x3142f7830d03da 0x242c06e80b30286) (w 0x164c37285f30c12 0x23c1c940dd84ee 0x1e84071c1550486 0x2bac494877e81db))) (q (q (w 0xefc1e886cf008e 0xdcc1cc842106e2 0x21a4221837704ba 0x45c04680930ea2) (w 0x11e41d580f30742 0x93c3d0802b076a 0x12e2ad804a8287 0x1e5c191869504ea)) (q (w 0x3cc17e87ab0056 0x28dc536873507e2 0x19f42d58481049e 0x11143d08143095e) (w 0x47425241558056 0x50c0aa8367083e 0x1e9428a860e82ab 0x1eac15783ab131e))))) (q (q (q (q (w 0x12cc0aa87350226 0x12bc338890101da 0x19e2076c02b088a 0x12043cb801d0056) (w 0x3b607681558286 0x656076808d06ed 0x8d62e2889507c9 0x1dfc20388690cf1)) (q (w 0x120401582350faa 0xbd405383730286 0xabc06387510756 0x50e0768377032a) (w 0xddc0a1843b02a9 0x27f450b40ed81da 0x112443386790c96 0x1e643cf838d088e))) (q (q (w 0x3b40b284690056 0x50e2818797003a 0x740aac02b1099 0x3b40b2842f0f2e) (w 0xac11f41438286 0x22409c41958936 0x13444e54235862e 0xd0c21a423b86d6)) (q (w 0x90e2ae839a847f 0x1fac3f482e112f5 0x180a14cc0b10946 0x128c2ae897b0572) (w 0x1c7c396872b07ee 0xfdc4f2429b8e2e 0x28fc12286bc855f 0xd5c5bd42b5822a)))) (q (q (q (w 0xad615a824c8573 0x2d4c6238b7d1649 0xcc41968ad902c6 0x45421d82b502ba) (w 0x93459d81bd167a 0xae41a2802902ca 0x6f413c8340856b 0x24cc11d42b9952e)) (q (w 0x8ee19682b9034a 0x28fa10bc21704f1 0x8ec10b8341048a 0x21544d54217856a) (w 0x5f430686a5008e 0x12041d583a30e6e 0x90c1f7847908fe 0x1ef42ae871905c2))) (q (q (w 0x6044604243803a 0xad62908436848b 0xae61ec809711e1 0xb0e3198bfd0c85) (w 0x1f84243898305f1 0x1b4c3fd84d5099e 0x6840ce88bf1082 0x34c3ae42f98346)) (q (w 0x26043c08b2902c6 0x23c41b083ef1176 0x133c4818983063a 0x22fc01487a109aa) (w 0x1fec0d181a1033a 0x22ac42086d30ce2 0xcc452d40d38dca 0x34c24084970e82)))))) (q (q (q (q (q (w 0x22fc29089b30d32 0xbe40d181a1033a 0x18e437682c281a7 0x6c41298a2911d2) (w 0x7ac5e886a309e2 0x1b6c28c8065092a 0x17cc34580d30fe6 0x1b9433886a90d86)) (q (w 0x131426788410b26 0x1e843e1877309a6 0x6840ce88bf0052 0x1b02069c7fb0346) (w 0x5f436d81190786 0x4043878b0fc2 0xdbc2678adb0686 0x22fc01487a109a6))) (q (q (w 0x34c0d181a1033a 0x1dcc26288e281a7 0x2d8c45f87a10f86 0x1fec0ce81a30342) (w 0xa406982b906c6 0x15e44f685368587 0x1e843e1877305b6 0x6845b188bf0c72)) (q (w 0x1b0c501819d0346 0xd8c3da89f90d52 0x116401480d30572 0x1fba161c7fb0586) (w 0xb0c5048b0713ee 0x27e42c986c30c12 0x2d8c15c87fb06c6 0x133c0d180d30f6a)))) (q (q (q (w 0x1e8426881a1033a 0x95c02640d38052 0x67636c8812809b 0x4da0d0c16d0dfd) (w 0x4ac38641a3830e 0x1bec38086f30e0e 0x120425442b98df2 0x164c0288aee8587)) (q (w 0x26e43ce4051960a 0xa6c14c802b0f56 0x34c1b8429b847e 0xbf6069882e85f3) (w 0xb72185c0d31275 0x34c0d242dd81a6 0xcae0698a36834b 0xdf219ec0d30679))) (q (q (w 0x34c1c9434581a6 0xd860698a6686af 0x4b21b1c0d3076d 0x34c2e3412d81a6) (w 0xdb606983a686d7 0x30a1b7c0d30749 0x34c0bf40c381a6 0xdc606984b082ff)) (q (w 0x4d2069c0d301c5 0xa3c5a640e38146 0x103c45783fc86fb 0x1641bf8675111e) (w 0xe3647a8905005a 0x13c42598a450ebd 0x2a7c363850b09de 0x210435487610ece))))) (q (q (q (q (w 0x7ac11589b30d32 0x5ec2748b35147e 0x35c1b1439394f2 0x65c19a8113042a) (w 0x125c5bb8c010e5e 0x1a041ef84f909f6 0x1d6c115874d0dd6 0x66c3b087670eaa)) (q (w 0x97210ac3930526 0x44409c422b8c4a 0x8021c9c32b066b 0x1f3438d8739092e) (w 0x75c0c0817d0f82 0xf921afc35f0d66 0xd0c1ae835b0c92 0xd7c04343958f06))) (q (q (w 0x743d683950566 0xd6c1f242b390ce 0xace159864b06ba 0x1e621adc26d01a5) (w 0x53a159c2b30052 0x2a2080c0550202 0xd41c240a98566 0x27444ca80130722)) (q (w 0xacc02d88d5068e 0x136429f854c8027 0xd7640c8710868f 0xd7e21e841f08cd) (w 0x1d9a0ccc1990ca1 0x102c16e438582d6 0x117216ec26d0522 0xd0c38b423f847e)))) (q (q (q (w 0x1e4a1a1cc370e2a 0x1ccc3ca84971602 0x58c1a18b790efe 0xa42148c3502fa) (w 0xd0c0eb88208687 0xa4122863a872b 0x58c17688548733 0x2d742ae82e1106e)) (q (w 0x1efc1cc87190f7a 0xd0c1ca87970c76 0x14176c029003a 0x75c11f43958052) (w 0xa417683951042 0x30cc08b8242847f 0x59441080050f7e 0xa400e8797047e))) (q (q (w 0x20840148005048a 0x25c1a889888487 0x90c08c8087169a 0xafa176c8210052) (w 0x30144cc8a270476 0x8fc410811905da 0x205a11dc3430486 0x2c4226866f075a)) (q (w 0x8ec21a806116a6 0x21c0b1818102fa 0x8fc41081650486 0x15b41b1423b8052) (w 0x13b40ef823f868a 0x1cc0be816309ca 0x77e01480870476 0x1fac38685231579))))))) (q (q (q (q (q (q (w 0x29fc3be87fd1066 0x6f411f424393de 0x8ec039817d02c6 0x115a11fc029010e) (w 0xbb621a806116a6 0x2d341a682871311 0xdcc17682878232 0x5f40c084e709d6)) (q (w 0x8ec03981d702ca 0xd0e11f8029010e 0x77a1a2c4e10681 0x8fc1a18345050e) (w 0x77e11d81d700e6 0x216c46988fd0485 0x19c433b83750702 0x205c176844d0162))) (q (q (w 0x10d40308b530436 0x1cc1a184ef03be 0x5f40c081630476 0x75c0b280870306) (w 0x4645a640618052 0x125c10087e307de 0x1e8c3a187250002 0x5f40c0837f1782)) (q (w 0xa40eb8165010e 0x22dc22f400180c2 0x2d341f78b8d095e 0x58c00082ed0232) (w 0x594043817d0302 0x10b4030802903ae 0xa92000c029109e 0xa40008429069a)))) (q (q (q (w 0x9b420b40018476 0x8ec1be40618476 0x431d8061022e 0xb845af40618052) (w 0x9140e287190df2 0x1ef403087b70f2e 0xa4002863b1866 0x1924000c01d0002)) (q (w 0x64c26f8774800b 0x4433401d831a 0x1ce000859280c3 0x2132043c0010b91) (w 0x1adc09041c58002 0xe3c07741df8202 0x80615980010242 0x1b5a10dc0011681))) (q (q (w 0x6cc2cf423b8566 0x2d435082c7044a 0xbea11fc0010566 0x24b41ac4243863a) (w 0x442042458492 0xa1e00084e28493 0x211a152c1eb0619 0x40ef42ed8002)) (q (w 0x10f20efcc110566 0x411c4343817a 0x8de00082368473 0x54211ec0010479) (w 0x40a741518002 0x54e0008152829f 0xb02162c0010589 0x416342c18002))))) (q (q (q (q (w 0xd1600088f4858f 0x25ea1a6c00112f9 0x44dc43518002 0xe5600088b086c7) (w 0x1b921ccc0010dbd 0x44d9439b8002 0xe8e000867a873f 0x166a1d2c0010ca9)) (q (w 0xacc00343a78566 0xeb6159859e800f 0x14ba1dac2b30b41 0xacc30a43b78566) (w 0xf46159862c877f 0x18ca1ecc2b31179 0xacc2ea43db8566 0xff6159859487e3))) (q (q (w 0x27fa205c2b30b31 0x448244198566 0x109615989ec8843 0x192213c0011499) (w 0xacc56740658002 0x49e15981268853 0x7e2216c0011291 0x41c341f98566)) (q (w 0x10d60008678870f 0x1b2a21dc0011391 0xacc22744578002 0x11761598c00889f) (w 0x302a232c0010b49 0x434044958566 0x12ae159886c8937 0x352258c2b30d6d)))) (q (q (q (w 0xacc10c40d58566 0x12ee00089468433 0x124225ec0011609 0xacc08344918566) (w 0x8ce0008232820f 0x9f2260c001179d 0x4644427d8566 0x7e000801e8987)) (q (w 0x26d2262c0011721 0x41d444cf8002 0xd4e00083528753 0xf7a268c0010d1d) (w 0x42c043df8002 0x116e159845a89a7 0x280207ac2b301e9 0x433a44d58002))) (q (q (w 0x137e0008ae089b3 0x198a270c0010dc5 0x44a244e38566 0x139e000860a89cb) (w 0x18d2274c0010b09 0x436444eb8002 0x13be000860289db 0x2092171c2b305c5)) (q (w 0x440f44f38002 0xfce00083f289fb 0x19e159800100cd 0x21da27fc0011191) (w 0x262282c0010566 0x443040998002 0x41600081048a27 0x4ae15980010255)))))) (q (q (q (q (q (w 0x482111c0010445 0x407741218566 0x966000825881df 0x4a207dc00101f5) (w 0x35a094c2b30002 0xacc09140d78002 0x14600080508247 0xad2068c00101a1)) (q (w 0x404042b58002 0x122e000848a8103 0x1a1a28bc001111d 0x42dd451d8002) (w 0x120e00084828a47 0x10da293c0011205 0x421c44378002 0x14be00089228873))) (q (q (w 0x36e159800101b5 0x55203ec00100f9 0x414c41558002 0xacc00080dc8533) (w 0xae600082b881bb 0xace15980010719 0x4a080c0010201 0x425140138002)) (q (w 0xbb402583948003 0x7560b581d48097 0x8e210bc1d7042d 0xae437843018602) (w 0x1cbc27487668573 0x128e1278478871b 0x14c61ab8111174d 0x4fc0d18a0500ed)))) (q (q (q (w 0x1c3401f8009013a 0x256c17c8ba702da 0x10343b381630522 0x1de29883850e5a) (w 0x2b4a002c0051065 0xe6406e84811112 0x59c0b1877d0ffa 0xa460b6870d007e)) (q (w 0x2e9c148864d07d5 0xe8c44a876700b6 0x514152824a8523 0xdc1f587bf008e) (w 0x30c569403786e6 0x1cb40b1807b0042 0x5b4386803f02d6 0x68a03dcba70ece))) (q (q (w 0xe64240809d012a 0xdc2218441088a 0xfc148806504ce 0x5ac39683a3112a) (w 0x2e9c3b3816d0e1a 0xb24444403780ee 0x27456981a3063a 0xa4424e88328523)) (q (w 0xa43d5803f008e 0x1ea148c0730b56 0xfc0b1807f07ae 0x2e9c3b3816d0e1a) (w 0x1cb45d381630522 0x22540b6870d02d6 0xa43d580370746 0x8e203bc0770ece))))) (q (q (q (q (w 0x16c1f4853b0a0e 0x1dc128826700ca 0xe8c2f986a9112a 0xdc40680730492) (w 0xa43d5816d0e1a 0x100417c40378ece 0x2e9c21e808b030a 0xe14396803705fa)) (q (w 0xdc0b6870c806f 0x169c16240378ece 0xddc1b980a711d2 0x84c0fc407785ea) (w 0x1fe079851280f7 0x10640c2c9fd09c5 0x21c2914213885e 0xa4632f8060810f))) (q (q (w 0xa9617d803304e9 0x1cb4164c4870731 0xff42ce42f58e3e 0x2f141b28b2485f3) (w 0x99c131825f18aa 0xf5e304807286cb 0x51454484a7050d 0x11140e241498292)) (q (w 0x16a444981de850f 0x77e243877d0ffa 0x2c1ed83bb0769 0x137c21084c108e2) (w 0x3e6030866901f2 0xed21ddc0f309a1 0x19c054834500b2 0x16a4080876b0f3e)))) (q (q (q (w 0xf2421a406780c2 0x2a6030864b07d2 0x3c1c783fd0241 0x40423583e507d2) (w 0x100624384d48243 0x12c40e2845307b1 0x103603085a90202 0x1d92221cc250ea5)) (q (w 0xe12235c72b02d6 0xa401582e106a2 0x1b1418282d4870b 0x29c216846706be) (w 0x974025826f13be 0x1cc304802b049e 0xb5410a875285ab 0x161c5bb887b015e))) (q (q (w 0x16ac2ad86c50902 0x1cc27984c50732 0xac23582e1173e 0x2e7c1c2816b0ece) (w 0x2be014816b08d6 0x235c10acb530731 0xb5605781710576 0x2bc16a816311a1)) (q (w 0xb562ae84f2815f 0x17cc18f81f301b5 0x27c03985ef061a 0x36e014802b01ba) (w 0x37406d83210bdd 0x36e08180290056 0x376014890718c1 0xc74396813d073d)))))))) (q (q (q (q (q (q (w 0x9ac64183590e32 0xb9c393413d8e3e 0x14ec22883ab0a3e 0xea4392805b07d2) (w 0x92403086a90c96 0x99c03282510e3e 0x4f4592833706b2 0x58c05087110e56)) (q (w 0x2bc6218c5501ba 0xaac150825c827b 0x4e41f783ba8543 0x2faa150c2a90542) (w 0xa2c04584d101e6 0x27ac12e428b87de 0xf1c14589df12be 0xa8459281e703b6))) (q (q (w 0x192c334821d0e4e 0x2417a8061088a 0x310c06e871102c6 0x1cb4243813d18aa) (w 0x4f605780a10e3e 0x4f419880cd0e31 0x33662a8c43015e 0x40c13b84870519)) (q (w 0xc7419887190e5a 0x28241e8855e827b 0x14b4139845908a6 0x88c1a886c31216) (w 0x9241cd84010252 0x1cb4243855d003e 0x334389872105ae 0xac050871f0e56)))) (q (q (q (w 0x37459281c90052 0xd6462a80af1886 0x3740b18b2504d6 0x1cac066813d18aa) (w 0x28438f8c430e22 0x726014802b015e 0x100416f852d0c35 0x1cb4243812908ca)) (q (w 0x310c08e87130e42 0x19406d80290056 0x1c840b1835904ce 0x4f408e8c550e26) (w 0xa40158c430e22 0x1c4c094872c81b7 0x33414980db05ae 0x724050871f0e56))) (q (q (w 0x2db405640a1815e 0x2860b180af0142 0x15241fe84cd0b39 0x63c13b81ed03e6) (w 0x11942468288815b 0x27c61586f4815f 0x841798872819b 0x39421e40db8142)) (q (w 0x2b4c0f4812d012a 0x2f404e81a5007a 0x58c050835905e2 0x39606d80c301b6) (w 0x24c15883cf0011 0x1d41c98ad3026a 0x2f443980eb0046 0x2840d282f10146))))) (q (q (q (q (w 0x39413480db02c6 0x3961f781aa8047 0x8e06d80c30045 0x36e0dc81671669) (w 0x4b60b380230511 0x149c3b08a7b0331 0x2ccc221832301a2 0x1da09ac72f092e)) (q (w 0xd542618759088a 0x9bc1eb82c080ef 0x1dc3a98203062a 0x1d9443d875f0362) (w 0x4f6192846480ef 0x11ba0d5c4970252 0x1940d5807707be 0xb5c5d38497026a))) (q (q (w 0xa4015872f0e9a 0x4b413483590eca 0x2843e580db02c6 0x247c59c40778046) (w 0x14643b040db8eca 0x9dc06d85270966 0x24c05e835681b7 0x163c127855b04ba)) (q (w 0x9241aa86d30eb2 0x125c06d812d863a 0x87c1138ba70886 0x284014802b065e) (w 0x8c3978077063a 0x8c53c833a81b7 0xa2203bc0db00ee 0x8c03b80db82ce)))) (q (q (q (w 0x29ec1d4875e80ef 0xc8c3b2852701a2 0x3443b24135892e 0xd64128813481a3) (w 0x1d4c24b80d1025a 0x28403b82f102c6 0x59c0118ba70512 0x1d7a068c0230512)) (q (w 0x195c0f5887b0d46 0xcb40cf825b080a 0xadc070412d80ca 0x167434285e308ae) (w 0x260c19382df17fa 0x4b42ae84650252 0xe6c36985f31216 0x1d9424b824900e6))) (q (q (w 0xa4015875b0e9a 0x9445d382f70526 0xd6413380650512 0xbc40688163065a) (w 0x1de01180a100ee 0x34631b882d0a91 0x8c144816700ed 0x66c05e820c8047)) (q (w 0x2840b180a305e2 0x2f0a03bc02315c6 0x834073826303ba 0x2f405040e182c6) (w 0x8c07080a08253 0xbf421e40e18252 0x4fc0d280950082 0x384179834b0272)))))) (q (q (q (q (q (w 0x2b8c05081630252 0xd62070c0770046 0x4b617980e703c6 0x1041b8884b0615) (w 0x4a404a812d034a 0x2840b18139027e 0x10603b802315c6 0x9242d8825700d1)) (q (w 0xf8428d82b91642 0x2dda01cc03907aa 0x97423285ef185e 0x4dc07980950126) (w 0xbf443281570072 0xdc10382f301d6 0x194014802b0186 0x4a4198831d01c2))) (q (q (w 0x2b8c0208339002e 0x58c05080770046 0x5c1a580e6802f 0x2840b180410252) (w 0xde0888ae2802f 0xdc0d183d506c1 0xd2c10680e7004a 0x2840b183390252)) (q (w 0xcd400b802315c6 0x8c5718163002e 0x3a41ce8440802f 0x58c19584630252) (w 0x5c0118ae30142 0x92433882c2804b 0x3ac01cc445006f 0x58c1bd802705e6)))) (q (q (q (w 0x9400b80230142 0xe407440258252 0x58c0948025002e 0x5b43b340178142) (w 0x27400b40258e1a 0x5e0118ae30142 0x111446881790429 0x10f40508163002e)) (q (w 0x5c060873f012a 0x91c03240178142 0x9e05e81e08047 0x1b0c2bd863109a5) (w 0xe622582490d52 0x2740dd808d06d5 0xbcc13580210106 0x58c19c83371686))) (q (q (w 0x97400087e48083 0x2194047809108f2 0x3c40738445014e 0x1040998131025e) (w 0xce45a182f30042 0x5c0b28163066e 0x23401b8c8a8003 0x2e8c22280a301ce)) (q (w 0x58c178835900ea 0x43e5803d1686 0xf60798522806f 0xb5c178860100f1) (w 0x25424080290f4a 0x3aa020c1e901e6 0x2d4020836d14ee 0x24c04687610fca))))) (q (q (w 0x7a43dc81090222 0xdc04e826115a6 0x5c0b281630002 0x56a000c0290f4a) (w 0xe642408137010a 0x42400b816f02c6 0x4393816b0ec2 0x120423b8c1c806f)) (q (w 0xfc08483c30732 0x197c4f283ef006e 0x5bc0b5876100c2 0x1e940b280010e4e) (w 0xc0170052 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1053928634199130145),(1,50030933434397),(2,128657491197966),(3,220454363152390),(4,121510666362994),(8,15168135282),(9,259998239105344323154411257887),(11,1761313),(12,199027308847139),(13,14362140743),(14,196828017123363),(15,68727262240860),(17,792727004046802990),(18,86871083286561),(19,126458266853490),(20,183),(21,12214255649),(28,68727597760599),(29,123323051687098434535866390),(30,1288114708733485078),(34,53199082463666751791022216),(36,128649974718489),(37,63473070155292609173970966),(38,463901001343295505),(40,8486322008206633984042),(48,428),(50,1425454),(51,6715024700085329190937),(53,1504322682400514062),(54,1540297599927115798),(55,64684246675877798286196767),(56,124259041951827),(57,432),(61,4021651442138722942982),(62,767611684168065468537604784168),(63,85215305531423),(64,65893320177534707198853134),(67,25840603840534),(76,986403769262792718),(77,22415532106),(79,34758794277445106609111062),(82,120406993240097),(84,5167644686),(86,61479127524810860449049741262502297606),(87,5755947167478973161532),(91,14462634693044667080710),(93,1058448728514699406),(95,102815008759953),(98,481917599077490714),(100,70726772624412777812230184),(101,788217356233130129),(102,460561451427035100888181194774),(103,193524516454432),(104,276895188119542529707702894009510433681369394770706466),(105,124259512541298),(106,247605841542286926641138581510),(107,563016481593188412),(108,981870486713802783),(109,10469253151),(110,95118293139601),(111,67133519155187911042231414372339908647),(113,56826191963904516446953612),(114,124256760250451),(118,986406528108871734),(119,7181393990),(122,1012721392360838498943123038222),(123,10551803340134145040398),(124,17780452912392088357414299801762390045),(125,100955858448327417111240721),(126,940939013525403961419945697309),(128,1288079523354763275),(130,31133529613766840287412230),(131,27202970916779489044283398),(144,55501069840783000811565549264528728091),(145,2535566149850188328264132368547871),(146,129208119681138),(147,15089702383366206349318),(149,309517352276634317414853787679),(158,4612231017210392780829),(161,71032472414033342697488407),(163,32989308600346),(164,103367400738063144695619599),(166,86444911428943329501315163),(167,1288047087694594062),(168,1288047087694561294),(169,1288046537603203086),(170,12214534198),(171,86871083253793),(172,117655462436947),(176,118208171557006),(178,1753174),(180,86871083286543),(188,10671595673),(189,129205234262191),(191,1058472368820052110),(194,123322756476144509801652294),(202,14564114486),(203,14905419600110310195234),(204,8671005642625155195053),(206,14362312793),(208,981863889644036127),(210,12081004712),(214,13208413748962376736809),(218,97318524092432),(219,10847144907794660253702),(223,129207784661197),(224,115458788237401),(225,102816082419832),(226,720928),(227,8486344543255389225080),(229,842269898684211353),(234,47831910178841),(235,118210050777247),(236,842274296999182481),(239,1062189127144403873910768263191),(242,1040455770481967273),(252,2140029502325308604422),(253,10994736874783114616842),(254,14905446625006609326090),(256,14315155341340563955801),(261,851272699087028240),(265,100948995705519977449930775),(267,8523238031402942586995),(268,14351832620417824284678),(269,606222),(272,247723820377620494),(274,1819518574713471015),(276,6899870500373311791134),(277,995410979054829682),(280,963870386419859479),(281,3288653839),(282,8117414171977224265882),(283,1360113478899417126),(284,1360113478899417102),(285,30226355602178709735620618),(286,1360112928808026126),(287,51509958133631061579194132508990234634),(288,1058470171877269679),(289,1414234190802993194),(290,777481961752963220729441509426),(292,413),(295,120410953375858),(300,8120885280),(301,102816485367922),(310,129208120270962),(312,12550824050),(314,1414163272303001626),(316,15705333875),(317,1378164161762459699),(318,4206118886174890213382),(319,1053962170175938590),(320,104580717184511244448808986),(321,13355960682153648021546),(323,1777696),(324,1277980),(326,309521584070553912365539541018),(327,14698569842),(328,343),(332,8043298378478862655513),(333,65893172468450491483480111),(337,102816485294234),(338,1414163272303001611),(339,102816753819802),(342,13651540942794041221170),(343,12618090910408098897945),(345,282281462117727544507394940950),(346,563013182521401386),(349,14429708445),(351,15436898419),(352,1396146674501828646),(354,1396146674501730326),(355,1396146124410372118),(356,8389353560),(357,129207784276138),(358,13909362977973501091862),(359,12618036865013211652127),(360,1017933926604423282),(361,1414163272302936090),(362,4612231017210124361753),(364,124259042738290),(366,129208120172658),(369,299611715936415142285970522137),(370,103371643899066700337438802),(372,12766200861174904094746),(373,127008761127078),(374,66528238829624),(375,563008783400542234),(378,119856968695832),(380,30225064149929771279663110),(381,1414163272303001642),(384,91276150149420264703877134),(387,11142315338119512449038),(388,120960977182834),(390,517946396431958042),(393,120406858768467),(404,103366643630194),(405,121510733349021),(409,12617998487),(414,12081045679),(415,648584874647511056),(416,127008761364646),(417,118761685926041),(418,17594266599438),(419,61484056442545548688442607980019204146),(420,120409073991837),(422,6174736416),(423,124256894992498),(424,563016481593032760),(425,571996609764109550677863374870),(426,563012631691485213),(427,986406526230118514),(429,1058472920723677298),(430,12987219480201706864670),(431,995413729242972310),(433,68725584363552),(434,797233351512825880),(439,1058472920589369458),(443,986407080079573106),(445,14832845001),(446,128657558552690),(451,517972787932479526),(454,86871887839262),(458,30790016974870),(459,1360112928807968785),(460,753752),(461,420),(463,416),(464,120960977428594),(465,424),(466,58830046847058),(467,218255339896838),(470,222653386407942),(472,463901001343385614),(473,103366643654770),(474,224852409663494),(475,7464233779847474707332665858228296),(476,1058472920119394418),(478,12175328519691929477130),(479,307039356319764441765379637276),(486,856725237389422654143160631322),(488,1824012830304206920),(489,1035946675981058227),(491,311),(492,1747451636638908488),(493,1837523629186318408),(494,183623139844127),(495,68727597785180),(502,990912329042026610),(504,1769969634775760968),(505,981871590386663514),(506,124259243876466),(508,1522266157846528083),(509,34458075595187426402336840),(510,213857293385734),(511,102816485163122),(513,128649974718551),(514,102816485294194),(515,1058448728514576498),(517,216056316641286),(518,20106601902535277141803227785355059223),(523,15168397426),(524,1842155870734270487),(525,193520154026016),(526,1058472920387731570),(528,17594266632214),(529,846779545021571226),(530,37782953631507184999530530),(531,517970588104065111),(532,37783396465973088802471970),(536,64684246675877803252834334),(538,753696),(539,517973337956999210),(540,8486484121854327742506),(541,66528238952536),(551,62476251402708054862894843430483329058),(552,183625623232526),(554,119852807954519),(557,58492806448859153689008830083917529094),(558,1824026575273435208),(559,103371643899063401802555474),(560,13208413755560050876454),(562,563016481593065532),(567,1053929184693141537),(569,12765628834200420605963),(570,4243233054552609906714),(574,990912328102273181),(577,1288046537603203079),(581,68725382553625),(584,1837523629790265373),(586,1837537374155546696),(589,8389484592),(591,1058470169796796570),(592,247616118444883924500302872582),(593,990912328974418034),(597,1823983689890258959),(600,14351814606019314769930),(603,194620672491619),(604,194621209362531),(605,517972787932512298),(606,26391433527334),(607,15705358563),(608,6107537440),(615,68725382578205),(616,50583642456090),(617,8120926295),(618,563016481593196636),(620,56630755123222),(622,8486322008206566809616),(623,409845160357371918),(624,68727262240828),(625,1837523629521952844),(626,58830449360938),(627,59380809293866),(628,8388870173),(629,58830785044567),(630,8080367507011749019670),(631,63779392602162),(635,10551929453568162258958),(638,981871590386171934),(639,68727597654103),(640,127008760987814),(642,309521584107483444703006220322),(648,247723820176367641),(649,25840670990362),(651,47834259308566),(654,8389353504),(657,1288055334031802390),(659,68726658138172),(663,11142315338119445266446),(665,563008783870550058),(673,463901001410535438),(674,8633859946850014077069),(680,13557268573),(693,13724918087124272185396),(718,14315123789751604543522),(724,3514655),(725,3547451),(726,13651153631026661179442),(736,111229809129357253850562576),(745,6288294709540321106910483858055195),(751,3350823),(759,517946946456313882),(761,3547439),(770,199018785882147),(772,3547447),(775,102815746990234),(777,12550791341),(780,1693419988129865753),(784,3187015),(785,3219811),(789,3318099),(791,11437499272096421175318),(803,10551929453568162258970),(805,3514703),(811,8633923006042299809964),(813,856725237389530740534217719834),(815,3514711),(816,12550660253),(819,1612355193965133894),(820,3514715),(821,1630361895557636173),(837,3449191),(838,12323893270797368246344),(841,36271648796553706417479720),(844,3416427),(846,3481963),(847,13651153631026661310514),(848,11437373169657520209951),(849,11142297321521979711530),(850,788217906391629969),(851,14630715485),(853,3022907),(855,826975986466621510296661459014),(856,103375628089504463476801558),(858,481918149437284378),(860,3416435),(866,1035914785915191329),(867,1657453316336844830),(872,222108463186019),(874,11585037196439035723823),(878,1585353940453818398),(884,50031738748957),(890,247715023680618510),(894,1540278906014588953),(910,25840670990358),(920,129207784415402),(927,118208171557017),(935,128657558822959),(973,14020088509751536082989),(983,79172890517519),(997,103365435662481),(999,108207494967683582631239770),(1023,409860003831472150),(1025,111833681743350910123655184),(1037,196819561537571),(1041,8043600154838469697559),(1048,981884784928358430),(1049,1504330933032943630),(1050,544992183451910169),(1053,8486484160886587252763),(1057,102816283861146),(1058,396364600662482975),(1060,102816283877533),(1064,3481959),(1065,13872987458213014601758),(1071,3547423),(1073,120409074057373),(1077,10738720910),(1082,8043618185727237677083),(1085,1058472916629209118),(1086,8634112156672665083962),(1088,14020088512500382261301),(1090,118210050654367),(1091,8634112154473641828406),(1093,91277847448039477437923375),(1094,968361891486441614),(1097,3514721),(1099,3449143),(1107,3481903),(1108,103371644061172647422779414),(1109,3449175),(1114,117659958714422),(1116,3416445),(1120,120407261962393),(1121,102815075917977),(1125,120411020517526),(1128,120410952958111),(1129,3383631),(1132,111061144649821),(1133,3416411),(1140,1612355193964904486),(1142,8633787858466026315806),(1156,128657559052442),(1157,3449203),(1160,8486484158686758821927),(1165,3652689537967054733318),(1167,86869271273502),(1176,5829855740959857762334),(1177,124806650757288),(1178,1711436585663037469),(1179,96216797241383),(1183,120960977617083),(1185,117660227149882),(1192,1711436585058926652),(1195,202318528995376),(1198,120410617782426),(1203,101166882226237),(1206,102815948423322),(1217,14020088512500852416604),(1220,986391685037965471),(1230,119854821253149),(1231,202317388111945),(1245,127005338452137),(1249,819723859510845494),(1250,12987232994301338918942),(1259,846817485871673480282282582086),(1264,129207784677578),(1265,10201276503),(1268,127008761258150),(1271,202318528995432),(1272,118761684885527),(1273,104576695600647841765384221),(1276,3383355),(1277,972895731106177177),(1284,1693419988130259000),(1285,990912325283471514),(1298,711647909250457630),(1299,129205167038618),(1300,202318528970829),(1305,1585355589789130782),(1310,534855083523247076908274466960),(1311,12617998506),(1313,120410617364555),(1324,15436054633),(1326,1058470170803519662),(1328,193522435842080),(1332,13651153627726985224245),(1333,14020088512500852293692),(1339,14564376781),(1340,103916399476766),(1341,1040418382992457758),(1343,59380607942688),(1344,193522167373856),(1348,12618090910408166268950),(1349,202318260527152),(1354,120410080772283),(1359,1053929182612791326),(1369,193524516184096),(1371,12214255646),(1373,9664847919),(1377,1058448728716075162),(1378,96218408689806),(1381,14020088505352482938909),(1382,1558304301117038618),(1387,1040428282691272873),(1390,94909310897861870102708271),(1393,86871888756769),(1397,819741997224288271),(1402,126458267320470),(1407,1040455772025569454),(1411,11437499272096421175334),(1413,1058470171944501402),(1414,1058470169796755610),(1416,120410684514446),(1424,86871082655759),(1425,183625354764302),(1428,12617969311018801094687),(1429,986391134678106271),(1438,102815008759950),(1446,128657559011482),(1449,14631010397),(1454,102264782659642),(1459,224308023312483),(1462,118208238706845),(1466,981868291314917409),(1467,119857371389982),(1471,128657558601887),(1475,13355929156955920621615),(1478,14362542169),(1483,1040455770481934478),(1487,86871619870750),(1488,115459191160925),(1491,86871888592929),(1498,963870386016215063),(1499,8043744286519219970071),(1502,8633913996085943459883),(1504,126452159406151),(1506,85772108693537),(1508,247605237042488134778759692312),(1512,1035926881885814886),(1515,3473467),(1516,103365905481785),(1525,539805937133561809179447034001),(1527,13356005718149585920047),(1534,123617129618052973334986786),(1535,55616823422429918951276689),(1538,129207784399023),(1544,193522167259168),(1546,111829881506892948957519927),(1550,128657491050589),(1555,108203104088588605979025455),(1557,837756396002205711),(1569,86871888822305),(1570,981886981401468955),(1572,10201563225),(1573,10469965917),(1574,193528677466144),(1578,86871620321313),(1592,981886981669904411),(1601,842274297200484497),(1602,1504321037227180046),(1603,1504321037226139662),(1605,8117414155484147122321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570768 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d840ba81790e4d 0x6000870702da 0x23043f284890731 0x58c23781710e4e) (w 0x59420180010e8a 0xde0e28001802e 0x1cfa01fc4030fad 0x112c3eb89fb012a)) (q (w 0x10601b84451016 0x1a621089f109a1 0xfbc03ac5ad1019 0x9dc1cf86b90686) (w 0x202c01487a50f72 0xe7c35c807480ef 0x3074256407587de 0xd0c03a826f10c6))) (q (q (w 0x924338880b0002 0xb7c2be407580ee 0x114c064842900ef 0x1574267893508b2) (w 0x1b4c36180010eee 0xfbc27740798492 0x125c09e80788107 0x1e9403a8745101a)) (q (w 0xda03ac80b0052 0xdda03ac075088a 0x405e8079850e 0x1034210407580ea) (w 0x16a432584850242 0x7140308459086a 0x1f9400087f10eee 0x1e944058075010b)))) (q (q (q (w 0xfc02087610052 0x13b201fc001038a 0x164093404181e6 0xfc024872680eb) (w 0x3c1c34037806e 0xd4272403f801a 0x9dc16340498066 0x7440e682368127)) (q (w 0x2862178418813b 0x192051c61300c9 0x2ec03240c383fe 0x32628283508177) (w 0x1d5c3af84270eb1 0xa412f819881c3 0x6dc1d685dc81cf 0x15407f86f481d3))) (q (q (w 0xb7c0db85db0816 0x182413b862f058e 0x2d404940f180e6 0x250c1b187be8127) (w 0x61425641098f62 0x63411e41118142 0x22d40aa4129831e 0x4be4a181c4825b)) (q (w 0xe2098c6470cb5 0xd9c1c4413389e2 0x2014275880a826b 0x2d421041378fd2) (w 0x4f605a81428273 0x112c3bd82b31009 0x284271413f838a 0x50e12580648143))))) (q (q (q (q (w 0x1f920b7c0b50e39 0x304420641758256 0x1ecc3de8797030b 0x66603088930836) (w 0x1a9c24381df0f55 0x66e0308421086a 0x17f207dc44501f5 0x68e14b827b0956)) (q (w 0x179a0d5c4930959 0x3ea0dbc1fb075a 0x1840e2885f0c96 0xde41f340fb80e6) (w 0x1a0c1d6845d00b2 0xfbc1d5854d096e 0x140c240847908f6 0x49c0d584e28373))) (q (q (w 0x92421080590ce2 0x2d40ddc345038a 0x1fe43bd87a91026 0x132426585368393) (w 0xf6c22984ae83b7 0x1f20eec1ab1822 0x2ff42be8b07039e 0x1e6c09181dd0bbe)) (q (w 0x54203ec2770aba 0xd5c0b241cf8166 0x106020842083c3 0x1d61a280750841) (w 0x78e03a80b30769 0x59422580b50081 0x7a6251816483cf 0x40c10c87df0b39)))) (q (q (q (w 0x7fe02a814e83e7 0x1aa42298459076d 0x81e1248435038a 0x40c0cd420d8f66) (w 0x7c4294850a8337 0xbfc1568478842b 0x157426a858d0902 0x484256421d81e6)) (q (w 0x29c05a81e08447 0x4f609e816483c3 0x12b4222848107d9 0x11140344227895e) (w 0x1632034c48706c6 0x12c211bc4cd0996 0xed401d424788e6 0x16a40a9848300aa))) (q (q (w 0x1aac0ed403b8cbe 0x1ec428e87be82a7 0x73e02c81ce84bb 0x8041c1810107f9) (w 0x71407784350b52 0x1db43db87b900c2 0x321c0a840ef8f66 0x19c4469867d10be)) (q (w 0xacc08881c48203 0x19c43d987b706fe 0x74030864b0492 0x1df200ec39b0d16) (w 0x63c0c987770a66 0x6ec0d580a08223 0x1e5c3b587ab02aa 0x192c12486710f3e)))))) (q (q (q (q (q (w 0x63407440a180c2 0x7743f540e9839a 0x1dc412480750ce2 0x1ffc3f487ff0fbe) (w 0x49c0ff419384ba 0x1f7c3f581dd03c6 0x19c40cd87e90ee2 0x6ee03085a90492)) (q (w 0x7360c980b30052 0x6663b681990f61 0x64e0148193039a 0x64c3ce819b0f2d) (w 0x1c0403e41938052 0x99c0fd87af02d2 0x11c1d3824b0bca 0x63c0f58211005e))) (q (q (w 0x50418685ef029e 0x1b4c36186710166 0x225c03085a913f2 0x321203ec0650736) (w 0x5a614380610c96 0x29c26b807d0296 0x105424c407d81f6 0x54c09581c5095a)) (q (w 0x18fc336821b077a 0x2a407b812701fe 0x1f402d81290a26 0x1cc33885a90be6) (w 0x2cc23489f900c2 0x15422d814e80fb 0x1ecc3df81dd076a 0x16a43258c110eda)))) (q (q (q (w 0x2cc12480610ce2 0x59403e80f78f7a 0x6d203ec193016a 0x69c0c6824d01e2) (w 0x13c02c8065058e 0xd1438e8897008e 0x13e26b82770736 0x1641da81dd0f7d)) (q (w 0x9241a2867100aa 0x13c3de876d0f66 0x29c03c404f80fa 0x2d40b2804f0326) (w 0x93c1ad8b4c80f3 0x71422581c880fb 0x1084079807d02ca 0x250a03ec1930052))) (q (q (w 0x71407984810946 0x64c03e8421086a 0x102027c079009e 0x3a416340418896) (w 0x232a03cc2770c5e 0x4b40538029032a 0x13c014819300fb 0x1d40ee87aa81d3)) (q (w 0x1ea4124867101d2 0x13c3b587970f3e 0x3b4096404f8052 0x13941da8b6680eb) (w 0xe7c34c81f50c0a 0x1fac2ae87e881d3 0x29dc1b740f18a92 0x4b61b9835281f7))))) (q (q (q (q (w 0x157417082cd0c31 0x208c3f4871f0fd6 0xc1c25b80ac82a7 0x17cc1cd890b0472) (w 0x90c1ac40ad80e6 0x15220c9c251045e 0xc1c05684b7053a 0x6a409386850326)) (q (w 0xb5c1108093035e 0x225c48585f30b56 0xe6c0398395028a 0x135c0a08277019a) (w 0xa401580b502c6 0x2b6027801702ca 0xe0459483c90941 0x197c422839906ea))) (q (q (w 0x250c0cac03500c2 0x66e030864b07d2 0x1ecc3b68c2b019a 0xac05a8141015a) (w 0x13c00b81650052 0x94259869e815b 0x98c133850102ae 0xb5c04981a7048a)) (q (w 0xe5444b890b0b56 0x50413b839b00e6 0xa401580b502c6 0x322066c01702ca) (w 0x1ef44a187bf0aba 0x5c06687b30eda 0x194014804f0056 0x1a1406f40ad815a)))) (q (q (q (w 0xbec09381ed075a 0x9dc2f786d5054a 0x1cc2d5839b1216 0xc02064c1af031a) (w 0x64c064809f028a 0x1cc2d585f302c6 0x9dc05a839505ae 0x5941cd88970126)) (q (w 0x27e014802b002e 0x31c411087df02e9 0x59405a81450206 0xb5c35040c9802e) (w 0xa4064802a819b 0x37e08181a08193 0xebc265844707b1 0xfbc5c383751652))) (q (q (w 0x194c23f84b90d62 0x86409383ab0d0a 0x88429781af01d2 0x2d4079814501fe) (w 0x17cc030865f0002 0x5941cf869900e6 0x2d42918469002e 0x5c0b280610b52)) (q (w 0xac03280ad09ae 0x148a074c029009e 0x1842d480e90192 0x594014802b016a) (w 0x326032804f002e 0x1941ee837315fd 0x9b401480610c96 0x912064c0ad0192))))))) (q (q (q (q (q (q (w 0xe5416382d7034e 0x1cc2d5839b112e 0x2ca4223823a81d3 0x132c23f83ef0a2e) (w 0x143c28583ab075e 0x197c05a81910606 0x3cc1cf869900c2 0x255c012417581fe)) (q (w 0x5d20c9c25104ce 0x59400084170966 0x259a0bac02b002e 0xb1416981a185ae) (w 0x93412581a703d6 0x2d40b186f5008e 0x1cc2d5839b112e 0xa4015801702ca))) (q (q (w 0x2d40ba80e88353 0x1aa40c981a902c6 0xac00b81650492 0x40a080ad0052) (w 0x6520bac04f0192 0x5d43ef83e908aa 0x6440d481450206 0x1aa4325819301d2)) (q (w 0x504000824900c2 0xa401580b502c6 0x324027801702ca 0x2ca40758b8c8193) (w 0xee41f780910116 0xb1c162826f05ae 0x1841cd865f112e 0x32407d841d034e)))) (q (q (q (w 0xa401580b502c6 0x2b4027801702ca 0x5c0cd81648117 0x1db43d980290056) (w 0x30ac37a804f0116 0x594014802b016a 0x1940458141002e 0xfbc02540c9809e)) (q (w 0x250c01c8b290aee 0x18432f80b50f7a 0xbb2025c01702ca 0x1ee402584e10342) (w 0x99c014802b02c6 0x250c3de87bf015a 0x22c0b686f90192 0x1ec2025c04f002e))) (q (q (w 0x12c136841709fe 0x59404587bf0f7a 0x12e056804f002e 0x1e945de85330f55) (w 0x48c403404f910e 0x174c0c681b10fda 0x7d4027827708ea 0x1cc2f9839b112e)) (q (w 0x13e014804b006e 0xac04f81b10125 0x22e014801702ca 0x13c06980a102c9) (w 0xa402584bf00ca 0x1fb40958806813f 0x35411b87fc815b 0x95412982c705fe))))) (q (q (q (q (w 0x444056888b0362 0x924369803701fe 0x1cc2f9839b112e 0x13dc02b8647016a) (w 0x32603280610b52 0x35612a825301a9 0x34c0b280c9013d 0x12c25f8065009e)) (q (w 0xec411080ac813f 0x2f6416240c983ea 0x2b444581b104a2 0x31435a8191063a) (w 0xe6c44b80c9028a 0xac0b180730be6 0x32601580b50052 0xa40698165013e))) (q (q (w 0x13c01b804b097e 0x68c35a409f80ca 0x1dac0a08081018a 0x13c01b802910ea) (w 0x4aa027c09f00ca 0x40c63887710fbe 0x132426384da8103 0xe6c34580ad01aa)) (q (w 0x14c0fa84bd0322 0x3140a780b3057a 0x1842d480810842 0x19401b804b009e) (w 0x3240b2404f813e 0xa4032804f002e 0x1ea2027c0370096 0x1e8c01b89ef09e2)))) (q (q (q (w 0x12c12486a90052 0xbe2040c0290f56 0x15241a3829f09ea 0xe6c485868b04ea) (w 0x27e05380730b56 0x201c290821d1009 0x242c12486d30096 0x104c1fc40ad8736)) (q (w 0x12d4062c54d0a92 0x2cc0938653015a 0x40c1cd890b016a 0x10da056c11104ee) (w 0x1524112852503e2 0x341d68079096a 0x2b41a2862f058e 0x242c44b822d0222))) (q (q (w 0x1e613b80ff0736 0xaca056c04b1009 0x2b405a81030222 0x34c0b280b50082) (w 0x13c01b84bf00f2 0x12b2020c04b0102 0x9243388079892a 0x23a462240ad8fbe)) (q (w 0x2cc0d98345001e 0x14844cf80ad024e 0x10441d8c710ee2 0x92435480370206) (w 0x12c040839b0d16 0x157427d80768083 0x201c18f859d100a 0x193c06284b50fda)))))) (q (q (q (q (q (w 0x63c0fb83fd000e 0x17bc13b830d0422 0x924361846901a6 0x1e0b2839b1216) (w 0x1de3f18069100d 0x11140d686a70699 0x133414f809f0b3a 0x8440fb85490962)) (q (w 0x17bc13b830d096a 0x2cc1cd890b0d16 0xed403c409f8842 0xc4017850c80f3) (w 0x1a44cf87df00f2 0x92435486710a42 0x16a40a7839f0d32 0x91c1ec403180c2))) (q (q (w 0x71422c845307f6 0x1fac3fe84c11026 0xdc088809f0062 0x1842d486470cd2) (w 0x1c03b84210166 0x191c21081650166 0x16a401b84bf0082 0x1e025808100c2)) (q (w 0x87413780e51651 0x99c40280e90896 0x1f8c40387050a42 0x5b40b18037097e) (w 0xac0b280b5009e 0x18432f82490da6 0x1c00b839b1216 0x106081804b0052)))) (q (q (q (w 0x11fc0f883ab0975 0x15240c683ef047e 0x9dc25a80930a9a 0xa4015801702ca) (w 0x6a040c0ff01e6 0xc7c2b5401b802e 0x112c35f801f0a4e 0x211431584a7088e)) (q (w 0x59405a801b0d62 0x40c030865f0056 0xe6c44b890b0102 0x1c200dc029002e) (w 0x5940ce8b2905a2 0x6c014802b002e 0x197c01b84bf0102 0xe6c485889700c2))) (q (q (w 0x104079804b000e 0x31c40998c448037 0x594020801b00e3 0x6a200dc007002e) (w 0x24a020c70504ce 0xe6c44b830d126e 0x20605a86f5008e 0x94413385c10e15)) (q (w 0x10412486a90352 0x13c003801b02da 0x6e425640078096 0x1fb407f80f304ee) (w 0x192c12486710eea 0x201c1cd890b00c2 0x201411381e68037 0xa43d182490ce2))))) (q (q (q (q (w 0xa43d1801b0096 0x6e003804b1076 0x184325814b07d1 0x2a2c3d740418756) (w 0x11c0d38233158a 0x1aa40208345058e 0x9dc1cd889713f2 0xafc0798b0b0036)) (q (w 0x15ea020c0070096 0x157405e83ef0382 0x31140a984f10b5a 0x242c4fc86c30036) (w 0x31c413b80290736 0x1e2027c1030082 0x13dc0498449001a 0x1f7c0278165038a))) (q (q (w 0x40c0208c710ee2 0x16a44fc867101fe 0x361cd889700c2 0x1641f2838f00f1) (w 0x2c2c1d5815507d2 0x1e7c3b588750f56 0x184338864b001a 0x12c01482bf13f2)) (q (w 0x3607f80f3000e 0x10625184810869 0x1040b280b5027d 0x3c47440418096) (w 0x1a2c05981b3068a 0x10462281bb0736 0x3400d810301e6 0x1d443a400f8052)))) (q (q (q (w 0x36014800d001e 0x63c0178211036d 0x3e00585ef061a 0xb8c22c83f1016d) (w 0x15ec5048a2908a6 0x1e7c3d489c309e2 0xc8405080290ed6 0xb2c3d581eb028e)) (q (w 0x1b0c35482bf01ce 0x3c3d1800b13f2 0x108403085a9029e 0x140c116800d0096) (w 0x2bd2007c029000e 0x1084053813d049e 0x340258029001e 0x1a43d5400f800e))) (q (q (w 0x2c00781ba8037 0x108403085a9029e 0x592005c00d0052 0x1ea412c80290036) (w 0x34014800b0f3a 0x20c04c400b801e 0x7b40e8891b053a 0x6c41d88543160e)) (q (w 0x1a1432980c5096e 0x3fc0a58129024e 0x1cc2f9890b0a06 0x1c7405a80b308d2) (w 0xe6c44b8277000e 0x194289800b00ca 0x1cc41ac400d8016 0xb5c0c5854304a2)))))))) (q (q (q (q (q (q (q (w 0x1bfc0a5882303d6 0x13416385d3160e 0xa4081883b1222 0x17cc1cd889700ca) (w 0x9dc02582bf00e6 0x194003800d0a26 0x354351400d8016 0x78438e400f8606)) (q (w 0x311200dc51301e6 0x95416081f305b6 0xec42a1830303da 0xe6c44b814b0166) (w 0xa402589111076 0x3a017c1030ee2 0xbc1a282c700ae 0x3fc41d89110fbe))) (q (q (w 0xe6c44b80290206 0x144c02580730be6 0x2c032800d0036 0x2bac03584ac801b) (w 0x1940a080f310ea 0x6e22c81c4801f 0x19c4325800f0a25 0xa403289f900c2)) (q (w 0x38a005c00d0016 0x2b8c10581a50086 0x58c131826706ca 0xa4015816301d2) (w 0x3cc040400d81ce 0x2d40a081bf001a 0x5ac0b6801702ca 0xa40158277057e)))) (q (q (q (w 0x1941eb808a801b 0x6541f4400d801a 0x1fb43ba88050896 0x5c5918164801f) (w 0x59400780610c96 0x5c030864b0056 0x8ea007c1450052 0x10cc40384110926)) (q (w 0x112c1cc8055108a 0x2d43f68775100a 0x18432f802b02ca 0xea017c029002e) (w 0x59405a877b06fe 0x184014802b002e 0x18432f802f00da 0x5c0b280b50dea))) (q (q (w 0x3c01dc0290056 0x12c005800d08d2 0x2d40434007800e 0x3a413380de801b) (w 0x9dc04580650102 0xac0b280b502c6 0x5c1cd8897000e 0x20ea007c0290016)) (q (w 0x5c003816500e2 0x412003c04b0016 0x5943bd87f90906 0x1b403085a9002e) (w 0x18432f803b005e 0x5c0b280b50dea 0xb12017c0290056 0x7ac0d381470342))))) (q (q (q (q (w 0xe6c44b824b049a 0x5c09981648077 0x3c003802e8083 0x1242003c00b0096) (w 0x12b408383eb071e 0x19c43d980ef038a 0x52c030864b0492 0x1243cb80b3076a)) (q (w 0x2e3b687b910fa 0xeac272807b0a11 0x12b43d8848108f6 0x1a64124867101de) (w 0xd1401f887d073e 0x12c00387b70f72 0x1ee443e80490016 0x8b4003804b0052))) (q (q (w 0x740f4400b81e6 0x12b411184810f62 0x19c43b687b3038a 0x18432585a90492) (w 0x1c025800b01e6 0xf6460887bc8017 0x15420a866b0962 0x1db43d981c5095a)) (q (w 0x1a6412486710f72 0x1842d4814f073e 0xa43cb800b0842 0x3e003804b10fa) (w 0x3c00ec0d30331 0x2c210864702ca 0x1842d484bf0f2e 0x2e003804b0052)))) (q (q (q (w 0x1a2c3dc84610f79 0xa43cb81b10736 0x592007c04b0f6e 0x12c25f80b5003a) (w 0x19400780290f2e 0x9f200ec0070016 0xb1402b8053052a 0x3c00e8345058e)) (q (w 0x1edc00580650362 0xa41cd88970f2e 0x1efa005c0070096 0x12c3db87bd0082) (w 0x7f2005c0070016 0x150c019820f075a 0x3e059814b0762 0xed43de81dd0419))) (q (q (w 0xa407b8796803b 0xd41f4402f800e 0x72019c055029e 0x10841a2802d039e) (w 0x1edc3b687b3005e 0x19c400585030f2e 0x1c03085a90492 0x1362005c04b0052)) (q (w 0x5c0b280b51286 0x1e5c02587b70016 0xea003c0070052 0x109429b400b84ce) (w 0x13c416d82df003b 0x1d9c3b288531822 0x1aa43618435082a 0x1d7c4fc81c50ce2)))))) (q (q (q (q (q (w 0xb6003874d0ea6 0x12b41bf81db0d5d 0x712017c449088e 0x23444608035971a) (w 0x20c2016c02d0077 0x10e003803f8052 0x2d4a025cb5d0389 0x14e21a804f96da)) (q (w 0x15601680438086 0x15e25682590d4d 0x1660b280611126 0x1522016c02d00aa) (w 0x1d9c48f845d0da2 0xe6c00d84351216 0x1d6c3a9876504ee 0x140c01d84d7000e))) (q (q (w 0x23045c6403b805a 0x1a60608c4c80ab 0x19c2021c03b0085 0x594084805713f2) (w 0x3c201dc03b0086 0xa32021c277182a 0x3cc5a9873d0646 0x1fac063815b0576)) (q (w 0x10241a1406b8fd2 0xf44207834c80e3 0x152425b868308ba 0x1d94608891f0b5a) (w 0x6ac1cd890b0eb6 0x1d603088930ece 0x12c22880471119 0x14c0b240798f62)))) (q (q (q (w 0x45c39f405380ae 0x1d4c025812f00f2 0x1884346404b800e 0x192c3ac827f0402) (w 0x2e7c038875b00c2 0x714256801b088a 0x135c03088930eca 0x2b3403540718856)) (q (w 0x1a40ad80f3009e 0x19a4003807111a2 0xb402582771126 0xec01b80610c96) (w 0xb1c0d3834080d3 0x4440e281db0426 0x1cc30480610c96 0x59425682490d52))) (q (q (w 0xdc025827700d2 0x184449864b04f2 0x1d62016c02d0076 0x224c2438165044e) (w 0x18421a820704b2 0x140c53d875f0eb6 0xbc0b2403b800e 0xec3b2402f844e)) (q (w 0x89a01dc007005a 0x12b2025c0611126 0x9640b2804b009e 0x184449803b005a) (w 0x1ba4017899c8097 0x924354864b0a06 0x18444984ad0f7a 0x1d2418486a6805f))))) (q (q (q (q (w 0x20142568481005e 0x224c016804b038a 0x2441dc402f80c2 0x12e092815b011e) (w 0xb601d802d005e 0x1174440879b032d 0x12b429084fb0aea 0x1d9c36381c51822)) (q (w 0x1d6c3a687530eca 0x1b4c35480611126 0x1a4c4eb402f8492 0x126c0d5810d03a6) (w 0x111c0ce8c4b13de 0x224c32f81c504b2 0x120412486a900c2 0xbc4688165095a))) (q (q (w 0xdc00380611126 0x224c029403b805a 0xdc0038061005e 0x1e72016c02d0076) (w 0x1c55b402f8a3a 0xb6014802d0077 0x2b2a01dc0290075 0x27143b3404f892e)) (q (w 0x7140308893005a 0x13a46244053800e 0x6040e2828900d3 0xb6016805302fa) (w 0xb52029c0690389 0x1a63888765173e 0x1ae39682af0fd5 0x15341f78a4309c9)))) (q (q (q (w 0x1bfa038c39b1216 0x1e638686ef01fa 0x19203dc26700c9 0x9340324081840a) (w 0x21e13180648107 0x19202ec05d00c9 0x994032408b837a 0x27e1168a5c8127)) (q (w 0x192050c22d15fd 0x90403240ad95ae 0x2f619e8064816f 0x1512060c22d0411) (w 0x1a9403240c5845a 0x3265618064818f 0x195a06ac49f00c9 0x5ec03240df845a))) (q (q (w 0x32e065806481c7 0x192072c22900c9 0x101c03240e983ca 0x3be602806481d7) (w 0x192078c17f00c9 0x70c03240f7838e 0x3f65cb806481f7 0x19207fc1d700c9)) (q (w 0x26ec0324103842e 0x39e0738064820b 0x592005c00b00c9 0x1043b34065802e) (w 0x4463b281098ebe 0x21aa08bc02d000e 0x58c5918123808e 0x496030864b00ca))))))) (q (q (q (q (q (q (w 0x1d0c093c10d1415 0x112c1cc8481092e 0x201a095c805100e 0x4be40287e309fe) (w 0xdfc37e88e90e55 0x1941cd88ab0d16 0x49401641338362 0x58c0958125822e)) (q (w 0x45e08b802d00ca 0x19408b8125025d 0x5e45a94117805a 0x2a095c4d3024b) (w 0x174079815f014e 0x1043f1400b818e 0x113414c405d89fe 0x2e345ba84a8825f))) (q (q (w 0x12dc13b869e827b 0x12e209fc4d714f6 0x65c10a879b123e 0x1a0c09f85211102) (w 0x13ec369890b08ba 0x9241cd869d09f2 0x135c1cc8bd70072 0x112c3b3875b0e9a)) (q (w 0x1c3a980650eca 0xa2209fc117005a 0x49e2408497024e 0x4fc0b187bf0732) (w 0x50601680171286 0x1efc0a082c90f61 0x50601680171286 0x67421983130731)))) (q (q (q (w 0x15602a8398828b 0xe6c4558145024e 0x58c086815b014e 0xe62086c065002e) (w 0x125c02a4127971a 0x58c0868289014a 0x15609f802d002e 0x9b4058812d0df9)) (q (w 0xd52035c06b0e5a 0x2c637f870b067e 0x6741cc812500d5 0x172a035c8ab1026) (w 0x10c0bb84b70c46 0xf02086c065025e 0x9b404f80a1026a 0xa4031800b021a))) (q (q (w 0x135c00b8163000e 0x4f2003c39b1216 0x45c00b800702f2 0x19c401b8141027e) (w 0x47402a802d0492 0x12cc021826c800f 0x32c0f5823c8087 0x147c05c80b10a32)) (q (w 0xc8c02781270b1e 0xa245a9804702e6 0xd0400381a710d6 0x17cc485806b0086) (w 0x924039839b0da6 0xb4032801702c6 0x1540a0813f022e 0x48c4194007806e))))) (q (q (q (q (w 0x2fba021c0610c96 0x1bf41b980a10966 0x2c0bc8b8d05ea 0x1a641cd88ab0052) (w 0x1942818043073e 0x4f2021c163002e 0x45c0218179002e 0x9243388141027e)) (q (w 0x10e0168055000e 0x1e400584d315b9 0x10c1448b5302e6 0x140c0a0813f02c6) (w 0x1cc2d582490da6 0x154003839f11b6 0x1e01d802d00ca 0x2e26684c70a91))) (q (q (w 0x262016c3f70749 0x4c53f403b849e 0xbe01787aa8027 0x10e030865f1151) (w 0x3ba027c2f7000d 0x3aa02ac007057e 0x15602a80070236 0x12b41f180f50921)) (q (w 0x12041d5847c80c7 0x201c29084d50a1a 0x9bc03884b5100a 0xe8c34e811310c6) (w 0xad4409406b800e 0x59c0724071900a 0x1d9c3be806280f3 0x139433384cb0f56)))) (q (q (q (w 0x19c425a8437056a 0x2144039885f0492 0x201a031c01b0746 0x18e031809989d2) (w 0x18c03cc07915c5 0xdc035828900e2 0x1a035c00703d6 0x1240fc409f8692)) (q (w 0x83c0118047029e 0x14f40d3801504a2 0x13c423086670d8e 0x217c12486a9096a) (w 0x13c1d1885100e6 0x1a00ac0630132 0x54067402380f2 0xdc04f82890046))) (q (q (w 0x15403582490ce2 0x1ae15a87668093 0x1a03cc285000d 0xcb4003409984b6) (w 0x2c610180068143 0x1a040c081000d 0x46c00340b984e2 0x33e08980068197)) (q (w 0x1a072c119000d 0x45400340f58216 0x43619880068217 0x1a087c10f000d) (w 0xc5c00341138632 0x45e18d8006822b 0x1a061c0c3000d 0xc440034119861e)))))) (q (q (q (q (q (w 0x48e46180068237 0x1a092c849000d 0x24fc003412d944e 0x4f651f8006826b) (w 0x1a09fcb0d000d 0x2cf400341418846 0x51e1948006828b 0x1a0a5c96d000d)) (q (w 0x221400340b7816e 0x556153800682a7 0x1a0afca95000d 0xe84003417394f2) (w 0x41e027810682eb 0x1a0bbcc83000d 0x2fc003417b83b2 0x5f61d98006817f))) (q (q (w 0x1a0bfc1cb000d 0x11f4003418d8cc2 0x3260648006831f 0x1a06ac0d5000d) (w 0x210c00341918c1e 0x37e06f80068327 0x1a071c0e3000d 0x1d3c00340bb8176)) (q (w 0x6661998006832b 0x1a051c0a3000d 0xfd4003419b9312 0x68e1ff80068343) (w 0x1a0d4c405000d 0x3bc00340eb81d6 0x3c6078800681df 0x1a0d5c863000d)))) (q (q (q (w 0x3dc00340118022 0x6b6151800681ef 0x1a07dc0fb000d 0x8d400341af9656) (w 0x3fe07f80068367 0x3a003c103000d 0x12040ba400f809e 0x1241248671095a)) (q (w 0x112c0bf8748809f 0x694172808713c6 0x30c5a681a307de 0x40c06782888207) (w 0x474011410380ca 0x6d41488102836b 0x126024804f00aa 0x2e9c3a480410e85))) (q (q (w 0x13c024809f036a 0xb3c40240498052 0xb9445a844b0eca 0x114c07c404f82ca) (w 0x1df43f587fd08b2 0x2d4c1448a6b069a 0x1b4c18e8173021a 0xbcc0d240558492)) (q (w 0xad43d540f985e2 0xa0c40341038f46 0x114c1e58521077e 0x714256801b0872) (w 0x1a7412486710016 0x1c41cd890b0746 0x61e0c38c4c8037 0x43400d826f0229))))) (q (q (q (q (w 0x6e03880630512 0xfdc0708bb70085 0x5c032804f0896 0xdc038801b0087) (w 0xafc07780610cbe 0xa2200dc04903d6 0x3bc00a80638322 0xdc02180f7057e)) (q (w 0xafc07780610cbe 0x56024801b01ee 0x5402b81a102c9 0x2041248671097e) (w 0x5fc144401b8092 0x8c40364043810e 0x1b603280170d8a 0x30c0d180430349))) (q (q (w 0x1940da813700da 0x204030865f0036 0x10d200ac0150092 0x1240c8801b96a6) (w 0x6d40314071802a 0x3c200ac01500e2 0x217c01f814f008e 0x54079804900e6)) (q (w 0x1fac0ef82e880e3 0x19a4278881b0062 0x2cc1d1885100c2 0xc440940e18842) (w 0x108405980e10ef6 0xc4042880a8063 0xbc02b816500ee 0x1c41248671007e)))) (q (q (q (w 0x5600a80f30092 0xafc1fb80b70f9d 0x24cc021806c8063 0x39c07881a901f6) (w 0xc40da8081016e 0x2144030865f009e 0xc600b80650746 0x112c422805d1781)) (q (w 0xc409b810900ca 0x12400a802b00ca 0x12b400c8120802b 0x19c4039885f038a) (w 0x1a74030864b0492 0x92435481db0746 0xc615f80b68033 0x35200ac0290029))) (q (q (w 0x5e422f404381ca 0x19c407d8ab30896 0x9241f78b111156 0x3940b28b4d0736) (w 0x5415f80ff0086 0x1240b18b7e8093 0x10e00a82bf0086 0x10c024c0ff00b1)) (q (w 0x48c17a404f802a 0x58c0b2802b025e 0x129c016405781fe 0x40b2805708aa) (w 0x10c07f8031009e 0xa3c16c4001802a 0x39407584bf05a2 0x124016c001002a))))))))) (q (q (q (q (q (q (q (w 0x4ac5e24031802a 0x57407d80b9024a 0x407f8165018e 0x540188163005a) (w 0x601480150216 0x208a00ac0811211 0x1842d4815109be 0x1d7c0358760805b)) (q (w 0x1d6454f84e68063 0x1e92021c7610ece 0x35c3d540498206 0x20a027c7a90f4a) (w 0x13dc0458087008e 0x2840b9804f034a 0xa2202bc31d0186 0x3ea035c1b50326))) (q (q (w 0x22c00a80fd00aa 0x28402b81a502ca 0xdc00082790186 0x32403085a9022a) (w 0x2364256401580d6 0x18427288930756 0xa2401b84b3036a 0x3240d18193069e)) (q (w 0x5608b81eb002a 0xb41af8c8b0511 0x17c1a287cb0462 0x22c0438083008e) (w 0x23c5a681a50086 0x7ac04b808900f2 0x5408c80c30102 0xbac1ac402d8002)))) (q (q (q (w 0x1e40d2808b010e 0x10e08c80c30002 0x58c02182790171 0x5600a8081005a) (w 0x6b4016c0a30349 0x2d4a021c001020a 0x10a02ac4ad030e 0x8ac0ba4015802a)) (q (w 0x4e43d44057851e 0x32c00a406b8eca 0x254143843c80db 0xf32038c015011a) (w 0x1b403881650262 0x3cc03085a90cd2 0x5da03bc081002a 0x1c7c37f80f900f6))) (q (q (w 0x5b40b581490512 0x1bd403280c3036a 0x19a406583cd016a 0x19401580610cbe) (w 0x20400a80f300ee 0x594540806a80ef 0x1c4030889301e6 0x8c144406b802a)) (q (w 0x5408d817c8047 0x1ae03b806b0046 0x2b4049805f0175 0x28c050893280bf) (w 0x1ac02f806d016e 0x28f202fc0e30002 0x31340e282f1088a 0x224c03d80bd00aa))))) (q (q (q (q (w 0x50c07480a700c2 0x4c40a78165008e 0x5407980010842 0x16a4036827900d6) (w 0x11e02f80610cd2 0x1d9c177810f0e5d 0x1b402387610eb2 0x11e00a80f300be)) (q (w 0x54023810f0045 0x4140d4802c802b 0xa403580150002 0x1cbc2468280802b) (w 0x52011c7670eb2 0x1544269402d831a 0x20c07d837d078a 0x1c0d2808b010e))) (q (q (w 0x59400080810186 0x10c016801501fe 0x67c00381a2805b 0x42c00a8001005a) (w 0xe5c26e4001802a 0x2c84028823d144a 0x1fa2003c3a3114e 0x5642364015829a)) (q (w 0x107c1f983ab07a6 0x2fac24089e106f6 0x19a415f81891916 0x2c40d287cb00c2) (w 0xfca016c1150112 0x2d4c621835d0006 0x184449802d0512 0xe05881a50f96)))) (q (q (q (w 0xb61d5809b0089 0x192c016818b00a5 0x6a016c28900c2 0x5cc0b3802d1616) (w 0x49a016c289057e 0x6cc04b848115ea 0x6240bf81930332 0x2c40d2826b021a)) (q (w 0x14a021c1eb000e 0x5cc01681670042 0xa24000800704d6 0x10c0f580b1034a) (w 0x10fc01a40218002 0x129420f83690716 0xc621813512ba 0x2c40d287cb0086))) (q (q (w 0x25c0cc81eb000e 0xe0008021022a 0x200440385210871 0xc40ca805b0762) (w 0x7ac00080030092 0xc15f813e8007 0xbcc0c58bfe800f 0x35c05787e48043)) (q (w 0x2014026870a805b 0x296461340438eca 0xb4022c807101a 0x11602287aa805b) (w 0x434027802d0085 0x10e1d18851063a 0x84027802d0029 0xc740ca8089011e)))))) (q (q (q (q (q (w 0x52c09e8117034a 0x214403085a90322 0x65402140158746 0x40038015027a) (w 0x3c0a740038006 0x1842d48129068a 0x1e02d83a3114e 0x344129852d0a75)) (q (w 0x225c12486a90aba 0x20141cd890b0016 0x1c005c775100e 0x62c034400f8526) (w 0x1a8c1288a2506b2 0x9bc007875f0ece 0x6b40aa811503d6 0xe8c45380030142))) (q (q (w 0x2f22007c5030002 0x14dc295852d05c6 0x13c4504843b013a 0x1e7c3b587a91386) (w 0xa4c0d681eb0f56 0x229c12486c30d52 0xc00787a30746 0xad401b400f8002)) (q (w 0x860f581ac802b 0xe8c4288045002a 0xeac23d8438802b 0x14841d1869d0a1a) (w 0x201c40089830902 0x201401082490da6 0xc000800f002a 0x560d884bc801f)))) (q (q (q (w 0x861d188a70471 0x9bc12880150015 0x2840aa811506b2 0x6b40f585030526) (w 0x3c01581630006 0x3040d6400b8002 0x40058003033e 0x2e28987508007)) (q (w 0x3e000807f0005 0x10ec1c784530039 0x214c27888e905be 0x1d9c0d88765123e) (w 0x3c3a6875f0ea2 0xe8c35486c310a2 0x7614980010492 0x1f2c3b2893110a5))) (q (q (w 0x2c400a81a5144a 0x1b0c3af81eb0236 0x5cc09e40158492 0x740078751002a) (w 0x12b200ac0030002 0xe44030889308ba 0x7bc0cb81b1070e 0x23b4534875b0062)) (q (w 0x1d341cd890b0ece 0x21443b08c2709ea 0x3c3af80150746 0xc079800b0002) (w 0x29c0b4400b8002 0xd1405a8165068a 0xe3413781aa801f 0x3c00ac03f00ea))))) (q (q (q (q (w 0x16c005850309ae 0x135c00a400f8002 0x2e007800b0a06 0x3e00281950001) (w 0x5609d80c50225 0x13a400c8033020d 0x4a4030864b0b52 0xd1405980730be6)) (q (w 0x403085a9029e 0x2c000805b001e 0x6613f83e8801f 0xfa41c683ab031d) (w 0x1204030864b0032 0x2c3b0891f003e 0x6ca005c00f0ece 0x4340c48019819e))) (q (q (w 0x12b401f838d0902 0x2c59080611126 0x2a22005c001001e 0x1cba007c7eb033a) (w 0x1a449a8a330032 0x1f4017401982e6 0x298200ec0010e3a 0x743a8401f8202)) (q (w 0x57a005c0290016 0xcac0d389e90a2a 0x43413781b3058e 0x58c06781ab013e) (w 0xac05a80db0056 0x2c03280730c12 0x3644f98288803b 0xb5c0bb402d80ca)))) (q (q (q (w 0x841ca880304a2 0x18c0c981eb04de 0x2d402d852301e6 0xe6c48580610b52) (w 0xb40b6811d00ca 0x197c01580b5001e 0x5c03280610cd2 0x4005801d001f)) (q (w 0x2c0078001032a 0x34032400f8002 0xc07980010056 0xe014800b001e) (w 0x2ddc247844f0031 0xe6427d82db0902 0x1b0c369803906a2 0x1d3403082491126))) (q (q (w 0x247c3b380290056 0xc03287650896 0x2aec0b040038016 0x512005c0030002) (w 0xa6a006c0bf1576 0x54a007c165171a 0xd4001800b0306 0x2e0008003001a)) (q (w 0x2c07280f50035 0x122c395400b8006 0x2e3405284650e92 0x24418e8ba1001e) (w 0x40c68141001a 0xc0ad80170052 0xc085800b02c6 0x2e38e80008007))))))) (q (q (q (q (q (w 0x87c060400d8156 0x405c81af0336 0x21ec16e806e801f 0x6601480030002) (w 0xba003c0070e49 0x34003401d81da 0x1e00c80010a06 0x1c443af88350ec9)) (q (w 0xc00e8019000e 0x1c7a003c0350052 0x11140808a610076 0x1c4c001842b0026) (w 0x1e72006c00100b6 0x4c0768445003e 0xc00081d502ca 0x148400640138ed6))) (q (q (w 0xdc26b85110e5a 0xa4000806f0002 0x1484009400d800e 0x2bac38b87ab0f4a) (w 0x40038029001a 0x19c436e400d89ae 0x612006c00d0492 0x1c8439588230152)) (q (w 0x2ed4055812901a6 0xe8c0058671114e 0xa425f80030492 0x1e72005c00100b6) (w 0x1c745da80ed00ce 0x1c001800b0e2e 0x2e014800d0002 0x1d9421880d309f9)))) (q (q (q (w 0x3425f800b0ebe 0x1e0148003000e 0x12b2005cb530959 0x2c072824f1742) (w 0x9243388007031a 0x126a003c0350006 0x2e3f586ff04ae 0x36001826d0021)) (q (w 0x400681330d89 0x4600380290056 0x9ac0bb82d70729 0x37c1378099034a) (w 0xac00180010022 0x43401480170462 0x1c6218c5501ba 0x58c001804a8023))) (q (q (w 0x49a009c011000e 0x104392401996a6 0xa240b8872d0e56 0x4c0038011031a) (w 0x44001800e8027 0x63400c400f8026 0x1c00780170022 0x5940b78000800f)) (q (w 0x460018026801f 0xc05c8057028d 0x4400340138196 0x20c4017800f001a) (w 0x1d92007c0290026 0xa240b3875f0082 0x68c5e84011974e 0x192c0798b23025a))))) (q (q (q (w 0x2d400180610dea 0xac032800100b6 0x4343e581110052 0x34003800f0022) (w 0x9402e81568023 0x4c006800f00ca 0x4c00d400d8022 0x62c00a8000801f)) (q (w 0x2403f810d000e 0xfc02c80030002 0x260078013001a 0xa2408f81670045) (w 0xdc5a98ba712a2 0xe7c45c80610cd2 0x3e009800d0012 0x69413780cd02f5))) (q (q (w 0x62c00181a3022a 0x2d401e80070f96 0x1842d4802b00ca 0xa400480730c12) (w 0xe007810d0002 0x1d943b38b7707bd 0x4c00680370006 0x1428e800a8007)) (q (w 0x2c8400680370026 0xf7a002c0030002 0x940ab800b090e 0x400280370006) (w 0x48a000c013001a 0x80070302 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h48 h55 h56 h59 h61 h67 h73 h95 h96 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2570768 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4153,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1053,(R u73 Z2094 73),Z3574⟩,⟨Z404,(R u73 Z1264 73),Z2329,Z3767⟩,⟨Z633,Z1455,(R (R Z2699 u120 120) u124 124),Z3910⟩,⟨(R u96 Z809 96),(R u39 Z1764 39),(R (R Z3096 u59 59) u64 64),Z4018⟩⟩,⟨⟨Z184,(R u82 Z1108 82),(R u98 Z2157 98),Z3608⟩,⟨(R u73 Z491 73),(R u82 Z1316 82),(R (R Z2378 u112 112) u126 126),Z3809⟩,⟨Z675,Z1509,(R u56 Z2755 56),Z3932⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),Z3327,Z4043⟩⟩,⟨⟨Z293,Z1158,(R (R Z2221 u111 111) u123 123),Z3675⟩,⟨Z545,(R Z1363 u59 59),(R (R Z2538 u81 81) u97 97),Z3854⟩,⟨Z724,(R u63 Z1569 63),Z2912,Z3954⟩,⟨Z961,(R (R (R Z1900 u69 69) u97 97) u103 103),Z3462,Z4081⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z1211,Z2253,Z3733⟩,⟨Z605,Z1404,Z2623,Z3881⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2971,Z3976⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),Z3510,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4159,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1072 u69 69) u81 81),(R u73 Z2103 73),Z3579⟩,⟨(R u73 (R u65 Z440 65) 73),(R u73 Z1271 73),(R u48 Z2333 48),Z3786⟩,⟨(R u73 Z645 73),(R Z1471 u61 61),(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨(R u96 Z817 96),(R (R (R Z1794 u67 67) u97 97) u103 103),Z3197,Z4026⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1121 82),(R u98 Z2163 98),Z3632⟩,⟨Z517,(R u82 Z1328 82),(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3826⟩,⟨Z697,(R Z1521 u32 32),Z2762,Z3937⟩,⟨Z922,(R u98 Z1841 98),Z3337,(R Z4048 u124 124)⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z1177 u95 95) u119 119),(R u48 Z2228 48),Z3684⟩,⟨(R u73 Z554 73),Z1369,(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z729,(R Z1574 u32 32),(R (R Z2934 u59 59) u61 61),(R Z3959 u124 124)⟩,⟨Z970,(R u34 Z1910 34),Z3467,Z4097⟩⟩,⟨⟨(R Z376 u40 40),(R u96 Z1222 96),Z2276,Z3739⟩,⟨Z613,(R u96 Z1421 96),(R Z2643 u119 119),Z3885⟩,⟨Z782,(R u98 Z1736 98),Z2984,Z3981⟩,⟨(R u82 Z1012 82),(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),Z3525,(R Z4131 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4166 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1081 18),(R u34 Z2122 34),Z3587⟩,⟨(R u73 (R u65 Z447 65) 73),(R u73 Z1280 73),(R u48 Z2342 48),Z3794⟩,⟨(R u73 Z651 73),Z1481,Z2732,Z3919⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R (R Z3201 u61 61) u64 64),Z4031⟩⟩,⟨⟨(R u1 Z207 1),Z1134,(R (R Z2191 u47 47) u59 59),Z3639⟩,⟨Z522,Z1337,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3830⟩,⟨Z714,(R u96 Z1529 96),Z2789,Z3941⟩,⟨Z935,(R u39 Z1856 39),Z3392,Z4055⟩⟩,⟨⟨(R u39 Z310 39),Z1182,Z2233,Z3704⟩,⟨Z587,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨(R Z749 u47 47),(R u128 (R u96 Z1648 96) 128),(R (R Z2959 u123 123) u125 125),Z3964⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z3491,Z4116⟩⟩,⟨⟨Z382,Z1236,(R (R Z2300 u47 47) u61 61),Z3758⟩,⟨Z617,(R u96 Z1432 96),(R u56 Z2652 56),Z3897⟩,⟨(R u48 Z790 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3013 u124 124) u126 126),Z3997⟩,⟨Z1032,Z2065,Z3542,Z4143⟩⟩⟩,⟨⟨⟨Z146,(R u18 Z1093 18),(R u98 Z2145 98),Z3596⟩,⟨Z471,(R u18 Z1296 18),Z2354,Z3803⟩,⟨Z660,(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3924⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z3319,Z4036⟩⟩,⟨⟨Z247,(R Z1153 u55 55),(R (R Z2217 u111 111) u123 123),Z3651⟩,⟨(R u73 Z539 73),Z1344,Z2512,Z3835⟩,⟨Z720,(R u96 Z1540 96),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3947⟩,⟨Z941,(R u39 Z1868 39),Z3439,Z4060⟩⟩,⟨⟨(R u39 Z318 39),(R u56 Z1198 56),(R u48 Z2240 48),Z3718⟩,⟨Z593,Z1397,(R (R Z2615 u55 55) u59 59),Z3876⟩,⟨(R Z771 u95 95),(R u96 (R Z1653 u95 95) 96),(R (R Z2964 u123 123) u125 125),Z3971⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z3498,Z4121⟩⟩,⟨⟨Z399,(R Z1256 u9 9),(R (R Z2325 u111 111) u125 125),Z3762⟩,⟨Z622,Z1448,(R u56 Z2664 56),Z3902⟩,⟨Z804,(R u39 Z1753 39),Z3091,Z4011⟩,⟨Z1044,(R Z2086 u9 9),Z3547,(R Z4149 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4155,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1058,Z2096,Z3575⟩,⟨Z405,Z1265,(R u48 Z2330 48),Z3773⟩,⟨Z634,Z1464,Z2700,Z3911⟩,⟨(R u96 Z811 96),(R u39 Z1765 39),Z3194,Z4020⟩⟩,⟨⟨Z185,(R u82 Z1109 82),(R u98 Z2158 98),Z3612⟩,⟨Z497,(R u82 Z1319 82),(R (R Z2379 u112 112) u126 126),Z3813⟩,⟨Z677,Z1510,(R u56 Z2756 56),Z3933⟩,⟨(R u82 Z914 82),(R u98 Z1838 98),Z3328,Z4044⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1161,(R (R Z2222 u111 111) u123 123),Z3680⟩,⟨Z548,(R Z1364 u59 59),(R (R Z2539 u81 81) u97 97),Z3858⟩,⟨Z725,(R u63 Z1571 63),Z2920,Z3955⟩,⟨(R (R Z964 u67 67) u81 81),(R (R (R Z1901 u69 69) u97 97) u103 103),Z3463,Z4088⟩⟩,⟨⟨Z353,(R u96 Z1213 96),Z2258,Z3735⟩,⟨Z607,Z1410,Z2636,Z3882⟩,⟨Z777,(R u34 Z1720 34),Z2972,Z3978⟩,⟨(R u82 Z1008 82),(R u39 Z1971 39),Z3517,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4160 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1074 u69 69) u81 81),(R u73 Z2106 73),Z3582⟩,⟨(R u73 (R u65 Z441 65) 73),(R u73 Z1273 73),Z2337,Z3787⟩,⟨Z647,(R Z1472 u61 61),(R (R Z2722 u55 55) u61 61),(R Z3916 u124 124)⟩,⟨(R u96 Z820 96),(R (R (R Z1795 u67 67) u97 97) u103 103),(R (R Z3198 u61 61) u64 64),Z4027⟩⟩,⟨⟨(R u1 Z201 1),Z1126,Z2170,Z3633⟩,⟨Z518,(R u82 Z1329 82),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3827⟩,⟨Z702,(R Z1526 u32 32),(R u56 Z2767 56),(R Z3938 u124 124)⟩,⟨Z924,Z1852,Z3339,(R Z4049 u126 126)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1179 u95 95) u119 119),(R u48 Z2229 48),Z3686⟩,⟨Z557,Z1375,(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨Z735,(R u128 (R u96 Z1645 96) 128),(R (R Z2935 u59 59) u61 61),(R Z3960 u126 126)⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z3470,(R Z4099 u124 124)⟩⟩,⟨⟨(R Z377 u40 40),(R u96 Z1225 96),Z2285,Z3745⟩,⟨Z614,Z1423,(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨(R u48 Z784 48),(R u98 Z1737 98),Z2989,Z3983⟩,⟨Z1023,(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),Z3536,(R Z4132 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4167 u124 124) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1083 18),(R u34 Z2125 34),Z3589⟩,⟨(R u73 (R u65 Z449 65) 73),Z1288,(R u48 Z2343 48),Z3799⟩,⟨Z654,Z1490,Z2736,Z3920⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64),(R Z4032 u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z1135,(R (R Z2193 u47 47) u59 59),Z3641⟩,⟨Z529,Z1341,Z2488,Z3831⟩,⟨Z717,Z1532,(R (R Z2805 u120 120) u126 126),Z3943⟩,⟨Z937,Z1862,Z3397,Z4057⟩⟩,⟨⟨Z314,(R u56 Z1186 56),(R u48 Z2235 48),Z3706⟩,⟨Z588,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨(R Z750 u47 47),(R u128 (R u96 Z1650 96) 128),(R (R Z2960 u123 123) u125 125),Z3965⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z3493,Z4117⟩⟩,⟨⟨Z385,Z1239,(R (R Z2302 u47 47) u61 61),Z3759⟩,⟨Z618,(R u96 Z1437 96),(R u56 Z2653 56),Z3898⟩,⟨(R u48 Z792 48),Z1746,(R (R Z3017 u124 124) u126 126),Z4002⟩,⟨Z1037,Z2067,Z3543,Z4144⟩⟩⟩,⟨⟨⟨Z158,(R u18 Z1094 18),(R u98 Z2148 98),Z3601⟩,⟨Z472,(R u18 Z1299 18),Z2362,Z3805⟩,⟨(R u73 Z663 73),(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3926⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z3321,Z4039⟩⟩,⟨⟨Z262,(R Z1154 u55 55),(R Z2218 u111 111),Z3654⟩,⟨(R u73 Z541 73),Z1347,Z2513,Z3837⟩,⟨Z721,(R Z1551 u126 126),(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),Z3950⟩,⟨Z948,Z1872,Z3445,Z4062⟩⟩,⟨⟨(R u39 Z320 39),(R u56 Z1201 56),(R u48 Z2241 48),Z3719⟩,⟨Z594,Z1398,(R (R Z2616 u55 55) u59 59),Z3877⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2965,Z3973⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),Z3500,(R Z4122 u124 124)⟩⟩,⟨⟨Z400,(R Z1259 u9 9),(R (R Z2326 u111 111) u125 125),Z3763⟩,⟨Z627,Z1449,(R u56 Z2665 56),Z3904⟩,⟨Z805,Z1754,(R (R Z3092 u59 59) u64 64),(R Z4013 u124 124)⟩,⟨Z1046,(R Z2088 u9 9),Z3553,(R Z4150 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4156 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1064,(R u73 Z2100 73),Z3577⟩,⟨(R u73 (R u65 Z434 65) 73),(R u73 Z1267 73),(R u48 Z2331 48),Z3774⟩,⟨(R Z639 u9 9),(R Z1469 u61 61),Z2706,Z3912⟩,⟨Z814,Z1770,Z3195,Z4023⟩⟩,⟨⟨Z187,(R u82 Z1115 82),(R u98 Z2160 98),Z3613⟩,⟨Z498,(R u82 Z1323 82),(R (R Z2381 u112 112) u126 126),Z3817⟩,⟨Z680,Z1519,(R u56 Z2757 56),Z3934⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1839 98),Z3333,Z4045⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1167,Z2223,Z3682⟩,⟨(R u73 Z550 73),(R Z1366 u59 59),Z2541,Z3859⟩,⟨Z726,(R u63 Z1572 63),Z2922,Z3956⟩,⟨(R (R Z966 u67 67) u81 81),(R (R (R Z1904 u69 69) u97 97) u103 103),Z3464,Z4091⟩⟩,⟨⟨Z361,Z1214,(R (R Z2270 u112 112) u124 124),Z3737⟩,⟨Z611,Z1414,(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),Z2977,(R Z3979 u124 124)⟩,⟨(R u82 Z1009 82),(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),Z3521,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4161 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,(R u73 Z2109 73),Z3585⟩,⟨(R u73 (R u65 Z443 65) 73),Z1274,Z2339,Z3789⟩,⟨Z648,(R Z1473 u61 61),(R (R Z2724 u55 55) u61 61),(R Z3917 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R (R Z3199 u61 61) u64 64),Z4028⟩⟩,⟨⟨(R u1 Z205 1),Z1129,Z2174,Z3635⟩,⟨Z519,(R u82 Z1332 82),(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3828⟩,⟨Z703,(R u96 Z1527 96),(R u56 Z2768 56),(R Z3939 u126 126)⟩,⟨Z926,(R u39 Z1854 39),Z3341,Z4051⟩⟩,⟨⟨Z308,(R (R Z1180 u95 95) u119 119),(R u48 Z2230 48),Z3697⟩,⟨Z565,Z1381,(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R Z747 u47 47),(R u96 Z1646 96),(R (R Z2938 u59 59) u61 61),Z3961⟩,⟨(R u18 Z972 18),(R Z1929 u40 40),Z3488,(R Z4101 u126 126)⟩⟩,⟨⟨(R Z378 u40 40),(R Z1231 u120 120),(R (R Z2297 u47 47) u61 61),Z3749⟩,⟨Z615,(R u96 Z1425 96),(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨(R u48 Z786 48),(R u98 Z1739 98),Z3001,Z3985⟩,⟨Z1025,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3539,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1087 18),(R u34 Z2128 34),Z3591⟩,⟨(R u73 (R u65 Z450 65) 73),(R u18 Z1290 18),(R u48 Z2344 48),Z3800⟩,⟨(R u73 Z656 73),(R (R Z1495 u95 95) u125 125),Z2745,Z3922⟩,⟨(R u18 Z894 18),(R Z1824 u40 40),Z3317,(R Z4033 u126 126)⟩⟩,⟨⟨(R u1 Z212 1),Z1141,(R (R Z2195 u47 47) u59 59),Z3642⟩,⟨Z531,Z1342,Z2499,Z3832⟩,⟨Z718,Z1534,(R u56 Z2872 56),Z3944⟩,⟨Z938,(R u39 Z1866 39),Z3399,Z4058⟩⟩,⟨⟨(R u39 Z315 39),(R u56 Z1189 56),(R u48 Z2236 48),Z3708⟩,⟨Z590,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨Z751,(R u128 (R u96 Z1651 96) 128),(R (R Z2961 u123 123) u125 125),Z3967⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z3495,Z4118⟩⟩,⟨⟨Z391,Z1242,(R (R Z2323 u111 111) u125 125),Z3760⟩,⟨Z620,(R Z1444 u124 124),(R u56 Z2654 56),Z3900⟩,⟨(R u48 Z795 48),(R u39 Z1751 39),Z3085,Z4005⟩,⟨Z1038,Z2070,Z3545,Z4147⟩⟩⟩,⟨⟨⟨Z159,(R u82 Z1103 82),(R u98 Z2151 98),Z3602⟩,⟨(R u73 Z486 73),(R u18 Z1303 18),Z2364,Z3806⟩,⟨Z671,Z1500,(R (R Z2752 u119 119) u125 125),Z3929⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),Z3323,Z4040⟩⟩,⟨⟨Z287,(R Z1155 u55 55),(R (R Z2219 u111 111) u123 123),Z3661⟩,⟨(R u73 Z542 73),Z1355,Z2525,Z3840⟩,⟨Z722,(R u63 Z1566 63),(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),Z3951⟩,⟨Z950,Z1877,Z3458,(R Z4063 u124 124)⟩⟩,⟨⟨Z334,(R Z1203 u32 32),(R u48 Z2242 48),Z3721⟩,⟨Z599,Z1402,(R (R Z2619 u55 55) u59 59),Z3878⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2966,Z3974⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z3505,(R Z4123 u126 126)⟩⟩,⟨⟨Z401,(R Z1260 u9 9),(R Z2327 u125 125),Z3764⟩,⟨Z628,Z1450,(R u56 Z2666 56),Z3907⟩,⟨(R u96 Z806 96),Z1756,(R (R Z3093 u59 59) u64 64),(R Z4015 u126 126)⟩,⟨Z1048,(R Z2089 u9 9),Z3560,(R Z4151 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R Z4157 u126 126),(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R (R Z1070 u69 69) u81 81),Z2102,Z3578⟩,⟨(R u73 (R u65 Z437 65) 73),Z1268,(R u48 Z2332 48),Z3784⟩,⟨(R Z643 u9 9),(R Z1470 u61 61),Z2710,Z3913⟩,⟨(R u96 Z815 96),Z1780,Z3196,Z4024⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u82 Z1120 82),(R u98 Z2161 98),Z3620⟩,⟨Z512,(R u82 Z1325 82),(R u48 Z2448 48),Z3823⟩,⟨Z694,Z1520,Z2761,Z3935⟩,⟨Z917,(R u98 Z1840 98),Z3335,Z4047⟩⟩,⟨⟨Z300,(R Z1176 u95 95),(R u48 Z2224 48),Z3683⟩,⟨(R u73 Z551 73),(R Z1367 u59 59),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨Z727,(R u63 Z1573 63),(R (R Z2933 u59 59) u61 61),Z3958⟩,⟨(R (R Z967 u67 67) u81 81),Z1905,Z3465,Z4093⟩⟩,⟨⟨Z365,(R u96 Z1216 96),(R (R Z2275 u112 112) u124 124),Z3738⟩,⟨Z612,(R Z1415 u32 32),(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨(R u48 Z781 48),(R u98 Z1735 98),Z2978,(R Z3980 u126 126)⟩,⟨(R u82 Z1011 82),(R (R (R u39 Z1980 39) u40 40) u47 47),Z3524,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4165 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),(R u34 Z2119 34),Z3586⟩,⟨(R u73 (R u65 Z446 65) 73),(R u73 Z1277 73),(R u48 Z2341 48),Z3791⟩,⟨(R u73 Z650 73),Z1478,(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),(R (R Z3200 u61 61) u64 64),Z4029⟩⟩,⟨⟨(R u1 Z206 1),Z1130,Z2179,Z3637⟩,⟨Z520,(R u82 Z1334 82),(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),Z3829⟩,⟨Z705,(R u96 Z1528 96),Z2778,Z3940⟩,⟨Z934,(R u39 Z1855 39),Z3352,Z4054⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1181 u95 95) u119 119),Z2231,Z3703⟩,⟨Z571,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨(R Z748 u47 47),(R u128 (R u96 Z1647 96) 128),Z2958,Z3963⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),Z3489,Z4114⟩⟩,⟨⟨Z380,Z1235,(R (R Z2299 u47 47) u61 61),Z3756⟩,⟨Z616,(R u96 Z1426 96),Z2647,Z3896⟩,⟨Z788,(R u98 Z1740 98),(R (R Z3012 u124 124) u126 126),Z3995⟩,⟨Z1027,Z2064,Z3540,Z4142⟩⟩⟩,⟨⟨⟨Z141,(R u18 Z1089 18),Z2140,Z3595⟩,⟨(R u73 (R u65 Z452 65) 73),(R u18 Z1293 18),(R u48 Z2345 48),Z3801⟩,⟨(R u73 Z657 73),(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3923⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z3318,Z4034⟩⟩,⟨⟨(R u1 Z213 1),(R Z1151 u55 55),(R (R Z2196 u47 47) u59 59),Z3644⟩,⟨(R Z536 u9 9),Z1343,Z2511,Z3833⟩,⟨Z719,(R u96 Z1538 96),(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z3945⟩,⟨Z940,(R u39 Z1867 39),Z3424,Z4059⟩⟩,⟨⟨Z317,(R u56 Z1192 56),Z2239,Z3716⟩,⟨Z591,Z1394,Z2594,Z3875⟩,⟨Z752,(R u128 (R u96 Z1652 96) 128),(R Z2962 u123 123),Z3970⟩,⟨Z995,(R u98 Z1942 98),Z3496,Z4119⟩⟩,⟨⟨Z395,Z1248,(R Z2324 u111 111),Z3761⟩,⟨Z621,Z1447,Z2656,Z3901⟩,⟨(R Z798 u32 32),(R u39 Z1752 39),Z3086,Z4007⟩,⟨Z1043,Z2076,Z3546,Z4148⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),(R u82 Z1107 82),(R u98 Z2154 98),Z3603⟩,⟨(R u73 Z489 73),(R u18 Z1306 18),(R (R Z2376 u112 112) u126 126),Z3808⟩,⟨Z674,Z1507,Z2753,Z3930⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),Z3325,Z4042⟩⟩,⟨⟨Z288,Z1156,(R Z2220 u123 123),Z3670⟩,⟨Z544,Z1358,(R (R Z2537 u81 81) u97 97),Z3848⟩,⟨Z723,(R u63 Z1568 63),(R (R u56 (R Z2885 u40 40) 56) u64 64),Z3953⟩,⟨Z952,Z1886,Z3460,(R Z4064 u126 126)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),(R u96 Z1210 96),Z2243,Z3722⟩,⟨Z601,Z1403,(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2969,Z3975⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z3506,Z4125⟩⟩,⟨⟨Z403,Z1262,(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z632,Z1453,Z2671,Z3908⟩,⟨Z808,(R u39 Z1763 39),(R (R Z3094 u59 59) u64 64),Z4017⟩,⟨Z1051,Z2093,Z3572,(R Z4152 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
