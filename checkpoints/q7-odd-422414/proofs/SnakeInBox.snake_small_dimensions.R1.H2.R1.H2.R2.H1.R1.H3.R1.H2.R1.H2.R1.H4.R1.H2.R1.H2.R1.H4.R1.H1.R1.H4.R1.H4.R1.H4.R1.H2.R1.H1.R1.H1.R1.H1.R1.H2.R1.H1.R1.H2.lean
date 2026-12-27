import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (lf 155655) (lf 90673421238059478307651596) (lf 16443482325) (lf 3449251)) (node (lf 1140957193) (lf 1089973376620331187) (lf 14832853147) (lf 3277139)) (node (lf 84628054252200188107210772) (lf 4228341815) (lf 1908841) (lf 3539325)) (node (lf 1008894837687255184) (lf 6241755211) (lf 16443662547) (lf 136351656640566))) (node (node (lf 13745036271623) (lf 11142112670088899641358) (lf 119311441748119) (lf 3522845)) (node (lf 12013707411) (lf 30239992635415) (lf 123709890978005) (lf 3408225)) (node (lf 32437539397651) (lf 56630687948871) (lf 136905372803241) (lf 126453501706256)) (node (lf 127005338443943) (lf 12322848423038629232654) (lf 136905641074869) (lf 136353267253326))) (node (node (lf 11476787339) (lf 62125695639569) (lf 53332287332377) (lf 3506479)) (node (lf 117108525670547) (lf 66524279119897) (lf 6376054863) (lf 3359083)) (node (lf 1286173) (lf 598087) (lf 130307900137643) (lf 136349643374616)) (node (lf 7046832169) (lf 7583899665) (lf 1990843) (lf 133055940280416))) (node (node (lf 9961593105863866925062) (lf 32439284441139) (lf 136904298930377) (lf 3350935)) (node (lf 118209782161559) (lf 12550758555) (lf 16242229475) (lf 3506547)) (node (lf 8117414155484147122316) (lf 12175256455500821782538) (lf 1974385) (lf 1687630)) (node (lf 58827831861259) (lf 133605092909203) (lf 778303) (lf 58827831861259)))) (node (node (node (lf 1204363) (lf 15906218155) (lf 1761367) (lf 3383707)) (node (lf 82208726765350394861289480) (lf 3825639475) (lf 1810525) (lf 3473751)) (node (lf 84122774184073) (lf 12617908384) (lf 66527500755017) (lf 3441023)) (node (lf 1482925) (lf 7315628109) (lf 16309313747) (lf 123157785346106))) (node (node (lf 92919001391241) (lf 97318524477583) (lf 972895731106496662) (lf 3195173)) (node (lf 14161207443) (lf 11437260579116744491030) (lf 121510733389981) (lf 3514795)) (node (lf 50031738707987) (lf 118211393167559) (lf 1117020816129196200) (lf 136349106503696)) (node (lf 127005875364007) (lf 113813011087502) (lf 2039929) (lf 131955757547606))) (node (node (lf 13624500363) (lf 132503030849709) (lf 66526426767385) (lf 3162419)) (node (lf 954862087519248530) (lf 34638576115755) (lf 106390194929471084095537184) (lf 3506539)) (node (lf 51131384569877) (lf 860233) (lf 7584194667) (lf 113260167282716)) (node (lf 15637749927) (lf 63227757764691) (lf 133056612221114) (lf 133056342933606))) (node (node (lf 113811198713999) (lf 63225878470707) (lf 8265118743802991411352) (lf 3227973)) (node (lf 963853893275631750) (lf 4094124085) (lf 57731273252903) (lf 3424633)) (node (lf 53328528777233) (lf 113813212455051) (lf 16175169768) (lf 1884262)) (node (lf 102816082649227) (lf 1089990970954113170) (lf 1056865) (lf 102816082649227)))) (node (node (node (lf 79187223900077411688054791) (lf 12684992653) (lf 52232641470535) (lf 3490065)) (node (lf 792713258540826760) (lf 12685058227) (lf 6241869909) (lf 3391835)) (node (lf 119307280507017) (lf 1441952) (lf 62129453998121) (lf 83572547584016)) (node (lf 56628003282983) (lf 14832738445) (lf 2007157) (lf 133053390143546))) (node (node (lf 1812062219) (lf 96768768688270) (lf 1777753) (lf 3457321)) (node (lf 7748434236364146507923) (lf 12282380438) (lf 1008927827197329564) (lf 3342691)) (node (lf 102814874558611) (lf 118210990497927) (lf 59930564976683) (lf 113259898847256)) (node (lf 1035923583082487942) (lf 5302231057) (lf 13872528070709319761976) (lf 126458467762266))) (node (node (lf 42333143965709) (lf 16174686383) (lf 123709622509769) (lf 3424567)) (node (lf 47830433718279) (lf 11584834534455803985946) (lf 15101296800) (lf 3375473)) (node (lf 88521223397517) (lf 15638143177) (lf 7584194605) (lf 126454307012636)) (node (lf 1044931881915957384) (lf 63227757748243) (lf 7852499005) (lf 136355146301546))) (node (node (lf 927820697673220230) (lf 102816619602099) (lf 51133398278171) (lf 3211591)) (node (lf 48929945346069) (lf 4094074909) (lf 1612345298024710182) (lf 3187075)) (node (lf 10805813401) (lf 120410416439435) (lf 1990771) (lf 2031736)) (node (lf 1053937981860438154) (lf 7852499029) (lf 3187075) (lf 1053937981860438154)))) (node (node (node (lf 13355835527) (lf 34637770743847) (lf 12617969311018801217558) (lf 3277083)) (node (lf 3422773267) (lf 16443220149) (lf 6510321741) (lf 3539291)) (node (lf 972861642219094152) (lf 1745101) (lf 132506789404841) (lf 113259361976336)) (node (lf 56628540203047) (lf 5302214671) (lf 8121131093) (lf 126457662455886))) (node (node (lf 9597722763) (lf 62125695688749) (lf 66526963769431) (lf 3522861)) (node (lf 46731190542357) (lf 66524279136309) (lf 6510338135) (lf 3457383)) (node (lf 120409073868947) (lf 127008023044231) (lf 1630361895557480490) (lf 126454038577176)) (node (lf 3288670247) (lf 7583948817) (lf 16712106200) (lf 136354072559706))) (node (node (lf 25839664226315) (lf 16174686377) (lf 119311441666201) (lf 3391803)) (node (lf 100615582834835) (lf 12685107371) (lf 194620672491619) (lf 3482023)) (node (lf 103914386137229) (lf 58829979623499) (lf 130307900154029) (lf 136349911810076)) (node (lf 58827831877675) (lf 120410953392339) (lf 1711438234930348092) (lf 58827831877675))) (node (node (lf 1187857) (lf 102816619585683) (lf 12765570287955624935450) (lf 3342667)) (node (lf 48929945329673) (lf 12685107357) (lf 127558852821158) (lf 3416479)) (node (lf 15100813469) (lf 1053962173263995018) (lf 1666395641519816754) (lf 119858981978166)) (node (lf 3020251149) (lf 14295916693) (lf 3293443) (lf 3020251149))))) (node (node (node (node (lf 141838208024582) (lf 11879686315) (lf 14832803989) (lf 3482023)) (node (lf 3288473613) (lf 1089971177462849682) (lf 14698569931) (lf 3359063)) (node (lf 84628054252200188107210760) (lf 4228341807) (lf 66528037642343) (lf 3359103)) (node (lf 160532187676712) (lf 7315497035) (lf 16443662515) (lf 113262180548666))) (node (node (lf 22541666230281) (lf 11142112669538808283150) (lf 119311441649815) (lf 3178785)) (node (lf 14161191059) (lf 11437260579666835947558) (lf 123709890977997) (lf 3440993)) (node (lf 50029725442067) (lf 56630151012359) (lf 132506789159081) (lf 128652524994576)) (node (lf 100616656707719) (lf 113813078204559) (lf 136355885498548) (lf 123159664394326))) (node (node (lf 13624270987) (lf 11215841098488869093392) (lf 66526426865689) (lf 3522863)) (node (lf 99516339658901) (lf 66524279021593) (lf 12913153249393756520526) (lf 3391851)) (node (lf 33537319477275) (lf 5973286983) (lf 15772442795) (lf 1277980)) (node (lf 7046897705) (lf 7584096273) (lf 1925339) (lf 136354475212896))) (node (node (lf 96216999387275) (lf 63225610018867) (lf 123709622395033) (lf 3547567)) (node (lf 118209782145171) (lf 846779546229620890) (lf 16242262243) (lf 3252619)) (node (lf 1318945) (lf 12175328513094859710474) (lf 7584161841) (lf 1753174)) (node (lf 10994520702001000833034) (lf 981902380739747986) (lf 210015311609918) (lf 10994520702001000833034)))) (node (node (node (lf 9799024774) (lf 12685025453) (lf 52232775721043) (lf 3408135)) (node (lf 88520417992845) (lf 4094107701) (lf 53332555817037) (lf 3490135)) (node (lf 119307280507029) (lf 1540272) (lf 66527500754985) (lf 3473791)) (node (lf 12081004712) (lf 14832738507) (lf 16309313715) (lf 126456320278586))) (node (node (lf 900812294115631238) (lf 96218744414351) (lf 118761685926038) (lf 3227941)) (node (lf 12013756563) (lf 100617327796375) (lf 123709890928797) (lf 3539297)) (node (lf 50031738707979) (lf 127007486189767) (lf 1117024664621220008) (lf 85772107743256)) (node (lf 127005338427527) (lf 13893189774) (lf 13872528070710125199448) (lf 133055269191766))) (node (node (lf 7453250302387237781643) (lf 11879702697) (lf 123709622509781) (lf 3522869)) (node (lf 1237015) (lf 34638576050203) (lf 123709890961569) (lf 3539307)) (node (lf 85837127663781805736280084) (lf 14564270279) (lf 7315742797) (lf 117658213859356)) (node (lf 11879653513) (lf 63228026200147) (lf 8657936445) (lf 136354877866086))) (node (node (lf 113811198697611) (lf 63225610002451) (lf 9150562459341049888920) (lf 3260741)) (node (lf 963870385950048390) (lf 33539064438813) (lf 1612345848116297798) (lf 3449251)) (node (lf 53328528744465) (lf 120410282221707) (lf 132506990739632) (lf 1917034)) (node (lf 129205167055019) (lf 5973385299) (lf 8658034801) (lf 129205167055019)))) (node (node (node (lf 11208302727) (lf 15906349229) (lf 52232641470487) (lf 3490073)) (node (lf 792721505079361672) (lf 12148170901) (lf 6241869901) (lf 3440987)) (node (lf 119307280490633) (lf 178126521466952) (lf 13282196226605859799080) (lf 85771570872336)) (node (lf 30239321546759) (lf 15906480269) (lf 8121131123) (lf 136351925076026))) (node (node (lf 2885902347) (lf 96768768655502) (lf 53332287348821) (lf 3162411)) (node (lf 1220629) (lf 12282282134) (lf 1008927827197264028) (lf 3359079)) (node (lf 120407060603027) (lf 127008023109831) (lf 1630362445917470794) (lf 117657945423896)) (node (lf 1035927981128999046) (lf 5302198289) (lf 136905641238745) (lf 128657491050586))) (node (node (lf 112710479093899) (lf 11879686289) (lf 136904298930391) (lf 3506487)) (node (lf 47832447000599) (lf 11584834533905444192282) (lf 15101264032) (lf 3408241)) (node (lf 103914654638235) (lf 14564270217) (lf 13429734148749316948012) (lf 128653330300956)) (node (lf 1400875) (lf 63228026183699) (lf 7315628093) (lf 133057014022256))) (node (node (lf 927837190414786698) (lf 100617462112403) (lf 50033349713947) (lf 3162443)) (node (lf 31338296188951) (lf 4094009373) (lf 128108608643239) (lf 3219847)) (node (lf 123705863938201) (lf 129206509461643) (lf 64329148555347) (lf 123156980039726)) (node (lf 1053944578930204810) (lf 14564368595) (lf 3195139) (lf 1053944578930204810)))) (node (node (node (lf 11208417415) (lf 11142112670088899674150) (lf 12617996333166656798742) (lf 3293467)) (node (lf 5570256915) (lf 1098981675319574676) (lf 6510321693) (lf 3211615)) (node (lf 972865490711134344) (lf 14228750536) (lf 136904835915977) (lf 117657408552976)) (node (lf 56628003266567) (lf 5302181903) (lf 8121131061) (lf 128656685744206))) (node (node (lf 10403029131) (lf 62125695688745) (lf 53332287348761) (lf 3408175)) (node (lf 46732801187861) (lf 31339772715033) (lf 6510338127) (lf 3506535)) (node (lf 981870491076804746) (lf 963883583378350214) (lf 15906726115) (lf 128653061865496)) (node (lf 3825541159) (lf 7583932433) (lf 16712007896) (lf 126458870415456))) (node (node (lf 25839664226311) (lf 16174686353) (lf 136903762043033) (lf 3473723)) (node (lf 118207768879251) (lf 12685107355) (lf 194621209362531) (lf 3359091)) (node (lf 121508719730837) (lf 58829979639883) (lf 132507057627309) (lf 1425454)) (node (lf 32438747488267) (lf 133605092925651) (lf 1711438234393477180) (lf 32438747488267))) (node (node (lf 1140973581) (lf 133603213631667) (lf 12765570287405265141786) (lf 3457359)) (node (lf 48932092846101) (lf 12685058205) (lf 1044962122311188646) (lf 3441021)) (node (lf 10805780625) (lf 1053962173398212746) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 7315234859) (lf 14832836821) (lf 3326211) (lf 7315234859))))) (node (node (node (node (lf 1138823) (lf 12684992683) (lf 16443416725) (lf 3514795)) (node (lf 3288473609) (lf 1089973376486105234) (lf 14698569883) (lf 3408215)) (node (lf 84628054252200188107194376) (lf 4228309039) (lf 62129454243913) (lf 3383707)) (node (lf 1417385) (lf 761933) (lf 134706483716275) (lf 117660227125306))) (node (node (lf 40133852274697) (lf 97318524510375) (lf 118211661586583) (lf 3244321)) (node (lf 10403111059) (lf 11437260579666835947542) (lf 123709890977949) (lf 3473761)) (node (lf 32437539397643) (lf 56630687883271) (lf 136904835670185) (lf 131951059927056)) (node (lf 127005875314855) (lf 13893189830) (lf 134706416484532) (lf 126458199326806))) (node (node (lf 11476885643) (lf 11216124826914660876304) (lf 53332287234073) (lf 3211569)) (node (lf 117108525703317) (lf 1531963) (lf 1843297) (lf 3441003)) (node (lf 15944730714125) (lf 7047028807) (lf 1062978719843958954) (lf 100066027552796)) (node (lf 89464347826477860678582280) (lf 1728595) (lf 1925307) (lf 128658296356966))) (node (node (lf 113809185431691) (lf 63225878454323) (lf 136904298930329) (lf 3178821)) (node (lf 118209782145159) (lf 1548349) (lf 1892455) (lf 3375481)) (node (lf 18143888220177) (lf 120410416455883) (lf 13577380161132188991536) (lf 1785946)) (node (lf 102816082665643) (lf 1089988771796639890) (lf 1056889) (lf 102816082665643)))) (node (node (node (lf 1543626759) (lf 11879686285) (lf 52232775721031) (lf 3522823)) (node (lf 97317584773263) (lf 7852204085) (lf 6510321755) (lf 3539287)) (node (lf 88520954929289) (lf 1540256) (lf 66528037642313) (lf 3506559)) (node (lf 1368103) (lf 15906480331) (lf 16309182643) (lf 128655343566906))) (node (node (lf 900812294652502150) (lf 792729753094504590) (lf 118761685827734) (lf 3309861)) (node (lf 14161240211) (lf 100617260679318) (lf 123709890863261) (lf 3162467)) (node (lf 10404368996933625331722) (lf 113812943986823) (lf 1925227) (lf 1245208)) (node (lf 127005875298439) (lf 13893157006) (lf 13872528070710125199416) (lf 136353804124246))) (node (node (lf 15944059559947) (lf 132503030849705) (lf 136903762043093) (lf 3359031)) (node (lf 47830433718291) (lf 11584834534455804051498) (lf 15101296856) (lf 3309933)) (node (lf 85837127663781805736280076) (lf 15638012103) (lf 7315742765) (lf 119857237147676)) (node (lf 15637815465) (lf 63228026216531) (lf 7852630109) (lf 131957099724906))) (node (node (lf 113811198697607) (lf 63225878437907) (lf 9150593986187708924056) (lf 3293509)) (node (lf 1253401) (lf 4094124077) (lf 1612345848116297766) (lf 3473785)) (node (lf 1297054836503805968) (lf 129206375243915) (lf 16175169712) (lf 1966192)) (node (lf 837765199746654346) (lf 6241820755) (lf 8658034785) (lf 837765199746654346)))) (node (node (node (lf 10134610055) (lf 1433647) (lf 12617996333166656897094) (lf 3522841)) (node (lf 1204243) (lf 16443154611) (lf 6241869853) (lf 3473755)) (node (lf 720660063086346376) (lf 1679561) (lf 136905372803303) (lf 1179664)) (node (lf 56628540153895) (lf 1062970472097464460) (lf 7852679253) (lf 119860592590926))) (node (node (lf 5033385995) (lf 96218677297294) (lf 66526426882133) (lf 3309867)) (node (lf 15944596496403) (lf 100617260679318) (lf 995415378645057692) (lf 3408231)) (node (lf 102814874558603) (lf 118211393151111) (lf 1630362445917470762) (lf 119856968712216)) (node (lf 1035927981531652230) (lf 7584096335) (lf 136905574121688) (lf 131956025983066))) (node (node (lf 774704907479523466) (lf 16174686381) (lf 123709622509721) (lf 3522871)) (node (lf 47832446984211) (lf 103916399648939) (lf 1859683) (lf 3441009)) (node (lf 103914386186389) (lf 15638012041) (lf 132507057873101) (lf 131951865233436)) (node (lf 32438747504683) (lf 12470404365078758055954) (lf 1711438234930479196) (lf 136355548954736))) (node (node (lf 927837190414786694) (lf 133602945179827) (lf 12765570287955625001034) (lf 3244363)) (node (lf 48930482233367) (lf 12685107381) (lf 128108608413863) (lf 3375485)) (node (lf 10805813393) (lf 1053962173398221003) (lf 64329148424243) (lf 102266795671606)) (node (lf 1417261) (lf 14832804051) (lf 3227907) (lf 1417261)))) (node (node (node (lf 13355901063) (lf 11142049619144025096206) (lf 12617996332616565440534) (lf 3391773)) (node (lf 5570453523) (lf 1499191) (lf 6241820701) (lf 3318163)) (node (lf 972865490711117960) (lf 1630279) (lf 136904835915945) (lf 119856431841296)) (node (lf 56628540137479) (lf 52232104534087) (lf 136905641320661) (lf 131955220676686))) (node (node (lf 11476770955) (lf 62125695688721) (lf 66526426882121) (lf 3440943)) (node (lf 86321931657363) (lf 66524279136297) (lf 6376087639) (lf 3539303)) (node (lf 981886983818403986) (lf 1035941177416278150) (lf 15906726091) (lf 131951596797976)) (node (lf 7046766631) (lf 7584096329) (lf 1990891) (lf 128657893703776))) (node (node (lf 43433863553039) (lf 8855234388183685070992) (lf 136904298930389) (lf 3506491)) (node (lf 100615582834823) (lf 12550824107) (lf 194621209395299) (lf 3391859)) (node (lf 6936696433977169445004) (lf 58829174300683) (lf 131957302050988) (lf 1490998)) (node (lf 58827831894059) (lf 133605361377491) (lf 1056863) (lf 58827831894059))) (node (node (lf 2214731791) (lf 133602945163411) (lf 14832853203) (lf 3490127)) (node (lf 84626873552489231146975240) (lf 12684992669) (lf 127558852591782) (lf 3473789)) (node (lf 15100813465) (lf 1679437) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 4094042157) (lf 16443449557) (lf 3350935) (lf 4094042157))))) (node (node (node (node (lf 1204359) (lf 11611234445) (lf 9003002018649834406036) (lf 3547567)) (node (lf 3288604689) (lf 1482805) (lf 990912328639266970) (lf 3424599)) (node (lf 88520954929301) (lf 12685025441) (lf 62129454243881) (lf 3408255)) (node (lf 1482921) (lf 893005) (lf 134706483585203) (lf 119859250413626))) (node (node (lf 92918464454791) (lf 97318524510351) (lf 118761685926086) (lf 3178789)) (node (lf 12013723795) (lf 11437260579666835849238) (lf 121510733455517) (lf 3490145)) (node (lf 50031738724379) (lf 12027664488512367419398) (lf 1080992019110232232) (lf 133050571571216)) (node (lf 100617059360903) (lf 113813011087502) (lf 136355885252788) (lf 128657222615126))) (node (node (lf 13624369291) (lf 11879702701) (lf 66526963769369) (lf 3244337)) (node (lf 954848893111279762) (lf 34638710399027) (lf 6510338137) (lf 3457387)) (node (lf 51129237069845) (lf 729161) (lf 1941613) (lf 102265050841116)) (node (lf 11879653543) (lf 50033618231379) (lf 1794235) (lf 131956831289446))) (node (node (lf 113809185431687) (lf 32439284424723) (lf 136903761928345) (lf 3195205)) (node (lf 819738705199775878) (lf 33539064504349) (lf 57731273482279) (lf 3408249)) (node (lf 53328528777241) (lf 129206509478091) (lf 132507057856689) (lf 1835104)) (node (lf 129204361732267) (lf 1089990970819895442) (lf 1056881) (lf 129204361732267)))) (node (node (node (lf 4765048839) (lf 15906250925) (lf 52232775720983) (lf 3211535)) (node (lf 720655664502898824) (lf 93091568025198314593337364) (lf 53332555816989) (lf 3359067)) (node (lf 119307817394327) (lf 12617908384) (lf 66528037642281) (lf 3539327)) (node (lf 30239724216359) (lf 15906611405) (lf 1099011914909499570) (lf 131953878499386))) (node (node (lf 1138699) (lf 96768768688294) (lf 118211594469526) (lf 3326245)) (node (lf 14161436819) (lf 12282380454) (lf 1008927827197329612) (lf 3309923)) (node (lf 10404369013426299748362) (lf 127008023060679) (lf 59930565173323) (lf 102264782405656)) (node (lf 819750800968704134) (lf 113813011087502) (lf 13872528070710125068344) (lf 123159932829786))) (node (node (lf 24740957921293) (lf 11879702673) (lf 119311441764505) (lf 3408183)) (node (lf 30238247673863) (lf 11584834534455804051482) (lf 123709823844512) (lf 3285391)) (node (lf 85837127663781805736230924) (lf 13490512009) (lf 7584194637) (lf 123155772080156)) (node (lf 15637749897) (lf 50033618214931) (lf 7852630077) (lf 133056611369066))) (node (node (lf 783705509597364358) (lf 11289920813158069854226) (lf 1794139) (lf 3342661)) (node (lf 31337759301653) (lf 4094124061) (lf 1612345848116068390) (lf 3539321)) (node (lf 88521223381137) (lf 129207314800843) (lf 16175136944) (lf 1982578)) (node (lf 1053944579064430763) (lf 5704933397) (lf 3162371) (lf 1053944579064430763)))) (node (node (node (lf 11208351879) (lf 26941189349415) (lf 12617996333166656897046) (lf 3244315)) (node (lf 1812127763) (lf 12685058197) (lf 6510321749) (lf 3490139)) (node (lf 972865490711134356) (lf 1745097) (lf 132506789404873) (lf 102264245534736)) (node (lf 30239724199943) (lf 1695823) (lf 7852679221) (lf 123159127523406))) (node (node (lf 5033517067) (lf 1450033) (lf 48934106603545) (lf 3326251)) (node (lf 29139004497941) (lf 31339772813337) (lf 6510338139) (lf 3424615)) (node (lf 120407060603019) (lf 127007486173319) (lf 1630362445917274154) (lf 123155503644696)) (node (lf 1384489) (lf 6510206993) (lf 16712106216) (lf 133055537627226))) (node (node (lf 1171471) (lf 11879653521) (lf 136903762043081) (lf 3359035)) (node (lf 47832446984199) (lf 12685107379) (lf 63229100089443) (lf 3457393)) (node (lf 121506840682645) (lf 1663051) (lf 132507057873069) (lf 133051376877596)) (node (lf 58827026571307) (lf 12470512451469814947858) (lf 1711438234930479164) (lf 136355683172466))) (node (node (lf 927837190347636870) (lf 102816485367955) (lf 12765570287955625000986) (lf 3293515)) (node (lf 48932092846103) (lf 12685107373) (lf 127558852821190) (lf 3391869)) (node (lf 123705863938193) (lf 1053955576194228362) (lf 1666395641519816786) (lf 113261912113206)) (node (lf 4094009387) (lf 16443416787) (lf 3260675) (lf 4094009387)))) (node (node (node (lf 13356032135) (lf 11142112670088899674126) (lf 119311441748167) (lf 3490077)) (node (lf 10134659219) (lf 31339772796967) (lf 6241755165) (lf 3375457)) (node (lf 1269787) (lf 56630687899719) (lf 136905372803273) (lf 123154966773776)) (node (lf 100617059377319) (lf 43435743043599) (lf 136905641320629) (lf 133054732320846))) (node (node (lf 10403045515) (lf 62125695672337) (lf 66526426882073) (lf 3457327)) (node (lf 99516339626131) (lf 66524279136281) (lf 6376087631) (lf 3342697)) (node (lf 981886983818403978) (lf 1035945575462789254) (lf 15906726059) (lf 133051108442136)) (node (lf 3825606697) (lf 6510157841) (lf 1990875) (lf 131956428636256))) (node (node (lf 9961593089371192508422) (lf 1466419) (lf 123709622493337) (lf 3522875)) (node (lf 118207768879239) (lf 12550824091) (lf 15705358563) (lf 3424627)) (node (lf 8117288054694580748428) (lf 58829979607051) (lf 130307833036972) (lf 1523770)) (node (lf 58827026554891) (lf 120410953375891) (lf 1056831) (lf 58827026554891))) (node (node (lf 3288473615) (lf 837769598330101906) (lf 14832853195) (lf 3162451)) (node (lf 84628054144109948558278664) (lf 851282596235411612) (lf 127008761233574) (lf 3506557)) (node (lf 15100813457) (lf 630859) (lf 16443662563) (lf 131953610063926)) (node (lf 7315365933) (lf 14564368533) (lf 3416479) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dce38f823d0ee5 0x18f2359c7050d65 0x1f6e35b87d98dd6 0x1f763dd85030f85) (w 0x1cf23efc4470e71 0x1f863ea87bf088e 0xeaa3f1c04100dd 0x1f7c3dd47e580d2)) (q (w 0x1bac37447df8f96 0x1ba437586d48fcf 0x1fa600a83ac8dab 0x16aa22cc4590635) (w 0x1c0c2f147eb8a06 0x1c1437247ed8c12 0x1c0e38287028fdf 0x1b923f8c5e30d3e))) (q (q (w 0x1fac27587f38d66 0x1c1432b47f58a06 0x1f1c1e187208caf 0x1fe61e187148fef) (w 0x1a7431647fb8eda 0x1ff618981830cda 0x13c435cc6030d71 0x1c0e38186e48fff)) (q (w 0x200e3f588018bc6 0x1932402c6e50b59 0x10941d2464d8fde 0x201e18e83a48fdf) (w 0x14aa404c3330749 0x1c14368480b8392 0x203e02183ac901b 0xeb2408c03f0755)))) (q (q (q (w 0x1aa4308481380ce 0x20560cc821a8c23 0x1f543e183c30e51 0x20661e187b4902f) (w 0x1d9240dc70d0bc5 0x87a40ec767096e 0x1d6c3af881f83ba 0x189c37886489043)) (q (w 0x14a2137c18304de 0xe92324c34d09ea 0xba42eb482386d2 0x1592412c5e50b36) (w 0x159211dc23b0a1e 0x140c2d888278daa 0x1342414c5e50a92 0x6a427c482b82fa))) (q (q (w 0x20be23184d2905b 0x20c637b86f90d41 0x1bd2419c46509a5 0x1aa435348358c12) (w 0x19ee36c867a8d4f 0x19f241bc2590621 0x1804328467d8d52 0x20ee25e87649073)) (q (w 0x2a41ec3010ebd 0x1a3a41fc133026e 0x210634f868f8e0a 0x1962302c6050cb9) (w 0x181434b48438df2 0x4c409a800a8c0b 0x211e34786f4908b 0xc34188820b05fd))))) (q (q (q (q (w 0x1c2638485e29093 0x1162425c1dd0ed5 0x180c31f444f889e 0x4fc004813c88b3) (w 0x1d842608762827b 0x21363758686827f 0x1b94341c7050d05 0x18fc36c870a909f)) (q (w 0x2146110863f8bc6 0x1bda321c6070c85 0x116c2dc48538df2 0x215e125818a90ab) (w 0xc4a42cc2470315 0xc143ae485b8cca 0x18ba42fc75b10bb 0x8d22fec1830bfa))) (q (q (w 0x1d9a317c1e900d6 0x92c42c48618972 0x218e0f5822e90b3 0x193a432c2510615) (w 0x219e15482cf1086 0x1a14434c6f90d21 0xeb2436c47710d7 0x17943e1486f8666)) (q (w 0xf343b248718bd2 0x1ae434448738ede 0x194243ac41b09de 0x7340c546518fb2) (w 0x21de12a830e8fb3 0x32243cc17d1065 0x100e14b840302b6 0xeb41d2804300dd)))) (q (q (q (w 0xe941c5831a90f7 0x106c3b1487d89a2 0x1a1e31e86010d0e 0x100a43fc291055d) (w 0x4f40254881813e 0x1d7a441c38b0946 0x2162442c75b0606 0x1d8a443c1a910fe)) (q (w 0x6a411a483b9076 0xeac19f80491113 0x1ec2445c06b075a 0x2a446c7c9079a) (w 0x21ca317c75f0c5e 0x8ba439c5c70b82 0x223e124856d0412 0x1d8a448c50309dd))) (q (q (w 0x135c3b5486190c2 0x32244ac76f1127 0x15642a240c98526 0x15a20f3c36703ce) (w 0x160c14242938ab6 0x92c1194559852a 0x1aa43864897833e 0x22661a8856e8e1b)) (q (w 0x1eba301c6030dad 0x1b0236bc74f092a 0x2276372889b8e0a 0x15ba44fc3370759) (w 0x77416848a18a02 0x1bac36f48a385de 0x159440686c08dbf 0x1c1638286da8d83)))))) (q (q (q (q (q (w 0xeb2406c5470ad9 0x226c37a48a5866a 0x1b42454c533114f 0x15b43b648ab8e0a) (w 0x22be37c864e915b 0x176441ac8350db5 0x177413482ef0af2 0x22ce37285b09163)) (q (w 0x1bea45ac3c30f51 0x1ba637485d90c02 0x1b9a45bc01d0759 0x16b42ea88b990a6) (w 0x88c32882a29177 0x19462f0826903ba 0x189c45ec6f10bdd 0x77c45fc1830006))) (q (q (w 0x111c2d741df83ae 0x230e2c987709183 0x1b92462c6f90db9 0x103c15248c78e0a) (w 0x17fc372864f0b5e 0x177436d86dd0c12 0x19342d7440f8bc2 0x15ec209840b054a)) (q (w 0x103e2f085dd081e 0x88a209c2370ad9 0x634278464d83ba 0x1b7437c86b49193) (w 0x232e1a9802a8dbb 0xa466c3570a65 0xeaa2f7c5f10bde 0x214c36945f186e2)))) (q (q (q (w 0x2346128856e919f 0x15ea469c01f0759 0x80c0f948d58b26 0x236637c863a91af) (w 0xbfc18546598cb2 0x6140c3825911b7 0x178413482d291bb 0x23860cc822291bf)) (q (w 0x1762303c6070cbd 0xbbc2ec465f8b26 0x2302471c5dd0936 0x195c37a48c1857e) (w 0x239e24d85d491cb 0x103a474c5470bad 0x1e72207c2690b26 0x140c45948eb8786))) (q (q (w 0x23b628185b09167 0x12ee3b384bb0ec1 0x1db2477c81d06de 0x22d438d48f18786) (w 0x23862f088e0916b 0x10a2479c3290749 0x1db247ac44f01b6 0x1b6436348f784a2)) (q (w 0x8c247cc65b0d8f 0x8c247dc2050416 0x9a416748fd838e 0x24060ee853691ff) (w 0x14d2481c6f90d85 0xb3247cc2d111f2 0x236436149058c0e 0x23662f08539043e))))) (q (q (q (q (w 0x19fa483c2370add 0x19ca33fc6650de2 0xd340e846738de2 0x17744764909869e) (w 0x242e2a485da91db 0x10ac194844b0635 0xca4216490d885e 0xfd4266490f88a2)) (q (w 0x243c486831b07e6 0x14e41ce84f09223 0x17fc30086c30d6e 0x774111863b0c7a) (w 0x13322ffc5e109ae 0x1bac35b460188fa 0x1b0e19983ae8d6f 0x1bae18d84a30999))) (q (q (w 0x1332489c4a30635 0xfec18d49158942 0x245648a831a922f 0x15a42b681cd0a51) (w 0x112c228831a9233 0x247619a842e9237 0x1a4248fc4610635 0x151c2094691915e)) (q (w 0x182436d8576915f 0xfd418d460989ae 0x248625089128db7 0x23e2491c43f0b5d) (w 0x7342dd48f98bc2 0x177445485da924b 0x249e36385369153 0xc42494c015074d)))) (q (q (q (w 0x114c269492b846e 0xc45e8664925b 0x9401088bd8626 0x40408180b9016a) (w 0xa44186402582ca 0x77447c410384fe 0xc6423584d284ff 0x82c186492f862a)) (q (w 0xd4426949318622 0x2426484833e9267 0x12ca49ac34b0675 0xeba258c4b10632) (w 0xdbc1d244b3808e 0x24e61278230926f 0x216449dc2730561 0x24fe0d482ae927b))) (q (q (w 0x16ba4a0c17f09a1 0x164c381c5e30e06 0x25163f884c89287 0x11d44a3c8690e0d) (w 0x17a424689498bc6 0x1a44152494b896e 0xc041e6826908ee 0x2536229842a8d23)) (q (w 0x101a4a7c38f0abd 0x15aa4a8c4250846 0x1524299495384b2 0x255e28a856e92ab) (w 0x22f24acc1710619 0xc6a1e3c3cf078e 0x228222fc46308be 0x117448f495b846e))))))) (q (q (q (q (q (q (w 0x15a4107894e923f 0x16f41f3495d8ade 0xccc217495f8b86 0x258e246847892c3) (w 0x21ea47ec8fd0469 0x20424b2c3ad002e 0x198433c4811808e 0x259e00183630bf6)) (q (w 0x13e21d4c0570751 0xc424b4c1a50a32 0x71c0d8496b84ae 0x178c386868a92db) (w 0x25be38385e28e1b 0x25ba4b8c49b1289 0x17544b9c6f70df2 0x25de246894492eb))) (q (q (w 0x1c1a4bcc2f912b1 0xc4a37bc6f70df2 0x1941d5466f8cde 0x1a2e354868a8e0f) (w 0x1bde2f186f70bb5 0x1c3a4bdc4010999 0x178c169897d8c0e 0x1956331865492ff)) (q (w 0x26062f182a50e1e 0x10aa4c1c0d3057e 0xe924c2c427003a 0x24a24c3c3ab0032) (w 0xb3a494c91d066a 0x5f4186498985de 0x263621884cc9317 0x263e4c2833d084d)))) (q (q (q (w 0xcfa4c8c431084d 0x16e24c9c3a5130e 0x114c266499588a6 0xac400d81b0932f) (w 0xe3c2664999855e 0x1ab437886649337 0x140c27546658626 0x1a8c4268416933b)) (q (w 0x268605482b0933f 0x268e28e81a509f1 0x1752334c6690625 0x7c19d49a5919e) (w 0x13fa4d3c4f709f2 0x202c27f4337866e 0x14542da480b89ee 0x26a61b389928b6b))) (q (q (w 0xc4a4d5c1c90a4d 0x1c2c2f1466d8cda 0x19fe33f83128e17 0x13ac4d6c5010ad1) (w 0x1a5e3548696935f 0x25f6167897d0bc5 0x11da4d8c43109a5 0x134a4a3c5e3128e)) (q (w 0x109a4d9c4d107f6 0x14542b449b58666 0x26e60c684ec936f 0x1faa050c0a10191) (w 0x17b446040c98bd6 0x1fae25b89628bdb 0x1fd211dc5eb0475 0x221441047f58bd6))))) (q (q (q (q (w 0x220e25688829043 0x25da433c30110cd 0xc5443e48c1896e 0x17e62fc800292c7) (w 0xa2fdc5fb0005 0x17d400145f38be6 0xe2fb80028beb 0x422fbc60b0021)) (q (w 0x189c0c140118c1a 0x183631481828c17 0x60a313c62b0305 0x18c40e241838c5a) (w 0x80631c8200838b 0xc4a147c64b051d 0x19ac18946298cce 0x130e34d84c28627))) (q (q (w 0x18722f1c70f0bc5 0x1b640e2461d8df2 0x184e3548612838b 0x185230fc6a90c3d) (w 0x198c31046158cc6 0x4633180108c43 0xa3a100c6630401 0x1bc4356428f8cc6)) (q (w 0x18b637886328c57 0x18322f9c6f30be5 0x1bcc314460d8de6 0x17d637185f48c53) (w 0x19a2313c6e30c4d 0x1b3c00146318dc6 0xc4e36783128007 0x19da30dc69d0c35)))) (q (q (q (w 0x1a742fc46338d3a 0x18e634e866c8bf3 0x17ea31bc6610c6d 0x72432445fb8cc2) (w 0x192e18188a28c93 0x222a330c3911105 0x17a44604663800a 0x19a625e86908ccf)) (q (w 0x10d621e84350c71 0x133221ec29b0315 0x14a42b7466b8716 0x19b62af820f030a) (w 0x49c4c446779232 0x1a6e2a389188d23 0x25ba34ec48909a1 0xd6c4a446a990d2))) (q (q (w 0x1b3e1c7856c8d5b 0x1ff236cc3470ff9 0xac2371c5090a16 0x213c20b46f18842) (w 0xd944c946f38b5e 0x1c3e02183788df3 0x157a427c3ad074a 0x220e2b4856f041e)) (q (w 0x11e2445c3570755 0x49c2ed88a3908e 0xc3a460c2ef092a 0x2a41f1494985fa) (w 0x26262fd86b092ef 0x26ee256817709a1 0x62a467c8cf0bad 0x63427e49bd84aa)))))) (q (q (q (q (q (w 0x1aa423c49bf8a02 0x270e28a895c9383 0x271607180e50015 0xaba4e3c0e10855) (w 0xf8421749c9838e 0x273619c842e9397 0x1ad24e7c8530bb1 0x211c23b49d190a6)) (q (w 0x1bce06986f2908f 0xbbc09388470bb1 0x273e4e7896e908f 0x11d42bb852f0ba9) (w 0x19ec1d0452f90a6 0x274e19f83ac8cf7 0x27561bc8043000a 0x1764348857508ed))) (q (q (w 0x276628787fc93af 0x1bca4edc0d3082d 0x1ba42d746f3857e 0x26264c484d88dd3) (w 0x105429986c70d11 0xf341ad832109ae 0x277e021800a93bb 0x135c064889d12a9)) (q (w 0xe0c4b3489d8b26 0x211e24a88468707 0x1ff24b3c2fb0315 0x9724f0c5510a9e) (w 0x278e188830d0416 0xc3a4f2c2e50619 0x10aa4f3c25505ee 0x16442dc49e9878a)))) (q (q (q (w 0x125409389d693d7 0x268605789a093af 0x22124f6c237061d 0xc7421749ef8b8a) (w 0x27ce00c842e93e3 0xf5a4fac20b0315 0x13542be467f8cfe 0x27e62a485d493ef)) (q (w 0x10b421380a907cd 0x17640ff855293f7 0x145c27b41ff8baa 0x13542bc4553865e) (w 0x27fe12d830e93fb 0x13da500c4d90af1 0x1a041eb4a0389c6 0x281612d856e87af))) (q (q (w 0x62a1bbc38d06ed 0x2741ea4a0784ea 0xc4204ec5790aee 0x28260ba83d584b6) (w 0x14ca4e6c0e51399 0x1afa1c0c3890702 0x20c426446bf8bfa 0x1b340ff4a0b8bb2)) (q (w 0x164c4fc41ff8c72 0x27e606584168d9b 0x283627f834d09f1 0x10b24cfc99f0991) (w 0xa441414a0f8672 0x284e198831a9423 0x134250ac0ab0561 0xd444414a1782f2))))) (q (q (q (q (w 0x286e19084149433 0xc3408d88810239 0xc5c19789fa9103 0x287e22884cc943b) (w 0x145e18a85171105 0xaba4f4c0cb13d1 0x129c18d4a2184f6 0x19cc42d44a78952)) (q (w 0x20c641885da8953 0x13e427b801f035d 0x289621885b89447 0xc6a513c5550ad1) (w 0x113418d4a298a3e 0x146c27b4a2b88ae 0x13dc1a589a6945b 0x28be14a85a4934f))) (q (q (w 0x16ea518c5150b75 0x16942dc4a338a3e 0x28de27a82b2946b 0x18b6305862d03c5) (w 0x28e638486df0aed 0x133251dc2990b49 0xe2c4cb4a3d8912 0x149c0c385a4947f)) (q (w 0x132442084789483 0x1c341e68a1a9083 0x286e2cf85b88e1b 0x136a521c0cb085d) (w 0xbdc18546658cca 0x291e13d8998948b 0x137626e862b0c15 0x201a524c3670749)))) (q (q (q (w 0xbbc4eb4a4b86ae 0x1054525847493af 0x13da526c6830d1e 0xd2c4c94a4f8666) (w 0x1fa42164a51874a 0x19cc1b147e9866a 0x14540d84a5390b6 0xdc41d24a558a42)) (q (w 0x276e21d89da94af 0x277e3f489df0759 0x15e252cc3331012 0x10b252dc59704c6) (w 0x26d41998a590152 0x17541c381fe94b3 0xc5c19489fa83ff 0x3c3388326870f))) (q (q (w 0x13b2007c4ed0c52 0x29320cac50b032a 0xc742754327879a 0x18a600b81ae8a17) (w 0xc2c28082370ac9 0xe2c48b46718b6e 0x26fe4df85b0949b 0xeaa52ec34d0749)) (q (w 0x38c2154a5f86e6 0x15a2531c3e114c3 0x14544048a65871a 0x29a620f83a494cf) (w 0x26a2535c2590315 0x1c3c1d649a9862a 0xa9a387c3331012 0xca442749bf937e)))))))) (q (q (q (q (q (q (q (w 0xe343364a6d862a 0x29be03783aa8cdb 0x2462532ca651105 0x14644a9466d8cda) (w 0x213c1a6888292a7 0x29c618a85bf0b7a 0x16c236dc38b0db5 0x14044414a739002)) (q (w 0xc741b284eb14eb 0xcda53bc3ad0756 0xfcc1f34337835a 0x10b405489b494f3) (w 0x2944b04a7b8666 0xd444054a7d815a 0x1a2c3704a7f89ee 0x28b61958a2c8dc3))) (q (q (w 0xeb2540c1c7035d 0xf3420b432d865a 0x2a161e684149507 0x2a1e19483e1084d) (w 0x2a262c983cd0de5 0xb42459c7ed1165 0x11fc1d24a8b8c0a 0x213a547c32b151b)) (q (w 0x97c1574a918696 0x2a5630382d09527 0x15a254bc655054d 0x19a254cc31b071e) (w 0x259427f466981a6 0x145427b4a9b8666 0x2a7e2008a3a953b 0x1322550c5b9061a)))) (q (q (q (w 0x2a8e24d88319062 0x16dc552c3fd0b49 0x95c129818a954f 0x2aae14c85b69553) (w 0x282a556c49b1415 0x1ff2505c49b02d2 0x16644f04aaf85e6 0xa245004ab18b36)) (q (w 0x152442d89e10c56 0x175c24b84990a1a 0x17642d785ab0192 0x1a7c38285df0b26) (w 0x1a8c3f386a110a6 0x143c16185b08513 0x49c23b462b8bbe 0x2ace16b82ae9403))) (q (q (w 0x2ad600d80a90015 0x176a55bc4470ccd 0x143c4f04ab985de 0x264137450f8a1a) (w 0x9be03583aa8133 0x12ae25684ab0635 0xd9c3f24abb899a 0x5c1148a80957b)) (q (w 0xc642df884e9503 0x15bc0e4822e957f 0x2b0e12482309583 0x8d2562c3f307c5) (w 0x21b247ec8fd0366 0x244a436ca85079a 0x235c11a491387f6 0x289c48f4ac78466))))) (q (q (q (q (w 0x2b2e0d084f89593 0x25da566c53f0ad9 0x21ac20a497787e6 0xbec1864acf88f6) (w 0x2b4e17e896695a3 0x1fce2d887f309dd 0x8ba56ac1c90365 0xbd40c541a18342)) (q (w 0x82c2b64ad785ee 0x2b6e093864a95b3 0x1d6a46bc8d70465 0x20244304add846a) (w 0x5a43a14adf8976 0x2b8e1e1876695c3 0x2b9624380a50015 0x135c46184c70fe9))) (q (q (w 0x16fc3b744c78ee2 0x2ba6177874295cf 0x77400588f90266 0x20443af88950a92) (w 0x16fc3b5811f130e 0x20742e184870b8e 0x218425d88090ed2 0x242c453853495d7)) (q (w 0x2254177854903ba 0x170c2df875f0ed6 0x2bb640e85dd0b8e 0x242a13fc2ef04fd) (w 0x2bbe177864b11ca 0x12242538aed0e85 0x20743f2875b15d6 0x12ec3b688090ed2)))) (q (q (q (w 0x12ec43088f310c2 0x1c1e38384ba95d7 0x19e19a8067074d 0x240c10f88af0a69) (w 0x13ac35e86b50c86 0x1dac44a850103ba 0x171c2e1895d0ebe 0x1da42f085bf090e)) (q (w 0xeac02b831d1012 0x207443084bb074a 0x151c35c89ae915f 0x2254325827f0cb6) (w 0x20742e185bf0ed6 0x4e4099875f0e86 0x1a43ad88af023e 0x2bac1d283ab063a))) (q (q (w 0x20243b4881d07be 0x2a09cc8610976 0x218403381390e0e 0xcd440940678976) (w 0x74c0ee8adc8273 0x240c071853915aa 0x1d7c22686b50856 0x171c336888314ee)) (q (w 0x1da418d85bf112a 0xd5c1d683330652 0xf7c477876b06ca 0x19c1b881390016) (w 0x9fe430881d0976 0x19b4328818d09fd 0x1dbc27185c70ebe 0x28641b2831b157e)))))) (q (q (q (q (q (w 0x1d6c02b88ef0ed6 0x28ac3b882bf00d2 0xd9447a872d084e 0xe8c21780e30eba) (w 0x4e400583df04fe 0x2074033837110c2 0x634110427f8976 0x1c1e4e288608ca3)) (q (w 0x1d6c2e388d711f9 0x13c43ae818d0332 0x1b1421586b70e0e 0x22542638955089a) (w 0xc6c1ef85bf0ede 0xca41d187690016 0x218418e8333066a 0xdc41b283570ece))) (q (q (w 0x9fc3b684bb103a 0x113603388ef0ed6 0x28ac3b8889d15cd 0x131e1ef84270862) (w 0x218426381390015 0x20741b8836506ae 0x19c477876b0976 0x131e226827f0eda)) (q (w 0x28ac53f85bf09c5 0x218409c800b14f6 0x1da209cc81d0976 0x9fc2268139098e) (w 0x19c477836506e2 0x19b2033c81d0976 0x109c51581399432 0x9fe25d83a510c2)))) (q (q (q (w 0x12ec430892915c9 0x9fc3b6444d903a 0x19c38a87670786 0xd941d2427f89ca) (w 0x9fe40e84bb04fe 0x15b41ca820d00a9 0x2ec0de8626898f 0x52c27884eb0c62)) (q (w 0xd8431086b30cea 0x7840ec87010dea 0x151c45488f90bb6 0xe5c1be83bf098e) (w 0x5a424d83c30eda 0x177438a874305de 0xad435988c88177 0x22c4471875d0dea))) (q (q (w 0x126c05d8a2b1186 0x1d7c3b788950e86 0x16fc08f80ab0266 0x207423784870b8e) (w 0xc743b580670ece 0x108c25d83350016 0x15b205dc86104fe 0xf0c3b681bd84a2)) (q (w 0xeac18d806f071e 0x1c543b380bb07f6 0x9fc19a832900ce 0x230a05dc4bb10c2) (w 0x1d7c45885910b72 0x1d0c3b788950b8e 0x1d7424484a70b7e 0x2ec2158707089a))))) (q (q (q (q (w 0x12ec13f8329103a 0x22bc3ad40bb90c2 0xeac1e1806b0eda 0x1c543b384bb0176) (w 0x2ec25d881100ce 0x11362c889508177 0x238a253c811090d 0x10ac429809f089a)) (q (w 0x19b453b8a2b0d6a 0xbbc45485490eda 0xe8c1ab84e50936 0x27e19483650636) (w 0x1d74226c2690af1 0x101c46287070b22 0x29dc51586b50856 0xdc427288610cda))) (q (q (w 0x207425d83650636 0x27c3a180c111e2 0x11fc3af876f112a 0xc6c00585c70b7e) (w 0x2ec1b283710746 0x218413f83350652 0x1c543b3881d0976 0x16e204fc76b00ce)) (q (w 0x1d9a05dc5bb1482 0x19c060c71511e2 0x20844ad84ea80cf 0x1b2c36286430d6e) (w 0x9fc2a3853484ff 0xe43ad839503ba 0xc7402b800b00d6 0xc6c1d283ab130e)))) (q (q (q (w 0x120c3af806711e6 0x1dac25d85c708fa 0xf7444a83d907be 0xe6430881d013e) (w 0xe2033c6dd0aed 0xa0a01cc81d0b86 0x154c53f409f852a 0xd942718a2b0636)) (q (w 0xe43b4833311de 0x21841ec83dd0976 0x2ad4216427f903a 0xafc54b4407884e) (w 0x1c1c2d5875d0dde 0x1dc4461872d0196 0x9fc515844f12c2 0x14040c684070862))) (q (q (w 0x1dbc27184f709fe 0x1da419985e10bba 0xd9447788610072 0x16fc25d881d06e2) (w 0xe43b48adf103a 0x9fe2e387888073 0x15b2203c0150015 0x231c2bb44bb8492)) (q (w 0x85c29a44c78192 0x1ae4363856509da 0x154e37e85dd0c06 0x175a318c0a70015) (w 0xd2c19e46dd8a9a 0x1c1e1ef842f0856 0x60a408c3b90e3d 0x14544684813847e))))))) (q (q (q (q (q (q (w 0x21860d38ac6903b 0x23f2454c1a90565 0xeb41d583330092 0x13fc0e481ae915f) (w 0x196416848b189ee 0x24741f9842c8cb3 0xd4427e48c7866a 0x235e19984fe9193)) (q (w 0xac2471c3331161 0xacc0d88187050a 0x66c0c888be91df 0x15de26b857691eb) (w 0x15ea494c23d0e2d 0xca405d495184d2 0x1644467856492b7 0x233e2dd85b90a02))) (q (q (w 0x86a4d7c8c50af5 0x9a41514a418c86 0x8e01181c4952f 0x29120e2c41f0759) (w 0xd5c29c4abf84aa 0x2b9621183ac95bf 0x2bae1a8834d0859 0x13c429c89030d69)) (q (w 0x23bc00b82b295db 0x5c00c84fe95e3 0xb340c68a928033 0x2bce32186070436) (w 0xeb245cc8b90bad 0x13e257ac883069a 0xba41664af78a2a 0x2322180c30104c2)))) (q (q (q (w 0xe2c1bc48c98656 0x2bee1a6833e95f3 0xcfa57ec5490bad 0x163c2e44aff8696) (w 0x13402788be9603 0x48c05a814a9607 0x2c1626b85788247 0x1c52583c3b90e2d)) (q (w 0x4fa584c76100ba 0x1e5a585c03908a6 0x18fc1114b0d9022 0x21460cc8850961f) (w 0x1d9a588c9710ea9 0x1322589c761076a 0x2c4c3b64b158936 0x2c5e1da87609627))) (q (q (w 0x24142f14b198eda 0x78c2fc8634920b 0x8bc10281f28c6b 0x20f641e875c9637) (w 0x2c7617185c10505 0x242a58fc3b90ec1 0x17842ef835b1146 0x177c45c85ac9147)) (q (w 0x2c8e1dc87149643 0x2c960d380dd0569 0x2c862a485031641 0x15b2593c2d9045d) (w 0x164c4234b298412 0x283419d4847879a 0x2cae35984ec8677 0x23aa596c42d07c5))))) (q (q (q (q (w 0xf0c38948eb876e 0xf0c3c44b2f8eaa 0x2cce3c78b318e2e 0x2cd63c783c30e2d) (w 0x1caa59bc35b1181 0x14a259cc759088e 0x18e44094aeb95d6 0x17f435884da9027)) (q (w 0x2cf648d84d29677 0x1a5259fc3b50e49 0x69c15a467b8cf6 0x123424d874c8d2b) (w 0x1e7e2c9879e9683 0x1c9a5a1c5930f9d 0x164c3db47278b26 0x2d162e281f08f6f))) (q (q (w 0x10fc2f085df1511 0xb8c0538b1c9513 0x2d2626b877a968f 0x19ee2f0867b08f1) (w 0x267e2f085df133d 0xc325a5c3c30e21 0x2d3e0c58b4d85ea 0x62c17a827705c5)) (q (w 0x2d4611382470496 0x20463cb88110f7d 0x20444758b3f0e31 0xc5418b84b48e33) (w 0x1b5e5a086d691d7 0x1daa59fc8eb09a1 0x15243b54b418b8a 0x91c1258b4e96a7)))) (q (q (q (w 0x39a5abc85f16ab 0xc425acc42b130a 0x6c1194b5796ae 0x9240c54b5b802a) (w 0x13825aec24d0493 0x26aa5afc5450b7a 0x16dc2dc8b6186a2 0xc5c4d585ba96c7)) (q (w 0x26ae5b185a507fa 0x6fc14583850db1 0x15942eb85d503fa 0x89415746d98bce) (w 0x2d9e281856496cb 0x4fa5b4c17f09a5 0x14542b54b6b885e 0x2dbe1db871496db))) (q (q (w 0x15ba5b8c5210add 0x219442f4b73849a 0xd6c3b24b7584e2 0x2de644a876896ef) (w 0x176a5bdc35b08f1 0x18c25bec54705ca 0xabc159806b00da 0x23ac2664b7f8466)) (q (w 0x6044c98a511703 0x9f405880d901c6 0xeac03580690016 0x52c50080b3078a) (w 0x1c0437a86210d1e 0xb14237813d024e 0x2c60d381630282 0x2c45be890b1159)))))) (q (q (q (q (q (w 0xd5c1ad876116fe 0x11bc2e4849505de 0x22142f085df0a5a 0x2c6188830b058a) (w 0x23042a385491159 0x2c62ef85e10162 0x13aa456c8530d09 0x1c19e406780ce)) (q (w 0x14d25bfc3e713f6 0x12343b24b8383ba 0x1bce21f86f2970b 0x2b525c3c2b10eb9) (w 0x2e2600380a90562 0x1d9417785c70ebd 0x13440bc8743092a 0x1be448f4b8b8912))) (q (q (w 0x6a44cb8b8d88c2 0xb043ae87710566 0x3fc08280cb056e 0x2143ad85fd016e) (w 0x159411e823f0482 0x1c0437e86150c06 0x19bc3b08b8b0bae 0x12741e083b90eca)) (q (w 0x1d0c3968715092a 0x58c0bc817d02fe 0xe1426684d10862 0x16ec3b840858912) (w 0x170c3b541058872 0x2e2e2a486158eca 0x14840c5821315b1 0x2b6614c8ae30eda)))) (q (q (q (w 0x2b645c7c17d09a5 0x94c3ec4ad98b66 0x1c540bd83110fb3 0x1fb256cc29915b2) (w 0xb64157822f10be 0x62c17f81c905ae 0x26d42934b918532 0x149a5c9c31707ee)) (q (w 0x160421389b50652 0xed43b08b930b4a 0x614109856d0eda 0x132421d87631722) (w 0x176437a86ff0d4e 0x1d9c3a185e90936 0x58c0bf81750072 0x164417287d90622))) (q (q (w 0x2b6439685b30532 0xcfc1c5884e95b3 0x1ffc3854b919326 0x49c4e047ff89ae) (w 0x10fc39749c18606 0x10fc3b84b938f26 0xb1441e4b958e5a 0x2e66109856c972f)) (q (w 0xc34188829913e9 0x10fc39b4b9b8b72 0x10ec3e14b9d8872 0x1cca3a0cb9d0e82) (w 0x1cb2399c7a3088e 0x1dc43b38b9d888e 0x2e6e21889b11736 0x2e6c5cfc24b0621))))) (q (q (q (q (w 0x161c05782849737 0x1ccc3d64587852a 0x54c18547338e82 0x5e45714153827a) (w 0x94409e876d15c7 0x4f61628b9b02a6 0x54c09e824f0e29 0xaba09ecb9b058a)) (q (w 0x161c1584153852a 0x24e40c04ba18856 0x2c09b8045007e 0x16e45d080e501c6) (w 0x111c21d87710ec6 0x24e639687670862 0x13325d1cb1f0ed9 0x10c409e89390902))) (q (q (w 0x4f65cd8b97058a 0x2614240c0e30015 0x39415949398856 0x24e41ef800b034e) (w 0x2e9641a85d69273 0x2e9e251836b090d 0xd3419488831745 0x12402182349753)) (q (w 0x2ea418d84a1090e 0x5fc38a8ba70b86 0x12841b884869757 0x170c5d4831b131e) (w 0x109c5d38bab0352 0x5fc38a89390c02 0x10fc22387630ece 0x2e6c5cb84310ee2)))) (q (q (q (w 0x24525d4c72d027a 0x16ec2138ba7069a 0x3a2300c9390c02 0xabc0548915834e) (w 0x225249cc5870562 0x2eae27685c30b7e 0x12241648adf090d 0x225417785d90af2)) (q (w 0x16fc2e1876f0ed6 0x240c46288530bbe 0x6a43b48bab0d6a 0x29c2ac4adf831a) (w 0x24e456f82b3055e 0xb140bc87430c02 0x16ec28085b90b22 0x109c1a6898e8c03))) (q (q (w 0x17641c483129273 0xb2416386810a6a 0x23144298579013a 0x225427686b51206) (w 0xabc0c681a90ed2 0x170c2ac876f0ed6 0x1d8c5d080e30b7e 0x1d9c222843b0882)) (q (w 0x16ec2c885010c02 0x10c43968ba90b72 0x2e6c5cb85df058a 0x13b204ec46f027a) (w 0x93c3fc413d93a2 0x2194185876d058f 0xf0c56c87148593 0x15b4109818a8713))))))))) (q (q (q (q (q (q (q (q (w 0xe243b68521088b 0xb2616483070532 0x1d9a300c041045d 0xed43b642c98592) (w 0x16e416485ba8d03 0x10c43b384470ee2 0x152446742c98e5a 0xee41a3808314a6)) (q (w 0xbfa041c5df0862 0x219414c89d19732 0x20c3b68ad984a2 0x11e4028804d07de) (w 0x1a3c0a6814b1402 0x176438086f50c42 0x177c162849505de 0x16443a181270bc2))) (q (q (w 0xabc05382848107 0x20c2dc4adf8566 0x5e43b281630862 0x274164817f0e2a) (w 0x67c0c540839736 0x13c4ec85ac9743 0x52c0a680fb00a2 0x1c0437d86210fce)) (q (w 0x110c22488c30cbe 0xf6c2c74ba98ee2 0xa6c0d480c709be 0x298c13a85bd055e) (w 0x21943b68ba90ede 0x10fc3b187430862 0xf6e143872d0ee2 0x23043b0835704dd)))) (q (q (q (w 0x16f43b585491146 0x17842ef8ba90ede 0x9be093849505de 0x14402786e30b59) (w 0x52c0a688c301f6 0x16f431087e70ede 0x2df42af87010df6 0x9bc3b6856d1336)) (q (w 0x38c0d4800b0ed2 0xa4415882af01ca 0x110c0b183db060e 0x5fc38a849505de) (w 0x5e43a181270862 0x1dc421f87630eca 0x274164872d0106 0x6242ef8b971736))) (q (q (w 0x14433f426f850e 0x2ea4091814d1402 0x1bd43b686210d1e 0xa642ec88650e02) (w 0x58c143826f0b22 0xbbc24a84430892 0x20c3968771087e 0x5fc38a8765024e)) (q (w 0x27416481790e86 0x9be5cd85df0bc2 0xc4c09183d71401 0x1bd41ac86210d1e) (w 0x152448588c10e02 0x177c3b785bd0ed6 0xc4e17784950bc2 0xb0405b8265051d))))) (q (q (q (q (w 0x230c32f8ba90e02 0x10fc09385df0626 0x12543b884430892 0x2744432428f85de) (w 0x9bc147876d04a2 0x1c5439681630106 0xb240bc874302fe 0x2743b28b9b058a)) (q (w 0x412041c2c5110a 0x384015876306aa 0xa5c08b811d01ba 0x92c123824f0316) (w 0x2e3c3b3830d0622 0xedc3b0409d8862 0x9be2168762820b 0xd3c2dd87710872))) (q (q (w 0x10c45c7876706aa 0x20f4442809d021a 0xaa147c083058a 0xa3c159819f034e) (w 0x221404e817b021a 0x436162883d0106 0x1dc421c842b0ec5 0x2841fc84050b72)) (q (w 0x28621882b10232 0x1dc42dc8ad911e1 0x28407087630872 0x5ec0b88715021a) (w 0x10c45c78767013a 0xb14442883d0106 0x2760bd87f88107 0x22ba050c0e10ec5)))) (q (q (q (w 0x1804119410d80d6 0xa3e22f84d28233 0x1dba164c2591379 0xd6c567434f8b7a) (w 0x163c3b283c5024e 0x34c5c343d78b7e 0x1aec345841b0196 0xc841eb889509d6)) (q (w 0x16cc1c689930ec2 0x15bc2b687430a02 0x1184218825102f2 0x1d8c232872d123e) (w 0x1da43b584df08a6 0xf6e5598ade87af 0xf6c42f8b271079 0x2a0c370857c87f3))) (q (q (w 0x7241194601879a 0x2bec1d6467f839a 0x1b8618a8af48d77 0x228e213834d0b75) (w 0xa3a457c2f90619 0x164414d4a63895a 0x17640598ab384be 0x210c429814b059e)) (q (w 0x244a059c2ef0c3a 0x10844bb461d88a2 0x2b660b88ad092ef 0x242a32fc5e50cbd) (w 0x12f4541490b8bce 0x1a5607286949507 0x258a451c4571145 0x12fc38649638632)))))) (q (q (q (q (q (w 0x436002810c8e1b 0x1ba2577c5e715dd 0x17ac40146e98bbe 0x250e2f289429007) (w 0x2b3a37cc3150df1 0x17a45054acf897a 0x233e2f388ce9417 0x1d2181c30315e5)) (q (w 0x276a039c073000a 0x12f454240758972 0x115e22b83868973 0x2dd2366c5eb0d99) (w 0x12fc35649db8522 0x21b625e886c8d5b 0xc9a260c4c113b9 0x544f94327897a))) (q (q (w 0x27ce24e89e093bb 0xeaa542c4d709d9 0x13d456a4af386de 0x1a9c264401f803e) (w 0x177c5514af58936 0xedc3a44aa38bc2 0xbbc5514b278e26 0x2df610481f296eb)) (q (w 0x2df25bac08316e9 0x1d925c3c22f0232 0x2b4c1854b8f8b7e 0x2e5c5c3819f1737) (w 0x2dd43a182c5110a 0x14fc1174ba98a8e 0x1d0c5d48b9b033e 0xc440b18b9716ea)))) (q (q (q (w 0xb14442856d0a8e 0x2eb657d83a49753 0x2ebe185887f05fd 0x2e025d8c91f0b71) (w 0x3a41584bb3926e 0x13342e188ea976b 0x6a45d8852906a2 0xbfc14c8187175e)) (q (w 0x2e5c2ab85550616 0xb14442856d0ade 0x2ede18a855e975f 0xc544cd83d70a51) (w 0x84c17f82910abe 0x5e42f0830b058a 0x22145c381a9033e 0x5e45d78b97058a))) (q (q (w 0x15bc1888ba90ece 0xc8427743d78ada 0xa1400381b09753 0x2ee614883db175f) (w 0x12ea5ddcb870ad9 0x5415944bb8426 0x2ede5db8528977b 0xacc1578bbd0c61)) (q (w 0x2f061198119177f 0x2ab62f085df1559 0x16fc3b580b10ec9 0x67c56987430b7a) (w 0x22141858bc10352 0x242a058cb97058a 0x2d8a5e1c6a110a6 0x1241d54bc58352))))) (q (q (q (q (w 0x2f261628884978f 0x2f140d482991355 0x2c41858bc91782 0x2c8a058cb9707ae) (w 0x5fc5914bc180c6 0x2f141594bcb8ece 0x21d62f08874979b 0x14ae27c8a0d0a55)) (q (w 0x2e5a5d1cba30e29 0x2efe08c8233177e 0x2f3e3b3817f0e29 0x1d845e5c3b51795) (w 0xa2414684dc97a3 0xa2635187e70192 0x1dba26ec5df0fe5 0x2f4418846a39186))) (q (q (w 0x1dba5e9c3d70eda 0x230c24a8bd5971e 0x1b9458180c9029e 0x33406880ef0c42) (w 0x224443a86bd0d66 0xb0416185030106 0xeec40940ef8ee2 0x3242cc8ab10aca)) (q (w 0x140c2ef86d10dca 0xd7c1e38a009027 0x1dac24a88c106b2 0x1dbc5d585bd0eca) (w 0x17842ef88c31562 0x17621afc7710a06 0x1b9c42985d713e6 0x1a3c359835f0192)))) (q (q (q (w 0x3bc192831f1026 0xb0c160830b05ca 0x58c0c680830bbe 0x2c43b883d70eda) (w 0x2e5c5df81a90ed2 0x5fc38a817d0e5a 0x3be18881790e86 0x1dac24a89370ec9)) (q (w 0xd7c1778b210dd2 0x137418f8325063a 0x16c437286b30d1e 0x1dc428180830bbe) (w 0xd7c120802286bf 0x1d0c07785b10dda 0x5fc0bc872d0e2a 0x63404185df02fa))) (q (q (w 0x2c43b885030622 0x2e5c5df81a90ed2 0x8e5e983d70eda 0x1c54077c0690759) (w 0x13741afc31d0786 0x22421e3c5030106 0xd7e37286b306be 0x154434f82891655)) (q (w 0x126c5ba84c90a92 0x20c2f085df05de 0x27439642898a06 0x20c1af82890c56) (w 0x1fe2144c3c702c6 0xa243a1835f82ea 0x63401187670513 0x1da405887710622))))))) (q (q (q (q (q (q (w 0x1db45cb8bbf0352 0xc4a011cbd307ae 0x1a8c2df87650782 0x8c0b188c30b32) (w 0x5fc38a817d0e5a 0xa243b381790e86 0x2e5c0d4876917a6 0xf5c3b680b10ee2)) (q (w 0x8e5df818d0622 0x17642eb84951715 0x177c06486e710a6 0x1d0c17280230106) (w 0xa243b381790616 0x2c43b88311031a 0x1db45df81a90ed2 0x2f245e98b9707ae))) (q (q (w 0x2c6581814e8047 0x8a144c48f1081 0x2b3a163cbc9058e 0x21840054313879a) (w 0xf1e1d5837106de 0x1b41ebc06b0015 0x140c41380c889bb 0x20c2ef87711186)) (q (w 0x15922a8c023046e 0x8dc2ef8085134a 0x1d9c2e1876b0a92 0x274a042c023058e) (w 0xac4157801b0452 0x16dc2dd829508c2 0xc542c88bb08c57 0x18ac2808527010a)))) (q (q (q (w 0x15845cb84e50aa2 0x1dbc12582470316 0x170c3b585490b7e 0xee43b082c70ece) (w 0x2f24011824f0e2a 0x198c00e8630810b 0x24fc50684ff0566 0x138c04287690352)) (q (w 0x1d845cb85c30b7e 0x8c12787150772 0x137444f40859792 0xc34139817d01d2) (w 0x6a444382af0566 0x154612582470316 0x23aa315c06d116d 0xd2c26984cd02f2))) (q (q (w 0x18c41574663867e 0x198c1d6822900d6 0x8c5e485510c56 0xb2c5764663972e) (w 0xd5c189876b112a 0xeac3b78373063a 0x69c13a800b075a 0xac449e818d0452)) (q (w 0x15443b486630566 0x20c20480850eca 0x2e5c12582470316 0x93c38a83b90ec2) (w 0xb1c3b38bc90046 0xeac1b489108107 0x24f411481a70016 0xaac58040858566))))) (q (q (q (q (w 0xc6c11a84cd0802 0xca4199842309be 0xdcc1b48049084a 0x2c1d683ab078e) (w 0x214071862b09ba 0xee43b080830ec6 0xb1c3b3824f0e2a 0x2f240118b97058a)) (q (w 0x16dc14a82b08107 0x140c2db8770810b 0xbbc32f42c78a02 0xc4e19d84fe8597) (w 0x14e219dc5930f55 0x177c14443c786b6 0x20c47b42898bc2 0x4ea011c0231792))) (q (q (w 0x253c2b64083814a 0x62c16c8ac08aa3 0x21941288a4505ea 0x198e011875f0c57) (w 0x2192374c19f055d 0x12ec43246ed85ca 0x1eae1aa802c8977 0xe94409c47f0999)) (q (w 0x15b42a083a4904f 0xff451d48419212 0x148418585bb0b6e 0x9ec0c5886184b2) (w 0x221442f8abf13b6 0xb242b748758cc6 0xac4157801b14aa 0x227e331885f10ea)))) (q (q (q (w 0x29447bcb4505c5 0x1714271493d8012 0x3a421184f713a7 0x167c186810f127a) (w 0x9640d8889f05ea 0x29542dd85b70ade 0x21d415882af0036 0x198c42f8885157e)) (q (w 0x110c16187fc90eb 0x14042d585ad113f 0x15342a583b30ad2 0x240c3f385370a8e) (w 0xd6c10e863b0c7a 0x1dc43b28b091186 0x1d84396876b0e2a 0x124361875b0ede))) (q (q (w 0xa1c2ef81d30fc6 0x62449e80e9031a 0xac400d81b1110a 0xece0c3885f055e) (w 0x16ac2d681fb113d 0x1bd4280821d0baa 0xec427b86430fce 0xd0434c86930d1e)) (q (w 0x125433d8479063a 0x1d0c58488c306b6 0x1dac38a87710eca 0x1d6c3b787610e5a) (w 0x1b0c27185e10bbe 0x47c01f8047026a 0x63414383b305c6 0x24f407481870362)))))) (q (q (q (q (q (w 0xabc00d88850312 0x17042e3885f0562 0x96c11b887513de 0xabc00d800b0616) (w 0xbd442f82b1127a 0x198c442818913b6 0xf3421c899e83f7 0x1dc43b287670ec6)) (q (w 0x17042e386d70ede 0x7ec0be80e102e2 0x276c43a82b10196 0x221417a830d02c6) (w 0x1d9a0fdc66310be 0xc2a082c715020a 0x384158421d84b2 0xec60fd82c88683))) (q (q (w 0x111c21c80a10e59 0x1d9c3b788c3155a 0x16b2050c7710e86 0x29140c543b394ea) (w 0xec40fd8663110a 0x15bc0e483f88cf7 0x221433d830b0b82 0x7ee1d881fb0cc6)) (q (w 0x10e4396817d0ecd 0x5d43a143b1887e 0x16b422489d887f3 0x246a331c5df0b5e) (w 0x7241ed467b895a 0x135c09e85d68fc7 0x278209ec5df0a92 0x71c51048758782)))) (q (q (q (w 0xf0431c489f948e 0x13342158b9093b3 0x27be0d4852a93b7 0x29124f9c2710315) (w 0xfdc2d24a0d848e 0x29d62c987d2948f 0x2ac63ac84950f71 0x1c02560c19f15ad)) (q (w 0x13c485814d0c42 0x2a243b84acf85e6 0x2a263b2872d0ede 0x140c2bc88ab0ac9) (w 0x18b2455c5df09ae 0x7ec3fd41f783ee 0x5e43b3862d82ea 0x1d0c576c83d16ae))) (q (q (w 0x1332179c2f31603 0x2c7c38a4b21923e 0x2d162e387649657 0x2e2e41e8b75892a) (w 0x164c3c04b979602 0x2efe125830a9757 0x21cc3518a3f0ec5 0x1a5c37a84750baa)) (q (w 0x14dc1bc86c91136 0x17842ef81d303d2 0x17041ab8b9710be 0x1dac2a485c70eca) (w 0x7ec3b6883d0b8a 0x11d443987628d93 0x34c5414bc98bc2 0x1cb43ae876f0ec6))))) (q (q (q (q (w 0x17045e48693109a 0x2f4e41e85c70eca 0x1dc41e582bf0cc5 0x11d4396875d0ede) (w 0x1bd437d868f0fce 0x2f4c51f86a30baa 0xdf41c584cd0862 0xbc417985e10bbe)) (q (w 0xd5c0be8b971602 0x15242e387650b82 0x20f45ab85c50ed6 0x17525ebc1fb0eda) (w 0x10c437a85b90d46 0x24445e48bd30d1e 0x39c58e82e3052a 0xde40028009008e))) (q (q (w 0x15243648bd706ea 0x17042e3876b0eca 0x1db42ef83570b8a 0x5f45cb82e503f6) (w 0x1d8a1bac83d16ae 0xeec33146c99512 0x1dc415f85af0886 0x177c39687150eba)) (q (w 0x5f40bf81fb0eda 0x1bec3f3883d16ae 0xbcc2ef86a30baa 0x17045cb8b0105e2) (w 0x20f42e2876b0a92 0xc2a178c1fb0eda 0x21a423b811f16a2 0xb942f0841d0d0a)))) (q (q (q (w 0xeac26e880701a6 0x1d941ba8b9710e6 0x5f4396885f0b8e 0xbce41e875d16ae) (w 0x265c331c4010175 0x7ec1ba88091223 0xbcc3b1845708a6 0x20f42e085c705e2)) (q (w 0xbc41798763132a 0x7ec3b68715163e 0xbc641e8b5702fe 0x1db441e8bcb16ad) (w 0x297429342f383f6 0x297611383aa86eb 0xc2a544c5030b59 0x2740c04b1f85ca))) (q (q (w 0x2d5c42f8b1f049e 0x5040fd876d107a 0xbc617887671602 0x20f4580c5491681) (w 0x1d9a58fc1fb0eda 0xbcc3b04bc982fe 0x2f5e2e2883c97a7 0xfbc0f186370cdd)) (q (w 0x5340a5847703f2 0x78e01b80230bc2 0x1bd435982c709d9 0x1a8c2d184950baa) (w 0x171c4d588950eca 0x1d0c0d087690b82 0xbdc17a82f90316 0x7ec3b6883d0bbe)))))))) (q (q (q (q (q (q (q (w 0x8bc0c68bd7163e 0x2a0fcc30b10be 0x217c26e823511a6 0x20245bc8534858f) (w 0x21cc1ab81e30ec6 0x21742f0847708f2 0x17043b58b5702c6 0x78e41e85c70eca)) (q (w 0xb1c2db810d0d91 0x47c1718277052a 0x5f42e085c703c6 0xf0c1dd85010ece) (w 0x226c30185650692 0x1bd437e86210d1e 0x1c545cb890b0e02 0x62c57687430eba))) (q (q (w 0x93c123824b060e 0x217c2ef81f9046e 0x7ec3b6883d16ae 0x2f5c3b58b1f05e2) (w 0x2dc58141f997a6 0xb1e0a6814b016a 0xe09780030c31 0x2d121a4cb750e85)) (q (w 0x5e43b383ef891a 0x242c1a4883d16ae 0x1dac17881fb0eda 0x217c41e81f903d6) (w 0x1d0c5c581e28693 0xeec3b0876702f2 0x226c5e583c30782 0x1c0437a86210d1e)))) (q (q (q (w 0x7ec3b68b570692 0x7e40f58b1f05e2 0x52a0f1c85f107a 0x242c07887010c42) (w 0x1d0c396849b1546 0x5fc0ba817b0ece 0x2d5c0b181e30e2a 0x2c7c17881fb0eda)) (q (w 0x20f40fc81eb0ed6 0x170444a41e390be 0x1d8c41e88090ed2 0xc1ad87610b47) (w 0x25c01180d3019e 0xd41ab85350eba 0xd2437a889b0a6e 0x7ac3b58b1f03a6))) (q (q (w 0x78c42f883d03f2 0x5f404e8766819f 0x1db441e8b5703c7 0x33c396434983f6) (w 0x8fc46740cf8692 0xaec3b8860b08a6 0x943b182b7057e 0x7ec3b685e1082e)) (q (w 0x184c0678b1f05e2 0x6043ae87150d16 0x20f45ab814101da 0xaec07d80b0804b) (w 0x8fc10040b1856e 0x53a07dc60b1606 0x187c30980fd0102 0x22412080fa8103))))) (q (q (q (q (w 0x2040a280b701f2 0x58c23980250162 0x187c30880cf16ae 0xd642f787150e02) (w 0x226c29b835b00c2 0x1db4178890b0dea 0x1dac58f81d303f6 0x217c41e81f903d6)) (q (w 0x1d7442e85f30c1e 0x19bc2888564804b 0x52c16380b90482 0x58c2ef8359004a) (w 0x1bf4301861f16ae 0x242c37a889b0a6e 0x74c0fd876d05e2 0x7e40f5876b163e))) (q (q (w 0x17ec38a885f107a 0x1861798360804b 0x94001814d00a2 0x58c01185fb0cf2) (w 0x226c29b861f16ae 0x1db4178890b0dea 0x1dac58f81d303f6 0x217c41e81f903d6)) (q (w 0x19e403040038e2a 0x14415b82bb0bfa 0x48c0a78081009e 0x33c0b18003016a) (w 0x1bd444d85370c3e 0x7ec3b682f11216 0x7ac3b58b1f03a6 0x1d7438a885f03f2)))) (q (q (q (w 0x532001c83d16ae 0x17da012c035009a 0xe942fe831d0326 0xf0403d87610cde) (w 0x14405c80b71796 0x33c0a6814b159e 0xc010835710a6 0x1bd444d8537004a)) (q (w 0x74c0fd876d1216 0x7e40f5876b163e 0x58c178861f10be 0x1d7438a883d16ae) (w 0x168c21b866e80c3 0x1d840fd876d0782 0x17f430b812f06b6 0x3fc15b82bb0c4e))) (q (q (w 0x51402780510102 0xd5c309876b0046 0x2d5c0b1861f004a 0x13e0108001107a) (w 0x185c097835913b1 0x90411f86270306 0x1ee0fd876d0046 0x2f2c02b83ab0ec1)) (q (w 0x2e405b807b0112 0x84030804f029e 0x1c5401280030002 0x33c3ae8b5702c6) (w 0xd5c29a861f0c22 0x242c37a889b0a6e 0x74c0fd876d05e2 0x7e40f5876b163e)))))) (q (q (q (q (q (w 0x1d82000c85f107a 0x5fc3b383b50fca 0x1db441e8b5710be 0x2b8c3a1400383f6) (w 0xd5c00187150002 0x242c37a889b0a6e 0xbc40fd876d16ae 0x7ac3b581d3163e)) (q (w 0x2dd442f883d03f2 0x65768743107a 0x437f8b751215 0x7ec3b68aed0e86) (w 0x7e40f5876b05e2 0x1cb2000c85f107a 0x2d3a000c0010692 0xe188825704a6))) (q (q (w 0x1c54011875f013a 0xc38a40258786 0x2ab45058163009f 0x186011875f0bc2) (w 0x1ee0b18169009d 0x9639680250ecd 0x1db2040c873133d 0x96012808983f6)) (q (w 0x27ca04ec1fb11e1 0xc24058c25304ae 0xbe404e871502ea 0x2d6011875f0002) (w 0x2784341831f0835 0x2a8c1e485970d3e 0x10ec4cf80610992 0x28428e87630ed2)))) (q (q (q (w 0xacc0e880cb01ca 0x27cc0db81a3004e 0x2c418582e505ee 0x7ec3b685e10bbe) (w 0x1d7c000827b0ede 0x1d9c3a181670046 0x1d9c05a87f9004a 0xc3a013c1fb0eda)) (q (w 0x4ea030c2f90c5a 0xaba050c2e30b8e 0xbd417b818b0346 0x8c3af80010142) (w 0x5d400140a18016 0x9c050809d0e2a 0x1d9c011875f0016 0x405887f8804f))) (q (q (w 0x7ec3b680230ebe 0x2860fd80c0813b 0x6c405ac6c3162d 0x95c15882af01d2) (w 0xb8c023803f0142 0x8c3af8001013a 0x140fd876d01da 0x9e0128767004e)) (q (w 0x9c18380030ff1 0x1db43b380230ebe 0x2c043b6402783f6 0x11e011875f03f6) (w 0x1dc42dd83890b71 0x11c5518431088e 0x59c0fd876d05ca 0x11e01287670e86))))) (q (q (q (q (w 0xc2a04ec5c10edd 0x9c0308027008e 0x9e3b380230ebe 0x11e17c813105c5) (w 0xb8c030c0a50561 0x10ec04040a184f2 0xac406580e30ec6 0x9e4023874302ce)) (q (w 0x8c3af8001004e 0x2912013c0250ece 0x242e281f10406 0x11e01380230ebe) (w 0x3a402480410169 0x6c0e381b103e2 0xc2c15882af0406 0x9407687670002))) (q (q (w 0x9c16e82d9008e 0x1db4011875f0b8a 0x58c186402783f6 0x288400d82b0808f) (w 0x27cc158408184f6 0x1d7a05ac01b0346 0x27cc15740b78b8a 0xee45e5804e819f)) (q (w 0x8c3af81fb0eda 0x3e628a85b6809f 0x97207dc0a505c5 0xffc08580c702ea) (w 0xa6c186830b127a 0x8c3af818b05ea 0x114c07440fd83f6 0xb8c1e180a50ece)))) (q (q (q (w 0xc341018715021e 0x62417b8a450fb2 0x8c3af82b101fa 0x16dc0e485b90eda) (w 0x3f60fd8b63035a 0x94c43d804f0ec1 0x6b407e89f3148a 0x1d7c5b184f50392)) (q (w 0x3f62db81fb0046 0x7407fc42301d1 0x43c2e284e309fe 0x149c18680230ebe) (w 0x734067820b03f6 0x8c3af82791442 0xabc2dc83510566 0x8c3af82f70616))) (q (q (w 0x5162e0875e825f 0x12543a1414f8046 0x10bc1a589168327 0x13343b341b78856) (w 0x7e634a848083a3 0x3a2100c0171779 0x9a120c45308ca 0x8c3af876707de)) (q (w 0x21413d8aa4804f 0x11942db80e90562 0x9c42d242c788a6 0x170455242f184f6) (w 0x1d82179c0230ebe 0x3a41ad8423075a 0x9403d80ed0512 0x47c09a803f0e86))))))) (q (q (q (q (q (q (w 0x171c171876b0eca 0xac417982990b8a 0x10c42db83fd05e2 0x416387670016) (w 0xaba012c0230ebe 0x2a941788189016a 0x9404085b707fa 0x9600080230ebe)) (q (w 0x1ee0d681fb16c5 0x734144c3db0615 0x9c4040812f0316 0x42d9807b055e) (w 0x1ee01280230ebe 0x8b2040cb5d045d 0xd4429381cd1782 0x14740c542c78eda))) (q (q (w 0x20409782c705e7 0x942d9862f0ec2 0xabc138807b0016 0x206011875f0002) (w 0xacc0408241004d 0x203dc07b0002 0x9403d85b301fa 0x3f62ad856c8103)) (q (w 0x2042d981fb1789 0x9603d8001004a 0x7240e68a210511 0x8c3af807b830e) (w 0x20601280010b76 0x1d0c2b284951349 0x1dac3b281610a92 0x8342e285c705be)))) (q (q (q (w 0xbdc2008405046e 0xabc06782f1148a 0x1db4011875f0bbe 0x14042dc859103f6) (w 0x20401280010b76 0x1c14439857a819f 0xaac21486d10ec6 0xfdc27a856504be)) (q (w 0x16944d5823705c6 0x177c0c48a4505ee 0x7ec3b680230ebe 0x16ec28085b90b22) (w 0x4be3b780250002 0x62c4f982f505c5 0x4011875f025e 0x12542ea40818102))) (q (q (w 0x1b4c09a88530e86 0x8dc00d85650016 0xb6c16f830b0562 0x1dac3b285490102) (w 0x177c2e285c10b8e 0x7ec3b680230ebe 0x16ec28085b90b22 0x9606780250002)) (q (w 0xbd44d581a50315 0x8c3af81fb05ee 0x170417180818002 0x9e415782b1014a) (w 0x4011875f004a 0x33e281813c804b 0x1db40c581a50ed2 0x1d7c0fd82f705ea))))) (q (q (q (q (w 0x63417280010046 0x164c067412f8b26 0x1dac097876e819f 0x17142e082d7055e) (w 0x1dc400080230ebe 0x140c044413d804a 0x1592044c0250ee2 0xc2c35982370da2)) (q (w 0x22540c6854909da 0x177c2e282af0ed6 0x1d7c000813d0b82 0x8dc18542898046) (w 0x1dac2a488ab058f 0x1dbc01287710b8a 0x8c3af813d0b82 0x7ec3b6828904be))) (q (q (w 0x8f438a40898112 0x1d8c1d883268513 0x14041dc8761149e 0x1bd437e86030aca) (w 0x1d0c38a84950d9a 0x8dc013817902fe 0x1dc42ef830b061a 0x2243b4876f004a)) (q (w 0x1d9409e85c109c6 0x8c3af85490b8e 0x73429540278ed6 0x9c0d4882d045e) (w 0x2243b480250ac2 0x1d7c00085c109c6 0x7ec3b685c50046 0x1dbc46180230ebe)))) (q (q (q (w 0x8c3af80250b82 0x9e112856e804b 0xac2044cbb70add 0x8940f8413d81c6) (w 0xb7e18585c50406 0x94011875f0102 0xb7c3af4081829e 0x1d9216fc0250046)) (q (w 0x214c32f84950b86 0xc441d880c90dce 0x1da4005813d0ec6 0x71c0d281a30ed6) (w 0x1d0c461818b025e 0xb9410282f905ea 0x1d7c040877105be 0x1db401280010046))) (q (q (w 0xabc0a7876f03f6 0x8c3af82dd0002 0x1045e34001804a 0x601280010103) (w 0xac415981a513e5 0x13c0008760804b 0x13e16a830a8003 0x4be2f289730cbd)) (q (w 0x53e44a850309d9 0x175a16ec2590add 0x2a9c2dd42df901a 0xd2628c856e864f) (w 0x92c0d0435984b2 0xec619087608713 0x1dbc1f7c5bd0ed5 0x101628e832687ff)))))) (q (q (w 0xc4426781cb1101 0x154c2eb442982fa 0x15242f385930a06 0x11ce0be8310886f) (w 0xe92288c2690549 0x146621380a913be 0x88228ecba50af1 0x9cc15745538fb6)) (q (w 0x17de1d5879a8b47 0x1ec2308c5151445 0x74c117461989ae 0x1dd40ee877c8c3f) (w 0x18be065842a8c5b 0x31bc2550ad9 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,63),(1,12550668433),(7,59485062437019035034756677438475403335),(8,130868802688602808906743815),(12,127008760782983),(15,128106460790951),(17,516155),(18,1040434330542112918),(19,1085495065290563751),(28,1835103),(35,1540129),(39,102816351125675),(48,100617260589203),(51,35063091988392191936053318),(57,113261375783055),(58,12618009843415447429145),(61,128105655492777),(64,13892935819),(65,981870491076845706),(66,1121523862846480534),(68,614091106010991057464523587752),(76,34456378341592113233592347),(78,1532018),(79,1103514961828012178),(80,846779546565165203),(88,842273747646161041),(89,69289822821467209631166137924623507482),(90,842273747176317063),(91,1925178),(93,75264561576132710451806408),(96,16107962512),(100,13872496542763753201752),(103,299616250293822049561925353510),(119,113812742463633),(124,136905574195431),(125,6936818042713054306451),(126,132504909906093),(127,8006783227888810475654),(129,837769598262837394),(130,15034073232),(134,968387731553378443),(140,96768768655499),(145,703177750965524787600633831443),(151,4464630031478080127036),(156,74962293200719308041846987),(158,118209782366355),(159,14362984543),(162,1990714),(167,108207790133549827401506854),(169,134702456807590),(193,222104838832168),(201,10469744731),(202,13208413748962376736809),(208,1040428282691272873),(219,995413729243398294),(222,16175169711),(226,977399330801049742),(232,14765719648),(239,32340684347767820887670790),(241,10805780593),(243,8670987641972487217325),(251,18438258805648117498970122),(252,7932924208295196156042),(253,1974335),(255,940873119763265763596097454152),(256,12282093703),(270,16174776489),(285,13577348635934796931113),(288,9187491977930661314694),(292,1085466478122492072),(311,118760544583766),(319,123159999938618),(324,79172420902959),(327,123708749643929),(329,132506722082989),(355,1540145),(356,16174710961),(357,14020070494802264154141),(366,16175136937),(367,14020610960295069646908),(376,1103498469489172659),(377,1121524415823511724),(384,1414162722278776874),(385,130872971751863002314694698),(393,8523413693231168536710),(403,136905439903924),(406,113812943519879),(411,1040455772629557383),(413,1089988765688963158),(416,118209782366361),(420,132506654736553),(423,1925234),(428,16175128745),(431,88521223053409),(442,8855486620551492485288),(443,1067481768373346442),(448,1630361895557636173),(449,32947139645564275264667654),(451,8929206035155875651785),(452,127005338452137),(468,113813011087375),(472,113256610586695),(473,931003755957232779328836501560),(483,13355924648408021327914),(490,16174547089),(491,932341339932188806),(493,1089975025954881702),(503,1990762),(508,10805714972),(511,933994),(513,121508719665298),(514,1121529363625836713),(515,83022926962826),(519,36574249222369283047620663),(521,16175169585),(532,123709555024025),(538,1824024375511933004),(539,2454456322406990230030536298430511),(542,9002857882568285814932),(546,1085471426126151848),(550,13651113095330338922551),(551,119311441690777),(555,9187568539678377894089),(556,3481903),(559,123709622419609),(569,15100936345),(576,968374535333167238),(595,8117553796213210955915),(596,181974812164168),(597,123709890822301),(600,123160135155868),(601,932353984919879819),(604,12618090910408166268998),(605,16174669997),(608,284758853980834210783664201807),(609,14462679751585358856270),(611,299616552599090951114170499154),(622,113811198722191),(645,1612398074985767010),(647,4464621032526035189812),(648,93695994050526330485137430),(651,132506856513737),(652,972895730905170071),(654,38689906390266571559239730),(661,9150666051479267508390),(663,567652471836961079992657672206893076668498),(680,1085496167889240236),(681,13245041494491788525582),(684,134702658117778),(699,13651113095330943262802),(707,134704335896755),(721,100617462005907),(730,1121530463808970968),(753,237503102304318),(758,13872496542762679066649),(759,213856219643910),(760,120410415939723),(761,216055242899462),(762,218254266155014),(763,1053953373009428558),(764,222652312666118),(765,224851335921670),(766,224853617901608),(767,2332742054721694262400277683683342),(768,284755831186615783449415794710),(769,3481969),(770,2842939),(771,3547451),(772,15237533085669964701778),(773,213308745809960),(774,216057524879400),(776,75264524642109965081100456),(777,3514649),(778,868442),(780,8486484121854260568154),(781,3318043),(782,1013431426891849943),(783,96768768655403),(784,3547421),(787,218256548134952),(788,819750800968704143),(789,16174768303),(790,8633913996085943459883),(791,118761685925911),(792,98416425255046),(793,3318091),(794,17531121683048928624328710),(795,16175169709),(796,222656742391880),(799,166584602312766),(801,3547439),(804,136355079839911),(805,11585037195888474431514),(806,91277847263391892178780174),(808,11142585555746422120462),(810,3547447),(811,3383611),(812,11179006164834193850394),(815,1711434386572542012),(816,68010231737543660301041803),(817,616568195199875894981376540872),(818,4206317070399232901192),(819,436899197540089888),(820,2332704912893443004169322554933273),(821,123709555318987),(822,9150670556728431042760),(823,224306009833544),(824,111230362982076263191945324),(825,3187019),(827,9150670556728431050952),(829,1013431426757615773),(830,3514703),(831,128104850071694),(832,16106922063),(833,3383639),(835,11179690730671198224406),(837,3514711),(839,3383643),(840,11584965139944509423645),(842,968374537145409671),(843,3514715),(845,1117025214175707245),(846,15100805213),(849,16644980853),(851,3514721),(852,190773858123838),(854,38689574245281106435366974),(857,3383655),(859,3449191),(860,3481959),(861,8597218683924583137414),(863,198465338834984),(864,13392912720395093475376),(865,1040449725315760270),(867,3481963),(870,14020070494803673833564),(871,132505983885488),(874,3088753),(875,123159933321309),(876,7708226808319567020413126003294265),(877,121510196502728),(878,14020102020550418202669),(879,3449203),(880,1085496166949920910),(881,36573880323514957748928556),(884,100617260753065),(885,1013430327178854600),(886,16174669885),(888,977399330800853170),(889,316949224343168704206558650393),(891,4722852923312622256188),(892,1035948325181448397),(897,38690090862203211029659704),(898,3383667),(899,69521315270132641979064454),(900,230906032537662),(901,233105055793214),(902,316947410474810426097557692478),(903,8634116677871190270156),(908,131956429406352),(915,1089950282781990928),(921,1117015867252736089),(928,1117015863091470423),(953,8264925050529462878257),(975,1089984367642452046),(981,1049431082355728518),(987,1089990964712218714),(1005,2941231),(1006,9150621011627119288416),(1007,9150621011629736509529),(1008,9150666047626010296409),(1009,8929273574304731529385),(1011,3449209),(1012,118761685901447),(1013,1558298803491651610),(1014,227057741840446),(1015,968389932254576791),(1016,194072393007166),(1017,316949223900487379383126261798),(1018,36574286196931022469922886),(1019,1080990364070625377),(1020,9664602209),(1021,16107307105),(1022,3099395317540793450536),(1023,316947410622438425180156444710),(1024,207266532540478),(1025,36574286196931022201487422),(1026,15200693644017212915768),(1027,13893189703),(1028,127008023109834),(1029,9150666051479267770566),(1030,16174678125),(1031,113813078196363),(1032,1080987069696835680),(1033,123709756735691),(1034,91277699689437103546294314),(1035,1117024664016781432),(1036,1080983763846643729),(1037,235304079048766),(1038,136905372786863),(1039,91277847263391892245962766),(1040,11142671185715952746510),(1041,113813212414091),(1042,1711434386102509621),(1043,1013430327178813638),(1044,36574175489444981777039408),(1045,15101296793),(1046,1044962122311065775),(1047,123708548317337),(1048,316945294633278684609959657504),(1049,136904298463385),(1050,3121523),(1051,16174620832),(1052,3449143),(1053,14631485535),(1055,120407060603014),(1056,40047760308794552054145898479200026758),(1057,3416379),(1058,102814874558598),(1059,316949224306275218258498379805),(1060,102266662289564),(1061,128646820257835),(1062,3449175),(1063,1053962173465329862),(1064,316943783365179566349508534286),(1065,3416445),(1066,136905573982361),(1067,98967926202540),(1068,12081045679),(1069,213310893555784),(1072,136905439977641),(1073,1058448728581857446),(1074,16174776495),(1075,18136064257745605194104854),(1076,3416411),(1077,2842967),(1078,34760011924706101771681818),(1079,127008023109774),(1080,16644833409),(1081,12550070355),(1082,4169455099200720404497),(1083,132503769030816),(1084,16711950489),(1085,932353986194964614),(1086,8301989710103177642144),(1087,103916131229862),(1089,132506856521932),(1090,12483674175),(1091,1040435430053781679),(1092,1040432130981970062),(1093,13892698187),(1094,8929260079443331440723),(1095,132502896615590),(1096,13208413754460270542886),(1097,128650578813027),(1098,133056611278947),(1099,100617059377294),(1100,132505715417264),(1101,3383659),(1102,36574249303445074409619530),(1103,8966153550553756868782),(1104,16174678121),(1105,136903627784393),(1106,118211392684167),(1107,3121515),(1108,127005875363990),(1109,20106926480521241346459497879342301232),(1110,3121495),(1111,12550668445),(1112,8523413684433464967302),(1113,316949224232528776009641082936),(1114,1080981567977562198),(1115,113809588076679),(1116,1697927436048367676),(1117,38690090862210908685041720),(1118,3099395317538511470598),(1119,1918659564040838266886),(1120,38689611147776452572176413),(1121,16643956851),(1122,3416435),(1123,968391031765778567),(1124,1040450824827379878),(1125,977373487780929670),(1126,1630414672786972770),(1128,16175136943),(1129,113810661818503),(1130,1666398390298755122),(1131,1040455773166624934),(1132,264948790594866604011866636302),(1133,837768498549981340),(1134,132503634780316),(1135,94904920018759747295854618),(1136,91277699838055891182370830),(1137,69823804979453883109982342),(1138,3121467),(1139,14020102020550485614621),(1140,1711498159119564860),(1141,121510666248348),(1142,113643491664804369251631160),(1143,599232499111764944048062873734),(1144,16106922001),(1145,118211393175753),(1146,31131758528153741401669642),(1147,56826413405907541311045770),(1148,267427390867306544109615136794),(1149,103915594293390),(1150,8486322025257252274310),(1151,94904919870141509616984090),(1152,13355929156954310008879),(1153,3416427),(1154,38689094494810157191938090),(1155,16175136817),(1156,69521130730617819446427782),(1157,1711429987989159996),(1158,8302003222551797006486),(1159,1013428127551529110),(1160,5050926655077383331689635646202056),(1161,1013431426891849928),(1162,64684283645935392755212434),(1164,1117025214578606280),(1165,123709622509772),(1166,968389382498336903),(1167,136904298930380),(1168,123709890977992),(1169,113643749955257344492765209),(1170,136903694622889),(1171,1914089222441615402),(1172,6862837375892594237487),(1173,1310769),(1174,136904298913952),(1175,9150598488137598763160),(1176,1417376),(1177,128108205777056),(1178,977398780709625990),(1179,129207314800838),(1180,8597218685024632193230),(1181,100617461874835),(1182,56826413405907541311021203),(1183,127005875388591),(1184,15101296785),(1185,4464630031477811691576),(1186,38689205319407381657403424),(1187,38689094629935189986885658),(1188,96768634388637),(1189,436899197137535038),(1190,1121520016703504534),(1191,130307833176236),(1192,13651113095329265180727),(1193,132506990731433),(1194,1630365194696540234),(1195,136905372786864),(1196,12617752729),(1197,5050919226832315711663304863244487),(1198,132506856521949),(1199,129206845071506),(1200,1040449725517127830),(1201,1013423729370775712),(1202,932353986195153040),(1203,103915392925853),(1204,1085494518957400233),(1205,11342708881),(1206,1035925232752582790),(1207,228707009282110),(1208,38689205319405180889071645),(1209,209465555796030),(1210,4722888959806357078078),(1211,119861331779735),(1212,12550643865),(1213,134705275666645),(1214,38689094494810157191938074),(1215,38689094494809606832078874),(1216,38689094494807957900247062),(1217,316949223531480426020239458329),(1218,118761685926023),(1219,13893189767),(1220,3911169165215450349574),(1221,15101034649),(1222,15101296729),(1223,8486475169637500305608),(1224,118211594469465),(1225,1035945575932575944),(1226,136905574064343),(1227,136904298954967),(1228,1035928531555958952),(1229,130307229155533),(1230,13208413754460270772294),(1232,14161469587),(1233,1121523315976364201),(1235,8560329705974532849870),(1236,1058472370632253645),(1237,9187568551774012211367),(1238,16175169641),(1239,1878064824006098994),(1240,15100805209),(1241,15101239456),(1242,1040450275608510671),(1243,136905372827879),(1244,1612380482799722594),(1245,123708816728209),(1246,132503232192680),(1247,511836192119654995928174046706467483344918),(1248,316941063208429071974319644701),(1249,1121528814071767261),(1250,118209782145162),(1251,972895731106373785),(1252,100617260769449),(1253,1094492920239800467),(1254,1040449725516931207),(1255,4722888952109641220156),(1256,8892181926124239323292),(1257,16242204859),(1258,579425459663930110101102878920),(1259,63145348290971401981518527232611934237),(1260,1824019977129787409),(1261,38884584388056541272163294952773828742),(1262,118211594018951),(1264,4169455099202062680104),(1265,1080959579356135568),(1266,1310781),(1267,132503701921952),(1268,118761684885527),(1269,16711876725),(1270,12617777201),(1271,74962256293718160435437736),(1272,118211594076231),(1273,842273747646120104),(1274,103915929870504),(1275,1666456664415027250),(1276,12618253041644019048530),(1277,8929206035155875692742),(1278,1666456664482406450),(1279,132503768924305),(1280,104575551798932480008347677),(1281,1089999768255258822),(1282,16175136913),(1283,1094475326778867880),(1284,16174522513),(1286,12550791341),(1287,1040450275608019079),(1288,1089975025887764626),(1289,968390481809039495),(1290,100615717044371),(1291,15101296797),(1292,1085496167621034185),(1293,136905506881717),(1294,8929264583050610270409),(1295,123709823836361),(1296,133603213631654),(1297,8560329705972183711912),(1298,16712106073),(1299,132506923630797),(1300,1121528814004502732),(1301,136903762043084),(1302,1121523315976560841),(1303,134706416484531),(1304,136905372786904),(1305,136905372664009),(1306,1121529362619465908),(1307,1049465720126496918),(1308,38689906390261073732845630),(1309,134706416484541),(1310,15101263965),(1311,1121520016703463627),(1312,15975159617400802197542),(1313,118211594469399),(1314,12550799533),(1315,134706416476340),(1316,129206509478086),(1317,13892149319),(1318,121510599155912),(1319,1044962122311327951),(1320,1035947225669820618),(1321,32039633624114613744893962),(1322,9187564044322335940742),(1323,120410416398475),(1324,127008090284239),(1325,1666395090622799925),(1326,932356185419800747),(1327,129206508961931),(1328,972895731106373779),(1329,1013431422931935385),(1330,132506856521931),(1331,9187564043225576104141),(1332,977399330801049802),(1333,132503232192684),(1334,1053962174002225353),(1335,7637861869307659632774),(1336,133606837706953),(1337,38690090808160015501213752),(1338,1090003059340124272),(1339,886437914543026686858997063778),(1340,1089990971155439762),(1341,1040450275608486035),(1342,1040449725315375251),(1343,9150666051479267909830),(1344,100067437764751),(1345,12618090910408166268950),(1346,13208386729564038815782),(1347,8966090515553747280019),(1348,113643749955257346237980728),(1349,12802319643320634392602),(1350,121510733406406),(1351,1040453024655990985),(1352,8634058130525741744329),(1353,12282282035),(1354,15975159623998677270554),(1355,93695994050526330485137446),(1356,1085495068377907400),(1357,8523413693780991525008),(1358,1121528813870399686),(1359,134706416558269),(1360,1121529362955042976),(1361,32644576194296693221752861),(1362,134706416525492),(1363,1121529363693248692),(1364,12081045649),(1365,136904768463029),(1366,35062427833525951571165213),(1367,25390246441299128285986845),(1368,1117012564825276509),(1369,846776245681037363),(1370,116009685147786),(1371,4464548965033506504729),(1372,14020102016151365050397),(1373,123709555277981),(1374,1058459725644292241),(1375,16174768301),(1376,851283146192576679),(1377,1085463729074946190),(1378,981904030141407378),(1379,8633913992245169733770),(1380,9187564045425740357849),(1381,1044962122311000233),(1382,132506923172011),(1384,12148015261),(1385,12684951709),(1386,1049465169229701254),(1387,12685107368),(1388,12147990681),(1389,11585037213481465929757),(1390,93469629595694),(1391,1089973376687440038),(1392,85768416796689),(1394,977399330532155534),(1395,1794162),(1396,10469482555),(1397,9150634525731381903510),(1399,34156102421708652494954522),(1400,599232499111764944048062873743),(1401,129207314800782),(1402,129662016957052695439736861),(1403,1121528813870399654),(1404,1053963823470960778),(1405,1049465171377447046),(1406,14020102020550821240892),(1407,1035947225669755014),(1410,13651113095330943262770),(1411,837748703112060986),(1412,113259361722383),(1413,136903761969247),(1414,1008919575893254240),(1415,38689094494803009225408526),(1416,4868164580858416675634600173092896),(1417,16107962574),(1418,106390194929471083826642973),(1420,16107815009),(1421,70729134154481968390389898),(1422,56826413423925238221193362),(1424,136904298954956),(1425,9664602191),(1426,824256600088977543),(1427,927827294809759772),(1428,132502963724459),(1429,13825605745),(1430,65894427117316265315844242),(1431,1080949682140356636),(1432,1008908580776976442),(1433,1080987068354658362),(1434,1080966174814773306),(1435,316945295002213565533790887965),(1436,9150287705671201398812),(1437,4206317070397085155368),(1438,123709488201888),(1439,1013429776415981724),(1440,1532010),(1441,1089999760805240938),(1443,56826413423925238221193367),(1444,8486321992267675230262),(1445,684626315781611544),(1446,12550840480),(1447,102815881298080),(1448,6899879516919020281999),(1449,15704399981),(1450,102816216899744),(1452,7969961829223346929810),(1453,96768768532615),(1454,132503232192687),(1455,1062978720112394410),(1456,1080992019110371495),(1457,1121530463741853863),(1458,824256600223375531),(1459,111225898316026438285582384),(1460,15101264017),(1461,945869184734249055),(1462,1121528814205984944),(1463,9664471119),(1464,136905372336297),(1465,132506721837225),(1467,119853948723275),(1469,104576031423286146071388186),(1470,1067481767030907018),(1471,4908912642396202648349303235002568),(1472,1013429777422950556),(1473,13355929156955920621615),(1474,14630527069),(1475,8744810635517526139046),(1476,8597218682273369743507),(1478,75264118786714899765182671),(1479,1990746),(1480,579425459774628592790361669766),(1481,9150422813659485626426),(1482,136349643120727),(1484,132503836164269),(1485,11812536477),(1486,83571004678233),(1487,11745435808),(1488,824257699600760999),(1489,16107815056),(1491,8302021236950171861131),(1492,13208337187767973437478),(1493,1116992770998689846),(1494,8597218683924583628934),(1495,599232499111751435999570624679),(1496,136905574064332),(1497,71032693910083965768220828),(1498,7896030720146233507974),(1500,599232499222458924238951006376),(1501,8892384588107202551974),(1503,12617900201),(1505,1589832798050156604),(1506,9187577558970112794791),(1507,113810930253963),(1508,10805715040),(1509,10805452879),(1510,9187577558970112794774),(1511,10805313552),(1512,13825745009),(1514,933978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a60b481670e21 0x8c233cc023152d 0x1b26002801703e6 0x1d82369c1270e85) (w 0x212c10d46fd897e 0x1f6652085e28dff 0x1f9601185e70e15 0xaa241ec02312f9)) (q (w 0xa340c1426784ce 0xf344a8484b8376 0x217e2c88a2490bb 0x207c3be81990f89) (w 0x15245c148818442 0x245e127830e919f 0x16b24a8ca8b08f1 0x125c31c48019002))) (q (q (w 0x81e10381f292fb 0x2cea4bec49912f9 0x19924cfc5930b36 0x19fc2954665877a) (w 0xae42fe467f89f2 0x1b1c29a42b9857a 0x277e1b88ab4934b 0x1e8a505c1671545)) (q (w 0x8c3f648b5916a 0x290623285b8944b 0x2a2e2a489a50fc9 0x175a54aca950bc5) (w 0x1b8c27648a7914e 0xb7e11b82de952f 0x5c55acad50add 0x20ea567c22f0462)))) (q (q (q (w 0x11e21b7c13f06de 0x1c6a298c5db0a62 0x62a38dc7a90772 0x8c40d4ae385fa) (w 0x2c060b8831095db 0x1a72581c18d045d 0x2b6442c4b1782fa 0x1a744854b019602)) (q (w 0x2d161488864963f 0x232a1aac3550add 0xa5c08b81150026 0x232e00b8ad48027) (w 0x2802581c1d31605 0x147c2b74b57891e 0x23fe01188fe96eb 0x182a41ec2691079))) (q (q (w 0xe3c18d460b85d6 0xa8a5bcc56d1132 0xc6a15ec2bd031e 0x15242b24b8b8a2e) (w 0x2e9648f84d2972f 0x241601181dd1209 0x2ede26884a31749 0x2e9626884ad1749)) (q (w 0x28a25dec3fb16f1 0x28a62b6856f0ab6 0x18c25e0c1dd0599 0x22a4157811916b6) (w 0xa544d54bd38352 0x135c2be4bd796c6 0x4640f9822e97b3 0x26cc5bc84d297b7))))) (q (q (q (q (w 0x28f44854b7989a2 0x24061ad8900947b 0x2c825eec19f15bd 0x196440f4b218df2) (w 0x4c156465983ba 0x2662009c291030e 0x1d5a5efc51504a2 0x199c3b24be18b26)) (q (w 0x2f96036823497c7 0x2dc25f3cad710c9 0x10041784be984b2 0x2fb654f85b897d7) (w 0x273a5f7c5e70f7d 0x34c39649cf891a 0x1242a0837697e3 0xdde246871c8093))) (q (q (w 0x154e0cc855309dd 0x2fce3ca81270e91 0xaca5fac1a515bd 0xdfc23c4bf7831a) (w 0xdfe245896f10d2 0x4ea245c9f31331 0x4725fcc005000e 0xd8429b402b8056)) (q (w 0xbc617885b897f7 0x2ff63a4835b0ea5 0x1e725d4c1991751 0x15f25ffc79b0a92) (w 0x3e2600c269079a 0x4ac2fc4c038b3e 0x167c2db4c058252 0x104e2098220980f)))) (q (q (q (w 0x2a122b5c2130ad5 0xa243b64c098332 0x302e0bd830e8513 0x1f32593c971164d) (w 0x178a606c78f03ba 0x30460ee8c0f8606 0x304e0c3818904b9 0x1c5260ac17b07a9)) (q (w 0x24a43c74ae195c2 0x305e569830c9253 0x1db260ccad312b1 0x306e186835f86be) (w 0x59e39681670e85 0xc34185825b0301 0x1cc422387a0983b 0x1ca422387108e63))) (q (q (w 0x1c462648731076e 0x5a4395816b0e25 0x1c4e24d875882d3 0x1dc2398c49b0ea9) (w 0x5d41884ab7956e 0xc9a610c257183f 0x61c0e381cd1442 0x308e0b5872c9443)) (q (w 0x21fc56f4c258e2a 0x1eb419d85d8984f 0xac40d680e89853 0x1db2615c999055e) (w 0x1c543a1817507aa 0x126c3b083b7076a 0x1fc600087f0985b 0xc0c02c85d317f5)))))) (q (q (q (q (q (w 0x170c3b581dd1042 0x1d7c1cb846f042a 0xbb447445d38c86 0x16ac28086e30ad2) (w 0x25bc48185d291d3 0x216c33980010bc6 0xc2c38a8237077e 0x125c3a18ad31412)) (q (w 0x19ce24d8c2d0932 0x19cc3a18ad31835 0x250c3b746738936 0x132242dc0010b7e) (w 0x24c2339c6730fe2 0x305c0b347f182ea 0x19ce076867302c6 0x2592498c3c306ed))) (q (q (w 0x168415784690656 0x282419385bb052a 0xdda5fdc0f90a2a 0x2fec60e43779032) (w 0x3e428a83270532 0x38c52b800a9033 0x295e4e689610666 0xc3418582570301)) (q (w 0x2fee0c2818705fe 0x16e2108c2110615 0x1bc62c0858d0de2 0x306e2db84f30b1d) (w 0x30b621385b309ed 0x30b421184f50b75 0xac41578c1b0afe 0x108c27f4c1b8de2)))) (q (q (q (w 0x13d42174c2d8556 0x16e42db8c2d0566 0x1bc460d858b0b06 0x95c60f8bfa8de3) (w 0x9545cc830a97f7 0x20241c6856c9837 0x259c1864c1f8e1e 0x1fc63f88175185b)) (q (w 0x10b2617c0650759 0x28ac2dd4c3194fe 0x2022515c51514ce 0xd5c2434a678906) (w 0x21604283269867 0x30c261ac1dd0fb1 0x3243a84c318666 0x277c4044c3797c2))) (q (q (w 0x29fc40589b5143a 0x23ba4efc52b0666 0x28761598af111a6 0xb725fac18717e9) (w 0x2afc24542dd8392 0xc5c1a88a348917 0x266413883270a4e 0x1c9439380c8946b)) (q (w 0xf6a61cc7290fee 0x9641858187034a 0x30f62e386d69877 0x13223f1c7e30add) (w 0x1f3c3ab849b1786 0x1f3e16b830a8eaf 0xccc4da83f713f5 0x266416e82ae9787))))) (q (q (q (q (w 0x26640e3830a85bb 0x2bd432e4c3f855e 0xb945698bc10e86 0x97c13a82c90616) (w 0x1dac00082151332 0x28243a14af58b7a 0x25141db849b0e2a 0x2e3a620c7610002)) (q (w 0x1a025c7c0010cce 0x2b4a620c7611882 0x2b4a610c30d1842 0x1a02621c30d17f6) (w 0x59c61187151412 0x31063b080ed1882 0x14544cc8587131d 0x3082622c5210a3e))) (q (q (w 0x31143404c4782ea 0x111c3b885bb0b72 0x3104218843b0ec6 0x1c52620c761042a) (w 0x59c6118c45988e 0x11a453888189893 0x3e451585bb07fa 0x2fa457a48198a2a)) (q (w 0x174c1df84a89457 0x240c62382370e2a 0xc2c3b28499092e 0x25142f1896f183a) (w 0x21844cc8bb90cce 0x131410a88191456 0x31043af80ed0002 0x1d0c1e18c448953)))) (q (q (q (w 0x1324355860715b6 0x16fc3b58765170a 0x18522e9c76d0b7a 0x214c30ac90b13ae) (w 0x1a7c35086070d1e 0x126c17784c90d56 0x1dbc3fd8c470e86 0x1db43af80010ba6)) (q (w 0x170c5f144a98952 0x161c53085588ba7 0x16ec40c85211332 0x299c4da468f8b72) (w 0x1aae2dc86f11786 0x10ec3b1868f0ff5 0x310462484a90862 0x1bc610a84c501da))) (q (q (w 0x266429385871145 0x1a3c35586f117f6 0x10ec2dd85b90ec6 0x85462484a90862) (w 0x12a662080ed098a 0x12a43b88447171d 0x174e00085d28b0f 0x19cc2e4468f888e)) (q (w 0x111c2c38c3b0d1e 0x23a22c3c4a90ee2 0x216c3b782c11186 0x125c37286f50b7e) (w 0x25143f687650932 0x42c387690cce 0x12a43b884470ebe 0x308c50487148b0f))))))) (q (q (q (q (q (q (w 0x161e076858702ce 0x242c2ea82ed133d 0x180c42988cf0476 0x1a7c35286a11136) (w 0x295a339c5490992 0x1994545468f87ba 0x7743398499092e 0x1dc42b885bd0ed6)) (q (w 0x60a24cc4e50eda 0x25f44f085d705da 0xb041de84970dea 0x250c4a287ed0586) (w 0x125e3b884471186 0x2d9c4be82390305 0x17341de86d10586 0x25143f68a730b36))) (q (q (w 0x12643b485031006 0x111c00084970ede 0x1c5224bc76d0ee2 0x58c0b38c231886) (w 0x13142548587092e 0x2f8a24bc75f01da 0x125c00084998b8e 0x1d842e38bc28953)) (q (w 0x16e428a876d076a 0x111c3b187710b76 0x170425484310876 0x22bc0b343b5892e) (w 0x3b41da843b82c6 0x218424543b5892e 0x1ee03d8a348953 0x111c3b885bb0952)))) (q (q (q (w 0x10ec24c45878862 0x8542e083b50b0e 0x3b624b80ed0002 0x24d21dacad915c5) (w 0xc2221dc01d0846 0xc2224bc17115a6 0x43c186458785fe 0x16ec19380850532)) (q (w 0x2512332c51501f2 0x36449d46738e26 0x304c14c830a8d4b 0x1bc64d58ade8d57) (w 0x61c0c282570b0d 0x26645d78ade8b0f 0x1c942a48b669033 0x29d4582485b8e46))) (q (q (w 0x2d0a457c7d30f9a 0x164c57e48e98a92 0x1f1c3e487c5126b 0xb2412b87fa8f93) (w 0x2b644ac831115a6 0x24ee076872d02e2 0x16fc3b286d31529 0x77449d874305de)) (q (w 0x1d7c00085bd0ed6 0x3b460c872c92fb 0x18524cfc97d17ea 0x178c37a86970c0e) (w 0x19943b687ed1036 0x1856177876f0002 0xbbc30a812f0ee1 0x1dbc4cf87430936))))) (q (q (q (q (w 0x3b4396800112fa 0x161c29346158ebe 0x13240b18ae1182a 0x16e42db843108ce) (w 0x4bc2ec87710b22 0x24ec3a1849b05de 0x1dbc3f6869f0dea 0x1cb43af861512fa)) (q (w 0x1ca2233c0ed0002 0x15244ba458782f6 0x6940e684f88c2b 0x30e41e187309277) (w 0x1cc63f686e5128a 0x131439884391169 0x10e424c47318b52 0x199407087710ec6))) (q (q (w 0x199655f85c1004a 0x10e41e289c70ec5 0x230c24c8a390862 0x1da425488950ee2) (w 0x410a85c50cca 0x3b439685c10ede 0x25e457088f108ce 0x1c5423380ed0e5a)) (q (w 0x12640bd80028933 0x3b607684670e5a 0x11a2233c3730015 0x2a1fec3fd0846) (w 0x126c59c449986e2 0x1a7c0b48b270e22 0x162c49d41698fda 0x22d64b88b2e8ccb)))) (q (q (q (w 0x16da478c4471695 0x200a4bec3270d56 0x24043a4499f8b26 0xc3a3a6c74d0ea6) (w 0x21da2b5c2550ad6 0x73c3d5487785fa 0xb3e01182ce839f 0xb4a168c02305a1)) (q (w 0x8c16642d38046 0x1a460118690859b 0x2d5a3d5c023103d 0x29c49e481f896e) (w 0x10160c384049203 0x2f7a473c5e911cd 0x17ac5b3493d8a42 0x196601186589357))) (q (q (w 0x21424a8c02312a1 0x8c4bf4851860a 0x2206011888092ff 0x2a524e3c5e9139d) (w 0x8c4eb49cf8046 0x10de26b843693af 0x29da059c0230165 0x8c2884a2b95e6)) (q (w 0xaf618282bc8a23 0x2f0225fc4bf16f5 0x2bc5c44a578046 0x12f625e860094c3) (w 0x32225bc4b7138d 0x18063ce87990f3e 0x1e763ea88af0f8d 0x1c8a3cfc3c31871)))))) (q (q (q (q (q (w 0x22be1e185650a92 0x7c24e3c2090315 0x15243de4a678406 0x16ac28785d694ef) (w 0xb043f38853093a 0x250c384896f025e 0x143e2c9802305de 0x166c2cc82c310e9)) (q (w 0x21d62d585b10aca 0x14be43488c50a5d 0x15341e482650dc5 0x2e0c51c85790a96) (w 0x1c2c363859309ae 0x1d9a371c7090dbe 0x12745574a9581da 0x1b3416085d7093e))) (q (q (w 0x1dac39687430a92 0x16ac0e1876d0a1a 0x1b9437a88c30e06 0x2da286c0010fda) (w 0x1db439687430a1e 0x14363b8876f0a1a 0x1d8c557c43f0e59 0x1d7a286c7710a1a)) (q (w 0x22543718a3910e6 0x1b8e3b580010ed2 0x1f6406680d103bd 0xc742b7841b046e) (w 0x1b8c27c84f7031a 0x1c2442684e30ed6 0x1b942d581c30a02 0x438182c10fda)))) (q (q (q (w 0x3464eb8764819b 0x3342e2875f0b86 0x178c30387ed0dea 0x1d0c000896f10d2) (w 0x1dbc28688c30e5a 0x5f43b88763155e 0x1da2066ca9502f2 0x2b6c3b241c38762)) (q (w 0x1dac2e085bf0ebe 0x178c30385bd0763 0x334286c7430002 0xa22066ca9502f2) (w 0x13b2371c2370ada 0x86626b85350432 0x854254807b12f9 0x1ee54a80cd02fe))) (q (q (w 0x2e0c18185470dc5 0x170c3b5889503ba 0x1bd417789d70eca 0x1d0c36386970c0e) (w 0x1fb43b7875f0ed2 0x1ec385881b0bc6 0x2a54000817f02f2 0x1db42808b9680f7)) (q (w 0x12a610a897d0512 0x94439843113f1 0x1dac2548abf1462 0x206c345870b0c06) (w 0x3340bf80010b8a 0x241a371c07b152a 0x77425483030a2a 0x275c3b285c30ed6))))) (q (q (q (q (w 0x1a5c30386f505de 0x1dbc3af87430c06 0x1c2c40d85e30fda 0x5fc0bc807b0dc6) (w 0x1d8c54a8001019a 0x3365648a3080f7 0x12a63b58c350ebd 0x1432371c3b10e85)) (q (w 0x1ee54a807b02f2 0x1dac3af82891821 0x8643f6450d8002 0x26ac36886b31136) (w 0x279c5a742198a92 0x1eba4f3c83712fb 0x97c17149f993ae 0x26cc2354adb823e))) (q (q (w 0x8c3544ae389a6 0x1e1c24a874695e7 0xf345798a0095eb 0x2bce3dc8ab10f26) (w 0x1d62593c69d025d 0x1ec1864af395e6 0x1dbc0c9812e9673 0x1b5c0974b438eca)) (q (w 0x2c9a5a5c7c30f82 0x2a5418682e50002 0x2d3e3b7877100f6 0x1d7c56989d70e85) (w 0x28840c54b578eca 0x1eba510c20b05ea 0x1e243a789d70b86 0xc9c17986f096cf)))) (q (q (q (w 0x7743de8b6705f6 0x1bd442188690606 0x8c3f6896f0bc6 0x3b43e08a210f12) (w 0xc44105823705ca 0xbce03d8b4f061a 0x2d9e0c381cd064d 0x23a3f8c7f105fd)) (q (w 0x25041c8896300ee 0x73c61580091762 0x6b427a88790b6e 0xa6443f89990b6e) (w 0xbcc4f187f10522 0xc34510820b042a 0x2d3c03d831116ce 0xa6449e85b680ef))) (q (q (w 0x145440c41cf8522 0x2d9c03b81cf064e 0x2d3c18683111442 0x2b8a03bc07b042a) (w 0x26aa179c4d31522 0x209459d43918a92 0x1fc62a488cf0476 0x1432179c92f05e5)) (q (w 0x1704172807b12d6 0x1fb2286c0771672 0x2bd448586f50002 0x62c3c682fb0b7e) (w 0x2ce42e0820b05ca 0xe642fb492f80ee 0x1254093847906ae 0x16fc11087b300ae)))))))) (q (q (q (q (q (q (q (w 0xbec43f8753031a 0x116418181dd0316 0x25bc38585e310d2 0x8dc172892f0046) (w 0x1dc59c820b0a1a 0x30340118c0e8733 0x8dc17283990f1e 0x16f403b8b390b82)) (q (w 0x209404c439980ee 0x152448281dd05a2 0x1ec1cc83108133 0x14360938aee8733) (w 0xe0a2fbc14500ed 0x28044e08ab9079e 0x88424a805d00b6 0x1d4c2df818d0f66))) (q (q (w 0x62c39182fb10fe 0xc0c0ee81db0f4e 0x178c37a886908b2 0x1dc3f6896f0e16) (w 0x82c11b802305ca 0xc4412d807b0622 0x1ec41b85bd1672 0x1de2fb80770732)) (q (w 0x1ee3d3843f0e75 0xe0e3a881270f61 0xf6a1ccc24b0eb5 0x61c3ad83cf833e) (w 0xe6603b83990616 0x135c0c68a930a39 0x33e06785930a92 0x11664d586d50191)))) (q (q (q (w 0x1d7a28ec8b90191 0x67c43145f78046 0x1c8e13c800a8dab 0x1efc3de86f50d99) (w 0x439887ed0f82 0x93c0b186d7102e 0xabc48a82b08f4f 0x20964f98b650142)) (q (w 0x218e2a4859308b1 0x1f043df87bd0f76 0x251433383769173 0x22e44128b350046) (w 0x5c440b8733046e 0x58c123824f0f4e 0x131e26b84c68f4f 0x1d6c1cc87a70615))) (q (q (w 0x171c59a47a780ee 0x1db2497c023122b 0x24bc3f686e50f3e 0x93c11b87331172) (w 0xc2c12789149173 0xe4213fc75b04fe 0x1efc3de87bb0da2 0x9fc01187310fda)) (q (w 0x1e9c0b188b912b2 0x1d6c185824f046e 0xc2c127881700ee 0x138c4f780770eb6) (w 0x9fe03b875b0732 0x1ed23d3c0231665 0x2514372848d0f3e 0x22e639981630fda))))) (q (q (q (q (w 0x1f043df899f0f75 0x1ccc3d388b9122b 0x1e24423874e9173 0x1cc43d187c10f5e) (w 0x1e9c45c89590f47 0x171440b85c302c6 0x1dc3ad830b049e 0x23406047af84fe)) (q (w 0x14ac2a18889045e 0x1d6c13f87af0352 0x209213fc39900ee 0x10fc39c47af848e) (w 0x164c3b747398f4a 0xe643d7830a8f4b 0x1dc13f817d0eb6 0x1e2c21f88628f5f))) (q (q (w 0x1cbc3c287910f1e 0xbbc3e448258f1a 0x26ac4748802908f 0x218e0118c37108e) (w 0x218c03d83910e71 0x1b4437286f50eda 0xb1c41280230fda 0x5f40bc87af0ee2)) (q (w 0x1e9440142c784fe 0xe46011876d0ed2 0x1ce639582cb0e7d 0x10fc3a582ef1851) (w 0x1bd426684890e72 0xe4421880230fda 0xe462e287710ebe 0x9fc0be8179058e)))) (q (q (q (w 0x1cfe4f7875a858f 0x29c07447af89c6 0x222445482af0402 0x1d6c0d489ef0a86) (w 0x9fc0be82c70f5e 0x2a8a13fc39900ee 0x1e243a384390a92 0x8c3c687850f1e)) (q (w 0x230c3ab87c0858f 0x2c443df47579006 0x1bd43e487330eae 0x16b23abc2c70fda) (w 0x152424e88030db2 0x1ef43ee812f0b26 0x1cc43e087bf0e9e 0x1bd43e4875702f6))) (q (q (w 0xb1c3f686d10dca 0xb9456b8ad302c6 0xf0c2c38740893b 0x176c37a87ed1546) (w 0x1f0c0b187130eb2 0x1f543e8854915a6 0x1276172849d0f5a 0x1d1c21c85931559)) (q (w 0x2b5c3c287910f12 0x1cda2c3c2e50046 0x30dc4b887c10a1e 0x1d7c3b687ed0dca) (w 0x1e8a287c1630e66 0x161c287817b0b86 0x2bca287cad302c6 0x2b4c3d687d70b86)))))) (q (q (q (q (q (w 0x127624e85c50a1e 0x143e0d4887f07b5 0xe6403b875b093a 0x164c28e449d84fe) (w 0x1e3c3c585491726 0x14763c687850f22 0x161e01186a31005 0x1ec557833b15f9)) (q (w 0x8c3f686f50b0e 0x1fb437a87c90eda 0xb9456b851d0046 0x1d6a19dc3910ee2) (w 0x5f419d839197a6 0x9fc183849d02f2 0x1d6a13fc0770732 0x1dc13f839990ca))) (q (q (w 0x1d6c1e78ad6893b 0xf3e24e82f500ee 0x1cba044c0890ad9 0x8c3c487471416) (w 0x1f0c38988308a3b 0x1bd45f085d68b0f 0x14743b387ed12e2 0x151c2c381630a8e)) (q (w 0xc1c17281630ada 0x9fc24e83cf0e66 0x1c442081f28a3b 0x225c11781190402) (w 0xbec17e818b033e 0x143c183851d02ea 0x127403b83cf0eb6 0x1b5c37b451d84fe)))) (q (q (q (w 0x151c10980890b86 0x5c40fd88dd0ada 0xf3c3ad850f0a3a 0x1dc24e82e5060e) (w 0x19b41d243cf84fe 0xab45ad890900e2 0x8bc08c852305aa 0x1b540cf88970ade)) (q (w 0x5fc4328ad70a1e 0xbbc39542ad84a2 0x1e1216acb93087e 0xb5616a874b05de) (w 0x14761d28afb0add 0x4642a0820100e2 0x2e02291c22f0466 0x192429489371132))) (q (q (w 0x12545f045418ade 0x175c3db85db0bae 0x1c40048bb48b0f 0x69c2a0853f0462) (w 0xbfc0448b450a46 0x143c46e856d0426 0x1d6c12882ad093a 0xf3c0bc817d02fe)) (q (w 0xc4213fc07704fe 0x1dc13f875b16aa 0xf3e443830c855b 0x12763d387310ecd) (w 0x205a287cae10ecd 0x93c1e7850f093a 0x91c1258c2d0622 0x1dc3ad82ad0622))))) (q (q (q (q (w 0x92c19d449d84fe 0x1dc3ad83cf061a 0xc34569827f093a 0x9fc03b875b0496) (w 0xc7c24f88bc8677 0x197c1e483d1064a 0x1a0c42984170836 0xbc06486e50dce)) (q (w 0x1e3c3a3800b0b26 0x293218fc7850f22 0x13442698a5108c6 0x1c9c37283b90c02) (w 0x297a1e4c8030fda 0xf243b6449f80d6 0x10c43b4831f0046 0x32c06c80dd09a6))) (q (q (w 0x91c12782ff0026 0x12741da830d05ca 0xab43ad83cf0496 0x9fc19d830d00ee) (w 0x4e13f83110ee2 0x1d6c156c2510621 0x1dc13f8013063f 0x9fe42c875a8027)) (q (w 0x1b4437287dd10e9 0x1fb43df871f0e6e 0x1e9c2df86d7128a 0x1704399875b049e) (w 0xcee11b80770026 0x1da41dac5030ed9 0x1fb42c886e50b56 0x69c07480bf0536)))) (q (q (q (w 0x216413a82af0562 0x93c0b187a70676 0x1dc00985c10eb6 0x1d6c12788170e66) (w 0x15243b643c980ee 0xb5403d849d8bae 0x1b9437a83b50b56 0x137c2c787ed0b22)) (q (w 0x69c07485bd0152 0x62c13a82af0562 0x1dc41dac7690bee 0x91c12583c902f2) (w 0x1dc00985c10eb6 0xc741d68b0c8793 0x216c28184ef0786 0x148c30a87c48a47))) (q (q (w 0x1c2436886b70eda 0xa6c36b85910fda 0x8a408385bf0b7a 0x9d415782b1031a) (w 0x93c11b87a704fe 0x1dc00985c10eb6 0x1dc41e4817d02e2 0x6a42c582ae820f)) (q (w 0x1d6c125810713de 0x41e18380770026 0x25c43fb81750ea1 0x10c416a8a3c84ff) (w 0x41c185407b80f6 0x1d0c4b8876685ab 0x60c1c289d88793 0x58c1e44523847e))))))) (q (q (q (q (q (q (w 0x5d43fc87668793 0x1ed21e4c7330792 0x58c3df86670b7e 0x58c13f87ba8a83) (w 0x1ccc1e4854084ff 0x242c29188748793 0x1b44161876b0e2a 0x1cb43f686f50dca)) (q (w 0x200c14685030b32 0x1db43b8807b1166 0xf240bc817f0ed2 0x16f400087ed0dea) (w 0xb5417280130b82 0x8c163879280f7 0x1efc21c88b4851b 0x5ec0b181e30f52))) (q (q (w 0x242a0f1c17d02e2 0x1f0c3ea87d10e26 0xa343f686f503c6 0xb9403d817102fa) (w 0x4c2e085bd05aa 0x1d6c0838bd302c6 0xb9458f407b80ee 0x8dc373830f10a6)) (q (w 0x41e28188290b62 0x78e03d833b0621 0x40f186730f85 0x91c4b341e38e66) (w 0xa36188830d0496 0x1ec03b875b03c6 0x1524495856483c7 0x1fb436887bd0fba)))) (q (q (q (w 0xb1c1468166858f 0x1ec2de80770eb6 0xb1e0f180010026 0x1c9416ac24f0621) (w 0xb1c39e87bf02d6 0x1ec03b875b03c6 0x92c12383b482d7 0x17043ad807b0622)) (q (w 0x2ae20f1c01300ee 0x1f443ac85490d3a 0x1ec2de81e30f26 0x170400087ed0dea) (w 0x1d6c146816b0026 0x1f520b5c07b00ee 0x1d6c146816b03c6 0x2c6a0b5c07b00ee))) (q (q (w 0xf3c0d4830f0232 0x2b1418b802a83c7 0x2c942c785bf07c6 0xa6413a82970d4a) (w 0xc44127824b061a 0xc4412582470316 0x1ec0f184df02d6 0x1dc2e0875b0b7a)) (q (w 0x2e64044402b8026 0x1ee128886511ba 0x2240b5c1c917b5 0xbf443241e38ade) (w 0x1d6c12881e300f6 0x16f403b82978b82 0x2eea163c0130056 0x17043ad82510352))))) (q (q (q (q (w 0xac2de8077058e 0x16f414b40138026 0x1dbc10c876a8057 0x1dc43b687690a06) (w 0x1acc4dc82ae80ef 0x1d6a10cc6d104be 0x1ef214bc23700ee 0xb1e3e087bf126a)) (q (w 0xb1c19dc17f0511 0x1fb437a807701da 0x8f439443b58002 0xed43e187d502fe) (w 0x3b403b830b05ca 0x1d6c14b8311052e 0x164c3ee880080ef 0x8f63e087bf0f86))) (q (q (w 0xa5e2e085c500ed 0x1da21dac3b90e41 0x53e0c6876d029e 0x216413883c9855e) (w 0xf6a1f1c7090d6e 0xf8c18582f51742 0x414b8771141a 0x206214bc5c50b82)) (q (w 0x26aa1edcadf038e 0x140c2a488ab0432 0x1e343c5859309ae 0x86601187910f1e) (w 0x29da13fc7df04fd 0x9fc28189ab115e 0x1d421f1c7ed0da2 0x26aa291c78b108e)))) (q (q (q (w 0xf8c0bc852316a6 0x1e743f686f50da2 0x8dc12f896f118a 0x1dc1e48297049e) (w 0x8dc10c87090d6e 0x17c400543e3852e 0x15064d583b917fe 0xf8c186814f10fd)) (q (w 0x216410c87090d6e 0x53e14b8077046e 0x172433a846f06c1 0x7640f085070c4e) (w 0x1b1c2b285330776 0xee41438a8b0da2 0x135c51287e50a92 0x1e4c3e8818b0e52))) (q (q (w 0x53c3eb87d50f96 0x8dc125824f048e 0x1e2a0a7c29700ee 0x1e443c7878d019e) (w 0x27c427740cf8046 0xa140c682ab015e 0xf240f0c29115be 0x33c38486b70a06)) (q (w 0x63454b436185ca 0x99451c82af07da 0x152c2a684d704be 0x1e743c7812f0bae) (w 0xd843e98a750f9a 0x1bd446286b70f92 0x33c3f6896f0e12 0x14143fe40cf85ca)))))) (q (q (q (q (q (w 0x309c0c684ed0a0e 0x165c2ca838103b2 0x1b1c2eb85db0a6a 0x152426b86f50d72) (w 0x1e4c3e88a250fca 0x33c3eb87d50f96 0x4c14b830b05ca 0x1e742a0885a819f)) (q (w 0x1b4437a88c50a46 0x1a9456c87ed12de 0x93c11b88590432 0x8a40d3834104be) (w 0x53c07082b30b92 0xa5c00980cf00ee 0x16fc57a40778ee2 0x5d449440cf8bb6))) (q (q (w 0xc2c1728099019e 0x8ec11b82390622 0x1dac2b885491356 0x1b442f18607053a) (w 0x90a04cc7ed0dea 0x60c32386390782 0x10c445981bf0c4e 0xbfc36b81f5147a)) (q (w 0x166c48583f1070a 0x33e2a482e50bae 0x5d40bc89310ecd 0x33e172890b019e) (w 0x163c36b89771479 0x33c13a82fb0562 0x242c2eb85910b7e 0x8dc188830b05ca)))) (q (q (q (w 0x2643b585491356 0x43f686d10dea 0x1da403b829709be 0x1d6c0ee83028133) (w 0x26604c876c819f 0x1d7a070c3bb13b1 0x5e413f414f852e 0x2ae42df8ab0837f)) (q (w 0x5d440b41d98eb2 0x8dc067421982f2 0xc34188828d05ca 0x1e4c01185e30432) (w 0x8c3f686f503b2 0x1f543e885490f26 0x1de14b80770132 0x1c7204cca5d16bd))) (q (q (w 0xf0c1778727096e 0x1d3a067c023165e 0x1ce20ecc7c113f2 0x1324067844702f6) (w 0x1dc2e186d703b2 0x1a7c2f1860702c6 0x25bc43487ed0dea 0xf6a067c14f0046)) (q (w 0x61417f42199826 0xc2c0f08999030e 0x2cc0c541e18432 0x92c3b28495024e) (w 0x2ce0b18307048e 0x309c0cf8b570edd 0x170c3a180b30616 0x1f9435c850303c2))))) (q (q (q (q (w 0x1fb437a85e30c0e 0x1da4011896f10d2 0x1dc00980cf02fe 0x762059c14f052e) (w 0x2c0b4836d167a 0x161c2a3854508ce 0x25bc30386f510d2 0x170c01185e30fda)) (q (w 0x266434a824f044a 0xbfc1488341027a 0xb94613820b038e 0x1dc009830d0622) (w 0x33e0a7829709c2 0x4bc24a85c30f69 0x1f4c3aa82ef0eaa 0x53c01180cf0166))) (q (q (w 0x2ce03b85bd00ee 0x1e7a067c18717b9 0x53e3f686e511e2 0x112422189e10db1) (w 0x24542c982c30582 0x53c11e87c10e6e 0x1fb430185030dea 0x2cc401187e5037e)) (q (w 0x53e0bc817502e2 0xbf417d885707b5 0x53c0b4c30d0622 0x1ed20a7c2970166) (w 0x1efc3f085c30cce 0x1dc0b1817902e2 0x5a414b878f0046 0x16f4059814f052e)))) (q (q (q (w 0x185203bc77100ee 0x1ef43e08593187a 0x277a059c0ed0b8a 0x293c46b8c310392) (w 0x2cc0bf8b2a829f 0x1714271814f0002 0x1db43ad801300ee 0x27bc49d8bd28167)) (q (w 0x1dc2e284e30166 0xbbc4b982c68167 0x2d2a0b4c74f0f12 0x6fe3a7878905de) (w 0x6fa068c0d10e85 0x2caa0b4c1690b86 0x1d7a0dfc4e3029e 0x1bd4434876f01a2))) (q (q (w 0x178c3f6896f0c0e 0x5fc0df85c301a3 0x1d6c076888502d2 0x5a605980770026) (w 0x138c2e1800101a1 0x2cc5fa816913de 0x1432059c76d00ee 0x1dac3a18765092a)) (q (w 0x1a3c59540d18ebe 0x16f43b3817f01a2 0x2cc2e0875b01da 0x5a63b6801300ee) (w 0x2f4c2c5824b0a55 0x5a40dfc1a9055e 0x2d2a059c0770166 0x5a600080ed0b8e))))))))) (q (q (q (q (q (q (q (q (w 0x9427d842309a5 0x82c4f181a5039a 0x62c12b830d0622 0xbd4271875b02d2) (w 0xb9400980770b8a 0x2cc18683110416 0x766254875a82d3 0x6340ec85c31685)) (q (w 0x8dc0b48885184e 0x2cc186831105ca 0x1d0c1778b4282d3 0x1db20ecc5c30ebe) (w 0x16f42df821981a2 0x5a60b485c10eb6 0x2cc0b483cf0621 0x3b440840b380ee))) (q (q (w 0xc340bc81750eb6 0x170417c84e3029e 0x2cc03b80130b8a 0x8e60bc876682d3) (w 0x8ee3ad80ed0166 0x2cc03b8bf5182d 0xaba0b4c23b02d2 0xc444f181a50cca)) (q (w 0x8ec0b48c2100ee 0x92c5e941698166 0x27140358104834b 0xf3c12781791152) (w 0x138c2a18889045e 0x6a40d289ef0166 0x6fc0b480770026 0x1de3b8807702d2)))) (q (q (q (w 0xb72059ca950eb5 0x230c44a857904be 0x25bc46287690ede 0x41603b81fb0b8a) (w 0x61c12c87e30439 0x47c1e28c3282d3 0x164c44a8578834b 0x1da43b7896f118a)) (q (w 0x7ec46e899904be 0x7ec0ec80b302f2 0x3b403b876702f2 0x2c9a0dfc1050eb6) (w 0x1d7c3a1876f05de 0x2a5403b81fb043b 0x8ee0df81050eb6 0x41418682fb1031))) (q (q (w 0x1dc0df88370476 0x21bc58441058ee2 0x8dc32841bf80ae 0x27cc172830b055e) (w 0x178c3218abf1686 0x30ec3b3817f037e 0x4140fd80ed0b8e 0x3b411c801300ee)) (q (w 0xb7c3d5423b8eb6 0x1d7c3a1876b05de 0x178c32187ed0dea 0x7ec0bf81bf0b26) (w 0x6fe0fd81d90ede 0x2ca0ecc4950595 0x1dc0828013037e 0x3b411c823b0eb6))))) (q (q (q (q (w 0x25f2009c7710eb6 0x2cc0fd821d1876 0x2ce03b81050026 0x134c268825b1779) (w 0x30ec60b80b2837f 0x4e03b81050026 0x170c25084a31715 0x4e00987708167)) (q (w 0xbbc0ee86d3139d 0x1d7c3a1876b0eca 0x17043ad85bd0b7e 0x3b411c80138026) (w 0x305c00941058eb6 0x4e03b8105106e 0xd5c1ad88090ec1 0xbbc369849512a2))) (q (q (w 0x1d0c3b5876503ba 0x1ba2082c75b0ebe 0x4c4328ad705ae 0x2d0c3b8421d80ee) (w 0x1ec2e1830b05ca 0x1dc009825103f6 0x8740678b9b043a 0xac03b801304a2)) (q (w 0x2f4c03b8013042a 0x4e03b801304a2 0xae58488210ed5 0x1c5203bc9c91331) (w 0x33e396874302ca 0x4620b2c6d30ec9 0x9f409e41fb833e 0x8ee5fb8890843b)))) (q (q (q (w 0x45211ec58d0569 0x62a05ec0bd02de 0x1ac2f842438b46 0x9fe218862e84fb) (w 0x1daa146c3cd17b1 0xac214bc7610d5a 0x9340fd429d8b1a 0xc541c6891883f7)) (q (w 0x199a15ac84f074a 0x67c11742c18002 0xc7415a42c3849a 0x1dac25f8760858f) (w 0xb7626b83c68597 0x2b1a030c0ab00c1 0x171c2e182b3002a 0x247a055c1a7000a))) (q (q (w 0x152436042df86ca 0x261a181c5dd119e 0x4fc37c891f1026 0x170c27183370072) (w 0x1baa1a0c13f0b7e 0x10ac21683d90662 0xe41a080e508a6 0x1d921a0c83b0663)) (q (w 0x10b419a83618dfa 0xcc41a080e508a6 0x9b416943318072 0xbac173884311ea) (w 0x1eac32c835d0c76 0x17fc0ee84d711b2 0x261c196866c84db 0x1d0c177843685d7)))))) (q (q (q (q (q (w 0x1dbc3af85c30ed6 0x25041448302865b 0x140c26b832d094a 0x1d7c3b687690ede) (w 0x170c3b583310ee2 0x1d6c19882eb0072 0xcdc2df813f0b86 0x4fc2e185bf09c6)) (q (w 0x19a175c0ab0402 0xbaa181c40b081a 0x2bc41d342eb8b8e 0x246c01c432d86ca) (w 0x10b42df8007065a 0xcb617580e5066a 0xcb40d3806d158d 0xf64509432d800a))) (q (q (w 0xe448d8985085a 0xe44a08ba2866f 0xe419683370946 0x2c12196c2eb01ca) (w 0xd063b7876b1186 0x261a196c5c70659 0xbac072891d0906 0x18ec462834086bb)) (q (w 0x2c24158822104be 0x8dc01c85e11282 0x6340d18aeb0ade 0xcc42df87690566) (w 0xe407283370946 0xcb41ae875b05d6 0x138c27f40ab8156 0x273419c83dd0347)))) (q (q (q (w 0x170c17580ab035a 0x2472175c83b0157 0x8f617580e5047a 0x247411e80170389) (w 0xbac0728335085a 0x231c003891d07ce 0xbac07280ab06c2 0x231c1f3891c8157)) (q (w 0xcd415a41c5800e 0xbae21183a4847b 0x1d6c01c817901a1 0x109440787ee865b) (w 0x108c411891a8663 0xd84035832c866b 0x8d4068875a866f 0x12d4200858f0556))) (q (q (w 0xca455d83370cc2 0xcd421384cd09a6 0x16f42e080390102 0x2ac071800b0662) (w 0x1db42de84df06c2 0x2122068c5bf1076 0xe419684d1095a 0x1ac15882750eda)) (q (w 0xa7448683690756 0x17042de821d0016 0x20ec01c80d10156 0x3462df83610b7e) (w 0x1da43b7889d0ed9 0x1b942088608843b 0x230c18180c90fea 0x1dc4281876f112a))))) (q (q (q (q (w 0xf144c8429d8ed6 0x26742bb85ab063a 0x1bec35987050fce 0x140c26b85dd0dea) (w 0x131a19ac6cd0607 0x10c422987710b26 0x164c19a43378072 0x175441a8576866b)) (q (w 0x5fc0f043418bba 0x17742ea86f50d66 0x78628180d10072 0x26521aec451070d) (w 0x1d8a1b6c4531222 0x3443b4876d053a 0x2854005429d8b86 0xe9420f8487007e))) (q (q (w 0xd941c0c3ab05d6 0xe1605580391236 0xe121d3ca4b0fe9 0xa7401c84511226) (w 0x109c194831a870b 0xeee25184a108fa 0xe1401c84cd0072 0xbbc3a44385853a)) (q (w 0xd5c2438783107e 0x1fd444e83c5073a 0x164c26b8431066e 0xc0c24485d7099a) (w 0x1dc42c983350a92 0x1da43b6876b0ede 0xe42ee829d070a 0x170c2e380d10156)))) (q (q (q (w 0xa745908038853b 0xc0e14e8039132e 0xe448f8bad0b75 0x114c4ad8426866f) (w 0x128423e847f066e 0x2ac01c83030946 0x24e2181c29d01a2 0x16ec266833788fa)) (q (w 0xa74181813f1616 0x1204217429d8072 0xd8441d80ab1046 0x15dc524876a8607) (w 0xd8441d83c5083e 0xc74211823a870b 0x1acc38283850606 0x246c2c985ab0dca))) (q (q (w 0x20ec01c85dd0862 0x13343b485030ede 0xa743b680d10072 0xc74359823a8607) (w 0x16ac4b182eb0dca 0x10c4265891b149a 0x164c28180390bba 0xfd44d0895e8477)) (q (w 0x2d7c2a381e0870b 0x2c0408373093e 0x2aec1c2842b01c6 0x171411d859309a6) (w 0xc0c24483350ed6 0x1dbc01c835d0156 0x20ec3b483610eda 0x1dc20f0c0d1053a))))))) (q (q (q (q (q (q (w 0xd841ae81e106da 0x34401c829d1076 0x29441b7813881a3 0x20ec01c86f9123e) (w 0x244c1b78a188273 0x1be426984d114a2 0x209a0f0c83b0072 0x170c4418afb0272)) (q (w 0xe4055883b0df2 0xe3c33b423b81a2 0xa7615a83291232 0x19dc33684a30701) (w 0xe4055845308a2 0xc0e2e1823b01a2 0x128423f88f30635 0xe418184cd0946))) (q (q (w 0x23740c543038476 0x27ca194c5c104ea 0xac419485c902d2 0x13442aa855b02f2) (w 0x24641c682eb071e 0xe448d845308a2 0xbae11d830301a2 0x12d4194c4010b71)) (q (w 0x13344ae851f1576 0x160c517436d8072 0x266c2b685b9127a 0xa744ae836d0632) (w 0xbac26683030476 0x130a1b6c03901a2 0x64445f860d07a6 0x1d7c2bd81d50336)))) (q (q (q (w 0x190c382821f0442 0x164c2ea87010dea 0xc2c3b8825f046e 0xa1c43f8bb1055e) (w 0x6c425a818b0802 0x151c2aa855700ae 0x15141d5875b02d2 0xbc0408373093e)) (q (w 0xe1421580e30016 0x13841ae876f1576 0x12241b685bd0b8a 0xc0c3b482eb099a) (w 0x17842ee823b0812 0xe41cb80ab098a 0x5a609f802f81a2 0x12a0c8c0e30e0d))) (q (q (w 0xacc0f182250452 0xdac5d3842111de 0x1d0c136875e8337 0x2c240448761046e) (w 0xe4068817f11ba 0x16fc3b7876b0ed2 0x1ec3ad802f06c2 0x3440cd811f026e)) (q (w 0x2ac0c8800b1236 0xbc1b085bf0072 0x156c1c985c702d2 0x114448d89190aaa) (w 0x3444cb84cd09a2 0xbc0b483610072 0x11f449c895c826f 0x4dc251891b0b86))))) (q (q (q (q (w 0xbc01c80d106c2 0x229c29b402f82d2 0x1d0c0ee88c305de 0x3462ee875f0ede) (w 0x2fd40bc89ef0eb6 0xfcc052848706ae 0xe4087846b01d2 0x1db42a4883b0156)) (q (w 0xbc09f8a7f0656 0x5a64d083e4826f 0xdc4253419187e6 0xd5c0bc80d08337) (w 0x5fc01c40d18072 0x1bc06883aa8477 0x34611d813f0eb6 0x4dc0c8819b1152))) (q (q (w 0x16fc271876b0a92 0x171c3b680ab0b86 0x133441d813f005e 0x5a209bc03909a2) (w 0x2a0b4c83b0b7e 0x5a40cd848700c2 0x247c1b2845d0156 0x4fc41d8039099a)) (q (w 0x2a3c18d4061826e 0xe403084a30942 0x186017813f1076 0x15b427a82550485) (w 0x3441d5854714ca 0x8ec3b5887b00de 0x2c27189690b8e 0x13442e181910336)))) (q (q (q (w 0xe403084cd0b7e 0x2ac09f883b005e 0x6a4447824281a3 0x25a40cd800b01a2) (w 0x170c2df84e30322 0x133441d802f0156 0x34601c8061027e 0x1bc00483e50335)) (q (w 0x16fc09bc4e3105a 0xe342b783ab011a 0x145422e891f1592 0x133426880d1136e) (w 0xbc09f883b0156 0xe92068c03900c2 0xc6c28b832b06de 0x18406884a30942))) (q (q (w 0xbc01c813f1076 0x34653d800a80c3 0x138c00589c51395 0x307c0468a9a82d3) (w 0x202c26888d70352 0x29341b28a4902d2 0x34422984511236 0x202419983ad0086)) (q (w 0x18401780ab0072 0xe40bf8ba282d3 0x64601c84d102d2 0xc6c197847d084d) (w 0x64425184a11236 0x646030802f0072 0xd8211dc51b0b75 0x12a0c8c1690322)))))) (q (q (q (q (q (w 0x8dc0e9856d0726 0x1bbc32182210446 0x107c27b85010b56 0x1dc42f085dd174e) (w 0x246c1b58431132e 0xbc01c8061099a 0x12e0b483610322 0x214c2eb8ae90ebd)) (q (w 0x15bc11b82210c76 0x2dac1ca84f50a8e 0x2c2402584850076 0x6340d4875b00e6) (w 0x17842ee836b0566 0x170c271876f0b26 0x133448d877102fe 0x13441b085c7132e))) (q (q (w 0x644017816900c2 0x2854243403b8072 0x2dac51b83df14ca 0x2ac01d800b07be) (w 0x5a41b085c300c2 0x88a01dc191005e 0x1bbc58481dd0c86 0x6a4025c5ab0eb6)) (q (w 0x13dc27f8501031a 0x5e40bf803b0846 0x170c3b584e30ebe 0x13442f085dd0b8e) (w 0xbc26685930862 0xe44cb877106c2 0x16fc0b4876f00c2 0xd84059816906c2)))) (q (q (q (w 0xbc01c81690322 0x237c3258744805f 0x2e9c377811f0c0e 0x774280841f0b56) (w 0x17743ad8a231162 0x142c98431005e 0xee01c813f1236 0x175c13482ef0e89)) (q (w 0xf14382885311aa 0x16ac5b586e50dce 0x4642a38501003e 0xec128856d0ade) (w 0x1774002800901ce 0xe422a8431005e 0x1d1201dc593027e 0x121c177811f11be))) (q (q (w 0x15b42a3838d0bae 0x181c42987ab046e 0x16ac37786e70c86 0x288c58481dd0a02) (w 0x5e401785dd0eb6 0x164c266843102fe 0x134409f89970ee2 0x2df42b640618072)) (q (w 0xf7c03082510462 0x5fc00580711236 0x1dc426881790076 0xe4266813f132e) (w 0x12a01dc75f0ed6 0x13fc280818d0356 0x17842ee833909ee 0xd6401d404b827e))))) (q (q (q (q (w 0x164c268817f0096 0x265c3b884cd0862 0x1d7c3b5813f0072 0x12e017875c8077) (w 0x1d0c01d82ef0939 0x1c144298b050ed2 0x16bc0bc86e50dce 0x11542c9872d057e)) (q (w 0x133426887710862 0x4fc01c85dd132e 0x1d7c02582690ed6 0x1dbc2e385c309c6) (w 0x14040c684fa8077 0x2ae0be872c80c3 0x12c01c8169857e 0x88e1b2891a8323))) (q (q (w 0x1ba0f1c25103c5 0xe40bc817f00f6 0x13440cd85c30b8e 0xec1d58039130e) (w 0x88c40483a5083e 0x1ee01c84530076 0x1574109820f0615 0x15410682108487)) (q (w 0x246c1ca81510116 0x134411183ab090e 0x1ec121819b0072 0x29a203dc5c30076) (w 0x1ee01d807b0906 0x1d7401c8169081d 0x2a0427c408b805e 0xbc09c85150ade)))) (q (q (q (w 0x23e411b861e8273 0x175c28085730aca 0x1bd427c806f0832 0x6340bf86030d16) (w 0x219c32d865d0cae 0x4cc3a182ef11fe 0x66c243800b023e 0x1d7413480390bba)) (q (w 0xc744c383ab005e 0x212a099c549074a 0x1c542b2823f01c2 0x165427c817f0a02) (w 0x1444154857b031a 0x1a1432a8603118a 0xf1420c868d0d12 0x1db418e85490266))) (q (q (w 0x2fc409c8a51074a 0x1dc416f84650756 0x1d743b782690116 0x1ec3b1875f0ed6) (w 0xe42f085dd09a2 0x138c2e3803b005e 0x121a01dc4310b86 0xec266407b814a)) (q (w 0x22c3b7403b8072 0x15b2045c7630ebe 0x21bc387838d1502 0x7da052c80911ae) (w 0x175c29980370332 0x14d4134826309e2 0x2c1418e8547032a 0x1da415a891909ae)))))))) (q (q (q (q (q (q (w 0x226c3828853014a 0x16bc37286e70d66 0x1154228872d057e 0xe42ee84cd0862) (w 0x12c1b0883b005e 0x1dac3b787710b26 0x872070c4e30076 0x1db42c98361074e)) (q (w 0x26343b7876909ae 0x20ec01c80e1029e 0xec3b5877106c2 0xd9c48d40e189c6) (w 0x24642aa891a8267 0x133422881331012 0x4cc3f480d08273 0xe40a8c80906e6))) (q (q (w 0x116411b822e82d3 0x1541ca85470a7e 0xe4268803902f2 0xe9418e8891031a) (w 0x2af406486e50d66 0x1d6c1d5806b03ce 0x1acc48d88910332 0x3241d286e5063a)) (q (w 0x20ec01c84310266 0x138426683610096 0x4e43b681690ed2 0x164c1b0883b0072) (w 0xec070876f0ee2 0xec41d8039132e 0x1d8a070c5bf0077 0x94443d413397e2)))) (q (q (q (w 0x16244ee856d011a 0xccc052886f071a 0xec1b0802f1012 0x1344070883b1236) (w 0x2acc0c540a58072 0x96418385af0546 0x18f42b787e71072 0x1fcc47080c70a02)) (q (w 0x1bc0cc81dd0012 0x1dac2f085dd0eb6 0x1cb415f844b0862 0x15c025883b08aa) (w 0x78c01c817f02f2 0x8f43b4875f0ee2 0x156c1d5883b06c2 0xad448c866d063a))) (q (q (w 0x246c2288361014a 0xe4268883b132e 0x296070803b0b82 0x32c32a87e7137d) (w 0x25544b086cb0d8a 0x29fc1ab84d50b12 0x17842ee88090666 0x81c1ca41398862)) (q (w 0x1d6c0868b87045e 0xc74448818d0332 0xa9a0cdc02f074a 0x2c0c683e11486) (w 0x8c4036822f0746 0x14dc0e981dd0eb6 0x226c0cd835706d2 0x1b9411b86550d66))))) (q (q (q (q (w 0x1da447688290dde 0x2943b685490272 0xd842f085c10ebe 0x246c218876b0076) (w 0x1dc422a872d057e 0x12c41d8039132e 0xda406840a581c2 0x1332070c8090e1e)) (q (w 0xea052c039014a 0x34201dc0a50b7a 0x2963f4880906e6 0x146c2a483410ed1) (w 0x16ec3b683c50b22 0x1dc451988a30b72 0x122401c84d30322 0x16b2068c76f0076))) (q (q (w 0x19543f382a700c2 0x1b3406587010df6 0x145c197876d085a 0xec24485e10bba) (w 0x1862c9876b0096 0x128c48d89391105 0xeca09cc0390076 0xf142bb87050dca)) (q (w 0x177419a876d0272 0xe42c984a30912 0x1843b587690076 0x128c48d84a10636) (w 0xcda030c0390076 0x1843b885bb0a36 0x1dac06884e30ede 0x128c48d84a10636)))) (q (q (q (w 0x1862e1803b0072 0xeec01c861d0075 0x16fc01c803b00c2 0x23240f0876c80c3) (w 0xa9c2ea818d0a92 0x1bbc373865510a6 0x24dc15f876b0b5e 0x117c1a5872d0266)) (q (w 0x17842ee84310996 0xc6c09f804b0912 0xe401d84a10946 0x171c04540d180c2) (w 0xe43d280d109a6 0x11fc1ba408b80c2 0x16ec28d8a330a4a 0xc6c0458771123e))) (q (q (w 0x4fc01d84a10946 0x1862df80610072 0xa74404838b0e1d 0x1841b0883b0076) (w 0x53c19a87688117 0x1dac271808b0eda 0xd843b787710912 0x346030803b1076)) (q (w 0xe2c1c788091231 0x195428880b68273 0x151c2ea8701027f 0x6dc0c889190196) (w 0x246c1fa89b3014a 0x12242ee81390636 0xec2c9804b1076 0x1841b087710072)))))) (q (q (w 0x181c0b282d28273 0x18421880c90dde 0xa944f488d48193 0x1bbc37286550e0a) (w 0x32426981910b5a 0x2d7c3af81d304d2 0xe2c1c784ad0b8a 0x12c41d85e10bba)) (w 0x140c01c803b0b26 0x326030876d0ed2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,63),(1,12550668433),(7,59485062437019035034756677438475403335),(8,130868802688602808906743815),(9,136351723815006),(12,127008760782983),(15,128106460790951),(17,516155),(18,1040434330542112918),(19,1085495065290563751),(21,747786513489713465411993206831),(23,1499231),(28,1835103),(29,1802335),(35,1540129),(36,130305953980587),(37,778294),(39,102816351125675),(48,1794143),(51,35063091988392191936053318),(57,113261375783055),(58,12618009843415447429145),(59,1035928531555983534),(61,8117553796212874993811),(64,13892935819),(65,981870491076845706),(66,1121529363692970134),(68,74962293200719305290121384),(69,136355616997471),(76,71335294362919492103053487),(78,1532018),(79,1103514961828012178),(80,846779546565165203),(82,1058472920522350799),(85,15100813336),(88,842273747646161041),(89,1085494518890602715),(90,842273747176317063),(91,1925178),(93,75264561576132710451806408),(94,5792966772361025167496),(96,16107962512),(100,72544220182533016329805919),(102,9187564045425740407009),(103,85772108693537),(104,136355684106335),(112,70730683825121340985827462),(118,824229107063308335),(119,113812742463633),(124,136905574195431),(125,6936818042713054306451),(126,132504909906093),(127,8006783227888810475654),(129,837769598262837394),(130,579425761895389505811138183262),(131,4563938340324288015775659239079992),(134,968387731553378443),(140,96768768655499),(145,703177750965524787600633831443),(151,4464630031478080127036),(153,117657945169943),(155,22107821767638557144419871539641604700591315083398),(156,9150670557276172869727),(158,118209782366355),(159,15975938776970580910102),(162,1990714),(167,74962330121229603585056975),(168,1058472921126330575),(169,134702456807590),(178,119857236893723),(179,85772108308513),(180,1058472920455176287),(181,70730757467960454830981289),(193,222104838832168),(200,88518806986809),(201,10469744731),(202,13208413748962376736809),(208,1040428282691272873),(209,1089999768187879590),(210,990912320115400731),(219,995413729243398294),(222,16175169711),(223,132506251952273),(225,126457662332999),(226,8929206034605582499975),(231,9187564020133684224177),(232,14765719648),(236,14020070494802197045277),(239,32340684347767820887670790),(252,7932924208295196156042),(253,1085468127255666827),(255,940873119763265763596097454152),(256,12282093703),(268,8855491117552640426031),(284,10805813344),(285,136904701575369),(288,9187491977930661314694),(292,1085466478122492072),(307,93694038682141518159069203),(311,118760544583766),(318,120410416210059),(319,118211593576471),(324,131951059410991),(326,111829881547431942942285874),(327,123708749643929),(329,132506722082989),(331,70729761082525511001456702),(342,16174669984),(348,1842038771873669164),(350,11437526291494759424041),(352,53332421574688),(353,1085468127255675049),(355,74962293200719308108980295),(356,16174710961),(357,12766200854575686836250),(358,1414163272303001642),(359,1414163272303001626),(360,1414163272302936090),(362,11745362065),(366,109412029908202684592807978),(367,9187491979034602627275),(376,9187451442787652133043),(377,614088989948012807706387939480),(384,1414162722278776874),(393,8523413693231168536710),(399,16174546990),(403,136905439903924),(404,136904030486741),(406,70730204065637143092797535),(408,968389932254158987),(413,1080987616431972399),(420,132506654736553),(423,1925234),(426,132504641470601),(428,16175128745),(430,8929237561452778873033),(431,131952201146465),(432,14631419999),(442,8855486620551492485288),(443,8855419019270699065434),(447,38689205319406831163392026),(449,8486484144393913065499),(451,8929206035155875651785),(452,127005338452137),(456,127005875372078),(460,16174776366),(468,113813011087375),(472,1414263889360969757),(474,1035907086716551247),(483,13355924648408021327914),(490,16174547089),(491,932341339932188806),(503,1990762),(508,10805714972),(510,74054971570132142487961751),(511,933994),(513,121508719665298),(514,136905439895721),(515,83022926962826),(521,91282791774431630768521230),(532,123709555024025),(538,1824024375511933004),(541,119310837670039),(542,9002857882568285814932),(546,1085471426126151848),(550,13651113095330338922551),(551,119311441690777),(555,9187568539678377894089),(559,123709622419609),(569,15100936345),(581,8892366574258918637736),(587,96768298819737),(588,986402131471908998),(597,123709890822301),(600,123160135155868),(601,932353984919879819),(604,12618090910408166268998),(605,16174669997),(606,34760233285634986286137366),(607,12765628834750780792858),(608,284758853980834210783664201807),(622,113811198722191),(645,1612398074985767010),(647,123155772473377),(648,11437499272096421175318),(651,132506856513737),(652,972895730905170071),(654,72846267097939447437983878),(661,9150666051479267508390),(663,8458081752435895626034420575330386),(664,63145347830451359732031829871780257818),(680,1085496167889240236),(681,257522660594037597616292093966),(684,134702658117778),(693,132506721820832),(730,1121530463808970968),(745,129199126544416),(753,237503102304318),(758,13872496542762679066649),(759,213856219643910),(760,120410415939723),(761,216055242899462),(762,218254266155014),(764,222652312666118),(765,224851335921670),(766,224853617901608),(770,2842939),(771,3547451),(773,14314948153214964662301),(774,216057524879400),(776,75264524642109965081100456),(777,3514649),(778,38689906381258822280511550),(780,8486484121854260568154),(781,3318043),(784,3547421),(787,218256548134952),(788,819750800968704143),(789,16174768303),(790,8633913996085943459883),(792,98416425255046),(793,3318091),(794,17531121683048928624328710),(795,16175169709),(796,222656742391880),(799,166584602312766),(801,3547439),(806,91277847263391892178780174),(810,3547447),(812,32340979549718945017839630),(817,616568195199875894981376540872),(819,436899197540089888),(820,2332704912893443004169322554933273),(821,123709555318987),(822,9150670556728431042760),(823,224306009833544),(824,111230362982076263191945324),(828,11437499272096421175334),(829,1013431426757615773),(830,3514703),(831,74962256293718159898493070),(832,16106922063),(835,11179690730671198224406),(837,3514711),(840,1414180314733232157),(843,3514715),(845,1117025214175707245),(846,15100805213),(851,3514721),(852,190773858123838),(853,1103513862249234576),(854,38689574245281106435366974),(859,3449191),(860,3481959),(861,8597218683924583137414),(863,198465338834984),(865,1040449725315760270),(867,3481963),(868,70729023428980979902242951),(870,14020070494803673833564),(871,132505983885488),(873,85768014356507),(875,123159933321309),(877,121510196502728),(878,14020102020550418202669),(879,3449203),(880,1085496166949920910),(881,1414263889361862703),(886,16174669885),(888,75264561576132708438302900),(889,316949224343168704206558650393),(895,91282532736386614472073254),(897,38690090862203211029659704),(900,230906032537662),(901,233105055793214),(902,316947410474810426097557692478),(904,58491062362195244701993486051009331232),(908,131956429406352),(909,1080981567977472079),(913,842273747645841542),(927,74962256293718160435380270),(934,7342811698354348181614135569932316),(953,8264925050529462878257),(981,11142315338119512449038),(999,12550824112),(1004,38689094494803559316799526),(1005,2941231),(1012,118761685901447),(1013,1558298803491651610),(1014,227057741840446),(1016,517290349550164463064450039035320150122540),(1021,16107307105),(1023,316947410622438425180156444710),(1026,15200693644017212915768),(1027,13893189703),(1028,127008023109834),(1030,16174678125),(1034,91277699689437103546294314),(1036,73148498426729119549341864),(1037,235304079048766),(1038,136905372786863),(1039,12765583798204147130397),(1040,11142671185715952746510),(1041,113813212414091),(1045,15101296793),(1046,1044962122311065775),(1047,123708548317337),(1049,136904298463385),(1051,16174620832),(1052,3449143),(1053,14631485535),(1054,38689869402176441069002778),(1057,3416379),(1058,102814874558598),(1060,102266662289564),(1062,3449175),(1063,1053962173465329862),(1064,38689426680315922522431502),(1065,3416445),(1066,136905573982361),(1068,12081045679),(1070,111829918476942290041921591),(1071,16711065689),(1072,136905439977641),(1074,16174776495),(1075,18136064257745605194104854),(1076,3416411),(1077,2842967),(1078,34760011924706101771681818),(1079,127008023109774),(1080,16644833409),(1081,12550070355),(1083,132502762291357),(1084,16711950489),(1085,932353986194964614),(1086,8301989710103177642144),(1087,103916131229862),(1088,747786514375139103323181146126),(1090,12483674175),(1093,13892698187),(1094,8929260079443331440723),(1095,132502896615590),(1096,13208413754460270542886),(1097,128650578813027),(1098,133056611278947),(1099,100617059377294),(1100,132505715417264),(1103,8966153550553756868782),(1104,16174678121),(1105,136903627784393),(1106,118211392684167),(1108,127005875363990),(1110,3121495),(1112,8523413684433464967302),(1113,316949224232528776009641082936),(1115,113809588076679),(1117,38690090862210908685041720),(1120,38689611147776452572176413),(1121,16643956851),(1122,3416435),(1125,1049465169229701263),(1126,1630414672786972770),(1128,16175136943),(1129,113810661818503),(1130,1666398390298755122),(1131,1040455773166624934),(1133,837768498549981340),(1134,132503634780316),(1137,69823804979453883109982342),(1138,3121467),(1139,1711431637323751453),(1141,121510666248348),(1147,56826413405907541311045770),(1149,103915594293390),(1150,8486322025257252274310),(1151,11585073225236054728730),(1152,6936818040514165268627),(1153,3416427),(1154,38689574254271261716135983),(1155,16175136817),(1157,1711429987989159996),(1159,1013428127551529110),(1163,103365838373009),(1164,1117025214578606280),(1167,136904298930380),(1168,123709890977992),(1169,113643749955257344492765209),(1170,136903694622889),(1171,1914089222441615402),(1173,1310769),(1174,136904298913952),(1177,128108205777056),(1180,8597218685024632193230),(1181,1040455771018895529),(1182,9187564044322940010673),(1183,127005875388591),(1184,15101296785),(1185,4464630031477811691576),(1186,38689205319407381657403424),(1187,38689094629935189986885658),(1188,96768634388637),(1189,436899197137535038),(1190,1121520016703504534),(1191,130307833176236),(1193,132506990731433),(1194,1630365194696540234),(1195,136905372786864),(1196,12617752729),(1198,132506856521949),(1200,1040449725517127830),(1202,932353986195153040),(1204,1085494518957400233),(1205,11342708881),(1206,1035925232752582790),(1207,228707009282110),(1210,4722888959806357078078),(1211,119861331779735),(1212,12550643865),(1213,134705275666645),(1215,4722789853673566847002),(1216,38689094494807957900247062),(1217,316949223531480426020239458329),(1218,118761685926023),(1219,13893189767),(1220,3911169165215450349574),(1221,15101034649),(1223,8486475169637500305608),(1225,1035945575932575944),(1226,136905574064343),(1227,136904298954967),(1228,1035928531555958952),(1233,1121523315976364201),(1234,1914089222441812010),(1235,8560329705974532849870),(1236,1058472370632253645),(1238,16175169641),(1239,1878064824006098994),(1240,15100805209),(1241,15101239456),(1242,1040450275608510671),(1243,136905372827879),(1245,123708816728209),(1246,132503232192680),(1249,1121528814071767261),(1251,130304208887976),(1255,4722789854223926640666),(1256,8892181926124239323292),(1257,16242204859),(1258,579425459663930110101102878920),(1259,7708172398800219968447085843800093),(1261,38884584388056541272163294952773828742),(1265,1080959579356135568),(1266,1310781),(1267,16174768288),(1269,16711876725),(1270,12617777201),(1271,74962256293718160435437736),(1273,842273747646120104),(1274,103915929870504),(1275,1666456664415027250),(1277,8929206035155875692742),(1278,1666456664482406450),(1279,132503768924305),(1280,104575551798932480008347677),(1281,1089999768255258822),(1282,16175136913),(1283,1094475326778867880),(1284,16174522513),(1286,12550791341),(1287,1040450275608019079),(1288,1089975025887764626),(1291,15101296797),(1293,136905506881717),(1294,599232499886541710892159123602),(1295,123709823836361),(1296,1121500223614935217),(1297,8560329705972183711912),(1298,227057741840443),(1299,132506923630797),(1300,1121528812594921645),(1301,108207753172554966517997666),(1302,1121523315976560841),(1304,136905372786904),(1305,136905372664009),(1306,616567288431679148076333121704),(1308,38689906390261073732845630),(1309,134706416484541),(1311,1121520016703463627),(1312,136905574064281),(1314,12550799533),(1315,134706416476340),(1317,13892149319),(1318,121510599155912),(1320,1035947225669820618),(1321,32039633624114613744893962),(1322,9187564044322335940742),(1323,11585037196439035723823),(1324,127008090284239),(1325,1666395090622799925),(1328,1049465171175858323),(1329,1013431422931935385),(1330,132506856521931),(1331,1053939631262097546),(1333,132503232192684),(1334,1053962174002225353),(1335,7637861869307659632774),(1336,133606837706953),(1337,38690090808160015501213752),(1339,1053965465691201632),(1340,1089990971155439762),(1342,1040449725315375251),(1345,12618090910408166268950),(1346,13208386729564038815782),(1347,8966090515553747280019),(1348,113643749955257346237980728),(1350,121510733406406),(1356,1085495068377907400),(1358,1121528813870399686),(1359,134706416558269),(1360,1121529362955042976),(1362,134706416525492),(1363,1121529363693248692),(1364,12081045649),(1365,136904768463029),(1370,8892366571509669748870),(1371,9150021959755732615193),(1372,14020102016151365050397),(1373,123709555277981),(1375,16174768301),(1376,851283146192576679),(1377,1085463729074946190),(1378,981904030141407378),(1380,9187564045425740357849),(1381,1044962122311000233),(1382,132506923172011),(1383,8892366571509669814442),(1384,12148015261),(1385,12684951709),(1386,1049465169229701254),(1387,12685107368),(1388,12147990681),(1389,846779545691775003),(1390,93469629595694),(1393,9150598488137263218840),(1394,977399330532155534),(1395,1794162),(1398,235304079048763),(1403,1121528813870399654),(1404,1053963823470960778),(1406,14020102020550821240892),(1407,1035947225669755014),(1408,11745337497),(1409,96768767647783),(1410,13651113095330943262770),(1411,837748703112060986),(1412,113259361722383),(1415,38689094494803009225408526),(1417,16107962574),(1418,106390194929471083826642973),(1419,15100747869),(1420,16107815009),(1422,56826413423925238221193362),(1425,9664602191),(1428,132502963724459),(1430,65894427117316265315844242),(1435,316945295002213565533790887965),(1438,123709488201888),(1439,1013429776415981724),(1440,1532010),(1442,132503299317935),(1443,56826413423925238221193367),(1444,8486321992267675230262),(1446,12550840480),(1448,6899879516919020281999),(1449,15704399981),(1452,7969961829223346929810),(1454,132503232192687),(1456,1080992019110371495),(1457,1121530463741853863),(1458,824256600223375531),(1459,136905439453353),(1460,15101264017),(1462,1121528814205984944),(1463,9664471119),(1464,136905372336297),(1465,132506721837225),(1466,136905372541104),(1467,119853948723275),(1468,132506252083360),(1471,4908912642396202648349303235002568),(1473,13355929156955920621615),(1474,14630527069),(1475,8744810635517526139046),(1478,75264118786714899765182671),(1480,579425459774628592790361669766),(1482,136349643120727),(1486,83571004678233),(1487,11745435808),(1490,136904298463389),(1492,108202698242195238399959087),(1493,1116992770998689846),(1496,136905574064332),(1497,71032693910083965768220828),(1498,7896030720146233507974),(1499,136904298946720),(1500,599232499222458924238951006376),(1501,8892384588107202551974),(1502,132505983983792),(1503,12617900201),(1506,9187577558970112794791),(1507,113810930253963),(1508,10805715040),(1509,10805452879),(1510,9187577558970112794774),(1511,10805313552),(1512,13825745009),(1513,127005875372207),(1514,933978),(1515,9187568551774012203175),(1517,8633913992795529773222),(1522,932341341542989959),(1523,132503701938344),(1525,1103503417291497651),(1526,1121529362955043005),(1527,131956428775520),(1528,83568722632727),(1529,8043708243427744768027),(1530,1089998115900416169),(1532,119857237680263),(1534,8634004053787322966044),(1536,111829881506892948957519927),(1537,1121529914053157045),(1538,1824007880823758854),(1539,136905507012789),(1540,108203104088588605979025455),(1541,103365905424529),(1546,16174489745),(1548,11275575449),(1549,1974445),(1552,10738704529),(1554,83572548182049),(1555,1089975026156232870),(1559,113812742217867),(1567,1035931280670605486),(1572,10201341985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6442d6813f0ddd 0x12c01c85dd1366 0xc6c1fa81b70196 0x5a43b485030192) (w 0x1db43b8803b0b26 0xd841ae80d10272 0x1843b780391076 0xafc08387688193)) (q (w 0x1154526872d1012 0xd842ee84310996 0x1dac41d87710096 0xe401d808b0eda) (w 0x18419640d180c2 0x4e62ee88ba820f 0xf844ed86310b1d 0x1704083810d0016))) (q (q (w 0x4e42c884df005e 0x3843b485030322 0x152441d83610192 0xe4045876d0ed6) (w 0xec24480610ee2 0x20ec1b080d10fd2 0xe406884d300c2 0x1841b0883b14da)) (q (w 0x22c2de80c88117 0x89c07d800a8117 0x1d7c110875b00d6 0x10ac5828269053e) (w 0x15c11b8643118a 0x15b435e86b5078a 0xa5427580670756 0x169418e838b071e)))) (q (q (q (w 0x2a7c20089fb0636 0x12c2f085b90b22 0x1dbc26b83610fd2 0x22c22985bb0a02) (w 0xe401d80611076 0x15c1c784128193 0x1b6c1fa83ab0636 0x195415380cb0856)) (q (w 0x66427686bd0c86 0x12c1b0803b0bc2 0x20ec01c808b08a6 0x253c0de40d180c2) (w 0x3ee3ad803b111e 0x1dbc26b80c901a2 0x2b54280876b0ed2 0x114c3f480e10b76))) (q (q (w 0x20ec1b0808b0072 0x16e2064c02f00c2 0x38401d80c90cc6 0x22c01c84530fd2) (w 0x326030883b06c2 0x8dc07d85e10aa5 0xeac2b6831d00ae 0x12c1c5838f074a)) (q (w 0x257456a85010ed2 0x114c3f480e10076 0x20ec1b0808b0072 0xea068c02f00c2) (w 0xe404584530652 0x88207dc0611076 0xe42f081990676 0x92c46d404b8096))))) (q (q (q (q (w 0x17042dd8375030a 0x1c04321804b0eb6 0x15242c8859f0baa 0xeac3b685b900ae) (w 0x3ec18d838b01a2 0x1fa407087690192 0x134c1b084890bba 0x20ec04584531576)) (q (w 0x1843b580390076 0x151404081ec8097 0x6241c5838f0b8a 0x16e420085a50636) (w 0x12c05284e10193 0x20ec045845306c2 0x34601c803b00c2 0xe2c1c780990ad9))) (q (q (w 0x264194831a8133 0x12c052803b01a2 0xe4045845306c2 0x12c2de80611076) (w 0x10042de80ba8133 0x12c05280990b72 0x20ec22983610076 0x12e01c808b00c2)) (q (w 0x39a04cc17311d5 0x2a1c48780990fd2 0xbc269804b070e 0x22c22983610076) (w 0xbe030883b0072 0x16e201ccbf305a1 0x14544d3403b9476 0x1862a485368097)))) (q (q (q (w 0x145427c81c716e1 0x7a447e408b8c22 0x29601787ec8133 0x263c068c5810b71) (w 0x179c59b40e19386 0x1dac3a1876d0a92 0x3ee01787650ec2 0x16f407041078b7a)) (q (w 0x12fc2f286a881c3 0x1d843b587710da6 0xbc01185bd0eca 0x38624488eb01c2) (w 0x4362f285e70fa9 0x17043af80e1020d 0x41e591876c81c3 0x134a09cc2970ec9))) (q (q (w 0x1542070c0e102f2 0x2bb209fc87704b6 0x1d9c38886a7005e 0x34449c4169805e) (w 0x3462de895d1386 0x5c4068887102d1 0x384258848902c6 0x5a656882c881a3)) (q (w 0xb220c8cc250ecd 0x15b20cdc19115b2 0x34443b894f02d2 0x3462de80e10962) (w 0x4fe2de8175027d 0x2c4c07084b101a2 0x1a043b340d181c2 0x1704068875e81c3)))))) (q (q (q (q (q (w 0x114425580fa81a3 0x41429440fb8ece 0x2ef4255825904a2 0x16f4229845112ba) (w 0x1d9c01780d10b82 0x3ee06885bd01f6 0x2ef4255825b019d 0x2ef2082c45508a2)) (q (w 0x414258813f0336 0x1a9c2f484c8820b 0xa6c13a88810c82 0x270c2d9830d02ae) (w 0xb2417d8ad908da 0x8dc128875b1612 0x41409f895d177a 0x12c421885bd0912))) (q (q (w 0x3ec26284af062a 0x2c6401780d107f6 0x3462e0875f01f6 0x2c3a07dc59f0b69) (w 0x2892082c02f0332 0x2d4c3b6413f805e 0x5a60bc8ba482af 0x1efa0cdc9250621)) (q (w 0xd6c4aa41b794ee 0x78622a84d2837b 0x78e2dd85210915 0x18fa0f3c0df141d) (w 0x6ac27f41ed805e 0x6f43b641f78672 0x19ec26941bd8ed6 0xfd41fd898e840f)))) (q (q (q (w 0x8462f48bee841b 0x251a10ec02f0e11 0x2ddc3b54223805e 0x8fe4bb82b0847b) (w 0x3444c7820d16fd 0x7644728690841b 0x90e017841483b3 0x11e2131c02f0991)) (q (w 0xbc23b426d805e 0xa5e0178474850f 0x107214ec02f0835 0xbc20b429f805e) (w 0xad6017847a854b 0x1a1a169c02f0741 0xbc4a242eb805e 0xcb601789428607))) (q (q (w 0x260a197c02f1301 0xbc3814335805e 0xce601785e2866f 0x206a19dc02f12dd) (w 0xbc3854341805e 0xd8601786f286bb 0x275a1b2c02f12fd 0xbc4604367805e)) (q (w 0xdb60178a0086d7 0x28e21b7c02f0ffd 0xbc4ba4381805e 0x4be017812e870b) (w 0x24121c3c02f0a61 0xbc3ec438f805e 0xe860178850873b 0x273a1bfc02f06fd))))) (q (q (q (q (w 0xbc41e43a7805e 0x3b601780ec8767 0x18521ddc02f1165 0xbc58a43c1805e) (w 0xf3e0178a728793 0x4a1ecc02f0a5d 0xe344ea4013805e 0x832017c56d1326)) (q (w 0x14842dd43db9242 0xf7e2908aa707bb 0x5f42328aa1099d 0xf8e345829c87c3) (w 0x1da41f6c1990eb9 0xa9434686430442 0x4cc3ae43f18bbe 0x10062298b8c8267))) (q (q (w 0x281c11fc23f0b1d 0x16fc2db85211836 0x1d7c1d8874c8817 0x15b45dd85470eb6) (w 0x17042de85bf005e 0x954183843c805f 0x13442908179005e 0x181c05185b714c2)) (q (w 0xa9434486c70d1a 0x102c2c78ac50266 0x10c423285bd09be 0x114c23085bf0ec6) (w 0x28e2de86e2805f 0x9445a2844510c9 0x181c051875b0763 0x5e409982a50d1a)))) (q (q (q (w 0xbc2db852109a2 0x119422984310ec6 0xbe2de84df0816 0x28e02b83ad1611) (w 0x66436982ef10cd 0x1da43ae87650e86 0x4cc1d8875b0ebe 0x16dc29084d102f2)) (q (w 0xbc1e2858f04be 0x119422984df0816 0x3e42e085bd0b7e 0x1036535856e805f) (w 0x167c2068293123d 0x28a2017c02f0b66 0xbc266429384aa 0x1457c402f8ede))) (q (q (w 0x62a206cb911326 0x103e3b78a1b07ba 0x1b3c18881790969 0x16e42ce840f04aa) (w 0x1dbc2df876f005e 0x4cc58483f0881f 0x2124148858f078a 0x8dc3b1830d0862)) (q (w 0x944255875b0622 0x16cc205831104b6 0x25745268a5109be 0x1dbc2de85c11386) (w 0x1194265846108a6 0x2662017c02f081e 0x13321f8c48b1772 0x5c0d9440b9242))))))) (q (q (q (q (q (q (w 0x1da419082ea881f 0x4cc58487611102 0x10c422987630ebe 0x1046519840a85d7) (w 0xf842e185c705d6 0xbc2b8825b046e 0xbac200841085d7 0x1ae45d4875c85d7)) (q (w 0x1da4190829d0d12 0x15bc28081330ec2 0x10c422984010ec6 0x22c1758b750816) (w 0x15c42e184e307c2 0x2e0a175c75b005e 0x210c48182cd0b96 0x135c0ee87ab0c76))) (q (q (w 0x2c243b4875f0ed6 0x97c185823704b6 0x171c025899907e2 0x15c42e184e310c2) (w 0x12e175875b005e 0x16e44cc82951031 0x96c09b43f19462 0x13e405981ad0756)) (q (w 0x100416f89570a2a 0xfc422e84530096 0x138c43085c705d6 0x12e01785710b86) (w 0x2dd44ab84010815 0x9445ba840a8167 0x298403d41378096 0xac42af80e9071a)))) (q (q (q (w 0x1b2426582910ada 0xc44613818b0ade 0x170c2e3830b1836 0x114c12883e110c2) (w 0xb7e1288bba80f7 0xb7c0d982930d91 0x171c09b845d00f6 0xbc2b888610b86)) (q (w 0x9444ab804b04a2 0x2f9c364404b8096 0x6cc00b82311652 0x7ca00bcb7112ae) (w 0x4641178b2917ce 0x2b3c5668b71002e 0x232c118401792ae 0x2fb4266407b845e))) (q (q (w 0x218455f818a826f 0xfc216fc5710527 0xa7c12181330862 0x21a40c982868487) (w 0x1d7c36982430d0a 0x8542b88861079a 0xb7c3b181c30eca 0x241428bb48487)) (q (w 0x5c47d820100e2 0x9440c58865141a 0x5f40bc82430eb6 0x15c4430804b02fe) (w 0x1da419285fa8487 0x10c41a18a310cde 0xac406582a5053e 0x14405c825f0eba))))) (q (q (q (q (w 0x52c16788ff009a 0x181c426814d0246 0xdb434c86930c42 0xf34369849505de) (w 0x1c543a1872d0ebe 0x181c348404d8eca 0x58c02640518d32 0xbc0bf817d02f2)) (q (w 0x2e63b1804d8096 0x83436d886514dd 0x133401d80070012 0x16e428a83f707ce) (w 0x114c519817f0b76 0x133436784b4800f 0x48e1fa89968077 0x2e422980070855))) (q (q (w 0x2e601785710096 0x2a41f4812307cd 0x2e401785710096 0x28cc518833c8247) (w 0x1343b18985084e 0x8362298762829b 0x536091804d029a 0x133412883290075)) (q (w 0x3241bc403b8096 0x2403783ab147e 0x218401d83f101ce 0x2e40bf817d130a) (w 0x12c0bc88eb0246 0x5342668a3109c2 0x1343b1802f0ae2 0x2d62026c04d041a)))) (q (q (q (w 0x2afc09b842b1202 0xec229817d000e 0x15c4026845302f2 0x78a003c04b005e) (w 0x21840038a3117ce 0x134017857108a6 0xbd44328900800f 0xabc05a80e90316)) (q (w 0x2afc43089f30562 0x70c44a80668077 0x19e3b188730ed2 0xeb42e285910ae2) (w 0x16ec2dc833f0a02 0x13401780071466 0x2e60bf800900de 0xeb41ca85c506f5))) (q (q (w 0x13043b540c98ace 0x151c3b187650ed2 0xeb42b481238ec2 0x247c57f80c91592) (w 0x12c05c84310996 0x154017830b000e 0x1bc0bc804d157e 0x138a02ac17f0012)) (q (w 0x145430885bb1592 0x1c01d80550173 0x15c4430817d009a 0x21ec0914055805e) (w 0x10c40178ac90ad2 0x21ec12140c995fe 0x31c06485b30536 0x5fc0bc845d15fe)))))) (q (q (q (q (q (w 0x218405c80550096 0x5f402680070076 0x19a02ac02f0ae2 0x16442b8887b0b8a) (w 0x16ec2dc833f0a02 0x5fc05c80551466 0x2184003817d0076 0x156026802f0ae2)) (q (w 0x1540028bf911ed 0x13455f804b02f2 0x19e44a84bc80ab 0x1d8c2b887650ed2) (w 0x3e42dc84310b8a 0x15412f818b052a 0x5f401d81330096 0x21840268abf000e))) (q (q (w 0x218456b802f0ae2 0x12e026802f0ae2 0xec0258251002d 0xbc2b8804d000e) (w 0x179c3b6400782fa 0x12e0a985b8802f 0x3e202ac5c50345 0x2407440b982a6)) (q (w 0x83c4ab40c7800a 0x16ec00940c9936e 0x4de05286f48247 0x24a0a6ca6309a1) (w 0xb2089c15f0226 0x7741b2402d86a6 0x57e11583ac82a7 0x88a0e1c1a909fd)))) (q (q (q (w 0x2b242da41e3879a 0x1ae4285420d8a2a 0x90e34b84be841f 0x1dd2142c2690551) (w 0xa6e440878b0742 0x175a16fc3cd050d 0x26bc19d4137826e 0x67c08c807085d7)) (q (w 0x249c1ae4329912e 0xd4e2468262867b 0x4de2a485e7026d 0xdee118840f045d) (w 0x9b2057c0af0505 0x6ac5f2426d891e 0x5360b9814c872b 0xcda0b9c0a51009))) (q (q (w 0x2943724337857e 0xcf61ad833c87c3 0xad21f4c5e50ee1 0x1dac3b783cd06b6) (w 0xe9215ac7610eca 0x49c13643f18716 0xf8e1f1834084db 0x26c414e43f58642)) (q (w 0x103e2c983848817 0xeac1d6834b1499 0x265c22983da8697 0x104e1c382d08823) (w 0x4a11dc4610475 0xd2c2694415821a 0x106624a8752882f 0x88220dc4b90ec9))))) (q (q (q (q (w 0x10760c681ed83da 0xc421b2c26906c9 0xd02210c30d1442 0x9340d044278bce) (w 0xe760ee839c849b 0x3a2049c17b0125 0x3a2215c4531482 0x7343e7442d932e)) (q (w 0x3b43b3442f8b76 0x262c108875b086f 0x291c51a89b501d2 0xbdc55f80b100e6) (w 0x10bc0c58a45141a 0x9c413c827b0b72 0x68c51a4073802a 0x43c07485c50846))) (q (q (w 0x283455f80b113c6 0x9e413d818b148a 0x1cc00a82ab04e2 0x1cc5b387ce80e7) (w 0xd44178407384f6 0x9ec1938527062e 0x92411740b184e2 0x8b20d1c2710586)) (q (w 0x2c2027c859009e 0xec3e78b6700aa 0x39406e82ab04f6 0x159201dc723003a) (w 0x1b4202ac76d02ae 0x9c414940dd814a 0x223415240e584f6 0x394589422d87ea)))) (q (q (q (w 0xa4e1fb83e68493 0x10b2161caa50855 0xb0c2dc8beb10f2 0x9c401d80050492) (w 0x16e2124c27b04f2 0x16e2149ca790526 0x2e143b342c38856 0x1b0c1b984e285e3)) (q (w 0x1b5c1c2431791ae 0x3b40008591036e 0x1d6c2dc85c50b8e 0x256443c810f0422) (w 0x734058831701d2 0xc9c21082d70616 0x924072800504f6 0xaac01d8073009e))) (q (q (w 0xcfa01dc27904e2 0x945eb404f8846 0x9ec0c583df0566 0xc42012c03b04e2) (w 0x8fc50d407384a6 0x8fa124c2750b3e 0x5fc16a42718b66 0x9ee069829c84f3)) (q (w 0xeb218bcad70615 0xeb219fc12315fe 0x1aea07fc10f01fe 0x3fc09180bb08ae) (w 0x4c00d81a90452 0x28340cf89f286e7 0x2f5a1efc2b30562 0xac45e688a90b06)))))))) (q (q (q (q (q (q (q (w 0x2f6a1f3c0130566 0x1daa1fbc18b033e 0x10ae05286f515fa 0x1db20fcc1f90ec5) (w 0x8bc5e285910856 0x137c12483f7040a 0xb945e985bd0b7e 0x1bc2215c0130616)) (q (w 0x10ac6138bc50532 0x10ae0098bd30616 0xdd219fc6bb067d 0x3fc09183730932) (w 0x1684186833f027a 0x2f1411486f10532 0x4c00d82ab0352 0x204005413d8496))) (q (q (w 0x7611a83ad003a 0x29c00e801507ad 0x216200ec13d055e 0x281c1578bc50b3e) (w 0x10ac1258247003a 0x4c00083e70ec2 0x13d407f8122803b 0x2c18d8369075e)) (q (w 0x5e410c40ff8036 0xeb427a812308d2 0x28b407f80e301b2 0x16f4009859d0afe) (w 0x13cc11f40d98b7e 0x16fc06c85b90b6e 0x366155875b0026 0x16dc071c4f50759)))) (q (q (q (w 0x1d8a09ec01301ff 0xeb4437831d07c6 0x48a10cc0cb0862 0x1dc10c812381c6) (w 0x3642d242198556 0xc44091845d027a 0x3b43b380130432 0x8e417f40d98eb6)) (q (w 0xc2c06c8999030a 0x1d6c07682190622 0x1aac09e40d98556 0xc340718aaa8247) (w 0x48c0768bc90026 0x1d6c06c81870362 0xe743de40d98036 0x1d6c3c487bf0ee6))) (q (q (w 0x1bc417f85bd02f2 0x25b44cc8311030a 0x6343ad80ed187e 0x31a071c2ab0036) (w 0x10c3b388791012 0x38a021c01b00de 0x10c61f8b630532 0x31e155875b01da)) (q (w 0x38e185808d0619 0x48e03c80ed179d 0xe9452684d10ecd 0x16e41a884f50246) (w 0x61c0d882991556 0x38c00d875b01da 0x4f600980d9018e 0x48c4b589f50621))))) (q (q (q (q (w 0x36406380e3027a 0x22da063c75b0026 0x3662ac82c30402 0x4c15780a7086e) (w 0x4a063c75b018e 0x1daa053c0a701b2 0x1bfc31d884314ae 0x5fc144875f01b3)) (q (w 0xc440e389f481c7 0x97c0c682e501c6 0x1d0c17780d881c7 0xc3411b81790ebe) (w 0xa4407140d98616 0xacc0c6875b01b2 0x36606382b104be 0x21427a81ad10f5))) (q (q (w 0x36415885bd17ae 0x38e00980c70566 0x38c0bf89b310f9 0x2f5c042851b09ea) (w 0xac415980d90b7a 0x3b43b38013018e 0x400e87610eb6 0x301c5b082ae803b)) (q (w 0x72063c2751436 0x17a43b3401d802e 0x21fc186804d01b3 0x306c0c5404d803a) (w 0x13600e804d01c7 0xfa2091c87f0619 0x29c3b3404d809a 0x13407682af0566)))) (q (q (q (w 0xa5407c8a1c809b 0x29e155827304ea 0x43c074842310f5 0xeac29e8a64827b) (w 0x26dc09e800900de 0x1dc49e801b1462 0x1be12d80a70562 0xa4414c80f91331)) (q (w 0xc42037c06f0616 0x38c037830d039e 0x29e1f4801280df 0x743ad804d00de) (w 0x4e4388012809b 0x96441b817916e2 0x1d8400e804d11ba 0x1be2f287a0809b))) (q (q (w 0xc3418881cf1379 0x3bc0c040e3906e 0x147c2dc810f009e 0xa6417d81a70562) (w 0x219443f8b451556 0x4c1288bd30622 0x13e1288865088a 0xfdc2de88610025)) (q (w 0x9440278187030a 0x22641a68bb2809f 0x15bc2aa8bb10a52 0x9c42e440ef8ada) (w 0x137c04480b30b72 0x62c5a2829901de 0x5e42b6821311ba 0xc445e9804f0ade)))))) (q (q (q (q (q (w 0x134128876110ca 0x2d9c058401d803a 0x1361858c3f113e 0x62c15781c9064d) (w 0x4c17b82d705ea 0x21bc074404f8b82 0x974480817b011a 0x13d4259800a811b)) (q (w 0xc9c02180a105c6 0x2340c482530406 0x108415782b1035a 0x10e1858b67009a) (w 0x21428080dd0ac9 0xc2c11b80430076 0x17140db85c1009e 0x1d6c07687bf0f2e))) (q (q (w 0x7400982110002 0x152424683848087 0x1d9c1b9879b0f2a 0x168411285c70142) (w 0x62c17a830b018e 0x67c5e281a90b22 0x28341ef8025055e 0x1084021876d0b8a)) (q (w 0x7400080130422 0x3a445180ba8027 0x171c05082410526 0xc2c06385a1044a) (w 0x69c0d4818b05ea 0xec157819f178a 0x105443c8a0d07be 0x25ea021c013003a)))) (q (q (q (w 0x5fc35585a5154a 0x25943b0404d8842 0x1345b185b709ea 0x1054021842102fe) (w 0xaca009c01d0026 0x4c01dc2af0076 0x742e0801d082a 0x10e2e0801c8027)) (q (w 0x145c120810f07f9 0x240451880f9153a 0x1714432807709c6 0x21840c582f50616) (w 0x9405a82b10086 0x74210803b157e 0x2dca009c0a70026 0x10e4131401d8a42))) (q (q (w 0x10e617887a804b 0x1360bd82570611 0x2052027c5e90791 0x17a41a94085860a) (w 0x10e0028042811b 0x4e2050c5e70781 0x17ac1dd40b18002 0x2d618281048167)) (q (w 0x1d6a05dc5e5081d 0x92c19440c784a2 0x238c00c886e81bb 0x3e617686dc81df) (w 0x1ca2082c5e50f71 0x23ec18741398bca 0x17943c9413d848e 0x49c2f28758830f))))) (q (q (q (q (w 0x179c3aa4189820a 0x1d8c1cd83e2833f 0xac40658013002e 0x16e422984310522) (w 0xc44105818b0532 0x1d6c0f680a7061a 0x48c0c68299178a 0x8dc186820b0316)) (q (w 0x6b600b80a70622 0x6b405384211109 0x62c0918299178a 0x29c18683110416) (w 0x1f1c01183f48247 0xed20d6c78f0f52 0x1c6c009843107ea 0x16144d181ad12d6))) (q (q (w 0x2d9c15781cd0b6e 0xc440e382b30196 0x48c0cd843108a6 0x4c00b80a70842) (w 0x268c0d68b070046 0xacc2db80cb0b0a 0x7342188453055e 0x25ac0cd81c716ce)) (q (w 0x4c21083110246 0x1d8a011c017014e 0x8a091c76907ea 0x8e3b680131796) (w 0x8e01180e10025 0xec0118ac110c9 0x17a407640e1814e 0x3843ad80ed8ece)))) (q (q (q (w 0x300c21d8a0281c3 0xac403b893d1462 0x62c0538013072e 0x6b6011825504b2) (w 0x8c07684bb0eb5 0x3b40fc875a8363 0x22b42ed41b78562 0x170c36b85e9045a)) (q (w 0x11a418c855f0b7a 0x15b42a381b70812 0x10c4087818100c6 0xac428f85b90196) (w 0xbfc5a28aab0532 0x21941728bd30026 0x3b43ad82510622 0x43b380a701c2))) (q (q (w 0x62a031c1b10046 0x18c50482fb01ba 0x219400983970402 0x6c401180ed0eb6) (w 0xf601e809080c7 0x98c34f813f0ebd 0xf40f985c30dae 0x10c4087802d0302)) (q (w 0xbec14c82b10b72 0x69c0c585e9168a 0x18c1198231112e 0xc440b188650362) (w 0x384076875b04a2 0xb63b380a70046 0x3a201ec3b10045 0x2401e82b10822))))))) (q (q (q (q (q (q (w 0x2dd45e980dd00e2 0x4c1cb825104f2 0x80401688790046 0x5fc1ea403d814e) (w 0x8c07180a680c7 0x24f406681ac80e3 0x94401680a700ee 0x114c09140778046)) (q (w 0xaac05c804b0862 0x29c00380130196 0x412c82550316 0x1dc011802d00e2) (w 0x1dc20e82b280ef 0x8dc128875b1612 0x1c0318013072e 0xb40388001014e))) (q (q (w 0xf456140138046 0x4c18582050046 0x29c072802280ef 0xc2c148817913a2) (w 0x8c01680710026 0x4c2b7802280e3 0x2456681f28123 0xf414c82310586)) (q (w 0x148452a83170316 0xc2c01680230122 0xac4157801b0026 0x266200dc0a700e2) (w 0x255c00d818500ee 0x29c011801300e2 0xd2200dc75d0027 0x2adc3b34023838e)))) (q (q (q (w 0x6ba016c72d0eca 0x7340d040238046 0x2a243b8403d9596 0x1b4c1d340718ed2) (w 0x2461f0807080ef 0x143a053c0db0179 0x2f60c880b995b2 0x33206dca1f1231)) (q (w 0xfec54c40cd8a2a 0x1d9c17c816681bb 0x4cc21f83f481c3 0x9e407040e38ec6) (w 0x3840b1891681c3 0x1cb400080e281c3 0x3964dd8b3c81c7 0xe94074c20f06b9))) (q (q (w 0x1334269838b000e 0x1a2c003834081db 0x1d8c2068a8309a2 0x10c423284530266) (w 0x1d7c2e3876501da 0x1da4000826909ae 0x163a076c75d0ed6 0xa9453283c50b66)) (q (w 0x114c09987631326 0x16f426f843108ca 0x1b4c1778412821f 0x133455d84890e86) (w 0x6060b487428247 0x48c087825f0d22 0x1bd442188690d16 0xd043b5875f0eca))))) (q (q (q (q (w 0x17042df80a50676 0x43b7802f0b7a 0x26a40338764821f 0x114c20081330ec6) (w 0x15c43b4843108ca 0x15c1d080c680cf 0x1b3c00383ab046e 0x1da426684d30716)) (q (w 0x3b41c689ac8247 0x114c03389a91326 0x43c18a875d0246 0x29c40874067862a) (w 0x3a442740ed8ede 0x3a63b48001112a 0x1d7c36982ef0765 0x1d9407485c5021f))) (q (q (w 0x2aec49085010e86 0x3b42b88a330b76 0x247c26684d3000e 0xfa2033c75d00ce) (w 0x3742dd40e9805e 0x9d45ae40ed8a2a 0xe1a091cbd3127e 0xcec03b86f510d2)) (q (w 0x1d7c17786d3014a 0x122400080e90b82 0x12ac3a189210eca 0x512074c3ef0ae2) (w 0x179c05286f51572 0x16f4074876d02ae 0x12ac3a184890002 0x242c1728670828b)))) (q (q (q (w 0x164446186d10dea 0x1dac0ab80a1014a 0x5143b784890002 0x23fa0d0c76d0bce) (w 0xbbc369836d0c0a 0x6b613481d8834f 0xcec4348367016d 0x1d9405286f50ede)) (q (w 0x419c86071242 0x51405bc76d0bce 0x6860d084ab0e86 0x1cb40d7c17d13cd) (w 0x6c63b8875d057e 0x5ca0dbc3cd06c1 0x6c42e2895d0a02 0xfa446181ad0ebe))) (q (q (w 0x1dbc0d080ed0ee2 0x4009875d028a 0x12ac3a189210eca 0x434d80ba81db) (w 0x1dbc3b880ed0912 0x2ec048876c8177 0x3b4000872d057e 0x1dbc46183e90ee2)) (q (w 0xb944c540918eba 0x2443b78001025e 0x24600987710912 0x1d8c3868a510ec1) (w 0x42188453149a 0x3b43b489210eca 0x2d0205dc0910ede 0x179c05286f51216)))))) (q (q (q (q (q (w 0x1d0a0b9c0010eda 0xa3205bc4ab016e 0x26543b181e315b6 0x28429a859103a6) (w 0x2dc3b58157112a 0xd9c3af817305ca 0x1bd43038903118a 0x29419c833b0d2e)) (q (w 0x43b685e7084e 0x1d0c49087650912 0x3b43b4876f0956 0x292c05840b78122) (w 0x4cc1e6829f052e 0xf6a0b9c7650ec6 0x1d7c0d7817300ce 0x181c434868b06ce))) (q (q (w 0xce419d83410dea 0x1d942448001014a 0x1dbc25587431242 0x2ec009809101da) (w 0x1d9408785c5016e 0x1dbc25587431242 0x1d7a033c0130eba 0x1d8c1e681a713ce)) (q (w 0x12240338007125a 0x12ac3a189210eca 0x4c3ae80910ede 0x2460748067816e) (w 0xa7a05bc14500cd 0x2ee1e6836d10d6 0x20ba074c1dd074d 0x3c27540ed82fa)))) (q (q (q (w 0xc940ce84f0801f 0x51606a8266821f 0xe120b9c3591379 0x135c3c5419d8bd2) (w 0x2d243be41a18f1a 0x6be0ee8084834f 0xeaa0d8c4611465 0x24cc29441c78cda)) (q (w 0x1c646180708393 0x274a00ac015116d 0x1a2c15241cf8b82 0x14035809883b3) (w 0x640d5867e8133 0x238c31488a483db 0x3c414f41f991ae 0x1a4c310884d0296))) (q (q (w 0xf3443682870d32 0x1dbc46183d881e3 0x52e2e0876b10e6 0x57e46b833302bd) (w 0x1d6a072c17701c9 0x72c1884177845e 0x13e21c804e8403 0x80e417892109a1)) (q (w 0x2bda089c16f0225 0xa9a0b7c515004e 0x10fc13d4205857e 0x5ae0c2816a8417) (w 0xc320c2c17d051d 0x15e2107c18b1556 0xbbc09742138b9e 0xecc23882ea8433))))) (q (q (q (q (w 0x4be2c98269025e 0x181c33c8b030599 0x1dfa114c2690caa 0x1ee2116c73d01a6) (w 0xa7c1e68735087e 0x1c419422f853a 0x1d8a11ac5e90f7a 0xbbc496886701a6)) (q (w 0x6645d28753024e 0x1ecc045873b0f8a 0x9a45db84e3046a 0x85401780070ae2) (w 0x17a43de80130efa 0x17a43c442358f9a 0x257211cc76b03ba 0xb2400b423f86a2))) (q (q (w 0x1dfa120cb4d0622 0x2a0a129c0130bce 0x976329868b1362 0x43c19280110d79) (w 0x77c38b805b0042 0xadc15d826b00c6 0x34c12e82a70552 0x460cc81dd0bbe)) (q (w 0x1e1c00888330e5d 0x1e2c0c3802f176e 0x24b43b1401183ba 0x138c04581a10022) (w 0x179c3c7802f0ae2 0x4c120862d030e 0x463b581dd042a 0x4411c89e70421)))) (q (q (q (w 0x8600383e88023 0x4606c8011002e 0x16e04287db1811 0xc32031c5e50f01) (w 0x43e00b80d90042 0xa020d0c007002d 0x4c017857105ae 0x43e00b810f0522)) (q (w 0xfa2031c01300c5 0x138a087c0d9021e 0x4c28a808b180e 0x8e62f287ca8423) (w 0xfa406c800716f1 0x138c04587688483 0x4c06c802f0ae2 0x4c1f6825d842a))) (q (q (w 0xc741d2877684cf 0x13c43bc835706b6 0x1dec0d38bb70a72 0x69e01780130efa) (w 0x62c11a8b4d0f19 0x16c280820e846b 0x69c11a825d005e 0x18ec31e89030d6e)) (q (w 0x138c04582670436 0x4c2ef802f0ae2 0x95412c8561042a 0x90406c82370042) (w 0x14458402f8022 0xb4c171831d14ce 0x4c25f835b023e 0x69e2f287d080b7))))))))) (q (q (q (q (q (q (q (q (w 0x1904434867d00b5 0x1bc02e821f0c76 0x1344571848903f2 0x4e400985df0a2e) (w 0x96c11b8021034e 0x138c06c898b0022 0x2b5c2e381050b82 0x43c10a824104b2)) (q (w 0xb1c037405b805e 0x240c35b83c709e2 0x21426b863b0c7a 0x41402d82390332) (w 0x442e085c70ede 0x69c0318241046e 0x2574268405b805e 0x36401082590392))) (q (q (w 0x12fa042c02f0482 0x248425581050312 0x18ec43484d10912 0x842ef805d043e) (w 0x96c09c8011046e 0x16c0c381a70482 0x3640428517005e 0x15c4f286588023)) (q (w 0x2484255834b0312 0x4403784d309a2 0x16c0c380850a2e 0x8dc010802f034e) (w 0xb2a008c0d90482 0x1ed2010c7650da6 0x179c116402f8bce 0x4400b405b8026)))) (q (q (q (w 0x1be2f3878e8023 0xaa4329868b0815 0x34c2ef81990642 0x14414340858ec6) (w 0x12ac24487510706 0x1ec444681b109a2 0x2e941b6874880a3 0xf3426886970912)) (q (w 0x21415487950ca6 0x34c13480510332 0x16f43b785c30bbe 0x3c2028c7630022) (w 0x2ec177886d01ea 0x12245d28745024e 0x1de43bd84d10642 0x1dbc2e180510eee))) (q (q (w 0x4c3b180110b7a 0x14600885c50ebe 0x247a042c0cd0021 0x4402884d31352) (w 0x67a028c92d010a 0x2e9417282cf024e 0x2a0c346830d0c0e 0x134c218825304d2)) (q (w 0x24b43b1805b005e 0x16f43b7805100de 0x1cb400885c50b86 0x2de2017c3e90342) (w 0x20ac01740518ace 0x1be56b898a80b7 0xa1c1e681e10ec5 0x1dbc47f865d0d2e))))) (q (q (q (q (w 0x2b6417281890b7a 0x1bc0c380631316 0x5f4101810512a6 0x16c2448011021a) (w 0x4344a9818b005e 0x288a02dc10d0c6e 0x4c02884290a76 0x155422f817d042a)) (q (w 0x44017810d00b6 0x16e12c847280a3 0x20bc2948a270309 0x16c028801102fa) (w 0xbc43c802f021a 0x362008c31f01b2 0xfa400b8011000e 0x1ab42e68380800f))) (q (q (w 0x41ae86c70a66 0xc42008c00706b6 0x3ec0c5401782c6 0x3840c8402f8192) (w 0xf342c9838080a3 0x153c1c2405b800e 0x1dc2031c0070926 0x9d43b7406f973a)) (q (w 0x2ee2cf876e810b 0x138a064c58f0edd 0x15c414140cd8ae2 0x386003826281b3) (w 0x16aa078c0070b61 0x1c2d640f5800e 0x4162b883e481f7 0x1762086c0070bad)))) (q (q (q (w 0x15c42e4410f800e 0x61e00383028273 0xcd20c4c007065d 0x1c052419f800e) (w 0x6860038338814b 0xcea0d3c0070439 0x1c1a041b1800e 0x80e003835c83f3)) (q (w 0xdaa10ec00706cd 0x1c09f421f800e 0x8b6003836e827f 0x101211ac0071245) (w 0x1c1c342398ae2 0x94e003838e8483 0x7fa12ec0070741 0x1c1bf41ff800e))) (q (q (w 0x99e00383a684c7 0x53a138c0070765 0x1c1e7414f8ae2 0x9d60038ab884e7) (w 0x2fd20e2c5710389 0x3443b742798ae2 0x2d600380b481a3 0x88a13dc5711421)) (q (w 0x1c0584223800e 0x78e00381e28163 0x27a140c0070535 0x1c1b2409f8ae2) (w 0xa1e603876e8507 0xad2146c0070679 0x1c338428f8ae2 0x9600380248523)))))) (q (q (q (q (q (w 0x152149cc030edd 0x15c453c4055800e 0xa7e00382ea8537 0x1dba07cc00701f1) (w 0x1c07142498492 0x54e003815281c7 0x6da152c007066d 0x15c403341b7800e)) (q (w 0x1de003807680cf 0x1c2074c00701d1 0x1c0a54071800e 0x2be2b880ae8297) (w 0x4ba091c1230edd 0xbc3b74007800e 0x125412181f8805f 0x904168412f8002))) (q (q (w 0x49e093849505de 0x2692120c28d0eed 0x1e6c121c20309ae 0x14d2155c0010f32) (w 0x80c363828d0c32 0xabe0e985470002 0x4c1288ab50231 0x7bc2ae82b1800a)) (q (w 0x14fc15785c703e6 0x74c29f82ab0412 0xc6408242ab8a8e 0x14fc4a7855f090e) (w 0x11602280090412 0xaae155853f0ed5 0x271c2b3804b13dd 0x9e411982b30846)))) (q (q (q (w 0x3340d4882d0386 0x14fc10481ef0082 0x12e05f81608083 0xb32013c02709f1) (w 0x43205fc2690dda 0x2fc5d5810d8dda 0x68405286070dea 0x164c37a810c817f)) (q (w 0x405f8793014a 0x1574022804102de 0x1240e985470272 0x8240f782ab019a) (w 0x414640418a7e 0x2e1c2b384f8808b 0x1e0c14687868093 0x4362b3830a817f))) (q (q (w 0xaac066802309f2 0x15740f482d9000a 0x4c104853f0082 0x58614687b88083) (w 0x3340f8810d004d 0x7cc16c855d0556 0x106104853f0082 0x4361b68bfd052d)) (q (w 0x2d920e1c16504cd 0x48c4e38089010a 0x2740f781f303f6 0x216104853f0aba) (w 0x10d421880cb04dd 0x7c35780f1054e 0x12426d8501031a 0x135415884e5004e))))) (q (q (q (q (w 0x1b9432a86c70a6a 0x1de405281a10406 0x7cc0e985470f66 0x157c1be855d03de) (w 0x2b9c000853f0412 0x9e0208085013a 0x322024c2410ef9 0xa9c12f80cb165a)) (q (w 0x164421880490546 0x68407d80f10caa 0x13cc0048ae70002 0x159c08c818d003e) (w 0x7bc0e985470a02 0xc6404e81f30aba 0x21429f82090abe 0x234437280270082))) (q (q (w 0x14fc2ae809d03de 0x405280410412 0x15740f781f30562 0x10404e82090a7e) (w 0x2fc1468038803f 0x1e3420c810c804f 0xbec06483c5004e 0x271c2798b450532)) (q (w 0x4642b7816b15aa 0x15740f781d30a8e 0x82429f81f3000a 0x1a5c0d0860705ca) (w 0x274573800103f2 0x7bc43282510082 0x27429f82090aba 0x70a013c041010a)))) (q (q (q (w 0xd64432849705ca 0xafc39a82b104a2 0x21401387870ef2 0x7cc57381d3003e) (w 0x1042ae809d03de 0x1f4200fc53f0412 0x151c00f87a102c2 0x2b9c000853f03a6)) (q (w 0x137c124401f8082 0xa4c4e340278526 0x157400f81ef003a 0x14fc020809d0412) (w 0x2e1c2b385b68073 0x7cc00280390366 0x744e380270176 0x157400f809d03de))) (q (q (w 0x14fc0208ae70412 0x1da444984ea803b 0xc7400082030d72 0xeac113856f0a02) (w 0x2040f9809d03e2 0x8242af838d074a 0x74200fc53f003a 0x1a8407a804f0862)) (q (w 0x1d8c24a814b0dce 0x1d9404e88c30e86 0x1dc44e3804b002e 0x7c0af816f0692) (w 0xb642b780cd0a02 0x2c17085c7013a 0x261c0f981f1044e 0xe341c980810756))))))) (q (q (q (q (q (q (w 0x82429f894f0abe 0x14fc104855d003a 0x1dac4498b82803b 0x5ec16a401f8ed2) (w 0xe62818a84804f 0x7e2020c1cd02d5 0x12e34580498002 0x1e343c58c090ee9)) (q (w 0x21613481528103 0x2264ab82510115 0x69a05dc49b0431 0x285a05fca83109a) (w 0xa7a078c179040e 0x1f43d5410d879a 0x48e0b387668233 0xb7a087c6f5021d))) (q (q (w 0x174414f414b892a 0x9a41e6827103c6 0x242c42981b082bf 0x59e2a4824282c3) (w 0xa243b4825d0035 0x2a400a80ea82d7 0x173c16640158026 0x6ce5c280a082df)) (q (w 0xeb20e1c3310029 0x2a42038015084a 0x19ac1bc40158386 0x26d45e388fc8153) (w 0x14009806b15ca 0x66414241c3802a 0x20e43b4875d0ebe 0x22443c941cd834e)))) (q (q (q (w 0x140413485bb0f1e 0x1d740cc84ef0552 0x69c35b88390ed2 0x137c06441d18026) (w 0x4c08181d1069e 0x47406285a705f2 0xc440cd82590396 0x2b644ac82fd0316)) (q (w 0x5c40658519063a 0x39c00081c30eb6 0x140758015136a 0x208c22740158026) (w 0x39c07580150846 0x23a00ac013000a 0x5c438c803f00a6 0x1c62047c44f08aa))) (q (q (w 0x95c04940c988aa 0xbf40c580c90127 0x14c047815d05f6 0x3ac0858111089e) (w 0x4c00280e702e2 0x5c41004053802a 0x3064009800501ce 0x474009800501ce)) (q (w 0x4c00280e702e2 0x133c38c408f80a6 0x144ac80e68193 0x5c406440eb8026) (w 0x14073801500a6 0x3ac009808f02b6 0x3ac56981590126 0x14073808f0212))))) (q (q (q (q (w 0x5c441b40158026 0x39c00a80539832 0x3f200ac013000a 0x25240c5408f84aa) (w 0x24641ee8ad10592 0x62a049c555062a 0x24c047855512a6 0xb9c305408f95a2)) (q (w 0x49409082530bde 0x63c0cb808504d2 0x32606982048127 0x3ae118813d03e5) (w 0x13a428084fd0ed1 0x82c139818d063a 0x195439682bf0192 0x40fc868b0342))) (q (q (w 0x3f61288b788193 0x16a43b18b950191 0x9c31587fa8193 0x217c33340278ece) (w 0xbc43158157033a 0x42e285c70eca 0x1d7c01380510ece 0x2db41088172804f)) (q (w 0x15b400e837a80a3 0x4262298a588207 0x2fe14f885f017d 0x3d2085c2bf0ee1) (w 0x44628484eb0686 0x252a08ec0010341 0x116c0a741218002 0x4052412594b2)))) (q (q (q (w 0x4f60008188814b 0xb320adc0010361 0x40c3415d85ca 0x61e00081e282e7) (w 0x62647183c513ed 0x86a0cec0010441 0x415141a18002 0x70e00082a88363)) (q (w 0x67a0e5c0010659 0x40d3419f8002 0x7460008202834f 0x98a0f1c0010459) (w 0x405941ef8002 0x28600080a08167 0x88a0f8c00104e5 0x409b41f38002))) (q (q (w 0x7e60008426826f 0x5120fdc0010549 0x401641458002 0x1e0008006805b) (w 0x16a031c00100c5 0x40e6405b8002 0x2ee00080ba839b 0x6ca0b3c00102cd)) (q (w 0x410c41b38002 0x58600081608403 0x1932101c0010485 0x40af42058002) (w 0x2fe00080be82bf 0x52000c0010219 0x8c0da40158012 0x296414d89608047)))))) (q (q (q (q (q (w 0x6d61958042821b 0x61201fc03f0be1 0x24820c2c82b0946 0x4120dac27d036a) (w 0x10c266841f07e6 0xdc4004848715ce 0x25740b5400984fa 0x1d6c2e18a8d069a)) (q (w 0x2484032805704fa 0x262f88009036a 0x69c35b801f0101 0xa22021c15b1206) (w 0x1404021408180ca 0x2042b6856f0a8e 0x4743218281046e 0x170c2e380cd11c6))) (q (q (w 0x9f43ad8013000a 0x10e57385f100ae 0xa0411b851d0101 0xdc4002811d0c86) (w 0x17c402b827d0eb6 0x4c02185c70b86 0x19603280c08103 0x230c3b8843901e9)) (q (w 0x140405286e50ece 0x194011808b09f2 0x170c57380cd0102 0x242f8827d000a) (w 0xfc00980430ec6 0x1d7c0428ae6800b 0x1242ba81d88013 0xafc06981fb027a)))) (q (q (q (w 0xfe27385788047 0x70a021c2bf0395 0x196134867901e6 0x722040c2d50eb5) (w 0x37452682591012 0x13445bc845108a6 0xafc05940d389a6 0x3760d687428167)) (q (w 0x3960728c490ecd 0x2da422880b71281 0x396072812301e7 0x6440678163040d) (w 0x3940c884d101ca 0x58c0f080cf82c6 0x37c00a800a81cb 0x100c0ac8112802b))) (q (q (w 0x5408a81550236 0x95c0268029014e 0x33a00ac163019e 0x5600a8ad31816) (w 0x540b18ad11551 0x72c13f8510802b 0x1360b180728053 0x1340b1896b0315)) (q (w 0x29e0c681c2809b 0xffa06fcc15019d 0xbbc3b881610176 0x4fc08741058936) (w 0x126c08288550b22 0x3943b380cf05de 0x37c3b687430ebe 0x58c0268b4d002a))))) (q (q (q (q (w 0x33c07280b9002b 0x1341648016809b 0x39400a80c0802f 0x22840f84015802e) (w 0x136038876c802f 0x9c2038c43114b1 0x1a43ad40b982ca 0x15c12e875a819f)) (q (w 0x396315875a81bf 0x5a00ec01d0ad9 0x52447f4017857e 0x184c4218101028e) (w 0x40628886530c9e 0x1d6a082c1e50eb5 0xe7c4aa410f83da 0x45640e875a8227))) (q (q (w 0x1abc31c8c0503dd 0x56c4628c0109b2 0x1dac1e680108247 0x463b188930eca) (w 0x213a038c0710ec5 0xd1c0ff413d87e2 0x1b840e340e181c2 0xbe1ee802e828f)) (q (w 0xbca0a4c4631241 0x334044415582f2 0x2f40c540898026 0xc44125824f048e) (w 0x57418440bd82c6 0x24820acc237042e 0x5765b4894108c2 0x5ae13282e904a5)))) (q (q (q (w 0xab411b80df082d 0x37e0bc8b7909a2 0x2b8a0dac26915cd 0x134c5db84d1047e) (w 0x5520e3c18501a6 0x5560b4814d01e2 0x4f420b83a314a1 0x4f606984d309a2)) (q (w 0x3402f85f30c1d 0x7266108164801b 0x30020ecc75f0b86 0x6220f2c0d71312) (w 0x7943b18961038a 0x62613484e50196 0x1a6034824f01d5 0x3601880970019))) (q (q (w 0x182075c92b035d 0x19142fc8245006a 0x7f4180860d0306 0x6e40cb82a114ae) (w 0x25c0068821040a 0x4743038643072e 0x77403c815b1206 0x181c0ac400d8eb6)) (q (w 0x8140da8035823a 0x1d6c08e86431042 0x1834307805e80c3 0x70c176818f032e) (w 0x774180865514ae 0x18401881b50c0e 0x1e43af875b023a 0x14034800d072e)))))))) (q (q (q (q (q (q (w 0x7640e4876b0ebe 0x76c05a400d8ebe 0xfac1d58a5300ae 0x2340f9834706ae) (w 0xe5c3b482f10fd6 0x14b402486a70d2e 0x1d943b381ef0ebe 0xb543ad800d0b86)) (q (w 0x354086876280bf 0x1860658189012a 0x17e41b183d30241 0x6ec14581830c66) (w 0x1840e18511032e 0x9a414181d503b6 0x1d6c02f83ff04e2 0x19541cb801305aa))) (q (q (w 0x14b40d386df023a 0x1d943b381ef0ebe 0x55a02fc00d0b86 0x22028c54700a2) (w 0x1a43ad876b001a 0x682002c05f000a 0x260ee82a113da 0x15c2fe818f0409)) (q (w 0xd1c1f583ab0cde 0x23417681f306ae 0x3a413082f10fd6 0x1d9c3b281ef02a6) (w 0x12435386970ebe 0x2043b5811d0c86 0x1602f800d000a 0x9445dd822b06f5)))) (q (q (q (w 0x10c43fd819b1456 0x69c35b801302e6 0x121a006c7690eb6 0x3424485cd119a) (w 0x15e42be88c3078a 0x69c36f876909ae 0x1cb2006c15b1206 0x2ec2f687431602)) (q (w 0x1fea02bc7711186 0x1d6c00680570112 0x1dac3b380a50dca 0x84a006c75f04d2) (w 0x7e3b4801f09ae 0x16441080350409 0x60c04d861b025a 0x190c3b882bd11aa))) (q (q (w 0x8540d386df0caa 0x295c17682ef02d6 0x1d7c08e860704d2 0xd404480c0806b) (w 0x9a40068a57003e 0x69c36f811d0c0e 0x1d7c237815b1206 0x3608f876b0e2a)) (q (w 0xd60d7807f0169 0x1a9c0b9802500e1 0x3457340258092 0x1fea006c0050b86) (w 0x1d6c172830f04a2 0x34573808504e2 0x1d7c3b385c30ed6 0xab43b6400d800a))))) (q (q (q (q (w 0x16638a875b0786 0x30c18d82c906a9 0x1cb408d8117018a 0x664065867901ee) (w 0x1d7c0098769039a 0x35c091405f8862 0x1d8c1e680bf0866 0x13940128a590ee2)) (q (w 0xefc3a1808f00be 0x23410e876d0862 0x9a402c82f10786 0x195402486a70d2e) (w 0x29437a811d0c0e 0x343b287670ebe 0xd3c29680050e2a 0x16602c876680bf))) (q (q (w 0x1dc201ac1dd0069 0xd43b48025005e 0xbc404687fb0862 0x17c3b5813900b2) (w 0x1d7c3b387650e2a 0x47432180490d4e 0x4c3ae800d000a 0x1cb2006cb13000b)) (q (w 0x2ec2f6874300a6 0x4fc37287711186 0x8746108742805f 0x1a5c30386f50e2a) (w 0x12408e80a5076e 0x1d9c3af87650ec2 0xa2029c0050b86 0x1d8c26c86b10572)))) (q (q (q (w 0x42bc82ed078a 0x13942c9800711aa 0x1b7c08e865504d2 0x15ac1074001834e) (w 0x14aa003c8370a2a 0x1d9a020c4f90082 0x295a017c75f005e 0x9a4156875b003e)) (q (w 0x181c36f89030ebe 0x1dac08e81a702b6 0x164003802e80b3 0x94a003c00d00a6) (w 0x69c36f8269003e 0xd3a006c15b1206 0x308438a401f800e 0x2b9c5c28021076e))) (q (q (w 0x1d7c3b080490d2e 0x1c002801f0ece 0xf2c52940058036 0xa0c0f783bd006e) (w 0x1d0c369826d103e 0x141af80490d2e 0x1d9c3af852d072e 0x1d9a003c7650eda)) (q (w 0x170c003401b86be 0x7e24d8274800f 0x55c00f801b0e85 0x1d7c3b380a50dea) (w 0x7a003c007000a 0x1c589401b8a92 0x6c1fc4007869e 0x1db405286f50182)))))) (q (q (q (q (q (w 0x1c3b580050ebe 0x203400f40078ece 0x6e12d81750e86 0x1cb43b8806f0085) (w 0x2e144f580e0805f 0x158421884410b86 0x1bd402486a70a5a 0x1cb401785d3014a)) (q (w 0x170c05c4037800e 0xdc0b8874305de 0xde1a780050ebe 0xdec0e9816f0405) (w 0x15e4128805716e2 0x3444982690eb6 0x47430387690026 0x69c36f80a50dca))) (q (q (w 0x1d0c0938bd4801b 0x1dac00281710087 0x181c02486970ebe 0xdc05286f5023a) (w 0x1d6c063810280a7 0xb0401a843107ba 0x1c545738765005a 0x14c08e86430026)) (q (w 0x1c3b5875f001a 0x1bd400d80370ed2 0x1c002875f014a 0x4c46e837a801b) (w 0x74c0ee875b04a2 0x1cb403780168037 0x5e5b7825b02f6 0x1d0c0b8802f15cd)))) (q (q (q (w 0x1dc401282f10936 0x255a012c00d000a 0x22428a82870592 0xdc0068025005b) (w 0x5c3b84025800e 0x140128761005a 0x160038037001a 0x164c33c803f01f5)) (q (w 0x143b3400784d2 0x3621f8022800b 0xafc3b181e10e59 0x230c026817910ba) (w 0x1b943b8875f01ba 0xd3c0d386df014a 0x1400bc5c30eca 0x224c461844c8047))) (q (q (w 0x1b7c012c75f0ed2 0x20aa017cae7034e 0x10c405940358292 0x5e40a684d30e5a) (w 0x1dac3b281270e86 0x1d7c3b687690ee2 0x47430380490d2e 0xbe01780a50dea)) (q (w 0x2dc079846301c5 0xee426884d30e2a 0x1da43b887611796 0x1d6a01bc0130eda) (w 0x8c017403f849e 0x2e41a74023800a 0x1d0c17785c3009b 0x1d9410e818080a7))))) (q (q (q (w 0x1a5c3af834f0b86 0x1bd408e860703f2 0x13202bc76d014a 0x9d2026c74305de) (w 0x55c0b487430d3a 0x25540d2857c80b3 0x1b7c449826904e2 0x1dac0ad8903034e)) (q (w 0x9d43b2848915ce 0x5e43a1812705de 0x1da43b5815700b2 0x12434b875f0eda) (w 0x29437a811d0c0e 0x14011805780ae 0x26a406f84b48047 0x16606989b309a2))) (q (w 0x5e43a181ad069d 0x142e1876500b2 0x1dc43b4875f0046 0x97411b8b7880b3) (w 0x6fc07e875b1612 0x5f8ed2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69819930712782909922041911),(1,12550668433),(2,123157785010208),(3,7627102180298314910977776543006775),(4,6125753214118556424574990798938135),(6,544998782669348889),(7,7261360160768925175141195976376392),(8,8634058128870299459663),(9,183),(10,1761313),(11,74962256311734760786837559),(12,127008760782983),(13,72846266971810613948801067),(14,16174678187),(15,1711427238538731549),(16,104580717454789898616406075),(17,1080990366888812576),(18,111834788953382527723003959),(19,136904231477306),(20,767587811867917566494399463479),(21,747786513489713465411993206831),(22,136905372811495),(23,74962256307231161159467063),(26,123709756743833),(27,1117024664420098254),(28,108203325485551235583762470),(29,136901748514982),(30,1040455770481967273),(31,11879456814),(32,614090803668842176367738347686),(33,114860719424504831159394363),(34,486447589735653418),(35,1540129),(36,428),(37,343),(38,1058465769668960311),(39,12987052816778588848157),(40,1121524965579276397),(41,129203085729847),(42,1657456619972001840),(43,9187559539076863836215),(44,74962071821763378552430624),(45,544998783407841367),(47,8892366595151182954551),(49,63779258458189),(50,93695994037013331371630617),(51,123709890822259),(56,127007485272150),(57,11611144337),(58,12618009843415447429145),(59,702611573675876394),(61,8597218666330316988586),(65,981870491076845706),(66,4243233054552609906714),(68,1121528814071767155),(69,9187564043226314096814),(72,132506252452040),(73,34760565182894980355907613),(76,8486434621845811880075),(78,1532018),(79,1103481976277581939),(80,63779258589276),(81,108861315211279),(82,413),(83,1396207697397170198),(84,8634089656273493123210),(85,15100813336),(87,950359589014364275),(88,1053962173397303378),(90,463901001343385614),(91,15101305032),(94,15033819169),(95,75259875432023019672190998),(99,16174686254),(100,117657945710647),(102,15705333875),(103,113809185431598),(104,995415378846400626),(108,819754100241612915),(109,74962293209726507833589975),(110,5755929149780317921335),(113,7896026202250874249295),(114,16174768174),(117,91279802820949878684180527),(118,15101141145),(119,8523413693780991590574),(120,15101255837),(122,1693419988130267224),(124,1711431637256331309),(125,1693419988130267192),(127,9187577554023921016974),(128,19109538921396585914690949577579896854),(130,102815948431406),(131,16107307087),(132,1121523315909517519),(133,136343267500057),(134,69823509831548701609443443),(135,9150666051479267237934),(136,113652235457531251960594505),(137,109411956121223640170160143),(138,136905372786734),(140,91277847249875045982674961),(142,432),(146,72544072590571531473723507),(147,114860719424477891580616733),(151,481935193209544730),(153,117659959230487),(155,63779258589244),(158,72846414743959527830970528),(162,11437373171306787553299),(163,9150670556728431075470),(165,12765664862997775097882),(166,15100780697),(167,74962256293718162583183475),(168,1058472921126330575),(169,481917599077490714),(170,1053966022494249117),(171,16108044397),(173,416),(174,136904298946705),(175,4243161012352003268634),(176,62129588371516),(178,119857236893723),(179,517976086736068650),(180,16711950493),(181,517972784979550255),(185,53332488683552),(187,96768433111086),(192,16711950364),(194,15101288601),(195,517964540790104090),(200,123155504037921),(201,10469744731),(202,13208413748962376736809),(206,1360113478899384334),(207,544983387359035417),(209,72844680538322124993282214),(211,420),(216,1396146674501828646),(217,981848498025357409),(219,36574286205931623916429337),(222,13356523701925722153039),(223,132506251952273),(225,1396146124410372118),(227,8892384609550565236896),(229,66528171720760),(231,1859771),(232,424),(239,32340684347767820887670790),(241,517972787932479526),(242,503637012845616319352831089184251855388682),(243,1040450275608043655),(249,50583642456090),(251,1040455773166362759),(253,544999332492271641),(256,544998783004925981),(262,9187577559523358728417),(270,114860719424482289627127837),(271,486438792501616669),(276,1072109273214080734491128037431),(279,846825948315481241548315213846),(282,13872496542762007986201),(284,136904701190259),(285,136904701649097),(286,128657490829387),(294,1085494515534741673),(297,481918149437308975),(302,463901001410535438),(310,12765583798203610259485),(317,851280397144834163),(324,131951059410991),(327,104580717454789895864901658),(328,13577925168710481223788),(334,1540279456911376406),(350,11437526291494759424041),(352,53332421574688),(357,12766200854575686836250),(358,1414163272303001642),(361,1504245711217672206),(366,109412029908202684592807978),(376,15034171485),(393,8523413693231168536710),(399,16174546990),(423,1925234),(428,16175128745),(443,8855419019270699065434),(445,8486322025807343861928),(452,127005338452137),(456,127005875372078),(458,1040445325121503367),(460,16174776366),(468,113813011087375),(511,933994),(525,12618554794363924963398),(622,113811198722191),(647,123155772473377),(651,132506856513737),(661,9150666051479267508390),(759,213856219643910),(762,218254266155014),(771,3547451),(776,75264524642109965081100456),(787,218256548134952),(794,17531121683048928624328710),(801,3547439),(810,3547447),(820,2332704912893443004169322554933273),(828,11437499272096421175334),(830,3514703),(831,74962256293718159898493070),(837,3514711),(843,3514715),(860,3481959),(863,198465338834984),(867,3481963),(870,14020070494803673833564),(879,3449203),(908,131956429406352),(927,74962256293718160435380270),(981,11142315338119512449038),(1016,517290349550164463064450039035320150122540),(1021,16107307105),(1027,13893189703),(1030,16174678125),(1045,15101296793),(1058,102814874558598),(1062,3449175),(1070,111829918476942290041921591),(1076,3416411),(1079,127008023109774),(1093,13892698187),(1097,128650578813027),(1112,8523413684433464967302),(1121,16643956851),(1129,113810661818503),(1130,1666398390298755122),(1139,1711431637323751453),(1149,103915594293390),(1150,8486322025257252274310),(1153,3416427),(1155,16175136817),(1157,1711429987989159996),(1168,123709890977992),(1174,136904298913952),(1181,1040455771018895529),(1183,127005875388591),(1184,15101296785),(1190,1121520016703504534),(1194,1630365194696540234),(1204,1085494518957400233),(1205,11342708881),(1212,12550643865),(1221,15101034649),(1273,842273747646120104),(1278,1666456664482406450),(1279,132503768924305),(1282,16175136913),(1284,16174522513),(1286,12550791341),(1291,15101296797),(1297,8560329705972183711912),(1312,136905574064281),(1325,1666395090622799925),(1342,1040449725315375251),(1385,12684951709),(1387,12685107368),(1390,93469629595694),(1395,1794162),(1408,11745337497),(1412,113259361722383),(1417,16107962574),(1419,15100747869),(1420,16107815009),(1422,56826413423925238221193362),(1425,9664602191),(1439,1013429776415981724),(1443,56826413423925238221193367),(1446,12550840480),(1448,6899879516919020281999),(1464,136905372336297),(1473,13355929156955920621615),(1482,136349643120727),(1487,11745435808),(1490,136904298463389),(1499,136904298946720),(1503,12617900201),(1509,10805452879),(1511,10805313552),(1512,13825745009),(1522,932341341542989959),(1528,83568722632727),(1540,108203104088588605979025455),(1552,10738704529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1cb415f8007069d 0x1b9436f805f02fa 0x47405281a70caa 0x1d7c3b4877100b2) (w 0x4f2003c023000a 0x5e40214059838e 0x12434b875f00b2 0x1bd408e86070ed6)) (q (w 0x69c36f8025014a 0x38c0688a168087 0x1d940938743029a 0x94021876115ce) (w 0x1a5c30386f50dbe 0x12408e80a5034e 0x1d7c3b487710ed6 0x1400380258026))) (q (q (w 0x2cfc05b40078046 0x10e5d284d1176e 0x10c0bc80530ebd 0x9a400d82cc80a7) (w 0xbbc08e86070ed6 0x1d94573875f0e86 0x181c37a8743024e 0x47405281790d2e)) (q (w 0x1d7c3b580430092 0x8c003801b80a6 0x8043a14007800a 0xd3c2688489094a) (w 0x6dc3b140238ebe 0x3740a680f10e5a 0x1d7c46180230eca 0x19a2011c34f0ee2)))) (q (q (q (w 0x1d8c0998b950202 0x1cb415f875f0026 0x5445e840538ee2 0x170c3b2816500a6) (w 0x8c0be81790e86 0x1d7c0038005069e 0x72c57340238eda 0x10c401a872d057e)) (q (w 0xa24015403589a6 0xd43b8402b8eb6 0x53407880c8806b 0x1d94029c1270e86) (w 0x181c05286f5006a 0x1dac0248697023a 0x1c201ac75f0ee2 0x18615f81fb046a))) (q (q (w 0x1b9403088c315cd 0xd40be872d014a 0x63402040618ee2 0xac57380cd0cf2) (w 0x1954321875f00c2 0x1cb415f817f023a 0xae3b8803502fa 0x1d0c01581270ec9)) (q (w 0x181c37a803502f2 0x12408e80a50d2e 0x143af80230ed6 0x7ac3ad4023800e) (w 0x186036875a8083 0x1d6a034c1ab0eb5 0x6a43ad406d83d2 0x1ae035875a80df))))) (q (q (q (q (w 0x1d6a038c2270eb5 0x23ec3ad4079844a 0x20610a8a2280ff 0x22c2046c8fd0eb5) (w 0x2d443ad408f842a 0x26e5df875a812f 0x1d6a059ca0d0eb5 0x85430840b989ba)) (q (w 0x3065f2875a8177 0x1d6a045c2150115 0x1ec3ad40c383ee 0x3161bd875a80f7) (w 0x1d6a065c24d0eb5 0x24fc3ad40d1872a 0x3560d1875a81a7 0x1d6a06ec21501dd))) (q (q (w 0x2643ad403d807a 0x37e114875a8133 0x1d6a070c67f0eb5 0x9c3ad40e39602) (w 0x3a61c4875a804f 0x1d6a028c21500a1 0x2e7c3ad40bd817a 0x5600a876281df)) (q (w 0x672078c8c310b9 0xd3a03ec08700fa 0x1d940d386df01e2 0x1d7c00280150b86) (w 0x18941e1816c81e7 0x6640e180d70bea 0x4ac094872d01c6 0x9a41e6815f00ea)))) (q (q (q (w 0x1341a78141002a 0x1d7c3b685c30eca 0x213408e86550ed2 0x1d60028767034e) (w 0x17bc311807d02d9 0x1940e1812b01ae 0x514321826902be 0x1da40b1831f0332)) (q (w 0x5043b2811d0caa 0x1d43af85c3009a 0x1961a78005002a 0x1da40b180eb0179) (w 0x1408e86430ed6 0x2fa032c75f00ca 0x2f40024075879a 0x4a436f81e480fb))) (q (q (w 0x7cc0d380750256 0x170c3b282f1079a 0x1394002801501e6 0xd3c3af82690a5a) (w 0xc43d5407580ca 0x185c184812d046e 0x3e446a862707a2 0x1bd423788c302d6)) (q (w 0x1b7c08e8643014a 0x94c1728771034e 0xc407887648063 0x21412982bd0286) (w 0x19543b5816304d2 0x1dc40d386df023a 0x50c1294031802a 0xc4573408582a6)))))) (q (q (q (q (q (w 0x1403e875f00ea 0x84403829c817b 0x214172800906ae 0x1d0c03b826d091e) (w 0x190c3b581dd02c6 0x21a40d3884d023a 0x543b3843902b6 0xbb448540098eca)) (q (w 0x21c08c40218fe2 0xd6456989ff0e2a 0x2417880210eda 0x58c3b88031017a) (w 0x1dac3af806509ca 0x190c05286f50da2 0x1f40ad8903023a 0x1fea004c00500ea))) (q (q (w 0x13543a1808b1842 0x4c0288b83003e 0x1d7c3b5876702c6 0x56c48180a50dea) (w 0x24002807500fa 0x16009875d00ca 0x634148830702ed 0x94c16681c303a6)) (q (w 0x195405286d104d2 0x1644573811d0c0e 0x5f45f882ef026e 0x5a45db87630e86) (w 0xac3b681570212 0x170c3b5875f000a 0x230c0fd87708013 0x13342188ae70112)))) (q (q (q (w 0x61428b872d1242 0x2600285c30012 0x5a4026401f800e 0x1d940a8876301e2) (w 0xd3c0d386df0ebe 0x8600f8007000a 0x1bd434b8607024d 0x294024811d0e86)) (q (w 0x1d7c3b5876502aa 0x7e0028021003e 0x1d9410e818101e1 0x181c36f85c307fe) (w 0x4740d386f50d2e 0x143af80a50092 0x86296801f002a 0x1402c8057005d))) (q (q (w 0x1d0c0b487708057 0x243b2812700a6 0x58c3af876b0056 0x12434b80a50dea) (w 0x14010811d0c0e 0x58c02f4009803e 0x1e0028007002e 0x67c15f80290ec5)) (q (w 0x1d941e281850e5a 0xd3c134800111aa 0x69c32a86df000e 0x240028771023a) (w 0x15a000c75f0a5a 0x57459140078036 0x7e3b68005002f 0x1d7c00f8ba50099))))) (q (q (q (q (w 0x400280090ec2 0x243b0876d1796 0x16444fe80ba803f 0x8e400f820d022a) (w 0x1b7c003834f04d2 0x4c3af8001034e 0x940174001800a 0xd2003c0050002)) (q (w 0x4002802302c6 0x145c05b882a803f 0x1c0008005003e 0x24c06380de8043) (w 0xbbc57386550cf2 0xafc26881790e86 0x4743b587710e5a 0x1400f85171242))) (q (q (w 0x843af80070002 0x49c50b87428043 0x1bd43b580910eca 0x181c0248697014a) (w 0x145c3af8021023a 0x1c0028001003e 0x87c5d28742800f 0x1db400b8765047a)) (q (w 0x1d843b68bcb02ae 0x1400080090ebe 0xb400d4009800e 0x1c00280010012) (w 0x23a000c0130eba 0x33c4454005863a 0x2635f8512800f 0x200bc2c50001)))) (q (q (q (w 0x171c000401b8b8a 0x8613b8000803f 0x2011c2f50001 0xb6c00040258082) (w 0xae09a80008053 0x2016c2e10001 0xb8c000402f8262 0xd604e80008063)) (q (w 0x2020c2d90001 0x1b4000404d820a 0x14e17b800080a3 0x18d202bc2d70001) (w 0x2d1c0004059802e 0x19658e800080bf 0x2036c0970001 0x27cc00040758166))) (q (q (w 0x1f64bc800080ef 0x2042cad70001 0x21140004087839e 0xe00180008113) (w 0x201dc03b0001 0x394000408f81aa 0x24e04c80008123 0x9a000cb4d0001)) (q (w 0x230c0d94017802e 0x224c0038532804f 0x1da43b581570ff6 0xd400d81d10d8e) (w 0x15ba003c7671632 0x1a03dc0c700f6 0x2141cc40078122 0x25e0638b710123))))))) (q (q (q (q (q (q (w 0x1db43b481670ed5 0x27600d81d30133 0x2ce3b18133045d 0x2740a380710039) (w 0x9ec185409d8036 0x1d8416e8764816f 0x74436387690ed6 0x7c00d81d3013a)) (q (w 0x1da401c876a813b 0x1ae40bb818d0eda 0x1b4005403983a2 0x24c04680390177) (w 0x2f646980c08073 0x1dc401b803900c2 0x1ec003801b013a 0x55c0224039813a))) (q (q (w 0x1163b587610eca 0xb401cc0390069 0x23605e808c813b 0x44402d8491001d) (w 0x224c28186cd00c6 0x1dac461876d0eca 0x1b9437a86b90ed2 0x1dc41cb80a503a2)) (q (w 0x7c04e801b00f6 0x3c01b8006801f 0x151c06d8010806f 0xb2c44985330912) (w 0x1dac3b08765047a 0x1a5c36380370ed2 0x3c00d804903a2 0xe408f8007003e)))) (q (q (q (w 0x25c04c400f806a 0x2ea01bc00f03a6 0x24c04680c500c2 0x1da400887608073) (w 0x4649680ef0072 0x3140b082e50135 0x1db43a1806d092a 0x2343b587650172)) (q (w 0x46008817900f6 0x1d843b288930379 0x1b1c00880398ed2 0x7c01b807b03a2) (w 0xd4003800f0036 0x1d0c0a587628023 0x20c056894d0eca 0x1c04981690276))) (q (q (w 0x440248697023e 0x1b1c01c801f001e 0x25c00f801b03a2 0x1e0098035001e) (w 0x33407080790615 0x3c038830a801f 0xd4003801b0082 0x4601e8084801f)) (q (w 0x1c0078031010e 0x5cc1608376806f 0x12c05940398872 0x1d9c4c583ad063a) (w 0x2dc035803f0072 0xdc02b801f0016 0x53c3b18771021e 0xe6003801b019a))))) (q (q (q (q (w 0x84025c0750315 0x1c074803900b7 0x6c201cc037001e 0x1c64055875d0216) (w 0x97c05b803f061a 0xe402d811d0caa 0x14ac0c6803700ae 0x1c074801b019a)) (q (w 0xdc02b8047001e 0x31c00e400f806a 0x32c048401d801e 0x3e00e8007001e) (w 0x763b28495030d 0x2a016c02d001d 0xae017802b01a2 0x1d8c015801d0e85))) (q (q (w 0x3c08f8007029e 0x7c00d80cd005a 0x30c04487428057 0x1d841478763025e) (w 0x12434b876b0eca 0x6c066801f0056 0xae007811f000e 0x3c01580290731)) (q (w 0x24ec1c8400f806a 0x1c00780870e7e 0x25a403b80d28053 0xa4012804d019a) (w 0x34a015c007001e 0xa4037802b011e 0x3e01a8007001e 0x112014c0410615)))) (q (q (q (w 0xeaa015c02503a6 0x1a2c20d84310152 0x14400f80170092 0x33403c84ff063a) (w 0x3c4378763004a 0x5e003802900e2 0x5e00b801f0055 0x39a00ec01d0ec5)) (q (w 0x2a012c10d024a 0x1940c5807f00d6 0x1c00b8087007a 0xc404f80fe8053) (w 0x2c0358add0046 0x5c003800f0052 0x33401e804a8017 0xa600b80070036))) (q (q (w 0xa401080230061 0x2c4c005c0170016 0x1c06680108043 0x17c057894c8023) (w 0x3c01080110062 0xc2008c01b002e 0x33401e818b00a6 0x8600b80070036)) (q (w 0x114147803300b1 0x3640e1809501ae 0x62c0fa802104be 0x19543b18313031a) (w 0x12408e80110d2e 0x6c066803d0eba 0x2c00f8017000e 0xc4c09980a68023)))))) (q (q (q (q (q (w 0x16e458984531482 0x8c018825f052a 0x21c3ae811d0caa 0x1c007800b0022) (w 0x46044800b802e 0x1d0a010ca7d0049 0x7c0088021003a 0x47c003801b019a)) (q (w 0x125416540118016 0x12434b87650e86 0x4408f801b0112 0x62005c00b003e) (w 0x2c0348add010e 0x25c01a8007002e 0x1bc01d400b801e 0x1e003800f0016))) (q (q (w 0x22005c90704b9 0x97405a81c103ae 0x15e413581de8013 0x2d40048593032a) (w 0xd140d386df14b6 0x1ae4604819903c6 0x1404005400983a2 0x28c0e886b91812)) (q (w 0x1ae46048501140a 0x1dac0f1831d03a2 0x158c12e400b8332 0x1ae43b58c090eda) (w 0x1c3b4801b03a2 0x25541ab83a9001f 0x744363800b0eda 0x1dac0f1831d1126)))) (q (q (q (w 0x1c3b481990036 0x15841cd80088017 0x1c0cc81e30646 0x1db4089800e8013) (w 0x1b1c00587610012 0x1dac0f1889303a2 0x1c3b481990036 0x5fc00140098eba)) (q (w 0x20ac07680668007 0x2c6400187668017 0x12001c761020e 0x10c4169872d03ce) (w 0x3ec07a823d057e 0x160408501003e 0xf34058807d0325 0x34396801f0eca))) (q (q (w 0x1dc41ac80050ec6 0x24001808b1186 0x1b94024867d019a 0x1d8400d8007014a) (w 0x1bd440688e6800b 0x2f3c0df400f814a 0x28243a1800f0ece 0xc04588c304b6)) (q (w 0x1d840028b0900ba 0x24003801b019a 0x16033882a8007 0x242c2c882e50521) (w 0x1d9c17880270366 0x25041448054801f 0x8ec04080670a02 0x322008c0cd0472))))) (q (q (q (w 0x230c3b880a1162e 0x55c00f800f0022 0xc06680dd0eda 0x29437a86d10012) (w 0x3e003801b0ed6 0x46027807d0e85 0x443b385170009 0x22c3b8800d0e5a)) (q (w 0x2943b1869f001e 0xc00d80cd01ba 0x4c3ae8009000e 0x143c039818a8007) (w 0x4287896b02c6 0x1f40c8400182c6 0x60b180011842 0x1600181630086))) (q (w 0x6001800b0001 0x1dc4000800d0e59 0x54009875d000a 0x350006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h15 h40 h55 h59 h61 h79 h92 h95 h96 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1100,(R u98 Z2160 98),Z3333⟩,⟨(R u40 Z366 40),(R Z1283 u81 81),(R u125 Z2312 125),Z3703⟩,⟨Z588,(R u63 Z1566 63),Z2647,Z3879⟩,⟨(R Z825 u79 79),(R u34 Z1910 34),(R u125 Z2944 125),Z4048⟩⟩,⟨⟨Z146,(R Z1154 u55 55),Z2200,Z3458⟩,⟨(R u65 Z440 65),Z1355,Z2356,Z3759⟩,⟨Z624,Z1763,Z2691,Z3912⟩,⟨Z950,(R Z1984 u55 55),Z3007,Z4112⟩⟩,⟨⟨(R u65 Z232 65),Z1201,Z2236,Z3542⟩,⟨Z492,Z1410,(R u63 Z2399 63),Z3801⟩,⟨Z671,(R u40 (R u34 Z1800 34) 40),Z2736,Z3938⟩,⟨(R u18 Z983 18),(R u40 Z2030 40),(R u127 (R u125 Z3163 125) 127),Z4138⟩⟩,⟨⟨(R Z326 u15 15),Z1236,Z2266,Z3613⟩,⟨Z548,(R u125 Z1493 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3840⟩,⟨Z722,(R Z1874 u33 33),Z2859,(R (R Z3969 u15 15) u79 79)⟩,⟨Z1043,Z2106,(R u63 Z3246 63),Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),Z2170,Z3341⟩,⟨Z374,(R u18 Z1290 18),Z2329,Z3721⟩,⟨Z593,(R u96 (R (R Z1653 u92 92) u95 95) 96),Z2655,Z3883⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),(R u125 Z2955 125),Z4056⟩⟩,⟨⟨Z184,Z1161,(R Z2218 u111 111),Z3489⟩,⟨(R u65 Z447 65),(R Z1367 u59 59),Z2364,Z3763⟩,⟨Z637,Z1777,(R Z2697 u114 114),Z3916⟩,⟨Z961,(R (R Z2007 u104 104) u119 119),Z3071,Z4120⟩⟩,⟨⟨(R u65 Z239 65),Z1212,Z2243,Z3553⟩,⟨(R Z510 u66 66),Z1458,Z2458,Z3808⟩,⟨Z690,(R u40 (R u34 Z1811 34) 40),(R u62 Z2755 62),Z3949⟩,⟨(R u82 Z1000 82),Z2067,(R (R u125 Z3175 125) u126 126),Z4155⟩⟩,⟨⟨Z336,Z1248,Z2271,Z3635⟩,⟨(R Z560 u79 79),(R u62 Z1507 62),Z2604,Z3860⟩,⟨Z792,Z1882,(R (R (R Z2906 u104 104) u119 119) u128 128),(R (R Z3975 u15 15) u79 79)⟩,⟨Z1063,(R Z2116 u97 97),(R u63 (R u62 Z3267 62) 63),Z1063⟩⟩⟩,⟨⟨⟨Z113,(R u82 Z1119 82),Z2181,Z3397⟩,⟨(R Z402 u104 104),(R u82 Z1319 82),(R u62 Z2335 62),Z3735⟩,⟨Z600,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2666,Z3895⟩,⟨Z924,(R u98 Z1949 98),Z2965,Z4062⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1179 u95 95) u119 119),Z2223,Z3512⟩,⟨Z455,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2378 u126 126),Z3774⟩,⟨Z650,Z1781,Z2710,Z3928⟩,⟨(R Z966 u81 81),(R u40 Z2015 40),(R Z3096 u59 59),Z4127⟩⟩,⟨⟨Z262,(R u96 Z1217 96),Z2254,Z3575⟩,⟨Z521,(R Z1471 u61 61),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3826⟩,⟨Z699,(R u98 Z1839 98),(R u62 Z2768 62),Z3955⟩,⟨(R Z1021 u92 92),Z2080,(R u62 Z3196 62),Z4160⟩⟩,⟨⟨(R Z348 u79 79),Z1262,Z2283,Z3644⟩,⟨Z569,(R u62 Z1519 62),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R u96 Z815 96),Z1893,Z2912,(R (R Z3979 u15 15) u79 79)⟩,⟨(R Z1072 u81 81),(R u34 Z2134 34),Z3318,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1140,(R Z2194 u59 59),Z3446⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),(R u62 Z2343 62),Z3741⟩,⟨(R Z615 u92 92),(R u98 Z1739 98),Z2680,Z3906⟩,⟨Z935,(R u40 Z1962 40),(R u62 Z2977 62),Z4108⟩⟩,⟨⟨(R u65 Z221 65),Z1186,Z2229,Z3534⟩,⟨Z472,Z1398,(R u63 Z2388 63),Z3789⟩,⟨Z663,Z1792,(R (R Z2726 u55 55) u61 61),Z3934⟩,⟨(R u18 Z971 18),(R u40 Z2021 40),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4131⟩⟩,⟨⟨Z303,(R u96 Z1226 96),Z2258,Z3591⟩,⟨Z541,(R u125 Z1482 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3830⟩,⟨Z714,Z1860,Z2789,Z3959⟩,⟨Z1032,Z2091,(R u62 (R Z3200 u61 61) 62),Z1032⟩⟩,⟨⟨Z353,Z1273,(R Z2300 u61 61),Z3670⟩,⟨Z580,(R u96 Z1529 96),(R (R Z2642 u119 119) u123 123),Z3875⟩,⟨(R u96 Z819 96),(R Z1903 u97 97),(R (R Z2934 u59 59) u61 61),Z4040⟩,⟨(R u18 Z1082 18),(R u98 Z2152 98),Z3325,(R u18 Z1082 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1103 82),(R u98 Z2161 98),Z3335⟩,⟨(R u40 Z369 40),(R Z1285 u81 81),(R u125 Z2319 125),Z3716⟩,⟨Z590,(R u63 Z1568 63),Z2652,Z3880⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1911 34),(R u125 Z2945 125),Z4053⟩⟩,⟨⟨Z158,(R Z1155 u55 55),Z2205,Z3469⟩,⟨(R u65 Z441 65),(R Z1363 u59 59),Z2357,Z3760⟩,⟨Z625,Z1765,Z2692,Z3913⟩,⟨Z951,Z1997,(R (R Z3013 u114 114) u126 126),Z4115⟩⟩,⟨⟨(R u65 Z233 65),(R Z1203 u32 32),Z2239,Z3543⟩,⟨Z497,Z1414,(R Z2404 u15 15),Z3803⟩,⟨Z674,(R u34 Z1801 34),(R u125 Z2744 125),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u18 Z985 18),(R u40 Z2031 40),(R u127 (R u125 Z3164 125) 127),Z4139⟩⟩,⟨⟨Z329,Z1239,Z2267,Z3620⟩,⟨Z554,(R Z1494 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3854⟩,⟨Z777,(R Z1875 u33 33),(R u40 Z2878 40),(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z1044 u17 17),(R Z2112 u97 97),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1113 82),Z2171,Z3342⟩,⟨Z381,(R u18 Z1299 18),Z2331,Z3722⟩,⟨Z595,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2656,Z3884⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1936 98),(R u125 Z2956 125),Z4059⟩⟩,⟨⟨(R Z190 u66 66),Z1167,(R (R Z2219 u111 111) u123 123),Z3491⟩,⟨(R u65 Z449 65),Z1381,Z2368,Z3764⟩,⟨Z638,Z1778,(R Z2699 u114 114),Z3918⟩,⟨Z962,(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3092 u59 59),Z4121⟩⟩,⟨⟨Z244,(R u96 Z1213 96),Z2250,Z3570⟩,⟨Z512,Z1461,Z2474,Z3809⟩,⟨Z694,(R u98 Z1827 98),(R u62 Z2761 62),Z3950⟩,⟨(R u82 Z1008 82),Z2070,(R u62 Z3192 62),Z4156⟩⟩,⟨⟨Z342,Z1251,Z2273,Z3637⟩,⟨(R Z564 u79 79),Z1508,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨Z795,Z1887,(R (R Z2907 u119 119) u128 128),(R (R Z3976 u15 15) u79 79)⟩,⟨Z1064,(R u34 Z2119 34),(R u63 Z3269 63),Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1120 82),Z2183,Z3437⟩,⟨(R Z405 u104 104),(R u82 Z1322 82),(R u62 Z2337 62),Z3737⟩,⟨Z606,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2673 u50 50),Z3896⟩,⟨Z925,(R u98 Z1950 98),(R u62 Z2966 62),Z4063⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1180 u95 95) u119 119),Z2224,Z3517⟩,⟨Z459,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2379 u126 126),Z3784⟩,⟨Z651,Z1789,(R (R Z2721 u55 55) u61 61),Z3929⟩,⟨(R Z967 u81 81),(R u40 Z2018 40),Z3111,Z4128⟩⟩,⟨⟨Z282,(R u96 Z1222 96),Z2255,Z3578⟩,⟨Z522,(R Z1473 u61 61),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3827⟩,⟨Z700,(R u98 Z1840 98),(R Z2776 u50 50),Z3956⟩,⟨Z1023,Z2083,(R u62 Z3197 62),Z4162⟩⟩,⟨⟨(R Z350 u79 79),Z1264,Z2294,Z3661⟩,⟨Z571,(R u62 Z1520 62),Z2624,Z3868⟩,⟨Z816,Z1894,Z2920,Z4025⟩,⟨(R Z1074 u81 81),(R u98 Z2145 98),Z3319,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1151 u55 55),(R Z2195 u59 59),Z3447⟩,⟨(R u1 Z424 1),(R Z1337 u92 92),(R u62 Z2345 62),Z3752⟩,⟨(R Z616 u92 92),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2681,Z3907⟩,⟨Z936,(R u40 Z1965 40),(R u62 Z2978 62),Z4109⟩⟩,⟨⟨(R u65 Z225 65),Z1189,Z2230,Z3538⟩,⟨Z478,Z1402,(R u63 Z2390 63),Z3791⟩,⟨(R Z666 u79 79),(R Z1794 u97 97),(R u125 Z2731 125),Z3935⟩,⟨(R u18 Z972 18),(R u40 Z2027 40),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4135⟩⟩,⟨⟨Z306,(R u96 Z1228 96),Z2259,Z3594⟩,⟨Z542,(R u125 Z1483 125),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3833⟩,⟨Z716,Z1866,Z2795,(R (R Z3963 u15 15) u79 79)⟩,⟨Z1037,Z2093,(R u62 (R Z3201 u61 61) 62),Z1037⟩⟩,⟨⟨(R u40 Z357 40),Z1274,(R Z2302 u61 61),Z3684⟩,⟨Z581,(R u96 Z1538 96),(R Z2644 u123 123),Z3876⟩,⟨(R u96 Z820 96),(R Z1904 u97 97),(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3327,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1107 82),(R u98 Z2163 98),Z3337⟩,⟨(R u40 Z372 40),(R Z1286 u81 81),(R u125 Z2321 125),Z3718⟩,⟨Z591,(R u63 Z1571 63),Z2653,Z3881⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1916 34) 40),Z2947,Z4054⟩⟩,⟨⟨Z159,Z1156,Z2211,Z3471⟩,⟨(R u65 Z443 65),(R Z1364 u59 59),Z2359,Z3761⟩,⟨Z626,Z1766,Z2693,Z3914⟩,⟨Z952,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3016 u114 114) u126 126),Z4118⟩⟩,⟨⟨(R u65 Z237 65),(R Z1208 u32 32),Z2241,Z3546⟩,⟨Z498,Z1447,Z2435,Z3805⟩,⟨Z676,(R u34 Z1802 34),(R Z2749 u119 119),Z3944⟩,⟨Z995,Z2064,(R u127 (R u125 Z3165 125) 127),Z4153⟩⟩,⟨⟨Z330,Z1242,Z2268,Z3632⟩,⟨Z558,Z1500,Z2594,Z3858⟩,⟨Z788,Z1880,(R Z2881 u55 55),(R (R Z3971 u15 15) u79 79)⟩,⟨Z1051,(R Z2114 u97 97),(R u63 (R u62 Z3265 62) 63),Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1114 82),Z2175,Z3349⟩,⟨Z387,(R u18 Z1303 18),(R u62 Z2332 62),Z3724⟩,⟨Z596,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z2664,Z3885⟩,⟨Z917,(R u98 Z1937 98),(R u125 Z2957 125),Z4060⟩⟩,⟨⟨(R Z191 u66 66),(R Z1176 u95 95),(R (R Z2221 u111 111) u123 123),Z3495⟩,⟨(R u65 Z450 65),(R (R Z1388 u92 92) u95 95),Z2370,Z3765⟩,⟨(R Z640 u15 15),Z1779,Z2700,(R (R Z3919 u15 15) u79 79)⟩,⟨Z963,(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3093 u59 59),Z4122⟩⟩,⟨⟨Z249,Z1215,Z2252,Z3572⟩,⟨Z516,(R Z1469 u61 61),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3816⟩,⟨Z695,(R u98 Z1828 98),(R u62 Z2762 62),Z3951⟩,⟨(R u82 Z1009 82),Z2076,(R u62 Z3194 62),Z4158⟩⟩,⟨⟨Z345,Z1254,Z2275,Z3639⟩,⟨Z565,(R u62 Z1509 62),(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨(R (R Z798 u15 15) u32 32),Z1888,(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z1070 u81 81),(R u34 Z2122 34),(R u63 Z3270 63),(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1129,(R Z2191 u59 59),Z3439⟩,⟨Z406,(R u82 Z1323 82),(R u62 Z2339 62),Z3738⟩,⟨(R Z612 u92 92),(R u98 Z1735 98),Z2678,(R (R Z3897 u15 15) u79 79)⟩,⟨Z926,(R Z1955 u104 104),(R u62 Z2971 62),Z4104⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1181 u95 95) u119 119),Z2226,Z3524⟩,⟨Z460,(R (R Z1393 u95 95) u123 123),(R Z2380 u126 126),Z3786⟩,⟨Z652,Z1790,(R (R Z2722 u55 55) u61 61),Z3930⟩,⟨(R Z969 u81 81),(R u40 Z2019 40),(R (R Z3118 u123 123) u128 128),Z4129⟩⟩,⟨⟨(R Z294 u66 66),(R u96 Z1223 96),Z2256,Z3579⟩,⟨Z528,Z1478,Z2488,Z3828⟩,⟨Z703,(R u98 Z1841 98),Z2782,Z3957⟩,⟨Z1025,(R Z2086 u33 33),(R u62 (R Z3198 u61 61) 62),Z4163⟩⟩,⟨⟨(R Z351 u79 79),Z1265,(R Z2297 u61 61),Z3665⟩,⟨Z572,(R u96 Z1527 96),Z2630,Z3873⟩,⟨(R u96 Z817 96),(R Z1899 u97 97),Z2922,Z4034⟩,⟨Z1076,(R u98 Z2148 98),Z3321,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1152 u55 55),(R Z2196 u59 59),Z3452⟩,⟨(R u1 Z426 1),Z1341,(R u62 Z2348 62),Z3756⟩,⟨(R Z617 u92 92),Z1746,Z2682,Z3908⟩,⟨Z937,Z1969,Z2994,Z4110⟩⟩,⟨⟨(R u65 Z226 65),Z1192,Z2231,Z3539⟩,⟨Z486,Z1403,(R u63 Z2394 63),Z3792⟩,⟨(R Z667 u79 79),(R Z1795 u97 97),(R u125 Z2734 125),Z3936⟩,⟨(R u18 Z974 18),(R u40 Z2028 40),(R u127 (R u125 Z3161 125) 127),Z4136⟩⟩,⟨⟨Z310,Z1231,Z2261,Z3595⟩,⟨Z546,(R u125 Z1491 125),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3835⟩,⟨Z718,Z1868,(R (R Z2801 u114 114) u126 126),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1038,Z2102,(R u63 Z3235 63),Z1038⟩⟩,⟨⟨(R u40 Z362 40),Z1277,(R u125 Z2308 125),Z3686⟩,⟨Z586,(R u96 Z1540 96),(R (R Z2645 u119 119) u123 123),Z3877⟩,⟨(R u96 Z822 96),Z1905,(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3328,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1108 82),Z2166,Z3339⟩,⟨(R u40 Z373 40),Z1288,(R Z2324 u111 111),Z3719⟩,⟨Z592,(R u96 Z1646 96),Z2654,Z3882⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1917 34) 40),Z2948,Z4055⟩⟩,⟨⟨Z173,Z1158,(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨(R u65 Z446 65),(R Z1366 u59 59),Z2362,Z3762⟩,⟨Z628,(R Z1768 u33 33),(R Z2696 u114 114),Z3915⟩,⟨Z960,(R (R Z2006 u104 104) u111 111),(R (R Z3017 u114 114) u126 126),Z4119⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1210 96),Z2242,Z3547⟩,⟨(R Z507 u66 66),Z1448,(R u40 Z2440 40),Z3806⟩,⟨Z678,(R u40 (R u34 Z1810 34) 40),Z2753,Z3945⟩,⟨(R u82 Z997 82),Z2065,(R u127 (R u125 Z3166 125) 127),Z4154⟩⟩,⟨⟨Z333,Z1247,Z2269,Z3633⟩,⟨(R Z559 u79 79),Z1506,Z2598,Z3859⟩,⟨Z790,Z1881,Z2898,(R (R Z3972 u15 15) u79 79)⟩,⟨Z1053,(R Z2115 u97 97),(R u63 (R u62 Z3266 62) 63),Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1115 82),Z2177,Z3384⟩,⟨(R Z401 u104 104),Z1311,Z2333,Z3733⟩,⟨Z598,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2665,Z3886⟩,⟨Z922,(R u98 Z1948 98),(R Z2962 u123 123),Z4061⟩⟩,⟨⟨Z194,(R (R Z1177 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨(R u65 Z452 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2376 u126 126),Z3773⟩,⟨(R Z644 u15 15),Z1780,Z2706,Z3924⟩,⟨(R Z964 u81 81),(R (R Z2010 u111 111) u119 119),(R Z3094 u59 59),Z4124⟩⟩,⟨⟨Z261,(R u96 Z1216 96),Z2253,Z3574⟩,⟨Z520,(R Z1470 u61 61),(R (R Z2484 u111 111) u128 128),Z3823⟩,⟨Z697,(R u98 Z1829 98),(R u62 Z2767 62),Z3952⟩,⟨(R u82 Z1012 82),Z2077,(R u62 Z3195 62),Z4159⟩⟩,⟨⟨(R Z347 u79 79),(R Z1259 u17 17),Z2276,Z3641⟩,⟨Z568,(R u62 Z1510 62),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z814,Z1892,(R (R (R Z2910 u104 104) u119 119) u128 128),(R (R Z3978 u15 15) u79 79)⟩,⟨(R Z1071 u81 81),(R u34 Z2126 34),Z3317,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1130,(R Z2193 u59 59),Z3445⟩,⟨(R u1 Z417 1),(R u82 Z1331 82),(R u62 Z2341 62),Z3739⟩,⟨(R Z614 u92 92),(R u98 Z1736 98),Z2679,Z3902⟩,⟨Z934,Z1958,(R u62 Z2972 62),Z4105⟩⟩,⟨⟨(R u1 Z213 1),Z1182,Z2227,Z3525⟩,⟨Z471,Z1397,(R u63 Z2385 63),Z3787⟩,⟨Z653,Z1791,(R (R Z2724 u55 55) u61 61),Z3931⟩,⟨Z970,(R u40 Z2020 40),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4130⟩⟩,⟨⟨Z300,(R u96 Z1225 96),Z2257,Z3589⟩,⟨Z532,(R u125 Z1480 125),Z2499,Z3829⟩,⟨Z710,Z1852,Z2783,Z3958⟩,⟨Z1027,(R Z2088 u33 33),(R u62 (R Z3199 u61 61) 62),Z4165⟩⟩,⟨⟨(R Z352 u79 79),Z1267,(R Z2299 u61 61),Z3668⟩,⟨Z575,(R u96 Z1528 96),(R (R Z2641 u119 119) u123 123),Z3874⟩,⟨Z818,(R Z1901 u97 97),(R (R Z2933 u59 59) u61 61),Z4038⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3323,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1153 u55 55),Z2198,Z3456⟩,⟨(R u65 Z434 65),Z1343,(R u62 Z2349 62),Z3758⟩,⟨Z618,Z1754,Z2690,Z3909⟩,⟨Z948,Z1971,Z2995,Z4111⟩⟩,⟨⟨(R u65 Z231 65),Z1198,Z2233,Z3540⟩,⟨Z491,Z1404,(R u63 Z2396 63),Z3800⟩,⟨(R Z668 u79 79),(R Z1796 u97 97),(R u125 Z2735 125),Z3937⟩,⟨(R u18 Z981 18),(R u40 Z2029 40),(R u127 (R u125 Z3162 125) 127),Z4137⟩⟩,⟨⟨(R Z322 u15 15),Z1235,Z2262,Z3596⟩,⟨Z547,(R u125 Z1492 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩,⟨Z719,Z1872,(R (R Z2804 u114 114) u126 126),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1039,Z2103,(R u63 Z3236 63),Z1039⟩⟩,⟨⟨(R u40 Z363 40),(R Z1282 u81 81),(R u125 Z2310 125),Z3697⟩,⟨Z587,(R Z1551 u126 126),(R (R Z2646 u119 119) u123 123),Z3878⟩,⟨(R u96 Z823 96),(R u40 (R u34 Z1906 34) 40),(R u125 Z2943 125),Z4046⟩,⟨(R u18 Z1094 18),(R u98 Z2158 98),Z3331,(R u18 Z1094 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
