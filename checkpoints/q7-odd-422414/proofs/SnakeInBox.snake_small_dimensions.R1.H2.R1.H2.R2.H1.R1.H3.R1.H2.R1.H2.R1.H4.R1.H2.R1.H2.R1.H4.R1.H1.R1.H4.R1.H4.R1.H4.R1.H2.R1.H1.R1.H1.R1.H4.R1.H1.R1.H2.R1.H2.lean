import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2082397 : Store4 := (node (node (node (node (node (lf 155655) (lf 35737416622097) (lf 136904835915945) (lf 1335397)) (node (lf 720655664502898824) (lf 1515577) (lf 1999068) (lf 1597526)) (node (lf 12550643867) (lf 1859779) (lf 3260741) (lf 12550643867)) (node (lf 56628540203047) (lf 1540279456911474758) (lf 131951059927056) (lf 56628540203047))) (node (node (lf 4764852231) (lf 132504104607917) (lf 7584161841) (lf 15369355310)) (node (lf 12013723795) (lf 106115288719513) (lf 3383707) (lf 1876046)) (node (lf 1288047087694561294) (lf 1646665) (lf 3244381) (lf 1288047087694561294)) (node (lf 7046832169) (lf 1810643) (lf 10201415704) (lf 7046832169))) (node (node (lf 1138699) (lf 133603213631667) (lf 134156727894226) (lf 12214681654)) (node (lf 30238650327059) (lf 4094124083) (lf 3178789) (lf 15435874400)) (node (lf 53328528744465) (lf 761933) (lf 3482023) (lf 53328528744465)) (node (lf 102816082665643) (lf 1859683) (lf 1335326) (lf 102816082665643))) (node (node (lf 17043571204103) (lf 16443154611) (lf 1693419988130136120) (lf 136351925076026)) (node (lf 119307817394313) (lf 35738222010417) (lf 3506487) (lf 16241279082)) (node (lf 1400995) (lf 16309199059) (lf 9663922192) (lf 1400995)) (node (lf 1433647) (lf 1612345848116068390) (lf 11677319203) (lf 1433647)))) (node (node (node (lf 1335431) (lf 62126769446953) (lf 132506789159081) (lf 16241680498)) (node (lf 792721505079361672) (lf 35737953558553) (lf 3187075) (lf 1876163)) (node (lf 33537051025429) (lf 1745091) (lf 3211591) (lf 33537051025429)) (node (lf 127005338443943) (lf 1777753) (lf 10200793112) (lf 127005338443943))) (node (node (lf 11208351879) (lf 132503030800529) (lf 132506990739632) (lf 133052584837166)) (node (lf 29139004497941) (lf 136901614297241) (lf 3375385) (lf 16241279054)) (node (lf 35736342749213) (lf 860233) (lf 3440993) (lf 35736342749213)) (node (lf 12416524455) (lf 120960373571738) (lf 10940022812) (lf 12416524455))) (node (node (lf 10403029131) (lf 8929043885775664726162) (lf 2007157) (lf 105565599039546)) (node (lf 47832447049751) (lf 3959775259) (lf 3326245) (lf 16643981408)) (node (lf 106113677893785) (lf 1504245711217672206) (lf 3252619) (lf 106113677893785)) (node (lf 783720904639398026) (lf 827491) (lf 12885426206) (lf 783720904639398026))) (node (node (lf 25840603750411) (lf 1396146674501828646) (lf 136905641238713) (lf 12885606464)) (node (lf 7969822190145161576584) (lf 1441187618644951072) (lf 3391803) (lf 136355683172466)) (node (lf 10773348927599370633250) (lf 6241820755) (lf 100065222246416) (lf 10773348927599370633250)) (node (lf 1360113478899384334) (lf 127558852821158) (lf 12482723875) (lf 1360113478899384334)))) (node (node (node (lf 1597579) (lf 132503030849709) (lf 13355929156955920744490) (lf 102266258800686)) (node (lf 1812127763) (lf 66524816023605) (lf 3285391) (lf 1597546)) (node (lf 121506840682651) (lf 1745101) (lf 3162451) (lf 121506840682651)) (node (lf 127005875364007) (lf 53332287348761) (lf 102264782405656) (lf 127005875364007))) (node (node (lf 13356032135) (lf 1466419) (lf 1990771) (lf 12214362166)) (node (lf 99516339658901) (lf 106115288604825) (lf 3244315) (lf 1876054)) (node (lf 53328528793625) (lf 14564270279) (lf 3162467) (lf 53328528793625)) (node (lf 11879653513) (lf 1567303803253391388) (lf 105563585773596) (lf 11879653513))) (node (node (lf 11476885643) (lf 3557187605) (lf 16443662517) (lf 12482953274)) (node (lf 100065692762246) (lf 12550815898) (lf 3506479) (lf 16242221170)) (node (lf 105563922071704) (lf 6510206993) (lf 3506553) (lf 105563922071704)) (node (lf 4094042157) (lf 1908965) (lf 704542) (lf 4094042157))) (node (node (lf 96216999387275) (lf 101717107957927) (lf 136904768684216) (lf 126456722931776)) (node (lf 17044376608779) (lf 106115221553312) (lf 3440961) (lf 17044376608779)) (node (lf 1482921) (lf 6241820693) (lf 13087408144) (lf 1482921)) (node (lf 96218744414351) (lf 66528037642343) (lf 1597475) (lf 96218744414351)))) (node (node (node (lf 1006706695) (lf 106114751783057) (lf 132507057627309) (lf 11677581358)) (node (lf 5570453523) (lf 106115288719541) (lf 3449251) (lf 16644595832)) (node (lf 990879889489035404) (lf 56630687948871) (lf 3424599) (lf 990879889489035404)) (node (lf 8486285992611741450374) (lf 66526963769369) (lf 10201251864) (lf 8486285992611741450374))) (node (node (lf 92919001391241) (lf 133602945179827) (lf 7718199347) (lf 12214599734)) (node (lf 17044108140563) (lf 7084382990303170461848) (lf 3440927) (lf 16241279062)) (node (lf 53328528777241) (lf 1044953874296258696) (lf 3309929) (lf 53328528777241)) (node (lf 8560118009301034123400) (lf 1810589) (lf 10469769244) (lf 8560118009301034123400))) (node (node (lf 112710479126669) (lf 7852236853) (lf 9150688575524852891828) (lf 126456320278586)) (node (lf 119307280507029) (lf 35738221977629) (lf 3326259) (lf 131956831289446)) (node (lf 352291) (lf 6510157841) (lf 3416479) (lf 352291)) (node (lf 11879686285) (lf 57731273482311) (lf 868382) (lf 11879686285))) (node (node (lf 1187857) (lf 101167352135846) (lf 876603) (lf 136352327729216)) (node (lf 102814874558611) (lf 811075) (lf 3547567) (lf 102814874558611)) (node (lf 1876149) (lf 14832836821) (lf 9664503824) (lf 1876149)) (node (lf 96218677297294) (lf 136905372803303) (lf 704547) (lf 96218677297294))))) (node (node (node (node (lf 9518817198302440800262) (lf 62126769446959) (lf 128108608430249) (lf 868387)) (node (lf 792713258540826760) (lf 35737953558581) (lf 1933532) (lf 786499)) (node (lf 12550627475) (lf 696393) (lf 3293509) (lf 12550627475)) (node (lf 88859811084653856798556166) (lf 1540279456911474710) (lf 133050571571216) (lf 88859811084653856798556166))) (node (node (lf 2617434119) (lf 132503030833297) (lf 1657386792527921200) (lf 126455514972206)) (node (lf 12013756563) (lf 136902151184567) (lf 3211529) (lf 15435874382)) (node (lf 1318945) (lf 598087) (lf 3293533) (lf 1318945)) (node (lf 3825541129) (lf 1810587) (lf 133051108442136) (lf 3825541129))) (node (node (lf 1812062219) (lf 133602945163411) (lf 134156727894194) (lf 131953610063926)) (node (lf 47830836371475) (lf 4094124075) (lf 3195173) (lf 868448)) (node (lf 53330676293657) (lf 15906480331) (lf 3277173) (lf 53330676293657)) (node (lf 96218878664843) (lf 106994141352965631956762658) (lf 11677319198) (lf 96218878664843))) (node (node (lf 25840603766799) (lf 16443187381) (lf 13872496542763149099064) (lf 12885450816)) (node (lf 119309428072601) (lf 35737953509409) (lf 3522871) (lf 16643981418)) (node (lf 1466531) (lf 16309182611) (lf 9663963152) (lf 1466531)) (node (lf 26941189316623) (lf 1612345298024710182) (lf 11678277678) (lf 26941189316623)))) (node (node (node (lf 1597575) (lf 62126769446929) (lf 136904835670185) (lf 16643981347)) (node (lf 1204243) (lf 66524816023607) (lf 3195139) (lf 15435874371)) (node (lf 51129237069845) (lf 1679561) (lf 3457359) (lf 51129237069845)) (node (lf 100616656707719) (lf 53332287348821) (lf 10939990040) (lf 100616656707719))) (node (node (lf 13355835527) (lf 132504104607889) (lf 16175169712) (lf 136351119769646)) (node (lf 46731190542357) (lf 106115288703129) (lf 3424537) (lf 16643981390)) (node (lf 53328528793629) (lf 598025) (lf 3490145) (lf 53328528793629)) (node (lf 11342766217) (lf 1810525) (lf 95667980976156) (lf 11342766217))) (node (node (lf 11476770955) (lf 8929061900174174208146) (lf 13724904574675183108148) (lf 12482797626)) (node (lf 100615582834835) (lf 11584825526706189451290) (lf 3309863) (lf 868453)) (node (lf 106113677893777) (lf 6510207053) (lf 3375481) (lf 106113677893777)) (node (lf 837764100167843978) (lf 860261) (lf 548894) (lf 837764100167843978))) (node (node (lf 25840603750407) (lf 1396146674501828630) (lf 136905574121688) (lf 12885688384)) (node (lf 7969822190145161560200) (lf 12953518256) (lf 3277117) (lf 7969822190145161560200)) (node (lf 1384611) (lf 5704933397) (lf 102264245534736) (lf 1384611)) (node (lf 1360112928808026126) (lf 127558852591782) (lf 12483584058) (lf 1360112928808026126)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 1941613) (lf 105564793733166)) (node (lf 5570224147) (lf 66524816023593) (lf 3293443) (lf 16107044931)) (node (lf 8117288054694580748428) (lf 1876181) (lf 3277139) (lf 8117288054694580748428)) (node (lf 127005338427527) (lf 66526426882073) (lf 105563317338136) (lf 127005338427527))) (node (node (lf 40133852274697) (lf 63225878470707) (lf 7852679251) (lf 13087719478)) (node (lf 954848893111279762) (lf 136902151184553) (lf 3326235) (lf 15435874390)) (node (lf 35736342749201) (lf 15638012103) (lf 3457383) (lf 35736342749201)) (node (lf 15637815465) (lf 1810645) (lf 13087506460) (lf 15637815465))) (node (node (lf 13624500363) (lf 7852171315) (lf 16712114389) (lf 12483035194)) (node (lf 1253401) (lf 12550750362) (lf 3522863) (lf 16643981413)) (node (lf 105563922071696) (lf 7583948817) (lf 3539321) (lf 105563922071696)) (node (lf 11879686315) (lf 1941733) (lf 786462) (lf 11879686315))) (node (node (lf 96216999387271) (lf 101717107957911) (lf 1121530463204868280) (lf 12885770304)) (node (lf 32437673631771) (lf 581699) (lf 3473729) (lf 32437673631771)) (node (lf 1876137) (lf 7852433429) (lf 9664315408) (lf 1876137)) (node (lf 96768768688294) (lf 66527500755017) (lf 1597603) (lf 96768768688294)))) (node (node (node (lf 2617319431) (lf 132504104607919) (lf 15906480301) (lf 11677646894)) (node (lf 10403094675) (lf 101717107974297) (lf 3482023) (lf 704590)) (node (lf 10551681742394114621454) (lf 98531217785703672605851654) (lf 3473751) (lf 10551681742394114621454)) (node (lf 1384489) (lf 136903762026649) (lf 10201333784) (lf 1384489))) (node (node (lf 110511187435657) (lf 102816485367955) (lf 134706483716275) (lf 12214640694)) (node (lf 30238650343447) (lf 9150418326558640242840) (lf 3473695) (lf 16643981398)) (node (lf 35736342732817) (lf 1663051) (lf 3391851) (lf 35736342732817)) (node (lf 1400875) (lf 14832803997) (lf 10469851164) (lf 1400875))) (node (node (lf 918828891648401546) (lf 7852171285) (lf 2039929) (lf 12483117114)) (node (lf 101715631349911) (lf 35738221912093) (lf 3359031) (lf 133056342933606)) (node (lf 417827) (lf 7584096273) (lf 3383707) (lf 417827)) (node (lf 15906250925) (lf 57731273252903) (lf 16107044894) (lf 15906250925))) (node (node (lf 1140973577) (lf 101167352135830) (lf 16443613405) (lf 639043)) (node (lf 10537361555) (lf 1630403) (lf 3178821) (lf 10537361555)) (node (lf 1026919682631073954) (lf 14564368533) (lf 15369109520) (lf 1026919682631073954)) (node (lf 1450033) (lf 132506789404873) (lf 1335382) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 136905372803273) (lf 1335402)) (node (lf 792721505079378060) (lf 66524279136309) (lf 16376496348) (lf 1597536)) (node (lf 12550627467) (lf 11953940565911115726914) (lf 3342661) (lf 12550627467)) (node (lf 100617059377319) (lf 1540279456911376406) (lf 136349106503696) (lf 100617059377319))) (node (node (lf 11208302727) (lf 106114751733905) (lf 132507057856689) (lf 11677810734)) (node (lf 14161240211) (lf 101717107875993) (lf 3490065) (lf 868430)) (node (lf 18144022470681) (lf 7047028807) (lf 3318163) (lf 18144022470681)) (node (lf 7046897705) (lf 14832787611) (lf 136349643374616) (lf 7046897705))) (node (node (lf 2885902347) (lf 133603213598867) (lf 134156727763122) (lf 133053121708086)) (node (lf 30238650327047) (lf 4094124059) (lf 3260709) (lf 16107044960)) (node (lf 53330676293649) (lf 15906611405) (lf 3309941) (lf 53330676293649)) (node (lf 102815948431499) (lf 1035953273856082082) (lf 12214255646) (lf 102815948431499))) (node (node (lf 43432789811215) (lf 1098979476296319124) (lf 1693419987324829752) (lf 13087801408)) (node (lf 6789122479188201341064) (lf 1441187618913452064) (lf 3178809) (lf 133057014022256)) (node (lf 1859747) (lf 1089987672217763986) (lf 10939924496) (lf 1859747)) (node (lf 11142049619144025096206) (lf 128108608643239) (lf 12214255651) (lf 11142049619144025096206)))) (node (node (node (lf 1204363) (lf 106114751783085) (lf 8855486620552901755048) (lf 16644333688)) (node (lf 1812111379) (lf 66524279136297) (lf 3227907) (lf 15436636262)) (node (lf 33537051025421) (lf 1745097) (lf 3490127) (lf 33537051025421)) (node (lf 127005875314855) (lf 53332287348809) (lf 95667712540696) (lf 127005875314855))) (node (node (lf 11208417415) (lf 8855301943827497320616) (lf 16175136944) (lf 102266795671606)) (node (lf 10182981059645553156114) (lf 136902151184565) (lf 3490073) (lf 786518)) (node (lf 18144022437905) (lf 7047159881) (lf 3514795) (lf 18144022437905)) (node (lf 15637749927) (lf 53332555767837) (lf 100066027552796) (lf 15637749927))) (node (node (lf 10403045515) (lf 1482805) (lf 16712114419) (lf 13087752250)) (node (lf 100615582834823) (lf 102816351084699) (lf 3359023) (lf 1876074)) (node (lf 106113677861009) (lf 6510207049) (lf 3424633) (lf 106113677861009)) (node (lf 1417261) (lf 958565) (lf 1597470) (lf 1417261))) (node (node (lf 43432789794823) (lf 1396146674501730326) (lf 136905574121656) (lf 12885729344)) (node (lf 1269787) (lf 12953518240) (lf 3350935) (lf 1269787)) (node (lf 1417379) (lf 7852466261) (lf 105562780467216) (lf 1417379)) (node (lf 97318524510375) (lf 127008761233574) (lf 12885426211) (lf 97318524510375)))) (node (node (node (lf 1597587) (lf 97318524493969) (lf 16175177933) (lf 11677491246)) (node (lf 3422773267) (lf 66524816023577) (lf 3326211) (lf 16107724912)) (node (lf 990879889489084564) (lf 1026937276964864194) (lf 3342675) (lf 990879889489084564)) (node (lf 127005875298439) (lf 66526963769429) (lf 13087473688) (lf 127005875298439))) (node (node (lf 9740205152083657170950) (lf 92487031319405306755432466) (lf 7852679219) (lf 12214452278)) (node (lf 954862087519248530) (lf 136902151184537) (lf 3359007) (lf 868438)) (node (lf 53328528793617) (lf 15638143177) (lf 3506535) (lf 53328528793617)) (node (lf 15637881001) (lf 1810637) (lf 10469621788) (lf 15637881001))) (node (node (lf 112710479093899) (lf 4094107701) (lf 16712114357) (lf 12483076154)) (node (lf 84628054252200188107210772) (lf 102816283967642) (lf 3277107) (lf 16644874360)) (node (lf 1335331) (lf 7584096333) (lf 3187075) (lf 1335331)) (node (lf 11611234445) (lf 2007269) (lf 1875998) (lf 11611234445))) (node (node (lf 79174434898054) (lf 101717107859607) (lf 942187) (lf 131954281152576)) (node (lf 32437673615371) (lf 614467) (lf 3506497) (lf 32437673615371)) (node (lf 1482925) (lf 14564368595) (lf 9664380944) (lf 1482925)) (node (lf 96768768688270) (lf 66528037642313) (lf 639011) (lf 96768768688270)))) (node (node (node (lf 4764803079) (lf 132503030849681) (lf 1080994217999302828) (lf 11677728814)) (node (lf 12013707411) (lf 136901614297269) (lf 3514795) (lf 786510)) (node (lf 1288047087694594070) (lf 127007083520135) (lf 3490135) (lf 1288047087694594070)) (node (lf 3288670247) (lf 136903761928345) (lf 15369175064) (lf 3288670247))) (node (node (lf 110512261177481) (lf 133603213615283) (lf 134706483585203) (lf 15369420854)) (node (lf 47830836387863) (lf 9150449853405299277976) (lf 3490079) (lf 827488)) (node (lf 53328528777233) (lf 58829174300683) (lf 3285391) (lf 53328528777233)) (node (lf 58827026571307) (lf 14832738461) (lf 131951865233436) (lf 58827026571307))) (node (node (lf 918828892453707914) (lf 12416622771) (lf 1693419988130267224) (lf 131953878499386)) (node (lf 119307817394327) (lf 11658617006051033448476) (lf 3424567) (lf 136354877866086)) (node (lf 811043) (lf 1728595) (lf 83572547584016) (lf 811043)) (node (lf 15906218125) (lf 1612345848116297798) (lf 16241279006) (lf 15906218125))) (node (node (lf 3288473609) (lf 101167352037526) (lf 16376496348) (lf 1597518)) (node (lf 102814874558603) (lf 1663171) (lf 3195205) (lf 102814874558603)) (node (lf 1368103) (lf 16443482325) (lf 126453501706256) (lf 1368103)) (node (lf 35737416622125) (lf 132506789404841) (lf 786467) (lf 35737416622125))))) (node (node (node (node (lf 1204359) (lf 62126769446957) (lf 136905372803241) (lf 16107462768)) (node (lf 792721505079378056) (lf 35737953558569) (lf 3162371) (lf 1597541)) (node (lf 1286173) (lf 1646787) (lf 3162439) (lf 1286173)) (node (lf 96218610196615) (lf 1540278906820018198) (lf 85772107743256) (lf 96218610196615))) (node (node (lf 10134610055) (lf 132504104607913) (lf 16175169768) (lf 131953073193006)) (node (lf 14161436819) (lf 136901614297257) (lf 3178773) (lf 16107044942)) (node (lf 18144022470673) (lf 4899528713) (lf 3375457) (lf 18144022470673)) (node (lf 11879653543) (lf 1728667) (lf 10469228572) (lf 11879653543))) (node (node (lf 9597722763) (lf 6863008549520194945170) (lf 133605831098546) (lf 136351656640566)) (node (lf 47830836371463) (lf 3959840795) (lf 3309861) (lf 16241279072)) (node (lf 88521223381137) (lf 15906480269) (lf 3342709) (lf 88521223381137)) (node (lf 102816082649227) (lf 1089996469384528034) (lf 12482723870) (lf 102816082649227))) (node (node (lf 43433863553039) (lf 1499191) (lf 136905641238745) (lf 12885540928)) (node (lf 7969822186296669536392) (lf 1441187618913386528) (lf 3211577) (lf 136355548954736)) (node (lf 434217) (lf 1744981) (lf 95667175669776) (lf 434217)) (node (lf 1360113478899417102) (lf 127558852821190) (lf 12215148598) (lf 1360113478899417102)))) (node (node (node (lf 1335435) (lf 97318524526737) (lf 9150666052578913616040) (lf 100067235512366)) (node (lf 3422724115) (lf 66524279136281) (lf 3260675) (lf 868419)) (node (lf 51131384569883) (lf 1876169) (lf 3539279) (lf 51131384569883)) (node (lf 100617059360903) (lf 66526963769431) (lf 100065759117336) (lf 100617059360903))) (node (node (lf 13355901063) (lf 8855234388183685070992) (lf 132506990739632) (lf 105565330604086)) (node (lf 86321931657363) (lf 136901614280857) (lf 3522841) (lf 827478)) (node (lf 35736342749209) (lf 7047028745) (lf 3539297) (lf 35736342749209)) (node (lf 12416589993) (lf 53332555702301) (lf 102265050841116) (lf 12416589993))) (node (node (lf 11476787339) (lf 4094074931) (lf 16443662549) (lf 12482887738)) (node (lf 83573018345606) (lf 12550815914) (lf 3457327) (lf 16108003440)) (node (lf 88521156264080) (lf 7584096335) (lf 3449251) (lf 88521156264080)) (node (lf 4094009387) (lf 1876195) (lf 639006) (lf 4094009387))) (node (node (lf 43433863667727) (lf 1396146124410372118) (lf 136905573990584) (lf 15369502784)) (node (lf 17044376608787) (lf 12953452704) (lf 3375425) (lf 17044376608787)) (node (lf 1417385) (lf 7852499029) (lf 9664225296) (lf 1417385)) (node (lf 97318524510351) (lf 1908841) (lf 12886237248) (lf 97318524510351)))) (node (node (node (lf 873787397950750854) (lf 132503030849705) (lf 16175177901) (lf 13087653934)) (node (lf 5570256915) (lf 94300641405253634983526424) (lf 3350935) (lf 16241942642)) (node (lf 990879889489084556) (lf 1630279) (lf 3359063) (lf 990879889489084556)) (node (lf 6715398561535624495238) (lf 66526963769417) (lf 10201186328) (lf 6715398561535624495238))) (node (node (lf 84122371432583) (lf 102816619602099) (lf 64329148424243) (lf 12214517814)) (node (lf 1237015) (lf 136901614182553) (lf 3408159) (lf 16107044950)) (node (lf 53330676293663) (lf 15638012041) (lf 3211625) (lf 53330676293663)) (node (lf 15637749897) (lf 14832738461) (lf 10469687324) (lf 15637749897))) (node (node (lf 95118293082253) (lf 7852204085) (lf 136905641074869) (lf 15369453626)) (node (lf 84628054252200188107210760) (lf 35738222026781) (lf 3309875) (lf 15435907174)) (node (lf 319523) (lf 6510190609) (lf 3219847) (lf 319523)) (node (lf 15906218155) (lf 1892455) (lf 15435874334) (lf 15906218155))) (node (node (lf 95667109314694) (lf 100617327796375) (lf 942139) (lf 133053792796736)) (node (lf 10404224881745549475850) (lf 680003) (lf 3522881) (lf 10404224881745549475850)) (node (lf 1876141) (lf 16443416787) (lf 9664462864) (lf 1876141)) (node (lf 96768768655502) (lf 108807456308923179341512744) (lf 1335374) (lf 96768768655502)))) (node (node (node (lf 2617368583) (lf 106114751766673) (lf 1974385) (lf 11677769774)) (node (lf 10403111059) (lf 106115288719529) (lf 3547567) (lf 827470)) (node (lf 1288047087694594062) (lf 109964519030918) (lf 3539287) (lf 1288047087694594062)) (node (lf 3825541159) (lf 119311240331416) (lf 126454038577176) (lf 3825541159))) (node (node (lf 110512261243017) (lf 102816619585683) (lf 133605898215603) (lf 126456051843126)) (node (lf 47832447000599) (lf 1531963) (lf 3522847) (lf 1876064)) (node (lf 53330676293661) (lf 112163810721930) (lf 3457393) (lf 53330676293661)) (node (lf 58827026554891) (lf 1585320401323098144) (lf 133051376877596) (lf 58827026554891))) (node (node (lf 1171471) (lf 12148170901) (lf 1693419988130267192) (lf 133053390143546)) (node (lf 119307280490633) (lf 1581121) (lf 3473719) (lf 16107044970)) (node (lf 1368227) (lf 12470512450370236071954) (lf 85771570872336) (lf 1368227)) (node (lf 1062946280693907596) (lf 1612345848116297766) (lf 16643981342) (lf 1062946280693907596))) (node (node (lf 82208726765350394861289480) (lf 100617260679318) (lf 1999084) (lf 704579)) (node (lf 10537361547) (lf 1728707) (lf 3227973) (lf 10537361547)) (node (lf 30239724216359) (lf 14832803989) (lf 9664544784) (lf 30239724216359)) (node (lf 35737416622121) (lf 136904835915977) (lf 1335392) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bae102820b0c25 0x1bac2b382030ad9 0x1bb61a786aa8dd7 0x13bc377c55b0969) (w 0x1bce2ad84ee8de3 0xba427bc49f09ed 0xba424e84f48deb 0x3b416846f7897a)) (q (w 0x1bee2a7854c8df3 0xba422f86fd89e2 0x118424f85528dff 0x156c2664701897e) (w 0x15342a785288e07 0x48437785268a9b 0x1c1e2ad854a8e0b 0x1332299c49b0a65))) (q (q (w 0x1c1c26d46f38de6 0x1c2624e85508e0f 0x1292385c49f097d 0x6ec16944a58a5a) (w 0x47c0f380ed0e1b 0x12d625084b5099a 0x9f2266c35b0b09 0xba2387c0cd031e)) (q (w 0x150425d47118406 0x4cc2bb4713899e 0x91400b4715826e 0x75c23f471782c6) (w 0x1c6e22684448e33 0xb9c378c6f10241 0x1c7e155817a8e3b 0x1c8634085fb002d)))) (q (q (q (w 0x13d4295c52d0a55 0x142e2a0850a8e47 0x1372286c52d0a19 0x156427444998932) (w 0x19942f7801689bb 0x17fc342801689d3 0x19342f580168a83 0x120c0ed82ee8bd7)) (q (w 0x17fe158871e8bdf 0x11fa267c49b099d 0x1c7e1e9864d87aa 0x1182392c55b09b5) (w 0x1bf423047098e12 0x1ca639284ee8e4f 0x12f4136849d09c1 0xf4c1ea847c8e57))) (q (q (w 0x14662a785188e5b 0x1cc61c2872f8972 0x12e228bc55b0a2d 0x179c00b455b8932) (w 0x127c26945e78c66 0x134e384851c893f 0x1aea384c20d05dd 0x1cce33486370516)) (q (w 0xc5239ac19104fd 0xe3c3234737876a 0x12f239cc6390c6e 0xa2c364449d893a) (w 0x130a25ec6390cd6 0x139e0b484e70aae 0x131411a849109a9 0x1ac42fd817a8923))))) (q (q (q (q (w 0x17ee27d830489ab 0x1cee0b08163059d 0x17fe39d871f0bfd 0x125e0b484970991) (w 0xb3a264c44d08dd 0x110a39dc2eb03a6 0x1cfe1e7873d87aa 0x1d061688051059d)) (q (w 0xbaa391c72305cd 0x113422147438436 0x1d1e226846a8e8b 0x10aa3a4c50b0975) (w 0xff41f5474b882a 0x884177474d8312 0x1d4639881208e9f 0x7e23a9c19107d5))) (q (q (w 0xb5c32f47558322 0xc041f647578b7e 0x1bdc090475985f6 0x139e27382968def) (w 0x178e2f18617002d 0x17de33e85f7002d 0x44a12fc25f0169 0x71c0fa43b7876e)) (q (w 0x7a438981208eb7 0x6660af81988ebb 0xb3a3afc1ad0859 0xf542364761846e) (w 0x8fc13d476387a2 0xcd421647658196 0x1da624d853e8ecf 0x1dae30d838f0c55)))) (q (q (q (w 0x11943b6c3ef0859 0x5bc0ba82ba8edf 0x1dce10082e88ee3 0xb3a3bac1b50859) (w 0xb423bbc1bb0462 0x13bc172477984ba 0x1df62aa84868ef7 0x1dfe0b480030982)) (q (w 0x117a0dec1bd037e 0x7ec21541bf87de 0x79c37982e68f03 0x122424380028de7) (w 0x128426d826a890f 0x9b438384648913 0xa2414585a48943 0x1c1e147846089b7))) (q (q (w 0x1a9a3c1c28b05d1 0x126c279478586b6 0x120224dc2e90a7e 0xa2c34c453f8892) (w 0xecc39b47878cca 0xb94394826a8e6f 0x1e261d5853e8e53 0xd9229dc5590a75)) (q (w 0xfec213436586ee 0x1e2e0fd842c8ab3 0x14423c6c37d0905 0x1e3e27d85118aaa) (w 0x19d23c8c44908c1 0x8042c04793885a 0x19e2375c6eb0c4e 0xd4c33a4795851e)))))) (q (q (q (q (q (w 0x1e660b782bc8f2f 0xb523cdc39308c1 0x97415c479d8462 0x1e8626781e68f3f) (w 0x162e2ca858b002d 0x13ea3d1c49904d5 0x13ee18280030efa 0x5a3bec4450d51)) (q (w 0x6bc15d416b82d6 0x9fa3d2c2ef05da 0xf3c1e247a78482 0x5cc01e8314878b) (w 0x5ce198831e807b 0xefa391c723077d 0x6d423747a98722 0x12440b447ab88d6))) (q (q (w 0x10d612984350923 0x1eb608e872f0705 0x111a3d7c0bd0239 0x156c09047b18482) (w 0x10f422c47b384d6 0x1c9c17247b584c2 0x1ede1fc842c8e4f 0xba423281fb0ed9)) (q (w 0x98416747b9852a 0x1ef6079811c8f77 0x1ebc05e83910e61 0x1f0612084428f7f) (w 0x9aa3e1c34f0c39 0x156c13547c58462 0x4823e3c11d0ab7 0x189a3e4c3830e5e)))) (q (q (q (w 0x1cc408e47cb869e 0xff41f447318192 0x89417847cd831a 0x1f4609585aa8f9f) (w 0x1f4e0c582a504f9 0xd2c282c5050609 0x4043e8811c8fab 0x14b428e47d181da)) (q (w 0x138e27c84e28a3b 0x9ba3ebc22705d5 0xe241df47d989c6 0x9ec01681988fb7) (w 0x32408e47dd84f2 0x140c29285448fbf 0x11c23f0c3050896 0x1f8e20083e90352))) (q (q (w 0xc7a27fc4ff0609 0x1f961f383e90062 0x11f23f3c3f908d5 0x6b420647e9889a) (w 0x140e2818304881b 0x13e405b84bf0241 0xd7c3c78304897f 0x1fae064826a8f1f)) (q (w 0x1fb60fd83ef0851 0x47a3f7c3f9084d 0xb413c47f180ca 0x27412f47f384f6) (w 0x97e0b283c4813b 0x65a125c1630495 0xf5422c419782be 0xf1e0b283c6878b))))) (q (q (q (q (w 0x92218fc2fb063d 0x5840e5424982c6 0x7260b081c88397 0x1072123c163048d) (w 0xbf419f441d87a6 0x103e1e8840e867f 0xd9216fc2df0dd5 0xbec0b9436585fe)) (q (w 0x11661ea87b482e7 0x112a1fbc3cb07ed 0x56c11a444b879a 0xd7e17b835e846b) (w 0xc6a0c1c1570305 0x5741e1431b85e6 0xf0e06687d282bb 0x6f221ac3cd0869))) (q (q (w 0x124c00141bd82b2 0x125624a80028927 0xa245c48b0005 0x123c001448d891a) (w 0x123e26081688007 0x5a2260c4c302d1 0x131c0b444c3898a 0x131627e830482d3)) (q (w 0x12aa182c5010609 0x14b425644ab8a9e 0x12be27c84ae895b 0x141a263c5550a61) (w 0x155c24544f98aaa 0x13062ab84c08917 0x1232262c5570989 0x152427f448d8a92)))) (q (q (q (w 0xe29e800289fb 0xc12261c53d0985 0x149429143058a7a 0x124e292849289ff) (w 0x12ca280c5250a05 0x13b426c44b389da 0x1256276849489b3 0x5a0afc15f002d)) (q (w 0x55400b416582ca 0x5860b0801682ab 0x5a0b1c163002d 0x180400b416d82da) (w 0x140e2e0801689db 0x5a283c609002d 0x16a400b45238c0e 0x14b630680168a4b))) (q (q (w 0x5a298c605002d 0x240bd40178aca 0x3e007817a8013 0x5ea009c01302f5) (w 0xbe40ae417b8be6 0xc0412f415d8792 0xf1e1e783c68793 0x59222cc37708b1)) (q (w 0x17c40aa41658602 0x13b634384ec82ab 0x140a0bdc68902f5 0x1a5c28345038b9a) (w 0x148e34a85228a0f 0x14b2292c5b30a49 0x1a44298452d8d32 0x5e2b880168a63))))))) (q (q (q (q (q (q (w 0x1efa21ac15b0869 0x240b1453d8262 0x1440e44549801e 0x135e24984d68a9f) (w 0x9aa2aac3430905 0x1d2408f455789c6 0x30c24a45658692 0x11922b8c121018e)) (q (w 0x7ec1f782e90dfa 0x178a2d4c42b084e 0x16ce00780130012 0xbbc15882ab0442) (w 0x9e22e0c62105da 0x6542f145f187ca 0x17ce120810504f2 0xb42300c4150905))) (q (q (w 0x2f43d646058482 0x182605f83828c0f 0x1f22306c02902bd 0x1a1e1c980bd025a) (w 0x152c344c53f08c1 0xfda375c5170d2b 0x189237ec4c10a6e 0x13bc3dc474988ea)) (q (w 0x1ed625c86ef0df6 0x12023a4c7490c51 0xa8417647bf88a6 0x4dc09886130b1a) (w 0x16ce31085b28f93 0xfda3e9c13f0e45 0xef418a47f5834a 0x8ac17743bb8776)))) (q (q (q (w 0x50c0a086130ace 0x48c3e447f78246 0x119412b844a8f93 0x1144221425788ba) (w 0xe14049835e8ff3 0x170430940938702 0x1fdc2c68123027e 0xd0e1a1833e8b83)) (q (w 0x1fd622e87f508c1 0x1fd23fdc14b05dd 0xec23fec4c50a6e 0x121a27ec4fd0a42) (w 0x132c0c145218082 0xfb419983e88fff 0x15562aa833e8667 0x154c05b870b0239))) (q (q (w 0xa040ca84610f4e 0x3b408185f30bc6 0x111422485550752 0x17ce2e182410f92) (w 0xd2c1b4853f0ff9 0x149c3d683bf069a 0x12e4377812b0df6 0x3b408087d10b56)) (q (w 0x183c06485550752 0xf5c30a861f0be6 0x170c31284790c22 0x18ac30d876b0e92) (w 0x14c1694555883e 0x18442aa81050752 0x15563e5862508f2 0x10f6240843d05a1))))) (q (q (q (q (w 0x1d242aa85f3874e 0x155631284790c22 0x1ffa30fc053067d 0x3bc146806d0926) (w 0x9ac090826f01e2 0x90430780c90fbe 0x1c2c27182d10462 0x170c09583bf0a5e)) (q (w 0x18ac2f086150746 0x1d241eb876b0c36 0x16ac1d584790c22 0x1b631285550772) (w 0x18442aac4790c49 0x185c12f87b08bc3 0x18ae3a4806d0bc2 0x75c3e4c0530391))) (q (q (w 0x1f441d4848305a6 0x3241c2851f0e16 0x17842e1862b0c1e 0x1b431183190ed6) (w 0x40416845e18c36 0x1f4616b87d28c57 0x145c30780c90709 0xefc16885270482)) (q (w 0x16ac2aa812b0c22 0xeac1d185c30772 0xc643a4876b0bc2 0x155630d806d0c46) (w 0x189423c843d0c21 0x10f62aa8749074e 0x189c1dc85c10b55 0x10f41d5834f077e)))) (q (q (q (w 0xd741c085190a52 0x1b431183190aaa 0x110a036c76b0c36 0xb4a21ec451047a) (w 0x90413c40fd81fa 0x16ae30f82d48aab 0x65a036c06d0c39 0x17061f483e70062)) (q (w 0x1f922f0c4050629 0xc5230fc3e70662 0x11b21cdc39d0736 0x1f2a3b5c455053a) (w 0x115424047d3882a 0xb4c05182488fcb 0x9fa3ffc2cf0ffb 0xa9c2384801847e))) (q (q (w 0x163405f860e9007 0x1f2a402c2a7056e 0x1f8c2e047cb87f2 0x201e1b184468b83) (w 0x472404c7370fd1 0xcfc1d4480b8176 0x9ac06485c2901b 0xa0411882410c1e)) (q (w 0x1f9420d85b28c1f 0x185c39b83150fd2 0x2f42e1480f8c42 0x2014407839d0b1a) (w 0x11141ae83750706 0x149c27185170c1e 0x186c22683890a5e 0x8a415785b28b87)))))) (q (q (q (q (q (w 0x109c216858d082e 0xd4431385670fee 0x18442e183bf069e 0x18743e5846d08f2) (w 0x1b43a4844d0712 0xeac24045678c4a 0x1d2422685670b1b 0x1f4c3f4456780da)) (q (w 0x11b419a8737062a 0x138c23c86110c1e 0xd741ba83810a3e 0x97c18c84410886) (w 0x189430d85670c46 0x188430b8389089a 0xdd630e806d0e92 0x1fa22b3c41708fd))) (q (q (w 0xd8439b8315082a 0x101412f844106c3 0x185c3e1862707f2 0xdd4226846b0c42) (w 0x662036c06d0e92 0xc520ccc40707f2 0xe44304437588a6 0x11c415485c08b67)) (q (w 0x170e3df83148b83 0x15c608f80f10ae1 0xefa304c0b70241 0x324090454d8a9a) (w 0x184639b84808c1f 0x1bd4297461787fe 0x17061fc85c08c37 0x10722a2c5010a89)))) (q (q (q (w 0xc4420e461d82de 0x119421082e88c43 0x1202210c6fb09de 0x1c5c1684623889a) (w 0x1b603686188c4b 0x1eca30cc45508dd 0x76c23f46278176 0xf061e083de8e93)) (q (w 0x97e0fb819304bd 0xb4a1efc3510c69 0xd4c32147bf838e 0x1f2e1a786428f87) (w 0x191a3e9c3510ad1 0x7fc24747f7852a 0x7fc0b4480583fa 0x3c2f3480f83fa))) (q (q (w 0xb4a408c63d0026 0x2440848138202 0x205603981f69023 0xefa3a8c0bd0ea1) (w 0x8f416748178756 0x95e2a282569033 0xbc22a2c63d1021 0xbb2408c2250562)) (q (w 0x87c177481b8556 0x207e12282d0903b 0x18cc2f38717100d 0xb4c05182ce9043) (w 0x208e29383be8147 0x7a2412c13d0b4d 0x984124482782fa 0xfbc0be84a09053))))) (q (q (q (q (w 0x10aa415c3e707da 0x127c0f3482d8422 0x2840b1482f8376 0x110413082469063) (w 0xd4c2bb4833888e 0x20de0e7877e906b 0x7e241cc19104f9 0x65a41dc16102be)) (q (w 0x65e1f383ed035a 0x1e7613781bb0f39 0xbaa41ec26108fd 0xac1f6483f8442) (w 0x20bc29748418052 0x210e0c086c0905f 0x1f02422c41b0905 0x101421347c1889a))) (q (q (w 0x19c0378560908f 0x173c031857280cf 0xd3c335406780ce 0x212e41a869c9093) (w 0x18e2426c34f0ce9 0xc643a848439086 0x21460648382909f 0x19ac2e481350ad9)) (q (w 0x21561a786ac90a7 0x19742ed80f30b79 0x215e0d7846c8b7b 0x173a42cc0c90f65) (w 0x199a42dc5db069e 0x2176211834f0406 0x172242fc13f0b4d 0x141a430c66700de)))) (q (q (q (w 0x218e368800f0012 0x2196109820d0011 0x195c00780090bd5 0x5840af81f290cf) (w 0x21a60bd800f0012 0x21ae2fb834f0a45 0x7d40f9804d0c19 0x18361a8856a809b)) (q (w 0x132433c01310cd 0x4c434404d8146 0x21b602682d290d3 0x3c281486f8382) (w 0x175400985d50012 0x3c00984e890e3 0x9fa439c66f0012 0x118243ac18f019a))) (q (q (w 0xccc18f454d8a9a 0x19c418c866890ef 0x6bc0d481f290f3 0x21f618b83ec90f7) (w 0xf1243fc249059d 0xd44327478d8f1a 0x220e2b586531103 0xb3a416c4171059)) (q (w 0xd443c2488584ba 0x221e1a785808f0b 0x222615682b30011 0x15fa234c469085d) (w 0xd442c2488b86a2 0x133626686e6911b 0x1072447c44d08fd 0x2246240847f068a)))))))) (q (q (q (q (q (q (q (w 0x224e34e88350d89 0x1a6c44ac3510ae9 0x1e144438572912f 0x207c05284448f0b) (w 0x221e0c38814814b 0x7040e3816110e2 0x1c40af48998b9a 0x22640fa81f300e6)) (q (w 0xb40fb48998b9a 0x2276418889b804e 0x103244fc27d04f2 0x1036236846f066a) (w 0x9843dd805105a1 0x75c0ed81f29143 0x7dc02781ca9147 0x6a40b7887b0397))) (q (q (w 0xfc421148a5835e 0x8a443848a78406 0xfe421448a98446 0x22b622a847e9157) (w 0x22be442854f0ef1 0x10b4458c4050e6d 0x22ce3f285d50b9a 0xefa45ac4750bb9)) (q (w 0x16242e481430c36 0xe241cd8281055a 0x17542e6846b08da 0x10942e983ab08aa) (w 0x22b41a288b303f6 0x6bc216461b8fca 0xd442b048b3880e 0x109a45cc5cf116f)))) (q (q (q (w 0x101c459846d08f6 0x22ee23a85d89167 0x10b245ec2b305d5 0x22ec2ee48bf880e) (w 0x22cc240844d1177 0x230610b842c9167 0x186e30d88b310e1 0x171c459c4790bb1)) (q (w 0x23160fd86f49187 0x1642463c30b081d 0x163a464c6610726 0x14b2465c6470726) (w 0x166a466c58b0726 0x1b22467c38f0726 0x169646785a50722 0x233e35683990b31))) (q (q (w 0x1aea468c2110859 0x20a2d2c5a5119e 0xe442d048cf866e 0xe4436348d38d86) (w 0x83417548d58b46 0x236602781f291af 0x92a46dc34f0bb5 0x237613e82790142)) (q (w 0x16a46cc8d903ed 0x4642418049068e 0x4944054049822a 0x3c009853080b7) (w 0xacc15686cd1112 0xf441cf846a8233 0xc3c1ea83138626 0xb4c0e388309017))))) (q (q (q (q (w 0x5142e9488985a2 0xc5238ac7150ac2 0x2c4075445788ae 0xf1a46fc39b055e) (w 0x1c5442943c78602 0x214e0a4881a8e2b 0x1522470c14d1021 0xbfc1b045498026)) (q (w 0x10363b1840c86c3 0x152246fc17911bd 0x914052454982f6 0x97e005825e814b) (w 0x219a3b8c77105d5 0x87421646578cae 0x238e14c82ea90cf 0x23962af83510b69))) (q (q (w 0x10a21f0c31907c1 0x9f2473c3d107a6 0x64420648e9804e 0xccc207440d84fa) (w 0xd44355433387d2 0x23ae1a785d2881f 0x3c41dc0131075 0x834109817b10ca)) (q (w 0x3c009852c90cb 0xfb2476c6d50012 0x2c291487790ee 0x23c620b842a91df) (w 0x17aa02ec34700b9 0x27c16848f3802a 0x153e2a782d091eb 0x120a3b0c1750ec2)))) (q (q (q (w 0x102421648f7882e 0x105c3c6856691f3 0x23f60eb82ce91f7 0x1aa20f7c1ef10c9) (w 0x23fe372858306a6 0x24007801302c9 0x8dc2a44901879e 0x2416009815e9207)) (q (w 0x13aa483c17b001e 0x84c17544c38986 0x3c4077849489d7 0x242e48187609213) (w 0x240a486c51d070d 0xb3a487c21f044a 0xb413d49118482 0x9ea489c2410aaa))) (q (q (w 0x2456016818b1206 0xf123c6c78d08fd 0x1886448878d0c42 0x7e2474c02911d1) (w 0x64413c4917831e 0x246e00681c89233 0x89c48ec3fd0859 0x248618c85ce923f)) (q (w 0x12823edc7db08e1 0x12861478393017e 0x167400780130b15 0x14c22c5c59d0012) (w 0x1b34009800f0012 0xa940c2827c8b3b 0x4c00481609247 0x3c00485f6924b)))))) (q (q (q (q (q (w 0x18d2493c6a10026 0x11b2494c6a30302 0x1672495c47f084a 0x1b1a496c65708f2) (w 0xbaa497c475077e 0x11d42ce492b9256 0x113422a801310c6 0x8843eb892b07aa)) (q (w 0x113423647d785d6 0x11e416786569257 0x4c004859d02c2 0x105c0bd800f0a92) (w 0x1f5c15982ad07a6 0x218c23a81189263 0x5ec48081630e8a 0x4663eb82ad0566))) (q (q (w 0xab408c864d0011 0x46649887d70566 0x24c408c864d001d 0x4663eb82ad0566) (w 0xf5415a830f0625 0xab415981190026 0x11d432d41198fae 0x1662189c477061f)) (q (w 0x11fa326c0c90176 0x46411087d708d2 0x242a041199262 0x18da234c00f0026) (w 0x1936326858f017a 0x4b609681310aed 0x11a23ebc00f002d 0x4c43144698d7e)))) (q (q (q (w 0x191c0c086dc9263 0x24d603783489267 0x32413649378632 0x80c24d88a69273) (w 0x183c171826c8937 0x127c38584e303d2 0x32403789370a1e 0x245413e42e38302)) (q (w 0x228447a815e8a1f 0x98c13c827b005a 0x1bc3ae402d84c2 0x80403186f69143) (w 0x174c06486ac914f 0x136626c8546926f 0x11aa49dc3b90901 0x8b21e8c3d507a2))) (q (q (w 0x20604280810362 0x7ca042c21905dd 0x249a0d8c2cf04e2 0x1112116c2af056e) (w 0x5d43cc493d8482 0x24fe0c888a28f33 0x9f20c3c18703ed 0x1a6a4a0c195019a)) (q (w 0x1c43ad485590aa 0xd340c083f68eb7 0x1c9437d826908be 0x11b24a1c4ef09e2) (w 0x84426a494587f2 0xd3c35b4947842e 0x252e1a886ac9293 0x10b24a6c05f03ed))))) (q (q (q (q (w 0x31424343fb87f6 0x1fee10c87fa929f 0x252e34d894b0ae9 0x1ad24a8c25d0e85) (w 0x14124a9c65108f2 0xe842224395872a 0x255e377811e92ab 0x256637782c70239)) (q (w 0x47425c82c10f45 0x23e418a47a3858a 0x13ba4adc41511f3 0xe6c238495d92b2) (w 0x257e15b8415080e 0x11bc4b0c3b50735 0x2bc08a4963889a 0x259e23d846a92cb))) (q (q (w 0xc524b4c2630901 0x25ae2158767068a 0x9a6146817f04d1 0xbb24a7c0c1129d) (w 0x7ec0f3496d855a 0x25c62a1844a92df 0x17424b9c1fb03d1 0xde44b549758c9a)) (q (w 0x25de38981e692d7 0x10ac21684190bc1 0x1c0c413827c8833 0xb9c38e84ef016e) (w 0x8a411184d48bc3 0x9e446c889c904f 0x255241cc1911072 0x227a44ec23908a2)))) (q (q (q (w 0x1e2c174489f91b2 0xa6c15284d48f17 0x188c19a83ba92f3 0x1fe21ddc4c91256) (w 0xdb4225497b8472 0x1fa21b6c45f08ca 0x1c8c21183ab0826 0x1324495838907de)) (q (w 0x25f622a88908847 0xaa41ff839d08e1 0x26061c484c892ff 0x9f2403c243100d) (w 0x260e090817d016e 0x103a4c2c28b05c9 0x135c11a440f871e 0x1e0e100878289af))) (q (q (w 0x792386c70d03cd 0xb4c13e81bb02fa 0x47c09080ed016e 0x227a0f2c49f0e16) (w 0x3f24c3c00b031e 0x7040d840fd838e 0x3c0af827e8363 0x240c0bd80130012)) (q (w 0x103e20783be9313 0xb924c5c0710bcd 0x13bc3ef83bf021e 0x1384392849d0a56) (w 0x1bb637686e6821f 0x31c06180f10925 0x3da4c6c121023e 0x1aaa246c48d0962))))))) (q (q (q (q (q (q (w 0xb52258c60f00de 0x13c041498f820a 0x1c4c0f549918096 0x2dc0dd87138242) (w 0x9e413d82d502fa 0x264e0eb82d285ab 0x11d437149958856 0x2666031875c932f)) (q (w 0x266e2a284070c85 0xd7c07b84b30a29 0xf7c2b440f7812e 0xbcc17b838687bf) (w 0x78c0fb806c870f 0x78e0fd805f02fa 0x2560ad809509ad 0x208a259c8bf05bd))) (q (q (w 0x1f7a26bc6ef0712 0xb722adc0c90ab6 0x18c38e42dd8986 0x208e01d80828987) (w 0x1f6245fc34f0dbd 0xefc391852f03c6 0x8c4130846f0712 0x12ec17087a08e47)) (q (w 0x32403787b30c1e 0x11bc26b860e8fb3 0x135e06482610e46 0x1c8e0be804503d5) (w 0x130a4cec02b02e5 0xe3c1df44c38402 0xefc1c78584933f 0xd442c149a1881e)))) (q (q (q (w 0x100423449a38d52 0x269e20083ea934b 0xb420f1c1e30c1d 0x2fc39449a98746) (w 0xcd41cf49ab8512 0xde6237846d06f2 0xe7e0e0820f03e9 0x19d436c82e30c85)) (q (w 0x1bc42c42e38d4e 0x163c42c8588935b 0x136c3fb858e935f 0x136c3ca85928fef) (w 0x193405f858889b7 0x26c603781208f2b 0x6140fb49b3817a 0x3c49249b5842a))) (q (q (w 0xabc237492582f6 0x75c48d49b788aa 0x26e631184830492 0x92404e80a101cd) (w 0xadc3d584c908a6 0x15244ddc9b70072 0x23c24dec3d1136e 0x73c0f349bf8446)) (q (w 0x11843c483be839f 0x13c427a86fb0a56 0x79414087728f13 0x223b9c20109ee) (w 0x94c04a49c18786 0x1c2c0f182e89387 0xa6c4c441e389ee 0xb423f49c5854a))))) (q (q (q (q (w 0x27164e2827a938f 0x120c22483ab0a99 0x26e416849c988fe 0xee408087e51373) (w 0x188a4e5c1531026 0xe741a7867d0e6e 0xb4a4e6c3d30992 0x273e0eb84810746)) (q (w 0x2144397c72f0c1d 0x20c02f89cd0c86 0x1074220834706ba 0x100420381b30792) (w 0xe2407080e308da 0x8f44e789bd0a92 0xf4c0a38123089a 0x5d40eb87fc81c3))) (q (q (w 0x340e480a28ffb 0x1ff444884550492 0x274e05383a893a3 0x275634884750a0d) (w 0xe6c0058011002a 0x274420a8417137a 0x3861e9814701c2 0x275e22083010735)) (q (w 0x1cdc0e981d51045 0x5dc0eac48305a6 0x1a9423a86a89047 0xb8c4edc34f13b3) (w 0x1c03683c7032e 0xea4233833b084e 0x5cc3b1873708fa 0x208c4de839d01c6)))) (q (q (q (w 0x3408180a700ee 0x223c1248007002a 0x272c0a380e1115a 0x11141d382d0814f) (w 0xb3a0b9c44d01c3 0x11d437242e38a9e 0x23f4171433b8dbe 0x120a2a7c0a708cf)) (q (w 0x25543f448239352 0x8a421447e9889a 0x1b4449849dd880e 0x27742ce84751263) (w 0x208a4efc9db0676 0x19ca053c0a70a9e 0x26922a7c67708ea 0x113411e892b139e))) (q (q (w 0x1b1c23a86c2934b 0x27824d2c9a513c3 0x60436089a5111e 0x8c442c826f0502) (w 0x183c25c8499126e 0x269634e806f0c72 0x48c4d2817313c1 0x176a053c06d014e)) (q (w 0x26f430d80e3139a 0x38e0a3844d139e 0x38c3fe861b13a1 0x17342ea81d481c7) (w 0x75630d88da82e7 0x34081807702e6 0x22b44478249000e 0x75203bc5cf01c6)))))) (q (q (q (q (q (w 0x1dc41180e391fa 0x272c05385d30b9e 0x74c229841880ef 0x2772053c2d30ace) (w 0xe8c47b417392be 0x25844db40a7814e 0xa2c2b441d58fca 0x1f241d449618b0a)) (q (w 0xb4424184591326 0x204c1dc81010902 0x10e4224877c8f93 0x154c428846106ba) (w 0x9ac0f182310a3e 0xa2c1c7810f04da 0x18d435585b50192 0x12c42ef410f8b9e))) (q (q (w 0xd3c37341e38c8e 0x1f7c14587008873 0xe3c1a785db0c86 0x12c607683a30a7e) (w 0xa2c1a789ad0bb5 0x12c416882310f96 0xff40dc44398872 0x5f449980390452)) (q (w 0x9ac13788ed0502 0xb8c3238231047a 0x12e424c84750dd2 0x177c37181e30192) (w 0x14fe20b806d0c8e 0x22a4124844f11f1 0x12043dd85cd10e2 0xe8c08182cd0ab6)))) (q (q (q (w 0xea23bec23101da 0x20a22cc48108b2 0xefc01d852f118a 0x13c22c83ab0e6e) (w 0x72400880530096 0xe3c145877d05a6 0x8a43b6477d85c6 0x112400486fb08ba)) (q (w 0x12042f387bb0972 0x41408182cd023e 0x1db62e280ed0746 0x14bc041849f12dd) (w 0xeac39b83bf0076 0x14c025804f08b2 0xb4c0dd81c90022 0x1df42e2806f0eda))) (q (q (w 0x12e1c7806d05c6 0x10e420b84150a7e 0x1f2403683d3021e 0x14fe21c810e809f) (w 0x9bc2acc5591265 0x208c24182310e6e 0x126432386990daa 0x177c0f180c90972)) (q (w 0xa2c4e441e38c8e 0x1fb422e476d871e 0x6ec24f86fb03ce 0xefc169852f0a52) (w 0x11fc1d583a30892 0x1db42e2806f0906 0x14fc08781e3071e 0x1f240368123009e))))) (q (q (q (q (w 0x95c0b383f68efb 0x14dc3fa84330896 0xd2c18284c50a86 0xefc1b48319069e) (w 0x14642938851070a 0xe3c25c86ef0df6 0x18bc064860f069a 0x172433388610cf2)) (q (w 0x48c3be866d0cc6 0x119c411416780da 0x3243d982310867 0x1a7431c84bd00de) (w 0x1f240a981670ba6 0x1de036812300ee 0xd941d480530685 0x40424086230906))) (q (q (w 0x27620b3c8130772 0xb8a1a1c2a9139a 0x5cc05385439206 0x1d8c33e83430d4e) (w 0x217419d43438552 0x1bc08f84bb0ed2 0xe6c1a788ee8efb 0x236c3be83ef08e2)) (q (w 0x106c07681051222 0x1d943b1899303ae 0x148a3bec4130552 0x4143f2834f1382) (w 0xaa43b287630746 0xed41b283a88f97 0x148c029841d1122 0x8dc2a483c3069e)))) (q (q (q (w 0x1f2c16982d10482 0x1df415487650ec6 0x1df600889d486cb 0x8dc2a483c302e6) (w 0xd9420b82e30482 0x1d943b181230686 0x20c21a1c06d0552 0x39c48180cd038a)) (q (w 0xc54238803b0816 0x39e15487630736 0x1f2e28384750a61 0x2d4073800b0ef9) (w 0xe8c1da837d05a6 0x120c23f888f1046 0x22b4154876502ce 0x1fb60af82788efb))) (q (q (w 0x1df2409c009001e 0x9042a743438686 0x33428748318e82 0x233a287c2a90ec6) (w 0x170c2a0847111d2 0x76c1d181050736 0x1d8c4c981dd0836 0x217634282a90eca)) (q (w 0x1d04454c24113c1 0xaa43b2850f0a82 0xb4c05a80e68a1f 0x208c1d183b506fa) (w 0x5d442e848308fe 0x1a1415487650a1e 0x1d940b381530686 0x10a205ac0770552))))))))) (q (q (q (q (q (q (q (q (w 0x264c3c640e792be 0x1c7c16885490482 0xdc47480828687 0x24441e2830902c6) (w 0x75c47e81dd03b6 0x120c240876502ea 0xf14184816a8107 0x90411b8549122a)) (q (w 0x1f2a0eec27b04fa 0x334184c1650f62 0x414240808303ba 0x1c7c3b283a3074e) (w 0x72411489908107 0xd0c4c980390c42 0xb4412082370f1a 0xb52041c08305a6))) (q (q (w 0x11d436641dd80de 0x143e4cb86e886fb 0x54a366c34f0675 0x1dc05a87c90106) (w 0x1a9c24d86a290bb 0x1b02456c6670d56 0x19ac36486c50936 0xf1c19988ad0d9a)) (q (w 0x75c47e891104e2 0xe8c24188f70826 0xa0438f83431312 0xa94199c29b04e3) (w 0x1dc05a885d01b6 0xd0a03bc12300da 0x1dc44b40b582de 0xb4a06dc0770d5a)))) (q (q (q (w 0x105c234449b9372 0x217634286bf12be 0x135225ac4b509dd 0x1a040ea8173014e) (w 0x225e34d89490d62 0x12d417448ad8d5a 0xdb41ec815c896b 0x14ec37d84310822)) (q (w 0x28c25b84b90492 0xcf40e4811f0aca 0x253c2a3804101e2 0x6f42478497098e) (w 0x8c43d980c50182 0x28e036806f05c6 0x2424060c34b0729 0x14ac08f834d077e))) (q (q (w 0x57627784f50dde 0x31405182d905ca 0x1ad417182310f66 0x19fc2fc86370826) (w 0x1bc25a81fd0d5e 0x31626a819b00da 0x1c9c29b83970989 0xb6422482e51286)) (q (w 0xeb405182310902 0x1ad417183ab075e 0x66c2158413018a 0x1adc4df882709aa) (w 0x19fc2fc8637069e 0x1bc25a81fd0d5e 0x72416940a380da 0x12044a783a30082))))) (q (q (q (q (w 0xb8c11882610f66 0x28c0ff824d091e 0x1adc4df84b503fa 0x17e4357867f069e) (w 0x106036806f0c6e 0x28e1d783ad0a09 0x16da060c0c1077d 0x1aec39985d10082)) (q (w 0x10635686690d36 0x102062c34d0145 0x48c06d8147115a 0x1dc45641bd80ee) (w 0xd34060433d81b6 0xa4c0f284970a5e 0xb6416d84b50502 0x8c0f440c180de))) (q (q (w 0x1c74277815d0e06 0x30603780c105ce 0xb8c12084750d71 0x11d435a415d8d6a) (w 0xdb612081e58d72 0x80c35b89bf02b9 0x19fc09180c102bb 0x51c2db85f90d5e)) (q (w 0x3121cac06d0ba2 0xb6c25a8293092e 0x28a1cbc06f05b2 0x2440788023092a) (w 0x1c0c08f81e9069a 0xb9c38e84ef0dde 0x5741cbc06f072e 0x51c2db85d1072a)))) (q (q (q (w 0x19a434d86bb01b6 0x19fc35785f90d5a 0x1dc03681bd0246 0x1d7c13e4077867a) (w 0x271206dc2a50452 0x324261415d9206 0x12ec16187a0837b 0x130c16181e6867b)) (q (w 0x11e4267857f0402 0x19c064860f0976 0x18e21ecc3df072b 0x220c1cac3d9072a) (w 0x10464a9812307b3 0x174c03b806d1172 0x104603b806d0822 0x196405183f90fb5))) (q (q (w 0x5fc0c08281092e 0x192c2f4875d0dee 0x1edc32c417f8caa 0x7ec17089390302) (w 0xb6c1a7865d02fe 0x1264064834d05b2 0x183c37785270972 0xe2c3ea417f80de)) (q (w 0xa0c24b80a3077e 0x1c7417281fd03fe 0x1bbc277852702fe 0x1bc064860f069a) (w 0x17a432586550b5e 0x5fe316864f0b8e 0x1f62141c4790d49 0x1b82161c2c30582)))))) (q (q (q (q (q (w 0x104e18c87311302 0x104c36f87b70dad 0x80c14085bb01e6 0xb0c38e82e503f6) (w 0x11e423b86ef09de 0x324141806f0c1e 0x176c478861a8827 0x22ca247c1fb0406)) (q (w 0x11e432044138826 0x5fe0bf8413098f 0x14160a3806d0246 0x141431c84130ca5) (w 0x10440a3806d0246 0x10d2209c07712a6 0x146423088510132 0x12e40fe81ff0df6))) (q (q (w 0xa2c30786f710b2 0x193c330806f071e 0xa2c37145058192 0x11e437784ef05ca) (w 0x43c037860f0586 0x25643bd42c38a0a 0x194c03788590f46 0x324161869d097a)) (q (w 0x14ee24b80a28587 0xefc149829103fa 0x13bc29382e505ce 0x3cc1a6811f0dde) (w 0x1ce42d6806f05ae 0x18e431a862d0c8e 0xb0c31d85e50c62 0x10440a388c312a6)))) (q (q (q (w 0x1dc03681230826 0x192423c86728587 0xb0e03b82c30823 0x104e03b88810ad5) (w 0x134424e85710fa9 0xe2c1c6806f03d2 0x6640058418871b 0xe340fd82030cba)) (q (w 0x23740be81ad0cae 0x11bc26489b708a6 0x1d8c036838908e2 0x195432585e90552) (w 0x15c406283be8333 0x139a062c49d0a56 0x7a416c82db033e 0x134427a82e705d2))) (q (q (w 0x19640be83e0871b 0x26dc1f783f911ba 0xf8615484710992 0xfbc22083c10cb1) (w 0x11344958361128a 0xc3c32f43618ec6 0xe7413e817d06c2 0x80c32e83e101ba)) (q (w 0x6640628535071a 0x116c133812301a6 0x195432585e90552 0x171c03781470b5e) (w 0x254c209864f00da 0x268a187c2c300ee 0x54c1dc84770c46 0x10544044153861e))))) (q (q (q (q (w 0x108c1ce839b0d4e 0x1da423b86a90992 0x16d416b82e709e6 0xd8615487630cfa) (w 0x11341d083b513ad 0x11dc3ab86230992 0x1d8c1b0806f0bc2 0x1bc14143618552)) (q (w 0xf862c683be8783 0x113437783890a4e 0x16f4372811f0992 0x11341c483e08827) (w 0x1b8415481230992 0x16ea1f0c6ef0a4e 0xf84211c11f01e6 0x51c1e0847708f2))) (q (q (w 0xb0c036812302a6 0x54e18788b3061e 0x194c187c4790d85 0x54e03b815307c3) (w 0x1bcc27782c912ad 0xc8c04942c985ce 0xc8e24a85150146 0xefa24ac70b1319)) (q (w 0x9f405180b70e0a 0xa04149817d092e 0xba40f482d905b6 0xb843b744e785ce) (w 0xe3c03780c50aa2 0x125429744f383f6 0x203c24b80a3077e 0x197427982e50522)))) (q (q (q (w 0x139c10181fd03fe 0x16bc06284f509a2 0x1bc1a6860d028e 0x192c32a864f071e) (w 0x254c09186610bd2 0xcf4162811e892b 0x48c1648067067b 0x11e42bf451580ce)) (q (w 0x125428a82010a8f 0x1dc03682c302a6 0x16d4037833c8a2b 0x11dc191455185ae) (w 0x1f443de83ad0186 0x17d434f85b5071e 0x1bc03486ab0cf6 0x1bbc28b82c900d6))) (q (q (w 0x1a62a882e709de 0xb5c191c4790b75 0x154623c86e285af 0x144428082f30125) (w 0x1172049c805101e 0xb2a1e6c3cd0796 0x24c0ac815b01e6 0xd342dd83ad079a)) (q (w 0xefc14883410d4a 0x1464277852705ca 0x12e437784dd0df6 0x11e4211838f096e) (w 0xb5c1e0855108ee 0x125428a814700d2 0x1dc4a9806d0246 0x1dc1f081530586))))))) (q (q (q (q (q (q (w 0x1dc20880771186 0x5f4140827c80d3 0x133c27781e905d2 0x178203bc4bb0dde) (w 0x24e0318201026e 0x183c25d84cf0e19 0x80403381370c6a 0x1d940b341478ae6)) (q (w 0x51c0a9c7c90552 0x51e036869b0202 0x28c280838b077d 0x125c0b4835706b2) (w 0x149c16c82db050e 0x32437784c3114e 0x15cc2da86350c1e 0x19ec2fa869f00ce))) (q (q (w 0x51c03681370d36 0xd640d1803482b3 0x31c245807f0946 0x12d4077810d01e2) (w 0x129424e811f0242 0x139a01ac38d0126 0x12ec37784cf09de 0xe3c1ac80a30ae2)) (q (w 0xaa401a407f881e 0x1a6c13380d308b6 0x80434f85f50cf6 0x1aaa01ac13700da) (w 0x1dcc297803500fe 0x19c2b985b50402 0x1a6c33d85f50d3e 0x4dc036814702b2)))) (q (q (q (w 0xb3c47e8924806b 0x1fc3fe854880ff 0x120c31180938e3e 0x73c16e410d8fca) (w 0x56611e82e2828f 0x4041dc896502cd 0x68e37c87de82b7 0x73e1d1862313b1)) (q (w 0x106c1a384150101 0x13241ce839b1012 0x17c350867d13b2 0x2762040c069006a) (w 0x8b40e78993111e 0x5cc49340818102 0x1a8433e81d5137e 0x80c0e7870c850f))) (q (q (w 0x12ec26782870d4e 0x1a6c09b80810c1e 0x20603680350c6a 0x1a6c04087c9021d) (w 0x7141694081826e 0x15e02b8116821f 0x3a4072837b0139 0xdc06687f3038b)) (q (w 0x73e0d98088806f 0x1f24168823f02cd 0xaa419941678202 0xde06683c3006e) (w 0xb0e08281030bed 0x276412089cd0fd1 0xd404082870d4e 0xa1e01a80810106))))) (q (q (q (q (w 0xa9414d80b5124d 0xdc16182870552 0x1a401a808102ce 0x5a01ac13700da) (w 0x1f641ef403786a2 0x191c0de85848103 0xa2c42c4167826e 0xee43f2849a837b)) (q (w 0x1b62143c1010f92 0x6040dc8401080e 0x1e740f542cb82fa 0x1c340fd82030596) (w 0x12e425d8499099e 0xb2e09b80c90c1e 0x1bbc08f80450919 0xb9c06380c309de))) (q (q (w 0xcce09b86f30e3a 0x15bc2b18521002d 0x4841a88091018e 0x1344272849d023e) (w 0x1bcc0f38255052e 0x99c0378137096a 0xd1e0fd84b2852f 0x4320a9c153050d)) (q (w 0x20437942878746 0x1522040c06f026e 0x4341d584d7132a 0x80416f85690fb2) (w 0x8c40dd808103f6 0x1b409b82d105a6 0x4c3eb437b8ec6 0xa1c1bd438b8012)))) (q (q (q (w 0x120c124846686f7 0x5c41d181030c46 0x8c40dd808087bf 0xd1c040c2d105a6) (w 0xd1e036837b07be 0x8c410088590ad1 0xa1c09b82d1096a 0x1bc1a38281056e)) (q (w 0xd1e01a889500da 0x10621bdc3df050d 0x223c124833b002a 0xf7e16885491326) (w 0x4341d583b309ae 0x1f6438e81fb0406 0x1d8c03781370192 0xb4c0dd82d10462))) (q (q (w 0x74c1a783de8803 0x179a1efc2d30a8a 0x75411d800b0022 0x100408683b307be) (w 0x6e211dc2d10ec6 0x7ec101817d1336 0x314268838d03d6 0x18c42d689bb0712)) (q (w 0xe4165863b0bca 0x4dc069817102de 0x6ec168845b00de 0x1b41bd823b05a6) (w 0x6e61a38153006a 0x18f408683b307bd 0x1bc168823110b2 0xa0415782b7050e)))))) (q (q (q (q (q (w 0xd403681370372 0x1522086c347112e 0x23dc17181b984c2 0x1cb403684810872) (w 0x4dc4c2816683d7 0x1b4c305853a82cf 0x66c1718231037a 0xb6416d81eb02de)) (q (w 0x3241a6838702ce 0x13bc25c85190746 0x1bbc29388e51342 0x1b403780ed023e) (w 0x78a0f5c7d3026e 0x1b4027853f0eda 0x13c3c041e3826e 0x191c1df84b1072e))) (q (q (w 0x179431885ad0e72 0x149c0f581e30c76 0x4dc076811f0dde 0x54c01a806d00de) (w 0x13cc2c241eb821a 0x80416f85630af2 0xe1c386816711ca 0x1bbc28c84cf09de)) (q (w 0x32430784b90976 0x59e036806f026e 0x59c2b482010101 0x1e0429f408180da) (w 0x314268804f0e1a 0x179431885ad0e72 0x7ac04081e30c76 0xd4036806f026e)))) (q (q (q (w 0x2252027c10d02a6 0x4dc086804f0082 0xe32020c153006a 0x5c0aa84ed0402) (w 0x940e2404f8a4a 0x20606687f304fa 0x41408f849d009d 0x1f2a027c13701da)) (q (w 0x44073410d821e 0x80416f8017080e 0x34c0cd829703f6 0x1d8c3b2845b00da) (w 0x1d9408640e78552 0xb4c0dd80e6821b 0x774120810d1206 0xaa43b1813700da))) (q (q (w 0x1b403780d3009e 0x1d9422d8267006a 0x54c02082a90102 0x414184404f80d2) (w 0x5ca073c765074e 0x264c48181c90022 0x1d8c169877d06ca 0x4dc03682a903ba)) (q (w 0xaa4040804f01ce 0x1040a9803500d2 0x2040418036809f 0x1fa01bc103020a) (w 0xa6c241827104e6 0xe8c3968037054a 0xde036813700d2 0xfc29784bf01c9))))) (q (q (q (q (w 0xecc39b89a1013a 0x4402984590756 0xb4c1a1871f0392 0x77411b80b500de) (w 0x15fa01fc13700da 0xfa029c58308ea 0x31427a403f8106 0xa9414d83428107)) (q (w 0x1a40278037007e 0xde0208153006a 0xd442ba81731291 0x77411b810f09aa) (w 0x1d940408721020a 0x1a0435881370552 0x80c47b86b6807f 0x3341e1807702ba))) (q (q (w 0x414081811f0e42 0x1ac409b80ed0746 0x4dc1cb80c0809f 0x4dc1b681dc80ef) (w 0x25e2027c06f009e 0x1adc2ba804f137e 0x1aec03b82030402 0x1abc2fc85b7007e)) (q (w 0x54c02080370cfe 0xd60368069006a 0xe6c01d845708dd 0xef4240403791be) (w 0xde1578455006e 0x102c074800901a1 0x11bc22983150076 0x1aa201dc39b08e2)))) (q (q (q (w 0xe9c123871b08ee 0xea01fc64f01f6 0x45408b80af00b2 0xdc01f8057045a) (w 0x1a8433e83b9072a 0x4dc03680690c9e 0x11c201fc03512a6 0x20cc3e54041880e)) (q (w 0x2c17f8011002a 0x4dc1ec404f8602 0x120c20b86cc80ef 0x30620a86cc813b) (w 0xadc32b847710c5 0x2744ef80c10076 0x3ec1d382470e36 0xee4396804f006e))) (q (q (w 0x37c0e78900813b 0x34649584c90e8a 0xedc06880c113bd 0xdc123803b00b2) (w 0xee1dc80570e5a 0xe402c839b01d5 0xec05780130226 0xee402b872d006e)) (q (w 0x1d1411985068073 0x3c00480c90f66 0x151448080130a92 0xe414082b70cae) (w 0x1dc01b809d00ae 0x1bc02783b90e5a 0x4dc0368069007e 0x1f7201cc03512a6)))))))) (q (q (q (q (q (q (q (w 0x1d8c4bf840b0a92 0x2c4072403b8552 0x1f7413b80e8807f 0x114c18a897f066e) (w 0x1d8c1cd847108de 0xef442240578552 0x11bc01d837480b3 0x1d8c1cd89b708e2)) (q (w 0x6b446e403b8552 0x12203bc4710992 0x240af40498162 0x132403b88dd001e) (w 0x152440940778ec6 0x92c0d6892a813b 0x44c06c827b04fa 0x2741e1816b00aa))) (q (q (w 0xef4154876300ee 0x9f40d580e480ab 0x15405780cb0026 0x15c1dd88dc80ab) (w 0x1d8c0ba816f00b2 0x9401f40578552 0x3341e1827d0012 0x1660b187ec807f)) (q (w 0x15203bc0ff01f6 0x12202ac2a90ec6 0xfc03b8055006e 0xaa43b180570076) (w 0x11e429840378772 0x2c00880150bd6 0xd40348039006e 0x4dc0bf806c806f)))) (q (q (q (w 0xe601b803512a6 0x23c401d83b50c01 0xec00888f28077 0xe340fd82030cba) (w 0x16bc0378199018a 0x17a432586550c9e 0x99c22d813701a6 0x4dc209403f80da)) (q (w 0x1a4401d40498406 0xf0423b84790092 0x20401f836103f6 0x1a401b80390552) (w 0xd44a9813700da 0x4dc282862c806f 0xb944ae87288073 0x11e4371828b0f46))) (q (q (w 0xe426381370192 0xba201cc95300da 0x6e4240403b8f12 0x127c2738146807f) (w 0x195a024c13709ee 0x10b432f822908a2 0x117432d83ef08ea 0x15ac32e84170892)) (q (w 0xd441a784830902 0x14bc2a983bf0756 0xec14882930092 0x195432585e9026e) (w 0x20c173404980de 0xd341c780490666 0x192c32a813700de 0x182406d40498bd2))))) (q (q (q (q (w 0x105c2a986570e16 0x93412c848308c2 0xb842d782dd0772 0x192c2f4813709e6) (w 0x7f41c7806f0caa 0x15ac101865d03fe 0x1c8c24940558402 0x2dc06380c304fa)) (q (w 0x127c385811f0242 0xfbc1b7845c80af 0xefc1a5842d0a02 0x203c02b852f0aa6) (w 0xd341c782810522 0x1de0fd813700de 0xb9427886fb0edd 0x80c32e805500ee))) (q (q (w 0x19841c7804903f6 0x17a432586550c9e 0x4dc19e4049826e 0x1b42a8804880ab) (w 0x1bc02a82c880ef 0x15609b806d0506 0x2061a5836f09f9 0xb142248701023d)) (q (w 0xb5c17083b90902 0x20e037838f026e 0xdbc1c083190fe9 0xd2c05183b106d2) (w 0x147c2978553077e 0x125c27f80570a6e 0xa04148880f0982 0x7fc0fe8203071e)))) (q (q (q (w 0x15e09b806f069a 0x14ac0628081077d 0x15c172872709ea 0x4dc037834d071e) (w 0x11e4301868f0d96 0x1dc02a82830106 0x254c01b80390092 0x58201ac06d006a)) (q (w 0xde16787410fe6 0x5c411b829b0fb9 0x12615282d48073 0x40c0dd862310fd) (w 0x15638681e70746 0x80c362885d0855 0x1afc0ea805503f6 0x26fc0e440558d0a))) (q (q (w 0x8c43628741059e 0x1e0c0de87110aee 0x1b402a86c9097a 0x1bbc27784bb099e) (w 0x1bc01a86390c1e 0x22a401b405580da 0x15da02bc6850eca 0x80c10086c5137e)) (q (w 0xa9414d84b508d2 0xd402a80570502 0x1ab434e806d00de 0x56c3e44055806a) (w 0x15409485b900d2 0xd601a83e1006a 0x38a02ac61f0b81 0x40c31184830492)))))) (q (q (q (q (q (w 0x3c0e440578746 0x223c4e7889112be 0x1de38f81d5089a 0x75403b805705a5) (w 0xea02bc5cd0e3e 0xe3c14585a7027e 0x22d201dc5df0f92 0xec2e785d900ae)) (q (w 0xee01a85c50ba2 0x15e09f81450abd 0x197203bc83d0f19 0xec2e34081869e) (w 0x90445a403b806a 0x2be47e88228107 0x176445a82410865 0xf240ca81648163))) (q (q (w 0x171c01a80b08183 0x217a01dc0350076 0x177c2e7804b0f92 0x7ec24788f10e96) (w 0x158410185db0baa 0x102025c5d10402 0x12c2e34041856e 0x12e01a806d0076)) (q (w 0x23c42ec808305c5 0x80c0fd85c70bb6 0xd4036803b0096 0x18d414586aa8077) (w 0x21c023805c8097 0x193a023c42b0112 0x4c291405d8102 0x22ca041c00f0012)))) (q (q (q (w 0x174a01dc03b006a 0x15201ac03b006a 0x138201dc84d07f2 0x1104137835d121a) (w 0x1563a2844d0462 0x16c41c2812b0e5d 0x15433c87c9071e 0x199c43080c910f2)) (q (w 0x11d432486770cd2 0x172433983c908f2 0x19ac30986710302 0x15b202ac0350c5e) (w 0x105c1a8842b0446 0x199401d80548113 0xee01a86670cd6 0x251405382b710e5))) (q (q (w 0x2134337866503aa 0xf1c22684790c92 0x19cc02a866b0076 0x21a01dc0350cce) (w 0x2104012817d12e6 0xd442b6819707da 0x14642678385062e 0x4ac30784b90976)) (q (w 0x11e432487c90b62 0x32430988610cce 0x19a41c7862f0b92 0x9a2012c66b0cf2) (w 0x14dc1af83f70132 0xc1426282570a26 0xefc1a7834b075a 0x126428c85270706))))) (q (q (q (q (w 0x183c25c86ef0df6 0x1f242d8812b069a 0xf1c21884790c92 0x19a4064838f004a) (w 0x19b4034803b0cf2 0x1724317866b0cc6 0x199c339805507ae 0x9601a861310c2)) (q (w 0xb3c01dc23104dd 0x1a60be887c80ab 0x1922043c8610c25 0x11d433b84790f82) (w 0xd41e48673004a 0x4ac0248872814f 0x1f241d385b1016a 0x192401c82410f62))) (q (q (w 0x19dc04385c908f2 0x941e4866b08ea 0xd43098673014e 0x12609585b08073) (w 0x19aa043c0350a9d 0x212433a40a78112 0x63405388728163 0x29e13d827d0472)) (q (w 0x13a423c88310c91 0x2c205ac9410196 0x9404380b5014e 0xd433386730072) (w 0x192412080ae8073 0xa6c439854f08f2 0x19cc0128039054a 0x22433a4025806a)))) (q (q (q (w 0xe64398035869e 0x2492043c14d0f09 0x21c176408983a6 0x197c23c86e0810f) (w 0x46404340a78626 0x20bc1694087804a 0x2be1d583a3077e 0x1c7c31082270a91)) (q (w 0x12040ed82e304c2 0x143c1c780af0906 0x48c0a6806703ca 0x29c17582ed03f6) (w 0x27840368025010e 0x29c049878c810f 0x21c15a82b10556 0x4643714087804a))) (q (q (w 0x1d3c49640938dbe 0x2be17682b10556 0x2c644584790c19 0x2c405ac2830c9d) (w 0x24b2057c0af029a 0x11e404040c38bde 0x31605a8081917e 0x1e12057c025015e)) (q (w 0x154433040c7843e 0x4ac09a855e81a3 0x3660ba889081a7 0xbbc2ff874f018d) (w 0x152417140c785da 0x37e113822101b7 0x17fa071c22102b2 0x1c7c07182eb11e2))))))) (q (q (q (q (q (q (w 0x1c7c03f882281c7 0x534071878480ff 0x940578087018e 0x396263862c818f) (w 0x884073c81b08d1 0x212a074c2ef044e 0x11e432940eb843e 0x3fe06383e081f7)) (q (w 0x1b1417680eb0bfd 0x31c01282ef01d2 0x38c44940e981fe 0x53406380ff010e) (w 0x272043c02501d2 0x1202009c17b0026 0x158204ec451113a 0xbb2063c0d3104a))) (q (q (w 0xb8a069c2a1029a 0x1c7c11080df046e 0xa8417540df85d6 0x21c15080de81c7) (w 0x1e12057c0af004a 0x9404380af01a6 0x89c4858468815f 0x11e432980e30442)) (q (w 0x34e36186bf004a 0x94178814d1095 0x204410f80e681c7 0x1b140718835029a) (w 0xa84057869d01a6 0x1ef2012c025010e 0x49c2dc40878256 0x1fcc065815e815f)))) (q (q (q (w 0x140a069c27b04f2 0x5f416185e31142 0x1fcc1688741016e 0x2242071c27b04f2) (w 0xde424040e788a2 0x4dc098859281d3 0x1c7c47b803e81d7 0x4dc0a18588807f)) (q (w 0x157410f858a81ff 0x161a086c1350262 0x169a087c1310256 0x43e08785890272) (w 0xbb4175822b029d 0x45638f80128227 0x193a041c6cf0105 0xd3c352411788f2))) (q (q (w 0x2dc4508116824f 0x1d8413c827b02fa 0x22441ea801304c2 0x45e17581fb03c2) (w 0x49c32e84770dc9 0x9ec47a80e2824f 0x49c17581fb121e 0x45c08a8179013a)) (q (w 0xbac0a7821f044a 0x784012811305da 0x197423c86de81c7 0x49e11088f0822f) (w 0xcea09cc0c5125a 0xe8c120803f13b6 0xa7c09c834300fe 0xfe07182990546))))) (q (q (q (q (w 0x38e2cb83990d55 0xa6403f82411175 0x176a09cc8c3053e 0x173c012811311d6) (w 0x43c0f0803f0272 0x30a01fc1e1004a 0x24b2061c7850296 0x1f2424180c3082e)) (q (w 0x2072061c1e10772 0x49c3c241138296 0xa8c14f80c28273 0x7a2061c03f0532) (w 0x51624f870b1306 0xd442c283990ab9 0x29a071c3bf01c6 0xeac240845101be))) (q (q (w 0x8bc08c811501c6 0x14bc09c81e1004a 0x37e17582ed0296 0x51406f82270f09) (w 0xbac0a581fb00ce 0x19e01f80c305da 0xbbc14c829f0219 0x94033812305da)) (q (w 0x52c45b406783c2 0x173c01f80c305da 0xd3c3c9403f80ce 0x30e0d781b500cf) (w 0x30c01c82631275 0x199a01cc03f0cce 0x19a2061c03f006a 0xb405340df9366)))) (q (q (q (w 0xefc1d5848108a2 0x186433c402d8cca 0x149c01683890732 0x164c33380df0dde) (w 0x9401f85c901d6 0x37a01cc03903c2 0xd9c27e40e38e16 0x19c3a58409062a)) (q (w 0xd3433a856d0452 0xefc1a5834f06a2 0x19b4331866f0cce 0x942e480eb0cca) (w 0x4341c88668821b 0xe443980e30a5e 0x164c33381070186 0x9401f85c901d6))) (q (q (w 0x149c016403983c2 0x164c07580df0dde 0x172433381e1004a 0xa7430c402d807e) (w 0xe241cc86790187 0x9401f8593005a 0x6dc023402d83c2 0x19d42b6822900ce)) (q (w 0xb4439834f06a2 0x199c01c8151006a 0xb60f08025007e 0xe2a01ac925059d) (w 0x41af40398af6 0x4d40a085888003 0x1584098855c808f 0x5d447d4047808e)))))) (q (q (w 0x37e01387a680cf 0x1b5a071c06f109d 0x2412086c65908f2 0x456007817b0012) (w 0x240a09cc7491121 0xbac13d827d034e 0x76c11741418e3e 0x164423c85a0828b)) (q (w 0x6340d983e8828f 0x54e0a687ce82a3 0x1ad20aac4750b45 0x99c3ca415b91a6) (w 0x19e08c806682bb 0x25aa050c0a111e9 0x75c492415f91ce 0xd62a4803482c7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,8412544060560386654376),(11,657604719695413264),(18,1425561),(22,100611824025647),(26,1026923531458674856),(27,7158178974896976445586),(28,810742502202146832),(29,1396214294466838550),(30,7822338328240803946633),(31,106115153797167),(32,1121528812863299737),(35,83572548182049),(36,7084252339176946802719),(37,1116992768381034553),(38,7158178970498392998043),(39,13087752374),(41,16241524752),(42,11437823592292419944470),(43,702640713217089569),(44,7158165463545855164550),(45,10551785325185745502233),(46,131953878376506),(51,133057081778349),(52,127008760193063),(54,1425454),(59,136355684122803),(63,102816418250920),(64,131953878376527),(65,1080962878159519856),(66,106114617442449),(67,10551974491763392094230),(68,1026919682966642856),(73,106110926061674),(74,282270278373146871828672757766),(78,16308953269),(80,12550594707),(81,123314123386407213708361757),(82,134156727574675),(83,1982650),(87,702614320642777105),(88,102264245854287),(90,1523790),(96,1022417731935420554),(97,136903694672053),(98,16107651169),(99,85771571437601),(104,16644522104),(105,7158165463548002771082),(108,16376529077),(109,8412557569709598671016),(111,8965959893569615552647),(112,134156727574706),(113,255042247670909137507758366745),(114,12483739702),(115,133606770385068),(116,136905573728408),(117,864774697848676383),(123,34457485285851971472023562),(125,12483125344),(126,102816082534539),(127,83569393803297),(134,15436562534),(135,85772108308513),(137,106114483200145),(138,1026919682631073959),(139,16107651184),(140,16712081601),(147,16174817453),(150,79167052046361),(156,16376529073),(160,7121285486749557293206),(162,8855504605810728960144),(163,12483493912),(168,1040455771018895529),(169,869295894494912657),(170,133051108384792),(172,1094477525936357548),(173,10201415769),(174,83568722632727),(175,1085489020795371696),(176,873792345753075846),(177,1067478468093370536),(178,124804368777350),(180,14905419600110310195234),(181,873791246241448070),(182,873793445264703622),(189,107214464712872),(193,10847144907794660253702),(195,792729753027199111),(209,86445095986418119482802207),(216,6899915550115562381485),(223,1693481561117065272),(228,95669055742090),(229,6862981525173181964454),(242,1982550),(247,8412584591307564245163),(278,1121498023584800846),(282,11289920815357093109778),(292,1089971177462849682),(303,1022413884181561479),(369,102816284000428),(386,14794739153262386675778),(391,786491),(397,12027736546106405347334),(399,13423403142),(401,10469466140),(415,13691871370),(431,1522279351851835410),(444,1121530462466408600),(446,1876083),(451,188022327369750),(461,9187505488733100589209),(463,842269349196734606),(481,100616656593031),(482,1117027414004367540),(483,1982691),(484,1884387),(486,206716307021912),(488,16711983320),(496,1523808),(507,13282160193960348811304),(509,132506654941360),(518,75264635363083714307678358),(520,12886425664),(526,131957301805228),(528,1042470036902331519248535846944),(538,4316799350066922192914),(542,133605830910133),(549,1675403390463148084),(564,98967590600800),(579,14351864145614343323654),(580,1860017436120989718),(581,14499438098204019736582),(582,163425615864559321056148537350),(584,2312442300355490579888528234397714),(585,14942159955973048975366),(588,3449143),(590,3514655),(591,3547439),(592,4464580488031405129753),(597,3449113),(598,3514649),(599,3547417),(606,1116998272918749241),(608,14499591230488700059682),(612,136905506881720),(614,1117024658647875681),(615,3481903),(617,1544801200426909752),(618,98967590600790),(620,3055923),(621,1116998270905163831),(625,3547447),(628,864771402066083904),(629,106115221545129),(635,3547457),(636,3187015),(637,2028448957264014187361744988487686),(640,14942313105852063088706),(641,80273610948638),(643,1089951383434608754),(645,3481935),(646,3514703),(648,3187027),(651,3383639),(652,3449175),(654,3514711),(661,3514721),(662,1116972981198831736),(665,3481959),(670,3579060201952221806617),(672,80273610948704),(673,8412557571358866112680),(674,819754099772031030),(675,9664159760),(676,1026919683100868776),(678,36574286124867380446691360),(679,16241918016),(682,1094477526137757862),(683,1950089428668399638),(684,614091105973948924137363071015),(685,26296202859679909463449626),(691,16376537261),(710,1998941),(718,98967590600810),(722,16644243545),(724,72846488039968136470396960),(725,918845936964616346),(729,12618009843415447429145),(737,9187505490382368080066),(753,783706608773414958),(755,819735405792378934),(757,837749804301860922),(759,120959232483488),(760,8597223194669492920498),(761,133605428453563),(765,14315123807345938333762),(767,869297544836251801),(768,16175038669),(770,133603213631642),(771,26599578134303431016529945),(775,10551929453568162258958),(776,134155721048258),(779,9187577555125043757250),(781,136905372303390),(782,131957301805225),(784,1117025764602445996),(785,16712098012),(786,8965991420965225054342),(787,16926990841650492131713038),(789,12550815901),(806,100065758928919),(835,36573216146123571549315086),(836,1693474414291255352),(842,1855604000876593208),(885,1544855626588028984),(886,136355548954721),(887,3383583),(888,1445673074652528654),(890,1950094376537817120),(891,19647110820264355939139598),(892,12550815771),(893,3449209),(894,2271889873848535090615370251567138),(895,36574286156377732283760672),(899,13872496542762075086873),(900,106114617548960),(901,3547423),(903,828762948495417479),(904,11806425149669892284448),(905,14206428078128464511811598),(906,12886081569),(907,8965991420966902775942),(908,16375980203),(909,136905506832562),(911,229),(912,80273610948694),(914,3383607),(915,36574286084320138514333728),(917,1292563883072208918),(920,26599578080272879938953242),(921,1116998272918667321),(922,1040432131183337622),(923,125359158264002),(924,136351656386614),(925,869297544769192109),(926,133606032556210),(927,16309330098),(928,12550815883),(929,132504104665263),(930,136905506963634),(931,136905507012824),(934,1085494517078286505),(935,132504104575136),(936,26599578080260235488075790),(937,1044962120432017583),(938,1040432130981970062),(940,15503745190),(941,842269899086766219),(942,14508844000472858901004302),(945,16711983288),(946,842274297670213779),(947,132505715417264),(949,136904768413877),(952,9150454355355390812312),(954,132503567728809),(955,12549775403),(956,102816753819802),(959,2028404384168011861222355525255174),(962,16107307105),(963,1116999922856960055),(965,11807001702232020680736),(966,136355684122804),(967,282280555201983913344918634514),(968,1693488158186602552),(971,1080969468987310097),(972,1116998273120706712),(973,13872496542762007986201),(975,7084382990303103352984),(978,9150454355355659141272),(979,1094477526070509718),(980,12986944727638752886809),(981,136905573990569),(982,26599578134303431016529942),(983,10551929440923711389721),(984,1094498968359362743),(985,16926990841650492131688462),(986,86749319432977109074837529),(987,136905372786864),(988,931027632500050764523907579929),(989,134702725243050),(990,10551803340134145040406),(991,102816082509963),(993,1080963971429089297),(994,1396214294534086678),(995,16926990841650492131721238),(996,136351992627357),(997,133050705985670),(998,1085494518957400233),(1001,819734303528837174),(1007,10551929453568162258970),(1008,289712427268365160154757873716),(1009,1121523315976634537),(1010,16711909557),(1011,1121530463808970968),(1013,11437373169657520209951),(1015,136905372827879),(1016,10551893412126692425745),(1017,101167352135815),(1019,1116992773347090489),(1020,133605830860978),(1021,106114617417873),(1023,1089973926376145066),(1024,842273746773524627),(1025,1121523865061089449),(1027,133605830877331),(1028,9187573053174482272450),(1029,16711983256),(1030,990907380433895562),(1034,792729752825897095),(1035,1585388571379564576),(1036,133603213615274),(1038,106114483224721),(1039,133603213394067),(1040,73450582312183234219262006),(1041,15839223986),(1044,1103514961828012178),(1045,571996609764109550677930729494),(1046,16174669997),(1049,8966135548799832473746),(1051,16616688737389691836617105506075492358),(1052,8523269561548874842287),(1053,4624869764775942602002249773301894),(1055,132504104665261),(1057,1035927976296177703),(1059,136905372827849),(1062,1080969470195392576),(1063,255042247670909129261354000398),(1064,12617969311018801094687),(1065,106115020071065),(1066,925782),(1067,1121530463204548777),(1068,26296202859679909463449614),(1069,16106922014),(1072,105557411618831),(1074,8412584591307564245134),(1075,132506721837201),(1076,8412526042313250930856),(1077,1080944184179867745),(1078,873801143859667114),(1079,873801143859667117),(1080,98967590600734),(1081,864790096045736000),(1082,824256600088977543),(1083,127008760971398),(1084,1035933472713662528),(1085,101716571013289),(1090,102816753819818),(1091,792729753027223687),(1092,7158178969947227742342),(1094,1116971880478941263),(1095,16712098028),(1096,16376529068),(1100,56523923687580200839815198),(1101,96768768532615),(1103,7158165463547868733606),(1104,23878056036510077672480790),(1105,130303873360038),(1106,102266997956777),(1109,1121528814205984944),(1111,842274847291981996),(1112,9187564044325960261826),(1115,79171347406878),(1117,1982494),(1118,136902151110825),(1119,131948509667407),(1120,132506721837225),(1121,1523742),(1123,1117024664621260968),(1124,9150422813659485626426),(1125,9150404799260976144438),(1126,74959009283906837427200087),(1128,132506721837229),(1129,83569997979735),(1130,1089954680358510679),(1131,106115221545133),(1132,96768768655499),(1136,106114214731921),(1137,106115154485424),(1139,16175112368),(1140,101167351849095),(1142,1116991675178483832),(1147,16175038637),(1151,133057014268018),(1152,124806650757288),(1153,8412557571359201657000),(1155,8412526040113757872262),(1156,123615100178952994481725446),(1159,68915893003520062491336849),(1160,133603213631658),(1161,1094477526137757831),(1163,824254950485901447),(1164,1040432681274720431),(1165,95669055742099),(1166,132506654736553),(1167,132506654875817),(1168,56630687883294),(1169,824254950418882710),(1170,1026919682631098536),(1171,98967590600782),(1172,1035927975088218151),(1173,136905507012792),(1174,102266662387880),(1175,12987597757831394820128),(1176,1089970077414260850),(1177,9150620988537844391975),(1178,12322780866295170981919),(1179,6442901527),(1180,11437373169657520111647),(1182,1099011913835569335),(1183,1067480117562171565),(1187,1085466478122491990),(1189,1179734),(1190,96768768655375),(1192,1085473625216540847),(1193,1523798),(1194,134156727853234),(1197,72846525415409622397092009),(1200,9150404794861318774800),(1201,75264598415572713063514265),(1203,1121526614914212056),(1204,14765465781),(1206,136902151151776),(1208,1801504180029521972),(1210,100065759379479),(1211,1292559484488859662),(1213,133605830877365),(1214,136905305268396),(1219,828762948562706567),(1221,55012581810496695578968118),(1223,102816283967627),(1228,14508844000472858901004305),(1230,14564253839),(1231,12987052816778924843040),(1233,133050571571297),(1235,1121523314097201318),(1236,14832591026),(1237,26296534923593984359268377),(1239,450656116691009473866453155854),(1240,10551893420373096783894),(1241,86441406191725022686732313),(1242,824254950418817166),(1247,16174653585),(1249,289712426013869455805281026054),(1251,1062956177238188213),(1255,134156324921517),(1257,990902980709662867),(1260,1982542),(1264,1982560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082397,get4 s2082397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194a0b3c1d30391 0x24842eb417388ee 0x63617f844082ff 0x1b1a0cac8c90ca1) (w 0xe1c33f417382e6 0x1ad41c985a0832f 0x19441c786528333 0x6443ac88388337)) (q (w 0x15dc05785d28357 0x4942dc40af818e 0x1b64102857c818f 0x6de0e581f2824b) (w 0x1b9c35b838f0d89 0x66e0cd86608373 0x65406884790331 0x66610982f0832b))) (q (q (w 0x6f6036803f07c1 0x222202cc1c700b1 0x27e0678015013e 0x71613c81ed059d) (w 0x7120e5c1c11249 0x61446c41c59206 0x3ac07f85c8839f 0x7760e3898e83ab)) (q (w 0x1b5a0f1c10305a1 0x5820f5c6db08ea 0x7fe16982d1047e 0x1722100c37d0da1) (w 0x11e434840498092 0x5560aa85a0840b 0x8be1e48807014d 0x12409f81370b4d)))) (q (q (q (w 0x13a409b85028093 0x73e10b81ce8467 0x7ce10b818503e5 0x120211dc7bf03fd) (w 0x21e4333424784c2 0x93623a85828497 0xf6204803d0671 0x15b212bc13710e5)) (q (w 0x15e02b85b1027a 0x7dc0fc81af0395 0x5760ae8974827b 0x11bc3d5879f0885) (w 0xbfc00a88328397 0x136c31742598602 0x166c09685d284d3 0x4dc3394047808e))) (q (q (w 0xa0e2ec82718d86 0x1b0a143c4071005 0xac40cc4291917e 0x16e409485d28333) (w 0x472024c0490cd6 0x8741fd41298e56 0x48c04280468527 0x15f40c08568852f)) (q (w 0x8f40e08548856f 0xb2607e86248587 0xb0e16982c305a1 0x269a165c1931029) (w 0x58416742d58312 0x3f4164871701f2 0x3f605d89b081f3 0x21b2164c1c702c1))))) (q (q (q (q (w 0x1cac4d842d783f6 0x19410586f685b7 0xb7625584f08417 0x17fa16bc2d705d1) (w 0xb7e3a1821b10de 0xb8630280511221 0x24c2184c027122d 0xc040c64313835e)) (q (w 0x19340ae85c4831b 0xcce037875082bb 0x1a6c31a88590b9d 0x175c42c863e866f) (w 0xab443443398d66 0x19409042b38566 0xcf61a786c68677 0x1bda1a1c3c707d9))) (q (q (w 0x1cc4d1434780be 0xc4e0e983128697 0x33a1a6c9770241 0x13ea1b0c005001a) (w 0x3521b2c371011a 0x20da16ec71105ba 0x2440228023033e 0x48408f81e903ce)) (q (w 0x8e12a870b093e 0x1163f781db0f6d 0x13dc174802305cd 0x354046811c8047) (w 0x1bec344408d8172 0xd543f040918972 0xefc1fa836f04b6 0x1bec295846508c2)))) (q (q (q (w 0x1c4416e84f109ea 0x136411a40b9852a 0x240c167411f8896 0x85447f419f8da2) (w 0x21ec0f9889f03cf 0x67e34b819f030a 0xb4c0ed83a30905 0x67e34b819f10da)) (q (w 0xb4418983a312d1 0x85c0f3423584f2 0x1b440f682351206 0x7da0f3c19f0382) (w 0x8fc0c281610696 0x71c34b86d11206 0x7fa0f6c6c70382 0x9fc01385070206))) (q (q (w 0x141a0ffc69703ee 0x7b40ff818f03c6 0x67e0cf81c703ce 0x48c09b82ef0ced) (w 0x67e0cf80a683c7 0x1b6c1e387cd0a85 0x1d443728319082e 0x168c46a80eb069e)) (q (w 0x1b1c012806f007e 0x1b4435486b90bba 0x79e053819f0c52 0x19aa0f6c071073d) (w 0x215c216402d805a 0x3cc2ad41ff880e 0x1061cd8040846b 0x20ea12ac61b0bbd)))))) (q (q (q (q (q (w 0x1ffa12dc00f0012 0xabc239427f910a 0x9a63fb8268855f 0x1f8a16ec967085d) (w 0xb9e2038747078e 0x11541738045124d 0x22c423e40458fce 0x105c350867d08d6)) (q (w 0xb9e14380c3124e 0xb9e173844d13b1 0x11340e585670459 0xf244ec82e70992) (w 0x12c3334045808a 0xe4c05e83828397 0xb9e43281f6845b 0x1c2c37c812f0f5d))) (q (q (w 0xd2e14f84ea8627 0x235c1a581c505d5 0x4c42e841c582f2 0xbb415585990d5a) (w 0x89417743558246 0x48c40e835509aa 0x1ab409b85d086ab 0x17421aac3550cd2)) (q (w 0xd542ba86ad026a 0x12e4377842086ab 0x704106886c86cf 0xb5c02f86f086db) (w 0x224216bc1c1073e 0xe9c2234371889a 0xc4418685c286eb 0x223c13f43118766)))) (q (q (q (w 0x12420edc1d303b6 0x154c27b82e5049e 0x824103843508be 0x8260ba897c840f) (w 0x1bfa0d0c1a10df9 0x10ac21381fb07de 0x89c3ba82ea84ff 0x89e42a86b709aa)) (q (w 0x49e42a81270d6d 0x3821bdc3a50889 0xe1e11e837d88a2 0x254c0f28127044e) (w 0x8f41bd82c2824f 0x1cc4a5422782e2 0x21b40e38721030e 0x29411384d5128e))) (q (q (w 0x29635886810902 0x251c22786b112b5 0x251c215868108a2 0x794052845109aa) (w 0x29642a86b712a6 0x16920c3c35504fd 0x1bec230823d804a 0x113435d844909e2)) (q (w 0x105418a84090f16 0x113c35d8733030e 0xd543408449089a 0x79442a86b70d62) (w 0x9fe05281270cd2 0xefa1bdc3550f15 0x13d429586ad047a 0x1a0418a840906f6))))) (q (q (q (q (w 0xd141d586b106aa 0xecc22d847f0902 0x7fc35d423d8902 0xd14145823c868b) (w 0x19a431b88550d6e 0x29426a827f024e 0x2944a981e502b2 0x1aec3998186814b)) (q (w 0x105c2b3888f0892 0x79442a86b7014a 0x1ee2052c1270cd2 0x222093c4ef0a96) (w 0x56617782ed035e 0x61e1ab83590bf5 0x8f62ee87310c89 0x174a075c0eb0cd5))) (q (q (w 0x10dc1c1427f8fd6 0x12e437d851908c2 0xe4c05d855b00b6 0x71614c81c480b7) (w 0x6c646b820d0361 0x14e0c2855500a5 0x15fc44d87a70499 0x5c04f8800849b)) (q (w 0x21ec0d781c7049a 0x5e0c28053054a 0x14e24087bb0ffd 0x16ca04fc4490a99) (w 0xa24136424d8a2e 0x8442a443458176 0x33e01280ce86ab 0xd5e11f82410f95)))) (q (q (q (w 0x27640aa8065109d 0x11c45d81eb03ca 0x6cc00b84710712 0xf1c0448151136a) (w 0x8dc12089870612 0x1d8c1ab80cd11d2 0x4c4199401784e6 0x23540d9c31902a3)) (q (w 0x1b1c2d186b90c52 0xbc2184c6db0bba 0x4bc07542f1921e 0x3ae0ea859b0ba6) (w 0x11e091804705e2 0x7940aa88d301c5 0x1b423a88bb03d6 0x1d8c02380170612))) (q (q (w 0x9041ab8273019a 0x5c12089d8802f 0xbc13b82410686 0x41411d401786ae) (w 0x1b400b8011000a 0x1411f80ce808f 0x5e02381e1002e 0x11e3b182a91015)) (q (w 0x6c4036803f13c1 0x1f240a740cf8482 0x504487801701c7 0xa7c01282ed05d6) (w 0x8dc38f85490696 0xd6c01c40cf819e 0x7140c280128073 0x150401f85e28283))))))) (q (q (q (q (q (q (w 0x1fcc13d87410142 0x9e439d8141019e 0x1fa01fc71f019e 0xfc067829f0532) (w 0x11fc22880a6807f 0x50646b8012819f 0xa5c0a08281013d 0x33c0a082a10b4a)) (q (w 0xd2c23f84830756 0x1102067c03f0e3e 0x6140db41418742 0xe404141858426) (w 0xe6434821b0432 0x1d0c47182190f09 0xf4c1a580390532 0x105c3c24039819e))) (q (q (w 0x1c4117886a8107 0x75c0c781f50106 0x8344518417127e 0xe601f80cf0072) (w 0x20e01c84170dd9 0x20c21580390dd9 0x8642664083841a 0x23b414c88e30e86)) (q (w 0xe604180390696 0xf8401c82a311ad 0x2742344083807e 0xfc0b980830696) (w 0x9842068038819f 0xa64067827b12a2 0xe601c80ce82e7 0x30c22a80dd01d1)))) (q (q (q (w 0xbb40b982990072 0x11c00940c38532 0x61406180830546 0x4e01f80830072) (w 0x4e009803f0379 0xe60d487791249 0x11e1c880bf0709 0x9f2041c44d0271)) (q (w 0xbc3d34017802e 0xa406f402f8062 0xc6480873c8053 0x5840b282ff0f61) (w 0x28648880a10187 0x22ec0aa88d502a1 0x1b1c4ec80250632 0xbac33b40cf80da))) (q (q (w 0x126413683450502 0x1d7409081fb0972 0x8943dd80da81bb 0x8ac09c821f02ce) (w 0x37e10b893081b7 0x3a649884071181 0x211c216841701bd 0x1a5c1008737080a)) (q (w 0x4641a8804481bf 0xa2437a40458d8e 0xe6c49781550a5e 0x8742c180450712) (w 0x1dac322842d03f6 0x10141da83ab0dc2 0x4fc34b82010e6e 0x153c36383b90b7e))))) (q (q (q (q (w 0x3a2022c0df0232 0x11602287e511ee 0x8f407687bf1019 0x24740f181eb0632) (w 0x1b1c498838f042e 0x23dc1bb81e51176 0x29c1e289d9033e 0x120402286010dd2)) (q (w 0x3a610b891c81bf 0xe3c14580910fbd 0x124322854f027f 0x67c3a181e50d8e) (w 0x3b408082631176 0x37c12382d10902 0x37e02286e9014e 0x160c18c829303d5))) (q (q (w 0x1c2c28b833b070a 0x4ac1df852f0a4e 0x22ec322838f0192 0x1ba44ec819f03ca) (w 0x80439b83ab008a 0xee42df86c70d2e 0x271c3c6404581be 0x37e34b80a703ce)) (q (w 0x79445580cf03d5 0x37e06f804503ce 0x3740f580690ea1 0x574067806f03c6) (w 0x22ec36388d502aa 0x19144ec802503ca 0x11403683c701be 0x1d4403488a081bb)))) (q (q (q (w 0x1bc09880bd03d6 0x1b1c46a8155019e 0x276401281e51176 0x3740fd806d078e) (w 0xcf44ec4045808a 0xa42022c0450dca 0x7aa034c04508ea 0xe1418b831907ce)) (q (w 0x1040aa815b017a 0x8041e38483082a 0x101c02284750d22 0x15fc11482dc8083) (w 0xeac1df83510712 0x11423a8041080e 0x1a4361852f0a3e 0x1a602284750b3a))) (q (q (w 0x15fa067c567117d 0xd44202842f0446 0x1cdc23d834f0dbe 0x105c45f40dd8d22) (w 0x1b0c06780dd0906 0x33e02284750402 0xefc2d08389055d 0x1cdc20286c30f52)) (q (w 0x1f9422a82090756 0x1a4410080cf00d2 0x1a6297804508ea 0x120436183ab133d) (w 0x92067c04508ea 0x1b7c2bf85a110ce 0xd3c1a8829507de 0x154c1c7846108ba)))))) (q (q (q (q (q (w 0x112402284750dc6 0x1b8c29780cf0d86 0x1a406ec04508ea 0x8e037802280d3) (w 0x1c3c436876500b1 0xd4436f857f043a 0x1b41408691069e 0x1b2c301868f0046)) (q (w 0xa2c32082950b42 0x1a427b82e90dc6 0x1b0c053804508ea 0x9e2011c04508ea) (w 0x2dc4d84017802e 0x62c153801680b3 0x116c1a7809280d3 0x2764053882300ee))) (q (q (w 0x37e02284750d86 0x91c12482cd13a5 0x1b0c45f89d882a3 0x16ea0adc04508ea) (w 0xa040aa829700b6 0x1d0c16f80ed0202 0x1a4405382e305a2 0x24c03388bb03ca)) (q (w 0x16e0228475083e 0x9240a8800d067d 0x1d0a029c053048e 0x26c4135806d0502) (w 0x33c297870b09c6 0xee423d85bb0256 0x24c02d823100a6 0x37c0ad841f082a)))) (q (q (q (w 0x32436189d9014e 0x22ec02284750c82 0x155c06e405b83ca 0x3244ec845b0516) (w 0x9c42a781e50c82 0x22ec022847500b6 0x167412e846c80cf 0x19c37181ff080a)) (q (w 0x8c4029873708f6 0x11d434880a70402 0x56c20b8415008a 0x1f94020859c80a7) (w 0x4fc25c86e30a32 0xb4407683a30fbe 0x29c0ad841700a6 0x190436181e513b2))) (q (q (w 0x11d402d82710a9e 0x22fa020c8bb008a 0x208c39b8077108e 0x80402080538906) (w 0x1b0c4ec8691014e 0x14a020c04508ea 0x1b0c4ec86910402 0x14e0228475014e)) (q (w 0x227c13e805900d9 0x7ec21681ad036a 0x1a4406e80230e16 0x9c42a781e513b2) (w 0x22ec0538041007e 0x14c0ad84170b3a 0x1d9a011c04508ea 0xa1c18a8017034e))))) (q (q (q (q (w 0x16740118311054e 0x8040ad8415082e 0x11423a8691014e 0xda00bc0530082) (w 0xb4408183a312d2 0x1a440208017046e 0x5e053804508ea 0x9ec011c2e10141)) (q (w 0x5a01bc0171226 0x231c20e40419222 0x97c3a98485084a 0xa740e483c9044e) (w 0x5d40bc84510ff2 0xbc002803702e2 0x4f2017c0170052 0x7240fb81af0062))) (q (q (w 0xa4002803704ea 0x16020802f002e 0xdc002803f0f31 0xf4c0b14005819a) (w 0x14034888f0053 0x8c0208017005e 0x58c2414005802e 0x10f41d283d51222)) (q (w 0x40c06087b10886 0x1e9c0d48605020a 0x1601b8017000a 0x254c1c7830f0335) (w 0x192c246402388b6 0x10c00c81090bd2 0x23406b80d5058a 0x1c2c25782e50242)))) (q (q (q (w 0x1eb41c1851f09ee 0x1232017c0bd025e 0x10c00c81090bd2 0x23406b80d5058a) (w 0x1c2c257811d0242 0x34423087270aa6 0xbdc2228449089a 0x5c05e802f06ba)) (q (w 0x6600288c3025e 0x140a3841112a6 0x185c1e440318502 0x11343a383d10602) (w 0xc41c481950e8a 0xc600280170026 0x24ac3a285f10791 0xc60188017006f))) (q (q (w 0x254c0ca82950031 0x4c20880d1028e 0xda00cc0050062 0xc600c80170552) (w 0xf2400c89190049 0x9c409b80fa806f 0x151c2b5403f8822 0x7ec1a381f88083)) (q (w 0x32c0b688d90386 0x64439a8875016e 0x1044496803f004a 0xa0415082a50536) (w 0x230c18083c9006e 0x241a01bc0050032 0x45c1f781cf11a2 0xd3c22e80d304f2)))))))) (q (q (q (q (q (q (q (w 0x145c375854b0502 0xbfc22183d50892 0x8c1f084470742 0x9443a803101a2) (w 0xdc4bd80b50032 0x432022c005002e 0xe0405b83190e6a 0x8c05a80450706)) (q (w 0xc40688019004a 0xdc4a9844706ba 0x16ba002c005002e 0x21401240198646) (w 0x4c409a81470082 0x48c46183e1007e 0x21406d82ee8063 0xb4408280af0092))) (q (q (w 0xc4315871f0246 0xfe2268440806f 0x682022c17b04b5 0x5d445740538796) (w 0xf6186803c80b3 0x2e202dc137027d 0x4cc10540678732 0xfdc1a7831a80d3)) (q (w 0xd7c04c826f07b6 0x17ec29c851309f2 0xebc1b48501060a 0x270a03bc325077e) (w 0x24e43f58461003e 0x10c30740938086 0x23c08f40a1891a 0x354135825306e6)))) (q (q (q (w 0xe4c05f828f0e0e 0x152c28f84e3095e 0x205c1f040a78a2e 0x2be28b85270902) (w 0xca40b4864b0a01 0xb04127834106de 0x11842328157033a 0x9b413583bf079a)) (q (w 0x145c27185270a96 0x7441c783830a3e 0x1b2c23c8654816f 0xb9405b82e88173) (w 0xa2c1c1851f09ee 0x11e432540b7871e 0xe0a066c68f0183 0x188c00b40cf8dd6))) (q (q (w 0xc9c047878e81a7 0x35c06a826b008e 0x152c25784e30a2e 0x11841a083690aa6) (w 0x111414784490a9a 0xdc00b843101a2 0x39405f80cd0172 0x11e1ae8391000a)) (q (w 0x34c12c873f12c5 0x23e0028017056a 0x36e15882ab1259 0x60406ec3f10941) (w 0xb1c27187ea81bf 0x2144303851f014e 0xdc00b8431008e 0x116c461800501ca))))) (q (q (q (q (w 0xeac04f8138814f 0x36c2f7874f05de 0xf8401b80a7028e 0x20c177409f8502) (w 0x27a041c0170232 0xf8404180d1071e 0x34c04783788107 0x29a047c017089a)) (q (w 0x20c176409f851e 0x114410d80d88107 0xbbc0e9815905c6 0x5c04182cf0e3e) (w 0x29e1c7854c8107 0x5aa06cc1ef02cd 0xb9c1f5802b0206 0xa417181a9036a))) (q (q (w 0xbac4d4848303ae 0x1c7c18083c901b2 0x114416782d100a2 0xb441ba801701c2) (w 0x11244aa4029802e 0xdc00b80d1014e 0xa0401483e10756 0x144226895480a3)) (q (w 0x18c0c14051802e 0x9bc22e804107b6 0x254224814d0996 0xa3422281470926) (w 0xd740238021050a 0x3c407780930bd2 0x183c3de8851070a 0x138c28b86fb0fbe)))) (q (q (q (w 0x14bc29385290e16 0x23c068838f077e 0xee41f0801900a2 0xdc00b84310756) (w 0x230c06480cd0106 0x11e002802901ca 0x146064833b0169 0x11840d2800100ed)) (q (w 0xefc1d681870a22 0x149c22e8851070a 0x1bbc37d84990a32 0x10400c80510972) (w 0x5c218814d0292 0xe3c06480cd0172 0x1404f80e48003 0x11c06980d1071e))) (q (q (w 0x121c0c340518052 0x183c1df8061075a 0x145c2f4870b0a4e 0x3cc07880ef0a3e) (w 0x18606487ad0706 0xd7422284490001 0x524020801900c2 0xe3c0288147029a)) (q (w 0x3940418037002e 0x230c06680b9000a 0xa402380d301a2 0xba000c02907c2) (w 0x2dc1f040198726 0x230c064803706ba 0x4208800501ca 0x55c127877e805f)))))) (q (q (q (q (q (w 0x67404b80430042 0x9ac428838503a2 0xba43ef860f04da 0x13dc38584e30a2e) (w 0x1c9c23085530a96 0xbc22284490046 0x2e401b80170516 0x3240008411019a)) (q (w 0x8e00280e51186 0x113406480af0705 0x185c3a3402f802e 0xf241ae802f0712) (w 0x113412c873f088a 0x230c01180d10e8a 0xdc002801701ca 0xbe1d085f28047))) (q (q (w 0x5a020c70b0345 0x722017c023005e 0x1d04167816f0312 0x111c1e483eb00fe) (w 0x11e1988335002e 0xd4c2c282150595 0x72408186e702ca 0xb3c168841b082a)) (q (w 0x1aac241807f0e82 0x1b5401183150e6e 0x111422784510d32 0xbc22383c90e36) (w 0x18744114051802e 0x16ac1d4406180fe 0x1144030802280ef 0xc2c00b802f088a)))) (q (q (q (w 0xc743a6408380a2 0x414081816505c6 0x26a447b88ed00ee 0x111422880230106) (w 0xbc22383c90e36 0xbe028830b002e 0x24041fe82170851 0x190c028c41511ee)) (q (w 0xf241458025069e 0x12f41348301062a 0x114422784470002 0x1400b844507aa) (w 0x2132041c02f08b6 0x20c012808f80a2 0x9a418083150792 0x113c2238001097a))) (q (q (w 0x5c22283d508a2 0x20e017845b000a 0x1b42a9870b1361 0x3241c7808f08c2) (w 0x14a047c62f0cd6 0x1184172832d049e 0x80c37d84ef08be 0x12e4377815703fa)) (q (w 0x26c416d86f710b2 0x81a029c0c900de 0x21641f5808b07de 0x17c18f81650dee) (w 0x62410a81f70596 0x1a42bb82d71202 0xe3c0dc85fd0d7a 0x324180845b057e))))) (q (q (q (q (w 0x118402085528117 0x1b40ee80510116 0x1061eb843100a6 0x190c028c4150b51) (w 0x10439c8639069e 0x216a020c45b011e 0x17242e9838f00a2 0x1418a80830082)) (q (w 0xc042248001006e 0x114422784470792 0x8c017844507aa 0xa4c1714041802e) (w 0x216c1a888f70ac2 0x15a2028c0230ba6 0x11c030807f007a 0x1404887df0fe2))) (q (q (w 0xc740768301006e 0x1dc082810302ca 0x1144020830b00a2 0x111422383c90046) (w 0xfaa01ec02f002e 0x12e40c986fb037e 0x1ce42d287df004a 0x14028803d08b6)) (q (w 0xbc2228449006e 0x40c0b2831d01da 0x8c1858077020a 0x10400b84470792) (w 0xfac201807e807b 0xf413480250326 0x4140818165063a 0x14020830b00ee)))) (q (q (q (w 0x111422880230002 0x111c1e4802f08b6 0xf601189a9002e 0xf41d282d10045) (w 0x8c2f980168083 0x18e201ec041007a 0x4333404186a2 0xe3c34e4001807a)) (q (w 0x1c9a023c03d005e 0x10c2248095049e 0x183c3f58021088a 0x244392838506ba) (w 0x16c34a86eb019e 0xafc01b80170862 0x1a74064802f0046 0x1431a867b0096))) (q (q (w 0x401e802f08b6 0x1431a4047808e 0x7c04a404b807a 0x24e43f582d90086) (w 0x138c172860f0fbe 0x267c29784f70e16 0xa2c33d869d0b6a 0x11c1d583b90096)) (q (w 0xdc00b84310002 0xf40178023057e 0x2532000c03d0b9e 0x4052401f83f6) (w 0x1c7c01a4005800a 0x43c063859a8047 0xd610a8886805f 0x15da01bc23105c5))))))) (q (q (q (q (q (q (w 0x11e096803d8676 0x57a025c21706a9 0x14bc27b82e903f6 0x51c4a981430f52) (w 0xa041ce841107c2 0x5c49581190e8e 0x14620283070756 0x11340c6871f0e6d)) (q (w 0x19ac09d857680a7 0x17202bc0570b72 0x5c029865300a2 0x14414880b480b7) (w 0x16c23c801700a6 0x14e123800480a3 0x14600b80510c45 0x16e107821510e1))) (q (q (w 0x5c00282451131 0x1760b888c300b6 0x18609180850091 0x40403bc2c3002d) (w 0x984002407f8baa 0x22e0ba88910107 0x17602e807f00c1 0x1b2030c2310009)) (q (w 0x18bc430856d136a 0x4c3d2407f80be 0x2461668004811f 0x2b418d84f9094d) (w 0x35c1b582510066 0x12e404c84ab01aa 0xce1c981210d0e 0x12e400e84ab01ad)))) (q (q (q (w 0x2ec31381210066 0x5a019c28f0726 0xcac1b24093870e 0x4544438716812b) (w 0x7dc00280170126 0x176a04cc75b073e 0x77a04fc58100c6 0x12056c2e903f6)) (q (w 0x8142f540af8486 0x128436440b782c2 0x1b22063c6390b36 0x25b40ac40cf86a2) (w 0x1f603e80d681b3 0x36e18c838f0709 0x844007829b06c1 0x9c337807511b2))) (q (q (w 0x1e9c20840278026 0x64400b81b5004e 0x1cd2013c0130c26 0x3c11c829b06c2) (w 0x1d40e788d90422 0x19bc01387530056 0x4c3098191002e 0x6ac11c804a801f)) (q (w 0x19bc00780279232 0x1e5c00980170c26 0x3e009856d0cce 0x15b433a83530ccd) (w 0x27443940758026 0x74c03a8217013b 0x64400781f70eaa 0x3e0098613002e))))) (q (q (q (q (w 0x184c10782150139 0x1d600780170026 0x236416580af09d1 0x64400b800f00ea) (w 0x472007c0130c26 0x3fc2cd40758142 0x246048886c813b 0xce2050c0130f85)) (q (w 0x2843a687510632 0xacc31388cb0ad2 0x29411889af0e3e 0xbac14082ef0246) (w 0xfac0bf40a18026 0x9ac270851d070a 0x2842ef85c50726 0x221c0158337135e))) (q (q (w 0xb0c1188717036a 0x17c0f8809105a2 0x71c17781230502 0xdb415980a510da) (w 0x4c0ae82eb0e3e 0xb341be80228057 0xe638f80390352 0x21b401c802b03ed)) (q (w 0x18d2015c2eb06da 0xaa048c56900ca 0xae175836d0bfe 0x12e41ed86fb08c5) (w 0x173408d87310252 0x38402f868d0892 0xe416681f707da 0xbec17781230502)))) (q (q (q (w 0x2c00888cd0d32 0x5418082ff007e 0xbac2ff8595017e 0x4c0158633014a) (w 0x20642a440a181da 0x1732057c2cf10f6 0xb4402f82310c4e 0x2bc01c80a103ee)) (q (w 0xa0438f85ff0b2a 0x18cc177812305d6 0x173201cc02b0026 0xb3c07682310ab6) (w 0xa040b781c10586 0xe400986330246 0x29417582ef0056 0x8a015c71f0026))) (q (q (w 0x86c109820d01ce 0x1dc2015c0170056 0x4c38c81d3089a 0xbbc0ed87a48073) (w 0x2860ba801305da 0x120c31181450ee1 0x92057c16f0026 0x4440a740e18056)) (q (w 0xbac41f821f015e 0xe416980a10056 0x188a050c01701c2 0x5bc0ba82bb0746) (w 0x38401c80a105a6 0xdc401cc013002e 0xee40a740a18232 0xe401188bd044a)))))) (q (q (q (q (q (w 0x28400987ff02b2 0x38622a80af8e3e 0x384057825d06f1 0xdfc04d80b2815f) (w 0x2ce15682648137 0x8c45e8225029d 0x364088809b0166 0x38405782d1059e)) (q (w 0x20a204dc0390e3e 0x1f943ff80291236 0x4c050809b0902 0x1eca014c0390056) (w 0x15f204dc34d0eee 0x15742c282b701ba 0x167a04fc09f00c6 0x26c4998181051e))) (q (q (w 0x175a04dc09f0eba 0x17142ed85df01be 0xa0449c40af8b12 0x12e417581810932) (w 0x26c09081fb024a 0x26e00980af013e 0x12e40dd849900a9 0x1560c081210e26)) (q (w 0xbb404fc0590f49 0x2ce014802b0026 0x1aac2cb892901b9 0x36635386350d46) (w 0xb8c06ec2611121 0x31a06fc02b0072 0x210c36086c507e2 0x1bc06c40c78d92)))) (q (q (q (w 0x89417582810f66 0x26e00980af0136 0x26c321834f01b1 0x8c05981230462) (w 0x574063803901be 0x294014802b00da 0xac01c82e30026 0x2be009815c8137)) (q (w 0x14741c283190d39 0x166c147826d09c2 0x1b2442186c10c72 0x29401485a500da) (w 0x31e057802b0026 0x242429580a3077d 0xfcc136812909c2 0x1284147806b0b6a))) (q (q (w 0x17d434f80550296 0x15cc35186ab0cf6 0x1b409185cf1252 0x29401485a50166) (w 0x31c057802b0026 0x12b403e81e88147 0x9b426f84e1099e 0x60402a8255051e)) (q (w 0x12b403d80d680fb 0x954147826d09c2 0x1ee0c0807d00c6 0x1b7403180330ea1) (w 0x53c083807b0bae 0x48c01c80a300f2 0x1694059809b00da 0xac00980a50052))))) (q (q (q (q (w 0xdc3d94033815e 0x175c36e806f051e 0xa3c12a403780da 0x1c2c27180fd04da) (w 0x60418c83850a3e 0x48c01c8033006e 0x1694059809b00da 0xac00980a50052)) (q (w 0x1bc2cb4033815e 0xcc2cf858900aa 0xac059806d0246 0x6cc31a4033815e) (w 0x2942d2806d0b8a 0x163c01480c70056 0xce00980330c7e 0xde17180dd0c41))) (q (q (w 0x10202ac0130c69 0x4c2b480550026 0xde1c380368083 0xbac02c891f0045) (w 0x18e41a786430456 0xac00980550082 0xfaa020c0330072 0x138428e8385062e)) (q (w 0x6d4171823104d6 0x89417582810352 0x15401b802280ab 0xcc02085a502ba) (w 0x4c052802b0052 0x16417540378072 0x15401180370456 0xac05285a502ba)))) (q (q (q (w 0xcc00980290072 0xac07140238082 0x27a011c0290046 0x8c17680290026) (w 0x8e01580250056 0x5a014c7250951 0x1c5c00b402b888e 0x3400380050067)) (q (w 0x14b2006c699000f 0x1aaa01bc07300e2 0x3401b8585019e 0x1444e78808801b) (w 0x11340a08622806f 0xfac19886108073 0x11b401282b90352 0xb544ce813c8083))) (q (q (w 0x273c23f40558312 0x28402080551202 0x144120809308da 0xe421d83cf0602) (w 0xc043084041800a 0x10ec02083ff079e 0x3da020c0050072 0xdc48040558216)) (q (w 0x10423587ab07fe 0xf3c18080510126 0xde00280390876 0xde01b83c90071) (w 0x83c10a825700b5 0x85410780448073 0x11611c80168083 0x5a02cc441002d))))))))) (q (q (q (q (q (q (q (w 0x10ec00b405b888a 0x1ee21f801680f3 0x5a03ec363002d 0x91400b409b8482) (w 0x2864108016813f 0x5a051c81f002d 0x24f400b40af911e 0x31e26480168167)) (q (w 0x5a067c97b002d 0x189400b40d981f2 0xfe01f801681bb 0x5a06fc43d002d) (w 0x30c00b40e18282 0x38e21880168187 0x5a013c027002d 0x25842b64017806e))) (q (q (w 0x28c16482d2806f 0xa601480d48147 0x39e2dd812b0bb1 0x9fa077c35d00b1) (w 0x13bc00087250462 0x99c33584bd015a 0x7a403185c88003 0x117429b83f70302)) (q (w 0x1bec33685ed0982 0xa3401b8285093e 0x29c29785290516 0x734000838f133e) (w 0x2662000c26700da 0x16142ef80c90ab2 0x1b423f84490002 0x84404481d900ae)))) (q (q (q (w 0x107c0fd82230442 0x5dc0b7817504ce 0xc841dc83ab082e 0x105c13380a50856) (w 0x29a000c1770e6e 0x8c01bc7870092 0x2942b38449009e 0xee400086990d0a)) (q (w 0x105c24182670756 0x1a12000c417015e 0x2e00580110466 0x3a008c10f0ba5) (w 0x3a4434400f805a 0x8cc2a0404f91ce 0x2638f800880af 0x1da031c71f10d1))) (q (q (w 0x1c7c08a40778e3e 0x12e38f804a8113 0x10204cc71f0131 0x1c7c01340418e3e) (w 0x35404a80d6804f 0x8c06640958682 0x12c000804e815b 0x606680050126)) (q (w 0x574075806f0f65 0x5c01285cb04d2 0x403680050462 0x605682670cf6) (w 0x1941f788670add 0x142c299834907ba 0xbcc06481970a36 0x1a2c33f82f905ea))))) (q (q (q (q (w 0x24d42e5404f8002 0xf8c29a850d05ea 0xbcc17c86150302 0x172a000c0010d16) (w 0x19ea027c67b009e 0x1a0a000c04f0002 0x19ec0008693069e 0x13e04d80048003)) (q (w 0x1a3c00086310182 0xba400f81208003 0x2a00fc4f70e16 0x184135400b802a) (w 0x2c41f040158932 0x26c08b40ad816a 0x400140af800a 0x2c600083048007))) (q (q (w 0x1232060c0010915 0x403340cd8002 0x1d6000807480cf 0x1f12000c0010129) (w 0x1124297805b09c6 0xb6009802c80b7 0x42007c013001d 0x11240774011805e)) (q (w 0xe1400e8074805f 0x127428e80d7011a 0x2ec3f584e1095a 0x8c2248036803b) (w 0x1641d583b90e42 0x179c34c85410752 0x14061803f059a 0xbf417f8165016e)))) (q (q (q (w 0x2ec3e3403782c2 0x39c361403f851e 0x214c470859c80eb 0x4c42bf85a10226) (w 0xa0c2ec8075026a 0x1c240cc859c80eb 0xeac0298149004a 0xe3c1408790812b)) (q (w 0x167437188d70902 0x1bec1d5805301a6 0x2542dd80870972 0x1ad406480230cb6) (w 0x21e2ec80130c82 0x54c2bf83510d49 0x21e01280870562 0x15fc042c14d0109))) (q (q (w 0x1204ac6a506a2 0x26c418d81810076 0xd7c181809500da 0x30400185090a26) (w 0xe140218021012e 0x145c30787df0706 0x14bc293870b09c6 0x32403a8603077e)) (q (w 0x176400986410d6a 0x31a001c08701c6 0x1ad41c786e3056a 0x29a001c0030712) (w 0x15fa010c3bf00b6 0x8d42dd80650ff6 0xa3c00282310c4e 0x8c32d80170dc6)))))) (q (q (q (q (q (w 0x1d435a85d90d4a 0xc2d080130c82 0x16e01180508077 0x2ec14780610f8d) (w 0xefc00d800080c3 0x126429380d704da 0xa3c25c86ef0956 0x3f435240018732)) (q (w 0x180c03080f50002 0xec03680750d96 0x176405d805b0dc6 0xc2d080130c82) (w 0x127404680cc8003 0x1384021806b095a 0x8c401f826b0c4e 0x2ec000865b0c56))) (q (q (w 0x1b403a86030bb2 0x4c320828f0076 0x168402d86e30732 0x14a000c5bb0006) (w 0x2fc35a401b8772 0xc2d080130c82 0xd0405889708077 0x119405580a9065e)) (q (w 0x35406b83bf0e0e 0x1c94256852b0a96 0x38c118826b09c2 0x14e1cc828f000a) (w 0x16c37180010076 0x4c32080030b42 0x1692000c0750d96 0xd740594003802e)))) (q (q (q (w 0x154c116879b0892 0xa5404d83130a3e 0x16e02780d08077 0xaf2030c04f12a5) (w 0x1140098027114a 0x1ed44d940278136 0xc013806d008b 0x9e002809b0102)) (q (w 0x16406d844909a5 0xd7401383c9021a 0x230c05a80bd0032 0xc14a80050136) (w 0x3b403b84108033 0x1d4429e835100fe 0x1724125866700da 0x18400c802d001e))) (q (q (w 0x4c133800300b6 0x174c01d83e0801f 0x3c33586c90d5a 0x3e00980eb0026) (w 0x84293835d0499 0x145c0934013877e 0x122434a401981b6 0x9e00283ab0462)) (q (w 0x392016c0230c5d 0x9c009403b801e 0x3440ae87f7004f 0xc00780a50076) (w 0x11e42f4801c80b3 0x2e402980010462 0xa3c20888c3000a 0xc01d80d100b2))))) (q (q (q (q (w 0x6007815d014a 0x12c3a6886f0a89 0x264048403b8c66 0xec18b875100be) (w 0x294022806d0096 0xee01686350c66 0x17c020c0410131 0x19c090856900da)) (q (w 0x18cc31d836700d2 0x6401d863e808b 0xb413480450c86 0x18d404980050046) (w 0x38c00186470b8a 0x4007815d014a 0x7408480288033 0x19e44d5855b04d6))) (q (q (w 0x14011823104d2 0x7615f80a50c16 0x16cc383837300a9 0x12b428e854b01aa) (w 0x9ac02184e10e4a 0x14118803f0f66 0xc00e828f0026 0x3c0ae80a501c6)) (q (w 0x600c8001057e 0x42ef828f004d 0x57405280030032 0xa3c00a4001801e) (w 0xf8404980408007 0x183c4d8805f00da 0x1a1400184b9008e 0x18e436485d30d3a)))) (q (q (q (w 0x3c052815d0002 0x4400d808e8003 0x6000812301d6 0x157403b80350145) (w 0x3b4037806500da 0x9a40ae855b0f66 0x14118809b0b1e 0x16642ca8589028e)) (q (w 0x165c0008593013a 0x8c0a340038002 0x600b80010006 0xe00f817d04d9) (w 0x26004808910ed 0x73c0f980cb006d 0x3e00089230786 0x1202001c4e30005))) (q (q (w 0x1da008c08301c2 0xf94008401382e2 0x5d410e81b7085a 0x22c00080ad004a) (w 0x8744df80628023 0x2200cc001004a 0x6406240099202 0x6da008c011015a)) (q (w 0x940b78189042a 0x441f040198002 0x24b2008c0ad0032 0xd3c057800f105a) (w 0x401280b5019e 0x3e1f080110792 0x66001851f01b5 0x434072828b0192))))))) (q (q (q (q (q (w 0x9420880d1016a 0x3c00889530002 0x14401883e11186 0x34020888c801f) (w 0x4012838f0d32 0x46049804f014a 0x15b44b0858d0041 0x1403d8079014a)) (q (w 0xe1418b882a8037 0x2584001851f0036 0x1f4c44683510ada 0x13c0528001004a) (w 0x262a00dc00f0022 0x76319804100e6 0x3634c800d0081 0x10403980710065))) (q (q (w 0xbec3c3882a803f 0x74006801f0602 0x401280110036 0x1404f8093009e) (w 0xeac34a4011801e 0x9ac2978725077e 0x18d40e5838f0006 0x9400886670d56)) (q (w 0x8c402780a50002 0x1f4a008c00f000a 0x440648635003a 0x940498005013e) (w 0x3c02780a50002 0x1400f88b68023 0x6e2e685cf0126 0x3c00080250022)))) (q (q (q (w 0x12e400f803c8023 0x24dc00a8093000a 0x174c34e8639097a 0x9400880158d0a) (w 0x46007804f0002 0x83c039804d01b9 0x940e081ed073e 0x5c008401d8002)) (q (w 0xd43ad80a08023 0xf2406f8545042a 0x9431987d3003a 0x44007804f0002) (w 0x15b44b080188043 0x32444683510afa 0x1e1c00c4027814a 0x3400f86650d1a))) (q (q (w 0xf2406f8005004e 0x401280210192 0x3c0278011014a 0xe0c0178460800b) (w 0xc1e4851f0aa6 0x18d40e5838f0192 0x9400286670d56 0x13c00880a50002)) (q (w 0x4012801b001e 0x40128015001e 0xe00b800f009e 0x74004803501b1) (w 0x404009800b0e2a 0x9400780030092 0x1c27440058002 0xe4439875b006a))))) (q (q (w 0x1c5400e805d026e 0x12408080130016 0xc0008025001e 0x1f41e4802a800f) (w 0xd43ad80570066 0x140038469042a 0x2c080801d0026 0x3c00180490e2a)) (w 0x2b2001c001004a 0xc0008025010a 0x30046 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h40 h59 h61 h94 h95 h109 h111 h117 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082397 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1190,Z2682,Z4003⟩,⟨(R Z401 u104 104),Z1394,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z4082 u107 107)⟩,⟨(R u109 Z654 109),(R u98 (R u65 Z1695 65) 98),Z3637,(R u109 Z654 109)⟩,⟨Z935,(R (R Z2191 u47 47) u59 59),Z3914,Z935⟩⟩,⟨⟨(R u1 Z101 1),Z1223,(R u40 Z2878 40),Z4027⟩,⟨(R u65 Z446 65),Z1426,Z3341,(R Z4107 u103 103)⟩,⟨(R (R Z749 u31 31) u47 47),Z1799,Z3745,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z983 18),(R u111 (R u109 Z2303 109) 111),(R Z3935 u117 117),(R u18 Z983 18)⟩⟩,⟨⟨Z194,Z1274,(R (R Z2959 u123 123) u125 125),(R Z4045 u117 117)⟩,⟨Z524,(R u61 Z1454 61),Z3488,(R Z4135 u112 112)⟩,⟨Z795,(R u40 (R u34 Z1916 34) 40),Z3830,Z795⟩,⟨Z1051,Z2488,(R Z3962 u79 79),Z1051⟩⟩,⟨⟨Z305,(R u82 Z1323 82),(R (R Z3094 u59 59) u64 64),Z4063⟩,⟨Z609,Z1617,Z3578,(R Z4159 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z2096 109),(R Z3897 u79 79),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R (R Z2619 u55 55) u59 59),Z3981,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1200,Z2692,Z4012⟩,⟨(R Z405 u104 104),Z1400,Z3318,Z4090⟩,⟨Z677,(R u98 Z1732 98),Z3644,Z677⟩,⟨Z950,Z2223,(R Z3919 u79 79),Z950⟩⟩,⟨⟨(R u65 Z126 65),Z1227,(R (R Z2907 u119 119) u128 128),Z4031⟩,⟨Z471,Z1430,Z3432,(R Z4111 u103 103)⟩,⟨Z780,(R u40 (R u34 Z1811 34) 40),Z3760,Z780⟩,⟨(R u82 Z998 82),(R (R u109 Z2327 109) u125 125),Z3942,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1285,Z2965,Z4050⟩,⟨Z531,(R u61 Z1467 61),Z3496,(R Z4139 u112 112)⟩,⟨Z815,(R (R Z1984 u47 47) u55 55),Z3854,Z815⟩,⟨(R Z1072 u117 117),(R u34 (R u18 Z2551 18) 34),(R Z3966 u79 79),(R Z1072 u117 117)⟩⟩,⟨⟨Z314,(R (R Z1363 u31 31) u59 59),Z3112,(R Z4068 u107 107)⟩,⟨Z616,(R (R Z1631 u31 31) u64 64),Z3591,Z4165⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2122 34),Z3901,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2642 u119 119) u123 123),Z3985,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1212,(R Z2723 u55 55),Z4018⟩,⟨(R u1 Z417 1),Z1407,Z3324,(R Z4094 u117 117)⟩,⟨Z701,(R u98 Z1739 98),Z3697,Z701⟩,⟨Z961,Z2230,Z3924,Z961⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2912,Z4036⟩,⟨Z497,Z1437,Z3445,(R Z4117 u107 107)⟩,⟨Z784,(R u98 Z1827 98),Z3765,Z784⟩,⟨(R u82 Z1008 82),(R (R Z2354 u45 45) u62 62),Z3946,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1296 18),(R u126 Z2998 126),(R Z4054 u107 107)⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3542,Z4148⟩,⟨(R (R Z826 u79 79) u112 112),(R u40 Z2020 40),Z3863,(R (R Z826 u79 79) u112 112)⟩,⟨(R u18 Z1087 18),(R u98 (R u82 Z2583 82) 98),(R (R Z3970 u79 79) u107 107),(R u18 Z1087 18)⟩⟩,⟨⟨Z329,Z1369,(R (R Z3122 u123 123) u128 128),Z4073⟩,⟨Z620,(R (R Z1657 u95 95) u128 128),Z3616,Z620⟩,⟨(R u82 Z907 82),(R u34 Z2135 34),Z3905,(R u82 Z907 82)⟩,⟨Z1167,Z2652,Z3990,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1216,Z2795,(R Z4022 u103 103)⟩,⟨(R u1 Z426 1),Z1421,Z3333,Z4100⟩,⟨(R Z723 u94 94),Z1763,Z3719,(R Z723 u94 94)⟩,⟨Z966,Z2242,(R Z3929 u107 107),Z966⟩⟩,⟨⟨Z184,Z1265,(R u61 Z2931 61),(R Z4041 u112 112)⟩,⟨Z513,Z1441,Z3463,(R Z4121 u107 107)⟩,⟨Z790,(R Z1850 u104 104),Z3799,Z790⟩,⟨Z1021,(R u126 (R u109 Z2365 109) 126),(R Z3952 u112 112),Z1021⟩⟩,⟨⟨Z288,(R u18 Z1306 18),Z3015,Z4059⟩,⟨Z595,Z1512,Z3561,Z4154⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2029 40),Z3875,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1114 82),Z2597,(R (R Z3976 u79 79) u117 117),(R u82 Z1114 82)⟩⟩,⟨⟨Z353,(R (R Z1389 u95 95) u123 123),(R u63 (R u61 Z3139 61) 63),Z4077⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),Z3620,Z650⟩,⟨(R u82 Z914 82),(R u98 Z2154 98),Z3910,(R u82 Z914 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2678,(R Z3995 u107 107),(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1191,Z2683,(R Z4007 u117 117)⟩,⟨(R Z402 u104 104),Z1395,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R Z4085 u112 112)⟩,⟨(R u109 Z663 109),(R u34 Z1720 34),Z3639,(R u109 Z663 109)⟩,⟨Z940,(R (R Z2193 u47 47) u59 59),Z3915,Z940⟩⟩,⟨⟨(R u1 Z102 1),Z1224,(R (R Z2881 u55 55) u64 64),Z4028⟩,⟨(R u65 Z449 65),Z1427,Z3352,(R Z4108 u103 103)⟩,⟨Z777,(R u40 (R u34 Z1800 34) 40),Z3747,Z777⟩,⟨(R u18 Z984 18),(R u111 (R u109 Z2306 109) 111),Z3937,(R u18 Z984 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1277,(R (R Z2960 u123 123) u125 125),Z4046⟩,⟨Z525,(R u61 Z1456 61),Z3489,(R (R Z4136 u112 112) u117 117)⟩,⟨Z796,(R u98 Z1937 98),Z3847,Z796⟩,⟨Z1052,Z2512,(R Z3963 u79 79),Z1052⟩⟩,⟨⟨Z308,(R u82 Z1329 82),(R Z3095 u59 59),Z4065⟩,⟨Z610,Z1623,Z3579,(R Z4160 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2109 109),Z3898,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1135,(R (R Z2620 u55 55) u59 59),Z3982,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1202,Z2693,Z4013⟩,⟨Z406,Z1401,Z3319,Z4091⟩,⟨Z678,(R u98 Z1735 98),Z3684,Z678⟩,⟨Z951,Z2224,Z3921,Z951⟩⟩,⟨⟨(R u65 Z127 65),Z1228,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4032⟩,⟨Z472,Z1432,Z3434,(R Z4112 u103 103)⟩,⟨Z781,(R u40 (R u34 Z1812 34) 40),Z3762,Z781⟩,⟨(R u82 Z999 82),Z2329,Z3943,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1286,(R Z2990 u62 62),Z4051⟩,⟨Z541,(R Z1468 u31 31),Z3505,(R Z4143 u117 117)⟩,⟨Z817,(R u40 Z2013 40),Z3858,Z817⟩,⟨(R Z1074 u117 117),(R u34 (R u18 Z2557 18) 34),(R Z3967 u79 79),(R Z1074 u117 117)⟩⟩,⟨⟨Z317,(R (R Z1364 u31 31) u59 59),(R (R Z3118 u123 123) u128 128),(R Z4070 u112 112)⟩,⟨Z617,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3602,Z617⟩,⟨(R u82 Z901 82),(R u34 Z2126 34),Z3902,(R u82 Z901 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2645 u119 119) u123 123),Z3986,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1213,Z2753,Z4019⟩,⟨(R u1 Z421 1),Z1412,Z3325,Z4095⟩,⟨Z719,(R u98 Z1742 98),Z3703,Z719⟩,⟨Z962,Z2233,Z3925,Z962⟩⟩,⟨⟨Z159,Z1248,(R u61 Z2918 61),Z4037⟩,⟨(R Z507 u66 66),Z1438,Z3449,(R Z4118 u107 107)⟩,⟨Z785,(R u98 Z1828 98),Z3789,Z785⟩,⟨(R u82 Z1009 82),(R u126 (R u109 Z2361 109) 126),Z3948,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1297 18),(R u126 Z3003 126),(R Z4056 u112 112)⟩,⟨Z565,(R (R (R Z1497 u94 94) u95 95) u125 125),Z3543,Z4149⟩,⟨(R (R Z827 u79 79) u112 112),(R u40 Z2021 40),Z3864,(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1103 82),(R u98 (R u82 Z2586 82) 98),(R (R Z3972 u79 79) u112 112),(R u82 Z1103 82)⟩⟩,⟨⟨Z332,Z1370,(R Z3123 u128 128),(R Z4074 u117 117)⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),Z3617,Z621⟩,⟨(R u82 Z909 82),(R u34 Z2137 34),(R Z3906 u103 103),(R u82 Z909 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2655,Z3992,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1217,(R u126 Z2799 126),(R Z4023 u107 107)⟩,⟨(R u65 Z437 65),Z1423,Z3335,(R (R Z4103 u103 103) u107 107)⟩,⟨(R Z746 u47 47),Z1769,Z3721,(R Z746 u47 47)⟩,⟨Z970,Z2265,(R Z3931 u112 112),Z970⟩⟩,⟨⟨Z185,Z1267,Z2947,Z4042⟩,⟨Z518,Z1444,Z3464,(R Z4122 u107 107)⟩,⟨Z791,Z1852,Z3803,Z791⟩,⟨Z1023,(R u126 Z2374 126),(R Z3956 u117 117),Z1023⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1308 18),Z3071,(R Z4060 u117 117)⟩,⟨Z597,Z1514,Z3572,Z4155⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2031 40),Z3881,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2604,(R Z3977 u79 79),(R u82 Z1115 82)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z1390 u95 95) u123 123),(R u126 Z3220 126),(R Z4079 u103 103)⟩,⟨(R u109 Z651 109),(R u98 (R u65 Z1689 65) 98),Z3632,(R u109 Z651 109)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2158 98),Z3911,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1182,Z2679,(R Z3996 u107 107),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,Z2690,(R Z4008 u117 117)⟩,⟨(R Z403 u104 104),Z1398,(R u126 (R (R Z3228 u94 94) u125 125) 126),(R Z4086 u112 112)⟩,⟨(R u109 Z664 109),(R u34 (R Z1729 u2 2) 34),Z3641,(R u109 Z664 109)⟩,⟨Z948,(R (R Z2195 u47 47) u59 59),Z3916,Z948⟩⟩,⟨⟨(R u65 Z117 65),Z1225,Z2898,(R Z4029 u117 117)⟩,⟨(R u65 Z450 65),Z1428,Z3397,(R (R Z4109 u103 103) u117 117)⟩,⟨Z778,(R u34 Z1802 34),Z3756,Z778⟩,⟨(R u18 Z985 18),(R u109 Z2309 109),Z3938,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1280,(R (R Z2961 u123 123) u125 125),Z4047⟩,⟨Z529,(R u61 Z1457 61),Z3493,(R Z4137 u112 112)⟩,⟨Z797,(R u98 Z1948 98),Z3848,Z797⟩,⟨Z1057,(R Z2537 u117 117),(R Z3964 u79 79),Z1057⟩⟩,⟨⟨Z309,(R Z1337 u94 94),(R (R Z3096 u59 59) u64 64),Z4066⟩,⟨Z612,(R (R Z1629 u31 31) u64 64),Z3581,Z4162⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2114 u107 107),Z3899,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1150 u31 31),Z2624,Z3983,(R Z1150 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1210,Z2696,Z4014⟩,⟨(R u1 Z411 1),Z1403,Z3321,Z4092⟩,⟨Z679,(R u98 Z1736 98),Z3686,Z679⟩,⟨Z952,Z2228,Z3922,Z952⟩⟩,⟨⟨(R u65 Z128 65),Z1230,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4034⟩,⟨(R Z484 u2 2),Z1433,Z3437,(R (R Z4115 u107 107) u112 112)⟩,⟨Z782,(R u34 Z1813 34),Z3763,Z782⟩,⟨(R u82 Z1000 82),Z2342,Z3944,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1288,(R u126 Z2992 126),Z4052⟩,⟨Z546,Z1490,Z3536,(R Z4144 u117 117)⟩,⟨Z820,(R u40 Z2016 40),Z3860,Z820⟩,⟨Z1076,(R u34 (R u18 Z2561 18) 34),(R Z3968 u79 79),Z1076⟩⟩,⟨⟨Z318,(R (R Z1366 u31 31) u59 59),(R (R Z3119 u123 123) u128 128),Z4071⟩,⟨Z618,(R (R (R Z1655 u94 94) u95 95) u128 128),Z3613,Z618⟩,⟨(R u82 Z902 82),(R u34 Z2131 34),Z3903,(R u82 Z902 82)⟩,⟨Z1156,(R (R Z2646 u119 119) u123 123),Z3987,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1214,(R u126 Z2793 126),Z4020⟩,⟨(R u1 Z423 1),Z1413,Z3327,Z4096⟩,⟨(R Z720 u94 94),(R u98 (R Z1745 u66 66) 98),Z3706,(R Z720 u94 94)⟩,⟨Z963,Z2235,Z3927,Z963⟩⟩,⟨⟨(R Z165 u2 2),Z1260,(R u61 Z2919 61),(R Z4038 u103 103)⟩,⟨(R Z510 u66 66),Z1439,Z3460,(R (R Z4119 u107 107) u117 117)⟩,⟨Z786,(R u98 Z1839 98),Z3791,Z786⟩,⟨(R u82 Z1011 82),(R u126 (R u109 Z2363 109) 126),(R Z3949 u103 103),(R u82 Z1011 82)⟩⟩,⟨⟨Z282,(R u18 Z1299 18),(R u126 Z3004 126),Z4057⟩,⟨Z588,(R (R Z1499 u95 95) u125 125),Z3559,Z4150⟩,⟨Z830,(R u40 Z2025 40),Z3866,Z830⟩,⟨(R u82 Z1108 82),(R u98 (R u82 Z2587 82) 98),(R Z3974 u79 79),(R u82 Z1108 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1375,(R u63 (R u61 Z3135 61) 63),Z4075⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z3618,Z632⟩,⟨(R u82 Z910 82),(R u98 Z2145 98),(R Z3907 u107 107),(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2664,(R Z3993 u103 103),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1218,(R Z2802 u117 117),(R Z4025 u112 112)⟩,⟨(R u65 Z440 65),Z1424,Z3337,(R (R Z4105 u103 103) u112 112)⟩,⟨(R (R Z747 u31 31) u47 47),Z1782,Z3722,(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z971 18),Z2269,Z3933,(R u18 Z971 18)⟩⟩,⟨⟨Z186,Z1268,Z2948,Z4043⟩,⟨Z519,Z1446,Z3465,(R Z4133 u112 112)⟩,⟨Z792,Z1868,Z3823,Z792⟩,⟨Z1027,(R u126 Z2375 126),Z3957,Z1027⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1316 82),(R (R Z3092 u59 59) u64 64),Z4061⟩,⟨Z598,(R Z1525 u62 62),Z3575,Z4156⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3895,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1121 82),(R (R Z2615 u55 55) u59 59),(R Z3978 u79 79),(R u82 Z1121 82)⟩⟩,⟨⟨(R u40 Z372 40),(R (R Z1392 u95 95) u123 123),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4080 u103 103)⟩,⟨Z652,(R u98 (R u65 Z1692 65) 98),Z3633,Z652⟩,⟨Z917,(R u98 Z2160 98),Z3912,Z917⟩,⟨Z1184,Z2680,(R Z3999 u112 112),Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1197,Z2691,Z4010⟩,⟨(R Z404 u104 104),Z1399,Z3317,Z4089⟩,⟨Z671,(R u98 Z1730 98),Z3642,Z671⟩,⟨Z949,(R (R Z2196 u47 47) u59 59),Z3918,Z949⟩⟩,⟨⟨(R u65 Z125 65),Z1226,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4030⟩,⟨(R u65 Z452 65),Z1429,Z3412,(R Z4110 u103 103)⟩,⟨Z779,(R u34 Z1803 34),Z3758,Z779⟩,⟨(R u82 Z997 82),(R u111 (R u109 Z2315 109) 111),(R Z3940 u79 79),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1282,(R (R Z2964 u123 123) u125 125),Z4048⟩,⟨Z530,(R u61 Z1466 61),Z3495,(R Z4138 u112 112)⟩,⟨Z814,(R u98 Z1950 98),Z3849,Z814⟩,⟨Z1063,(R Z2539 u117 117),(R Z3965 u79 79),Z1063⟩⟩,⟨⟨Z310,Z1341,Z3111,(R Z4067 u103 103)⟩,⟨Z615,(R (R Z1630 u31 31) u64 64),Z3582,Z4163⟩,⟨(R u18 Z891 18),Z2117,Z3900,(R u18 Z891 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2641 u119 119) u123 123),Z3984,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1211,Z2699,Z4017⟩,⟨(R u1 Z414 1),Z1404,Z3323,(R Z4093 u117 117)⟩,⟨Z681,(R u98 Z1737 98),Z3688,Z681⟩,⟨Z960,Z2229,Z3923,Z960⟩⟩,⟨⟨(R u65 Z129 65),Z1231,(R (R Z2911 u104 104) u128 128),Z4035⟩,⟨Z486,Z1436,Z3439,(R Z4116 u107 107)⟩,⟨Z783,(R u34 Z1815 34),Z3764,Z783⟩,⟨(R u82 Z1007 82),Z2344,Z3945,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1293 18),(R u126 Z2997 126),(R Z4053 u103 103)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1495 u94 94) u95 95) u125 125),Z3540,Z4146⟩,⟨(R (R Z825 u79 79) u112 112),(R u40 Z2019 40),Z3861,(R (R Z825 u79 79) u112 112)⟩,⟨(R u18 Z1081 18),(R u98 (R u82 Z2577 82) 98),(R (R Z3969 u79 79) u103 103),(R u18 Z1081 18)⟩⟩,⟨⟨Z320,(R (R Z1367 u31 31) u59 59),(R (R Z3120 u123 123) u128 128),Z4072⟩,⟨Z619,(R (R (R Z1656 u94 94) u95 95) u128 128),Z3614,Z619⟩,⟨(R u82 Z906 82),(R u34 Z2134 34),Z3904,(R u82 Z906 82)⟩,⟨Z1158,Z2647,Z3988,Z1158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1215,(R u126 Z2794 126),Z4021⟩,⟨(R u1 Z424 1),Z1418,Z3328,Z4098⟩,⟨(R Z721 u94 94),Z1746,Z3716,(R Z721 u94 94)⟩,⟨Z964,Z2240,(R Z3928 u103 103),Z964⟩⟩,⟨⟨Z172,Z1262,Z2922,(R Z4039 u107 107)⟩,⟨Z512,Z1440,Z3462,(R Z4120 u107 107)⟩,⟨Z787,(R u98 Z1841 98),Z3794,Z787⟩,⟨(R u82 Z1012 82),(R u109 Z2364 109),(R Z3950 u107 107),(R u82 Z1012 82)⟩⟩,⟨⟨Z287,(R u18 Z1303 18),Z3007,Z4058⟩,⟨Z590,Z1503,Z3560,(R Z4153 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2026 40),Z3868,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1109 82),Z2594,(R Z3975 u79 79),(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1381,(R u63 (R u61 Z3137 61) 63),Z4076⟩,⟨(R Z643 u45 45),(R u34 (R u1 Z1668 1) 34),Z3619,(R Z643 u45 45)⟩,⟨(R u82 Z912 82),(R u98 Z2151 98),(R Z3909 u112 112),(R u82 Z912 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2670,(R Z3994 u103 103),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1222,Z2859,Z4026⟩,⟨(R u65 Z443 65),Z1425,Z3339,(R Z4106 u103 103)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1794 u103 103) u107 107),Z3724,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z972 18),(R (R Z2271 u107 107) u112 112),Z3934,(R u18 Z972 18)⟩⟩,⟨⟨Z187,Z1273,Z2958,Z4044⟩,⟨Z522,Z1447,Z3467,(R Z4134 u112 112)⟩,⟨Z793,(R (R Z1901 u103 103) u117 117),Z3829,Z793⟩,⟨Z1039,(R (R Z2458 u47 47) u64 64),Z3958,Z1039⟩⟩,⟨⟨Z300,(R u82 Z1322 82),(R (R Z3093 u59 59) u64 64),Z4062⟩,⟨Z606,Z1606,Z3577,(R Z4158 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2089 u45 45),Z3896,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1126 u94 94),(R (R Z2616 u55 55) u59 59),(R Z3979 u79 79),(R Z1126 u94 94)⟩⟩,⟨⟨Z374,(R (R Z1393 u95 95) u123 123),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z4081 u107 107)⟩,⟨(R u109 Z653 109),(R u98 (R u65 Z1694 65) 98),Z3635,(R u109 Z653 109)⟩,⟨Z922,(R u98 Z2161 98),(R Z3913 u117 117),Z922⟩,⟨Z1187,Z2681,(R Z4000 u112 112),Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
