import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2570094 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 786499) (lf 286727) (lf 286727)) (lf 102816082649227) (lf 7181279307) (lf 63779392733266)) (node (lf 44533509398543) (lf 63225610018867) (lf 133605361344659) (lf 3211543)) (node (lf 7969822190145161560200) (lf 35737953542169) (lf 50033282596890) (lf 10200743952)) (node (lf 827445) (lf 106115557073053) (lf 2007269) (lf 786467))) (node (node (node (lf 9597689991) (lf 15369715802) (lf 9597689991) (lf 9597689991)) (lf 11879686315) (lf 7315497035) (lf 13724904574675183108148)) (node (lf 14161436819) (lf 133603213631667) (lf 16443449557) (lf 3277107)) (node (lf 120407060603027) (lf 106115288604825) (lf 999919527894007962) (lf 16241278992)) (node (lf 30239724199943) (lf 106115557105825) (lf 58830516477995) (lf 11677491246))) (node (node (node (lf 2885804043) (lf 15705350250) (lf 2885804043) (lf 2885804043)) (lf 26391433527310) (lf 5369315398) (lf 134155989614776)) (node (lf 5838659603) (lf 12416622771) (lf 122610110881991) (lf 3342663)) (node (lf 121508719730843) (lf 103916399583387) (lf 121510733455517) (lf 10201464856)) (node (lf 3825541159) (lf 1876169) (lf 1071986469458493610) (lf 12214599734))) (node (node (node (lf 112161729912970) (lf 138554706460786) (lf 112161729912970) (lf 112161729912970)) (lf 35737416622121) (lf 1728595) (lf 139104597278908)) (node (lf 963870385950048390) (lf 30790016974886) (lf 14564384981) (lf 3211625)) (node (lf 106113677893785) (lf 68723839311925) (lf 6510313552) (lf 128653330300956)) (node (lf 32438747504683) (lf 1646665) (lf 139104127639725) (lf 12483166266)))) (node (node (node (node (lf 1138823) (lf 16912449603) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 99740291233316286277107722) (lf 134706483716307)) (node (lf 1812127763) (lf 63225610002451) (lf 1089990970819895442) (lf 3195173)) (node (lf 3959660571) (lf 106115288719541) (lf 121510733439179) (lf 11677319184)) (node (lf 1482915) (lf 139100905906333) (lf 57181517660198) (lf 1335398))) (node (node (node (lf 11208351879) (lf 133055537627226) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 7315628109) (lf 16443662517)) (node (lf 99516339658901) (lf 8929061901273753084066) (lf 9003002018649834406036) (lf 3211577)) (node (lf 120409073868947) (lf 7084382990303170461848) (lf 68725987057755) (lf 10939990040)) (node (lf 88858040197222780681601030) (lf 106115490054304) (lf 58830449360938) (lf 11677769774))) (node (node (node (lf 9597722763) (lf 16242221170) (lf 9597722763) (lf 9597722763)) (lf 131403519221927) (lf 6510223437) (lf 68727329366109)) (node (lf 5838921751) (lf 12685090997) (lf 999917878962176198) (lf 3342667)) (node (lf 121508719730837) (lf 103366643761306) (lf 139103053717661) (lf 10940022812)) (node (lf 7046832169) (lf 125358554317000) (lf 68727060930667) (lf 128655075131446))) (node (node (lf 3154255887) (lf 62125695688721) (lf 50033618214931) (lf 1958111)) (node (lf 84122774184073) (lf 101717107957927) (lf 14564384921) (lf 3195245)) (node (lf 12886220952) (lf 95509714830349899516968988) (lf 106993846205060452603936802) (lf 11677319203)) (node (lf 58827831894059) (lf 5973352521) (lf 1135037413527748780) (lf 117660629778496)))) (node (node (node (node (lf 1335435) (lf 15369683030) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 129207314768011) (lf 134156727894226)) (node (lf 5570256915) (lf 92487031319405306755432466) (lf 6241853525) (lf 3326245)) (node (lf 6107127827) (lf 106115288719513) (lf 122610245066907) (lf 14362001424)) (node (lf 1482925) (lf 9298023808193998979228) (lf 62129454243913) (lf 1335408))) (node (node (node (lf 13356032135) (lf 835680) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 13758980237) (lf 9298262528114529304756)) (node (lf 1237015) (lf 1482805) (lf 47834326425623) (lf 3309885)) (node (lf 1286173) (lf 33539064422427) (lf 68725987057749) (lf 105563317338136)) (node (lf 100616656707719) (lf 614467) (lf 130307900334251) (lf 11677859886))) (node (node (node (lf 11476787339) (lf 917606) (lf 11476787339) (lf 11476787339)) (lf 792729753094504590) (lf 7584096337) (lf 68727262117948)) (node (lf 118207768879251) (lf 16443154581) (lf 999917328870719638) (lf 3211609)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 1135028616763703452) (lf 105563585773596)) (node (lf 15637749927) (lf 56629748359175) (lf 68726792478765) (lf 105565599039546))) (node (node (lf 122891) (lf 62126769446929) (lf 102158438002440724053245970) (lf 3195139)) (node (lf 101715631349909) (lf 101167352135830) (lf 1794139) (lf 3285391)) (node (lf 811043) (lf 139101174472891) (lf 133056209641634) (lf 12482723875)) (node (lf 90068884478223274941366282) (lf 15638012103) (lf 62129722499121) (lf 15369502784)))) (node (node (node (node (lf 1543626759) (lf 133055269191766) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 128657491845258) (lf 133605831098546)) (node (lf 12013723795) (lf 102816485367955) (lf 14564368595) (lf 3309867)) (node (lf 50031738707987) (lf 12416639129) (lf 8191345281055680184474) (lf 1875984)) (node (lf 1368103) (lf 4362567736) (lf 15638012073) (lf 16912769148))) (node (node (node (lf 109962438189190) (lf 16912449632) (lf 109962438189190) (lf 109962438189190)) (lf 26941189316623) (lf 5436432455) (lf 15638143161)) (node (lf 3691192343) (lf 4094107701) (lf 47834259308566) (lf 3227973)) (node (lf 88521223397525) (lf 32989308600346) (lf 68725987057693) (lf 10201374744)) (node (lf 819747502366670982) (lf 827469) (lf 131407411765419) (lf 105565330604086))) (node (node (node (lf 13624500363) (lf 133056611369066) (lf 13624500363) (lf 13624500363)) (lf 1071952929991475342) (lf 62128917192777) (lf 139104664395965)) (node (lf 118209782145171) (lf 31339772796951) (lf 53332287348761) (lf 3162467)) (node (lf 213014) (lf 68723570860085) (lf 14967062742) (lf 10469769244)) (node (lf 15637881001) (lf 98531217821732469624815622) (lf 110016382146554406048989228) (lf 12483076154))) (node (node (lf 385039) (lf 97318457409704) (lf 133605361361107) (lf 3293443)) (node (lf 6789122479188201341064) (lf 35737953558581) (lf 50033349713947) (lf 3342709)) (node (lf 1859747) (lf 139100906021037) (lf 958565) (lf 14362001443)) (node (lf 129204361732267) (lf 15638012041) (lf 62129386946608) (lf 133053792796736))))) (node (node (node (node (node (lf 286731) (lf 15704342595) (lf 286731) (lf 286731)) (lf 129205167055019) (lf 7181393995) (lf 63779392733234)) (node (lf 360297316978098184) (lf 63225878454323) (lf 1089990970954121427) (lf 3244315)) (node (lf 1269787) (lf 35737953443865) (lf 122610379350227) (lf 10469212176)) (node (lf 10773348927599370633250) (lf 139101174472877) (lf 57731273482311) (lf 1335392))) (node (node (node (lf 11208302727) (lf 14630568026) (lf 11208302727) (lf 11208302727)) (lf 12684992683) (lf 6241787981) (lf 13724936101521842143284)) (node (lf 7748434236364146507923) (lf 133602945163411) (lf 16443482325) (lf 3309875)) (node (lf 102814874558603) (lf 12953526441) (lf 1810525) (lf 16912449552)) (node (lf 56628540203047) (lf 106115288670369) (lf 59380809351242) (lf 117659421818926))) (node (node (node (lf 5033287691) (lf 917605) (lf 5033287691) (lf 5033287691)) (lf 26391433494542) (lf 5369315342) (lf 15571026104)) (node (lf 47832446984211) (lf 12685058227) (lf 122610110881943) (lf 3162443)) (node (lf 103914654638229) (lf 102816351084699) (lf 139103053766861) (lf 133051108442136)) (node (lf 7046766631) (lf 1745101) (lf 1062978719843958954) (lf 12214640694))) (node (node (lf 1171471) (lf 62125695688745) (lf 50033618231379) (lf 139104060407996)) (node (lf 1253401) (lf 30790016974870) (lf 119311441764505) (lf 3309929)) (node (lf 10805805208) (lf 68723839311917) (lf 6510280784) (lf 10469900316)) (node (lf 58827026571307) (lf 5436416071) (lf 130307900154029) (lf 133053390143546)))) (node (node (node (node (lf 1204359) (lf 119861129461846) (lf 1204359) (lf 1204359)) (lf 8633913991695816810658) (lf 129207314784459) (lf 134706483716275)) (node (lf 3422740499) (lf 63225878437907) (lf 5973385299) (lf 3227941)) (node (lf 6107144219) (lf 101717107974297) (lf 121510733439131) (lf 12214255632)) (node (lf 1417385) (lf 7084401006900703232156) (lf 57181517430822) (lf 15704342563))) (node (node (node (lf 13355835527) (lf 138553095848026) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 6241755149) (lf 139104664576181)) (node (lf 117108525703317) (lf 8929043885775664726162) (lf 1761367) (lf 3277113)) (node (lf 120409073868939) (lf 1531963) (lf 53332555816989) (lf 95667712540696)) (node (lf 88859811084653856798556166) (lf 106115489988768) (lf 131407546245347) (lf 15369355310))) (node (node (node (lf 11476770955) (lf 16912449637) (lf 11476770955) (lf 11476770955)) (lf 96218744414351) (lf 7583965261) (lf 68726792364093)) (node (lf 47832446984199) (lf 16443187381) (lf 999917878962176150) (lf 3162451)) (node (lf 6936696433977169445004) (lf 846779546229620890) (lf 139103053652125) (lf 95667980976156)) (node (lf 7046897705) (lf 1630279) (lf 62129722712141) (lf 12214730806))) (node (node (lf 139279) (lf 62126769446957) (lf 63227757748243) (lf 1949918)) (node (lf 101715094462613) (lf 101717107957911) (lf 14564368537) (lf 3244397)) (node (lf 319523) (lf 106115557187765) (lf 106994141352965631956762658) (lf 11678277678)) (node (lf 58827026554891) (lf 7047094345) (lf 16040943791) (lf 119859653066816)))) (node (node (node (node (lf 1335443) (lf 14362132566) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 128657491853515) (lf 134156727894194)) (node (lf 5570453523) (lf 102816619602099) (lf 7852466261) (lf 3309863)) (node (lf 3959644171) (lf 12953526455) (lf 122610245001371) (lf 14630469648)) (node (lf 1876141) (lf 1581121) (lf 62129454243881) (lf 16241279011))) (node (node (node (lf 7305658333200028598407) (lf 15704342624) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 15906611405) (lf 16443580633)) (node (lf 1677910035) (lf 3825639475) (lf 48384350765126) (lf 3350935)) (node (lf 51131384569883) (lf 32439015923739) (lf 53332555767837) (lf 117657945423896)) (node (lf 100617059360903) (lf 680003) (lf 130307900137643) (lf 133052584837166))) (node (node (node (lf 13624270987) (lf 16241279078) (lf 13624270987) (lf 13624270987)) (lf 1071953480082866342) (lf 6510223377) (lf 68726725247036)) (node (lf 100615582834823) (lf 9002857885867424759956) (lf 1777753) (lf 3244381)) (node (lf 8117414155484147122316) (lf 35738222026797) (lf 1135028616763637916) (lf 10469531676)) (node (lf 12416589993) (lf 6912925767) (lf 68727060930637) (lf 117660227125306))) (node (node (lf 3154239499) (lf 91882494582086001678942224) (lf 102158438020455122562727954) (lf 3227907)) (node (lf 119307817394325) (lf 101167352037526) (lf 51133398278219) (lf 3178869)) (node (lf 1368227) (lf 103916399665309) (lf 827491) (lf 12483584058)) (node (lf 90068884532266470469812234) (lf 13490512009) (lf 62129655578704) (lf 12885737536)))) (node (node (node (node (lf 2617368583) (lf 138552827412566) (lf 2617368583) (lf 2617368583)) (lf 3288702989) (lf 1679437) (lf 2007157)) (node (lf 14161207443) (lf 133603213615283) (lf 14832804051) (lf 3326251)) (node (lf 50031738707979) (lf 106115288703129) (lf 999920078253867162) (lf 835600)) (node (lf 30239724216359) (lf 4362567728) (lf 128108407095464) (lf 100067235512366))) (node (node (node (lf 109962438312073) (lf 835685) (lf 109962438312073) (lf 109962438312073)) (lf 25841409253391) (lf 5436432399) (lf 16376463576)) (node (lf 5838675991) (lf 3825639445) (lf 122610110882003) (lf 3260741)) (node (lf 103914654638235) (lf 32438948806682) (lf 105180088500219139439820828) (lf 15369175064)) (node (lf 819750800901554310) (lf 11953940565911115726914) (lf 129207851638955) (lf 12214362166))) (node (node (node (lf 7453250302387237781643) (lf 138554169589866) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 62128917192721) (lf 139104127525053)) (node (lf 118209782145159) (lf 31339772698647) (lf 53332287332377) (lf 3309923)) (node (lf 213006) (lf 68723570860077) (lf 53332555800657) (lf 10469810204)) (node (lf 15637749897) (lf 118210990497927) (lf 110016824868412175078228012) (lf 15369453626))) (node (node (lf 9597698182) (lf 105564995944616) (lf 133605361377491) (lf 3326211)) (node (lf 7969822190145161576596) (lf 31339772813337) (lf 50583642456138) (lf 3252619)) (node (lf 434211) (lf 139100906021021) (lf 1876195) (lf 14362632278)) (node (lf 102815948431499) (lf 8560262142083443769480) (lf 1990771) (lf 138551351017536))))) (node (node (node (node (node (lf 286739) (lf 917571) (lf 286739) (lf 286739)) (lf 129204361715851) (lf 6107521035) (lf 63779392602162)) (node (lf 360314359609671692) (lf 32439284424723) (lf 981902380739747986) (lf 3326235)) (node (lf 1946378259) (lf 11511025036863824265240) (lf 122610379350219) (lf 286736)) (node (lf 1384611) (lf 139101174472861) (lf 57731273482279) (lf 827427))) (node (node (node (lf 13355786375) (lf 128657491050586) (lf 13355786375) (lf 13355786375)) (lf 11611234445) (lf 7315529805) (lf 16980549875)) (node (lf 86321931657363) (lf 133603213598867) (lf 14832803989) (lf 3326259)) (node (lf 120407060603019) (lf 12953526425) (lf 53332555817045) (lf 85772107743256)) (node (lf 56628003266567) (lf 869298094524989600) (lf 59380809351210) (lf 119858445107246))) (node (node (node (lf 2885902347) (lf 1876080) (lf 2885902347) (lf 2885902347)) (lf 25841342136334) (lf 5369282574) (lf 134155989614776)) (node (lf 3691175943) (lf 12148170901) (lf 122609976631495) (lf 3195211)) (node (lf 121508719763613) (lf 103366643826858) (lf 121510733389981) (lf 138548666662936)) (node (lf 3825606697) (lf 1876173) (lf 1071985919098699946) (lf 15369420854))) (node (node (lf 1140973579) (lf 35737416622097) (lf 63227757764691) (lf 1139544861982818492)) (node (lf 48932092846103) (lf 30790016876566) (lf 14564384969) (lf 3342697)) (node (lf 105563922071704) (lf 68723839311901) (lf 1859683) (lf 133051376877596)) (node (lf 58827831877675) (lf 5973286983) (lf 139104127393965) (lf 138550948364346)))) (node (node (node (node (lf 1335431) (lf 14362083414) (lf 1335431) (lf 1335431)) (lf 8633859947400709554314) (lf 120410282221707) (lf 134706483585203)) (node (lf 5570224147) (lf 92484965266054652776169490) (lf 6241820755) (lf 3260709)) (node (lf 50031738724379) (lf 12416639157) (lf 121510733373595) (lf 12482723856)) (node (lf 1482921) (lf 9298023808194401697964) (lf 56631426072614) (lf 15704809578))) (node (node (node (lf 11208417415) (lf 827488) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 14832738507) (lf 16980549845)) (node (lf 954862087250813074) (lf 8929061900174174208146) (lf 48934106587159) (lf 3309881)) (node (lf 981870491076804746) (lf 33539064487979) (lf 68725718605909) (lf 100065759117336)) (node (lf 100617059377319) (lf 106115221553312) (lf 131407546245323) (lf 11677777966))) (node (node (node (lf 13624254603) (lf 16913309820) (lf 13624254603) (lf 13624254603)) (lf 131403384971431) (lf 6510223433) (lf 68727262249052)) (node (lf 84023517546404981246148614) (lf 12685058197) (lf 972895731106496662) (lf 3277139)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 1135028616763703500) (lf 100066027552796)) (node (lf 11879653543) (lf 5839069255) (lf 62129722712109) (lf 133053121708086))) (node (node (lf 3154255887) (lf 35737416572945) (lf 63228026183699) (lf 3162371)) (node (lf 101715631349911) (lf 100617327796375) (lf 14564270233) (lf 3309933)) (node (lf 352291) (lf 106115557187757) (lf 106994141370980030466244642) (lf 12214255651)) (node (lf 58827831861259) (lf 7047159881) (lf 16040935598) (lf 12885688384)))) (node (node (node (node (lf 89070240874630) (lf 128657222615126) (lf 89070240874630) (lf 89070240874630)) (lf 4094009387) (lf 119860459298954) (lf 134156727763122)) (node (lf 12013707411) (lf 100617462112403) (lf 5973385237) (lf 3162411)) (node (lf 6107127819) (lf 101717107875993) (lf 120410684874907) (lf 786448)) (node (lf 1876149) (lf 35738222010417) (lf 13282128667113555558440) (lf 16241680498))) (node (node (node (lf 9740205152083657170950) (lf 917600) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1433647) (lf 15906480269) (lf 16443580601)) (node (lf 30238247673875) (lf 4094074931) (lf 48384350765078) (lf 3178821)) (node (lf 414364153013288980) (lf 32989308665898) (lf 68725987057741) (lf 119856968712216)) (node (lf 819750800968704162) (lf 811075) (lf 131407411962059) (lf 138550143057966))) (node (node (node (lf 11476885643) (lf 16912449638) (lf 11476885643) (lf 11476885643)) (lf 1071953480082866318) (lf 7583965201) (lf 139104664527069)) (node (lf 118207768879239) (lf 1499191) (lf 53332287348821) (lf 3342685)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 1135028616360984732) (lf 117658213859356)) (node (lf 11879653513) (lf 5839052807) (lf 68727060930605) (lf 119859250413626))) (node (node (lf 3154239495) (lf 106114751783085) (lf 120410953392339) (lf 3260675)) (node (lf 101715094446217) (lf 100617260679318) (lf 51133398278171) (lf 3277173)) (node (lf 1400995) (lf 139100906021045) (lf 860261) (lf 12885426211)) (node (lf 102816082665643) (lf 15638143177) (lf 62129655578672) (lf 128655746220096)))) (node (node (node (node (lf 4764852231) (lf 14630518874) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 5436448843) (lf 68727329415253)) (node (lf 12013756563) (lf 133602810945683) (lf 16443416787) (lf 3178801)) (node (lf 85232590957988797898440714) (lf 12953526453) (lf 999920078253801626) (lf 15704342544)) (node (lf 56628003282983) (lf 4362534960) (lf 1925227) (lf 102266258800686))) (node (node (node (lf 1138699) (lf 1876070) (lf 1138699) (lf 1138699)) (lf 216198623455920142) (lf 5436399631) (lf 16376463544)) (node (lf 47832447000599) (lf 7852204085) (lf 119311441748167) (lf 3293509)) (node (lf 121506840682651) (lf 103916399648939) (lf 105181121517887267174711324) (lf 10201382936)) (node (lf 1384489) (lf 1679561) (lf 1071986469458690250) (lf 117659958689846))) (node (node (node (lf 95118293049483) (lf 16241279088) (lf 95118293049483) (lf 95118293049483)) (lf 35737416622125) (lf 1712332) (lf 139104597410012)) (node (lf 819738705199775878) (lf 30239992635415) (lf 53332287234073) (lf 3342691)) (node (lf 180238) (lf 68723570860061) (lf 53332488683600) (lf 15369207836)) (node (lf 8560118009301034123400) (lf 14362935495) (lf 110016824881924623227781164) (lf 12483084346))) (node (node (lf 11678113930) (lf 1466419) (lf 120410953375891) (lf 3350935)) (node (lf 7969822186296669536392) (lf 35737953558569) (lf 50583642456090) (lf 3187075)) (node (lf 827433) (lf 106115557138589) (lf 1908965) (lf 14630469667)) (node (lf 129205167038635) (lf 1663051) (lf 64329148424243) (lf 14362001475))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279043) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167022219) (lf 7181262859) (lf 63228495937586)) (node (lf 1204243) (lf 63225878470707) (lf 1089988771796639890) (lf 3178789)) (node (lf 1946378251) (lf 11511056563710483300376) (lf 122610379350171) (lf 1335312)) (node (lf 1417379) (lf 139100905971869) (lf 57181517660230) (lf 835619))) (node (node (node (lf 10134610055) (lf 14630649946) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 5436448781) (lf 16443662549)) (node (lf 99516339626131) (lf 6863008549520194945170) (lf 16443416725) (lf 3178809)) (node (lf 120409073885339) (lf 12416524441) (lf 53332555817037) (lf 10200834072)) (node (lf 56628540137479) (lf 106115490054320) (lf 59380809154602) (lf 11677728814))) (node (node (node (lf 5033385995) (lf 16241279077) (lf 5033385995) (lf 5033385995)) (lf 97318524510375) (lf 4966629390) (lf 2072701)) (node (lf 5838659591) (lf 16443154611) (lf 122609976631447) (lf 3244363)) (node (lf 103914386137229) (lf 103366643826842) (lf 139103053766813) (lf 10469269532)) (node (lf 3288670217) (lf 1876181) (lf 1941613) (lf 12214648886))) (node (node (lf 1140973575) (lf 62126769446959) (lf 63228026216531) (lf 1139544861982818492)) (node (lf 88520954929301) (lf 30239925518358) (lf 119311441666201) (lf 3178861)) (node (lf 12886220956) (lf 95509714816837451367415836) (lf 63229100089443) (lf 138548935098396)) (node (lf 32438747488267) (lf 7047028807) (lf 1067481769849749676) (lf 12885450816)))) (node (node (node (node (lf 1204363) (lf 14362124374) (lf 1204363) (lf 1204363)) (lf 8633913990596238000266) (lf 129206375243915) (lf 133605898215603)) (node (lf 3422773267) (lf 92487031301390908245950482) (lf 7852433491) (lf 3309861)) (node (lf 3959644179) (lf 106115288719529) (lf 122610245066955) (lf 12885426192)) (node (lf 1876137) (lf 9298010295745849426076) (lf 1908841) (lf 917539))) (node (node (node (lf 13355901063) (lf 1876064) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 15906480331) (lf 16980549813)) (node (lf 954862087519248530) (lf 8929061901273685835922) (lf 48934106488855) (lf 3277117)) (node (lf 981886983751221386) (lf 33539064487963) (lf 68725718605853) (lf 102264782405656)) (node (lf 96218610196615) (lf 581699) (lf 131407546245291) (lf 128654538260526))) (node (node (node (lf 10403045515) (lf 15704342630) (lf 10403045515) (lf 10403045515)) (lf 131403384971407) (lf 7583965257) (lf 68727262249020)) (node (lf 100615582834835) (lf 16443220149) (lf 999917878962077846) (lf 3342675)) (node (lf 8117414157133615939732) (lf 1548349) (lf 995415378645057692) (lf 102265050841116)) (node (lf 12416524455) (lf 6912811079) (lf 68726792478797) (lf 138550679928886))) (node (node (lf 3154239499) (lf 62126769446953) (lf 102157552558725185994768402) (lf 3187075)) (node (lf 119307817394327) (lf 101167352135846) (lf 977398781112287384) (lf 3342701)) (node (lf 417827) (lf 106115557187741) (lf 128658163130530) (lf 12215148598)) (node (lf 90067113590792198824411146) (lf 14564270279) (lf 62129722695729) (lf 12885729344)))) (node (node (node (node (lf 1105927) (lf 14362214486) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 128656552321162) (lf 1099011914909499570)) (node (lf 10403111059) (lf 133602945179827) (lf 7852499029) (lf 3244331)) (node (lf 6107389979) (lf 12416639145) (lf 999920078253867210) (lf 827408)) (node (lf 1026919682631073954) (lf 35738154893360) (lf 13282160193960214593576) (lf 16912449571))) (node (node (node (lf 92919001325703) (lf 16241279072) (lf 92919001325703) (lf 92919001325703)) (lf 26941189349391) (lf 8707854109071898132620) (lf 16443449529)) (node (lf 1677910023) (lf 7852171315) (lf 48384350666774) (lf 3195205)) (node (lf 414364153013288972) (lf 32989308665882) (lf 53332555702301) (lf 10201333784)) (node (lf 783718705347707014) (lf 827465) (lf 131407411962027) (lf 102266795671606))) (node (node (node (lf 13624369291) (lf 15704391786) (lf 13624369291) (lf 13624369291)) (lf 1071953480082833550) (lf 62128917192781) (lf 139104664527037)) (node (lf 118209782161559) (lf 31339772796967) (lf 53332287348809) (lf 3318163)) (node (lf 1812127759) (lf 68723839311931) (lf 14967070935) (lf 119857237147676)) (node (lf 15637815465) (lf 6912794631) (lf 68726792233005) (lf 12483035194))) (node (node (lf 122887) (lf 106114751783081) (lf 133605092925651) (lf 3285391)) (node (lf 101715631349897) (lf 1515577) (lf 51133398212635) (lf 3309941)) (node (lf 1466531) (lf 103916399599773) (lf 893029) (lf 12886237248)) (node (lf 96218878664843) (lf 14564270217) (lf 62129655382064) (lf 12885819456)))) (node (node (node (node (lf 2617434119) (lf 14630559834) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 6241755211) (lf 68727329415221)) (node (lf 14161240211) (lf 102816619585683) (lf 14832836821) (lf 3211569)) (node (lf 102814874558611) (lf 12416622745) (lf 990912328639266970) (lf 917520)) (node (lf 56628540153895) (lf 106115557171361) (lf 59930565173323) (lf 105564793733166))) (node (node (node (lf 1812062219) (lf 15704342629) (lf 1812062219) (lf 1812062219)) (lf 26391433527334) (lf 5033746447) (lf 16376332472)) (node (lf 3691175955) (lf 7852236853) (lf 119311441748119) (lf 3342661)) (node (lf 103914386186389) (lf 103916399648923) (lf 139103053766869) (lf 128653061865496)) (node (lf 3288670247) (lf 1745097) (lf 1071986469458690218) (lf 119858981978166))) (node (node (node (lf 112711552966797) (lf 16912449648) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688749) (lf 1712328) (lf 139104597409980)) (node (lf 963853893275631750) (lf 252231819058266134) (lf 12691760790363645214744) (lf 3178857)) (node (lf 1745010702) (lf 35738221977629) (lf 6510313560) (lf 10469818396)) (node (lf 1400875) (lf 13423403142) (lf 139104127639757) (lf 128655343566906))) (node (node (lf 11678113926) (lf 32439284441139) (lf 133605092909203) (lf 3211529)) (node (lf 7969822190145161576584) (lf 35737953558553) (lf 50583642390554) (lf 3219847)) (node (lf 827437) (lf 139101174472885) (lf 1941733) (lf 14631067738)) (node (lf 129204227498123) (lf 6107537483) (lf 63228563054643) (lf 14630469699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218e38a82690f4d 0x1e7a432c5770bb5 0x1c3a433c26904e2 0x1c26433870904ce) (w 0x17cc2fc821d0bb5 0x21a6228844090cf 0x902433c57710cd 0x40c1a3486b80d2)) (q (w 0x21be08b87d690db 0x1f72273c4e70791 0xbc2438c823022e 0xf22439c2f5039e) (w 0x1bec3754875886e 0x176e1dd85db0d72 0x8fa43bc20304b1 0x77c1a448798346))) (q (q (w 0x34c0d982f290f7 0x21fe133839c90fb 0x2206413852b0ec5 0x1d5a441c3550ec5) (w 0xbc2442c39906aa 0x35426748878162 0x222e08b815a9113 0x52446c1e90481)) (q (w 0x6da447c177054a 0x14c2e048918062 0xd3c436489384aa 0x225605c815c90db) (w 0x197a44bc2c1054d 0x1ae244cc223044e 0x14ec1dd86d30df6 0x227627486429137)))) (q (q (q (w 0x1f9244fc6250c29 0x65a450c7fb06de 0xdec3e848a38636 0x52450c8a1070a) (w 0xdec41c48a58ef6 0x1dfc00a48a78fae 0x22a63cc80148eff 0x523bbc7770029)) (q (w 0x1dcc00a47838f06 0xeec33e86be8ee7 0xc8445148ab8d22 0x138e27184e69147) (w 0xcda273c47b0991 0x160432e48ad84fa 0x1dbc00a48af8afe 0x22c613a83aa8edf))) (q (q (w 0x150c1e448b38706 0x22de274863e916b 0x1a2245cc1d1032d 0x22ee0c186a90dfe) (w 0x1e8c1b58277032d 0x8a43e988110ef6 0xa4433b86a0917b 0x1dec0cb46778d1a)) (q (w 0x1ad41dd477b9022 0x5d40bb8344917f 0x15fc2c0865e9183 0x228e46088a31187) (w 0x1e664268799032d 0x19f60c1867d0d21 0xaee1dd82bb0d7e 0x18fa348c04f04b1))))) (q (q (q (q (w 0x8841a2484d8c4a 0x22e2460c36d074e 0x18fc32185810c52 0x160430948b982e6) (w 0xd1a463c57b118b 0x1541a248c986e2 0x1e0a466c3471197 0xbd2467c7a70402)) (q (w 0x94a468c17302ee 0x80c2e048d38406 0x235e312861291ab 0x2ba46cc6250c75) (w 0xb3616684a50292 0x12961ab83550ecd 0x236e3ee83550ebd 0x1fe246ec20104b1))) (q (q (w 0xd2246fc7eb08ce 0x1a4633482010d22 0x52470c76b0029 0x159c41948d191a2) (w 0x239616280ae91c7 0x239e3ac810b1039 0x23a62bd85810c21 0x95a0dbc173036d)) (q (w 0x1d7a475c1ad04ee 0xd12476c7dd0212 0x18f2477c36b0526 0xbc2478c57d0b02) (w 0x2072479c0cf053e 0x23d63ac88390a5e 0x23de11182310b81 0x58a47cc2650739)))) (q (q (q (w 0x73c0da48fb824e 0x1efc0d1882291fb 0xb04164834691ff 0x240e37e866c9203) (w 0x24160c180070d0e 0x912483c1e303d6 0x19b4003490983d2 0x884107466d8cde)) (q (w 0x6d60b981b48cdf 0x912485c34f10f5 0x68c2c6490d8346 0x5e42bd8570921f) (w 0x15402b85c48ae3 0x16162c282e09223 0x244e02880530b89 0x20d248ac61b0cb9))) (q (q (w 0xd3c330491784e2 0x14fc45a49198c36 0x4a423e8520916b 0x18042e389149237) (w 0x24762858348922b 0x146a48fc0690e29 0xb3c32e49218252 0x8a412a49238cc6)) (q (w 0xa1c19b49258446 0x24a624e8486924f 0xb82495c5c70cc5 0x1bf4365492d8346) (w 0x1b0a497c6b50d97 0xdc433049318dfa 0x1ec4132871e9267 0x24de11a8267126b)))))) (q (q (q (q (q (w 0x194a49ac7091269 0x11ec29049398b92 0x24f62e485f69277 0x24fe016803109a1) (w 0x18ea4a0c49f0791 0x10bc20b49438c36 0x251e02b8416928b 0x18ec32182cb0c61)) (q (w 0x252e161838a9293 0x25363f985670fe9 0x250a48ac9150b45 0x163c321494f8b1e) (w 0x254e160832892a3 0x18ec31f81d90b35 0x255e0eb864292ab 0x256617881cf036d))) (q (q (w 0x1ca400a495b85ea 0x1c48186b48e53 0x17ac2b749038776 0x9fc142890492bb) (w 0x1741c0814a92bf 0x6160c2801492c3 0x258e31d85811291 0x18f24b2c2a105e9)) (q (w 0xb942c482f70b1e 0x25a6150834c92cf 0x60a4b5c36d0691 0x8a41d448ab9156) (w 0x166431d496d875a 0x15be2bd856e92df 0x15462a883c30aa5 0x132a2a9c45b0ac5)))) (q (q (q (w 0x102c28e497188f6 0x138c44449738a86 0x25d625186109113 0x25de2cc84e50c75) (w 0x76631d81d90c7d 0x1e6c4bcc0690e15 0x19de33b818292f7 0x25f6290842d0a35)) (q (w 0x18624bfc0bb02b1 0xa5417849818542 0x261629484fa9307 0x261e1ff84051205) (w 0x145a4c4c2310cb9 0xe624a3c51b128e 0xccc303498b86ca 0x17242d1498d8b52))) (q (q (w 0x264608b8158931f 0x240a4c9c1610751 0x6a2231c46908c6 0x6a62c685870b26) (w 0x2656201810b09fd 0x265e16382cf0689 0x5624ccc06b02b5 0x11d420a499b8212)) (q (w 0x14a427f499d8792 0x26862ef85bc933f 0x17ca4d1c2a10c25 0x17ca4d2c59108b2) (w 0x3240ac49a788a2 0x26ae10389689353 0x158c4d6c4510f61 0x26c628f8558935f))))) (q (q (q (q (w 0x13324d9c6270c21 0x14e42af49b587be 0x26e61bd874a936f 0x26ee294852b0f6a) (w 0xbca4dec4f10ab1 0x157a4dfc1b1062a 0xdbc4c949c18a52 0x1afe35f83ba9387)) (q (w 0x264a4e2c10302b1 0x15942e249c7870a 0x272e26989549393 0x1e9c31387ab135e) (w 0x273e06484b6939b 0x132a4e8c3df0991 0xb8a017c4c9005e 0xd0c10449d38192))) (q (q (w 0x275e269864293ab 0xbc4e849d98b1e 0x1eac4e5855c93a3 0x276e30d864c9397) (w 0x18424eec4510bed 0x15724efc7b513b6 0x11444e549e189a6 0x14a43d889df0c16)) (q (w 0xf242ef85c70f6a 0x18524efc7ab139a 0x171c29489df13b6 0x27341e485df0f6a) (w 0xb40db49df8f56 0x16324f1c2ef05e2 0x65c18b82ef0332 0x277c3d349e58c52)))) (q (q (q (w 0x171402a89d493bf 0x40c4d449d58c32 0x18f42c7858693cf 0x13bc4f3879b0632) (w 0x1e8c3d5860b12aa 0x17ca4f4c5650f5a 0x27ae19386430b1e 0x18544f289e70f35)) (q (w 0xf4c4ea856513d2 0x147c33485570f46 0x1dac4ef87a50a2e 0x1eb42f18433085e) (w 0x27363d589cd0792 0x171c22889db1395 0xc6439549cb8f62 0x1ed429489ca93ab))) (q (q (w 0x12744aa49cb8bbe 0x1eac4e583c90932 0x65a4e5c7a7139a 0x2554395862913d6) (w 0xf4c25984d309b2 0x171c3d5876b08a2 0x1ec43d689cd08c2 0x1eac23c83c90bc6)) (q (w 0x272c3d2847b0f46 0xbca4e5c7a7139a 0xc3c17749cd83a6 0x277e04d82f093b7) (w 0x27ae31482970c25 0xeea4eac9d50f35 0xc4c17946b98d72 0x11444f089d093db))))))) (q (q (q (q (q (q (w 0x27be294855c93c3 0x148c2af49f188a2 0x1ed4312865d13e7 0x134c3d889cb13e2) (w 0x189432e49f193a2 0x145c29189e093eb 0xf244f887a50816 0x27863d387b10f56)) (q (w 0xcea4f8c63705e1 0xc4c3cf49f7822e 0x27ee1e584cc93f3 0x157a4fec5290ac1) (w 0x255429189ff89a6 0x27f43da862513ea 0x155c3d387a508a2 0x1ec43d589cb13c2))) (q (q (w 0x261c06184b893c3 0x15b42c681a708c6 0xeec35e86d70db6 0x21a426b84d5080a) (w 0x280622883d30aba 0x16743d487690f42 0x1ec43d583c90836 0x14a43d1879b0f5a)) (q (w 0x1e944f3897c9407 0x1e8c3d583c91406 0x27842fd87a70f36 0x1e9450087a69407) (w 0x1ed44fa8523116a 0x1da43d0879b1406 0x106c2ce85fb0f52 0x27843d187ab0792)))) (q (q (q (w 0x28063d689cb0f62 0x15b40d4801b0b19 0x1af436b86db0d26 0x111426b84d50776) (w 0x1ea43b487a10aba 0x15720d4c45107a6 0x7442cd4a0388a2 0x16742fd81a8940b)) (q (w 0xb543d687b10836 0x6a2503c5290f46 0x1e9420585170a46 0x106c2ce85fb140e) (w 0x27843d187ab0792 0x280416a87ad0f62 0x281e30d86509403 0x282631482970c29))) (q (q (w 0x1e9a500ca010f4d 0x255429184d31406 0x282e3da862513ea 0x272c3d887ab1402) (w 0x283608b84fe9403 0x283e50089e11379 0x111436180430811 0xeec35a86fd10d2)) (q (w 0x11444e784d709aa 0x1ec42ce87a90f42 0x185235ac7ad07a6 0x1b0e15081fd13ca) (w 0xce4177835713f1 0x163408189e90332 0x1e740d485230a3e 0xf4c35a879b0d86))))) (q (q (q (q (w 0x16f42e0856503be 0x283c3d2840b0f4e 0x106c2ce85fb0ed6 0x27843d187ab0792) (w 0x19a43d689cb0f62 0x1eac4e58a0b1402 0x1af41dd41a98f62 0x1af620585168d6b)) (q (w 0xbca361c5650c21 0x8742ed476b927e 0x16340e1859693c3 0x1ac22149e58b0e) (w 0x42c4dc879c93d3 0x24bc1dd49b9822e 0x27e627089d0925f 0x127c4fa89ef0f69))) (q (q (w 0x1ec44aa845109a6 0x27be31389cb0f56 0x1e9a500c4eb0c7d 0x145a4f7c1a913de) (w 0x282e2da8955093e 0x19aa507c12b0a41 0x1eac4f787a51416 0x282e0d486270c22)) (q (w 0x12da508c10d09fd 0x134c275872b0176 0x1eb41e987ab12aa 0x27bc3d285570f46) (w 0x6a60d486271416 0x16fc2de80590829 0x282e1b7834693df 0x21a2509c3d30881)))) (q (q (q (w 0xbfc1ce4a1587a6 0xbc401682ee942f 0x286e189863e9433 0x15ba472c09511c9) (w 0x5dc156456f82f2 0x6ee0b981ba855b 0xaaa318c5810c61 0x5d410442ab82ee)) (q (w 0x82e0ba820a8413 0x832107c175041d 0x5cc0dc420d82ea 0xabe0bb82ae8373) (w 0xa9a154c1770551 0x15fc2f342a782ee 0x166e2be859a8bcf 0x225a2f4c57f0bd1))) (q (q (w 0x155c49d489782ee 0x24d61c989349277 0x19ba47ec17311f9 0x5e44ae466f82ea) (w 0x7c60b681f092bb 0xf62448c1731121 0xec420443d9875e 0x7ce0b681f28813)) (q (w 0x165a2cac5750b29 0x15e431145978aea 0x18862bc86208c47 0xa3a148c16f0521) (w 0x5bc146428f82de 0x17762bb85dc851b 0x11ca2ecc5770bb1 0xecc23744738766)))))) (q (q (q (q (q (w 0x11c61d9847088df 0x6aa0f7c16d03dd 0x5c42b541ab82d6 0x15a60b885688ad7) (w 0x26fa2b6c1710ad9 0x5b448349bf81a6 0x261e1d88986920f 0x1a231c3b308c5)) (q (w 0x19ec00346798cf2 0x19c633880068cf7 0x1a339c673000d 0x1a1c0c140078cea) (w 0x1a1e34481828ceb 0x60a344c68b0305 0x1a3c0c1468b8d1a 0x1a3635b83ba8307))) (q (q (w 0x1b621ddc6bb0775 0x1bf434a468f8dfa 0x1ade37f86e88d2b 0x19c235dc6ff0d89) (w 0x1bfc34346718dfe 0x1a3637f868c8d0f 0x1a22339c6fb0ce5 0x1bec35c46898df6)) (q (w 0x1e37880068d73 0xeea345c6f10d15 0x1b5c33c43bb8de2 0x1ad636b86b48cf3) (w 0x1a6a342c6b30d09 0x1acc352469b8d66 0x19ee359867a8d4b 0x520b9c1730029)))) (q (q (q (w 0x5e400a41898312 0x5d60ba801482f3 0x520bbc1770029 0x1e2400a4187830e) (w 0x1b163ca80148d67 0x5236bc7910029 0x1e3400a46d98e92 0x5638380148dd3)) (q (w 0x65a006c00d032d 0x4c0cb40118022 0x65e1da856a8027 0x15b22b4c3b50ad1) (w 0x15cc0cb456b876a 0x15a62b98568832f 0x25722b5c5730ad5 0xdc4451456d8af6))) (q (q (w 0x12e40ab84468de3 0x100c50946fb8a02 0x1bfe17588968dfb 0x5da383c023036d) (w 0xe623a4c011001a 0x26c4ad478986aa 0x88c106478d8016 0x1e561a68791868e)) (q (w 0x13f2451c00f013e 0x1a8a4adc65110da 0x126c4ba495d8cf2 0x184c24e861892eb) (w 0x1ebc4c787b09427 0x198411885e6943b 0x31c060867a943f 0xd8c33e4a2182ba))))) (q (q (q (q (w 0xd7429786529447 0xf541e68902944b 0x28a62978994944f 0x1212361c4610d85) (w 0x2842424a2b8136 0x28be33d86ce945b 0x44009800d11c1 0x28ce23086149463)) (q (w 0x28d603584550885 0x1e7251bc3710cc5 0x1e444b44a39824e 0x100c27d47918542) (w 0x17f62fe86509477 0x12d251ec0b1099d 0xa40b940bd817a 0x221e13e8886947f))) (q (q (w 0x1b8a520c61b0c01 0x19ec3724a438d6a 0x176435a86ec948b 0x25c47046ed843e) (w 0x2382523c4cb005e 0x145c28d809700ae 0x11d4524c4cb005e 0x17542e988aa9497)) (q (w 0xea41148278949b 0xf4c2224a4f875a 0x294e2e485f294a3 0x18b450fca1f0cb9) (w 0x27564d489d494ab 0x132a52bc62d0cb9 0x14bc27e4a5988c2 0x2843c64a5b8216)))) (q (q (q (w 0x40c13e83468f1b 0x297e188899294bb 0x28c2530c0630885 0x24bc2384a318f56) (w 0x148c4dd8662925f 0x298e03b89029377 0x29962a4854b0791 0x1222533c98d0a01)) (q (w 0x29a626784c90136 0x15822ecc21f0bb1 0x1dc33d49ad935a 0x29b6163834694d7) (w 0x111a537c5690c05 0xf561ea84b70032 0x1102538c0d7099d 0x19ea539c423083e))) (q (q (w 0x111422080430032 0x12dc046847294eb 0x29d43674a778966 0x12cc25b808d08e6) (w 0x29ee22683cd14f3 0x1b340d483e10775 0x1ea42598a7708c2 0x28c253ec7b30f42)) (q (w 0x1b4c29e4a7f870e 0x24c23746d38d72 0x291a049c6030c02 0x146c208840b09c6) (w 0x291e2ab87ab0a2e 0x1022540c37d0021 0x2a0e22284410086 0x291c444847d11c1)))))))) (q (q (q (q (q (q (q (w 0x104420585570f56 0x17e421489e0948f 0xf2c26749e18be6 0x10a420f85a2950b) (w 0x155c23d8a48950f 0x2a2633e86e49493 0xefc49d81250aa9 0x11ec0d48411077a)) (q (w 0x2a36092893a9517 0x2a3e09584110a39 0x2a4609584110a3d 0xd22549c3fd0885) (w 0x18341a34a9586e2 0x1c44814a978cc2 0xd2416182aa9533 0x48c1a44a9b869a))) (q (q (w 0x238254fc207153b 0x121a550c0d501a2 0xe6a551c51d013e 0x2844514aa586ae) (w 0x16f40fe85e89147 0x7f41a44aa78b8a 0x174c2f94aa986da 0x2c452c4aab8896)) (q (w 0x2abe2308604955b 0x1472558c3fd0a39 0x3c04f8ab3882e 0xbba55ac947090e) (w 0x14e42b04ab78542 0x2aee0e485949573 0x15062a285410791 0x2af6344869703e1)))) (q (q (q (w 0x2afe5418931117d 0x285426b83d3083e 0x133a560c49108a2 0x290c2ca4ac387b6) (w 0x2b1618983a69487 0x147423083fd1229 0xb0415649158a36 0x18fa563c2f505e6)) (q (w 0x157c17b8ac989a6 0xbdc1ce4acb8732 0x2b3e29189ac959b 0x2b4623580c10971) (w 0x119422684491531 0x2b442598441088e 0xf221eac3d307aa 0x158254cc4e509c2))) (q (q (w 0x11442ce85631582 0x1814144866c95a7 0x136c324879b117e 0x23842b1856101b6) (w 0x133c395846108fa 0xf3c0388a470992 0x158a324c3cb07ae 0x13542ae4ad589a6)) (q (w 0x13ac1e44ad78a62 0xb1c3184ad989da 0x1ea456987b095b7 0x19242204add8f42) (w 0x1ea41fe84110886 0x28e2324c7690f42 0x14e4325874b0672 0xc941d64a398206))))) (q (q (q (q (w 0x77c51c856095bf 0x171c324851d0b86 0x25242c785f31556 0x11443d987b50f56) (w 0x114456a8a4b0f62 0x1e9c56e87a30f62 0x19263d685710f4a 0x111c26a807114c5)) (q (w 0x11341e98ad107aa 0x106c54143d58892 0x19cc11386c70bd2 0x1c403b85bd0b8a) (w 0x114450a844507fa 0x1e8c1e98ad10f62 0x15c432486690aae 0x1ecc3b487a10f5a))) (q (q (w 0x19263d2859d0f4e 0x15823d5c6310c7d 0x26b43d34a3988a2 0x192632485231497) (w 0x28c2531caa30a2d 0x23dc3314aa38592 0xc9c5184add8bc2 0x163c31d86430c5e)) (q (w 0x136426b872b13c2 0x1ea42b085630922 0xf22570c6470f42 0x11442b14ae38bbe) (w 0x18ea573c4d315cb 0x27842c785831482 0x11842b1856109b6 0xf3c52384c90e56)))) (q (q (q (w 0x1ea41fe84410796 0x291e228859d0f42 0x1b9c1f688671349 0x2a0c36389310d72) (w 0x124426783cb14e6 0x158c0ac85610162 0x291c28e810308a2 0x1e843d48ad30f46)) (q (w 0x1e943d886470b3a 0x24c6192864290cf 0x28541fe8add15c1 0x219c33485570f46) (w 0x1e943d884510b3a 0x1ecc3d687b115ce 0x1e9c56786490f4e 0x219e1ab83988c93))) (q (q (w 0x19b2523c1c91485 0x5740ac808f00e2 0x187c141860295a7 0x1ea434d867d03de) (w 0x1874326469b8ed2 0x164c34d86bf0a62 0x16942f985f70426 0x17242038401134a)) (q (w 0x1ea43d88a1d08a2 0x1eb43d785670f42 0x1e9c34dc7b30f6a 0xf542204a1d8c92) (w 0x25fc4ea43d587a6 0xf541fe851f0206 0x18ec30d860108c2 0xf4c2c3858f0c86)))))) (q (q (q (q (q (w 0xf563b487a10f52 0xf2c300894f0b0d 0x2c426584cf08c2 0x155c48a810302b2) (w 0xf562b383d50f46 0x245625780c114e9 0x1e9c3d983d50f59 0x1e9450e86490f5e)) (q (w 0x19261c2866287ab 0x253e317830d0c79 0x26ba4eac48d0d7d 0x2b3c3d383d509a6) (w 0x102c4d043d58f4e 0x17841bc86629343 0x18bc1ba8660943b 0x198c1a085c2959f))) (q (q (w 0x25ce20589730bbe 0xaaa570c5570cd5 0x2ba61a28349013a 0x25ce4d0866912e5) (w 0x298a575c3d30f59 0x19ec3644aed87fa 0x1114541807100ee 0x7ba577c3d315a2)) (q (w 0x170a578c6750d2a 0x11444fe4af38ae2 0x1e9c3da87b115eb 0x18fa57cc3d515ef) (w 0x11842664afb861a 0xdcc149834695fb 0x2c06167863095ff 0x2c0e2f083890cc5)))) (q (q (q (w 0x29fe33081d914fd 0x190c4a783171461 0x171c2f085f30b1e 0xad42c28602960b) (w 0x1e7c13583990306 0x163c32182f70646 0x17dc2f9879b0d6a 0x1ea42e38b05134a)) (q (w 0x1ec40de87690f42 0x1a540f883388b0b 0x21a4373840509ee 0x27842f983cf10ca) (w 0xbdc13586430b1e 0x1e843d483990736 0x1e7c22885250a4e 0x198c3ce834f070a))) (q (q (w 0x1ec422885851376 0x29fc30d862f1462 0x1494295874b1606 0x1e9c2ce85230a4e) (w 0x1ecc1ea8af90c8e 0x10163d389ad0f5a 0x16162cd818d0c61 0x1a6a373c5c90f61)) (q (w 0x19ea34dc7a7080a 0x1e7453381ed08da 0x149c29289bb0d7e 0x16a43b487a10f52) (w 0x7ba3a5c5a30b8e 0x11433c8699022e 0x1d2c51d84ff08da 0x168c1eb83cf042e))))) (q (q (q (q (w 0x1eb42b385870b52 0x100c3d987690f42 0x1e9c1ea84050f5e 0x1e7a3a5c58f0d36) (w 0xa1c3cd83130732 0x186c17b8603065a 0x26ec3ce863b0c86 0x159c2d185a90b8e)) (q (w 0x1ebc20187b30f5a 0x1a6c3d383d5080a 0x26e41a549ad8e96 0x180c13e83330f3a) (w 0x40c0ef863b0c36 0x1eb42b384ff0b52 0x1ecc34d874b135a 0xf5420287af0806))) (q (q (w 0x134c4d787a687ab 0x184a1eac3d5080b 0x18a457d469b93e2 0xa840fe83448e97) (w 0xd3c1ab879d135b 0xc5c3cf8a310ca2 0x120430c479d8626 0x26e645a89f4935f)) (q (w 0x5624ddc5c70cbd 0x10bc28b49e18172 0x150c4fa49f18866 0x155c4f88a9894cf) (w 0xfc44e84a7f88f6 0xc6431f4af98992 0x2c16150834695f7 0x1ec4583c45114a5)))) (q (q (q (w 0x280c2988a789613 0x185253cc45107a6 0x291a585c6290536 0x2b5c2fb853514f6) (w 0x17245838a791406 0x17b43354a4788a2 0x2a6453f8a6694f7 0x1b9e37387ae94cf)) (q (w 0x29fe2ab847b15f1 0x136c0d38ad3117d 0x1cac17182e50892 0x1eb43cd855f0ac2) (w 0x6a43ce8aa107c2 0x1da43d087a91516 0x132c0588a490f6a 0x18a430d847b0aae))) (q (q (w 0x29fc32182f70c76 0x1e9c2028af70f4a 0x186c32686e707aa 0x1ed42028a7f0c76) (w 0x6a61ea8af70f4a 0x1ae43638aeb1505 0x280c5558ad709ae 0x1ea42ce87b108a2)) (q (w 0x2bdc3da87a70f42 0x1b9e2c781a90f46 0x163c3738b090f5d 0x2afa373c7b50f4e) (w 0x18ec30d864d0ba6 0x11445018ad709ae 0x10143d387a10f52 0x2bac2ce8af70f6a))))))) (q (q (q (q (q (q (w 0x1ec40d487a30dce 0x17244a1864c8353 0x1ebc37387b5080a 0x29e20d4c7b10352) (w 0x1ea458387ad1582 0x1e9c2fd87690f42 0x148c52487a30f6a 0xf5457b87a50352)) (q (w 0x1b9e3d8858f080a 0x29f436384d70d71 0x1ea42ce8aeb1506 0x19f2363c5fb0f42) (w 0x193c3cf821906c2 0x18ec321861b064a 0x136435f81c90e56 0x172452383ed0bee))) (q (q (w 0x114436387af160e 0x17ec3b487a10f52 0x1e9c3da85350a62 0x6a42918a490f46) (w 0x10141ea8af70f4a 0x153a0d4c7b10dce 0x18944fa865f06f6 0x19841188aa28d8f)) (q (w 0x18fc525852313ea 0x10140d4862503b2 0x28b430941a987aa 0xdb41d343d58c22) (w 0x1b9e15089e2880b 0x18f2395c1d70b35 0x89c10447698c36 0x9cc343869e8f3b)))) (q (q (q (w 0xefc31689548d0f 0x181c15b86228d3f 0x178432f42b78c02 0x2f626c80bc8f43) (w 0xf223d2ca550791 0x19023d4c8b514ae 0x28823d6c61b05ee 0xd1a3d7c15b020e)) (q (w 0x14723d8c2c7059e 0x58c1d647b58a82 0x28b61df854e9287 0x291e135826f0cf9) (w 0xea2524c0c902b9 0x1bdc3104a4b8626 0x10b44a04a558d6a 0xafc2498a5494af))) (q (q (w 0x194c326845714f3 0x26ae09589aa94fb 0x29fe23f80d90995 0x1932545c4771365) (w 0x264253cc65314f2 0xb0c1534aa18192 0x2aae152834c9547 0xa3214ec29d0c29)) (q (w 0xfac2c3428d8d42 0x2b060f685a88d43 0x190a569c4990911 0x119c25a4aeb864e) (w 0x2c2623384b295ef 0x1982586c62f0c7d 0x2e41714b0f8c5e 0x2c4e116865e9623))))) (q (q (q (q (w 0x18f458ac4a10c61 0x6340c88278962f 0x2c6e21880609633 0x17e258ec10d09f9) (w 0x26c0b94b1f8b1e 0x1a540f94b21805a 0xdec3a64b238cea 0x2c96294852b0f9e)) (q (w 0xaea593c2010691 0x71410d8427092a 0xd3209ac137026a 0x77c12a41378406) (w 0x43c089867a8437 0x109e15e86508577 0x19d224ac3610732 0x19e2594c25d04c2))) (q (q (w 0xe62595c111022a 0xd32596c3510602 0x1dba597c3490586 0x2cc63e280130022) (w 0x2cc2599c1270691 0x12643084b31801a 0x80c1a44b358942 0x2ce624c8484966f)) (q (w 0x96259dc2c30cc1 0x28aa337c2570cde 0xa6c1a24a2b8932 0x16fc2178414967b) (w 0x1f145984b3f8b8a 0x2d0618d83a89663 0x26ba5a1c2a5068d 0x184a5a2c76f111e)))) (q (q (q (w 0x263a5a3c29b0c52 0x2741a246c38d86 0x8bc0304b498692 0x56a5a5c14d029e) (w 0x13a439b4b4d8216 0x22d428d4b4f85fe 0x2d4e0cc824296a3 0x16164a4858512a9)) (q (w 0xaaa320c61b0c81 0x263c41c4949858e 0xf2424f851a96ab 0x8a4161839096af) (w 0x2d6e176834c96b3 0x5da5aecad3099d 0xb1c1534b5f8132 0x193a5b0c6190c22))) (q (q (w 0xfbc1ef4b638ba2 0x2d9e26884cb16cb 0x11ec30c4b6988fa 0x1844163861896d7) (w 0x8544824b6d88f6 0x2db4153861896df 0x80454d4b7188f6 0x2d5e4be8b5696e7)) (q (w 0x2dd60ba817304b1 0x17a25a7cb4f0f81 0x1e742de4b778866 0x116c388479d8b8a) (w 0x73c15682f096f3 0x2dee56381b7031a 0x6760d2819d1209 0x198432f84330a9d)))))) (q (q (q (q (q (w 0x2dfe134870c96fb 0x285a5c0c28705c1 0x15cc4824b8384ce 0xfc42674b85876a) (w 0x1b41214b8787ea 0x2e2e32c8b009713 0x1344265802b16c9 0x2e3e21985c2971b)) (q (w 0x17a25c8c40b0a3a 0x134c5424b938462 0x2e5e24d8486972b 0xcd25ccc1a31061) (w 0x180a5cdc27f06b2 0x18944d14b9d8ace 0x170c19e82a6973f 0x197432f842d0586))) (q (q (w 0xcf42e14ba18bbe 0x142632e865f0a12 0x147248ec65b1239 0x19aa5d1c5c50cd2) (w 0x2e8a5d2c5ad0a1e 0x247648e8661067e 0xcf433585030cc1 0x14245d2891d0b5e)) (q (w 0xfd41ea863d112e 0x2845d083c91532 0x2cd431286130c22 0xa9c28486c68b5f) (w 0x2cd42d781950afe 0x184c30880a11742 0xde432f45098c4a 0x15f43a485af8bc2)))) (q (q (q (w 0x76431d88970582 0x184405085090c7e 0x1712284c6250c26 0x166a217c5bf085e) (w 0x1b40ae491d877a 0x17e25d1c71f1743 0x11542fc4ba788a2 0x1e438482409753)) (q (w 0x24344284bab8352 0x6a403c8bab0f96 0x77c101833d074e 0x63415381d70c72) (w 0x184405083f50b36 0x270441a4bab8c26 0x5725d6c85f104e 0x2ec605c8baf80f2))) (q (q (w 0x269c5d9c7c10e6e 0x171c4e58bb5975a 0x22844e087ea976f 0x2e643e04bb98fda) (w 0x2eee133839a9733 0xd3c0d48bad1772 0x13ea5dcc32b06de 0x2eb4572881d11ea)) (q (w 0x170c1fe8bb909a6 0xd241ea84e9176e 0x134c23085091722 0x166c0c682a70b1e) (w 0x17ac33486130142 0x2cd41fa83c9085e 0x1cda5c8c57d0c22 0x2b945dbc7c1112a))))) (q (q (q (q (w 0x2eb62698063175a 0xcc0c28a9f02c9 0x13a425f84bd175a 0xcfc59a850907aa) (w 0x1844050818d054e 0xd945dd41658c26 0x20d441c87590fda 0x2eb606484b4897b)) (q (w 0xa9c0b2812702cd 0x184c30880a1031a 0x12f44d38ba282cb 0x272c27780f90162) (w 0x49c2e188e50b8e 0x17ac28483d50816 0xcfc1d38165085e 0x184c050818d054e))) (q (q (w 0x75c5d58b910c72 0xf242cd8a0503b6 0xfd42be8611166a 0x55409644bd8b1e) (w 0x170c2168431081e 0x17ac0d48bb50b8e 0x13a423d80ad085e 0x134c2848165097a)) (q (w 0xe9c0ed8a050b1e 0x6341538b91067e 0x166c0eb86130142 0xfd41e48bab0c72) (w 0x5962be8611166a 0x1d242f181fd0b85 0xf1420584ef064e 0x280a207c2c1077a)))) (q (q (q (w 0x19a41a1851d0a46 0x12f62bf85bd0b86 0x6a431cc0791491 0x12f4287866b0bd6) (w 0x1f144228811105e 0x225c20784d30792 0xf4c25944bd8142 0x1e8a5c8c4d31397)) (q (w 0x2e465c887bd125a 0x2f439e4ba385ee 0x2f640988310f8e 0x143c33585eb1746) (w 0x6a25d1c46104fa 0x2e4405e492d925a 0x13b45d18aa70bd6 0x142423d840f097a))) (q (q (w 0xbdc59a846104fa 0x2840b2863d112e 0x1d2205ec6130c22 0x103e1608aa90646) (w 0x12f63e58ae50f81 0x20c4553cae510a1 0x19ac2f584bd125a 0xbdc05e83d50976)) (q (w 0x184413e81650c7a 0x2f659a84d30c26 0x5963f081090ec5 0x24b631d857d12a9) (w 0x2e941ea4b91817a 0x2ebc0d44ba38c22 0xd2402b8414974b 0x2e441df8ba308f6))))))))) (q (q (q (q (q (q (q (q (w 0x10bc2e285bf0462 0xb043a4889703fa 0x18ec2be81d90c7e 0x184c30880a1017a) (w 0x2e8e03c815a9723 0x2ed60818bab8352 0x2e1c05885eb1749 0x2f431d857d12aa)) (q (w 0x2eba5dccb910cd2 0x3243f44bbd8162 0x2efe1cc815d0f72 0x111a5e0c4510885) (w 0x2f164288bc387a6 0x2ef40198063177d 0xd240bb834f0352 0xbdc28a8411081e))) (q (q (w 0x15f4160874903fa 0x103e47e80a1112e 0x203228ac9d30f95 0x205a47ec7c113a6) (w 0xbdc47e89a70a2a 0xf5420785c30b8e 0xefc1f883f91772 0x7f45c885eb12aa)) (q (w 0xb042c7857d0e92 0x18fc0ec863b112e 0x1844050827d017a 0x2e4c1a440bd8c26) (w 0xcd2207c42f0b7e 0x19e434c451586ae 0x3436248fd83de 0x28da4aac8490022)))) (q (q (q (w 0x325c8c5c70a46 0x1d225c9c27704ea 0x83a5dcc27704ea 0x343b94bbf8446) (w 0x9425e3c7db0022 0x5cc1294bc98372 0x2f2e008800d02ea 0x28fa5e6c669128d)) (q (w 0x28fe12a8253009e 0x28fa5e3c013178d 0x4c5e54bcf9692 0x2f3e5e783489797) (w 0x2f46285849b0911 0x3400880130eed 0x34c17a4bd38fe2 0x88c1a34bd58366))) (q (q (w 0xf4c3f44bd7869a 0xb241a24bd98fe6 0x74c0e7825297b7 0x2f7e1bc8ae897bb) (w 0x179a5f0c49b0909 0x198432f8be38866 0x7e42f085be97cb 0x24941a44be78bd6)) (q (w 0xb045ed4be983ea 0x14a4295876697b7 0x2fb62b6861297d7 0x1d3a5f7c2c105e9) (w 0x11025f8c7d70a56 0x100c2214bf38806 0x2fde23f8b6697eb 0x2fe6290897d082d))))) (q (q (q (q (w 0x2cfa5fdc1b305e9 0xaac1a34bfd8bd6 0x14e44154bff9202 0x197a5f5cbeb0eae) (w 0x159c3e34c018c4a 0x30161e987c69807 0x198432f820317c5 0x301e1658bdb17c7)) (q (w 0x2ff2604c3750689 0x17ac43b4bfd8406 0x302e10185c490ef 0x23d2519c61b1465) (w 0x80c5ee48f597d6 0x303e19183ac981b 0x301e1b58c070751 0x3046265802f01b9))) (q (q (w 0x95a609c31d0751 0x2d7c3348027005a 0x281260ac2f305de 0x305e31e863f07ea) (w 0x12841df8a050c85 0x1472250cc170c62 0x117a60cc411024a 0xd1a22ec45d077a)) (q (w 0xb1c167899700aa 0x89c116825288bf 0x1441074c1b8cd2 0x182c2b84c1d84ae) (w 0x30861bd8b32983f 0x197a611c371074d 0x308a612c62f06ea 0x130c1794c278646)))) (q (q (q (w 0x30ae18b86429853 0xf7a616c40309fd 0x30be2448a690016 0x1692618c3870cc1) (w 0x159c2c64c3383d2 0x30de1898642986b 0x183461cc0a10559 0x100c42d4c3b858e)) (q (w 0x30fe16382ee987b 0x310641984d90e7d 0x310e3a184d9106d 0x311613a8383074d) (w 0xab2028c05104a5 0x311e17982ef0132 0x3fa624c5eb0cd5 0x224a625c03701aa))) (q (q (w 0x14412b4893840a 0x313621a806080a3 0x313e0eb81d104ad 0x190a628c2710bed) (w 0x23d2629c4c907e2 0x290a62ac5230a36 0x290e2ba83af079a 0x315e192836f0751)) (q (w 0x3166291892b0bed 0x1d3262dc4510f95 0x1bc33d4c5d8212 0xd541cd4c5f8d7e) (w 0x28ae25f8a2a98c3 0x2f425c5c4a31715 0x13458d4bd1813e 0x28162be8a049637)))))) (q (q (q (q (q (w 0x2352273c55709cd 0x58462b48d58bd6 0x1d26009874898af 0x2e125fdc0db17f5) (w 0x19a45b34b8582e2 0x224e2f5889298c7 0x24ba629c4e518a5 0xf1c34f492f8766)) (q (w 0x29562bc8a548d3f 0x301a47ec16d11f9 0x23c460b4c078322 0x2e360138b8c982f) (w 0x290a5e6c5eb1799 0x15dc5264a4387a6 0x6760b5819c949b 0x1f603e800900fd))) (q (q (w 0x2dca03fc54312e5 0x89c2f34973801e 0x114c036844496e7 0x1f6c5e34c6587a6) (w 0x2f1e0d98ac68fb7 0x146a5dfcbbf04a1 0x159c2c44c678a46 0x31ae229872298d3)) (q (w 0x83a636c4530e05 0x83e1298051044e 0x2f2c637c309074d 0x31ce1e9858a98e3) (w 0x31d61e2857f13dd 0x11845b34c778af6 0xab400581b698f3 0x31f61e9885498f7)))) (q (q (q (w 0xbca63fc3df099d 0x1641044c81982e 0x1652641c5bf0b7a 0x115438a45959512) (w 0x18f416382f09513 0x16fc21785e8990b 0x32260098b74990f 0x9d413b8b930022)) (q (w 0x4400986b29917 0x323613b82751726 0x16a2647c4030a01 0x25c0964c918806) (w 0x325623080a29927 0x325e1b6836b1795 0xbc264cc097068d 0x119c3004c9b81ae))) (q (q (w 0x327e1138344993b 0x328637381cd156d 0x5e2651c1f5179d 0x15ec00680110026) (w 0x329e1498748994b 0x1012654c01302e5 0x12743184cab84ea 0x32be22a8720995b)) (q (w 0xdac4778247074d 0x2bc610a8af091df 0xe9a357c68b0d5d 0x32ce1918cb184ee) (w 0x2d241a480570259 0x80c2f58bce996b 0x32e62b88c86996f 0x19ea65dc47b005d))))) (q (q (q (q (w 0x19ea082c107020a 0x49c28e4107816e 0x283e2088a0e997b 0x329a65fca070c7d) (w 0x33061a6834906ee 0xd12661c163181d 0x134c61b4cc58542 0x2adc01682f0998f)) (q (w 0x329c1784cc98542 0x166a665c02d0362 0x333e31f8ccd87ea 0x2502395c3f50e55) (w 0xfbe26584d107de 0x18fa4a0c50d1969 0xea2668c62d093e 0x9c1794cd382c6))) (q (q (w 0x117421b4cd58052 0xa84149863099af 0xd34027892499b3 0x33760d9825899b7) (w 0x14266dccdb0689 0x17ac2e24cdf8452 0x21dc2f5891299c3 0x321c11685be99c7)) (q (w 0x339e1fe852099cb 0x319a674c0d905e1 0x130c06f4c6788c2 0x30dc17980ef19d7) (w 0xea465381d7039a 0x1942676c347158a 0x30da519c4fd1466 0x4a451f4cef962e)))) (q (q (q (w 0x33ce14382e299e3 0x33d618683171949 0x2c54318849d005d 0x33e61ba834699ef) (w 0x33ee02a80591275 0x1cec00880130e51 0xcea394c73b001a 0x198267ec51f0206)) (q (w 0x2abc67e49899312 0x1ba267ec3fd0b42 0x21040098011001a 0xc540d682f299ff) (w 0x340e035888a9a03 0x5d2682c1f51691 0xbba683c013001a 0x34c0b14295852a))) (q (q (w 0x4243ab4d0985e6 0x34360ad888b1a17 0x2072687c6250c79 0x45c6854d118806) (w 0x344e1b883449a17 0x1cca68ac3710cbd 0x1f2268bc0c90172 0x1e0a68cc7b703d2)) (q (w 0x346e0088013001a 0x1f4a68ec10b0e9d 0x1ef268fc72f0176 0x345e68b872d0176) (w 0x34860d180b90e79 0x52691cbf50f91 0x20bc68d4d258022 0x4c00686b29a37))))))) (q (q (q (q (q (q (w 0xea2693c83d0022 0x4c4aa4d2986fe 0x34ae0d1824292ab 0x1c343ee8d2d80d2) (w 0x171c1fe85a69a5f 0x25f41f7851a9a63 0x139a699c55708f6 0x2be269ac3f107ea)) (q (w 0x146c49d8d3514ae 0x111a52bc47b0aae 0x34de1e98d3580f2 0x90c11f804116dd) (w 0x34ee198815a9a73 0xe6269ec10913c1 0xa141734d3f85fe 0x7c26a1c0891a83))) (q (q (w 0x7c619a8337008a 0x60a6a2c4350bd1 0x351e2bc81c1057a 0x5d26a4c31305dd) (w 0x5ca6a5c0d101aa 0xb4167845f1932 0xb1c16582ef05e2 0x353e03c82429a9b)) (q (w 0x19e26a8c2671069 0x3244064d5380de 0x151c3304d558aae 0x355e40d880b0eaa) (w 0x18ea6acc109066d 0x213a6adc5810afa 0x111422183d30806 0x24dc38487f69abb)))) (q (q (q (w 0x1f240d1884e8e13 0x30ca49bc243111a 0x3c1534d5f8b92 0x358e17482529ac3) (w 0xa8430a4d65868a 0x15b42db820c9acf 0x35ae22a893c9ad3 0x56a6b6c1af04ad)) (q (w 0x7a44354d6f80d2 0x35ce5bc85f69ae3 0x288a6bac5310d69 0x291c37c4a2386c2) (w 0x35e65bc893c9aef 0x14d429882bd14a9 0x172449c864f0732 0x14d429886be9af7))) (q (q (w 0x115c2498a549afb 0x35f42b0864d0abe 0x26946bd8361148e 0x35dc3104d7b8b92) (w 0x9c43884d77857a 0x360620885c49aff 0x311a6bac5351ae9 0x1b6c0cb4d838bf6)) (q (w 0x361e04582909b0b 0x229266dc20119b5 0x68c4094d89823e 0x176e21485da9b17) (w 0x363615189df0c31 0x24e46c7c5390ea9 0x19b26c8c34f06de 0x2de42b14d938226))))) (q (q (q (q (w 0x365e08487549b2b 0x205a6ccc5c90b49 0x1ff44098aa51af6 0x20326bdc779101e) (w 0x161a6cac4d31b2a 0x35f42b1856b07ca 0x194452385f10dba 0x1ff44068aa50c9e)) (q (w 0x163c1ab8779101e 0x365431f86430c36 0x205c43382f705f2 0x1fa43de85fb1026) (w 0x1a2434b81f09b37 0x203c28a8aa50426 0xbf417c83570ef2 0x2064143823510ce))) (q (q (w 0x366e3f48d9b0f7a 0x17ec3f48d7b1019 0x1b342374d7b9b36 0x180c303868b0c3a) (w 0xcdc0f2810f022e 0xbf417c83570a2a 0x203c409856710ce 0x206414387e90ef2)) (q (w 0x1f4c6cd8d7b0f7a 0xcdc16c81588c3b 0x202c08b83369af7 0x36761388ba89b37) (w 0x367e30c8a130909 0x14e46d0c4530ac1 0x6e26d2c7551b47 0x6641734da7839a)))) (q (q (q (w 0x36ae1c0877a9b53 0x56c19c80630435 0xe04190877a8437 0x95a6d6c3ab075a) (w 0xc6c4c94daf80c6 0x22543994db186fa 0x1c443bd806b1b62 0x36ce3de827704ea)) (q (w 0x36b60b08db11b59 0x345c0ae806b0e21 0x4243aa8db31b5a 0x1c4230ec61d0fa6) (w 0x187630e8db39332 0x36c413b82750ef5 0x6641284db59b5a 0x36ae1be8daa9b6f))) (q (q (w 0x36e6314831d0c7d 0x2ae26ddc45b13f9 0x19b26dec80d08b6 0xd746ac4dbf818a) (w 0x9d4160877a9b83 0x370e1d583a904ee 0x37161c383890ef5 0xb4e054831f05a5)) (q (w 0x343a6e3c6250cc1 0x37146e4c1d703a6 0x10cc56c4dcb9036 0x189431f8c010cc2) (w 0x96c6e5839d05ee 0x1fa430e881b1022 0x18744fa881a9b97 0x7442ef820e9b9b)))))) (q (q (q (q (q (w 0xc9c0ec8d0f15b2 0x373432b8bed041f 0x187440d8dc51022 0x45c10d4dcd9b96) (w 0x151c32c880b17da 0x206c3e9834f1b9a 0x206a10dcdcb0c3a 0x6e26e6c61d1b8e)) (q (w 0x373e12a82530052 0x83c5f6877b1132 0x300432a8bed05a6 0x20446e5821b1b9a) (w 0x1fa210dc61d1036 0x1f4c10d875518c2 0x83c66742d384b6 0x8c41c5831f1a1e))) (q (q (w 0x206c4088bed0cba 0x189440d420f8c3a 0x2de42b04bed8c3a 0x372e2f0877a98c3) (w 0x185424d85030a9d 0x371c32f84330cd6 0x148c6304dcd8c4a 0x205c5f6820f18c3)) (q (w 0x83e169821b101a 0x83c6e6856d11ad 0x83e30e881b0436 0x1fa410dc34f0731) (w 0x151c4c8880a85a7 0x1f4c16986250cc2 0xbfc68b861d1036 0xb4e3de87e90e66)))) (q (q (q (w 0x5645f6c32f05c5 0xb4e10782d29b9b 0x1ccc1698d3d0ea9 0x83e3de87d3041e) (w 0x34fa169c5df0add 0x1ccc17f8d171b9a 0x14ac58e4d3d8f7a 0x37461cd87e89b9b)) (q (w 0x123c3114dd384b6 0x1c4426985529bab 0x20340eb88170c86 0x1c4422d8c509baf) (w 0x203433185c7102e 0x374c3f4834f1036 0x3766317877a9ba7 0x19b40d380c505cd))) (q (q (w 0xcd410986751026 0xcdc17c810f0226 0x203c3fe839b0732 0x6f440c82870ef2) (w 0x376c6e286609bb7 0x306c0628da89bbb 0x11843bd8b850a36 0x181431786630426)) (q (w 0x44c6e283350c06 0xbf417c8103021e 0xe6c1cc83371bb6 0x206414387e91b36) (w 0x1fa46ee861b0f7a 0x1f4c3de861d1036 0x222c0318254970b 0x36a608b833b03be))))) (q (q (q (q (w 0x28fa6edc5671025 0x145c28d85b30242 0x20542f58da91016 0x33f45304a3f9bb6) (w 0x205c40a825508a2 0x298630185e1044e 0x11442c789d70ac5 0x1dec1938817134e)) (q (w 0x202c40685c714c2 0x18bc51f86691b52 0x198c301860508c2 0x206414386610c36) (w 0x187440d834f0f7a 0x18746e98b850fa6 0xa1c6ac4a3f841e 0xd543de881914c3))) (q (q (w 0x28fc3aa8cfd8fd2 0x184251fc7d3041e 0x7640508ad905a6 0x19841c38dc5054e) (w 0x20445c2862513ea 0xb4e30e8a3f1036 0x27d433082311295 0xb4c3aa8cfd0c4a)) (q (w 0x1f4c30e8a3f1036 0x54c626866685a7 0x27404a8191058e 0xabe15782a9001e) (w 0x2540a982331899 0x30ec5b0800f013a 0xabc33086630c16 0xb4c1a783550eaa)))) (q (q (q (w 0x187440d87d3147e 0x83c40c42af8fd2 0x1ef43e9827d050e 0xb4e30d8aae841f) (w 0x1f4c1578d3d0fd1 0x199e2a38d9a855f 0x199e3338d590ea9 0x31433680410675)) (q (w 0x45c0ac815b017e 0x1ff417e86751297 0x1fa43de8779101e 0x19d41368710947f) (w 0x1de440787fd1296 0x151c4058a3f073a 0xd4c1aa83510eaa 0xabc3f487bd0cce))) (q (q (w 0x187440d87d3041e 0x9b62a9880c841f 0x9d43bd837f161d 0x4246d942af84ee) (w 0x206c3e983850eaa 0x33ca333c20f0c3a 0xbdc19288191a2e 0x1ef433383a71b8e)) (q (w 0x187440d87d3055e 0xe0c3bd420f841e 0x18760848998855f 0x205a333c45b0ac1) (w 0x83e107880d18c2 0x5724a5c9bb0bed 0x19b403a89bb818a 0x35ec594810f0226)))))))) (q (q (q (q (q (q (q (w 0xe6251fc3990736 0x203c3fe8a3f05f2 0x1e8c51fc7bd0ef2 0x1f4c40d87e906ae) (w 0xf9c2cb4aaf841e 0xcda5c2c5890b1a 0x180a626c2851a86 0x1b740c185690c3e)) (q (w 0x66c044867b0cf2 0xa1c5c08cf30342 0x33f616d815c8c3f 0x34f6122815705cd) (w 0x1e8c03c8d8b0489 0x364a6a1c7bd041e 0xccc0ad4d59821e 0x16242f78b849b17))) (q (q (w 0x1b6c15e856b0c9e 0x19b433c86df0cea 0xb9c17080c5038a 0x203c3fe82431b16) (w 0x7840f381e90ef2 0x204c03c81a3189a 0x2e8a36dc5fb0f7a 0x206c36d8c4d8662)) (q (w 0x83c3d187d31a86 0x350e6ac86748db7 0x34f41ad81a10336 0x362e19d83351736) (w 0x1d54121825b1b59 0x29ba6c9c9270212 0xaec33c86dd1a8e 0x364c0d181a10c3e)))) (q (q (q (w 0x43c03c88950e66 0x7a40f081e7124e 0x203c3bc82871b16 0xa1c6c58c4d0ffa) (w 0x203c3fe86db1032 0x83c3d187bd0ef2 0x187e55787d31036 0x194236dc0bf1b7d)) (q (w 0x7a419a4a6f8a52 0x235c40a827d155f 0x163c2c485650a12 0x1ef40d186250c7a) (w 0x364e1338816989b 0x83c3d18a3f0fa5 0x37543034a3f8fd2 0x1be42b48d9b8c06))) (q (q (w 0x36a633a867d0d1e 0x99c56c8a170e65 0x16242c788170c76 0x152c2a383d50aca) (w 0x20443128dc70a92 0x125c27e4dad8346 0x181430d86231aae 0xcc400c8679011a)) (q (w 0x8fc12186f903ce 0xbf41ca81830cfa 0x20641438b8105ce 0x203c3fe81a31b5a) (w 0xd4c1a786470ef2 0x204c1aa875506a2 0x1ef43e987e9147e 0x28fe30f820f0f46))))) (q (q (q (q (w 0x15ba157c37f055d 0x9f460088d70bc2 0xc8c17082af0ef6 0x68c62682f7063a) (w 0x9a438842af8f7a 0x55c6abc243189b 0x2064143892705ce 0x205c3de81a3055e)) (q (w 0xf0c4ba87a4855f 0xabc4094dad877e 0x187c10787a30fa6 0x1d46a942af947e) (w 0x36ce0f0823e9aa7 0x55c12242198432 0xc8c3bd4dbf8676 0x16242c78d0f063a))) (q (q (w 0x371628485e10aca 0x6446e9c0a1054d 0x15bc2f388d70c22 0x30046e384331b8a) (w 0xd3c51f861f0c4a 0x1e8c3de81a3055e 0x2d41834dc5841e 0x164c3458d390d56)) (q (w 0x68c1218019174e 0x8dc69d40b58572 0x2e041738dbf016a 0x206414388170432) (w 0x203c3fe81a31b8a 0x1e8c3de87d30ef2 0x28fc1c9880d041e 0x28ca05ac813055e)))) (q (q (q (w 0x45c4568529022e 0x8662018a0c841f 0x8de18683170ef5 0xabe34686d109bd) (w 0x22b6110822d0b81 0x10241e7844d0881 0x206a51fc6c90d7e 0x205c6bf87d3154a)) (q (w 0x36fe1338aa49a77 0x128269dcd3b0fd1 0x30526e2cc17058e 0x33c4524dd580a2) (w 0x10b444984149bbb 0x30044fa82290a0a 0x15c42f081f90b82 0x8dc2f081f90b7e))) (q (q (w 0x1582449c0b50cd6 0xd3c5bc8ddf98b2 0x343a5bcc25b0736 0x2992395c84d0e56) (w 0x21346878dc707ea 0x305c0fc8dd89bc3 0x378e12b8255035a 0x92c3178dcb0b7d)) (q (w 0x244c60a81ad182e 0x3752125cde30cd6 0x15c43128c15982e 0x2d43358b790496) (w 0xe72125c80d1126 0x22646b1489384b6 0x15825bcc62511ae 0x17c43318d638a46)))))) (q (q (q (q (q (w 0x366c19685a50b8e 0x2cb4523834f0df2 0x20642b3839d0732 0x191c3bc880f16f2) (w 0x8dc44983190e66 0x15bc3e982f7016a 0x333a5bcc8151026 0x16224a7c94f0c5e)) (q (w 0x1c440cc855313b2 0x159c6eb894f188e 0x2d4406872b1032 0x305433549d99026) (w 0x115c4ea4c158c4a 0x134c33e85630abe 0x180c30086430506 0x163c2c885930422))) (q (q (w 0x305c2c4877b0c36 0x1ff46238199035a 0x206405a8779101e 0x253a4eac7d31026) (w 0x159c4ea8ccf831a 0x204c4ec8c151032 0x20545bc880d016a 0x20343d188170496)) (q (w 0x162a125cd3b0fd2 0x10842ee49d98332 0x2de62918a388bbb 0x99c60ac34f0735) (w 0x92c3f488171b97 0x320c2e38d729baf 0xd543aa8de10ae2 0x1f4c40882370736)))) (q (q (q (w 0x198a11bc0b5101a 0x203411b85e118c2 0x375c40b8267046a 0x8de12587e91a76) (w 0x19f414586f91b35 0x8fc0e08043033a 0x159c1ce85a9111a 0x1de440787fd1032)) (q (w 0x151c1ea419d83d2 0x6743128dad1b8e 0xd4c1aa83510eaa 0x2044409856f0736) (w 0x205440b82670c8e 0x205c11b8dcb033b 0x34ec3f487d30496 0x92e2b385a8846f))) (q (q (w 0x11441cd834f1bbd 0x17ac3d1881704ce 0x2754317894a98c3 0x1d546f088191bb6) (w 0xe6c1ce835505ee 0x11443e98811182a 0x34ec63088151afe 0x8dc40b87e9101a)) (q (w 0x27563728b849297 0x364c1cd4d738cfa 0xd3c3f4894b0f46 0x364c0ce87d29b27) (w 0x2034630894b0f46 0x67611b8d3b0fd2 0x8de16182c905dd 0x311a4a5c0791115))))) (q (q (q (q (w 0x16b45314c61835a 0x25741484d3b8c5a 0x25760358a488523 0x9026c9c02301f9) (w 0x8f2485c39b1216 0xd2417981df0332 0x5741a781030162 0x375211ec39b02b6)) (q (w 0x80454e4dad8366 0x372e058815c953b 0xbd26ebc4510e3d 0x4c006801102e6) (w 0x8940a94ddf994e 0x37961bb8cc11bc7 0xd1c1a682230721 0x19cc341811c9bcf))) (q (q (w 0x1a0e6e582f08ce7 0x233c0cc82651711 0xc544df88f305de 0xd1c1b983771a36) (w 0x1a143674de9869a 0x37ae0488473023a 0x2b2e328861b1595 0x26a401f8deb1759)) (q (w 0x37b62b18c5b1492 0x1c2c6f7c2710f95 0x476002811c9be3 0x35d435f81830d0a) (w 0xfc6f584b9075e 0x32417c8a491352 0x193c2bb821d1be2 0x134c26b863f0c36)))) (q (q (q (w 0x14d429885291bda 0x37ae1cd81c51596 0x60c34280030239 0x14c429a8d750d7e) (w 0xecc25c40038a52 0x10f44e7411d875e 0x1a162b18c5b1492 0xc1da83b30c01)) (q (w 0x15dc10e82f91352 0xe6c32781c51be2 0x134c26b863f0c36 0xe646f58acb0d0a) (w 0x8e412b81a88007 0x8e612d80630332 0xa460b7808f0521 0xd3c001468580ee))) (q (q (w 0x37ae098832b068e 0x1c726f6c2650735 0x1e40d4820300d6 0x4c419580029be3) (w 0x13ac24389b08007 0xa640a9863f1636 0xa66054829b058e 0x26c622d85c918a1)) (q (w 0x2c6c28f8713104e 0x2c54079860d02a6 0x6a4627863d0c86 0x292403180791be2) (w 0x26f447887490692 0xd3c25582990956 0x26f60fa8ba48533 0xd246f580c90532))))))) (q (q (q (q (q (q (w 0xe7214cc003069e 0x1a2c35583051bde 0x1db43e180e3037a 0x134c62d85629637) (w 0x37be132824098a3 0x37ce0fa81a912f6 0x314431f82c70e92 0x77c14c870b1636)) (q (w 0xd3c1b183610692 0xe4788deb0006 0x96414cc97b02b5 0x40c1a180210046) (w 0xd140fa829892f7 0xa660818b3112f6 0x1f344bdc46709f9 0x3f401b82990c52))) (q (q (w 0x314431f81590162 0x279c3b787bf0a52 0x47c09381390276 0xe00181030246) (w 0x1c2c3df808113f9 0x564064839d02b6 0x182040c1270206 0x8940258749078a)) (q (w 0xa6610d834902a6 0x20414c821b068d 0xbdc18f832701e2 0x1abc1b340038006) (w 0x1f3c4ae87228103 0xbca001c00301e3 0x56405882999b8a 0xd9e150810311e2)))) (q (q (q (w 0x2c40ac46af8632 0x40c35782f11bd7 0x379465346af8632 0x3bc07982f303a2) (w 0xc64478863f0c7a 0x26fc6f2800c81e7 0xd2402581529beb 0x94c49a839a8097)) (q (w 0xcf465381d103ae 0x5dc025834f06ee 0x2c5405586431bea 0xa8414980f319b2) (w 0x12e18c88f311e2 0x190c0e8801102e9 0xdcc1bb80ef01a6 0xd341a382f105de))) (q (q (w 0x23cc47886af0096 0x1702001c0030632 0xf4c487404b8bc6 0xe00181668d5f) (w 0x6a26fbc2f90ce9 0x1dc3394df997d2 0x9f44e94dfb80e2 0x37fe2cc86429bfb)) (q (w 0x23d42b04e018792 0xf3426b84b69c07 0x12e0fe804a879b 0x38163dc895d0e1d) (w 0x186c3024e078006 0x1fe4233836701e6 0xd9e18c827d0542 0x48c22f8de517a5))))) (q (q (q (q (w 0x190c31f877703a2 0xbbc07780e701a6 0xc6447987f105e2 0x1fda1b3c36701cf) (w 0x1ddc54887f514a6 0x2ac3218df50b1e 0x336458a892908a6 0xd9c3f5812701e6)) (q (w 0xc6447987fb0fe2 0x12ac07382a10526 0xc3878e0702ce 0x39e035815c8007) (w 0x379606483678e2a 0x381e0018df58f82 0xbc409180d30f05 0x8f26f4c8f31bd2))) (q (q (w 0x3752704c26500d2 0x3cc0d68b1512ae 0x1e0c46781231982 0xa4c70481a910fa) (w 0x20bc3f68de90542 0x381c18c88f30006 0xe001871502ce 0x3243a68c5b1571)) (q (w 0x18e43e740f382ba 0x6a46f4c07901e6 0xd241d082549c0f 0x1d241a78cb29c17) (w 0x18fc30d82c70ca2 0x3836478855f09a6 0x12d2707ca390e3d 0x1a9c269866d0122)))) (q (q (q (w 0xac416383070c7e 0x70400d82571916 0x18c01f819902d6 0x26a417382e3023a) (w 0x9f41c980c91492 0x14e4706411d91e2 0x32ac08e874d0f9e 0xc940b080e31c0e)) (q (w 0x1a9e19e8252823b 0x325c62789ff1261 0x18c08183470742 0xc944788a491352) (w 0x383462d85609c1b 0x1d344ae87029c1b 0x384429c80f09c23 0x4740b08e071c1a))) (q (q (w 0x381e1fc8038823b 0x15846ebc4531bad 0x38466d087229c1b 0x37c40818e0b0351) (w 0x29244d4806300f2 0x1014110896a9be3 0x117e22f80109c17 0x135c6be891502b9)) (q (w 0x14e43a3875b0ea6 0x1c0c636806b0ac6 0x24560b08e0d0a72 0x574709c4af0889) (w 0x385e0358e158ac6 0xc48a872318d6 0x23ac6458bca922b 0x18c03481a91956)))))) (q (q (q (q (q (w 0x3866085815891d7 0x6b465982770d4d 0x1a9e65588f1194e 0x16341fe81df1391) (w 0x68c1e98d37048a 0x386e4ae87c09393 0x20d270ec9151be9 0xbcc0cc824304d2)) (q (w 0x20bc4758baf0162 0xc4435387a70526 0x286c0e8845e8d4f 0x3bc06987831262) (w 0x1a9c17882ef1182 0x1c5470e831111e6 0xe0018915105e 0x6a422fc0691bdd))) (q (q (w 0x117a475c1df03ea 0x27fc321445f83be 0x37be0318915989e 0x29241b183611635) (w 0x117c0d48def1596 0x23ac478829b0e92 0x18fc2518ada88bf 0x117e291845f13fe)) (q (w 0x2454475c0790351 0xa6c3a48a4900c6 0x1c2c06489bd11e2 0x2bdc2a08712922b) (w 0xb1c31f84d309da 0x2c5c3214acb91e2 0x2b2c3a48c4f15b7 0x572565c72111e2)))) (q (q (q (w 0x6a45658af780c6 0x3244de8915175e 0x384422f85230e16 0x4f41a485231c0a) (w 0x117e0018167028a 0x24560a2813d068d 0xc22f8acb82ce 0x1c2c6f98b3088bf)) (q (w 0x4f41a481df1bfa 0xc0b38e05028a 0x117c193831f05ee 0x379c2838550962f) (w 0xc18f8b17122a 0x128c66c445f88be 0x2c5e4ff863e922b 0x117c48a85230632))) (q (q (w 0x117e0018acb0006 0x13b458dca0505e5 0xc4431f863d01de 0x117c08e8003122a) (w 0x22e45c5863e9bcf 0xbc4177834701de 0xc442838e0b1bce 0x117c0b0811d0aa2)) (q (w 0x117e6f2811d8006 0xd240d481b3119d 0x51409e8e0905e6 0x18fc0b3871501de) (w 0x1f0414f89150632 0xc08e87ed08be 0x37d222fc0031596 0x386a353c7150d4e))))) (q (q (q (q (w 0x1a9c1a3839f0d06 0x154438a850700d6 0xc08e845f02c2 0x47622985628007) (w 0x127c1cfc3f509dd 0xbca22fc63f0c7a 0x2ec5d7468381be 0x6b44e68256919f)) (q (w 0x2b2e0088d06939b 0x4f45678dc70555 0x18fa683c37b023e 0x1826f3c62f063e) (w 0x29410681530bbe 0x198c1558227001e 0x18941ea4def9b8e 0x12b625684fc87ab))) (q (q (w 0x37ce00980110259 0x122c20e807518bd 0x13f427f8b4d08da 0x14ac2b0855f07d2) (w 0xbdc47c4c5f8216 0x317a11ec265047a 0x1d8441f88030f16 0xc2c6ef4dfd90b2)) (q (w 0xde464f4e05862a 0x157c2568158993f 0x381670282f0895b 0x157c0ac84f50969) (w 0x37be6f7834689eb 0x151c1bd8127159e 0x30d2704c1671842 0x832708c1a307a6)))) (q (q (q (w 0xd1a70dc345119a 0x255270ec6630a0e 0x38242ac49559092 0x19a400184ab1c13) (w 0x388626981d89c3f 0x147c02c85b31289 0x19846e386631252 0x30842a3837b024e)) (q (w 0x16ce13389dc80b3 0x19a44a2c4110b81 0x388e0b982ee93bb 0x59a712c00d0022) (w 0x12ac02cc55900b2 0xc6447986690006 0x153c4574e1f9c3e 0x1712457c3c5078e))) (q (q (w 0x1c241204e278c16 0x14a43894e298352 0x34ac4184e2b8e46 0x1f0438a82651c5b) (w 0x129c4724e2f8fda 0x1d8c1b2885e91cb 0x1d8c08588269c63 0x38d64fe88269c67)) (w 0x29b271bcdd710be 0x28e471b4a6d86e6 0x1c6f 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76171108290306255799656535),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80273610948624),(23,999917878962176135),(37,8781708637711678005421),(40,1071953480082833547),(44,76472786302358055684415634),(62,1425551),(63,9335110971468977643707),(64,2515266397298923014271456770277404),(73,102158511920029105136517204),(90,117660227911766),(94,1099011915513610422),(115,180241),(120,138550679928919),(121,6715317473098133594126),(130,15089733908563463725062),(131,123615100178949695544115210),(142,6510280721),(154,1115162498626862568999740453831568170053509146),(155,1058448728716075162),(178,102265051283483),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,194621209362531),(206,117660630597718),(212,1425454),(213,10847144907794660253702),(218,100067236446375),(219,95668787273862),(220,100066833784966),(221,100067236438150),(236,16376332457),(247,10994520702001000833034),(248,90068884541281916531621932),(249,10994736881380184383498),(260,837765199746654346),(261,1053944579064430763),(262,1053937981860438154),(263,8965680623108684742715),(268,58830046847035),(269,12684107832),(283,103916131229862),(284,130845172359183),(286,6899906478036463263758),(293,517972787932512298),(310,963832448570540049),(326,14757656497436332810258),(327,11289920813158069854226),(328,282270278373146871828672757766),(330,828762948898177171),(332,76171255886775195822088342),(334,1099011913835520147),(339,837769598330101906),(340,1089973376620331187),(341,1089971177462849682),(342,1089973376486105234),(343,247614909629780805311978291224),(347,13724936100422196297810),(349,15089733922307694616582),(358,121508719665298),(361,134704335314994),(435,786454),(463,1049458024551973016),(477,14794739153262386675778),(486,53332153016342),(490,9335147000265929572564),(492,12027736550504451858438),(503,68916963067816319242567830),(514,869297544769175725),(516,12175328519691929477130),(519,76171108344370893549813914),(531,563000534983188533),(535,1071985919098724522),(558,209),(559,1098999819476074648),(561,2028466291749516060052333485178886),(567,12470404365078758055954),(568,12470512451469814947858),(569,12470512453668838203410),(586,68725651284021),(592,9298249009616112746663),(594,1134992872366907451),(598,436899747497435162),(606,12214534198),(625,1026940026482163865),(627,1094495120471548102),(634,436899197540294678),(644,1139544312159944886),(650,562985691509047338),(672,1026942225773822109),(680,138553297944732),(681,62128917250065),(692,194620672491619),(693,194621209395299),(694,16040878255),(695,1917155),(696,1982691),(706,9298249009618260492488),(714,259998239548003133278107533346),(715,1621357445551554600),(717,15638003880),(727,1139544861915439277),(729,508966138030858287),(748,13429734148749316948029),(749,2515288693821595332952751874785324),(750,13429788193594314154028),(755,130307833036972),(756,138554371571884),(766,4612203982967640916019),(782,3959660561),(783,1135024766325276758),(784,1675403390463148084),(785,1675407238955171892),(792,1135041812513849524),(796,5838921775),(800,127557845844085),(804,1139540462862344349),(819,62128917282833),(822,14351864145614343323654),(823,71939720181062681064751242),(824,14499438098204019736582),(825,1825580289944514897476308764278790),(826,14315123789751604543522),(827,2312442300355490579888528234397714),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(833,64684320575451787437424774),(834,282270278373146871828672798730),(835,2271877479334687806636249575604240),(836,14647165183078376472610),(837,14794739135668052885538),(838,14499591248083033849922),(839,3187043),(840,8228094636420488282251),(842,3186987),(845,8966135552647921811606),(847,16980312277),(848,463924643125338182),(850,3350835),(851,71938207552554434659352663),(855,463924643527843887),(857,80273610948710),(858,14942313105852063088706),(859,3219821),(860,14647165200672710262850),(861,3219787),(862,8670969634721743126733),(863,15052993570294320398402),(865,73753440677124285508771914),(866,1089951383434608754),(867,76473524271214491197866171),(869,3187027),(873,2515266406971510306941989988876316),(875,80273610948720),(876,702641815480746012),(877,14351864157160289263626),(883,8965959894120512471208),(884,1053922586415644778),(886,2271899778577775247328590166507581),(888,9334921798841869369497),(893,409875400350056518),(894,481941791085092944),(895,837771247530205330),(899,95668787273865),(900,105564793610287),(916,810742502202212376),(917,139104529875121),(932,1026919683100868776),(933,133605159788725),(948,15570763893),(949,67103316034420703403098247),(951,819735405792378934),(953,837749804301860922),(955,864771402066083904),(957,963869287847886934),(959,981864992377716826),(961,80273610948704),(964,35738087784477),(966,116010759078035),(968,73450877460088965743984778),(970,8633918497494601515146),(972,1135006073687965820),(974,71939757254709658328088714),(976,1139544861915447469),(978,9335106468968929001672),(980,9335115476168116633800),(981,9298249003020922060980),(982,127557845295161),(983,15089828501748160110606),(984,134702725243034),(986,68916963058801972490772634),(1005,837768498281513018),(1062,139104530137272),(1073,95665095704625),(1074,13429788191944845393964),(1075,68723839295544),(1076,62128917135430),(1077,26391433527313),(1078,102816283074587),(1079,102261024579611),(1080,119859250511899),(1081,100617260703894),(1082,584376615431939793531317059724),(1083,1058448728514674830),(1084,463901001410535466),(1085,103366643630123),(1086,828762948495417479),(1087,62126769504303),(1088,981870488190722141),(1089,702623118883528763),(1090,8043483027161620111416),(1091,101167351095319),(1092,68916963040788673358667911),(1093,6107389966),(1094,481917598943272974),(1095,1094477525801844870),(1096,109413085282471),(1097,11878801464),(1098,3691192334),(1099,837771247731761298),(1100,139104596893867),(1101,2028478672963555933725056765018140),(1102,127557778735257),(1103,139104530088114),(1104,851266649557827642),(1105,1053958323832209555),(1106,963850593868234838),(1107,851266649558089786),(1108,1134987379708313724),(1109,2028448957264014187371642338213922),(1110,1071985917487882413),(1111,139103590629532),(1112,869298093920985248),(1113,1139516820342284448),(1114,1139536064883155144),(1115,134154848501913),(1116,1094493469056270503),(1117,11548112178695171801122),(1118,64684652643872754857623598),(1119,14315123807345938333762),(1120,869297544769192109),(1121,16980418748),(1122,133606032556210),(1123,16309330098),(1124,1139516821147631770),(1125,846779546229497995),(1126,103366643826827),(1127,5838856217),(1128,824241204979908742),(1129,8781708627814328426662),(1130,1062978718233223343),(1131,139104530219186),(1132,139104530268376),(1133,837755299443515453),(1134,8781492448434473517195),(1135,8929206021953145167936),(1136,783706608773414958),(1137,1053905541636317280),(1138,134702188167317),(1139,119857237196827),(1140,16309330130),(1141,1425423),(1142,102265051201563),(1143,58337570707452373950128295),(1144,1876152),(1145,842274297670213779),(1146,138553096110173),(1147,1071985917487980717),(1148,35737886384145),(1149,986391133537132696),(1150,163425616307353245215308726278),(1151,981884780365078567),(1152,102816753819802),(1153,2028448957264014187361744988487686),(1154,2028404384168011861222355525255174),(1155,2170465435547780508135207559380998),(1156,481917598876090382),(1157,6899775873647336873998),(1158,463901001343385614),(1159,463924642386993199),(1160,1071985919098314891),(1161,1071985919098216587),(1162,9298262516566905512115),(1163,52780920610833),(1164,139102985822269),(1165,8191340775256492564627),(1166,15638044840),(1167,6442835983),(1168,8191345281055680061587),(1169,139104060407989),(1170,1071960626908471438),(1171,517946946456313882),(1172,1103514963975757970),(1173,139102986403949),(1174,16376332488),(1175,282280555275775397087943393298),(1176,127557845917849),(1177,1139544860908855483),(1178,11677474865),(1179,8633895914067066216462),(1180,563012083009683516),(1181,1094495120404332698),(1182,563012083009585200),(1183,999917328870465671),(1184,66800641758581733673107611),(1185,869295894964699288),(1186,8781713157805120503947),(1187,8634076146574324023500),(1188,1103514961828012178),(1189,6107389999),(1190,1053947873639292992),(1191,1139511873076895912),(1192,14497022057),(1193,7084382990303103352984),(1194,1089970077414260850),(1195,118759605280937),(1196,6752310067380087865478),(1197,56523849670887885788373074),(1198,5838921745),(1199,16616688732438838669006218255830958086),(1200,58337054090517623562469515),(1201,1135040162575352020),(1202,1094477526070509718),(1203,9002475032611641409558),(1204,1094477526070542490),(1205,869297544030929050),(1206,106115221528736),(1207,134154915750057),(1208,8966117539351138853014),(1209,8929066404873044705419),(1210,133605831188693),(1211,134154848641193),(1212,100059182391311),(1213,517964540790104090),(1214,999919527894032538),(1215,5838684185),(1216,1094498968359362743),(1217,828762948898046099),(1218,563003285842837578),(1219,247615514018863101733507317766),(1220,139104597278893),(1221,68723839270941),(1222,34760565358550211042435099),(1223,563012083009732682),(1224,6107389974),(1225,869298094524833945),(1226,58830046847005),(1227,134702725243050),(1228,213009),(1229,3959660566),(1230,68916704768357243251392650),(1231,563003285842771994),(1232,9335124487216131956941),(1233,1099011914909311159),(1234,508966138433773641),(1235,62129655578721),(1236,5838921754),(1237,8966176086144348250251),(1238,8966176069101918019757),(1239,1094498968963268755),(1240,4612194984015662948369),(1241,133605831123154),(1242,7969961829224554872966),(1243,68725987016733),(1244,9335147005764158841032),(1245,3691102215),(1246,102815948431382),(1247,100616656593031),(1248,68725987041368),(1249,869297544769020057),(1250,1269782),(1251,1139516820946133145),(1252,71939756700703673450618894),(1253,56630755123282),(1254,8781474434036165427342),(1255,48384350666807),(1256,999917878962176200),(1257,47832514355250),(1258,15053047623936685441062),(1259,15570763865),(1260,91816201084998),(1261,869295345343209638),(1262,8707921671313585160331),(1263,950360688727310483),(1264,3691200537),(1265,828762948696916136),(1266,108807456299914880440926278),(1267,10402586679),(1268,5369315345),(1269,133605830877365),(1270,106115154362518),(1271,8781713157805590659276),(1272,1067475172176052429),(1273,14831853656),(1274,139104530301148),(1275,50031738896426),(1276,999917329072144584),(1277,972895731106103367),(1278,68725987041360),(1279,14563418204),(1280,134154714284185),(1281,62128917282904),(1282,15638003879),(1283,134698563764284),(1284,133604757135541),(1285,869297544366366874),(1286,50583642390587),(1287,8670969634171383144587),(1288,414381198463688733),(1289,133605831123122),(1290,508963389251969098),(1291,35737819283481),(1292,101167352135815),(1293,134154915684535),(1294,1139539913106481325),(1295,1139544861848600780),(1296,15089828501748159987722),(1297,123617277192009961460531234),(1298,563009333156601885),(1299,2028456387322249135360833805762570),(1300,68726658129949),(1301,119861331779735),(1302,995415378108162204),(1303,12507189738243388162054),(1304,810743601982406702),(1305,73448811145479500027363354),(1306,7583907857),(1307,1139540462862344379),(1308,7584096348),(1309,58830046847058),(1310,999917878962077719),(1311,67792777975494571412511521292226674698),(1312,134697892724818),(1313,3874208114831176294440),(1314,13318846477486608433158),(1315,123616834470152191827386402),(1316,5838921742),(1317,106115490046112),(1318,2535581007851665260734022372622370),(1319,869295894830579872),(1320,56630687957006),(1321,563012083009781840),(1322,35365286459720864111280180),(1323,8966167083895043580058),(1324,999917878961684563),(1325,68725584314397),(1326,103366642786331),(1327,869298094457725081),(1328,517946946456313885),(1329,73148203431966121018425546),(1330,1139536064882999453),(1331,9335147001365508333783),(1332,73148203422957272563351750),(1333,15089733908562725429258),(1334,1103484725190959258),(1335,563013731606028348),(1336,8191327264457341984921),(1337,6241755206),(1338,123615616849935886723506194),(1339,102158438020457321854566470),(1340,2535583483430102762485912124850242),(1341,15705292974),(1342,170160127251588877270725156108039149387842),(1343,8966117537701804040339),(1344,68915893012521213693763723),(1345,12175328519692197920838),(1346,999917878961684551),(1347,58830449516621),(1348,7584088145),(1349,133605831139541),(1350,8966104026352293486731),(1351,8670969634721742938251),(1352,8670960626972128403595),(1353,13623754766),(1354,1139516821147566234),(1355,76473524199153047258488986),(1356,125358889951436),(1357,8929066404872709161106),(1358,846779546028187787),(1359,1058449279075721355),(1360,50033618018359),(1361,851282596369686674),(1362,68723839295536),(1363,6845898840),(1364,1058452027854921882),(1365,1094477525197996179),(1366,999917878961135639),(1367,481918149437308975),(1368,999920078253408331),(1369,70730351792736861997449354),(1370,599233709365916789913845137612),(1371,1094477526137757862),(1372,68725986951197),(1373,1621353597059530801),(1374,2150183021712667094620374800023562),(1375,2150183033198864495656684560629826),(1376,481939041164943371),(1377,8191327264457543041159),(1378,106115490046128),(1379,8929061901822569136274),(1380,16376070233),(1381,1026919682631098536),(1382,12415672368),(1383,139102986395829),(1384,63227757641747),(1385,1089990971155439762),(1386,14563418192),(1387,563003285574426704),(1388,125358889861273),(1389,1135040162575089844),(1390,9335124487215729164461),(1391,106114684551321),(1392,15973703895),(1393,9335119983616638746824),(1394,7584096344),(1395,14563549281),(1396,8929070911221921120426),(1397,127557845721241),(1398,73148203431966121018425419),(1399,2332739578841431260239334627360802),(1400,2028392006581302911773276692037642),(1401,1090000867967975594),(1402,68727060832347),(1403,1171478),(1404,1049460773465284818),(1405,134154915602585),(1406,972895730300797011),(1407,842273747780214938),(1408,1135041812513849533),(1409,1139539913106366621),(1410,1094478076094898330),(1411,563012083009781857),(1412,517963990832963654),(1413,133604757168309),(1414,139102717935797),(1415,139102986404021),(1416,30790016974873),(1417,1139544858761240749),(1418,1135041812513890484),(1419,134152767414364),(1420,12148154542),(1421,1049448676689633430),(1422,414381199000559645),(1423,128100688592944),(1424,116009685147786),(1425,2150183023526277184971203076702218),(1426,57128644878783260614418486),(1427,846779546028163211),(1428,117269494144196338226946082),(1429,14942272563556993163270),(1430,35738087759897),(1431,102816485294234),(1432,819754099772031030),(1433,986391685037899933),(1434,133605831155925),(1435,1058449279075868826),(1436,981904030141407378),(1437,1139544860908757171),(1438,1094478076094881962),(1439,8781708649257623699594),(1440,869298094323531929),(1441,1094478076094660755),(1442,601707171482019217629267410998),(1443,133605830910133),(1444,103366643761299),(1445,66498447071048940483936394),(1446,6107144206),(1447,8006855301971831169081),(1448,76472970805842434749694106),(1449,91812442529806),(1450,9297667978737956421706),(1451,68916963058810219499421850),(1452,9298023808193931911324),(1453,6899906535768877908119),(1454,599230082440861471039386992786),(1455,98416425255046),(1456,8966135548799832473746),(1457,563013732276863021),(1458,14564253830),(1459,999917328870326406),(1460,8191340775253002576006),(1461,1094498968963571890),(1462,1094498968963571893),(1463,16616688737389691836617105506075492358),(1464,73450582456316567458594962),(1465,130307833036971),(1466,8781438389294415822982),(1467,138554371711148),(1468,14831984737),(1469,73146875099734884410867846),(1470,9335151499467107565724),(1471,837731656990597167),(1472,517946396499173414),(1473,508942495712141337),(1474,13282160192860568485926),(1475,1049460773398061206),(1476,26391433494545),(1477,134706416558269),(1478,999917328870269063),(1479,8670987649669068832938),(1480,1139516821147066461),(1481,8412584591307564245127),(1482,999917324843294791),(1483,1089992620221554834),(1484,100062000963623),(1485,562982392705753130),(1486,522480785875066930),(1487,1139544311555645623),(1488,3154296849),(1489,385050),(1490,1425430),(1491,62129387085872),(1492,62129386684433),(1493,1425434),(1494,48384350765111),(1495,385046),(1496,3691372569),(1497,100065759461423),(1498,1425563),(1499,100065759461390),(1500,68915892971992665942253714),(1501,62126769537071),(1502,1237039),(1503,579413066993516285054074077322),(1504,62128917135374),(1505,56630687907854),(1506,61578490232846),(1507,73146875099735434166681735),(1508,55012618834602977764950150),(1509,71939498793112749145948328),(1510,8818534579561804955823),(1511,8781496958631842013354),(1512,133055739748507),(1513,864790096045736000),(1514,824256600088977543),(1515,102816283992218),(1516,117660629655616),(1517,102816753819818),(1518,1071958427885191337),(1519,76473487157030168680571050),(1520,995415378779332754),(1521,76473560948512811589664939),(1522,1139544861848338604),(1523,1139539913509036205),(1524,8781492448434943377550),(1525,1135026963334570077),(1526,2250768520160596942870),(1527,833266548525547670),(1528,837755298839748666),(1529,58829979648070),(1530,58829979648014),(1531,8966117537147685855366),(1532,8634076146023963771018),(1533,968374537145409671),(1534,8670987648018593210506),(1535,73146948904731627220058258),(1536,139104530301116),(1537,819718361281486902),(1538,100061397180470),(1539,9334921798841600958624),(1540,1139513522210095274),(1541,8781708649256550097071),(1542,8781708627814932406441),(1543,106114684625056),(1544,67103352950441142543122578),(1545,106115490029728),(1546,12684107824),(1547,16376070311),(1548,8670969634721742692491),(1549,1067475718978773158),(1550,589330187723269991831885406374),(1551,16443531443),(1552,1139531114798727325),(1553,1139516821147680944),(1554,139104060137653),(1555,1139516821147615401),(1556,8228225256203448934566),(1557,127557845835945),(1558,58830046847002),(1559,599230082440865976838977642696),(1560,1139544860908757149),(1561,486447590205251631),(1562,517972787932479526),(1563,127557845917879),(1564,1089987120784113843),(1565,134704335896755),(1566,1135035757280059467),(1567,1103483076057931942),(1568,1053925882802675799),(1569,1089954680358510679),(1570,1139516820946280621),(1571,8929061902373466046630),(1572,15772401839),(1573,65289927187896921448718471),(1574,963832448436019247),(1575,1071984816164249742),(1576,119309226221622),(1577,999917328870744248),(1578,9298158927726081425501),(1579,106115422724249),(1580,9334899240155627520048),(1581,100062068351030),(1582,819740898048262171),(1583,284756435760206043108948066333),(1584,73146875104243433854066857),(1585,1076478522535624838),(1586,463924093771964433),(1587,999919524135018579),(1588,517972787999858726),(1589,138546787393617),(1590,85768417189916),(1591,869298094457921712),(1592,4827778044664619290737872855204008),(1593,57181517570086),(1594,1071985919300223194),(1595,130857656164570),(1596,999917324843663443),(1597,73146875086226835918618791),(1598,138546787311687),(1599,8191327264457475932294),(1600,134152768118934),(1601,71939794188743396533059756),(1602,1044936280902115478),(1603,9298230999068712468650),(1604,4827778040735130712100415426609286),(1605,71939498851661743459262606),(1606,8412584591307564245094),(1607,58829979664410),(1608,58830449500202),(1609,981870491076845706),(1610,6567734527056520831059),(1611,589328374592853540312551121064),(1612,846779546229465235),(1613,968375087236792473),(1614,522480785270988887),(1615,1139541010403442861),(1616,8965959894120512495790),(1617,8781496958631842013357),(1618,124806650757288),(1619,8412557571359201657000),(1620,68915413320611904489603206),(1621,869297544769167533),(1622,1135041812513841332),(1623,133048558297169),(1624,869298094524981417),(1625,106115489980585),(1626,8043694750228364476572),(1627,1058449279075877039),(1628,9298249015117093372074),(1629,8966117539351138852999),(1630,8191345281055143190685),(1631,972878682971144252),(1632,68915671624569631903293594),(1633,869291496448426136),(1634,1094478076094898346),(1635,127556302331993),(1636,1094477526137757831),(1637,68915671629080378624761991),(1638,15638143144),(1639,139100570443957),(1640,139103053717688),(1641,869298094524825752),(1642,101167351849095),(1643,1062970472097464460),(1644,9298262511619103187123),(1645,8781492450084345192587),(1646,8781474434036232470663),(1647,8781501455634198216843),(1648,1058470170803429546),(1649,8670987630975357599883),(1650,9298230999068712509610),(1651,999919527893614667),(1652,968375087236792467),(1653,8228225221566617763974),(1654,310374574777248958692169823461098669621382),(1655,76171255904794542201036980),(1656,71939166783244619765596315),(1657,517946396499173398),(1658,124806986391724),(1659,76171366630310925731004551),(1660,1139513522210095258),(1661,1094495120404078731),(1662,31339772698638),(1663,1053941280395296874),(1664,824254950418882710),(1665,6107389969),(1666,846779546028318867),(1667,76471457992662411950399643),(1668,6789226069127194706055),(1669,119857236893723),(1670,119857236893710),(1671,139104530268344),(1672,119853948862539),(1673,1139516821147631786),(1674,1139544861982597307),(1675,117659959230487),(1676,8633913996085943459883),(1677,98967590600800),(1678,837755298705260571),(1679,963872585039691799),(1680,684577383084515351),(1681,8633895931661399801870),(1682,68915413320611903080284176),(1683,98967590600806),(1684,1139516820946329760),(1685,463901001410535438),(1686,463901001410535441),(1687,837701420219498543),(1688,130305751867434),(1689,8966144560948835467414),(1690,4966629423),(1691,56630687907887),(1692,136123914136696357036982884273683326713862),(1693,42041805156286080216497951413611749590),(1694,2029367053930761338907),(1695,35738154885145),(1696,265742617134940179),(1697,2028404386283927211470834052063238),(1698,138554371309709),(1699,14905496164052754554914),(1700,106115154460838),(1701,968367938397724810),(1702,134702725259445),(1703,3221610534),(1704,52780920610863),(1705,14942159963120948363279),(1706,1004423119869763607),(1707,7895715417587735379982),(1708,14351864159359312551942),(1709,1876184),(1710,1053892346422886414),(1711,4612194984015730008111),(1712,837769598330101899),(1713,14831853648),(1714,589316285113278448538756702378),(1715,1099011913835569335),(1716,1076485117055426698),(1717,563012083009323025),(1718,8781442908838773768327),(1719,3154329617),(1720,481917598943272977),(1721,2271884921483841162234270367137826),(1722,122408351372412926619615298),(1723,2373324208112046637570628149190690),(1724,64682143544366676509900848),(1725,270248417060904986),(1726,123315045737123898500644930),(1727,963832448436150321),(1728,8781708649257690808459),(1729,6863017558368784269427),(1730,222109000056931),(1731,11289920815357093109783),(1732,64684431138816591129526358),(1733,2535548808413768866215935795871778),(1734,1094498966614499475),(1735,7895909093815544946774),(1736,4340913557165266249597701724053590),(1737,65288783413194361027068039),(1738,119311373836374),(1739,963856087936098331),(1740,563012083009732650),(1741,13724936100422196035634),(1742,62129386823697),(1743,8966135553199758000274),(1744,6510313489),(1745,68725986533393),(1746,7895909093815544889361),(1747,100067437764742),(1748,20605366674244735598591584104089976866),(1749,7896075762190894997590),(1750,71939314343690258917744775),(1751,1071953480082833423),(1752,106115020071065),(1753,265738769448411174),(1754,7896075754493575372886),(1755,792729753094307879),(1756,133605159870645),(1757,563012082338586641),(1758,7895769475629287972881),(1759,563012080190840879),(1760,68723436568605),(1761,64684652639370260715405398),(1762,9298249009616112738471),(1763,139104530170044),(1764,139104529817769),(1765,1237006),(1766,436899197137412125),(1767,8781469930986696687784),(1768,963875879145406512),(1769,950361788171845811),(1770,71939314343690258917744806),(1771,794705),(1772,9335156000865027162198),(1773,963833549357342806),(1774,64684283546847403920375894),(1775,68915671624575129729958038),(1776,9335147001363427688605),(1777,66497856833793073716871316),(1778,6443163703),(1779,139102717911193),(1780,9297978754050212683823),(1781,1237018),(1782,35738154819601),(1783,344402312907429860285413133392519485407385),(1784,71938207552544535900512311),(1785,68916815309192502525001883),(1786,12214599767),(1787,960671696029278924051612762146),(1788,8781492447334156582958),(1789,222849156487367541195838472207),(1790,73148645865531383636254767),(1791,118760746188969),(1792,8412688191692991824041),(1793,1135026963334570064),(1794,68915671624574030218207382),(1795,128104380047494),(1796,5132001815666009638241422454038681),(1797,869297544769151130),(1798,794716),(1799,6510313488),(1800,4243233078744013266991),(1801,400868200960679950),(1802,53332153073678),(1803,53332153073681),(1804,6107144214),(1805,8633923006042299809964),(1806,76473265958251212253388978),(1807,67404698835508679593369687),(1808,16375947353),(1809,6789226075723257692294),(1810,564556275254154755074738684050),(1811,74055672641001777280737450),(1812,105564793552910),(1813,1135026959375114256),(1814,432375804018941966),(1815,864791190456098830),(1816,1134992875521056829),(1817,119857237327899),(1818,981853445760491600),(1819,138553095626844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570094,get4 s2570094 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570094 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37b271cc10302b5 0x38ee71c8349069e 0x38ac71d81df1c51 0x38a60d480791c6e) (w 0x1c3c71bc5291b41 0x38f63fd8e3b8fd6 0x33f41214e299c52 0x1c4447cc26511f2)) (q (w 0x38a42ab87e90f7a 0x38bc0d480791c3e 0x382467ec1a900f2 0xdec6f783489c13) (w 0x22742cc83c89bdf 0x386c56585df064e 0x37bc6838c9f068a 0x148c33086630c5a))) (q (q (w 0x356c0b3837b1c1a 0x33f470484e91bce 0x33f640f86d2993f 0x6a438a806d11f1) (w 0x327e64f87c10fda 0x2172683ce331745 0x209c3c7884318be 0xd3262fc763100a)) (q (w 0x1afa6f7cacb1be6 0x6da6f9c5370a66 0x74427480ab1b26 0xc6444e80d705e6) (w 0x1c44036823c9b27 0x364c66c423d8fd2 0x326c27481670c7e 0x327c18c8e1f047a)))) (q (q (q (w 0x23cc02c423d8352 0x224426640598632 0x7446c984891123 0x22740b382a105e6) (w 0x155c64d84e901ae 0xc64479823d00b2 0x2d4c1794059993e 0x8f66538e0482cf)) (q (w 0x3852256c1170959 0x327e03c863918b6 0x67464f86390f81 0x364e02c8c9f8352) (w 0x38160ae80b102cd 0x266438a4e0980f2 0x1e43848e049c3f 0x364c714c1a90632))) (q (q (w 0x35c18c81669b27 0x1c3413288f90f6e 0x252c3df4e2f80f2 0x252c38948f991f2) (w 0x23e603c855711f2 0xbcc61d81d11121 0xc6464d889d0c7e 0x6a427488f901ae)) (q (w 0x1640d488919c5e 0x252c40e48f99b26 0x38fe51c87e09c5f 0x1f4403c888b0fd5) (w 0x6a46c9855711f2 0x3243df405980b2 0x109437648f99016 0x18fa376c64d0ca2))))) (q (q (q (q (w 0x107427f4a6d94da 0xd226c9c5270ac2 0x390e1bc8e4183f6 0x4b26c4c1231b11) (w 0x38c2722c0090016 0x33e2723c39910fe 0x37ba67cc011194e 0x375c70a4def8e92)) (q (w 0x8940a54e4980f2 0x3902725c3770692 0x2eec38f4e4186ee 0x288c6be4e4d9bda) (w 0x394603c8e389c9f 0x902079c07901e5 0x4c6924e5380f2 0x77c7294d25801a))) (q (q (w 0x24d460a83491cab 0x1d2249ac1a9176a 0x2c0974bb5858e 0x45c3db4e578012) (w 0x396e14386c49cb3 0x198a49ac935193d 0x17961c4854b0bca 0x190c42681d1188d)) (q (w 0x38963a48e24993f 0x24d2711c1771c45 0x40c48549359c52 0x242e0d4807902b6) (w 0x38a62b084f70885 0x242e48587090351 0x227407f81d10e0d 0xf62383c31905e6)))) (q (q (q (w 0x1a6436081f3121a 0x44408a8b2b0cf6 0x1a0406643d9875e 0x24d44858890819b) (w 0x13a438346818352 0x2b3470246c181ae 0x28640ba470780f2 0x193a448c345119a)) (q (w 0x1e4716490b857a 0x2b3666c863e926b 0x24f249ac9350f81 0x19a459f4b2b88a2) (w 0xc7c314863e967f 0x39760d18c7299b3 0x19e272fc3d30b19 0xe1c3ed4e618082))) (q (q (w 0x151c3314e638712 0x135c22685629ccb 0x3400986d69ccf 0x119c3034e698022) (w 0x1ffc4554e6b850e 0x22aa736c81f0efa 0x22ae3c78843100a 0x39be42d85291049)) (q (w 0x8be1c6822f0299 0x19a42df82231905 0x18446e986129ce3 0x46408d86789ce7) (w 0x1abc2d082448233 0x46e0d180791a6e 0x100c2d0cbc10fed 0x1fa42ab80790fd6)))))) (q (q (q (q (q (w 0x1fcc3fa879f0236 0x19a403c89c88237 0x16824e4c7f30f72 0x168633485c507fa) (w 0x16242c784e911b1 0x1fcc2d085650ae2 0x11341eb83d88b43 0x267c2218447141a)) (q (w 0x29e42ae43d98a52 0x16342fd83e70872 0x15942b885c70b12 0xff41ff85c50b82) (w 0x16843fd852907b2 0x34ac12281df0426 0x1fa42ab80790fd6 0x1dd43f786691392))) (q (q (w 0x1fcc0d187ed0fce 0x38021ecc59d0f72 0xf6408d43e78d3e 0x1a043dc879f0fda) (w 0xf6645d83068237 0x165a21cc6290c79 0x11340d281c3148a 0x2b4461a8587080e)) (q (w 0x159c1e98d3714a2 0x1fa42ab87ea834b 0x157603c879e8387 0x29442cbc4510fed) (w 0x157436087e90fe6 0x1a0408d87ed00b2 0x46e232890280b3 0x39c42aec5050cc5)))) (q (q (q (w 0x27da2d0c6690b7a 0x14ac4ca468183d2 0x4c72d86808d83 0x1f6c006801119fe) (w 0x249c390479f9662 0x348c714826917e2 0x1e46eb85f91472 0xe9c0b0834f18be)) (q (w 0x198a3f3c4f1075a 0xe0c11689930a9e 0x75c2cd879f077a 0x1a7c6f388f10fce) (w 0x156444e858f09d2 0x884565479f89e2 0x2ba445dc1d70fcf 0x379c3cf83711846))) (q (q (w 0x13c42ac84e9113a 0x163c44e479f91e2 0x68c7088589101a 0x1f0441b88310ace) (w 0x24223cfc79f1066 0x214c42c80790346 0x1d3a46cc7e30f9a 0x252c360c7df0d82)) (q (w 0x1624e4c3ad02c2 0x2b523cfc1a90f3e 0x392405a49f79bae 0x2b3c5744a458352) (w 0x15840ef852317e3 0x96c03c8dd70482 0x31a2691c3711846 0x208c2c78d378346))))) (q (q (q (q (w 0x155c44e88250f7e 0x1646918a4511b2 0x2032522c79f0352 0x20c440e8e110aae) (w 0x291441987c1106e 0x16419281a90f3e 0x96c03c8d2a8f3f 0x32430f49c99392)) (q (w 0x2094143855705ce 0x1abc30f4a458fbe 0x159c2c4858f113a 0x27260d189c9148a) (w 0x1e42ab81a50c3d 0x357c2d484030f7e 0x1f243e781e90ace 0x27243db876d0f76))) (q (q (w 0x264c3af41a591b2 0xa1c557834f06ba 0x1f1c427885310aa 0x13e4303461f8fba) (w 0x7a4143833b0b52 0x6960d2861e89f3 0x20942ab86391029 0xb1c70d461f9bfa)) (q (w 0x13ac58a8b010322 0x187a275c9310c7a 0x1efa30fc1a318d2 0xf4c3de85571452) (w 0x1f3c3a685670b0e 0x204a30fc61f0f92 0x28a441185570c72 0x1f1c42788550ebe)))) (q (q (q (w 0x28a4414461f8c3e 0x1d9472e88190aae 0x1f34429885910c2 0x315c275858f0c3e) (w 0x6a402c81a50352 0x69602c83250f3e 0x77c1b78db115d1 0x28a42d487d70eb2)) (q (w 0x155c40e8d1109f2 0x20e47088567101a 0x20cc3e088371062 0x1e7c0d48059034a) (w 0x13e6084815a834b 0x187e3888da51035 0x166a3cfc4031469 0x13b473988d9831a))) (q (q (w 0xc9442686251a1e 0x291603c84f89393 0x3432580c7df0ec2 0x272258ac7d500f2) (w 0x27260d280590ade 0x348e1c1837f1949 0x36960c8837f17c9 0x164611872b0349)) (q (w 0x272602c83251392 0x379e16182cf0c25 0x1b5a58acb4d1629 0x4c00680111656) (w 0x24c26feccff0f32 0x75c6eb8ad595aa 0xc944788dfd1c03 0x2b7c6d8822904b6))))))) (q (q (q (q (q (q (w 0x1644e483250752 0xe3c0c68a4e9bfb 0xea456f82291bfa 0x37f64e48059064a) (w 0x38463f081e910ad 0x2d2714cdd70ac5 0x222c3f24de99bd2 0x39d62ab8e029cb7)) (q (w 0x37f40b08dd71bd2 0x37a64e481a900b2 0x37f66f785570ef5 0xd325a0c36b1681) (w 0x2b2c3a486190a22 0x2d042ac8e01194a 0xea41b688f115be 0x75c6f74e77864a))) (q (q (w 0xdb473b8557113a 0xc944788c570752 0x69402c8adf1682 0x39d430f41a59bd2) (w 0x5840018dd71683 0x19a44e48de9034a 0x29143ac41a580b2 0x203452888309393)) (q (w 0x2a243cf881d0aae 0x69438a8833106a 0x311a0d2c1a900f2 0x37a60eb81cd1a1e) (w 0x2b52712c0131c49 0x5841d68a4f03ae 0x1f8256acdd70622 0x6644848b7f96fe)))) (q (q (q (w 0x381403c8dcb05e6 0xc4456a8b0100f2 0x24260d48059034a 0x2d7c0958e4319d9) (w 0xdc444888c301a6 0x1564448c31111e6 0x96c03c816701ae 0x69418881a91846)) (q (w 0x28e256ac90900b2 0x35c30f4b018a72 0xeb40018b408c3f 0xc444e18dd70cd2) (w 0x73455b84ea9683 0xc441b6827903ae 0x6944848ad51682 0x187c0b344eb80b2))) (q (q (w 0x96c27583a90006 0x270c56a80791682 0xc440d486691212 0x1d620b3c059034a) (w 0x1c540b084eb8c3a 0x187e18883ad0c3b 0x187c12d8d710e29 0x69441980590fae)) (q (w 0x23d230fc1670352 0xd3c40689390aae 0xeb41d388390006 0x1644e186691846) (w 0x73435382ee9213 0x1641888669149e 0x8b42838a368d4f 0xbcc0e68d1b1c16))))) (q (q (q (q (w 0x203435380031122 0x2c643cf881d0aae 0x20d430f89090e2a 0x69418881671066) (w 0x1d7a0b3c0590cd2 0x227403c80b514a2 0x375c52283ad03ae 0x292405a41a5938e)) (q (w 0x1d3c5a687d50aae 0x1e44e381a50f6e 0x69602c81a9149e 0x271c0d289c90fad) (w 0x21420d2c0590352 0x77c2e085c70bee 0x3194221824107fa 0x2b2a30fc06d0cd2))) (q (q (w 0x32947388c870afe 0x1e470a46a78cd2 0x1f2c0b289a89123 0x2d46d8889108a2) (w 0x17e42e98a429123 0x1c7c2228ad70bee 0x375c03c861f0e46 0x2d444886a7037a)) (q (w 0x96c1d4822902ce 0x69402c81a9075a 0xea416788b68ba7 0x22460eb889c8c3f) (w 0x59c2e9861f0d4e 0x1641d683a90452 0xeb412d8935034a 0x2ea20d2c0590352)))) (q (q (q (w 0x2c543a745d384d2 0x31743db461f9a1a 0x1e40b08a4902b6 0x155c30f49098352) (w 0x1e40b08909016a 0x6960d280590352 0x1b5c00a83fd1469 0x3400980110b8a)) (q (w 0x3294641857f1596 0xc940d2461f8cd2 0x31d46f741a580b2 0x2b2a484cca50cd2) (w 0x32943348b3f18ea 0x2114580875c926b 0x346c3cc8c871596 0xdc41b5836d194a))) (q (q (w 0x144c65a475d8cd2 0x9e455481fd115a 0x19a44e1875d074e 0xc940d2805902ce) (w 0x218c716475d80b2 0x23d470687c1106a 0x1d7403c83211386 0x69402c83710352)) (q (w 0x1d5455c881a938f 0x19a470083ad0006 0x272619089c31bae 0x37d44064a4386e2) (w 0x271c2ab8a4315ab 0x271e02c875d034a 0x1982521c89d0ab1 0xd1428385131c4e)))))) (q (q (q (q (q (w 0x141e3348a9515d2 0x1e428381df0481 0x27241d3825b0352 0x75c5218557031a) (w 0x1d7419089c7074e 0x141e02c8167034a 0x141c3e08df11019 0xe9c0eb8a430aae)) (q (w 0x1d7419089c70752 0x167402c8669034a 0x15fc71241a582ce 0x141e1bf8d230b42) (w 0x141a2d0c2c313c5 0xc442d045078706 0x286406781728ebb 0x2d7a4e3c2f105de))) (q (q (w 0x1c0a4e4c2f31a12 0x594134870d0212 0xff403c84429487 0x375c3ae86a711ee) (w 0x156428381a90cd2 0x1640b381a50622 0x20d44318e048a0f 0x69418880790a0e)) (q (w 0x110a283c1a900b2 0x1c52353c0791bae 0xff43538835146a 0x326c161861f11ee) (w 0x6a418886690a0e 0x141e02c8167034a 0x35c17981991a9d 0xe9c12d81a90ab2)))) (q (q (q (w 0x1640d283110a0e 0x1d766cb87d28c3f 0x27744e38b531391 0x187c13c8221045a) (w 0x264c1d3825b00f2 0x59c0d485070752 0x141e02c81a50622 0x15fc2df833d13c5)) (q (w 0xdac1b68e25194a 0x32d4456461f8cd2 0x326c149890903fa 0x2382484c6690ab2) (w 0x286446681991a9e 0x230c00149c985de 0xa4c3348ca70ef6 0x2aa428988ac8007))) (q (q (w 0x242457089c90006 0x187c1d483a704b6 0x19a428388f31386 0x1640d2831102ce) (w 0x141e0e8889c8007 0xeb40e68dcb05e5 0x187e03c831102c2 0x327a484c4110309)) (q (w 0x27260c682f301de 0x90c03c8a4302b5 0xe3c03c89c90332 0x1c524e4c18d0316) (w 0xeb2275c7d709d6 0x6a430f83111392 0x37a40018059034a 0x634188861f071e))))) (q (q (q (q (w 0x6940d480030316 0x3bc498461f80b2 0xe9c0eb81cd05e6 0xc4430f89c98752) (w 0x187e02c81a50006 0x308c1d3833d190d 0xbcc15081cd0ae2 0x62c33480d71936)) (q (w 0x351402d4a358622 0x614095820713ba 0x1564484818b06e2 0x26fc18888f3146a) (w 0xc03e861f1392 0x1640b381a50622 0xe0c1bf8e248007 0xd1c466812c80b3))) (q (q (w 0x61607782f282cf 0x13d20d2c45f0cc1 0x1dfa27ac4d90176 0x187e0098011001a) (w 0x1cba4dfc8451cd1 0x21424e4c725148a 0x233c4e449dd87a6 0x2e8a4e4c2350006)) (q (w 0xdc44e48a358eba 0xc4c11a800319a6 0x290e5728d069393 0x290a56bc31319a5) (w 0xdfc02c8c9f09a6 0x22bc1898ad706e2 0x8d400189c90aae 0x187e410861e80b3)))) (q (q (q (w 0x3822457c13d0cc5 0x272618983a704b6 0x1faa02cc059070a 0x1fa43fa855717ea) (w 0x158c29184d91606 0x1cc45e985970ac2 0xc5c18682350006 0x21ea521c05900f2)) (q (w 0x222c12287d11142 0x155c17987eb0332 0x56c3f480b10206 0x191c52188cf02ba) (w 0xc02c80790e62 0x2d340e1487b846a 0xc3458641c3919e 0x21ec0e187509487))) (q (q (w 0xc02c873100f2 0x2b2c6894059846a 0x21ee38c8d248387 0x23d42ab8d8f1035) (w 0x2c56116827895af 0x2d0642f85390ec5 0x31763a284d91035 0x7340eb8ab719dd)) (q (w 0x1c94580874098cb 0x8d4001894298eb 0x38944e482290702 0x272411a88f10b42) (w 0x2a4c28f45a18626 0x1c4c2e988269907 0x4ec61d8dd71906 0x74460782ef028a)))))))) (q (q (q (q (q (q (q (w 0x286c61b858f03ae 0xdbc1878e2909a6 0x320e2d080791392 0x38ac669cd030fc9) (w 0x375c2b08ced8a52 0x27241b78c8309e2 0xc3c0c68c649907 0x8d40018cc318cb)) (q (w 0x62c0c68c83071e 0x1cf22d0c9c90b42 0x1b438949c989b2 0x320c13482429907) (w 0x1cc2641c8270e26 0xc02c85a1119e 0x155c71d4cc3846a 0x16843fd8cc30fd2))) (q (q (w 0x23c43a4405980b2 0x330e3a488d68b43 0x2cd4683c59909dd 0x1b9a684cd0f109a) (w 0x16dc3c84d238626 0x1e3404b8aab1302 0x19ac17880df001e 0x25923c8c2a11992)) (q (w 0x25c2904d25804e 0xbc40d880df0f1a 0x37a6a2c30f13b6 0xbc430c81b10902) (w 0x145a6a7c30f13b6 0x16d4305860f08be 0x35c454985c29ae3 0x36ac1d38221045a)))) (q (q (q (w 0x370403c84510eaa 0x1dec40d87d3102e 0x58a6b8c27d01c6 0x148428b8d8f827a) (w 0x61c06d876a9b2f 0x1d244b68d970822 0xa8c6b8847b11d2 0x233c33589e3052e)) (q (w 0x8d41c9805901c6 0x13440188b668ed7 0x8d453d496d85e6 0x1dac1c980591ae3) (w 0x16d46a2476b8626 0x341c31e45b59a9e 0xc3c23c8c3b1436 0x2a4c6b185169a0f))) (q (q (w 0x38c1c980591a0e 0x8d42da845100f2 0x19ac071876b102e 0x16d61c98059119e) (w 0x16d440a8c4d1279 0x233c40d881708a2 0x24244e2893a8b6b 0x25b405880db01b2)) (q (w 0x35c4484c30f08f6 0x1dac2da839300b2 0x202c4a587d28b6b 0x18f4272859a8ed7) (w 0x341e1898a1b189b 0x166c6a2c9f7186d 0x278c6838c3b18a6 0xe4c02c82350626))))) (q (q (q (q (w 0x341e46785b50ed6 0x22e26a7ce5b1055 0xc3c0c589db13ee 0x30ec5158a1a9ac7) (w 0xf7c4fb84c89ae3 0x36c6b18d7118a6 0x1326187839300b2 0x25b40e88c3b0c79)) (q (w 0x16426482f105e6 0x1dac683830f0726 0x20aa264c5b5119e 0x1c322dac7e5022e) (w 0x5640348713022e 0x27fc61b476b82ba 0xe9c0e8836f11ea 0x1b9c65087911212))) (q (q (w 0x28aa484c313156e 0x30dc4c0879108f6 0x276c0e882f10ade 0xa844848d23061e) (w 0x16411a84c90f23 0x31ba264c0e30726 0x293c13c816306fa 0x8d44f149098322)) (q (w 0x2422683c31313b7 0x2641568313046a 0x242626480e31a0e 0x3712540c3811501) (w 0x348e1798d0791e2 0x1c826b1c31305e2 0x24246b14d7188a6 0x63c25049098992)))) (q (q (q (w 0xc3c264818d188e 0xa644f149099212 0x1eaa14cc31311e2 0x33bc2cd83bf07ea) (w 0x1eae18989e30526 0x205a6b1c36f02c5 0x365e40d880b15ea 0x242426482350f55)) (q (w 0x134c57c8d969b57 0x2e2c19f849d0a36 0x12841d386311a92 0x1646328c370c7e) (w 0x63c0c684d30726 0x24247148dab061e 0x32a2264c8cf0992 0x2f92318c011001a))) (q (q (w 0x28ac30849099626 0x205a589c625109a 0xe0c3d04ca995ca 0x365e3128c168f43) (w 0x36ae18984d31099 0xbbc4f181cd074d 0x13246d58e289b8b 0x37be16382ac9b57)) (q (w 0x6dc4f1800b0559 0x18fc3178c4703a2 0x38a42698313186e 0x36ae6d584c9046a) (w 0x58c50e813d1551 0x30dc0eb89e3194e 0x230c1898ac51496 0x7346534df186e2)))))) (q (q (q (q (q (w 0x230c61182f105e6 0x37c42f64df586e2 0x8d471484d30cd6 0x36ac071839300b2) (w 0x5cc6a444c98992 0x1d240068dab8026 0x37c66d883810022 0x1d3c700c10b0fa9)) (q (w 0x23c46f889929c0b 0x260e06789829be3 0x382658c82cf1589 0x134c61b858f0ba5) (w 0x132438087410aa6 0x37c40eb8ade8ba7 0x2ef407e4df182c2 0x278c2cd88e507f2))) (q (q (w 0x134c61b8df10c7e 0x38562e982351c52 0x62c0eb838f1589 0x30dc3a58df11c2a) (w 0x37c62e98e2909a6 0x389e47884a1188d 0xa6452780ef1435 0x37c4713818d1c12)) (q (w 0x2dea14cc2350ba6 0x132c17980310142 0x174e06b8c9b099e 0x2dee4f18c7b188d) (w 0x30da63dcc3b0c7d 0xc4c14c4df181de 0x297c39d8de08533 0x1cee2648299070a)))) (q (q (q (w 0x1cec0348b53188d 0xe9c12d87011632 0xa641c28a5f046a 0x1c9239dc3130992) (w 0x1324397873b148a 0x365c0c28ade948b 0x2914188884d0e56 0x26443ab41858532)) (q (w 0x392451a42999336 0x27dc2e9473b8e76 0xe4c02c82350e76 0x61652281850622) (w 0x3194562836f18e9 0x8d43a287910f56 0x614264839300b2 0x174e2e4864c8993))) (q (q (w 0xbc40e88df10759 0xa8455b86e71942 0x6142648311046a 0x116c32887228dcf) (w 0x315428d8c5f0ac2 0x18fc30d8929122a 0xd3c19f80ef01ae 0xe9c1d68d4905e6)) (q (w 0x1eac0c68c650942 0x16411a88f111e6 0x61418889c30726 0x388a188c4c90dce) (w 0x4f454a44c9840e 0x9e458a8221146e 0xdc41d481631846 0x9e40eb8d4484f3))))) (q (q (q (q (w 0x6141888c23046a 0xea46f88df484f3 0x9e40eb818b06e2 0xc440c28c231c2a) (w 0x14e463641858626 0x136440b427998d6 0x24e441343118e82 0x1cbc26c87d28dcf)) (q (w 0x1c9426c87548e77 0x1e4603687208eaf 0x1c223e9c5571975 0x15f452b4709846a) (w 0x29160b58d46946b 0x398a52bc1231c81 0x20f46464a5f86f6 0x273633489cc907b))) (q (q (w 0x321262fc6691b59 0x26464c4c75861a 0x32363348dd4990b 0x2bc22cac5750b29) (w 0x15dc2ed4af182da 0x326618b8c9e8bb7 0x257a64fc7ff19f9 0xc4c677495f82de)) (q (w 0x25064a083489943 0x3262250c8f10941 0xc244774c99831a 0x32ee229844291df) (w 0x2aca677c45314a1 0x2fe4243849b0786 0x2e340158b5c9567 0x2e361138aca96bb)))) (q (q (q (w 0x15ba0e1c7490385 0xc246944cfd8b56 0xbc461c896c9a53 0x30e62e4883292db) (w 0x20ac3b380691699 0xdbc5994d458e46 0xdf61be8d1a9667 0x168400680111b55)) (q (w 0x23c41b58c650b43 0x208a632c2290626 0x11545284d4787a6 0x36ae1188c8688ab) (w 0xa326d6c29f02ed 0x17ac2df428d800e 0x22c61c088b09bab 0x38aa6f8c3cb1479))) (q (q (w 0x7e412a4e0988b6 0x31860c68c609c2b 0xe04716c275074d 0x390608189989c77) (w 0x145a6b5c2691ad5 0x134c52c4e4388f6 0x39261878c6094b3 0x32942bf87490c25)) (q (w 0x31ba32fc7a10cbe 0x30741294c6f86fe 0x396e1878bca983b 0x33a2731c2770759) (w 0x91c1a24ce9853e 0x7d45654e6985de 0x39a66538e689ce3 0x259273ac175190d))))))) (q (q (q (q (q (q (w 0x29324acc2a112b2 0x161a526c78b1006 0xde467c459f8b3e 0x7ec67c4e778692) (w 0xa7c0ba41fb9cee 0x377267cc349068e 0x8146c04ddd81ae 0x80c14f834c9b03)) (q (w 0x39e62a3851a9cef 0x39ee3fa8c8f0fd5 0x39860c180191cc1 0x26ba485c90b0731) (w 0x126463f49af8546 0x181a73ec489077e 0xd3273fc16f02e2 0x39de73b820302ee))) (q (q (w 0x33e273ece7d16cd 0x2844ef4b27964e 0x2cee1638b3a93bf 0x3a063fd85390ea1) (w 0x1c4a741c2f70731 0xb241c54e8588a6 0x27404f86188717 0x46e235811a9d0f)) (q (w 0x9ea107c357041d 0xc4267446b83a6 0x7f42f18af29d13 0x2d760058b5c8bc7) (w 0x1862745c2010699 0x3a3e1518e8d88fe 0x2da228bc40d0a2d 0x4ac28e4b6981b2)))) (q (q (q (w 0xfc41ef4e91881a 0x145e28b89469d27 0x39d2526c5c91499 0x184a73ac179030e) (w 0x254e31f81d912a6 0x36763858d9d0f95 0x5d274ac8450791 0x30b44154e97840e)) (q (w 0x10b42094e9990b6 0x1b9e37388248827 0x289274cce9909fa 0x1fac3fa87fb0b92) (w 0x1c0a512c7f70ea2 0x1ac3894e9b80d6 0x264474fc15d1d3b 0x3a8e08b84fc9d43))) (q (q (w 0x39a752c06b0e45 0x100c5084ea78172 0x86610c88269423 0x3aa61de83bf0a99) (w 0x2832755c4611475 0x27f4756c88b0876 0x32fe17b8cbe9d5f 0x26d600580991369)) (q (w 0x326a37fc0990dfd 0x255c6074c9b8632 0x3abc70f49578646 0x2072757c523022e) (w 0x3abc758c82716f2 0x3ace4cc87229d5f 0x3abe757882b022e 0x6a261ccc391069))))) (q (q (q (q (w 0x3ade0c28eb59892 0x3294731c3211cc5 0x3ae60b08db11162 0x263a10cc21910ad) (w 0xf6c4444ebb8806 0x28b61de8a2c9113 0x3a8a561c0db1585 0x2bf64c880b115fa)) (q (w 0x24b21cbc267072d 0x24b275eca2d0c4a 0xe743f64ebf945a 0x3b0e51c88269d83) (w 0x3b0a762cafd1039 0x29941f88ec515fa 0x18946ad863b1d7a 0x15ba57eceaf0a46))) (q (q (w 0x220c3fb47a18f42 0x20cc50887589107 0x3af62918afd13fe 0x3af440e8a03104d) (w 0x3af657e84d30a46 0x20844748eab1081 0x3abc2918ebd14ca 0x6a2410cafd09ca)) (q (w 0x77c19c48419c5e 0x43442085eb0b82 0xd3c269855f0eb2 0x4344ff881c821b) (w 0x2df42a78433085a 0x3abc4108625093e 0x20ba086cafd0a46 0x13940868a650abe)))) (q (q (q (w 0x148c7578afd09a6 0x28ec30d86c2821b 0x2562361c4030ba6 0x2432410c9651d12) (w 0x68c385484180f2 0x24343dc4afd8e36 0x1f2a717c0790fe6 0x1d22744c741112a)) (q (w 0x27a2755c29b03ea 0x3aac1a34eaf88a6 0x11844fd4eab8692 0x1a6e515869a93f7) (w 0x3af639b8ea70e29 0x131c4b24ec38f82 0x30e661c883892cb 0x2602762ca570021))) (q (q (w 0x5d234dc2a10d36 0x18344964ec78402 0x3abc38f4ec993a2 0x100c36188351d97) (w 0x20cc57a88568d87 0x28e441c46c38d86 0x148c3618ecd90be 0x3b3e09e83aa8d87)) (q (w 0x280c529859114f1 0x11442e4881f0ffe 0x148c2a6881d0836 0x209441589750bf6) (w 0x15bc3618823104e 0x25d644a872e8d87 0xe6412d834f179d 0x10cc21688d49407)))))) (q (q (q (q (q (w 0x126c24f89d09da3 0x1f2c51c87c09da7 0xf141e3854c9dab 0x126c2518d669daf) (w 0x1f5c2918e3e9db3 0x256c7664edb821a 0x24b476484610c36 0x68c3e5495b93a2)) (q (w 0x157c5d94ec990a2 0x148c4ad84d309d2 0x1824496495b8352 0x3b444ad4ecd93a2) (w 0x3aa4769854d1db6 0x21043e5495b8d86 0x28e45d94edd90a2 0x38fc3eb4bb39dba))) (q (q (w 0x2a64251892c9dbf 0x3b5e76b8ea90a9a 0xc0d481df1765 0x10cc2168ed10b82) (w 0x4342918edf1dae 0x4364ad86690d86 0x29fc06d8e970b85 0x25a2410c8211d9a)) (q (w 0x1a6c2db8cc50282 0x3aa42a8866b1042 0x1534768842d0866 0x506361810d1db2) (w 0x33d46648ce90991 0x19a42de85c10096 0x1534219842d0282 0x4343618edb1db2)))) (q (q (q (w 0x280c1ce410d9d62 0x20d43cf87148283 0x157c264c81d1066 0x1894291892d09a6) (w 0x330a2a6c10d145a 0xe6c3f64551994a 0x764269855f0e12 0xd3c1ba8379194a)) (q (w 0x6a45168ed316fa 0x189476d85231892 0x16de086854d0a12 0x76434dc4bb113d) (w 0x10b42e08dfd067a 0x153c32d837506f2 0x19a431284ab16fa 0x153c24f892c8a9f))) (q (q (w 0x14242bd85b7145a 0x4343128edb0a9a 0x10cc54c8ebe893f 0x127c1b88d151186) (w 0x10ce08686251db6 0x3b40bb81230295 0x3b65c3888901d6 0x3b43348bcf0005)) (q (w 0x8cc46b8953054a 0x2f944848b730ade 0x230c54c863b1bc2 0x3292076c62506f6) (w 0x14242f085b117b6 0x152c6f0897701da 0xdec4618a650c4a 0x24247678a9481db))))) (q (q (q (q (w 0x3b418e865f171a 0x230c5328de112ee 0x152c2a4837b0d8e 0x43476d86250866) (w 0x2c1402a8cc481db 0x10ce1bc89ac8297 0xbc224fc9990e19 0x10cc67a884d1456)) (q (w 0x2e7c1508d670ade 0x4340768edb0c4a 0x329c5ed82f081db 0x2f74179410d9bbe) (w 0x436334810d035a 0xbb40bb802704b1 0x9c66e4549853e 0x19a466f86908a97))) (q (q (w 0x153e4cc87208a9b 0x1eda2dbc2550351 0x68c173465b9a5e 0x1b0e31381d88cbf) (w 0x1b1e015802107f5 0xd763af835d0fb9 0x1e7e3ea8b4d0e9d 0x2086191831d1795)) (q (w 0x254e2018d5d1029 0x256e0ac89911a39 0x308c1b8831d15d1 0x32bc0358a50935b) (w 0x1c8440c885d10a6 0xc744618e709407 0x308c1b88c27135a 0x80c65a8ce0935b)))) (q (q (q (w 0x17dc10f8594945b 0x9c5ae4a658bf2 0x2ece6f8844496bb 0x1afa657c2710735) (w 0xca265ac4db09ba 0xf2c2224cc38596 0xc3461f863e99bb 0x158421485f6987f)) (q (w 0x1e4222442988ae 0x1124293856099bf 0x34be07387209a3b 0x8040958b5b04a1) (w 0x3576291893896b7 0x20da6b3cb870b35 0x2cc33d4ddf9ae2 0x35f4023867a9be3))) (q (q (w 0x2da26fec5610886 0x49c6604b698aae 0x3a5e0e98c609ce3 0x3aa624680911205) (w 0x11400f81c116dd 0x56c12182410112 0x242a00fc2b902ba 0x242e6be867d1446)) (q (w 0x1e36005878d16cd 0xe6a5b7c1cb0b29 0x2c6a00fc39d003e 0xc64267864307e2) (w 0x14ea58dc00309d2 0x7a419d453b8daa 0x21ae134886a9d63 0x6b4177854905e5))))))))) (q (q (q (q (q (q (q (q (w 0x15722a4c5eb0406 0x19a42f088ad0452 0x3afe4a08af28abb 0xd32766c31705e5) (w 0x336a767c29f012e 0x3b46334854d05d2 0x17ac43b85711225 0x35761a78d5c9daf)) (q (w 0xbc40d9829f02e5 0x1643f64ed985e6 0x3b6e43487f680b3 0x2c4e5898a671099) (w 0x140276fc1290ab1 0xb243304ee188ce 0x1dea771c62f0c7e 0x1052772c19d159e))) (q (q (w 0x34644442d885a 0x88c5654c898022 0x3b9e31f82c903b2 0x3ba6193831f1595) (w 0x1f825edcbdb15d1 0x85c19c4eeb850e 0xa1c1734eed843e 0x120e61784829ddf)) (q (w 0x24dc3ee8d2b0f6d 0x30be45a8660926f 0x1f52778c4670971 0x1cda14cc29912b6) (w 0x256e3f687c11a7e 0x3bce18b81ad1919 0x3bd63348c8b04ad 0x32c24a9c9530885)))) (q (q (q (w 0x39a41d34cb1861e 0x6541b58cab1962 0x1c9405d80e69963 0x57c21f84b89cd3) (w 0x42c4f04ef78a02 0x2c007807a9df3 0x1e8c0c2880c9df7 0x3bf60ce80b51b6a)) (q (w 0xdc6f5832701f1 0xddc1b9813f0ef6 0x270a01bcd890206 0x4ec01b4eff8642) (w 0x4ee2018eae806f 0x2f3a780c36f0691 0x3c0e0fa836d04ea 0x190a21cc31d0871))) (q (q (w 0x193a661c63b1986 0x116c4064f058b92 0x300440a881b127a 0x3c2611c82e49e0f) (w 0x284c04f85110909 0xa6c6f383470c32 0x8c41168cb69427 0x80c2848c869bcf)) (q (w 0x9b2785c669016a 0x75c388864309a6 0x375c406426d83a6 0x29f42b04f0d927a) (w 0x20344d2890b0abe 0x1de44078f0d04d6 0x17240de85fb0ffa 0xb8a485c81b0fd2))))) (q (q (q (q (w 0xe9c17b83211a2e 0x36444064a7d8f7a 0x9f405a8a7d1e1b 0x193a53ec81b04da) (w 0x184c659861b069e 0x206c2e4890b14fa 0x62c78588151026 0x2f746cb82529217)) (q (w 0x189446b8be5067a 0x3c2c136890b0316 0x9b605a86690316 0x8b438885bf1e0d) (w 0x7d46e7825b0452 0x2d4509826d0ef6 0x36ec406426d8cd2 0x307c40585af1036))) (q (q (w 0x3aac1a287110a26 0x19a44088229115a 0x16be05a856f0406 0xd141a7836b1ba1) (w 0x242e05a82030536 0x1cca2d7c5af0ef5 0xd3c1c88d3f006e 0x18f43058137068a)) (q (w 0x9dc0eb87e91a1e 0x242c2d7818b17ba 0x80c33487bd04b6 0xde05a826d0ade) (w 0x33c4405852f1465 0x2f3c1a781370206 0x1d522d7c2030cd2 0x182c09b85af1b12)))) (q (q (q (w 0x15bc1018253182e 0x365c40d45af8cd2 0x94c0d781cf0b5e 0x15bc10180371b9e) (w 0xde33480b504da 0x2132136c0790f45 0x68c6ab45af95b2 0x204c13687a30f7a)) (q (w 0x1e8e05082aa84db 0x19da485c2f710fd 0xb941b086778116 0x9bc135839905c2) (w 0xad433b4a13873a 0x9ac1cc82e105ca 0x235a519c39d04de 0x206c170881904fa))) (q (q (w 0xbdc624856f1426 0xcac3de8779101e 0x9b440c80370fd2 0x2c1c4064a7d816a) (w 0x2134321881b0b1e 0x19ac2f588151b2a 0x9b440c803714fa 0x177c20588d494fb)) (q (w 0x2ba41148dce91ab 0x17ac65c81910316 0x2f7605a826d0406 0x60c1f58d751019) (w 0xe541b185f70bea 0x18fc30d85d30c9e 0x203c5ee88150b92 0xbf417b87fd0ef2)))))) (q (q (q (q (q (w 0x206c3f487bd05f2 0x2f766ca8a7d0bf6 0x1bbc4328c351025 0x269c2fc821d148e) (w 0x158c15783ed07ca 0x203c299853708a2 0x191c17c87fd0ef2 0x1ef417f8a7d17ba)) (q (w 0x1d544068a390fd2 0x203422d85f68a67 0x9c41cd8081043e 0x191c29981310e22) (w 0x203c17e82f917ba 0x2d419587bd0ef2 0x35fc1ce40818fd2 0x345a040c7e90102))) (q (q (w 0x36f438845339b6a 0x199c5c885f68ffb 0x308c12d871108b6 0x206c68981f50de2) (w 0x1d5468b880d0ffa 0xb84172827d0a66 0x20413687bd016a 0x2f9413b8dd88a67)) (q (w 0xbdc65583711846 0xe9c12d8d788f7b 0x20543de881b1b22 0x9b4299880d05ee) (w 0x3122299c081016a 0x1ef61368533006e 0x3c0c10183711971 0x3c0c65c47fd8bd6)))) (q (q (q (w 0x14cc3de82030bd6 0x29f604080b504da 0x4f42b889410b89 0x2ba46e18a7d1676) (w 0x1ef43fe8b37068a 0x20429982030bd6 0x1c42040c0b504da 0x22f459b85339c82)) (q (w 0xcac10185eb04a6 0x66405a826d046a 0x32cc75547bd8102 0x2d413685331022) (w 0xb1c6598aca8ffb 0x169245ec1f517ca 0x22f440d85c91bb6 0xd240ef87fd1032))) (q (q (w 0x9b44088533068e 0x14ce3de8815016a 0x20541b88f0d1035 0x14ce05a85330f7a) (w 0x1fa41a78d7f0735 0x18bc5f247bd8a66 0x316433347fd8322 0x1c44408c27108b6)) (q (w 0x1ef63de85330fd2 0x1ef440d89b10e21 0x1ef640685330fd2 0x75c6878c1515d1) (w 0x28745678ee503a6 0x94c12d85330fd2 0x2040cc80b50406 0x9b43de88150bd6))))) (q (q (q (q (w 0x19ac01b85708a67 0x2d4101825319ca 0x20542f580810332 0x10b245ec26d0f7a) (w 0x15c42e28ce30a0a 0x1ef440a85eb0406 0x2040cc826d016a 0x312401b88bd0a66)) (q (w 0xde3de881504da 0x169a040c2d71709 0x27c24240b58806 0x205a136c49b0a16) (w 0xdcc5e54037806e 0x237c73d453386ee 0x22f62338c8e8f7b 0x1faa46fc7bf0f92))) (q (q (w 0x10c4814885910a 0x2c74506808d0916 0x5640ad80191b26 0x15842af83e90212) (w 0x640f289049207 0x5640ad83390082 0x135426b86be920b 0x29f60e987e69363)) (q (w 0x12da58ec3ab0752 0xd5c3294b8587a6 0x1c7c09d88569723 0x3166027825097bb) (w 0x32e606982ed16be 0x242440b8c63179d 0x181c30d846108ce 0x209c42b85670c06)))) (q (q (q (w 0x15c4095805719c2 0x331436b827d10ba 0x2c9c4288b49068a 0x1ff45654c638366) (w 0x2114631820303ea 0xde44df4c63835a 0x318e0d68c6306ea 0x329c4df82c905e1)) (q (w 0x262a670c1ad108a 0x217c19f82f105ee 0x1d8c1b687f718c6 0xbc26abcce106ee) (w 0xd3c1cc82f71a0e 0x88c3fb8d5712d2 0x33866318ce106da 0x2c9a6abc2e91a0d))) (q (q (w 0x355a6bccce10366 0x318e6318ce1198a 0x35fe08f81230dad 0x7d41a281f518c5) (w 0xc3476c4c6399c2 0x318c65389bf1196 0x35e467081ad108a 0x396a631c2f31197)) (q (w 0x33863348c8d1e06 0x1c7a4f6c8cb13d9 0xd3c1a48d799c82 0xbdc4f687f70732) (w 0x318c18b89bf03ea 0x232e46582f50526 0x26fa13dc27b00a1 0xd124f6c30d062e))))))) (q (q (q (q (q (q (w 0x232c17582f70436 0xc4c3fb89ed03ea 0x27b64e283488437 0x2adc590856f1301) (w 0x161a590c2010406 0x159c5c284d312a2 0x3b3c36b495187a6 0x86c4658cc91642)) (q (w 0x2c44a888509643 0x2c8442e821b1196 0x36c36b4b2190ae 0x2c8440b4c6381b2) (w 0x1b5a590c8cb18c6 0x17ac1018ecf0a96 0x215a590cb211196 0x21442b88ce3173a))) (q (q (w 0xbbc13e885d1642 0x318e10d8ab70c36 0x75c6c4caf704a1 0x232c0588c630c7a) (w 0x318e10d8b210402 0x318c65382291b11 0x80446580b1108a 0x86e10d82ef1642)) (q (w 0x2c410d820113d9 0xd3210dcb211196 0x2c8410080b1138a 0x86e10d88cb05da) (w 0x1f82442c8850fa9 0xcea465c827022e 0x99c11f49ed850e 0x292c63283ac9643)))) (q (q (q (w 0x325c6384a4b8626 0x6b46704c638cd2 0x1c647818c63031a 0xc2465847198cd2) (w 0x7d41b68d6498c7 0x31963348cab04ea 0x319443d82770e31 0x317c00a471998c6)) (q (w 0x1a4200ac66900a2 0x5412d870f182a 0x21ee0d682ef053e 0x1c6c2b387690c05) (w 0x75c43d85490e3a 0x9f414f8721002a 0xc5c0d682ef156e 0x168c40140158e32))) (q (q (w 0x11ca1dac3b1076a 0x152625b84b90916 0x2e4432784970c41 0x350c0ad471986ae) (w 0x31417c82fd06a6 0x1da60ae839d0736 0x1b6c19b83510ce9 0x35646fb480382ae)) (q (w 0x257c401815905c6 0xbf403880771007 0xe6c1ce876906a6 0xb8419683988ed3) (w 0x1d9243dc1bf038a 0x33742674c718212 0x337605c89909963 0x21da444c3bd1111))))) (q (q (q (q (w 0x80c2f58255039a 0x35960698ddc99c3 0x2b326c8c0631b95 0x2b6c2cd83bf07ea) (w 0x302a566c2930542 0x39c00a4c0b8bd6 0xa4c62f854b0fce 0x23c43348dad0162)) (q (w 0x247c0ae401585d6 0x2c54457816298bf 0xde47058c23149e 0x293e3848e52915f) (w 0x5600a8bbd0351 0x1cf2471c8e31061 0x208c409883109ea 0x245648a845e9b2b))) (q (q (w 0x32b424384990c7d 0x146c0818dea8933 0xa8414f82930932 0x36b406980db122a) (w 0x1c0224cc01505d6 0x8d42f6491589b2 0x24a42d6865c995b 0x14822d6c51b0a3a)) (q (w 0x196424383490b72 0x121e2d68cd108be 0x117c32a850d15e5 0x198c69d86608b5b) (w 0x121c19f83430b5a 0xa843358499195a 0x36c06982eb053e 0x12d2243cdad002a)))) (q (q (q (w 0x2aca24cc55f18ce 0x2c414f82a1138a 0x6a443b801501b6 0x36b466a82ed090e) (w 0x19ec4d8401585d6 0x20344a88832890f 0x294c73745ad906e 0x94419e866318ba)) (q (w 0x17cc2fc85c704b6 0x2b9429189d70b1e 0x36542d684511472 0x2ef40d488770436) (w 0xbac66a82ed0162 0x546d680db01a6 0xf4c77840158542 0x2a6456c80de8b5b))) (q (q (w 0x19560918cc08b73 0x27164148b9d1049 0x42c3b28b9d0ec1 0x42c41149c5938a) (w 0x27160ac89c50ebe 0x3a42559c3111069 0x190c31e85b91716 0x2d6c114874903ae)) (q (w 0x4ac2ab8b271b22 0x24149829f0542 0x2d6e17588f1002a 0x190c2698ae50991) (w 0x86c114874903ae 0x94414982eb11e2 0x319e17680150402 0x18f44e2c61b1389)))))) (q (q (q (q (q (w 0x27144844cd183ae 0x2a746688acd138b 0x2c413e825118ce 0x5410082eb05da) (w 0x15825adc2a116b6 0x2bdc5ad4cd18a56 0xa8476b4af78162 0x37c57b801505da)) (q (w 0x2bde14f80150012 0x6a25adc49d0911 0x271465c4af795ee 0xa8413e8b270256) (w 0x80457b80090162 0x5417686911892 0x75c56649c58352 0xa8456d8d9104a2))) (q (q (w 0x80417682eb0526 0x2a744e24acd802a 0x27160d48acd002a 0x964633866912f9) (w 0xcfc2b88ce30402 0x2a7617680150542 0x2a740298049086d 0x16e44948b8b0cae)) (q (w 0x75c321863d08ba 0x35c004829f0542 0x23c419f81fb15ee 0x2b344e2801505d6) (w 0xbb40588d890352 0x560d480150402 0x52024c2071d7d 0x38c41cd4015977a)))) (q (q (q (w 0x99c3fd45b98fee 0x2d6c31f465790be 0x3864413492995a6 0x2a2441a49c58ec6) (w 0x24442074a9d9bae 0x1282207c669040e 0x9ea566c54d1da2 0x15f44788ca105d2)) (q (w 0x804566810d031e 0x19a400a82930542 0x28c443f87f0821b 0xc5c18989bf0e92) (w 0x5414982f305ee 0x6da13dc2a11aae 0x43413d818b0012 0xbdc72380588afb))) (q (q (w 0xbcc18981a914ae 0x54086827b0afa 0x1d2418b8d22821b 0x9ee00a82930542) (w 0x31940c582a10f55 0x62c18988ae8afb 0x15f62be8c650006 0x1d2418780151be9)) (q (w 0x15f414983711186 0x1eae1018dd48527 0xa4c18988f104f5 0x6b4712427b8afa) (w 0x358c6e2429398c6 0x230414980031496 0xc4c13d8d4911e2 0x1e0c0c288e08afb))))) (q (q (q (q (w 0x15f41b888cd190a 0x23041788a190526 0x9ec1898d4911e2 0x19a457080ec84f7) (w 0x6b41878c8c8527 0x1144559430f84ee 0x1f9427c87668afb 0x22be03184f88fe3)) (q (w 0x1c32466c669124a 0x18c3f888cd1b46 0x311471d8669124a 0x31c6368dfc919b) (w 0x43c2ab875d1cce 0x1d6c0ad815d1a1a 0x23343a787530e8e 0x19a449280630fe2))) (q (q (w 0xc4c5628c451c76 0x1d623a9c27504f6 0x2b1471d8925115e 0x1f5c13a86690626) (w 0xd9a3a9c27b0ea6 0xb3c60b475d8162 0xea411bc237115f 0xbc41638c80919b)) (q (w 0x346c184875d11c3 0x23823aec753061e 0x3bc1cf48e18612 0x1d2c21c855708f2) (w 0x2c7c4eb439f9412 0x17e442b4a319566 0x15845018ad712a2 0x321c6d8858f1bae)))) (q (q (q (w 0x30fc1238a31186e 0xe7c2b8856309a6 0x1d4c33485571bae 0x2c412d83090eba) (w 0x36ec386439f91c2 0x25463f087e50faa 0x158c5f58db11461 0x12b43884a038ac2)) (q (w 0x280c22d8e090e26 0x116c4c8882688b7 0x1d7413d825b12a2 0x116e47080b10612) (w 0x4ee386813b0fbd 0x91c6438ea10faa 0x130c5048c3f0ae2 0x19a41cf845b098e))) (q (q (w 0x2c43ae875304f6 0x3bc0d2439f91c2 0x696521862f0986 0xe7c22dc0e70e35) (w 0x2c418483a1034a 0x8dc1d341a591c2 0xc244668309034a 0x23c41878e24834b)) (q (w 0x6960d287530626 0x1f5a11bc0bb06cd 0x9ec0d281a91296 0x155c467880c861f) (w 0x1cdc0d4830f103a 0x6a40c281a50006 0x14a4256430f834a 0xfae1f58b6e873f)))))))) (q (q (q (q (q (q (q (w 0x1c460e789011595 0x2a5459d813d1281 0x19aa3a9c3711a26 0x333431e475d8492) (w 0x3072466cc3f058e 0x24e2470cbcb035a 0xfd4502494191ea 0xa5c6dc84391a92)) (q (w 0x564443833692a3 0xc261848cce910f 0x3524501c01505e5 0xa46924a318626) (w 0x3b3c1118c849487 0x1c4465288c49497 0x73c15089690446 0x32140ba47118592))) (q (q (w 0x35a44c048c5998a 0x3c767809b1496 0xbd43888b049497 0x2562388c2a105e2) (w 0x292c3888e870ada 0x6445ef4a4b8016 0x2b0e54c8ac294af 0x2b361df862d185d)) (q (w 0x2d42501ca0305dd 0xf22569c3bf08ea 0xc5c5014ac39586 0x52c4624adb8362) (w 0x23162bf8b8c8297 0x384257bc0790489 0x17ac6c04b0584ce 0x2d462ab8e42963f)))) (q (q (q (w 0x260a5adc6250c21 0x2c5b449838616 0x2b361e38acc96d3 0x1eaa297c52f1421) (w 0xf1c56947ab9bce 0x28461df8ed2878f 0x26d255ec16d1579 0xecc75449b58142)) (q (w 0x46e1d9811a95a7 0x1221d9cd5b0b09 0x17ac12a4049953e 0xf0444445858406) (w 0xf1e2ab83c69113 0x253a54fcd5b1dcd 0x3643c6494f861a 0x2c6e06b8b1a8f1b))) (q (q (w 0x36925c6c4e90fa5 0x9b430a4bdf8c56 0x2fae1b883471266 0x30761bc83751949) (w 0x1982617c12b1d15 0x96c6d74c63983a 0x36c40b08b1c98cb 0x2d8e1ad8b6298cf)) (q (w 0x18c03c8e150351 0x2124076865c990b 0x202a2bfc5810afe 0x254e4a984451a8e) (w 0x70a5a9cb5305dd 0x420e1c3711186 0x208a49ac93518ee 0x202c389882708aa))))) (q (q (q (q (w 0x24d63348934991b 0x37a2650cd0b1c01 0x6a265cc18d0626 0x23c42d04ccd835a) (w 0x6344a745a18626 0x34a465c85a0999f 0xfc45024ce3875a 0x348e03587149a27)) (q (w 0x13ba671c31319c5 0xbcc07783f51626 0x15bc4268d0f166a 0x31242d08e49035a) (w 0x13be18988f1188a 0x117a589cb131a11 0x16ac4fa89b901da 0x19ac1fa85ed1626))) (q (q (w 0x311c312884d1a1e 0xfd618988f105e6 0x311c1d38b151801 0x6440c58383188a) (w 0xfd21c1ca310626 0x311c2d0884d01de 0xe0c671831305e6 0x31145bd40ef9462)) (q (w 0x1cac65c894f0b42 0x218c5c443838626 0x6641fac8350e2a 0xc3c0d480ef030a) (w 0x308c18784ef18de 0x3be18983ad18de 0x143421643838706 0x28dc2f68af30092)))) (q (q (q (w 0x168454a8cc5045a 0x19ac12483090fce 0x280c1b8827b039a 0xc4c47880ef0706) (w 0x6a40c283f48093 0x2ef417940ef8332 0x3be0d4831301de 0x92607781a51891)) (q (w 0xc4c7138e491199 0x28c46a480ef0092 0x2e4c5df8ac484f7 0xc4c4788cd50492) (w 0x3bc13d89511462 0x352417980991c46 0xc4c6c642498626 0x1b5c58086d884f7))) (q (q (w 0x38ec13d87831152 0x12418989510b42 0x15bc12481b3035a 0x1d741d3427b81de) (w 0x9ec2508c17059e 0x12412480ef034a 0x3bc0d28c490626 0x317455c8756834b)) (q (w 0x307c5c742498ac6 0x2d445a98cfb1532 0x207431e8c370822 0x218c5d48d030b1e) (w 0xc4c4788c490352 0x1c540358835034a 0x2c46b38c7484f7 0xc4c713818d02ba)))))) (q (q (q (q (q (w 0x28d440e42cf8092 0x20344cc8103022e 0xc2641a806b08aa 0x31621c1cd1113d1) (w 0x2d9c4be82ed1772 0xe0c23d8cfb16d6 0x1e9c1848c371532 0x9ec2b788331ad6)) (q (w 0x115440682cf12a2 0x1f5c4188a8900d6 0x23c441a88390e2a 0x3c00480490626) (w 0x15144a1427b834a 0x145c5dc80d70792 0x2dac5458b6718a6 0xc4c478895108f6))) (q (q (w 0x15bc0d2800f0012 0x6140d482cf0613 0x1cf21c1c06b04f6 0x389c6d8815d0176) (w 0xfd640980490626 0xeb40d681610d05 0xfd44a8883d0b42 0x215455c875f1c76)) (q (w 0x69400780090626 0xfd602481850352 0xbcc16388b90941 0x134c06f8a1b05e2) (w 0x1d542b18efd1c76 0xfd422a881b1572 0x3c00483130706 0x6140d48dd7034a)))) (q (q (q (w 0x3124035804904f6 0xe0e13d81850352 0xbc45b38c3b1901 0x372c0d280090626) (w 0x375c1c18eb712a6 0x2f720d2c06b04f6 0x69413d88271d6e 0x214452888168707)) (q (w 0xb3c75b830887eb 0x1ac0d2838307ea 0x9ec0c281a91bae 0x158c2c78cc6834b) (w 0x9ec6eb871d14a6 0x312402487230e3e 0x69413d81850352 0x23bc2d04049861e))) (q (q (w 0x280c0778cab035a 0x1c32024c3130092 0x53408183371bda 0xc4f1827d02d2) (w 0x3be0d4804900b2 0x157a0a6c5630fad 0x2d2a0c2c56304f2 0x34343cf41a582d2)) (q (w 0x2ff213dc55704f3 0x17a44f742cf881e 0xc3e67282548613 0x2e43df43139226) (w 0x2e43e743838e6a 0x369c5e743f58e8a 0x13be10086690d22 0x14360d4807904f5))))) (q (q (q (q (w 0x22c2117c22f029d 0x2a94391454582c2 0x323a2d0c70d0e1e 0x5a40aa45ab822e) (w 0x1f7c4ca874e8bd3 0x12941cc45ed8faa 0x1a0e47a85ed144a 0x1c2403c8d0d0cb5)) (q (w 0x103c48880ad02a6 0x8cc1d38b3f001e 0x27bc118822d118a 0x19a40c5859b077a) (w 0x1f02348c1a90006 0x3a22395c8311082 0x9023aac72b1472 0x269a3aece2b04d2))) (q (q (w 0x1e7e1fe85bd0b8e 0x1e4744875d0ea9 0x1a4464381df0e56 0x155c33480030352) (w 0x2f431a8a8b0526 0x11443cf84428d23 0x1f8466e87408eab 0x1f5a3aec7cb104e)) (q (w 0x20743e0873719ba 0x1d563ae87550f3f 0x21063cf8a390eb9 0x1d562ab86690ea9) (w 0x24d4431c1f91b9d 0x155c1678754919b 0x19a445d8ce48eab 0x233633488cc9177)))) (q (q (q (w 0x23964728e8d015d 0x20743eb8d030e29 0x244e2948cd291df 0x1f543f582710ed1) (w 0x1df43ff881f0f7e 0x250e51c8e2b1226 0x253e413888b0fc1 0x23940b088ef1286)) (q (w 0x1d546a580fd01fe 0x155c16780bd1516 0x313c643805100c6 0x23340c581d103b6) (w 0x18cc31a86911176 0x19a42ab8c770b1e 0x10c42de4633817a 0x1e7a218c669086a))) (q (q (w 0x190c44e84d31c52 0x1d562ab82cf0d23 0x1a443348a7d19c9 0x155c167866918ee) (w 0x22ee228875c8d23 0x250e23f89b50c31 0x2b409781531c05 0xc241de84311286)) (q (w 0xc8c1c6879f1176 0x8143aa8637064e 0x1a44466818b190e 0xa4c2ab8669059e) (w 0x3b7205ec0bd1516 0xbdc1918e2f10fe 0x19a40c58c8703be 0x8266b08208871b))))))) (q (q (q (q (w 0x2b40a988f50abd 0x824152833d0686 0x190c26984bb0c32 0x77c218872b071a) (w 0x19a40c58c870612 0xc54582930aae 0x2f02104c0bd0352 0x155c3ae830980f2)) (q (w 0x1e741fe81a90006 0x77c0fe81ff0e56 0x155c49a81a90cd2 0x1d74184879e83ff) (w 0x2cfc2e2840f07fa 0xc0d4820903fe 0x19a42ab8633017a 0x7f456d8aca817b))) (q (q (w 0x31dc2078b3f02ea 0x293c0d441ff8cd2 0x8260ef80bd0092 0x56c47385b31195) (w 0x171c118815300f2 0x17142df8911009a 0x7fc1048c87167e 0xc0d480ad00b2)) (q (w 0x2a2c14985570cd2 0x13605e80491d1e 0x273449a81f9061d 0xa6413c80b100c6) (w 0x13416780bd0cd2 0x244409741ff8aae 0xc260b4822e8413 0x2a2c14980ad03fe)))) (q (q (q (w 0xb3c3348e8f0412 0x2f4024804d0aae 0x7e41898b3e83ff 0x7fc06b8d01126a) (w 0x155c33480bd009a 0x11fc1528618809b 0x2c43b581a8817b 0x19a455b82f311c2)) (q (w 0x1340c7818b0aae 0x253c1338242831f 0x6a402c855700f2 0x131c4ac41ff8092) (w 0x6c40d681ff1302 0x25944c041b18332 0x190c0eb818e83ff 0x130c263861905d6))) (q (w 0x63e0d88ecd0362 0x1e41a78bbb129d 0x6c60c3805d0bd2 0x1640d88e570611) (w 0x2b402485570526 0xd8ce8f1516 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,102816619585687),(15,30225580753343826241011726),(23,999917878962176135),(27,14362787926),(36,1581239),(37,8781708637711678005421),(38,76171292811811633061617844),(40,1071953480082833547),(44,1004408282301333551),(62,1425551),(63,9335110971468977643707),(64,891350682008893670831683952680),(73,102158511920029105136517204),(90,59380809293866),(94,1094498968694907027),(102,118477903405421912725274630),(115,180241),(118,133605495619799),(119,303568428836344998124279194316641232060476),(120,138550679928919),(121,6715317473098133594159),(130,15089733908563463725062),(131,123615100178949695544115210),(134,9298163418683137220747),(140,122407096840672632358789126),(141,2332724718724998253256490438705158),(142,6510280721),(154,1115162498626862568999740453831568170053509146),(155,1058448728716075162),(157,1053944573896384570),(160,8781492448434741321784),(165,8965964399369407094918),(166,102260487618618),(178,102265051283483),(179,8043627195683594010770),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(193,14905419600110310195234),(194,138548934877272),(195,95117554827398),(196,99515601338502),(199,623995230382305989514925342889),(203,194621209362531),(206,117660630597718),(210,544755279586624541162086760586),(212,1425454),(213,10847144907794660253702),(216,2810224687030720058655913330153879410574557231),(218,100067236446375),(219,95668787273862),(220,100066833784966),(221,100067236438150),(225,9334921798841533825192),(236,16376332457),(247,10994520702001000833034),(248,90068884541281916531621932),(249,10994736881380184383498),(253,76472970648196653763477643),(255,73450582474330966035194022),(261,1053944579064430763),(262,1053937981860438154),(263,8965680623108684783675),(268,1053962167089070139),(269,102816619552880),(279,5111711971772808855189187672096916),(283,6443163673),(284,130845172359183),(286,68915671624570731414888598),(292,9298122869241979609168),(293,517972787932512298),(310,121510397894811),(316,119859250954254),(317,1004420926887133198),(326,1338782651207984607975840436797446),(327,11289920813158069854226),(328,282270278373146871828672757766),(329,133605629862103),(330,828762948898177171),(332,119859250954262),(334,1099011913835520147),(339,837769598330101906),(340,1089973376620331187),(341,1089971177462849682),(342,1089973376486105234),(343,247614909629780805311978291224),(347,13724936100422196297810),(349,15089733922307694616582),(358,121508719665298),(361,134704335314994),(391,76171108344370892744507534),(392,963853890657984601),(430,837755300987322429),(435,786454),(446,7121294487350735511648),(449,981884784526180375),(453,7084401006901038776476),(459,508942496047759407),(463,563003285842878523),(473,1135040161501577416),(474,15704358979),(477,14794739153262386675778),(483,1139531116678127770),(486,53332153016342),(490,9335147000265929572564),(492,247607352773352924822072737816),(499,9335079440773021106345),(501,31738066265497961972989986),(503,68916963067816319242567830),(506,1135007171857055767),(514,869297544769175725),(516,12175328519691929477130),(521,128657693294795),(531,563000534983188533),(532,62128917159984),(534,121510666264714),(535,1071985919098724522),(537,9335147005211651268781),(540,133606233612469),(554,508963388580306958),(557,835606),(558,209),(559,1098999819476074648),(561,2028466291749516060052333485178886),(565,105565532856492),(567,12470404365078758055954),(568,12470512451469814947858),(569,12470512453668838203410),(577,73148203422957272362016968),(579,16617317561422626556905373725637033990),(586,68725651284021),(588,67103463356123878815096854),(591,12482723866),(592,1135040159353831591),(594,1134992872366907451),(598,436899747497435195),(606,12214534198),(612,15705260128),(625,1026940026482163865),(627,1094495120471548102),(629,12483526752),(631,67404551261560488902877318),(634,53332421566489),(636,3959660558),(643,968375086297178265),(644,1139544312159944886),(646,1004420926887280796),(650,562985691509047338),(651,8634076146574324023435),(663,563008783400787997),(665,589328374445270574476238848157),(669,123313975794438577060413468),(672,1026942225773822109),(674,869290946961055897),(676,102158438020456770957393938),(677,8781474434036232544391),(678,8228090126223656927371),(679,16241279002),(680,9335147001362890719400),(681,62128917250065),(686,9335110969819709972653),(692,194620672491619),(693,194621209395299),(694,16040878255),(695,1917155),(696,1982691),(702,963853889651286097),(703,1139536614437609586),(706,1058448728581857422),(714,31738066224962816010682402),(715,105559626489920),(717,15638003880),(719,4021872150410328367174),(720,1135012671696273424),(725,58829979664443),(726,517970588104056854),(727,9335147001364501430425),(729,508966138030858287),(730,1135026965348057115),(731,1071953479747092526),(732,1135012669683531824),(745,563013732679901276),(748,13429734148749316948029),(749,307042076882487431396084695084),(750,13429788193594314154028),(753,8929282590301354418349),(754,139101979648157),(755,130307833036972),(756,66498004475291960886853772),(758,8634058113479888044090),(766,4612203982967640916019),(782,869283249036984379),(783,981883686357368922),(784,1675403390463148084),(785,1675407238955171892),(792,1026919682631073959),(796,5838921775),(800,127557845844085),(804,1139540462862344349),(810,68915671624569631903293579),(811,1135012667535532079),(813,837769590141747247),(815,463901001544753174),(819,62128917282833),(822,14351864145614343323654),(823,71939720181062681064751242),(824,14499438098204019736582),(825,1825580289944514897476308764278790),(826,14315123789751604543522),(827,2312442300355490579888528234397719),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(832,481935191867539503),(833,76170960693838418443206712),(834,282270278373146871828672798730),(835,2271877479334687806636249575604240),(836,14647165183078376472610),(837,14794739135668052885538),(838,14499591248083033849922),(839,3187043),(842,3186987),(845,9335146998616595030194),(847,16980312277),(848,463924643125338182),(850,3350835),(851,6510166063),(855,463924643527843887),(857,80273610948710),(858,14942313105852063088706),(859,3219821),(860,14647165200672710262850),(861,3219787),(862,8670969634721743126733),(863,15052993570294320398402),(864,8633913981795178340410),(865,133605160034473),(866,1089951383434608754),(867,8560262142083443318919),(869,3187027),(873,2515266406971510306941989988876316),(875,80273610948720),(876,702641815480746012),(877,14351864157160289263626),(883,8634058079940488413244),(884,1053922586415644778),(886,20771540470983943131799324541116284994),(888,9334921798841869369497),(893,409875400350056518),(894,481941791085092944),(895,102266997989527),(899,100609676410927),(900,12885303343),(904,1094477526070411414),(908,112434713423648676146274356),(916,810742502202212376),(917,100062000963626),(925,7896044216647773003834),(932,1026919683100868776),(933,133605159788725),(937,76472048338016765945921697),(939,7895909108658951888924),(942,981886985563209840),(948,30225580753349874091950114),(949,119859250061334),(951,819735405792378934),(953,837749804301860922),(955,864771402066083904),(957,963869287847886934),(959,981864992377716826),(961,80273610948704),(964,35738087784477),(966,999917327058583699),(968,133048557756431),(970,8633918497494601515146),(972,1135006073687965820),(975,981886985563209824),(976,1139544861378617517),(977,1089987120515678387),(978,9335106468968929001672),(980,9335115476168116633800),(981,1058470169796796589),(982,127557845295161),(983,15089828501748160110606),(984,134702725243034),(986,68916963058801972490772634),(990,73148646144801838861910042),(1001,1094495120471548039),(1005,837768498281513018),(1011,1026919682966642856),(1016,1135009371148746766),(1022,139103925928117),(1025,136123914217843328727649065152279419633670),(1032,9334899240155895832593),(1040,71939498851664492171223212),(1054,869293696008708198),(1056,981886985563209820),(1062,139104530137272),(1073,71939757056536980334420136),(1074,13429788191944845393964),(1075,68723839295544),(1076,62128917135430),(1077,62125561430033),(1078,102816283074587),(1079,102261024579611),(1080,119859250511899),(1081,100617260703894),(1082,584376615431939793531317059724),(1083,1058448728514674830),(1084,463901001410535466),(1085,2398342472200115019817),(1086,828762948495417479),(1087,62126769504303),(1088,981870488190722141),(1089,864776897878794299),(1090,8043645209530870743096),(1091,828762940777127962),(1092,999917328266371207),(1093,6107389966),(1094,481917598943272974),(1095,1094477525801844870),(1096,968375086834065561),(1097,11878801464),(1098,3691192334),(1099,837771247731761298),(1100,139104596893867),(1101,2028478672963555933725056765018140),(1102,127557778735257),(1103,139104530088114),(1104,851266649557827642),(1105,1053958323832209555),(1106,963850593868234838),(1107,851266649558089786),(1108,1134987379708313724),(1109,33853022344527157685223464),(1110,1071985917487882413),(1111,103916198338727),(1112,869290946961080477),(1113,1139516820342284448),(1114,1139536064883155144),(1115,134154848501913),(1116,1094493469056270503),(1118,517972787127312410),(1119,14315123807345938333762),(1120,869297544769192109),(1121,16980418748),(1122,130304208887976),(1123,16309330098),(1124,1139516821147631770),(1125,119859250593819),(1126,581899224122172415016483283112),(1127,5838856217),(1128,824241204979908742),(1129,8781708627814328426662),(1130,9335110967619747274927),(1131,139104530219186),(1132,15638003893),(1133,837755299443515453),(1134,8781492448434473517195),(1135,70730204047590304023756826),(1137,128650578780256),(1138,606664069832274635219849674901),(1139,119857237196827),(1140,16309330130),(1141,1425423),(1142,102265051201563),(1143,14631256160),(1144,1876152),(1145,842274297670213779),(1146,138553096110173),(1147,1071985917487980717),(1148,981902378725490711),(1149,986391133537132696),(1150,163425616307353245215308726278),(1151,981884780365078567),(1152,102816753819802),(1153,247617327702812483153803100189),(1154,17780452848009836217045239751548026898),(1155,2170465435547780508135207559380998),(1156,1139544861848338609),(1157,101712409403439),(1158,463901001343385614),(1159,463924642386993199),(1160,1071985919098314891),(1161,9297996736012860743697),(1162,684600475647664144),(1163,52780920610833),(1164,139102985822269),(1165,8191340775256492564627),(1166,15638044840),(1167,6442835983),(1168,8191345281055680061587),(1169,139104060407989),(1170,1071960626908471438),(1171,517946946456313882),(1172,1089990970752565394),(1173,139102986403949),(1174,16376332488),(1175,282280555275775397087943393298),(1176,127557845917849),(1177,1139544860908855483),(1179,8633913996085540806670),(1180,563012083009683516),(1181,1094495120404332698),(1182,563012083009585200),(1183,999917328870465671),(1184,76170370118768044301705276),(1186,8781713157805120503947),(1187,8634076146574324023500),(1188,1103514961828012178),(1189,6107389999),(1190,1053947873639292992),(1191,119859250593806),(1194,1089970077414260850),(1195,118760209195168),(1196,8965959893570152480902),(1197,864791194214596668),(1198,5838921745),(1199,2028404386284037923462673126735878),(1200,58337054090517623562469515),(1201,1135040162575352020),(1203,9002475032611641409558),(1204,1094477526070542490),(1205,869297544030929050),(1206,599230082330050387363522576534),(1207,134154915750057),(1208,8966117539351138853014),(1209,8929066404873044705419),(1210,837753097467387918),(1211,134154848641193),(1212,100059182391311),(1213,517964540790104090),(1214,999919527894032538),(1215,5838684185),(1216,1094498968359362743),(1217,100617461899411),(1218,563003285842837578),(1219,247615514018863101733507317766),(1220,139104597278893),(1221,68723839270941),(1222,34760565358550211042435099),(1223,563012083009732682),(1224,6107389974),(1225,869298094524833945),(1227,134702725243050),(1228,213009),(1229,3959660566),(1230,68916704768357243251392650),(1231,563003285842771994),(1232,9335124487216131956941),(1233,1099011914909311159),(1234,508966138433773641),(1235,62129655578721),(1236,5838921754),(1237,8966176086144348250251),(1238,76473487184054515358105775),(1239,1094498968963309715),(1240,123314123386405015691821122),(1241,133605831123154),(1243,68725987016733),(1244,9335147005764158841032),(1245,3691102215),(1246,102815948431382),(1247,98967590600816),(1248,68725987041368),(1249,869297544769020057),(1250,119857237327894),(1251,828762948696744074),(1252,684603224963620951),(1253,56630755123282),(1255,48384350666807),(1256,999917878962176200),(1257,47832514355250),(1258,15053047623936685441062),(1259,15570763865),(1260,91816201084998),(1261,828762948696866863),(1262,7516905543),(1263,116010826260627),(1264,3691200537),(1266,108807456299914880440926278),(1267,10402586679),(1268,5369315345),(1269,133605830877365),(1270,517946396431958042),(1272,1067475172176052429),(1273,14831853656),(1274,139104530301148),(1275,1777761),(1276,999917329072144584),(1277,972895727079022663),(1278,68725987041360),(1279,14563418204),(1280,134154714284185),(1281,102816686727334),(1282,15638003879),(1283,134698563764284),(1284,133604757135541),(1285,869297544366366874),(1286,50583642390587),(1287,8670969634171383144587),(1288,122060623503573),(1289,20771499908638801226874592310742794274),(1290,508963389251969098),(1291,35737819283481),(1292,101167352135815),(1294,1139539913106481325),(1295,1139544861848600780),(1296,15089828501748159987722),(1297,123617277192009961460531234),(1298,76170960693838416429187131),(1299,2028456387322249135360833805762570),(1300,68726658129949),(1301,119861331779735),(1302,71032730812568866141888668),(1303,12507189738243388162054),(1305,2312474499490712752606993862410274),(1306,1094502817254269082),(1307,1139540462862344379),(1308,7584096348),(1309,58830046847058),(1310,999917878962077719),(1311,67792777975494571412511521292226674698),(1312,134697892724818),(1313,1094477526070321287),(1314,1819518574713471015),(1315,123616834470152191827386402),(1316,5838921742),(1317,1094506113641406611),(1318,579393721486876025016562384936),(1320,56630687957006),(1321,563012083009781840),(1322,35365286459720864111280180),(1323,9335142475223409205418),(1324,999917324843294803),(1325,68725584314397),(1326,103366642786331),(1327,1139514620849135674),(1328,517946946456313885),(1329,73148203431966121018425546),(1330,2292164849161825973669484279693346),(1331,9335147001365508333783),(1332,73148203422957272563351750),(1333,15089733908562725429258),(1334,7969835714140062326938),(1335,563013731606028348),(1336,8191327264457341984921),(1337,6241755206),(1338,123615616849935886723506194),(1339,102158438020457321854566470),(1340,2535583483430102762485912124850242),(1341,15705292974),(1343,8966117537701804040339),(1344,8412584596254762442891),(1345,12175328519692197920838),(1346,999917878961684551),(1347,58830449516621),(1348,7584088145),(1349,133605831139541),(1350,8966104026352293486731),(1351,8670969634721742938251),(1352,8670960626972128403595),(1353,13623754766),(1354,1139516821147566234),(1355,76473524199153047258488986),(1356,125358889951436),(1357,8929066404872709161106),(1358,81),(1359,134154915651755),(1360,50033618018359),(1361,851282596369686674),(1362,68723839295536),(1363,6845898840),(1364,1058452027854921882),(1365,1094477525197996179),(1366,999917878961135639),(1367,481918149437308975),(1368,999920078253408331),(1369,117657945636953),(1370,599233709365916789913845137612),(1372,68725986951197),(1373,1621353597059530801),(1374,262473513392659557448776220682),(1375,2150183033198864495656684560629826),(1376,481939041164943371),(1377,68916963040793071808077959),(1379,8929061901822569136274),(1380,16376070233),(1381,1026919682631098536),(1382,139102919499964),(1383,139102986395829),(1384,63227757641747),(1385,2028471242300489109506482273075206),(1386,14362787936),(1387,9298163401634934923350),(1388,125358889861273),(1389,102816619503751),(1390,9335124487215729164461),(1391,106114684551321),(1392,15973703895),(1393,9335119983616638746824),(1394,7584096344),(1395,14563549281),(1396,8929070911221921120426),(1397,127557845721241),(1398,73148203431966121018425419),(1399,2332739578841431260239334627360802),(1400,247606446115881703097323814922),(1401,1090000867967975594),(1402,68727060832347),(1403,3154460710),(1404,1049460773465284818),(1405,134154915602585),(1406,100058712563728),(1407,842273747780214938),(1408,68727060832285),(1409,1139539913106366621),(1410,8633913931764177690667),(1411,563012083009781857),(1412,517963990832963654),(1413,133604757168309),(1414,139102717935797),(1415,139102986404021),(1416,30790016974873),(1418,130304007585960),(1419,134152767414364),(1420,12148154542),(1421,118209782333593),(1422,8412584595705812050080),(1423,1058470171944280203),(1424,508942495175229478),(1425,2150183023526277184971203076702218),(1426,57128644878783260614418486),(1427,6936818045462168944774),(1428,117269494144196338226946082),(1429,563012083009724464),(1430,35738087759897),(1431,102816485294234),(1432,819754099772031030),(1433,986394433816969373),(1434,133605831155925),(1435,1058449279075868826),(1436,981904030141407378),(1437,139102986346675),(1438,1094478076094881962),(1440,1134992875521319005),(1441,1094478076094660755),(1442,601707171482019217629267410998),(1443,133605830910133),(1444,103366643761299),(1445,66498447071048940483936394),(1446,6107144206),(1447,8006855301971831169081),(1448,1094495670428688586),(1450,9297667978737956421706),(1451,68916963058810219499421850),(1452,9298023808193931911324),(1453,139104530219218),(1454,8929224050653896237191),(1455,98416425255046),(1456,8966135548799832473746),(1457,563013732276854829),(1458,14564253830),(1459,999917328870326406),(1460,120410953146515),(1461,1094498968963571890),(1462,1094498968963571893),(1463,31738066224965565326655522),(1464,73450582456316567458594962),(1465,130307833036971),(1466,8781438389294415822982),(1467,138554371711148),(1468,14831984737),(1470,9335151499467107565724),(1471,102258474098735),(1472,517946396499173414),(1473,508942495712141337),(1474,56630755123222),(1475,1049460773398061206),(1476,26391433494545),(1477,134706416558269),(1478,1094495120403931271),(1480,563009333223759931),(1482,999917324843294791),(1483,1089992620221554834),(1484,100062000963623),(1485,562982392705753130),(1486,522480785875066930),(1487,1139544311555645623),(1488,3154296849),(1489,385050),(1490,1425430),(1491,62129387085872),(1493,1425434),(1494,48384350765111),(1495,385046),(1496,3691372569),(1497,8191327264449421828110),(1498,1103507265045233832),(1499,100065759461390),(1500,68915892971992665942253714),(1501,62126769537071),(1502,1237039),(1504,62128917135374),(1505,56630687907854),(1506,61578490232846),(1507,73146875099735434166681735),(1508,55012618834602977764950150),(1509,71939498793112749145948328),(1510,8818534579561804955823),(1512,133055739748507),(1513,864790096045736000),(1514,824256600088977543),(1515,102816283992218),(1516,117660629655616),(1517,8929070911222122463402),(1519,1139544312092565685),(1520,995415378779332754),(1521,76473560948512811589664939),(1522,1139544861848338604),(1523,1139539913509036205),(1524,8781492448434943377550),(1525,76473561196225635710099634),(1526,2250768520160596942870),(1527,833266548525547670),(1528,76473487305652255388516522),(1529,58829979648070),(1530,58829979648014),(1531,8966117537147685855366),(1532,8634076146023963771018),(1533,968374537145409671),(1534,8670987648018593210506),(1535,73146948904731627220058258),(1536,139104530301116),(1537,819718361281486902),(1538,100061397180470),(1539,9334921798841600958624),(1540,1139513522210095274),(1541,1058470170803527855),(1542,8781708627814932406441),(1543,106114684625056),(1544,67103352950441142543122578),(1545,106115490029728),(1546,12684107824),(1547,16376070311),(1548,8670969634721742692491),(1549,1067475718978773158),(1550,1139535512979595432),(1552,1139531114798727325),(1553,1139516821147680944),(1554,139104060137653),(1555,1139516821147615401),(1556,8228225256203448934566),(1557,127557845835945),(1558,58830046847002),(1559,986391134678147211),(1560,1139544860908757149),(1561,486447590205251631),(1562,517972787932479526),(1564,138554169466976),(1565,134704335896755),(1566,1135035757280059467),(1567,118759538204838),(1568,1053925882802675799),(1569,1089954680358510679),(1570,1139516820946280621),(1572,15772401839),(1573,65289927187896921448718471),(1574,1098997620519927976),(1575,1071984816164249742),(1576,119309226221622),(1577,999917328870744248),(1578,9298158927726081425501),(1579,106115422724249),(1581,100062068351030),(1582,9298122867041077305433),(1583,6442835990),(1584,8929061902373466005673),(1585,9335151504415446753448),(1586,1071952929722081295),(1587,8412584595705207955609),(1588,517972787999858726),(1589,138546787393617),(1590,85768417189916),(1592,1089956879381520411),(1593,57181517570086),(1594,127555631227030),(1596,999917324843663443),(1597,972893530472513715),(1598,138546787311687),(1599,8191327264457475932294),(1600,134152768118934),(1601,119852807610406),(1602,1071985915743019023),(1604,71939498793112199188775054),(1605,71939498851661743459262606),(1606,119861129461774),(1608,58830449500202),(1609,981870491076845706),(1610,6567734527056520831059),(1611,589328374592853540312551121064),(1612,1139529465464283305),(1613,118209782366361),(1614,522480785270988887),(1615,539779337260333621221463228444),(1616,981886983817371675),(1617,8781496958631842013357),(1618,124806650757288),(1619,8412557571359201657000),(1620,117654254452822),(1621,869297544769167533),(1622,16040935471),(1623,62126769537041),(1624,8191327264454119915534),(1625,106115489980585),(1626,123314123386405014953541657),(1627,1058449279075877039),(1629,53331280142350),(1630,8191345281055143190685),(1631,972846245163270201),(1632,68915671624569631903293594),(1633,8560262133286075433112),(1634,1094478076094898346),(1636,1094477526137757831),(1637,68915671629080378624761991),(1638,100616656707630),(1639,16980041909),(1640,53332421509149),(1643,1062970472097464460),(1644,133605159772313),(1645,8781492450084345192587),(1646,50031738937369),(1647,5369282607),(1648,1058448728514699406),(1650,9298230999068712509610),(1651,999919527893614667),(1652,968376736571383955),(1653,8228225221566617763974),(1654,9298140900129472487515),(1655,463924093771718670),(1656,71939166783244619765596315),(1657,517946396499173398),(1658,124806986391724),(1659,76171366630310925731004551),(1660,6936818045460759527558),(1661,1094495120404078731),(1662,16040960227),(1663,1053941280395296874),(1664,824254950418882710),(1665,6107389969),(1666,846779546028318867),(1667,1135040159353823399),(1669,119857236893723),(1672,119853948862539),(1673,15637995687),(1674,1139544861982597307),(1675,117659959230487),(1676,8633913996085943459883),(1677,98967590600800),(1678,6510305357),(1679,963872585039691799),(1680,684577383084515351),(1681,786447),(1683,98967590600806),(1685,463901001410535438),(1686,463901001410535441),(1687,16241278998),(1688,130305751867434),(1689,8966144560948835467414),(1690,4966629423),(1691,4243233079294842822703),(1692,136123914136696357036982884273683326713862),(1694,2029367053930761338907),(1695,35738154885145),(1696,265742617134940179),(1697,2028404386283927211470834052063238),(1698,1135026963334791215),(1702,134702725259445),(1703,1135026965348057102),(1704,52780920610863),(1705,14942159963120948363279),(1706,1004423119869763607),(1708,14351864159359312551942),(1709,1876184),(1710,995399429887238251),(1711,4612194984015730008111),(1714,824242854582894678),(1715,1049460773397790870),(1718,8781442908838773768327),(1719,3154329617),(1720,133048558166097),(1721,2271884921483841162234270367137826),(1722,122408351372412926619615298),(1723,2373324208112046637570628149190690),(1724,1269872),(1725,270248417060904986),(1726,123315045737123898500644930),(1727,842259452384034928),(1729,6863017558368784269427),(1730,222109000056931),(1731,11289920815357093109783),(1733,2535548808413768866215935795871778),(1735,121506840666264),(1737,53332421484570),(1739,139104529875111),(1740,563012083009732650),(1741,13724936100422196035634),(1742,100062537982006),(1743,8966135553199758000274),(1744,6510313489),(1746,1139544861848379573),(1748,20605366674244735598591584104089976866),(1749,76171108353383043224281258),(1750,842273747645841542),(1752,106115020071065),(1753,265738769448411174),(1755,792729753094307879),(1756,133605159870645),(1759,563012080190840879),(1760,68723436568605),(1763,139104530170044),(1764,139104529817769),(1765,1237006),(1766,436899197137412125),(1767,8781469930986696687784),(1769,950361788171845811),(1771,794705),(1775,16241279057),(1776,9335147001363427688605),(1777,66497856833793073716871316),(1778,6443163703),(1781,1237018),(1783,1103514962096447634),(1784,123615100178949695544049670),(1785,123314123386407213708361757),(1788,8781492447334156582958),(1789,222849156487367541195838472207),(1790,170157800778008366903696169689291595825158),(1791,118760746188969),(1793,1135026963334570064),(1794,981886983817609243),(1795,128104380047494),(1798,794716),(1799,6510313488),(1801,400868200960679950),(1803,53332153073681),(1804,6107144214),(1805,8633923006042299809964),(1806,76473265958251212253388978),(1807,786458),(1808,16375947353),(1809,828762946549137542),(1810,8412544060560386654376),(1811,9298248986526368587956),(1812,794712),(1813,1135026959375114256),(1814,869298094524981421),(1817,119857237327899),(1818,981853445760491600),(1819,68725987041297),(1820,1269774),(1822,1135026965750489152),(1823,102261091696698),(1824,1269777),(1826,119857237680263),(1829,6899861494274374975636),(1830,4362567727),(1831,20771215915288153484462613428554760226),(1832,1269807),(1834,11476009007),(1835,119859250946183),(1836,837769592356388891),(1838,468430991934283823),(1839,56631426211878),(1840,16616688715104353277841031299877453839),(1841,869290946692645017),(1842,1139540462795194525),(1844,702645110592208913),(1845,4243192539750297198647),(1846,539769061058762446553242501160),(1847,9298212975316300472413),(1848,68916852234211894783967389),(1849,9003105606937009897652),(1850,9298230999063343480966),(1851,71031291808897980798419078),(1852,9335052420824926757018),(1854,73148203422956718444920966),(1855,7718191139),(1856,9298023790046486437952),(1857,12415672380),(1858,119853277724753),(1859,133605830647955),(1860,100065759592462),(1862,1094498968694833299),(1863,1094498968694874259),(1865,15637995654),(1866,116561924391024),(1867,8929061901823307538601),(1868,76170960693783435881709594),(1869,10469212175),(1870,14630469647),(1871,14630469654),(1873,50583642456123),(1874,16912449551),(1875,3691192337),(1877,73450656103665879947215002),(1878,50583642447931),(1879,6510166033),(1880,481917599077490714),(1881,16912449562),(1882,15772401710),(1884,1022423230030520473),(1885,563012083009732699),(1886,10201333815),(1888,105559559176240),(1889,12215058528),(1890,8412557569709195894923),(1891,842269349062525062),(1892,100063074705447),(1893,7516987466),(1898,12214566966),(1900,6899911046515867697290),(1901,864744459735711808),(1902,100063074705450),(1903,1004420377198420115),(1904,517963990765748250),(1905,139102986633397),(1908,1026922431410167961),(1909,837732760126152755),(1910,59927343505434),(1911,517946396431925270),(1913,1004403334030155945),(1914,68916999835184433292689550),(1915,409875400349663254),(1916,50031470288921),(1917,1204367),(1919,869297543762387097),(1920,869297543829495962),(1921,1071962826737049773),(1922,563013732679901244),(1924,8780902410904737595407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570094 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14412b802b030d 0x1a0c26681b10352 0x18443a486370632 0x1342ab866911d2) (w 0x7fc0c780491d1e 0x6c617982f705ea 0x4bc03181a504f5 0x155c334805104ae)) (q (w 0x253a0d2c0490526 0x6a402c807910fe 0xc641de80ad034a 0x3a3c5458557125a) (w 0x12ec17982f70092 0xbd40ff81b11876 0x6c61fd8874834b 0x5a403c822f04f5))) (q (q (w 0x2f4a104c0490526 0xb3e3cc87db154a 0x1240d4839d00b1 0x5a40aa827a80b3) (w 0x2b402c825900c6 0x96c02482930cd2 0x16611082290456 0x162184c04f025d)) (q (w 0x69412d82cf0632 0x12454582f305ee 0x1660ff818f1d1e 0x2d2a0d2c0490bd1) (w 0x17402f8169025e 0x88c12980ee859f 0xb3c0d2834f0452 0x1242ab82930cd2)))) (q (q (q (w 0x1d2474780ad03fe 0x1864175818f11d2 0x16406b8a8b098e 0x19bc0fb825881df) (w 0x143413d8063034b 0x23a430c874901de 0x19a40ff8059098e 0x186202cc18f009a)) (q (w 0x2892077c2ed098e 0x9542f6825b073a 0x1240d9817303ee 0xbc431882f70a1a) (w 0x63c7478669118e 0x155c47a805901de 0x7fe026827b00c6 0xbae17484bb18f5))) (q (q (w 0x96c51284a50735 0x1dca189c2550bda 0x22a43bf86e90a5e 0x6cc18981f70db2) (w 0x23a43a488eb0092 0x9ec03181ff05d6 0x63c747804d0cd2 0x7fe2ab88f500b2)) (q (w 0x9ee30982e9116d 0xba6412888b0fbd 0x133213dc27b00b1 0x13a444e860d1d26) (w 0x6cc13d83191936 0x9ee02c80ef0006 0x55411783091249 0x54c0fb812e82ab))))) (q (q (q (q (w 0x23a2097c92504aa 0x5520fbcd5b0976 0x55602482cf02d2 0x6a40db8e570411) (w 0x19a40fb863102aa 0x1640c782930aae 0x2a2c13d80ad03fe 0x2bdc0d441559d1e)) (q (w 0x5cc66281b303be 0x18c40cc8ec506ee 0x391466d81b683ff 0x160431881ff025a) (w 0x5544d182a10e22 0x3a3c0c7805901de 0x38f202cc5570cd2 0x18fc17b8ec1073a))) (q (q (w 0x155c54c84cd0c1a 0x3be1a2845d086e 0x7d412d822b045a 0x64c1498f031946) (w 0x6c20aac669124a 0x8ac116818f88ba 0x8940c741b18326 0x19a40d88dcf044e)) (q (w 0x63e0c9818b0526 0x4bc0d8cdd71c05 0x89414980ad0f3e 0x55400586691b9e) (w 0x155c0048419005a 0x2a2c02681b50062 0x62c02c81b90052 0x1ffc40f82ae825f)))) (q (q (q (w 0x1ac6a789130a6a 0x38ac0dbc5630922 0x38c4778dd70ac2 0x28141f084ab025e) (w 0x2c5b084bb031e 0x2420c802d02aa 0x8c01480310aae 0x1640c581b50372)) (q (w 0x1582097ca8b009a 0x23bc6eb85a1036e 0xf842ab84ab01c6 0x1e7c0a981b0836f) (w 0x96c11581b7015a 0x395c1498a05025e 0x12ec0c786351c5a 0x554739800b16c2))) (q (q (w 0x8c01880090832 0x2a2c2ab804d005a 0x19a40dc8029124a 0x8e0c58059036a) (w 0x253a014c6690349 0x353c2c782e914a6 0x8c001802900c6 0x1cfa016c557009a)) (q (w 0xb43ae874514a6 0x163c02c804d0aae 0x1e401481a8805b 0x33743e7403180c6) (w 0x39bc529882b0fca 0x38c3cf875d0ac2 0x1640268557005a 0x3c5b0402d8b1e)))))) (q (q (q (q (q (w 0xfec36384c500f6 0xc2207bc0f708ba 0x14c20c412f9d0e 0xa4c02f8cd680a7) (w 0x131422e83fa80bf 0x8bc07a80a516c2 0xa4c02f83c901ee 0x4bc60d84e90326)) (q (w 0x8c001802900a6 0xc9431a8557009a 0x1a0c54580591ce6 0x1342ab82f7064a) (w 0x155c018827880a7 0xe9a02fc023009a 0xc9413a82530446 0x210207ac6690006))) (q (q (w 0x8c02c80f50aae 0x5561c1815c81ef 0x3dc3cf8d4f0a52 0x3d402680310aae) (w 0x2b2018c02300b2 0x3d60b4822f1df6 0x2274016cdd70059 0x4bc07a805311de)) (q (w 0x13401180290aae 0xa4c545805f0062 0x2b404a8e8c8053 0x12ec0168cc280a7) (w 0x1e7c1178e8716c2 0x62c149855702d2 0x14c018805f00b2 0xa654580290006)))) (q (q (q (w 0x894016c15302c5 0xa4c0b4896b06da 0xc654580530052 0x64c4b5836d1639) (w 0x77c706872a80bf 0x62c75583490352 0x256a07ac8f50326 0xd3c4ad8dd70ac2)) (q (w 0x392c47a805f01ea 0xa402c85570062 0x1cda018ca8b00a6 0x17e3e0805393c2) (w 0x1e40d481f504b1 0x8c334815b00c6 0xc601881030052 0x3ba07acc3d1055))) (q (q (w 0x8a403d80270056 0x96412d82750456 0x15340fa84191b9e 0xa401880031836) (w 0x19a40c581930046 0x1642ab804d0526 0x2274498846a8047 0x2cac4df402789d2)) (q (w 0x75c67f87991a36 0x8c026825b004e 0x50c09c8346804f 0x312c07e860d11ca) (w 0x2f2c77484cd03b2 0x2a2c33481f709d2 0x2d2014c0d50006 0xc640e88331872))))) (q (q (q (q (w 0x1ec010802b0051 0x9c12b825300a2 0x8600180230cd2 0x9e7378da10e39) (w 0x207c41183d71bf9 0x2241f2877d0ffe 0x39c08e89fd088a 0x1582014c06b1332)) (q (w 0xa6014802b9c56 0xb9c17282b30521 0x1f3c71b870a80a3 0x3a9c3a240ef8f7e) (w 0x158471580ef0052 0x8402c85571bae 0x8602c80211d86 0x1fb45098b4f1171))) (q (q (w 0x1e0441681990bf6 0xdbc1d340298f82 0x20d451487590052 0x20e441981cd039e) (w 0xcac2ab881d1a36 0xe9c1b781b08053 0xaba07bc1cd039e 0x1644509812f85fe)) (q (w 0x1efc3f58ae5160e 0xed43be881f1046 0x172429485310a6a 0x28cc1e7812e8273) (w 0x114468e8bf30a4a 0x212c3e787fb15ca 0x215441588090f2e 0x4be51c8e6f0272)))) (q (q (q (w 0xfa4048848b125d 0x27044fe898509fe 0x209c2018d1d0a52 0x4bc42b885f1086) (w 0x66419585fb01ee 0xf142288e9481ef 0x187c31889fd0782 0x8401480f70f32)) (q (w 0x13454585570956 0x174a010c02300b2 0x1e6430f89bf0a52 0x2694411402999fe) (w 0x1f541ad83591cda 0x14c429a85c91e0a 0x3de51c8e6f0a52 0x1144015c9e90055))) (q (q (w 0x3de0de80f701ea 0x209c08b8403133d 0x3dc3f0885710be 0x1fb2014c5570052) (w 0xd3c1ab81a91966 0x20d405a8f0503d2 0x20e441987d71872 0x155c014881d1a36)) (q (w 0x8c0108e730c36 0x1d22010c04d00b2 0x235c6e389f50462 0xa629589028047) (w 0x2d6c01184bb03b1 0x842bf82930c4a 0x1cda010c5570bf6 0x13617b87c11622))))))) (q (q (q (q (q (q (w 0x1660968e4509dd 0xaa056c0ad0bd1 0x13a4056402b8806 0x10541de83c3125a) (w 0x15bc456805900ae 0x19a46518f030456 0xa841528ca50aae 0xd2414980210c16)) (q (w 0xca4626863e80b3 0x130c2608032815b 0xef4496807d0076 0x155c02b841502f2) (w 0x133201dc0030692 0x18ec49683f1177a 0x6d401d804b1532 0x183c652857b0cd2))) (q (q (w 0x1640d482a1054a 0x842b780210c16 0xec0fe856e8077 0x8201dc021194a) (w 0xc056404b8ade 0xddc5ac804b119a 0xa84631803b06da 0x329414985570c16)) (q (w 0x1a9c0d4403b8042 0x13a4178895b119a 0x18541ef84cd0c6e 0x1054649847f077a) (w 0x39141fe805702f2 0xdb41bb822911ee 0x19a40fe8345069e 0x329401d8bd70aae)))) (q (q (q (w 0xee010856f0042 0x9d402cc8cd0add 0x155c0248021194a 0x3de1c18bae815b) (w 0x12444589750f6d 0x155c024807901ee 0xec05680030352 0x371c11889f4815b)) (q (w 0x253c49e82e8825b 0x4be6eb85a100d6 0x4bc415802b10b5 0xae12d84c91bae) (w 0x253c2218bc11511 0x4bc03585a0825f 0x8a4456866307fa 0x12c466825b045a))) (q (q (w 0xa4c2ab86690006 0x2b401d8021194a 0xff4035812e8097 0x8b401585a10b82) (w 0x164652857b0fce 0x222c07b402b8cd2 0xac0d480790cb6 0x12c01d80210aae)) (q (w 0x2b4384402b815a 0x1640d4404b8056 0x155c015825b0096 0x3294149812d0042) (w 0xa4c096402b8042 0x2a9412d8c848097 0x1cd439787451116 0x31ac22140598e62))))) (q (q (q (q (w 0x4be12d8aa51d4a 0x96c0978aa51071 0x1fb475785a0825f 0x96c45683fd025e) (w 0x39c386412f8cd2 0x50e4cc87128273 0x1a64351828f03e1 0x2dc33686791652)) (q (w 0x19a412d8c8502ba 0x43c089859d0422 0x50c5528357165a 0x207c41587d50fd6) (w 0x32120a9c77d0ffe 0x4be334888b025e 0x1f5c3f285291c7d 0x17ec02c8153025e))) (q (q (w 0x155c02582d50cd2 0x182c640404b8ade 0x12c06b8c9b0632 0xac652803b015a) (w 0x1384361402b8042 0xec4bb8ae28077 0x15ec149862513ea 0x1faa01dc02b0042)) (q (w 0x12e3f687fb13fa 0x1f5c081834f166d 0x9c444589990736 0x207438a883500d6) (w 0x2b671c8b3680b3 0x9c444587e5182a 0x27f442f872300d6 0x2b202cc55700b2)))) (q (q (q (w 0x2a943ea8caf069e 0x209c389806b04e2 0xec02580591056 0xfd202cca9d0aae) (w 0x20d2056c38313fa 0x12c32b82671c6a 0x54e2d98e34825f 0x63e3e788950e89)) (q (w 0x64e44a89fd0e69 0x64c3dd876d003d 0x63c5db81530aee 0x3a22097c04b025e) (w 0x155c0978bb708a2 0xc0d4803b00f2 0x305c614405980b2 0x130c45c412f83b2))) (q (q (w 0x4bc305887305de 0xac0c5802119ea 0x166010856f00b2 0x19a4101850704a5) (w 0x8475c818b071e 0xc13b8321074e 0x842b780590056 0xee01d856e825f)) (q (w 0x82097c021025e 0x14a470640218076 0x9dc45c82568077 0x5740d484d300c6) (w 0xe0c0c580f715ca 0x3de41383230092 0x1d9c0d488a11965 0x2e466e8e19175e)))))) (q (q (q (q (q (w 0x3dc01d87cf0e8a 0x4bc1c985570cd2 0xac01080590092 0x164024812f1d86) (w 0x2cec34d8ee28043 0x1a12015c0210526 0x564171815d022a 0x1f0439b80b919ba)) (q (w 0x18fc3a582f7063e 0xac42fd86150976 0x207401086291002 0x22dc3cf40598aae) (w 0x16414d82970582 0x16601085570c52 0x36e421c84e511b1 0x18a445b40f78042))) (q (q (w 0x4be010831f0042 0xa72051c0d10145 0x18fa0a9c02108fe 0x18a430a84bb1d06) (w 0xb0458b418f8042 0x843148059031e 0x63e2ab802b11ea 0x12943a783650fc9)) (q (w 0x64c14d81668327 0xac2ab818f069e 0xae010862902a6 0x1fac3988ef90ea1) (w 0x155c097802b0f72 0x18ac618402b81ee 0xe0c17f82de825f 0x22dc3df87eb0e6a)))) (q (q (q (w 0x83c3db41538aae 0x14a475641678f9e 0x12e3fd87d10096 0x1f3c2da89e10e89) (w 0x22dc31f84d31382 0x3dc02c855702a6 0x9f4149802b025e 0x84160829b058e)) (q (w 0xb0456489c082a7 0x63e02c8021058e 0x1f946a782390ed1 0x19a40c788091096) (w 0xa6c025815302d6 0xa4c010802b025e 0x59c07b855700b2 0xac097829b0096))) (q (q (w 0x16407b82930042 0x8e41ce404b8aae 0x22dc39a815505fe 0x54c02587bf0fd6) (w 0xb1c07b85570cd2 0x56a025c0210582 0x2b428081538876 0x18fc18f81590706)) (q (w 0x18a458584610976 0x12c1b983470206 0x1640158293025e 0x33b4056c5570042) (w 0xa4c010802b025e 0x1cd20aac55700b2 0x34fc17b8629116e 0x20ac3ea835710ce))))) (q (q (q (q (w 0xa4c09787bf0fd6 0x155c01080f70056 0x28e4465402b815a 0x18a430a846109fa) (w 0x164025802b02aa 0xae05685570042 0xac01084bb0e95 0x86010802b1412)) (q (w 0xae28e8b970a41 0x12e2de88c50b89 0xc2c4c1887d1c45 0xd5c143886080b3) (w 0x1f1a056c3390676 0x11443f040f78192 0x6740248036825f 0x59e2088a8c82ab))) (q (q (w 0x18620c7c4e90995 0x146c5af809702f2 0x11ec01784110996 0x27620c9c02116a2) (w 0xec455f419d8b1e 0x3da0d2c441083e 0x6c625a84b307a6 0x157c2b1844d1af9)) (q (w 0x125410e8674836b 0xe6c1cc81c50ca6 0x1141098abc836f 0x4d20fbc337066a) (w 0x33244ac413587d2 0x8260368a5083ff 0x762107cd0b1c09 0x1e42db42238c4a)))) (q (q (q (w 0x1c2a112c66900c6 0x8ae0ac80c91332 0x118a117c1e90671 0x39643df425380ee) (w 0x9ee62781a884f3 0x9ea147c2230aa1 0x19a40ae8baf00c6 0x2014384801e84f7)) (q (w 0xa463fb878f1086 0x1812149c2670bed 0xa5e233897b14ba 0x15842b184d71be5) (w 0x2c0108bf6853b 0x8f6680823c8567 0x19d2167c3e50d7d 0xbe417e8b291b66))) (q (q (w 0x79c039890c85bf 0x79e0618d4080e7 0xba620e84250b45 0x88c6ad82c90aa1) (w 0x1f72164cdc7109a 0x1f22175c7df0ace 0x3a9c39043099806 0x2df2185c7cd0e86)) (q (w 0x225c1a4850b027a 0x2d6c46b849b0142 0xeac185812d0c4a 0x62c0c88cfd0652) (w 0x4f6118822d044e 0x7ca185c1e910f1 0x223c09b43138d32 0xe3651089b086b3)))))))) (q (q (q (q (q (q (q (w 0x2cf21c7c12d0591 0x372461343b586d6 0x18945f583b50e92 0x18942d7845e877b) (w 0xf160ed8e068783 0xfd623381170a01 0x9961328069003d 0x20d441988e316a9)) (q (w 0x211c64e880e87f7 0x103e2bc8573103e 0x1f5c41a8dbf1071 0x10660058bc6882b) (w 0x1fb438785530fed 0x27c04d8710883b 0x10c615089811b3e 0x2a942b085f11721))) (q (q (w 0x11766d585be886f 0x223443c8d531b09 0x24340cb445f83d2 0x19d40c1868f1aa6) (w 0x357c22f825f04c6 0x11dc4e8445f83d2 0x11ae01083bf09c2 0x2d6c309847f1545)) (q (w 0x1d8223bcdc70c4a 0x2724418449b9b9a 0x12ce1d08c96894b 0x15c225dc3c50c89) (w 0x1614645830f076a 0x1e2a187c2030bd6 0x13060b681711922 0x130e52386f90e31)))) (q (q (q (w 0x5740ac80671ab1 0x131e5968d42898b 0x17ac22e8ce5196d 0x13262b8845d8406) (w 0x3aba08ecc430239 0x2d34414852107fa 0x2e43a181610eca 0x1a402487cd175e)) (q (w 0x1d0c05c8ba080d3 0x1ecc41b80690006 0x28404e80490f9a 0x2ec43e640698e42) (w 0x7541d644e18092 0x3e407d83f70072 0x1a42708743064a 0x25404c800b0f66))) (q (q (w 0x77c435885c8073 0x1ecc02487211536 0x35bc39040398072 0xe601c81030f66) (w 0x218429c866710b9 0x77c1a2406986e2 0x20dc034885d10d6 0x1ecc62b87650e42)) (q (w 0x22543e640398072 0xe601c87430092 0xe2034cc131639 0x282a01cc7b30f22) (w 0xf9445f40f9824e 0x28e466f8491083e 0x1e42288ae51782 0x3140ad8d5910ba))))) (q (q (q (q (w 0x201c3c9807902ba 0x1f8c02487cd108e 0xe641b87b30072 0x158c292844d0d7d) (w 0x3ee68e8cb50abe 0x75613083030739 0xfde2918ab11781 0x4440ac808d0a01)) (q (w 0x38e4549852089c3 0x201c3c9826489cb 0xe43fc87b3108e 0x4d41cc40398e42) (w 0x4d629c89b71572 0x302c5748753180d 0x34ba277c0490406 0x35c42b045078162))) (q (q (w 0x48409286c48a17 0x14361018996824b 0xbc2297c811106d 0x30477b454d8632) (w 0x664028446988d2 0x18c01f806704ae 0x14601c880702ba 0x20a465d84f71b41)) (q (w 0x55c06488190aae 0x20dc2a7866900a2 0x1f34283823c80a3 0xe4424832b00a2) (w 0x385c40c40518e42 0x45c41485571ae2 0x20dc2a780510fc6 0xe743fc40518e42)))) (q (q (q (w 0x163c321893105ee 0x158c269825b0bf2 0x377c028885d106e 0x2864675863e80a3) (w 0x29c16282d105e2 0x5a417b87cd029e 0x1d0c1c9839d142e 0x12475387cc814f)) (q (w 0x20da0b4c7430ff2 0x280c74b42d18a16 0x1d940538955039a 0x1f3416885230266) (w 0xe7450b834f05ee 0x40c01c81690736 0x96c02887430a9e 0x148c16840a78e42))) (q (q (w 0x5a61a78133961e 0x20a42ab811d1031 0x20dc39082d10a52 0x476028816910c2) (w 0xfa426d842514a9 0x15842af86510ca6 0x5a641b8743100e 0x158c0ae843d096d)) (q (w 0x310c168c0bb039b 0x14a441485571032 0x5a63a1883702d2 0x474158805110c2) (w 0x142e63887e2823b 0x4740998375070e 0x18c77a411d8a9e 0xe9c3e681cf112a)))))) (q (q (q (q (q (w 0x4ce01c88490092 0x225450b82ff1e11 0x1fe477987cd0172 0x1d0c33480390266) (w 0x4744aa80a700a2 0x3bcc69f87cc8267 0x29c02887430072 0x4cc1a7811d12aa)) (q (w 0xdc41c2850a814f 0x153c09980a70ff2 0x9fc17d82e28267 0x4cc43087e302d2) (w 0x5a602887430172 0x155c40c8c430abd 0x1d9408585391052 0x153c1a7816906de))) (q (q (w 0x1f340998861106e 0xe465980510092 0x1fe2028c11d12aa 0x1f8a028c051014e) (w 0x42c08b87650a66 0x2942053c0391092 0x155c40c88531ae2 0x8a403180a71052)) (q (w 0x153c3348039124a 0x29e028818b106e 0x42e57284511c25 0x155c40c815710ba) (w 0x328c3f181171052 0x29c01c866900a2 0x16a208ec8370a9e 0x15241e9843f032e)))) (q (q (q (w 0x77c15d86dd0d9e 0x3214112807710b2 0x201c3c9811d02ba 0x20a42ab8819021e) (w 0x14465187e3022e 0x153c05380390cd2 0x2a942978860823b 0x1fe41a487210fc6)) (q (w 0x96c13a822110ba 0x40c02880a7023a 0x19ea028c0390a9e 0x2fd4038807709c2) (w 0x29e5f982cf0806 0xe208ec37b196d 0x340c3f141339892 0x14a44308039023a))) (q (q (w 0x4762b0852b0eca 0x211c4038793014d 0x158429385630922 0x29e390811d10b2) (w 0x269208ecdf11969 0x47415783ed0b3e 0x1474081807702b2 0x111453983fd080e)) (q (w 0x201c3c983cb10d2 0x15842488523108e 0x29c41480510ac6 0x141c267416990a6) (w 0x158c269881902d2 0x28520b4c05110b2 0x1a7c0b484ab15da 0x148c2b184d310a6))))) (q (q (q (q (w 0x29c41480510ac2 0x3c1415e839882d3 0x373a0cbca471446 0x2f341a781251bc6) (w 0x20647828cf712aa 0xc8c1e1849d094e 0x258c621861b0596 0xe4498863b0c86)) (q (w 0x29c414852309a6 0x1242c78ab90eca 0xfb46be81970ff2 0x72440385610ac6) (w 0x5a4430893d14a6 0x1e4c423805110b2 0x19f42c98852814f 0x1f343f181f104fe))) (q (q (w 0xe6c3fc80490992 0x1e4c2fb864b0baa 0x167401c8235108e 0x4cc053412590c2) (w 0x2162028c85d00a2 0x1a544308125127a 0x171c45f86bf1246 0x17e42fb842907da)) (q (w 0x9d413b885d12aa 0x148c01c8847100e 0x96c2b185610922 0x17e442e403980a2) (w 0xbdc12d86430b1e 0x96c01c87f9073a 0x35c42b184d300a2 0x5645f683988073)))) (q (q (q (w 0xe601c883680a3 0x2632053c11702bd 0x35741a4412587fa 0x16941fe81df0a3a) (w 0x219a099c5c9131e 0x3aea0b4c357197e 0x2ecc07341978ace 0x23c30341f180d6)) (q (w 0x149429388be8597 0xbee2848038859f 0x117a1c3c1e91b15 0xe1c143827f050a) (w 0x117e5b5803884ff 0xe9c4618f031041 0x1ac38544a786e2 0x32dc3128be48993))) (q (q (w 0x9b45ad450786e2 0x1834499450b9b8e 0x142c4b5452f84da 0xdc42b6850703ea) (w 0x18ac5f144a7894e 0x9dc13a81c3076a 0x13ba1dac371094e 0xdc45f2857106e2)) (q (w 0x9dc0e1862f076a 0x129e1da8049135a 0xed425381f514ad 0x15f42af43b58092) (w 0x124291804d0ac2 0xc9451b8371074e 0xe9c464827d044e 0x1241b88a570442))))))) (q (q (q (q (q (q (w 0x29ec70e8558809b 0xdc411381fd076a 0x12452b804d0686 0x89e5d08712809b) (w 0x2d6a253c6251131 0xd1429786250f42 0xdc402684a712d6 0x14242d883bc809b)) (q (w 0x1243128c0117ca 0xef602683711186 0x58c2a38297044d 0x6a4291803906e2) (w 0x186c1da8d17006e 0xef40248ae9163a 0x58e31783711186 0x309c0e981d70c79))) (q (q (w 0xa5e02681630386 0x6341608b151845 0x58c68a83b5052e 0xd146c7806882c7) (w 0xdc44618163068e 0x2e8427a870080d3 0x23ec0d48c5f044e 0xed401b83471a2e)) (q (w 0x12457488c3163a 0x1a45678371077a 0x20c4104871482c7 0xb2104ca9d0f4e) (w 0x25410685df00c2 0x58c4a48343001e 0x28dc5678ae9163a 0x1241de80691266)))) (q (q (q (w 0x1341da83711186 0x1241de8ae8805b 0x308c1da83711632 0x3954026802d0de2) (w 0x308c12d83b50352 0xb6016804d0de2 0xe2026c5811769 0xdc470d40618c32)) (q (w 0x58e4af833480d3 0x11842b285ff00c1 0x2bf41348ec8841b 0x1ff2113c2450482) (w 0x227c01c429786fe 0x29e03c80a68583 0xcd64788a9907cd 0x11521daca991619))) (q (q (w 0x112c12943bd80d6 0x1a845f94253889e 0x23f434b83d70d72 0xf9e20185a903de) (w 0xe2225caab0071 0x220c1cd42b38566 0x13f2227c7e10fee 0x37ca22ac3370bfa)) (q (w 0x1dc0ab8105079a 0xc9c6278642894f 0x141e33488dc89df 0x1932284c6691e05) (w 0x1b245418a730842 0x111402180770cf6 0x444234450b8882 0xa1c17c81f688d3))))) (q (q (q (q (w 0x1b457e452f838a 0xb42ef83b480db 0xc740ca8297184a 0xa5e23d8038832b) (w 0xe2156c5fb0559 0x184c01c429b8536 0x11ee30a8038876b 0xe22a7c6170071)) (q (w 0x182c01c4551911e 0x15ee30780388adb 0xaaa2bfc6090071 0x17ec24442ab8bf6) (w 0x160631280388913 0xe223cc4790071 0x11fc01c44818902 0x1616306803888ff))) (q (q (w 0xaa2150c2a10071 0x189c01c42a98bf6 0xa9615280388b3f 0xe2151c2a30071) (w 0x17ec2b845a19276 0x16c64c080388ae3 0x29a22dbc9f50071 0x139c01c45bd8bf6)) (q (w 0x16fe2fd8ab489cf 0x298a2e0ca670071 0x29fc01c45c58bf6 0x17a63a580388bab) (w 0xe22f6ca970071 0x2dc401c45fd966a 0x18265b680388bff 0xe2305c5fb158d)))) (q (q (q (w 0x17ec1d9460d973e 0x183e5a380388767 0xe2308c5fb12e5 0x17ec5c54613968a) (w 0x185e2fd8bd08c2b 0xe2250c5fb0941 0x17ec5ff46199686 0x189646b80388c3f)) (q (w 0xe2313c7d30071 0x300401c4629998a 0x18c62fd8cf68c57 0xe2319ccfb0071) (w 0x28d401c46359372 0x192e69980388c8b 0xe232bc5fb15e5 0x213401c465b9b8e))) (q (q (w 0x1a166f080388d07 0x341a347c9eb0071 0x17ec57446918bf6 0x1a6e2fd8e268d2f) (w 0xe2350c5fb12d9 0x17ec63046a39b2e 0x1ae64ac80388d4f 0x2d72361c9af0071)) (q (w 0x17ec73e46c58bf6 0x178e2fd85e28d8f 0xe236cce870071 0x2d4401c40ed81da) (w 0x10ce21980388e13 0x2f6a38cc9690071 0x17ec24147218bf6 0xf561ea80388907)))))) (q (q (q (q (q (w 0xe2395cb5b0071 0x16bc01c47439b72 0x1d2e2fd8bf08b5f 0x24a221cc4390071) (w 0x1c4401c47538bf6 0x52e0a580388e23 0xe23aac5fb1535 0x292c01c475d971a)) (q (w 0x1dfe52180388ecb 0xe23c8c5fb14ad 0x17ec01547939366 0x4b609680388057) (w 0x1ef2164c2c90071 0xa3c01c47998bf6 0x64e0c98038851f 0x2b2011c0230071))) (q (q (w 0x88c01c40ad8bf6 0x8601080388447 0xe20b3c1670071 0x7fc01c40bd817a) (w 0x11de23b803883ff 0x103a1e0c3c10071 0x17ec20c440f8bf6 0xe3e1c780388833)) (q (w 0xe21acc3590071 0x25c401c479d9356 0x1e862fd8dee8f3f 0xe22fdc5fb0f45) (w 0x10c401c446b88d6 0x1e8e5ef80388863 0x1f8201cccd90071 0x10543f647a79106)))) (q (q (q (w 0x1ece2b38c90882b 0x186630c8ec70691 0x10723dec29717f1 0x159c2d2441d8736) (w 0x2d605a87c88f9b 0x17d23e9c4610b55 0x1eda1f5c5f707d6 0x1f8e3ef87dd1a6e)) (q (w 0x366a3fccd370f71 0x1fe43fa47ff8dea 0x2b943eb47f98fe6 0xa1c75848078fc2) (w 0x204662887c09013 0x20663db88670f9d 0x1bd437280811b35 0xbe417e868b0cfa))) (q (q (w 0x1b961308d728103 0x194a37ac1f51b9d 0x222c3df45d78bae 0xc8400846538f6e) (w 0x3543c148298636 0xdfe1bf8d1a906f 0x117c36c80990c95 0x148c76a45ff8bfe)) (q (w 0x1b6614b80210a36 0x4ac30989ff0c4d 0x148c3e285ff0db2 0x204431346d98f82) (w 0x1b6428d812b0c26 0xa5c01087c50bfe 0x184c205856e8c27 0x189c3e28a990e12))))) (q (q (q (q (w 0x13445b2879e8db3 0x15c36c876f012e 0xa5c01087090a36 0x1edc4cd874c80af) (w 0x25c3b78a0f02ce 0x20443cf80b10c4e 0x1bb2268c2970042 0x15842af8a3909b6)) (q (w 0x1d342a387cf0db3 0x1e6c1ac87b71336 0x148c3dd87c3175e 0xf842ce80b100ae) (w 0x34439684e707be 0x11ec30d861302f2 0x13442d0841116be 0x204431380210f3e))) (q (q (w 0x184c2b787c1052e 0x15845398abe80af 0x1f0c2b184d509ae 0x15c01b84f10f76) (w 0x1f043e5859d08a2 0xd6602b8037180a 0x134623284970c01 0x32222d0c2bf0c45)) (q (w 0x2541554613989e 0x53e1a3814f058a 0x1c52162c4d7130d 0x119c3024623922a) (w 0x1c262e487cc8ddb 0x10623cdc2f7110d 0x2b9442247bb81b6 0x34b23e2cd5b09a6)))) (q (q (q (w 0x1f14417426984d2 0x1f8443f87d08f8b 0x21065d0871c905f 0x24b2422c5811259) (w 0x28ac24283bf093a 0x2cec153409b8136 0xca409e8d14890b 0x1a0c111860f051e)) (q (w 0x1f7209ec7c50b02 0x1eda194c8231322 0x38224ec7bf1322 0x12400480dd09d2) (w 0x21263e28a80908f 0x2406e83c51261 0x20a2426c8470092 0x584426810112c2))) (q (q (w 0x211c024800901ba 0x2aa43b5484d8f8a 0x24dc0d444138826 0x16c20984111e02) (w 0x6a403e815100f2 0x12413a805d0442 0x1760b083a504b6 0x17400881d71261)) (q (w 0x211c0b080b1074a 0x37442680a901d6 0x1763e280490012 0x6ec448859903b9) (w 0x2a642480090092 0x3064206820b00b5 0x2dfc0538c8280b7 0x12741948d2b0346))))))))) (q (q (q (q (q (q (q (q (w 0x1e405483c900b6 0x1240d4807d0006 0x1f141b783810162 0x16c13b8c0e80b7) (w 0x38407480ab028e 0x3740b080eb1092 0x12442681490012 0x76c498405b80ba)) (q (w 0x212409f88290202 0x1763e281610702 0x9dc0d4807902bd 0x40c0b08321074a) (w 0x2c4081815e80fb 0x20a44c940a780b6 0x240248bc904ea 0x1e405340a98f8a))) (q (q (w 0x17403e80a90352 0x16c02780550162 0x12400480dd108e 0x1f1454c8c10809f) (w 0x16e3e283c880ab 0x22d202ec7c509c5 0x1f144ce407d8f8a 0x4e3e28012814f)) (q (w 0x32008c7c50021 0x1f143d4400d8f8a 0x2ae3e28a988153 0x1702070c7c50f49) (w 0x1f142a040e98f8a 0x51e3e28ad881d7 0x2d5a0a4c7c50e91 0x1f145dc415f8f8a)))) (q (q (q (w 0x7763e28ca68377 0x332a105c7c51981 0x1f141f743298f8a 0xf263e286348703) (w 0x1a121f7c7c50c95 0x1f14565440d8f8a 0x12763e28e248827 0x7ea271c7c50f69)) (q (w 0x1f1464441fb8f8a 0x17063e288208a83 0x14ca31ac7c51ce1 0x1f142d745338f8a) (w 0x192e3e287e68b5f 0x319a32ac7c50ca9 0x1f1456146858f8a 0x8f63e2823c8e93))) (q (q (w 0x8a147c7c5051d 0x1f141e040238f8a 0x12ce3e284b28783 0x17fa187c7c5061d) (w 0x1f1430945ff8f8a 0xea413b837e8c27 0xdf21bfcc45075a 0x22c41d683a904ee)) (q (w 0x1f5c084805e86fb 0x22c41d5875906da 0xc941918d1b04ea 0x1f5a02fc049063a) (w 0x163c1b5843914c2 0xd3c3ac85f51a36 0xdf412d827704ea 0x30e402f83ad0752))))) (q (q (q (q (w 0x17e41a80490f82 0x22cc18e83231a35 0x170202fc05f06fe 0x1bd21bec05f0746) (w 0x1241d1837d0316 0x3554335437d80be 0x153a1bfc7c102ba 0xcf476387090902)) (q (w 0x18c12a8d6d03be 0x24e430d88f506fe 0x12cc1b788391e0a 0x17c1d38c23069e) (w 0x20c42b78833106a 0x24f212ac37d0092 0x20cc41a8839153a 0x96c13b8d1b032a))) (q (q (w 0x9561be8cab04aa 0x2b521becde5006d 0x2b8440e437f8092 0x1cda1d4c7d71322) (w 0x1f041d480b90c3a 0x9541bf87d70092 0x1245db405f80be 0x7c212ac71500d6)) (q (w 0x1c5454e825509d2 0x1f041be805f0cd2 0x28bc239405f8092 0x2e1425c848b0122) (w 0x56401f807707a6 0x125c6bb409182ba 0x3c1449c83990736 0xdf6291838e84ab)))) (q (q (q (w 0xca4501437f89a6 0xe721d4c191061a 0x85459143ab85b6 0xebc4348800875b) (w 0x3821d7c8050762 0x1342a640e18a7e 0x102c053851a8763 0xe74632815c814f)) (q (w 0x39dc09481728873 0x104a239c1b3163e 0x251a24bc3a915b6 0x4540ad44b38aaa) (w 0x2cc083453f80e2 0x4445354107875e 0x14fc083815902ba 0x1dd43f7873101f6))) (q (q (w 0x322a7c3af0fda 0x842ac45c195b6 0x40c6f588d08c3b 0xddc2e08123023e) (w 0x1fa208fc62906e6 0x266438d41238f32 0x161c4fd860686e7 0x7f419481748deb)) (q (w 0x2dd44754329840e 0x2cbc2a0476b80c6 0x17ac1018ce117d2 0x1e960058b668f33) (w 0x30323d4c18b10c5 0x19a446947b58cd2 0x1fb41ab88388f8b 0x5360a68563083a)))))) (q (q (q (q (q (w 0x158c3f689170e29 0xf520a6ca9d029a 0x1f0c00f43d58bfa 0x1e4121816b0756) (w 0x217a1d5c3af175e 0x69c4b3440d881a 0xea42e0441d818a 0x17f61bc83488b83)) (q (w 0x1f9e291838f1cdd 0x217a400cce50f51 0xbf43c788431c9e 0x190c2c78d9d0bf2) (w 0x15841ce839b05ee 0x3b6a402c3af153a 0x22b41fe880517b2 0x19a43d4825b0aba))) (q (q (w 0x1fcc0648090900b 0x20861d787750f72 0xdc064809108b5 0x1e1a22dc3af0042) (w 0x20a60b581711cbe 0x19a440c81f50281 0x163c58387ca908f 0x211c17b884d8c86)) (q (w 0x20a422d87c90f9e 0x84001803709a6 0xc30e88051042 0x84269803709ae) (w 0xe3c281872a88b7 0x1874402856f08b6 0x8401b84d70006 0x184c575445b89a6)))) (q (q (q (w 0x292404880631a4e 0x20a401c86690192 0xc9c4264503875e 0x140c3e487cf1662) (w 0xa3c0108003006e 0x140c01b46138072 0x116c30983590042 0x116e26980030c3a)) (q (w 0xe62281c4a51025 0x14e474d46138f36 0x1534264479b9d4a 0x13e413e89a90162) (w 0x1c346e081091336 0x2016636845318d6 0x56c089838d0ac5 0x14d43ad874f0e8e))) (q (q (w 0x15843cd87f10a72 0x13ac2ab8155100a 0x19fc01a438d875e 0x2140418671038e) (w 0x10ac0448113018e 0x1b4c035899901ce 0x1d6c3a787470e06 0xe3432380e309e2)) (q (w 0x158c26a84d70ac2 0xebc2ab815509d6 0x1c1438b8486806b 0x266406380c100e2) (w 0xebc084899b09f2 0x26c403587ae8107 0x20c3ec870d0ee2 0x158401a8537075e))))) (q (q (q (q (w 0x13ac2ab81550ac6 0x347a01ac4eb1bae 0x39a403580e709f2 0x20e01a855702aa) (w 0x1c34381810912fd 0x55401a80830e02 0x89427c40358aae 0xe6c19c825b03be)) (q (w 0xb3a041c3550212 0x157c226853f0db6 0x1842042c3af0ac6 0x71e3348bfd1222) (w 0x156c16783e517e5 0x122c45f438d875e 0xe342b08a3b089a 0x21468e853f0db6))) (q (q (w 0x15c441881c7109e 0x155c01080031046 0x1e1c3e380f7006e 0x280a042c3af1076) (w 0x74618b8c2b03a2 0x360a215c3af144d 0x7746044487852a 0x177c2db44eb801a)) (q (w 0x19fe27484ce8b6f 0x844e186850e41 0xb82342c36f0092 0xd140d4827d1d92) (w 0x7f43e5836d1892 0x4a409586d68e07 0x1fdc3d383988e9f 0x1fc64cc871e8f37)))) (q (q (q (w 0xbc4402c2f70f11 0x27404b80490fee 0x4843b181290fc2 0x71473084f8813b) (w 0x1e6c22782830426 0x1e3c0ac83370672 0x1e9c3b187e11086 0x155c0c74121875e)) (q (w 0x27843a089a9102e 0x1f2c04f80970206 0x26a440b409d813a 0x113e10d8794831f) (w 0xb0442f86d91069 0x16c1f08bf90b3a 0x1d0423d861b0946 0x3c1f780d10132))) (q (q (w 0x146c291897d1086 0x128e1d78481013a 0x32436cc0e70e3d 0x1f2c2518795902e) (w 0x11ec1ab8a068947 0x120402482a30fee 0x148c16087e110be 0x128c151809d0a36)) (q (w 0x16ec1a644a38902 0x128c005855100c2 0x3c04e84810a42 0x120404e800f17f2) (w 0x12042b780608947 0x19342ec86508b77 0x1b8437186b71aea 0x142c224844d13ca))))))) (q (q (q (q (q (q (w 0x21444ee82c110be 0x159430d85bb0b3a 0x1e3c043806108f6 0x205c24084f11086) (w 0xebc25188350aae 0x1e3c04888508a17 0x13c41d788170192 0xa8c3e584a30aae)) (q (w 0x274c40b44a38a16 0x27dc31f450b8aae 0x20d413e850b05ee 0x16ee18c8c808a17) (w 0x10f625b843d0ac5 0x1d0405d815d1566 0x16ec2ecc835102e 0x2d7c2ab850b0f96))) (q (q (w 0x2942285c00b001e 0x1c7c0358851153a 0x2d7c3d286b7902e 0x142c050800b001e) (w 0x29140d386788a17 0xebc06489d305ce 0x20d46d0871e8dc3 0x2a7a3cdc9210a46)) (q (w 0x38a441a47a589a6 0x2741a683470f4a 0xa7c22747a58a16 0x594090429f801e) (w 0x142c16382a88243 0x2843cd42a98946 0x1e468b815c889f 0x2c0078cf90006)))) (q (q (q (w 0x113e227809d0352 0x3c5af855716cd 0x2142050c0a10016 0x113c59b8857173a) (w 0x9f4285861b0142 0x2741a3809d0946 0xd340ef8edc889f 0x8d404e85570f1a)) (q (w 0x1f2c2a687408a17 0x142c40b80c9119e 0x1afa285cbaf0162 0x105c08284d50836) (w 0x147c03b843d1bf6 0x292406489a9079a 0x1e9440b88350c2a 0x4dc3e58bf90aae))) (q (q (w 0x3c28581a90436 0x13c4421878f010e 0x274227832b0946 0x29243e54417875e) (w 0x6a403c82910092 0x105c23e8817026e 0x277425c4291813a 0xa4414f87cb0192)) (q (w 0x105c23e881708c2 0x1e543e54291813a 0x2c1488dad0142 0x2da435b40a1801e) (w 0xa7e05082a90523 0x3252154c56710ad 0x21c0908605014a 0xa7c25180a1013a))))) (q (q (q (q (w 0xf4c5398560882f 0x1a4c4d881ab0892 0x1dc21e86790cf6 0x2ebc0ac815d0226) (w 0x10f60e0841b875e 0x1e3c04382e305ce 0x1f8414388351086 0x205c06484a30142)) (q (w 0x128e067854c889f 0xa7c2ec844f0f96 0x1d0405c86d8889f 0x5943f8450b8f96) (w 0xa4428580a3014a 0x11f414f80a1013a 0x1d94335409d889e 0xd3c1ab840c8147))) (q (q (w 0xa4615184a2814b 0x209c16089c110bd 0x11fc41a82a3013a 0xa7e01085d509a6) (w 0x1d0414f897f102d 0x63c3e542918522 0x344265418f8522 0x11fc4f0874109d2)) (q (w 0xa443e5818f0042 0xa461d78906831f 0x19e2003c3af000d 0xebc33d429f875e) (w 0x113e1d78a20881b 0xeea251c3af0da5 0xebc35a43bb875e 0x147e1d788be8a17)))) (q (q (q (w 0x1a322eac3af0d7d 0xebc33645d9875e 0x19c61d786708cdb 0x29e233cc3af14e9) (w 0xebc52a467b875e 0x1ad61d78aee8d1b 0xaea35bc3af1135 0xebc47e42bb875e)) (q (w 0x4161d781048d7f 0x35f2369c3af1a71 0xebc51f46d9875e 0x1e561d78d528ecb) (w 0x257a36dc3af0db5 0xebc6ac479b875e 0x176e1d785da8f4b 0x19ca410c3af1be5))) (q (q (w 0xebc3d74673875e 0x211e1d78dfa8f5f 0x7a08cc3af0231 0xebc65a401f875e) (w 0x214e1d78dfc909b 0x200a42cc3af1209 0xebc3b44803875e 0xabe1d782ae8ed3)) (q (w 0xa242ec3af1361 0xebc0da4029875e 0xa761d7829c836b 0x3ea132c3af04c9) (w 0xebc26340fb875e 0xa361d7828c898f 0x131209ac3af0269 0xebc13f44c5875e)))))) (q (q (q (q (q (w 0xf9e1d783e684ff 0x58a430c3af1c9d 0xebc1674163875e 0x4761d7811c859f) (w 0xe1a253c3af094d 0xebc0484387875e 0xdec440855e8123 0xdec4f9865a86f7)) (q (w 0xdee4e084f110be 0x13c438f8e331331 0xe9c1a78a6e875f 0x88c191861b10be) (w 0x361c172486383b2 0x21a6455819f05c2 0x1a9443482b51621 0x29bc32685cf109a))) (q (q (w 0x136c02487cb1086 0xb8a15ac52909ba 0x18ec13e8b870162 0xad430d83b5125a) (w 0x215c2b7813d10be 0x1f2c19588510e06 0x1d0417b82110092 0xdec18880210cd6)) (q (w 0x26fa09ec405064a 0x4f63a1813d10c6 0x4f4108c4d306f5 0x6a47648b88827b) (w 0x1244ab89bf04ea 0x134c3a1871f04b6 0xc440108c1084eb 0x2d242c283af18ae)))) (q (q (q (w 0x75c4df864b1182 0xe8c1d0863f0c86 0xdec269874304ea 0xb9209ec049027a) (w 0x9d63e581a91d92 0x4f6413813d1069 0x7fa08fc11f0e31 0x7fe10d82f71b96)) (q (w 0x2740c78a0b1c65 0x25e36b8551012e 0x27143a786330699 0x25c007804f0162) (w 0x3c02789c4831f 0x155215ac0b1012e 0x146c4be8a951422 0x13c14b874f0c66))) (q (q (w 0x63c04b82b5054a 0x1d3c1f740978042 0x38cc44084fc831f 0x118462b82b5904e) (w 0x20d40c7802116ce 0x29642af4311812e 0xb9a15ac881056a 0x186413e81a91d92)) (q (w 0x3be43b1836f1416 0x1f2c18887410172 0x12404b818f104e 0x35fc15a88348623) (w 0x25c0c780210622 0x15606a8054812f 0x4f414b83ef12fa 0x12404b800b1af2))))) (q (q (q (q (w 0x36c02a40978042 0xa5c01083ef12fa 0x36c17a4055813a 0x1d743a0413d8542) (w 0x1f2c02a810313c2 0x8414b893f027a 0x14841fe8eca80ab 0x8441a80550e9e)) (q (w 0x8463f4055852e 0x170c2bf863a827b 0x215c33d82070b8e 0x261451d83fd07fe) (w 0x217c29484611086 0xf841f8837b071e 0x20d441386d7027a 0x133c265847f01da))) (q (q (w 0x217a09ec0550042 0x20d441388450076 0x133c09e83db00aa 0x209c41a82110042) (w 0x21b41cc402180aa 0x1fdc171827d02b2 0xee01080b1012e 0x19b4294834f036d)) (q (w 0x44403b88350c32 0x210c0ac815d0206 0x209c04b87f70f1e 0x3b41c7885f0162) (w 0x35436b803d00aa 0x1d0206ac02101a2 0x1fdc01d80d505fe 0x20d201dc7cb012e)))) (q (q (q (w 0x209c01d84d306f6 0x2ef4010403b80aa 0xe6201dc03b0352 0x6a403c834f03fe) (w 0xec10d80db0296 0x8604b87f70042 0x1e7a01dc1311941 0x3c02740558aae)) (q (w 0x13e2ab891a801f 0x1ef204bc5eb0f51 0xcc412040d58aae 0x31a209ec15b0736) (w 0x190c243858f0332 0x7fe6358838831f 0x29cc26b84d50945 0x7fc108c5610ac6))) (q (q (w 0x1fec42584f10106 0x155c0aa88390092 0x2e1442a41ff8656 0x31f40ff42b58176) (w 0x5cc0868c2e83ff 0xc6443e8a0311e6 0x7fc40d43118006 0x7fe18887e50aae)) (q (w 0x3c62ab80f11035 0x1d1462e82b51035 0x20e42ab80f103fe 0x7fe14b851a81e3) (w 0x111205ec0bd0bfd 0x85c35f42b5972a 0x100c64885a3042f 0xdee22e81a88623)))))))) (q (q (q (q (q (q (w 0x206c2298ea514a1 0xe8e539885c8743 0x30e06184af0cf2 0xe6c0e5835114c9) (w 0x211a0e5c5f9073a 0xebe2d683d315a2 0x2021dac4071581 0xe6c1ce856706a6)) (q (w 0x1e3c4218857154a 0xd4c0208abc87e3 0xa1c19b89ed1116 0x200a1ffc2f905fa) (w 0x27b444581ed10f6 0x1e3c421885107e2 0x249c3f0440590ae 0x19438f447f9196))) (q (q (w 0x1e3c0ad81590db6 0x210c3c786751196 0x121e336867480cb 0x40619381470201) (w 0x1392025cca50095 0x454206452188a2 0xd9409a839a8aff 0x16162248560826b)) (q (w 0x1f2a102c2051289 0xfb45b745c39dd6 0xe6c1ce8ae50572 0x88411483488b9f) (w 0x186620680fa8443 0x56403b81110819 0x1f0c07d810702ba 0x1862319c53f0eda)))) (q (q (q (w 0x44430cc7170e0a 0x3a9c44a815900ee 0x19ee29f86330172 0x38c33d83831d3d) (w 0x1a962ab8e9e8cf7 0x1582381cbef05e5 0x1d3e2248443083e 0x4740238e850885)) (q (w 0x55c05b877d103e 0x1e7c57288268f3f 0x1a942ab81570e9e 0x19b20a1c5570286) (w 0x5740ac80770222 0x1862352c53f020e 0x5ec6cd85291b42 0x5bc0b88001000a))) (q (q (w 0x142c28f86f70d4a 0x136c29f8d1d01f6 0x1dc146400189ba 0x1629f815d1322) (w 0x45c4a5899904e5 0x19b4146839d0d3a 0x11b400280b701ca 0x1e144d386030c02)) (q (w 0x15dc0bf817d0302 0x42bc85750ae6 0x1a92000c53f05aa 0x210c07d851f0f1e) (w 0x2b942b18525089a 0x34742a780010abe 0x187433d80490286 0x173a000c0e30aae))))) (q (q (q (q (w 0x162fc85f7043e 0x14a4072cda10e01 0x1dc1eb84468287 0xa360e88c9882f7) (w 0xf8402d85e50e51 0x1c94157869f051a 0x333c668852509a6 0x1d042288a3915ca)) (q (w 0x1ce468e81430e8a 0x277c3a941438e6a 0x22742748e93099a 0xc06b831910fa) (w 0x155c30e84ab0286 0x45c3e841438002 0x114c38044478fd6 0x136e4cc8700899b))) (q (q (w 0x741f2866d059d 0x44427b84410886 0x15842b184db09ef 0x1ce4393853f099a) (w 0x14fc27b44cd8e6a 0x13de2ab8e9c89b7 0x2fc2ea80470819 0x5743a78443018a)) (q (w 0x158c26d849109ee 0x8e417344f78ac2 0x11122a7c2870ed2 0x136c27b83e51d3a) (w 0x13de2b185610aae 0x18664cc85570e25 0x162c11c85f90e3d 0x110427982b70ad2)))) (q (q (q (w 0xb3c1c683e507da 0x1b7437c861913fa 0x2fc038840d0cda 0x5640ad8999018a) (w 0x155c30e866909ee 0x8e62b185610922 0x77c10185c70169 0x148c592874b0cc6)) (q (w 0x33633880cc816b 0x11b419b89190c09 0x2d43db80cd0116 0x1f3c0ac815b00ee) (w 0x1efc4fe853f09b6 0x50c26680030472 0x12ac2ab861d0002 0x2d62b085230ac6))) (q (q (w 0x180c17b861b116d 0x5ac0b8876d05c2 0x8e62ab861d02de 0x6041db89a71155) (w 0x15dc1dc817f02fa 0x124411c80b50aea 0x50c26685610ac6 0x332000c5570002)) (q (w 0x14fc445899100ee 0x654e8000816b 0x50e000855711dd 0x40248d510fd9) (w 0x14cc6518d1a82fb 0x19a40be81a91de6 0x155c00088e715fe 0x5f60a1815b0206)))))) (q (q (q (q (q (w 0x5fe68d81f50415 0x1fb44168781003d 0x5fa0c0c0010092 0x2bfc0c081a91de6) (w 0x50c2ab810311ce 0x5f60ad817d0002 0x20cc20188e30b51 0x8940d481df0406)) (q (w 0x207430e817d00f2 0x5f60a185570002 0x71c41988e30621 0x57406280bf0ae2) (w 0x14fc19581a91a46 0x1cda0bfc81d0f82 0x5fc11a8bb10006 0x155c30e817d0f82))) (q (q (w 0x1f020bec1430002 0x247c39b8bb10302 0x96c00081a90006 0x1ecc419417f82fa) (w 0x19541a78af1145a 0x6cc12387830736 0x280c2b88831035a 0xbdc181830119d2)) (q (w 0x50c195882d0c3a 0x5fc11a817d04b6 0x207429f80490fda 0x96c1ce85570002) (w 0x402487ed02fa 0x71e72087148303 0x1cdc06b823d0442 0x5f40a180010302)))) (q (q (q (w 0x470f417f82fe 0x75c163864a8303 0x22741a48347116e 0xe6c1ce834f05ee) (w 0x40c47386850fda 0x5f412d81430302 0x1f0475e85570002 0x20da000c00102fe)) (q (w 0x941e2414381a2 0x9600080ff099e 0x95c12c81d30c95 0x27e04f848881ff) (w 0x6a20bec00114e1 0x344159417f84a2 0x190c689860a8303 0x35e06b817d0632))) (q (q (w 0x1d020bec2ab0695 0x134c5a781d395ca 0x82e17b8643113a 0x125422684930d19) (w 0x27f44e08a6f08aa 0x8866c983570a52 0x1ba200fc267003d 0x19142ff80bd0256)) (q (w 0x270c3ef42398eba 0x122c52d8ea30ec2 0x19341f48425055e 0x38c41f89c113fa) (w 0x15bc11c88250fce 0x12ac024868310b6 0x22dc30d84e91262 0x2ab427e4239864a))))) (q (q (q (q (w 0x215a123c00102b2 0xd3c1d3825b174e 0x186c42d85390ca2 0x75c32542578b1e) (w 0x2c341b88c230d2e 0x12462b876104ae 0x13a44988325116e 0x3c3b041d78472)) (q (w 0x2c4068899b0dd2 0x181423084cb005e 0x8e40eb87df050e 0x13a419288b70c36) (w 0x3e00080490f92 0x205406489911049 0xbe02487c9001e 0xbc3ef802d004d))) (q (q (w 0x26a440a4027801e 0xbe02487c9001e 0x198c11984350bcd 0x1d840b0838502a2) (w 0x1f7c01781030212 0x151c4cd876081a3 0x3c40a80c901a2 0x1243e487df004e)) (q (w 0xd6c2eb83ba804f 0x34618383d90d56 0x34606882b9084d 0x54623284d50969) (w 0x3c40a80c90799 0xb9a0ebc0490f92 0x38c0eb80d10382 0x9c42d81510726)))) (q (q (q (w 0x205406487df050e 0x20fc02487c9001e 0x1f7c14382e30f16 0x205402487c90192) (w 0x131438e40d1801e 0x20fc3c584d70a3e 0x1f2400788150192 0x7456940e38092)) (q (w 0x38a0ebc56307c6 0x1f2406487df02a2 0x14d400788150092 0x38e013885b01a2) (w 0x44c5d681d7096d 0x205406480e31352 0x1f7c41f878b001e 0x34429a80490f92))) (q (w 0x158a013c02710b6 0x1b6442e84b707c6 0x9c52440d18a6a 0x1243e4800f102a) (w 0x38e22b8856804f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1827031),(1,14966702233),(2,279805280065924789179221671970),(3,1805962143481282566),(6,98967590600839),(7,8634044606529095417953),(8,98967590600843),(9,98967590600851),(10,102816619585687),(15,4169414556358378012686),(16,118210050277488),(17,9335070435771178877042),(18,70427898954367077646016662),(19,70729281728421909656060001),(20,3689785713937504026653),(21,67103463626397585247453299),(22,139102583791803),(23,8633945505343906521114),(24,1135035763588333610),(26,122610244862108),(27,14362787926),(28,118759403757682),(29,119859249913883),(36,1581239),(37,8781708636060934045864),(38,134702188298408),(39,986406529451647123),(40,292766415130648598),(41,83569326612506),(42,986407080079573106),(43,986406528108871734),(44,824258249356419210),(45,14228750536),(46,119311441690777),(47,128655813894240),(48,124258908258418),(50,65893319862226108299968552),(52,76473192036149335736828076),(54,100058712563727),(57,463903200903553035),(62,139103053766856),(63,9335110971468977643707),(64,168799163917109807527348018300861918052386),(65,122599909056541),(66,8228090130070604922903),(72,4206321569051258929174),(73,102158511920029105136517204),(75,1058445979802788013),(77,119861130453143),(78,14698045552),(79,981901281160552563),(80,120409073803376),(81,999901933895573618),(82,55616380493384021369659451),(83,4766915968734585979564082393727114),(84,1139540462795325640),(85,14564384972),(86,76166569679625006266794010),(90,27506235501955558878150674),(94,8338914727844826472562),(97,2028481148843597624510455908417559),(102,212942008510136900825406062598),(104,123315045737123898500767766),(106,8634062633022300176498),(107,65289927196911816815034483),(112,9335106464020656914632),(113,1053900593431191629),(114,83569394024472),(115,180241),(116,1139531116812361842),(117,121510733349021),(118,121510666362994),(119,1135026965079400502),(120,138553432170620),(121,6715317473098133594159),(122,1135035763588563019),(123,100062403944471),(124,986394433817034909),(125,1837523630058856473),(127,8781483443984602022030),(128,7527032778381721763976),(130,1841990941238583302),(131,1841990940970115082),(133,508960090045472782),(134,9298163418683137220747),(140,14942272559708702466054),(141,2332724718724998253256490438705158),(142,2028481147634191950828891317288966),(143,842273747042017394),(144,7084387479604784136210),(145,70730204191747825176412186),(146,61357228578518425515024411),(150,139102986281074),(151,102261091606586),(153,549711573031108649639574593634),(154,37782621648656803884671002),(155,1058448728716075162),(156,12482723862),(157,1053944573896384570),(158,292766414593712142),(160,8781492448434741321784),(161,968358042658750560),(163,14564294809),(164,98968060395688),(165,6936818045460558168178),(166,138551351525464),(167,544750443698991235197847158899),(169,5436432410),(170,14362820694),(175,8191340776356541169818),(177,2028389531003566467373077434023942),(178,102265051283483),(179,8670956121169920614514),(180,972846245163311163),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(189,6912819207),(190,465521978768795551508016021619),(191,792727004046802990),(192,118207768846450),(193,14905419600110310195234),(194,138548934877272),(195,95117554827398),(196,99515601338502),(199,534846318811122417691792334951),(201,8670960626972531286130),(202,139101174456501),(203,4612203994514123972699),(206,128104312660038),(210,262473514905490751869279600710),(212,1425454),(213,10847144907794660253702),(216,100061464420434),(218,1837537374155579480),(219,117270416639048001968898082),(220,100066833784966),(221,7121253958802984001682),(225,9334921798841533825192),(227,1269856),(229,279805279438699461875943735330),(230,53332220239894),(232,118759806656681),(233,83569393991704),(234,35737282355225),(236,16376332457),(238,842273747646120104),(243,391845606865551379),(247,10994520702001000833034),(248,999917878961111057),(249,10994736881380184383498),(251,2150183024130998385228195511517224),(253,9334894775043940892811),(255,8191345281056015335538),(258,8781713157805120544907),(260,11677728855),(261,8560257624181037277208),(262,97863179329587),(263,119859250954267),(264,307039356467338396004591910940),(267,32945368614000418885812230),(268,1053962167089070139),(269,102816619552880),(272,4612122917623384465434),(273,139102717812850),(274,122607359049743),(275,100058712588302),(277,12214525978),(279,481918149437284378),(283,6443163673),(286,6899906538517992513686),(291,972895723186774042),(292,9298122869241979609168),(293,517972787932512298),(297,2292159900726768337505959981211658),(298,309519468376650186454691446818),(306,450395700019347473),(308,508963386433069073),(310,121510397894811),(314,819750797209698326),(316,981886985562406939),(317,128108071297046),(319,309519165923802806174831992866),(326,139102717927593),(327,1139529465061539954),(328,264949393471234821048244518918),(329,508966136890007599),(330,828762948898177171),(331,120410953375858),(332,119859250954262),(333,102816485367922),(334,15052993577441884241949),(335,1823976541990764550),(336,102816619585650),(337,100617327632498),(338,102816350888050),(339,837769598330101906),(340,1053905542240329827),(341,819754100241612915),(342,837768498751094899),(343,30226429398166602210934808),(345,118207567519858),(346,8191322725116271001614),(347,13724936100422196297810),(349,1842004685469474822),(352,139102315233394),(354,16617317566374991582866159095785865222),(356,1139531666500714610),(357,517967838720516115),(358,121508719665298),(360,53332220239897),(361,134704335314994),(367,7869822533871926741820353624195106),(372,58830449418317),(373,1053944575104409658),(381,1139539913509093490),(388,1053942376081154102),(389,3948067134974747607087),(391,9298217465177468952718),(392,264948790447220592726694248454),(393,14905446625006609326090),(404,71031291813405979613388946),(410,1139528916916437161),(428,1058466321170055222),(430,837755300987322429),(435,786454),(441,835610),(445,1135036313881763886),(446,139102717362269),(447,139095872086105),(448,8191349782456284315798),(449,981884784526180375),(451,309517352276634317415055220770),(453,7084401006901038776476),(454,117269752556264099083411545),(455,139102986633330),(459,508942496047759407),(463,563003285842878523),(464,9298122851646505230353),(465,123314123386407214849384518),(468,102816619602055),(469,100059920597039),(470,2150183024433192946639856491315210),(471,2332732146364311439159080280834063),(472,9039728849418764624022),(473,1135025867581882483),(474,58830449238027),(478,62129319895057),(480,9335047914476117885042),(483,1139531116678127770),(484,1139540462795292786),(490,9335070434674150654066),(499,1193230081073897613502191509241534831472558090),(501,279807093639018061920951697442),(503,986406526230118514),(504,579390699135406468252209438768),(506,517963990765748283),(507,67103463356132675512147982),(509,1135035756676120650),(511,19109802622441666067871925993745006618),(514,38882251631139283485198997038005698566),(516,12175328519691929477130),(518,1841990940500246534),(519,119861129666661),(521,98967590625448),(522,1135012671696666671),(523,542275771291717369927320862770),(524,6863013050369096867955),(525,2028481147029101878752365689094162),(526,1098934940504350727),(532,62128917159984),(533,247614305093047990154204168202),(534,121510666264714),(535,1071985919098724522),(536,8338910223695779127410),(537,9335110950026084720754),(539,4612194978517769265211),(540,8781438400284364046358),(542,2028481147029101955313559354392594),(547,981890284365807643),(549,842266599142613106),(551,1842020078632157194),(557,552179292675925061057332854873),(558,1135036313881764015),(559,1017933926738837618),(561,2028466291749516060052333485178886),(564,6107619347),(565,14430150770),(567,12470404365078758055954),(568,12470512451469814947858),(569,71032730817071915745009831),(571,76472897009856740022730866),(572,120410819158130),(573,134154512908402),(575,8043618148897490698295),(576,120410684416114),(577,67103426741922138466877555),(578,9335043395481851289746),(579,247603725516224686323537100806),(580,981901281160478835),(586,68725651284021),(587,842273747176349831),(588,67103463356123878815096854),(589,70727916309041697023213627),(590,828762948831117480),(591,12482723866),(592,1135008273248084083),(593,307039356319764441765379637276),(594,83569729544279),(595,247617327739687939308513353743),(598,436899747497435195),(601,623992510151619887963641053340),(605,1098997068683354246),(606,12214534198),(608,15704219683),(609,20771499908641220369817433575218618402),(611,2028401910403553474787407386845190),(612,12214255631),(616,517967839459205205),(621,247617327739705983947015208987),(624,6107512851),(625,8191340768109532520602),(626,999919527893008398),(627,986407080079966322),(629,76471457997162163891142791),(631,8781623052823868678286),(634,53332421566489),(636,3959660558),(641,117657945555033),(643,8228090126223186968715),(644,1004408832326492333),(645,1824012830304206920),(646,1103511113872875695),(650,562985691509047338),(651,8634076146574324023435),(655,1747451636638908488),(656,8191340772501740068878),(663,19109802622433807865576990167013924910),(669,123313975794438577060413468),(671,745483),(672,8781460923237484789902),(674,869290946961055897),(676,102158438020456770957393938),(677,8781474434036232544391),(678,100617260572822),(679,4827498242103677031200601080512527),(680,842271545871089778),(681,62128917250065),(686,9335110969819709972653),(692,194620672491619),(693,194621209395299),(694,134705409581170),(695,1917155),(696,1859699),(701,124808731189362),(702,963853889651286097),(703,15089846498554013696006),(704,16980549746),(706,6510313549),(714,31738066224962816010682402),(715,105559626489920),(717,15638003880),(719,16443416690),(720,1675407238955171901),(725,58829979664443),(726,517970588104056854),(727,1139522868260053106),(728,1017928977057505394),(729,508966138030858287),(730,1135026965348057115),(731,1139539913106628722),(732,1135012669683531824),(733,134152700764310),(734,67103426741923787801411699),(735,579423041886100378984556101747),(736,102816619528327),(737,837769593967476787),(738,67103500542410331765948531),(743,279806186944833502080991068194),(745,563013732679901276),(746,1837523629186318408),(748,1769969634775760968),(749,37480722275694266527842348),(750,13429788193594314154028),(753,8670893063630325391475),(754,139101979648157),(756,118759538204786),(758,76472675608380615521681522),(765,950359589014364275),(766,1139513521673158810),(767,8338914727845095194738),(772,1017933926738862194),(773,6863013045421294633075),(774,1139534963089530994),(775,124257364779122),(776,6899902034917157068915),(777,824194469963718682),(778,134705007009907),(779,121510196109427),(783,56826413437437135541125235),(784,1675403390463148084),(785,83568857112592),(786,139103388975218),(787,986407080079450226),(788,846779546565165170),(789,139104060145778),(792,76171366540235082543718515),(793,819708464602726425),(794,8080516178031825715357),(796,5838921775),(800,127557845844085),(804,1139540462862344349),(809,981886985562406926),(811,1062978718233084019),(813,139102986403954),(815,463901001544753174),(819,62128917282833),(822,1751918947952836614),(823,71939720181062681064751242),(825,222846737750257574251306500102),(826,14315123789751604543522),(827,2312442300355490579888528234397719),(828,15089796978749791723538),(830,15089887040847405711394),(831,999917328065044630),(832,481935191867539503),(833,139102717935730),(835,2271877479334687806636249575604240),(836,14647165183078376472610),(837,14794739135668052885538),(838,4317051569790144544820),(839,124257096343666),(840,1135008273180975219),(842,3186987),(843,6936818044912748806259),(845,9297996783847657078899),(847,16980312277),(848,549710364068530686742135750771),(849,139100570312818),(851,6863017558368448749683),(855,463924643527843887),(857,80273610948710),(858,284758249370291901884684402722),(859,247617025508246573941046968348),(860,6899906537966760149106),(861,3219787),(862,8670969634721743126733),(863,17531121683048928624328710),(864,8633913981795178340410),(865,1017933924591100018),(866,8191336271652905345139),(867,67103426737384449616429171),(869,3187027),(873,16616587303057544092882480982233595910),(875,80273610948720),(876,15053106169082507141192),(877,1751930493898776586),(880,2373296965571504171608923126775818),(882,152463616219509778683285688397551724970018),(883,8634058079940488413244),(886,522480784801194034),(888,9334921798841869369497),(890,534855082268629758326092873778),(893,409875400350056518),(894,481941791085092944),(895,102266997989527),(897,100617462005910),(899,100609676410927),(900,4612203994514123972650),(904,842273745968218226),(908,842273747041992818),(912,6936818046562150465651),(916,810742502202212376),(917,139103389237362),(925,7896044216647773003834),(929,118760209293426),(932,8191322759208849825927),(935,6510190606),(938,6899902032168378056819),(939,7895909108658951888924),(942,986406526162886770),(946,8275485592711739674378847813992458),(948,3689641581156973805602),(949,1071936984925126671),(951,819735405792378934),(953,837749804301860922),(955,864771402066083904),(957,963869287847886934),(959,842273745229897842),(961,80273610948704),(964,35738087784477),(966,999917327058583699),(968,9334894774494520754291),(969,124259109847154),(970,1823983689890152463),(972,1058448728514576526),(973,247605841542286926641138581510),(974,8670956105778502656114),(976,1103484175300837491),(977,1139539361538678898),(978,1751932692922064902),(979,864793393506418749),(981,1058470169796796589),(982,127557845295161),(983,1842020078632280078),(984,134702725243034),(985,517972787932651562),(986,8670974120177146650793),(989,7932937721842857205875),(994,8670974120176542671014),(998,517973337956999210),(1001,116005658124347),(1005,837768498281513018),(1009,70729023455969587753336879),(1016,917530),(1020,70729244816898472268005423),(1022,139103925928117),(1023,14757953768549930926130),(1024,623993719557086357211632214186),(1025,16616668450029234759063359578326515718),(1026,101709188128797),(1027,12482969658),(1028,4243233054552609906714),(1032,14564114486),(1036,9297996782740225589302),(1040,15052993577442286829597),(1044,712739),(1047,864793386929291311),(1054,869293696008708198),(1056,128649974374422),(1059,27202970916779489044348943),(1060,869298643206905995),(1062,15052993577442018426905),(1065,20771215915284224475404729802054287366),(1068,2170465433734650055646644197867538),(1070,15052993577442018517068),(1072,2535548817784198423395765091368994),(1074,13429788191944845393964),(1075,68723839295544),(1077,62125561430033),(1079,102261024579611),(1080,119859250511899),(1083,1058448728514674830),(1084,463901001410535466),(1085,2398342472200115019817),(1086,828762948495417479),(1087,62126769504303),(1090,8043645209530870743096),(1092,999917328266371207),(1093,6107389966),(1094,481917598943272974),(1097,11878801464),(1102,127557778735257),(1104,851266649557827642),(1105,1053958323832209555),(1106,963850593868234838),(1107,851266649558089786),(1109,33853022344527157685223464),(1111,103916198338727),(1118,517972787127312410),(1125,119859250593819),(1128,824241204979908742),(1130,9335110967619747274927),(1133,837755299443515453),(1135,70730204047590304023756826),(1137,128650578780256),(1139,119857237196827),(1142,102265051201563),(1143,14631256160),(1145,842274297670213779),(1146,138553096110173),(1148,981902378725490711),(1151,981884780365078567),(1152,102816753819802),(1156,1139544861848338609),(1157,101712409403439),(1158,463901001343385614),(1159,463924642386993199),(1166,15638044840),(1167,6442835983),(1168,8191345281055680061587),(1171,517946946456313882),(1173,139102986403949),(1174,16376332488),(1176,127557845917849),(1180,563012083009683516),(1182,563012083009585200),(1184,76170370118768044301705276),(1189,6107389999),(1190,1053947873639292992),(1198,5838921745),(1205,869297544030929050),(1207,134154915750057),(1212,100059182391311),(1214,999919527894032538),(1219,247615514018863101733507317766),(1220,139104597278893),(1221,68723839270941),(1223,563012083009732682),(1224,6107389974),(1225,869298094524833945),(1227,134702725243050),(1229,3959660566),(1232,9335124487216131956941),(1234,508966138433773641),(1235,62129655578721),(1236,5838921754),(1245,3691102215),(1246,102815948431382),(1248,68725987041368),(1251,828762948696744074),(1253,56630755123282),(1255,48384350666807),(1256,999917878962176200),(1257,47832514355250),(1258,15053047623936685441062),(1259,15570763865),(1261,828762948696866863),(1262,7516905543),(1263,116010826260627),(1264,3691200537),(1266,108807456299914880440926278),(1267,10402586679),(1270,517946396431958042),(1272,1067475172176052429),(1276,999917329072144584),(1278,68725987041360),(1280,134154714284185),(1281,102816686727334),(1286,50583642390587),(1287,8670969634171383144587),(1290,508963389251969098),(1294,1139539913106481325),(1295,1139544861848600780),(1297,123617277192009961460531234),(1307,1139540462862344379),(1308,7584096348),(1309,58830046847058),(1310,999917878962077719),(1312,134697892724818),(1314,1819518574713471015),(1315,123616834470152191827386402),(1316,5838921742),(1318,579393721486876025016562384936),(1320,56630687957006),(1321,563012083009781840),(1327,1139514620849135674),(1334,7969835714140062326938),(1337,6241755206),(1339,102158438020457321854566470),(1345,12175328519692197920838),(1346,999917878961684551),(1347,58830449516621),(1351,8670969634721742938251),(1352,8670960626972128403595),(1354,1139516821147566234),(1358,81),(1360,50033618018359),(1362,68723839295536),(1363,6845898840),(1364,1058452027854921882),(1367,481918149437308975),(1369,117657945636953),(1372,68725986951197),(1373,1621353597059530801),(1374,262473513392659557448776220682),(1380,16376070233),(1382,139102919499964),(1383,139102986395829),(1384,63227757641747),(1385,2028471242300489109506482273075206),(1387,9298163401634934923350),(1389,102816619503751),(1390,9335124487215729164461),(1391,106114684551321),(1394,7584096344),(1395,14563549281),(1397,127557845721241),(1400,247606446115881703097323814922),(1402,68727060832347),(1404,1049460773465284818),(1405,134154915602585),(1408,68727060832285),(1409,1139539913106366621),(1410,8633913931764177690667),(1412,517963990832963654),(1420,12148154542),(1421,118209782333593),(1423,1058470171944280203),(1424,508942495175229478),(1427,6936818045462168944774),(1429,563012083009724464),(1430,35738087759897),(1431,102816485294234),(1432,819754099772031030),(1433,986394433816969373),(1436,981904030141407378),(1440,1134992875521319005),(1446,6107144206),(1452,9298023808193931911324),(1457,563013732276854829),(1459,999917328870326406),(1460,120410953146515),(1465,130307833036971),(1467,138554371711148),(1468,14831984737),(1472,517946396499173414),(1473,508942495712141337),(1474,56630755123222),(1475,1049460773398061206),(1480,563009333223759931),(1484,100062000963623),(1485,562982392705753130),(1489,385050),(1490,1425430),(1493,1425434),(1495,385046),(1496,3691372569),(1499,100065759461390),(1501,62126769537071),(1502,1237039),(1504,62128917135374),(1505,56630687907854),(1506,61578490232846),(1514,824256600088977543),(1515,102816283992218),(1520,995415378779332754),(1522,1139544861848338604),(1523,1139539913509036205),(1524,8781492448434943377550),(1529,58829979648070),(1530,58829979648014),(1532,8634076146023963771018),(1533,968374537145409671),(1541,1058470170803527855),(1546,12684107824),(1548,8670969634721742692491),(1550,1139535512979595432),(1552,1139531114798727325),(1553,1139516821147680944),(1554,139104060137653),(1557,127557845835945),(1558,58830046847002),(1559,986391134678147211),(1561,486447590205251631),(1562,517972787932479526),(1564,138554169466976),(1565,134704335896755),(1567,118759538204838),(1568,1053925882802675799),(1572,15772401839),(1577,999917328870744248),(1578,9298158927726081425501),(1579,106115422724249),(1581,100062068351030),(1582,9298122867041077305433),(1588,517972787999858726),(1593,57181517570086),(1594,127555631227030),(1596,999917324843663443),(1598,138546787311687),(1600,134152768118934),(1602,1071985915743019023),(1606,119861129461774),(1613,118209782366361),(1615,539779337260333621221463228444),(1617,8781496958631842013357),(1618,124806650757288),(1620,117654254452822),(1621,869297544769167533),(1622,16040935471),(1624,8191327264454119915534),(1625,106115489980585),(1630,8191345281055143190685),(1638,100616656707630),(1639,16980041909),(1647,5369282607),(1651,999919527893614667),(1655,463924093771718670),(1656,71939166783244619765596315),(1657,517946396499173398),(1666,846779546028318867),(1672,119853948862539),(1675,117659959230487),(1676,8633913996085943459883),(1677,98967590600800),(1678,6510305357),(1679,963872585039691799),(1680,684577383084515351),(1681,786447),(1683,98967590600806),(1685,463901001410535438),(1688,130305751867434),(1690,4966629423),(1691,4243233079294842822703),(1694,2029367053930761338907),(1695,35738154885145),(1698,1135026963334791215),(1702,134702725259445),(1706,1004423119869763607),(1714,824242854582894678),(1715,1049460773397790870),(1721,2271884921483841162234270367137826),(1725,270248417060904986),(1729,6863017558368784269427),(1737,53332421484570),(1740,563012083009732650),(1741,13724936100422196035634),(1744,6510313489),(1746,1139544861848379573),(1748,20605366674244735598591584104089976866),(1750,842273747645841542),(1752,106115020071065),(1755,792729753094307879),(1759,563012080190840879),(1765,1237006),(1769,950361788171845811),(1788,8781492447334156582958),(1791,118760746188969),(1799,6510313488),(1808,16375947353),(1809,828762946549137542),(1812,794712),(1820,1269774),(1822,1135026965750489152),(1830,4362567727),(1832,1269807),(1838,468430991934283823),(1841,869290946692645017),(1842,1139540462795194525),(1845,4243192539750297198647),(1847,9298212975316300472413),(1850,9298230999063343480966),(1852,9335052420824926757018),(1855,7718191139),(1856,9298023790046486437952),(1857,12415672380),(1858,119853277724753),(1868,76170960693783435881709594),(1874,16912449551),(1875,3691192337),(1880,481917599077490714),(1881,16912449562),(1882,15772401710),(1885,563012083009732699),(1891,842269349062525062),(1892,100063074705447),(1900,6899911046515867697290),(1903,1004420377198420115),(1904,517963990765748250),(1905,139102986633397),(1910,59927343505434),(1911,517946396431925270),(1917,1204367),(1919,869297543762387097),(1920,869297543829495962),(1922,563013732679901244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570094 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41452480670e39 0x1f243c58c570ec2 0x3c01388150092 0x38c2b04151805e) (w 0x20fc0a8855f10ba 0x53a071c00f102a 0x14e43b0816106de 0xbc08180e30a46)) (q (w 0x124013802d10b6 0x9dc1d24027801e 0x39c38e402f8642 0x1f2400788150192) (w 0x134c1c7400f8092 0x1f24753871c81c7 0x3e007873f0092 0x30d20a7c0770575))) (q (q (w 0x16a20a8c01b003a 0x8fa0ebc045008e 0x15f2119c1c50382 0x1cda11cc7370002) (w 0x8e429182578ac2 0x17dc55d85f284b3 0x198c2e386010ace 0x2c0c1c486e31882)) (q (w 0x14ac29387250a16 0x1ce439a846704ae 0x1ccc39b84d709aa 0x186c00085810472) (w 0x3214221425784b2 0x19a456e855d07fa 0x96c5b98224859f 0x1794214874f0cc6)))) (q (q (q (w 0x1ce439284a30712 0x3042578678844b 0x1ebc25381588607 0xb3c11288210606) (w 0x96412b84f10ac2 0x135439387390472 0x1ccc39b8c5d09ae 0x8960008ab30002)) (q (w 0x1c0211cc0010ab1 0x1ac311425781ce 0x73c07f406b82ba 0x9ec0d4806313ae) (w 0x3fe3348baf02ba 0x23543da8dff00b5 0xa3468b806a839f 0x134c31782250e52))) (q (q (w 0x1cdc0008c5d0e66 0x3b8c4c4872880d7 0x15f42b0422583b2 0x1ac112852304b3) (w 0x134c000873718ba 0x4360868dac80d7 0x113a112c90114d9 0x184c36c8113029e)) (q (w 0x124398835702d2 0x439987270e72 0xb9c087843c851b 0x345c14389a919e6) (w 0x1c9c39c828d0e5a 0x18fa146c0010e66 0x280a167c30d1a9a 0x1cda190c3170942))))) (q (q (q (q (w 0x7d40d440e581ca 0xc0c4de86348697 0x14e436c855b0e4a 0xb3c190872901ca) (w 0x1cec32387270e72 0x135c0358239051a 0x439b84d30e66 0x41422485d481cb)) (q (w 0x1ca2190c7570492 0x2fa4190822501fe 0x40c03180770352 0x345c4d48a49175e) (w 0xa3439d80e50e5a 0x1c9c39c84d30cd2 0x1ccc39b84d709aa 0x39603586470002))) (q (q (w 0x10ac18186cb0a91 0x14d436c855b0a3e 0x184c089810f02d2 0x134c024873106ae) (w 0x135c26a87270e72 0x13c403587330e6e 0x1cbc00080e50472 0x1b642c285d481ff)) (q (w 0x5640ae80770576 0x1ce439780ff1a2e 0x1cdc26b84d50e4e 0x3fe000806b0e66) (w 0x40c09381350ead 0x896150800117ae 0x1cc411281d10e51 0x1ce426980490bd2)))) (q (q (q (w 0x8e403587370e4e 0x95a035c0ff01ca 0x1ae000806b1a2e 0x40aa82cf006d) (w 0x3fe09581fa81cb 0x8b41498ca30351 0x158429186630b8e 0x31741bc8ab30afa)) (q (w 0x1dec02487e90cd2 0xdc0aa81d101ca 0x134c000806b09b2 0x4a40958186844b) (w 0x214a086c10d17ae 0x2ebc03c8ba30166 0x156c31a81f50352 0x43400b825915ae))) (q (q (w 0x1dec11c82250c8e 0x1de440780e503a2 0x136426e803702aa 0x5e035800109a6) (w 0x4406823700d5 0x18c6fc4017802e 0x5640ae8baf0206 0x1ec431f406b8cd2)) (q (w 0x24441140e59202 0x9f4106410d8efa 0x7460d186af05ce 0x1d62106c3530735) (w 0x5c65442258a8e 0xb4211bc001101a 0x20c212bc237002e 0x2ec12b8017170a)))))) (q (q (q (q (q (w 0x7341b34237846e 0x96623c879284af 0xa3650181ad0939 0x31d2149c8611a7d) (w 0x1b2c28f42cf833a 0x29cc298844d14ee 0x20ca168c55f0ac6 0x11c5e1400f801e)) (q (w 0x272c08d807102b6 0x158c0638a73089a 0xc861e98b850abe 0x74a1adc9c10e89) (w 0x8dc39b8237002e 0x141c4798e22802f 0x57421c806305ee 0x1a4a0e9c0170cd2))) (q (q (w 0x15020d5c1ab053e 0x39633480e517d2 0x14ba11bc86f1039 0xe966798367872a) (w 0x40aa8d650479 0xc543ed43b7802e 0xda1dcc0171b06 0xee21dbc001076e)) (q (w 0x21da1dcc7db035a 0x11cc11e854b00f6 0x19a402c83b90406 0x1c321dccb1f002e) (w 0x1d521ddc7b712ba 0x302c28987991df6 0xee42b883bb0406 0xee62b88b1f076e)))) (q (q (q (w 0x1b5a1ddc0c91ddd 0x257438d43c5813a 0x132467743cd8f8e 0x1c5c20d43d98e16) (w 0x3241dd80e7033e 0x43c41483cd07b2 0x153c524419f8456 0x1fcc41d87c701ee)) (q (w 0x5221e6c8290cd2 0x271c353869b17ce 0x15c400b831900b2 0x5540cf83b880b3) (w 0x42ac8b1f00b2 0xee600b80030ae2 0x28e4228841f0d69 0xe943b443e3942a))) (q (q (w 0x20b43eb87c10192 0x20021f4c7ed0f02 0xfa41dc81f917ce 0x8d4334815500b2) (w 0x5c0018b1f0b3a 0x1662b880010ab2 0x4dc34f81cf0291 0x144c2828acf028e)) (q (w 0x1eac605845d085e 0x19a42ac80590406 0x15c400b80030002 0x5c18a86a680b3) (w 0x190c0ce8c3e839f 0x1c0a0fcc0170632 0x134c12b80b1059e 0x5d44cb41f983f2))))) (q (q (q (q (w 0x5457d828d185e 0x95c2ac84d30632 0x8f405880cf01a6 0xa3600080170006) (w 0x401b83cd0fb9 0x6e403d866e859f 0x153c0ae41b98cd2 0x39ac40e8d55062b)) (q (w 0x40c03180e48773 0xc82072c15902ba 0x3243e180c90eda 0x2c417681d2879b) (w 0xedc11e8009185e 0x74e0008155002e 0x2b5c17b80ff1db1 0x1ac31a81410162))) (q (q (w 0x28e40e9818b03ea 0x19a40aa87e9102e 0x1b6407841418002 0x72c1588ccf148e) (w 0x1f746938a3908a2 0x1fcc41d878710a2 0x15041e981f88397 0xc334815d00c6)) (q (w 0x7e424e41d3802e 0x72c0e984af0632 0x42ac814109ae 0x72e00b8003039e) (w 0x95c05883b10b75 0x42ac81410396 0x72e00b8003039e 0x163c1c4892b134d)))) (q (q (q (w 0x190c291875f0d36 0x1f7451c80830632 0x64400b87f310a2 0xc0c1d18a388107) (w 0x163c0cc8c72839f 0x20c18c86431b06 0x20e0c8801709a6 0x9f41568ae5082d)) (q (w 0xc64640854d0c36 0x50404182570162 0x5c00180010ab2 0xa72041c1cb0322) (w 0x1d7c228806b0606 0x1ae41d8787154e 0x280c32184af0339 0xc269831901ca))) (q (q (w 0x18d40358e29002e 0x86c146818b03ea 0xc2ac81410106 0x360a035c001002e) (w 0xc64177863d058e 0x30d42c381990b1e 0x4406801707a6 0x66418c8a028107)) (q (w 0x238c04183d3186a 0x1ac40688331062 0x1ae02c8001002e 0xc52041c3cd04ad) (w 0x210c3f087cb0192 0xdc33487f70f1e 0x15d428f41418002 0x159c03b85870cda))))))) (q (q (q (q (q (q (w 0x29cc568840714a2 0xf4c50a845107c6 0x5040cec8291472 0x13c404184d509ae) (w 0x1ac01b82cf0472 0xee43eb41418002 0x1e0441687c111c6 0x16433481410fda)) (q (w 0x506000806b006e 0x214072827b15d5 0x19b436f4085802e 0x29244f281a700e2) (w 0x210c3e58567186a 0xf4c0ce8ad110ae 0x134c26a84d7010a 0x13c40a080170006))) (q (q (w 0xdc02c88290472 0x2a9a02cc00100d6 0x164042c257079a 0x166000806b006e) (w 0x2924072806309dd 0x39600b86690192 0xc1e989cf09a6 0x5040008037002e)) (q (w 0x1ac02c87c11062 0x2a941b3886680b3 0x1f3c55087e480d7 0x3242d641419056) (w 0x74e6df806a8397 0x7e60b6816b0489 0x32ac1b681f50e41 0x1d8a0fac0590092)))) (q (q (q (w 0x96c54e893d1572 0x5c1b5831b074e 0x26a446f423d80b2 0x346c0cf87da84f7) (w 0x36c42a281611cc6 0x12401b8239006a 0x5c001800100b2 0x5c6d8823c833f)) (q (w 0x394598423d80b2 0xdc04284d303ea 0x17c013823d0092 0x5c001857108ba) (w 0x8e4000802d01e2 0x1d32013c059033e 0x2a7455c80e51dfe 0x17c04284d3004e))) (q (q (w 0xb411c80f108ba 0xdc00b8003033e 0x15c400080590092 0x1661ab8254804f) (w 0x524025850f00c1 0x12e0138669194a 0x25a0cfc0c906b1 0x8e400b80030aba)) (q (w 0x51c2ef83c8812f 0x9c00b868309da 0x1c6c382809083eb 0x8e4278802701ce) (w 0x2c7a073c00102aa 0xa8c0b985bb0ada 0x8e4013854d05e6 0x5c001831910fa))))) (q (q (q (q (w 0x8f405880e6847b 0xc9c18f804a81cf 0x8e400b809703ea 0x5c22d814c812f) (w 0x25c11c84f1004e 0x67c048409781ce 0x39c04b87811062 0x55411c84f1004e)) (q (w 0x1a0c07840978002 0x2a9c42884d300b2 0x20ec3f987dd109e 0xc6411c8027012e) (w 0x134c16840e7802e 0x1a8c2c780f10c86 0x6642c6858b0ae6 0xf4c04880b105e6))) (q (q (w 0x554278882901ce 0x9c00b83190002 0xef441a40e78472 0x55407388310e2a) (w 0x1f0c16840e78002 0x3c412b84b1139e 0x116c0d884610e56 0x5542788027002e)) (q (w 0x25c00080e70ade 0x355404840978472 0x3c63c088310f82 0x13c401380e7012e) (w 0x25e11c800102aa 0x5d42d885110e31 0x1c42073c02702f2 0x2f5407380cf1dbe)))) (q (q (q (w 0x9c00082a1185e 0x39e11c80170006 0x11ea0a6c30310b9 0xa6c2868b2f0a22) (w 0xc1018239004e 0xf643e34179802e 0x39c000803703eb 0x116c12b423d812e)) (q (w 0x9c00b823d0192 0x401b823909e2 0x1c5211ec09701ce 0x8f4078428d877a) (w 0xdc11c84f1004e 0x25e000809701ce 0x2124006804b0371 0x15140b089931cc6))) (q (q (w 0xc19280351b62 0x25c0248239002e 0x15ec5bb8a90801b 0x4dc03d8b1f040a) (w 0x9dc3e28cf1035e 0x5e4101804b061e 0xb411c80270cd2 0xc04b85090002)) (q (w 0x7d2013c00d002e 0x17c0c284d301ca 0x340168c57004e 0x12401b80170006) (w 0x1b72000c001012e 0x90a001c56b081a 0x1efa006c245160a 0x1db43db874d0052)))))) (q (q (q (q (q (w 0x10ec27f40178f86 0x5c3e040278ac2 0x1f243e984ca802f 0x17e201ac0011022) (w 0x17d2025c4510b9e 0x158203dc5750aee 0x6d204bc4490a6a 0xc0433e80e5909a)) (q (w 0xa7c34c40e7812e 0x158c26981f081e3 0x29c27141378002 0x2172053c0011832) (w 0x56403b82bb012e 0x200a0bcc15d039a 0x9ac137807100ee 0x12a0c2c76902ba))) (q (q (w 0x21740da404b841a 0x4de2298136835f 0x291a0dac91f003d 0x269a0dcc82106be) (w 0x1e220e6c5750aee 0x7c608483551af6 0x2e4432884250d19 0x19f20fac3570ac2)) (q (w 0x14d4068868d16c6 0x126426b84d503ea 0x14408182fd05f2 0x14600080c902b2) (w 0x1e3a068c3ef02a9 0x5620fac16b1642 0x10320a7c15d029e 0x80e0a780c5017e)))) (q (q (q (w 0x1f84102c079003d 0x552106c7d90ee2 0x1b043eb423983fe 0x126c419423d8faa) (w 0x16ac4424243904a 0x10644ef86c684ef 0x9dc17b8ba30352 0x83c26584610486)) (q (w 0x411e82990162 0x20746888ee0847b 0x49623081248487 0x56a13bcdb70351) (w 0x1eec3c1429980e2 0x55c5e1429b96d2 0x147423083fd0972 0x4243ac85471cf2))) (q (q (w 0xa8e00083d30206 0x6d641687810369 0x19d2156c3a10e45 0x74c3df42cf8f4a) (w 0x1692176c81f104e 0x1b62177c1e50ba2 0x17742d44301934a 0x1be46cd832d0b4a)) (q (w 0xd441a9867d0dde 0x79410e85a4861f 0x7240df8c68843b 0x159c1cc839d061e) (w 0x64021829e837f 0xcb40ac815b0b52 0x1be46cd828b065e 0xd441a9867d0306))))) (q (q (q (q (w 0xba42e585f28517 0x40c28e844685d3 0x151c73c81250002 0x40c22381090ea2) (w 0x28e2092c0010fa2 0x242187c45109b6 0x34218acbc302ae 0x200a068c0b10192)) (q (w 0x1da4038826f04d6 0x11c420686ce8637 0x18428b8176863f 0x429041778002) (w 0x134c291819286ab 0x91a1accae51472 0x91e29489c109a6 0x19cc2918365036d))) (q (q (w 0x224063851d0cda 0xc5404883fd008e 0x226000810309e2 0xc562bc85770c9d) (w 0xb8c0ae808f108d 0xb8e013888a811f 0x17542e584230be5 0xd96000866a86bf)) (q (w 0xd9e36a874f0a79 0x614101849102ae 0x1df440f85630ac2 0xec13c8113022e) (w 0xdb6137839c8077 0x1f541c4c9fd0fc9 0xfb45298a828743 0xe8e35d85d907ca)))) (q (q (q (w 0x26ea1b6c2fd06d9 0x31e40aa43b180ee 0x156c0b443b78832 0x36606c82b282d3) (w 0xace000820d1d69 0x6a41dcc0011891 0xf26159894b077b 0xf841ef869f0b79)) (q (w 0x16ac41f80fa879b 0x21c23080b5081a 0x1c426086c716ce 0x264444580b10032) (w 0x4ec16a80010956 0x252c0d443d98f76 0xf661e4813b07b2 0x10ac206885d1611))) (q (q (w 0x149402180190182 0xfd44c8888b1b26 0xacc1efc117095a 0x4ea159c4671cfe) (w 0x103c73f82b307be 0xace1ec815508ce 0x207c1ecc2050779 0xf3425143df8efa)) (q (w 0xf36000881f1056 0x3c14433858f0f59 0xf321f4c35714a6 0x8f63dd823d0262) (w 0xf360aa84d70339 0x159c54383e9047a 0x8140d483df104a 0x158c2b084d30922)))))))) (q (q (q (q (q (q (q (w 0x1df440f8e85104e 0x8f615987d51046 0xace2db80ab071d 0x11444c8814d15c9) (w 0xe7c42f884b0f2e 0xbca1efc4ad0a4e 0x1cac18b81ad097e 0xe24011c38f0046)) (q (w 0x1bf40d4815501da 0x1f7409787df041a 0x2d20d6c56f0d1e 0x264457284e1023a) (w 0x110c293807100ee 0x212c3cb8451141a 0x2d625580f510be 0x2d42948a390431))) (q (q (w 0x15bc34782d50046 0x45c5d580ed035a 0xf541c740b5835a 0x12b429183df0433) (w 0x15bc0d680b502aa 0x209a05ac23d0792 0x6b63be881f07b2 0x3b401180591055)) (q (w 0x209c10281a90faa 0x1a3c412877d103e 0x2082179c1ad0ade 0x30410884d70cf2) (w 0xf4c572856100b2 0x20941798155021a 0x207c7428827035a 0x2d43ea88230efa)))) (q (q (q (w 0x6d41de40b5847a 0x16aa0d6c0b5106a 0x2c40d48243076e 0x20743eb81591746) (w 0x8de0008833046e 0x1dc2d5808d063d 0x14b44c8888b0a7e 0x8c41c83571272)) (q (w 0x2232011c4ab0f02 0x8a11ec91f04ce 0x8e347881d01da 0x1bf437d807104a5) (w 0x8c0aa83d31786 0x8dc41a823d0352 0x6b42b788331a22 0x20c43c0882d103a))) (q (q (w 0x36da011c0b50fae 0x2b4170825b03be 0x6a414383ff0ed2 0x2e8c3e7884b0f2e) (w 0x222c08b8063048e 0x1a7c1f08482815b 0x2c405c84cb055e 0x12441d0815902aa)) (q (w 0x347451c89a909a6 0x1edc403812f061e 0x1f643b887d50fc2 0x21ec03240b58002) (w 0x1da44f6835106a6 0x1e3c42187cb08fe 0x21c1f0898680cb 0x122424184411cfe))))) (q (q (q (q (w 0x133c26583cb08c2 0x73457284d30d3e 0x9c292806508a2 0x2c42ce80ad022e) (w 0x44c8888b0032 0xc6c01d815a80cb 0x3a143df88270762 0xee176877d103e)) (q (w 0x13540608e7f0589 0x103c2338ee1010a 0x45c032801902aa 0x2d401d89911116) (w 0x1f92032c59d0046 0x27f42b084d306fa 0x1f543f0812f15ca 0x212c3cb831a815b))) (q (q (w 0x88400c87cf10be 0x6b608b89911116 0x12f2110c0ed0566 0x148c064814101c6) (w 0x5541cf84ad1322 0x32c2071c0ad0442 0x134c05888f90636 0x209c2b18185018a)) (q (w 0x1df440f8e850f7e 0x8c03280ad01c6 0x73418d40658002 0x13044938353080a) (w 0x640588117006a 0x9ec0aa888b1322 0x164437a4035822e 0x2c447c80c9055e)))) (q (q (q (w 0x159c2698491150e 0x158414381850172 0x1efc413803b0ac6 0x208c3be881f1d0a) (w 0x19401180b5006a 0x148c10c8140806b 0xee0aa839f095a 0x15bc07684770359)) (q (w 0x2b42b7803b015a 0x23e423b882a8077 0x15840c280590a46 0x3a143df8827104a) (w 0x2b401d877d103e 0x8c032856f006a 0x148c28c402391de 0x151c0b2815a806b))) (q (q (w 0x31c15d81ae8077 0x210c42f8179012e 0x11d44fc40658f1e 0x55c30940b58002) (w 0x20ec42a835702f2 0x217419040e39052 0x2b4c165840c8283 0x41c0ae815900ee)) (q (w 0x1f7c1758a87109a 0x1cbc01e8b1f09ba 0x2da43dd80d70ee6 0x15843b887d90ae2) (w 0xf34097856309a6 0x15842b181a90922 0x1f743f0812f041a 0xc5c353403d89e2)))))) (q (q (q (q (q (w 0x291c2ca835e835b 0x2c7c59684dd109e 0x1eec06b86b30e7a 0x1244137826b0352) (w 0x12c1028a3909a6 0x20ec3c38851154e 0x1d82025cb690ae2 0x186c2b389890a8e)) (q (w 0xe6419786050c0e 0x1a84008846105ee 0x13e405888d116ce 0x1eec5b4815d02b6) (w 0x6be00083b9035a 0x1c7210cc5231c1d 0x118430d86010ace 0xee400885171312))) (q (q (w 0x224c12842218002 0x388c0ba817305ee 0x6bc03182190442 0x12c09b8b69199e) (w 0x6b43dd8023007a 0x134c5428c3482e7 0x451c855f10ae 0x72415e88aa835f)) (q (w 0x14c41778601079e 0x30d46348aa510ce 0x72642b885f0ace 0x72422882b515c9) (w 0x2c7c2308199035e 0x2c44688b670c16 0x2da42b8874f02ba 0x184a0ccc0010f76)))) (q (q (q (w 0x217c1ab81b70f4a 0x6be51c878f1086 0x71413987a50d39 0x2a9443382ef0c26) (w 0x215c42f856706ae 0x291c36c41b78f1e 0x216c59684dd154a 0x21320e4c78b0e7e)) (q (w 0x1e5c3a2811d029e 0x7242b383e9150e 0x2b940e684d301ae 0x6bc09b81b708a2) (w 0x2c7c2f58e7481af 0x66403b807101ae 0x15c411a87bb02e6 0x8c01e804b16d2))) (q (q (w 0x1d0405b84c68097 0x99c130825d1086 0x2e8c5d781f9027a 0x12c0d48b1b00f2) (w 0x572025c023007a 0x24742df40d78216 0x38c1dc869f0c86 0x1294291831901ae)) (q (w 0x21445538a3909a6 0x210c0a0410b8002 0x56c06b80c70576 0x84209ec74f02ba) (w 0x4840a081310892 0x4861e98ad11086 0x11440e6829d0421 0x502090c3d30242))))) (q (q (q (q (w 0x4841ab8097062a 0x4f403b8071081a 0x42a03bc3d315a2 0x214410281a9035a) (w 0x55441480771076 0x8c278803d0096 0xcbc74182f0807b 0x2d9c230860704fa)) (q (w 0x40ae815b0162 0x1cac1dc856e8097 0x48631381768217 0x8c14b8a9d09c9) (w 0x1daa09ec001007a 0x314a0b3c5eb02ce 0x59c2b7845f0dfe 0x25f42aa80eb01b6))) (q (q (w 0x11ac06c851b07de 0x3ae00082970216 0x134c291856f0241 0xa5c5728a3906b2) (w 0x3ac08186128243 0x1f8442f813d06ae 0xa5c06c810b0242 0x2172075c023007a)) (q (w 0x42e53980c10cf2 0xf4c04881cf15c9 0x1f643ee87e1025e 0xec28e413d9052) (w 0x2f14081806507fa 0xee00080d702b6 0x1d043d383190149 0x2440ab80bb0c26)))) (q (q (q (w 0x242052c82910a2 0xe3c07183d30216 0x28e40e684d30a46 0xec052845115ca) (w 0x3ac0aa8829027a 0x296011803d09e2 0x2ee14b83550fc1 0x14743f285430b5d)) (q (w 0x347c08180890632 0x2f0c0488ba307fa 0x1dc43ee80bb02aa 0x403c84f10fb2) (w 0x38e45de83ee8177 0xec0aa40e380f2 0x6a403c80bb01c6 0xee011803d014a))) (q (q (w 0x16040748af90c75 0x12a01ec001052e 0xa6c58f88e31a46 0x8140d487bb0ae2) (w 0x1e044168023106a 0xa2a025c03b0fae 0x238c30985870b26 0x191c1dc82a31066)) (q (w 0x20b410281a907a6 0x1ada052c7811062 0x161c20084d10b22 0x20cc47183fb1272) (w 0xd5c30981090772 0x8140d480a51072 0x12c0aa83d3106a 0x1f5c01184f11062))))))) (q (q (q (q (q (q (w 0x12e01d882d0f02 0x20d455282710e29 0x2963eb803d1072 0x20d4052828d02a9) (w 0x8c01d804b1062 0x12e04781588077 0x159c0df821d0101 0x46c224829c8103)) (q (w 0x12e403883af081a 0x26a41d884d715a2 0x20c1e980c91492 0x1f643b887dd0f6e) (w 0x106c2b98d9a811f 0x43c0e082f90df2 0x26a41dd89d3029e 0x216a052c2870192))) (q (q (w 0x215205dc83f00d6 0xc540bc40e38a2a 0x29606480a506ae 0x31c15d82990819) (w 0x25c0bc885d15a2 0x1f0c3e7808307a6 0x20e41480a50f8e 0xe2a002c0050735)) (q (w 0x178431f81d914be 0x16c054862d159a 0x4fc1c540c79342 0x11d425485e10c7e) (w 0x2a43168acd078e 0x56a054c07d00b6 0x3a61d8831b0576 0x1b3c4d385830125)))) (q (q (q (w 0x128c52385db14e6 0xe743c4835106a6 0xf8417b861b0732 0x2cc402d833503b2) (w 0x16742f58be71342 0x12ac2b8864709e2 0x1a7c3b687c30f8e 0x1f2c51c85231dc6)) (q (w 0x118452040939022 0x3ae00089d1125a 0x41e1578107029d 0xed407583e10baa) (w 0x24c3e48309150e 0x81451c81a90922 0x1db440884bd0f96 0x24e25587c30f6e))) (q (q (w 0x1cbc0dc80b90095 0xbdc1938399073a 0x26841f087db066a 0x13c42f580c717ce) (w 0x148c77187710fb2 0x2782025c7e11472 0x175425182af020a 0xbac54380eb07c2)) (q (w 0x6a4248804b0fbe 0x8341d884d31472 0x1f643b888070fc2 0x24c255864709e2) (w 0x12e011803b0ae2 0x1b5c1d283db1479 0x4421809d0ed2 0x12443a784a2818f))))) (q (q (q (q (w 0x7345728a390636 0xec40f884f1018e 0x163c10540c787c2 0x1e1c5c0858905fe) (w 0x2a2085c16b02e2 0x2c7c4d080ab018e 0x167432382350bd6 0x3b2416f8b808153)) (q (w 0x2e8c13387a51086 0xd9a063c3b10756 0xc6c074811b8922 0x7c40e68ae51472) (w 0x2041f8413f8762 0x4fc428884310ae 0x13c406381a90152 0x1972040c5710c8e))) (q (q (w 0x186c2308a1f13e2 0x202054c6030c0e 0x8c049804b0216 0x1db403b404b8076) (w 0x5ac05240778f8e 0x55404780770776 0xec01184f10096 0x1de3cb813e8097)) (q (w 0x5c43c58d990f2d 0x25c0a6408182da 0x1f3c25e8c5b02f2 0x24e3e187b70eda) (w 0xf8419b8103014d 0x1f2418284df0506 0x9ac35486d101ce 0x7141f4874d0a46)))) (q (q (q (w 0x2a9404b85310746 0x316c1ab8b01086e 0x1f3c25e88190f96 0x1f0c3db876d1022) (w 0xaba052c4ab09e2 0xeca053c4910526 0x28e405383e1016a 0x1f8404b84d306da)) (q (w 0x1f643b887e5100e 0xb3a053c0a50956 0x249c17e82f90426 0x1da41ab88670a2a) (w 0xec43c7884310be 0xfa40e940b5850e 0x73457284d300ee 0x13c405380b508a2))) (q (q (w 0x20c0474077814a 0x8c025807702aa 0x20143a6404b8076 0x20e2a385430782) (w 0x1cac31284810909 0x20e02b87b70106 0x217426981690605 0x20c3e7809705a2)) (q (w 0x1db43db87c309e2 0x67c2b7805702aa 0x15c0aa83d30122 0x20e27887c70eda) (w 0x23e0e0816b0355 0x1cda052c9910e25 0x134c274838306b6 0x2d602f81a8814f)))))) (q (q (q (q (q (w 0xb9a063c0010d79 0xa1c679810f011e 0x4fe2cf8a00811f 0x1f3a0a6c4e91261) (w 0x1f243e58d191b32 0xe1c42a41678612 0x34f40b581a31076 0x7a40b382871012)) (q (w 0x5a62a3864882cf 0x1f3427c85c70e9a 0x7a402487c712f2 0x28e403c811a82e7) (w 0x3b240d18203154e 0x424089816b1732 0x5cc14388091a7a 0x3c0b3864703d2))) (q (q (w 0x1ac208dc4f10092 0x22c1418369053e 0x8bc776807500de 0x1f3409889910d02) (w 0x5c3df82790ca6 0x7a41c987c70eda 0x23fc69e40178092 0x5c14388090d02)) (q (w 0x1240b386470236 0x1c2a00bc00f03d2 0x7a43e5811b90d6 0x59e02481a9001e) (w 0x1cac3128481054d 0x9fc42a416b8f46 0xc5442541739076 0x97c173832f0f36)))) (q (q (q (w 0x5cc18581a304c6 0xc1a0bbc1130102 0x8cc5cd86ad09b2 0x9d442f87950932) (w 0xe4c0bb878f106a 0x32400781e90092 0x1d44d4810f0206 0x5de00081a91492)) (q (w 0x151c0b48d310a39 0x97c3cd41698002 0xb9c0b2817984c6 0x1d7c3ad830b0346) (w 0x44c03a817702d2 0x26a4524899b0206 0x3c0f481670192 0x6a400b85ff02aa))) (q (q (w 0x9fa0bbc0490ade 0x232c2da877d103e 0x15cc2c44199822e 0x5bc0b981790aea) (w 0x209a0b9c1e9047e 0x20d40cfc85f048e 0x31416e806f02e6 0x564758815b02aa)) (q (w 0x5e20b9c1991352 0x243440f8d3d00ea 0x44c465830b0346 0x5e60f48871022e) (w 0x5e4758827d0c49 0x3c2b7816702e6 0x5e0bb81a9002e 0x181c49c84610069))))) (q (q (q (q (w 0x263c199833107fa 0x40c3e383090e12 0x24c0aa40358002 0x17c00780350bfe) (w 0x1f3c2b787cb002e 0x12426440358092 0xd601a815b0127 0x186c61d86050c49)) (q (w 0x5a433084610666 0x59e2a383851cf2 0x12408181090e9a 0x21742af41738002) (w 0x10c331840d0a46 0x92c2e38421069e 0x16820bbc7cd0672 0xcdc303860308ca))) (q (q (w 0x164c174814082f3 0x1bcc0bc82830cea 0x7b40f2866d081a 0x6432380c102ee) (w 0x157a060c15902b6 0x198c0668523023a 0x1084045834f0086 0xcec19c85a90b8e)) (q (w 0x1243b687c30f9a 0x3360ac815b0032 0x23415f8593090d 0xcdc30386030dea) (w 0x2a142c341778162 0xa0c19688590b26 0x7b40f281770116 0x20440608155019a)))) (q (q (q (w 0x1db43e187c70612 0x56c00c80b10092 0x5cc0b5800102b2 0x17c007856f006a) (w 0xd602487cb002e 0x12401a80930ca5 0x13a4012889c806b 0x23b439e8161064a)) (q (w 0x123c237409382aa 0x159c060c6070c06 0x2e415d86cf0126 0x45c05880c9018a) (w 0x24e0408287021e 0x29142e681e50f99 0xa7c04785670c06 0x57467982e70036))) (q (q (w 0x44c11a80810126 0x1a00dc287021e 0x123c23786cd083a 0x181c30186e10c36) (w 0x1e3c42f856705de 0x45c143801b10a2 0x2b7a00dc10f0226 0x1cf40b08039107a)) (q (w 0x204048408f91da 0x23c03280c9022e 0x32424c84d309b2 0x12400d85ff02aa) (w 0x5c02f800f0ade 0x6e0008103006a 0x207c032c6d91471 0x57403380a4811f))))))))) (q (q (q (q (q (q (q (q (w 0x269404782bb018a 0x232c2da877d0b92 0x3c08b801b10e2 0x6e01a801700be) (w 0x19e0008d670299 0xd7439e8161005e 0x159c1a7815510aa 0x7b400386cd0182)) (q (w 0x249c14389ed02da 0x55402484f10bfe 0x208c1238854805f 0x1962068064811f) (w 0x19402180410b4d 0x172412389a5103e 0x94498404382b6 0x2c402480a7064a))) (q (q (w 0x1d14014876702c2 0x204021882b1096 0x31405f805f001e 0x23c0cf81590172) (w 0x2fc06280b9005e 0x26a40ac81550162 0x17c007856f0036 0x23b200dc035002e)) (q (w 0x4081856f02ce 0x11845bc851a804b 0x414385670c0e 0x10e08b8090805f) (w 0x24e0b681690e8d 0x17fc0aa80c90085 0x4240498049005e 0x59c0b2402f8206)))) (q (q (q (w 0x40c2b78025005e 0x159c1c740258002 0x171c4d28c9f150e 0x148c24884d30cc6) (w 0xe1438986670aa6 0x9443888cb041e 0x963238109022e 0x349a017ccb300cd)) (q (w 0x36c42a281611cc6 0x159c017873c8087 0x7b400386cd0182 0xa1c4f6834f02da) (w 0x12427885ff124e 0x10c3af402f82aa 0x1e1c411873d0052 0x1bcc6cd40299076))) (q (q (w 0x7b430186db057e 0xa1c4f6856702da 0x11da021c159124e 0xbc014804301da) (w 0x2c405f80c50172 0x944d4815902aa 0x12401a801b0c8e 0x5c02f800f0ade)) (q (w 0x6e1fe824a802f 0x1d02012c3b9002d 0x34d45e083cb0cfe 0x1d3c15d86c90812) (w 0x55c06280b903f2 0x167400081130162 0x2ebc064815509e2 0x2e8c01281a9002e))))) (q (q (q (q (w 0x1c4a00bc0250352 0x45c43888cb04d2 0x6a400b8ba30352 0x3445d74017804a) (w 0xa014cba30206 0x9a438a400382e2 0x6a400b8831106a 0xfdc51c4017804a)) (q (w 0x6a4081827912f2 0x1f2c0d48ba30002 0x5c01287c10092 0x12342af40178092) (w 0xaf4302846f0916 0x2e040f081c50306 0x15a40d1890d1a56 0x1b7436780c10ae6))) (q (q (w 0x55c0fc82bb053e 0x44c08b8287018a 0x16745d280c9021e 0x113c0a040258352) (w 0x11141f28820805f 0x4bc4038a390ce6 0x1f843eb87d90276 0x2fc062840d02ae)) (q (w 0x1f7c17581d70f6e 0xa2410b40358ee2 0xff430385a90b46 0x148c28d851d08c2) (w 0x1edc09d8a390faa 0x54417587e10fae 0x1f743ef804902ba 0x75c01a8001002e)))) (q (q (q (w 0x5c02487df05d6 0x8e201ac103046a 0xc3c29187d5027a 0x1dc43ec8ae51472) (w 0x17e00081030fc2 0x127c00b87d7006a 0xa041484035802e 0x57417380750512)) (q (w 0x1f74134870c80cf 0xd40d480490f6e 0xc4a01ac0170fc2 0x34ac0228213053e) (w 0x2fc0628157121a 0x11c2068764808b 0x2f043a7830f0922 0x1f640ab88071472))) (q (q (w 0x16743eb87dd0ee2 0x2fc06287e1006a 0x127c02480170f6e 0x11c5e04035802e) (w 0x4e2038c07102b6 0x69200bc017006a 0x114451c83d3039a 0x12e201ac4d709aa)) (q (w 0x79c00180cb03a2 0x68c1e986af00e6 0xdfc2b040938b3a 0x140c55340a595ca) (w 0x2a600080a8814f 0x3363128dd30e55 0x16a2068c5ff02a9 0x4303846119ce)))))) (q (q (q (q (q (w 0x43e00084ce8213 0x146208bc0010a39 0x4265412f8002 0x4ee000897c8273) (w 0x248209ec001151d 0x40af414d8002 0x57e0008b8682af 0x2be20b0c00116cd)) (q (w 0x45fc41658002 0x5a60008a0e82cf 0x18c20b5c00118a9 0x436241718002) (w 0x5de00086c682e7 0x32f20bcc0011111 0x46b341998002 0x696000878c833f))) (q (q (w 0x1d220d5c0010905 0x401541ad8002 0x6be00085c48057 0x12ca099c0010265) (w 0x41c041b78002 0x28e00080a28373 0x243a000c00103fd 0x118409741bf93ba)) (q (w 0x6ce0d981a8825f 0x6a20e0c2010351 0x9340d441c9849e 0x74611a88a2839f) (w 0x6a20e9c6110351 0x2f540d441bb8376 0x7965fd81a883c3 0x6a20f6ccb30351)))) (q (q (q (w 0x8d458c41ff9a0a 0x83611a86b88403 0x692107cb270351 0x8d458d41a5846a) (w 0x85e76c81a88423 0x6a210cc21b0351 0x8d4104421b985e 0x1a611a80688413)) (q (w 0x920d4cec70351 0xd401b4025846a 0xb4c0b2421d86b2 0x3b20b2c6430c7e) (w 0x1b4a110c2b3007a 0xb9c0f3816d0196 0xeb2117c1a310f2 0x1f7469588790082))) (q (q (w 0x1e1c6d442338ee2 0x8cc1438353045e 0x2eec1b6887f0572 0xf0432d422f84ce) (w 0x2eec43f834f05ee 0xbdc0b28036846b 0xb8417384d30186 0xa1c0d18ae51472)) (q (w 0x1fcc3f687f70b2e 0x5c3e887750fde 0x15cc30140c385aa 0x42c34442378af2) (w 0x109443282330dd6 0x17e42fa8577043e 0x191c16a820b0b1e 0x20ea085c2b904ce))))) (q (q (q (q (w 0xdc11785751cba 0x2eec1b6887f0216 0x30c32382d51706 0x59627481648217) (w 0xdc0f380cb0cd9 0xbdc17f874102ca 0x2e0417382df00e6 0x21443f08ec90b86)) (q (w 0x30c085878f1086 0x24c3f9407385aa 0x18aa049c0170fa2 0x2eec11a834f0bbe) (w 0x32c0df88508197 0x159411080370126 0x167416a807305f6 0x22c0784073877a))) (q (q (w 0x640b6821503e6 0x2e0417082e50082 0x24e0d18d2b10f2 0x2e041a8819b1b51) (w 0x1f743c3828706a6 0x24e13383970126 0x2eec1b682f90465 0x1f443f0882f04ce)) (q (w 0x1902065c0170fb2 0x11842c586050b1e 0x2c408781390796 0x12c3eb40f185ce) (w 0x1d92085c0170fa2 0x1c44fe85310406 0x1fec2cb80971472 0x5963f987ed0fee)))) (q (q (q (w 0x1cc2ce80170eea 0x66e0858287046e 0x66c035804b1071 0x1cc2ce8017046e) (w 0x2e8a035c10b050e 0x1cc00b8415004a 0x962ce806b0196 0x1ae01b84e901e1)) (q (w 0x215411787450346 0x21fc6df8b8305ee 0x32e143823705aa 0x2b44d48359006d) (w 0xb543eb87e100be 0x1fbc0b2405f804a 0x1cc2ce80170eea 0x217c10e8ae4815b))) (q (q (w 0x13c42ce883910aa 0xd5c18a818481e3 0x53c00189d482cb 0x44c0b288510762) (w 0xb6416b816f1af6 0x71417c81f7050a 0xd5c18a8867154a 0x8c2ce82d501e2)) (q (w 0x2b40128073002e 0xa4011400380be 0x5c001805f015a 0x14a41714003804a) (w 0x963f584470ff6 0x242014c0170fda 0x20a442a805f8192 0x24671e87ec80e7))))))) (q (q (q (q (q (q (w 0x1b242ea83e51505 0x3c60388202815b 0x10a070c3bf01c1 0x1fcc3fa894d024a) (w 0x10e3238003002e 0x7c411288e30151 0xa1c00b80430096 0x28e20b2c0030216)) (q (w 0x1fd42e480f10602 0x1fcc3f687fb0fee 0x123429d40f18eea 0x2e4407486070802) (w 0x20e441a88e307f6 0x1dc0f887811872 0xa1c11b84f105aa 0x8dc0b280f10006))) (q (q (w 0x5c001810b050e 0x1e040c2883480ef 0x8dc00b804b0192 0x2ec03b8037050e) (w 0xa1c11b816501e2 0xc16a80170216 0x5c011804280ef 0x8c01440438216)) (q (w 0x5c03b810b0086 0xff4291812e8053 0x25344c78a390c0e 0x1fb43fd87f70fea) (w 0x1de1b08af08087 0x199205dc2a910a1 0x110c29185f1182a 0xf9c0eb8041185a)))) (q (q (q (w 0x180c247846d0c36 0x17342e387b30c0e 0x3a620185a30b96 0xa4434582890ffd) (w 0x34590821502a2 0x68c2c98bbb05f2 0x1f7c3e887e1105e 0x1f643ee82eb0fc6)) (q (w 0xc16a80170ee2 0x17bc619412f8052 0x1fd44a687f90616 0x54616a87f30fee) (w 0x8bc0d182f700d5 0x215c42780930e7e 0x544143823705aa 0x5c0018029025e))) (q (q (w 0x4bc0a888571706 0x1ae00b80030052 0x68c18583951701 0x23fa049c287155e) (w 0x6842e381191cca 0xdb459083eb0306 0x214446d826710fe 0xd3c1a883530126)) (q (w 0x7a44048aaf03ea 0xa1c11b815100d6 0xc16a8017025e 0xa2035c6470052) (w 0x10fc00640c38186 0x1f940d1890f131e 0x1f7417587df0fc2 0x1ac06180290006))))) (q (q (q (q (w 0xc0658856801b 0x3403580c30052 0x7a404980e28197 0x1ac00680cb050e) (w 0x43a006c0290186 0x7d2014c4d30796 0xd8c1f5406b82da 0xb0c3fe40938b92)) (q (w 0xc16a8625019a 0x30e001856f001a 0x174c2af84930c41 0x158c1f68a528197) (w 0x1be4065886108b2 0x1f5c12a83611446 0x5c3e887d90ee2 0x5c3e8800d06da))) (q (q (w 0x1f7c3f080c30fca 0x171c2d940cb8006 0x3365dd834f0c56 0x32a052c5970149) (w 0xc06187ef01e2 0x1cc01b40e3802e 0x5c01184f10bfe 0x38c061800d05aa)) (q (w 0x162a039c0030ade 0x17bc42781a707a2 0x14c455e8163149a 0x10dc13584c300b2) (w 0xd5c18a8aa50102 0x20643382fd05f2 0x215c465805101a1 0x35ec08980810f1e)))) (q (q (q (w 0x1cc1ab8867062a 0x38c065800d05aa 0x14600180c30ade 0x20d441980591071) (w 0x340288781105a 0x38c00180c30196 0x216c1858854801b 0x3932028c2671b7e)) (q (w 0x32c028885f06ae 0xc00680e30186 0x78c12e88788007 0xe741b086e4801b) (w 0xbf46b940518732 0xd84130867680b3 0xe641ce82e105ca 0x5c01287d080e7))) (q (q (w 0x382012c0170fda 0xae404940818786 0x2ce45f0838e8127 0x1f0404180228187) (w 0x12c3e040238f72 0x12e00180170f72 0xe00180170045 0x134c1e5810f02a9)) (q (w 0x2b9466f80d70162 0x1fb42cb8079175e 0xec1de80170fee 0x20e00b804b0047) (w 0x5c04180230005 0x15340c787a08047 0x474398831915f6 0x5640ad80b10032)))))) (q (q (q (q (q (w 0x134c3f78775024a 0x1b62041c0170fe6 0x27f44d2819d020e 0x1c404187fb0b92) (w 0x158c2b08a870922 0x1fbc3ba87f3129a 0x5c2cb87f50fee 0x42c02580170fda)) (q (w 0x12c00b803b0046 0x5c05287f68097 0x554181814e8107 0x1b0c1f681210db2) (w 0x2b942b0802514a6 0x1fdc3f787750fa2 0x15bc3f685970fea 0x5c011803b0ff6))) (q (q (w 0x1fb4041804b0006 0x12c00180170076 0x5e15688548007 0x1f32011c32b0005) (w 0xa012c8311872 0x159c084403b9666 0x315c07c827d014e 0x70a025c003024e)) (q (w 0xc0ca837103da 0x158c30f8ac88107 0x7b454e847d009a 0xdbc07c804b02ce) (w 0x77c05a800f024e 0x12e00181c10696 0xff408b81031d65 0x28e42b385230b52)))) (q (q (q (w 0x2960ef804d90aa 0x29e3848b010ebd 0x2ae2052c1df014a 0x29442f8763153a) (w 0x3c1a580830096 0x12e00183bd016a 0x20e00187910105 0x59a052c0a70099)) (q (w 0x2cbc1a681d30bf6 0x2fc03240a78006 0x2c0400c874d0eb6 0x116455c875e80cb) (w 0x1042e48065134a 0x3a943f880a502da 0x29c081815b02b2 0x2d4025803b0106))) (q (q (w 0xaa025c3bd001e 0xc05088510036 0x9601288328037 0xa015c36b0005) (w 0x7f4001406586ea 0x28610380028107 0xa065c5510005 0x4a400140d18256)) (q (w 0x38e093800281c3 0xa078c3430005 0xd1400140f9867e 0x42e1a48002820f) (w 0xa089c3470005 0x8c0f94119869a 0x48601181ee823b 0xa092c2a10005))))) (q (q (q (q (w 0x70400141278696 0x4ae15280028253 0xa097c33d0005 0xddc001414f86f2) (w 0x5561a0800282a3 0xa0b1c023114d 0x8c45041658de2 0x60e2d8800282df)) (q (w 0xa09ec13d0005 0x1fc001418583a2 0x63e554800280ff 0xa0caca1d0005) (w 0x534001419b8bda 0x6862258002829b 0xa0d3c60d0005 0x183c00141bf946e))) (q (q (w 0x70e54a80028383 0xa0e2c0230d7d 0x25ac00141d19846 0x75e612800283a7) (w 0xa0f1cc210005 0x5a400141dd83ba 0x79e62b800282d3 0xa0f4c6290005)) (q (w 0x8c33941ef83fe 0x7ce106800283e3 0xa0fbc1fb0005 0x178c00141fb841e) (w 0x6660cc800283fb 0xa0ffc7190005 0x1a5c0014203842e 0x82e31a8002840f)))) (q (q (q (w 0xa106cf010005 0x86c001420f8432 0x86660e8002842f 0xa10dcadb0005) (w 0x54001421d9406 0x87e3888002802b 0xa0a5c14b0005 0x1dfc00142258eaa)) (q (w 0x8ce3ce8002845f 0xa11ac37b0005 0xb400142378862 0x4ce0998002805b) (w 0xa11ccb2f0005 0x1a4001423d8866 0x6a60d4800280d3 0xa11fc3a90005))) (q (q (w 0x125c00142439b5a 0x9362e080028497 0xa08fc11f0005 0x13c001424f8652) (w 0x9462fe8002809f 0xa129c4eb0005 0x8400140a38146 0x97e01183108043)) (q (w 0xa0bec17d0005 0x8c044400381fe 0x11601180448113 0x3a203bc02300ed) (w 0x8c03940e98046 0x205409b871c8047 0x215c3c5884f07c6 0x1ce1de84f11066)))))))) (q (q (q (q (q (q (w 0x1f432c80ab12dd 0x1f608b81130a86 0x2c42a186170371 0x40c0aa81590cc6) (w 0x75c02782ab00fa 0x13c5bc81ae809f 0x171c1fe81d70826 0x77c2b387cd0b52)) (q (w 0x14138871a80fb 0x1f43f9878708a2 0x20403981270096 0x279c00d4005877a) (w 0x75c209804f006e 0x1f342d485c707fa 0x77c3e588510176 0x12e423081668037))) (q (q (w 0x26a406483d30206 0x75c209804f006e 0x1f342d485c707fa 0x143e0883111c6) (w 0x49c0ef83bd0036 0x662002c0730252 0x169c51c83fd0a46 0x6e052804d0b92)) (q (w 0xa242b081f102a5 0x38c0cc81090a46 0xff41d884f10262 0x1a1a026c5a9080e) (w 0x262c24a8da105fa 0x1343b18b410b72 0x217c05d87cd0ba2 0x1e3c42187f710a2)))) (q (q (q (w 0x14012801b0f96 0x77c02583bd00e6 0x2fc20680ac800b 0x1c40ac84910a6e) (w 0x2b9451c84510762 0x20fc3b080a70206 0x1f2441988570f16 0x2a2012c1e309e2)) (q (w 0x10fc2918c3505ba 0x56c2b385a91472 0xdcc053810302b2 0x3aa026c0a70206) (w 0xc243b7810f07b6 0x384068804d1022 0x29c08181590162 0x135c26a819c809b))) (q (q (w 0x13e0ac808501ee 0x8542fb839b0b2d 0x181a039c5cd0426 0x2fc045808d0612) (w 0x10403981c480fb 0x13c01b804d0083 0x56c00c802509e2 0x29c081815900fa)) (q (w 0x13a40bc80ea804b 0x14c4d48037009b 0x13e3e088e30f06 0x2e401b804d0e81) (w 0x1f2c05d86d71352 0x40c0ac804f004a 0x9605380e101a2 0x13642d8b010ec1))))) (q (q (q (q (w 0x13c02680410035 0x38406880e3004a 0x56403e815b0032 0x1d8a00dc0a70206) (w 0x1fdc41a885f026a 0x38c00d878f1086 0x1401280a70206 0x352002c3bd0096)) (q (w 0x26a200dc45f01e2 0x1fb43c088390112 0x2f92012c831105a 0x1062c08625025e) (w 0x2a744ee8a5318f9 0xf7401980b10972 0x190c2c7859903b6 0x12040d8817509a6))) (q (q (w 0x73c097806108c2 0x3c19181ed0392 0x704209803706ca 0x4a400d81270082) (w 0xd442740338ade 0x172421f85a6806b 0x12e44ee8c7d006a 0x95c081816708c2)) (q (w 0x13c406489a91492 0x28e426b8860806b 0x1f3c3e484bd04aa 0x1ee43b687c30f96) (w 0x943e04035806a 0xdc0ef8033006a 0x104c0de81290036 0x15bc09380410382)))) (q (q (q (w 0x94200dc005077a 0x134c1c7828f04da 0x70439584610362 0xef42b7803d006e) (w 0x9da012c01b000a 0xfcc080403380c6 0x5440a284e70292 0xb340db80ab00b6)) (q (w 0x409d800901ba 0xa5c08580d507de 0x134c5728052806b 0x34406586270eba) (w 0x182412c80350206 0x8402b80bd08be 0x6c00283bd0ade 0xcc1734035804a))) (q (q (w 0x1d32019c0c91492 0xcc3e587cf1602 0xee13e803b0376 0x5bc3fa8b2b0fed) (w 0xd3c12d8b590736 0x1f2412a87b8807b 0x1db43e187cb0f9e 0x9f401d803d0066)) (q (w 0x42c08c81a1069e 0x40c11580368067 0x17a019c0370066 0xcc3e088310f02) (w 0xd40e0803709e2 0xef42b7801b004a 0x53c1294005800a 0x96031815a8037)))))) (w 0xce18b8ccd0439 0x104c18688af0529 0x92c0d480e103f6 0xd60028033024e))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990912328974418034),(1,1139531114530275467),(2,14698332206),(3,1805962143481282566),(6,3948067138273282482221),(7,15705055338),(8,98967590600843),(9,98967590600851),(10,12282388631),(11,138552827412577),(13,9334903782243329966215),(15,4169414556358378012686),(16,14429339760),(17,20771499876441781772478168083892322338),(18,1171482),(19,436899747496935439),(20,118207567044679),(21,12953559221),(22,16980295873),(23,2332732150294759437661543443054602),(24,1135035763588333610),(25,12282306606),(26,14698242094),(27,14362787926),(28,118759403757682),(33,623992510040817794439231045682),(34,32040334496790677607899159),(36,1581239),(40,170159794741746027358967996251692368969762),(42,986407080079573106),(43,986406528108871734),(44,152463616219509778683470182862635363778594),(45,14228750536),(46,119311441690777),(50,16980091061),(51,2332742053813524014039424399884310),(52,9335106449724656681007),(53,4362461219),(54,100058712563727),(56,7584096267),(59,309515235365186908905313468426),(61,7584129072),(62,1053942376080531475),(63,1139539913509396685),(65,15772000427),(66,819718360610308183),(71,9298140916072726667290),(72,138553096405056),(73,2535581007247866402185415494074402),(75,8389402701),(77,119861130453143),(78,14698045552),(79,981901281160552563),(80,15771984011),(81,12282126450),(85,14564384972),(90,128655813247022),(93,128650578886755),(96,102158474949975365736874002),(97,9335034403677705224306),(99,1058466873409683661),(102,9334565973783470415919),(104,14698111115),(107,62128917241870),(108,118209782112370),(112,14698111123),(113,14698127515),(114,15053106169082507001881),(115,2535548817783165338162096664494105),(116,344384865268606368705183569526547550715950),(117,972895730434728034),(118,121510666362994),(119,1135026965079400502),(121,6715317473098133594159),(122,1135035763588563019),(124,12685041819),(125,1837523630058856473),(130,1841990941238583302),(131,12617924778),(133,12617859226),(134,981847396970061846),(140,11946770586),(141,819717258212663338),(142,1342130966025822218),(143,100616723734642),(144,1342097980676988938),(145,70730204191747825176412186),(146,12282388594),(147,11611234350),(149,12013690994),(150,139102986281074),(153,8080367527354459578466),(155,14429200401),(156,118761685926038),(157,120410617782426),(158,129207382007947),(159,117110337642610),(160,1010193832474663917385515892770),(161,968358042658750560),(163,14564294809),(164,98968060395688),(165,846777345394131058),(166,120960977617043),(167,16980091053),(171,986407629500252314),(175,128107534688406),(176,118211594076294),(177,103914385932384),(178,1139516821013364889),(180,129207314825355),(181,1135022565288525917),(184,9298262513267900473459),(185,981902925864427635),(187,8043748772530420236403),(189,6912819207),(190,56826228947471803238989939),(191,792727004046802990),(192,118207768846450),(193,124258908299378),(194,128657021624367),(195,95117554827398),(196,99515601338502),(199,129205569691802),(201,8670960626972531286130),(202,139103993299117),(203,4612203994514123972699),(205,9335043409226149085298),(206,284760364990507754332869001288),(207,128107534418070),(210,118209782112303),(211,139103389016178),(212,94018043166766),(213,8043753310219270684787),(214,968390481808908423),(216,100061464420434),(217,100616522227758),(218,62128849952815),(220,995413729243398294),(223,139104060408001),(225,139101174317210),(227,1269856),(229,517970588104056887),(230,7584129121),(232,139101174431920),(233,106114483306650),(234,35737282355225),(236,16376332457),(238,100617327837352),(240,824256598612434990),(242,968374537145081902),(243,12953297049),(244,103366375325810),(247,103365704048686),(249,824241204174405679),(250,35737282363427),(251,1139511322314227851),(252,3154403342),(254,1058458625931321459),(255,100616723710066),(256,12148154415),(257,828762946817572910),(258,508961737836716066),(259,846776797584769139),(260,6443163695),(261,986388935117963421),(262,106114281873562),(263,12281839662),(264,118209782161455),(267,120408469757998),(268,139103456174248),(269,12282306695),(270,12349530278),(271,100615649935474),(272,139103993258098),(273,139102717812850),(274,819748601005752435),(275,100058712588302),(279,100614911615090),(281,1058466321237368946),(282,138554237534254),(283,1017933376915955826),(284,12148097178),(286,1139539910623338610),(287,12282404999),(289,100617327558790),(291,968342645871697946),(292,9298122869241979609168),(293,100616858067079),(294,12282331271),(295,8670798477591716356242),(296,139099832139930),(298,309519468376650186454691446818),(299,5906292758),(303,32342381646382633561702406),(306,450395700019347473),(308,508963386433069073),(317,8634058111278113284122),(327,1139529465061539954),(328,264949393471234821048244518918),(331,120410953375858),(343,30226429398166602210934808),(347,13724936100422196297810),(352,139102315233394),(356,1139531666500714610),(381,1139539913509093490),(391,34155844189827213702742043),(410,1139528916916437161),(434,238),(438,62126769496105),(454,117269752556264099083411545),(469,100059920597039),(472,450567),(478,1925166),(482,120405785362544),(483,1139531116678127770),(518,1841990940500246534),(519,119861129666661),(534,121510666264714),(561,2028466291749516060052333485178886),(564,6107619347),(567,12470404365078758055954),(593,307039356319764441765379637276),(605,1098997068683354246),(606,12214534198),(608,15704219683),(621,247617327739705983947015208987),(624,6107512851),(634,53332421566489),(655,1747451636638908488),(671,745483),(678,100617260572822),(695,1917155),(696,1859699),(703,15089846498554013696006),(717,15638003880),(726,517970588104056854),(746,1837523629186318408),(765,950359589014364275),(778,134705007009907),(786,139103388975218),(789,139104060145778),(793,819708464602726425),(796,5838921775),(811,1062978718233084019),(815,463901001544753174),(822,1751918947952836614),(826,14315123789751604543522),(828,15089796978749791723538),(839,124257096343666),(840,1135008273180975219),(842,3186987),(847,16980312277),(865,1017933924591100018),(873,16616587303057544092882480982233595910),(877,1751930493898776586),(883,8634058079940488413244),(886,522480784801194034),(899,100609676410927),(900,4612203994514123972650),(916,810742502202212376),(917,139103389237362),(929,118760209293426),(935,6510190606),(955,864771402066083904),(961,80273610948704),(1020,70729244816898472268005423),(1022,139103925928117),(1056,128649974374422),(1077,62125561430033),(1087,62126769504303),(1102,127557778735257),(1106,963850593868234838),(1118,517972787127312410),(1137,128650578780256),(1139,119857237196827),(1146,138553096110173),(1156,1139544861848338609),(1157,101712409403439),(1180,563012083009683516),(1184,76170370118768044301705276),(1190,1053947873639292992),(1212,100059182391311),(1234,508966138433773641),(1236,5838921754),(1261,828762948696866863),(1278,68725987041360),(1297,123617277192009961460531234),(1308,7584096348),(1309,58830046847058),(1316,5838921742),(1347,58830449516621),(1358,81),(1394,7584096344),(1395,14563549281),(1402,68727060832347),(1424,508942495175229478),(1429,563012083009724464),(1446,6107144206),(1467,138554371711148),(1468,14831984737),(1489,385050),(1495,385046),(1496,3691372569),(1499,100065759461390),(1501,62126769537071),(1506,61578490232846),(1529,58829979648070),(1530,58829979648014),(1557,127557845835945),(1588,517972787999858726),(1606,119861129461774),(1613,118209782366361),(1622,16040935471),(1639,16980041909),(1647,5369282607),(1672,119853948862539),(1675,117659959230487),(1678,6510305357),(1680,684577383084515351),(1685,463901001410535438),(1691,4243233079294842822703),(1698,1135026963334791215),(1737,53332421484570),(1746,1139544861848379573),(1765,1237006),(1808,16375947353),(1809,828762946549137542),(1832,1269807),(1847,9298212975316300472413),(1855,7718191139),(1856,9298023790046486437952),(1857,12415672380),(1868,76170960693783435881709594),(1885,563012083009732699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570094 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1243bb8e831c45 0x6c54e82488077 0xcc01d81e503c2 0x46410b80e1069e) (w 0xd4019820b020e 0x1a4410e403b800a 0xd3c021839905ee 0x9f4024810b04a2)) (q (w 0x3a0201ec03303ba 0x96c116839d0cc6 0x942b0817f0a46 0x80c0d982f7153a) (w 0x40c06880f90486 0x82c1de8049007a 0xec0ee8015006a 0x462012c0050066))) (q (q (w 0x4cc41c403b838e 0xec0ee81c704a2 0x83c012883311c6 0x1401a8033077a) (w 0x6cc117817e804b 0x85c1c881870452 0x69c36181e90d1e 0xd41058025024a)) (q (w 0x1241de856f0066 0x5c41c4005800a 0x1f1c38487ce802f 0x175408284a2804b) (w 0x124454380eb07c2 0xec451c856709a6 0x209c411882515ca 0xd63df877d103e)))) (q (q (q (w 0x2b9451c84c109b5 0x1f2a01dc1cd08a2 0x2ec42b825f0762 0xd408881150076) (w 0xada01ac3bd0c8e 0x1bcc366849108de 0x1c5728a390ace 0x208c41280710db6)) (q (w 0x1f43df877d104e 0x4e41f081aa800f 0x149426982af0d3e 0x56c255802715ca) (w 0x7346c981590162 0xf605c8632804f 0x14fc05d825f10ad 0x64003803d004e))) (q (q (w 0xd40ac815b00fa 0x1e1de86470956 0x66413819d1045 0xc3c42881cb0f95) (w 0x135400c84671cfe 0x103c042827b09ae 0x1e1de8007006e 0x3b40968ae70591)) (q (w 0x1cac09580c30042 0xef42b780070c4a 0x1a7c04f4007800a 0x138412f40278272) (w 0x159c03883b1006b 0x20ac42a885b01ea 0xf62b8823510be 0x84c28f86950241))))) (q (q (q (q (w 0x17245958531134a 0x25c51c80710e12 0x207c4138823104a 0x15c411a803a8083) (w 0x215c1d8825e8087 0x44408a80430176 0x10e2b88235048e 0x119c524843b09f5)) (q (w 0x27f42948043006e 0x8d4077803d0082 0x4dc389403d8ae2 0x1384336838c8087) (w 0x2b9429f83b11472 0x7343cb885b01ea 0x10e010804315ea 0x347429484631475))) (q (q (w 0x210c42f88570762 0x135c086803b0f1e 0x3245248257007e 0x3bc02180371352) (w 0x14003803d077a 0x148c0b1819a800f 0x140451d810311ce 0x2074323872b08c2)) (q (w 0xc403b8254807b 0x97c471803d1072 0x344429f83b109c2 0x20cc05a87ed06da) (w 0x20d43e083bd0ade 0x1c40e8781105a 0x159c01a4007800a 0x14fc42a885b01ea)))) (q (q (q (w 0xd67378a388063 0x61c18c84f50e51 0xcc71188a50312 0x49c12581a8807b) (w 0x5640818118807f 0x242200ac0b1002a 0x9440bf80270c6e 0x6cc0b9801b0406)) (q (w 0x540bb8009049a 0x6e1de8033007e 0x4e009814f03dd 0x6e0198ccf0036) (w 0x16b40a084690cf1 0x20542288d1d07a6 0x7343c5884f104a 0x135426b8018804f))) (q (q (w 0x3a200cc80b15ca 0x53c091810704fa 0x1240fb80110206 0x3a409140118ace) (w 0x94417a810304fa 0x4401e824d0366 0x540e680490ace 0x9c0198013007e)) (q (w 0xec45e4011877a 0x9c00c80111026 0xef400d8ccf041e 0x4e020882a8023) (w 0x3aec5f983d70061 0xd4009856708a2 0x6401d808e8033 0x7433640198026)))))) (q (q (q (q (q (w 0x2fd41c684e10982 0x100c5f9853f1472 0x4c0e6845115ca 0x83c0088019004e) (w 0x4600383bd000a 0x100c2b3817b04bd 0x20cc68884e10a7e 0xef40088831103a)) (q (w 0x23d474c4011800a 0x7a408f8103069e 0x364230803f03fe 0x15bc31282370306) (w 0x440928005077a 0x12ec07e4005800e 0x1f2401287ca800f 0x4e0ed859a8023))) (q (q (w 0x89a00cc31d074d 0x6e0ef800500f2 0x55a007c941001d 0x185431e81d90b32) (w 0x38840d8401d829a 0x323437684670c36 0x58401b8079003a 0x9f42fd80990646)) (q (w 0x89408c81490016 0x197a00ec18f040e 0x6e43e788551a2e 0x2740a6813b1272) (w 0x1e0a38006804b 0x1c0128d171081 0x4ec29186150372 0x2c1a78005029a)))) (q (q (q (w 0x1e45a68762800f 0x35140b5800f0dce 0x25404c8323000e 0x5241a7818504fa) (w 0x74c10382250232 0x6c00e81c3041a 0x1b41204007800a 0x56a005c2671642)) (q (w 0x1c3a007c15d008a 0x21c369401b84d2 0x760ef823b02fa 0x1fca012c2670755) (w 0x74005401b8036 0xd3c17c801f00ea 0x21fc035836d00f6 0x2e00d82671776))) (q (q (w 0x1f0c3dc82650e15 0x2e005801b8eda 0x30200ec6950239 0x10340cb82810d9e) (w 0x1f406280c90522 0x1c242c981eb00ce 0x1fd43fc894d0346 0x1fcc3ba87ef0ff6)) (q (w 0x213c0498854804f 0x1ee44bc801e8063 0xa0417c82e0803f 0x1e3c132871e8067) (w 0x16402840359086 0x3605d8857001a 0x1400580350fed 0x15d41484007800e))))) (q (q (q (q (w 0x1f4062826118d2 0xcc0ae8d2b001e 0x7e4007400b82da 0x21ac38d400f80f2) (w 0x8e40ef800f10a2 0xce2ce8005000e 0x46a00ec01d0ce9 0xcc3e5823903be)) (q (w 0x3692019c005000e 0xd60c88069058e 0x6601582010031 0x9a01dc0650ff9) (w 0x34dc2ba816d040a 0xf4037801c807b 0x2c84005807b042a 0x2eec43f806b05fa))) (q (q (w 0x2e0d1802704ce 0x210c42f800d0fed 0x68c01d800b0f1e 0x1ff4018400b8562) (w 0x99c5dd887f069e 0x2c3c388510fe6 0x77c085400b8032 0x7c01580350022)) (q (w 0x2c3b687c30f96 0x394400380050066 0x7d43ba4007800a 0x28432b400b82da) (w 0xa44122400d8822 0xa2008c2f905b6 0x2ebc5728cdf0162 0x8c45bb401988a2)))) (q (q (q (w 0x344050800d0216 0x643f6400d827a 0x30ac001401d8fee 0x9e00c8782803f) (w 0x9c00183170669 0x1fc055869f035a 0xe00281a50ae2 0x6542f0842d0cad)) (q (w 0x694013824d0106 0x28400a81768053 0x69400180290012 0x7c1e24003800a) (w 0x2ac02d81ad02be 0x3ea004c07f078e 0x40c00488270afe 0x2e8c05880b3016e))) (q (q (w 0x1e441a874102ba 0x15c400188430f1e 0xe00280070422 0x18ec055840b03f9) (w 0x93406d8171033e 0x34013821b047e 0x18f2004c005034a 0x36c0b8819f1216)) (q (w 0x52006c21b047e 0x340bb80270142 0xc00e81a50012 0x2600280070092) (w 0x39c1cc8a2301c9 0x1d3c38381d504ba 0x1e442f88350e82 0x7400488430f1e))))))) (q (q (q (q (q (w 0x1402482110006 0x35c3f44003800e 0x263fb80790fda 0xba006c2670e0d) (w 0x2f143a7815b008e 0x1e441a881710a2 0x2c004800d1086 0xc00380050092)) (q (w 0x1e65683648007 0x872001c0050006 0x2ebc00240098632 0x884006cd170017) (w 0x37c0f940158006 0x8f40518221049a 0x5600a8003000a 0x763988bb10f71))) (q (q (w 0x56c0588103043d 0x1e40018005175e 0x38c000401f800a 0x28e42918e810122) (w 0x600180210fda 0x1400180250041 0x7c00680150002 0x7600e80048003)) (q (w 0xc01080cd176d 0x9600e800500f2 0x97413080110045 0x1c9c3a2873f0756) (w 0x2e40628d210e72 0x1e40018baf017e 0x18cc3df4011800a 0x4439687c100ae)))) (q (q (q (w 0x7400080250006 0x1f02000c01f001a 0x32b4002401181de 0x5600a801d86ca) (w 0x1cf2005c0b90015 0x142ce800b001e 0x2c02b80108017 0xc00080150092)) (q (w 0x1c0008049001a 0x17843154001800a 0xe4111828f0432 0x50a003c0010006) (w 0x64c0b4800b96f2 0x13a414b80550042 0x4a006c0030002 0x18e4002400f87f2))) (q (q (w 0x6c0068013806e 0x34c7114015800a 0x153418c82330146 0x540018001024a) (w 0x1540058192802b 0xc14b81690002 0x1742a180c68017 0xc14b80210016)) (q (w 0x4c25e400b8002 0xbec00384d309d2 0x12003c0010006 0x6600180210032) (w 0x8400c81b50fd9 0x4200cc0050006 0x1c00a80190026 0x326c04d82c0800f))))) (q (q (q (w 0xc09280010a9a 0xe42009c007002a 0x93c0c6818b023e 0x33c069814b13b6) (w 0x142a683190012 0x4c00181250002 0x17da003c01d000e 0x171c0b281d104b6)) (q (w 0x2c07681bf032a 0xb40018a9d0042 0x146568001000e 0x3cc104400986ca) (w 0x79c0068017006e 0x2400380490002 0x3f2005c01d000a 0x1d0c057800f1b96))) (q (w 0x79c2748181113a 0x1c0008325027e 0x18e400840018006 0x1c0248001006e) (w 0x1403c800b0012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h64 h72 h79 h95 h97 h103 h112 h115 h120 h123 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570094 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4085 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1063,(R u39 Z1855 39),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z363,Z1239,Z2109,Z3424⟩,⟨Z617,Z1406,(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3895 u72 72)⟩,⟨(R u18 Z898 18),Z1540,(R u98 (R u82 Z2587 82) 98),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4126,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1103 82),(R u34 Z1911 34),(R Z2989 u60 60)⟩,⟨(R u65 Z452 65),Z1274,(R u98 Z2157 98),Z3559⟩,⟨Z651,Z1437,(R Z2328 u125 125),(R Z3915 u72 72)⟩,⟨Z934,Z1646,Z2719,Z4020⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4144,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R u124 (R Z3121 u123 123) 124)⟩,⟨(R u15 Z525 15),(R u82 Z1316 82),Z2201,Z3651⟩,⟨Z707,Z1481,Z2362,(R Z3936 u120 120)⟩,⟨(R u18 Z972 18),(R u98 Z1737 98),(R Z2750 u125 125),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4166,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1187,Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z564 u79 79),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u124 Z2252 124),Z3794⟩,⟨Z815,Z1513,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3956⟩,⟨Z1025,Z1799,Z2788,(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4101,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,Z1877,Z2946⟩,⟨(R u1 Z417 1),Z1251,(R Z2115 u97 97),Z3489⟩,⟨(R u15 Z621 15),Z1421,Z2307,(R Z3900 u72 72)⟩,⟨(R u82 Z903 82),Z1546,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),(R u34 Z1922 34),(R u124 Z2995 124)⟩,⟨Z497,Z1283,Z2166,Z3582⟩,⟨Z663,Z1441,Z2332,Z3921⟩,⟨Z938,(R (R Z1655 u95 95) u128 128),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4026⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4148,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1162,(R u39 Z2013 39),Z3194⟩,⟨(R u15 Z531 15),(R u82 Z1325 82),(R Z2217 u123 123),Z3670⟩,⟨Z716,(R (R Z1497 u95 95) u125 125),Z2374,Z3942⟩,⟨(R u18 Z983 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2755,Z4045⟩⟩,⟨⟨(R u15 Z308 15),Z1192,Z2077,(R u127 Z3260 127)⟩,⟨Z593,Z1369,(R u124 Z2259 124),Z3811⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),Z1526,Z2511,Z3981⟩,⟨Z1038,(R u34 Z1810 34),(R Z2805 u120 120),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4117,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,Z1898,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z424 1),Z1260,(R u34 Z2128 34),Z3496⟩,⟨(R u15 Z631 15),Z1426,Z2315,(R Z3907 u72 72)⟩,⟨(R u82 Z910 82),Z1552,Z2653,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4135 u112 112) u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1120 82),(R u98 Z1938 98),Z3016⟩,⟨Z512,Z1288,Z2185,Z3603⟩,⟨Z671,Z1455,Z2341,Z3925⟩,⟨Z951,(R u34 (R u1 Z1666 1) 34),Z2733,(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4154 u115 115) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1176 u95 95),(R u39 Z2019 39),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z542,(R u82 Z1334 82),(R Z2222 u123 123),Z3726⟩,⟨Z721,Z1501,(R Z2378 u112 112),Z3946⟩,⟨(R u82 Z1000 82),Z1756,Z2762,Z4050⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1202,Z2088,Z3319⟩,⟨Z603,(R (R Z1390 u95 95) u123 123),Z2276,Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),Z1530,(R (R Z2538 u97 97) u115 115),Z3985⟩,⟨Z1046,(R u98 Z1828 98),Z2875,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4121,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),(R (R Z1904 u97 97) u103 103),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z446 65),Z1267,(R u98 Z2145 98),Z3524⟩,⟨Z637,(R u124 Z1430 124),Z2324,(R Z3911 u72 72)⟩,⟨Z917,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R u124 Z2693 124),Z4016⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z4140 u112 112),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1135,(R u39 Z1959 39),(R u124 Z3117 124)⟩,⟨(R u15 Z518 15),(R u18 Z1299 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3635⟩,⟨Z698,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2345,Z3932⟩,⟨(R Z967 u115 115),(R u34 Z1724 34),Z2742,Z4035⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4159,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1181 u95 95),Z2028,Z3222⟩,⟨Z554,Z1344,Z2230,Z3765⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1507,(R (R (R Z2430 u79 79) u103 103) u112 112),(R Z3952 u112 112)⟩,⟨(R u82 Z1011 82),Z1770,Z2776,Z4057⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1231 u72 72) u120 120),Z2096,Z3325⟩,⟨Z612,Z1395,Z2294,Z3849⟩,⟨(R u82 (R u65 Z866 65) 82),Z1535,(R u34 (R u18 Z2561 18) 34),Z3995⟩,⟨Z1053,(R u98 Z1841 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4093,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1064,(R u39 Z1866 39),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R (R Z375 u16 16) u136 136),Z1242,(R Z2111 u97 97),Z3445⟩,⟨Z618,Z1411,Z2303,(R Z3896 u72 72)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1541,Z2597,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4127 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1107 82),(R u34 Z1916 34),(R Z2991 u60 60)⟩,⟨Z455,Z1277,(R u98 Z2160 98),Z3560⟩,⟨Z652,(R u124 Z1438 124),Z2329,(R Z3917 u72 72)⟩,⟨Z935,Z1649,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4023⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4145 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨Z528,(R u82 Z1319 82),Z2203,Z3661⟩,⟨Z709,Z1490,Z2363,Z3937⟩,⟨(R u18 Z974 18),(R u98 Z1739 98),(R Z2751 u125 125),Z4042⟩⟩,⟨⟨Z300,Z1189,Z2065,(R (R Z3227 u125 125) u128 128)⟩,⟨Z565,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2253,Z3799⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z1515,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R Z3957 u120 120)⟩,⟨Z1027,(R u34 Z1800 34),Z2789,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1071,Z1886,Z2947⟩,⟨(R u1 Z420 1),Z1254,(R u34 Z2119 34),Z3491⟩,⟨(R u15 Z622 15),Z1423,Z2309,(R Z3901 u72 72)⟩,⟨(R u82 Z906 82),Z1547,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4007⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),(R u34 Z1923 34),Z2998⟩,⟨Z498,Z1285,Z2170,Z3585⟩,⟨Z664,Z1447,Z2333,Z3922⟩,⟨Z940,(R (R Z1656 u95 95) u128 128),Z2727,Z4027⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4151,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1167,(R u39 Z2014 39),Z3197⟩,⟨Z532,(R u82 Z1329 82),(R Z2219 u123 123),Z3697⟩,⟨Z718,(R Z1498 u125 125),Z2375,Z3943⟩,⟨(R u18 Z985 18),Z1746,Z2756,(R Z4046 u120 120)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1197,Z2080,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z594,Z1370,(R u124 Z2265 124),Z3813⟩,⟨(R u18 (R u1 Z833 1) 18),Z1527,Z2512,Z3982⟩,⟨Z1039,(R u34 Z1811 34),(R u127 Z2847 127),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4118 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1077 18),(R (R Z1899 u97 97) u103 103),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z426 1),Z1262,(R u34 Z2131 34),Z3505⟩,⟨(R u15 Z632 15),(R u124 Z1427 124),Z2317,(R Z3908 u72 72)⟩,⟨(R u82 Z912 82),Z1606,Z2654,Z4011⟩⟩,⟨⟨⟨Z139,(R Z4136 u112 112),Z139,Z139⟩,(R u82 Z1121 82),(R u98 Z1948 98),(R u124 Z3111 124)⟩,⟨(R u15 Z513 15),(R u18 Z1290 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3613⟩,⟨Z681,Z1464,Z2342,Z3929⟩,⟨Z960,(R u34 (R u1 Z1668 1) 34),Z2736,Z4031⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4155 u115 115),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1177 u95 95),(R u39 Z2020 39),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z546,Z1337,Z2223,Z3745⟩,⟨Z722,Z1502,(R Z2379 u112 112),Z3947⟩,⟨(R u82 Z1007 82),(R u39 Z1763 39),Z2767,Z4054⟩⟩,⟨⟨(R u39 Z316 39),Z1205,Z2089,Z3321⟩,⟨Z604,(R (R Z1392 u95 95) u123 123),Z2281,Z3842⟩,⟨(R u82 (R u65 Z859 65) 82),Z1532,(R u34 (R u18 Z2551 18) 34),Z3986⟩,⟨Z1048,(R u98 Z1829 98),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4073 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4123,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1088 18),Z1905,Z2965⟩,⟨(R u65 Z447 65),Z1268,(R u98 Z2148 98),Z3525⟩,⟨Z638,Z1432,(R Z2325 u125 125),(R (R Z3912 u72 72) u115 115)⟩,⟨Z922,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R Z2696 u115 115) u120 120),Z4017⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R Z4141 u115 115),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,Z1141,(R u39 Z1962 39),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨(R u15 Z519 15),(R u18 Z1302 18),Z2197,Z3637⟩,⟨Z700,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2351,Z3933⟩,⟨(R Z969 u115 115),(R u34 (R Z1729 u2 2) 34),Z2745,Z4036⟩⟩,⟨⟨⟨Z244,Z4161,Z244,Z244⟩,Z1182,Z2031,Z3223⟩,⟨Z558,Z1349,Z2236,Z3773⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1509,Z2446,Z3953⟩,⟨(R u82 Z1012 82),Z1781,Z2778,Z4058⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z1234 u72 72) u120 120),Z2102,Z3327⟩,⟨Z614,Z1397,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3854⟩,⟨(R u18 Z887 18),Z1536,(R u98 (R u82 Z2577 82) 98),Z3996⟩,⟨Z1057,Z1850,Z2912,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4095 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1065,(R u39 Z1867 39),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R (R Z377 u16 16) u136 136),Z1247,(R Z2112 u97 97),Z3449⟩,⟨(R u15 Z619 15),(R Z1418 u60 60),Z2304,(R Z3898 u72 72)⟩,⟨(R u82 Z901 82),Z1542,Z2598,Z4001⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4128,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1108 82),(R u34 Z1917 34),(R u124 Z2992 124)⟩,⟨Z486,Z1280,(R u98 Z2161 98),Z3561⟩,⟨Z653,(R u124 Z1439 124),Z2330,Z3918⟩,⟨Z936,(R Z1653 u95 95),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4024⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4146 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R u124 Z3123 124) u128 128)⟩,⟨(R u15 Z529 15),(R u82 Z1322 82),Z2207,Z3663⟩,⟨Z713,(R (R Z1495 u95 95) u125 125),Z2364,Z3939⟩,⟨(R u18 Z981 18),(R u98 Z1740 98),(R Z2752 u125 125),Z4043⟩⟩,⟨⟨(R u15 Z302 15),Z1190,Z2067,(R Z3228 u125 125)⟩,⟨Z575,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u124 Z2257 124),Z3800⟩,⟨(R (R Z826 u79 79) u112 112),Z1516,Z2488,Z3958⟩,⟨Z1032,(R u34 Z1801 34),Z2799,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4115 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1072,Z1887,Z2948⟩,⟨(R u1 Z421 1),Z1256,(R u34 Z2122 34),Z3493⟩,⟨Z628,(R u124 Z1424 124),Z2311,(R Z3902 u72 72)⟩,⟨(R u82 Z907 82),Z1548,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4008⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4133 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),(R u98 Z1936 98),(R u124 Z3003 124)⟩,⟨(R Z509 u66 66),Z1286,Z2174,Z3586⟩,⟨(R Z666 u79 79),Z1452,Z2335,Z3923⟩,⟨Z948,(R (R Z1657 u95 95) u128 128),Z2729,(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4152,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1168,(R u39 Z2016 39),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z536,(R u82 Z1331 82),(R Z2220 u123 123),Z3703⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),(R Z2376 u112 112),Z3944⟩,⟨(R u82 Z997 82),(R u39 Z1751 39),Z2757,Z4047⟩⟩,⟨⟨(R u39 Z310 39),Z1199,Z2083,Z3317⟩,⟨Z597,Z1381,(R u124 Z2269 124),Z3816⟩,⟨(R u18 (R u1 Z836 1) 18),Z1528,Z2513,Z3983⟩,⟨Z1043,(R u34 Z1813 34),(R (R (R Z2855 u103 103) u115 115) u120 120),(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4119,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1081 18),(R (R Z1900 u97 97) u103 103),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z440 65),Z1264,(R u34 Z2132 34),Z3517⟩,⟨(R u15 Z633 15),Z1428,Z2320,(R (R Z3909 u72 72) u112 112)⟩,⟨(R u82 Z914 82),Z1617,(R Z2671 u60 60),Z4012⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z4137 u112 112) u120 120),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1129,(R u98 Z1950 98),(R u124 Z3112 124)⟩,⟨Z515,(R u18 Z1293 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3632⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2343,Z3930⟩,⟨(R Z965 u115 115),(R u34 (R u1 Z1669 1) 34),Z2738,Z4033⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4157 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1179 u95 95),(R u39 Z2021 39),Z3220⟩,⟨Z547,Z1341,Z2224,Z3749⟩,⟨Z723,Z1503,(R Z2381 u112 112),Z3950⟩,⟨(R u82 Z1008 82),(R u39 Z1764 39),Z2768,Z4055⟩⟩,⟨⟨(R u15 Z317 15),Z1210,Z2091,Z3323⟩,⟨Z605,(R (R Z1393 u95 95) u123 123),Z2283,Z3847⟩,⟨(R u82 (R u65 Z862 65) 82),Z1533,(R u34 (R u18 Z2557 18) 34),Z3987⟩,⟨Z1051,(R u98 Z1839 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4124 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),(R u34 Z1906 34),Z2971⟩,⟨(R u65 Z449 65),Z1271,(R u98 Z2151 98),Z3545⟩,⟨Z643,(R u124 Z1433 124),(R Z2326 u125 125),(R Z3913 u72 72)⟩,⟨Z924,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2700,Z4018⟩⟩,⟨⟨⟨Z194,(R Z4142 u115 115),Z194,Z194⟩,(R (R Z1150 u31 31) u151 151),(R u39 Z1965 39),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨Z522,(R u18 Z1303 18),Z2198,Z3639⟩,⟨Z701,Z1478,Z2354,(R Z3934 u115 115)⟩,⟨Z970,(R u98 Z1735 98),(R Z2747 u125 125),Z4039⟩⟩,⟨⟨⟨Z281,(R Z4162 u120 120),Z281,Z281⟩,Z1184,(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z559 u79 79),Z1355,Z2241,Z3774⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1510,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3954⟩,⟨Z1021,(R (R (R Z1793 u97 97) u103 103) u115 115),Z2779,(R Z4059 u115 115)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1235,Z2103,Z3328⟩,⟨Z615,Z1399,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3866⟩,⟨(R u18 Z893 18),Z1538,(R u98 (R u82 Z2583 82) 98),Z3997⟩,⟨Z1058,Z1852,Z2922,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4097,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1069,(R u39 Z1868 39),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z406,Z1248,(R Z2114 u97 97),Z3488⟩,⟨(R u15 Z620 15),(R Z1420 u60 60),Z2306,(R Z3899 u72 72)⟩,⟨(R u82 Z902 82),Z1545,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4129 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),(R u34 Z1918 34),(R u124 Z2994 124)⟩,⟨Z491,Z1282,(R u98 Z2163 98),Z3581⟩,⟨Z654,(R u124 Z1440 124),Z2331,Z3920⟩,⟨Z937,(R (R Z1654 u95 95) u128 128),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4147,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1156,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3177⟩,⟨(R u15 Z530 15),(R u82 Z1323 82),Z2209,Z3665⟩,⟨Z714,(R (R Z1496 u95 95) u125 125),Z2365,Z3941⟩,⟨(R u18 Z982 18),(R u98 Z1742 98),Z2753,(R Z4044 u115 115)⟩⟩,⟨⟨(R u15 Z305 15),Z1191,Z2076,(R Z3229 u128 128)⟩,⟨Z592,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2258,Z3810⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),Z1525,Z2499,Z3960⟩,⟨Z1037,(R u34 Z1802 34),(R Z2802 u120 120),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1074,Z1888,Z2958⟩,⟨(R u1 Z423 1),Z1259,(R u34 Z2125 34),Z3495⟩,⟨(R u15 Z630 15),Z1425,Z2313,(R Z3903 u72 72)⟩,⟨(R u82 Z909 82),Z1551,Z2647,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4134 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1119 82),(R u98 Z1937 98),(R u124 Z3004 124)⟩,⟨(R Z510 u66 66),Z1287,Z2179,Z3602⟩,⟨(R Z670 u79 79),Z1453,Z2339,Z3924⟩,⟨Z949,(R u34 (R u1 Z1663 1) 34),Z2730,Z4029⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4153 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1171,(R u39 Z2017 39),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z541,(R u82 Z1332 82),(R Z2221 u123 123),Z3706⟩,⟨Z720,Z1500,(R Z2377 u112 112),Z3945⟩,⟨(R u82 Z998 82),(R u39 Z1752 39),Z2761,Z4049⟩⟩,⟨⟨(R u15 Z314 15),Z1200,Z2086,Z3318⟩,⟨Z598,(R (R Z1389 u95 95) u123 123),(R Z2271 u112 112),Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),Z1529,(R (R Z2537 u97 97) u115 115),Z3984⟩,⟨Z1044,(R u98 Z1827 98),Z2872,Z4071⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4120 u120 120),Z88,Z88⟩,(R u18 Z1083 18),(R (R Z1901 u97 97) u103 103),(R Z2963 u125 125)⟩,⟨(R u65 Z443 65),Z1265,(R u34 Z2134 34),Z3521⟩,⟨(R u15 Z634 15),(R u124 Z1429 124),(R Z2323 u125 125),(R Z3910 u72 72)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z1628 u31 31) u64 64) u160 160),(R Z2673 u60 60),Z4015⟩⟩,⟨⟨⟨Z175,(R Z4138 u112 112),Z175,Z175⟩,Z1132,Z1955,(R u124 Z3113 124)⟩,⟨(R u15 Z517 15),(R u18 Z1297 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3633⟩,⟨(R (R Z695 u16 16) u142 142),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2344,(R Z3931 u112 112)⟩,⟨(R Z966 u115 115),(R u34 Z1721 34),Z2739,Z4034⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4158 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1180 u95 95),Z2025,Z3221⟩,⟨Z548,Z1343,Z2228,Z3756⟩,⟨(R u15 Z735 15),Z1504,(R u127 Z2420 127),Z3951⟩,⟨(R u82 Z1009 82),(R u39 Z1765 39),Z2773,(R Z4056 u112 112)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1213,Z2093,Z3324⟩,⟨Z608,Z1394,Z2285,Z3848⟩,⟨(R u82 (R u65 Z864 65) 82),Z1534,(R u34 (R u18 Z2560 18) 34),Z3988⟩,⟨Z1052,(R u98 Z1840 98),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),(R u34 Z1910 34),Z2972⟩,⟨(R u65 Z450 65),Z1273,(R u98 Z2154 98),Z3546⟩,⟨Z650,(R u124 Z1436 124),(R Z2327 u125 125),(R (R Z3914 u72 72) u120 120)⟩,⟨Z926,Z1644,Z2706,Z4019⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4143,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u39 Z1971 39),(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨(R u15 Z524 15),(R u18 Z1306 18),Z2200,Z3641⟩,⟨Z703,Z1479,Z2361,Z3935⟩,⟨(R u18 Z971 18),(R u98 Z1736 98),(R Z2748 u125 125),Z4040⟩⟩,⟨⟨⟨Z293,(R Z4164 u120 120),Z293,Z293⟩,Z1186,(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z560 u79 79),(R (R Z1362 u31 31) u155 155),(R Z2247 u60 60),Z3793⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1512,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R Z3955 u115 115)⟩,⟨Z1023,(R (R (R Z1795 u97 97) u103 103) u115 115),Z2787,Z4060⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1236,Z2106,Z3352⟩,⟨Z616,Z1400,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3868⟩,⟨(R u18 Z896 18),Z1539,(R u98 (R u82 Z2586 82) 98),Z3998⟩,⟨Z1059,(R u39 Z1854 39),Z2932,Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
