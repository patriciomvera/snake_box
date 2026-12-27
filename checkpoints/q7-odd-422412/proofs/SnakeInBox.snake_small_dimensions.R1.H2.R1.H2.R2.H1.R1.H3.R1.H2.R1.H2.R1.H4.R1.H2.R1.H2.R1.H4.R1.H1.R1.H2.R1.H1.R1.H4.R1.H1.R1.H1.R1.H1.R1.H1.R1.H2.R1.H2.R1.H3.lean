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
private def s2570095 : Store4 := (node (node (node (node (node (lf 155659) (lf 26941189316623) (lf 122610110881991) (lf 3522881)) (node (lf 385039) (lf 100617327796375) (lf 139103053652125) (lf 10469212176)) (node (lf 1269787) (lf 175926222979120) (lf 130307900154029) (lf 835619)) (node (lf 1417379) (lf 15906480269) (lf 139104060407996) (lf 15704342595))) (node (node (lf 10134560903) (lf 35737416622125) (lf 14564384981) (lf 3162451)) (node (lf 14161191059) (lf 4094124083) (lf 128658163130530) (lf 16241278992)) (node (lf 120409073868947) (lf 1745101) (lf 134706483716307) (lf 11677728814)) (node (lf 100617059360903) (lf 7583965201) (lf 3178761) (lf 14630568026))) (node (node (lf 1812045835) (lf 105564995961000) (lf 122610379350227) (lf 3514795)) (node (lf 1677910023) (lf 35738222026781) (lf 13282128667113555558440) (lf 133051108442136)) (node (lf 121508719730843) (lf 5973286921) (lf 9298262528114529304756) (lf 12214648886)) (node (lf 1044931881915957384) (lf 133605361361107) (lf 3490079) (lf 917605))) (node (node (lf 7453250302387237781643) (lf 1482805) (lf 53332555817037) (lf 3285391)) (node (lf 819738705199775878) (lf 139100906021021) (lf 131407411962027) (lf 138548935098396)) (node (lf 157231907782670) (lf 129206375243915) (lf 876603) (lf 138550948364346)) (node (lf 1417261) (lf 16443449557) (lf 3277107) (lf 1417261)))) (node (node (node (lf 1204359) (lf 1360113478899384334) (lf 999917878962176150) (lf 3227973)) (node (lf 95667109314694) (lf 12282282134) (lf 1135028616763637916) (lf 12214255632)) (node (lf 6107144219) (lf 12953551008) (lf 16040943791) (lf 917539)) (node (lf 1876137) (lf 183623811153990) (lf 3162371) (lf 119861129461846))) (node (node (lf 13355835527) (lf 35737416622097) (lf 14564384921) (lf 3424599)) (node (lf 12013756563) (lf 3959775259) (lf 860261) (lf 95667712540696)) (node (lf 1286173) (lf 1630279) (lf 134156727894226) (lf 128654538260526)) (node (lf 1384489) (lf 62128917192721) (lf 3457297) (lf 138553095848026))) (node (node (lf 2885902347) (lf 92487031319405306755432466) (lf 121510733439131) (lf 3309923)) (node (lf 3691175955) (lf 35738221912093) (lf 1925227) (lf 100066027552796)) (node (lf 121508719730837) (lf 13490512009) (lf 1999064) (lf 138550679928886)) (node (lf 102816082665643) (lf 133605361344659) (lf 3227941) (lf 16912449637))) (node (node (lf 112711552966797) (lf 12685058227) (lf 68725987057749) (lf 3506545)) (node (lf 48929945346057) (lf 139101174472877) (lf 1071986469458690218) (lf 12215148598)) (node (lf 12886220956) (lf 1679437) (lf 8389501021) (lf 12885688384)) (node (lf 7315267629) (lf 16443416725) (lf 3473719) (lf 7315267629)))) (node (node (node (lf 1335443) (lf 131403519221927) (lf 1777753) (lf 3162443)) (node (lf 1204243) (lf 35737953558569) (lf 53332555800657) (lf 14362001424)) (node (lf 50029725442059) (lf 614467) (lf 1657386792527921200) (lf 16912449571)) (node (lf 1026919682631073954) (lf 1712209) (lf 3293443) (lf 14362132566))) (node (node (lf 7305658333200028598407) (lf 62126769446957) (lf 1794139) (lf 3211609)) (node (lf 29139004497941) (lf 102816351084699) (lf 1941733) (lf 10201096216)) (node (lf 51131384569877) (lf 6912794631) (lf 2007157) (lf 102266795671606)) (node (lf 7046897705) (lf 50033618231379) (lf 3244315) (lf 15704342624))) (node (node (lf 11476770955) (lf 133603213615283) (lf 120410684874907) (lf 3506535)) (node (lf 5838921751) (lf 106115557187765) (lf 7181262891) (lf 117658213859356)) (node (lf 8117414157133615939724) (lf 1663051) (lf 1024115) (lf 119859250413626)) (node (lf 129204227498123) (lf 1744981) (lf 3162411) (lf 16241279078))) (node (node (lf 3154255887) (lf 16443220149) (lf 68725987057693) (lf 3162491)) (node (lf 119307817394327) (lf 7084401006900703232156) (lf 1941613) (lf 12886237248)) (node (lf 417827) (lf 7315529805) (lf 14020088509751603462204) (lf 128655746220096)) (node (lf 12684992683) (lf 48934106488855) (lf 3211577) (lf 12684992683)))) (node (node (node (lf 1543626759) (lf 1071953480082866318) (lf 53332287332377) (lf 3440975)) (node (lf 5570256915) (lf 35737953443865) (lf 193520556802128) (lf 1875984)) (node (lf 120407060603027) (lf 11953940565911115726914) (lf 7718330451) (lf 105564793733166)) (node (lf 56628003266567) (lf 6510223433) (lf 3482023) (lf 138552827412566))) (node (node (lf 110512261243017) (lf 106114751783085) (lf 6241869851) (lf 3375457)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 1612345848116068390) (lf 15369175064)) (node (lf 88521223397525) (lf 5436416071) (lf 139104664576213) (lf 119858981978166)) (node (lf 15637749927) (lf 63227757748243) (lf 3359007) (lf 835685))) (node (node (lf 13624270987) (lf 133603213598867) (lf 990912328639266970) (lf 3342697)) (node (lf 118207768879239) (lf 103916399665309) (lf 130307900334283) (lf 10469818396)) (node (lf 157231907782670) (lf 6107521035) (lf 942187) (lf 12483084346)) (node (lf 129205167022219) (lf 14564368595) (lf 3457327) (lf 138554169589866))) (node (node (lf 3154239499) (lf 1396146674501828646) (lf 139103053766861) (lf 3391869)) (node (lf 972865490711134356) (lf 1581121) (lf 110016382146554406048989228) (lf 14630469667)) (node (lf 1466531) (lf 15906480331) (lf 139104127525053) (lf 14362001475)) (node (lf 15906250925) (lf 1540278906820018198) (lf 3375425) (lf 15906250925))))) (node (node (node (node (lf 286739) (lf 11142049619144025096206) (lf 122610110881943) (lf 3547567)) (node (lf 9597698182) (lf 12282380454) (lf 1135028616763703500) (lf 286736)) (node (lf 1946378259) (lf 106115557105825) (lf 139104127393965) (lf 1335398)) (node (lf 1482915) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 917571))) (node (node (lf 11208302727) (lf 62125695688749) (lf 119311441764505) (lf 3277139)) (node (lf 10403111059) (lf 4094124075) (lf 133056209641634) (lf 16912449552)) (node (lf 120409073868939) (lf 1876173) (lf 134706483716275) (lf 11677769774)) (node (lf 783718705347707014) (lf 62128917192781) (lf 3260681) (lf 128657491050586))) (node (node (lf 1812062219) (lf 105564995944616) (lf 122610379350219) (lf 3539297)) (node (lf 3691192343) (lf 68723839311931) (lf 13282160193960214593576) (lf 138548666662936)) (node (lf 103914654638229) (lf 7047028745) (lf 16443580633) (lf 128655075131446)) (node (lf 1400875) (lf 133605361377491) (lf 3522847) (lf 1876080))) (node (node (lf 95118293049483) (lf 3825639475) (lf 68725987057755) (lf 3375473)) (node (lf 963853893275631750) (lf 106115557138589) (lf 131407411765419) (lf 11677319203)) (node (lf 106113677893785) (lf 129207314768011) (lf 745531) (lf 12885450816)) (node (lf 3288703019) (lf 14564368533) (lf 3309875) (lf 3288703019)))) (node (node (node (lf 1335431) (lf 1360112928808026126) (lf 972895731106496662) (lf 3260741)) (node (lf 44533509398543) (lf 100617260679318) (lf 1135028616360984732) (lf 12482723856)) (node (lf 32437539397651) (lf 106115489988768) (lf 16040935598) (lf 1335408)) (node (lf 1482925) (lf 183623811153934) (lf 3187075) (lf 14362083414))) (node (node (lf 11208417415) (lf 62126769446959) (lf 14564368537) (lf 3473751)) (node (lf 14161240211) (lf 103916399648939) (lf 893029) (lf 100065759117336)) (node (lf 33537051025421) (lf 5839069255) (lf 134156727894194) (lf 11677859886)) (node (lf 3825541159) (lf 1712332) (lf 3490065) (lf 827488))) (node (node (lf 5033385995) (lf 102816619602099) (lf 121510733373595) (lf 3359079)) (node (lf 5838659603) (lf 68723839311917) (lf 7315742795) (lf 102265050841116)) (node (lf 6936696433977169445004) (lf 15638143177) (lf 16376463576) (lf 105565599039546)) (node (lf 129204361732267) (lf 981902380739747986) (lf 3260709) (lf 16913309820))) (node (node (lf 112161729912970) (lf 12148170901) (lf 53332555767837) (lf 3539313)) (node (lf 10330573028832560988180) (lf 139101174472861) (lf 1071986469458493610) (lf 12482723875)) (node (lf 1335331) (lf 5436448843) (lf 8389500989) (lf 12885729344)) (node (lf 4094009357) (lf 9003002018649834406036) (lf 3506487) (lf 4094009357)))) (node (node (node (lf 89070240874630) (lf 96218744414351) (lf 53332287348821) (lf 3244363)) (node (lf 1812127763) (lf 35737953558553) (lf 1585320401323098192) (lf 14630469648)) (node (lf 6107389979) (lf 680003) (lf 1657386792527724592) (lf 16912769148)) (node (lf 1368103) (lf 6510223437) (lf 3326211) (lf 128657222615126))) (node (node (lf 9740205152083657170950) (lf 35737416572945) (lf 6241869907) (lf 3277145)) (node (lf 86321931657363) (lf 103366643826858) (lf 2007269) (lf 117657945423896)) (node (lf 51131384569869) (lf 118210990497927) (lf 16980549875) (lf 105565330604086)) (node (lf 7046766601) (lf 63227757764691) (lf 3326235) (lf 917600))) (node (node (lf 13624254603) (lf 102816619585683) (lf 999920078253867210) (lf 3539303)) (node (lf 100615582834835) (lf 106115557187757) (lf 131407546245347) (lf 119857237147676)) (node (lf 8117414155484147122316) (lf 6107537483) (lf 1024107) (lf 12483035194)) (node (lf 102816082649227) (lf 5973385299) (lf 3244331) (lf 16912449638))) (node (node (lf 139279) (lf 1098981675319574676) (lf 105181121517887267174711324) (lf 3187075)) (node (lf 119307817394325) (lf 9298023808194401697964) (lf 68727060930667) (lf 1335363)) (node (lf 811043) (lf 7315628109) (lf 139104664527069) (lf 12885819456)) (node (lf 11611234445) (lf 1540279456911474758) (lf 3277113) (lf 11611234445)))) (node (node (node (lf 2617368583) (lf 1071953480082833550) (lf 53332287234073) (lf 3457359)) (node (lf 5570453523) (lf 11511025036863824265240) (lf 193520556769360) (lf 835600)) (node (lf 102814874558603) (lf 1679561) (lf 7718330419) (lf 11677491246)) (node (lf 56628540137479) (lf 5436416017) (lf 3514795) (lf 14630518874))) (node (node (lf 109962438189190) (lf 106114751783081) (lf 6107586635) (lf 3440993)) (node (lf 954862087519248530) (lf 102816283967642) (lf 1612345298024710182) (lf 10201382936)) (node (lf 103914654638235) (lf 5973286983) (lf 139104664576181) (lf 12214599734)) (node (lf 11879653513) (lf 102158438020455122562727954) (lf 3408159) (lf 1876070))) (node (node (lf 11476885643) (lf 6863008549520194945170) (lf 999919527894007962) (lf 3178861)) (node (lf 118209782161559) (lf 139100906021045) (lf 130307900334251) (lf 128653330300956)) (node (lf 19193348118) (lf 99740291233316286277107722) (lf 942171) (lf 128655343566906)) (node (lf 6862972516324592599178) (lf 14832804051) (lf 3506479) (lf 16241279088))) (node (node (lf 3154239495) (lf 1396146674501828630) (lf 121510733389981) (lf 3416479)) (node (lf 972861642219094152) (lf 35738222010417) (lf 110016824868412175078228012) (lf 14631067738)) (node (lf 1859747) (lf 13758980237) (lf 139104597410012) (lf 14630469699)) (node (lf 15906349229) (lf 122610110882003) (lf 3408193) (lf 15906349229))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899417126) (lf 999917878962176198) (lf 3178821)) (node (lf 11678113930) (lf 12282380438) (lf 995415378645057692) (lf 1335312)) (node (lf 1946378251) (lf 106115489988768) (lf 1067481769849749676) (lf 15704342563)) (node (lf 1417385) (lf 5436432455) (lf 1958111) (lf 16241279043))) (node (node (lf 10134610055) (lf 35737416622121) (lf 14564384969) (lf 3342675)) (node (lf 12013723795) (lf 4094124059) (lf 1089999767986790562) (lf 85772107743256)) (node (lf 837755303000948874) (lf 1876181) (lf 134706483585203) (lf 15369355310)) (node (lf 819747502366670982) (lf 53331750395921) (lf 3293449) (lf 14630649946))) (node (node (lf 2885804043) (lf 1466419) (lf 122610379350171) (lf 3162467)) (node (lf 5838675991) (lf 35738221977629) (lf 15638012073) (lf 10940022812)) (node (lf 121506840682645) (lf 14564270279) (lf 16376463576) (lf 12214730806)) (node (lf 58827831894059) (lf 120410953375891) (lf 3178789) (lf 16241279077))) (node (node (lf 112710479093899) (lf 4094107701) (lf 53332555816989) (lf 3457393)) (node (lf 963870385950048390) (lf 139101174472885) (lf 129207851638955) (lf 11678277678)) (node (lf 10805805208) (lf 119860459298954) (lf 13946297028757492023354) (lf 117660629778496)) (node (lf 4094009387) (lf 16443482325) (lf 3359031) (lf 4094009387)))) (node (node (node (lf 1204363) (lf 97318524510375) (lf 999917878962077846) (lf 3293509)) (node (lf 10035389090457605750796) (lf 35737953558581) (lf 14967070935) (lf 12885426192)) (node (lf 50029725442067) (lf 12953452704) (lf 62129722499121) (lf 16241279011)) (node (lf 1876141) (lf 183623811121166) (lf 3227907) (lf 14362124374))) (node (node (lf 13355901063) (lf 62125695688721) (lf 14564270233) (lf 3490135)) (node (lf 14161436819) (lf 103916399648923) (lf 1876195) (lf 102264782405656)) (node (lf 51129237069837) (lf 6912925767) (lf 134156727763122) (lf 133052584837166)) (node (lf 3825606697) (lf 1712328) (lf 3522833) (lf 1876064))) (node (node (lf 9597722763) (lf 133602945179827) (lf 122610245066907) (lf 3424615)) (node (lf 3691175943) (lf 68723839311901) (lf 59930564976683) (lf 105563585773596)) (node (lf 8117288054694580748428) (lf 14564270217) (lf 1900760) (lf 12482797626)) (node (lf 102815948431499) (lf 1089988771796639890) (lf 3309861) (lf 15704342630))) (node (node (lf 1171471) (lf 16443154611) (lf 68725987057741) (lf 3252619)) (node (lf 88520954929301) (lf 139100905971869) (lf 1062978719843958954) (lf 12483584058)) (node (lf 319523) (lf 6241755211) (lf 8389369917) (lf 15369502784)) (node (lf 7315365933) (lf 1761367) (lf 3522871) (lf 7315365933)))) (node (node (node (lf 1543577607) (lf 792729753094504590) (lf 53332287348809) (lf 3342667)) (node (lf 5570224147) (lf 31339772715033) (lf 1585320401323098192) (lf 786448)) (node (lf 85232590957988797898440714) (lf 811075) (lf 1657386792259289136) (lf 100067235512366)) (node (lf 56628003282983) (lf 7583965261) (lf 3350935) (lf 14362214486))) (node (node (lf 92919001325703) (lf 62126769446953) (lf 6241869899) (lf 3244381)) (node (lf 99516339658901) (lf 103366643826842) (lf 1612345848116297798) (lf 119856968712216)) (node (lf 10478164998020038606868) (lf 13423403142) (lf 16443662549) (lf 12214362166)) (node (lf 11879653543) (lf 47834460741651) (lf 3391773) (lf 16241279072))) (node (node (lf 10403045515) (lf 133603213631667) (lf 999920078253867162) (lf 3228009)) (node (lf 118207768879251) (lf 106115557187741) (lf 131407546245323) (lf 10469769244)) (node (lf 8117414157133615890572) (lf 7181279307) (lf 1024091) (lf 12483076154)) (node (lf 129205167055019) (lf 6241853525) (lf 3359023) (lf 15704391786))) (node (node (lf 3154255887) (lf 1499191) (lf 139103053766869) (lf 3219847)) (node (lf 119307817394313) (lf 9298010295745849426076) (lf 68727060930637) (lf 14362001443)) (node (lf 1368227) (lf 6241755149) (lf 139104664527037) (lf 133053792796736)) (node (lf 15906218155) (lf 1540279456911474710) (lf 3277117) (lf 15906218155)))) (node (node (node (lf 4764852231) (lf 1071952929991475342) (lf 12691760790363645214744) (lf 3490127)) (node (lf 10134659219) (lf 11511056563710483300376) (lf 1859683) (lf 15704342544)) (node (lf 120407060603019) (lf 1745097) (lf 7718199347) (lf 117659421818926)) (node (lf 100617059377319) (lf 7584096337) (lf 3547567) (lf 14630559834))) (node (node (lf 1138699) (lf 97318457409704) (lf 6107586587) (lf 3473761)) (node (lf 1237015) (lf 1548349) (lf 1908841) (lf 128653061865496)) (node (lf 121506840682651) (lf 7047028807) (lf 16980549845) (lf 12214640694)) (node (lf 15637815465) (lf 120410953392339) (lf 3440927) (lf 15704342629))) (node (node (lf 13624369291) (lf 8929043885775664726162) (lf 1810525) (lf 3244397)) (node (lf 118209782145171) (lf 103916399599773) (lf 130307900137643) (lf 10469900316)) (node (lf 19193348110) (lf 129207314784459) (lf 942139) (lf 12483166266)) (node (lf 8633859947400709554314) (lf 16443416787) (lf 3522863) (lf 16912449648))) (node (node (lf 122887) (lf 1396146674501730326) (lf 139103053766813) (lf 3383707)) (node (lf 972865490711134344) (lf 175926223011896) (lf 139104127639757) (lf 1335392)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 139104597409980) (lf 786499)) (node (lf 15906218125) (lf 119311441748167) (lf 3473729) (lf 15906218125))))) (node (node (node (node (lf 1138823) (lf 1360113478899417102) (lf 8191327264458147414166) (lf 3195205)) (node (lf 11678113926) (lf 100617260679318) (lf 1135028616763703452) (lf 11677319184)) (node (lf 3959660571) (lf 12953551024) (lf 1135037413527748780) (lf 15704809578)) (node (lf 1482921) (lf 5436399631) (lf 1949918) (lf 16912449603))) (node (node (lf 11208351879) (lf 62125695688745) (lf 119311441666201) (lf 3359063)) (node (lf 14161207443) (lf 3959840795) (lf 827491) (lf 10939990040)) (node (lf 981870491076804746) (lf 125358554317000) (lf 133605898215603) (lf 11677777966)) (node (lf 819750800901554310) (lf 62128917192777) (lf 3326217) (lf 133055537627226))) (node (node (lf 5033287691) (lf 63225878470707) (lf 121510733439179) (lf 3228003)) (node (lf 47832447000599) (lf 68723839311925) (lf 128108407095464) (lf 95667980976156)) (node (lf 121508719763613) (lf 15638012103) (lf 1999080) (lf 133053121708086)) (node (lf 90068884532266470469812234) (lf 133605092909203) (lf 3195173) (lf 16242221170))) (node (node (lf 112711552835723) (lf 3825639445) (lf 68725718605853) (lf 3482023)) (node (lf 1253401) (lf 106115557073053) (lf 1071986469458690250) (lf 12214255651)) (node (lf 105563922071704) (lf 128656552321162) (lf 2072701) (lf 119859653066816)) (node (lf 7315234859) (lf 14832803989) (lf 3424567) (lf 7315234859)))) (node (node (node (lf 1335435) (lf 131403519221931) (lf 999917328870719638) (lf 3342661)) (node (lf 10035389090457605750792) (lf 31339772813337) (lf 14967062742) (lf 548880)) (node (lf 32437539397643) (lf 581699) (lf 1657386792527921232) (lf 16241680498)) (node (lf 1876149) (lf 183623408467982) (lf 3285391) (lf 15369683030))) (node (node (lf 13356032135) (lf 35737416605713) (lf 977398781112287384) (lf 3539287)) (node (lf 15944596496403) (lf 103916399583387) (lf 1908965) (lf 105563317338136)) (node (lf 51131384569883) (lf 5839052807) (lf 133605831098546) (lf 138550143057966)) (node (lf 3825541129) (lf 1728595) (lf 3424537) (lf 835680))) (node (node (lf 10403029131) (lf 102816485367955) (lf 122610245001371) (lf 3457383)) (node (lf 5838659591) (lf 95509714816837451367415836) (lf 7181459531) (lf 10469531676)) (node (lf 8117414157133615939732) (lf 15638012041) (lf 16376463576) (lf 117660227125306)) (node (lf 129205167038635) (lf 1089990970819895442) (lf 3326245) (lf 917606))) (node (node (lf 1140973579) (lf 12685058197) (lf 53332555702301) (lf 3449251)) (node (lf 119307280507029) (lf 139100905906333) (lf 1071985919098699946) (lf 12885426211)) (node (lf 352291) (lf 7315497035) (lf 68726792364093) (lf 12885737536)) (node (lf 11879686315) (lf 48934106587159) (lf 3178809) (lf 11879686315)))) (node (node (node (lf 4764803079) (lf 1071953480082866342) (lf 53332287348761) (lf 3359055)) (node (lf 3422773267) (lf 35737953542169) (lf 193520556802136) (lf 827408)) (node (lf 102814874558611) (lf 696397) (lf 1990771) (lf 102266258800686)) (node (lf 56628540203047) (lf 5436448785) (lf 3449251) (lf 133055269191766))) (node (node (lf 110511187370119) (lf 62126769446929) (lf 51133398212635) (lf 3318163)) (node (lf 117108525703317) (lf 103366643761306) (lf 1612345848116297766) (lf 10201333784)) (node (lf 10478164998020038606860) (lf 1646665) (lf 16443662517) (lf 117659958689846)) (node (lf 11342766217) (lf 50033618214931) (lf 3522845) (lf 16912449632))) (node (node (lf 11476787339) (lf 133602945163411) (lf 999920078253801626) (lf 3309929)) (node (lf 100615582834823) (lf 139101174472891) (lf 131407546245291) (lf 15369207836)) (node (lf 1812127759) (lf 7181393995) (lf 1024059) (lf 15369453626)) (node (lf 129204361715851) (lf 5973385237) (lf 3440943) (lf 133056611369066))) (node (node (lf 122891) (lf 31339772698647) (lf 121510733455517) (lf 3375485)) (node (lf 720660063086346376) (lf 9298023808193998979228) (lf 68727060930605) (lf 14362632278)) (node (lf 1400995) (lf 14832738507) (lf 139104664395965) (lf 138551351017536)) (node (lf 12685025453) (lf 1540279456911376406) (lf 3350935) (lf 12685025453)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 12691792317210304249880) (lf 3539279)) (node (lf 12013707411) (lf 1531963) (lf 106994141370980030466244642) (lf 917520)) (node (lf 120409073885339) (lf 1876169) (lf 63228563054643) (lf 119858445107246)) (node (lf 100616656707719) (lf 6510223377) (lf 3383707) (lf 15369715802))) (node (node (lf 1006739467) (lf 105564995961004) (lf 6107521051) (lf 3490145)) (node (lf 1677910035) (lf 35738222026805) (lf 62129454243913) (lf 10201464856)) (node (lf 103914386186389) (lf 7047159881) (lf 16980549813) (lf 15369420854)) (node (lf 15637749897) (lf 133605092925651) (lf 3473695) (lf 15705350250))) (node (node (lf 13624500363) (lf 8929061900174174208146) (lf 53332555817045) (lf 3309933)) (node (lf 118209782145159) (lf 139100906021037) (lf 131407411962059) (lf 133051376877596)) (node (lf 19193315342) (lf 120410282221707) (lf 876635) (lf 133053390143546)) (node (lf 8633913990596238000266) (lf 14832836821) (lf 3227955) (lf 138554706460786))) (node (node (lf 3154239495) (lf 1396146124410372118) (lf 139103053717661) (lf 10200743952)) (node (lf 972865490711117960) (lf 175926223011888) (lf 139104127639725) (lf 1335397)) (node (lf 1384611) (lf 14832738445) (lf 139104597278908) (lf 835651)) (node (lf 1433647) (lf 119311441748119) (lf 3506497) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8634a822d0e41 0x1c623f1c4ab09f5 0x1a323f2c22d046e 0x1f963f286870456) (w 0x12d23f3c39d0711 0x12da3f4c30f062a 0x81a3f5c16d02e6 0x19f432547ed80e2)) (q (w 0x1fc633e85b88fdf 0x19bc2eb47f38bf2 0x17e23fbc64d0feb 0x167430047f98cfa) (w 0x193433785bc8c03 0xc042cd85fe8ff7 0x109c19347fd8b82 0x200633e85d48fff))) (q (q (w 0x57c401c7f10c71 0x201e33e8638900b 0x1752404c5990c9d 0x19f433147f98ff2) (w 0x34c12b82849017 0x203e2ce85c2901b 0x19b432e481182ba 0x13ee18c84fb0c12)) (q (w 0x19a42d5c6410b55 0x20560ea821c9027 0xada40bc1970409 0x81c08088198386) (w 0x167c2dc85d502ba 0x16e612a82848b3f 0x175606b81a10511 0xc0240dc8010cc5)))) (q (q (q (w 0x119436e481d8456 0x199c2df481f8f4a 0x34c14248218bb2 0x209606c840c9047) (w 0x209e2af85610ea1 0x4a414c11302b9 0x68a415c17904b2 0x202c325482d805e)) (q (w 0x86402c84ea905f 0x20ce410815c9063 0x15f241ac0c302bd 0x54241bc1f103ea) (w 0x10a42a6483985d6 0x20f6299852c9077 0x20fe17f87f302bd 0x21063bb82d50ec1))) (q (q (w 0x210417582e10e95 0x210e37b80129083 0x17fc422c6410c7d 0x186a424c499108f) (w 0x10b407f461b8cce 0x1876320861c9097 0x165c2f3484d8bb6 0x21464018498909f)) (q (w 0x474009415982b2 0x15543b048538232 0xb843db48558ea2 0x214c3a848578ea6) (w 0x1bec00948538dda 0x47c08b811b0df7 0x212417f485390a6 0x216638980129093))))) (q (q (q (q (w 0x4a378c6f10025 0x1bb400946fd8dfa 0xc642ca860e8ddb 0x108c3ff485b8b9e) (w 0x1ffe1e184048847 0x8242ecc5990bb1 0x19f42f2485d8bfa 0x9f442fc5f90bcb)) (q (w 0x18c433a860690c3 0x166c2f548638632 0x219e2e0827d10cb 0x21a625884b30af5) (w 0x16f4314c66f0c51 0x189a436c3f710d7 0x213c2de486f8cfa 0x14542ce866a90e3))) (q (q (w 0x1704432827e90e7 0x1ba6374801290cb 0xc2a2cec59d0bb9 0x11e4193430b8472) (w 0x21de437863890eb 0x170233cc67b0cf1 0x10a42a4459b8b36 0x21e60dc81908b83)) (q (w 0x5f42f886750b8d 0xb4411d81908b8f 0x1d3c3c786f70e3a 0x163c2f045f183ee) (w 0x6422c7c5cb0492 0xc622f0c78f0dee 0x12cc2be46f78c0a 0x1c4c0c8487b8962)))) (q (q (q (w 0x16542e747138f96 0x99c307859582fa 0x15410e42678632 0x21f629985488b9f) (w 0xb4c18381ef0565 0x12cc29b887890ff 0x21e60ba85490a9a 0xaca440c2d70569)) (q (w 0x18e2441c2b500b6 0x221e10488859002 0x211c17f48898932 0x1c840e986fc9117) (w 0x223e1e28408911b 0x13aa448c1d5042d 0x14cc295489383aa 0x225e28a86be912b))) (q (q (w 0x185a44cc85d05fd 0x227631c889b8cfa 0x228624c889f871a 0x16fa451c64d0971) (w 0x229e1c688a58c36 0x18aa2cbc5971145 0x1fd42f348a39012 0xf9c0a480ba8bcf)) (q (w 0x21b40af426f84de 0x1d6c2b187a287cf 0x19bc30c47f5904e 0xb0c16086e0904f) (w 0x1b7c160875e9153 0x1ff63fe815e9157 0xa6a456c8a702bd 0x173c15b45c78b8e)))))) (q (q (q (q (q (w 0x4a2e7c58503a6 0x9ac05d48af8dca 0x1b54084879a9163 0x12b425985289167) (w 0x824410815e916b 0x68e0ba81a2916f 0x22e63ac81070db1 0x22ee168824b0565)) (q (w 0x22f625784b30a8d 0x22fe06982530509 0x1292460c5990cc9 0x1e6a252c05d09d6) (w 0x119e36a87b708ce 0x230e0f881fb09d5 0x592462c2290601 0x65c3d048c7823e))) (q (q (w 0x108c20348c98e72 0x232e12282b2880f 0x16222f3c5e70415 0x142e288cd8ce6) (w 0xf8c05d48cf82fa 0x234e2fc82fe91a3 0x235610387f905fd 0x16262c585890009)) (q (w 0x12ea2c5c2bd1031 0x12b425148d7832e 0x16642f444a382f6 0x16c02e84ee91b3) (w 0x15c02c84ee91b7 0x202e405861691bb 0x12122ccc5990bf9 0x166433248df87ca)))) (q (q (q (w 0x199603682068b33 0x114c43ac47510e9 0x4841e2845a91c3 0xbf442f827a91c7) (w 0x239e038869491cb 0x15ea474c12108a9 0x862475c58104e2 0x862476c1f103ee)) (q (w 0x236432748ef836a 0x23c61ee83cc91b3 0x81a479c4f10b01 0x19cc310481b9036) (w 0x184633986108c43 0x70247ac2d70afd 0x1a7a47bc349068e 0x8ac47cc72b0452))) (q (q (w 0x1f9447c48fb83fe 0x23f61e1845a91f3 0x193247fc4f30a25 0xbc20749018cde) (w 0xf7c19349038056 0x241e1bc8366920b 0xbc2484c05d06cd 0x61411f490b84d2)) (q (w 0x236413e423f8482 0x12f42a642418972 0x24360de854c91b3 0x1772487c5d9040d) (w 0x1a9c00945dd90e6 0x21ce427827a8d4f 0xc6400288cd0c09 0x244628484a0919b))))) (q (q (q (q (w 0xa2a0bfc17f0025 0x95415d491384aa 0x245e16982b6922b 0xc2242dc85b02f9) (w 0x1aa248cc30d03ee 0x151248dc7150526 0x9c417b491d898a 0x12b4250491f8aee)) (q (w 0x222e44584968943 0x121e24383210911 0x19a2244c3a90935 0xf0c20449218c82) (w 0x11e41ae84569247 0x108e2118824924b 0x125a412c3e50a51 0x10942a24927882e))) (q (q (w 0xd142044929898a 0x1c4344492b881e 0x1cba497c715125b 0x163c0be49318afe) (w 0x56c43583f48b1f 0x24d640184969267 0x40422e893782b6 0xf0c24688fd08a6)) (q (w 0x116c1bb84549273 0x24f6062815a9277 0x15ea49fc2550a5d 0x2424229494183f6) (w 0x21c40af490988aa 0xb3417e494384f6 0x251e43b849a928b 0x44c0ad494987ee)))) (q (q (q (w 0x25360b183089297 0xec61db83b11199 0x253e13682710565 0x5744a8c8030935) (w 0x2556039839f12a7 0x21b24abc10702b5 0x256649e80c5082e 0x139a477c8ef0439)) (q (w 0x248431f495b89fa 0x257612a852a9243 0x257e25f83a70a1d 0x126c4b0c89d0711) (w 0x21c6438827a92c7 0x189c0ad843d07e9 0x18e4301867d0b86 0x170e068843d8c86))) (q (q (w 0x25961fa886b02bd 0x15224b3c95102b5 0x143a4b4c5350842 0x21b40ad496b873a) (w 0x24524b6c0d110db 0xe74395496f83b2 0x192424f84b492e3 0x25d629a852892e7)) (q (w 0x158c38b497789b2 0x1cbc17086c692f3 0x118c498846308ca 0x25ee218848e9263) (w 0x1c7c22c810112b1 0x1c74196872112f6 0x152421583df0d52 0x25f6393853512d2))))))) (q (q (q (q (q (q (w 0x24c24bfc19f0511 0x170c24b493188ba 0x260616a894c8b87 0xe4c307c60f0631) (w 0x2616080815a9307 0x25f24c3c2eb1299 0x1274277497d92ee 0x25e449885c29313)) (q (w 0x24c621084048b87 0x170c4c5c4110a91 0x25e22e1c7150a6a 0x1c842e1897984aa) (w 0x263629a85c38a5a 0x263e287882f0969 0x20aa316c6410c59 0x263438e499183b2))) (q (q (w 0x25f438f83351262 0x263619a84049263 0x48c4c9c5570e2d 0x14b437280a90026) (w 0x114c23a83e50e5e 0x25dc4be893108b6 0x17b630185ec9263 0x2656202802d0811)) (q (w 0x25e429649978842 0x266e2aa871e9333 0x14e44cb85c30e39 0x266c397897d1262) (w 0x34413d45c38e3e 0x265e1f285489263 0x170c4be845307be 0x199c31545c392ee)))) (q (q (q (w 0x2484249497787ee 0xac40ed497d8a1e 0x1f9c405850e9337 0x17b413f499d873a) (w 0x2686208854c933f 0x26544c649a3897a 0x26961ce8512931b 0x13f44d3c5550e5d)) (q (w 0x1c942e183271353 0xa1401581a29357 0x25dc32749ad8506 0x2f425d84110c9f) (w 0xa0c142819310f2 0x13bc02d899a92ef 0x47c363499b8a5e 0x4040688966935f))) (q (q (w 0x1c5412a89929363 0x148c2a484111362 0x263a4d9c71d0e42 0x10442a6898f897a) (w 0x26cc4bb87151362 0xcb41ce899b093a 0x1614246871d0e42 0x26ac38f845308b2)) (q (w 0xdf41bc84f10dca 0x13f4397872b0a02 0x1c942e183270e4e 0x266e1ee85488b87) (w 0x1c944d4832707b2 0x251c1f949a98b86 0x127c4c74947873a 0x183431b86490a9a))))) (q (q (q (q (w 0x104420a84130632 0x1c6c1ce832d128e 0x132428b87230dc6 0x1c9c2e183af09e2) (w 0xf0419383690e56 0x1c7c1e1871d0e4a 0x170e39085c31352 0x18124a3c0d102b5)) (q (w 0x181618c86450ce6 0x26a631d862907e9 0x14aa4d5c0a70509 0xc624d8c537049a) (w 0x105420986098c12 0x14cc4d349b38cda 0x246c17e49b58a52 0x1b9412d82d70e32))) (q (q (w 0x17fc4bc8269057a 0x1174249863f0c82 0x14cc2bd852d0afa 0xe742e185550e5e) (w 0x263421484110e56 0x259c089871692f3 0x2f405280a30576 0x25e40048335081e)) (q (w 0x13844c6839d0822 0x15ea4bcc9b50e56 0x25e42c349b58a66 0x103c05e893892f3) (w 0x26de4c68411066a 0x2f406189130e29 0x155c48187171272 0x1aa44c68411136e)))) (q (q (q (w 0x21d4397898d0852 0x25e438f835d08a6 0x24e63908725064e 0x25e633e86390931) (w 0x42435480c312cd 0x152436384110852 0x1cbc29989b50902 0x14cc4cc46c78aaa)) (q (w 0x1b1c38a85550e5e 0x1234390871f073a 0x1c9419385c31272 0x21444c246c78e56) (w 0x11741ce80d11273 0x1c7c49d835d08a6 0x1cac39283270aaa 0x1b1c39087150e3a))) (q (q (w 0x1f9c21d83f29333 0x18e433e86170c4e 0x1c84196839d0926 0x117443a84110e3e) (w 0x1cbc29989b50a92 0x1b1c38e87251332 0x10ee39385c30e56 0x164425f863712e5)) (q (w 0xedc00c80050762 0xe341f983f706b2 0x194430b86270fce 0x18fc31c86410cfa) (w 0xec61ce832d0926 0xa121dbc1b9098d 0x4c4ac86a901ae 0x1c5c091812104aa)))))) (q (q (q (q (q (w 0x40438e86e50aae 0xcb439283271276 0x1b1c38e85550e3e 0x14b221dc43b0e4e) (w 0x1c82313c537049a 0xec4390443b8876 0x117443a84110e3e 0x1cbc29989b50a92)) (q (w 0x1b8c38d843b0c7f 0x1c9c26485170e46 0x1c74392832706d2 0x10ee2e1872b0d8e) (w 0x190621d86c712f5 0x1b961fb88770925 0x12f425a89790c95 0x1c9c37284110a9a))) (q (q (w 0x11c44d7845890ef 0x155c38b887708ba 0x1cac1ce871f01a2 0x25da43bc727065a) (w 0x1c544c98255039e 0x13ac24e832d10ee 0x1c7c1ae872109ce 0x1c7439283270c82)) (q (w 0x161439385c30d8e 0x1b1c38e863f0876 0x145c39186e30e36 0xda439385c30992) (w 0x10ee3958725064e 0x114a306c60d0631 0x240c144463f86ba 0x1b1e0f484fa8c83)))) (q (q (q (w 0xe2c43bc89d0931 0xe2a4bbc07312e7 0x10844c64979886a 0x19f430b87e692f7) (w 0x124c1d8863906a6 0xf7c4da872f08c6 0x1524196839d0822 0x1c8c371871b0e56)) (q (w 0x1c9c2e184c90a2e 0x10ac2a443b18a6a 0x1c841d8871c8c2f 0x114a1d8c43b12f6) (w 0x19f626f854907be 0x161a4bdc12308b5 0x14a41d8871f0cfa 0x15221d8c43b0a6a))) (q (q (w 0x1cbc4da867d87be 0x10ec29a85c30aaa 0x266606289489327 0x104421589af8d52) (w 0xcb43958549073a 0x123438e87210e4e 0x14d41d889930e3e 0x17c1b243b18876)) (q (w 0x193221dc4e909ce 0x201c325464d904e 0x201e30e838c8c97 0x1f9a413c2d50569) (w 0x40415d4993865a 0x26e6039815c936f 0xa0a4ddc2930601 0x5724dec2850056))))) (q (q (q (q (w 0x22c2453c073114e 0x5ec25048b1813e 0x97e0bc825e8943 0x15020d3c175034d) (w 0x5e412e45418966 0x76e0bb81da84bb 0x7720efc17703bd 0x5d40d241dd82ee)) (q (w 0x96e0bc825a834b 0x131a282c4b10a09 0x12c428344c7895e 0x23f624688fc8a0f) (w 0x244247cc2f911f1 0x5d4416491182f6 0xd6e188835a905b 0x13020e3c16f038d))) (q (q (w 0x12a426144c18952 0x9260b882488987 0xeea27cc4ab09f1 0x5cc24f43bb8626) (w 0x127e06b897e82e7 0x12252c17b0949 0x164c00245918b22 0x162c680048b27)) (q (w 0x5f22c6c5c502f9 0x172c0be45c58b92 0x5f62e6817c8b93 0xc622e5c6070631) (w 0x19c42b243198c16 0x16d633d85b48acb 0x16a22d7c66f0b5d 0x180c2d645a98cce)))) (q (q (q (w 0x16de30185b68b5b 0x17422e6c6730c89 0x19cc2b245d18ce6 0x172e33a85ca8acb) (w 0x177a301c66d0c8d 0x19b432a45df8cda 0x1633680048c0f 0x18222e2c66d0b89)) (q (w 0x19842d146098cda 0x172633085c88b47 0x169218cc6610631 0x18dc2c845a58c6e) (w 0x182e31b860c8b23 0x16ca2d3c5f70b4d 0x17dc2c945b38bee 0x5d60ba80128b27))) (q (q (w 0x4a0c1c1830025 0x5ac009417b82f6 0x5de0bb801282d7 0x4a0bcc1790025) (w 0x1bcc00941818302 0x183637f80128bef 0x4a31bc7030025 0x1c2c00946458e1e)) (q (w 0x195636280128c8f 0x4a330c7070025 0x2c0c840138d0a 0x3e00781908017) (w 0x5ca008c0110321 0x24420b9c4a7062a 0x16c2524191895a 0x199e45184b4894b)))))))) (q (q (q (q (q (q (q (w 0x5e2336c0230345 0x772337c00f0016 0xaec338c2b503e2 0x16662cc85128ce7) (w 0x251a2f1c5910bc5 0xf6c41246758212 0x14ac1ee852e8cf7 0x1b16452815c8d0b)) (q (w 0x7ec28246f3871e 0x32c2c946ff8afe 0x1652381c15f019e 0x230428947078596) (w 0x1c3e05383ca8e17 0xbfa412c0ad0795 0x2c45745998b32 0xe2a451c00f0022))) (q (q (w 0x1cc1d086c58d8a 0x25fe16b85809223 0x19c612a86711229 0x139a4dfc60105f9) (w 0xf742bf49c189e2 0x2716170857e9387 0x10324e3c1f50a0d 0x9c0ba49c9817a)) (q (w 0x195e30586569397 0x13e627c860b0cbd 0x1154051805d115d 0xef4204899508a6) (w 0xc240fb823c8cbf 0x14f42a449cd861a 0x1bfe37f857a939f 0x14f42bd49d18a7a)))) (q (q (q (w 0xebc1a8845293a7 0x26ae05689aa93ab 0x228a4ebc2450569 0x1f446648a38e4a) (w 0x11fc240832693b3 0x276e13682b488ff 0xcbc1fb8019071d 0x14e41df8528865f)) (q (w 0x11c00c85928a73 0xeea00cc38d0712 0x27761f983f7012a 0x2541dd80190c49) (w 0xc6204ac3f307ee 0xebc31183b1066e 0x1c6c39183f313ba 0x18d423949dd8e5a))) (q (q (w 0xb8c00744738c12 0xe24023835a8c13 0xdcc3634047871a 0x196231ac50f0a2a) (w 0x7c40ed46c78b2a 0x278601e858893bf 0x115a4f1c11d11f9 0x11624f2c12306c6)) (q (w 0x18524f3c12306c6 0xd441c549e98032 0xaec16f81dc93d7 0x27be16b82b693db) (w 0x222a4d4c9a9092d 0x1dc46649f18582 0xe2421a849293e7 0x18ac314861b0c76))))) (q (q (q (q (w 0x9a412e443587e6 0x27de15d82b713eb 0xada4fcc85102b5 0xf324fdc1d90236) (w 0xada4fec4570156 0x280616989ff839e 0x280e1ca84f50a1d 0x2ac502c36708ad)) (q (w 0x281e48483cd001a 0x2ea504c2550505 0x27607e80ff013a 0x11de23d8477064d) (w 0x139c277837d138d 0x283630886f69417 0xcb41b68a0f808e 0xf541ce8993082a))) (q (q (w 0x284e199840c9423 0xfe232bc6570981 0x27ca50ac3b90196 0xe3c1d983990726) (w 0xcbc50a83f30712 0x1084193432f865a 0x16c0ed4421884a 0x11a4209849293e7)) (q (w 0x28662158326942f 0x1dc4ec4a1b885a 0x2854197838f0826 0xcbe1c98399065a) (w 0x114a4ecc5410a91 0x236431a49fd93fa 0x126424d83d5082a 0x18d62b3871b0e46)))) (q (q (q (w 0x160450ec4fd064d 0x23c074815e943f 0x1874197838881d3 0x151a197c32d0c5a) (w 0xd744ad4a218a7e 0x13fc16f858092b7 0x14fc16d857e9447 0x19a431e8634944b)) (q (w 0x1c8c4c9832f0c36 0xcbe1ce86e30e36 0x27f4193858512b5 0xcbc2a68351098a) (w 0x1ca43968725139e 0x1cc343432f8e3a 0x128c197872a8c6b 0x288c51288a30e4e))) (q (q (w 0x1cbc38b87210e52 0x160415784ec865f 0x289e1ae892509fa 0x972514c48d0b0d) (w 0xacc515c2b70152 0x135c517c575145b 0x28ce262854c9463 0x197c5138a35864e)) (q (w 0x2894451832f091a 0x1ca425187251446 0x1cbc2ae87170ab2 0x1caa197c72d0aa2) (w 0xdbc2a684bd0a1e 0x1f42c98615008e 0xe241c68a1500ee 0x1c9c371871b065a)))))) (q (q (q (q (q (w 0x230431c886f1136 0x11744b884990c7a 0x2f431a815e8cbf 0x12342a68347081a) (w 0x190c407865f0e3a 0x117443a89710932 0x1c8438f8725065e 0x1cb42a8872f0ab2)) (q (w 0x256c2c28a26865f 0x1aa42168a190c6b 0xcb4395839d1332 0x1c9438e87270946) (w 0x128c31a465f8822 0x1c9432f84211147 0x266419687268cbf 0x10b421286a90e3a))) (q (q (w 0x104432f887512e2 0x1cbc38b8729065e 0x1c842a8855d0ab2 0xcbe38f872d0e4a) (w 0x270232fc4a309d9 0x12f425c4a1586a2 0x289e13885409433 0x28de27f82ef0b01)) (q (w 0xcba51cc39d0931 0x1c52197c72d0ab6 0xd1c2024a3b818e 0x14dc2a44a3d8762) (w 0x9540e782b2947f 0xf0c2468a3c9483 0x290e1e4852e947b 0x170c522c8751369)))) (q (q (q (w 0x248424c4a478e4a 0x292e25085289493 0x114a526c0c302b5 0x26d2527c37d06f2) (w 0x2f42074a5188f2 0x1234527842094a7 0xd1c4c64a4f8786 0x95415a4a55880a)) (q (w 0x29662a9872894af 0x1c7c1e184250762 0x26ba52dc32f0aaa 0x26be20883b1085a) (w 0x15a4023895f1419 0x264c2498a1706da 0x18a430d88c10c76 0x26bc1d783f30c56))) (q (q (w 0x1c8438d8723073a 0xcb426485550822 0x296c38e832f0e4e 0x14dc128852c8c77) (w 0x18ee31d872a92bf 0x29624d7ca170129 0x246a31dc72f0c76 0xb5c38c82fd0b72)) (q (w 0x190c30085630e2e 0xffc22e82bd092e 0xec44da857d0e3e 0x109421484fd148e) (w 0x104439087250842 0x246e197863b0a66 0x10b435482551475 0x1b941d783b10a5a))))) (q (q (q (q (w 0x158c21a87170866 0x25c4393832d0822 0xcbc31d85330e42 0x151a1d8c91b0e3a) (w 0x1c7c52384358696 0xcbc31d85330762 0x1aa628585868763 0x1c5e1d8855f0e51)) (q (w 0x246e2108a4f14a1 0x12d426787e70e55 0x186c4048547097a 0x14a41d783f30c56) (w 0x1c7439384a1065a 0x1ca438b871f1236 0x104431d85330762 0xec6390832f0e4a))) (q (q (w 0x11c1f983b513d1 0x13d444d886f13ba 0x124c372897d0c72 0xe7439486e30e36) (w 0x283c5248a0289eb 0x280c30281728c77 0x226c4808663096a 0x1054209863b0c32)) (q (w 0xe74393832d09ea 0x1cbc28b871b0e46 0x1c7c51e871d097a 0x28444d744f58e52) (w 0x19a444d886f108a 0x15a4196850f0cc6 0x1cac1ce84f50e4e 0x1c8c25e8a3d0e3a)))) (q (q (q (w 0x1c7c28b86e30e36 0x13d639785530e52 0x18161ce88770fcd 0x1c844d384f50a99) (w 0x121227ac32f0762 0x14cc4da857d05c2 0xec443e84f48c77 0x2094295432f865e)) (q (w 0xb4c18343b18a52 0x1b8e12a89ac89eb 0xc9a372c1bd098d 0x13fc2be47178a7a) (w 0x1c964e883268e47 0x1c9e43a89d3064d 0x1c0e0ae81050e05 0xc32394c9210a25))) (q (q (w 0xc74242472b82ca 0x8c411a85948e5f 0x25c6080815c904b 0x24124bec0d102bd) (w 0x48c4b749a786ee 0xf1c06e840892df 0xefe1df8974935f 0xaea4e8c26904b5)) (q (w 0x248424d49d384b2 0x1452501c50f13bb 0xea42448a119242 0x28ee29f8548942f) (w 0x250a51ec53f0afd 0x2b41e64a478186 0x293e0fc857c9493 0x151c528c3e10a81))))))) (q (q (q (q (q (q (w 0xea4394848894b3 0x61c0c5823c94b7 0x2e421383cc94bb 0xdec0354427864e) (w 0x298625e851494bf 0x298e01580a702e9 0x29962c685d1038d 0xada533c55f0e85)) (q (w 0xf5c1334a6983a6 0x29ae0e1820684cf 0xaea536c6430931 0x155c3984a6f83aa) (w 0x29ce3fc820694e3 0x29d611082250b19 0x29de110822502f9 0x29e615b82690575))) (q (q (w 0x1cfc008800f0dd1 0x29f608f82b694f7 0x14a253dc00b14f5 0xada53fc3e107b2) (w 0xf641e54a8183aa 0x2a16134857e9507 0x2a1e22b80ab08a5 0x1c3a1f3c0c507cd)) (q (w 0x944159470f87b2 0x13a41bc83649513 0x22741c54a8b89de 0x29ee39f8a7a951b) (w 0x290e374882b1485 0x2a3e12885370a55 0x2a4616982d114f5 0x2a4e15b80a90565)))) (q (q (q (w 0x57254ac639092d 0xdbc2874a978212 0x194430e83950712 0x1ed21cac7ef0cc6) (w 0x155c2a8875304aa 0xa4c21486b69533 0x2a7643a84549537 0x167454fc1930411)) (q (w 0x2a8e136825c9543 0x822552c59d040d 0x71440d45dd8bba 0xa4c472481b91fe) (w 0x7dc13482f691ff 0x2aa614082ba954f 0x5e2430c8610601 0x9b412d4aab814a))) (q (q (w 0xcd2556c52f0a52 0x103c2048aaf868a 0x14ba559c3c51563 0x9b42974ab58786) (w 0x233a55bc3c30a52 0x96c29748cf83ca 0x27da55bc3c3156e 0x5d410e4ab983a6)) (q (w 0xa4c4304abb82ee 0x2a6e54d873a90c3 0xadc15d82d104b9 0x2afe1be8506957b) (w 0xa12560c3a90d21 0xa240d1818704be 0x15f41be84849587 0x8ac4dd4ac58afe))))) (q (q (q (q (w 0x1fe63fc82049377 0x2b1e1a583470819 0x289a564c451081d 0xa45574acb8aee) (w 0x13b2566c40f0812 0x2b3e1ae845706fa 0xad2568c1fb0a0d 0xf6c22b49ed93da)) (q (w 0x1eba569c97b079a 0x270c54e4ad5832e 0x1e8a23ac31d08ea 0x2bc09a49c389d6) (w 0x14cc4ae40af821a 0x13b4155825a821b 0x15ec2be837704d2 0xaac2764ad789fa))) (q (q (w 0x2b662bd857d088e 0x2b456b8435064d 0x29fc299852b0a52 0x96c56c863a95b7) (w 0x29fc56d818f0962 0x14ac29480ad15ae 0xb7c2be463b8a66 0x18ec2a44ad789fe)) (q (w 0xde4277463b8a66 0xe844534ad989d2 0x161c1fd83b095b7 0x29fc29484e306ba) (w 0xcb41cf88ac95bb 0x1ecc34f87cf00ea 0xe7428a4adf8f2a 0x2b8e1d0851495c3)))) (q (q (q (w 0x20043318ae10d2a 0x20425e87e5040e 0x23f43ca4ae5865e 0x9fc2aa80d10f4a) (w 0x65c10585d7109e 0x2b943a287cf0fba 0x14ac122832f0102 0xac4155830715ba)) (q (w 0xc9c31d81c303aa 0x96c0de84af14fe 0x2b41a584c7030e 0x280a2ebc52b0a52) (w 0x15543d24a03873a 0x1e6a572c7dd15bb 0x2ba63db8ae78aaa 0x13c4575cae51406))) (q (q (w 0x2bbe2aa876695db 0x126a578cad50e75 0x2ba4546c39d151a 0xc4036841115ca) (w 0x13b41a8836102f2 0xec41ff83fd15da 0x12f4208863b159e 0x2b426381bf076e)) (q (w 0xc9c56c85850a56 0x12bc2948a7f0696 0x30c11587fc95db 0x1cec35b87691536) (w 0x13c42768351151a 0x1b41978ae515d6 0x27ec0b34af38822 0xff4579803102fe)))))) (q (q (q (q (q (w 0x18ec1d8842907fe 0x61c12d82ad14fe 0x59e2958529015a 0xb3411580d1107d) (w 0x1edc36a87690f16 0xfd21fec7b30e76 0x47c0b44af381a2 0x2b40c3825b02ce)) (q (w 0x2b64284852b0a52 0xff45018ade82cf 0x10bc07b8081017a 0x13b445884f10b86) (w 0x18ec1d8835d023e 0x59c56c85090822 0x61c12d82ad060e 0x175c576852b015a))) (q (q (w 0x131c1db81bf037a 0x12bc2948a7f064e 0x49a1fec4bd0696 0xddc1bd836102aa) (w 0x2e457584f109da 0x59c1fe84290786 0xedc25e84110c76 0x2bb41568307037e)) (q (w 0x14ac056818704b6 0xc9c2eb84c7037a 0x12bc2948a7f0696 0xd861ce849a82cf) (w 0x1ce41fec5550e91 0x1e842aa87d28b87 0x59e0b385468baf 0x2b7e3ae81070db9)))) (q (q (q (w 0x1ff2575c471092d 0x3444a14aed8186 0x2bde1ce838a95eb 0x2be63e7832d071d) (w 0xada0b3c1670a91 0x2bee56c84e915a2 0xcb44c985970c31 0xfcc28c84b48b2f)) (q (w 0x1466196886f0fde 0x1f1c007800b0c89 0x13c422e897e95fb 0x8ec11c800a95ff) (w 0x8ec11c866e9603 0x3c00586ec9607 0x5d410b4b058eae 0x2c1e007800b02ee))) (q (q (w 0x272a584c5851211 0x272e10c821700aa 0x272a582c0111609 0x445834b0b9526) (w 0x2c2e58582b6960f 0x2c3622483db079d 0x2c00780110de1 0x35c1454b0f8eda)) (q (w 0x7c415a4b118342 0x2b422d4b138576 0x1dbc1968764962b 0x2c6612e82b2962f) (w 0x141258dc2df1459 0x15fc2be8b1d86fa 0x2c8627f84e8963f 0x2c962848b238396))))) (q (q (q (q (w 0x2c9e0e488ed056d 0x2ca623184650dc1 0xe2a595c1910a55 0xf1c5584b2d9136) (w 0x116c49d8366965f 0x2cce2848a8a9663 0x2ca436984710f51 0x2cd6299857c9653)) (q (w 0x234607e88d101ed 0x15fc2be81d51639 0x2cde16d82b2963b 0x2052599c1d51665) (w 0x75427748158a12 0x119e59484669673 0x382594c2d10611 0x86a59dc409132a))) (q (q (w 0x2cf62c280250056 0x2cfe14482831556 0x151c2a4834b076d 0xc741db854c9683) (w 0x2d0e5a0854107c2 0x2d161b1811d08ad 0xeae1d5831b0759 0x9c44a7805b0569)) (q (w 0x148c25143ad84da 0x29f61708a7c968f 0xca5a4c2d7060d 0x126c1c68341002e) (w 0x15f200bc39f011e 0xa225a5c53f05b6 0x47c22a4b4d8806 0x2d462108a82969f)))) (q (q (q (w 0x16025a9c84d0411 0x2b412f4b5588ba 0x1af25abc26d0a4a 0x1ed25acc7b1082e) (w 0xc1a5adc6c1082e 0x85a5aec23905d2 0x29412f405780ae 0x161a5afc2890506)) (q (w 0x75c4184b618a12 0x15e02b821a9063 0x1604027838100d5 0x86a027c14f02aa) (w 0x15320aac1bd0372 0x15125b1c405068e 0x12cc19284af085e 0x11542334b65863e))) (q (q (w 0xcac32b4b6788ba 0x144a32bc4a9061e 0xe743a24b6991e6 0x2db608386c896d7) (w 0x10ba424c2c11091 0x1c3a5b7c31b0642 0xf94565470f87fe 0x2c360558b0c9597)) (q (w 0xeda52fc05314bd 0x12343ff43b7895e 0x224e28488928fff 0x1292337c0110cdd) (w 0x161455844a5895a 0x20c6284883096e3 0x26625b1c42516c5 0xc9423a4999882e))))))))) (q (q (q (q (q (q (q (q (w 0x2d0645e8b4088eb 0x2c225b9c0251599 0xcb432b4b098a12 0x21400380868caf) (w 0x21e23c8634810b 0x228a31ac00d1571 0x7d428248a388f2 0xe7c03a838c9573)) (q (w 0x1d5c5824b75865a 0x2dde1cf86a2960b 0x77a5bcc39f0d01 0x77e10b805703ea) (w 0x10ea5bdc32d0971 0x2dfe1918b7d8962 0x240d14b81895a 0xcb43e94b8384be))) (q (q (w 0x2e1e1cf869e970b 0xa225c4ca7f085d 0x17c0ed4b8b9682 0x13025c6c4e909ce) (w 0x6d45af44c18d8e 0x2e461388546971f 0x141a5c9c3a10d29 0x2aea5cac4e915b2)) (q (w 0x2c040078abb8022 0x2c2a5cbc2390476 0x28c0934b9983aa 0x2e7605180e09737) (w 0x2c1e16982d1160d 0xa125cfc0a30569 0x7d41594ba181b6 0x1b8c0da8a089747)))) (q (q (q (w 0x204e409808e974b 0x2c007801102f5 0x92c3374ba7895a 0x2eae11c84f49753) (w 0x1a825d6c3dd0a81 0x8341834baf8742 0x17d245dc2d11176 0x8ec18345f58b92)) (q (w 0xadc02e81269763 0x2c5415a4bb39526 0x14245854b158242 0xea43944bb583aa) (w 0x2ede2518b948e53 0x26525dcc3c30a51 0x40c2c94bbb8786 0x47c22b4bbd820a))) (q (q (w 0x2f0631683f8977f 0x2ea25e1c36312f5 0x2f1615d82b705ba 0xa225e3c2550565) (w 0xac142402d805a 0xa125e4c2551412 0xac0cf8bcb9752 0x15241a584c6979b)) (q (w 0x1b961a586e4979f 0x102420783451209 0x91415e82b2868b 0x2f462258bb2920b) (w 0xc225e9c53d0cf9 0x941444bd582ca 0x92c2a04bd7804e 0x68410e4bd984aa))))) (q (q (q (q (w 0x2f7628484ee97b7 0x2f7e40a850911b9 0x2f865ca81f909d1 0x38a5f1c0dd0509) (w 0x153414480f10806 0xc245d481bd036a 0x15325f2c2b5060e 0x37c1444a5994b2)) (q (w 0x2fa609089ca97cf 0xad204ac32d0129 0x17c47e4beb85b6 0x443534bed80b6) (w 0x1ae400586b9001e 0x25064a0857e97df 0xdd40f581af10b5 0x23c17f83010932))) (q (q (w 0x16a42fc8639011a 0x16fc3f884150826 0x1cc1cf89b912aa 0xd04209885a97e3) (w 0x12641ba81eb035e 0x23c17f83010936 0x16a42fc8639011a 0x198242dc5bf0fe2)) (q (w 0x1efc008800f0016 0x2fd60ce828897e7 0x2fde008800b02ed 0x5923fbc7f70411) (w 0x1b4a5fcc28901ae 0x2fee0ae8829020e 0xaca5fec5330a8d 0xb5c2be4bff85ae)))) (q (q (q (w 0x300e0568b309803 0x30162ae85590eb5 0x301e06880c30d65 0x1bf2120c1970481) (w 0x302600780110016 0x301c35580c50e6d 0x65c06186ba980f 0x81c41088289817)) (q (w 0x303e0078012981b 0x81a604c7ad1811 0x2c31b4885910a 0x1eee3dd800f0022) (w 0x2bf2608c2e50611 0x65c45b4c138022 0x1d640618071182b 0xe2a60bc6ad0d16))) (q (q (w 0x3032426c207109a 0xd1422a4c1980e2 0x306e24683c31276 0x30761a3834b0ffd) (w 0x23f460e89a714a9 0x307e1e1848d08aa 0x308651c80811009 0x1da434a822905fd)) (q (w 0x3096040838e9847 0x34413e4c27865a 0x81402288ce9853 0x41c5264c2b8412) (w 0x2c860e78b20985b 0x309c25d83511311 0x8ac17f4c2f865a 0x30ce14982fc9863)))))) (q (q (q (q (q (w 0x141a61acbcd0511 0x3640bb4c378702 0x2e7c0ba4c3981aa 0xa140158271075a) (w 0x22da61dc26d0506 0x17645354c3d8102 0x30fe11587b294d7 0x1c43fe4c41840e)) (q (w 0x3443c54c438452 0x12bc2a24c45891a 0x1f943b94c478966 0x3412d47e591f6) (w 0x21c28489f291f7 0x14b24f9c4e709da 0x2942044c4984aa 0x64427081dc9897))) (q (q (w 0x313e196838c989b 0x3062628c07102b9 0x11a430541c5838a 0x1c1e16387068c17) (w 0x1e5a60cc1d514f9 0x1140e34c538aa2 0x11b4234860e808b 0x315e11b869098ab)) (q (w 0x82262cc36309dd 0x182a022c205008a 0xd4457b460b88da 0x317608b884298b7) (w 0x230428985690931 0x317e2ff88450bfa 0x2bda27dc37309f5 0x14b250ac96b142a)))) (q (q (q (w 0x41c3684c618792 0x31962ab874e98c7 0x9fa633c23715c5 0xb8c4a64c698326) (w 0x31b60b1830c98d7 0x31ac11d82390bc1 0x64c10a4c6d98da 0x1acc60388fe98df)) (q (w 0x3342c448ff8e6e 0xbb417785e098e3 0x9ce05a827298e7 0x2ff263ac5330afd) (w 0x1e646398c77837a 0x12642788b5498f3 0x23044228b558a26 0x286a63dc5fd0bfe))) (q (q (w 0x152459a857f06fa 0x1e643c78c790a66 0x13c44da4c7998ca 0x31944da879898fb) (w 0x6e427e81de98ff 0x77e2a48bfd1436 0x1e3c63f85751656 0x31e4632879918e6)) (q (w 0x320e2b187889903 0x1d3c6408c8588fa 0x1e62640cc650f32 0x692643cc6518ea) (w 0x8640d2c217004e 0x2cac2f088371913 0x15cc595827303be 0x31e46408c87166a))))) (q (q (q (q (w 0x9ce63287990f1e 0x7dc17881870485 0xe9c1eb88cc98f3 0x222c06480cd007e) (w 0x255c0ae8c7b0746 0x1bd43c687790f16 0x4d409b85f90fe2 0xbfc2fd85b5020e)) (q (w 0x1e5463a845d0582 0x31943cc873718f2 0x1d3c13986d10eca 0x77c5e743d7843e) (w 0x1e3c595857b17fa 0x1e622fdcc650f32 0x212263ccc650a66 0xfc09b48499582))) (q (q (w 0x203c2db858902ba 0x27e432180c9019a 0x8c42c68ac10932 0x1e343bc8849046a) (w 0x98408382c10dea 0x13fc2f0403f8e6e 0xf6c2208484826f 0x15f41be85870a5a)) (q (w 0x14b211ac53318ea 0x69447648498882 0xfc178818503e2 0x31e459585fb08ba) (w 0x1b443b2878b0f2a 0xfe1eb82730e9e 0xfc11a81911129 0xfe632879904e6)))) (q (q (q (w 0x6962fc87f11499 0x15d4595815517f9 0x1e24036847d18fe 0x17e43f8894b02be) (w 0x1d3c15e8c7305fa 0x8d63b28c650f32 0x8d42998c850afd 0x301c63287990e9e)) (q (w 0x1cdc3b286b30526 0x1fc4153815a846b 0x16f4150887284e7 0x8d2153c2a502b6) (w 0x1fcc17e4235807e 0x1b441608293185a 0x1d3c01f86b3046a 0x128201fc7650e6e))) (q (q (w 0x9cc2fc423589fa 0x301c15388ff1866 0x9ce39b86b30526 0x1782153c55d0f2d) (w 0xa9c3a743d78a7e 0x14a2439c03f0bf7 0x15240568a1b046a 0x26d42bf82ed04b6)) (q (w 0x1e643c785fb0a66 0x242a11acc6510e6 0x14cc4da857f03f6 0x21cc3cc8235054e) (w 0x1e5a11ac74f18ca 0x1d3c1228247007e 0x9cc3b2403f8e6e 0x320a11ac74f046a))))))) (q (q (q (q (q (q (w 0x14cc2a48a1b08f2 0x2392123c2a70f1e 0xa4c64286d10582 0x8d412386b3180e) (w 0x1e6439b874f007e 0x1e2201fc76518ca 0x31b423e8c071296 0x91e52d878a846b)) (q (w 0x8e42f082e51479 0x14cc0ef42738476 0x1e4c3cb8509136a 0x17843c785610aba) (w 0x77e3a782e505d2 0x161c1a581911711 0x15743cb887d17fa 0x31943cc827303be))) (q (q (w 0x85a0c8c74f007e 0x26d429984db1682 0x15743c987970c76 0x9cc0c885850ac2) (w 0xfc3a78c650f32 0x64463a82a68323 0x64663287990e9e 0x1b440efc1071371)) (q (w 0x1264321880f046a 0x1e5422e86910752 0x64401f874f0f16 0x57a01fcc650f32) (w 0x155c3cc4191819a 0xcf426142358e9e 0x57a139c4b70976 0x2040ae44c384ee)))) (q (q (q (w 0x23fe0648c7090e7 0x10b450d84fd1489 0x252e10f82089217 0x25aa52dc22d0d21) (w 0x29143f784f10cc6 0x2ff425e834b096e 0x12743c8819710fa 0x1e4c3c487970c76)) (q (w 0x1e542b085630aba 0x1c7439b874f0f1e 0xfe3c58235007e 0x81a560c0ad04b5) (w 0x28e43ca4b899042 0x172c318841c985b 0x7bc0fc84ea8b97 0x2a7e54f82888c63))) (q (q (w 0x20fc2fc80bd1002 0x9b45a14c6585fe 0x15c59f4c6d9682 0x21f43728bfc98e3) (w 0x31ce3a782a70dcb 0x2ff463a834b08fd 0x72c1eb4c7990fa 0x86c10c819d1682)) (q (w 0x14fc09b84e887af 0x2cfc0ce8b410426 0x4de1eb858711ba 0x128c2998b4118e1) (w 0xfc2c38c73026e 0x1e4c2b0874e826f 0x288429f8bce8427 0x84a510c18707af))))) (q (q (q (q (w 0x4de11a871d026e 0x31f259fc0bd01f5 0x12f4445851108ba 0x2f3e43e8bfd0822) (w 0x1e5a639c45d1471 0x1e542ae8bcf979e 0xaf417f85fd1182 0x1e54115878b0e9e)) (q (w 0x31f611a81370eca 0x17f42ae88c1179d 0x31e41534bcf85fe 0x2f3c153c2c10da2) (w 0x8ac3c5874f0f1e 0x1d9411a8c7d0f2a 0x14ec2f04137826e 0x2f3e5e7874e98fb))) (q (q (w 0x8ac5e782bd054d 0x1e3c284871d0f2a 0x1e2c11a82130e9e 0x9ca09bc1370eca) (w 0x1452109c5950cb2 0x9a414142a791b2 0x2f3e4f584ea8cb3 0x2d7a63fc0811051)) (q (w 0x2f41444c81833a 0x32160af81931907 0x321e29e84d513f9 0x1fb2179c0b505e5) (w 0x1e8a645c7770452 0x222a646c5530aaa 0x2bbc3bb4c8f8452 0x32462a887a695df)))) (q (q (q (w 0x25f22f1c5e30491 0x8c07d4c9380e6 0xa44117817c992b 0x325e17e82ff051a) (w 0xb1c2ca823310b5 0x31543058c970596 0x1fc431c85f90932 0x162c103423392fa)) (q (w 0x201424d458b85fe 0x70c0c98202900b 0x40405e82b70512 0xbfc0ae815f057a) (w 0x80e300859d101e 0x6846384c998452 0x15c0ce8bc49937 0x20fa64ec1d30236))) (q (q (w 0x32740094c9f80da 0x1a8264ec6991936 0x57c2a880bd0b72 0x1a7a650c643101e) (w 0x328424d8ca3873a 0x1a1e64e86870102 0xb745e281f302a5 0xaec0f882f6993b)) (q (w 0x16c408a4ca1856a 0x20841054ca5800a 0x329e0e1882182be 0xa1415d8193017a) (w 0x7d415b4ca98506 0x15643ec4cab83f6 0x32be03888b6995b 0x223405e81930452)))))) (q (q (q (q (q (w 0x127c45f82850506 0xad416c82dd1812 0x16cc3124cb18576 0x16ce04c83bb022a) (w 0x189634482370e89 0x32ce187831307f1 0x5c465ac16d04fd 0x32e604b8ca4996f)) (q (w 0x323c65dc1d5065d 0x32d2647c6890e86 0x16c42ef80050492 0x10c04c801d022a) (w 0x251c5798cb307ee 0x323c068828d12fa 0x18042f6886f05fa 0xa7c24b86430c72))) (q (q (w 0x1d1462f82fe822b 0xcba124cb6b0c4a 0x1b40c982010436 0x25c2f14201843e) (w 0x5545f9409782e2 0x21141c384988b63 0x9fc10082ff0bfe 0x10c14f828d012e)) (q (w 0x5b465c45df803a 0x742ef8c2904f6 0x17944378cb307f2 0xa7c02185b301a2) (w 0x22c286869e803b 0x19dc17f84990ae2 0x251c00e85f90c72 0x1524298824912fa)))) (q (q (q (w 0x154c08a84110826 0x235200ec5510aaa 0x754197892f0452 0x4560e186890e86) (w 0x9fc347807d012d 0x126c100828d0116 0x17b431c82ff05fa 0x2bcc317886f0c02)) (q (w 0x16c2045c04301a2 0x1534040832f03aa 0x10c2d9808b0822 0x11a44be894700da) (w 0x15442aa829f003a 0xcba00ec553022a 0x1ef434b81d50452 0x16c665d869c8117))) (q (q (w 0xeec0018c9714ee 0xce430586f70c42 0xfdc24d846d08d2 0x344659849715e6) (w 0xbfc04582fd051a 0x14341b884f88007 0xdc62b8849903d2 0x8be110822f0b61)) (q (w 0x31541178cb70b29 0x104c2a4853106e2 0x22c0018411082a 0xbfc17e81ad051a) (w 0x18a42fc86391966 0x16f43f88679109e 0x454068801d0b76 0xb742a985550aa2))))) (q (q (q (q (w 0xaec15a82bd05b2 0x85c47c41158252 0x15442aa85530006 0x8ca001c2ff043e) (w 0x22c34e87d50752 0x105447c821703aa 0x5b4100821f0006 0x9fc65982ff0326)) (q (w 0x213c31485f90c72 0x3442a985bd0fe2 0x204477832e8007 0xc00e897d00da) (w 0xe12288bd0cde 0x760408229107d 0x7240e7832f0d3a 0x34400182dd056e))) (q (q (w 0x45412485530252 0x10ac1e684588117 0x54c3d3854914be 0x2d4128826d049e) (w 0x2e1a100c18b05b2 0x10442a684bd0a22 0x9ec24c849705f6 0x1fc442788c10c72)) (q (w 0x1a72117c5bd0b7e 0xcbc0ea824980e6 0x8bc4be44f98102 0x1804462450d81a2) (w 0x17cc321832f0536 0x1d0c2e4849903aa 0x1cf4373868916d6 0x25f2286c1a90a1a)))) (q (q (q (w 0x1a743a182291712 0x19bc0e481cf065e 0xadc0e184f90a1a 0xb2c163856d0ad6) (w 0x1544100808b057a 0x39c1f685530aaa 0x45608a8245117a 0x822100c4111529)) (q (w 0x1e8419781970452 0x1e8c15984f903aa 0x15ac11745b18d26 0x91406880030ada) (w 0x8a44e5832e8007 0xe94307422f843e 0x125c24c84150826 0x165411782ff0ada))) (q (q (w 0xc0d5828d03c2 0x914158827f04f6 0x1a4c3ce86f90b62 0x45c09485530aaa) (w 0x16fc2ec884f023e 0x32cc3f886390bf2 0x4044a385bd0c52 0x9442d8400381a2)) (q (w 0x154c2aa85510f4e 0x251c2df85d90006 0xe09d811f0202 0x47c00185550e71) (w 0x21c44a34003822a 0x17d4167422f81a2 0x15242918b94859f 0x10ce2198932874b)))))))) (q (q (q (q (q (q (q (w 0x186c2d8cc4f0fa5 0x2ddc039897d0b7e 0xc2d9c7490d46 0x172612a8c908007) (w 0x17222efcc6d0511 0x155442945c98aaa 0x47c2e4828501ae 0x32745d445c9853e)) (q (w 0x3c407982890372 0x3ce45e85490a8e 0x178e24f8c9d0015 0x14615b805102a5) (w 0xcbc47c8081107d 0x6f414480bd042e 0xb741558ba90372 0x178c0bc8051057a))) (q (q (w 0x2f6452880b70a9a 0x22f412a824b01e6 0x3c0bb45f5917e 0x3c406b854d0372) (w 0xa1414182d905ba 0x17242fa82bb056a 0x172600188bf117a 0x1f7a310c1b90a99)) (q (w 0x1ea45e486258ab6 0x22fc08d811f10b2 0xcbc038883e8cef 0xa2410b88f9017a) (w 0xaac5d481b9037a 0x216402882bd05ba 0x294405b854d0bc6 0x95412580f317b2)))) (q (q (q (w 0x14635188bf117a 0xb7407886210e25 0xad4142828305b2 0xc2e4867700a2) (w 0x14628084ea8007 0xdc2079c5551921 0x235a1b8c5710956 0xc0b44571865a)) (q (w 0x16fc17d890e8007 0x2040af894305f7 0xadc0e181d5065e 0x14c41b845c9857a) (w 0x104420a84130a92 0x18e465982ff092e 0x1fc433c86290bf2 0x32921b8c5bb0b7a))) (q (q (w 0x59a298c07700fa 0x15222f1c5250a4e 0xbec4be46219436 0xbee06880811286) (w 0x172615e89d70b91 0xcac20a83991291 0x1264401897c8657 0x1dba33bc39f00e6)) (q (w 0x25f42df861b189e 0x1a3433cc39f00e6 0x23be00188718e66 0x46c1d68c9d161d) (w 0x15342a486f10372 0xa0c07880ed01ae 0x3b645f876d050a 0x3b412a85510ee9))))) (q (q (q (q (w 0xc477877702d2 0x85c1228c688007 0xcbc42781d50576 0x20fc00e85bd043e) (w 0x47c03985c912fa 0x1ec43cd8c4502d2 0x1da434a85530aaa 0x3b6001873b0f6e)) (q (w 0xa1408d80d70df9 0x2a640b488bf1962 0xc3db87690d2a 0xc0c10c400381da) (w 0x1b44be40ed856e 0x162404c83f48b93 0xa742a485ef0822 0x86c5cb826104da))) (q (q (w 0x64c0b681ab0036 0x9ec659806d0086 0x3444be894704fe 0x6e45e824505f2) (w 0x328a130c34f0075 0x23be24c829d873e 0x65c47784710db1 0x1fc4427863904fe)) (q (w 0x243e068897d0b7a 0x18e444d8b750e81 0x2dac238892f8932 0x20448786c90d12) (w 0x313c3a0490f848a 0x1a245b580731267 0x17b444d886f0036 0x6e3218639101e)))) (q (q (q (w 0x126c0ea84110749 0x11c45bc86db0dbe 0xcbc5d5801b11de 0x39c2a98551121e) (w 0x18e4477401b8b66 0x24ba1d2c97d0fe2 0x2041d2868916d6 0x251c27c89b6874b)) (q (w 0x7544db490f92fa 0x1a243a189b9125f 0x23bc321880f121e 0xe962a983a5065e) (w 0x26de3a486770d45 0x313c36c43a5874a 0x243c03985bf0c36 0x11c4364868116f2))) (q (q (w 0xe942d9890f8aa6 0xcba2d9c1630036 0x20427c810101da 0x3b64be894700da) (w 0x1d244ebcc930d45 0x13d40f7891694bf 0xeb61d6800e89eb 0x1ea253bc3f10719)) (q (w 0x1f42312c0f30c4a 0x126431c889b189e 0x1a841cf807308e2 0x2a5612a85510dbe) (w 0x1cc31c889b0b61 0x21646368bf88b63 0x10442a488f113ce 0x15643ec85b10936)))))) (q (q (q (q (q (w 0x2a543518b770fbe 0x58c1f682550c4a 0xc2d988bd117e 0x21642a886448b63) (w 0x21e40dc83ad13cf 0x3c406b854d0a92 0x16c4142828310fe 0xc2d988bf117a)) (q (w 0x24de08489368b63 0x1c8254acb031121 0x154c3d88a9515aa 0x64c3d6825104b2) (w 0x2a542a887b4952b 0x25f42de884f04fe 0x34434a87b700e6 0x1ec254ac2450e76))) (q (q (w 0x70c4c44af38aa6 0x309c10584bb06a2 0x107a4c4c197065a 0xfdc1fc83d310c6) (w 0x313c196839b072e 0x16fc314861b0f5e 0x39c039897d0b7a 0x1cec068877d0f56)) (q (w 0x16c41cdc695072f 0x107e54c87b687a7 0x15342a481b90759 0x21fc07880d70dfa) (w 0x22fc20f82850506 0xc2d887ad07a6 0x166c4be87428007 0x8a410385db0aa6)))) (q (q (q (w 0x7240e7832f00e2 0x15ac28643ad8386 0x19bc04582cb058e 0x13e445e824501ce) (w 0x19dc3a343d38aa6 0xeb42a883d304a2 0x154c34e43ad88ba 0x20419744f9839e)) (q (w 0xf4c12886a08a1b 0x11741d684f90aa2 0x117443889b7075b 0x5a40a3813d056e) (w 0x4f415a43d38006 0xf4c27cc169028e 0x154c3a443d38006 0xf945ec45b18e86))) (q (q (w 0x1c464c87708f57 0x125c32186870aa6 0x1a1c65687de8d0f 0x7bc0e481cf065e) (w 0x3c414481b91752 0x22f42a485470822 0x1eac129825508ba 0x4f40a382b707a6)) (q (w 0xc27c81690006 0x10b41db828887a7 0x1eac2a4854701e2 0x1a1e1e985b30006) (w 0x3c443c8acb0a91 0x1a1c1428283056a 0x16cc243844509ea 0xf4e00183d302c6))))) (q (q (q (q (w 0x16f44278ad504fd 0x914390807112fa 0x75457945b381a2 0x4f415b86950b66) (w 0xc1e987b7028e 0x2a6439d45b382d2 0x13e41e987b70b66 0x107c54a44f98006)) (q (w 0x127c654888c883f 0xb4c6048397117e 0x107c15d82b505a2 0x121c34a844500e6) (w 0xc1e984f902c6 0xa4c06388e48007 0xf4e1a5842e872f 0x13e62a4854707be))) (q (q (w 0x57a2d9ca8d0fa9 0x218e06286878102 0x972438c00f17ed 0x45c09e8a2518ea) (w 0x13f4035488d85c2 0x3405981dd02a6 0x31d42c0825d03ea 0x26de29983b091cb)) (q (w 0x19d633a84651269 0x24d6008800f024d 0x2a562ad855f0fad 0x2dd616f82db1811) (w 0x24da5bcc2df1745 0x239415a493788ca 0xb8408f8a2511cb 0x5a45c3ca7d08fa)))) (q (q (q (w 0x250422282b6972f 0x28aa4a0c2df03ea 0x2a4a515c18b03ea 0x14fc12e800d03ba) (w 0x11625d1ca2b163e 0x141412e8379015a 0xb7c16d82ad0af2 0x220c0ee4ba39746)) (q (w 0x23044d24bf78566 0x309e11582ff0bfa 0x31162c084450569 0x212629988491369) (w 0x13a2609c7c71825 0x317e2c28ba710e2 0x123a4ffc2df13fd 0xc1f68b97972e))) (q (q (w 0x13f450d4c698b0a 0x32464428498991f 0x160415b845d0386 0x325e21688749927) (w 0x16fa64eca251476 0x31ec40e470b8e16 0x241a651c22b073a 0x116426ec05f09ba)) (q (w 0x15fc63a858111e2 0x29f423e82e1023e 0x32c611589a4920f 0x126a65ac36309d5) (w 0x21144d1c5151346 0xbfc2fe85ff1182 0x32d265bc22b073a 0x5d41414cb58b0a))))))) (q (q (q (q (q (q (w 0x32ee005800f1973 0x32f6247890702d1 0x22fc2c2800307da 0x12144344c6998d2) (w 0x32a265fc323064a 0x15643df4cc18102 0x3ec1a784c69987 0x123c214883b030a)) (q (w 0x118c1cf8158998b 0x216442986fd0026 0x123c66280bd01b2 0x47c08d81170272) (w 0x40414f81690102 0x32c44908a3882b3 0xe745088a389243 0x331629184ee9423))) (q (q (w 0x1e920acc159065d 0x126428a87dd08c6 0x176c40088450cc6 0xcbc14e87e5040e) (w 0x1a8c2318692998f 0x70c0408cc69993 0x20ec57484bd065e 0x13cc6584ccb891e)) (q (w 0x81c40087950cc6 0x1e6434887930452 0x332c246878b0eca 0x20415b81c3039e) (w 0x5641978c6905ba 0x8ac508415982d2 0x33361f488b09997 0x1264667c8110c85)))) (q (q (q (w 0xcbc040829d19a3 0x1f946484cd38202 0x70c648c32f053a 0x2b9a669ccd3056e) (w 0x2b9e3c587b7091a 0x335636e82cd0fb9 0x335e36e81090f49 0x211e51c88471039)) (q (w 0x2b924edc2d913b5 0x336619784bd1996 0x6a400b85a30c65 0x16a430d8639083a) (w 0x1fc41ea833b0cde 0x255445382b30b7e 0xe7c080813b02ba 0x6fc59f801c99b7))) (q (q (w 0xadc33782bd0286 0x39c4a78cdb0576 0x70c66341438452 0x20466c8cc90286) (w 0x12f42148549188e 0x123c577832f1076 0x8220a1c15918d2 0x167440788c50986)) (q (w 0x172a0acc2290c02 0xdb423484c38676 0xe2c1c684990936 0xe7c0ac861f0c86) (w 0x11a639b87990d22 0x12343bc878d0eca 0x20463480e70286 0x5a46348ae7065e))))) (q (q (q (q (w 0x2b9e3378ca08287 0x29b259fcb970285 0xb3a536c39f02b2 0x2e5e13281e50356) (w 0x3286197808119a5 0xc643e2855b0f39 0xf5419d841d0c66 0xe3424d831106da)) (q (w 0x56430f86430716 0x239415b441d873e 0x1314193463385c2 0x21c427e883b11cb) (w 0x22345bc82b317ee 0x15fc2c0853d0c66 0x5a41708ca108ba 0x2cfc2148a3b188e))) (q (q (w 0x32c43a241438286 0x25e2319c4f10cd6 0x2364633488d8c3e 0x1d40ac866b0f66) (w 0x1da419784290d2a 0x31a40a1878b0e76 0x167e2cf85f88287 0x33413b859d1855)) (q (w 0x126461086430192 0x13c438540c9873a 0x1174097858102ba 0xa3414882ff0192) (w 0xe740408ca318f6 0x157c3ea40c98456 0x24d415d42918f4a 0x167c1804b3f90e2)))) (q (q (q (w 0xdcc265835a8b3f 0x30ae6588af71472 0x3286237846b0c1d 0x10dc27884cd1385) (w 0x2bdc6588a3906a2 0x226c460884502ba 0x17f42ff81c30fe2 0x8ac17f88d50bf2)) (q (w 0x68a266c0810b0a 0x6e421480b7192a 0x17f641d80db0512 0x190c4e1c45d0931) (w 0x47c64c8cc10bea 0x1e2c1cf8585091e 0x1d94348816900ea 0x15242fe8bd88beb))) (q (q (w 0x17d45d0842902d2 0x17d6197814318d2 0x32f2444c1931111 0x20b42054c69917e) (w 0x6e42fe83cf105b 0x20ec0b482550512 0x12345d0842901b6 0x50c45f85f518d2)) (q (w 0xf3e55082888287 0xca440345f58c86 0x201e4078a968bfb 0x1d4c16180d10039) (w 0x2a863db873b0d2a 0x8ca634c28d10b5 0x1d84068839f0656 0x1bac3a687550d16)))))) (q (q (q (q (q (w 0xa8c00e42338e62 0x155c2ec86a31916 0x204068897d0b7e 0x322c2ab87489917) (w 0x4dc55080810466 0x8a46348c428467 0x1a2c068897d073e 0x1d4c375874d0eaa)) (q (w 0x81a550c0810e62 0x31a6114801d0546 0x31a434e89890d35 0x158448085d90c36) (w 0x3444be85bd0b7e 0x1d12634c0810b0a 0x26d415e84f1184e 0x31a42ae874718ea))) (q (q (w 0x31a439d4c8b88fa 0x5a4550caa11916 0x322e1198137091e 0x313a64ac7f70971) (w 0xcba651c19716a6 0x1d72645c1431916 0x1d3437582bd0192 0x104c4c140c98eaa)) (q (w 0x165465084970932 0xbf41108225051a 0x17e431c80c9107e 0x3444be832b0fe2) (w 0x1d343aa86cb0102 0xbea064c7310dd6 0x1dba150c2a30542 0x24042ec861b1312)))) (q (q (q (w 0x15842de85bf0ee2 0x1d4399858512fa 0x4dc346874b065e 0x332a4c1c1431916) (w 0x12f43ae8cb70ada 0x126a645c32f0a9a 0x17d620880f10bea 0x6e43ad8a371609)) (q (w 0x28ec3af8b5f0ab2 0x322c3b0853308fa 0x123c2fa854d0a92 0x1d41cf822902d2) (w 0x50c197868b1306 0x125c1cc8ca08beb 0x166c42287030936 0xb240d585c68e07))) (q (q (w 0xbfc1808209058a 0x2fc2645c5db0bfe 0x1c443518cbd854a 0xb0c15f87870f92) (w 0xcbc47c808118ca 0x1e143e28cbc998f 0xafc63a86a10e1a 0x204632855d057a)) (q (w 0x123c0b4847d11f2 0x260c2fa8cc7065e 0x21f215fc143026e 0xaf44558c75192e) (w 0x22f40408c650aba 0x104425e8a168beb 0x3192455c87d17fa 0x1ed2161c2c3187e))))) (q (q (q (q (w 0x31942ae82bd18f2 0x22f434a81690452 0xcbc04082c30f6e 0x50c15f87531306) (w 0xb0e2ab87a8857f 0x155c3bb88ab0ee5 0x1a343f2855d0eea 0x242c43e48ab8ed2)) (q (w 0x1d2c455832e9217 0x1d8215fc143057e 0x29b4231841d10fa 0x176a455c75101ce) (w 0x2d5c104840b0bfa 0xa2414285490326 0x10a4455873101b6 0xe7c114848d07da))) (q (q (w 0xb0a2fec0810d16 0x21f420e42c38ac6 0x18cc5e7441d94da 0x203c3a181c30c36) (w 0x31fc0e28c0d0b7e 0xe7c161841d0e72 0x71607385850452 0x71420ec5630d25)) (q (w 0x10a4040848d07da 0x2d5c0dc882c838b 0x2e8441d85490512 0xcbc21481c501b6) (w 0x50c0e2c32f0bfa 0x36c14445fd857e 0x1764104819315e2 0x1a5463f82290b7e)))) (w 0x2042fe87530f36 0xafc2468143065e 0xbfb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76171108290306255799656535),(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80273610948624),(11,58492806812863092119915089178528981006),(12,1012735900393173226457181380626),(13,41875509558611898255675664805367914583),(14,292766964282212369),(22,109413689245831),(31,117660227911766),(34,747805852612901954708832616486),(35,100957481266341228285886534),(39,76472675504789026187223188),(40,8781708637711677890730),(43,1071953480082833547),(66,1425551),(67,9335110971468977643707),(69,323979887704979143360429086874624032514108),(74,465561775529117575924051373723523234676770),(75,282270278373146871828672757766),(78,65289816489413132611166344),(87,85837127803408787347546131),(100,5131910198430367392234538852106287),(116,708183912710852071506625830926),(118,708173640678790061778199568439),(121,16242131069),(134,1139544311555645623),(138,323985370871878755916820434835766942294081),(155,117660630597718),(161,8228112650818930614425),(170,1071984816164249742),(172,15975173132047974801422),(179,1099011915513610422),(181,80273610948643),(185,194621209395299),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(200,157233853874183),(209,95668787273862),(210,176475307458585),(211,100067236438150),(226,67405547381232470068043841),(227,10994736881380184383498),(237,837765199746654346),(238,1053937981860438154),(239,157234122432529),(256,226513958740060),(257,130873119879761644692561934),(265,59485224696296469153607600217912557602),(279,391843957598208026),(281,76170222706978580945444911),(282,138552827920470),(287,12886352046),(288,31435871654542306642878486),(291,64681700799980463244836881),(292,15704342543),(301,837769598330101906),(302,1089971177462849682),(303,1089973376486105234),(304,128104380047494),(307,16617155269954822481323131769041731605),(311,121508719665298),(313,108816532138533191453835302),(328,15705260144),(334,794705),(336,3210026236340305584175),(339,1657443417712099376),(351,8228211732759511834777),(353,16913219643),(359,2515266397298923014271456770277404),(377,623979815212880184710983262357),(381,26296534928097583986761770),(389,869298093920985248),(396,14794739153262386675778),(405,53332153016342),(407,1425454),(418,68916963067816319242567830),(429,12175328519691929477130),(432,193521630584920),(440,5821361073297964059258557519331350),(458,1616854395612930118),(459,3210026235790281293849),(461,100065826570327),(466,76169226537758200605409367),(469,209),(470,21742301342203072566877771093341917639852511912001),(472,9003105606939157643476),(475,15638003879),(477,12470512453668838203410),(479,133605831139541),(487,15975704609030874193934),(489,1049458024551973016),(491,16980025512),(499,396364600662237198),(510,138550679658550),(515,564567761230167837053526679702),(526,14630215696),(527,76171108155198268186034263),(528,125358889951436),(529,68916963040788673358667911),(531,4908907690333666459953158031581330),(537,3431504273660417622038),(538,16376340681),(541,8781713157805590659276),(542,1589820702147141654),(563,138553096110173),(564,343040186396839382862767137252212633436174),(569,2515266406971510306941989988876316),(570,9335052420825128337562),(571,1026942225773822109),(575,1139536064882999453),(579,138553297944732),(580,1585329197751664657),(591,100616656593031),(592,1917155),(593,1982691),(594,8929296118144344219787),(608,259998239548003133278107533346),(609,247614909629780805311911182360),(611,15638003880),(614,67405657732891802423754799),(622,15906463915),(634,106115422855322),(636,134155251400856),(637,2515288693821595332952751874785324),(642,130307833036972),(643,138554371571884),(646,1425423),(652,15237528576022754820183),(664,222849156487367541195838472207),(668,1139544311555875029),(672,1135041812513849524),(690,14352125398379102158906),(696,13208332681419566800943),(708,14351864145614343323654),(709,792372905941800154085466693646),(710,14315123789751604543522),(711,2312442300355490579888528234397714),(712,14942159955973048975366),(713,15089733908562725388294),(714,15089887040847405711394),(715,34155991790804699544371238),(716,4169450593402942357552),(717,3514655),(718,3547439),(719,56826412896935903909765134),(721,3285257),(722,3318025),(723,3350793),(724,3481873),(725,3514641),(726,3547409),(727,3449113),(728,138554170064950),(729,8633553661388791562254),(730,3416349),(731,3547421),(732,133603213631638),(736,16376324249),(737,138553096323126),(738,14647165183078376472610),(739,247605237042488134778759692312),(740,157239760052279),(741,247614909629780805311978291224),(742,3187043),(743,8228094636420488282251),(744,3186987),(746,100617059246215),(747,16913219686),(748,3481903),(750,34155991687194967395319822),(751,9298249009616045629590),(752,963869287847886934),(753,1094503916228755635),(754,3383607),(755,1400645325454360590),(758,3547447),(760,64684652643872754857623598),(762,42041277674970172922887811755070062639),(763,80273610948675),(765,133055269781590),(766,8228112643671232553025),(768,3547457),(769,3252579),(770,508960090381434950),(771,3252585),(772,68915893012521213693763723),(773,122408351372412926619615298),(774,80273610948709),(775,15052993570294320398402),(776,3187019),(779,16376307865),(781,3481935),(782,3514703),(784,134155721080985),(786,16913416410),(787,133604757135541),(788,3449175),(790,3514711),(792,1071985917487882413),(794,8929066404873044705419),(795,80273610948710),(797,1139544312159944886),(799,8670969634721743126733),(800,8191322758107928641671),(802,1089951383434608754),(803,80273610948720),(805,2941281),(806,2941263),(807,1616840650576674838),(810,702641815480746012),(811,3874208114831176294440),(812,103916131229862),(815,1090000867967975594),(816,1053922586415644778),(818,1360165705768886314),(819,1544791853705740358),(822,95668787273865),(823,1026919683100868776),(824,73450877460088965743984778),(825,8633918497494601515146),(826,3579078226250094272541),(827,436899747228737553),(828,7083986621301373984785),(829,133605831188693),(830,16376373461),(834,133605831123122),(835,19193520150),(851,684627416971264024),(852,15705292974),(866,43985431379982),(867,13318999609771288756258),(881,1094477526070575272),(882,16980533425),(884,819735405792378934),(886,837749804301860922),(888,864771402066083904),(889,40686628061198),(891,14315123807345938333762),(893,981864992377716826),(894,80273610948704),(895,1139544861848600780),(897,8701401337294121832389534741143566),(899,123617277192009961460531234),(901,1292595222710714416),(903,119861331779735),(905,1135006073687965820),(907,1139545411201630408),(913,1139544861915447469),(914,9335106468968929001672),(915,9335115476168116633800),(916,13023910282176974159889),(917,106114684518552),(919,995415378108162204),(981,9298262516566905512115),(989,98967590600806),(1008,95665095704625),(1009,13429788191944845393964),(1010,105564793610287),(1011,1504264404458881094),(1012,196819561537603),(1013,196819561537571),(1014,1360113478899417105),(1015,3383655),(1016,3383583),(1017,2629919),(1018,15705260218),(1019,1616818657659502606),(1020,1445681871819456550),(1021,2941215),(1022,292764765326065678),(1023,1094495120471548102),(1024,3383599),(1025,2892063),(1026,436897547735449614),(1027,238050374557710),(1028,3481959),(1029,3023183),(1030,133602944950419),(1031,3547423),(1032,29058351118),(1033,13614057440757258764296),(1034,1058448728514674830),(1035,11142297321521979711530),(1036,103366643630123),(1037,309519165923712734181814820878),(1038,1441214007528063023),(1039,981870488190722141),(1040,211692274780913678),(1041,100617260572819),(1042,123616834470152191827386402),(1043,869297544366366874),(1044,157236270161934),(1045,1094477525801844870),(1047,3023207),(1048,1062978716488294539),(1049,20334198798),(1050,157233853964302),(1051,139104596893867),(1052,76472675527300427052957836),(1053,15571017881),(1054,139104530088114),(1055,292766964349321230),(1056,851266649557827642),(1057,963850593868234838),(1058,3514721),(1059,4169401060404111015983),(1060,9335147005763823296690),(1061,905311496300560520),(1062,2951812344557387202574),(1063,3449143),(1064,157786428899408),(1065,707150362641645626),(1066,138553096355898),(1067,851266649558089786),(1068,1134987379708313724),(1069,3200293065054567012813739536248985118822244366),(1070,1445681871819423758),(1071,2629943),(1072,2398324453952576495638),(1073,157236001628185),(1074,1292563332980850710),(1075,1292563883072208918),(1076,16980418780),(1077,2810143),(1078,396364600662245398),(1079,3383639),(1080,1026919682631098536),(1081,19193520154),(1082,1139536064883155144),(1083,184174707966032),(1084,133605159698599),(1085,16980418748),(1086,16980533464),(1087,106115422896301),(1088,1139516821147631770),(1089,103366643826827),(1090,1589797059895312398),(1091,1589797059895279630),(1092,50476232051636217101803534),(1093,3579082729848245289008),(1094,1945606172422307854),(1095,8191340775807120490643),(1096,8781708627814328426662),(1097,1062978718233223343),(1098,139104530219186),(1099,13577488242573564051480),(1100,2398346971951317434382),(1101,3383631),(1102,2892111),(1103,194069171585038),(1104,436899746759098382),(1105,9335142501614171562171),(1106,2744607),(1107,43985162944529),(1108,1134992872366907451),(1110,43985162911758),(1111,783706608773414958),(1112,116560246309013),(1113,119857237196827),(1114,16309330130),(1115,216198623187353614),(1116,102265051201563),(1117,7121285486199667286183),(1118,229),(1119,102816619372691),(1120,3481969),(1121,1071985917487980717),(1122,1441187618644942865),(1123,986391133537132696),(1124,981884780365078567),(1125,103366643761203),(1126,2028448957264014187361744988487686),(1127,16616688737389691836617105506075492358),(1128,54407565543407564495143048),(1129,226503757889584),(1130,2398346971951317467150),(1131,13208332681418425950255),(1132,1769577),(1133,1071985919098314891),(1134,1071985919098216587),(1135,1103503419372044444),(1136,76472970805842434749710536),(1137,8191340775256492564627),(1138,1049464071731642537),(1139,6442835983),(1140,8191345281055680061587),(1141,139104060407989),(1142,1071960626908471438),(1143,23623114844),(1144,1103514963975757970),(1145,139102986403949),(1146,1139544860908855483),(1147,905332938320978086),(1148,11677474865),(1149,837769598330101899),(1150,1094495120404332698),(1151,14351864157160289263626),(1152,3449191),(1153,999917328870465671),(1154,102815746203699),(1155,9335038907275722072210),(1156,8634076146574324023500),(1157,9335147005214403027097),(1158,14496964777),(1159,463044587385268208948178821207),(1160,62127373238289),(1161,1094477526070509718),(1162,1094477526070542490),(1163,869297544030929050),(1164,12953428128),(1165,9335147001365508333783),(1166,134154915750057),(1167,9039899997201130422428),(1168,4169450602750603173935),(1169,8966117539351138853014),(1170,9335110969269954388122),(1171,1585320401323089945),(1172,134154848641193),(1173,999917328870744214),(1174,100059182391311),(1175,1058448728716075035),(1176,1396163716999209010),(1177,12323244744204286869518),(1178,68916815309192502525001883),(1179,436899197539819542),(1180,698111274731044886),(1181,999919527894032538),(1182,157236001456153),(1183,1094498968359362743),(1184,76473561169208987493032109),(1185,252231819058135054),(1186,1441220604597829661),(1187,157236001693722),(1188,3579064714900986707990),(1189,1360184397399375886),(1190,106115489833113),(1191,134702725243050),(1192,157786428866640),(1193,436897547735482382),(1194,53332219740177),(1195,157234122432534),(1196,436896997308579865),(1197,9335124487216131956941),(1198,1099011914909311159),(1199,133604757168309),(1200,194069171617862),(1201,436897547735875654),(1202,396364601467518990),(1203,436897547735482390),(1204,16309215445),(1205,1657386792527921249),(1206,396364600662482970),(1207,8966176086144348250251),(1208,19194404878),(1209,436899746759131150),(1210,133605831123154),(1211,436899746759131153),(1212,1504253408939999246),(1213,8191340772507713495179),(1214,157236001693710),(1215,1139540462862344379),(1216,106115422724249),(1218,19194404886),(1219,139101174210713),(1220,59489727883970328455437354041996599310),(1221,1998937),(1222,999917878962176200),(1223,70424098443158198967468102),(1224,8966176068551625236614),(1225,12322934004627232448586),(1226,999917878962176135),(1227,14832828629),(1228,436896997980028953),(1229,14497259731),(1230,4169450606599229489222),(1231,1950088878576943126),(1232,1900633),(1233,13578388967447981588528),(1234,1657386792527863856),(1235,1026942225639629000),(1236,3579082729849721864214),(1237,14161469587),(1238,100617260744872),(1239,8966117537701804040339),(1240,133605830877365),(1241,119989577382464785461379138),(1242,139104530301148),(1243,9335147000265929572564),(1244,19193348113),(1245,11806425149669825175577),(1246,12282380423),(1247,238048629981240),(1248,1071985919098699885),(1249,193528878342224),(1250,1139544860908806301),(1251,138554371571883),(1252,999917878962077719),(1253,8781442908838840983698),(1254,106114550399136),(1255,16980312277),(1256,851282596369686674),(1257,1094477525197996179),(1258,999920078252826699),(1259,1288168040215273527),(1260,1135040161501577396),(1261,1103484725190959258),(1262,202866405605456),(1263,851282595832750218),(1264,14352192925980401221638),(1265,8966104026352293486731),(1266,8670969634721742938251),(1267,1135040156803350662),(1268,827043987806001474250431717394),(1269,183632065593358),(1270,76473192009122789901680778),(1271,1139516821147566234),(1272,29319845722916825340444701),(1273,5132034008455146133830219586699419),(1274,1089975025887764626),(1275,8929066404872709161106),(1276,436899746758737942),(1277,1058449279075721355),(1278,73148203431966121018425546),(1279,1139539910891774106),(1280,1058452027854921882),(1281,508966138500882520),(1282,70730351792736861997449354),(1283,599233709365916789913845137612),(1284,133603213631654),(1285,9298230999068712870090),(1286,12212194982943049449538),(1287,55497419007053436558229601451265015874),(1288,508963939007823920),(1289,8191327264457543041159),(1290,7464753750029814604696945645330446),(1292,1612416766616059942),(1293,125358889861273),(1294,9335119983616638746824),(1295,76473229087281614337671356),(1296,2072757),(1297,1139539913106481325),(1298,139102986395829),(1299,1135041812513849533),(1300,15973703895),(1301,73148756690155549895319725),(1302,8929070911221921120426),(1303,626471715514145402739569885354),(1304,5132056293491953151427970235547828),(1305,14497161385),(1306,1026939476525023401),(1307,1139539913106366621),(1308,193521630584924),(1309,16980312245),(1310,139102986404021),(1311,16309223605),(1312,8966176069101918019757),(1313,601707171482019217629267410998),(1314,9335147005764158841032),(1315,252231819058159630),(1316,1089988771796639923),(1317,134156727959762),(1318,157233853972505),(1319,1139544858761240749),(1320,1135041812513890484),(1321,999917328870719511),(1322,1049460773465284818),(1323,1094478076094898330),(1324,138554707345588),(1325,963832448436019247),(1326,12148154542),(1327,1288168044107890775),(1328,1657452763560935472),(1329,116009685147786),(1330,2150183023526277184971203076702218),(1331,128655075008566),(1332,846779546028163211),(1333,1914123853098246158),(1334,29319845619328535547224078),(1335,1058448728716075162),(1336,102266796220470),(1337,1445681871819456526),(1338,117269494144196338226946082),(1339,12322825909438941159438),(1340,102816485294234),(1341,819754099772031030),(1342,1139531114798727325),(1343,133605831155925),(1344,1058449279075868826),(1345,981904030141407378),(1346,1139544860908757171),(1347,999920078253801619),(1348,1094478076094881962),(1349,8781708649257623699594),(1350,508960090112999438),(1351,133605830910133),(1352,7121294495598012334134),(1353,103366643761299),(1354,16242262107),(1355,157236269916174),(1356,100617327452256),(1357,8006855301971831169081),(1358,76472970805842434749694106),(1359,11142657661718971670542),(1360,5132001817176945529299076536344623),(1361,1103514961828012178),(1362,1950085030084952078),(1363,9298023808193931911324),(1364,6899906535768877908119),(1365,98416425255046),(1366,8966135548799832473746),(1367,14564253830),(1368,999917328870326406),(1369,8191340775253002576006),(1370,1094498968963571890),(1371,73450582456316567458594962),(1372,130307833036971),(1373,4827778040735130712100415426609286),(1374,73147133372170714242826386),(1375,138554371711148),(1376,950361788171845811),(1377,73146875099734884410867846),(1378,9335151499467107565724),(1379,1049460773398061206),(1380,67103463630901737583501462),(1381,134706416558269),(1382,999917328870326415),(1383,71032730830600308289519770),(1384,138554371571901),(1385,4908892835657731691631724427624587),(1386,52780249505831),(1387,1139544861915439277),(1388,1071985919098724522),(1389,62127104802833),(1390,14630756464),(1391,102265051283483),(1392,1657386792259428400),(1393,1657386792259026961),(1394,16913219696),(1395,5111731778813474314768331285168282),(1396,16913219680),(1397,1585335794821431325),(1398,2398328961401165651982),(1399,138553096405056),(1400,100062000963623),(1401,15704498272),(1402,391843957598208014),(1403,1504264404458881038),(1404,1504263854031978510),(1405,76171108344370893549813914),(1406,8929034874177625145458),(1407,1139516821147066461),(1408,8412584591307564245127),(1409,68915892971992665942253714),(1410,837768498281513018),(1411,589328374592853540312551121064),(1412,8818534579561804955823),(1413,8781496958631842013354),(1414,133055739748507),(1415,864790096045736000),(1416,824256600088977543),(1417,102816283992218),(1418,8191340768108727459987),(1419,117660629655616),(1420,73146948904729977818529938),(1421,76473487157030168680571050),(1422,76473560948512811589664939),(1423,1139544861848338604),(1424,9335124487216131694765),(1425,9335124487216131596461),(1426,1139539913509036205),(1427,8781492448434943377550),(1428,106115422920864),(1429,1099011915781652655),(1430,227054520451086),(1431,8966117537147685855366),(1432,8634076146023963771018),(1433,8670987648018593210506),(1434,139104530301116),(1435,1139513522210095274),(1436,8781708649256550097071),(1437,67103352950441142543122578),(1438,1004399485672153223),(1439,564566551271195432012400099484),(1440,1999015),(1441,1135040162306621607),(1442,8670969634721742692491),(1443,16443531443),(1444,139101174456496),(1445,139104060137653),(1446,1004422028345139366),(1447,8191345281055680061597),(1448,8412697201641495560338),(1449,1508732266602610702),(1450,911230263721065209849025527856),(1451,134704335896755),(1452,1053925882802675799),(1453,1089954680358510679),(1454,139101174358189),(1455,1089973376687440038),(1456,15772401839),(1457,122060220809417),(1458,15369683096),(1459,9298158927726081425501),(1460,111230510447942460804562992),(1461,100062068351030),(1462,819740898048262171),(1463,119311374590104),(1464,1076478522535624838),(1465,999917328870269063),(1466,1139514622124294240),(1467,138546787393617),(1468,1139541010403442861),(1469,1612345848116207654),(1470,8781708650907428405452),(1471,1071985919300223194),(1472,130857656164570),(1473,73146875086226835918618791),(1474,138546787311687),(1475,76472638606802777638412441),(1476,1292559484488859662),(1477,16376062102),(1478,71939794188743396533059756),(1479,8929061901823508881577),(1480,15570804917),(1481,7584088145),(1482,9298230999068712468650),(1483,2515266397298923036788905084207132),(1484,8781708628364822446255),(1485,981870491076845706),(1486,819740354534367366),(1487,846779546229465235),(1488,118209782366361),(1489,5132048864340375616096115369599150),(1490,1094477526070599854),(1491,124806650757288),(1492,8412557571359201657000),(1493,106115422871725),(1494,1135041812513841332),(1495,133048558297169),(1496,106115489980585),(1497,8043694750228364476572),(1498,1058449279075877039),(1499,9298249015117093372074),(1500,1099011914909573335),(1501,8966117539351138852999),(1502,15089733908563463725062),(1503,8191345281055143190685),(1504,1932092074401251350),(1505,8670969634171383144587),(1506,68915671624569631903293594),(1507,1094478076094898346),(1508,133603213631623),(1509,8412557571358731862166),(1510,8412557571358731853959),(1512,66800641758581733673107611),(1513,16980353237),(1514,106115489824920),(1515,12282093703),(1516,9298262511619103187123),(1517,8781474434036232470663),(1518,1058470170803429546),(1519,8670987630975357599883),(1520,9298230999068712509610),(1521,118209782366355),(1522,37887521335113398277848252004816797830),(1523,118209782268039),(1524,71939166783244619765596315),(1525,1139513522210095258),(1526,1094495120404078731),(1527,810742502202212376),(1528,16617317556464519133319463504135274513),(1529,1053941280395296874),(1530,100617059377302),(1531,8633923006042299809964),(1532,824250002079711367),(1533,1288149350664855566),(1534,16980533480),(1535,1139516821147631786),(1536,1139544861982597307),(1537,70730351788211268782022794),(1538,15704998003),(1539,117659959230487),(1540,98967590600800),(1541,684577383084515351),(1543,68915413320611903080284176),(1544,139101174407328),(1545,1089970077414260850),(1546,3800277003555106373646),(1547,6862873374452842102831),(1548,9335110967618539217053),(1549,8966144560948835467414),(1550,1094502817254269129),(1551,8966167083895043580058),(1552,508960090381213718),(1553,1441257440317767727),(1554,183623408468015),(1555,4169450602748791193647),(1556,1396163716999208998),(1557,500954136914577836717814940053308077883402),(1558,1585384723088900182),(1559,7261929653993297648250395300323366),(1560,1441214007528095791),(1561,1441187618913443865),(1562,8412557571358731714695),(1563,138554371309709),(1564,968367938397724810),(1565,134702725259445),(1566,26391433494550),(1567,52780920610863),(1568,11142265801822079107086),(1569,292764765258956817),(1570,76473265958251212253388978),(1571,1876184),(1572,1099011913835569335),(1573,8191327264458147258515),(1574,1076485117055426698),(1575,1504258906229702670),(1576,157233317101585),(1577,133055269281878),(1578,123315045737123898500644930),(1579,963832448436150321),(1580,8781708649257690808459),(1581,1504313883556061198),(1582,64684431138816591129526358),(1583,71335294353921087464898728),(1584,1099011914439475347),(1585,963856087936098331),(1586,6751801097942045417486),(1587,1657386792259166225),(1588,8227639705780129030191),(1589,106115020071065),(1590,1135040162306613415),(1591,792729753094307879),(1592,8781654582419776725158),(1593,193528878473313),(1594,139104530170044),(1595,139104529817769),(1596,1139544311689871517),(1597,97025631923314147166126128),(1598,76473598089713781719760982),(1599,157236270161967),(1600,8929061901823508865193),(1601,12282282007),(1602,157242444013582),(1603,42041805156286080216497951413611749590),(1604,8781469930986696687784),(1605,71115726176401891744159424633119113230),(1606,15705260157),(1607,9335119983616638787737),(1608,7084333403972118593550),(1609,42041622480886404010206984958741176334),(1610,31435871654537908059422734),(1612,130873119879761644625207310),(1613,8781654582419776725127),(1614,9335079442421147672729),(1615,644050484868808726),(1616,123314123386407213708361757),(1617,31133049948863736691679246),(1618,1825580289944514897476308764278790),(1619,770141377353924622),(1620,6899906540166051127310),(1621,130304678666394),(1622,138554169589875),(1623,216198623187353617),(1624,13577312604388260847663),(1625,188022327369750),(1626,8707921671313585160331),(1627,508960088569380911),(1628,824256598142697606),(1629,68915524037110641659805842),(1631,139103590629532),(1632,842273747578863663),(1633,15705350259),(1634,74055672641001777280737450),(1636,1135026959375114256),(1637,4169432588352093691951),(1638,134702188167317),(1639,23689641998),(1640,436899746758737934),(1641,58035376159542709517516814),(1642,1134992875521056829),(1643,119857237327899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570095,get4 s2570095 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570095 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ce2df85d9153d 0x126419d845f0b95 0x229c3b1876b12aa 0xe7c1c58353073e) (w 0x1da41f680e70d1a 0x186c31c848d0ece 0x20a408985bf0fe2 0x17f43a580810ece)) (q (w 0x50c19782bf091a 0xafe39e85c68287 0xd4e3c480d10e71 0x117e038822918c9) (w 0x6be2c481af0b19 0x171e1598b7910e1 0x21ec2e38a2b0cdd 0x17f642f8c288b97))) (q (q (w 0xa9e2088491054d 0x20b663a85cb0b01 0x10ca42fc66b054d 0xdfc50d44338872) (w 0x276c0a7814b0a92 0xc020a5c0b505b2 0x10cc24b437f8bfa 0x15643d34433887a)) (q (w 0xada21eca950f46 0x1e8e16f85fd839a 0x49a455c11b18b9 0x22c24c1c0070012) (w 0xf8e07e80f707c6 0x276e0078ba917d5 0x334a50bc66f167d 0xadc0f9815108ba)))) (q (q (q (w 0x52c00581f385ba 0x1d22515c8bd023e 0x1f9441f808b01a2 0x47c19780810b0a) (w 0x1d241d681148117 0xadc12281c305f6 0x161404582bd056a 0x22f408f814b065e)) (q (w 0x130c24d408b8286 0x1e342344115871a 0x17f20a5c0810ef2 0x22c0a543ad85ba) (w 0x22e247832f01ce 0x22a0a5c11f03e5 0x1f3a045c48f170e 0x27ec41541f3832e))) (q (q (w 0xeb44f34469856a 0x22f408f8a2b1752 0x4a1d6c255117e 0x33c347868313c2) (w 0x5740af80170126 0x17cc2d5859b0b46 0x99414d85db0bde 0x2354103861f0c86)) (q (w 0x9d404082030b3e 0x6a424f820391f2 0x39c15b81c3075a 0x47c66088bf0102) (w 0x32dc34f429b865e 0xcbc14d82bd08be 0x5f419d860a8537 0x6a41c684990936))))) (q (q (q (q (w 0x2ea430f8643058e 0xe7c64c845f0596 0x1bd434887990296 0x20414d87790f1a) (w 0xcbc08f8cc1117a 0x31920a5c8bf120e 0x52c045429b8102 0x1a02045c48f0286)) (q (w 0x15b40d582bf14da 0x9940b781e5059a 0x167c10382ff0412 0xb341b8414b8102) (w 0x1a2434080d108e2 0xbfc15e814a857f 0x17642a982bf0452 0x52e3f885f90b7e))) (q (q (w 0x231442d826505fd 0x1e1c38887c90452 0x17e404086a316ee 0x289441642bf8fe2) (w 0x2c1148012858f 0xb1c15e82df05fe 0x17e40a582bf144a 0x48c090815d0fe2)) (q (w 0x22f40408101088a 0x12644228c8a858f 0x1a245b584710452 0x25f439e86e70d92) (w 0x12620a5c0810296 0x1a245b5808d0266 0xbec2d588450d92 0x20410388d50bb6)))) (q (q (q (w 0x9140e188f90267 0xb2e19782b5056e 0x1d2413482df14f5 0x20fc0e180d10576) (w 0x303a1b8c2bd11aa 0xb7c1d6c00b0022 0xdc411486a305b6 0x22f404082c70596)) (q (w 0x81a163c32f0296 0x97415981c30fca 0xbfa165c32f18ea 0x17e416582bd11f2) (w 0x16fc3f882bf0bb2 0x404222812102ba 0xb2e0c3832f0102 0xadc12281c30265))) (q (q (w 0x29dc3814133856a 0x1cf439a86c916d6 0x17fc0b780d11136 0xbfc46a883f0bf2) (w 0xb2c47c8133057a 0x204073814b058e 0x11ac08a4133865e 0x29b430f864308de)) (q (w 0x1cdc368839f02b2 0x4cc3bc878d0d22 0x123c197808101ce 0x8a464541158116) (w 0x1954009816b0c1a 0xa2401183e28267 0x4ca0a5c0d7137a 0x404091815d0b36)))))) (q (q (q (q (q (w 0x566166845e8267 0x80a0b5c6550026 0x73457382038352 0x70c660824b117a) (w 0x123c13a8133056e 0x2162163c32f0102 0x23e414d416b82d6 0x5ac16382cb857a)) (q (w 0x1564330416b865e 0xb1e3d189ff0c8a 0x22fc19780e70405 0xb1e45f82c68407) (w 0x2ea415b81c30405 0xcbc6608255058e 0x4cc0b582cb117a 0x123c197808101ce))) (q (q (w 0x4540a588bf04ea 0x572099c1430116 0x166c24c808d025a 0x326464586430b56) (w 0x9d40408229073e 0x1bd43c680e70d22 0x22c08a81330da2 0x155c3ae408b865e)) (q (w 0xbcc0a641158fba 0x8cc197413382a2 0x123c550808b02d7 0x80e0458137065e) (w 0x26b2119c0a91045 0xb1e45e84c50cde 0x3f2179c0b501ed 0xc9c1a789ad0502)))) (q (q (q (w 0x286c2a685490a7a 0x140c2c04371917a 0x130e177848107c7 0x15342a482c70e2d) (w 0xb1e45e8a1b1476 0x153443e81b916bd 0x2d4176804e8b3f 0x3c0058174809f)) (q (w 0x22f443e859f16be 0x17be3378cba8b47 0xa2412f81b917f9 0x1940a680ef050a) (w 0x168c2f7849f02fe 0x3da077c481117a 0x34c0088289036e 0x2d7a077c0ef0166))) (q (q (w 0xbbc261837118f2 0x53645e818b030a 0x5740c080d70c65 0xdc6080811d0232) (w 0x6041a780d701f9 0x54405b8063064e 0xa8c3ae40b7829e 0x130e1978c911996)) (q (w 0x11740a780b3016d 0xa6c15e83710986 0x286c2a687e5097a 0x2de1978081117a) (w 0xafc2d1c5570d15 0x4041b8815d0452 0xb2c19743718102 0x11ec03481508597))))) (q (q (q (q (w 0xb2c19780b706e2 0x2c01182f2816f 0x8e06b849f0512 0x1d8415f82a502b9) (w 0x12f414d84c30ada 0x22f450d854d0fca 0x32e215fc32f0102 0x47408c82cb82f2)) (q (w 0x2cc0bf85ee8233 0xa6c15e814f016a 0x11ec09980650fca 0x8c08c832f057e) (w 0x3ba032c8bd016e 0x8c08c804f117a 0x11f445e814d058e 0x50c101848f00ca))) (q (q (w 0x229a011c08b026e 0x41c00e895507e2 0x1b243448b6b0582 0xcbc0b580c918d2) (w 0x13e011808b026e 0x1d8434581590d95 0x117c2ab86a280cb 0x19619780651152)) (q (w 0x21145f8812f0931 0xe7c22f8c8b058a 0x1d5434586cb0452 0x20413a86eb0e9a) (w 0x2cc47c85f48167 0x194247832f01ce 0x22c09b8023009e 0x15b449087a48047)))) (q (q (q (w 0x13e2aa832f0ad6 0x13c032c4cd0f49 0x317a027c32f0aaa 0x5742e5810113fe) (w 0x176c07e859b037e 0x65c61e8209017a 0x20ec43e843d0f42 0x123439c8081188e)) (q (w 0x192045c4291476 0x12343d4808b057a 0x10e4408888c80cb 0x22e040839d1996) (w 0x1f742ad887d0fb5 0x10a441d84bd0116 0xcbc246804f00ca 0x19624687a4809f))) (q (q (w 0x8c02787e5065d 0x6e4336404f8286 0x22e144883b01fa 0x50c214804f01b6) (w 0xbbc59a404f8046 0x10a443e40b389fe 0x36c214808a816f 0x13c0e280228117)) (q (w 0x2354154815c8047 0x26f40bb404f8c66 0x20fa064c2b31106 0x20406882fb187e) (w 0x1eda077c1c3048a 0x1cec54c8253120e 0xcbc15a82b701de 0x3be247811f0f16))))))) (q (q (q (q (q (q (w 0x1cec068801d0d29 0x46454c8ca88233 0x47c07782bd10ae 0x204247829f0f16) (w 0x2c62077c32f0046 0x111409081c318ea 0x327461f858b040e 0x16fc2ec832f0f5a)) (q (w 0x1cec4be87f10bf2 0xb34611411d8046 0x1fc42fc811d0f6e 0xcbc040873b12fa) (w 0x1ec208ec0230daa 0x1ed415b855903b2 0x32437e82550246 0x50c08e88bf0296))) (q (q (w 0xaf408c411d8046 0xd7c27e84ea825f 0xb7c2ac82c70f62 0x2a6412a87b70f6a) (w 0x1bf40918cc10556 0xcbc2c288bf0296 0x123c077811d025e 0x8c3c5832f0286)) (q (w 0x4762f3827e81df 0x462097c585185d 0x310208cc73b0542 0xa8c0ae85bf0bb2) (w 0x20fa099c081054a 0x4cc027814b817a 0x1162027cc3f0102 0x2aac1b184ef0a4e)))) (q (q (q (w 0x4ce2c282890506 0x3bc3a9804f0231 0x13e011832f0f16 0x1ed42aa80b70f6d) (w 0x13c246879b0ab6 0x158c3cd40238046 0x3be2c28a8a809f 0x28ea08cc4d10715)) (q (w 0x9720a6cb4b191e 0x13f4310414f944a 0x5ae040820682b3 0x25644d886f0129) (w 0x1f520e2c19716f5 0x1f62101c7dd0aa6 0xa6e64687a90abe 0x2982150c5cd14e9))) (q (q (w 0x4432a42bf8cc6 0x2c12160c00f0016 0x1602162c2ef05da 0x4432342f388fa) (w 0x19b217dc00f0016 0x15d40ac41b7836e 0x7c45c64159917a 0x14aa1b8c58509d2)) (q (w 0xdc21f8c5291582 0x21f422fc1590946 0xddc2c044c38852 0x10ec2c2837109ce) (w 0x2f042f544cd8b0a 0x14a413f83af09a3 0x2c5c44a8533048a 0x1dd4246876501a2))))) (q (q (q (q (w 0x154c2ac87670eee 0x65c3b884a10abe 0x26222c5c7190ede 0x2c822e5c5850102) (w 0x273c51a45cd8b0a 0x1d2c2e68b0f0bcf 0x286c3ba8a3b0aba 0x172a2f9c76d0c76)) (q (w 0x18ac2ce861b1012 0x256c2f945cb8c5e 0x21f425145f38b0a 0x172c1fb84110be6) (w 0xfb43b7848f162e 0x1dd22f9c73301a2 0x12343b3855b016e 0x4ba05bc5f30eca))) (q (q (w 0x17a40e1861b1012 0x3440cb827f023a 0xe4c30e8c4e825f 0x188c2b883190ca2) (w 0x26c29783bb093a 0x104c1d7812f048a 0x2c5c1fb83f9082a 0x1d9404085cb01a2)) (q (w 0x15443b38775091a 0x162c05b87770aaa 0x1c643b487630ed6 0x26e01187330ede) (w 0x151a05bc24504fd 0x2dc159412f8a6e 0x5342e68b0e816f 0x15742a8874b0eee)))) (q (q (q (w 0x12343b3414d8eda 0xe743b943198eca 0x162e30d8c4f0777 0x154c3a5810d0eed) (w 0x26c2ac87750ac2 0x172e01184a10ee2 0xb1a1d9c3b31199 0x6143a58777010e)) (q (w 0x123c0a6855d0aa2 0x536011809b07da 0x534045c08b0ec9 0x1dd42e5809b0286) (w 0x151a0a6c4a30046 0x25bc37842c78a46 0x155c3a58bc9117e 0xfb4247890b0eee))) (q (q (w 0x8c0a1808b0eda 0x110c2c040238136 0x22e2c284e706e2 0x8e2e580230299) (w 0x133204dc9c112d5 0x7bc43841438116 0x13365128a2c829b 0x172e582856117e5)) (q (w 0x30143af85610fad 0x9740548c928bd3 0x2c7c5fb853f1746 0x7bc51645f3865e) (w 0x20414e85f30316 0x17a416b8b49043e 0x17ce1978023087a 0x1e5c2fac5590f25)))))) (q (q (q (q (q (w 0x1ec42ac87b48bfb 0x2fda2f9c5f30c17 0x2944513818b04da 0x18362a685470856) (w 0x1f7a310c5511959 0x188631087d70aa6 0x2044be45f38be6 0x18ae083815c8c47)) (q (w 0x18ce1ab81091221 0x10b41f88187098d 0x195643e853317fa 0x1d6c36d80810c55) (w 0x1d440408bfa8cdb 0x15844be87308e07 0x128432a47178cda 0xb945d346558be6))) (q (q (w 0xf1c205471985d2 0x11944288a969013 0xba417285ca905b 0xa744a8871690af) (w 0x1d4651485b8102 0x22363e6869d0f26 0x1d0a462c2d70611 0x464103488d911a)) (q (w 0x190c31c859d1136 0x2d2437285f28233 0x311232ac6550046 0x14aa2e3c87b0b8e) (w 0x126a466c26904e2 0x1c0a08cc88d0232 0x104408c488d952e 0x6f414e80810a9a)))) (q (q (q (w 0x7dc10f832f0b96 0x8c184830d18d6 0x2c142ab87128233 0x46441d81bd0b97) (w 0xc340fb865518d6 0x1d8208cc0230612 0x2732483c5610aa6 0x7dc08c82f5030e)) (q (w 0x19540118309061a 0x8b42b486a28233 0x18e428a850f0932 0x1c5c2df87f11182) (w 0x12f4040829d0406 0xfc42d84110a9a 0x20b45fd86ca8e2f 0x1264321880f0e06))) (q (q (w 0xa7438b848d08ce 0x8c08c81630102 0x1e4a08cc655065e 0xaea38bc7990aa6) (w 0x21c4337852f089a 0x243c52f485b974e 0x161438b801b074a 0x260424d8643101e)) (q (w 0x6f414e854d0822 0xc34594848f10b6 0x6e18482d3117a 0x123441d81bd142d) (w 0x260418482d30036 0x6e1868b29117a 0x8a1d2c4110815 0x195408c85f30036))))) (q (q (q (q (w 0x1c5c246829a8037 0x216e11686a28be7 0x6c2f9c0030be5 0x6e2c286550232) (w 0x4663d885610ea5 0x154c3db46558036 0x1ec401188c5121f 0x1eba32ac6550036)) (q (w 0x1e6c246878b1946 0x1ecc5c987e10c66 0x58c36a873b0f62 0x1954040801b0d2a) (w 0xc2200dc32f0046 0x2ff45af465590ae 0x195442bc1bd036a 0x17ba32ac30d1822))) (q (q (w 0xd4422c45ef8022 0x40456f8af7118b 0x226c2998acb16ae 0xa2431c8b41199e) (w 0x3c424d848f050a 0x17bc2cf84110852 0xa7417482e5117a 0x261c19786550102)) (q (w 0x2e3a32ac01b0046 0x297458f823d0a66 0x11744448b5e9313 0x26240fc8581166a) (w 0xc1c52e821f065e 0x8c040829d0caa 0x160232ac32f0036 0x155c3ec48899386)))) (q (q (q (w 0x19544c4c9070eb6 0x48c3d18be48cab 0x32443d80d71556 0x123c064c8bf05ae) (w 0x166c4b847a381b6 0x2ea44b8c5db09ea 0xa240c981b50412 0x87c04087a3050a)) (q (w 0xcbc16b8b4910f6 0x1e8e32a80230036 0x1b444e0c4711841 0x2f406d87950f32) (w 0x16142f9830c93c3 0x6d4504860c8be7 0x17cc169823d037a 0x8c00d86550f46))) (q (q (w 0x8244b8823c8c1b 0x27841448193036a 0x87c30683090006 0x26043d180810be6) (w 0x6c19785850caa 0x77c36a45f38046 0x17cc08c41df82c6 0x8c5a4890e8c1b)) (q (w 0x6d420f82828cab 0x161418489cd05ae 0x11144bf441f8046 0x6d460484f503f2) (w 0x107c00180c90512 0x18cc3cd848d0f16 0x1b5432a869514ba 0x1ec43d9860d1302)))))))) (q (q (q (q (q (q (q (w 0x8c2c2801b0be6 0x32625883708037 0x1b6220fc4710ced 0x20401f86c91946) (w 0xc340de821f1076 0x18364d0849a8be7 0x18ac32ac7f10c72 0x261c14e85f30102)) (q (w 0x25f22f9c30d037a 0x123401f87a38caa 0x1cc4365882d0ea2 0x2044c3829d0be6) (w 0xcbc4e6830d037a 0x2b5410445f38046 0x5742df85d9121f 0x1b5434a8075020e))) (q (q (w 0x261c2f9873b0ea6 0x8c197830d043e 0x215616188548be7 0xdc45ca84b110e1) (w 0x1f4a4b8c585174e 0x155c04087491946 0xe742ab87dc930f 0x3444e04987930e)) (q (w 0x1b2c3b0875d1383 0xfc63589870e62 0x27863d18748930f 0x27842ab87a30e61) (w 0x25c40de829d0102 0x7dc00d803f130e 0xcbc186821f0612 0x17023d1c5f30046)))) (q (q (q (w 0x20ea4c3c30904e2 0x1e8c4c38971037a 0xc3418481f70036 0x1eda3d1c5f30046) (w 0x1e8c4c3c7530aae 0x2e1445345f38be6 0x1a8c5bb86e1020e 0x107c3b047a38aae)) (q (w 0x107e398868b0d96 0x15d400883f115f9 0xba438c83710962 0x242c22f437185ca) (w 0x8b457143f18312 0x15741f8837088bf 0x32842d3801686e3 0xcac2d4861b0c72))) (q (q (w 0x19dc0d485bf0fe2 0x1d744be80d1045a 0x1d543458b050d96 0x39c1b887310e9a) (w 0xfc17282e9065e 0x2040b1801b091e 0x8c18385f3065e 0x2fec44686ca802f)) (q (w 0x6c261801686e3 0x207a00bc023060e 0x18e424c845d16d2 0xfc62df87f11182) (w 0x13fc11e81bd0ca9 0x18e424c845d0b02 0x130e181829d0fe2 0x25f40ae8b6d0e61))))) (q (q (q (q (w 0xcbc04081630986 0x12341f883708987 0x58c00d84c3007e 0x87c14e832f0102) (w 0x17cc00b80230606 0x41c1a88910802f 0xfc3d1841e86e3 0x58c00b8855091a)) (q (w 0x243a00bc0230be6 0x16fc2ec87b30fc2 0x1cec3a9869503be 0xcbc2f98081002e) (w 0x155c3ef40178046 0x15443af43f18aba 0x4a1f8c3f10ec2 0xb04277864706e2))) (q (q (w 0x21c40058011001e 0x2c145d38b8d0962 0xddc46f42c18b0a 0x2dfc50b43718afa) (w 0x21c220fcba70b0a 0x2e9c2c280ef16fe 0x1f0c4e086d68987 0x2e5424688710bc2)) (q (w 0x2e9c6048713083e 0xb5c16882d31522 0x113c5d945a78b0a 0x8f450081cf0c62) (w 0x16144c085a7060e 0x5c011832f0036 0x17ce14e88a08b4f 0xca405d8809144d)))) (q (q (q (w 0x6fc07d85f307d2 0x61c2e0883b0852 0x190c407815f017a 0x2044c0829d0932) (w 0x123c2338ae905ae 0xb5c19785a71302 0xaea1f4c0170046 0x81c0e18b950a46)) (q (w 0x190c667859d0202 0x151c2088a510936 0x161410f81bd0a9a 0xa740408185030e) (w 0x3d40c981c08be7 0x12f42ce854d0412 0x8b424c8a110c86 0x1b443cc869108e2))) (q (q (w 0x17cc18680030f2a 0x260414e80810b0a 0x1e2a2f9c2d701eb 0xfa424685f30736) (w 0x169c00b832f0036 0x20ec247439b8046 0x70c442849a87d3 0x2ff42a68a2d0822)) (q (w 0x15fa2f9c307043e 0xacc222844f198a 0x19562c289ef145a 0xcbc040829d0be5) (w 0xfa4246818701ea 0x169c1cd8307037a 0x8c00d832f002e 0x195453585be81eb)))))) (q (q (q (q (q (w 0x1cec3c5800301da 0x6f41f4848d01ea 0xe6c1848307043e 0x5c2d381870102) (w 0x13240118585065e 0x32433740178036 0x12c42f740c9974e 0x22e17287190116)) (q (w 0x25c4076c2691359 0x6c00b848f0116 0x32207ac1f70046 0x7dc07a8ba104d2) (w 0x22a064c0170036 0x34c0ba408b85d2 0x3d61428283137a 0xe6e1448bf91555))) (q (q (w 0x8b434581070d01 0x20436243e995be 0xfa45a9838a8b4f 0x3d41cd81930b4e) (w 0x7c44618cb506a2 0xa74076897103f6 0xc3404081630b0a 0x123c045832f0192)) (q (w 0x261c011801b002e 0x6c00b848f0116 0xa744b9408b8046 0x22cc48845a78102) (w 0x119c2d387b30d2a 0xb0446182e906a2 0x22c2468ba104d2 0x1614064830d02c6)))) (q (q (q (w 0x8c00d8017065e 0x18c41b885808117 0x161442a823d03f2 0x22c183894d0036) (w 0x318c3a740c98046 0x20414e838a8583 0x77c34a43718c3a 0x176c2cd83710ea6)) (q (w 0x3d41cd81930412 0x7e43188cb506a2 0x204064823d03de 0xc244a68307043e) (w 0x6c2c2832f0116 0x26b2045c023002e 0x2e9c25884e90556 0x161416882d30bde))) (q (q (w 0x73c5d986308193 0x123c5d0824b083e 0x30f445740f58b0a 0x26f444180bd0326) (w 0xa0efc2850506 0x16145d485e110f6 0x113c31840038496 0x28a40ef80031402)) (q (w 0xc24183821f01ea 0x22c45f89810192 0x8c00b801b0b0a 0x1a0441686928007) (w 0x3260dc883a8117 0xc24780db0512 0x4fc09940f5802e 0x70c22e841101fe))))) (q (q (q (q (w 0x18e410384990936 0x57c2df87f10bb2 0x2d7c05e8987053a 0x87c0dd81b50512) (w 0x61c0b182eb061a 0x5fa099c081093e 0x3c42cf41df86c6 0x13aa1b8c1870512)) (q (w 0x70c1c5835102b2 0x16fc30f85d90416 0x16141f4815d1022 0x22e20acc29d0102) (w 0x18740ae82c1189e 0x56410485db0b36 0x20414e83710326 0x61c0c282f5091a))) (q (q (w 0x229c19687ae82b3 0x1e2c36a8b93020e 0x5643a987b30d2a 0x3d4099848d061a) (w 0x8c00d8017065e 0x4cc17a88570006 0x6140c3801b01ea 0x8c00b832f0006)) (q (w 0x4ce078854c81eb 0xc1c0de81b50512 0xc07a81598612 0x2e5207ac023002e) (w 0x128c5a483070556 0x2e841448255036a 0xdc60c2858501b6 0x76465a8c3700c1)))) (q (q (q (w 0x61416b817f0246 0x22fc1b8848f03be 0x21407a8159093e 0x8c00d80170006) (w 0x5e07280fa8007 0x6e17482e50bdd 0x15fa011c0f10511 0x158c3af40f589f2)) (q (w 0x15743d341598ab6 0x1ab21b8c1590ea2 0x1b021cdc6b50ac6 0x1cc220fc6b50ab6) (w 0x10ca2d3c7390ac6 0x1bea219c0c5082e 0x17ce008800f0016 0x254217dc7c305f5))) (q (q (w 0x19de4318655873a 0x2041ce810712a5 0x1b5e35286bf0d5a 0xf9c389c32d0f9d) (w 0x1b5c3d1c0810cee 0x254a404c1ff0006 0xb04442c081073a 0x167c20888090f2a)) (q (w 0x2d9416b82e50036 0xc5ea81ff0006 0xd5c336480983fe 0x126c321880f0e06) (w 0x204148839d151a 0x2d042ba8b470286 0x104420182850512 0xb5c172801b0b3e))))))) (q (q (q (q (q (q (w 0x20242468cbf17aa 0x17ca00dc1ff0006 0x4f42c041438f3e 0x203c642820886af) (w 0xa7444445f38b3a 0x8f2336c2eb03f2 0xc1c321866d03fe 0xa74306466d85d6)) (q (w 0x17cc321866d037a 0xbac183821f0102 0x16b4074401b8036 0x15643b840e9901e) (w 0x12343b2466d8eea 0x20261dd849a8e07 0x82c3a588411031 0xa243b381931052))) (q (q (w 0x1d9405e8101091a 0x203c431815f02ba 0x156c3b348198b3a 0x21f424688298eea) (w 0x202420884170eca 0x1abc2b388190c86 0x7fc001801b0102 0x1d9c20b87029033)) (q (w 0x2a5c18c47038936 0x20b4381431990c6 0xc643f886390776 0x1abc04088190d9a) (w 0x6e0ff80030036 0xeb218cc87117fd 0x1c40af43ad8d32 0x20660fc823c8e07)))) (q (q (q (w 0x190c10f80810be5 0x125c2318b769113 0x17cc42f488d8936 0xa7424c84630fba) (w 0x222410f8081111a 0x1a4c246869090bf 0x1943ca488d873e 0x19ac24d8499054e)) (q (w 0x20410f85f3111a 0xa9e14e849a80cb 0x268425e829d112d 0x17cc33582a7082e) (w 0x19410f81ff0006 0xc1c42f88890102 0x1b0c20b879880cb 0x6f45048a588be7))) (q (q (w 0xc395485f836a 0x1940fb82e703fe 0x7fc45e80ed0bde 0x241c2d940ed80ca) (w 0x215422c835103be 0xc345ab8257028e 0x67c0da854714b2 0x2f414482850372)) (q (w 0x61c439815f0202 0x190c407808105aa 0xa9e0768065054e 0x1e922d9c9eb08b1) (w 0x186c2d9869308be 0x57a22fc29d1182 0x2f45ab845f0b7e 0xa2414181470276))))) (q (q (q (q (w 0x12f40de81b9061a 0xa9c20885490a9a 0x3b4040806505aa 0xa9c2188854854f) (w 0x217a153c06505aa 0xc395845f830e 0x61c15382f503fe 0x19603280ed030a)) (q (w 0x1dca076c4170d75 0x1abc153c4170cee 0x7fc001801b00ca 0x1d942468aee8b67) (w 0x6e00d80650b66 0x2012032c8bd0cdd 0x22522d9c081053a 0x105c3d146778cde))) (q (q (w 0x1e8e262842e8e57 0x20165fe887d14fe 0x274c49f84e10ce1 0x38c00689ab0146) (w 0x9545e48587050a 0x1f542b0875c8ce3 0x21ce19683e690bf 0xc1c0fc82f302c9)) (q (w 0x9448942f38612 0x223604088729113 0x38c4d580a308b5 0x225e1418285033e) (w 0x14bc0cf83c901c5 0x2922450c283050a 0x11f45a782b508ea 0x3a430f48b9823e)))) (q (q (q (w 0x3a61a88a8d0716 0x116c229813d02c9 0x60406f864091bf 0x19bc48c88df06c6) (w 0x95c11a83c3116a 0x39c39589ad049a 0x8d60ff82f90036 0xa24207802f1561)) (q (w 0x22d60ff86a88c83 0x8d611a82f90036 0x225e45084df112d 0x2d5c2a487a30a8d) (w 0x117466847a38782 0x3a422d84530202 0x6c348822d0f46 0xe7404080e705f2))) (q (q (w 0x8d43ca88970e56 0x6c395858701ce 0x296c40d40e985f2 0x2041ce80e90f26) (w 0x1cac3cc874f0f2a 0x1fc410087fe81d3 0x11745b1815b066a 0x77c47e84530202)) (q (w 0x190405e80df01ba 0x6c45a82018786 0x3a611a80e905f2 0x31fc3f886391859) (w 0x1e243cc874f08c6 0x151c21284c6846b 0x10442d947a38a92 0x131c05e854d1037)))))) (q (q (q (q (q (w 0x1e8c5ab8b630c82 0xbe400d81ff135a 0x7ec0fc8306912f 0x3082450c1d109da) (w 0x225c11a48df88c6 0x21e244bc72b01d2 0x2f40c282831036 0x2d5c38785489217)) (q (w 0xcd440d8404921f 0x37c485890f16c6 0x206e17c801b017a 0x19040dc8b570a8d) (w 0x206c485c2850512 0x8d444b82f90036 0x2452074c0e90e56 0x190c270880f130a))) (q (q (w 0x10441ff8497127e 0x119c2a68587017a 0x80418381b905aa 0x28243718ba50ce2) (w 0x1c3a100c255050a 0x153449f86710786 0xa0c0dc82850942 0x80612a82010dc6)) (q (w 0xbe400d81ff01d2 0xb8c18340e981ce 0x62c4e6823d02ca 0xb8e0ff89ac846b) (w 0x29412f81ff0469 0x8d607480e705c6 0x31b2304c2e70c11 0xa14338c289117a)))) (q (q (q (w 0x225e1cf86a09037 0x206a487c0810411 0x115a11ac0e9046a 0x6245a1481b86f2) (w 0x8d4074818716be 0x16744a58306846b 0x126c0b2864305aa 0x7fc040829d139a)) (q (w 0x252e05e85b29233 0x177e45e85df1359 0x25464a581ff01d2 0x131c18e834b13b1) (w 0x25c64d6824b14b2 0xc344c2c2d502c9 0x8d44a8845f060e 0xe7c596495181ce))) (q (q (w 0x237c3ca49c18c72 0x25c246fc7990f12 0x274e11a80e903fe 0x11542088a5511bd) (w 0x2b2c15683dd017a 0xc1c2a082890506 0x117c2a685491686 0x61c20882f90036)) (q (w 0x76427745418312 0x25442a089d291bf 0x3a639580e9046a 0xbca11ac3c30c81) (w 0x293c58f42f385d2 0x21f438785288a83 0xbac16049518a66 0x6d424d8307199e))))) (q (q (q (q (w 0x1e542f08081073a 0xbe400d82f3046a 0x8d6142824d0512 0x1d3c3c481131109) (w 0xba439142c18f2a 0x19045ab8b4085e7 0x1cac07382350582 0xa2407482f90036)) (q (w 0x2d0211ac94b050a 0x104443e42c18a66 0x26b40da83068e47 0x1c8c11a474f8506) (w 0x9b412f423581d2 0x19044d589ad0f46 0x6c0ff894b1216 0x22162fd864185f2))) (q (q (w 0x68c4d6800904bd 0x152429f8b5f0372 0x7fc44284110a9a 0x8d611a80e90e56) (w 0xa240c981b51231 0x97e16b83071296 0x594511813d1401 0x15340de89ad1752)) (q (w 0xb5c43d83070612 0xa240da8ba88e57 0xb5c43d8b49050a 0x161c395850a910b) (w 0x6c0ff825f0822 0x8d4073825f85f2 0xb9c2f740e981d2 0x8b4443423598d6)))) (q (q (q (w 0x2532395c0710912 0xc1a11ac8bd046a 0x1b0a485ca5d04e2 0x3a448cc6ad0aae) (w 0x6d44a5828893a7 0x252e0b18235061a 0x5740c983e9121d 0x2f42ce880f0512)) (q (w 0x252c24d85b30c86 0xc322d9c29d0102 0x8d60b18235037a 0x17431c8b670931) (w 0x2aac34388a10fe2 0xd3c07d80bd01ae 0x131c5ab8b47199a 0xa7445e89ad0cde))) (q (q (w 0x153411a8a3f0a92 0xbe400d85b30822 0xc1a450c9d303fe 0x22840c281bd05ea) (w 0x10442a68a3f046a 0x2d7a11ac9d30b66 0x15222d9c8bd1686 0x242c2ef89cd01e2)) (q (w 0x274c11a85b3030e 0x2b4561423583fe 0x10342048289005e 0x2d7a2d9c0db1742) (w 0x26222efc9ad1706 0x1ae463c4235846a 0x3a411a82eb129a 0x200415f854c8d73))))))))) (q (q (q (q (q (q (q (q (w 0x64c39582090822 0x1ae41d4807116be 0xc1c10f867f14ba 0xbac4a686bf03fe) (w 0x1b5a15fc0e9046a 0x3a411a887d0822 0x157436046b9857e 0x1ae607486ad0d72)) (q (w 0x1b9416080230619 0x8e11a86b910fa 0x20411ac39d189d 0x1cae3ed87d10daf) (w 0x15743ae86d70eb1 0xfa410446d78e56 0xa240c9808102ba 0x16744078687017a))) (q (q (w 0x187c36b85fa87d3 0xafe15f802307d2 0xafc2d984110c81 0x8c17c801b03fe) (w 0x154436040238d72 0x7fc3618201057f 0x8c07482f90036 0x6e4099830c81d3)) (q (w 0x28243718ba5050a 0x8c07481ff04aa 0x1eac22a86248403 0x3c406d854911e2) (w 0xc341418289055a 0x61c22f8b43060e 0x7fc45e88bf12e2 0x80401182f90036)))) (q (q (q (w 0x20cc10340e981d2 0xfa62a887988403 0x2d222d9c1d90595 0x97c0744641974a) (w 0x197c285425f8046 0x25fc4f7858717a2 0x190411e881903de 0x2d2417c801b03fe)) (q (w 0x3a412f898105ae 0x4cc44246418046 0x6f40c282d70612 0x8c5a4864104be) (w 0x105c3ca402381d2 0x2d643c940e98d7e 0x1a9420b86d08267 0x190603a86a084bf))) (q (q (w 0x1f92352c48d1775 0x12bc60f46b983fe 0xb1617082c4895f 0x2e7a36bc5851935) (w 0x1614638472b814a 0x12a625484c08fcb 0x22e2260c4ab09f5 0x2f4415b44fb85c2)) (q (w 0x228645e8b429067 0x27ca2cfc1870b3d 0xe7c62748b989fa 0x252e02c8ad2921f) (w 0xf341ed83211409 0x7d4438494d9662 0xc663378318935b 0xd124e9c1ef03b9))))) (q (q (q (q (w 0x344a549d9961a 0x279e196875893c3 0x27ce350855d0d15 0x2806360855d0d59) (w 0x313a20ec41d0d15 0x117c2f74a058c36 0x117e0fb88bd05a2 0x1de250bc3a1189d)) (q (w 0x7ec5ca4a279966 0x67428488909457 0x29261298178946b 0xc2a527c50909d1) (w 0x15443ee430b85ce 0x272252dc7db14a3 0x61c6404a5f8652 0x29ae1e1845294c3))) (q (q (w 0x29b63ac85630f41 0x164a53ac2e5060d 0x1574609406f80de 0x15743ac4a77960a) (w 0x15743da4a8b8fa2 0x15743ae4a918ea6 0xc32550c7db1533 0x2fc0374ac18476)) (q (w 0x94c5f1406f8182 0xa0c10682b29587 0x3744474ad59752 0xadc16f89da911f) (w 0x2b8e0ce8a0895bf 0xb6c16f8123126a 0x9540e98bc70576 0x2b7c0e689da95cf)))) (q (q (q (w 0x276e2788582839b 0x2352469c2bd11a5 0xaec15a81c3057a 0xad4129817695bf) (w 0x330c3e34afd856e 0x1fe63fc82fe9633 0x115c1d7845d1351 0x277428a49a988b6)) (q (w 0x28e44128ca093bb 0x2cb60eb8c58904b 0x2cfe0ea82530575 0x2d0e3a585630ecd) (w 0x1e925a9c47d08a9 0xaea5abc75d0ac6 0x2d8e59f81d502f2 0x2b4e02f800d15a5))) (q (q (w 0xada534ca6915f9 0x2a12569cafd15a6 0x314c3cc4a8584da 0x1af42ac86c096cb) (w 0x1f442ac87cc96cf 0x2e142ab89e696d3 0x1ddc23886cc96db 0x2dee1cf869296f3)) (q (w 0x2dfe05480ab0a5d 0xaea1d9c3b90765 0xf1c29743b983a6 0x94c4f64b8384ae) (w 0x2e1e1af845293db 0x115a559c0dd1565 0xcd25c6c35f0246 0x8ac42e4347868e)))))) (q (q (q (q (q (w 0xf14474485d903a 0x2e1e5c38908971f 0x16225cfc22b0a21 0xc9a085c10b021e) (w 0x7640bb410f8f86 0x22e40f8865e8f87 0x1dbc60a87329173 0x942064ba38102)) (q (w 0x1cc3514ba58052 0x6960d28c329767 0x120a5bec4ad16f9 0x12625ddc31b063a) (w 0x27061cf80751382 0x2f061cf88511371 0xcba5e7c0c31841 0x2f560118bd196c2))) (q (q (w 0x31ac1858ac1174d 0xccc211430b82c6 0x1cbe18d872e8847 0xa509c0df1425) (w 0x157c3cd4be3842e 0x21f41614be58f62 0x2fe6061882097e3 0x2252602c2f30941)) (q (w 0xfec5254c0d8942 0x303e14f87f49497 0xbc260fc22b1115 0x230c16087390cb2) (w 0xcbc17e85090526 0x1e94321822b0c02 0xa7c3b384971116 0x10a435a82bd0822)))) (q (q (q (w 0x12141bb85630f36 0x303c29983df158a 0x308e5f8845d0586 0x2c4198810b0269) (w 0x197430885c5008e 0x28440f487e30cb6 0x226c46084bd12d6 0x18e431e8bfd0b6e)) (q (w 0xe7451c81a90c86 0xbcc17287a50286 0x1ad436987a11846 0x1dec3ce86f90f36) (w 0x2b141b482bd0ac6 0xf7c2b3845d090a 0x2fc421482c30a66 0x1db2085cc0f0992))) (q (q (w 0xaf4175832f183e 0x2df443d810f0a12 0x42c240847f0f5a 0x10441ef8425181e) (w 0x42e22e82c317e2 0x43e34d81970d11 0x1afc3a281f317f1 0x9440e4866e83e7)) (q (w 0xcc61cf89768587 0xad2308cc4b1675 0xa12161c2b70586 0xe743ea47ad8e1e) (w 0x45c0bb82b292ef 0x24fa5bec11b1056 0x28e25f8c2550f5a 0x8ac3ea4bf9908a))))) (q (q (q (q (w 0x307e0de8216981f 0xbf410f82bd1615 0xdf41bb88929847 0xf6c1ef898c985b) (w 0x1d1451c873a985f 0x1d245e786c2986f 0x30fe2aa8ae50f6e 0x310619183250905)) (q (w 0x31161ed83e51891 0x312e3e781970e89 0x2634629c5210a91 0x2fe65fc85da931b) (w 0x263427681c3040a 0xa4c4234c598456 0x1b0c2148c5898bb 0x1edc3a4819718ba))) (q (q (w 0x155457287770fa6 0xcbc1bb837d08ba 0x30bc2418855185a 0xcba62cc29b1776) (w 0x21544c08c3f987e 0x121c22e8c5916c2 0x10844cb4c598536 0x30fa4cbcc410906)) (q (w 0x21544cb8c2d0006 0x30fe62c829b08ba 0x26bc06f87c309d9 0x24523e1c5b9131a) (w 0x2fc42708bc70282 0x2eec24385870f86 0x3114241837706fa 0x16ca0a0c29b187e)))) (q (q (q (w 0x16142758bc91586 0x120c1be83770282 0x30fc14d8855188a 0x24842b588988283) (w 0x1e943b3822b0102 0x1174616871f032e 0x1e6c3d089970ea2 0x1ce408587a90536)) (q (w 0x30b44cb456b8282 0x1c7c5e787a48b67 0x260435a879b0b66 0x121c22e87390ad6) (w 0x42c0a087510536 0x64c2e98044890f 0x13dc50485c50b3a 0x248414c82970c86))) (q (q (w 0x1e9411588471472 0x11743b38ba10d6a 0x1ea437c879d0992 0x30b438f879b04aa) (w 0x1d442438c450906 0x8c0a0829b0216 0x1e6c2418c2d0e3e 0x5043a88487188a)) (q (w 0x1d6a022c10b0536 0xa4c4df41418abe 0x2b143568643057a 0x10441ef8429092e) (w 0x1d42241c75308ba 0x15220a0c10b0282 0x120e3a585330906 0x120c240842110f9))))))) (q (q (q (q (q (q (w 0x4d2241c7310eae 0x16242e281110162 0x1f8c0cd865b0cba 0x284450184b703d2) (w 0x2bc0d48bfd097a 0xaf438c85b70fde 0x1ab41b486430c72 0x10a42108493158a)) (q (w 0x1b2c2a4841107be 0x1bac3ab856708ba 0x14cc3a687550ea2 0x1d741ce8759093a) (w 0xbac63c40af8ea6 0x132431d8483015e 0x42c3ab87310282 0x219c34340af808a))) (q (q (w 0x4462af87708163 0x7a603982370ff9 0x1ae41d080750bb9 0xc02241c7730d1a) (w 0x157c35a44879846 0x299c39c44f78d7a 0x1ecc31986948ad7 0x16ce3cd86d50f62)) (q (w 0x319c088c1110ecd 0x1b40458bc119ae 0x2ff416084bd042a 0xa7424b863d1182) (w 0x10443378c770b66 0x152416f82ab0646 0x14e45478ac5090a 0x11742c384a11656)))) (q (q (q (w 0x1aa40228533015e 0xc8e5d386768117 0x22c2998a4b0a91 0x65c44c408b808a) (w 0x1ae439d87690f5e 0x1d9c40386cc8b67 0x16cc24b888b0c86 0x152420886b90102)) (q (w 0x1cbc6178ac5057a 0x14cc22e8b61065e 0x20f22d9c0450116 0xaac2a485b787f6) (w 0x12142bc837709d6 0x19f42c28533158a 0x14cc057808b0b66 0x10842a4408b808a))) (q (q (w 0xb5c600887b06fa 0x11429980af0116 0xb8443d8c788117 0x22e02280af0116) (w 0x2be52b805b178d 0x30c22d9c4bd1405 0xb7c52045c58fe6 0x24a451f8b048c67)) (q (w 0x1204059847f0842 0x1a2a059c7570a66 0x1b2c3a981091782 0x11743a881410166) (w 0x21f2059c0450216 0x14cc12a8c490f5a 0x116022808b0166 0x872045cbf51795))))) (q (q (q (q (w 0x94c1408179004a 0x42e0128bda8167 0x203c0a0c9b90d41 0x196e4cf86528903) (w 0x1cc232ec66707e5 0xbc0164667982e 0xbe0cb811c805b 0x152233bc08107cd)) (q (w 0x21ac1fc467d8a6a 0x1e4457a87408e33 0x1d6e452815e8e3f 0x1e423d6c1971879) (w 0x313a3e1c737182a 0x1f445d780730eb6 0x1d6e35087970fb6 0xe323f1c07302bd))) (q (q (w 0x8dc350480794be 0x1cc11b883e908f 0x106420d860e90cf 0xa4c0f486a08837) (w 0xa6614c859483d3 0xe32435c7f302b9 0xea4047498d8102 0x267e1d486a0932f)) (q (w 0x26be40787e30d41 0x74c0918aa90429 0x28464528af6937f 0x131a525c0730d41) (w 0x211424b4a5f958e 0x2a3e63d830094cf 0x2f12559c48d1565 0x2e240af4af5823e)))) (q (q (q (w 0x1a1a595c071160b 0x540d746558caa 0x574049804103d6 0x1c40af808d011e) (w 0x6ac467401584ca 0x81c0498049003e 0x16740af815d0412 0x164a0d7c265101e)) (q (w 0x81c049801f0092 0x2004343815d0412 0x2ac200fc0810fe2 0x12a2024c0091356) (w 0x16043ef41eb8362 0x117415e84f10ade 0xc040d782fe8953 0x2d3c31241af8c02))) (q (q (w 0x2444350456f87e2 0xd4408087db119f 0xc743e388e116a6 0xdc25c4c3d90ade) (w 0x15bc1f08b89138a 0x28421343e187b2 0xcb43e844278f8e 0x1f6c1ce89630adf)) (q (w 0x1ed43cb83510822 0xdc41ae85e89713 0x10841bc858105c2 0x10825ddcb890f8e) (w 0x18843128bc586ba 0x2e263e38b891776 0x2eee1f88bbf0c49 0x161a5e5c7c70841)))))) (q (q (q (q (q (w 0x2f6e4bf82b709ae 0x6bc3358cb10f69 0x1f142c084f10102 0x1dd4115870d0f0a) (w 0x1f6c540872d17b6 0xc045cb82fe97b7 0x1fc42ec85f90412 0x2040ae82010b7e)) (q (w 0x128c5994b978456 0x1f143ed8b97065e 0x40414f85670e1a 0x2eec170843d17b6) (w 0x2f6e5c48bbf0252 0x253c51880230f69 0x161c28484d70e5a 0x2f6c3ba897f0afe))) (q (q (w 0x2eec1708bbf087a 0x13f42104a319712 0x2f2c27e865e97b7 0x256a5f8c5e903b6) (w 0x14245e58c158946 0x17a44fe8a3717e2 0x2e245dd8a3106e2 0x76415b43e187c2)) (q (w 0xdc408d862505c2 0x9ac2134a31968a 0x14c02f81530572 0x2e345a78bbf07b2) (w 0x17a421e811b05c2 0x9ae1f08a310c42 0xc9c27e88b90b01 0x12342298457077a)))) (q (q (q (w 0x234a1f0c7c710ea 0xdbc3078583003e 0x1454289833d09e2 0xf745d7898d0716) (w 0x6bc335861f07a2 0x1e14386822b0102 0x227c24d401f8f8a 0xaf44ed433d873a)) (q (w 0x180446082ff1962 0x8ac24d86430c7a 0x159437b43d1873a 0x109e11486a087bb) (w 0x15962de884f1851 0x28ea2c1c22d0fd9 0xbb451e46f78822 0x1fb637b896685db))) (q (q (w 0x67414180b30511 0xfda44fc50903aa 0x15be31c886f0ade 0x3142b788970935) (w 0x1ed42b7c6c116b6 0x19142518b2c9173 0x22e42c285d5117e 0x2cda45cc48d0f2e)) (q (w 0x234e3e38c131752 0x30b4252844506c9 0x288c2e689ff1126 0x52a252c58509fe) (w 0x173c3ba806d057a 0x227c10f823b102a 0x22c4698a35033a 0x52e25281d50f8e))))) (q (q (q (q (w 0x22c252c0bd0eb5 0x52c21e848d0f8e 0x7e422285808b9b 0x173416f8b0b056e) (w 0x17360a5843d0b0a 0xa0c5d484a517e9 0x17340e487c7041a 0x8360a5843d091a)) (q (w 0x94c0bb849f0add 0x7240e987c71752 0x2d6c1f344a58f6a 0x1f44069832d0d82) (w 0xa2c03680250c8a 0x12343cb85850436 0x19140908bea8adf 0x15bc0ce81a11826))) (q (q (w 0x12343cb820d094a 0x173421e81d30392 0x22e4310414b8296 0x304a0a5c14b0c4a) (w 0x11f451b82ed14c2 0x52c1f883710bd2 0x1bdc4aa86a0841b 0xfc43da8a611826)) (q (w 0x1d7c10686df020e 0x128c527420d8296 0x8340e584ff05db 0x52e0a583f10bd2) (w 0xaea106c8330cbd 0xa14252c2530146 0xac44a6456f84a6 0x29c59845cd84a6)))) (q (q (q (w 0x1bde0908b3f0242 0xa140d0825302e9 0x202c1c548b98512 0x234e00d87689017) (w 0x25464a8891b10f9 0x582234cb7d08d1 0x28942f0498d8e32 0xddc1b249db826e)) (q (w 0x3c0058aba9463 0x1abc0638732946b 0xfe44ea838e947b 0x16f42df86290c36) (w 0x15fa4eac97d01a2 0x15643d84abb90ea 0x1adc45981a4966f 0x2182459c7690e76))) (q (q (w 0x1f92430c22b0186 0x8dc28947e5833a 0x2ec456a830696fb 0x2b560c782d11756) (w 0x20a5c4c08102c1 0x23e25ddc009001a 0x17e417f821f042a 0xac012815b0fe2)) (q (w 0x178401a80f7017a 0xb6409f82af0eca 0x40415e82d505ba 0x118c24b42d99156) (w 0x4ee09d82d89157 0x183216cc2d5056d 0x2c2a306c669108a 0x2c2e0e482d30472)))))))) (q (q (q (q (q (q (w 0x1e2a5e5c003085d 0x154c3cc4beb8752 0x305e59a871697e3 0x8ac40e808114e5) (w 0x2ac22683ca94e7 0x233415a852f0d0a 0x7e45da468584a2 0x18ec5ca48cd83f6)) (q (w 0x308e2c2803f03aa 0x1e6420884f3048d 0x6f434886e50a9a 0x308c38b4247843e) (w 0xb0410b44f3830a 0x14cc44a8b1f0556 0x1e4c12384f3030a 0xfc2c281851846))) (q (q (w 0x7e42748c16848f 0x17840e48c8903ee 0x161401f8685048e 0x13ce2aa8798848f) (w 0x113c5a3878915ae 0x7dc31882c30566 0x12840ea85850f1e 0x13cc3c44685807e)) (q (w 0x14b4159844d05b6 0x754128894f14de 0x1a142f044f3807e 0x69409d86b28d0b) (w 0xacc08082bd05ee 0x2ff42a3852314de 0x61411d81bd0eca 0x75439b84f30d0a)))) (q (q (q (w 0x4ee01f82470942 0x29bc5f485550f11 0x2d0429181d50b0a 0x161425081d5042e) (w 0x13cc160879889e7 0x12840ea813b042e 0x4ee2c2803f048e 0x21f2123c0810e39)) (q (w 0x41447f44f39436 0x1de437a87c302ba 0xd0c01946858e6e 0xea44cb85dd0366) (w 0x8b410485db0b56 0x166c34285a10f16 0x3340cb82090bb6 0x8b412387c30186))) (q (q (w 0x33639b871d0d22 0x217444c8beb0029 0x33436889810eca 0x1e3401f87c3180e) (w 0x166c2d587790dea 0x1a4411682090bb6 0x91c38e8737032e 0x13cc35940158f22)) (q (w 0x1d943c787370526 0x117451c878a819b 0x91e056825c8367 0x22521a1c3a90931) (w 0x31d22d0c797048a 0x16843cc45dd8366 0x2d843c984a10aa6 0x142424345a184f2))))) (q (q (q (q (w 0x17743cc448783aa 0xaf424387930aa6 0x179442285f905fa 0x16863cb85a10bd6) (w 0x26d43c584f11405 0x2ff423c8411097a 0x1e643c480cd10fa 0x14243c985530abe)) (q (w 0x1e5c09d85a10b0e 0x1d9401f80150e6e 0x13f41ae88928b43 0x152451d8a2e8bbb) (w 0x7542ee8a1b05da 0x1e3c2ad85fd0f12 0xa4c3598517002a 0x2d9401f87650e6e))) (q (q (w 0x232a342c5a10a2e 0x17942fe827903aa 0x17e462b83008da3 0x205237ac7650d0a) (w 0x2fa40da815d00da 0x29bc080855b0f12 0xb7c16d82450bc2 0x1b4413c81d50a12)) (q (w 0x1bd43f885e50bfa 0x145c01f80150e6e 0x145c5b286850b42 0x2bfc28942798b42) (w 0x15022d0c3a90686 0x1e64183823918fa 0x1e5c3c985531762 0x9e42a0c5f5002a)))) (q (q (q (w 0x1a1616b8bf08beb 0x9e43c9803f0bea 0x17d409d8b608beb 0xb5c5db46d1802a) (w 0x1bd62848b0b03aa 0x7542848b0b176d 0xfc00a85f50da2 0x20cc277471784f2)) (q (w 0x1c5c542813d0946 0x2a041598a2d0612 0x75428486d10dea 0xfc00a82790bea) (w 0x2d942788c0084f3 0x16fc46083a10a26 0x253c080825102ba 0x178454082b30d22))) (q (q (w 0x1b410f823b0be2 0x142440a8b0b042e 0x540ff829f03aa 0x17c613c8193007e) (w 0x2c7c1368bb110e1 0x17c42a045f58392 0x17c43c9803f0d0a 0x62c29f8b1e8a83)) (q (w 0x1bfc156881a8be3 0x1a162998c75136a 0xaf458f81850585 0x1124321860105fa) (w 0x225429486850366 0x4ec3b2878f0a66 0x157c3c485530f32 0x542a085fd0942)))))) (q (q (q (q (q (w 0x1a120d9c4c9007e 0x6cc066889508f2 0x4ec3cc87890942 0x13242fe85530abe) (w 0x3362a0803f002a 0x2eec0ae89f5125d 0xaf417f85f90fe2 0x276c0de8bfd145a)) (q (w 0x15043b28a23144a 0x85c10f881500da 0x9e40c9803f03aa 0x5406687930a12) (w 0x161c09d84a28367 0xfc0ea821717c2 0x1e4c28482790326 0x28c22a0c015019a))) (q (q (w 0x128c2778bdf0886 0x3343c9850903aa 0x9e40c98015007e 0x2d8409d85410366) (w 0x560668793002a 0xfe16d894f0af9 0x3292066ca1b0a9d 0x2ac1e5413b8082)) (q (w 0x1e52055c3db0892 0x10543074015802a 0xf0c12e41b38826 0x27a40234279878a) (w 0x2541f98317076a 0x158c2b0889b10de 0x256196849b0c72 0x23424d85a90c79)))) (q (q (q (w 0xb6c16f82fa862f 0x45c08d8646876b 0x87402a80b287b7 0x128449f40b38502) (w 0x28242a7ca630a83 0x191a307c1d303aa 0x1cca348c0dd01be 0x8ac10246d181a2)) (q (w 0x1bd6407815e840b 0x117e184845f0619 0x1f942c28b07060d 0x2eac1d6823b0d32) (w 0x1b5c00943ad95aa 0x327a009c58500ae 0x74c2e7821d057a 0xa2405e85850d1a))) (q (q (w 0xa0c1298013043e 0x156434e4013833a 0x28243508013113e 0x2352009c3ad033a) (w 0xbfa152c201054a 0xa8c15483ad90d6 0x572151c081054a 0xa9603883a90e16)) (q (w 0xa8a2e7c4c514ed 0x1fc40a042a38456 0x144a0a0c2ff0bf2 0x11745e746999016) (w 0x1cb40408af68e2f 0x1064239836d16c2 0x1f143c2896713f2 0x56c2df861b0ace))))) (q (q (q (w 0x108c36089c9133e 0xef419383370666 0x13f409484310f8e 0x9ac3da81010fb6) (w 0x106623e8bbe84d7 0x27ec15b843d00be 0x2d1238ec11b05c2 0x1c741b885e908fa)) (q (w 0x2a1c13588f08e3b 0xdc423e845708a6 0x1cb239bc5e90cbe 0x128c3ed8bdd003e) (w 0xbac3ba826b079a 0x17a432f87370afe 0x114c543864508ae 0x76a00fc37108fa))) (q (w 0x7c2f48a3716c2 0x3ea00fc37108fa 0xbac3ba426b806e 0x1cb426a82a30b02) (w 0x1d7c23e8b610b0e 0x7c2f487db06e2 0xa8e44e849a803f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,8228090130621837680656),(10,14362787926),(11,534854781217937636364192383110),(12,1012735900393173226457181380626),(13,1004403328727646255),(14,292766964282212369),(15,76473487314658353118003314),(17,106115153797167),(22,13356163207),(23,31131869222130632009891854),(31,1139540460647653546),(34,133605495619799),(35,100957481266341228285886534),(36,999917327058387091),(39,14630518843),(40,8781708637711677890730),(43,1071953480082833547),(50,98968060395688),(55,123615100178949695544107023),(66,1425551),(67,9335110971468977643707),(69,8412557571358933221526),(74,18943588268311194510422005431646044183),(75,282270278373146871828672757766),(77,911195808671294591979183997025),(78,65289816489413132611166344),(85,121510397894811),(87,1094478076094898315),(88,252231818856939542),(89,589315982734222566295573061783),(91,93698687838172068329078806),(100,118208842752153),(102,1099005867729715353),(116,963853890657984601),(118,684603224963620951),(119,8670987650769452613770),(121,16242131069),(122,1139544860506161304),(133,8781474434036232544391),(134,1139544311555645623),(135,100058712563728),(136,128657491755072),(138,16912957552),(140,15704997984),(142,16624574905800796888285198),(151,16309354677),(153,1053959970750283865),(155,117660630597718),(157,1825580289944514897476308764303366),(160,8928737577771098046490),(161,981883686357368922),(165,1089993717652512882),(166,1026919682966642856),(167,76473487305651705297133714),(170,1071984816164249742),(172,16241868891),(179,1099011915513610422),(181,166029477404714),(185,194621209395299),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(200,157233853874183),(209,95668787273862),(210,292766964819116057),(211,100067236438150),(215,1072086299601892661888882589710),(217,123314123386405015691821122),(219,11678310537),(226,13208337187767973240879),(227,10994736881380184383498),(230,76472970648196653763477643),(237,837765199746654346),(238,1053937981860438154),(239,8670956114573656211590),(244,73144218453276366559453206),(245,31738066224965565326655522),(249,6715299451549442719758),(256,216198623455821838),(257,16913350768),(258,11142342363015744405542),(262,599234314308446429700265689244),(265,59485224696296469153607600217912557602),(279,391843957598208026),(281,100615717068947),(282,12322934004627232448526),(287,12886352046),(288,31435871654542306642878486),(291,1089987120515678387),(292,15704342543),(301,837769598330101906),(302,1089971177462849682),(303,7895909108658951888924),(304,128104380047494),(307,16617155269954822481323131769041731605),(309,7969898747490334834823),(311,121508719665298),(313,108816532138533191453835302),(316,8080642294215360282803),(328,15705260144),(332,1012665177679264893948108488729),(333,16913350874),(334,794705),(336,107295856132375647535620130),(337,184174707933264),(338,34156139337708750736932881),(339,7083986621301373919257),(351,133051108532248),(352,16980533415),(353,73450656103665879947215002),(354,1139514620849135674),(355,133606233890995),(357,100615112966278),(359,2515266397298923014271456770277404),(364,869297543829495962),(369,100617260695599),(374,1090000867967754410),(377,1139544861915488429),(381,98967590600816),(389,1022423230030520473),(395,29319698112926089977380876),(396,76472970675220451356410024),(401,9335147001362890719400),(405,53332153016342),(407,1425454),(408,53332488568849),(414,508960090112966670),(417,1585329197751697425),(418,68916963067816319242567830),(419,15637995654),(425,981902378725490711),(427,9335115454173991379099),(429,12175328519691929477130),(432,193521630584920),(440,16242131130),(447,3210026233591258021926),(458,1616854395612930118),(459,3210026235790281293849),(461,119859250921496),(466,968389381894357081),(469,209),(470,292766964349353998),(472,9003105606939157643476),(473,19109680895795185690677187267669344262),(474,1139514622124294256),(475,15638003879),(476,842270998598467723),(477,105559626489920),(479,133605831139541),(487,15975704609030874193934),(488,626471412470475264000929570863),(489,1049458024551973016),(491,16980025512),(493,842259452384034928),(494,20605346391834527115220600851666583610),(496,5132048863735617558399015934558322),(497,1139531665762648237),(499,396364600662237198),(500,138552827338838),(504,16913416378),(510,138550679658550),(515,564567761230167837053526679702),(524,9335052420824390131869),(525,123314123386405014953541657),(526,14631256080),(527,133055537938456),(528,125358889951436),(529,68916963040788673559994503),(531,1089933786348920879),(537,53332421566489),(538,16376340681),(541,8781713157805590659276),(542,16242262234),(559,1135013221520302240),(563,138553096110173),(564,8966176069101917806726),(569,2515266406971510306941989988876316),(570,9335052420825128337562),(571,1026942225773822109),(575,1139536064882999453),(576,238060508692506),(577,864748307355131942),(579,11806974655902626881592),(580,1585329197751664657),(591,100616656593031),(592,1917155),(593,1982691),(594,842273747041968275),(596,1089933789302071357),(599,1094502817254269082),(608,307042076882487431396084695084),(609,71032620132100024831377546),(611,15638003880),(614,76473487305652255388516522),(616,1400667318371532822),(622,15906463915),(633,1139544311690002585),(634,106115422855322),(635,128657491427352),(636,134155251400856),(637,76473487314676498885468317),(642,130307833036972),(643,138554371571884),(646,1425423),(652,15237528576022754820183),(664,222849156487367541195838472207),(668,1139544311555875029),(672,1094503366405873847),(679,73450877460088965274198154),(690,1292580925569687590),(693,128657491673142),(695,102816619511955),(696,13208332681419566800943),(705,1360149213027319825),(708,14351864145614343323654),(709,128455452347702748052455438),(710,14315123789751604543522),(711,2312442300355490579888528234397714),(712,14942159955973048975366),(713,15089733908562725388294),(714,15089887040847405711394),(715,34155991790804699544371238),(716,4169450593402942357552),(717,3514655),(718,3547439),(719,1139529465464283305),(720,7464798320403150999799123879002129),(721,12483272720),(722,3318025),(723,119859251167286),(724,3481873),(725,3514641),(726,3547409),(727,3449113),(728,138554170064950),(729,1049400842832846936),(730,3416349),(731,9335146998616595030194),(732,133603213631638),(736,16376324249),(737,138553096323126),(738,1292595219824869423),(739,626465065573366618506594238632),(740,157239760052279),(741,1135009372759752872),(742,40213893506052533673600847528141873290),(743,8929273580902002622636),(744,3186987),(746,100617059246215),(747,16913219686),(748,3481903),(750,9335110967619747274927),(751,8929061901823508857000),(752,963869287847886934),(753,1094503916228755635),(754,3383607),(755,1139536064547487913),(756,16242262202),(758,3547447),(759,1026921332435419304),(760,139103925928117),(761,9298122867041077305433),(762,5132029054578151183253168507445419),(763,80273610948675),(765,133055269781590),(766,133056612188246),(768,3547457),(769,3252579),(770,508960090381434950),(771,3252585),(772,8412584596254762442891),(773,16242262112),(774,202875465375824),(775,8965959893570219761815),(776,67103352950441142543343768),(779,16376307865),(781,3481935),(782,3514703),(784,16913416426),(785,157236001693743),(786,16913416410),(787,133604757135541),(788,3449175),(789,157234122432526),(790,3514711),(792,1071985917487882413),(793,9335147005211651268781),(794,8929066404873044705419),(795,80273610948710),(797,1139544312159944886),(799,8670969634721743126733),(800,133048557756431),(802,1089951383434608754),(803,80273610948720),(805,2941281),(806,2941263),(807,1616840650576674838),(810,508960090112778262),(811,3874208114831176294440),(812,103916131229862),(813,1616822506151526422),(814,31435871780660690543067206),(815,1090000867967975594),(816,1053922586415644778),(818,1360165705768886314),(819,6863008534118911049775),(822,133056612008000),(823,1026919683100868776),(824,1135040159286714518),(825,8633918497494601515146),(826,3579078226250094272541),(827,396364600662417433),(828,7083986621301373984785),(829,133605831188693),(830,16309223637),(834,626471110756020154395644092595),(835,19193520150),(840,968374535333167216),(844,4169450593403546238990),(850,1094495120471548039),(851,684627416971264024),(852,15705292974),(860,12885303343),(866,43985431379982),(867,13318999609771288756258),(872,864791189852258327),(875,1004403334030155911),(881,1094477526070575272),(882,16980533425),(884,819735405792378934),(886,837749804301860922),(888,864771402066083904),(889,40686628061198),(890,29058318350),(891,549711573031239281519109496970),(893,981864992377716826),(894,80273610948704),(895,1139544861848600780),(897,157233317068817),(899,123617277192009961460531234),(901,1292595222710714416),(903,119861331779735),(905,7516905543),(907,8153969840667520000025),(908,1292580927314640918),(910,1139543761531150475),(911,7896026174758721044494),(913,16980533337),(914,9335106468968929001672),(915,9335115476168116633800),(916,13023910282176974159889),(917,103366643605651),(919,121510666248348),(935,869298094457897134),(941,133055269191702),(977,16376324264),(981,9298262516566905512115),(982,463901001410535446),(989,98967590600806),(1008,95665095704625),(1009,19193315345),(1010,1004403334030155945),(1011,1504264404458881094),(1012,196819561537603),(1013,196819561537571),(1014,9334867706161270046742),(1015,3383655),(1016,3383583),(1017,2629919),(1018,15705260218),(1019,1616818657659502606),(1020,2398346971951317467174),(1021,2941215),(1022,292764765326065678),(1023,1094495120471548102),(1024,3383599),(1025,2892063),(1026,9335147000265660768408),(1027,100953497265085985509793806),(1028,1585372628460961856),(1030,133602944950419),(1031,3547423),(1032,29058351118),(1033,13614057440757258764296),(1034,1058448728514674830),(1035,11142297321521979711530),(1036,130304007585960),(1038,1441214007528063023),(1039,981870488190722141),(1040,211692274780913678),(1041,100617260572819),(1042,479136349998602960989024635750332835840029),(1043,869297544366366874),(1044,133055538266176),(1045,1094477525801844870),(1046,436899197002948622),(1047,3023207),(1048,1062978716488294539),(1049,8154375214670621786268),(1050,157233853964302),(1051,139104596893867),(1052,76472675527300427052957836),(1053,15571017881),(1054,139104530088114),(1055,292766964349321230),(1056,851266649557827642),(1057,963850593868234838),(1058,3514721),(1059,1089933789570277425),(1060,9335147005763823296690),(1061,905311496300560520),(1062,2951812344557387202574),(1063,3449143),(1064,157786428899408),(1065,707150362641645626),(1066,16913219770),(1067,9334890271445119017129),(1068,1134987379708313724),(1069,1134975283401990191),(1070,4169256925423617753102),(1071,15704998000),(1072,4169256924873861939225),(1073,157236001628185),(1074,1292563332980850710),(1075,508942496047480849),(1076,16980418780),(1078,396364600662245398),(1079,3383639),(1080,1026919682631098536),(1081,463919145969459214),(1082,1139536064883155144),(1083,184174707966032),(1084,133605159698599),(1085,16980418748),(1086,16980533464),(1087,106115422896301),(1088,1139516821147631770),(1089,103366643826827),(1090,9334921798841735151766),(1091,1589797059895279630),(1092,8965959893569615552647),(1093,3579082729848245289008),(1094,463919145969639449),(1095,8191340775807120760979),(1096,8781708627814328426662),(1097,1062978718233223343),(1098,139104530219186),(1099,133048558166097),(1100,2398346971951317434382),(1101,3383631),(1102,2892111),(1103,8670811988390866919562),(1104,138554706919591),(1105,9335142501614171562171),(1106,2744607),(1107,43985162944529),(1108,1134992872366907451),(1109,1585335794821455960),(1110,43985162911758),(1111,783706608773414958),(1112,116560246309013),(1113,65893541538462498779037756),(1114,15705292847),(1115,216198623187353614),(1116,842273747377504394),(1117,7121285486199667286183),(1118,229),(1119,102816619372691),(1120,3481969),(1121,1071985917487980717),(1122,990912328638873675),(1123,986391133537132696),(1124,981884780365078567),(1126,1067482316853862573),(1127,1089933789570351130),(1128,54407565543407564495143048),(1129,1004408282301333551),(1130,2398346971951317467150),(1131,13208332681418425950255),(1132,1769577),(1133,1071985919098314891),(1134,1071985919098216587),(1135,8781708649256550097035),(1136,76472970805842434749710536),(1137,8191340775256492564627),(1138,1049464071731642537),(1139,6442835983),(1140,8191345281055680061587),(1141,139104060407989),(1142,1071960626908471438),(1143,23623114844),(1144,1103514963975757970),(1145,139102986403949),(1146,1139544860908855483),(1147,905332938320978086),(1148,11677474865),(1149,837769598330101899),(1150,1094495120404332698),(1152,3449191),(1153,999917328870465671),(1154,102815746203699),(1155,16912957547),(1156,8634076146574324023500),(1157,134703127896238),(1158,14496964777),(1159,12322888965331752198158),(1160,62127373238289),(1161,1094477526070509718),(1162,1094477526070542490),(1163,869297544030929050),(1164,138550948593688),(1165,9335147001365508333783),(1166,134154915750057),(1167,9039899997201130422428),(1168,4169450602750603173935),(1169,8966117539351138853014),(1170,9335110969269954388122),(1171,1585320401323089945),(1172,134154848641193),(1173,999917328870744214),(1174,100059182391311),(1176,1396163716999209010),(1177,12323244744204286869518),(1178,68916815309192502525001883),(1179,436899197539819542),(1180,698111274731044886),(1181,999919527894032538),(1182,157236001456153),(1183,1094498968359362743),(1184,76473561169208987493032109),(1185,252231819058135054),(1186,1441220604597829661),(1187,157236001693722),(1188,3579064714900986707990),(1189,4908892835657731624059587538313355),(1190,599233709365912283561411625098),(1192,9335147001365978079383),(1193,436897547735482382),(1194,53332219740177),(1195,157234122432534),(1196,436896997308579865),(1197,9335124487216131956941),(1198,1099011914909311159),(1199,133604757168309),(1200,194069171617862),(1201,436897547735875654),(1202,396364601467518990),(1203,436897547735482390),(1204,16309215445),(1205,1657386792527921249),(1206,396364600662482970),(1207,8966176086144348250251),(1208,9298248987076057219240),(1209,436899746759131150),(1210,133605831123154),(1211,128649974784081),(1212,1504253408939999246),(1213,8191340772507713495179),(1214,157236001693710),(1215,1139540462862344379),(1216,106115422724249),(1217,119857237680263),(1218,869298644482007192),(1219,16912957536),(1220,16913350842),(1221,1998937),(1222,3210102802479558344718),(1223,70424098443158198967468102),(1224,8966176068551625236614),(1225,12322934004627232448586),(1226,999917878962176135),(1228,436896997980028953),(1229,14497259731),(1230,4169450606599229489222),(1231,1089933789570539601),(1232,1900633),(1233,13578388967447981588528),(1234,1657386792527863856),(1235,1026942225639629000),(1236,549711573584510956456020467734),(1237,14161469587),(1238,1067478468093370536),(1239,238060508692502),(1240,133605830877365),(1241,119989577382464785461379138),(1242,139104530301148),(1243,9335147000265929572564),(1244,19193348113),(1245,11806425149669825175577),(1246,12282380423),(1247,542274261241364605049249054859),(1248,436899746356256785),(1249,193528878342224),(1250,1139544860908806301),(1251,138554371571883),(1253,8781442908838840983698),(1254,106114550399136),(1255,16980312277),(1256,851282596369686674),(1257,1053939631262097546),(1258,67103500542340503246921742),(1259,1288168040215273527),(1260,599231895977191869370015637654),(1262,4169432588351825379376),(1263,851282595832750218),(1264,599230082477750442390086344843),(1265,8966104026352293486731),(1266,8670969634721742938251),(1267,102260420436026),(1269,183632065593358),(1270,626468388938756412872705859722),(1271,1139516821147566234),(1272,29319845722916825340444701),(1273,16241868816),(1274,1089975025887764626),(1275,8929066404872709161106),(1276,436899746758737942),(1277,1058449279075721355),(1278,73148203431966121018425546),(1279,1139539910891774106),(1280,133053390454808),(1282,1914086472320417806),(1283,599233709365916789913845137612),(1284,133603213631654),(1285,9298230999068712870090),(1286,12212194982943049449538),(1287,55497419007053436558229601451265015874),(1288,1292595221972467726),(1289,8191327264457543311495),(1290,7464753750029814604696945645330446),(1291,12322934004626560786446),(1292,1612416766616059942),(1293,125358889861273),(1294,9335119983616638746824),(1295,76473229087281614337671356),(1296,2072757),(1297,1139539913106481325),(1298,139102986395829),(1299,188030850195478),(1300,15973703895),(1301,76171108353383043224281258),(1302,8929070911221921120426),(1304,121510666264714),(1305,14497161385),(1306,71939498793112199188775054),(1307,1139539913106366621),(1308,193521630584924),(1309,16980312245),(1310,7084369463005371957271),(1311,16309223605),(1312,8966176069101918019757),(1313,601707171482019217629267410998),(1314,9335147005764158841032),(1315,252231819058159630),(1316,842273747645841542),(1317,16241278991),(1318,157233853972505),(1319,1062978719843737770),(1320,16912375920),(1321,999917328870719511),(1322,1049460773465284818),(1323,1094478076094898330),(1324,138554707345588),(1325,16913416304),(1326,12148154542),(1327,1049460773397790870),(1328,1089973376687399081),(1330,2150183023526277184971203076702218),(1331,235851754471512),(1332,6936818045462168944774),(1333,8966117539901095993546),(1334,14631256166),(1335,1058448728716075162),(1336,102266796220470),(1337,508942495779250218),(1338,139101174407344),(1339,1089973376486047912),(1340,102816485294234),(1341,819754099772031030),(1342,1139531114798727325),(1343,133605831155925),(1344,1058449279075868826),(1345,981904030141407378),(1346,139102986346675),(1347,999920078253801619),(1348,1094478076094881962),(1349,16241868902),(1350,508960090112999438),(1351,626454483561325360477209296944),(1352,16241868896),(1353,103366643761299),(1354,16242262107),(1355,157236269916174),(1356,12483190896),(1357,8006855301971831169081),(1358,76472970805842434749694106),(1359,11142657661718971670542),(1360,16241868912),(1361,1103514961828012178),(1362,1950085030084952078),(1363,9298023808193931911324),(1364,6899906535768877908119),(1365,98416425255046),(1366,8966135548799832473746),(1367,14564253830),(1368,999917328870326406),(1369,986406528176251014),(1370,1094498968963571890),(1371,73450582456316567458594962),(1372,130307833036971),(1373,9335151504965135564988),(1374,73147133372170714242826386),(1375,138554371711148),(1376,106114617516192),(1377,118210050842771),(1378,9335151499467107565724),(1379,1049460773398061206),(1380,67103463630901737583501462),(1381,134706416558269),(1382,999917328870326415),(1383,71032730830600308289519770),(1384,138554371571901),(1385,4908892835657731628581331590660230),(1386,869297544702107823),(1388,1071985919098724522),(1389,62127104802833),(1390,14630756464),(1391,56523849801464234482458638),(1392,1657386792259428400),(1393,1094477526070583465),(1394,16913219696),(1395,626471110534501579180253347979),(1396,16913219680),(1397,1585335794821431325),(1398,2398328961401165651982),(1399,138553096405056),(1400,100062000963623),(1401,15704498272),(1402,68916852234211894783967389),(1403,1504264404458881038),(1404,1504263854031978510),(1405,76171108344370893549813914),(1406,6936818045460759527558),(1408,8412584591307564245127),(1409,68915892971992665942253714),(1410,216198623455789070),(1412,8818534579561804955823),(1413,1071962826737049773),(1414,133055739748507),(1415,864790096045736000),(1416,824256600088977543),(1417,102816283992218),(1418,8191340768108727459987),(1419,117660629655616),(1420,16242262245),(1421,76473487157030168680571050),(1422,76473560948512811589664939),(1423,1139544861848338604),(1424,9335124487216131694765),(1425,9335124487216131596461),(1426,1139539913509036205),(1427,8781492448434943377550),(1428,106115422920864),(1429,216198623455789073),(1430,8781708649257690849419),(1431,8966117537147685855366),(1432,8634076146023963771018),(1433,8670987648018593210506),(1434,139104530301116),(1435,15704416352),(1436,8781708649256550097071),(1437,67103352950441142543122578),(1438,1004399485672153223),(1439,8670811988390866796691),(1440,1999015),(1441,119859653853248),(1442,8670969634721742692491),(1444,139101174456496),(1445,139104060137653),(1446,1004422028345139366),(1447,8191345281055680061597),(1448,8412697201641495560338),(1449,9335052420824926757018),(1450,911230263721065209849025527856),(1451,14631256176),(1452,1053925882802675799),(1453,1089954680358510679),(1454,139101174358189),(1455,1089973376687440038),(1456,15772401839),(1457,71031291808897980798419078),(1459,133056611680280),(1460,16242262118),(1461,100062068351030),(1462,138550948061255),(1463,119311374590104),(1464,1076478522535624838),(1465,999917328870269063),(1466,1139514622124294240),(1467,138546787393617),(1468,9298023790046486437952),(1469,119853277724753),(1470,13577312604387119996945),(1471,133605830647955),(1472,130857656164570),(1473,1094498968694874259),(1474,138546787311687),(1475,8634076146574324023435),(1476,157233317101590),(1477,16376062102),(1478,8191345281055344517259),(1479,8191345281056015605907),(1480,15570804917),(1481,7584088145),(1482,9298230999068712468650),(1483,2515298595527229456841517163577370),(1484,8781708628364822446255),(1485,981870491076845706),(1486,819740354534367366),(1487,13577312604388730609711),(1488,118209782366361),(1489,7084369414624242950166),(1490,999917878961627271),(1491,124806650757288),(1492,8412557571359201657000),(1493,106115422871725),(1494,1135041812513841332),(1495,133048558297169),(1496,106115489980585),(1497,16912449551),(1498,1058449279075877039),(1500,1099011914909573335),(1502,15089733908563463725062),(1503,8191345281055143190685),(1504,53332488175633),(1505,8670969634171383144587),(1506,8670996655769617359051),(1507,1094478076094898346),(1508,133603213631623),(1509,8228225255655572308142),(1510,8412557571358731853959),(1511,4169401060403439853593),(1512,15772401710),(1513,16980353237),(1514,1058467971176259681),(1515,12282093703),(1516,9298262511619103187123),(1517,9335119983616638787799),(1518,1058470170803429546),(1519,8670987630975357599883),(1520,9298230999068712509610),(1521,8781654578571083301017),(1522,15705260128),(1523,118209782268039),(1524,71939166783244619765596315),(1526,1094495120404078731),(1527,810742502202212376),(1529,1053941280395296874),(1530,100617059377302),(1531,8633923006042299809964),(1532,166583595704412),(1533,1288149350664855566),(1534,16980533480),(1535,1139516821147631786),(1537,70730351788211268782022794),(1538,1139544861378617517),(1539,117659959230487),(1540,98967590600800),(1541,684577383084515351),(1542,139104530284722),(1543,1053900591283445807),(1544,139101174407328),(1545,1089970077414260850),(1546,9335142503264512860365),(1548,9335110967618539217053),(1549,8966144560948835467414),(1550,1094502817254269129),(1551,8781699614017601216678),(1552,508960090381213718),(1554,183623408468015),(1555,4169450602748791193647),(1557,500954136914577836717814940053308077883402),(1558,1058467422225785007),(1559,999920627741270216),(1560,1441214007528095791),(1561,1441187618913443865),(1562,8412557571358731714695),(1563,193526261055542),(1564,968367938397724810),(1565,134702725259445),(1566,26391433494550),(1569,292764765258956817),(1571,1876184),(1573,100063074705447),(1574,1076485117055426698),(1575,1504258906229702670),(1576,157233317101585),(1577,133605898256595),(1578,123315045737123898500644930),(1581,1504313883556061198),(1584,1099011914439475347),(1591,792729753094307879),(1593,193528878473313),(1594,139104530170044),(1595,139104529817769),(1596,1139544311689871517),(1597,97025631923314147166126128),(1601,12282282007),(1603,42041805156286080216497951413611749590),(1604,8781469930986696687784),(1610,31435871654537908059422734),(1616,123314123386407213708361757),(1617,31133049948863736691679246),(1618,1825580289944514897476308764278790),(1619,770141377353924622),(1621,130304678666394),(1623,216198623187353617),(1624,13577312604388260847663),(1636,1135026959375114256),(1642,1134992875521056829),(1643,119857237327899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570095 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287a39bc91113e5 0x15fa3c6c75708fa 0x11f42f4878d0a7a 0x1e3600f855d06e2) (w 0x2d4c3c7c3d90a91 0x25544f947c386e2 0x11441f584111522 0xdc43e1810108fa)) (q (w 0xfac3c7845287d7 0x11f42ba87c3027e 0xdc4190872706e2 0x7c2ae878d0eae) (w 0x76c2848c14827f 0xc9c27e835d0cbe 0x17a43c682ef027e 0x7c2ae875706e2))) (q (q (w 0x159c5cb875c827f 0x17a45e886eb0eaa 0x159c42081290202 0x1d72177c01f0aba) (w 0xbbc22b83510e6e 0x7c2ae837108fa 0x29c05080fa87d7 0xe450d883b079a)) (q (w 0x286262831d0636 0x1d7404885311519 0x10442128a91079a 0x1d340ac84c50a9a) (w 0xfac18e855d0dd6 0x2d4c162813f0252 0x11f4177845706a2 0x56600f855d06e2)))) (q (q (q (w 0x2662162c0d901f5 0xfae2fd82ef93ce 0x28dc29f8a3314ed 0x17a409f837108fa) (w 0x14c421283ea8a63 0x4fc3ae8a91073a 0xfae500801f0aba 0x13141f58a1b0a99)) (q (w 0xc6c3ab853f14ee 0xdc423e813f146e 0x7e00f855d0bd2 0x15fa09fc31b0845) (w 0x7c1b8847d02b2 0x304c2ad8142803f 0x1a4c1a98b2a82b3 0x14c64bc849887d7))) (q (q (w 0x8ac51c81af0c85 0x10fc57b47378102 0x18e4407889b02ba 0x156c3ed8a390c86) (w 0xa4c576443f8102 0x8640da88148f1b 0x99a3e1c1d50a12 0x125c11883a3074e)) (q (w 0x1f6c09a848705fe 0x1fc42da85f90c72 0x20b40848a970b76 0xb840d486df08ca) (w 0x288c2668c13057a 0x1e1438686250296 0x10f40ea87a70f8a 0x28b2084c7b506e2))))) (q (q (q (q (w 0x1b7c170871d113e 0x1f6c35083a9105a 0x1ed43d386251826 0x4d61b8843d03aa) (w 0x4d4118c4a31645 0x10f428486250212 0x4261b88625144a 0x4d61b88a250c49)) (q (w 0x1f0c09a82311469 0x1f1c312810900da 0x4261b8843d0a12 0x1f6a09ac2bd11e5) (w 0x10fa118c4f10a26 0x42419787a708ca 0xa9435042678f6a 0x109c2c084f10fb6))) (q (q (w 0xb843da8109065e 0xdc431282670dbe 0x1e9c21f87a70872 0x4263da8109065e) (w 0x5740ad806f0835 0x1b7c0b1841f0d42 0x126c21c846108ca 0x8c433488450932)) (q (w 0x1e9c3e287850e1a 0xb5c184897f0f6a 0xdc431281091052 0x1be3ed87b5133e) (w 0x16fc460899f0a25 0x25fc27887b500de 0x189408488290fb6 0x87c183406f86e2)))) (q (q (q (w 0x42441482d700de 0xbb2037c62506e2 0x14240ea8b990af2 0x1f6c11686a08213) (w 0xdc410f8109065e 0x426037843d0c4a 0x126431e88c10461 0x424037845d0f6a)) (q (w 0x1ed421f87a68213 0x1be037832f08ba 0x422118c1d505d9 0x1bc3ed8231133e) (w 0x1be3da843d06e2 0x13c43cd87290685 0x1a4c542803f08ba 0x2a4c3d2821f1606))) (q (q (w 0x1e7c16b8bff1732 0x121201fc1d50a12 0x15f416783e50252 0x145427881ed0362) (w 0xd0c31e88c10a26 0xea414f845d185a 0x2cc144410984ca 0x15fc1218aa3036a)) (q (w 0x2a3c17f81091446 0x1e7407983a918f6 0x189401f88290df2 0x75454982b31502) (w 0x14245cc87a5043e 0x1bc2ad8371087a 0x1a4c037855b0f36 0x2cca01fc06f0ab6)))))) (q (q (q (q (q (w 0x1f0c28484a311ba 0xfc16d82df02b2 0xfe1b8843d0c4a 0x2ce0118a5d04b9) (w 0xa4c52341098f36 0x4040e1820082b3 0x572118cadf0566 0x8c408082bd0b8a)) (q (w 0x1e92118c22b15be 0xd4432f84f10a26 0x1bc2ad843d0716 0xa96401815a84cf) (w 0x2cac41d80c3083d 0xcbc0de869307d6 0x2d2410f81c3007e 0x156c39c862506e2))) (q (q (w 0x73c01f823d00de 0x18941b88b49087a 0xe8c011879a8747 0xfc197806f0ab6) (w 0xfc084832e8747 0xb5c1d18a930566 0x1bc2ad83710c4a 0x42631283711692)) (q (w 0x6bc30f866b04cd 0x1dec3ce8081073a 0xcbc037855b0df2 0x99e0848829007e) (w 0x20ec1a98caf0d25 0x14fc27e80cc8747 0x1fdc2b840cd9696 0x9fc28d81970102)))) (q (q (q (w 0x107c41d878906a6 0x20a43d2822b10c2 0xfc19781970212 0xe9e037855b0e72) (w 0xf96061829304f9 0x146c25b86f50ca5 0x10321f5c19704fe 0xd4c213c4290006)) (q (w 0x107c04083eb017a 0x20a41d384bd07ca 0xfc19781970212 0xe9e037855b0e72) (w 0xd4c0618427083d 0x156c39c803f017a 0x1c0c349435380de 0xe9c2f5859b06a6))) (q (q (w 0x1bc2ad803f065e 0xd4e037855b0f42 0x6bc1d186531431 0x1be43bd879d0102) (w 0x107c11583530652 0xfc197819710c2 0x1ce408488290f4a 0xd4e037855b0f42)) (q (w 0xcb41d1c0810679 0x1e6c3c487a10f4a 0x1bc2ad84110852 0x14521d3c03f065e) (w 0x2041ce81af0cd6 0x1e743cd87a50456 0x1bc2ad86f90ef6 0x424414803f065e))))) (q (q (q (q (w 0xe9e1d3854d097a 0x6ac0f2826514c9 0x2c1445b883f0ffa 0xb3c094812687d7) (w 0x794132803d056e 0xfac0e181ab057a 0x2c1445b883f0ffa 0x73c61a41ab853e)) (q (w 0xb845cb8101056e 0x30c21f5c29f0252 0x70c2fc82b7057a 0x4140ae82010fe2) (w 0x1e7c1f586d31306 0x8c412981ab017a 0x1e7437c822b0102 0x30ac3cd43eb8992))) (q (q (w 0x1bec1f585930c2a 0x19ac321861f0c4a 0x2fc060877b035e 0x20411882530356) (w 0xcbc08488290456 0x13243ce86f9007e 0x107c1b880f3087a 0xd4c037855b074e)) (q (w 0x764133879a817f 0x1bc2ad843d017e 0x424414822b06e2 0x156c3d2803f065e) (w 0x1c644be403f80de 0x8dc17f406f81a2 0x20c44c440bf857a 0x128c5ef86208183)))) (q (q (q (w 0x2ce2079c2550502 0x100c5e541098a12 0x2d9c03988728357 0x15342088b690bfa) (w 0x42c0a681bd0026 0x92c12a88150dae 0x37c06b8bd70502 0x4e45e85851492)) (q (w 0x1ebc3c588730d6d 0x42c011823e8217 0x7041978081065e 0x5920e0c34b0822) (w 0x2d244e6881906ae 0x123a11fc2df09ea 0x2045824267888a 0x99c15b81c306a7))) (q (q (w 0x17f4196886c84cf 0x1604655810116d2 0x8fc19786b904ce 0x7040058b2105be) (w 0x10441a58a590946 0x37c14080bd04aa 0x4c45e85850042 0x861258a4901ae)) (q (w 0x1f545ac833d0f61 0x2da42fe8559065a 0x2c8419780810eb6 0x2f64262800b0946) (w 0x95401085490a9a 0x22f42c280df017a 0x292406b831d0026 0x1ae40b540218496))))))) (q (q (q (q (q (q (w 0x1cb45ad888c82d7 0x7063e886c10f2e 0x42c1938411139d 0x42e3db808112b6) (w 0x1afc3e7888d0f29 0x273c29e841107a2 0x99e4ad8875064e 0x17cc3cc8b850745)) (q (w 0x42c00d82670fba 0x223200dc48f0b0a 0x2da42fe8b6716b2 0xcbc2a885590036) (w 0x22f401080130382 0x292406f84a301ae 0x1eac27c401384aa 0x1ed42a887b68037))) (q (q (w 0x2eb43c783cc8043 0x230435c8ae08217 0x8c0ad8a5b0b7e 0x40452c84bd017a) (w 0x94c125810b08aa 0x35c06f801b04aa 0x142a00dc0131492 0x13542bd410b83fe)) (q (w 0x99e22a845711e2 0xf3415b84e308b5 0x99c5e984f90aee 0x15cc225865e84cf) (w 0x321c2bf435789f2 0xab415883570b02 0x6c085826784ce 0x35c12982550b0e)))) (q (q (q (w 0x6e524801301be 0x8215fc2bf0d85 0x2cda010c01b04aa 0x94c010858704ce) (w 0x9543da80d70026 0x6e52480df0036 0x2d9c19689590c15 0x25340808b690bfa)) (q (w 0x37c06b825304aa 0x6c19788150026 0xfc5248bd70502 0x286c071401384aa) (w 0x3a43d9401b8842 0x15dc1ff891c8043 0x115c4bd81cd10ea 0x29a4246805901e6))) (q (q (w 0x3a60098123000e 0x151c00d8acb1719 0x7dc33781bd0a9a 0x123453480e9137e) (w 0x92c12982550246 0x3a645e8013000e 0xfa133c255007d 0x1c071825501d2)) (q (w 0x3a619782530026 0x29a41abc123007d 0xcbc009800704aa 0x3ce079801286e3) (w 0x87413385851275 0xa0400982ad03a6 0x164026838284cf 0x23c4565857504ce))))) (q (q (q (q (w 0x15342a383ab0036 0x1c1298255037a 0xab40e680e901b6 0x3cc1b88013117a) (w 0x252c01f404d865e 0x73402687e5042a 0x94c12a8371055a 0x3a406d88bd0502)) (q (w 0xcbc079801303a6 0x142c0ec865e809b 0x142a06dc37706fa 0x161c06d858109fa) (w 0x6c18d83210356 0x123401f40db800e 0x142c2c3800301c6 0x4c003825304aa))) (q (q (w 0xada074c04d03fe 0x239433740f386ae 0x16040748a2309fa 0x36c2a4853d0a9a) (w 0x22f402681ff0496 0x3a612a82530026 0x4a106c1d90419 0xfa133c25501e6)) (q (w 0xac40e684c510ea 0x36c2a680e904ce 0x22f4009825304aa 0x954310804d03fe) (w 0x36c0ec80f281b7 0xbfa06dc01304aa 0x1444074c77319aa 0x16fc3f888c10bf2)))) (q (q (q (w 0x1f74115877681e7 0x6ac32f86a884cf 0xf7c1a5837706fa 0x2b2c2a485470036) (w 0x38a00dc8bd000e 0x142a0d5c003091a 0x1c0d5858713ca 0x94c0ff801b007e)) (q (w 0x4c02680db0556 0x2294612401384aa 0x2e4c3d9401b8d0e 0x236c57d404d853a) (w 0x128c06dc58503b2 0x19c2140c2550c42 0x25c21abc01304aa 0xdc65d5818504aa))) (q (q (w 0x2eac0018185047d 0x4c442423f86e2 0x754527423f847e 0x8fe11f835686e3) (w 0xd5e56a819d0bdd 0xc22f89850e9d 0xa0c45e887f06ae 0x8c45743a3847e)) (q (w 0xb5c441872b0dfa 0xa144de83570746 0x8fc14188bd10fe 0x16145148044847f) (w 0x14a422083b086af 0x8ec3f243a38cf6 0x9a61348284874f 0x20a1d5c24d0509)))))) (q (q (q (q (q (w 0x2d740fd86d70182 0x161418388ed047e 0x18ac37040c18472 0x9c45a043b18ec2) (w 0xfae18483d18cb2 0xffe142826d1715 0x107e3ac85570fa5 0x12341e080f107a5)) (q (w 0x21543138a3f025e 0x3d21e9c23f07e2 0x28ec29f840301e2 0xc0e1ff830307a6) (w 0xfac18183d1060d 0x22f41d385ee8607 0x261a060c3030182 0x30411f832f0046))) (q (q (w 0xe9e24688548607 0xc34060800302c9 0x17bc42b830705d6 0xc0e181823f117a) (w 0x16fc318861b13d5 0x2e4c17387e3060e 0x16144e681650d2a 0xcbc04087b3030a)) (q (w 0x1adc246878b018a 0x1ec402780c10006 0x8fc3a983030ac2 0x1a543f08cae85cf) (w 0xcbc01182e68607 0x13c3a940c18182 0xb9e038869a809f 0xf4620b80c707ed)))) (q (q (q (w 0x27bc542813d1065 0x22da09ec2d717fe 0xeda1e9c7b30fc2 0x28fc09782830696) (w 0x4c144412f849a 0x22221f5c283049b 0x7c439543ff804e 0x1cac0bb4427894a)) (q (w 0x313449f4439978e 0x3425280a7084e 0x2b1c2a644278b72 0x10fe2c283270842) (w 0x115c220c3790b01 0x10fa22fc58508f2 0x1c2e6443f8026 0x11d422f843f15a6))) (q (q (w 0xad421e86211632 0x10fe2c282b714ae 0x48c00988b90a15 0x9aa22fc43f087a) (w 0x6dc07d426b9436 0x286c27d82891162 0x7040dbc0130006 0x17a421e86211632)) (q (w 0x2c245658b8a8383 0x10f40a5858708be 0x17a412983cd0026 0x64c14141c18382) (w 0x1fbc4c984cf0976 0x1f6c51c86391136 0x17f45b4832d0fae 0x10f43da8a0708ba))))) (q (q (q (q (w 0x2d6c33b41c18382 0xc196832f16ce 0x2da40e0814b079b 0x2a1412e41c18bfa) (w 0x11860c58b1a88bf 0x15fc5fb826d1459 0xf345b4446588c2 0xf3621e848d0bfa)) (q (w 0x19b2243c1230c89 0x2d9c06187db03d2 0x144c10f8b4883d3 0x1ed457b839d0996) (w 0x16fc460861b03d2 0x2d9c0618a4b02be 0x1f5c58c86210846 0x7a62f4831b0fb6))) (q (q (w 0x108e55c84610a09 0x7a613a81e90029 0x10f41ce89391299 0x1f6c22e8009000e) (w 0x7a41f687b501a2 0xfb418d843d140e 0x7020f4c31d03d2 0x7a43a3831d0636)) (q (w 0x9d62108a128383 0x2c640f487470382 0x21d439241c18636 0x188421e8b190382) (w 0xd4408088ce83d3 0xc84265c9fd129a 0x2400387db03d2 0x10f458c81c110ea)))) (q (q (q (w 0x27d42c044cd8c42 0x18844bf866d0462 0x53c11844cf8bd2 0x1f6c2f486210cda) (w 0x53c16b8464829f 0x204267850303ba 0x2400387db03d2 0xcbc58c81c110ea)) (q (w 0x53e21e86210bd2 0x187c300884705fd 0xaf43da8a4b15ee 0x241a88aa3056a) (w 0xde44bf866d0af6 0x70443a87db08ae 0x17a4310843d1632 0xaf4423814088cb))) (q (q (w 0x133e080857f0283 0x13c428784810cd5 0x2ebc10a82af0b02 0x131c0de8543174a) (w 0x4043ed84bd076e 0x211c3068512876f 0x160427887b5073a 0x1f6c26783b70282)) (q (w 0x188458c81c110ea 0x1194080814f099a 0x506336843d0bd2 0x2ffc2c3820f1691) (w 0x17a40a088f51546 0x2c640e088750012 0x1c940a78621087a 0x10f458c81c110ea)))))))) (q (q (q (q (q (q (q (w 0x37c45c41418c42 0x17a40a08007029f 0x1c3ed83210996 0x2c640e088750012) (w 0x5060f48621087a 0x1aa20e0c0810461 0x4844f641418282 0x83e090848683d3)) (q (w 0xc8643a8b8d0e49 0x73415d819d0499 0x2c64310863503a6 0xcbc21e8141041e) (w 0x1a82126c5e9116a 0x17f43ed80d110ce 0xa143a382bd171e 0x115405682b5014e))) (q (q (w 0x504107824d0c8a 0x6ca1dbc43d0bd2 0xfcc1fc83550032 0x18e444d886f0712) (w 0xebc1ce8a39065a 0x1f5c3e287850e1a 0x93432280910fb6 0x17f43da845d0282)) (q (w 0x83c5988b69076e 0x19b421e8141049a 0xf1459840198bd2 0x17a421e820f0032) (w 0x660a0824d0c8a 0xb5c4f785f50569 0x22d419780190367 0x188421e8141041e)))) (q (q (q (w 0x171a00cc5e91632 0x4843f68aa31762 0x2c2c58f81b30202 0x1ed41ce85851632) (w 0x34431082d70fb6 0x17f42f4823f0e8e 0x50621e8019091a 0xcbc0018b5b0ca9)) (q (w 0x8fc3a380d10282 0x12342fe87db0bd2 0x50621e80190f6a 0x19b20d9c3cd0031) (w 0x5063ed8141108e 0x52c3a380d1135d 0x6424685fd0366 0x19ac4d14019887a))) (q (q (w 0xe740a080190c86 0x283a00cc7db0f6a 0xf5423784150cae 0xe7451c849b0a2a) (w 0x1ec433586430c3e 0x2a5431082e10db6 0x15643c087bd0bd2 0xe745aa41418032)) (q (w 0x18843ea81410f62 0x19ac32180190ab2 0x642ac8bf30352 0xc7429e8aba8283) (w 0x117451c87d48367 0x13c44d287d4841f 0xb7c3d8820f0b02 0x642ac85e90c42))))) (q (q (q (q (w 0x17c2107c66b0c86 0x1884107814105b6 0x2040d741418bd2 0x33c095813a849b) (w 0x1cc3f1808d0126 0x16b417f869d1372 0x2a540a08601101e 0x1e0438285e9053e)) (q (w 0x92209dc0190ab2 0xcba0a0c0190ab2 0xc1c1f585870422 0x2fca124c0c10046) (w 0x203c197820f1762 0x3444be81c3160a 0x5041248743145a 0x1dc416b85f10f62))) (q (q (w 0x642ac85e90276 0x8dc34e413b8c42 0x1f5410f83070cda 0x4ee00c85590276) (w 0x23c20f4c00d03d1 0x83e5c38b8d0842 0xc2fe888d16cd 0x7a4165820f091a)) (q (w 0x15342a384111596 0x2f340dc832f16d2 0x2c6421e83eb033a 0x642ac82df17e6) (w 0x7a62f4862105b6 0x83e18e83bd1539 0x31c28e813307e9 0x21bc07385fd072e)))) (q (q (q (w 0x1d0c14982fd0bf2 0xaf400c855903d2 0x17a431082d70cda 0xda420d87b08493) (w 0x2ef431a845706ce 0xf940d2819b0202 0x1ef420885491596 0x17e42f287810e0a)) (q (w 0x7a43a1829305fa 0x642ac82e10db6 0x2da416b866d057a 0x10f4124848d0bd2) (w 0xd843d8419b8c42 0x17fc42287d50336 0x7a43a1829305fa 0x19b415e80190ab2))) (q (q (w 0x66e2f4862105ae 0xcbc0618c430d39 0x7a43a182930336 0x18842f482d70cda) (w 0xb120cdc0190ab2 0xc845c786610176 0x273c26281bf1596 0x1234214883b0b82)) (q (w 0xb6c16f8bf305c2 0xb1619689d48493 0x34441f82370fa9 0x10f434e82490bfa) (w 0xb5c33682bd1632 0x7a43a186210bd2 0x642ac819b0d7a 0x5a404e41418282)))))) (q (q (q (q (q (w 0x3ac09882fc813b 0xa1401583ea8337 0xad409081230cc2 0x50400c8559087a) (w 0x4c2f441e98bd2 0x11e44ec424983d2 0x9d613a83268643 0x9d21aac19f07d5)) (q (w 0xc860d9832107c6 0x66c65082970531 0x17e431c8339124e 0x1fc44ac89670b5e) (w 0x24f43d881330b7a 0x78419085fd018a 0x47c36d835517e6 0x9242c3843f0202))) (q (q (w 0x2c64310843d16ce 0x15643c087050f7a 0x7a412581410032 0x10fc2c3419b8bd2) (w 0xa660a085e90493 0x2fcc0db847907c5 0x92c0d983551172 0x156458c80d7000e)) (q (w 0x7a40cd81410032 0x6ce310843d0bd2 0x6cc24f832117e5 0x10f40cd80d70532) (w 0x642ac8b190c42 0x17a40f4824b0282 0x198409182488337 0x10f40f482530336)))) (q (q (q (w 0x50400c85590bd2 0x161c108850a8337 0x5042f483eb060e 0x6cc0cd866c8367) (w 0x6ce38589b88337 0x1f541ce869d046e 0x18842c084f10f62 0x642ac81010282)) (q (w 0x541998406836f 0x2f406180d10d7a 0x25dc4fc41e98e86 0x11e443a8b0d03d2) (w 0x66c09081230cc2 0x17a408081e99632 0x10f40db87b108ba 0x6de00c85590c42))) (q (q (w 0xad40e48aa3163d 0x66c0db8009056e 0x92631085e90282 0xcbc125c7370fa9) (w 0x1e0438287bd0492 0x642ac87b108ba 0x108c551857c8493 0x300c3304299856a)) (q (w 0x92a190c635056a 0x11743c087050f7a 0x924190832f0f62 0x15640a0819b036e) (w 0x92621e85e90032 0x115415a80ad08bd 0x188421e81b70492 0x6de0cd81410bd2))))) (q (q (q (q (w 0x92615a824708a9 0x9240918bb103b9 0x25fc51681f5135a 0x1a741d081b28493) (w 0x2d2408087d5043e 0x13c4124826d056a 0x188421e897f11ea 0x1dc40cd81411632)) (q (w 0x17a400c8559036e 0x17a422e81e88367 0x10f431081b30f62 0x6de08080190ab2) (w 0x6dc15a824f0531 0x11e42f4819b0282 0x7a6310843d0366 0x97400683671629))) (q (q (w 0x10f40d98479056a 0x5040f4819b0c42 0x4ea0cdc1b70bd2 0x17f40a087d5073a) (w 0x10f40cd87b1091a 0xa1200cc0190ab2 0x645e38bf70c1e 0x12844ae413b8316)) (q (w 0x4ee00c813b04e2 0x6414d83c301c5 0x1284086829a8283 0x6ac22b410d8032) (w 0x50401c884a8337 0x15dc0a48477028e 0x14ac086819b123e 0x642dc87bf0942)))) (q (q (q (w 0x1c0f8813b17e6 0xabc339805f001a 0x1ec201cc0190a82 0xe619780390046) (w 0x48c0908bc90cc1 0xe600c8039122a 0x64c05e8c0f1879 0xb5c3b88a09050a)) (q (w 0x6419780390536 0xb7c091829a8073 0x6742528bf30cc2 0x645e48a09050a) (w 0x43615780390276 0x4342dc860f1229 0xa1201cc0190072 0xe40578bc90872))) (q (q (w 0x2bc21c40398032 0x4362a78018815f 0xcbc09dc0811041 0x64c0e181d30283) (w 0x2824142810d017a 0x74349419b8032 0xb5c5738767065e 0x214c091829b0f3e)) (q (w 0xaf4086819b122a 0x282414280bd015e 0x157c14f80191792 0x12c44d6401d8072) (w 0x43660680188073 0x66e3a585610ee1 0x26220d5c4a11569 0x226200ec01d021a))))))) (q (q (q (q (q (q (w 0x21620d9c32f11f2 0x2cb20dbc6610aa6 0x123444741e98a12 0x92e2468a6a8493) (w 0x2e3a127c5330a51 0xd5c1d1426d891a 0xa660048ab284e3 0x83a157c8cd06e1)) (q (w 0xc74617420f864a 0xc9600686f68643 0x332050c1890141 0xc4c1d940cd831e) (w 0x8364fd820c8627 0xce60ea85090431 0x83a09fc31f027d 0x48c4f0420f891a))) (q (q (w 0x12606e8048863f 0xeb2135c0d704d5 0x521b4c0710452 0x10a435241ab8356) (w 0xe8e5c283f8872f 0x275a1d6c3510fcd 0xece00e85b10aa6 0xeca1d1c62f0745)) (q (w 0x14bc1d783a3101e 0x643ec80d10942 0x1ba1d1c01d0b62 0xebc34e832d00e6) (w 0x6425087cd0a5e 0x742d883a30aa6 0x7414d80190356 0xe8e57987b68357)))) (q (q (q (w 0x14b2086c10d0355 0xb5c15a88f50156 0xece09183b88357 0x57a1dbc1390175) (w 0x4e407d43b99422 0x7412a87f48273 0xb5c43d8318803b 0x130c5c0800e8633)) (q (w 0x61c42b43cd8b0a 0xf9645e85ee87c7 0x101e1868c1107c6 0x3c41a58951085d) (w 0x21f45fe8a7f0512 0xf94530819d0942 0x105645e8b5d16c2 0x13e2211c9511009))) (q (q (w 0x134c4da8a45008a 0x161c1a5850b0846 0x2d7c299887d17fa 0x2cd2211c8bd0512) (w 0x2d745af83071032 0xfac0c5818505d2 0x21f407884228873 0x101c1448b5f07ca)) (q (w 0x177a078c3eb0872 0xf8c1eb83e516ba 0xb0454843d78dca 0x30419780f10046) (w 0x30420a8b4914ea 0x3c61868a751692 0x112c51843d787ae 0x25fc285865f041a))))) (q (q (q (q (w 0xf944f78bc703f2 0x161c1088a21029a 0xfac16b823f036a 0x3c645e80f107ae) (w 0x53642c85570dd9 0x4bc0608bd5130d 0x30607883f11312 0xf4c097c0bd0b71)) (q (w 0x242c01180811142 0x2d040c980f1065e 0xf92011c0c107d6 0x8c5d5819d1176) (w 0x12d2011c0c107d6 0x258a060c7ef16da 0x3740c040f1882e 0x36c59940dd81be))) (q (q (w 0x846283843a841b 0x8fe35a80c30e71 0x20433380f317f5 0x236c05c81530d72) (w 0xc1c077800d01b6 0x7ec0fc803903fa 0x131c18d843b09e2 0xc25e8585030a)) (q (w 0x230450a40f3865e 0x28e431c863d1136 0x123457481f30b0a 0x3324116884c83f3) (w 0x10dc46441fd853a 0x1674407820b02ba 0x139c278896b0cd6 0x7cc0fc81fd06a2)))) (q (q (q (w 0x2e540e18ae90102 0x1614001832f01e6 0x12f41df8357091a 0x7ce0e58c8881e7) (w 0x21520fcc585079a 0x3cc0fec48d041a 0xe041bd84e681e7 0x23ec0ed420d8b0a)) (q (w 0x190c2ce816a86f7 0x19920b5c307092e 0x6ec32180310b3a 0x5ac24b821f036a) (w 0xac405c815308ce 0xdec12c82ab1322 0xfec20184010a5e 0x834574854d0822))) (q (q (w 0x6145ca82110386 0xefc1ab848d0b0a 0xc60fe832f0006 0x20457b889d1471) (w 0xf340e7885482d7 0x5ac027420d891a 0x2e40a9846716ae 0x236c1a8805303f6)) (q (w 0x13bc274800d01b6 0xc41e6820d01de 0x3cc0fe8003065e 0x161424683bf06ae) (w 0x73c1aa88708063 0x2e0406d80ef02ee 0x2e0c24688550b0a 0x96429740318062)))))) (q (q (q (q (q (w 0x6d4144404f878e 0x1234018829a80a7 0x2e60a981648063 0x31d44da81fb0cdd) (w 0xfec2a440db912a 0xc4299824f01df 0xc429187a28063 0x54e250803081e7)) (q (w 0xcbc040829d0d89 0x10a414288b303f2 0xf1c18d83350816 0x1740bd83651736) (w 0x7dc461898306a2 0xacc15e82d305ba 0x4042468585039e 0xc45d380f31626))) (q (q (w 0x3ce1d380310942 0x5ae63a81fb1369 0x3ca0dac78d0d6d 0xc45d3835702d6) (w 0x7e647b833481e7 0x26d44b489291439 0xc425683570a66 0xe944a941fb81e6)) (q (w 0x149c08080d90052 0x7541598a8108d2 0x226c422853083fb 0x7f405f85f90bfe) (w 0x1d8437086c30f86 0x8dc2b1882d0f1a 0x15543ee86a300e6 0x123457480f30062)))) (q (q (q (w 0x15a44228342817f 0x8dc17f85990bfe 0xb340fe86d2841b 0x1ad43e1820d057a) (w 0x8dc2ab878d0ea2 0x1ea43d2869300e6 0x2bbc57485c3017e 0xc4079848d03f6)) (q (w 0xa0c0de82c6817f 0x2fc0fec19d0fca 0x2fe01880f3009a 0x2b72106c0c30161) (w 0x84657782670456 0x2b742cc856d1241 0x1d243c686c2858f 0x6d60da873a866b))) (q (q (w 0xd963c685550d69 0x118c0d78643186d 0xd9439c87350dce 0xcd40da82c70956) (w 0x2b92108caef0422 0x8ac0da42c7873a 0x84416387690f66 0xcbc0fd8081091a)) (q (w 0x2d3205fc0bf0006 0x21e2108c5491682 0x148c14282830806 0x3cc0c280310422) (w 0x5a446840bf817e 0xc405f84a082d3 0xcbc03687c2817f 0x32410b421182be))))) (q (q (q (q (w 0x61417a858503aa 0x8ec18380310616 0x128405f80f30006 0x7ec25040c98062) (w 0x32601880c903f7 0xcba018c1fb0061 0xb542338bcf1122 0x21e42a681bd060e)) (q (w 0x1b441a41fb830a 0xcbc407823b0672 0x104424d86550c86 0x8fc39c885503f6) (w 0x1e945bd86b50046 0xcbc4208bb0858f 0x104449b86550dc2 0x30c2b1876103f6))) (q (q (w 0x15543a487dd0d86 0xbe42468585058e 0xc405f80230192 0xc4574815301e6) (w 0x16dc51d4031891a 0x2fe0188357150a 0x22a436582cd0ec1 0x2154077895e8193)) (q (w 0xc42468537017e 0x65c1fe88c88063 0x96463040bf8bae 0x3ce19683f281df) (w 0x54e01f89b50535 0xa6c0a985750a91 0x11401f829b18ea 0x30cc27b4153807e)))) (q (q (q (w 0xa6c63a8429057a 0x1fd408682550ad6 0x190c300803f008a 0x2f940a9841106c2) (w 0x44429988f482a7 0x1143fa829b02a6 0x13ba088c291007e 0x9fa01cc4e70072)) (q (w 0x3443a0415389a2 0x1cc42ae874683f7 0x6240c68a76858f 0xd741f042f5831e) (w 0xbe621084250946 0x2a2c19680951291 0x17ec3ed8a91073a 0x1e14386875f05f2))) (q (q (w 0xbd41f88019007e 0x12fc18942f98822 0x32c403f807906de 0x313c4c980f30a32) (w 0x645b08a8b065e 0x15743aa86eb0822 0x21bc44d839d05f2 0x1d2c31e88c10c72)) (q (w 0x1e617c855d0046 0x16c0f8801f05e1 0x249432f858111d6 0xfc1ae84fd08f2) (w 0xd8200fc3f10032 0x10842fd841100f2 0x1d7417a8023003e 0x7e17c855d1522))))))))) (q (q (q (q (q (q (q (q (w 0x197a03cc6550eb9 0xf6402d89fd17b6 0x1fe1b1845308ae 0x13f42c089df0cbd) (w 0x31c03c40f386ba 0x108450d85fb1402 0x7c163841105ea 0x157400c8b61065e)) (q (w 0x1fc079401f85f2 0x7c548407988f2 0x6401f8b6100f2 0xbba00fc2f507e2) (w 0x286c3ae8a01073a 0x17ec17c855d05ea 0xfc00f8a91091a 0xfc00f8585182a))) (q (q (w 0x3ca00fc3f10032 0x11e4492805b16c2 0xd741f884fd0cbe 0x305203cc019007e) (w 0x6401f80790b0a 0x179c53b407987e2 0xbd41f880190396 0x27ca03fc079003e)) (q (w 0x1fc431c849b073e 0xc500841710c6 0x2a4424685fb065e 0x173c19340f3807e) (w 0x1524176853d09fe 0xbd41f880190a9a 0x28ec0798079003e 0x3cc03f83f1003e)))) (q (q (q (w 0x1fe00f83f11476 0x3ce1f8801f1475 0xbfa176c51d07e9 0xbbe2fc8639104a) (w 0xbd41f889cf064d 0x6ca03cc079003e 0xaf417484830102 0x5452a84470b02)) (q (w 0x177c16381970b2e 0x2a8401f865f06a2 0x13fc5458a91097a 0x6453b8b25065e) (w 0xb1a0d9c4a307e2 0x30e406e8a01179e 0x2c941978aa114be 0x640e884a307e2))) (q (q (w 0xba603a89f283a3 0x17ec1748877189d 0x7c42c0845d03a2 0x13fc1ce832f0366) (w 0x128c5458a77164a 0x645488079098a 0x3cc03f801f07e2 0x7e00f854d1542)) (q (w 0x197203cca710e91 0x5203fc41f16da 0x21d2079c1370046 0x158c3ab4137917a) (w 0x299c32841b38f3e 0x10445fe84bd096e 0x1524536849d032e 0x2d8431d85a7065e))))) (q (q (q (q (w 0x1fd422e81d18046 0x7c09b85330f36 0x61c2638b9083e3 0x11fc0f882f085d3) (w 0x7c609b82e90366 0x230c1158509065d 0x152420889a713e2 0x1b4c0f882f31686)) (q (w 0x11742b187a50f36 0x4dc0d9847f0fea 0x2ff20f8c01f0a66 0x7c0c282f3898e) (w 0xbd40e882f085eb 0x117417481f10ea6 0x4dc0d9847f0fea 0x2b120e8c01f0a66))) (q (q (w 0x11fc0e881f197a6 0x7c29981370366 0x7461a5887c8367 0x6ce00f81b317fa) (w 0xfda178c34b0a91 0xbd631c886f018a 0x2db422e8417124e 0x7c42a8c1d01e6)) (q (w 0x6cc4c381b31232 0x6bc047868c85f3 0x1ae424c86430b5a 0x19242d28033009a) (w 0x129c0b981950332 0x1fa43f584b50972 0x8c07383370a2e 0x194442288ee8067)))) (q (q (q (w 0x261c48380810066 0x12f422e8b61065e 0x3cc4c48b6d083e 0x7c0d98855183a) (w 0x1d542c7403385f2 0x5bc154809904c6 0x82c0b0827f07f2 0x167440785ed0c5a)) (q (w 0x32543298651035a 0x65c04082410972 0x155c3aa408f81a2 0x23c5e840998f92) (w 0x172c0f0803300f2 0x3cc5b682f10a6e 0x12f42628c1d083e 0x262442a801f0a2e))) (q (q (w 0x12d420f40338366 0x10943ff408f893a 0x7c1948b6d01e6 0xd8c4f140e790aa) (w 0x246417a80f2832b 0x10442168425092e 0x39c22e89870a9a 0x3ca019c1b30066)) (q (w 0x203c1d840e796da 0xcbc0408a390c86 0x155c08a89890a12 0x155c3e584770b0e) (w 0x261c019885508ba 0x306c07940338366 0x5744be80bd0202 0xcbc03c80811842)))))) (q (q (q (q (q (w 0x215400f802316c2 0x190c40787571312 0x2f420ccc9871472 0x26240cc874b0e6e) (w 0x261c3a686eb0132 0x6cc22e8033022a 0x2db43ff80f28067 0x32920ccc8550652)) (q (w 0x203c0af80cb019e 0xe7c02584990c86 0x1a2c5e0833100e6 0xc6c18e848b0252) (w 0x1d3442a8431130e 0xcc01880f30dd6 0x1e2065c45d003e 0x64c05e80d10512))) (q (q (w 0x107c5b684bb07ee 0x21bc3f784e7093a 0x125c193863906fa 0x161422e841107be) (w 0x262400f803101e6 0x261c3ab80cb0886 0xe2065c03310aa 0x192c51c41ad8a46)) (q (w 0x12f43ae8a0b011e 0x26242c2845d0a9a 0xcc42a89870886 0xc40798b6d0196) (w 0x13ca065c01f0066 0x230c59a41b38636 0x19d42d341e189fe 0x3cc2a481fd0822)))) (q (q (q (w 0x3ca0fec01f0062 0x7c019803113ce 0x28ec21682f28483 0xaa60c3801f0196) (w 0x32c299803109f1 0xaa6154801f0066 0xc407984330735 0x1b2a178c01f0066)) (q (w 0x10b4001847f03fa 0xc8c2a4875305e2 0x1fd43a881e10552 0x14cc13887570b0a) (w 0x7f600f80330196 0xe744cc84f30d59 0x7f423c87530eba 0xcc01880f30482))) (q (q (w 0x7f600f80cb0eae 0x7f41bb875709e5 0x14cc27c801f0196 0x7c01980310196) (w 0x11fc0d984f88197 0xcc13884ad0062 0x12220d9c01f0a66 0x1b420e862b1006)) (q (w 0xba40a181550f4a 0xddc5e581e117fa 0x2b14242872f0da6 0x161420883df0366) (w 0xcc29987f50062 0x32c2b1879b003e 0x13e20a1c01f10fa 0x12b4018887d1436))))) (q (q (q (q (w 0x50c23c853304e2 0x26620a1c01f0066 0x32c2ab891916ee 0xc40798b6d130e) (w 0x6ce0198143003e 0x11c24989b30c25 0x19441ca86390c3a 0xe7424e808f0182)) (q (w 0x153425e81151416 0x161422e841f16da 0x158c2b0803101e6 0x155c3c380991312) (w 0x21544c384430196 0x11e00f81430066 0x41c1ce809513f1 0x11ec3708115083e))) (q (q (w 0x6cc0238a1b0822 0x1e1c38887cb130e 0x32c2ab814310aa 0x1174019803101e6) (w 0x6b2019c01f0a2e 0x34403c828517ea 0x3cc2c28989017a 0x7c29b80030062)) (q (w 0x12cc50d835d1292 0x266448c84111312 0x7c01880f3073a 0x2db42a38855130e) (w 0x11e00f803101e6 0x63c0c4818d0b95 0x32e2d186a28183 0x18e44378b6d07e5)))) (q (q (q (w 0x19c09241438936 0x50c1c8838300d2 0xebc5438501130e 0xd74019845708a6) (w 0x3cc20888551312 0x19e0608a1b0852 0x16145e581cb00a1 0x10ac216842900ce)) (q (w 0x26240608a1b06ba 0x168c5bb405190aa 0x203c31c849b0fc6 0x3441fb862f10de) (w 0x19e4c385d500f2 0x404119896d00f1 0x2db401983c908b2 0x263a034c855003e))) (q (q (w 0x13c408a8047073a 0x7a40eb849d09d6 0x2db4033806902fe 0x10442c28bcb083e) (w 0x10a4079842b085a 0x30450d835d130e 0x1442e588551312 0x4541ce8142808f)) (q (w 0xcc22983af01e6 0x1464c4885506ba 0x261a033c39d0229 0x10a4208804700a2) (w 0x23a023c0c11436 0x59c0688b6d0c9e 0x1464c4801f00f2 0x26c41d7849d00fd))))))) (q (q (q (q (q (q (w 0x151c25e80510c4e 0x3cc023801f0a6e 0x59a023c4110852 0x2662028c5371362) (w 0x261c034c91900ce 0x92a023c04716da 0x7c02380f3178a 0x3044c488550066)) (q (w 0x28c0bd852e808f 0xd8c20484551556 0xc412583c3132a 0x262426f85868287) (w 0x26240cb8bd082cf 0xdc1db80fc8313 0x3c60788918806f 0x261a0c6c0470a89))) (q (q (w 0x6b61a881150fce 0x3c64c3835101e1 0xde13580d7006d 0x3cc4c3806701e1) (w 0x7c01980470286 0x39a033c8551312 0x21544c480470286 0x19c073c01f0066)) (q (w 0xc9c29b8179006e 0x25d4294852f155a 0x7c02380c102ce 0x11544c4836306ba) (w 0x261a033c8550066 0x50c079891912b2 0xcc22a81990202 0x7c02388551312)))) (q (q (q (w 0x3c600f8067101a 0x186448081890975 0x66420f849d035a 0x19c078807916fe) (w 0xcc42a804708aa 0x12f40c64067803e 0x107c0c985250972 0x34403c8289050a)) (q (w 0x18a448083f9017a 0x50c07981ad0c32 0x39c1d78033008e 0x21544c4801f00ce) (w 0x50c03480f280cf 0x262407389870066 0x1a600f804710aa 0x172a078c0470a99))) (q (q (w 0xc0288a4f0396 0x13c44808919011e 0xe744ce86191332 0x12f426281150fce) (w 0x50c07980e701e2 0xd4400f8033008e 0x215403389871312 0x19c33e832680cf)) (q (w 0x262402380c106ba 0x2632033c01f10aa 0x1e4078c08101a2 0x30418d8037806e) (w 0x2624023814301e6 0x40454380e700d2 0x114c1e083af08ae 0x215400f803300ce))))) (q (q (q (q (w 0x131c2a64167865e 0x1440ed818502ce 0x7c4c480470a12 0x131c29b854a82cf) (w 0x626023801f0b96 0x3f2065c0730195 0x32c4c680bd0272 0xc6c0c48035024a)) (q (w 0x59c27381f5138e 0x2624023814301e6 0x2a1c0738069003e 0x114c1d784570202) (w 0xd642a803300ce 0x23c036864d0719 0x261c25e8155073a 0x6140ed81150a96))) (q (q (w 0x262427080e7008e 0x283c18887e68197 0x19441ca84130c3a 0xe74047807f066e) (w 0x261c25e84c7022a 0x10c404c89070a96 0x2624023814301e6 0x148424e83af01ce)) (q (w 0x2154019806708a6 0x1484065807f803e 0x19c229801f006a 0x7a01ac8550066) (w 0x19c229804718a6 0x25aa04cc8550066 0x12f44c381c5105e 0x3cc24f854d00f2)))) (q (q (q (w 0x21544c480470286 0x107c034801f0066 0xc9a065c11509e2 0x32c2e58501006e) (w 0x2f74276832f00a2 0x3cc06080350132 0x1a44c480470286 0x115c0808a8701ce)) (q (w 0x19c22983c1075e 0x53442a801f0066 0xcc0338855150e 0x26346418078806b) (w 0xcbc0d1808101e2 0x11c0a180f317ba 0x404073801f1312 0x16c0038453075e))) (q (q (w 0x19c0198457006a 0x5a01bc07f10aa 0x152c0dc81bf0506 0x1e200bc5210a4e) (w 0x21e407885250506 0x5c5ee832f0a92 0xdc0c381850176 0xd40038b4500b6)) (q (w 0x2a1c08083af0782 0x50c079845708a6 0xcc42a8989008e 0x39c0348067003e) (w 0x198c047809a802f 0xe3430c889b1202 0x12f40aa839d00da 0x11c4c4854d022a)))))) (q (q (q (q (q (w 0xc2c280e700ce 0xd600b898700d2 0x322201bc0510071 0x72c31889cb0466) (w 0x14dc29085cb08b2 0xc01a80370a92 0x19c03480170b0a 0x7c42a8989008e)) (q (w 0xd2c17440178066 0xd663a8a3b1722 0x31c0cb865b096d 0x11641cd8a6d0b4e) (w 0xde122825b0152 0x2042cc87131159 0xa2405e804d0d72 0xcbc01b802311a6))) (q (q (w 0x136426d883d042e 0x10bc40283d9093a 0x12f41a581bd0372 0x161463a82bd09e2) (w 0x13f450d803101e6 0xd41918549136a 0x14cc019886902d6 0x5c5fe801f002e)) (q (w 0x16cc42f4035803e 0xd401bc11917fa 0x13c429985490822 0xcc00f8017136a) (w 0x26d42788036806b 0x14cc01985490822 0xcba01bc01f002e 0xe6c5368b61111a)))) (q (q (q (w 0x136419383d908a6 0x3cc5fe88050696 0x15242088a1b0842 0x13f401a853310d2) (w 0x7c00b89b5006e 0x74417440358066 0x21a401a83231722 0xcc00b816b18ea)) (q (w 0xcb40fd4017803e 0x315200fc3f507e6 0xce24b849b0732 0xd603a822d1945) (w 0x1a2201bc8630421 0x1c4c4b640399372 0x1463e1832e808f 0x144a033c3a116f9))) (q (q (w 0x9a451a40698456 0x11203fc58511da 0xc4597408f91fa 0x94408640998012) (w 0x204c28a409b8032 0x232060c33f0682 0x16ac4228343025a 0x28142df40cb8752)) (q (w 0x39e3f1839f00e6 0x1fc431c8723092d 0x40e340f192fa 0x62c6858f0ba2) (w 0x2d0c07383ff0da1 0x1dbc3b287690d1a 0x2ccc2938a6e822b 0x255408081130e96))))) (q (q (q (q (w 0x2dcc3b380070d1a 0xc4012840d0822 0x2140148769022a 0x12341e18b728053) (w 0x1ccc48980168227 0x39c346411580de 0x313a092c3ef0233 0x494346839f0546)) (q (w 0x1d94012806d022a 0xa40898b170ede 0x29ba014c769004e 0x162c2df41159056) (w 0x1cca092c76900da 0x4944be815f025e 0x5a092c06d0e96 0x1dbc092812d853e))) (q (q (w 0x1bc40518acc824b 0xf0c246802900aa 0x5a097c1250eca 0x23f402c8089022a) (w 0xa40928765025e 0x1234018803e8053 0x2261688a8880b3 0x2243378c771691)) (q (w 0x982092c5330356 0x1c40d7412f837e 0x7401f41398452 0x53611589dc803b) (w 0x59e35a85550d85 0x32615e82b70191 0x1eba0b5ca2b09d1 0xb845e340ed81da)))) (q (q (q (w 0x5ac5f08bb48313 0xfa0b5c1d50a12 0x636610845d11d2 0x116c22e83510661) (w 0x1b7c41687a708aa 0x63406186c102c6 0x63603880230e8e 0x30c16c81c31655)) (q (w 0x63400186c102ca 0x1cb41168baf0f6a 0x2b405480230e8e 0x1f420c6c7db0d42) (w 0x213c13f8199832e 0x1d1c06186870b7a 0x6ec18641a38046 0x3dc07c834d0076))) (q (q (w 0x1cb40c681a30d82 0x27c0528009048a 0x80406585da8077 0x32e038822d0b06) (w 0xec39680b30f69 0x8c01d89f5060e 0x8b444383428077 0x11c43e881970fb6)) (q (w 0x8c3a382d70fbe 0x3443cb40b380e2 0x32c0e182b281ef 0x1a843da80b30fb6) (w 0xec39689810dbe 0x89c13180008077 0x208413f827d0446 0x213c3e2870d116e)))))))) (q (q (q (q (q (w 0x13240cc815f0b7a 0x8c3a380c30032 0x1f6c01d86c1053e 0x8b459540018e5a) (w 0x1cb432080008077 0x2ce08f88268003 0x1a1a000c001002d 0x11744b940f98186)) (q (w 0x63622d845506a2 0xd4431c89c308a5 0x4040ae86c50fe2 0x11ac1ee4199831a) (w 0x13243e2878508e2 0x68e01f84310032 0x130423981e70195 0x3041ea856906e6))) (q (q (w 0xea4244834300d2 0x19ac3ed80710452 0x1e1438681390c86 0x1dd43da872d0f8a) (w 0x10c426486a10002 0x144a000c03f0032 0x2ca2034c6630952 0x7540848a2d027a)) (q (w 0x13742c040718046 0x32e00982ba8183 0x9601580251029 0x52c02c80f70e8d) (w 0x4b43af402b8002 0x3dc0ea801881ef 0x264c3ed40f78002 0x1f4425184ef06a2)))) (q (q (q (w 0xac0ad85bf0c36 0x3dc3da85850032 0x3dc02c879681ef 0xd6c2098a0c81ef) (w 0x126c025836d027b 0x186c31c838b0932 0x1cc3f185bf0fe2 0x10c43cb88970656)) (q (w 0xfc02c802b0992 0x1f143c286a10032 0x4f2015c7b501ee 0x126424d804106ea) (w 0x186c31c808d0716 0x1f8c2df87f10b52 0x1262020c39f00e6 0x17e431c82ff00d2))) (q (q (w 0x1424514803e80d3 0x632046c0010032 0x9c32280ad112e 0x2fa403682170576) (w 0x5c19c81d5063e 0x142401f802b011a 0x90a015c0010032 0x2360fb818705a2)) (q (w 0x13c444d8c5b1125 0x1dd4036859900d2 0x234609823b0f86 0xaf410f80190002) (w 0x1f6c015889703ee 0x11bc19d81a28057 0xa7c5e088a712aa 0x2a0408f86df0202))))) (q (q (w 0xfc00080190056 0x1ed400b86a1112e 0xae23e88388003 0x1682034cab50001) (w 0x1a22046c6630c72 0x149447a40f780e6 0x14ec58e40ab8156 0x8ec11c83190112)) (q (w 0x1c2044c2d71692 0xb5c58f84a305ae 0x8ec18c853f0112 0x72423040719692) (w 0x1c6011808900e2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(1,14966702233),(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,102816619585687),(10,14362787926),(11,186),(12,1982698),(13,40686628233238),(14,15705260215),(15,1540331134025130066),(16,117657945636953),(17,1581239),(18,1058448728514551943),(20,8966176086144683466816),(21,76472638633812279633854604),(22,13356163207),(23,31131869222130632009891854),(24,16309280983),(25,123323420671525002857349186),(26,34155954825249610090799121),(27,86446866914426674370256918),(28,157242377027610),(29,508932599234871313),(31,1982682),(32,144296340892041807014958735740452665999377),(34,133605495619799),(35,504451542616039450),(36,122060220588179),(38,81),(39,1094498968694907027),(40,1058448728111824942),(41,100617193595030),(43,1071953480082833547),(44,1827031),(50,98968060395688),(51,1657386792527601681),(52,1017933926738837618),(55,391858252256043022),(56,139101174456495),(60,138550948839478),(63,564568062502270435743052775566),(66,1425551),(67,9335110971468977643707),(69,8412557571358933221526),(70,1020139064050529419523300655121),(71,1094496219915960474),(74,18943588268311194510422005431646044183),(75,282270278373146871828672757766),(76,133605092409491),(77,15705006261),(78,65289816543467323255890056),(80,1089987121790656665),(85,626471110018100837005806428315),(87,8965964399369407094918),(88,252231818856939542),(89,986394433817034909),(91,93698687838172068329078806),(92,66497856779740532003995788),(95,1135026965078990887),(96,1139531665628430507),(100,9297924710858509262909),(101,842273747041992855),(102,9335110974765364846745),(109,76473524235190092762087592),(110,968374536809668746),(115,463924093771759633),(116,11807051219843796566064),(118,83569729544279),(119,1099011914439549075),(120,76473523645144865370988558),(121,14362820694),(122,1139544860506161304),(123,12214255631),(124,157233854144537),(132,1058470170803527855),(133,16040935471),(134,1917106),(135,100058712563728),(136,15705260247),(137,1094495120403849351),(138,73450914353572713774268550),(140,7084013648398239924246),(142,16624574905800796888285198),(146,626471110534623181868555927722),(150,59),(151,15637487750),(153,1053959970750283865),(154,139102985756733),(155,139103053766856),(156,130869909619371662761017361),(157,25841342136342),(159,999917328266371207),(160,95660330500118),(161,8966176086696251818199),(166,34155991763778153507987503),(167,7932942225442484600967),(169,26297162157928486757777430),(170,1071984816164249742),(172,292764215704494094),(179,138553096077336),(180,58035080872014400401326216),(181,1135036313881764015),(185,194621209395299),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(196,9335146978823103660189),(200,157233853874183),(202,8966176086146227085451),(204,8191340772500666187790),(205,128655746875456),(210,292766964819116057),(211,100067236438150),(215,1072086299601892661888882589710),(218,6715299442754557706254),(219,1135035758756839558),(224,842270994436988975),(226,13208337187767973240879),(227,10994736881380184383498),(230,76472970648196653763477643),(238,1053937981860438154),(239,8670956114573656211590),(244,1058470171944280203),(245,31738066224965565326655522),(248,9335151501116777660572),(249,71939757056536980334420136),(252,896313094212731014),(256,216198623455821838),(257,16913350768),(258,11142342363015744405542),(262,252231818856939545),(263,1139531116678127770),(265,59485224696296469153607600217912557602),(279,391843957598208026),(280,6899883986427813683214),(282,12322934004627232448526),(287,981884784526180375),(291,1089987120515678387),(292,986407080079843475),(293,1094495670428688586),(294,130869909619371662828232738),(295,139104530219218),(302,1089971177462849682),(303,7895909108658951888924),(307,1135012667535532079),(310,990912328974688403),(311,121508719665298),(312,1099011914909606109),(313,108816532138533191453835302),(314,68916963040793071808077959),(316,8080642294215360282803),(320,9298163418683137220747),(328,15705260144),(332,120410953146515),(333,16913350874),(334,794705),(336,107295856132375647535620130),(338,23689642006),(339,7083986621301373919257),(343,1058470169796796589),(351,138554706690072),(352,16980533415),(353,73450656103665879947215002),(354,67103500542349300480794638),(355,133053390700598),(357,100615112966278),(359,2515266397298923014271456770277404),(364,869297543829495962),(369,100617260695599),(371,6845489167),(374,12618090908758831423510),(375,560804118059628192220234541538355454427165),(381,98967590600816),(385,6419975897188529389590),(395,29319698112926089977380876),(400,122060623503573),(402,67103463504789951357313171),(405,53332153016342),(407,1425454),(408,53332488568849),(414,508960090112966670),(418,68916963067816319242567830),(419,15637995654),(425,26391433527318),(426,102816619503751),(429,12175328519691929477130),(432,193521630584920),(436,292766964282245137),(440,1062978719843836079),(447,3210026233591258021926),(459,1094495120403931271),(465,16913350752),(469,133602945179798),(470,1504313883556061254),(473,986391134678147211),(474,1139514622124294256),(476,508960089173049358),(477,105559626489920),(487,15975704609030874193934),(488,12618009843414642122777),(493,842259452384034928),(498,100617394946216),(499,396364600662237198),(500,138552827338838),(501,12550856870),(504,16913416378),(510,138550679658550),(524,9335052420824390131869),(525,123314123386405014953541657),(528,125358889951436),(531,1094506113641406611),(537,53332421566489),(538,16376340681),(544,1139531665762771132),(560,9335142475223409205418),(563,138553096110173),(570,9335052420825128337562),(592,1917155),(593,1982691),(599,1094502817254269082),(611,15638003880),(636,134155251400856),(643,138554371571884),(646,1425423),(664,12988012083499487592462),(668,1139544311555875029),(690,1292580925569687590),(695,102816619511955),(696,13208332681419566800943),(705,1360149213027319825),(708,14351864145614343323654),(710,14315123789751604543522),(712,14942159955973048975366),(713,15089733908562725388294),(714,15089887040847405711394),(717,3514655),(718,3547439),(719,1139529465464283305),(727,3449113),(728,138554170064950),(732,133603213631638),(737,138553096323126),(739,626465065573366618506594238632),(740,157239760052279),(746,100617059246215),(747,16913219686),(748,3481903),(750,9335110967619747274927),(752,963869287847886934),(753,1094503916228755635),(755,1139536064547487913),(758,3547447),(760,139103925928117),(761,9298122867041077305433),(763,80273610948675),(768,3547457),(769,3252579),(770,508960090381434950),(771,3252585),(772,8412584596254762442891),(775,8965959893570219761815),(776,67103352950441142543343768),(779,16376307865),(781,3481935),(782,3514703),(785,157236001693743),(787,133604757135541),(788,3449175),(792,1071985917487882413),(793,9335147005211651268781),(795,80273610948710),(797,1139544312159944886),(799,8670969634721743126733),(803,80273610948720),(810,508960090112778262),(815,1090000867967975594),(816,1053922586415644778),(823,1026919683100868776),(826,3579078226250094272541),(828,7083986621301373984785),(834,626471110756020154395644092595),(835,19193520150),(840,968374535333167216),(844,4169450593403546238990),(850,1094495120471548039),(851,684627416971264024),(860,12885303343),(867,13318999609771288756258),(881,1094477526070575272),(884,819735405792378934),(888,864771402066083904),(889,40686628061198),(894,80273610948704),(895,1139544861848600780),(899,123617277192009961460531234),(903,119861331779735),(905,7516905543),(907,8153969840667520000025),(908,1292580927314640918),(911,7896026174758721044494),(913,16980533337),(915,9335115476168116633800),(923,279804675603069025610187005986),(966,292764215570276366),(982,463901001410535446),(989,98967590600806),(993,1058448728514699406),(1008,95665095704625),(1009,19193315345),(1011,1504264404458881094),(1015,3383655),(1016,3383583),(1017,2629919),(1018,15705260218),(1020,2398346971951317467174),(1021,2941215),(1022,292764765326065678),(1023,1094495120471548102),(1024,3383599),(1026,9335147000265660768408),(1027,100953497265085985509793806),(1028,1585372628460961856),(1031,3547423),(1032,29058351118),(1034,1058448728514674830),(1035,11142297321521979711530),(1038,1441214007528063023),(1039,981870488190722141),(1040,211692274780913678),(1041,100617260572819),(1043,869297544366366874),(1045,1094477525801844870),(1049,8154375214670621786268),(1050,157233853964302),(1051,139104596893867),(1053,15571017881),(1054,139104530088114),(1055,292766964349321230),(1056,851266649557827642),(1057,963850593868234838),(1058,3514721),(1060,9335147005763823296690),(1063,3449143),(1064,157786428899408),(1065,707150362641645626),(1066,16913219770),(1068,1134987379708313724),(1069,1134975283401990191),(1070,4169256925423617753102),(1071,15704998000),(1072,4169256924873861939225),(1073,157236001628185),(1074,1292563332980850710),(1076,16980418780),(1078,396364600662245398),(1079,3383639),(1080,1026919682631098536),(1084,133605159698599),(1085,16980418748),(1086,16980533464),(1088,1139516821147631770),(1093,3579082729848245289008),(1094,463919145969639449),(1097,1062978718233223343),(1098,139104530219186),(1100,2398346971951317434382),(1101,3383631),(1105,9335142501614171562171),(1109,1585335794821455960),(1115,216198623187353614),(1118,229),(1119,102816619372691),(1120,3481969),(1121,1071985917487980717),(1122,990912328638873675),(1123,986391133537132696),(1129,1004408282301333551),(1130,2398346971951317467150),(1131,13208332681418425950255),(1132,1769577),(1135,8781708649256550097035),(1136,76472970805842434749710536),(1137,8191340775256492564627),(1139,6442835983),(1140,8191345281055680061587),(1144,1103514963975757970),(1146,1139544860908855483),(1150,1094495120404332698),(1152,3449191),(1153,999917328870465671),(1154,102815746203699),(1156,8634076146574324023500),(1158,14496964777),(1159,12322888965331752198158),(1162,1094477526070542490),(1163,869297544030929050),(1165,9335147001365508333783),(1168,4169450602750603173935),(1169,8966117539351138853014),(1170,9335110969269954388122),(1173,999917328870744214),(1174,100059182391311),(1176,1396163716999209010),(1177,12323244744204286869518),(1178,68916815309192502525001883),(1181,999919527894032538),(1182,157236001456153),(1183,1094498968359362743),(1184,76473561169208987493032109),(1185,252231819058135054),(1186,1441220604597829661),(1187,157236001693722),(1188,3579064714900986707990),(1193,436897547735482382),(1194,53332219740177),(1195,157234122432534),(1196,436896997308579865),(1199,133604757168309),(1200,194069171617862),(1201,436897547735875654),(1202,396364601467518990),(1203,436897547735482390),(1207,8966176086144348250251),(1210,133605831123154),(1214,157236001693710),(1215,1139540462862344379),(1216,106115422724249),(1217,119857237680263),(1220,16913350842),(1221,1998937),(1226,999917878962176135),(1228,436896997980028953),(1229,14497259731),(1232,1900633),(1235,1026942225639629000),(1236,549711573584510956456020467734),(1237,14161469587),(1240,133605830877365),(1242,139104530301148),(1243,9335147000265929572564),(1245,11806425149669825175577),(1248,436899746356256785),(1250,1139544860908806301),(1255,16980312277),(1256,851282596369686674),(1257,1053939631262097546),(1266,8670969634721742938251),(1271,1139516821147566234),(1274,1089975025887764626),(1275,8929066404872709161106),(1276,436899746758737942),(1279,1139539910891774106),(1284,133603213631654),(1289,8191327264457543311495),(1291,12322934004626560786446),(1293,125358889861273),(1296,2072757),(1297,1139539913106481325),(1298,139102986395829),(1299,188030850195478),(1300,15973703895),(1302,8929070911221921120426),(1305,14497161385),(1306,71939498793112199188775054),(1308,193521630584924),(1309,16980312245),(1310,7084369463005371957271),(1311,16309223605),(1312,8966176069101918019757),(1313,601707171482019217629267410998),(1314,9335147005764158841032),(1316,842273747645841542),(1318,157233853972505),(1320,16912375920),(1321,999917328870719511),(1322,1049460773465284818),(1326,12148154542),(1335,1058448728716075162),(1337,508942495779250218),(1340,102816485294234),(1341,819754099772031030),(1342,1139531114798727325),(1343,133605831155925),(1344,1058449279075868826),(1345,981904030141407378),(1346,139102986346675),(1350,508960090112999438),(1355,157236269916174),(1356,12483190896),(1357,8006855301971831169081),(1358,76472970805842434749694106),(1359,11142657661718971670542),(1361,1103514961828012178),(1362,1950085030084952078),(1363,9298023808193931911324),(1364,6899906535768877908119),(1365,98416425255046),(1367,14564253830),(1368,999917328870326406),(1371,73450582456316567458594962),(1374,73147133372170714242826386),(1375,138554371711148),(1376,106114617516192),(1377,118210050842771),(1380,67103463630901737583501462),(1381,134706416558269),(1383,71032730830600308289519770),(1384,138554371571901),(1388,1071985919098724522),(1389,62127104802833),(1391,56523849801464234482458638),(1393,1094477526070583465),(1394,16913219696),(1396,16913219680),(1397,1585335794821431325),(1399,138553096405056),(1400,100062000963623),(1402,68916852234211894783967389),(1403,1504264404458881038),(1404,1504263854031978510),(1406,6936818045460759527558),(1408,8412584591307564245127),(1410,216198623455789070),(1413,1071962826737049773),(1414,133055739748507),(1415,864790096045736000),(1416,824256600088977543),(1417,102816283992218),(1419,117660629655616),(1423,1139544861848338604),(1424,9335124487216131694765),(1426,1139539913509036205),(1427,8781492448434943377550),(1429,216198623455789073),(1432,8634076146023963771018),(1433,8670987648018593210506),(1434,139104530301116),(1437,67103352950441142543122578),(1438,1004399485672153223),(1439,8670811988390866796691),(1442,8670969634721742692491),(1444,139101174456496),(1445,139104060137653),(1447,8191345281055680061597),(1448,8412697201641495560338),(1451,14631256176),(1456,15772401839),(1457,71031291808897980798419078),(1461,100062068351030),(1463,119311374590104),(1464,1076478522535624838),(1465,999917328870269063),(1466,1139514622124294240),(1468,9298023790046486437952),(1471,133605830647955),(1474,138546787311687),(1475,8634076146574324023435),(1476,157233317101590),(1482,9298230999068712468650),(1486,819740354534367366),(1487,13577312604388730609711),(1488,118209782366361),(1489,7084369414624242950166),(1491,124806650757288),(1492,8412557571359201657000),(1496,106115489980585),(1497,16912449551),(1500,1099011914909573335),(1502,15089733908563463725062),(1503,8191345281055143190685),(1504,53332488175633),(1505,8670969634171383144587),(1508,133603213631623),(1509,8228225255655572308142),(1510,8412557571358731853959),(1511,4169401060403439853593),(1521,8781654578571083301017),(1523,118209782268039),(1524,71939166783244619765596315),(1526,1094495120404078731),(1527,810742502202212376),(1530,100617059377302),(1532,166583595704412),(1534,16980533480),(1535,1139516821147631786),(1538,1139544861378617517),(1539,117659959230487),(1540,98967590600800),(1541,684577383084515351),(1548,9335110967618539217053),(1549,8966144560948835467414),(1551,8781699614017601216678),(1552,508960090381213718),(1554,183623408468015),(1555,4169450602748791193647),(1560,1441214007528095791),(1561,1441187618913443865),(1562,8412557571358731714695),(1563,193526261055542),(1565,134702725259445),(1566,26391433494550),(1571,1876184),(1573,100063074705447),(1575,1504258906229702670),(1576,157233317101585),(1591,792729753094307879),(1593,193528878473313),(1594,139104530170044),(1595,139104529817769),(1596,1139544311689871517),(1604,8781469930986696687784),(1616,123314123386407213708361757),(1617,31133049948863736691679246),(1619,770141377353924622),(1624,13577312604388260847663),(1643,119857237327899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570095 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c23081cf0031 0x1e9401d86928113 0x52e2998836827b 0x2ac2998c05049d) (w 0x2240a589170566 0x136c092408985ae 0x14cc59a8b1f0c76 0x22416b887b0046)) (q (w 0x59423e803e8157 0x49616b80ab0612 0x19fa0a5cb2b0d29 0x52c09e8b2b0866) (w 0xb5c5128a2d0386 0x301c4638023065e 0xc240388015056a 0x87c16b80ab0046))) (q (q (w 0x1eca09ec1251692 0x1ebc39d8695006a 0x2e20a5c04d0e42 0x27c0ee84fd00d6) (w 0x4f455182b1001a 0x25fc5128a2d0612 0x8c055812511ea 0x1ae044807105ae)) (q (w 0x16f40e1884f016d 0x27e0cb815f1042 0x161a05bc6550e25 0x1ae03580710006) (w 0x297401180ab1459 0x2e65a4807105ae 0x117432189a10929 0x134040814b154a)))) (q (q (q (w 0x16c4e984d712fe 0x8f40de80b90386 0x1c4011832f002a 0x1ac0448b49043e) (w 0x160c400808c80b7 0x1a24068835280d7 0x70c197802300d6 0xbc3e7406b93de)) (q (w 0x1ac3a2808101a2 0x27bc0e1832f0046 0x2caa017c881048a 0xbc39d869501a2) (w 0x70c10f832f0046 0x1c45a4805b13de 0x2017c023002a 0x127428f805b8a5e))) (q (q (w 0xb942f8406b875e 0x23641e80008113 0x179a05cc0451369 0x28ea092c8bd0842) (w 0x1cc50b413d8842 0xd61d0803482cb 0x620c6c9030439 0x34004810d1056)) (q (w 0x26604c80008347 0x1a320d5cbc10d19 0x95439980f100e6 0x1dc42a9810d0eee) (w 0x1ce0d581070e96 0x55c5de832b1941 0x18e440440f180fa 0x3c44be41578fe2))))) (q (q (q (q (w 0x1ccc3918157128e 0x2de40cd810d04aa 0x1d8c37786cd00e6 0x1da401887650ed6) (w 0xeec04a874a80e7 0xeac03f8b0f1482 0x1bbc28b80bd17ea 0xc43b2876d0ec6)) (q (w 0x1d9424780290232 0x1dbc19780310ed2 0x27203fc8d300e6 0x153429a8327069e) (w 0x105c3578a3f0a92 0x1d943b6807f0822 0x1cca04ac0310ed2 0x1a3401887650cf2))) (q (q (w 0x21b204ac0950ed2 0x1f0c3a58107162e 0x10204ec0310eca 0x259c10c868d043e) (w 0x161458783bb0396 0x106264876b0ec6 0x41c3a581d514f1 0x255434640f18202)) (q (w 0xa404e804101e2 0xc43b287670656 0xcbc32a87728083 0x1ccc06886750082) (w 0x1da43b286cd00fe 0x131a020c0730062 0x1614014854d02aa 0x1abc001848f0636)))) (q (q (q (w 0x1cc0208411082e 0x25401887650ed2 0x26dc53f887c8053 0x1b0a020c0310536) (w 0x2f8a039c6bd0aa6 0x87c5fe88050372 0x7c317860105fe 0xaf415584110052)) (q (w 0x21a443e80db138a 0x93c13883af0afe 0x542c280ab0a66 0x86a03fc03104aa) (w 0xd2c0de8bcb0b92 0x17b413f81930a8e 0x104400f862f101e 0x14a42a483af0782))) (q (q (w 0x5406882450b0a 0x172204ac03104aa 0xcbc321821b101e 0x3442c2865506c2) (w 0xd440a28458813b 0xee407d80fd02d2 0x6dc0368bb1167a 0x15c10d82ab0562)) (q (w 0x105c0398003042e 0x150c0dc8203013a 0x4342c281bf037a 0x3441d180170136) (w 0x2e142a987cc80af 0xe74101409d865a 0x15c2a640ab9292 0x25429280ab0822)))))) (q (q (q (q (q (w 0x16c406883a304b2 0x10404d807f013a 0x5c12a80150942 0xbba02bc031021a) (w 0x1a3c351828d059a 0x1a043f886830d2e 0x8bc4a38adb0052 0xb0c1018101023e)) (q (w 0x724644823903ee 0x311c039866f0006 0x9142c28411082e 0xe8c1958057013a) (w 0x95400a85b101a2 0x5c04d807f0062 0x2ac2508041021a 0x2742d880d10746))) (q (q (w 0x54250809b00fe 0xc4086801704aa 0x5c40b6811c8053 0x21443f1404182de) (w 0x1d40874057873e 0xbc27e813c80ff 0x2260c780891696 0x204ac3c30001)) (q (w 0x14dc00040ab84a2 0x3c6415800081b7 0x97207ec5270001 0x14cc00041078a2e) (w 0x4661e08000821f 0x208ec3c90001 0x14940004145878e 0x55e12a800082ab)))) (q (q (q (w 0x20b4c5350001 0x95c000417184b2 0x66e43c8000831f 0x23c20d5c8fd0001) (w 0x145c25141ad8a2e 0x6de49f80008367 0x20ddc9b50001 0x14e400041bd8c4e)) (q (w 0x7463ff80008397 0x228a0ebc91b0001 0x28fc00041db8a2e 0x786371800083bb) (w 0x2af20f3cab70001 0x290c00041f58a2e 0x7f628b8aca83f7 0x2108c5171619))) (q (q (w 0x1a94000421b912a 0x88e5dc8000843b 0x2113cbc90001 0x2cd400042299412) (w 0x8ce4af8000845f 0x211dcbed0001 0x2904000423d948a 0x94625780008483)) (q (w 0x197a12acc1b0001 0x31d400042578a2e 0x96e43e800084b3 0x212ecc790001) (w 0x212400042619362 0x9ae28b8a2c84d3 0x2138c51707e1 0x16e400042a38582))))) (q (q (q (q (w 0xb065bf80008553 0x2022c0450001 0x18cc000424b8496 0xb3628b89f48587) (w 0x2168c5e30001 0x245400042e598ee 0xbbe4db800085d3 0x2a8a127c24f0001)) (q (w 0x1a1400042f18a2e 0xbd6307800085e7 0x2050c5170141 0x145c4fb40af815e) (w 0xfe28b803e85f3 0x200cc5170031 0x145c15f4309872e 0xc2e2138000857f))) (q (q (w 0x2186c51708c1 0x50c000431392ea 0x23e04780008287 0x2163c517058d) (w 0x65400040318062 0x13e0278000832b 0x2077c0ef0001 0x624000431995c6)) (q (w 0x45608a80008313 0x218ec96f0001 0x145c123431f9246 0x44e0898000848f) (w 0x205cc0b90001 0x25459840018052 0x58643281608053 0x1d22191c39d12c5)))) (q (q (q (w 0x76c00c43358aa2 0x1cfc21081db807e 0x1cfc2104337866a 0xcde19b82c68673) (w 0xcee20883610e89 0x75410c806d1265 0x87c115832f0a12 0xbfc09a85128433)) (q (w 0x1ccc3a2839d0432 0x23043988019005e 0x18f4300889b0aba 0x5419d86430c72) (w 0xb1a09ac45d066e 0xc5a10cc337005e 0x8dc5e0888b0256 0x1a243a2829d01ee))) (q (q (w 0x4d410c87330822 0x4ae19a873b0d92 0x2efa09ac6390935 0x894109421986ba) (w 0x36437e4213832e 0xb040528254846f 0xce20f3c1e700d2 0xa7601880951276)) (q (w 0x1cec5b589610931 0xd4414e81d10652 0xc422a81ab08ba 0x254127429d812a) (w 0x1d241528aea8583 0x115436481010582 0xc420780bd169e 0x74439d8411012a))))))) (q (q (q (q (q (q (w 0xe2152c73f03ce 0x104424b86390fe2 0x40409181fb043a 0x117439f81e7053a) (w 0x2dac4b140398e76 0x7ec10e84110e76 0xa941a881230652 0x79c01c824b08aa)) (q (w 0xe604a80310e7e 0x92c01c835d0941 0x7ee10e873f0842 0x28c2078aaf063d) (w 0x115402e81fb0dd2 0x17604a80310496 0x294c19480f70679 0x269c047810113f2))) (q (q (w 0xe7422e80950062 0x104439f805d0e76 0x30da0fdc745084a 0x1b244ab87f10c72) (w 0x1ba45e181950e62 0x87402e845d0146 0xc40fd831f017a 0x164c20d424b812a)) (q (w 0x125c1c9807d00ee 0x186c31c8389071e 0x1e203bc5bf0fe2 0x1cc44ab86c908fa) (w 0x1dc3438715022a 0x117439a86e70e7a 0x74405e832900ba 0x354355809106a2)))) (q (q (q (w 0x6ac1b1803902f6 0x874018831f0496 0xe4250873b03f6 0x6c413282ce8073) (w 0x2074618814d03da 0x190c300839d1962 0x1761b0863d1182 0x2cc47a826d05e1)) (q (w 0x1c5402e8733005e 0x1d2423e8c190e8a 0x157400c8551007e 0x1b9c39e8411058e) (w 0x17639d812b0252 0xee3ee803b0d45 0x29c387899b0795 0x38421480e480ef))) (q (q (w 0x182203cc023000e 0x4bc2a64091917a 0x58c07f8079000e 0x1e4011800701c2) (w 0x45601f80448167 0xac1b182d91311 0x2140a88061022a 0xc1411c806303de)) (q (w 0x2434007402b82c6 0x58c07283050056 0x38405980b500f2 0x3e45e8023000e) (w 0xc0868b4510a9 0x24456082d505d6 0x52400380e102c6 0xb5401189d10166))))) (q (q (q (q (w 0x46c00b400f801e 0x108459d400f801e 0x22f4193402b917a 0x4645e801080c3) (w 0x1c9a005c8bd0015 0x22f42104063917a 0x21645e81d680f3 0x2382048c8bd1435)) (q (w 0x22f454e40b3917a 0x39645e8b00816b 0x2ea208ac8bd16a1 0x22f45e64129917a) (w 0x4be45e83448257 0x8f20a4c8bd1869 0x22f412a414d917a 0x58e45e825c82a3))) (q (q (w 0x21c20d8c8bd1269 0x22f40e641d7917a 0x22e45e808a839b 0x2bd20f6c8bd1469) (w 0x22f413a41ef917a 0x4f645e813c83f7 0x8320f3c8bd03cd 0x1adc3b48af10526)) (q (w 0x4ac1f542398e76 0x289a125c18b047b 0x235a12ac77901a2 0x309212ec315061e) (w 0x1dfa13ac311061e 0x9d430c890104ba 0x1f9c3be425d8e36 0xfc2848a2884eb)))) (q (q (q (w 0x2d8412e429d8032 0x88c0878786854b 0x1e0425081110aa6 0x97402c829d054a) (w 0x1174302877c8447 0xbca14ec311061e 0x1e1c14e810d0002 0x1e042af85530ef6)) (q (w 0x187413a429d8f06 0x9d63c18311061e 0xe3c30c862904a9 0x974188881500da) (w 0x12ec0c98223002e 0xc3c18a82750ca2 0x154c3c082238efe 0x5c111829c84ab))) (q (q (w 0x13c4033868e8447 0x88c0d9801906e2 0x9543c380710ec6 0x1e0c00b82750cd2) (w 0x2f4142406784ba 0x1f9c30c8629144e 0x19c39a8311061e 0x1df4033873502ae)) (q (w 0x1b3a038c783002e 0xc740ca874d12ae 0xc455885f7017a 0x19c39a8299012a) (w 0x8742088322832b 0x1c43be8311061e 0x93c3c342238f06 0x6543c084a10aa6)))))) (q (q (q (q (q (w 0x187c4078071012a 0x1e0c188877d0fce 0x6a038c223061e 0x1c6c00186b1018a) (w 0x1cd20cac311061e 0x760388067003a 0xa0c05e81931879 0x1c6c1158157050a)) (q (w 0x8c3b1801d0a12 0x763c180670e6a 0x88e00e80310b0d 0x123a00ec01d0b0d) (w 0x7600e80710446 0x1d3403885630ef5 0x164513401d803a 0x1e0c3f386190c52))) (q (q (w 0x1c63be8311061e 0x643a682af0115 0x7403387350aba 0x740d98071017a) (w 0x1640ca877880e3 0xc942fb407180e2 0x6c38d81e9004a 0x157400c803f0e9a)) (q (w 0x1cd4188830f017a 0x1c400e81b300ce 0x745b080188037 0xf3c1158782803b) (w 0x1c6c0408c250c3e 0x1d8c188830f003a 0x1c403387350046 0x4840ba401b8036)))) (q (q (q (w 0x760d081e916c6 0x19e01f81b3002e 0x1b410f804d0d31 0x205410b84f106a2) (w 0x5c0ea83710212 0x19e0d9850900ce 0x1c63db802f0ed1 0x123a045c48b1211)) (q (w 0xa9c3b2419580b2 0xcbc3578769091a 0x155442c41a1832a 0x46c08b829f10a6) (w 0x46e018848e822f 0x45e0c48227022d 0x2c9410b80530485 0x64284816b03aa))) (q (q (w 0x9404140538366 0x5c00e881500a6 0x6401f81b303d2 0x1c5c15f401d8046) (w 0x70c01d40538f6e 0xafc430877703ea 0x1d24138885901b2 0xee05e8a510aa2)) (q (w 0xec13680d500a5 0xcbc0cb8a51007e 0x9c400c81b302d6 0xee2a887490fa6) (w 0x1044029c0590811 0x11745fc820a8107 0x2b3c22b81c30f6e 0x1034199806106ba))))) (q (q (q (q (w 0x294420880590102 0xcbc0cb8083077a 0x9c400c81b302d6 0xfc2a887490fa6) (w 0xec04183c510b2 0x1a8a01dc551007e 0x216c104408398a2 0x65c04185bf0bb2)) (q (w 0x20452885510fa6 0x640d9816b065e 0x1d2401d810104e2 0x48c17c403b8aa2) (w 0xec00681d90107 0xee1388019007e 0x2b3c15b8ad109d9 0x10320c4c1d906c6))) (q (q (w 0x7a642c80df005a 0x154402c80190312 0xec12482710366 0x7a20fac03f0822) (w 0xec12481f50246 0x9c402c803f0822 0x99c54f403b8aa2 0x5742df85d90046)) (q (w 0x37c00e832f0102 0x404090812310b2 0x762a88271007e 0x37c42c81d90195) (w 0x2b0c00e85510032 0x4ac0bb40cb84e2 0x22620f4c1d9039e 0x8c3bb80c904ce)))) (q (q (q (w 0x32c14481e90326 0x7400c85511586 0x6cc0c440c984e2 0x3240f7819f10b2) (w 0x2b0c065828903d2 0x154402c8019007e 0x7ea064c01d04e2 0x20406440cb86ba)) (q (w 0x115c4618abe8193 0x62654085091126 0x6241b1814f10b1 0x74064832f167e) (w 0x9c402c8019007e 0x1fcc619401d8aa2 0x4bc13640c981f2 0x29e417c80a5048e))) (q (q (w 0x7413880590576 0x4be00c803f06ba 0x1edc0408a8d14a1 0x240c5b98815065e) (w 0xd4401d827100b2 0x114442c85510032 0xd8c138812f0242 0x4be2a88019007e)) (q (w 0x4bc471801d0105 0x20e01f805904e2 0x204064890502b1 0x62c169826a8193) (w 0xcbc06487770a0e 0x4fc20682bf004a 0x26541de80610666 0x743a4808310b2)))))))) (q (q (q (q (q (q (q (w 0x238c00c82570aa2 0xfc02c8271025e 0x14245f4402580f2 0x204289832f043e) (w 0xe7431e89531182 0x115c08087b706c2 0x154401d837d14a2 0x4bc00c825709e2)) (q (w 0x9401f805904e2 0x65c040820a804b 0x176c42283608107 0x1edc52887d30106) (w 0x70c00e87490076 0x9c42a881d5065e 0x143200ec0250032 0x9600c805916c2))) (q (q (w 0x1b40ba88150a19 0x20e54281068077 0xfc27e835d04ad 0x15e415b412f8032) (w 0x29e40f6413f84ae 0x14240ea87c3164e 0x52606f8148829f 0x1920c4ca29007d)) (q (w 0xadc53c82df024a 0x2f9c165418b8576 0x2b0c0c581d903d2 0x2d2c09281d68317) (w 0x67e49281cf09ae 0x29412380091561 0x67c15d8a7905f2 0x7449281890316)))) (q (q (q (w 0x62600c8059007e 0x20543788231065d 0x60c0ba8bff05f6 0x6040bb817902fe) (w 0x60e09e810682ff 0x8c40c5c125161d 0x67c028800a833f 0x5240c182b305b6)) (q (w 0x624090812302fe 0x4bc00c8025007e 0x2b2412b4051803a 0xc3427f80dd005a) (w 0x48c00e80590032 0x224083402d807e 0xb40a4805117fe 0xfc090812302fe))) (q (q (w 0x6240128019003a 0x1ccc0cb876e80a3 0x804105821f1692 0xac419781490462) (w 0x1440e181d5039e 0x4040ae85bf0bb2 0x624090812302fe 0x6400e8025007e)) (q (w 0x4f4092800a80a3 0x73c01640dd825e 0x37400e402d8032 0x312c10540dd805a) (w 0x3740e181d5065e 0x1440ae85bf0bb2 0x5fc01681490202 0x940c481210246))))) (q (q (q (q (w 0xb601f8019003a 0x13f426d81cb00c1 0x13c270858680a3 0x4ea06ec059007e) (w 0x37c625813b8386 0x5dc0ea832f017a 0x10320a4c1d901ba 0xccc0a4840f022a)) (q (w 0x37402c81d902ee 0x14405c40dd8636 0x14606e803f15ca 0x301a05cc18503e5) (w 0x153206ec0bd0512 0x16140ea819b183e 0x68c4c44115830a 0x113c54080168293))) (q (q (w 0x161405c863103ee 0x2e6001811b0002 0x4540ea8ba71729 0x5c0bfc25b0b0a) (w 0xc0ee80b90002 0x3b43c840b98822 0x60e20b849a81db 0xfaa0c4cc4f01d9)) (q (w 0x5120cfc54d0372 0x16420483c5007e 0x53a0e5c0d50852 0x251c0a7c06d0202) (w 0x112c12b41ed92fa 0x2c51181cf09fe 0x2aa2005c3550496 0xfc54c812303b2)))) (q (q (q (w 0xc741518ae483df 0x7be34881ef002e 0x4fa0f9c229002d 0x48c1b189e503b2) (w 0x4fe01f8a511532 0x16409f81ef03e5 0x55c42f41ef8d22 0xaa20fac019021a)) (q (w 0x7de00b81f503de 0xca408083510de5 0x24ac20780b50166 0x2924065803e816b) (w 0x2a6402c81f5027e 0x2c22b40cb83ee 0xef409f8a490196 0x294454c8025016a))) (q (q (w 0xfc02c81f503de 0x109450940b583ee 0x294401f80b5026e 0x1640fa813f1492) (w 0x7bc14281f71532 0x2d840d340b583ea 0x49a065c0b500b2 0xaec09fc2b305c2)) (q (w 0x1c04a8ae500a2 0x16406589030012 0x9e0658027005a 0x1ecc016c3310d3d) (w 0x238c136835108ba 0xfc02c8bc30c8e 0xae42bc82568197 0x76409189e506c6)))))) (q (q (q (q (q (w 0x294406583c50c8e 0x1a7a065c059007e 0xaf41708cd706d2 0x1dcc53782b9065e) (w 0x5cc13941a797fe 0x71c2e986030c0e 0x82410582250442 0x16f42df89010bb2)) (q (w 0x312c04081c7952e 0x1b7440a832f0f9e 0x1dcc0d383db00aa 0x1e94028803d17fe) (w 0x51404a864715ca 0x15614f84c9016a 0x1645e1808d15c9 0x329c15d405580aa))) (q (q (w 0x29bc1978c4b0102 0x191c04c80bd0146 0x9c05a80cb00aa 0x1a427281aa80ab) (w 0x4fa065c2bb00a2 0x2b9402a8009000e 0x13f40dd413f8196 0x12ec4088652834f)) (q (w 0x1b1a0f7c7cf0652 0xa3c14a827303c6 0x83461e88211202 0x3645c486bf0b7a) (w 0x2040f7840f017a 0x127440a832f1896 0x1c2404a80690226 0x2d43a280590f82)))) (q (q (q (w 0x40401380550f9e 0x14409f40278196 0x1642c34027804e 0xb840e386dc80ab) (w 0xa7c4f782b70ee6 0x55455840cb8abe 0xab40b0857f017a 0x16404080cb0202)) (q (w 0x5e401e82450e8a 0x2d462587cf02e2 0x1e9402a8509065e 0x9c022805115ca) (w 0x63201ec03f0522 0x142459980fd16e6 0x9645724055800e 0x103207ec03f008a))) (q (q (w 0x1afc05e83290852 0xd640ac81610de6 0xb84065877319ae 0x20407e82ad05ae) (w 0x2b943d287cf1896 0xcbc12280b50e8a 0x144013803d00aa 0x9e02c8291007e)) (q (w 0xf609081230c8d 0xaea028c121002d 0x24078805b09ca 0x14408e845b002e) (w 0x1440068b31001a 0x841f34055823a 0xcbc00180810d7e 0x2340a48a6f0e26))))) (q (q (q (q (w 0x3c4028848d0f2a 0x47402a8009001a 0x1f8c34f4055802e 0x34449885eb0b36) (w 0x2942065c48d0f2a 0x4ba07eca99005e 0xc0d18a5103aa 0x3f43b982930d7e)) (q (w 0x9140658055091a 0xa4c35f80911532 0x32c2a480fd0ee6 0x3f6246824500aa) (w 0x3f43a28a491531 0x3f6004800d00aa 0x1a7a09fca9900a9 0x2d8419781499382))) (q (q (w 0x11741a88b310f66 0x3f409f88e908b6 0x3f6028800d015a 0x23a422e81490f65) (w 0x1dca0a4c32f015a 0x2c140ac821f060e 0xc0408c070d7e 0x240068afd0e8a)) (q (w 0xcbc15b81c3048a 0xd440a4415980a2 0x144056815908b6 0x2aac2468ab08293) (w 0x5660568009001a 0x5640a48a810031 0x14415a805100aa 0x20435c8ade8293)))) (q (q (q (w 0x29bc16b832f0ee6 0x52402a81a314a2 0x24435f415980a2 0x1dcc26282930a9a) (w 0xb5c1da857500c6 0x11540658a51025e 0x292415581fd0e8a 0x56412280ad01fa)) (q (w 0x14400680090292 0x161a02ac13f00aa 0x63c41140638616 0x29c1518286815b) (w 0x18e445587dd011a 0x1e54010893d0fe2 0x63c05686bf016a 0x29e3d980550f4a))) (q (q (w 0x1f7408789c516ad 0x1e9422e881f08c6 0x104412d8ae4815b 0x1fc431c80ad092e) (w 0x1543ca87b3128e 0x2d5a053c0a70e8a 0x3542044027804e 0x15401380a6815b)) (q (w 0x1600d8004814f 0x1622065c01b0b21 0x6c04b40fd8036 0x4be00d81ae812f) (w 0x1cda09fc01b0835 0x6c12641498036 0xce00d803282b3 0x84a00dc01b0271))))))) (q (q (q (q (q (q (w 0x12745b0832f0442 0x10a421582ef0942 0x1d14149828d0d7e 0x151c0dc82290f9e) (w 0x18e430087ef05fa 0x1dcc44584970c86 0xb5c40f85490236 0x1f0415e82e1076a)) (q (w 0x7c209cc10f0e12 0x58c09c8259021e 0x155421887dd0272 0x96c2aa87dc8273) (w 0x58c208813882c7 0xba209cc7a50f66 0x209c66b4117822e 0x3c40518055014e))) (q (q (w 0x8ec15d40a38c8e 0x29e0518027007a 0x24ec4f783210915 0x25401e823b08aa) (w 0x28c0138171001e 0x542007c031014e 0x3e0078027007a 0x10443d989550d3d)) (q (w 0x1c093800f043a 0x28e080800f0012 0x28e051811f0271 0x24ec015c0d90055) (w 0x28c09c809502a2 0xc4011800f0012 0x24ec06f802a801f 0x15404a803102a2)))) (q (q (q (w 0x3ac09884968057 0x16f43f885af0c72 0xa4c06181a5149a 0x55c06f828a8147) (w 0x28c18486be814f 0xac080811f0dba 0x10443d9800f0ee6 0x240c0538745043a)) (q (w 0xb2007c031012a 0x116c22a835108ba 0xc43d9800f007a 0xc7a007c027012a) (w 0x105c4464027891a 0xa624680288057 0x251a016c0c5006d 0xeca018c0d10e32))) (q (q (w 0xfac45f81750502 0x1d8201bc0030baa 0x1a8a01bc037025a 0x3443db87d301ce) (w 0xf624687990e92 0x7b4051c0190001 0x3441fb862f101e 0xf9c0a780a2814f)) (q (w 0x3663cc8b8512b2 0x36419786550fb9 0x17cc09680c50ec2 0x1e6401e80370d86) (w 0x115201bc7b7091a 0x13c0f3403d812a 0x89c057828481b3 0x34407340df82ae))))) (q (q (q (q (w 0x5ac19740eb8f32 0xaa400d81b30032 0x313c05e861f002e 0x1c443e48bb301ce) (w 0x8c3bb8799073e 0x163200dc0eb0e92 0x24407f40eb81fa 0x3fe1ce819881fb)) (q (w 0x49e196841707cd 0xd84132833f03d5 0x17e431c82ff0602 0x4e60cf859e8263) (w 0x1820b1c0d5046d 0x2620b8c0591256 0x41c15c409981aa 0x5d6017829a81ab))) (q (q (w 0x79c06c81230cc1 0x1284088830904a2 0x64214854d0046 0x14309835a831b) (w 0x5d60ba87f4800b 0x34434e80e70f99 0x8c3a1818d0f26 0x38400c8026831b)) (q (w 0x6340068023000e 0x2741ce8998801b 0x1af400b802f0faa 0x340c7c793031a) (w 0x6ac5ce8b70801b 0x6400380951452 0x634011807906be 0x852006c18f001a)))) (q (q (q (w 0x44c48180e50562 0x3c405580950052 0x63c0868019002e 0x5d2006c0a3001a) (w 0x3600680ab8222 0x104409982791675 0x26c000810d0046 0x39600b80190346)) (q (w 0x24ec12880790a99 0x9e400c80010246 0x5c04d8023021a 0x1fc431c8aea8137) (w 0x21407c87d90227 0x3c408f821d0db6 0x8c3a1809b0052 0x434006832f0d7a))) (q (q (w 0x63407280170032 0x1b6c08988628137 0x63435e811f0227 0x1522099c00d065e) (w 0x2cc41b3815516de 0x17c16c811282eb 0x1f6409989a902ea 0x26c3c9802f018e)) (q (w 0x64000801701ca 0x1af40118743021a 0x2ac006832f031a 0x5c0e78256801b) (w 0x15cc01f84430146 0x288c00b405f821e 0x17c055c0a30137 0x17e02c86b70be6)))))) (q (q (q (q (q (w 0x65409b84c51341 0x1adc02b867e818f 0x1774519806080af 0x41c05488c481cb) (w 0x2040e083b9048e 0x28c01080e5065e 0x301c00b802f0d5e 0x2fbc09c80c7032a)) (q (w 0x43c29e853f00be 0x1adc02c85f30822 0x2922010c4110a92 0x30ec2a4405f8502) (w 0x31e0e4832e8153 0x44e0108567057d 0x113c00088c30481 0x55c2c281339626))) (q (q (w 0x4e40cf8bee8273 0x44c0ca841103ba 0x301c02b4175802e 0x28a02bc05902ea) (w 0x47c16e82b7039e 0x97c2388056831b 0x10440ee8bef031a 0x1640ca8113002e)) (q (w 0x622010c6b70042 0x16fc30d80570922 0x5fc19786870102 0x77401081850002) (w 0x104400b8175180e 0x44c02c86b70d66 0x3cc05480148043 0x48c0e6405780b2)))) (q (q (q (w 0x28c00589fe8227 0x94c08988430017 0x17842f982df0b8e 0x3cc0cf819500ae) (w 0x1640108417002a 0x48c0c040578822 0x17e02f8b130242 0x5e202bc55100ad)) (q (w 0x44c2e382530016 0x5c0548c0916ea 0x2e02b8411032a 0x2c054c551006d) (w 0x73c135400b832a 0x2dd40518a3b1812 0x5c2a884110f6e 0xcba005c0570016))) (q (q (w 0x17e407287b31376 0x1c439d87f10a7a 0x15440cf802d0f6e 0x15240ca80a3002e) (w 0x104402b878b0016 0x652005c02100b2 0x7740cf85e10272 0x104420b801501e6)) (q (w 0x15e005802100b2 0x17a089c00b0235 0x1fc40f6405f844e 0x251406485f9065e) (w 0x27c07640c98526 0x2c2c169832f0102 0x40e780c90ed2 0x17c39d818d0daa))))) (q (q (q (q (w 0x161412d8c09006e 0x15c3c58021018a 0x44c005801703ba 0x71201bc41100b2) (w 0x16f448080ed11b2 0x408a802d065e 0x5c01b819f0e76 0x1e2c00580210822)) (q (w 0x1aa005c05900ae 0x65c2b8827f048a 0xde343832e8043 0x213c31482ed04f5) (w 0x1ae1b0871280af 0x237a01bc1ed006d 0x94c0d98a4903be 0x374142812b0252))) (q (q (w 0x16460380bd0b0a 0x28c033832e8193 0x5400587950caa 0x322033c0590f16) (w 0x6540d980a31642 0x164079858500ce 0x27fa033c05907d2 0x2ae05180ab088a)) (q (w 0xfda064ca2107c9 0x18a431c806b80d6 0x32401685bd0fe2 0x28c05580c50016) (w 0x32600b8067007e 0x21b406ec14f065d 0x1ebc196888d07ce 0x2c00b80c90146)))) (q (q (q (w 0xfa064c067018a 0x372064c0c90152 0x31449e815f10c6 0xe1c1c28af881bb) (w 0x18e41fb818306c2 0x16fc3f886290c36 0x31400580dd0b7a 0x14fc27c40dd8146)) (q (w 0x16f2076c059144a 0x1cec016829300ae 0x3b406e8c0900e2 0x1642b380a30156) (w 0x314064803f002e 0xfc054800b00ce 0xaa411e80e2805b 0x234134811d1282))) (q (q (w 0x540798157021e 0xbd40a0405780b2 0x64c071856f0386 0x55c11e83eb050a) (w 0x17c02c801501e6 0x54079819500ae 0x2f4154405780b2 0x16400a80f300ae)) (q (w 0xd2c0304057805a 0x6f45b785470232 0x1643dd81dd01b6 0x19e08c831280bf) (w 0x36c13080ef02f5 0x49c6044071863a 0x8f403880110076 0x17c0008017063a))))))))) (q (q (q (q (q (q (q (q (w 0x15411587f88023 0x684071856f0386 0xcbc15482bd0326 0xc6411e80df07d6) (w 0x65402c8011002e 0x4ca008c02d00ae 0x654008801702ae 0x10ba008c02d0b0a)) (q (w 0x77411983d9086a 0x5a016c05901b6 0x29a01dc05701ba 0x8e43d7832f065a) (w 0x4400b803b0e76 0xf92008c00b00ae 0x230a02bc3eb033a 0x29c197405f889e))) (q (q (w 0x1ebc446832d002e 0x54005803b0e76 0x4602c80110046 0xcba006c00d0f61) (w 0xcf41a880810212 0x28c00b86bf0646 0x2c35d81b3065a 0x4435b80590d66)) (q (w 0x5a038c11b0077 0x2f409d402d805a 0xa1419781930ade 0x15c11e82290d4e) (w 0xb400b831d02ae 0x17c589402d8022 0xb400b81570482 0xb6038803b0b0a)))) (q (q (q (w 0x5c317880f006d 0xb43558c0707ee 0x2c35d832d0146 0x2e00880590d66) (w 0x243a008c0550c8d 0x192016c68901ee 0x24453789cf01ca 0x2b642278443144a)) (q (w 0x754157810902d6 0x1642c2848f002e 0x640d9800b0006 0x5bc0b6820a8077) (w 0x24427e814c80af 0x1134174405f885a 0xec0bd8177036e 0x1c406982a880e3))) (q (q (w 0xec0ab83b31622 0x1c60ca800b0006 0x1a2444d839f0269 0x2c3a080b9005a) (w 0x1c402c80150076 0x2e4035402d802e 0x16f43f886290c72 0x2c001803b03da)) (q (w 0x1c400a802d01a2 0xec0008059002e 0x186c0b286948003 0x28c0f685bf0f66) (w 0xc00087af0e76 0x5c03880150016 0x15944be400180b2 0xe7409885148007))))) (q (q (q (q (w 0xe4c23684988017 0xce09f8032805b 0xee01682970b2a 0x1a8a02ccc6f065d) (w 0xde437f401b8036 0x16c5c3817880d7 0x407f405b8002 0x104422e814280e3)) (q (w 0x12051c3611472 0x313c1c7836b0096 0x42c34005819e 0x167402b812e8097) (w 0x1f603e8190814f 0x2a6197800116c1 0x190c407880702bd 0x2ae00086391136))) (q (q (w 0x2e60d3807904b5 0x1174208821d00b5 0x16e04a89f912ce 0x43c0428a550a89) (w 0x382042c001012a 0x42068405028a 0x326000863e818b 0x1a2206dc1690c2d)) (q (w 0x91410d40dd8b06 0x9f4131809681cb 0x10c0cb807b04fe 0x203c2f6815b02be) (w 0x41e280ac8087 0x8b40cb820880f7 0x1b7434086d900ea 0x25e000840c80eb)))) (q (q (q (w 0x116a056c00108ad 0x422940ed8002 0x3ce000893a81df 0x265207fc0011249) (w 0x44f241098002 0x2ce00080b28227 0x2cea08ac00108e9 0x455841198002)) (q (w 0x4760008b308237 0x26a2090c0011785 0x430841278002 0x4ae0008bbe8253) (w 0xb12024c0010091 0x40fd412f8002 0x4ce00081988263 0x22a09ac0010431))) (q (q (w 0x420c408b8002 0x4fe000892a8273 0xf2031c00100c5 0x74c19740018002) (w 0x5060ff87e0807b 0xc0a0a2c1ff03c1 0x7fc0a5414d83fe 0x2e404280448297)) (q (w 0x2e61d780ec808b 0x6ea03dc42900f5 0x17fc278884518e6 0x2482076cc31184e) (w 0x964117845d09e2 0x96a076c0ed057a 0xb4019414f9506 0x6e00d87d2805b)))))) (q (q (q (q (q (w 0x62019c14f049d 0x73c00b414f8152 0x5960ec801682b7 0x5a078c0f1002d) (w 0x47c00b41238246 0x5a61588016823f 0x5a0b5c2ad002d 0xadc00b416f85aa)) (q (w 0x5de15c801682eb 0x5a0bcc2e1002d 0x55c00b417b8576 0x31e063801682af) (w 0x5a01ec03d002d 0xb4c00b417f85ae 0x60e15580168303 0x21020c4c2df002d))) (q (q (w 0x44c00b418d825a 0x5160a280168227 0x5a043c087002d 0x2d2c00b418f9692) (w 0x65653e80168323 0x5a090c121002d 0x2ffc00b41999302 0x67e5ba8016833b)) (q (w 0x5a0d0c833002d 0x4ac00b41a58552 0x6ae13580168257 0x5a0d7c3eb002d) (w 0x2bc00b40138026 0x6de17c8016815f 0x5a066c0cd002d 0x70400b41b98462)))) (q (q (q (w 0x7061868016837b 0x5a027c04f002d 0xc7400b41c59102 0xbe0178016838f) (w 0x5a0d1c1a3002d 0x22400b41c994f2 0x73616180168113 0x5a04fc09f002d)) (q (w 0x4d400b41cf83b6 0x74e5248016826b 0x5a0eac23d002d 0x7a400b4117822e) (w 0x4e609c801683b3 0x5a031c063002d 0x37c00b400f801e 0xde01b801681bf))) (q (q (w 0x10a00bc0d5002d 0x11f40604043825a 0xa2060c1790272 0x2c7a06ac06902d2) (w 0x4b6087821b0306 0x47420881550a91 0xe7406881691292 0x80c1d1810d013a)) (q (w 0x35400a812d0b62 0x2a425080c7007a 0x1104059403d829e 0x2ce09f8171026e) (w 0x2b2042c14f0109 0x125c22e81bb00d6 0x104400f886f0c72 0x93c1d7810f04b6))))) (q (q (q (q (w 0x112412c401f8942 0x1b402c406b82d6 0x10444b2815300b3 0x96c17280d1065a) (w 0x7c0cf873b0f5e 0x93c1d7806b02ea 0x4341228085002a 0xf40a780a90942)) (q (w 0x7441a480fc803f 0x22c03c8061028e 0x3cc00380e104de 0x5d401481510002) (w 0xe7402d4007812a 0xc2403983a30186 0x1c080812301e2 0xe406c806900ce))) (q (q (w 0x53c05484a1001e 0x9fa003c01f007a 0x203c068897d00b2 0x154c3b840298bda) (w 0x87c55382ff031a 0x154c00d4059857a 0xa2006c3a3001a 0xa6122860100b2)) (q (w 0x1f9c1fc83510171 0x5d4014861f0c5e 0xeb4077402981a2 0x16fc1d7845d0c36) (w 0x4044a3803113f2 0xe74068800d0052 0x80c1d1810d013a 0x7c00380150b62)))) (q (q (q (w 0x432003c0a9007a 0x2a4006c01902ae 0x6c3db4007800e 0x4440d180328037) (w 0x1c05484a1007e 0x7c054829a803f 0x3040ca4007800e 0xa61668306803f)) (q (w 0x18da018c1bf098d 0x3aa019c0510246 0x724032403d80fa 0x3a202cc17b0382) (w 0x1fc446085f90a2a 0x2408d405b8b7e 0xbc0838247014a 0xd43514009838a))) (q (q (w 0x154452887490fa6 0xd6003801d07d2 0x1bc39940098012 0x19600a8081162e) (w 0x8ac102807f040d 0x1a6092801480cf 0x1ae040882101a2 0x3fc0e1815b161e)) (q (w 0x1dbc0cb8019007e 0x1b600380090e66 0x1840c480a1161d 0x1ec1078053002e) (w 0x34435780150122 0xfc07f80bd0186 0x62a029c7330032 0x14740bb80650312))))))) (q (q (q (q (q (q (w 0x16f4427827f048a 0x65c03680530d0e 0x24003876f0e66 0x14e00c803f01fe) (w 0x166c09286230029 0x8ac07f88170bb6 0x41401e4061800e 0x80414682c90206)) (q (w 0x29cc36c859b11aa 0x19c06085db0102 0x6a403087010f72 0xfc0e1815b03ae) (w 0x1c029822b0032 0x5c1e280b2807b 0x34415e8015022a 0x1c45b8899017a))) (q (q (w 0x1c115803f0102 0x29cc13b8b04802f 0x6da030c0810456 0x2bc2033c0150396) (w 0x1fc441f81e50016 0x184033897d01a2 0x1e3405386bb0cd6 0x5b40cb80810f72)) (q (w 0x14c115803d002e 0x33c065400b800e 0xb24092817d002a 0x1b2413281050126) (w 0x29cc46a8201160a 0x29ec0d4892d0182 0xfc07f81c302b6 0x1c029822b0032)))) (q (q (q (w 0x5e005873d0dce 0x16403482350e75 0x5c49681590c3e 0x2c373873d0e82) (w 0x8ac00c803f01fe 0xbea005c00700a6 0x1d140e1815b00d6 0x1c01f80ff1896)) (q (w 0xfc02a81b70016 0x1eb2005c0190016 0x1d2413387d301a2 0x2c00e83e90aa2) (w 0x332004c009000e 0x2e5cf86bb097a 0x2a00bc1c301b9 0x13c4053878d0cd6))) (q (q (w 0x1c04481910ede 0x1a005c7cf0f72 0x1dba01ec00b05ce 0x87c3e7822b031e) (w 0xf600387d3007a 0x741f480d11879 0x4f400a4053800e 0x14c07f88b701a2)) (q (w 0x6401f8007032e 0x154401e80070102 0x4ea029c0090032 0x741f481c901a2) (w 0x87c0c786b880ab 0xf40cb8055000e 0x1c00480190aa2 0x32c439d403d80a6))))) (q (q (q (q (w 0x19ac3a2819109e2 0x1ccc029c73d014e 0x15443a480070112 0x8ac0c7873280ab) (w 0x1d1407b8055043e 0x242a8803d0e92 0x841fc4009800e 0x70c014819c8043)) (q (w 0xa6104820b043e 0x42426b82110b01 0xbc04480790356 0x65c019804b02fe) (w 0x5742df85d90052 0x1c0178025010e 0xfc02881010366 0x65c35c82088053))) (q (q (w 0x8ac00581068067 0x1c3e7876f037a 0xd401f802900a2 0x146c2b8400b8012) (w 0x1c005819702c2 0x251c2de890101a2 0x1c04080090202 0x1764019800a807b)) (q (w 0x54012815d0b7e 0x4040038029007a 0x422005c0350012 0x1440ce80830422) (w 0x16fc2ec8017005e 0x404017802502ba 0x144374800700ba 0x6e200bc03f0246)))) (q (q (q (w 0x1d141158053020e 0x5c399892d000e 0x2c3a2803f00a2 0x640048007006a) (w 0xd8c0b282568013 0x117409586c88017 0x2bdc51c847106a2 0x44a00bc6430c3e)) (q (w 0x4c451c86f108ba 0x4cc03c83bd0156 0x1da41dd803f039e 0x12401187730102) (w 0x153200cc009000e 0x273c04b8131068e 0x73c0dc80790026 0x640038025016a))) (q (q (w 0x5d2009c01d0012 0x44c091800b0af2 0x6b44c5400b82ca 0x2c5c038833d1356) (w 0x8c3b980810ed2 0x26c0d082568033 0x760ad818909fe 0x7540e981bd000d)) (q (w 0x740ea80110012 0xfc00f800b0032 0x2e0048013000e 0x2040ac861f0469) (w 0x1ddc13387b70f32 0x1f4c38887c90fba 0x8c00385510016 0x12a004c0130012)))))) (q (q (q (q (q (w 0x1c004800b8216 0xec38382fc8013 0x460168221044a 0x16049832d0009) (w 0x28f41dd84171291 0xfb43b48b170d5e 0x6619680208027 0x1ae441f82bd01e9)) (q (w 0x24003810f0102 0x1cec01586aa803b 0x4a00fc9430e3e 0x11400a8c07003a) (w 0x38c0d240138012 0x734031804503aa 0x2c2009c0130012 0x1ccc3b780c3032e))) (q (q (w 0x2043fe401d8d5e 0x2f40d240258456 0xa600480070d0e 0x2fc57880170e91) (w 0x1804040885d1816 0x4c00e8025103a 0x96004800f000e 0x2de4577811f0001)) (q (w 0x1ccc3578bcf08ba 0x2400780070ed2 0x2bc431c80a28003 0x1a1c61e87f1017e) (w 0x2a6a019c009000e 0xd604a802700e2 0x59c11f829307f9 0x2401980bd006a)))) (q (q (q (w 0x3c00380810456 0x4c01280010012 0x78c2ca802c8003 0x1fc45d188210c72) (w 0xa5414780c3032e 0x2043b7801d106a 0x1da439986af0eee 0x1f4a00ec6ef0ed6)) (q (w 0x65c35d87b90022 0x2043fe80b115e2 0x1a1c3f886390bf2 0x1aac0088748804b) (w 0x15c012873d0e76 0x1fc42ec85f90c72 0x2043fe86870b7e 0x1aea012c0070023))) (q (q (w 0x213c00382930032 0x1d02016c9010c52 0xae39d86ab0056 0x1c34385bd005a) (w 0x546038025005b 0x4c003801d0002 0x82c0e181168003 0x61c0c2819305ee)) (q (w 0x240a281f301be 0xa42df85d9000e 0x4c00080070102 0x65c072827e8003) (w 0x213c250876f003a 0x1abc07c80c30b7a 0x400480070e66 0x8ac07681b48027))))) (q (q (q (q (w 0x1c0408009001e 0xa4c039401d8026 0x30c03940118022 0x742d880070022) (w 0x7a008c0130002 0x204016810d048a 0x446038015000e 0x400680130002)) (q (w 0x3604080708003 0xba008c0070f5e 0x4009c009008a 0x12c0858006803b) (w 0x13a00ec01d003f 0x4645ce808f09be 0x8c013821d0286 0x9600480950002))) (q (q (w 0x10c32184970299 0x1c0cb80090186 0xa400686b68053 0x104403c80c908ba) (w 0x1c04a8011004a 0x36004804b001e 0x6c44c181f90189 0x5bc0c0819b02f6)) (q (w 0x208404f821f0386 0x175c05f80810066 0x3c003801d0046 0x2400081dd001a) (w 0xb4409440118186 0x2400080230022 0x104432a8ae88023 0x3c00380c30022)))) (q (q (q (w 0x59c00e8009001a 0x170a006c01d001a 0x74011800d0072 0xf42006c0090002) (w 0x16f43148417016e 0x643d7401190c6 0x213c31489010022 0x4600388630b7a)) (q (w 0x660008023002a 0x204610845d025d 0x6435f86bb0d6e 0x40118015000e) (w 0x6400881668033 0xac0008023002a 0x301c00a801d000e 0x2c0008023001a))) (q (q (w 0x2412d4001800e 0x4004805f0017 0x58c22e8c20801b 0x3c0a18121017a) (w 0x1c2148095004e 0x22da008c0090002 0x2bc447387b30456 0x2de461040198ed2)) (q (w 0xdfc03f87fc803b 0x25f43fd88d6804b 0x9e04087130f9e 0x16a014c34f0061) (w 0x12f4343822b073a 0xa8200ec01d0a9a 0xc45b8173051a 0x312c3e080270007)))))))) (q (q (q (q (q (w 0x743b980810e12 0x7600380090032 0x49c0808655008d 0x74208809106ba) (w 0x400380d10032 0x3400880150992 0x1d142388148803b 0x1ccc364873b0e92)) (q (w 0x1c00e86e70e7a 0xebc038401d801a 0xae003808100ca 0xe742df88c10a29) (w 0x153425e802d806e 0x54003802b0456 0x34400880070032 0xa015c011002a))) (q (q (w 0x312c3e0802701a2 0x243b980810e12 0x11ec09a4003800e 0x13240158002804f) (w 0x9c0488011002a 0x56200ec001003a 0x1d1449680170456 0x1cf4399873b0e92)) (q (w 0x34003801d0dce 0x18c06b82ca801b 0x40ab8285038e 0x213c01040178012) (w 0x10c2de862f0ca6 0x2043b78b1712fa 0x760688009000e 0x572006c0170019)))) (q (q (q (w 0x18e4407889b000a 0x7940f540058c86 0x10441f8b051946 0x2041ce832b005a) (w 0x94146822b01a2 0xc00e80190456 0x5400384c901a2 0x8ac4458018802f)) (q (w 0x1c001801d01a2 0x5243a24003802a 0x1b9c39e87330e76 0x117411782bd0006) (w 0x10a404881a709fa 0x24003800b0822 0x14c2001c4c90002 0xe740ac80ab0c3e))) (q (q (w 0x1f2438887a90102 0x15b444c400b8456 0xe7405580bf1472 0x1c005822b0102) (w 0x3c57780010852 0x170a005cae90012 0xc006800b002e 0x2e8403b808c8007)) (q (w 0x240ab8001050a 0xbda005c003001a 0x7640c38185022e 0x34c06b80af05c6) (w 0x40038285035e 0xc005800902ae 0x42c0098003803e 0x1262005c04b000e))))) (q (q (q (w 0x176431c807508e2 0x2044be85bf0fe2 0x11c40028c36801b 0x1a243a086c901ce) (w 0x540a5800d0dce 0x664008801b009a 0x2c00180230002 0x132400380810862)) (q (w 0x12640a04005803e 0x1fc446086390a2a 0x3ec05e815f0b7e 0x77405d84bd0052) (w 0x10a404c800f1076 0x36c0cc804d000e 0x2600480030002 0x6c0a5800d0b85))) (q (w 0x6642338009002a 0x2c00180230002 0x1340038081000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h72 h79 h92 h95 h97 h103 h112 h115 h120 h123 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570095 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1135,Z2201,Z3619⟩,⟨(R u39 (R u15 Z320 15) 39),Z1381,Z2375,(R Z3896 u72 72)⟩,⟨Z618,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2789,(R Z4005 u115 115)⟩,⟨(R u82 Z902 82),(R u98 Z1950 98),(R (R Z3227 u125 125) u128 128),Z4093⟩⟩,⟨⟨(R u65 Z116 65),Z1184,(R u124 Z2252 124),Z3697⟩,⟨(R u65 Z441 65),(R u61 Z1454 61),(R (R Z2537 u97 97) u115 115),(R Z3915 u72 72)⟩,⟨Z663,(R u98 Z1739 98),Z2946,(R Z4025 u112 112)⟩,⟨Z960,(R u39 Z2021 39),Z3351,(R Z4127 u115 115)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1233 u72 72) u120 120),Z2303,Z3763⟩,⟨(R u15 Z517 15),Z1503,(R Z2671 u60 60),Z3937⟩,⟨Z707,(R u34 Z1814 34),Z3016,(R Z4044 u115 115)⟩,⟨(R Z1021 u92 92),Z2096,Z3465,(R Z4145 u120 120)⟩⟩,⟨⟨Z244,Z1288,Z2331,Z3823⟩,⟨(R Z559 u79 79),Z1536,Z2739,Z3960⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1888,(R u63 (R u61 Z3139 61) 63),Z4064⟩,⟨Z1076,(R u98 Z2157 98),Z3559,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1154 u31 31) u55 55),(R Z2219 u123 123),Z3635⟩,⟨(R (R Z352 u79 79) u103 103),(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2379 u112 112),(R Z3901 u72 72)⟩,⟨(R u15 Z622 15),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u127 Z2847 127),(R Z4009 u120 120)⟩,⟨(R u82 Z909 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3317,Z4114⟩⟩,⟨⟨(R u65 Z127 65),Z1190,(R u124 Z2259 124),Z3719⟩,⟨(R u65 Z449 65),(R u61 Z1467 61),(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨Z671,Z1746,(R (R Z2959 u123 123) u125 125),Z4029⟩,⟨Z970,Z2031,Z3395,Z4132⟩⟩,⟨⟨(R u1 Z211 1),Z1260,Z2309,Z3773⟩,⟨(R u15 Z524 15),Z1514,Z2700,Z3944⟩,⟨Z716,(R u98 Z1829 98),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z4049⟩,⟨Z1051,Z2109,Z3491,Z4151⟩⟩,⟨⟨Z293,(R u82 Z1319 82),Z2341,Z3831⟩,⟨Z574,Z1541,(R Z2748 u125 125),Z3984⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),Z1905,(R u61 Z3185 61),(R Z4070 u112 112)⟩,⟨(R u18 Z1089 18),(R u98 Z2163 98),Z3577,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1162,Z2223,Z3661⟩,⟨Z406,Z1399,Z2446,(R Z3907 u72 72)⟩,⟨Z627,(R u34 (R u1 Z1666 1) 34),(R (R Z2881 u55 55) u64 64),Z4015⟩,⟨(R u82 (R Z916 u66 66) 82),Z2011,Z3325,(R Z4118 u115 115)⟩⟩,⟨⟨Z139,Z1197,Z2276,Z3726⟩,⟨Z471,Z1490,(R u98 (R u82 Z2586 82) 98),Z3926⟩,⟨Z690,(R u39 Z1765 39),Z2965,Z4034⟩,⟨(R u18 Z985 18),Z2065,Z3445,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1268,Z2320,Z3791⟩,⟨(R u15 Z531 15),Z1527,(R u61 Z2720 61),Z3950⟩,⟨Z721,Z1852,(R u63 (R u61 Z3125 61) 63),Z4055⟩,⟨Z1059,Z2117,Z3517,(R Z4155 u115 115)⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1332 82),Z2345,Z3865⟩,⟨Z598,Z1547,Z2753,Z3988⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R Z3203 u64 64),Z4074⟩,⟨(R u82 Z1107 82),Z2179,Z3582,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1179 u95 95),Z2236,Z3683⟩,⟨(R u1 Z424 1),Z1411,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3911 u72 72)⟩,⟨Z651,(R u34 (R Z1729 u2 2) 34),(R u61 Z2929 61),Z4019⟩,⟨Z936,(R u39 Z2016 39),Z3335,Z4123⟩⟩,⟨⟨Z187,Z1210,(R u61 Z2286 61),Z3758⟩,⟨(R Z509 u66 66),(R Z1498 u125 125),(R (R Z2619 u55 55) u59 59),Z3933⟩,⟨Z698,(R u34 Z1800 34),Z2997,Z4040⟩,⟨(R u82 Z1000 82),Z2080,Z3460,(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z233 65),Z1280,(R Z2327 u125 125),Z3800⟩,⟨Z547,Z1532,Z2732,(R Z3955 u115 115)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u39 Z1867 39),(R u63 (R u61 Z3135 61) 63),(R Z4059 u115 115)⟩,⟨Z1069,(R u98 Z2145 98),Z3540,Z4161⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1363 u31 31) u59 59),Z2363,Z3874⟩,⟨(R Z614 u92 92),Z1606,Z2776,Z3997⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),Z3223,Z4081⟩,⟨(R u82 Z1115 82),(R (R Z2196 u47 47) u59 59),Z3614,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1150 u31 31),Z2203,Z3620⟩,⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2376 u112 112),(R Z3898 u72 72)⟩,⟨(R u15 Z619 15),Z1646,Z2799,(R Z4006 u115 115)⟩,⟨(R u82 Z903 82),Z1955,(R Z3228 u125 125),(R Z4095 u120 120)⟩⟩,⟨⟨(R u65 Z117 65),Z1186,Z2253,Z3703⟩,⟨(R u65 Z443 65),(R u61 Z1456 61),(R (R Z2538 u97 97) u115 115),(R Z3917 u72 72)⟩,⟨Z664,(R u98 Z1740 98),Z2947,Z4026⟩,⟨(R Z966 u115 115),Z2025,Z3355,Z4128⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1234 u72 72) u120 120),Z2304,Z3764⟩,⟨(R u15 Z518 15),Z1504,(R Z2673 u60 60),Z3939⟩,⟨Z709,(R u34 Z1815 34),(R u124 Z3111 124),Z4045⟩,⟨Z1023,Z2102,Z3467,(R Z4146 u120 120)⟩⟩,⟨⟨Z281,(R u18 Z1290 18),Z2332,Z3826⟩,⟨(R Z560 u79 79),Z1538,Z2742,Z3981⟩,⟨Z815,Z1898,(R u63 (R u61 Z3140 61) 63),Z4065⟩,⟨(R u18 Z1077 18),(R u98 Z2158 98),Z3560,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1155 u31 31) u55 55),(R Z2220 u123 123),Z3637⟩,⟨Z363,(R (R Z1393 u95 95) u123 123),(R Z2381 u112 112),(R Z3902 u72 72)⟩,⟨Z624,(R (R Z1656 u95 95) u128 128),(R (R (R Z2855 u103 103) u115 115) u120 120),(R Z4010 u120 120)⟩,⟨(R u82 Z910 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3318,(R Z4115 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1191,(R u124 Z2265 124),Z3721⟩,⟨(R u65 Z450 65),Z1478,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z679,(R u39 Z1751 39),(R (R Z2960 u123 123) u125 125),(R Z4030 u120 120)⟩,⟨(R u18 Z972 18),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z3397,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1262,Z2311,Z3784⟩,⟨(R u15 Z525 15),Z1515,(R u61 Z2708 61),Z3945⟩,⟨Z718,(R u98 Z1839 98),(R u124 (R (R Z3121 u92 92) u123 123) 124),Z4050⟩,⟨Z1053,(R Z2112 u97 97),Z3493,Z4152⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u82 Z1322 82),Z2342,Z3832⟩,⟨(R Z588 u16 16),Z1542,(R Z2750 u125 125),Z3985⟩,⟨Z830,(R u34 Z1906 34),(R u61 Z3186 61),Z4071⟩,⟨(R u18 Z1093 18),Z2166,Z3578,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1167,Z2224,Z3665⟩,⟨(R u1 Z417 1),Z1400,(R (R Z2456 u47 47) u64 64),(R Z3908 u72 72)⟩,⟨(R u15 Z634 15),(R u34 (R u1 Z1668 1) 34),(R (R Z2883 u55 55) u64 64),Z4016⟩,⟨Z917,(R u39 Z2013 39),Z3327,Z4119⟩⟩,⟨⟨(R Z165 u2 2),Z1199,(R u61 Z2282 61),Z3729⟩,⟨Z486,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z691,Z1781,(R u124 Z2992 124),Z4035⟩,⟨(R u18 Z986 18),Z2067,Z3449,(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z1273,(R Z2323 u125 125),Z3792⟩,⟨Z541,Z1528,Z2727,Z3951⟩,⟨Z722,(R u39 Z1854 39),(R u63 (R u61 Z3126 61) 63),(R Z4056 u112 112)⟩,⟨Z1063,(R u34 Z2119 34),Z3521,(R Z4157 u115 115)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z1337 u92 92),Z2354,Z3866⟩,⟨Z604,Z1548,Z2755,Z3991⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),Z3220,(R Z4075 u120 120)⟩,⟨(R u82 Z1108 82),(R (R Z2191 u47 47) u59 59),Z3585,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1180 u95 95),Z2241,Z3684⟩,⟨(R u1 Z426 1),(R Z1418 u60 60),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z3912 u72 72) u115 115)⟩,⟨Z652,(R u98 Z1735 98),(R u61 Z2930 61),Z4020⟩,⟨Z937,(R u39 Z2018 39),Z3337,(R Z4124 u112 112)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1213,(R u61 Z2293 61),Z3760⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),(R Z3934 u115 115)⟩,⟨Z700,(R u34 Z1801 34),Z2998,(R Z4041 u112 112)⟩,⟨(R u82 Z1008 82),Z2089,Z3462,(R Z4142 u115 115)⟩⟩,⟨⟨(R u65 Z237 65),Z1282,(R Z2328 u125 125),Z3810⟩,⟨Z548,Z1533,Z2733,Z3956⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1877,(R u63 (R u61 Z3136 61) 63),Z4060⟩,⟨Z1070,(R u98 Z2148 98),Z3542,(R Z4162 u120 120)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1364 u31 31) u59 59),Z2364,Z3875⟩,⟨(R Z615 u92 92),Z1617,Z2778,Z3998⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1938 98),(R (R Z3224 u125 125) u128 128),Z4083⟩,⟨(R u82 Z1120 82),Z2197,Z3615,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1151 u31 31) u55 55),(R Z2217 u123 123),Z3632⟩,⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2377 u112 112),(R Z3899 u72 72)⟩,⟨(R u15 Z620 15),(R (R Z1653 u92 92) u95 95),(R Z2802 u120 120),Z4007⟩,⟨(R u82 Z906 82),(R u39 Z1959 39),(R u127 Z3260 127),Z4097⟩⟩,⟨⟨(R u65 Z125 65),Z1187,(R u124 Z2257 124),Z3706⟩,⟨(R u65 Z446 65),(R u61 Z1457 61),(R Z2539 u97 97),Z3918⟩,⟨(R Z665 u79 79),(R u98 Z1742 98),Z2948,Z4027⟩,⟨(R Z967 u115 115),Z2026,Z3357,(R Z4129 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z1235,Z2306,Z3765⟩,⟨(R u15 Z519 15),Z1512,(R u124 Z2693 124),Z3942⟩,⟨Z710,(R u98 Z1827 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R Z4046 u120 120)⟩,⟨Z1038,Z2103,Z3488,Z4147⟩⟩,⟨⟨Z282,(R u18 Z1299 18),Z2333,Z3829⟩,⟨(R Z564 u79 79),Z1539,Z2745,Z3982⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R (R Z1900 u97 97) u103 103),(R u61 Z3149 61),Z4068⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3572,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1156,(R Z2221 u123 123),Z3639⟩,⟨(R Z377 u16 16),Z1395,(R u127 Z2420 127),(R Z3903 u72 72)⟩,⟨Z625,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2875,Z4011⟩,⟨(R u82 Z912 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3321,Z4116⟩⟩,⟨⟨(R u65 Z129 65),Z1192,(R u124 Z2269 124),Z3722⟩,⟨(R u65 Z452 65),Z1479,(R u98 (R u82 Z2577 82) 98),Z3924⟩,⟨Z680,(R u39 Z1763 39),(R (R Z2961 u123 123) u125 125),Z4031⟩,⟨(R u18 Z981 18),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),Z3399,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z221 65),Z1265,Z2315,Z3787⟩,⟨(R u15 Z529 15),Z1516,Z2710,Z3946⟩,⟨Z719,(R u98 Z1840 98),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4051⟩,⟨Z1057,(R Z2114 u97 97),Z3495,(R Z4153 u115 115)⟩⟩,⟨⟨Z300,(R u82 Z1323 82),Z2343,Z3854⟩,⟨Z592,Z1545,(R Z2751 u125 125),Z3986⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),(R u61 Z3187 61),Z4072⟩,⟨(R u18 Z1094 18),Z2170,Z3579,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1176 u95 95),Z2228,Z3670⟩,⟨(R u1 Z421 1),Z1402,(R (R Z2457 u16 16) u47 47),(R (R Z3909 u72 72) u112 112)⟩,⟨Z643,(R u34 (R u1 Z1669 1) 34),(R (R Z2884 u55 55) u64 64),Z4017⟩,⟨Z924,(R u39 Z2014 39),Z3328,(R Z4120 u120 120)⟩⟩,⟨⟨Z175,Z1200,(R u61 Z2284 61),Z3745⟩,⟨Z497,(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3930⟩,⟨(R Z694 u16 16),(R (R (R Z1795 u97 97) u103 103) u115 115),(R u124 Z2994 124),Z4036⟩,⟨(R u82 Z997 82),Z2068,Z3452,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z1274,(R Z2325 u125 125),Z3795⟩,⟨Z542,Z1529,Z2729,(R Z3952 u112 112)⟩,⟨Z723,(R u39 Z1855 39),(R u63 (R u61 Z3127 61) 63),Z4057⟩,⟨Z1064,(R u34 Z2128 34),Z3536,(R Z4158 u120 120)⟩⟩,⟨⟨(R u39 Z310 39),Z1341,Z2361,Z3868⟩,⟨Z609,Z1551,Z2767,Z3995⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1923 34),Z3221,Z4076⟩,⟨(R u82 Z1109 82),(R (R Z2193 u47 47) u59 59),Z3602,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1181 u95 95),(R Z2247 u60 60),Z3686⟩,⟨(R u65 Z434 65),(R Z1420 u60 60),Z2488,(R Z3913 u72 72)⟩,⟨Z653,(R u98 Z1736 98),(R u61 Z2931 61),Z4023⟩,⟨Z948,(R u39 Z2019 39),Z3339,Z4125⟩⟩,⟨⟨Z194,(R (R Z1231 u72 72) u120 120),(R u61 Z2295 61),Z3761⟩,⟨Z512,Z1500,Z2647,Z3935⟩,⟨Z701,(R u34 Z1802 34),(R u124 Z3003 124),Z4042⟩,⟨(R u82 Z1009 82),Z2091,Z3463,Z4143⟩⟩,⟨⟨(R u65 Z238 65),Z1285,Z2329,Z3813⟩,⟨Z554,Z1534,Z2736,(R Z3957 u120 120)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1886,(R u63 (R u61 Z3137 61) 63),(R Z4061 u120 120)⟩,⟨Z1072,(R u98 Z2151 98),Z3543,(R Z4164 u120 120)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1366 u31 31) u59 59),Z2365,Z3881⟩,⟨(R Z616 u92 92),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2787,(R Z4000 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),(R Z4085 u112 112)⟩,⟨(R u82 Z1121 82),Z2198,Z3617,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1153 u31 31) u55 55),Z2218,Z3633⟩,⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z1391 u92 92) u123 123),(R Z2378 u112 112),(R Z3900 u72 72)⟩,⟨(R u15 Z621 15),(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2805 u120 120),Z4008⟩,⟨(R u82 Z907 82),(R u39 Z1965 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4101⟩⟩,⟨⟨(R u65 Z126 65),Z1189,Z2258,Z3716⟩,⟨(R u65 Z447 65),(R u61 Z1466 61),(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨(R Z666 u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2958,(R Z4028 u115 115)⟩,⟨(R Z969 u115 115),Z2028,Z3359,Z4130⟩⟩,⟨⟨(R u1 Z207 1),Z1248,Z2307,Z3769⟩,⟨Z522,Z1513,(R (R Z2696 u115 115) u120 120),Z3943⟩,⟨Z713,(R u98 Z1828 98),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4047⟩,⟨Z1048,Z2106,Z3489,Z4148⟩⟩,⟨⟨Z283,(R u18 Z1302 18),Z2339,Z3830⟩,⟨Z565,Z1540,(R Z2747 u125 125),Z3983⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1901 u97 97) u103 103),Z3177,Z4069⟩,⟨(R u18 Z1083 18),(R u98 Z2161 98),Z3575,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1159,(R Z2222 u123 123),Z3641⟩,⟨(R Z378 u16 16),Z1397,(R (R (R Z2430 u79 79) u103 103) u112 112),(R Z3904 u72 72)⟩,⟨Z626,(R u34 (R u1 Z1663 1) 34),(R (R Z2880 u55 55) u64 64),Z4012⟩,⟨(R u82 Z914 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3324,Z4117⟩⟩,⟨⟨(R u65 Z130 65),Z1196,(R Z2271 u112 112),Z3724⟩,⟨Z460,Z1481,(R u98 (R u82 Z2583 82) 98),Z3925⟩,⟨Z681,(R u39 Z1764 39),(R (R Z2964 u123 123) u125 125),Z4033⟩,⟨(R u18 Z984 18),Z2064,Z3434,(R (R Z4135 u112 112) u115 115)⟩⟩,⟨⟨(R u65 Z225 65),Z1267,Z2317,Z3789⟩,⟨(R u15 Z530 15),Z1525,(R u61 Z2717 61),Z3947⟩,⟨Z720,(R u98 Z1841 98),(R (R u124 (R Z3123 u92 92) 124) u128 128),Z4054⟩,⟨Z1058,(R Z2115 u97 97),Z3496,(R (R Z4154 u115 115) u120 120)⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1331 82),Z2344,Z3861⟩,⟨Z595,Z1546,(R Z2752 u125 125),Z3987⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z3197,(R Z4073 u115 115)⟩,⟨(R u82 Z1103 82),Z2174,Z3581,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1177 u95 95),Z2230,Z3680⟩,⟨(R u1 Z423 1),Z1406,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3910 u72 72)⟩,⟨Z650,(R u34 Z1723 34),Z2912,Z4018⟩,⟨Z935,(R u39 Z2015 39),Z3333,Z4121⟩⟩,⟨⟨Z176,Z1202,Z2285,Z3756⟩,⟨Z498,(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),(R Z3931 u112 112)⟩,⟨(R Z695 u16 16),Z1799,(R u124 Z2995 124),Z4039⟩,⟨(R u82 Z999 82),Z2077,Z3458,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1277,(R Z2326 u125 125),Z3799⟩,⟨Z546,Z1530,Z2730,Z3954⟩,⟨(R u15 Z735 15),(R u39 Z1866 39),(R u63 (R u61 Z3128 61) 63),Z4058⟩,⟨Z1065,(R u34 Z2132 34),Z3539,Z4159⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1349,Z2362,Z3873⟩,⟨(R Z612 u92 92),Z1552,Z2768,Z3996⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),Z3222,Z4078⟩,⟨(R u82 Z1113 82),(R (R Z2195 u47 47) u59 59),Z3613,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,(R Z2249 u60 60),Z3688⟩,⟨(R u65 Z440 65),Z1447,Z2513,(R (R Z3914 u72 72) u120 120)⟩,⟨Z654,(R u98 Z1737 98),Z2932,Z4024⟩,⟨Z951,(R u39 Z2020 39),Z3341,Z4126⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1232 u72 72) u120 120),(R u61 Z2296 61),Z3762⟩,⟨(R u15 Z513 15),Z1501,Z2653,(R Z3936 u120 120)⟩,⟨Z703,(R u34 Z1813 34),(R u124 Z3004 124),Z4043⟩,⟨(R u82 Z1012 82),Z2093,Z3464,Z4144⟩⟩,⟨⟨(R u65 Z239 65),Z1286,Z2330,Z3816⟩,⟨Z558,Z1535,Z2738,Z3958⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1887,(R u63 (R u61 Z3138 61) 63),Z4062⟩,⟨Z1074,(R u98 Z2154 98),Z3557,Z4166⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1367 u31 31) u59 59),Z2374,(R Z3895 u72 72)⟩,⟨(R Z617 u92 92),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2788,Z4003⟩,⟨(R u82 Z901 82),(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128),(R Z4091 u115 115)⟩,⟨Z1129,Z2200,Z3618,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
