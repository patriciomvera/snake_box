import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 1876173) (lf 56631493189671)) (node (node (lf 25840603750411) (lf 128652524994576) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349415) (lf 6241755211) (lf 1892527)) (node (node (lf 47830836371475) (lf 12483584058) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 133605361377491) (lf 16443613373)) (node (node (lf 6241624093) (lf 1876035) (lf 6241624093) (lf 6241624093)) (lf 9150449853405299277976) (lf 977398781112287384) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 118210990497927) (lf 66528037642313)) (node (node (lf 927837190414786698) (lf 10201333784) (lf 927837190414786698) (lf 927837190414786698)) (lf 62126769446959) (lf 44535523139599) (lf 132507057660081)) (node (node (lf 963853893275631750) (lf 15704809578) (lf 963853893275631750) (lf 963853893275631750)) (lf 9002857885867424759956) (lf 14832804051) (lf 8657838145)) (node (node (lf 2080612377) (lf 128657222615126) (lf 2080612377) (lf 2080612377)) (lf 103366643761306) (lf 1810525) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 3342709) (lf 110512261243017) (lf 110512261243017)) (lf 32438747488267) (lf 13490512009) (lf 58830516477995)) (node (node (lf 1812127763) (lf 113260167282716) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 53331750412361) (lf 134156727763122)) (node (node (lf 972861642219094152) (lf 119858981978166) (lf 972861642219094152) (lf 972861642219094152)) (lf 100617260679318) (lf 12617996333166656798742) (lf 3211535)) (node (node (lf 6510092313) (lf 16241279072) (lf 6510092313) (lf 6510092313)) (lf 12685107381) (lf 6510338127) (lf 3359055))) (node (node (node (lf 11476885643) (lf 83572547584016) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 99740291179273090748661770) (lf 13429734148748914294828)) (node (node (lf 7748434236364146507923) (lf 12885426206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92487031301390908245950482) (lf 1080978823360086160) (lf 2039929)) (node (node (lf 50031738707987) (lf 136351925076026) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719529) (lf 66526963769431) (lf 3326245)) (node (node (lf 1482921) (lf 133057014022256) (lf 1482921) (lf 1482921)) (lf 106115490054320) (lf 106994141370980030466244642) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3539303) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 47834058006599) (lf 1612345298024710182)) (node (node (lf 43432789794823) (lf 85772107743256) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899384334) (lf 7315628109) (lf 62129722695761)) (node (node (lf 47832447049751) (lf 13825064995) (lf 47832447049751) (lf 47832447049751)) (lf 4094107701) (lf 1089990970954121427) (lf 16376496316)) (node (node (lf 121506572181645) (lf 119860592590926) (lf 121506572181645) (lf 121506572181645)) (lf 33539064422427) (lf 12765570287955625001034) (lf 3211577))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 127008023044231) (lf 108807751488355205353373736)) (node (node (lf 79724190736521) (lf 128653061865496) (lf 79724190736521) (lf 79724190736521)) (lf 91882494649641645356941328) (lf 12322848423588720590862) (lf 64329148555315)) (node (node (lf 1253401) (lf 16644333688) (lf 1253401) (lf 1253401)) (lf 1396146674501828646) (lf 16443449557) (lf 3227907)) (node (node (lf 2080579601) (lf 14630518874) (lf 2080579601) (lf 2080579601)) (lf 35738222026805) (lf 12839352759550854397980) (lf 3178821))) (node (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (lf 102816082665643) (lf 14564270217) (lf 1630361895557480490)) (node (node (lf 5570256915) (lf 10469810204) (lf 5570256915) (lf 5570256915)) (lf 8855234388183685070992) (lf 62127843434513) (lf 66528306159701)) (node (node (lf 972878684850651272) (lf 131953610063926) (lf 972878684850651272) (lf 972878684850651272)) (lf 66524279136309) (lf 119311441649815) (lf 3277079)) (node (node (lf 352291) (lf 15704342629) (lf 352291) (lf 352291)) (lf 106115557138589) (lf 6376087583) (lf 3244369))) (node (node (node (lf 86321394720907) (lf 10939924496) (lf 86321394720907) (lf 86321394720907)) (lf 11879686315) (lf 120410282221707) (lf 16175177933)) (node (node (lf 99516339658901) (lf 14630469662) (lf 99516339658901) (lf 99516339658901)) (lf 133602945179827) (lf 63228026200147) (lf 13872528070710125199416)) (node (node (lf 120407060603027) (lf 119859653066816) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 66526963769429) (lf 3309867)) (node (lf 1876149) (lf 12953518256) (lf 1089999767986790562) (lf 3178845)))) (node (node (node (node (lf 89070240874630) (lf 3359083) (lf 89070240874630) (lf 89070240874630)) (lf 8486285992611741450374) (lf 47834057990151) (lf 15503777959)) (node (node (lf 81605370723237347941498886) (lf 95667712540696) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11745452199) (lf 13758980237) (lf 13577380161132188794928)) (node (node (lf 100615582834835) (lf 14631067738) (lf 100615582834835) (lf 100615582834835)) (lf 12685058227) (lf 1744981) (lf 134156258083004)) (node (node (lf 990895282651873428) (lf 128656685744206) (lf 990895282651873428) (lf 990895282651873428)) (lf 1414163272302936090) (lf 121510733439179) (lf 3440955))) (node (node (node (lf 7305658333200028598407) (lf 3391859) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524425) (lf 5436416071) (lf 136905372803241)) (node (node (lf 114910844559501) (lf 10469228572) (lf 114910844559501) (lf 114910844559501)) (lf 97318524493969) (lf 14027448519) (lf 1666395641519816754)) (node (node (lf 101715094462601) (lf 11677728814) (lf 101715094462601) (lf 101715094462601)) (lf 101717107957927) (lf 16443416725) (lf 3326211)) (node (node (lf 6509813777) (lf 128657491050586) (lf 6509813777) (lf 6509813777)) (lf 33539064438813) (lf 14832853197) (lf 3293509))) (node (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 50033081294923) (lf 130307900334251)) (node (node (lf 10403094675) (lf 131951865233436) (lf 10403094675) (lf 10403094675)) (lf 32439284441139) (lf 101553310987325458780586000) (lf 16712114419)) (node (node (lf 32437539397651) (lf 117660227125306) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136281) (lf 118761685926038) (lf 3440927)) (node (node (lf 1400995) (lf 16241279077) (lf 1400995) (lf 1400995)) (lf 12953559197) (lf 6510321753) (lf 3342675))) (node (node (node (lf 95118293082253) (lf 105562780467216) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 129207314768011) (lf 1974507)) (node (node (lf 1237015) (lf 15435874334) (lf 1237015) (lf 1237015)) (lf 102816619585683) (lf 63227757748243) (lf 136905641107641)) (node (node (lf 120409073868939) (lf 126456722931776) (lf 120409073868939) (lf 120409073868939)) (lf 136901614280857) (lf 136903762043093) (lf 3457327)) (node (lf 56628003282983) (lf 680003) (lf 893029) (lf 3375457)))) (node (node (node (node (lf 4764852231) (lf 3506539) (lf 4764852231) (lf 4764852231)) (lf 3825541159) (lf 98531217785703672605851654) (lf 62129454243913)) (node (node (lf 113809185431687) (lf 10201096216) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688749) (lf 15906611405) (lf 16175177905)) (node (node (lf 118209782161559) (lf 1876131) (lf 118209782161559) (lf 118209782161559)) (lf 12416622741) (lf 6241853525) (lf 8658034785)) (node (node (lf 2080595983) (lf 14362083414) (lf 2080595983) (lf 2080595983)) (lf 103916399583387) (lf 120960977617098) (lf 3178813))) (node (node (node (lf 110511187370119) (lf 3539315) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 7047094345) (lf 9150634525732254580904)) (node (node (lf 936845489248256140) (lf 100066027552796) (lf 936845489248256140) (lf 936845489248256140)) (lf 106114751766673) (lf 936862535504150670) (lf 134706483716275)) (node (node (lf 119307280490633) (lf 105565330604086) (lf 119307280490633) (lf 119307280490633)) (lf 101167352135846) (lf 48934106587159) (lf 3482023)) (node (node (lf 4362313745) (lf 1876064) (lf 4362313745) (lf 4362313745)) (lf 106115557187757) (lf 14832738461) (lf 3342663))) (node (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (lf 8633913990596238000266) (lf 50033081278475) (lf 1941613)) (node (node (lf 14161207443) (lf 1335326) (lf 14161207443) (lf 14161207443)) (lf 32439284424723) (lf 132505178579089) (lf 16443662517)) (node (node (lf 50029859659795) (lf 15369453626) (lf 50029859659795) (lf 50029859659795)) (lf 94300641436780481642561560) (lf 1777753) (lf 3195173)) (node (node (lf 1384611) (lf 131956831289446) (lf 1384611) (lf 1384611)) (lf 4362575929) (lf 1859683) (lf 3490135))) (node (node (node (lf 918828892453707914) (lf 9664462864) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906349229) (lf 1053962173263995018) (lf 1925351)) (node (node (lf 47830836387863) (lf 16643981342) (lf 47830836387863) (lf 47830836387863)) (lf 6863008549520194945170) (lf 120410953392339) (lf 1121530463204868280)) (node (node (lf 981886983751221386) (lf 136352327729216) (lf 981886983751221386) (lf 981886983751221386)) (lf 136901614182553) (lf 136903762043033) (lf 3162419)) (node (lf 56628003266567) (lf 1679561) (lf 1941733) (lf 3162467))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3408231) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218610196615) (lf 1876181) (lf 1612345848116297798)) (node (node (lf 43432789794827) (lf 131951059927056) (lf 43432789794827) (lf 43432789794827)) (lf 25841409253391) (lf 7315497035) (lf 1695919)) (node (node (lf 47832446984211) (lf 12885426211) (lf 47832446984211) (lf 47832446984211)) (lf 3825639475) (lf 120410953375891) (lf 16443482301)) (node (node (lf 86322065875085) (lf 15435874371) (lf 86322065875085) (lf 86322065875085)) (lf 1531963) (lf 1117012018828214424) (lf 3473719))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 127008023109831) (lf 66528037642281)) (node (node (lf 927837190414786694) (lf 10201374744) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688721) (lf 43435743043599) (lf 1085497268139327664)) (node (node (lf 963870386017198226) (lf 16107044899) (lf 963870386017198226) (lf 963870386017198226)) (lf 1499191) (lf 16443416787) (lf 3162371)) (node (node (lf 2080612369) (lf 131955757547606) (lf 2080612369) (lf 2080612369)) (lf 846779546229620890) (lf 53332555817045) (lf 3375425))) (node (node (node (lf 900812294115631238) (lf 3252619) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831894059) (lf 14564335817) (lf 1630362445917470794)) (node (node (lf 3422740499) (lf 117658213859356) (lf 3422740499) (lf 3422740499)) (lf 132503030800529) (lf 62127843434569) (lf 1099011914909499570)) (node (node (lf 972878684850667668) (lf 12214599734) (lf 972878684850667668) (lf 972878684850667668)) (lf 1515577) (lf 12617996332616565440534) (lf 3244303)) (node (node (lf 6510092305) (lf 16643981408) (lf 6510092305) (lf 6510092305)) (lf 103916399599773) (lf 6510338079) (lf 3440975))) (node (node (node (lf 13624369291) (lf 85771570872336) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 120410416455883) (lf 16175177963)) (node (node (lf 46731190542357) (lf 548894) (lf 46731190542357) (lf 46731190542357)) (lf 92487031319405306755432466) (lf 1728595) (lf 66528306077753)) (node (node (lf 50031738707979) (lf 12885450816) (lf 50031738707979) (lf 50031738707979)) (lf 106115288719513) (lf 53332287348761) (lf 3162407)) (node (node (lf 1876137) (lf 136355548954736) (lf 1876137) (lf 1876137)) (lf 106115490054320) (lf 133606435250403) (lf 3473755)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (lf 100617059360903) (lf 56630151028807) (lf 15638257891)) (node (node (lf 43433863536647) (lf 10200793112) (lf 43433863536647) (lf 43433863536647)) (lf 1360112928808026126) (lf 14027432139) (lf 62129722695729)) (node (node (lf 47832446984199) (lf 13825761358) (lf 47832446984199) (lf 47832446984199)) (lf 7852204085) (lf 981902380739747986) (lf 16376365244)) (node (node (lf 121508719730829) (lf 13825212494) (lf 121508719730829) (lf 121508719730829)) (lf 32439015923739) (lf 12765570287955625000986) (lf 3277113))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 1035941177416278150) (lf 136904835915977)) (node (node (lf 97316511015049) (lf 131951596797976) (lf 97316511015049) (lf 97316511015049)) (lf 106114751783085) (lf 12322848423038629232654) (lf 64329148424243)) (node (node (lf 84122774184073) (lf 105564793733166) (lf 84122774184073) (lf 84122774184073)) (lf 1396146674501828630) (lf 14564368533) (lf 3260675)) (node (node (lf 4362330137) (lf 14630559834) (lf 4362330137) (lf 4362330137)) (lf 35738222026797) (lf 12839366271999003951132) (lf 3195205))) (node (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 15638012041) (lf 15906726115)) (node (node (lf 5570453523) (lf 15369207836) (lf 5570453523) (lf 5570453523)) (lf 8855301943827497320592) (lf 62128917192781) (lf 66528306159669)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 118211661586583) (lf 3293463)) (node (node (lf 417827) (lf 15705350250) (lf 417827) (lf 417827)) (lf 12953559221) (lf 6376054863) (lf 3162451))) (node (node (node (lf 112709673787531) (lf 95667175669776) (lf 112709673787531) (lf 112709673787531)) (lf 12684992683) (lf 129206375243915) (lf 16175177901)) (node (node (lf 117108525703317) (lf 786462) (lf 117108525703317) (lf 117108525703317)) (lf 102816485367955) (lf 63227623530515) (lf 13872528070710125068344)) (node (node (lf 102814874558603) (lf 12885688384) (lf 102814874558603) (lf 102814874558603)) (lf 136901614297241) (lf 66526963769417) (lf 3359023)) (node (lf 1026919682631073954) (lf 106115490054320) (lf 1876069) (lf 3244381)))) (node (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (lf 8486322021408760414342) (lf 56630151012359) (lf 1044962122311188646)) (node (node (lf 96216999387275) (lf 100065759117336) (lf 96216999387275) (lf 96216999387275)) (lf 792729753094504590) (lf 14832771277) (lf 13577380161131920359472)) (node (node (lf 118207768879251) (lf 786467) (lf 118207768879251) (lf 118207768879251)) (lf 12148170901) (lf 5973385299) (lf 1056863)) (node (node (lf 990895282651873420) (lf 131955220676686) (lf 990895282651873420) (lf 990895282651873420)) (lf 1414162721943142426) (lf 121510733439131) (lf 3473723))) (node (node (node (lf 84122371432583) (lf 3424627) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 5973286983) (lf 132506789159081)) (node (node (lf 792713258540826760) (lf 10469269532) (lf 792713258540826760) (lf 792713258540826760)) (lf 106114751783057) (lf 13893198023) (lf 1666395641519685682)) (node (node (lf 119307280507017) (lf 15369355310) (lf 119307280507017) (lf 119307280507017)) (lf 101717107957911) (lf 9003002018649834406036) (lf 3350935)) (node (node (lf 6510092319) (lf 131956025983066) (lf 6510092319) (lf 6510092319)) (lf 11658617006051033448476) (lf 121510733389981) (lf 3342661))) (node (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 58829174317131) (lf 130307900137643)) (node (node (lf 12013707411) (lf 133051376877596) (lf 12013707411) (lf 12013707411)) (lf 63225610018867) (lf 114912858316945) (lf 136905641320661)) (node (node (lf 32437539397643) (lf 119859250413626) (lf 32437539397643) (lf 32437539397643)) (lf 66524816023605) (lf 972895731106496662) (lf 3490079)) (node (node (lf 1466531) (lf 16242221170) (lf 1466531) (lf 1466531)) (lf 12685058205) (lf 6510321745) (lf 3408215))) (node (node (node (lf 112710479126669) (lf 113259361976336) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 1053962173398221003) (lf 1974503)) (node (node (lf 17044108140563) (lf 15704342558) (lf 17044108140563) (lf 17044108140563)) (lf 133603213631667) (lf 102157552558725185994768402) (lf 136905574121688)) (node (node (lf 981870491076804746) (lf 128655746220096) (lf 981870491076804746) (lf 981870491076804746)) (lf 106115288604825) (lf 119311441764505) (lf 3506479)) (node (lf 56628540153895) (lf 811075) (lf 958565) (lf 3440993)))) (node (node (node (node (lf 4764917767) (lf 3539307) (lf 4764917767) (lf 4764917767)) (lf 7046766631) (lf 118211393167559) (lf 62129454243881)) (node (node (lf 113811198713999) (lf 113259898847256) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622121) (lf 15906480269) (lf 16175145137)) (node (node (lf 118209782145171) (lf 15435874339) (lf 118209782145171) (lf 118209782145171)) (lf 16443187381) (lf 7852466261) (lf 8658034753)) (node (node (lf 2080563215) (lf 14362124374) (lf 2080563215) (lf 2080563215)) (lf 846779546229620890) (lf 120960977617050) (lf 3244349))) (node (node (node (lf 92919001391241) (lf 3228021) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 14027399367) (lf 9150666052578913616040)) (node (node (lf 936845489248256136) (lf 102265050841116) (lf 936845489248256136) (lf 936845489248256136)) (lf 132504104607917) (lf 1712209) (lf 134706483585203)) (node (node (lf 119309428007061) (lf 12214362166) (lf 119309428007061) (lf 119309428007061)) (lf 101167352135830) (lf 47834326425623) (lf 3514795)) (node (node (lf 6509797393) (lf 15435874400) (lf 6509797393) (lf 6509797393)) (lf 106115557187741) (lf 995415378645057692) (lf 3162443))) (node (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 58829174300683) (lf 62129722712141)) (node (node (lf 12013756563) (lf 11677319198) (lf 12013756563) (lf 12013756563)) (lf 63225878470707) (lf 132505178546321) (lf 16712114389)) (node (node (lf 32437673615371) (lf 126456320278586) (lf 32437673615371) (lf 32437673615371)) (lf 106115288719541) (lf 53332287348821) (lf 3227941)) (node (node (lf 1417379) (lf 136354877866086) (lf 1417379) (lf 1417379)) (lf 4362575921) (lf 63229100089443) (lf 3539287))) (node (node (node (lf 1171471) (lf 9664503824) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 1053962173398212746) (lf 1925327)) (node (node (lf 30238247673863) (lf 11678277678) (lf 30238247673863) (lf 30238247673863)) (lf 8929061901273753084066) (lf 133605092925651) (lf 136904768684216)) (node (node (lf 1286173) (lf 13825065027) (lf 1286173) (lf 1286173)) (lf 7084382990303170461848) (lf 136903762026649) (lf 3277107)) (node (lf 56628540137479) (lf 1745097) (lf 2007269) (lf 3260771))))) (node (node (node (node (node (lf 1138823) (lf 3424615) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 125358554317000) (lf 1612345848116297766)) (node (node (lf 43433863536651) (lf 133050571571216) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899417126) (lf 6241787981) (lf 1080992568866095278)) (node (node (lf 30238650327047) (lf 12886237248) (lf 30238650327047) (lf 30238650327047)) (lf 4094074931) (lf 133605092909203) (lf 15906611389)) (node (node (lf 121506572230805) (lf 16107044931) (lf 121506572230805) (lf 121506572230805)) (lf 33539064487979) (lf 1794139) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 118211393151111) (lf 108807456308923179341512744)) (node (node (lf 927837190347636870) (lf 15369175064) (lf 927837190347636870) (lf 927837190347636870)) (lf 62126769446957) (lf 12322848423588720623686) (lf 1990771)) (node (node (lf 963870386017198214) (lf 16107462768) (lf 963870386017198214) (lf 963870386017198214)) (lf 31339772796967) (lf 14295916693) (lf 3187075)) (node (node (lf 4362330141) (lf 133055269191766) (lf 4362330141) (lf 4362330141)) (lf 102816283967642) (lf 53332555817037) (lf 3522881))) (node (node (node (lf 900812294652502150) (lf 3375481) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827026554891) (lf 15638077641) (lf 1630362445917470762)) (node (node (lf 5570224147) (lf 119857237147676) (lf 5570224147) (lf 5570224147)) (lf 132504104607889) (lf 62128917192783) (lf 133605831098546)) (node (node (lf 7969822186296669536392) (lf 15369420854) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558581) (lf 119311441748167) (lf 3326223)) (node (node (lf 1335331) (lf 15435874405) (lf 1335331) (lf 1335331)) (lf 12685107373) (lf 6376087639) (lf 3457359))) (node (node (node (lf 13624500363) (lf 9663922192) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 113813212455051) (lf 15906726093)) (node (node (lf 86321931657363) (lf 13825064990) (lf 86321931657363) (lf 86321931657363)) (lf 102816619602099) (lf 50033618231379) (lf 66528305946681)) (node (node (lf 85232590957988797898440714) (lf 113262583201856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136902151184567) (lf 66526426882121) (lf 3211559)) (node (lf 1482925) (lf 12953551032) (lf 1053968771944571042) (lf 3490139)))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (lf 127005875364007) (lf 56630687899719) (lf 128108608643271)) (node (node (lf 43433863667727) (lf 10200834072) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510375) (lf 14832738507) (lf 13577380161132188991568)) (node (node (lf 84022336846697872777953286) (lf 14362001443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7852236853) (lf 1089988771796639890) (lf 15839494332)) (node (node (lf 846763051944411276) (lf 15369617486) (lf 846763051944411276) (lf 846763051944411276)) (lf 1414163272303001642) (lf 12765570287955624935450) (lf 3309881))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 1035945575462789254) (lf 136904835915945)) (node (node (lf 97316510998665) (lf 133051108442136) (lf 97316510998665) (lf 97316510998665)) (lf 97318524526737) (lf 114912858300615) (lf 63228563054643)) (node (node (lf 101715094462613) (lf 11677491246) (lf 101715094462613) (lf 101715094462613)) (lf 1396146674501730326) (lf 16443482325) (lf 3285391)) (node (node (lf 6509813785) (lf 15369715802) (lf 6509813785) (lf 6509813785)) (lf 35738222026781) (lf 14832853205) (lf 3227973))) (node (node (node (lf 5033287691) (lf 3187075) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 8560262142083443769480) (lf 15906726091)) (node (node (lf 82814444134824463330082835) (lf 126454307012636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855301943827497287824) (lf 62128917192777) (lf 13724904574675183108148)) (node (node (lf 32437673631771) (lf 105565599039546) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023607) (lf 118761685926086) (lf 3244315)) (node (node (lf 811043) (lf 16107044965) (lf 811043) (lf 811043)) (lf 106115557073053) (lf 6376054815) (lf 3277139))) (node (node (node (lf 95118293049483) (lf 100065222246416) (lf 95118293049483) (lf 95118293049483)) (lf 11611234445) (lf 129207314800843) (lf 15906480301)) (node (node (lf 954862087250813074) (lf 827422) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213615283) (lf 63228026216531) (lf 13872528070709319761976)) (node (node (lf 120407060603019) (lf 12885729344) (lf 120407060603019) (lf 120407060603019)) (lf 106115288703129) (lf 66526963769369) (lf 3408175)) (node (lf 1368103) (lf 581699) (lf 827491) (lf 3277149)))) (node (node (node (node (lf 1543626759) (lf 3441003) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 56630687883271) (lf 1908841)) (node (node (lf 113809185431691) (lf 102264782405656) (lf 113809185431691) (lf 113809185431691)) (lf 1450033) (lf 15906513101) (lf 16175177961)) (node (node (lf 100615582834823) (lf 1335392) (lf 100615582834823) (lf 100615582834823)) (lf 16443154611) (lf 6241820755) (lf 25636634718)) (node (node (lf 990895282651824268) (lf 136353267253326) (lf 990895282651824268) (lf 990895282651824268)) (lf 103916399648939) (lf 121510733373595) (lf 3506491))) (node (node (node (lf 110510650499207) (lf 3473779) (lf 110510650499207) (lf 110510650499207)) (lf 15637749897) (lf 7047028807) (lf 136904835670185)) (node (node (lf 936828446616682632) (lf 10940022812) (lf 936828446616682632) (lf 936828446616682632)) (lf 132504104607919) (lf 13893197967) (lf 1666395090623021106)) (node (node (lf 119309428007063) (lf 136351119769646) (lf 119309428007063) (lf 119309428007063)) (lf 100617327796375) (lf 1761367) (lf 3416479)) (node (node (lf 4362313753) (lf 136354072559706) (lf 4362313753) (lf 4362313753)) (lf 11658630518499183001628) (lf 14832853149) (lf 3162439))) (node (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 58829979623499) (lf 15772442795)) (node (node (lf 10403111059) (lf 136349911810076) (lf 10403111059) (lf 10403111059)) (lf 63225878454323) (lf 114912858284177) (lf 136905641320629)) (node (node (lf 50031738724379) (lf 12483035194) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023577) (lf 118761685827734) (lf 3522847)) (node (node (lf 1859747) (lf 16644874360) (lf 1859747) (lf 1859747)) (lf 12684992669) (lf 6510288977) (lf 3424599))) (node (node (node (lf 112711552966797) (lf 117657408552976) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 981897982156300426) (lf 1974479)) (node (node (lf 30238247673875) (lf 16107044894) (lf 30238247673875) (lf 30238247673875)) (lf 133602945163411) (lf 102158438002440724053245970) (lf 136905574121656)) (node (node (lf 981886983818403986) (lf 131954281152576) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184553) (lf 136903762043081) (lf 3522863)) (node (lf 30239724199943) (lf 630857) (lf 1876195) (lf 3490145)))) (node (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 113812943986823) (lf 66527500755017)) (node (node (lf 113811198697611) (lf 117657945423896) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688745) (lf 8707854109071898132620) (lf 16174948529)) (node (node (lf 118209782145159) (lf 15436374118) (lf 118209782145159) (lf 118209782145159)) (lf 16443220149) (lf 7852499029) (lf 8657969249)) (node (node (lf 17044242358287) (lf 15369683030) (lf 17044242358287) (lf 17044242358287)) (lf 103366643826858) (lf 120960977551514) (lf 3277117))) (node (node (node (lf 110511187435657) (lf 3277173) (lf 110511187435657) (lf 110511187435657)) (lf 58827026571307) (lf 14564270279) (lf 1925227)) (node (node (lf 936845489248239752) (lf 105563585773596) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030833297) (lf 53331750412365) (lf 134156727894226)) (node (node (lf 119309428007049) (lf 113261912113206) (lf 119309428007049) (lf 119309428007049)) (lf 828762948696850582) (lf 12617996333166656897094) (lf 3547567)) (node (node (lf 6510092317) (lf 15704342624) (lf 6510092317) (lf 6510092317)) (lf 12953559227) (lf 6510338139) (lf 3244363))) (node (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 58829979607051) (lf 62129722712109)) (node (node (lf 14161240211) (lf 12214255646) (lf 14161240211) (lf 14161240211)) (lf 63225610002451) (lf 1080978823360118984) (lf 16712114357)) (node (node (lf 50029859659787) (lf 128655343566906) (lf 50029859659787) (lf 50029859659787)) (lf 101717107974297) (lf 66526426882133) (lf 3260709)) (node (node (lf 1482915) (lf 131957099724906) (lf 1482915) (lf 1482915)) (lf 4362543153) (lf 106993846205060452603936802) (lf 3342681))) (node (node (node (lf 25840603766799) (lf 15369109520) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488486540) (lf 1679437) (lf 1925295)) (node (node (lf 47832447000599) (lf 12215148598) (lf 47832447000599) (lf 47832447000599)) (lf 8929043885775664726162) (lf 118211795902611) (lf 1121530463204868280)) (node (node (lf 4093878299) (lf 14362001475) (lf 4093878299) (lf 4093878299)) (lf 9150449853405433594024) (lf 136903761928345) (lf 3359031)) (node (lf 88859811084653856798556166) (lf 1876169) (lf 1892455) (lf 3309923))))) (node (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 1630279) (lf 1612345848116068390)) (node (node (lf 25840603750407) (lf 136349106503696) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417102) (lf 7315529805) (lf 1974385)) (node (node (lf 47830836371463) (lf 1335363) (lf 47830836371463) (lf 47830836371463)) (lf 7852171315) (lf 133605361344659) (lf 16376496348)) (node (node (lf 121506572230797) (lf 117661569302606) (lf 121506572230797) (lf 121506572230797)) (lf 33539064487963) (lf 51133398278219) (lf 3522871))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 127007486173319) (lf 108807751456828358694338600)) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 12322848423588720623630) (lf 64329148555347)) (node (node (lf 963870385950048390) (lf 16241680498) (lf 963870385950048390) (lf 963870385950048390)) (lf 31339772796951) (lf 14832836821) (lf 3195139)) (node (node (lf 6509813789) (lf 136353804124246) (lf 6509813789) (lf 6509813789)) (lf 1548349) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (lf 90068884532266470469812234) (lf 15638143177) (lf 1630362445917274154)) (node (node (lf 3422773267) (lf 10469769244) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497320616) (lf 53331750412305) (lf 2007157)) (node (node (lf 972878684850667656) (lf 128655075131446) (lf 972878684850667656) (lf 972878684850667656)) (lf 31339772813337) (lf 119311441748119) (lf 3490067)) (node (node (lf 319523) (lf 15436914790) (lf 319523) (lf 319523)) (lf 12685107357) (lf 6376087631) (lf 3490127))) (node (node (node (lf 7453250302387237781643) (lf 9663963152) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315365933) (lf 129207314784459) (lf 15906726061)) (node (node (lf 117108257235091) (lf 14362001438) (lf 117108257235091) (lf 117108257235091)) (lf 100617462112403) (lf 63227757764691) (lf 13872528070710125199448)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 66526426882073) (lf 3309863)) (node (lf 1876141) (lf 12953551024) (lf 1089997568963535010) (lf 3539291)))) (node (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 56630687948871) (lf 15504007335)) (node (node (lf 81605370651179753903570950) (lf 10939990040) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 11879702695) (lf 15906480331) (lf 13577380161132188991536)) (node (node (lf 84023517438318590189256710) (lf 14362632278) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416622771) (lf 1089990970819895442) (lf 134156258083004)) (node (node (lf 990878240020267148) (lf 126457662455886) (lf 990878240020267148) (lf 990878240020267148)) (lf 1414163272303001626) (lf 12765570287405265141786) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3359091) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 1646665) (lf 136905372803273)) (node (node (lf 114908697043081) (lf 136349643374616) (lf 114908697043081) (lf 114908697043081)) (lf 106114751783081) (lf 14027448523) (lf 1666395641519816786)) (node (node (lf 119307280507029) (lf 117659421818926) (lf 119307280507029) (lf 119307280507029)) (lf 1396146124410372118) (lf 14832803989) (lf 3293443)) (node (node (lf 4362330129) (lf 126458467762266) (lf 4362330129) (lf 4362330129)) (lf 33539064504349) (lf 121510733455517) (lf 3260741))) (node (node (node (lf 2885902347) (lf 3219847) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 1663051) (lf 15906726059)) (node (node (lf 10134659219) (lf 128653330300956) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 62128917192721) (lf 13724918087123332661300)) (node (node (lf 50029859676187) (lf 113262180548666) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136297) (lf 972895731106496662) (lf 3408159)) (node (node (lf 1368227) (lf 16108003440) (lf 1368227) (lf 1368227)) (lf 12953559213) (lf 6375989279) (lf 3293523))) (node (node (node (lf 112710479093899) (lf 102264245534736) (lf 112710479093899) (lf 112710479093899)) (lf 15906218155) (lf 120410416439435) (lf 8855504637150434525356)) (node (node (lf 954862087519248530) (lf 1875998) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602810945683) (lf 50033618214931) (lf 136905641238745)) (node (node (lf 120409073885339) (lf 15369502784) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 103971162662587912732344344) (lf 3440943)) (node (lf 30239724216359) (lf 614467) (lf 860261) (lf 3318163)))) (node (node (node (node (lf 2617368583) (lf 3457387) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 98530627489893313900199942) (lf 66528037642343)) (node (node (lf 96216999387271) (lf 105563317338136) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622125) (lf 14027432077) (lf 16175177937)) (node (node (lf 118207768879239) (lf 1335397) (lf 118207768879239) (lf 118207768879239)) (lf 12685090997) (lf 7852433491) (lf 8658034801)) (node (node (lf 2080595991) (lf 119861129461846) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 120410684874907) (lf 3522875))) (node (node (node (lf 92919001325703) (lf 3506547) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 5973352521) (lf 8855486620552901755048)) (node (node (lf 7674638247921714299016) (lf 95667980976156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 13893165199) (lf 134706483716307)) (node (node (lf 101715094446217) (lf 102266795671606) (lf 101715094446217) (lf 101715094446217)) (lf 828762948696850582) (lf 48934106587207) (lf 3449251)) (node (node (lf 6509797401) (lf 827488) (lf 6509797401) (lf 6509797401)) (lf 106115557187765) (lf 14832803997) (lf 3211591))) (node (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (lf 8633859947400709554314) (lf 58829979639883) (lf 1062978719843958954)) (node (node (lf 12013723795) (lf 286750) (lf 12013723795) (lf 12013723795)) (lf 63225475784723) (lf 132505178595473) (lf 16443662549)) (node (node (lf 32437673615379) (lf 12483076154) (lf 32437673615379) (lf 32437673615379)) (lf 94298575369917379513745432) (lf 118211594469526) (lf 3178789)) (node (node (lf 10773348927599370633250) (lf 128658296356966) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1581121) (lf 106390194929471084095537232) (lf 3473751))) (node (node (node (lf 918828891648401546) (lf 119856431841296) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992653) (lf 1053955576194228362) (lf 1974447)) (node (node (lf 30238650343447) (lf 16241279006) (lf 30238650343447) (lf 30238650343447)) (lf 133603213598867) (lf 102158438020455122562727954) (lf 136905573990584)) (node (node (lf 981886983818403978) (lf 133053792796736) (lf 981886983818403978) (lf 981886983818403978)) (lf 136902151184537) (lf 119311441666201) (lf 3244337)) (node (lf 56628540203047) (lf 11953940565911115726914) (lf 1908965) (lf 3514795)))) (node (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 127008023060679) (lf 66527500754985)) (node (node (lf 783705509597364358) (lf 119856968712216) (lf 783705509597364358) (lf 783705509597364358)) (lf 35737416622097) (lf 1695823) (lf 132507057856689)) (node (node (lf 819738705199775878) (lf 15704342563) (lf 819738705199775878) (lf 819738705199775878)) (lf 16443154581) (lf 14564368595) (lf 8657969217)) (node (node (lf 10551960965571011592206) (lf 126458199326806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 103366643826842) (lf 120410617757850) (lf 3309885))) (node (node (node (lf 110512261177481) (lf 3309941) (lf 110512261177481) (lf 110512261177481)) (lf 58827831877675) (lf 15638012103) (lf 59930565173291)) (node (node (lf 1204243) (lf 10469531676) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 62127843434573) (lf 134156727894194)) (node (node (lf 828746454143238280) (lf 117659958689846) (lf 828746454143238280) (lf 828746454143238280)) (lf 101167352037526) (lf 12617996333166656897046) (lf 3383707)) (node (node (lf 6509764625) (lf 16107044960) (lf 6509764625) (lf 6509764625)) (lf 103916399665309) (lf 6510338135) (lf 3342667))) (node (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 99739700883462732043010058) (lf 13429720636300764741676)) (node (node (lf 14161436819) (lf 12482723870) (lf 14161436819) (lf 14161436819)) (lf 63225878437907) (lf 1080978823360118928) (lf 9150688575524852891828)) (node (node (lf 50031738740763) (lf 131953878499386) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297269) (lf 53332287348809) (lf 3309861)) (node (node (lf 1417385) (lf 136355146301546) (lf 1417385) (lf 1417385)) (lf 11806492703664571351088) (lf 106994141352965631956762658) (lf 3391835))) (node (node (node (lf 43433863553039) (lf 126453501706256) (lf 43433863553039) (lf 43433863553039)) (lf 1433647) (lf 5436448843) (lf 1892559)) (node (node (lf 30238650327059) (lf 12482723875) (lf 30238650327059) (lf 30238650327059)) (lf 8929061900174174208146) (lf 133605361361107) (lf 16443613405)) (node (node (lf 6241361947) (lf 786499) (lf 6241361947) (lf 6241361947)) (lf 9150418326558640242840) (lf 1117012018962530504) (lf 3408183)) (node (lf 88859811120682653817520134) (lf 1745101) (lf 57731273482311) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24c24f2c5010a99 0x197a4f3c8790546 0x170425249e98be2 0xfcc30149eb898a) (w 0x73430249ed87da 0x110c20249ef838e 0x27ce42a880093e3 0x270a4fac8490edd)) (q (w 0x22aa4fbc9bb0c2e 0x27e64f189bf0ada 0x1e924fdc0d5073d 0x212442347a58e7a) (w 0x27fe0af895493fb 0x1012500c4430b05 0x21543b54a038aee 0x211c42487f28ed7))) (q (q (w 0x211e30b86e68fe7 0x28164d7815f12b5 0x281e39f88530e29 0x214a504c8551089) (w 0x1c543f88a0b90aa 0x283e4f98844941b 0x284647a84cf10c9 0x1824509c739100d)) (q (w 0x282e5058844942b 0x28664238a178e2a 0x1662504ca090ef9 0xd0c19d4a1b88da) (w 0x287e2808598943b 0x2092510c48b13e1 0x214e4298a2390aa 0x289626984d50809)))) (q (q (q (w 0x1d523f9c7f30dd5 0x210c40f47558e7a 0x197e1fb865f0f5a 0xcfa513c1f70509) (w 0x2092514c1150416 0xbcc1ce476b8ed6 0x28b642e87149457 0x28be38a873d10bd)) (q (w 0x265a518c1170aa9 0x26a2519c5bd0b7e 0x28ce51989990b8a 0x28d62de85c311d1) (w 0x28d44d485c911d5 0x28de1218286946b 0x21e251cc8db11be 0x4251dc1b3035e))) (q (q (w 0x1de251ec1d305ee 0x75c1708757109a 0x1de61a6832885c3 0x28fe21d84430aa9) (w 0xbe2400ca231001 0x9bc3844a41861e 0xf440c94a4384d6 0x291e42187ac948b)) (q (w 0x1b02524c5790df5 0xdb40f54a4b8da2 0xf441e3894c949b 0x29461e3839e949f) (w 0x4fa529c3730291 0xf444704a5586ce 0x1fd63fb87f494af 0xcba3e2c82b0f89))))) (q (q (q (q (w 0xb041f44a598716 0x23ac39088e094b7 0x225c39088a094bb 0x1f1e3fb87c694bf) (w 0x1cdc3c04a618ee6 0x1e5639d879494c7 0x1f92532c8510f1d 0xf1c4aa47958f2a)) (q (w 0x2534390895494cf 0x26a4390896894d3 0x2446488801094d7 0x42482c9050021) (w 0x24040084a6d922a 0x216642c87149203 0xf9a517ca2f0f0d 0x29be1e7870d04ea))) (q (q (w 0x1672526c3731499 0x280a538c5b108c6 0x1ce43b84a038ae6 0x29d61a1832c94e7) (w 0x5d60bb800b02e9 0x5de4b286831255 0x246620289190021 0xcb253bc8550ef9)) (q (w 0x17ec3834a799412 0x21243ea4a7b8bf2 0x1d4653187508fab 0x29f6349873d1059) (w 0x4253fc76f0511 0x20ac42d48fd91fa 0xa243b8c7150ee2 0x2a0e39e87749503)))) (q (q (q (w 0xf9a542c7d50f85 0x2a261e78a878556 0x1012545c20d0681 0x1cec3a94a8d8b62) (w 0x25ac1a689c28e77 0xaac0f547539286 0xb8c396877a951f 0x243c0f542e38eba)) (q (w 0x1ea41fb472d933a 0x7440e9839c8ef7 0x17e42fd8708921f 0x243e4878a4d1523) (w 0x1d82526c3cf07cd 0x1bda399c1d70e66 0x16fc47547618da2 0xabc54745bf8b9a))) (q (q (w 0x2a4e2fd86be951f 0xef41cf4a958bea 0xe7c030839c952f 0x2a6e532877e9533) (w 0x1afa54ec32f071e 0x21443ef4a9f8da2 0x1bca3e9c7d31543 0x1c7c4bc4aa38da2)) (q (w 0x1c6447c4aa58e2e 0x1c744e14aa791d6 0x1c644bc4aa98e2e 0x1c6c4e14aab92d6) (w 0x252a555caab0e42 0x2932556c9430e32 0x26e449881eb151e 0x284c3eb4a4d922a)))))) (q (q (q (q (q (w 0x27d64fa8780951f 0xf3c557c2bb07cd 0x1f0e42487c29563 0x25da559c46f0b31) (w 0x181a55ac96909da 0x20043494ab78c2e 0x23ee47d80109573 0x344297818501dd)) (q (w 0x242e4858010830b 0x16fc4cc85c311cd 0x26ec2e188f08b7f 0x2af62ed88f29577) (w 0x176c4de4abf91ee 0x2afc2e189c11583 0x23bc2e189b89587 0x24542e188d8958b))) (q (q (w 0x2b1e2d9818e922b 0x2b264dd871913b5 0x2b2e2fa85fb0d79 0x2b362b984fd0aa1) (w 0x2332108c1cf0421 0x2b3e4ad88f1029a 0x278a42ec7f710b9 0x2aa655489bf0e32)) (q (w 0x2b461db82e50739 0x2b4e2fb85fb0de9 0x2b561fe84030afd 0x2b5e08882f10675) (w 0x2042414c7391051 0x90c1c8481190aa 0x77c0f2837e95b3 0x2b76424883295b7)))) (q (q (q (w 0x2b7e02b805d0165 0x153a417c855105d 0x1094018485589f2 0x20c4428877e95c3) (w 0x2b96119844c95c7 0x2b9e1878317073d 0x1c8a574c9f50515 0xc3ab8aeb909a)) (q (w 0x8f41228aed83ae 0x2bc62b686ea95df 0x2112579c8511061 0x90c1454af5905e) (w 0x2be6224804295ef 0xa57dc44f0c85 0x1db2391c7250e46 0x2bf63c7872590a2))) (q (q (w 0x2bfe4b082431269 0xe4a580c4070a9d 0x1cf43cb4b0385b6 0x1e5e1a88af08e7b) (w 0x179a578c1f70c11 0x1e0a2f3c1d50bea 0xa8c3494b058e72 0x2c263898b07899e)) (q (w 0x1f02585c6170dd9 0x170c47247c19446 0x173c4754a238b82 0x11b4511ca231316) (w 0x1b1c3834b0d946a 0x2c4616d8954961f 0x2c4e36383a70e15 0x1c1a54dca9b0651))))) (q (q (q (q (w 0x170c4504b158cc6 0xd344704b179116 0x250c2e188dc9633 0x2a362d68a8c9637) (w 0x24540084b1d8b32 0x2c7e29486de922b 0x153e50181130a9d 0x1c2a590c6150899)) (q (w 0x1c944184b23862a 0x1abc32c8b0e9063 0x2c9e2c983a0964b 0x2ca649885c311b5) (w 0x2a32595c07d10f1 0x170c4794b2d8836 0x20ac40b4b2f937a 0x201a599c7931663))) (q (q (w 0xb6c1c74b05960a 0x2cde1218646966b 0x1dfc59cc8511025 0x196436387089677) (w 0x2ccc3224b3d874e 0xd841f14b338722 0x1a86350866e967f 0x1cd41d3878f0721)) (q (w 0x1e3e32c870c8e6b 0x20ce41988491029 0xe325a0c6af0c86 0x1c944094b438e7a) (w 0x204e0fb83288e4b 0x1f2a5a2c52d0e19 0x185430147cb909a 0x1eee42687ba968f)))) (q (q (q (w 0x1a425a4c3bd0e15 0x1c4c5854b4b852a 0x2d36280859e9617 0x1012424c8491009) (w 0x28fc2a88b4f8a4e 0xbc25c4b518926 0x18fc3474b53804e 0x155a31fc2850c0a)) (q (w 0xb3c1a04b55884a 0x2d660ef838096af 0xb2a5adc5210809 0x25ca165c2cd03be) (w 0x190a166c9710bb6 0x2c141964b25964a 0x185437d4b5d8c0e 0x1dbc403863e96bf))) (q (q (w 0x1cfc39b8739104a 0xcb43be87810f06 0x7dc38983510c2e 0xdee187837a8c7f) (w 0x1bcc37b82330c6d 0x18fe151863e8e6f 0xa1a39ccb310c8d 0x29f43ba473f94e6)) (q (w 0x1df611282108eeb 0x201e1a087818676 0x223c0084a7d81b6 0xfa418b83e6911f) (w 0xc57587a896c3 0xc441f247a987ee 0x1792575ca4105f2 0x2bb25b1c6810cfa))))))) (q (q (q (q (q (q (w 0x18125b2c2d105b2 0x2ae630b81f71572 0x2d9e03683cd0319 0x4255cc7131571) (w 0x8ac1bf41d983b2 0x10121bfc3e707ca 0x176435f4b69888a 0x2db6179834096d7)) (q (w 0xe825b7c2f30749 0x9c41f24b718772 0x14a43834b7387d2 0x2dde31a86f296eb) (w 0x10122f2c5f50bc9 0x154201fc1e3007e 0x119c2ce4b798a02 0x280c5184b7b8b62))) (q (q (w 0x2df629686bc9463 0x2dfe31a85750de5 0x2e0637982330ded 0x166a171c2e303ad) (w 0x1b125c1c59f091a 0xb9c19d4b8585e6 0x1d3e428874e970f 0x214638a8a0b0dd5)) (q (w 0x1624505caa110ad 0x11643d44b898e2a 0x18c23b4b8b88a2 0x1b7a5c6c59b0b32) (w 0x1ad25c7c3150d76 0x1f7a5c8c6490716 0x291c3e4474f8e9e 0x1ea2268c4d107ee)))) (q (q (q (w 0x16323e4c4ef09ca 0x1f8a3efc457029e 0xe7240bc8171056 0x112415c315063a) (w 0x7605e80b9003a 0x1afa022c4230aad 0xb3c3604a4785e6 0x28be517832a9727)) (q (w 0xf925c9c6c71725 0x13143464b9587a2 0x2e661298b6e972f 0x1f625cdc2230421) (w 0x150442ec71510ba 0x215e42b8714973b 0x8145cfc367067d 0x2e8e1dd83e49743))) (q (q (w 0x4fa3d9c7b307ed 0x1fdc3ec4ba58066 0x2e760848b9c8fb3 0xe4c5d3c73d10bd) (w 0x1e9c3c34ba98e2a 0x153401685508f0f 0x2eae1a183e88f4f 0xf8a5d6c23307d1)) (q (w 0x1e1c1974baf8582 0x1e9c215854c9763 0x2ed626286909767 0xce419d802b0421) (w 0x2ee60af8ba8976f 0x1c525ddc5590bad 0xf9c495485390a6 0x185c3014bbd8366))))) (q (q (q (q (w 0x2f061b08338977f 0xcfa3d6c7ad07ed 0x1b4435e4bc386ca 0x283650685d6978b) (w 0xe4a5e3c6d10e0d 0x8a431b4bc982be 0x2f2e2ec86028453 0xfda5e6c15f0b19)) (q (w 0x99432f47b18f62 0x182410d8628979f 0x15ec37b4bd18c06 0x1f963fb87e497a7) (w 0x1c525eac1710b3d 0x4241954ba7974e 0x14ce075853297af 0x20125d3cba7071d))) (q (q (w 0x282c2c547c38f86 0xeec1cf48058e2a 0x2f6611983e29417 0x27aa5edc40f0949) (w 0x108c2a64bdd881e 0x2f861b286f697bf 0xbfa2f2c1d50bc9 0x17ec36f42ff83a6)) (q (w 0x17a60ea85e88dbf 0x95217ec1d305f9 0x74412c425583a2 0x95e0e8825684b3) (w 0xbea109c1cf0425 0x74c17c42fb83a6 0x19be2fc866e85f3 0x18ea31bc5f70c6d)))) (q (q (q (w 0x17dc31c463b8bee 0x29060e98a408c73 0x2d8a58fc5fb163d 0x17ec5c74b6383aa) (w 0x211e38b8846971f 0x1b32312c5ef0c49 0xfbc23046cd8be6 0x117e1f7845e88c3)) (q (w 0x189a123c1c9048d 0x17bc31446278bde 0x1b3e2f986ce8c53 0x13da330c5f10cc1) (w 0xfc427944f787e2 0x13d61f884f489e7 0x7f20ffc1c703fd 0xfb420c41fd838e))) (q (q (w 0x105e1f684168833 0x17722efc1cd0bbd 0x7342f045dd839a 0x2b360898acc8bc3) (w 0x1a823cbc7190f2d 0x4545d046a18bf2 0x243e1de890e9743 0xb82575c1d315d5)) (q (w 0x72457742e18396 0x2e2e1f78b8a95df 0xa3e4c3f10f91 0x1cc4001472f8e5e) (w 0x1c9e39380028e63 0xa394c7290005 0x1d1c06640038e56 0x1cae3ab81d6819b)))))) (q (q (q (q (q (w 0x75a3a3c75903ad 0x1d740eb47578eb6 0x75e3af81d68eb3 0xfda3adc7ab07ed) (w 0x217c38a43f78f5e 0x1c5642d87148ebb 0x1fe2066c7f70199 0x21343da475f909a)) (q (w 0x1d8e42687628f57 0x1d1a393c84f0e4d 0x213c3ad4747909e 0x1ebe421883a8eb7) (w 0x1d5a394c8430e51 0x210c3d647579086 0x1ed641187fa8f5b 0x1d62001c8230005))) (q (q (w 0x208c1fb47599046 0x1d2e3f7874a87ef 0x1cba3e7c7ef0f9d 0x1fbc3d8472f8fde) (w 0x1d163d087448f63 0x42398c7a10e61 0x77400841cf839e 0x7560ea801083bb)) (q (w 0x420e2c1c50021 0x74c00841d183a2 0x76e0ed801083a7 0x423d0c9070021) (w 0x236400847ef922e 0x1fe648e80108fef 0x423fdc9270021 0x22d40084823924a)))) (q (q (q (w 0x210e49480109077 0x42426c9210021 0x240f5401190d2 0x3600681ea8013) (w 0x177a007c00f03d5 0xfcc2ee41eb87e6 0x177e1f985e08bbb 0x17720f5c5ed03d5)) (q (w 0x17b42ef45dd8bda 0x17862fa85e88bbf 0x2e3a2f4c5f516c5 0x1254350484f8a46) (w 0x216e2e68b9c8d43 0x217e2b2855d0f61 0x163c2a1819d0955 0x1c5455087d50f8a))) (q (q (w 0x2f6a434c85710b2 0xccc52048b588ae 0x241e010821091b3 0x245e006800903a5) (w 0xd0248ec06104ad 0x364403477d8efa 0x1840b94921800e 0x9ac12b4925873e)) (q (w 0x24a61d28927873e 0x12aa5b1c7870655 0x14845be4b8f950a 0x1afc29186c496fb) (w 0x1c2c13c866e973b 0x2f8e1e683e697b7 0x142a5f2caa110ad 0x37c2854be781b2))))) (q (q (q (q (w 0x7ac39887fe97d3 0x2fb602e825697d7 0x34007800911f5 0x2dae1678b6a91f7) (w 0x27a5f7c3bd0e19 0x4642a8409f80b6 0x2fce111833897e3 0x2fd60a584e30b35)) (q (w 0x249e179892716dd 0x2eaa5fbc34307c9 0x19645a54bab852a 0x2fe6291870a9697) (w 0xf8a5fdc3c70e15 0x10245c54bfd8686 0x1b1c3574bff8822 0x20363d8880c9803))) (q (q (w 0x1f5a601c731101d 0x176c29e86431662 0x1f5e2768457081e 0x1b8c1f482950d25) (w 0x9c416446e38686 0x1bb2602c3e907ca 0x1b9c41288450dc6 0xee41f346e3908a)) (q (w 0x2f6c3834c078576 0x1672604c6db17b7 0x1b6c3834c0b8296 0x248606f8920981b) (w 0x1b7a607c31d0e19 0xd8c1f24c11863a 0x305614a83e69827 0x1c3260bc0290aad)))) (q (q (q (w 0x23ea608c7071822 0x115c2c448fb9266 0x2e2622b8b889267 0x1892506c4c51419) (w 0x16e420246258442 0x13ec2994c198b6e 0x1ccc4104c1b8dae 0x2e7e1038b9e983b)) (q (w 0x30445bac52716e9 0x101c271854c983f 0x308e1e883e69843 0x15542a680d90a1d) (w 0x309e16283e6984b 0xf444954c2987a2 0x30b61b688fa9857 0x7ac27a87cf0ff9))) (q (q (w 0x150400a84aa89eb 0xc2c3664c2f8822 0x13ec35e4c318dda 0x30c43734c338dae) (w 0x30d61e883ea9863 0x1afa61bc1190aa9 0x30ee1748c398db2 0x30f624284810949)) (q (w 0x1baa61fc48f08ed 0x16a2312c6e70c4a 0x322d4c7ad0fd6 0x124405a4c418792) (w 0x1a4c2448bce9887 0x1552622c6170d1a 0x12043214c47880e 0x107c2a644898912)))))))) (q (q (q (q (q (q (q (w 0x312e48783e49893 0xef41d04c4d877a 0x31460b7839e989f 0xe941d0831105f9) (w 0x3156167832a98a7 0x315e36c82ed0d7d 0x94c62cc16b0741 0x167406e850c98b7)) (q (w 0x317e34586e898bb 0x2472630c40f0a79 0xe82631c39f04d2 0x3092632c3b9049a) (w 0x1672633c3fb083e 0x143400580dd08ee 0xbcc19c4477971a 0x52406780ee98d3))) (q (q (w 0x1ccc42040cf828e 0x16cc2d7840498d7 0x31b61b283e28b5f 0x2c92637c6690e0d) (w 0x166c2ce84e3089e 0xcfc18782fe964b 0x156437b4c718682 0x15c42024c738686)) (q (w 0x18412a4c758aea 0x15f42bd840484ab 0x31de1bb83e88af7 0x27c6293849313e1) (w 0xf9262ecc5d0b31 0x1bea63cc3d106ee 0x5a42cd4c7b86ee 0x31fe14a83e898fb)))) (q (q (q (w 0x1c321f5c37707d5 0xd7c37a4c8187a2 0xf043854c838dba 0x195a643c6dd190b) (w 0x2dec332870d0732 0x36c17e439988ce 0x179a644c39d0742 0x2b743574c8b8cf2)) (q (w 0xda437d4c8d90b2 0x324601d8146991f 0x3182649c44f0cad 0x325642e8c6189da) (w 0x1a8a64bca8d178d 0x9e43854c99857a 0x327633985e49937 0x327e24c848f0b31))) (q (q (w 0x31d464f85b1178d 0x124c2024ca18a02 0x3296179839e9947 0x2ca653c85d0a79) (w 0xf1c2dd4ca980e2 0x32ae3688bc70e12 0x2f1a656c66b0e11 0x1afa657c4050cd2)) (q (w 0xf8a5f4c6bd17d2 0xbcc5db4cb18772 0x32d611786369967 0x106265bc46318b9) (w 0x1b6c39b43f587ea 0x1eec230441987f6 0x199c38444618ef6 0x302660484048f77))))) (q (q (q (q (w 0x1bca65bc3ff196d 0x30342024cb98dfe 0x16bc2ce4c0d951a 0xfec20d8c249977) (w 0x32fe427870e997b 0x1662660c0e701c1 0x1d6c3db4cc3895a 0x331e1fd85ba998b)) (q (w 0xa9615282a70e65 0xa9e30f81f30c09 0x22da30fc3bd0739 0xc0c17048b79856) (w 0x30ae1b283e48607 0xf941f382b9121d 0x1542665c3bd1993 0x15fa666c5050236))) (q (q (w 0x15fa667c3f907fe 0xc4417c4cd1888e 0x33563a7819e99a7 0x1bb25adc48d16b5) (w 0xae46164a17942e 0x22445de83e5057e 0x24ac0d8886b035a 0x18ac379486b8366)) (q (w 0x30b63d8883e977b 0x6cc0d388b710d5 0x31f2435c93111b6 0x147c28748b78a0e) (w 0x37406a804498fb 0x18b41b486f499af 0x336e1ff866e99b3 0xf9266ec4ed0a7d)))) (q (q (q (w 0x28f41cf4cdf86e6 0x1e563ca839099c3 0x1bca671c6dd0ded 0x1c22672c70713e2) (w 0x1cf41c84ce78db2 0x33ae28f8b8c99d3 0x1c22676c0df0a19 0xa541f14cef84ea)) (q (w 0x7b42ec860499e3 0x111c117863a99e7 0x33de248807699eb 0x1ba267cc1550b15) (w 0x3640e74cfb8ea6 0x10942aa4cfd8056 0x340612783a099ff 0x340e0ab815b0e61))) (q (q (w 0x341614b829b0e55 0x341e1d083110749 0x2514007800d11f9 0x342e0b783a09a13) (w 0x1af2684c0091a11 0xe82294c5290a3e 0x147c2854d0d878e 0x34461aa86ea9a1f)) (q (w 0x344e2ce80dd0b31 0x2f9a68ac3d30e15 0x2e3c6304be78a3e 0xbb41ce4b8f881e) (w 0x30b66168c309a2f 0x250a684c9451a11 0xfa268cc8dd035a 0x347615f8d1b86e6)))))) (q (q (q (q (q (w 0xf2468fc36d07c9 0x2f8e15c8be29a43 0x348e1e381670321 0x283e3768a0f0c0d) (w 0x34960c980d10329 0x2f411a844b0039 0xe8406d839c803b 0x64413b8076846b)) (q (w 0xdcc684444b831e 0x16c48a4d2786da 0x2c2c33a88f49a53 0x1964321881513fa) (w 0x156435285db183e 0x2c345978595089e 0x2c5c63a88f906a2 0x28d451184631406))) (q (q (w 0x34ae2e18ac50b7e 0x2d5442580f116c5 0x36c36389150f2e 0x23dc36286bd059e) (w 0x2c342fe85e51a56 0x23e41a8859708de 0x118c5018b1718ea 0x2b142df8a351446)) (q (w 0x19fc4784b638b86 0x170c5118b631a57 0x2d5e5ab8b1a96c7 0x2ca41218b030726) (w 0x288c33d8b2f0d06 0x6ee0dd88b09607 0x34be46f8d2d82de 0x140447b88eb1606)))) (q (q (q (w 0x52c2df8a3516aa 0x2c0e39e8a2310ca 0x7b414282431a5d 0x2cbc4758a831606) (w 0x21941518a350cf6 0x19d447a86831652 0x2c3c3574b039446 0x16745818d2f9072)) (q (w 0x2b144f884d3092a 0x23dc27184250aaa 0x2d54280867b1586 0x19fc55d85bf146a) (w 0x34b451c4b039446 0x2d5a696cd2f1506 0x20bc14486b503ee 0x2d5e41688251506))) (q (q (w 0x19645468d2d14e1 0x133c1518b570d22 0x2d4c03d809910ca 0x1c4c1fc8b030972) (w 0x138c21288eb158a 0x2ca433a88f511ee 0x19ec5618b2f0d06 0x16fc51a8b550a02)) (q (w 0x2c0e511867f1576 0x21941518b571611 0x12e45a9807b0132 0x280c47c8a010c2e) (w 0x2ca45618b0318ea 0x1a0c33d88f51576 0x23ac56286750cfe 0x13e427184250aaa))))) (q (q (q (q (w 0x288c5aa850111ee 0xe42500c5bf146a 0x34bc386873d074e 0x155c5a88cc29607) (w 0x101427c8b1c96a3 0x330e56285bf146a 0x2d8c48a811d1635 0x15344f8859b01aa)) (q (w 0x2d44661846f095a 0x101427c88eb1446 0x135451a85bf158a 0x2452256ca2309a6) (w 0x9425c4b5181aa 0x2c72661c42516aa 0x167a696ca35158a 0x155c25c809516a2))) (q (q (w 0x16fc6618d2d0836 0x34b62568a351446 0x20543858add1801 0x90c5998645074e) (w 0x127446f8b338cb2 0x138c0a5859302e2 0x2cbc561806b14e2 0x1a0c33d84051652)) (q (w 0x2b1404a84b90836 0x12b4511867f1576 0x34b428088f709f2 0x12e2600c5bf146a) (w 0x34b2697c4250132 0x34b62df8a350a06 0x34bc6968c011229 0x30062568a230b7e)))) (q (q (q (w 0x288a696ca8d0b35 0x29e45854d318cea 0x1a0c55d8b2903ee 0x34ce1a88a230cfe) (w 0x3c42ac8d3111ea 0x153463a88f90aae 0x288c60084630b7e 0x245269acac5146a)) (q (w 0x34de2df811b023a 0x2c5c69b8d351635 0x11bc2a685570aee 0x288c20d8a351802) (w 0x2bcc5924d358b7e 0x31d447c4d399672 0x34ee30a8617089a 0x2b8469ecd371635))) (q (q (w 0x34ec30281ed03ee 0x2ca45618d391006 0xd433f86831576 0x164448a88f70132) (w 0x34d428185970a02 0x12b42df8ac50836 0x288c51a846f08c6 0x23d46008b0d165e)) (q (w 0x2d8c69e44ad9a62 0x11bc2df854d0aae 0x2c2a570ca23146a 0x180c4f98845143a) (w 0x17946198ac30c2e 0x13e42a885590bfa 0x23c2585ca350b7e 0x23e458d8b0b0846))))))) (q (q (q (q (q (q (w 0x36c2a8857116c6 0x101c212891501aa 0x2a3427c859b15c2 0x16fc56284ad080a) (w 0x11bc2318b0d11d6 0x23d45118a351802 0x212430244ad9a62 0x330c04f4c01902a)) (q (w 0x16642cf89f10972 0x1be204fc54d0d06 0x19ec5114d358d8e 0x34f618a82fc9a77) (w 0x117c18387570f79 0x1ad40f8865b0cba 0xa1432286490d5e 0x20945418811105e))) (q (q (w 0x204632c8691105a 0x2c0a416c5b50375 0x5c446f82431022 0x11c416859d0296) (w 0x235c2c2849f0e26 0x140447b84e311da 0xcb2408c2a3099e 0x1b1c1a186af15c6)) (q (w 0x1812417c6f30df6 0x20bc30a8b091002 0x2c6c0fb863f11f2 0x4740788547162e) (w 0x204448a8a01022e 0x19d434188f51652 0x12b443288eb1446 0x23dc28184e3165e)))) (q (q (q (w 0x16fc51a85011586 0x6fc58b463f9a76 0x101448a841b1462 0x13e431f846308de) (w 0x288c2df8ac50a06 0x28d4256886511d6 0x10945a885508c7f 0x16642cd8ae116c6)) (q (w 0x28d451185bf1566 0x36c58588f89003 0x34dc48a8c09080a 0x2c6c20384250836) (w 0x166c400846315c2 0x16fc5628ab30b32 0x34ec51a88eb1446 0x34c441688f50c7e))) (q (q (w 0x12b443288eb146a 0x2c72256ca231a56 0x2b142ab841b0966 0x18fe5118a350b7e) (w 0x20064e18d33162d 0x2c6c2ac8c751406 0x11bc2598d370a9a 0x16fc5628b830b3e)) (q (w 0x288c33a89bf146a 0x18fc07884ad0b86 0x20b604a89149023 0x27c404f84b91986) (w 0x288c2df8ac50a92 0x28d42ca863f01aa 0x2cb42a6409f9022 0x28d42df8ac5013e))))) (q (q (q (q (w 0x31d4400409f9446 0x2c6c3d381170ab2 0x166469b891508c6 0x204406a809f1566) (w 0x19d44df863f01e2 0x28d451185bf158a 0x307a04fc4ad0b86 0x2bd4357463f8cb2)) (q (w 0x2d5c3474801908e 0x2d4c697807b13ce 0x9e433784950972 0x20043638c110e16) (w 0x1c4c4e189f70c7e 0x170c4e084f909c6 0x151c2a28559095a 0x1a0c59485970d0e))) (q (q (w 0x27c280867b1586 0x19fc55d85bf146a 0x6a443c47139446 0x165c38384951a5e) (w 0x31d45118a35013e 0x2c5c25685c3158a 0x20062df87130af2 0x38c07982d70199)) (q (w 0x231c3d687570e52 0x255422f816f0f7a 0x19141218245047a 0x25fc2c2849f0c86) (w 0x27042718913136e 0x2ca40a584ad0b86 0x19ec5618b2f0d06 0x16fc51a809f0a02)))) (q (q (q (w 0x20dc511867f1576 0x231a066c8351662 0x28d40b780e38342 0x2552079c4ad0b86) (w 0x1c341d380f315b2 0x186c30c80cd0cb2 0x2aec0a584ad0b86 0x2cbc3418b290cfe)) (q (w 0x20e439e8a230cf6 0x7dc19f8b1a819b 0x284c066860503da 0x1b1c37886af106a) (w 0x151c4e084e31002 0x19ec56186831652 0x2aec51a809f0a02 0x11f40098a230cfe))) (q (q (w 0x12b42e18ac518ea 0x16fc3898579162e 0x1db439a870c819b 0x21e44f3807d050e) (w 0x90c202849509a6 0x5c425c89550886 0x2cbc066891500b6 0x2b14341867b1652)) (q (w 0x140c25685c31446 0x52c2df854509f2 0x33651a809f0b2e 0x3ce51a8b0d0b39) (w 0x288a389c7750511 0x12d42ce47358cfe 0x12d60668a351446 0xc432181ed1801)))))) (q (q (q (q (q (w 0x245422489f70c7e 0x118c237840518ea 0x2b0c25a859d089e 0x3cc59787351576) (w 0x170c5118ac5019a 0x13e42808503095a 0x16fc2a38545146a 0x34c44df40cd813e)) (q (w 0x33625685c3019a 0xe443228b3d0d5d 0x1db45328b3915e6 0x27042718243050e) (w 0x16fc51a809f0a02 0x270a079c4ad0b86 0x2c6c0fb8ab9105e 0x3cc4aa81711a6e))) (q (q (w 0x135443c89e700fa 0x270427184bb088a 0x170c51a809f0a02 0x3c40a58b29095a) (w 0x16fc511841b0aaa 0x12e40128d28896b 0x106c2aa84b50c7f 0x28d404f85031446)) (q (w 0x152c31f44b58b7e 0x28d404f85031446 0x2ccc4aa463f8b7e 0x245402a8171093a) (w 0x138c31f8555084a 0x52c59489c10a06 0x140456184b5080a 0x19fc55d867b165e)))) (q (q (q (w 0x1a0c2ce8675137e 0x27c27c80cd1446 0x170c5628a350b7e 0x68c463463f895a) (w 0x3cc4aa816f0e6b 0x134c43c89e700fa 0x2b0c25a84050c7e 0x2aec5948b2f0296)) (q (w 0x1a0c33d859d137e 0x288c56286750cfe 0x13e428084ad0b86 0x33451a85bf013e) (w 0x3cc2578a2281e7 0x181469c8802896b 0x2aec5948ac303ee 0x113433f86830c2a))) (q (q (w 0x34dc00f8b1b096a 0x101448a841b0aaa 0x118c2378597165e 0x2b1406680f3161a) (w 0x270427c85031446 0x16fc51a809f0a02 0x2552066c4ad0b86 0x26441640f3946e)) (q (w 0x28d404f85031446 0x68c43c44b58b7e 0x106c46384b9096a 0x170c5628a8d0b6a) (w 0x3342c88a23095a 0x12d62df8a35013e 0x135443c85b50e69 0x33425a8493080a))))) (q (q (q (q (w 0x2b1451a809f09f2 0x288c2df84ad0b86 0x154421e8d2c813f 0x31f42aa40cd8aae) (w 0x12d606b81d2895b 0x167c2ce85211945 0x1af418a82f88b7f 0x10f421545c38d8a)) (q (w 0x1b1231fc5570aa2 0xc5436247758a02 0x2bb2400c5010d7a 0xbe4362480384be) (w 0x1af2400c5011002 0x152c2cf48118e06 0x20de0e0889e905b 0x155248ac2431379))) (q (q (w 0x28062128b550a3e 0x192248ac91512a9 0x16d44634a238bb2 0x2a6e54d838e946b) (w 0xe841d283b705f9 0x2ae657e838c9567 0xcea55dc2db1201 0x8440f0822505fe)) (q (w 0x7c45764ac398e2 0x12642dd4ac583f2 0x1aca56cc70b0e12 0x2b4c4ea4ae185b6) (w 0xfb4662841695c7 0x2bf657986b295eb 0xca2581ca830509 0x17b45764b0985b6)))) (q (q (q (w 0x10fc2aa4b0b87e6 0x7dc2ee4b0d888e 0x2c6e1888b22962f 0x311a55ccab90515) (w 0x16d42ce4b238ab2 0x1434290859c9653 0x159c6884b2d97aa 0x2cce290850c965f)) (q (w 0x34b259ec1f71375 0x2d461fd85ad17f2 0x291a5a9c43d0859 0xe5417c4b558da2) (w 0x1c2424683110cae 0x195a5abc6650e0e 0x1c1c3848591072a 0x2c9e3828b2696c7))) (q (q (w 0x1c2c5eac3970b39 0x2d8c326864f164e 0x111c5f486f51482 0x37c5ab840518ea) (w 0x14a436886bf0d7a 0xbe45b18caa8c9b 0x14a432681e90bf2 0x1afc35e80df16ae)) (q (w 0xf14384464d8da2 0xc3c2fb89170cce 0x1bdc5c086f31482 0x1afc35e80df0c9a) (w 0x234432464d8da2 0x1f44394b2780fe 0x12a2593cb2711ca 0x2cf44a14b57881e))))))))) (q (q (q (q (q (q (q (q (w 0x2d8e084853e967b 0x21c25fcc0730179 0x30064b588e10362 0x1bd2409c81310d5) (w 0x28ec6004c1f8456 0x13142534c47817a 0x131415089649987 0x22c2662c68d0d1e)) (q (w 0x1c745cb4d11837a 0x2d0e5a1875c972f 0x34a64b2808d11c1 0x274c00680090ff5) (w 0xabc15589169a57 0x3400489009a63 0x1a041094d3392b2 0x23bc00642138526))) (q (q (w 0x34e647780089a6f 0x34de69c8d370fed 0x143a699c00f1a65 0x34da69cc5930a42) (w 0x1b7a69bc8ef001e 0x34ee38687090a5a 0x24006800f1209 0x109c0184d3f92de)) (q (w 0x25c42078966884f 0x350e18b839c9a83 0x142a6a2c3c51911 0x2d1436f4d478a42) (w 0x352601c8140968b 0x95c24c86770cdd 0x290e521870b0e12 0x9bc337867704ad)))) (q (q (q (w 0x290c1ff852d0e1a 0x326e64d87069a97 0x178630986790bc1 0xa4a6a1c30f1a85) (w 0x264a6a6c22b044a 0xd026a7c4c7099e 0x17a435f4d51839e 0x355658686389aa7)) (q (w 0x7aa6abc6810c7d 0x115c2524d598ffe 0x3576282863e9ab7 0x226afc20b0681) (w 0xe7a6b0c36f06ea 0x92c1d04d6385fa 0x358e5738d629acb 0x1c2264ec6711939))) (q (q (w 0x35a61378d678da2 0x2cc05d849700f1 0x35b61de83e69ad7 0x1f226b7c3b707c9) (w 0x19ba6b8c45908a2 0x1c241288d738932 0xc6c6a18d758e16 0x35e61ba83e89aef)) (q (w 0x35ce3848d730e15 0x35de1db8d7707c9 0x35ee2a887a7023d 0x35f604b80930fed) (w 0xac410180970525 0x328e2968ca29aff 0x8a26c0c3c50739 0x8a637a86f7088e))))) (q (q (q (q (w 0x360e238816d0b39 0x137e26f83f909c1 0x1fda270c09f140d 0x1a3a6c2c0950132) (w 0x36261508d878c2e 0x362e15e82c31a6d 0x12926c6c03d0281 0x342a6c7c53d150a)) (q (w 0xef41f14d0b878e 0x198c6078b149b23 0x1c24651870c981f 0x364e0e188e09947) (w 0x6e645881b910c9 0x18e635186730c71 0x365636e83c10e11 0xdbc6cbc1bd11c1))) (q (q (w 0x16142dd85270dee 0x24745734d9982f6 0x366e33b86f51a86 0x23a44588d9911d5) (w 0x366c3178a8d1832 0x321c24c86dd11de 0x23826cccd950cc6 0x36764458d9b8382)) (q (w 0x36726cfc1c11115 0x1bec6d0c37506f2 0x23aa6d1c8eb0c62 0x364c4324da59b42) (w 0x1a8c6c582c11b27 0x27c46d286f50dfe 0x23ac31888ef1b46 0x36a61ba8d909b4f)))) (q (q (q (w 0x36863188da10de9 0x23bc334857b1b3d 0x1c341e38d109b57 0x1f5c4744d119b56) (w 0x19d447888e508ee 0x23cc47b85590ce6 0x369c6884dab91ce 0x23841608d909a23)) (q (w 0x23ac6d086f11a22 0x222c0e088ea9a23 0x369437d4da191c2 0x366469b86311a22) (w 0xdbc1b88da09a23 0x34dc36e86f71b33 0x6d44704da19b46 0x1c2c1e983cb1162))) (q (q (w 0x1c1c334857b1116 0x365a6d1c6ef11de 0x101433487090796 0x368c60c85271162) (w 0x18bc3778d3711d6 0x365e6d088ef0c62 0x366636e8d990de9 0x365c6cc8da71a6d)) (q (w 0x1bd41ba8d9a9b33 0x19a42bd888b11d6 0x36aa6cdc8ef0e0e 0x1a8c32c866918ea) (w 0x368e04f867111de 0xb3c16d833911b9 0xa1c3b68a65071a 0x88c3868b27074e)))))) (q (q (q (q (q (w 0x368c14a86991b16 0x19dc33a88db0486 0x1b6c46f867111e6 0x366c36888f70de2) (w 0x368e0e188ea9b37 0x2e3a6d2c3750de9 0x239c62e88e908ae 0x6fc4454da791ee)) (q (w 0x2c9c6d38579037f 0x288420284d910ca 0x23cc47588f1178e 0x2dd446d88e5013e) (w 0x19d433886730d2e 0x34dc6cd84430cee 0x36842ac8d1111de 0x1bd2688cd991b2e))) (q (q (w 0x344436e870b062e 0x23a2688cd971b32 0x115c2c64d9788ae 0x366e26d84049b33) (w 0x10aa6d0c16f0b35 0x369e2878c25000e 0x19126d5c4470c75 0x29841444dad8486)) (q (w 0x36c603181789b5f 0x1c4660c83d50e21 0x18da6d9c3650671 0x1c526dac6750cfe) (w 0x228250ac5db142a 0x270a6dbc5610ace 0x36e66db88af0ac6 0x36ee4cc856d1139)))) (q (q (q (w 0xfa26dec56d1115 0x37061578dbf86c2 0xc5435d80df05fd 0x36e46dd89a69b87) (w 0x371618a83389b73 0x2eca6e3c0dd0aa1 0x1b126e4c54d087e 0xf3c1f14dcb8bca)) (q (w 0x35c17f4dcd8556 0x25e26e7c33f0672 0xf2469b4dd18ac2 0xaec69b4dd3879a) (w 0xdbc69b4dd58582 0x3c4264dd786ea 0xdbc4e58d61001a 0xbac1cf4d6186ea))) (q (q (w 0x10e22080429bb3 0x28ee51d8da310c9 0x20942d0878f0d21 0x368e2628a07141a) (w 0xdc46edc0e90291 0x9d43504ddd8af6 0x2f9e2a38be68d43 0x33da69cc0dd1a71)) (q (w 0xd8c6934cf780b2 0x300651d8c009a4f 0x2f326dbcdb71b75 0x3c48b4bcd8b92) (w 0x17362e68b62922f 0x357a5b1c5c519b9 0x171c3ef4cdd823a 0x306e2b98c1a8fbf))))) (q (q (q (q (w 0x318245ac5c71169 0x7345854c618b8e 0x357e38b8d889617 0x118220cc4030831) (w 0x171c64a446187de 0x2d462018b50992b 0x8a26bbc1e51aed 0x79c388422995a6)) (q (w 0x286638b8a188e23 0x30ba6c4c1e91bb9 0x1c745064c2f8b96 0x331638e8cc4941b) (w 0x363a562c1c71589 0x173c4344d8f8b96 0x1b8e38b86e28b9f 0x28a434c5c11b45))) (q (q (w 0x492050c0a1000a 0x306a051c123000e 0x15d465e41238b6e 0x306e2e08cc2824b) (w 0xe6265ec6831aad 0x170450643998b62 0x2e262e38b88941b 0x1f5a5c7c5cb171d)) (q (w 0x1c5c62247d78b96 0x21a638e8868988b 0x242661c26f0cdd 0x32c2048c7290e86) (w 0x165423c474395b6 0x25646994adb80c6 0x305e0128c169a67 0x18126abc3cb07c9)))) (q (q (q (w 0xf2c1f14da38bb6 0xd6c1f14dbb86b6 0x377e20786069bbb 0x8426f0c7ff0bbd) (w 0x15526f1c2ff000e 0x9419f4de58856 0x37a636886f49bcf 0x8a26f5c6d10451)) (q (w 0x37be19f8ded841a 0xd5a3e1c7c30951 0x1cb21abc7470f12 0x13144dd4789879e) (w 0x37ce1e58d369be3 0x373a6fac60f0d7d 0x10343e44df78446 0x21e4264898a9bf3))) (q (q (w 0xb9e17383388993 0x37ee37a83150675 0x23e26fecdd307c9 0x37fe30a86170dea) (w 0x24006800f1085 0x115c2c749d593aa 0x380e22b86489c03 0xe7a702c5230aa1)) (q (w 0x794568891d923a 0x84419b4ad1876e 0x2cfa19bc00701aa 0x46419d4b3f8582) (w 0x205e40b86489c0f 0x1aba704c66b0e19 0x2d146564e0b89da 0x88c6344cad8cd6))))))) (q (q (q (q (q (q (w 0xcc41ce4cb39966 0x752706c05b0526 0x17d4004800d001e 0x383e17289168beb) (w 0x34708c00f039d 0x38561558cb09c27 0x1e7270bc28d07c5 0xabc1f14e198eb2)) (q (w 0x18c0b94e1b86ea 0x1ba270ec2350742 0x140435e4e1f8c2e 0x388e28087a69c43) (w 0x34da712c16f0b39 0x138c5f84e27857e 0xe841e18e0e97e3 0x322c32b4e29874a))) (q (q (w 0xae415f8e0e9917 0x31a4015833a9c57 0x383c19d4e2d85e6 0x1fda717c02b040a) (w 0x38c601280d500b6 0x2d3a719c31b0d7d 0x10f62a88557087a 0x1b7a71ac5930a15)) (q (w 0x336e6b98d3b19b6 0x379a70ec5951c39 0x110c37d4de7804e 0x107425c4e37888a) (w 0x38ee178839c9c73 0x38f666d82751a75 0x1fda71fc2a310c9 0x46c19d4e4181aa)))) (q (q (q (w 0x391620788e49c87 0x17d2723c2db0655 0x369637a8da506de 0x39261af83690be9) (w 0x12aa725c3c1073d 0x223a726ca2d0f8e 0x24452800d001e 0x244264e4f914a)) (q (w 0x39464e5800f001a 0x742729c2490469 0x242a72ac00f0012 0x2634007800d0012) (w 0x263c0fb893c9217 0x39660a688c49caf 0x176c6d688330d61 0xa1272dc2db1067))) (q (q (w 0x1922418c6b11062 0x2cc414586090946 0xe343c98a731426 0x242c2ed81f70486) (w 0x19d447d87f91ca2 0xb6c33b86730ce2 0x34ac1de8d33074e 0x242fa8917153e)) (q (w 0x1b84571800f001a 0x39761f283cb079e 0x73c72e83391a11 0x3448b800f0012) (w 0xf2c1e786e115c6 0xb046bc4e5d87ca 0x115c4d44e5d9cba 0x57c72c4e5f9316))))) (q (q (q (q (w 0x36b459d83289cb3 0x19dc47d4b3b83ee 0xdd41b7866b11f7 0x176c59d4e619cba) (w 0x187c6994b3b85b6 0x398433987f91676 0x394454f87fb03a2 0x3448b800f0012)) (q (w 0x198c3358d090bea 0xdbc1a185f90cb2 0x1fee72e837506ca 0x18a424185171019) (w 0x1ad43588435043e 0xa1430286090c92 0x29cc2ed82431676 0x2bcc3c18b311426))) (q (q (w 0x7dc16d83290efe 0x1dfc3388d608eff 0x34ac30f8d33101b 0x1fbc3d087f9153e) (w 0x1b8434381d303a2 0x17d41b28d090686 0x1e8672e836f06ea 0x290454f880d1a55)) (q (w 0x1b843438383101b 0x17d41b28d090686 0x2cee72e836f06ea 0x25646b0c3bd0e11) (w 0x17ac4c089c71676 0xdbc3d080090bf6 0x1e863fd8e5d06ea 0x271c6b0880d1a65)))) (q (q (q (w 0x342fd85eb1302 0xd0c37086870f42 0x17d41b28d090ff6 0x1e8672e836f06ea) (w 0x1dfc2dd8e2113a5 0xf443388e510e0e 0x34241a186e10d0e 0x17ac20085f506ca)) (q (w 0x100c2c089c71302 0xddc1fe85f70de6 0x3c2fd8d611a66 0xdbc1ba87fb0f42) (w 0x3c2fd87091cba 0xdd41b787fb0f42 0xdbc47d86731cba 0x21aa200ce5d06ea))) (q (q (w 0x3dc44e44038cee 0x2ac420045eb8212 0x1e860fb8b5c8803 0x1fee49b8243128d) (w 0x34007800914d9 0x5540af88b0901b 0x224c07c893e91f7 0x3dc45340f98bd6)) (q (w 0x6b443c45eb83ee 0x3400841a98352 0x20364dc880c9303 0x3400780090ff1) (w 0x3c69549c7938e 0xa1c53084a69677 0x1964227864694c3 0x2c0e581875c96bb)))))) (q (q (q (q (q (w 0x252e4a581f713b5 0x2792066c5010199 0x2792684c43f088e 0x12aa4f2c43b0886) (w 0xcb2695c40f011a 0x12c4014e218212 0x2032401c289050a 0x1b1c5b54e5d8446)) (q (w 0x212437487790c0a 0x23aa3bcc9fd14c6 0x9345154b6b8356 0x2c1658286049cc3) (w 0x304731c2d9065d 0x86418581d69ccb 0x1b745554e678be6 0x39ae04f8a2c9cd3))) (q (q (w 0x2282736c08d1315 0x13b45704b6b96d6 0x17ec2fb86f295c3 0x251c0fb89d68bef) (w 0xb1a4ebc289146e 0x1c6c4f14e6f8456 0x8b41634e718e3e 0xf9a739c0b9016a)) (q (w 0x19f412a4e758566 0x1b0212ac6570732 0x195412b439985e6 0xae41f34e778bd2) (w 0x2d660f28b589cf3 0x64a73dc7950b19 0x45419f4e7d8b42 0x373a740c20f1cff)))) (q (q (q (w 0x5c0ff4e838d4a 0x27a2742c285050e 0x1a4c34784cb04c2 0xd3c1a4873293d3) (w 0x3a26034818c9d0f 0x3a12745c167073d 0x13ca742c72b0ec6 0x2cc43224e8d82be)) (q (w 0x3a460ad87229d1f 0x2662674cce90eb9 0x57c5d34e938366 0x28ce47389971466) (w 0x3a563628b9d0a15 0x1cb274bc2b507cd 0xf9c1f483cd06e6 0xaac3964e999a42))) (q (q (w 0x3a6674c8d21055e 0x227274dc1ed0525 0x69c0d688c31d32 0x3a7608287229d33) (w 0x49a74fc2730319 0x36e44284ea181ca 0xe1e1c38a2e9d47 0x33e2752c21f0dd1)) (q (w 0x145c3674ea78b4e 0x1d8e3b1872a9d53 0x215a755c7211331 0xe3c5328ead813e) (w 0x259c74988e69d5f 0x3ac604f875c9d27 0x2ea2751c09f1d45 0x1b443854eb382c6))))) (q (q (q (q (w 0x3aae75589669d6b 0x266275bc2db174d 0x3a664738e931d32 0x1b1c75cc7171c3d) (w 0x182421a86289d77 0x39945d346298c0a 0x39963ae878705b2 0x3af61a781ef0651)) (q (w 0x3a72748c1571d21 0x7bc5b24e9d81fe 0x3afe11d824103ea 0xf922b5c56b0bad) (w 0x90c5a14ec186de 0x1cc46f082a69687 0x2d0a761c2d916ca 0x193454f89a1059e))) (q (q (w 0x1bd430a86050bb2 0x216442481f70da2 0x19c44d14ec5927e 0x3b260d988e69d8f) (w 0x3aa63588ea90d69 0x1d7c765c8410bba 0x1932766c72b0e66 0x9047594ecf8bc6)) (q (w 0x1b2406284f30e5e 0x215c57986b10d6a 0x16d43c744f38f9e 0x58c02889970c8e) (w 0x1e3e0ce88e682c7 0x1f3e461814d11cd 0xd0c759c3e307a2 0xa2c14a878f065a)))) (q (q (q (w 0x7dc768c391050a 0x3b1e30b8ec69da7 0x181200dc01b0c0e 0x1ffc763c5df1d8e) (w 0x3b0c00d832d1d0e 0x268476982410476 0x7dc486899b12fa 0x3b461218ed09d87)) (q (w 0x8ec1a4801b15d9 0x3af4194832f0482 0x24344cd897d071a 0xb6c761401b83ee) (w 0x212476889a10036 0x39945328a830f0e 0x7dc42b875d10b2 0x1e261e587888037))) (q (q (w 0x3b44576c6791341 0x1e1c42b8a651506 0x1c6400d899f0eba 0xa2414a8eb29ccb) (w 0x3ace19783430f1e 0x36b432e86731345 0x1cbc5b287fd03d6 0x26843e783d102c6)) (q (w 0xb6475f86790722 0x1a94486899b12fa 0x1f3e0f781f5133e 0x1f3c761cb4315d9) (w 0x299400d899f1cca 0x1f3e38c88571672 0x399616d8eb31611 0x75c2ee86cb0d61)))))))) (q (q (q (q (q (q (q (w 0x55c4734eb38ffa 0x39940fa8eb30e5e 0xe3475e82410476 0x269416d8b351686) (w 0x2bcc54187870f9e 0x6c42b875d14ca 0x2544486899b12fa 0x27c74c892f127e)) (q (w 0x26644d387191d26 0x1f3e04088e68037 0xcb43e7801516c9 0x3996486899b12fa) (w 0x359c54f86670bc9 0xca43c4872d059e 0x3b141a1836f06ea 0x1d743c381f70bfa))) (q (q (w 0x306c4c34ec5927e 0xf8a236c44f08da 0x11b4645859d0e0a 0x8e414482951466) (w 0x52c3c783431342 0x2c245a1838d065e 0x3b144d282db166a 0x1f1c5328a830f0e)) (q (w 0x7dc51688570eba 0x10044d1871d127e 0x28ce3168da488db 0x359a59ac3cf0f12) (w 0x176459a8dad0cb2 0x2df46044b358da2 0x1c2a5bec3fb07fe 0x37a41e5862b151a)))) (q (q (q (w 0x37c5f48a4105f2 0x2cc459a86bd16fa 0x2674167838d0f26 0x268412186d10802) (w 0x3a6449789511d9e 0x2cd459c8856933b 0x3b3c4d0899d153e 0x267c20089a30e3a)) (q (w 0x27c4cc8e9308da 0x6c4a88e99125e 0x269416d8ec2933b 0x2544236899f133a) (w 0x3a64497809f127e 0x6c20089a30e3a 0x1cba00dc9991d26 0xa12236c0870102))) (q (q (w 0x2df6131899d8476 0x1bb441f85690d99 0x1f3c10f872f0dd2 0x2ff419680151cca) (w 0xe141458285052a 0x24344be82d105b2 0x269c38c86a5074e 0x7dc5be89fd1332)) (q (w 0x1a9431e8ec68f9f 0x2ea43c7828a9813 0x30244d082431b4b 0xca41978e870ffe) (w 0x1e1c4248b7d0f9e 0x1c643ae88591506 0x27c486899b134e 0x1cb23e7c1f71332))))) (q (q (q (q (w 0x18546f4836f06ea 0x193433385d90c0a 0x399606f82f89813 0x19bc54f86bd03ca) (w 0x212460485e51d87 0x268c24c871d10b2 0x10043688d671d6a 0x266404f89510f9e)) (q (w 0x17f400d83a71d26 0x3a64497893f03ee 0x1d745418da48f9f 0x90474e88e69813) (w 0x3af41a4872b1812 0x2df45848da5865e 0x1c643ae8a830f0e 0x24344cd897d134e))) (q (q (w 0x1eac20b4ebd85b6 0x27a426284cd103a 0x1eae38e86070d26 0x200c3c580f506b1) (w 0x543d5861b0eb2 0x33c418481f70512 0xcbc1a18c090486 0x21244128b7d1612)) (q (w 0x21645038a830f0e 0x10044d1871d0eba 0x269416d8ebd0dc2 0x266c4be81f70f9e) (w 0x24bc49f8951121a 0xf5c4cc809f1d32 0x1e2e00d83a71d26 0x1c245b286c71d49)))) (q (q (q (w 0x36b43248659009a 0x11b43cb810e8f57 0x1afc3fe86c70e96 0x26843d585d903d6) (w 0x2ff419680150cf2 0xe141458285052a 0x266c4be82cf05b2 0x215c59c83a7121a)) (q (w 0x2df442c89fd0f0e 0x269c38c875d1506 0x1e2c4cf8ebd134a 0x27c4cc8e930036) (w 0x254449f8e99125e 0x1eac6d283288f57 0x24344cd897d16fa 0x6c74c892f127e))) (q (q (w 0x1c643ae87871506 0x254404f8999134e 0x36b40268bea8f57 0x98c1338a370c8e) (w 0x28dc3638c5e8f9f 0x120c02687090cc2 0x7ac6d686490cb2 0x1cac399875f1042)) (q (w 0x19e44d087cf16ca 0xb4416c8385064a 0xe9c486899b12fa 0x1a940f781f5133e) (w 0x2fae36b870a9007 0x2084374868b0cc1 0x14438487310d8e 0x36b432486590906)))))) (q (q (q (q (q (w 0x54c0b188c298bf 0x1cc46ac8c5e82a7 0x1e3c0608a370f9e 0x54c486897d0656) (w 0xe9c1f24163874e 0x1e740a883b48f9f 0x1e761a187ce82a3 0x2ea433c89a102c6)) (q (w 0x2a0c42b8b39133e 0x21644fe875d0f0e 0x90c57641638d4a 0x2ce44cf880302c6) (w 0x27f43ae8a8310ae 0x1e5a0b1c1f510b2 0x1ffc0878733061a 0x13cc39785dd02b6))) (q (q (w 0xa1c1318eb30e96 0x266c4be878f0182 0x2a0c42b8af3121a 0x2ea442c89fd0eba) (w 0xe1a3a5c71905b6 0x2ea431e874b0f3a 0x43a3a5c71905b6 0x1acc3cb85691d1a)) (q (w 0x1d24395830d10a2 0xc39182630fa2 0x1e3c0608a370e62 0x24344cd897d1c8e) (w 0x1e1c541885715e6 0x1c6442c89fd0eba 0x26840a9879d05b6 0x2ce41d38ba90e96)))) (q (q (q (w 0x269416d871910ae 0x1ffc3658732821f 0x13cc06285dd0d66 0x13ce42b8af31d66) (w 0x1cbc279819f11cd 0x8ec1c482831d66 0xb6c08782430482 0x7d40f78163134a)) (q (w 0x215c39d8af30f56 0x25f44d38719145a 0x24fc4a8890d1336 0x266404f8e99125e) (w 0x43e3c5801b1d26 0x3b3c54f8b351341 0x24fc16782db134a 0x126459a8ec282c7))) (q (q (w 0x1b446b38eb51342 0x3a6449789511d9e 0x3a4c200801b074e 0x13ce3c5899f021e) (w 0x23a3a5c7ff1d95 0x133c40e80151d3a 0xa2434989e9098a 0x1d14399821d0442)) (q (w 0x302412182410e96 0x2df4194832f0612 0x2bcc486899b12fa 0x1d743c38a8310ae) (w 0x133e38e8a07104a 0xa5447383eb01f1 0x239a1f5c78f050e 0x1d16486897d1a06))))) (q (q (q (q (w 0x1a4434784390c4d 0x2c2a313c26304ce 0x54c313875902a2 0x203c420874b1d52) (w 0xfac1c383090e8a 0x24fc486899b1752 0x268c37083a707ae 0x1d745418af30802)) (q (w 0x2ce40b18a07104a 0x391a0a8c99f10ae 0x1ffc3988309018a 0xc3435886b30bba) (w 0x90c120823b1d9a 0x133c0fa81ef02a2 0x1e1c0b184f3134a 0x215c3ae8b3915e6))) (q (q (w 0x2544486899b12fa 0x267c00d809f127e 0x3a64497878b0dc2 0x43c20089a30e3a) (w 0x239a00dc9991d26 0x90c742410f81f2 0x54e26c8d9a82a3 0xc0a0b1c2430719)) (q (w 0x31e1c8838d018e 0xc0e18d83170e11 0x32d21c3c5db0d69 0xfae3b08de9088e) (w 0x37a475a84471831 0x111c37b44cf8ec2 0x13ce64186dd0c6e 0x79436e83111ae5)))) (q (q (q (w 0x1bb428d86cc8c4f 0x307433047458dd2 0x1e2e24186608e97 0x35ca3c7c44f0971) (w 0x214c34947978dba 0x15f437d47ab8c2e 0x19223e7c36b0c56 0x200e2ed88571672)) (q (w 0x214e18883170671 0x2cda486c40b0c05 0xd746ed492f88ae 0x25f609980b4927f) (w 0xd8439687891cf1 0x6e00d8e9306b6 0xf941f482bf0f11 0x316200dce930036))) (q (q (w 0x346a84789849e 0x267e707800f0012 0x596394874d02c9 0x2bc21d9ce190765) (w 0x18d437d474d881e 0x4545364635880a 0x21cc26288829343 0x9a45b848739a9e)) (q (w 0x158c44b49a59962 0x149c2238580934f 0x222a2c0c6f70dea 0x27a629a80f901fa) (w 0x2fa2576c00d1ca9 0x340b94b358da2 0x7dc5404b37801e 0xaf416189169503))))))) (q (q (q (q (q (q (w 0xd9c1ae899e96fb 0x2b2c4e9499f8676 0x7dc2078a149813 0x247648e839c983b) (w 0x38224e9c9d31675 0x194c61f4b3b878a 0xa845da465380ca 0x30fe0e78338976b)) (q (w 0x31664b2807f10e1 0x1c8a62fc2a11a51 0x12842c685890192 0x267a250c08b010a) (w 0x36bc5ab499f9c1e 0xf547044c8383ee 0x32d61038dce9963 0x353e2f985ef0dcd))) (q (q (w 0x16326a8c389050d 0x83c213447f88fe 0x109e01981150132 0x2d26cdc4bb0169) (w 0x1c40c94da580e2 0x1400381729b5f 0x347078e4a9c13 0x35961e18d649c33)) (q (w 0x2606004800f1301 0x392e002800702f1 0x63a72ac025024d 0xf546d74e8d80e6) (w 0x12746928db09b5f 0x3a6601e80bc9b63 0x4fa752c0eb031d 0xf4c0c84eb381d2)))) (q (q (q (w 0x74c61f4ebd81d2 0x2bfe57f89de987f 0x3242761c3c51cc1 0x1dc41454c9186ce) (w 0x199c1ea8d668ee3 0xd741748e069d8b 0x3a2e1788e8a9d8f 0x3b2e0b5816714d9)) (q (w 0x3062574cae9065d 0x3b460a1813f0892 0x64a769c0690169 0xec09f4db19b62) (w 0x45408887f69dab 0x179410781d49daf 0x15ae260856a9db3 0x3b6e1b886d50ded))) (q (q (w 0x1bb26efc1f71bbd 0x3b76390834d0ac2 0x3b7e293852f0281 0x34da770c40f0c11) (w 0x2652771c3c3077e 0x20ea49ec93d069a 0x3b960068009001e 0x3b9e1bc862d0de9)) (q (w 0x3ba61ea83d31a65 0x1c32775c0eb0285 0x3c4114eed8b6a 0x2302777c00d0012) (w 0x13b435a4ef1837a 0x22c5854ef385b6 0x241e11389069deb 0x3bde05980690fed))))) (q (q (q (q (w 0x1af435f80df1481 0x15ec03580b29df3 0x106431a406b8266 0x3bee0d388bc8c6b) (w 0x1ea242ec85d16c5 0x90c5dc4efd89ce 0x2ee616782f3129a 0x37e629f8df90a81)) (q (w 0x158404380810336 0x11fa77fc8590faa 0x3bfc2d285d70332 0x281c42b87f11542) (w 0x90c5e4447f8ac2 0x1f7e2d387de9793 0x205e12188171799 0x13b45b181970b15))) (q (q (w 0x57422e858e9dff 0x3c0e0b589049e03 0x368a782c26915d9 0xf3c6564f0783ee) (w 0x3c2e0d388de9e13 0x10044ef4f0d9176 0x243c6c84f0f93ba 0x23cc0d388ce9e23)) (q (w 0x23a40d388c49e27 0x23940d388c09e2b 0x3c6615d89d49e2f 0x3c6e1e783cb0be9) (w 0x3c760d381b110c5 0x3c7e0f283cb1ae5 0x3a5271fce3f11e9 0xc7435f4f21922e)))) (q (q (q (w 0x3c960d8886e9e47 0x3c9e4af824313b9 0xb2268fc3cb1a3d 0x2192794c1e103ca) (w 0x237a0ddcf1d0376 0x2ae2795c94f011a 0xf426e4ab98486 0x3cb605c80b30916)) (q (w 0x21e2797c3bb07cd 0x1cd60dd88eb0e6a 0x35ca798c5db1b59 0x39e2799c1e50db2) (w 0xaec1f14f358772 0x22ac0e089749e6f 0x6cc0d688969e73 0x367e0d98d9e9e77))) (q (q (w 0x3c8279ec3d31a7d 0x2442790c00f0bea 0x3cfe007800d0012 0x6b443082b91c9d) (w 0x69c4444f418362 0x6dc4584f43835a 0x3bba7a2cf431116 0x103c4ec4eef939e)) (q (w 0x3cfe4d68f3e9e8f 0x383c7a4caed0c3d 0x21f44c04f4b9522 0xae41628eee9e9b) (w 0x3d4615f8d789e9f 0x21820dfc1b1037d 0x3d4e0df8865035a 0x21da52dc36114b5)))))) (q (q (q (q (q (w 0xa227aac98900fe 0x26cc43b8f550546 0x3d5e4298dce9eab 0xf827accae3122d) (w 0x245c54f4f5b8572 0x3d7e2948be89ebb 0x37a43b084471b69 0x3c260f28f089b6b)) (q (w 0x2db27b0c3b91cc1 0x2d446764f63804a 0x5bc2da8da1073e 0xcfc308855696a3) (w 0x3d96246806699db 0x3d6a74fc3cd1d3d 0xf346204f5b879a 0x32d60f08cb49883))) (q (q (w 0x1552568c2e515a1 0xf3c79b4f678846 0x1a8c51f8ca29e6f 0x201a7b4c66b0576) (w 0x3da27b5c9170012 0x327461d8f6b079e 0x355633984011aaa 0x384600680091c21)) (q (w 0x1af2677ccef1ae5 0x3da6368876117ce 0x285a3ddc3cf0f75 0xc5417f4f6b8c2e) (w 0x199c5a287ba9edb 0x381436f4b45879e 0x38b40e84e05963e 0x2e14576892106c2)))) (q (q (q (w 0x1a147b086551876 0xbcc1cf80611522 0x30aa7b0c3bd1456 0x88c7074f6f877a) (w 0x2a446c8833b067e 0x23ec1c74f71877a 0x3dd65ca8f449ee7 0x2f8c4324f778252)) (q (w 0xd8469b8f45037e 0x6b40948f7706b6 0x3dde13483e6837f 0x3c7443e8d211301) (w 0x9d4164487d8362 0x22ec0a789529303 0x2e1e0888b86829f 0x842583c617160d))) (q (q (w 0x378c6e74f79805e 0x81c48b4de3976e 0x4647038ec7067e 0x2f8c0d888609ef7) (w 0x2e541ad83611c9e 0x6fc1e88c131116 0x304e5628b0290c3 0x21840df8f431115)) (q (w 0xf2c15f8ee4837f 0xf941f48b731196 0xf8a78ec1a71e3a 0x176c5924f7d99de) (w 0xd8c4308f1c964b 0xf3c7be4f1d837e 0x381c7bd8ced1b86 0x19cc33c83630232))))) (q (q (q (q (w 0xf3c1e58e2699db 0x6ec6e1c3e507d2 0x21840df83631e3a 0x21864658ee4837f) (w 0x30fa713ce371945 0x3dac4114ee588de 0x2aba78ec7f91086 0x1fc4ca4aaf879a)) (q (w 0x123456d4f7b910e 0x399e0e38e6695b7 0x35924f4c32313d1 0xafc7a74d6582d6) (w 0x3ba61e38ee89e9f 0x356a5abc5cb16ad 0x16f47534d5b8b8e 0x3a9e2e48f008b7b))) (q (q (w 0x2d12780c4011e11 0xd7c6fd4b4583ca 0x27ee06b89fa9bf7 0x361a695c5cb1a55) (w 0x1c642b54d878e2e 0x3c267a08f3a8ad7 0x32b2583c717160d 0x36c19b4cad83ca)) (q (w 0x3afe0e58ebe866f 0x2d923a5c5f10e95 0x172c60e4b658396 0x2d461e38b508b97) (w 0x393260ece1d0741 0x171477f4e1d8b8e 0x12862e384a09c9b 0x30b22e2c5c51bf1)))) (q (q (q (w 0x17042b54c2d9a9e 0x17062e38d988ad7 0x9522e3c71f1769 0x17245dc42558cca) (w 0x305c01484ac8b93 0x9be1378aec895b 0x37725dac9171e91 0x16725dcc3cb1e52)) (q (w 0x9a412b4d999dca 0x36fe15f8dbe9bbb 0x26ca6abc35b1aad 0x26bc43b89b5160e) (w 0x26a472f8b8e9bf3 0x17fc3734b8f9316 0x3b9630a86a28bff 0x197438483a7018d))) (q (q (w 0x361c50b86c70cb2 0x26ec4fb8a1903e2 0x28dc03f898b0cfe 0x1d744128a730e7a) (w 0x90c5818a070e2a 0x2d5a063c9b71386 0x1f0603f86930f82 0x262c26489bb13ee)) (q (w 0x31c4de867b0cf2 0x31e43c827f13ce 0x26ea722ce4511e1 0x3d064de8eff8cf2) (w 0xe7411a816b03a5 0x6844684f4996e2 0x37dc4064f7d91ea 0xef41e783e9037e)))))))))) (q (q (q (q (q (w 0x187a6fbcd5707ca 0x38f4333826f1c1e 0x5427bfca911a76 0x1b2c53986230c2e) (w 0x3a8c38a8a17137a 0x20346dc825b168a 0x26dc4e089bf12aa 0xa547bf89c31226)) (q (w 0xd0c1b0836307ce 0x355c19181bf1bee 0x2d161e7880c82a3 0x6fc6fb836102a2) (w 0x296c40641519aae 0x6fc0a88df79562 0x88c70841519aae 0xfa41de83cf1b9e))) (q (q (w 0x5441b28ad31856 0x2d0c4aa41519aae 0x88c5e082cf137a 0xf941d383bd07d2) (w 0x3d2a5e0c1bf06c2 0xef451583e704d2 0xae40634ea39aae 0x26fc4aa880d1b6e)) (q (w 0xc8c063c9c31332 0x3a8c6ab86a5037e 0xf9c1f283631782 0x6fc5e08b4502a2) (w 0x1f0443c4bc19aae 0x3d044fb898b0992 0xfa414a8999137e 0x18f40df83611b7e)))) (q (q (q (w 0x1f065e086790cf6 0xf941f38363018d 0x355c35281bf0646 0x2f0433c867b1ec2) (w 0x2d143e0827f02a2 0x37dc6ab81bf0f82 0x74a063c1bf1aae 0x15844aa415185e2)) (q (w 0xf3454347c192a2 0x2a1e7be88aa92a3 0x2f066e782231bc5 0xcfa20bc7b9082d) (w 0x32d23dcc1191cba 0x31242024cb586c2 0x1d9400081fe9893 0x60e5874705c2))) (q (q (w 0x23d447c8a1911e1 0x28dc15c8b2a85c3 0x255440689bd11d6 0x28e44794747852a) (w 0x1d1e54187469473 0x393c69b81a110c1 0xf441e7836306c2 0x2cae1f38d5707d2)) (q (w 0x2f225dbcbf3176d 0x245c35f4bf3859e 0x1eec38485f50bf2 0x228415f81a89b6f) (w 0x2dcc3dc88eb101a 0x31c6ab81bf07d2 0xae40d447b990d6 0xf9c475880d1142))))) (q (q (q (w 0xd841b18d57037e 0x1ee41b08b450f72 0x20323dcc1bf1aae 0x2d1639689d50ac2) (w 0xfa26fbc7c112c1 0x13143714e5d855e 0x185c3418a071216 0x20344ea8eef138e)) (q (w 0x355c3dc8a891b82 0x2a246ab8b450dc7 0x2ada5a2c7b91b82 0x155419f840703da) (w 0x27827a0c11906c6 0x80450a8eef1876 0x373419f840703da 0x27e408c83630aaa))) (q (q (w 0x15642f289d913ba 0x21644248f4086c7 0x271c4ea856d1c9e 0x355c5448dc1149a) (w 0x9fc371855906c6 0xd8e3dc8b450cfa 0x15b647d8e5911d1 0x2032371c1550b81)) (w 0xd8c52d8d571562 0xd847514363837e 0xef41f383e51c7a 0x7b99aae)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,117660227608662),(14,8597119583838369095820),(31,954875282531164297),(33,896308694488260742),(34,1040449725517127830),(53,5050884557557899726109563908374667),(72,1582191371073917348503010435743750),(79,95),(80,113261375783055),(81,117659959230615),(99,74961296891865898507026479),(102,8966144560948835467414),(103,65289816507438526236926088),(113,85768349671449),(121,91280762051637862551904270),(124,963870386016215063),(135,963870386016665623),(145,1094492921246490777),(146,9187568539678377894089),(167,8043618171433854951451),(168,842273747645841542),(169,1085492868750647441),(177,11585037196439035723823),(178,1825580289944514897476308764278790),(186,119859250954395),(187,105558351282222),(194,121508115734677),(212,9663930393),(220,85771571175454),(221,10470162529),(223,12953509985),(226,80273610948643),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,194621209362531),(254,10847144907794660253702),(255,10847144912192706764806),(264,1035923583082487942),(265,55012618834602977764950150),(276,9187577558973266985127),(282,103366643761299),(291,10994736881380184383498),(298,71032730817081812624703643),(299,1053937981860438154),(300,1053944578930204810),(311,1067478468093370536),(338,123616834470152191827386402),(339,13208413748962376736809),(357,1080969475564880016),(358,8634112159971199967296),(368,74962256289154081695137822),(369,2312442300355490579888528234397714),(371,828762948898177171),(380,837769598330101906),(381,1089973376620331187),(382,1089971177462849682),(383,1089973376486105234),(385,15839207605),(411,69520023853914703256576147),(427,2028399433919380983149711151349784),(433,9150620994589386866782),(445,7084382990303103352984),(447,9150454358654328406168),(451,13651108587333000773682),(460,1099011913835569335),(473,247606446115881701997610811420),(501,9187573055373639614641),(506,12027736546106740891654),(507,14794739153262386675778),(512,16712081601),(513,1974318),(523,15052930516600733884422),(524,1121528264047395029),(531,8523328107792261324935),(542,8412710711340798935190),(549,66498447057536491931697290),(559,12175256455500821782538),(560,262473514573395310948597170186),(566,122406174417886809864421391),(571,599233709292125307270466224332),(575,1427412406487388542154540009262380277995659279),(580,1630361895557636173),(592,64640729236572871077548868048787881999),(598,73148055835457595490033799),(602,98416425255046),(612,927820695659610193),(615,9187573048773751275677),(616,2028478670243140771177216585777168),(623,131955422773392),(624,3383424),(633,75264487744095128357609640),(634,34458149440711615975153682),(635,12470512453668838203410),(660,133605831155925),(665,73752592536779443454320793),(679,68916704763853643288092819),(693,12987052816778924777545),(694,119857236893723),(701,1121521666105114777),(704,9187577548526832779416),(724,247616118703174372530829410332),(727,1026942225773822109),(734,12765583798204147130397),(735,8412701700842472407194),(736,12765628834750780792858),(737,8966135548799832473746),(738,465523393786755840861655188370248951742470),(739,111225344855148633803726895),(740,40379195047750879291899890658758221855),(741,316947410622438421332469669935),(742,12617969311018801094687),(743,316940156329556390618482655263),(750,194620672491619),(751,194621209395299),(752,1089998668676251814),(754,15705358563),(755,16242229475),(756,1859759),(757,69518842685763405895426071),(762,124806650757288),(763,16711983320),(767,930969599633468174883711811655),(783,106115422896298),(786,7627077366491404415415201427030088),(787,1121528264315543731),(788,891425031574052344718489354278),(794,616566683599825468032627966121),(795,1080992019110232232),(796,74962293209714411527602344),(797,1117024664621220008),(799,8486470663288824971398),(806,1121529913650462902),(809,130305953980587),(815,269902968788159846498022473772),(816,1639371844329504812),(823,1080994218401956012),(848,130307833077937),(870,1675403390463148084),(871,1675405039931916340),(879,1117027414004367540),(881,104576031414278396255363101),(904,1099008064873668765),(905,316946806048744545341571121166),(906,28455207006),(913,14351864145614343323654),(914,2973999),(915,14499438098204019736582),(916,14647012050793696149510),(917,14315123789751604543522),(918,963869287847886934),(919,14942159955973048975366),(920,15089733908562725388294),(921,15089887040847405711394),(922,1278096),(923,75264635363109006095352008),(924,1914089222441615402),(925,3514655),(926,3547451),(927,1914056233065988110),(929,74960522101592658407694488),(930,931043344366741608341088698420),(931,8782862772657092647484341210578991),(933,33853944681719847509622818),(934,108202661326189092844003375),(935,2842911),(936,2547999),(937,1116998272918749241),(938,3547423),(939,14647165183078376472610),(940,14794739135668052885538),(941,14499591248083033849922),(942,28992077918),(943,3187043),(944,136905506881720),(945,10884029392041627942946),(949,3023151),(952,4722789847075960176654),(954,1094498968963571890),(956,69955552220664109067963232467118645286),(957,14315123807345938333762),(958,69520060747405050101547142),(959,163354646046384696539016463816118745096239),(960,69519986937908557633470598),(963,3547447),(964,846779546028187787),(965,1639371844329496620),(967,936862535235256395),(970,1562782060006162458),(971,9187559541273404022956),(974,12952510521),(976,31435871654542306642878486),(978,3547457),(979,118761685926023),(980,2028448957264014187361744988487686),(981,38690090848697360352673840),(982,14647165200672710262850),(983,3252597),(984,14942313105852063088706),(985,15052993570294320398402),(986,3285347),(988,9150666053126320513207),(989,134156190752941),(992,963872582959571002),(993,13245185627274198171662),(994,3481935),(995,3514703),(996,2028466291749516060052333485178886),(997,3187027),(999,1121523314298642585),(1001,2842967),(1002,3449175),(1003,284758853980834210783664201807),(1004,3514711),(1007,104576031436796394391986205),(1010,3514715),(1015,80273610948709),(1017,13023977843319485694008),(1018,3514721),(1019,80273610948638),(1020,1035908187906162790),(1021,8633913996085943459883),(1024,73450582456316567458594962),(1025,38689869460746878073782314),(1026,4722789871818260496410),(1027,8486326530506415587462),(1030,98967590600800),(1032,1094498969097748669),(1033,11437765008663691845682),(1035,264948790484262715057731133471),(1041,1080944184179867760),(1044,3481969),(1045,134702725243050),(1046,8080642289268698595479),(1047,5050894460773731803735194545209366),(1048,287236849347309189185243791398),(1049,287236849716500806075570077743),(1051,981868288160776257),(1053,702641815480746012),(1057,1116972981198831736),(1059,13872496542763753201752),(1060,3449191),(1062,1053922586415644778),(1063,136355885244595),(1064,4722911482202540408888),(1065,103916131229862),(1066,8080646800016091431062),(1067,27918336094),(1068,28186771550),(1069,4722762847470307696671),(1070,38689869402193485445652502),(1071,122408203798455938494070850),(1072,810742502202245148),(1076,6936484731804904448048),(1077,1425454),(1081,1080977169931051089),(1086,58337017233056073467568159),(1095,684627416971264024),(1114,100949254004974105169363023),(1115,1094495670428213395),(1132,837771247530205330),(1149,85768014356507),(1150,819735405792378934),(1152,837749804301860922),(1154,864771402066083904),(1155,126455515504777),(1157,927840490828922958),(1158,13208337187768711635017),(1159,869297544836251801),(1160,981864992377716826),(1162,1053944573828915243),(1163,1026919683100868776),(1164,7822338331537795268742),(1166,8633923006042299809964),(1168,1035943925054292115),(1170,65893393987040003142942866),(1171,73450877460088965743984778),(1172,8633918497494601515146),(1175,109411771653779054783848495),(1177,104576031423286146071412815),(1182,9150512902143969075257),(1183,7969817698090674757768),(1189,9150620988537844391975),(1192,106114617548957),(1214,65591900248762061748813964),(1216,8855504605810728960144),(1230,11142099159290017587238),(1231,68915671624570731414888598),(1232,6752197464743610499168),(1234,869297544769151130),(1235,7084234324780115484736),(1251,1035926881885814886),(1257,1089970077414260850),(1258,1116991675178483832),(1259,747786514375139103323181146126),(1266,1094495120404390089),(1267,783705507583754289),(1268,83568722632727),(1269,12322934001327489499206),(1270,196819561537603),(1271,196819561537571),(1272,125359158403281),(1273,3383655),(1274,2548015),(1275,1117019159009239136),(1277,103366643605651),(1278,3449209),(1279,837722313356206107),(1280,968391031765778567),(1281,1026940026482163865),(1282,8486484160886587252763),(1283,27717009502),(1284,3088695),(1285,869297544366366874),(1286,508960090381549647),(1287,316949223900487379383126261798),(1288,1080943081916342302),(1289,3481959),(1290,38689869460746878073749542),(1291,4722911475605470642232),(1292,4464634545523806421080),(1293,1058466873409683663),(1294,100617260548153),(1295,1094495670428688586),(1296,1026940026280878283),(1297,1630427866859126826),(1298,1026937277300465809),(1299,11142297321521979711530),(1300,828762948495417479),(1301,1094478076094898346),(1302,28723642462),(1303,4722789852024635015190),(1304,8412683683694915035271),(1305,75264635322574957832405161),(1306,121510732496924),(1307,11142315338119512449038),(1308,91282533294896190184472590),(1309,1179713),(1310,1094477525801844870),(1311,118211527385238),(1312,837771247731761298),(1313,1099006964556718218),(1314,990898031430942860),(1315,1099011914909311159),(1316,1121523864993988761),(1317,136905506832562),(1318,869293695404081198),(1319,103914385440826),(1320,102816283861146),(1321,7969862727489610219656),(1322,6752269523437428572296),(1323,103914385440798),(1324,93693927983656080322551830),(1325,132504104657065),(1326,12885958686),(1327,105563317870616),(1328,232756908816962640674497576974),(1329,3449143),(1330,3416379),(1331,103914385702970),(1332,105565599572026),(1333,119859653386330),(1334,80273610948704),(1335,14765531309),(1336,120410416455834),(1337,3481903),(1338,1396217593001721878),(1339,3383607),(1340,1697887849535553558),(1341,1876188),(1342,69519986919883712622649478),(1343,1891538234929102862),(1344,38689426680315922522431502),(1345,3547439),(1346,2810191),(1347,131951865561200),(1348,12953444525),(1349,1040432131183337622),(1350,125359158419656),(1351,2941271),(1352,1876156),(1353,133606032556210),(1354,16309330098),(1355,106115422896282),(1356,103366643826827),(1357,18136064262251954405949466),(1358,18136064257745605194104854),(1359,136905506963634),(1360,3416411),(1361,136905507012824),(1362,136352327802993),(1363,16644055070),(1364,16644964481),(1365,16644571265),(1366,136351656714294),(1367,132504104575133),(1368,16174817453),(1369,73147133372170714242826386),(1370,8929206021953145167936),(1371,13208413754460270542886),(1372,32340979549720044529565710),(1373,56220437682920203387068467),(1374,1053905541636317214),(1375,1089999759597133854),(1376,1053905541636317280),(1377,599232499111764944048062873734),(1378,2089335797133173826439968242941962),(1379,8080597228530393317516),(1380,136354877939814),(1381,16309330130),(1382,118211795427475),(1383,1035930179346415643),(1384,8633945524040772264110),(1385,16711983288),(1386,136354811551958),(1387,842274297670213779),(1388,1098998170074448028),(1389,128657693171867),(1390,3449203),(1391,792727552393306248),(1392,111829918476942290041921591),(1393,15369437304),(1394,65289669010057027776749704),(1395,102816753819802),(1396,16624574905800796888285198),(1397,869296994879168658),(1398,1026919682631098536),(1399,2170465435547780508135207559380998),(1400,13208332681418425950255),(1401,3416435),(1402,247614002861602096447494873094),(1403,11142315338119445266446),(1404,977373487780929670),(1405,1630414672786972770),(1406,1878064824006098994),(1407,9150639005139001606187),(1408,972895731106103367),(1409,4722789847626051567654),(1410,1400676665629884454),(1411,111225640025575111036100625),(1412,11437499272096421175334),(1413,29922832695026112912244742),(1414,128107534688406),(1415,15839494261),(1416,837732759052410931),(1417,14764908605),(1418,134156593750236),(1419,13060772240176380764199),(1420,864757652734271518),(1421,14765433011),(1422,1026941125658230984),(1423,1117027414004408500),(1424,7969930299079226622057),(1425,118207567044679),(1426,916185044975410292786373419111),(1427,113259361722383),(1428,120410080518298),(1429,12953510064),(1430,599229175598864247485581377675),(1431,113643749955257344492838937),(1432,3481963),(1433,1089992620221554834),(1434,9187573047676253159636),(1435,68916815309192502525001883),(1436,3416427),(1437,132505916629165),(1438,1035927976296177703),(1439,1085473625686335657),(1440,35063092006408789468790858),(1441,38689574254271261716135983),(1443,1612416766616289350),(1444,134155184119995),(1445,13577871088677286715472),(1446,1094495120404332698),(1447,1026942225639637192),(1448,1089991520709730461),(1449,1035947225669755014),(1450,1121529913046163639),(1451,12322888959833724805134),(1452,1116998273120706712),(1453,1026942225236975816),(1454,1630433370859986986),(1455,136903694680169),(1456,12953493680),(1457,12618090910408166268950),(1458,2028404386284037923462673126735878),(1459,7121222421509420777611),(1460,1049464071731683532),(1461,10201333825),(1462,1094477526070509718),(1463,1094477526070542490),(1464,869297544030929050),(1465,12953518253),(1466,15839469781),(1467,1121530462131003561),(1468,1094495120471548054),(1469,129207314784410),(1470,8892357563211104788625),(1471,1121530462063894697),(1472,136905573990569),(1473,120410617782426),(1474,1094498968359362743),(1475,828762948898070675),(1476,4722848418613416312911),(1477,2028466290842674116885172300431366),(1478,8634067138824709456076),(1479,4422075359652815110169665919967246),(1480,7505387856700126030729720984199195),(1481,133604756594739),(1482,12953518237),(1483,13577312604388730871887),(1484,8966176068551893532811),(1485,1035925232752582790),(1486,133605831123122),(1487,1040432130579177622),(1488,100616656593031),(1489,106115422945437),(1490,6789090952341408063623),(1491,4722789854223926706202),(1492,4722789853673566847002),(1493,12952477745),(1494,128106058088617),(1495,1085473625686343849),(1496,1950088878576943126),(1497,8486475169637500305608),(1498,8412584595156056244392),(1499,8486331036855090684078),(1500,8855306450726129352848),(1501,106393478589529442245902416),(1502,1121530463137759433),(1503,13208413754460270772294),(1504,599232499111769452597506089134),(1505,1121502422369616022),(1506,136905506963666),(1507,136905507045596),(1508,94904624852840169098043423),(1509,1612413468148555846),(1510,12765561280205473407007),(1511,269902968788159846498022473777),(1512,7302553858654636807934968194465862),(1513,1121530461929537689),(1514,8117553791813956362419),(1515,11437373169657520209951),(1516,1049444828667314345),(1517,1099010266179010764),(1518,100949475365906288218857546),(1519,1040450275608510671),(1520,1121530462130938039),(1521,106114483200145),(1522,23287824478),(1523,119861331779735),(1524,9003105606939157643476),(1525,133605428469948),(1526,1053937981860438159),(1527,129757137608891),(1528,972895729294188627),(1529,94907281256061970101428255),(1530,120960976576539),(1531,12953550905),(1532,7674768869354344947848),(1533,134155184070813),(1534,106115489988665),(1535,2028466291749552967052931537059858),(1536,1573008),(1537,13318846477486608433158),(1538,8855306451275415355536),(1539,132504104689837),(1540,15369650290),(1541,120960977551387),(1542,9187541523578440220872),(1543,132506923532469),(1544,1117025764334338260),(1545,1427387905658387964943227540529507236644536330),(1546,12953550897),(1547,118211594018951),(1548,125359158263965),(1549,12322934001327489499150),(1550,8154375214670621786268),(1551,1121530463204548777),(1552,118761684885575),(1553,12953452701),(1554,8929206035155875692742),(1555,132504104698001),(1556,132504104444049),(1557,136902151209143),(1558,62476312249936261170533370821792563266),(1559,103375480398456633684475911),(1560,931043344366741608341088960596),(1561,133605831139541),(1562,106115221553309),(1563,972895730301067417),(1564,133605830860978),(1565,133605830877365),(1566,12322848430735546228806),(1567,828762946549137542),(1568,8412584596254762442891),(1569,7674768884196946591880),(1570,500915750973232424705161973518060919259202),(1571,7674710322558048206879),(1572,69823878770938177635631308),(1573,869298094726283417),(1574,106115422847129),(1575,106115422830746),(1576,986391685037965469),(1577,8929066404872709161106),(1578,1396214294534086678),(1579,133605830910133),(1580,7600923328665922953231),(1581,1058449279075721355),(1582,8929215044004330766538),(1583,7600923311622486089743),(1584,103367400792108542938767439),(1585,70729097265498520244568235),(1586,1058452027854921882),(1587,8929264583050610270409),(1588,1094477526137757862),(1589,13761721467540317995042),(1590,1121502422705299632),(1591,134156593627341),(1592,8929061901822569136274),(1593,136905572950073),(1594,1121521666105204940),(1595,136902151110809),(1596,136902150955161),(1597,1121523865061171353),(1598,1089990971155439762),(1599,12953518129),(1600,129757137608861),(1601,2089320948200596116642836349575182),(1602,134155184070837),(1603,136903963140277),(1604,8929070911221921120426),(1605,1090000867967975594),(1606,4722888963654916227154),(1607,1121523865061089449),(1608,7969817691493336531089),(1609,1062978719843696715),(1610,38689869442725882091987023),(1611,9187573053174482428104),(1612,8892393620597372199057),(1613,16376365229),(1614,1974499),(1615,130306826453197),(1616,9187573048775831920855),(1617,1062974870412394684),(1618,1094478076094898330),(1619,4722789869618968805446),(1620,6494033123002691993736),(1621,75264598451599862023159995),(1622,1117025764669620397),(1623,75264598474123358255087816),(1624,132505916514461),(1625,73450729886136926427553966),(1626,8929264569304701395113),(1627,8929215044004330725581),(1628,1121526614914212056),(1629,8412701696994047139994),(1630,968389380350853254),(1631,9150648031032437604531),(1632,64383048328715367900954771),(1633,1080994218401956011),(1634,911186135677808726171221499951),(1635,995415378108162204),(1636,869298094726127761),(1637,106115422691473),(1638,1094493471136735379),(1639,136354006221005),(1640,1117020815256895700),(1641,851282596369686674),(1642,12802463742563576889358),(1643,1040449725315375251),(1644,1121530463137489065),(1645,74962330121231250302075052),(1646,968374537145409671),(1647,106115489931417),(1648,8965964399367460831366),(1649,136903694680245),(1650,9187577556774378307793),(1651,133606502006965),(1652,4722789854223926640666),(1653,70730278001255868624650444),(1654,601708682971461236082609676441),(1655,1099010266178748593),(1656,106115490054193),(1657,1612413472376422503),(1658,1117024664621359281),(1659,111611974123661),(1660,104575551798932480008347677),(1661,7626800087267668160892827654226016),(1662,116009685147786),(1663,972895730904776839),(1664,846779546028163211),(1665,123615100291544634567647238),(1666,117269494144196338226946082),(1667,102816485294234),(1668,1094502817254269129),(1669,120409073991837),(1670,102815746990234),(1671,981904030141407378),(1672,136905372303390),(1673,120960977551507),(1674,134155184021661),(1675,1094478076094881962),(1676,12214255641),(1677,106114684625049),(1678,106114214731921),(1679,12953493657),(1680,106115020071065),(1681,990894732896010387),(1682,990895282651816076),(1683,869296444452053046),(1684,927847080649941007),(1685,100949106358957323512569887),(1686,1026941125658214554),(1687,7933036814230610911367),(1688,68915892971992665942253714),(1689,837768498281513018),(1690,1121523865061097589),(1691,98967590600734),(1692,133055739748507),(1693,1117025764334076084),(1694,1103514961828012178),(1695,864790096045736000),(1696,8486466149785069477952),(1697,102816753819818),(1698,8929066404873380405418),(1699,995415378779332754),(1700,7969898747490334834823),(1701,1053959423410921610),(1702,833262149740863630),(1703,1693423836756484184),(1704,91276150149420264703877134),(1705,134156727500975),(1706,4929222289702996153592586580590742),(1707,12953510069),(1708,224308023312483),(1709,12322906976431257542726),(1710,73450730012249808406995078),(1711,111225640025577860217970735),(1712,134156257861819),(1713,73146948904731627220058258),(1714,102815948316811),(1715,136905507045564),(1716,1121529910495912107),(1717,53199082445646305766228104),(1718,12953542832),(1719,106115422945461),(1720,2028466291749516073564784185065478),(1721,1099010266178748588),(1722,73753330280427306270163115),(1723,1080970025991839919),(1724,136902151110825),(1725,7969961829223346929810),(1726,788210208870621214),(1727,788223404620783751),(1728,102816283992234),(1729,1058466873409249419),(1730,932325396946477086),(1731,13577348635934797389872),(1732,9187397382547679944840),(1733,1085466478122246174),(1734,7969898747490334834833),(1735,26599578134329822517215302),(1736,106115422945456),(1737,105562780737566),(1738,136905036882101),(1739,981843547941068830),(1740,544759813611972031365770264710),(1741,653100020690649169),(1742,105563317608478),(1743,10201342017),(1744,990912328639144093),(1745,13208386729564038815782),(1746,7674624743720103297160),(1747,4908912642396202648349303235002568),(1748,1121502422638133417),(1749,1117024664621359272),(1750,13355929156955920621615),(1751,990887036314665105),(1752,4787193425973211725245750300614796),(1753,1121502422369714342),(1754,1121529911771070632),(1755,73753441172564230421250216),(1756,136353804386393),(1757,106115154485424),(1758,684613670324084766),(1759,106115154387089),(1761,106115221299230),(1762,1103483076057931942),(1763,972895727415115923),(1764,8597218685024632193230),(1765,1094503367748239538),(1766,106115221545133),(1767,8929061902373466046630),(1768,9150449805020680085568),(1769,869298643206905886),(1770,1085473625149415454),(1771,1121502422503882782),(1772,846779546430816403),(1773,7969822201690302128264),(1774,1053939631262097546),(1775,108202698242195238399959087),(1776,224308023345251),(1777,599232499111769452597506064552),(1778,69521204589668203077222534),(1779,101167351849095),(1780,136905507012792),(1781,9187573055373639614631),(1782,75264635363083714307678375),(1783,75264635363083714307678358),(1784,1035890043547951183),(1785,869298643475431454),(1786,1099011915244781735),(1787,1117010367815032890),(1788,7464540824947335925644485429248047),(1789,1121523862846480534),(1790,869295894427836446),(1791,9002839832431151603742),(1792,104576031423285595711594522),(1793,13355924648408021327914),(1794,9150688575523980214422),(1795,968375087236792473),(1796,119857237680263),(1797,13651113095330339184727),(1798,3813556050980778230162225634697355),(1799,8412557571359201657000),(1800,1026919682631073959),(1801,8412526040113757872262),(1802,869297544769167533),(1803,7121289990348647784615),(1804,68915671624570731414896779),(1805,1121502422705234089),(1806,4722776353871411855374),(1807,113643749955257346237980728),(1808,11437373169657520111647),(1809,1094495120471548039),(1810,990912328102273181),(1811,9187541523577769001144),(1812,68915671624569631903293594),(1813,68915893003520062491336849),(1814,1094477526137757831),(1815,68915671629080378624761991),(1816,85222285762590),(1817,1094498966681591986),(1818,8154424767462272884882),(1819,136903225057464),(1820,7674777890850203615367),(1821,846779546565165203),(1822,74962330121231250302075057),(1823,1080943078694838302),(1824,698140964632444958),(1825,968375087236792467),(1826,1035941169831927838),(1827,11437499272096421175318),(1828,1121521114201645228),(1829,119859250946183),(1830,856757874586225719177231654943),(1831,810742502202212376),(1832,1053941280395296874),(1833,846779546028318867),(1834,963870385950048399),(1835,8486430115490425069607),(1836,981870484633411611),(1837,287236849716500806075570118703),(1838,106115221545129),(1839,981897975645864011),(1840,8966176069101918019757),(1841,11437247068317056942099),(1842,950361788171845811),(1843,1819518574713471015),(1844,134703060787329),(1845,3506304),(1846,927794302950825999),(1847,8855301948225745174700),(1848,136355549028417),(1849,594274090083935937876026572940),(1850,106115489980561),(1851,124806113878154),(1852,106115489964177),(1853,232760536037143348928926007322),(1854,846763051944345693),(1855,828762947891437703),(1856,1040432681274515591),(1857,6863017558368784269427),(1858,411078048925814595148352666896638757109794),(1859,123617129618052973334986786),(1860,6936682921528617214091),(1861,846779546565058707),(1862,8117490716677812420753),(1863,1914089222441812010),(1864,117570471193471488694116358),(1865,14362869846),(1866,8966135553199758000274),(1867,132504104698031),(1868,7674750854955567030412),(1869,792729753094307879),(1870,117570471175457090184601610),(1871,7121240444704224657556),(1872,64684246671374755394920582),(1873,1094480824873967784),(1874,8117526745474831425676),(1875,12765628834200420605963),(1876,112443752355270242096021554),(1877,117660630130774),(1878,3408000),(1879,576493741612089370),(1880,3539072),(1881,6789217056979600720008),(1882,136905506914492),(1883,38689869402176441069002778),(1884,13872496542763753201720),(1885,13873054991866326212664),(1886,990891434361176217),(1887,247607957310063223079140941863),(1888,136902151209141),(1889,1094503914618151085),(1890,1121529913650028701),(1891,1094492919233421465),(1892,117654254436417),(1893,842259452384034912),(1894,503637843795665278203456558679590902759458),(1895,1121529913650503862),(1896,68916926007663095947903124),(1897,7674552679528794251400),(1898,6789163011584847675537),(1899,824242854582894622),(1900,8634098644228005576842),(1901,1121529912375025817),(1902,113643491624268673533354039),(1903,995412625906122888),(1904,13208332681419566997542),(1905,851283145185796126),(1906,1085497266528452713),(1907,1121530463137374361),(1908,103915124400186),(1909,7969952807728763314326),(1910,129757070459037),(1911,1080962878159519856),(1912,927827291655487553),(1913,111829881506892948957519927),(1914,2008154161005492309167694952914954),(1915,435802349553976100503210213406),(1916,9003105606937009922230),(1917,864776896872185887),(1918,156546505898354161178027518096747805097990),(1919,15771418720),(1920,133057081778349),(1921,58035339130936131205513280),(1922,1026919682966642856),(1923,108203104088588605979025455),(1924,6641625096038661234719),(1925,102261091418141),(1926,102265051160634),(1927,1053948423730757738),(1928,869297544232272025),(1929,128653330301025),(1930,119857237205082),(1931,113260167438414),(1932,74962293016044232844312696),(1933,124807523311784),(1934,41210936217133817416515543696430268472),(1935,1099010266178789557),(1936,73450656238788712510881960),(1937,1094498966950027442),(1938,837748702038147103),(1939,8855491099955487432747),(1940,1080963428250927248),(1941,927843781712404495),(1942,594273486026863496936943632524),(1943,106115422879901),(1944,109412029912708484048576559),(1945,1094506666551378101),(1946,106115422855313),(1947,132504104665261),(1948,1080969473886650465),(1949,105563317608479),(1950,7084400999203316408384),(1951,981883686357368922),(1953,85772108308511),(1954,10470228065),(1955,8855473044873370263623),(1956,58337607614445821954859142),(1958,810742502202146832),(1959,869293696008462448),(1960,136902151053457),(1961,10201727073),(1962,747788327321254800621033611302),(1963,8929075414271926919334),(1964,6789212565475876470904),(1965,869295894763380881),(1966,75264598415575460902961320),(1967,9003105606939157668054),(1968,601711403128301812896511746222),(1969,8965959893569615552647),(1970,66800715464475091397607563),(1971,1040450275608486038),(1972,9187573047676252913815),(1973,38690090848697360352739384),(1974,1103514962096447634),(1975,136902151200951),(1976,7121285486749557293206),(1977,11585257889863274291250),(1978,106115221356641),(1979,106115489964203),(1980,1035937327380496551),(1981,9150512881256066572303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c3ae874707cd 0x6fc6ab8cb5101a 0x231c5f1880c8e8f 0x22840d481a11b7e) (w 0x26e4475874719da 0x1ee443581bf018e 0x31e1b186791aae 0x31a3a3c3cf1cf1)) (q (w 0xd8c33983630d02 0xd8e1788e42818f 0x36724fcc4c516ad 0x89c1084b459e76) (w 0xa1462f828a844f 0x25340e0889498bf 0xbcc3c08b6c99db 0xbc408d88068f03))) (q (q (w 0x37060d988f49b3b 0x3c408c85411d25 0xd0406f8c709c87 0x3d063d588f09cf3) (w 0x3d2e15085d50366 0x291c74a87030b39 0xe7c1d285e500ca 0xf1470c4f7d9732)) (q (w 0x3a2c4824f7f8742 0x31a2745c3c70f12 0x16c59b82011a9a 0xe941e083c502e2) (w 0x2cde179824f1456 0x38627bec2f31ef9 0x336a70ccf7f0496 0xbcc0e98c5b0496)))) (q (q (q (w 0xe841cf82f105ca 0x69c45e8f7f878e 0x59c7814f8191c2 0x3c0e47081a7117a) (w 0x3df27c0c0c71f02 0x21744744f7d8016 0x74242ec8f711ce 0x3e0e1d0839f05e2)) (q (w 0x6cc0de8f7f1161 0x5ac4584f7f9f02 0x22c40b387f69f0b 0x6f40d98f7f1f0a) (w 0x37044ba4f7f9f02 0x3e0660c8dae9b83 0x3e1605a8e73007a 0x134c60c8ea50809))) (q (q (w 0x1a404a8f8509aa 0x3e162d18c449d4b 0x3e140788bbb0aa9 0x101c6a0840b08ae) (w 0x67c26284a91836 0x22f47528d2912ca 0x2d1447081a702be 0x1cec3e38b0710e2)) (q (w 0x281c51687f1104a 0x25b44b8894d12d2 0x2eee435896312de 0x3a9447284c51e81) (w 0x2d1460088b111de 0x3d0615081bd0366 0x1eaa5ddc86b1776 0x17c79684c5052a))))) (q (q (q (q (w 0x1a4752859d12ca 0x23840d388bd0b6a 0x25bc4b88b451802 0x21ac0638f411776) (w 0x3cf40c84bbb9efe 0xec01e8c191b5e 0xf540c64ea592de 0xd741b3800f00e2)) (q (w 0x22f40728ea5027e 0x30044708111034e 0x31c4b78905168a 0x39409f4f2d9776) (w 0x6441e9800e9e7b 0xf47a0cc191b5e 0x3cf47c2c0e50076 0x300447788b10222))) (q (q (w 0x285c1a187f7168a 0x23c43d585d50c2e 0x3cb415081bd0366 0x2eee43580c71776) (w 0x15642b085511d25 0xf460c870e9e5b 0x2e405a8e7304e2 0x1eac6c384bb0cb2)) (q (w 0xd5a7c3ca07104a 0x1b1c7c3829d0532 0xc8c50b8a190616 0x185c481896d12de) (w 0x209458388710252 0xd5e4b8886b140e 0x17447498bf10b15 0x1f941ab85590ac2)))) (q (q (q (w 0x25a40d388bd145a 0x23840d388bd02da 0x52c02a805b168a 0x3cf401d833686af) (w 0xcde06a8b4502ea 0x5a45f8cefb11c1 0x2c1c19b88709df7 0x281c50b88250686)) (q (w 0x35406e8f2d1df6 0x25c430b8357120a 0x1b1c7c3433790d6 0x5d447888ef05c2) (w 0x21ac1508b451802 0x31c7bf83370366 0xd5e5dd805b00aa 0x22c277dcf4b10d5))) (q (q (w 0x6cc0de835702da 0x3dfc5dd83371df6 0x145c2304357818e 0x23a2230c58d0b16) (w 0x11843fb88b102d2 0x1f9467482410486 0x174c26284cb099a 0x3dac3d58a2d07b2)) (q (w 0x23c446f88ed05c2 0xa840a58efb06ae 0xcdc0d981bd10d6 0x37040638f7f1776) (w 0xec00642e1818e 0x6f40d988b0866f 0x6cc3fb435797e2 0xf1c745878908c3)))))) (q (q (q (q (q (w 0x3a241ab4bbb86ae 0x2fc617f83110626 0x14fc42e81b31569 0x6cc472485d8ac2) (w 0x16d42cd4ab592ca 0x14fc42e84e31d13 0x30045f8833b01e2 0x3a2e749856106ae)) (q (w 0x17642eb84891889 0x145c61686bd0996 0x390c29f840d09c6 0x15846a7861701e2) (w 0x3baa244c6a50d8e 0x311635e8be91a1e 0x16746d7846f1215 0x17646228c3b0b6a))) (q (q (w 0x8043038605081e 0x3a2c244833f03da 0x1fc41ab8c01168a 0x1f645038845104a) (w 0x27b442b8b39145a 0xd0c30b88591092 0x158450c86c71ed6 0x2c8c7b54e439d26)) (q (w 0xcec0f683430c0e 0x212430b8bf118e2 0x3e0469f4bf190b2 0x3e0469b4c7192de) (w 0x15dc63881b311de 0x80430384070aaa 0x4641ab8c0103da 0x28fc2154e8b968a)))) (q (q (q (w 0x1a4c14a80b90d06 0x3dac2ac85d50aaa 0x3b1c745833f0686 0x2124721811917e2) (w 0x185c5038859104a 0x1a40498b451776 0x23c25ddcc0106ae 0x2eec5f8c9710366)) (q (w 0x390e23089049777 0xf1c7c14bbb9776 0xf456a8f409d8f 0xd0c79e81430076) (w 0x39474985611ed6 0x2e1c745833e95ab 0x39e25c3cb450222 0x3a2c2ac8f2d199a))) (q (q (w 0x2e1c1a1835d1ed6 0x185c42c884915aa 0x2d1408883571802 0xd5c7638bf1018e) (w 0xb840638bbb0016 0x2e1e0b5835695ab 0x2d14078848910b9 0x281c42288250fe2)) (q (w 0x215c59c8a2d0fb2 0x185c42c884913da 0x122674985611432 0xc441898ed10329) (w 0x2c19d82ff03d2 0x311217fc357168a 0x122417f833f19e6 0x3dac50c83430d8e))))) (q (q (q (q (w 0x2d140058e930ac2 0x2164424861706ae 0x25a4700896485ff 0x2e9c46f448992e6) (w 0x138c24481b307b2 0x101c2ab86830cfa 0xcfc16781ed0c0e 0x2d1408c83431c0e)) (q (w 0xa5474d860690bb 0x17542aa8693080e 0x46442e8f6b0ab2 0x20943f2884905fe) (w 0x185c5038a2d10b2 0xd5c0b68bf1168a 0x15402d8061170e 0x2be409f42ff8296))) (q (q (w 0x59c230485d8286 0x3daa230c3571e06 0x3747968bf1143a 0xbfc72180db01aa) (w 0xb8617080c715aa 0x370217fc03d0169 0x23e2170c0c705c2 0xb844bc89ed8366)) (q (w 0x147c6f242e1818e 0x1ad250ec50f07f6 0xe1a56ac1cb039a 0x287431f438789da) (w 0x25cc2e488e0943b 0x23945c488f295f3 0xbd449086c4970f 0x10c621886069777)))) (q (q (q (w 0x3116032800b1659 0xe82666cd011f05 0x25ca622cf83188a 0x33ce4b88977164a) (w 0x201a680cd4112c9 0x32544b24de58cee 0x2b0a700c97112ee 0x3cc44bb4e798cee)) (q (w 0x3a2e4b98971129a 0x3a6e06d80dd0d89 0x2392764cec912cd 0x25a2768c8f30b82) (w 0x2392700c1b31c02 0x23a447888f7192a 0x3b242b086751c02 0x3b2617080c71c03))) (q (q (w 0x2872775c1b31a7d 0x3bee5a281190cea 0x115c781c67511c9 0x23cc46f82430c92) (w 0x31c2796c8e9157e 0x5041ae83670aee 0x39408c8ea51e7a 0x215c59c8f2c98e3)) (q (w 0x367463886710366 0xd5c5f88ec91df6 0x31c4358b451802 0x5ac2304c7185c2) (w 0x46473c846186ae 0x380408c8a7d168a 0xb840638c71168a 0xd5c1798a5094fb))))))) (q (q (q (q (q (q (w 0x179457c8e9494a3 0x18746b84c7192d2 0x2594301853d1a56 0x18f433d85df1a02) (w 0x41c39787fd18e2 0x11fc0af819f0202 0x240c4a6896911c2 0x21243ea86a512c6)) (q (w 0x1f143ae875510b2 0x21146a780470e2a 0x11fe7498561140e 0xf6c1d583a91825) (w 0xb3c5d48b4302c2 0x17944798e950486 0x237c33888e311d2 0x15846a7847f0366))) (q (q (w 0x2fc450388451d26 0x39f223fc047018e 0x138c674858b074e 0x2be44b986c50486) (w 0x57c42b8aa10bca 0x25344b4867111c2 0x1b1c2ff4c1380d2 0x17442e98707094a)) (q (w 0x2e2432486590b42 0x23942718457125e 0x23cc12186750c7e 0x215c59c8a07108a) (w 0x19c447487150f8a 0x304c2ffc1b311be 0xb84721847f0232 0x2fc41ab8c01168a)))) (q (q (q (w 0x4446f24c13818e 0x2d145288c1305ea 0x29f417080c710d6 0x1b14271848894a3) (w 0x25a42f28af90cea 0x17fc17080c70ce2 0xb84721847f0232 0x215c5508b450296)) (q (w 0x11fe063846117e2 0x1df419e8227027d 0x11fc06d80d501a2 0x29f45288b4510d6) (w 0x19d468040d1818e 0xcf62078f02844f 0x2ce42da867119e5 0xd5c42c885715ba))) (q (q (w 0x11fe06382e101a2 0x16d43388b2511e5 0x215c56e8b3911ee 0xb8423f81b310b2) (w 0x31c0688bf106ae 0x1f54113853c88ff 0x329a113ce9310b2 0x158411381b3067a)) (q (w 0x3a2427185011d26 0xb8423f8bf106ae 0x390a113c0c701a2 0xd5c113816d02d2) (w 0x380a068c0c701a2 0x25cc4b282278bb6 0x34219ec97712d2 0x25ba068c2e10cee))))) (q (q (q (q (w 0x3bf223fc8ef0366 0x1c25645ff89e2 0x2c0b88b2c895b 0x10fe21f842a8efb) (w 0x1a3a087c9e9021d 0x9cc03c4a5199e2 0x2e041bd86be94fb 0x8ec5b2437b8dee)) (q (w 0xc640774af98482 0x11ca592c141028e 0x942aa4b2d891a 0x6944314c138052) (w 0x2e1c4744863835e 0x27c0af858a970f 0x22840d488ea98e3 0x21f44064ca79ea6))) (q (q (w 0x2ad655a898a99e3 0x33ce4de81b312e5 0x353e47481b312d1 0x3b026ceccf311e5) (w 0x6844704de58792 0x2222700c8bd112e 0x138c5c448898356 0x27c0fb87709cf3)) (q (w 0x3a966a789a88ee3 0x1dc2764cb611019 0x3bee4a0808d0486 0x3122647c631191d) (w 0x3bf62718c499596 0xbe2796cc71170d 0x7cc1964f318a0a 0x6b444d41f3869e)))) (q (q (q (w 0x2e2a7a0c98b11ca 0x17dc39b44138826 0x1bcc30686bc8e6f 0x1cf45f986be9e97) (w 0x170440b87e70bb2 0x3cc240bc15f08ae 0x1bdc35e86bf06de 0x2f946384be197c2)) (q (w 0x27c7bfc8e51ea7 0x22260d288889f03 0x23d2499c93311e5 0x3e0e50688ab035a) (w 0x233a72ec3731cb9 0x2a8404f8b8919f2 0x25d27c3c09f10ae 0x28c2552caa51ce2))) (q (q (w 0x70444d4e718842 0x25a441b89a89f13 0x1b8e37188c6906f 0x90c0aa83ad1cf5) (w 0x27c4de88c71cbe 0x23444f588c69f17 0x17042a68155080e 0x3e1c55087c709c6)) (q (w 0x27c22b8857145a 0x26242de88c09f0f 0x69447545bd9316 0x3e361ab896b118e) (w 0x26f472f8bcd11d5 0x170c06b86c49f1f 0x154408c8f918aa2 0x31c44994f9389c6)))))) (q (q (q (q (q (w 0x3e565f28933813e 0x2aac2d08c4909c6 0x3e5e04f85b70b72 0x3e3c7968f931689) (w 0x27c1c188571542 0x168455a8f970bca 0x3e4e7528f8d1556 0x3e5e04f8be51f1d)) (q (w 0x3e6607281130281 0x23d2663c3f9198d 0x33e27cdc8e5098a 0x2f9604f88c717ca) (w 0x4642038bcb1f21 0x138c45085510a9a 0x27dc4758c710356 0x1f944248671137e))) (q (q (w 0x19e44dd8a2d10b2 0x3e4c1c185a112d6 0x2f2e55589a9013e 0x15a45cb8bcf0d25) (w 0x15ac2628a0d0c2e 0x232445f88d1119a 0x1f9467c85bd11aa 0x281c51687f1104a)) (q (w 0x6f4462456b813e 0x11f42b589690b7b 0x2ecc27185210b76 0x16843388679198e) (w 0x2f2c7c98aab0c7a 0x3e7623f8c18979f 0x390a7cfc2a107bd 0x62c0598c130126)))) (q (q (q (w 0x1ba443586c70e12 0x196414a83dd0542 0x20944228b970d26 0x23d47cd8a070c2e) (w 0x300455a81b311f2 0x27c5a28f9917e2 0x994228865e8317 0x15a45cb8693179a)) (q (w 0x283430b88250fca 0x25d45038a2d098a 0x25b44b188e112f2 0x2fc401e818b013e) (w 0x168455a8c01168a 0x19e42178aab0c7a 0x2f2c5e786711f3a 0x62e5e58d4f1f26))) (q (q (w 0x372435f850511b1 0x30643158b0d0bca 0x17dc3b083831f1a 0x197e0c586d10de6) (w 0x1b4466386710e6d 0x1c844ba48d98cf2 0x1c7c7a94bcb8e3a 0x26a44b589bf11d6)) (q (w 0x3b142fa4bcd813e 0x2d141b8836b0c9a 0x236460c862f179a 0x197c33c8dc909c6) (w 0x2e042fb87610b42 0x62e0c586d10de6 0x23aa2a9cf4b0aa5 0x26f44d4898b102e))))) (q (q (q (q (w 0x265440b8f0e8cbf 0x39ea40bc719154e 0x55422b8243074e 0x263446589cb0e12) (w 0x236604f85f9135a 0x197c38c88171369 0xf2c17c80c7102f 0x1afc619868715b2)) (q (w 0x19cc2f286bd0a0a 0x62c1c1867710d6 0x262a5e6c09f0b42 0x2f3e55489bd1f0e) (w 0x1544360811305f1 0x3c6c01d8a529e97 0xbe40778ad90d7e 0x3d147a585050a42))) (q (q (w 0xe0c2d0865f0e6a 0x354a077c09f018e 0x21ac3408bb31e62 0xe0c55480c701de) (w 0x27c0c58bcd1e3e 0x294e62485e481df 0x2f361fd83f90d7a 0x26ba077ccc701dd)) (q (w 0x3cb44c489b11df6 0x27c5c38a2d0fca 0x205c0df86731df7 0x1a1c33b886b0cbe) (w 0x30645e684e30b42 0x62c1e887090bf2 0x33bc1f3465f81de 0x197c07783d1102f)))) (q (q (q (w 0x1c644ca40ef8316 0x2f64351465f9316 0x1c644ea4bcd8c72 0x69c4064bd9901a) (w 0x2f3416287349e63 0x1c0c37f85fb1946 0x328e663818b01de 0x2f3c78b8f871e25)) (q (w 0x3c544d44bcf9552 0x328c2d08bcf1e2b 0x294e5298f90979f 0x90c57f87191379) (w 0x26a2651c38310d6 0x31c478bc9b50e32 0x328c145876d1542 0x197c556808d03ee))) (q (q (w 0x21ac77d8aa71592 0x262277dc6770ce6 0x3e527a5c09f1efe 0x28da7a9c09f1552) (w 0x39d4435808d182a 0x1d7454181b110ee 0x3d4c4d489b111d2 0x138c77d8aa91e96)) (q (w 0xe0c0c585a114a6 0x2f3c2dc87030dae 0x1a8a60ac09f01de 0x10ec48b8efb8576) (w 0x19cc2a686c51b92 0x24cc0af8cd49e97 0x3d2c2718f17013e 0x35540788aa7011a)))))))) (q (q (q (q (q (q (q (w 0x327433b8b3f10d6 0x30540638aa90cbe 0x1c0c36c8bcf1832 0x168407785fb0dfe) (w 0x2f92077c09f0316 0x3d522b5caa90ad6 0x3c523b5cdf90ed6 0x14842dd847d0ad6)) (q (w 0x331c33c8bb309c6 0x3bc31e85a10ce2 0x78c2fd8db68ad7 0x2efc478493383d2) (w 0x263a5e7c8f911ea 0x2344ca8993177e 0x21245e7815f033e 0x27c51688590e76))) (q (q (w 0x13143e18bbe979f 0x26cc47489af011a 0x2f3c4c489b51352 0x3e4407884070bb2) (w 0xe0c43585510a9a 0x19f433c86711552 0x181a3e1c09f01de 0x185c0fb85690826)) (q (w 0x23744758161141a 0x23b446b88f511e2 0x31c42c4858b11f2 0x28b442c87e51092) (w 0x58604f8aa91f02 0x27cc32c8825172d 0x176435b86050e12 0xbe45208dda8827)))) (q (q (q (w 0x2f8c1158f3e85f3 0xbe461c83e707ca 0x227c3b5803d0826 0x26bc0d681f70c2e) (w 0x26a44d988e91282 0x14140b08989136a 0x10bc33c87c309c6 0xf443388933080a)) (q (w 0x16842b585b90b6e 0x62c077867d10d6 0x19c455441618706 0x62c0778161018e) (w 0x68445040ef813e 0x5867a288c711d6 0x347c5448d1d10c1 0x23a40d6889e85f3))) (q (q (w 0x39d465344139352 0x23407b819e8ad3 0x250c47588a102be 0x14842a6456b813e) (w 0x1264315860d080a 0x3c6c3dd8d670bca 0x2e045f0836f0bea 0x1b443b085f70de6)) (q (w 0x3be1c1818b01de 0x25920c5cf8b12d5 0x16f44d4460d9de2 0x90c51145bd92d2) (w 0x138c363886b0d7a 0x2e244288b390cee 0x26f472f898b10ae 0x280c4508355013e))))) (q (q (q (q (w 0x16844dc89c312d6 0x2aac2dc80ef0ab2 0x3e244b2476b9f1a 0x2b2c73c89ca8f87) (w 0x280c5a24941931a 0x2aac2dc85a11282 0x1dae7c680ef0ed6 0x20de4d68a03106d)) (q (w 0x3e342dc86710ed6 0x1b8c4c5476b81de 0x168442b8aa1137a 0x6f446846e3813e) (w 0x25063068a0d12ea 0x2a942ac85a10dc6 0x2e9a4c4c0ef0ed6 0xeb42718a191726))) (q (q (w 0x26fc5f289bb02aa 0x2a944e1896b118e 0x262433c8941013e 0x3bc3b585590b42) (w 0x16847cb45bd8b7a 0x19e47b589ba9283 0x280c45083551282 0x26e44e1896b137e)) (q (w 0x1dac55280ef0ab2 0x262604f85bd0b72 0x156479c8a0d0f85 0x263450689ce9397) (w 0x26242ac89cb1406 0x16e43b580ef0b42 0x16f42dc88370b7a 0x17ec46c45bd81de)))) (q (q (q (w 0x203415d86388ed7 0x1b64497874b042a 0xebc3f18ad91662 0x39ec2e083a70762) (w 0x397c23e849902aa 0x331c2dd88c71946 0x27c4489898b137a 0x19dc43586e30ed6)) (q (w 0x16f407785270b42 0x15aa371c09f0d0e 0x21ac4c58f8f0e9e 0x19ac77d456b8cee) (w 0x2cfc61d880c8e9f 0x1684339856b0bca 0x27c4223874f07a2 0x16e44dc8a03080a))) (q (q (w 0x16f407785270dc6 0x15ac55489408ad7 0x30b42ec890c8ad7 0x145c42288490d7a) (w 0x286450388590d8e 0x26ec4fb847d09c6 0x168433c85bb17ca 0x270c29385590d4a)) (q (w 0x19c44df8aa912fe 0x27c077856b1316 0x1c2432c8a508dc7 0x281c3638343104a) (w 0x26ec4fb8a191ed6 0x26fc37183d10cf2 0x15ac4e186711552 0x27c2de80ef0ab2)))))) (q (q (q (q (q (w 0x138c4088c268ad7 0x215c5508f2d0376 0x16f433985e50b42 0x3c62371c09f0ad6) (w 0x2b645e686d90582 0x55422b8e7b074e 0x328c32f88d513be 0x168433b86e30e32)) (q (w 0x12642498cc70b7a 0x15ac07785270b76 0x283446846e3813e 0x3b443b5c1a71182) (w 0x27c42b8aa111f6 0x15642d086e31552 0x329a371c56b01de 0x1b8c3f1c3d1184e))) (q (q (w 0x2a442dc8a030b7a 0x3bc37185bd07a2 0x20de7c18f409023 0xf445488a031022) (w 0x15642d086e30b72 0x1b8e2b585bd01de 0x1fd42eb876b1f35 0x19c404f8aa9145a)) (q (w 0x15ac07785590b42 0x280c41b476b8dc6 0x16e41e886711266 0x16842b586e30ed6) (w 0x15ae2de80ef0ab2 0x280c20945bd9e2a 0x3bc4d685bd0b72 0x7044b744138ad6)))) (q (q (q (w 0x26e44528a9107a2 0x15e40b0456b9832 0x15d42b580ef0826 0x3be07784130af2) (w 0x222444581b51161 0x2eb435141b59c02 0x1e2467044138c72 0x1a403882568ad7)) (q (w 0x83c08e8b6c8b7b 0x1840b381d08dc7 0xe723b5ca2b194a 0x15ac51e816703a2) (w 0x5ac51e456b8f12 0x262a408c39d0742 0x81c19c47c38f86 0x25aa41bc2f31c92))) (q (q (w 0x3084255485796d6 0x222604f84571712 0x2552460c24f03a1 0xd343bc48d999da) (w 0x14842938bb28ef3 0x14842968398921b 0x27640fb89489267 0x25540d988de9283)) (q (w 0x39e435e4989929a 0x22ea4c6c95d0bca 0x26b64a68955037a 0x1f7a4e5c0ef1311) (w 0x22ec46f8a2d0fca 0x1c644a7895d12a6 0x27c077895512c2 0x22540d688de8fbf))))) (q (q (q (q (w 0x138c5298a0313bf 0x1c644ae89591712 0x1f7c2dc85b712c2 0x253c4a989550b42) (w 0x3bc78647df81de 0x31d45de898c93e7 0x1c744f985b91832 0x1f7c368840112be)) (q (w 0x254c4ac85a11396 0x1f7e0778955129e 0xa843498779104d 0x3c2c4aa48278c2e) (w 0x27ce077898d9176 0x28fc02d812d0319 0xa541f080bd0166 0x3e6448080690e26))) (q (q (w 0x39c40d8886f007a 0x3cac0d688950aee 0x256c0fb861711be 0x21ac4af84c50cf2) (w 0x24dc4a7867d0ce2 0x25544b087190fbe 0x3bc4ac8c190b72 0x27ce4e589f307a2)) (q (w 0x17d43b0837119d9 0x30647628c7516fe 0x25544ac89ad0b72 0x22524d6c64d0da2) (w 0x22ec39b8579036e 0x255420086d1198e 0x133c1b78db6940f 0x281c60c83d116fe)))) (q (q (q (w 0x27cc3688ecf135a 0x1f7e07789590fbe 0x222242cc09f10b1 0x3152444c7150f8a) (w 0x10f4362878701e2 0x16845c484e30eba 0x18344c5475d813e 0x26b630b87788c1b)) (q (w 0x27ce4d4875d1379 0x138c624857710ad 0x16844d489bd1712 0x2e1c2bb8efc940f) (w 0x168450381b3168a 0x27b44e14a07956a 0x250c0d988dc93db 0x16dc2dc8a069447))) (q (q (w 0xf1c5488c191556 0x23ca503cf8d0fbe 0x27cc0d98d4f0eba 0x2aac2dc8a070bca) (w 0x288c1a68ab51522 0x3e343ef83c713da 0x2344d68a7e8ebb 0x26fc47581f70542)) (q (w 0x7dc41349ad9376 0x6cc5f88f9b11ea 0x19f44358679135a 0x27b4511875d0ce2) (w 0x22223aecaab156a 0x316c4b94827813e 0x21ac4828d29104e 0x39c401e856b1f32))))))) (q (q (q (q (q (q (w 0x30646008b450aee 0x25bc4b4896512d6 0xf1c2dc85a10eba 0x1d767c68aab0fbe) (w 0xe7c1278e0903a1 0xef428286bb0c3e 0xbdc69883e6904f 0x315c56c88270d8a)) (q (w 0x2a4434085e9121a 0x209e3ef875d077a 0xef46b98cef0e85 0xb0415d8bb48e87) (w 0x16ec2498499179a 0x1794486868518ae 0xdfa444c3bd1522 0x26b61de87430db2))) (q (q (w 0x19cc4d68cc90e69 0x1d741de88271112 0x249430f48278fbe 0x331c4134889877a) (w 0x187c35c8d60904f 0x2012325c6550c96 0x1aec44446b9813e 0x312c2c148058a0a)) (q (w 0x195c12688051766 0x16ec56c8499091a 0x19e43258c33198e 0x1d743ef83bd104e) (w 0x201633989ac8b07 0xf9c48782691021 0x16e44028ba31ce2 0x20161de8a911832)))) (q (q (q (w 0x179462b83bd06fd 0x1f7c3ae8583100a 0x243c1348f48900b 0xef45d18e7107ce) (w 0x192c62b837e9023 0x16e460c8811100a 0x1d741de8a910b06 0x365c47945838fbe)) (q (w 0x1d7611583ea8c97 0x47a402c5f51eb9 0x1cdc29085531c12 0x313c11a8cc715b2) (w 0x2e041b7837704de 0x2a4424c8c750ec2 0x3e3420083bd1ac2 0x12662c186d10fbe))) (q (q (w 0x4b40e9816b0319 0xdec17b8b0d1ce2 0x35cc2f2827b153e 0x1bcc315862f099e) (w 0x1b441e38a9118ea 0x19446a185f485ef 0x2dfc17b864d0cce 0x306436885b9099e)) (q (w 0x205a17bc3c71522 0x18bc17b836f1b6e 0x31d42678b7f0de6 0xf1c6558a911832) (w 0x1b4424c85b90b6e 0x28aa17bc7df0b06 0x2d621bdcca500c2 0x38b420282571ce2))))) (q (q (q (q (w 0x28ac548837b19ba 0x3e342dc83c70ed6 0xbdc4e582f31266 0x154e0598c008933) (w 0x2db47378021004e 0x1dac0c3811d1c5a 0x3e341e3867d194a 0x12644e58ec30ce2)) (q (w 0x1c644aa449985ee 0x27c4b080c70b07 0x1f7e07782f70932 0x12643dc8a5b1d45) (w 0x3d823dcc2f70fbe 0x187c12886710cf2 0x12643ef87b905e6 0x20dc2fa449985ee))) (q (q (w 0x7541bd83c1078a 0xe642828b550dc6 0x2f9c19d46e38da2 0x17947618e490ec2) (w 0x2d5417983990dc6 0x6fc4aa43998da2 0xbdc24c83991396 0x218c0dc42f781de)) (q (w 0x2ecc4868da68373 0x27c29e439985ee 0x67e04f819e8933 0x162a29ec09f0b19) (w 0x27c2c4458b813e 0x163604f85d68b13 0x150a2a0c09f0a81 0x27c29f4543813e)))) (q (q (q (w 0x163e04f858e8a7f 0x12a2253c09f094d 0x27c25244a9813e 0x12ae04f84aa894b) (w 0x21422ebc09f145d 0x27c38a46e3813e 0x1ee604f8ba88e2b 0x33e23efc09f1879)) (q (w 0x27c50a4811813e 0x209e04f8c8c902f 0x298241bc09f1431 0x27c73d4851813e) (w 0x222604f8b4290c7 0x2c0a401c09f1005 0x27c540490f813e 0x24ce04f8c82924b))) (q (q (w 0x3ada4d6c09f19d1 0x27c7b549cb813e 0x281e04f8f1c93e7 0x31a50ac09f142d) (w 0x27c06840c7813e 0x122604f848881a3 0x1eaa170c09f05c1 0x1f94735409f813e)) (q (w 0x285e39089c08f57 0x29ec6574a1992ee 0x28be3ec8540945b 0x3e607c810f11b9) (w 0x218a087c2e91eb1 0x94256486382aa 0x2946034818e895b 0x214622b824310a1)))))) (q (q (q (q (q (w 0x294e1af8dc50ded 0x12a2530c11d19fd 0x5bc7144a7b811a 0x14005812094ff) (w 0x145406487a89503 0x1c490863e8193 0xd141d483de9243 0x8ec120872f03ae)) (q (w 0xa2414381ef03ea 0xbfa552c7a51506 0x2b2e2db8c1902a6 0x163256cc1b311ed) (w 0x1c642b08e6b0fea 0xdcc1b689d29607 0x63c4f8814893a7 0x274e4e98b94961b))) (q (q (w 0x2cfe0a089f10179 0x22144698be313a5 0x2b644bb81b1034e 0x6b447b488591ee) (w 0x652442c885115a 0x52c0cf40b18162 0x67c3aa8eb0915b 0x221644289c091a7)) (q (w 0x2f24e9c0951da5 0x2b66039818f0272 0x1ee25a1c6650939 0x30746454b558486) (w 0x269e4d3896a96d7 0xe925bfcb6312d1 0x163a5c9c2f101aa 0x3444bc4b979542)))) (q (q (q (w 0x82c17881ce974f 0x31825d4c33f0676 0x2b6a542cb57150a 0x1d825d6c4b90cf6) (w 0x1ae25d9cf691942 0xd7419d4bbd89da 0x2f3e1ea8f8c979b 0x2f8626d84d91819)) (q (w 0x1c2a5f2c4ed0b1d 0x9dc05e4be7862e 0x1f5429f4c1584e2 0x308668888f8983b) (w 0x203223ac48d08e9 0x25aa619cd3f0e42 0x1c7e5e589bf0e3e 0x1dfc49c4bcb8cea))) (q (q (w 0x258c4b8897312ee 0x1dfc4a14c3992da 0x25fc4dd89bd1382 0x1c8461c477f936e) (w 0x1d44723477f8efe 0x78c0f38c329873 0xf146194c3b83d2 0x204261ecd950e12)) (q (w 0x13b41d681550f2a 0xeb639089c1118e 0x25c23cac6311879 0x22f2624c9bb0e42) (w 0x25ca1d6c3ad10c6 0x3222431c9bd0e42 0x176c50b4c559a86 0x90c62486451d16))))) (q (q (q (q (w 0x24e250bca6910c6 0x1bf2630c9430e42 0x30ca1b8ce6906e2 0x1bf63bf836906be) (w 0x55440c87e50b81 0x1c8445e8965067a 0x31d407785b90316 0x29ac61d8aab1796)) (q (w 0x3be43182430b42 0x2f2c4b287211315 0x26dc390896c8317 0xfc42788c02867b) (w 0x2f440428017038e 0x212451b82850932 0x206c40a8a830faa 0x2aac3708243142e))) (q (q (w 0xe0c19e871f0d0e 0x103c4318a190bb6 0x3d7a3bfc18b1892 0x29ac3eb8a190da2) (w 0x3aac0c58aab0ab2 0x1df6032877c8faf 0x206636886ff08ed 0x37c61983691481)) (q (w 0x2aac54f86bd061e 0x29061b48c32942f 0x1bd41a18a170df9 0x19cc3438aab0dc2) (w 0x19dc4358c9d0ce2 0x290a37eca690e3e 0x2904644477d8efa 0x11dc382877d1a86)))) (q (q (q (w 0x1c7c33888190cd6 0x318223bcbcb1556 0x12643ed87871026 0x1af452382cf09c6) (w 0x1bf41a18477153e 0x2f2c33588190dea 0x32743388aab0ab2 0x3124755840f0cee)) (q (w 0x11de0c5871f0ce6 0x1df65558c1f1879 0x1df43688b510369 0x1bf23edc4771556) (w 0x1b446b3881384e2 0xa543ed8a690efe 0x3aac3eb84770d46 0x10bc2be84470aea))) (q (q (w 0x2aac2ac83f907f6 0x218c3398c49193a 0x1c7c33b886b0ce2 0x326c34a86fc88ef) (w 0x30ec38f8a8d0e0e 0x31d40778c6e8d2b 0x30ec55586950fae 0x218c3398c49193a)) (q (w 0x1c7c33b886b0ce2 0x2edc630469594d2 0x396c41986a3059e 0x1bc42028a190cd2) (w 0x1b1c36d86d10dde 0x30ec5558a690d2a 0x19c443186731892 0x11dc38f867710d6))))))))) (q (q (q (q (q (q (q (q (w 0x22c20587a88d2b 0xa141448609048a 0x20542748a831092 0x115c3218b411036) (w 0xf1c7c644e98bb6 0x1dfe546870d0dfb 0x30ec4b184e912d2 0x19cc624833d0316)) (q (w 0x19dc435867110c6 0xa5438f866908fa 0x13a43bf8a6a8fb7 0xb743ed872112fe) (w 0xcf40c58c3b0396 0x19a423e867110c6 0x19cc62481f7052a 0x13a638f867710d6))) (q (q (w 0xa2430484a30c85 0x20d45418a131662 0x7dc27486b11072 0x21ac0c58bb718c2) (w 0x19cc62485db0cee 0xa5438f867110c6 0x2a345ea870c89d3 0x190c227845714d6)) (q (w 0xb3c35888351662 0x19a42ed86a309d2 0x1bbc37884051432 0x2aac36386db0da2) (w 0x19cc624818b1876 0x11dc38f867110c6 0x1a643be44e98d2a 0x1a8a34cc71f0d36)))) (q (q (q (w 0x1df638f8aab0f2a 0x10143eb852719d5 0x1a643be866918ea 0x2f2c23b869509d2) (w 0x312464e8c3b1556 0x1c7c33888630ce6 0x3aac59a83ac88ef 0x29ac12180ef08ae)) (q (w 0x16842dc85b114d2 0x1c1c3be8405074e 0x1a8c37784470e12 0x32740c58c3b1556) (w 0x19c443186731892 0x2dd438f867710d6 0x1c22077c4770cb2 0x1c7c34d86991026))) (q (q (w 0x7dc16d8830875b 0x13a45e08c6089d3 0xa544358a690486 0x1a566248a190bb6) (w 0x1fc62c872110f1 0x20e454182870d33 0x2f2c1678b7d0d62 0xa540c58c3b0e3e)) (q (w 0x3aac2ba8b1c8d37 0x1d342278a6b09c6 0x21243248e030d5e 0x1db43b78b3915e6) (w 0x2edc63081f7050a 0x21ac0c58c3b0d36 0x1b7436382950cee 0x1b4450c85db0de2))))) (q (q (q (q (w 0x11dc32c80ef075a 0x218c3398c491556 0x3aaa34dc71f0ce2 0x121c0458c751266) (w 0xb4c3a58aef08fa 0x1abc35883f10196 0xcf40c586871876 0x312450c85db052a)) (q (w 0x3184435823d0392 0x8e46a28c33042a 0x1b4437886950d36 0x19dc33888630d8e) (w 0xeb436e871f0ce6 0x2aac23b865901de 0x2a0c34c82888197 0x30cc16180cb1072))) (q (q (w 0x2f2c6308d4503ee 0xa544358c490316 0x1b7436886f10d2a 0x19641d686c71556) (w 0x19c443180ef08ee 0x8e438f86730cee 0x2f2c34c40cb8d36 0x2df4600433d8316)) (q (w 0x1b7437880cb176e 0x11dc32c80ef075a 0x1c7c55586730cee 0xaf461940cb9876) (w 0x28645428a6a81df 0x19cc5e38be11892 0x62c61d871f1556 0x15c475586970976)))) (q (q (q (w 0x30ec4f88aab02a6 0x3004065871f0ab2 0x1c7c34b80ca8317 0x30ec065815316ea) (w 0x100c0c5833d0e3e 0x3f449c40cb8e3e 0x182c2f2418b912e 0xeb616d832e867b)) (q (w 0x1a8a23bcda70a11 0x16d47c645099972 0x2d140d5896a8ae3 0x1a5652e8a5f0c17) (w 0x5240a3802b1d41 0xde401d8a49046e 0x18c63188c8f0586 0x1a5e6198e691a29))) (q (q (w 0x30047c686310d29 0x18c6555871f0196 0x136c1b880ef0a11 0x1c7c0658c190c5e) (w 0x300461d86311556 0x1a5a065c6951f1a 0x1c7c7c680cb1962 0x249449b40cb8c62)) (q (w 0x162a077c9d712b6 0x13b42a1437189da 0x1ac456e88588a13 0x1a5641487148c63) (w 0x259234bc40d0c05 0x1f642a14699927a 0x67c29d84aa8d37 0x2bf4756453b8f8e)))))) (q (q (q (q (q (w 0x7240e686488d5f 0x1c7e046819e8ddf 0x163c0cf84a30a85 0x25c01980ba8947) (w 0x22740db89988e43 0x239a0dbc8c306e6 0xdb444e8999035a 0x1df600d83b707ca)) (q (w 0xf9c1f483bb036d 0x3cd43be872d057e 0x1ce438a401b8036 0x6e00d8e92836f) (w 0x239a396c3bb0741 0x6c43a89990362 0xdc08a8a548e73 0x1dfe0658e6a8efb))) (q (q (w 0x5023cac3731745 0x1ec6cd47d7804a 0x1cc26c80bc8fb7 0x205633b80a49027) (w 0x2da240cc0e5031d 0x206e059823700e6 0xb1a418c02d0899 0x1c52419c1e103ca)) (q (w 0x15ec2c048359662 0x15ec3b048398ec2 0x21d606f82fc90c7 0x9a413a8d6718a9) (w 0x1e5e0f28796913b 0x39aa314c3250c51 0xcc018493d8f8e 0x6de22b81b693af)))) (q (q (q (w 0xe7c3628e9b1c69 0x164c06e850a942f 0x3c8c48e4a198a42 0xbb40f28671193a) (w 0x291e22b858e9483 0x173472386e515c1 0x1f543f387870212 0x1b9627687e115ba)) (q (w 0x1c523f0c1b111b9 0x24f445a47e794e6 0x130c25f87b2916b 0xf941158f0494ab) (w 0x28bc7354a5d87ce 0x7e43044a2f881e 0x2dcc06541f98bbe 0x13b465e89a294bf))) (q (q (w 0x176c56e86b509c6 0x26cc06589dd10b2 0x27840b88dcd0cfa 0x208c16783311c1e) (w 0x273c11a839d1456 0x333410689d90402 0x9244cf43318416 0x267e10089cf0662)) (q (w 0xd544d185670dc5 0x32c4ba89e306c6 0x1e5c41186c70636 0x93c4558d731b76) (w 0x944124828d15da 0x8044e78331133e 0xf14777428d8416 0x80414683c10663))))) (q (q (q (q (w 0xd5670b8e3a851b 0x220a1b1c28d067d 0xa540d782930126 0x267e4ba80cb07be) (w 0x1e8c4cf8365018d 0x267e1d3834309c2 0x23d2534c3bd0195 0x93c1468a69133e)) (q (w 0x1f945f2499f86c6 0x287473584571346 0x27740a581711366 0x1a0433e8ccd1326) (w 0x145b689e10d06 0x29a64cf828d0016 0x32c6988e0d189d 0x267c1a082e514d2))) (q (q (w 0x93c005828d139e 0x2aa4063499f86c6 0x29ae1468bc314d3 0x23d2542c39519b5) (w 0x25c4418aab835e 0x2e841e38a8695fb 0xb944e78e0f19b6 0x19f44cf82f11046)) (q (w 0xa4a543c28d16da 0x9241e28e3d15fa 0xa345b6867d150e 0x267c178882305ca) (w 0x23d2178ca6b12ea 0x29ac4cfc9750356 0xd8c178836b1156 0xd741b38eee85e3)))) (q (q (q (w 0xa34178834086c7 0xbc61b0899e851b 0x93c6a6805b0749 0x3bbc17888aa94d7) (w 0xd6c4cf42f186c6 0xbc61b188ab05e2 0xccc17882491b01 0x6944ba42f1851a)) (q (w 0xf1c468836391ea 0x2aac4ba499f877a 0xa4c6988362950f 0x273c3c4805b11a2) (w 0xa4a1b1c3a1073a 0xd8c25a80251c7a 0x28ac17283350cfa 0xa345c9899f073a))) (q (q (w 0x2aae0d989be933f 0x83467e85e51709 0x2bf6127825118d2 0xa4419c82e51509) (w 0x267c128824915fa 0x180a4cfc2f1051a 0x28bc424855916be 0x2a1620785db10b2)) (q (w 0xbcc6348cfd0d89 0x264c4ec8a8513c2 0x3c434186810bd2 0x27744cf82f1051a) (w 0x46c08e8822950b 0x2bf454289a295fb 0x268e33e80cb051a 0x37b41aa831d1ddd))))))) (q (q (q (q (q (q (w 0x12d441183390402 0xbc44cf8e15051a 0x386c1ca829286ab 0xce41728e0f1a62) (w 0xd54003802b004a 0xbc414689cf1c2a 0x3ab21aac9a3133e 0x2bcc62789a38196)) (q (w 0x19f44ee85db0d62 0x27841aa824f13b2 0x1b1c19c8397059e 0x2a1a4f0c2f118d2) (w 0xa4c04988831af2 0x1a044f086f5045e 0xbc44cf8355049e 0xd544e783971c32))) (q (q (w 0xd8a1cbc2f10672 0xd541cb824f0016 0xd8e178833905ca 0xbc46f6831d0661) (w 0xe741b18201133e 0xa3419a8355049e 0x20d4324428d86c6 0x76c0ec82c685e3)) (q (w 0x25e40d288d483b3 0x26cc0af895e8663 0xd5679d896a866b 0x32b21b1cbb11d61) (w 0xb6c3dc43978d4a 0x267e1508284906b 0x13da4e7c64f1485 0x13de2a085430a26)))) (q (q (q (w 0x1e2289c243121d 0x2ec05e89e180a6 0x2a1e2458c42950b 0x3bb257ec5b51c49) (w 0x11245a74b1d878e 0x632224c13f0286 0x14c40584b4182ce 0x2b743584b51944a)) (q (w 0x2da62ed863096bf 0x2dce47a871d11d5 0x229a5bace2b1b21 0x2df647889bb035a) (w 0x2dd45d1cb4510ad 0x4545698b75994e 0x26ea5d8c1510666 0x103c2844ac19582))) (q (q (w 0x2dc13682568a13 0x9b65bf8966816f 0xa844704b7f92ee 0x2f0e2008f8c9783) (w 0x3a925e5c5230a1d 0x2bcc36386b309da 0x63409789a30dee 0x6c0348885188a)) (q (w 0x3e34600811902d6 0xbcc16783e516ea 0xccc5698bb1000a 0xcce1298b6a8037) (w 0x2dae63e8bcb0ded 0xf1c00d83bd1f19 0x5ac528401b8036 0x26e2528cf8d1802))))) (q (q (q (q (w 0x13244df4b7588fe 0x5c46cc44c990e6 0x2ef44cc4873800a 0x29b24ccc9c11352) (w 0x6fc4064bb1837e 0x2f564fe885897a3 0x3732174c2e91799 0xf2c4064bcd86ca)) (q (w 0x300e44489bc97c3 0x307e111875d1b9d 0x300e0df8c0312a9 0x160a071c0e31141) (w 0x197a2c1caff1946 0x2b9c5764aff8802 0x3f42a04c33844a 0x37347ac45638ac6))) (q (q (w 0xcec6f78201062a 0x31c1b286e1067e 0x2f365e680c69877 0x8046f686dd1215) (w 0x2f365e680c706ca 0x1bd422386810c6d 0xabc6988a53062a 0x36cc06b836515a6)) (q (w 0x307442c4c3d818e 0x261c2ac86bd09c6 0x17945d987610da2 0x1a041f18f570cfa) (w 0xd945698bcd187a 0x1a0c61d80f1018e 0x19fc5cd83e8930f 0x2ece01580c706ca)))) (q (q (q (w 0x36fc1f482711c25 0x3d5c138810e979b 0x1b846df8c2b07d2 0x43e0638db306ca) (w 0x19ec60ec6d119dd 0xd946368f291b9e 0x43e5d9810f018e 0x300e1d3867b1805)) (q (w 0x31c6d982cf021e 0x3d62087c86b1766 0x88c6024bb384e2 0x7b42894c0587d2) (w 0x36fc1888bb28a27 0xd943708c2b07d2 0x88c15c8f589767 0x30ec60183e29877))) (q (q (w 0xcec167833f0dc2 0x21ac0638365021e 0xc5433f82289807 0x43c19d833f1806) (w 0xa22601c0c706ca 0x21e44f3807d0fce 0x7b44df88eb1806 0x31c1b2810f067e)) (q (w 0x63a087c86b037e 0x43c4c547e78296 0x30aa087c987037e 0xd945698d57179a) (w 0xd946d9833b0056 0xf3c15c8c6c930f 0x2aa45d98986979b 0x8046024987821e)))))) (q (q (q (q (q (w 0xfa25d9c361130e 0x2ecc6e78de9045e 0x43c554836103c2 0x2ece554810e86c3) (w 0x378c1e783eb18d9 0x1a0c33f8bb91dde 0xd941b089871326 0x36d46f14c039766)) (q (w 0xd945dc8c058cfe 0x2ecc1b089871316 0x43e0878c030e3a 0x242c4c3c6dd1e3d) (w 0x1a0c5dcc3651b9a 0x2ecc1b0810f0cfa 0x21e438c8886821f 0x2ac46ab8bd886c3))) (q (q (w 0x43a52dc40114b6 0x6fc4c5410f8cea 0x19e45db410f821e 0x36ec172835b15a2) (w 0x31c70d8bb886b7 0x19f4341898b0e3a 0x2b4608783bd051a 0xb3c3638ac10c61)) (q (w 0x32cc5db8cef1382 0x31b44c5867f0cf6 0xef406381bf06ca 0x2eb2318cad1021e) (w 0x26946f38bef1c4e 0x88c7bc821104ea 0x2edc00d833f1ee2 0x2a444c589a58cfe)))) (q (q (q (w 0x43c1de8c6d06ca 0x1c744d289929383 0x2aa41b28c6d1382 0xef45488ad10c62) (w 0x6c19f410f821e 0x26961b28db30c63 0x197a4e0c401021d 0x43c4e080c70cea)) (q (w 0x285c2c982f6821f 0xf14335870d194a 0x19d41798b9d170a 0x7044b24593993a) (w 0x197e33a898b021e 0x30fc74a81711ef9 0x226c1b38ba11c0e 0x2eec2c9890b0cbe))) (q (q (w 0x19cc33a8c9d1482 0x2db22c9c2f30cee 0x17d232fc02f005a 0x3d8a4e0cd431d86) (w 0xb844c54a41804e 0x2ece1e28e1295a3 0x2ede5c9826b13f5 0x9ac61985f51525)) (q (w 0xc5c11282f316de 0x28ac4fd81d084d7 0x2edc73b8b849527 0x2e4e0058b9301b2) (w 0xcec1a0826b1949 0x183c3c0426b85e6 0xd041358e9b0bd2 0x1e0617980071726))))) (q (q (q (q (w 0x183c2f286551381 0xbcc1a0833b044a 0x17ec1e280088c1f 0xcec11286bf0636) (w 0x1c3232ac2f30682 0x38224e0cb851432 0xe04518870d0b72 0x270453085010de2)) (q (w 0x28ac730826f0d0a 0x197c10780090caa 0x2e141a0822504d6 0xcec35f831b0bf6) (w 0xf141bd426f85e6 0x43c13781cf1c26 0xd0411287810b26 0x183c35f831b0bf6))) (q (q (w 0x28aa0e7c2f30676 0x73c148820b1766 0x183c35f85fb0636 0xbcc1a0833b044a) (w 0x354c6fa8210839f 0x8460f0831d10a6 0x3a540b781a51075 0x43c48287f703aa)) (q (w 0x2b42137c78105e6 0x19ec1b38c691bd6 0x5c474a85e50bea 0x43c065812104de) (w 0x164c0e783c50f02 0x6d2137c2f30422 0x9bc08c810f02d6 0x6ac4474291839e)))) (q (q (q (w 0x46414889050fee 0x73c3c0810f04de 0x12e45128ca684df 0x21ca090c1210a96) (w 0x4641b38e950e06 0x2e742fd8aed0242 0x17943428b850d7e 0x1740328b99049e)) (q (w 0x1e041378b6f03a2 0x8442c981cf078a 0x6ac44d412185e6 0x81c63483670357) (w 0x19fc4b2890b11ca 0xbcc08782110242 0x6ac4724121878a 0x81e08787c28357))) (q (q (w 0x249c74a816f0369 0x81c33d867f0bca 0x143c082f3021e 0x1a0c0d58176840f) (w 0x47410381ab84fe 0x73c0878121022a 0x45408781aa8243 0x73c090837b1526)) (q (w 0x2e7450b870c8357 0x77c48e8e770c9e 0x81e515837b05e6 0x2d641c08e771c65) (w 0x247433d890a8423 0x81c108835f1ad2 0x38b408a811d0356 0x4841bd8a2b1526)))))))) (q (q (q (q (q (q (w 0x47608782f3039e 0x25cc4b88b6912ed 0x16c465b41218196 0x73e0f28d448357) (w 0x19ba103c561108d 0xce2108ccc3039e 0x8141b4826f8c62 0xe061e58f328523)) (q (w 0x52c2c9ce891f19 0xafc1b983e08bf7 0x18c61e38c508c1f 0x22f447081a310e1) (w 0x4a430541a38372 0x182e57f80ca8373 0x34232aca5b0195 0xfe473840d18e32))) (q (q (w 0x95623382548f03 0x2e9a233c3fb1219 0x37c2a847c38196 0x21c6138889c90a7) (w 0x32204fc717013d 0xfc42ff40c987e2 0xcce62d833287e3 0x3422ffc71b0ef1)) (q (w 0xff43c040d18dc2 0x1c5e38b89f287fb 0x13ca38dc0d710a5 0x46c490435f86be) (w 0x172606585c889e7 0x1de61b9836d0011 0x1b023c0c41d0809 0xef41cf8b491432)))) (q (q (q (w 0x21ce58c88dc90a7 0x76a44ecd2114b9 0x24365f6805d1826 0x248632387250515) (w 0xaa2063c655018d 0x29a2154c7570eee 0x391455b40c7818e 0x239c47c88f511e2)) (q (w 0xef45488bb48cab 0x16240a58e7c8eef 0xd9460f49278b1e 0x21aa4e0c1e1018e) (w 0x37a465a42018402 0x270406383650c5a 0x27066ab8bd10c5b 0x297c4e049f387d2))) (q (q (w 0x27ca4e0cf6f07d2 0x27024f9c0c706ca 0x359a4e0c0c706ca 0x2f346e783e31302) (w 0x7940ef83cf1b9a 0x27cc06389a506ca 0xd7a4d2c0c7134a 0x27ce06381e10d02)) (q (w 0xd7c5e88dcd1bc5 0x31c1b283eb0c5a 0x37344f98bd0942f 0x2cac31680c706ca) (w 0x269428989bc8c5b 0x21ac0df89550cf2 0xa544e08a170c5a 0x6fc4cc45139656))))) (q (q (q (q (w 0x52c1de8a2b1382 0x2f4413a8bef0b42 0xd6c7828c4f02e2 0x88c3708ae3051e) (w 0x2cac063836504de 0x34e430885570a26 0x313c5e8827517de 0x187c00d83bd1456)) (q (w 0x2b8c147835b1e0a 0xd9413782230dc2 0x2ec428980c71656 0xd6c7828235041e) (w 0x88c3708ae3051e 0x2cac063836504de 0x11d200dc513077a 0x1a1464583330b2a))) (q (q (w 0x28ac13a8bef0036 0xd6c7828bd1189e 0x9bc1de8223051e 0x43c24f8b2b0a26) (w 0x31c1b286e115c6 0x11ca00dc0c70802 0x6c60040c78916 0x6fe00d8f8c821f)) (q (w 0x23aa071cf4501c5 0x3dc2eb42359e8a 0x23ac45089c306a2 0x5d402a8194851f) (w 0xeec1bf417582f2 0x1b8a199cb451e8a 0xf1c2b5435b86a2 0x11ce0af8a4686cb)))) (q (q (q (w 0x2d12147c28f1285 0x35e442b448b9af2 0x16c0bc448b8916 0x15ae02f847a8a27) (w 0x33ea2cac1931f19 0x2aa44df89c313ee 0x18b64f689788c23 0x278a42bc87311f1)) (q (w 0x26664a48975069a 0x26964788e1f11f1 0xdfa4e0c8fb1359 0x2f544d249e387a2) (w 0x3ad413c8bc693e7 0x291e0898f3c942f 0x23aa52dca031f31 0x2344c94a5f9cda))) (q (q (w 0x44c0704a6991ea 0x2a4e36c8d1481c3 0x2f9a0bac1750321 0x103c24c4ad18636) (w 0x1674599859e95c7 0x329c690873495ff 0x2cae7a389929633 0x2592599c57b18f5)) (q (w 0x257a5a2c975098a 0x39746004b59898a 0x264c49989d896d3 0x1e9c720855096df) (w 0x2da65b48ca69727 0x2e6615682b11a6d 0x2e9e1de83c70369 0x2e9e5d38e751745)))))) (q (q (q (q (q (w 0x239c276809b170d 0x27c450188e90176 0x23dc2d085b50b72 0x27ec1b28d230282) (w 0x19f4477800701ca 0xde44f94365878e 0x352c40d86c70686 0x80c39088f51ae6)) (q (w 0x19dc34080971afe 0x1e2433e83650fee 0x23bc0658f8d078e 0x77c5d3803b1732) (w 0x77c5cc8ba71e22 0xd961de860e8407 0x239c07c8567145d 0x80e0f0820286f3))) (q (q (w 0xf9c1db83b91a6d 0x3e341b2c2b306ca 0x3945a043b9974e 0x8e46cb82f08e43) (w 0xc544158abf0c62 0x35cc62b88e511e2 0x7942f486830d02 0xd94065867d11e6)) (q (w 0x32a21b2cee30cee 0x20ae04b881b8066 0x2e6469b8e530fee 0xee4771878906ca) (w 0x222a101cba70406 0x4243d0436586f2 0xa8c4994379881e 0x1eac2e043b980fe)))) (q (q (q (w 0x1c543e284aa8f13 0x23de22b84a68f57 0x27ce20785db177d 0xc660a383190281) (w 0x2ea0a7ce59029d 0xfc54249e193c2 0x1b445c0403f857e 0x14ee39d853a950b)) (q (w 0x1f2255fc2431359 0x278a5a0c0830112 0x2a1440249e38036 0x26d4597889e9703) (w 0x265e065899712d2 0x268c3bf853b172d 0x67a29dc08d08ae 0x2d416547518ea2))) (q (q (w 0x159c44542cb84e6 0xdac740456791f2 0x2d8c3e98810936b 0x1c6ae47d389da) (w 0xe841768a5c9023 0x2674395439f873e 0x26761a2834b1a0a 0x2cbe12080850ee1)) (q (w 0x18125cbc1031cc5 0x201210cc2210432 0x1d8454285f7062e 0x178c74d42219d6a) (w 0x17de2db8bea8bc7 0x289a542cef90ded 0x1f1c2554ba78486 0x1904424874c9763))))) (q (q (q (q (w 0x24f4255877110b2 0x35043d54641881e 0x140460b47ab8196 0x2ed66e8896a9767) (w 0x1eaa110ca170441 0x1eae4b4897308ae 0x345a5dbc6171e0d 0x3afc4d643b7876e)) (q (w 0x1d746d44bb99d5e 0x1b4442983b7122e 0x20e636888388ebb 0x31c2429c36b1cfd) (w 0x12e2372c4ed0dca 0x2bee25d868915f6 0x1bd405a827116a1 0x16841b580711952))) (q (q (w 0x6e42c688971f1a 0x6c470896f0196 0x8427087f112d6 0x185c4bc8dfb1a7e) (w 0x2bec10286150056 0xbc50981ed1b46 0x176c06587151662 0x6c4b9897512ee)) (q (w 0x1b1c413402b8132 0xac2ac85370de6 0x205c30a861712f2 0x25d44b381ed1b46) (w 0x284c4bb89730bb6 0xae00d80cb0e2a 0x6c37d836b134d 0x2104367402f8ab2)))) (q (q (w 0x2ddc69f825b0e66 0x1b1c183851b0e6e 0x7c429b88270d6a 0xbc30a8da30c06) (w 0x240c4b686e114a6 0x25cc2ed867502ee 0x284c4bb867f12e2 0x19ec7568af30e2a)) (w 0x156400d80cb093e 0x17c01b176a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,1581239),(14,8597119583838369095820),(21,329433212765955728268702181735972576485440),(23,73147649862981578071400512),(31,524949448326762068645235622033),(33,896308694488260742),(34,1040449725517127830),(53,5050884557557899726109563908374667),(72,1582191371073917348503010435743750),(79,544997684231667760),(80,113261375783055),(81,117659959230615),(88,66498631664601462463430801),(91,4746598883509989897574609851596936),(99,1053962173599563979),(100,2028471242300489109506482273075206),(101,1572993),(102,8966144560948835467414),(103,65289816507438526236926088),(104,1035928528602734689),(112,64987511238522682488291475),(113,10470227999),(119,6125867125761287662362824324538382),(121,91280762051637862551904270),(124,117659959230487),(135,1499280),(142,133603213631566),(144,73148646198845036336513074),(145,1094492921246490777),(146,9187568539678377894089),(167,981886983817388059),(168,842273747645841542),(169,1085492868750647441),(176,1278104),(177,11585037196439035723823),(178,1825580289944514897476308764278790),(186,66498963705999737037684882),(187,105558351282222),(194,121508115734677),(197,7084369463005371957271),(207,1288046537603203086),(209,12886179984),(212,9663930393),(213,1089991520709894349),(218,12886179992),(219,4722852930459380867114),(221,10470162529),(223,1499292),(226,80273610948643),(231,1089973926376087722),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,14905419600110310195234),(236,72542633523834856305410182),(237,95117554827398),(238,99515601338502),(245,194621209362531),(249,11437526317883373985814),(252,886472062269703258505560317959),(254,10847144907794660253702),(255,10847144912192706764806),(256,100616656707630),(257,102816082436126),(259,113643491678320666228826199),(264,73148867591322213893497014),(265,55012618834602977764950150),(268,1612345298024603689),(272,136905506914520),(275,109412029908202684592807978),(276,9187577558973266985127),(282,10470227998),(291,10994736881380184383498),(298,8670987648569556959387),(299,1053937981860438154),(300,1053944578930204810),(309,1094477526070411414),(310,846816881224440323224990384150),(311,1121499123901980838),(326,1080966727188471920),(327,9150404799263593463858),(328,1121499123834757255),(338,123616834470152191827386402),(339,13208413748962376736809),(340,2271877482961575959455378239143952),(357,594274090083949449776299360392),(358,8634112159971199967296),(368,74962256289190918019350625),(369,2312442300355490579888528234397714),(371,828762948898177171),(372,1094475326912929942),(376,576519582752784426),(379,1094496220117393614),(380,7121231428158852571164),(381,1089973376620331187),(382,1089971177462849682),(383,7674750842310646415500),(385,15839207605),(396,972877035583225992),(408,1116998271174115359),(409,9150427333757894852705),(410,8855419042361449373723),(411,68915413320603656676008073),(414,15705383139),(426,105563317338143),(427,12886179937),(429,4722911482202137485337),(431,9187559539074045223080),(432,136349106577424),(433,576490992228941846),(434,529893348547321948971647754270),(440,12765664863547799822362),(444,257522661221303457866307723295),(445,1094478076094898315),(447,9150454358654328406168),(448,1094506666551419061),(451,111829881547431942942285874),(459,1117025211356913779),(460,69521389070625237620080840),(463,8966144546653372637338),(470,11437499272096353927190),(473,247606446115881701997610811420),(475,1094480824873951402),(476,279805581928444819058503049233),(501,9187573055373639614641),(504,2332724718724998253256490438705158),(506,12027736546106740891654),(507,14794739153262386675778),(510,118210990121095),(512,16712081601),(513,1974318),(521,74962293209714411527741616),(523,15052930516600733884422),(524,1121528264047395029),(531,8523328107792261324935),(536,13208337187767570735142),(542,8412710711340798935190),(543,1049465170840576134),(548,68916926097749931902288020),(549,66498447057536491931697290),(559,12175256455500821782538),(560,864793943195304033),(563,1035949424760234190),(566,122406174417886809864421391),(569,104576031409769848825667615),(570,995415378242396298),(571,599232500292505204447992463560),(575,15369502817),(580,856725237389638869256136818714),(581,136901010202776),(588,1540279456911474758),(592,64640729236572871077548868048787881999),(593,57496048109911269118111202800784588822),(594,1504246261309063238),(595,1504246261309063182),(596,1504246261309030414),(597,1504245711217672206),(598,1089990971020664967),(602,98416425255046),(612,131955220938833),(615,9187573048773751275677),(616,2028478670243140771177216585777168),(623,131955422773392),(624,3383424),(628,2353044271366085089298874074783786),(633,8486470661088258408595),(634,34458149440711615975153682),(635,846853145309220564801958363154),(644,103367400792108542871592982),(649,981886983751221391),(660,133605831155925),(665,73752592536779443454320793),(669,475401317208959994908270387226),(670,1558296054712582170),(671,1540279456911474710),(672,1540279456911376406),(673,1540278906820018198),(679,68916704763853643288092819),(681,864787895008985224),(689,12618009843414642122777),(691,1116976276444995614),(692,106115489980568),(693,1053962173398212751),(694,119857236893723),(696,14832853184),(701,1121521666105114777),(704,9187577548526832779416),(705,9150639005139001679915),(708,1558296054712647754),(709,1558296054712647706),(710,12987084341976316444752),(711,1558295504352788506),(713,120410617675930),(714,990897483755503756),(724,247616118703174372530829410332),(727,1026942225773822109),(734,8633859946850014077069),(735,8412701700842472407194),(736,12765628834750780792858),(737,8966135548799832473746),(738,465523393786755840861655188370248951742470),(739,111225344855148633803726895),(740,4929100957977402162727608291549215),(741,316947410622438421332469669935),(742,12617969311018801094687),(743,316940156329556390618482655263),(747,576491542320398358),(750,194620672491619),(751,194621209395299),(752,1089998668676251814),(753,1094503917570711699),(754,15705358563),(755,16242229475),(756,1859759),(757,69518842685763405895426071),(762,124806650757288),(763,133604958503069),(765,120410617675803),(767,1042418959786412277015595376678),(773,132504976629838),(774,113262583840846),(775,869298093518168209),(776,931005871798895162593184219232),(783,106115422896298),(786,7627077366491404415415201427030088),(787,1121528264315543731),(788,59822521210098784730594229708680224808),(790,16644571256),(792,120409074057373),(794,616566683599825468032627966121),(795,1080992019110232232),(796,74962293209714411527602344),(797,1117024664621220008),(799,8486470663288824971398),(800,316944992623153177490748727310),(805,1053962164874338334),(806,1121529913650462902),(809,130305953980587),(810,886440030384621484793053626398),(815,1094484123408851079),(816,1639371844329504812),(823,1080994218401956012),(842,3022976),(843,13208337187768711700553),(844,9150512907648506642489),(845,1932092074401251350),(848,130307833077937),(855,576524531696025650),(860,576511335945879578),(870,1675403390463148084),(879,1117027414004367540),(881,576527280542253112),(882,299616249518986732075724759071),(887,199018785882147),(894,12886450363),(904,1099008064873668765),(905,316946806048744545341571121166),(906,3473536),(907,544997684231733304),(909,118761685672083),(911,10551893420373029634070),(912,6936818031167041331340),(913,14351864145614343323654),(914,2973999),(915,14499438098204019736582),(916,14647012050793696149510),(917,14315123789751604543522),(918,869297543829495962),(919,14942159955973048975366),(920,15089733908562725388294),(921,15089887040847405711394),(922,1278096),(923,9187577558973267247304),(924,1753174),(925,3514655),(926,3547451),(927,1914056233065988110),(929,614092012816036212538435092632),(930,931043344366741608341088698420),(931,12953428113),(933,33853944681719847509622818),(934,108202661326189092844003375),(935,1085495067505336493),(936,1400636528287465486),(937,1116998272918749241),(938,3547423),(939,14647165183078376472610),(940,14794739135668052885538),(941,14499591248083033849922),(942,41377150588619934404333561109649129642),(943,3187043),(944,136905506881720),(945,10884029392041627942946),(949,8965964399369407144070),(952,4722830383870988599310),(954,1094498968963571890),(955,869297544500707496),(956,8412584594056007590023),(957,14315123807345938333762),(958,824251650810216583),(959,3506368),(960,8412670174545703395463),(963,3547447),(964,4722848418613416288282),(965,1639371844329496620),(967,936862535235256395),(970,869297543762387097),(971,1121528264315601077),(974,12952510521),(976,31435871654542306642878486),(978,3547457),(979,118761685926023),(980,2028448957264014187361744988487686),(981,579425459663930101846375923726),(982,14647165200672710262850),(983,3252597),(984,14942313105852063088706),(985,15052993570294320398402),(986,3285347),(988,576493191252230170),(989,134156190752941),(992,963872582959571002),(993,74961887183172657987985472),(994,3481935),(995,3514703),(996,2028466291749516060052333485178886),(997,3187027),(999,1121523314298642585),(1001,284754017687192385712879280150),(1002,3449175),(1003,7969682571958972121223),(1004,3514711),(1005,653098920910135311),(1007,1504253408134668358),(1008,100062068129809),(1009,132504104444056),(1010,3514715),(1011,990878239617548315),(1015,80273610948709),(1017,13023977843319485694008),(1018,3514721),(1019,80273610948638),(1020,1035908187906162790),(1021,8633913996085943459883),(1024,73450582456316567458594962),(1025,4722884455657577725994),(1026,9187573048773214306472),(1027,8486326530506415587462),(1030,98967590600800),(1032,8966153565948462940307),(1033,8892253978219175354504),(1034,1085480769491648646),(1035,4722884455657577693222),(1036,8117274542246364078220),(1037,53199119343642451060572295),(1041,1080944184179867760),(1043,576524531696156754),(1044,3481969),(1045,53199193202678539496857735),(1046,8080642289268698595479),(1047,5050894460773731803735194545209366),(1048,70125667467947568205463687),(1049,1080969475833340078),(1050,4722884429266077171738),(1051,544999334170386520),(1052,75264598415572714405855416),(1053,702641815480746012),(1057,1116972981198831736),(1059,13872496542763753201752),(1060,3449191),(1062,1053922586415644778),(1063,136355885244595),(1064,264946674421302480245042307086),(1065,1121496923670519943),(1066,8080646800016091431062),(1067,1116998272918429726),(1068,3440768),(1069,4722762847470307696671),(1070,55616786497414924738887814),(1071,122408203798455938494070850),(1072,810742502202245148),(1073,9187573048774825017497),(1076,6936484731804904448048),(1077,1425454),(1080,9187320823554715820205),(1081,864791192133902366),(1082,1089987120515678387),(1086,58337017233056073467568159),(1090,1982578),(1092,4722848401019082522671),(1095,684627416971264024),(1102,8412584595705207955609),(1110,1288114707659669518),(1114,38689574294820702671994959),(1115,1094495670428213395),(1120,842269349062525062),(1129,576477796478664718),(1132,105565599760442),(1147,12322906976431257542670),(1149,85768014356507),(1150,819735405792378934),(1152,837749804301860922),(1154,864771402066083904),(1155,126455515504777),(1157,927840490828922958),(1158,70730130409265238119694479),(1159,576487143736950822),(1160,981864992377716826),(1162,1053944573828915243),(1163,1026919683100868776),(1164,7822338331537795268742),(1166,8633923006042299809964),(1168,32644945066118975328665614),(1170,4722830383871055749134),(1171,104579020079579251822182474),(1172,8633918497494601515146),(1175,109411771653779054783848495),(1177,255041945181199821217651351566),(1182,2744448),(1183,7969817698090674757768),(1184,8855473083357954695207),(1189,9150620988537844391975),(1192,106114617548957),(1214,65591900248762061748813964),(1216,8855504605810728960144),(1219,1121528264315642037),(1220,12886425658),(1222,12483526714),(1227,931005870987166365753912754266),(1228,9150666030035837517881),(1230,64473683330876377718920003313610309666),(1231,11142342363015744405542),(1232,6752197464743610499168),(1233,3408064),(1234,931005871429500872170928537630),(1238,576493741612023834),(1242,1121523313090437255),(1248,5755960661781489606698),(1251,1035926881885814886),(1253,4722884429816101527578),(1255,1099008613824159882),(1257,7674777866107433869448),(1258,1116991675178483832),(1259,59847953079089831810809991),(1263,102264782725178),(1264,515044718053547159299254493320),(1265,1116998822540845208),(1266,1094495120404390089),(1267,783705507583754289),(1268,83568722632727),(1269,12322934001327489499206),(1270,16643981377),(1271,196819561537571),(1272,125359158403281),(1273,886401642377635721902182555727),(1274,2548015),(1275,1117019159009239136),(1276,100949475365906288218857486),(1277,103366643605651),(1278,3449209),(1279,837722313356206107),(1280,968391031765778567),(1281,1026940026482163865),(1282,8486484160886587252763),(1283,5030631862443092946351995080081464),(1284,3088695),(1285,869297544366366874),(1286,508960090381549647),(1287,316949223900487379383126261798),(1288,1080943081916342302),(1289,3481959),(1290,576527279736946744),(1291,136905506914477),(1292,121510397894811),(1293,1058466873409683663),(1294,599232500292500697545736077446),(1295,1094495670428688586),(1296,1026940026280878283),(1297,12214345782),(1298,1026937277300465809),(1299,11142297321521979711530),(1300,828762948495417479),(1301,1094478076094898346),(1302,9187573055922724569288),(1303,4722830402015615115286),(1304,8412683683694915035271),(1305,75264635322574957832405161),(1306,121510732496924),(1307,11142315338119512449038),(1308,91282533294896190184472590),(1309,1179713),(1310,1094477525801844870),(1311,118211527385238),(1312,1094477526070321287),(1313,1099006964556718218),(1314,990898031430942860),(1315,7932928700348475007112),(1316,1121523864993988761),(1317,136905506832562),(1318,869293695404081198),(1319,103914385440826),(1320,990897483688345739),(1322,123314603015258981840576578),(1323,103914385440798),(1324,93693927983656080322551830),(1325,68916704736806203980669064),(1326,1026926830530494635),(1327,113256140496911),(1328,972895730905047175),(1329,3449143),(1330,3416379),(1331,103914385702970),(1332,1080977167783157775),(1333,6899915547366716153995),(1334,80273610948704),(1335,14765531309),(1336,120410416455834),(1337,3481903),(1338,1396217593001721878),(1339,3383607),(1340,1697887849535553558),(1341,12322785372643577421855),(1342,918831641232777354),(1343,68916852234211894783967389),(1344,117657945956491),(1345,3547439),(1346,75264635376617605148655798),(1347,923349533773119624),(1348,12953444525),(1349,1040432131183337622),(1350,125359158419656),(1351,2941271),(1352,1876156),(1353,133605428207773),(1354,16309330098),(1355,106115422896282),(1356,103366643826827),(1357,18136064262251954405949466),(1358,18136064257745605194104854),(1359,136905506963634),(1360,3416411),(1361,136905507012824),(1362,4828285576670432177931104467669742351640838158),(1363,16644055070),(1364,16644964481),(1365,131948912058399),(1366,136351656714294),(1367,132504104575133),(1368,16174817453),(1369,73147133372170714242826386),(1370,13825998926),(1371,13208413754460270542886),(1372,32340979549720044529565710),(1373,56220437682920203387068467),(1374,1053905541636317214),(1375,4722848401019082498074),(1376,1053968764360220768),(1377,599232499111764944048062873734),(1378,2089335797133173826439968242941962),(1379,8080597228530393317516),(1380,136354877939814),(1381,596756015861439356207826583692),(1382,118211795427475),(1383,1035930179346415643),(1384,14765465781),(1385,16711983288),(1386,203417369329699),(1387,842274297670213779),(1388,4462667441652123926058495919726737),(1389,128657693171867),(1390,3449203),(1391,792727552393306248),(1392,111829918476942290041921591),(1393,12618036865563303231567),(1394,65289669010057027776749704),(1395,102816753819802),(1396,16624574905800796888285198),(1397,869296994879168658),(1398,1026919682631098536),(1399,2170465435547780508135207559380998),(1400,13208332681418425950255),(1401,3416435),(1402,247614002861602096447494873094),(1403,11142315338119445266446),(1404,2028404386284037923464322595749894),(1406,120410080764061),(1407,8929210537655118545042),(1408,972895731106103367),(1409,544988887400505424),(1410,1400676665629884454),(1411,111225640025575111036100625),(1412,11437499272096421175334),(1413,29922832695026112912244742),(1414,4624906904185382819165433150668936),(1415,15839494261),(1416,837732759052410931),(1417,14764908605),(1418,134156593750236),(1419,13060772240176380764199),(1420,12953493648),(1421,14765433011),(1422,129757070450845),(1423,1117027414004408500),(1424,7969930299079226622057),(1425,118207567044679),(1426,65289816381322892860866696),(1427,113259361722383),(1428,120410080518298),(1429,8855473096552094556231),(1430,1053963823470985419),(1431,38689426612764127604891659),(1432,3481963),(1433,9187523509178924015769),(1434,9187573047676253159636),(1435,73450656099160081296490635),(1436,3416427),(1437,132505916629165),(1438,1035927976296177703),(1439,4624936612328326437093035213947016),(1440,16617195862012035674647215643683971087),(1441,8670960620924479029388),(1442,8855365002463449587776),(1443,1612416766616289350),(1444,134155184119995),(1445,13577871088677286715472),(1446,1094495120404332698),(1447,1026942225639637192),(1449,1035947225669755014),(1450,4722848400468722704410),(1451,12322888959833724805134),(1452,8855274878243026100282),(1453,1026942225236975816),(1454,1630433370859986986),(1455,1896079222515712050),(1456,12953493680),(1457,12618090910408166268950),(1458,2028404386284037923462673126735878),(1459,7121222421509420777611),(1460,11745435792),(1461,9187568539678109270162),(1462,1094477526070509718),(1463,39881505337821465389931389586980069390),(1464,869297544030929050),(1465,16107184158),(1466,1876160),(1468,1094495120471548054),(1469,129207314784410),(1470,15436284006),(1471,846824134927031085112714854422),(1472,9187573048775630291116),(1473,120410617782426),(1474,1094498968359362743),(1475,70730204155683842242002974),(1476,4722848418613416312911),(1477,2028466290842674116885172300431366),(1478,8634067138824709456076),(1479,4422075359652815110169665919967246),(1480,7505387856700126030729720984199195),(1481,7969961829221534875678),(1482,12953518237),(1483,11437373171306787553299),(1484,810745251450986526),(1485,1035925232752582790),(1486,133605831123122),(1487,1040432130579177622),(1488,100616656593031),(1489,1573016),(1490,6789090952341408063623),(1491,91277847448039477437923375),(1492,6899911046515867697290),(1493,12952477745),(1494,8154397743114857177230),(1495,1085473625686343849),(1496,1932087675817869326),(1497,1094495120403849351),(1499,886401642377635721902182293551),(1500,2596396037224760788993072257359898),(1502,4722884447410435317786),(1503,13208413754460270772294),(1504,864753254150823966),(1505,16712081564),(1506,136905506963666),(1507,136905507045596),(1508,94904624852840169098043423),(1509,1103514964244193426),(1511,12886450349),(1513,1121530461929537689),(1515,11437373169657520209951),(1516,1116991675178483841),(1517,1099010266179010764),(1518,100949475365906288218857546),(1519,1040450275608510671),(1520,869298643475431520),(1521,106114483200145),(1522,12765664862997775466522),(1524,9003105606939157643476),(1528,126456722931809),(1529,94907281256061970101428255),(1530,120960976576539),(1531,12953550905),(1532,7674768869354344947848),(1533,134155184070813),(1534,106115489988665),(1535,2028466291749552967052931537059858),(1536,1573008),(1538,616556708338301992328339243176),(1539,132504104689837),(1540,15369650290),(1541,120960977551387),(1542,9187541523578440220872),(1543,132506923532469),(1544,1117025764334338260),(1545,118761685377159),(1546,936852637952909448),(1547,118211594018951),(1548,125359158263965),(1549,12322934001327489499150),(1550,9187573055373908082865),(1552,132502694854686),(1553,12953452701),(1554,8929206035155875692742),(1555,132504104698001),(1556,132504104444049),(1558,62476312249936261170533370821792563266),(1559,103375480398456633684475911),(1560,931043344366741608341088960596),(1562,106115221553309),(1563,972895730301067417),(1564,10588949044705781800982),(1567,828762946549137542),(1568,8412584596254762442891),(1571,7674710322558048206879),(1573,869298094726283417),(1574,106115422847129),(1575,106115422830746),(1577,8929066404872709161106),(1578,8929070911222122463402),(1581,1058449279075721355),(1582,8929215044004330766538),(1583,91281500304216125042147366),(1585,70729097265498520244568235),(1586,1058452027854921882),(1587,8929264583050610270409),(1589,13761721467540317995042),(1592,12765561280206010277919),(1593,136905572950073),(1594,1121521666105204940),(1595,136902151110809),(1596,136902150955161),(1597,1121523865061171353),(1599,12953518129),(1600,129757137608861),(1602,134155184070837),(1603,136903963140277),(1604,8929070911221921120426),(1605,1090000867967975594),(1608,7969817691493336531089),(1609,1062978719843696715),(1610,38689869442725882091987023),(1611,9187573053174482428104),(1612,8892393620597372199057),(1613,16376365229),(1614,1974499),(1615,130306826453197),(1619,1245328),(1620,6494033123002691993736),(1624,132505916514461),(1629,8412701696994047139994),(1631,9150648031032437604531),(1632,64383048328715367900954771),(1633,1080994218401956011),(1634,911186135677808726171221499951),(1635,121510666248348),(1637,106115422691473),(1639,136354006221005),(1640,1117020815256895700),(1641,851282596369686674),(1643,1040449725315375251),(1644,1121530463137489065),(1646,968374537145409671),(1647,106115489931417),(1649,136903694680245),(1650,9187577556774378307793),(1651,133606502006965),(1655,1099010266178748593),(1656,58337312398983898271449119),(1657,128655746220063),(1658,1117024664621359281),(1659,111611974123661),(1664,8486466157489234174016),(1665,123615100291544634567647238),(1667,102816485294234),(1668,1094502817254269129),(1669,120409073991837),(1670,102815746990234),(1671,981904030141407378),(1672,136905372303390),(1673,120960977551507),(1676,12214255641),(1677,106114684625049),(1678,106114214731921),(1679,12953493657),(1680,106115020071065),(1682,990895282651816076),(1683,869296444452053046),(1684,927847080649941007),(1685,100949106358957323512569887),(1686,1026941125658214554),(1687,7933036814230610911367),(1689,837768498281513018),(1690,1121523865061097589),(1691,98967590600734),(1693,1117025764334076084),(1694,1103514961828012178),(1695,864790096045736000),(1697,102816753819818),(1699,995415378779332754),(1700,7969898747490334834823),(1703,119859653124186),(1704,91276150149420264703877134),(1708,224308023312483),(1709,12322906976431257542726),(1711,111225640025577860217970735),(1713,73146948904731627220058258),(1714,102815948316811),(1715,136905507045564),(1717,53199082445646305766228104),(1718,12953542832),(1719,106115422945461),(1720,2028466291749516073564784185065478),(1721,1099010266178748588),(1722,73753330280427306270163115),(1723,1080970025991839919),(1724,136902151110825),(1725,7969961829223346929810),(1726,788210208870621214),(1729,1058466873409249419),(1730,932325396946477086),(1731,13577348635934797389872),(1732,9187397382547679944840),(1733,1085466478122246174),(1734,7969898747490334834833),(1735,26599578134329822517215302),(1736,106115422945456),(1737,105562780737566),(1738,136905036882101),(1742,15705047146),(1743,10201342017),(1744,990912328639144093),(1745,13208386729564038815782),(1746,7674624743720103297160),(1749,1117024664621359272),(1750,13355929156955920621615),(1751,990887036314665105),(1752,4787193425973211725245750300614796),(1756,136353804386393),(1758,684613670324084766),(1760,131954281152609),(1761,106115221299230),(1763,972895727415115923),(1764,8597218685024632193230),(1765,1094503367748239538),(1766,106115221545133),(1769,869298643206905886),(1770,1085473625149415454),(1771,1121502422503882782),(1772,846779546430816403),(1773,7969822201690302128264),(1774,1053939631262097546),(1775,108202698242195238399959087),(1776,224308023345251),(1777,599232499111769452597506064552),(1778,136902151151773),(1779,101167351849095),(1780,136905507012792),(1781,9187573055373639614631),(1784,1035890043547951183),(1785,869298643475431454),(1787,1117010367815032890),(1790,869295894427836446),(1791,9002839832431151603742),(1793,13355924648408021327914),(1794,9150688575523980214422),(1797,13651113095330339184727),(1800,1026919682631073959),(1804,8412557571358463312011),(1805,1121502422705234089),(1806,4722776353871411855374),(1808,11437373169657520111647),(1809,1094495120471548039),(1815,68915671629080378624761991),(1816,85222285762590),(1819,136903225057464),(1820,7674777890850203615367),(1823,1080943078694838302),(1825,864771402066083937),(1826,1035941169831927838),(1827,11437499272096421175318),(1829,119859250946183),(1830,856757874586225719177231654943),(1831,810742502202212376),(1832,1053941280395296874),(1834,963870385950048399),(1835,8486430115490425069607),(1838,106114617516185),(1839,981897975645864011),(1842,950361788171845811),(1843,1819518574713471015),(1845,3506304),(1847,8855301948225745174700),(1849,594274090083935937876026572940),(1850,106115489980561),(1857,6863017558368784269427),(1858,411078048925814595148352666896638757109794),(1859,123617129618052973334986786),(1860,120410617389210),(1862,8117490716677812420753),(1863,1914089222441812010),(1864,117570471193471488694116358),(1866,8966135553199758000274),(1867,132504104698031),(1868,7674750854955567030412),(1869,133605830647955),(1870,117570471175457090184601610),(1871,7121240444704224657556),(1874,14631305306),(1875,12765628834200420605963),(1876,112443752355270242096021554),(1878,3408000),(1879,576493741612089370),(1880,3539072),(1881,6789217056979600720008),(1882,136905506914492),(1884,13872496542763753201720),(1885,13873054991866326212664),(1886,990891434361176217),(1888,136902151209141),(1890,1121529913650028701),(1891,6899906528621179781254),(1892,869291496649850976),(1893,842259452384034912),(1894,503637843795665278203456558679590902759458),(1895,1121529913650503862),(1896,104580717400684026562592794),(1897,7674552679528794251400),(1898,6789163011584847675537),(1899,824242854582894622),(1900,8634098644228005576842),(1901,1121529912375025817),(1902,113643491624268673533354039),(1903,995412625906122888),(1904,13208332681419566997542),(1906,1085497266528452713),(1907,1121530463137374361),(1908,103915124400186),(1909,7084360466806669582367),(1911,1080962878159519856),(1913,111829881506892948957519927),(1914,2008154161005492309167694952914954),(1915,435802349553976100503210213406),(1919,15771418720),(1920,133057081778349),(1921,16173875230),(1923,108203104088588605979025455),(1924,6641625096038661234719),(1926,102265051160634),(1927,1053948423730757738),(1929,128653330301025),(1931,136354072633434),(1936,73450656238788712510881960),(1938,837748702038147103),(1939,8855491099955487432747),(1941,927843781712404495),(1943,106115422879901),(1944,810742502201221149),(1946,106115422855313),(1947,132504104665261),(1950,6789108968389319221384),(1951,981883686357368922),(1953,85772108308511),(1954,10470228065),(1958,810742502202146832),(1959,869293696008462448),(1960,136902151053457),(1963,8929075414271926919334),(1965,869295894763380881),(1970,66800715464475091397607563),(1971,1040450275608486038),(1974,1103514962096447634),(1977,11585257889863274291250),(1978,106115221356641),(1979,106115489964203),(1981,9150512881256066572303),(1986,68914564689311472878231689),(1990,1573020),(1992,73450582442805770187129014),(1996,7969961800084342595720),(1997,1080977166776803358),(1999,96718788444595699669467183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac5ed85b501c5 0x3c408a88e116fe 0x211c1a186c7067e 0x25d433f89710e2e) (w 0x19ec27088450cea 0x2e8a0dcc01b0196 0x25e4429851b8036 0x1f64015802f0372)) (q (w 0x19fc33a89711cd6 0x259c48280cb0cf6 0x6c4b5402b8036 0x243c14a80ba805f) (w 0x90c04c81ed0042 0x19ec0bb894d12e6 0x81a010c0cb093e 0x2f1c38389790d8e))) (q (q (w 0x11e42da83568373 0x191c32c81b9091a 0x6e600d8973089e 0x52c0a68cbb1179) (w 0xb3c2e48b5512d2 0x12e471c802d0682 0x25c44b788e10372 0x90c33a89750cfe)) (q (w 0x21140bb894d12e6 0x19ec38a8b3109c2 0x6c065849f023a 0x127c08e80990042) (w 0x172447040218036 0x2d540a585bf12d2 0x12bc5128b9d059e 0x25cc2f2802109aa)))) (q (q (q (w 0x32c33d867f02ee 0x127c08e894d12de 0x259c015802f0036 0x1a4a010c01b120a) (w 0x84087402b8d2a 0x51429886f88043 0xbe08a803306d6 0x2da0a2c51f0281)) (q (w 0x330c58e40b79bba 0x6ac33d81bf1a16 0x6ae33a849f023a 0x26ac4e88e0b1335) (w 0x23d20dcc5f30bda 0x23e21a0c88300fa 0x14ac3c044af835a 0x1df46488031199e))) (q (q (w 0xb2c16381e30446 0x26401981150176 0x146c08786750036 0x27c5f889f6858f) (w 0x27b406582a10056 0x172655588f48597 0xb1c25d82cb8596 0x1c010801b0cea)) (q (w 0x146a163c86b000a 0x1a0c08782c7084e 0x18dc2bd802e858f 0x135c26a84d3144a) (w 0x264569867b016e 0x2ea421380330522 0xbe08a836b000a 0xe845128da502e5))))) (q (q (q (q (w 0x19d411483c50db6 0xb940178ad30012 0xcc1b5826f0676 0x140038427022a) (w 0xa4408780990356 0x3012017c51b058e 0x19d419d8229062a 0xdac429820f040a)) (q (w 0xbe341802f022a 0x298205bc7d90a7d 0xbe28d802f0af2 0x28c45128a871a5d) (w 0x2dd40198099084a 0x5ce08a8a010036 0x2c20d5c35d1d65 0x289407581410a4e))) (q (q (w 0x32a40388271016a 0x3ac20e857e841f 0x8143be8c910062 0x2dd40d5820f0012) (w 0x26401981731f1a 0x454017801b021e 0x43e29281448063 0x51620e80390899)) (q (w 0x9aa018c0310a35 0x2e1474a80dd01b2 0x1c64787417385e6 0x1c0c360420f8196) (w 0x1e244c5422999a6 0xf1c515426b937a 0xeec44e872c8523 0xeec44e839a858f)))) (q (q (q (w 0xc567608a5c85cb 0x309a1aec14b1415 0x2ee4196439b8776 0xf9c1f483a70686) (w 0x1a8a20eceb10f0e 0x7613c8277003a 0x128a13bc5870949 0x342212c4ef0202)) (q (w 0x24aa105c20b041a 0x67a106c01b0d02 0x113c5c8442782be 0xb5c27586b48947) (w 0x207440f87230f5a 0x87c34586610e96 0x10d4026801904ca 0x2a0c6d1828b121e))) (q (q (w 0x2bcc38a8a131d62 0x176c17884831d5a 0xb5e49e8d5a843f 0x10d637483dd0d25) (w 0x157c2ea8d710949 0x1f1c2078a2f0a86 0x162a275ce6b0fb2 0x14f22bfc5d10a72)) (q (w 0x12a22c5c4a50ba6 0x16245c5808b0822 0x157c2ea855b0ba2 0x150c060857e8abf) (w 0x3062078ae30abe 0x35c213bc2770b19 0x1284255845703f2 0x12f42e9877b0ebe)))))) (q (q (q (q (q (w 0x1fd450982770982 0x13b43bf87150fca 0x16320fcc40f09ca 0x221213bc5a5097a) (w 0x367c45044a18c9a 0x13062da8a448957 0x22aa2afc7751109 0x1c6438e88af0802)) (q (w 0x20d45fa86ae8aff 0xafc784463785b6 0xf9c38586618636 0x1a2e2da83d1172a) (w 0x19861f2866107cd 0x225c450868b1115 0x22847a28ca70956 0x1a567a288a08d17))) (q (q (w 0x15640788b0114f5 0x283446984e30f8e 0x23426286b91cd6 0x1caa367c88b0afe) (w 0x3abc19486e98612 0x9741208b651d3a 0x17ac4928771053a 0x3c40828045114e)) (q (w 0x228c44c888d11a6 0x372a022ceb10f0e 0xb3c16d88850cf6 0x19fc45381f7065e) (w 0x1e1c27180450336 0x6c4498eb10d72 0x228425588970afe 0x116345889f02be)))) (q (q (q (w 0x3d445f18de51c9d 0x1b3c022889a8bd7 0x57c25588971142 0x116445868b113e) (w 0x3abc4d6821515f1 0x2d841d381051c9e 0x2abc1628c27083a 0x228c44c80451156)) (q (w 0x6c44988a10afe 0x227c0af84ab112e 0x107634a888b0d16 0x225c34a83d10ad1) (w 0x1c3a367c8910956 0x19841f388ab1696 0x16842e983d1184e 0x138441286cf083a))) (q (q (w 0x1a5444588a10afe 0x1f6a20ec4ab112e 0xa1c4478691006a 0x59c32c8c19030e) (w 0xc0c5a48c5b0472 0x22ac6a1829515ce 0x278c33088911ae6 0x309c1f283e70bd6)) (q (w 0x3d0c65385691e6a 0xd6450857f114a 0x35d20c3c57f1141 0xaac3bb83b70db2) (w 0xef46b682b5055e 0xabc6bb87768aff 0x17ae1de83e7056a 0x15fc2f58249039d))))) (q (q (q (q (w 0x1c744a1457f8036 0x3ddc0e745eb9292 0xdfa330c3bd0036 0x6c1f283e710e2) (w 0x270a34ac1e5077a 0x1b3e47c88870362 0x21b43758a0917ad 0x1d42381c1b10ac2)) (q (w 0x21e45eb810900fa 0x1632381c7031286 0x23ac50885610fe6 0xb3c36386cf0e06) (w 0x16841ce8aa90e12 0xd0c1bb82750296 0xe7c79a8a6f14ba 0x1ce41f283e7180e))) (q (q (w 0x19840f283bd1522 0x1a542bf801b10d6 0x1934328875c8aff 0x1b446b38d731d9e) (w 0x15fc1de8a910036 0x2974644464d8802 0x2a44326801b0ca3 0x1b3e36e8661877a)) (q (w 0x1b3c330830f0b01 0x160418a839c8b03 0x26a22c0c3bd1522 0x262a330c9b30e3a) (w 0x250c43c89bf0772 0xee626489311376 0x19342c08c870ca1 0x16061de8a910036)))) (q (q (q (w 0x350c5738061139d 0x6c1bf831b0606 0x312c1de83e50b02 0x24521bfc3bd0afe) (w 0x160c2008f270e3a 0x1c74107457f90d6 0x15fc065420f937a 0x1f542e2457f84fe)) (q (w 0x1fc5b745818ede 0x160e24f89491106 0x1dda326c4010195 0xf941f38d430456) (w 0x19460658c07077a 0x1e5c1f38c1d1911 0x15fc3288aa9077a 0x15fe11c80cb0036))) (q (q (w 0x2a9a0c3c1870195 0x32c00d8aad0212 0x32c18783e48ca3 0xb0415d840117b2) (w 0x2c6ee46cf8196 0x33bc3cb8c891a7a 0x1c0e60e80cb0036 0x3074381879705f5)) (q (w 0x9fc065801b1552 0x23455346cf8d9e 0x1d461f380ca8e07 0x1c644b046cf8d9e) (w 0xdcc76a471992aa 0x35c06980e30e6a 0x10046698bd9154e 0x6c1de83d1079e))))))) (q (q (q (q (q (q (w 0x34e36783110196 0x2f142f28a330be9 0x334c17d80df0da2 0x6c55483bd079e) (w 0x1b3c06983110196 0x289c5d58b0881a7 0x1e4c3c88a7314c6 0x7dc06582db071a)) (q (w 0x242c7018f3e81bf 0xc46362888485f7 0x2212362c31b07c5 0xf2c5ec46cf8db2) (w 0x182a3aec0cb079e 0x1a9469d460b8cea 0x32c16083e68ef7 0x113c5a68f168f03))) (q (q (w 0x129c47b814b0e72 0x29943e3839116ae 0x1fc145876d0ee6 0x7dc25d815306c2) (w 0xd86065801b155a 0xd8435186330825 0xb040f180d3173a 0xe9c3398ac90bca)) (q (w 0x83c3c083bd0e32 0x32c200857f0c16 0xb6c3818ab886c3 0x32c00d8aad03ee) (w 0xe441b088848723 0x1c641d386731592 0x182c1078781077a 0xf9a1b0c0cb0802)))) (q (q (q (w 0xb0406986bf0e02 0x17f42f280cb06c2 0x18ce3398ac88723 0xe4606584010722) (w 0x176c14587250c89 0x1c0c319870183ee 0xd8432c8391110a 0x2ab4107860b0afe)) (q (w 0xd86065801b0802 0xf9a1c8c5b50e69 0x10041b0875d0d3a 0x19442a146338196) (w 0x2f6436c86c309c6 0x103c6ef86150e9e 0x212478b87750e72 0x22143b784570faa))) (q (q (w 0x7dc380828b1242 0x34c2bf85e51592 0x6c556820f0c16 0x18cc065840106c2) (w 0x13a438c46338ce6 0x176c38486c7123a 0x34c13f86731592 0xa5400d8aad041e)) (q (w 0x2f6467388850afe 0x1c0c31986590576 0x10041b0875d0c16 0x1b145ec44e98196) (w 0x10043ae8f010e12 0x2f62328c6a50196 0x19444428ce71562 0x1c0c319865909d2))))) (q (q (q (q (w 0x32c20083610eba 0x23ec76843618c16 0x318c30f44e991d2 0x257c38e89548c17) (w 0x234438e88c68c3f 0x5343308e890c67 0x52c2718b731792 0x187c16d83930d66)) (q (w 0x2aa42f58c1d110a 0x33bc363801b041e 0x1db45798a6506c2 0x182c2bf8295050e) (w 0x32c13f80d30ea2 0xe4e60e8884841f 0xc42328cb650719 0x1a7627185d90d5a))) (q (q (w 0x1e4c5398c7f050d 0x2aa2356c57f0196 0xcf46f446c386c2 0xe3416d8885153e) (w 0xddc2f5861f0d5a 0x34c2bf801b0d86 0x83c1de83a706c2 0x1c7440640d38196)) (q (w 0x6845b9433d9dde 0xd8431981870343 0x34c065820f07a2 0x21e438e834081a7) (w 0xcf2107cb7300fa 0xd0606582b9057e 0x1d441e78f510679 0x261c069820f0682)))) (q (q (q (w 0x34e1b080cb0d86 0x35e41f383cf0679 0x1c744ec420f8196 0xb541c743619376) (w 0xdbc19e457f875e 0x111c3328b4e8d5b 0x1b7437a87090e16 0x1b0e065836f0796)) (q (w 0x109a362ca4b1109 0x7941074427811a 0xdd4356420f8c9a 0x83c1f486ad8196) (w 0x2f1a107c0cb0c9a 0x8bc19e46d985ee 0x31d4380cce30df6 0x17e433386650d5a))) (q (q (w 0x1c022fcc64d01a6 0x2c2c5af47018d5a 0x3ec07a83470f22 0x2a6c1c7823b0482) (w 0x55416d80df153a 0xf441de86330c3e 0x19342f581f7074e 0x1b1c1f280cb0036)) (q (w 0x61c10a822f0dea 0x1c043618579067a 0x193406986ad15a6 0x3b474f40df8196) (w 0x16ec5e58dc91666 0x1234005806318ea 0x1c3436d8c8b08ea 0x79c1e787bb04d2)))))) (q (q (q (q (q (w 0x1b6444280df03ca 0x19e41b0820f0bf2 0x198406980cb0cf6 0x68431940df8c9a) (w 0x61c333870d0b6a 0x34c1f183770d5a 0x3b6065864d01be 0x18d207ac25516f5)) (q (w 0x179a07dcad318ea 0xfe433280f5192e 0x1ab419e8ad301f6 0x193406583cf0796) (w 0x3d606f80d30cf2 0x16446e48b33194d 0x15d438082691916 0x1b7454685b10682))) (q (q (w 0x17e4384870d1ace 0x19ec07a8a9101da 0x193406580df0cf2 0x160c4c940df81a6) (w 0xae426483b90e3a 0x1ce4326827f052a 0xf9c065801b01be 0x32c1e780d30cf6)) (q (w 0x1cd206fc0d30cf2 0xfa41e883cb0682 0x193406f86ad07ca 0x19c406940df8196) (w 0x2aa2069c0df1552 0x32c069886b1d2e 0x386c3cb833c81bf 0x1004069886b0556)))) (q (q (q (w 0x32c1f380cb01be 0x37c20086ac81db 0x31d467140f58196 0x37c3618ce281f7) (w 0xcf407a80ed1522 0x32c06f84011c36 0x21ac54480d310d6 0x2aa206fc0cb01a6)) (q (w 0x34c435820f0cee 0xad4157833c81db 0xf3c069886b01da 0x32e06580df0796) (w 0x37e3c380d39d62 0xcc447c40ed865e 0x556408888481eb 0x130c34983dd1429))) (q (q (w 0x32c27088250c42 0xd544a880e2830f 0x3f4255818a8343 0x83e25588968317) (w 0x2e6210ac2b318ed 0x95615682b11dd6 0xaa15ac0cb1f3d 0x71c574402b8196)) (q (w 0x1092198c1c90396 0x2ffc253433d82b2 0xd1e0468a7b0683 0x20d416d828306c5) (w 0xae459342838196 0xd861b78d6e86ab 0x36541bf866501f5 0x3ee1b781e9130e))))) (q (q (q (q (w 0x22121b1cdbd11f1 0xbb444243b98a02 0xbbe177888485db 0x22121f1c6d51109) (w 0x1af444244258d7e 0x129e360888488eb 0x2212261c6a50dbd 0x1adc4424501947a)) (q (w 0xf7e06583de8aeb 0x143a17ec6a505f9 0x1b44442450f8d4a 0x164636b88848b07) (w 0x1bb22f5c0cb0dd5 0x32c37345f98196 0x13ee27d88848c3f 0x143227fc4ff1109))) (q (q (w 0x141c442450d8d4a 0x141628288848a0f 0x1a42310c6bb1109 0x32c34646338196) (w 0x1936065868e8c6b 0x22122c6c0cb0b19 0x1b4c44242f385e6 0xbd617a88848cc3)) (q (w 0x2212333c0cb0d25 0x1a942f3468d969a 0x1a3e3528b1e8bcf 0x22122ebc0cb0bad) (w 0x2db44424691978e 0x1ab6065885a8d27 0x309235bc6a51821 0x32c2e746bb8d4a)))) (q (q (q (w 0x138606584e08b9f 0x189235ec0cb0dc5 0x48c44246258196 0x1afe06588588247) (w 0x39aa360c0cb1d59 0x32c38a46c38196 0x1b4e0658b888da3 0x1ee236ac0cb1861)) (q (w 0x2e7444246d78196 0x1b763528c668db3 0x221236fc6a518b9 0x32c64a46e397d2) (w 0x14a629488848dcf 0x2212092c6a50249 0x200444246eb916e 0x1bd63528ac28ddb))) (q (q (w 0x30b2380c6a51565 0x32c40b47038196 0x1c663528d628e2b 0x221238ec0cb104d) (w 0x388c4424725953e 0x1d766b388848ea3 0x22123b6cde91109 0x325c44245c38b86)) (q (w 0x1dd60658eae8ee7 0x22123c0c9e51109 0x32c70e40cd819a 0x1e463528c8a8f13) (w 0x22223c9cd091109 0x3ad444247b98196 0x1d863b088848fb7 0x2212267c4cf1109)))))))) (q (q (q (q (q (q (q (w 0x3a5444243eb87d6 0x1d1606587448fe7 0x243a3fac0cb1005 0x32c49248018196) (w 0x204606589ac9007 0x32222e5c0cb0b95 0x32c50748178d4a 0x207e06589ca903b)) (q (w 0x3812413c6a51bc5 0x32c50348538d4a 0x216e3528f5690b3 0x2212438c6a51e01) (w 0x32c50a48899bd6 0xb8606582e0911f 0x2872256c6a50959 0x2cdc44248918d4a))) (q (q (w 0x226674d8884912f 0x1dc217bc2f71109 0x3e4444247718196 0x229650f8884913b) (w 0x22121bdc37b1109 0x3b14442476b8ed6 0x17fe2ff8884916f 0x2e1a35cc0cb0d71)) (q (w 0x32c38948fb8196 0x24160658bbc8e27 0x22122f0c6a50bc1 0x1a9462a490f9e42) (w 0x24860658aa4922b 0x11da077c0cb01dd 0x2cd444244778d4a 0x24ae5e28884924b)))) (q (q (q (w 0x221249ecaa31109 0x218c4424949945a 0x20d6065883490c7 0xbc24b3c0cb145d) (w 0x32c0db42f18196 0x22d606588b4836f 0x234a108c6a50421 0x47444248d38196)) (q (w 0x25be3528b6a823b 0x314a090c6a50241 0x32c35749778d4a 0x261e52088848d5f) (w 0x2f2a4cdca951109 0x197c44249a78d4a 0x73e35281ce8cbf 0x22124d6c6a515fd))) (q (q (w 0x201444249b3942e 0x272e5c08884900b 0x22124e7ca931109 0x32c1b2439f873e) (w 0x27460658b5486cb 0xd6a4d2c0cb1349 0x32c147435b8196 0x270606589c0851f)) (q (w 0x22124f2c0cb165d 0xa4444245f78bee 0x20e641c88848523 0x2afa1dbc3b71109) (w 0x178c4424a018196 0x8a611488848bc7 0x1902135c0cb04d5 0x1a940dc46418196))))) (q (q (q (q (w 0x88611088848373 0x3db2503cb791109 0x1a9443a4a098d4a 0x21d654288848d4b) (w 0x22120b9c1731109 0x32c10f4a0b9766 0xb5e06582d6843f 0x13aa21ac0cb0869)) (q (w 0x32c0fc44eb8196 0x9de065827683f3 0x2212065c0cb0c6d 0xe04442463799ce) (w 0x283e76d88848703 0x25ca174c2e91109 0x25a4470894d1792 0xef474b8d76910b))) (q (q (w 0x285e2ac86f8942b 0xac615882ad0019 0x287636885db1d1d 0x287e4ae871512b5) (w 0x23c44798abd1b59 0x58c18686ae9457 0x28b6069873d05aa 0x28be69281790325)) (q (w 0xd7a518c6171b45 0x3c1c49b435f83c2 0x1c42519c95d12b6 0xd7c741466d8cda) (w 0x290616d85d6947b 0x67a522c2db13a1 0x1f5435f4a4b8112 0x2d2530cb6314a7)))) (q (q (q (w 0x34644494a858272 0x23740d389429127 0x1f863f089429527 0xf441f28be31a4d) (w 0x1f844368a231272 0x1f864498a931172 0x112224dc49b0cdd 0xdf2449c3ff0a5e)) (q (w 0x138c23a4317862e 0xaf415d81a29173 0xa7c4994a238b6a 0x26544438f7b098e) (w 0x131e50986d0853f 0x136c35186151bbe 0x2ac44ca8979053e 0x1ce44e1893513b6))) (q (q (w 0x19ac33986770cea 0x21e426d86a2853f 0x19042ff807f0c2a 0x262c59e89bb0d7e) (w 0x1fe191896b137a 0x212425d8ee50c0d 0x168420786bf1606 0x19ac33b886b03ee)) (q (w 0x23340de89708bff 0x1fc30685ff037b 0x19cc14f8ab110d6 0x288c33886750cee) (w 0x2a342da866b0e72 0xaf40d1429f83ce 0x1e4c3c0874f0d46 0x19ac0f38a8d053e)))))) (q (q (q (q (q (w 0x22642cd429f8b6a 0x340424c45ff8b86 0x1f5439c86bd069a 0xa6c77a460d8d7e) (w 0x2e5c4f2874d05a2 0x26ec3dc83df15ee 0x1d4c4de898b167a 0x18342b087c112d6)) (q (w 0x2a0c3d283230e72 0x1afc42480d30f0e 0x19dc435825b01ea 0x32742ff84e30772) (w 0xe9c65886750ce2 0x2cec64d86c7079e 0x19ac14f870d0646 0x17fe0a981a2853f))) (q (q (w 0x1a8a14fc673053d 0x9c4606862f19ca 0x26cc2c1875d0b62 0xa7e33581e7053e) (w 0x68c26dc4db1931 0x19ac0f38a8d0c5e 0x183614f88710b6a 0x1acc0a584e31a59)) (q (w 0x21ac51982db103e 0xc8c30a862f0cee 0x2b7442486c703ce 0x326c33986710d7e) (w 0x2cec335870d074e 0x1a8a320c29f0c1a 0x9c436d86410bfe 0x18343868cb11936)))) (q (q (q (w 0xa7c438866b03ce 0xf544388f8c8bff 0xa7e14f85ff072e 0xb6c4b087c10d79) (w 0x50c07885ff8bae 0x77c19181e506fa 0x21145b189968c1b 0x391c3c28a770fb2)) (q (w 0x183446c8db90316 0x331a0c5c3230e72 0xa7c0c5460d87aa 0x183435b418b9562) (w 0x18361fd866b072e 0xaf431c4641853e 0x101438881a309b2 0x79c0ef81e50986))) (q (q (w 0x1aba36dcab10cd6 0x17fc3e0853905b6 0x14c438880f50d7a 0x19ac0c586410db6) (w 0x3e3207acab10e72 0x1b1c558866b0e22 0x3d614f860d01ea 0x111c3518271072d)) (q (w 0x27c42938ccf080a 0x1a3c64d866b03ce 0x1dea07ac1e501ea 0x19ac07a81e5078a) (w 0x62e2b086bc81eb 0x1fa298c07b1005 0x164420286750ce6 0x79c338866b0e12))))) (q (q (q (q (w 0x300203fc18b10d6 0x136431c418b9562 0x1fa26cc5bb198e 0x16e436387390cee) (w 0x164415e84d90c5a 0x19ac14f870d0e12 0x3d4558818b03be 0x305401e863880ff)) (q (w 0x7613881df003a 0x129c06b88930369 0x164438385210452 0xdf40d1801d02a6) (w 0x1fc1e283d5079e 0x77c0f2832301ea 0x2f3a00ec66b03ce 0x19d417b407f879e))) (q (q (w 0x3d633583970e1a 0x7614f801d00fe 0x298422b81eb05e1 0x25cc11c89670ebe) (w 0x1a644b689030e56 0xd242b0867104fa 0x19d40d98109069e 0x18b46a78071057a)) (q (w 0x96c7c68c0110ae 0xa7c07a87390cd6 0xc8c558801d0ea6 0x1fe5e1801d80fe) (w 0x32c207ac62f09b5 0x19ac0f380f51832 0x100403f8c0101eb 0x1f4401407f803a)))) (q (q (q (w 0x68e26386048317 0x20f440786291d51 0xd141a587590e66 0x9f6265858c836b) (w 0x298214fcb191801 0x3cf439c855901e2 0xc0c31b8a471bb6 0x33ca1bec3d3007a)) (q (w 0xe5e55a88fb0da6 0x138c27682ef094d 0xdf433186ff072e 0x1ce42da8ea50b42) (w 0x2dd460c803d14b6 0x19d42dc8ba31802 0xaf403880bc85df 0xb0c40a80ba857b))) (q (q (w 0x19d417782bd001e 0x2e8c60c8153007a 0x2c0038c0116ea 0xdcc00742ef8b6e) (w 0x2a441bec44906da 0x1dc072818d01aa 0x1f8400e8c29194e 0xbbc00d840107a2)) (q (w 0x232a177c00b0b72 0xf164dc88ef034e 0xb140a98e990809 0x136e37284a689b3) (w 0x364461837f1176 0x2c00384b50226 0xdf22c6c40111aa 0x16b4462858d01ce))))))) (q (q (q (q (q (q (w 0x168403c84d90a5a 0x124c209458d8016 0xb1420083f90cd2 0xdfc26d898c8827) (w 0xdf425a81130e72 0x14b42d689a91386 0x13640d380e70a42 0x1c2d080e30b1a)) (q (w 0x1cd42098079078a 0x1f84200801d0016 0x136e1778f8d0036 0x26342b087d3094d) (w 0x12d4089873906fe 0x16b41be88e901e2 0x136407385210a5a 0x308447588b11e8a))) (q (q (w 0xf14209807909b6 0x6c20087e1003a 0x2c1778f8d0e6a 0x522073c5a1000e) (w 0x32177c7790066 0xcda1bec36d06e6 0xdf41f081490796 0x149c29782ef0fee)) (q (w 0x136401e89e0866f 0x3d1419b8153080a 0xb141e280e711d6 0x100400e87350826) (w 0xcde7c6801b0fc2 0x20ea25ac37d07d1 0x35aa26dca6d034e 0xcc26c8edf004a)))) (q (q (q (w 0x38c25a807909b6 0x104c3f0801d066e 0xf1400d8401058a 0x1e60738f8d0e6a) (w 0xcde53681b10021 0xcdc3bc8baf0011 0x309c03b818d01d2 0x16e42da80e702f2)) (q (w 0x7403c8c4d07a2 0x1de00d87e10802 0x1dc209c37d07c9 0x100400e807907a2) (w 0x1e203bc01b0fc2 0x1de03b84d98fc6 0x2ad46c685770f55 0x1ec7218099004a))) (q (q (w 0x311c05d818900d2 0x16d407386730ce2 0x30045d1803d00f2 0x30bc39845278366) (w 0x5640ae84e50f66 0xe5c25e87c70fb2 0x2c0c22b877f0a76 0x19d46798739156a)) (q (w 0x2e8c2ac86710aee 0x258c4b68903085e 0x7dc5f8415d8366 0x49c196841f072f) (w 0x1134069802d0f0e 0x14b618180f10d3e 0x5240a087e10686 0x3624316815d127e))))) (q (q (q (q (w 0xb0c4358d3f01d2 0x16840d98527056e 0x39c2da8ea50b72 0x30045d1803d057a) (w 0x45c536415d80f2 0x149e0c480690282 0x63408b8ecb0a25 0x20341e980e90632)) (q (w 0x149c6238acb0586 0x2e8c01e82bd0b6a 0x1014600815302ba 0x1e42db85b901ce) (w 0x1a7c418452780ee 0xc646ed8303024e 0x39c161880d127e 0x14be03c803d057a))) (q (q (w 0x1a40a0802514d9 0x14bc62380bb0312 0x5745d1803d0a4e 0x39c2028c0102a6) (w 0x1dc03c85b70b72 0x1bfc5c786e28a4f 0x19d42f289bb00f6 0x156433980bb0d46)) (q (w 0x129a297c671088e 0x57c367895505da 0x1f643f2826b1c9a 0xb0c406877f0cea) (w 0x343c67987390a5e 0x149c2ac86710aee 0x54c01e82bd02ba 0x30045d18ea5080a)))) (q (q (q (w 0x16dc07385a100ee 0x1de03c85b90b6a 0x202c41f86cd0c49 0x13940fc875b0f62) (w 0x23ec42284bd09da 0x138458187c7156a 0x21ac180877f0cea 0x23b434382b71b16)) (q (w 0x23a447588d711c6 0x19c42ac8c01085e 0x5765d185770e72 0x1bfc55a86e70dc5) (w 0x1a8c33a85e517e2 0x111c39c815d0ce6 0x16842ac86710aee 0x30842da88e911d6))) (q (q (w 0x10145d1803d057a 0x30042db81530b72 0x2920aec07700f2 0x1a46c28d7d0fae) (w 0x7e605e80bb0312 0x376c3f088570a59 0x362c435893f0632 0x34440ae81f9056e)) (q (w 0x2e8c0a9803d057a 0x101447580e71802 0x1e42db85b900ee 0x7e66908dd482bb) (w 0x12d41f087790fed 0x13643f0801d03f2 0x57400d840107a2 0x7603c80e700ee)))))) (q (q (q (q (q (w 0x11fc03bc3d11521 0x7603c801d1372 0x10f203bc0770789 0x1abc078873909c6) (w 0xd0c36385d715c2 0x1dc1f383e519de 0xb6c47483d10b72 0x6c3f086bf15ba)) (q (w 0x34da03cc5b5003a 0x25442b480e79cba 0x34dc33f835482bb 0x278a0fcc8f106e6) (w 0x28e45d381f90726 0x21ac5ca83e7052a 0xe040698a8302ba 0x6c3f088df00f2))) (q (q (w 0x1e6479801d07a2 0x15dc0b586211725 0x1a545b8860b039e 0xc6c69b815d14ba) (w 0xf9c1f28cef0456 0x6c00e807906fe 0x16dc2dc840507a2 0x19ec17b407980ee)) (q (w 0x9ae2b0871683f3 0x9ac47c88b71bad 0xf941a181f90e72 0x19e447883d10b6a) (w 0xa7c0ae42b791ea 0x5761e888db1cea 0x1e1c0fb8bf71611 0x19fc47242ed81a6)))) (q (q (q (w 0x1aec2ac8a0d06ab 0x168417688f1083e 0x23c2176c8f5080a 0x19ec47243938cf2) (w 0x1ce427683930182 0x235c47688df05da 0x1f943ec87c711d2 0x193c18140c18d86)) (q (w 0x3041f2891514ba 0x7403c82b702ba 0x16dc03b801b0fc2 0x1e61e885b90b6a) (w 0x21ac060c28311a5 0x25541e8815f0ad2 0x5762da8ba31352 0xc0c18d864f0e85))) (q (q (w 0x8ac48a880d062a 0x57434a83e707ca 0x1dc00e80f7035a 0x2e8c00d83d10fc2) (w 0x11444a407781c6 0x13845418825006a 0x168403b88ab01a6 0xf442b4886b003a)) (q (w 0x1ae2022c0e31746 0x2254276807782be 0x3e40ae81ad113e 0x1f84022873906fe) (w 0x38c2da8ba30036 0x52c0c640458b42 0x11403c88ea81f3 0x11602282351746))))) (q (q (q (q (w 0x39d45448e5d17c1 0x7bc14e828882bb 0x8d60cd8e9d0e56 0xec41d782410182) (w 0x34c40f88351506 0x25540a6815d1262 0x244c4db897f137e 0x332c00d87e1034e)) (q (w 0xed4131828682bb 0x1ac2141c3890612 0x8ec15bc5dd1cce 0x1e7c141838d0f72) (w 0x7dc0fa872f0ffa 0xcbc0ad819902ae 0x2a0c16d80c10bae 0x2b74069873d0f0e))) (q (q (w 0x2c5c35842838d7e 0x1ff4184830d1612 0x8ec120872f046a 0x65c4e8881f106a) (w 0x2b74141810501fe 0x34c35f8a830f0e 0xbe4435428385b6 0x22fc45d88d10506)) (q (w 0xf5c0ae88b31192 0x576665801b0fc2 0x39d45448e5d1be5 0x33c510803e85db) (w 0xec2d685b10f22 0x23a411c88f306e6 0x3dcc1c687b91a6e 0xe9c1e787050796)))) (q (q (q (w 0x370a01fcccb11be 0x3e3400e815d06da 0x34da067c0450e6a 0xfc30780cf0e8e) (w 0xbb443580d30e7a 0x332c0ae88df05b6 0x3e341e2801b0fc2 0xfe39a8045003a)) (q (w 0x332067c1bd1375 0x1bb42af889901ae 0x139c28e871c819b 0x6f621c869682bb) (w 0x4fa176c6f10d1d 0x13b43574037806e 0x34c3d283de85f3 0xc260af881e8607))) (q (q (w 0x7a44cd8e651811 0x232c0a688ee862b 0xb6c1d383d10eea 0x25644a283151522) (w 0x79c5ba801b0eee 0x62a0f1c1e303d2 0x22b4718418b8546 0x29b20f3c07b01e2)) (q (w 0x300404a81e99c86 0xe2600d8d92862b 0x1fdc76b802f0acd 0x25bc330850a8727) (w 0x25425c846f0dee 0x135c20c8a24875f 0x150c2ac8407075e 0x138c35f87d50a7e))))))))) (q (q (q (q (q (q (q (q (w 0xdac1c481e311ce 0x3c447580d111f2 0xe2606c8ed7022a 0xe4c1d7ca530a7d) (w 0x138c07883891502 0xeba1c4c8e701b2 0xe4e47388f90ac2 0x146a1c4c67f0711)) (q (w 0xe261c483b18232 0xf1604a8a250971 0x2e8a1e5caa11345 0x36401081b31342) (w 0x861d883890036 0x300425c84d50b7d 0x11bc0df816d062a 0xe260f180050036))) (q (q (w 0x12ec17082cb12d5 0x19d425c867f0e6e 0x63c341806310d6 0x1418a8c0100d2) (w 0x63a217c01b1f1a 0x10ba031c05900c6 0x142c1fd85250a46 0x841c48d0f1a8e)) (q (w 0xf12010c0d90762 0x5b4594438983c6 0xf1634d86c28763 0x3c439c840709c6) (w 0x2202010c0210a96 0x10be436887f1e0e 0x24a412b81e505f9 0x4b45ca443992ee)))) (q (q (q (w 0x1674231844a888f 0x29bc3bc444b8b6a 0x1f6429f85590292 0x111c2258a190d86) (w 0x138c0788c010e6a 0x7c00280a30e72 0x78c01080d9024e 0x252c2b08b3c888f)) (q (w 0x1f643c3853f065a 0x1cdc1a186c301a6 0x147c29285230292 0x78c2718a2509aa) (w 0x5241778e6e8897 0x78c28f852508ff 0x11fe0f1847e894f 0x3c423f8559075d))) (q (q (w 0x28c00f873909c6 0x5121d7c0d9024e 0x3a40978009045e 0x9cc2538405075e) (w 0x2d405d846314fa 0x1f84223844b0972 0x14051873901e2 0x49c012802d003e)) (q (w 0x1a0c435867501b2 0xb60f180210cfe 0x351c1ff867b17b5 0x364016850b0a46) (w 0xcdc3fb402d8cea 0x1ad43808aba8147 0x29b43fc85db1c86 0x79c42681d111fa))))) (q (q (q (q (w 0xebe06c84e3004a 0x208c3fc818b0021 0x20ba008c7f711fa 0x45c65344478c2a) (w 0x4643580110897 0xebc25c8683144a 0x1b0c35f873b15ba 0xee401080d90cfe)) (q (w 0x152c27c86750cf6 0x23e21d7c1e3005a 0xac2ed81f7088e 0x284471f88f1160e) (w 0x23cc43288eb11ea 0x34d4443444791ba 0x176c51886150e3a 0x21240c58881085e))) (q (q (w 0x26fa217c1f70d7e 0x10ba23fc8830362 0x34c3c381f714ea 0x21fc0d889ba885f) (w 0x129c21787e0894f 0x1384412844708fe 0xe24341886b0cfe 0x138c0788675075e)) (q (w 0x13e42a585470042 0xebe33d802d0772 0x19fc34180d90021 0xb401083af08de) (w 0x2e4452240118cea 0x21343fc89010bb6 0x1bdc1a8894a885f 0xd0c0fb86c7114e)))) (q (q (q (w 0xb6c723832f0d66 0x45c22686151466 0x10e4435842f003e 0x212456e8b390d06) (w 0x1afc36087e10f0e 0x3c40088a2501a6 0x152c2a380d909c6 0x118c2028597089e)) (q (w 0xebc237867f09f2 0xb41dc80210cf6 0x25bc3b0401183c6 0xcb41a1835111f2) (w 0x1a0c445886b03ee 0x36407887f7022e 0x23c406987870a8e 0xb4008802111ba))) (q (q (w 0x21ac71f8666875f 0x12e434183890976 0x2e54458442f91ea 0x10bc22785890b4e) (w 0x269443986170686 0x23a4271872511f2 0x138442288250bca 0x23c447a86c30fca)) (q (w 0x10e6341886a885f 0x111e167832f03ee 0x23ac2a580f1085e 0x237447880d30f0e) (w 0x841d7867b0022 0x1092217c02d09f6 0x1b1c46e80f1088e 0x34c3c385e5085e)))))) (q (q (q (q (q (w 0x10be33d802111e2 0x36144358e3f1005 0x23e204ec07b013a 0x28c430a83430df2) (w 0x21ac0fb8f07065a 0x27421789a70d06 0x36407888f5075e 0x34c3c388f30a8e)) (q (w 0x237447886bf1092 0x19ec01680110042 0x29cc368409d8cea 0x27633f809c875f) (w 0x2f6a031c0631f19 0xffc06c89a70cea 0x151c2a586bb0a42 0x10be33d802d0022))) (q (q (w 0xe2403482ff16b5 0x111e0f18a25012a 0x1c3409686a107c1 0x300439a83d102ea) (w 0x13ec33d8011144a 0x1408f802d085e 0x12d60f1802101b2 0xcb425ec3431729)) (q (w 0x1a0c43584a703ee 0x34c3c38c010e6a 0x16417f840489b3 0xbfe04a838908ca) (w 0x3c425a867f09b2 0x152c21784fb013a 0x364002811f005a 0x12d60f180210fc2)))) (q (q (q (w 0xe2422384650b75 0x63409683e4888f 0x21bc638887689b3 0xa8c07989bc89cf) (w 0x11fc27381b100fa 0x1b0c06987e51506 0x1684223868310d6 0x19ec00884e3096a)) (q (w 0x10bc27d8675013a 0x1408f802d0a96 0xe7a079c0d90042 0x300439a83bb02d6) (w 0x289417f42a383c6 0xa8c07942ff83c6 0x364002811f05fe 0x10bc27d854b0042))) (q (q (w 0x112c19b40f3805a 0xb4079809d01b2 0x136c0988b948547 0x2e400f81d9023e) (w 0x19d423c8491150e 0x152c01080d90972 0x19ec079809d0022 0x10bc27d82a3144a)) (q (w 0x2402008c1e3005a 0x234c121814b0e5a 0x21343fc84db0ee2 0x1ec012890d062a) (w 0x364078886b0022 0x19fc04e867b0a8e 0x843f0802d01e6 0x30640c940118d06))))) (q (q (q (q (w 0x78c0b58067072a 0x7c02b8d0c803f 0x14040b585e50622 0x179444e87a70622) (w 0x12dc2598bdf0cf6 0x7e008854d0836 0x1fe442681f70e29 0xeb43fd402191fa)) (q (w 0x32012ca1f050a 0xb60f18be31a42 0x9459e83970fc1 0x20cc1388269102e) (w 0xec14a802d1ce6 0x1a46bd89d30172 0x298c25884b701e2 0x840698a830d7e))) (q (q (w 0x21ac2a68407003e 0x2f7c33d87a70d06 0x27660080578022 0x23c446e81f70049) (w 0x1c5444040259c7e 0x11fc3f081f70316 0x1afc5318025094e 0xb92012c0d31506)) (q (w 0x348417e802502d6 0x8402b809d1af6 0x1e9c4358407003e 0x3c4341867b0a9a) (w 0x7e0f1801117be 0x2552010c1e3058d 0x7dc19782db1e4a 0x1afc53184a70fc2)))) (q (q (q (w 0x237c0fb83ac804b 0x298c01288f111ba 0x6c00f40258d7e 0x6c00281270cea) (w 0x19fc0128228803f 0x6c0c6818f0776 0x170a02bc06f10d6 0x19fc33d80250bca)) (q (w 0x11941c4805702d6 0x15240978a030ae6 0x44341886b003e 0x1408f812701e2) (w 0x5d200fc1e30036 0x5b40f18c1907a2 0x63202bc57702d6 0x78c501806f07a2))) (q (q (w 0x47c093812f00ae 0x30d202bc01b000a 0x1408f8131045a 0x78c620409d8036) (w 0x76628782f681e7 0x274079c0f307c9 0x6c002811f0262 0x5245b3837c813b)) (q (w 0x6c002811f013a 0x9204ec1e300ae 0x2cb463280258dba 0x1014260801b05ee) (w 0x2840c98067091a 0x1b41348f5b10d6 0x1b60f183e10556 0x167202cc05909b1))))))) (q (q (q (q (q (q (w 0x20b422641318312 0x4c40c985af09be 0x8bc307812b00b2 0x4b41f080e9001a) (w 0x3d940c9405983c6 0x94202413180de 0xa1c11c83a10262 0x3c400d80d31506)) (q (w 0x395c144402583c6 0x34c3e38a830952 0x1134203841f0d86 0x1bc26f84c9080a) (w 0x16401282f70326 0xabc43580a1164e 0x1b4006860f045e 0x49c07883e1052a))) (q (q (w 0x4ac0968057003e 0x47c04e80eb01d2 0xf440f1801b000a 0x234c71f8a38804b) (w 0x34c541886b164e 0x175c16d88de80af 0x4b40ba82f711a6 0x52c1f280f10686)) (q (w 0x940b6816b07a2 0x14093811f003e 0x16600d87e10036 0x6c10982ab0825) (w 0x162036c1e3000a 0x337c036886b164e 0x16c030801f07a2 0x6c002811f004a)))) (q (q (q (w 0x47c1e88cdf005a 0x30d200fc01b000a 0xdf2012c3730582 0x7c01280f3155e) (w 0x78c00d8005023e 0x37540048336803f 0x7c61182c50576 0xcb2012c1e306da)) (q (w 0x16cc0ec402d81be 0x78c202405987fe 0x1b60f18a0280b7 0x153a037c1e31519) (w 0x78c007409d83c6 0x360f1800c801f 0x27c2004c1e30011 0x78c2d740a183c6))) (q (q (w 0x3ce0f1857a81bf 0x245a08fc1e31831 0x78c717421383c6 0x8be0f1843c8453) (w 0x133a134c1e30ee5 0x78c57642a383c6 0x1ae0f1806a858f 0x3862172c1e31975)) (q (w 0x78c0a9431183c6 0xcde0f18b3e82a7 0x2c321cbc1e3121d 0x78c53f439f83c6) (w 0x104e0f18862880b 0x2892217c1e30891 0x78c708443d83c6 0x11260f18778888f))))) (q (q (q (q (w 0x272a225c1e31009 0x78c41c444d83c6 0x11e60f1889688cb 0x3e12158c1e30561) (w 0x78c52d447f83c6 0xbbe0f182ee891b 0x3321bec1e306f9 0xabc5f040cd83c6)) (q (w 0x78e6e683e907ca 0x2a241b783751019 0x2854588449183c6 0xa3c00d89430702) (w 0x129e248801b06da 0x2032258c6c708e9 0x38a253c4a71512 0x6a2071c8d306ba))) (q (q (w 0x38c03d8f2f1ad6 0xb3c16d895514d6 0x8ac0ef8491051e 0xdcc45080f70462) (w 0x6c4a188eb094e 0x26ec75d842481c7 0x1a042f489fd059e 0xdcc07186bf051e)) (q (w 0x6c4df8343094e 0x19dc0f184911386 0x6a63a98bd681c7 0x1b120f1c5b108c9) (w 0x1f64167853f09c6 0x8c607e86c30bae 0x39a147c3410951 0x28ea073c9511a42)))) (q (q (q (w 0x15145a943418406 0x2f7c0088f6686bb 0x37c0b4819088cb 0x7dc26386088923) (w 0x19cc4c18677125a 0x2bc2253c3f307da 0x25fa1f9c3f307da 0x131c1f944b393d6)) (q (w 0x1b443e284b287e7 0x260c33f897b0967 0x26141f783ed07e6 0xfb425943f3894e) (w 0xfcc49643ed87de 0xfb44bd43ef8d06 0xfb6253898507de 0x6c4b181b311c5))) (q (q (w 0xfb61f6893b12fe 0x37621f7c37f12d5 0x1b1c63943f3877e 0x129e35785d714c2) (w 0x94c126822903a1 0x12ce27e8cc08453 0x101c21186ad0e71 0xa8414d874a8847)) (q (w 0x214391426584ca 0x1e3a14dc3ed0116 0x1ea225ac53d0976 0x16242c780490fbe) (w 0x15942ae8b8b0f12 0x209225bc3ed09da 0x3b8448d44c989c2 0x1132267c1c7039a)))))) (q (q (q (q (q (w 0xb9c741444d941e 0x136617089be85cf 0x136e44181b111e9 0x1dfa26fc5c912e9) (w 0x26fa273ca7b0f8e 0x13e646888f5034e 0x1b1227ec27f100d 0xebc51b45078a0e)) (q (w 0x142e43589dd075f 0xe32117c113045d 0xdb4777451b874e 0x1f1c147452386e6) (w 0x59c76345278d86 0x234a296c00b000e 0xcea297c8f514d2 0x183a2a2c11105ea))) (q (q (w 0xf408f454787a2 0x38628280e08a93 0x217a2a5c3ed15dd 0xfb4394454f87da) (w 0xe1f680028abf 0x1cc22b3c3ed0e5d 0xfb42d4457b87da 0x16361f687ac8b13)) (q (w 0x1eca1fbc3ed07ed 0xfb439145a987da 0x16be1f687268b5b 0x1c0a2d8c3ed1a05) (w 0xfb456245b387da 0x11b61f6846c8b6f 0x3a422ddc3ed16c9 0xfb40b245bf87da)))) (q (q (q (w 0x17261f6892082cb 0x2952268c3ed09a1 0xfb404845ff87da 0x87e1f6821e8123) (w 0x8d2305c3ed0ca1 0xfb4141423587da 0xbb618d82ec8507 0x2baa00fc00b003d)) (q (w 0x7646a3431b8036 0xfb62bc84d883b3 0x15c226cc16d037d 0x1364237859d0036) (w 0x253440f893889b3 0x2d4c05084b88ae3 0x11bc1c8859c8973 0x11bc037859c8723))) (q (q (w 0xe2420d89ac8c1b 0x11bc005860d07f6 0x2c940b0460d8722 0xe2421684410b6a) (w 0x19fc00884ff0972 0x1834346859f0b3a 0x11bc00580050722 0xc5426087348723)) (q (w 0x14c04a800b000a 0x105c38a40538722 0x28cc0fb857b0c32 0x29144af895b11fe) (w 0x105400a84f6812b 0x1ce439585bb0f96 0xb6413187d9053a 0x1dc440080cd060a))))) (q (q (q (q (w 0x291436b8a010d86 0x237c47a824303ee 0x23b446b88f311e2 0xe462f2858511ba) (w 0xf1420383890e69 0x4242e186d909c6 0x3347c687390636 0x17940b6846f0016)) (q (w 0x19ec33a83910fc2 0x21ac029814b02e2 0xc6e26c80470d06 0x30445d81a712a9) (w 0xe443f087390212 0x1364341886b0296 0xc6c0b68675008e 0xe2602981710cf6))) (q (q (w 0x25420bc2dd065d 0x256c4ae808703ee 0x34c3c380c111a6 0x8d2216c6bf1092) (w 0x257446782990afe 0x254077891f1392 0x10b407f81050336 0x1cf442483890a6a)) (q (w 0xc6c06986bf1506 0x19d41c887e109f2 0x1364023849f0cf6 0x5b40a5868310d6) (w 0x14e33f805302e2 0x10c204ac3b90b35 0xcc54341058c3a 0x1c5c5918ab682e3)))) (q (q (q (w 0xc6e2638da2846b 0x175c36186ab016d 0x2de1a880fd06b6 0x211c57186c71171) (w 0xe34027838e81fb 0xe262d6872a809f 0x393a1c7cb61041d 0xb0468d439196c2)) (q (w 0x9541e980b0885b 0xf540ca40b186ae 0xf641c6425580e2 0x34c531873d1c8e) (w 0x28721abc2db0d7e 0x17444824431843e 0x66c0cc8b6308df 0x103c5d886c28983))) (q (q (w 0x25a40af894c898f 0x13fe2bb811e89b3 0xab615682ab1801 0x39a1f9c3f314d9) (w 0xacc15681bb10fa 0xc62073ce5d07ce 0x47a0ddc1170066 0x12bc45742ad9b1a)) (q (w 0xeec1848894895f 0x295c3854309874e 0xf5c1ad80450d8e 0x6c3f08f45035a) (w 0x1e44e789e2808b 0x12bc1b180451e8a 0x2f8c6eb4045835a 0x3d446fe435b994e)))))))) (q (q (q (q (q (q (w 0xd6e6538f4506b6 0xb6c40f879d0bad 0x6b41ad804486c7 0x1f841eb8282808b) (w 0x122c1c8435b8036 0xf821c8cca70566 0x22521ddc2bf06ea 0xeec727836106b6)) (q (w 0x22ac1c8886b0612 0x6c3f08be30802 0x329c44f888d1146 0xa8a184c17b1116) (w 0x3d14184836f0792 0xeea184c0450d16 0x329c1848e4f07a2 0x329c5f180451e8a))) (q (q (w 0x145c35c43099e8a 0x6457a8199108e 0x17542e984c50996 0x27c3038803020a) (w 0x138442281f70c2e 0x2b42082c6bf1092 0xe6c199838103f2 0x329c022868b0036)) (q (w 0x7e67ba83091e8a 0x1ae2199c0450839 0xccc44a439189c6 0x7e60228ca703f2) (w 0xc267a2830913c5 0xd6c43582b3071d 0x5ec653888d1146 0x222c18481f91e8a)))) (q (q (q (w 0x19c44544309808a 0x22ac2b4886b148a 0x222c1e8815f0612 0x7e400d87e11e8a) (w 0x7e6022868b113e 0x34c4128a830069 0xf440fc89df09c2 0xd60228f451116)) (q (w 0x1ac42d685f30e55 0x72416d823b0482 0xd433e80e2808b 0xd45f18ec883f3) (w 0x7841ba89e28613 0x3b2184c309186a 0x2cf401640ed967a 0x6341898a98805b))) (q (q (w 0x3b2c1f983c900d2 0xc4e15c82bf101a 0x17846d586dd0c75 0xcb40f68b3d0852) (w 0x2e52199c0d30f0e 0x6c199816f0e32 0x270c1a888eb01ee 0xcb2199c0071142)) (q (w 0x26ec59e8a2713ea 0xedc11c82570cf2 0xd4418980050666 0xa5400d83611386) (w 0x20341e488eb01ee 0xafc450886b058a 0x6c01643138572 0x19e41c0402d90d6))))) (q (q (q (q (w 0x25545fb8a41005a 0x203407b83c90626 0xb1415f82b911d6 0x228400d87e10612) (w 0x329c0b081f9006a 0x30479588d2805b 0x3de2a3802c806b 0x349409b85131951)) (q (w 0x34cc13d82551b5e 0x293c1f0836d0e1a 0x24620fcc5a107ae 0xdf42248073147e) (w 0x4b465480b30176 0xf840ba80eb026e 0x39412a800e84f7 0x16c20d80a484ab))) (q (q (w 0x15540c9807300d2 0x4ec0968c130a26 0x9540ba827b01d6 0xf4473a83e106da) (w 0x168401680f704f7 0xc2609d8c12857f 0x1c401981951952 0x652189c80d14da)) (q (w 0xc2603881db0612 0x10f442c86810149 0x3ac09b80bd02a6 0x79a199c343032a) (w 0x1b40a080f11872 0xccc03980a90306 0x17d42248d33019a 0xddc1a1801b0612)))) (q (q (q (w 0x5b40b483e106da 0x208c338884c8153 0xa4c435835b148a 0x111c06687ef038a) (w 0x17d42248d33058e 0x5ec00d87e11a6e 0x5a40a5802d06da 0x206c0ed41e782da)) (q (w 0xc4c2e880a903ce 0x6c3f0816902da 0xdb415f85a101ee 0x2162054c02d07c2) (w 0x107c05d80a50cee 0x15542e8843b0836 0x4b4224880d00b6 0x3ac09d813701ca))) (q (q (w 0x644039807100d2 0xddc1b680a90326 0x3dc01683e10686 0x214a054c3d10b42) (w 0x16d4411870b004a 0x71473a886b0506 0x34cc00480cd0fde 0xf5c69b837d0bea)) (q (w 0x3dc0bd801b0fc2 0xf441f0836d06ee 0x37c184412d805a 0x76c01983fd1952) (w 0x4dc51f80bc83cf 0x5b40c9818d01be 0x4b403881e7003e 0x4b61e883e1005a)))))) (q (q (q (q (q (w 0x12440f3c5771b19 0xf44096811301ca 0x4f42a8412d805a 0x28bc0c6833701ba) (w 0x44c072800f00e2 0xab40ba42bf8016 0x4f40508bf8858f 0xb1e0ba82c700da)) (q (w 0x6240ec843d0179 0x4ec09b855104f6 0xdb415f82c701d6 0xe4444e413787c2) (w 0x39d40af886b06b6 0x7543f781c51dde 0x24440ed89010fee 0x45c00f8025026a))) (q (q (w 0xf841b682bf026e 0x3dc00d802d02f6 0x332c1e8812d0152 0x45c5d24025805a) (w 0x4b6665802c8153 0x2b403685b91a49 0x3a40898a470286 0x50c27f8194815b)) (q (w 0x2b40ee801f00d2 0x2b61b680e90152 0x1f841eb82830199 0x17d4699817b0036) (w 0x3c00681c50fde 0x21a448541358012 0x1ae44e385d10cfe 0x170c4ea84e3020a)))) (q (q (q (w 0x3cfc0af835b0896 0x20343f781c5026a 0x17d40068009001e 0x2b46998f4f1a6e) (w 0xb40bd8535025a 0xa5407b801b0fc2 0x94159886b0572 0x3cc469b402587a2)) (q (w 0x183c3a380ad90c2 0xcb207bc02d004a 0x4160fb823501e2 0x2b207bc3cf01ed) (w 0x9401680f71a3a 0xb2012c02d1a3e 0x2b601287351a42 0x45c22480370011))) (q (q (w 0x44c00f80a2806f 0x7e0128735005a 0xf341b98cf11ba5 0x9cc79740f78e6a) (w 0xf82096c0371c96 0x4d61b9813f045a 0x1d424680430139 0x28c06e8135001e)) (q (w 0x65402a812d003e 0x9439a802d0322 0x9439a83d1015a 0x5b40b480a28087) (w 0x33dc17240558e6a 0x4fc0208055031e 0xdc00f80f710ba 0x9439a802d079a))))) (q (q (w 0x16a020c043015a 0x50401c802310aa 0x45c01b807500da 0x1040c8819500aa) (w 0x9439a802d0086 0x45c6a44023815a 0x11042aa40378aee 0x1cd4016811f0aee)) (q (w 0xe600f8023004a 0x7c01c84ff0281 0x8c0128735005a 0xe401b811e8073) (w 0x9439a802d0046 0x3d340d8880c8047 0xde16082bb1baa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14161666199),(13,1581239),(14,1974493),(15,118210453233798),(16,869297542957056153),(17,14429986964),(18,14429986961),(21,62129386946608),(22,14429986968),(23,136903090692231),(24,13893034119),(26,510087515479187614288369106966),(27,1085473625149415568),(31,14832337011),(34,503637012683250568798615480422418822086662),(39,1414163272303001611),(41,14698537099),(43,594281948618326311324501622806),(44,66801084584032741841150098),(45,14228750536),(49,990903531337842827),(53,616559730283776518244101374091),(54,119311441690777),(55,14832853192),(59,414381199000559647),(60,995401631057846302),(63,16174653495),(72,193132550029904561722414415878),(74,990912328974418034),(79,544997684231667760),(80,14832836817),(81,80274013634694),(84,7932928698149116190855),(86,14429986997),(88,544756790743989142985706184801),(91,4464630028179209642009),(96,34758794277445106609111062),(99,1053962173599563979),(100,2028471242300489109506482273075206),(101,66499000275189672045895722),(102,8338914727845095194738),(103,126456723374182),(104,1035928528602734689),(105,432),(111,121510733349021),(112,64986330538815023928729714),(113,128655813894240),(115,869298093920821345),(118,69519949675059811975553046),(119,747786514375157185341655736334),(121,136903761952921),(122,1121528809977520273),(124,846763051541692443),(125,1121528261564129461),(126,62480652945560966867165760774480781391),(130,7261870225915882372859095769604143),(135,959382729375531144),(142,102816619053134),(143,14832697501),(144,70730646814484620961644594),(145,968391028410359922),(146,9187460451637516640371),(152,61964384996719718646792331),(162,70125667467950870095929479),(167,981886983817388059),(168,842273747645841542),(169,132505379938449),(170,8486470661086043594866),(174,517967839459205205),(176,1278104),(177,11585037196439035723823),(178,222846737750257574251306500102),(184,7564079385067643846791),(185,8338910223695779127410),(186,66498963705999737037684882),(187,105558351282222),(194,121508115734677),(195,4464621020979418177601),(197,4169428061659701960721),(207,1288046537603203086),(208,788225052746711071),(209,57181517660198),(212,6288161053426657768778425201737759),(213,6752323568832181616776),(218,33801217360022313011377338762068873468206637219874),(219,486447589735653418),(220,1666451723256750181),(221,7969961813278482112647),(222,13208332681419567013961),(223,1499292),(231,842273197487636595),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,14905419600110310195234),(236,8154442781860782784658),(238,99515601338502),(241,9187473964635891630194),(243,7933005259342915731601),(244,105562915291270),(245,194621209362531),(249,11437526317883373985814),(252,36225377850759355858058228188576456762),(254,10847144907794660253702),(255,10847144912192706764806),(256,100616656707630),(257,102816082436126),(259,113643491678320666228826199),(261,824254950284402785),(262,127005874454574),(263,12886147096),(264,72544293987523164351414387),(265,98968060395688),(266,1121502421832638609),(268,1612345298024603689),(271,19109863487005265641663488428377161762),(272,136903963377778),(275,109412029908202684592807978),(276,71031291813405979613388946),(279,8154429269961918849171),(280,75259838525024071626186777),(291,10994736881380184383498),(298,66497561663362199377305745),(299,1053937981860438154),(300,1053944578930204810),(306,32946032782360415232712738),(308,1121526064285810802),(309,4464621029226963460152),(310,846816881224440323224990384150),(311,1121499123901980838),(315,12986944727089064566861),(318,12987016787981905887309),(321,19109944599300731158903546095583092764),(326,1080966727188471920),(327,55497297290311987246705503494408912910),(328,842273747042017394),(333,14351922699557398528015),(335,1482896),(337,1121499673657581682),(338,123616834470152191827386402),(339,13208413748962376736809),(340,2271877482961575959455378239143952),(342,66801121234297368633049233),(344,810745251450986635),(346,11806425149670160793647),(347,67133519155187911042231414372339908647),(350,8892267487368790024328),(357,74962256289195862197280815),(358,8634112159971199967296),(363,481935193277063238),(368,9150666050926625734753),(369,2312442300355490579888528234397714),(370,986399382491603098),(371,6863017558367844589683),(372,824258247879999602),(374,134704738541683),(375,65289115477105685801607303),(376,58830449360938),(377,102816619585650),(378,100617327632498),(379,995415378846400626),(380,522480784801194034),(381,7342772080645354432000200985559082),(382,819754100241612915),(383,7822351841237635571851),(385,35738154893360),(392,842273746907775115),(394,932350685781024902),(395,9150449855604658192552),(396,972877035583225992),(397,517972787999858726),(408,247723820377620494),(410,8855419042361449373723),(411,547222695745580433061920735368),(414,856757880895007686586643243027),(416,102816081780766),(419,454633859402235799525011484633345714020370),(426,15502786590),(427,4243043903368260304918),(430,1035947225468428422),(431,1121528264047124661),(433,7120961158848318750742),(434,64684246648839161850224670),(440,12765664863547799822362),(444,257522661221303457866307723295),(445,846779546564911218),(447,14362878139),(448,1080992566382862450),(451,111829881547431942942285874),(452,247603725516224686323537100806),(457,9150548884212012007446),(459,8043744285425212391538),(460,69521389070625237620080840),(463,517514552801962505459857457288),(470,11437499272096353927190),(471,481917598943272974),(472,120410080518283),(473,247606446115881701997610811420),(476,120410953375858),(482,47834259308566),(485,2842816),(495,1441187618913452080),(497,136905640812658),(501,9187559539074112299122),(502,594280740098465675654537986160),(503,117660294316096),(504,2332724718724998253256490438705158),(506,12027736546106740891654),(507,1805998431794724936),(510,118210990121095),(512,16712081601),(513,1974318),(514,8080516178031825715357),(521,1121508469750571122),(523,11437499269896189689875),(524,1121528264047395029),(529,8523328116583991533599),(530,134155586650226),(531,86441553765684210439544854),(534,132504104542361),(535,8154379716068944035988),(536,2332742054721878693805620354924578),(538,931042135182645058132087799873),(540,1695790),(542,116562259992721),(543,1049465170840576134),(547,98967590600871),(549,1121495274805854322),(550,1121515066015031410),(559,12175256455500821782538),(560,864793943195304033),(562,127008090284239),(563,1035949424760234190),(566,14942074387581001416719),(567,4243188036150804275226),(569,104576031409769848825667615),(570,134155586912370),(571,569518312498392242719450267763),(572,6899906538516918657138),(575,5792971277609919979657),(580,856725237389638869256136818714),(582,7933018772341022417032),(588,1540279456911474758),(589,1080994218401693837),(592,1121525514999611506),(593,7505387883296789250697935456788507),(594,1504246261309063238),(595,616528899539132577154924429334),(596,1504246261309030414),(597,10201079832),(598,981902925864427635),(599,136349643374689),(600,124258907758706),(601,64987621918987124745617555),(602,856717076402198422209696505882),(603,31608697296444705490859237808514012121835503763462),(604,569519219229659446838712975494),(606,12953296953),(608,103367400765086945106976783),(609,1117027411990839411),(611,463918595677175822),(612,369),(615,1612415116274950179),(616,247617025176164644919093821456),(620,8043645209524696244251),(621,131951059927137),(623,16107700336),(624,413),(627,7083910055710064762911),(628,856725237389638849465598566430),(629,2089335806503787954654319904735238),(633,8486470661088258408595),(634,34458149440711615975153682),(635,846853145309220564801958363154),(636,16107405424),(637,118211795902578),(638,8486326530504804843567),(640,842271545871089778),(642,118211661160562),(643,1121516715685077106),(644,103367400792108542871592982),(645,72544183036792158325964814),(646,963886882650996851),(647,981901281160478835),(649,981886983751221391),(653,1414234190802993194),(657,8855306451825036828784),(659,2028466291749552971558727704526862),(660,124259378307186),(662,102816619405459),(663,8855364958479628582934),(664,644071375254192175),(665,73752592536779443454320793),(669,475401317208959994908270387226),(670,1558296054712582170),(671,1540279456911474710),(672,1540279456911376406),(673,1540278906820018198),(674,828762947018973298),(676,995381839580504201),(677,264949393471234821048244518918),(679,14942407690241203429452),(681,864787895008985224),(687,1787947744971800582),(689,12618009843414642122777),(691,1823976541990764550),(693,1053962173398212751),(694,119857236893723),(696,58035302350015978734583834),(698,134705409843314),(701,1841990940500246534),(704,412439344547089440561368749610893110755334),(705,16712114290),(708,30226576990133590396829724),(709,856755456070499193067701583898),(710,1787984033285242952),(711,1558295504352788506),(712,16443416690),(713,120410617675930),(714,990897483755503756),(724,1837523629186318408),(726,1751918947952836614),(727,1769933346462318598),(728,15089702383366206349318),(729,930967483754975380807849967688),(731,255045873156951779398740230154),(733,247605841542286926641138581510),(734,8633859946850014077069),(735,14351832620417824284678),(736,12765628834750780792858),(737,8338874179505261527154),(738,465523393786755840861655188370248951742470),(739,111225344855148633803726895),(740,71946493673768975580257750110984880142),(741,34760565381070958293868591),(742,12617969311018801094687),(743,27506272499040244306853919),(747,30790016974870),(750,194620672491619),(751,194621209395299),(752,1044962120431878259),(753,1058472916428152946),(754,15705358563),(755,15436898419),(756,1859759),(757,1693419988130136120),(763,117110606110834),(764,1693419987324829752),(765,120410617675803),(767,15053052125886106181711),(773,52174227224088951577941800193437548550),(775,869298093518168209),(776,931005871798895162593184219232),(783,1693419988130267224),(784,134704335839346),(787,1121528264315543731),(790,16644571256),(792,120409074057373),(793,1657386792527724592),(794,1657386792527921232),(799,8486470663288824971398),(805,1053962164874338334),(806,1657386792527921200),(809,130305953980587),(810,886440030384621484793053626398),(815,896319142465953906),(816,136905641074802),(819,1657386792259289136),(822,1098991022443438237),(823,1080994218401956012),(838,986406529451376754),(840,136905037152370),(841,842273746773524594),(846,97863179329587),(850,950359589014364275),(854,396364600662482975),(855,63779392602162),(859,1117022464725647475),(860,50583642456090),(861,8043753311868605218931),(862,66528238829624),(863,420),(864,416),(865,428),(870,1675403390463148084),(872,424),(874,113652751966364216383438932),(878,8523377665534265466995),(879,8117553798412569755763),(883,4243215057748501389391),(884,117269494126184688160931874),(885,990912325082046578),(887,199018785882147),(890,569508639874179046496250413171),(894,12886450363),(905,34155991687194967395319822),(906,517972787932479526),(907,544997684231733304),(909,118761685672083),(911,10551893420373029634070),(912,6936818031167041331340),(914,136904365719666),(917,14315123789751604543522),(921,15089887040847405711394),(922,1278096),(924,1753174),(925,3514655),(926,3547451),(927,1914056233065988110),(930,113652751966364216383176756),(934,108202661326189092844003375),(936,986407080079450226),(937,1116998272918749241),(938,3547423),(939,14647165183078376472610),(940,14794739135668052885538),(942,136905036890226),(943,3187043),(944,136903694680178),(945,10884029392041627942946),(949,6936818045460960821362),(950,136904768422002),(952,463901001343385614),(954,32989308665882),(955,869297544500707496),(958,824251650810216583),(959,3506368),(960,986406529921523826),(963,3547447),(964,409871001766641678),(965,1639371844329496620),(970,869297543762387097),(971,1121528264315601077),(976,31435871654542306642878486),(978,3547457),(979,118761685926023),(983,3252597),(986,3285347),(988,481918149437308975),(989,134156190752941),(993,74961887183172657987985472),(994,3481935),(995,3514703),(996,2028466291749516060052333485178886),(999,1121523314298642585),(1002,3449175),(1004,3514711),(1005,136903963148402),(1007,1504253408134668358),(1008,1490998),(1010,3514715),(1011,990878239617548315),(1017,8338910223695174844530),(1018,517972787932512298),(1024,26391433527334),(1025,463901001410535438),(1027,8486326530506415587462),(1030,98967590600800),(1032,32989308600346),(1033,8892253978219175354504),(1036,8117274542246364078220),(1038,36573843430029008950460454),(1039,517946946456313882),(1043,569508639911113083534869594227),(1044,3481969),(1045,53199193202678539496857735),(1049,1080969475833340078),(1051,544999334170386520),(1057,1116972981198831736),(1059,13872496542763753201752),(1060,3449191),(1063,136355885244595),(1064,264946674421302480245042307086),(1067,1116998272918429726),(1069,6973707030560253460595),(1077,1425454),(1081,864791192133902366),(1082,75264635300050911911919730),(1090,777497074875311477968066723887),(1092,9187559539074112217202),(1095,66527433523256),(1096,569518312461471699435135221875),(1106,990912328974811250),(1114,3948067152569081397327),(1115,1121525511442636914),(1120,842269349062525062),(1129,17044175241230),(1147,12322906976431257542670),(1149,8634058124470709272606),(1154,517964540790104090),(1155,126455515504777),(1157,927840490828922958),(1166,8633923006042299809964),(1170,9187496482084272898162),(1171,104579020079579251822182474),(1173,136904365981810),(1175,109411771653779054783848495),(1182,136904768684146),(1184,8855473083357954695207),(1188,9187564037178060767346),(1192,106114617548957),(1203,463919145969901590),(1207,9187460449436949430387),(1214,65591900248762061748813964),(1216,8855504605810728960144),(1219,842273745229897842),(1220,12886425658),(1228,9150666030035837517881),(1230,64473683330876377718920003313610309666),(1231,11142342363015744405542),(1233,3408064),(1235,1103501769634365555),(1242,1121523313090437255),(1248,702611573675876394),(1251,1035926881885814886),(1255,120958427046002),(1256,481917599077490714),(1257,7674777866107433869448),(1258,1116991675178483832),(1259,59847953079089831810809991),(1263,102264782725178),(1266,3800385095994014294027),(1267,783705507583754289),(1268,83568722632727),(1270,16643981377),(1271,196819561537571),(1273,886401642377635721902182555727),(1275,1117019159009239136),(1276,100949475365906288218857486),(1277,103366643605651),(1278,3449209),(1279,837722313356206107),(1280,481918149437284378),(1282,8486484160886587252763),(1283,986407080079573106),(1284,1103484175300837491),(1285,986406525491798130),(1286,508960090381549647),(1289,3481959),(1291,1121530463204606041),(1293,1058466873409683663),(1294,517973337956999210),(1295,70730646787462470421659686),(1299,11142297321521979711530),(1300,828762948495417479),(1301,896339319089083022074815307806),(1302,4243233067197262110767),(1304,108203325485551235583762470),(1305,7261682063565781206096727329161263),(1306,121510732496924),(1307,11142315338119512449038),(1310,616566683599636299254682927219),(1312,517946396499173398),(1313,1099006964556718218),(1314,4243233054552609906714),(1315,7932928700348475007112),(1316,1121523864993988761),(1317,10551893411576601034759),(1318,869293695404081198),(1319,103914385440826),(1320,990897483688345739),(1323,103914385440798),(1324,93693927983656080322551830),(1327,113256140496911),(1328,517963990832963606),(1329,3449143),(1330,3416379),(1331,103914385702970),(1334,80273610948704),(1335,14765531309),(1336,120410416455834),(1337,3481903),(1340,1697887849535553558),(1341,12322785372643577421855),(1345,3547439),(1346,65591900248760962237186188),(1347,923349533773119624),(1348,12953444525),(1349,1040432131183337622),(1351,2941271),(1355,106115422896282),(1360,3416411),(1370,13825998926),(1371,13208413754460270542886),(1376,1053968764360220768),(1379,8080597228530393317516),(1382,118211795427475),(1383,1035930179346415643),(1386,203417369329699),(1387,842274297670213779),(1388,4462667441652123926058495919726737),(1389,128657693171867),(1390,3449203),(1391,792727552393306248),(1393,12618036865563303231567),(1394,65289669010057027776749704),(1400,13208332681418425950255),(1401,3416435),(1403,11142315338119445266446),(1406,120410080764061),(1409,544988887400505424),(1410,1400676665629884454),(1412,11437499272096421175334),(1415,15839494261),(1417,14764908605),(1418,134156593750236),(1421,14765433011),(1424,7969930299079226622057),(1427,113259361722383),(1429,8855473096552094556231),(1436,3416427),(1438,1035927976296177703),(1440,16617195862012035674647215643683971087),(1441,8670960620924479029388),(1442,8855365002463449587776),(1443,1612416766616289350),(1451,12322888959833724805134),(1452,8855274878243026100282),(1454,1630433370859986986),(1457,12618090910408166268950),(1460,11745435792),(1469,129207314784410),(1470,15436284006),(1473,120410617782426),(1478,8634067138824709456076),(1483,11437373171306787553299),(1484,810745251450986526),(1485,1035925232752582790),(1487,1040432130579177622),(1488,100616656593031),(1489,1573016),(1491,91277847448039477437923375),(1494,8154397743114857177230),(1499,886401642377635721902182293551),(1503,13208413754460270772294),(1504,864753254150823966),(1513,1121530461929537689),(1515,11437373169657520209951),(1517,1099010266179010764),(1518,100949475365906288218857546),(1521,106114483200145),(1522,12765664862997775466522),(1528,126456722931809),(1529,94907281256061970101428255),(1533,134155184070813),(1534,106115489988665),(1536,1573008),(1541,120960977551387),(1543,132506923532469),(1545,118761685377159),(1547,118211594018951),(1549,12322934001327489499150),(1562,106115221553309),(1563,972895730301067417),(1567,828762946549137542),(1571,7674710322558048206879),(1575,106115422830746),(1583,91281500304216125042147366),(1589,13761721467540317995042),(1596,136902150955161),(1597,1121523865061171353),(1599,12953518129),(1600,129757137608861),(1602,134155184070837),(1608,7969817691493336531089),(1609,1062978719843696715),(1615,130306826453197),(1624,132505916514461),(1631,9150648031032437604531),(1633,1080994218401956011),(1634,911186135677808726171221499951),(1639,136354006221005),(1640,1117020815256895700),(1643,1040449725315375251),(1644,1121530463137489065),(1646,968374537145409671),(1658,1117024664621359281),(1664,8486466157489234174016),(1667,102816485294234),(1669,120409073991837),(1672,136905372303390),(1673,120960977551507),(1679,12953493657),(1680,106115020071065),(1682,990895282651816076),(1684,927847080649941007),(1685,100949106358957323512569887),(1689,837768498281513018),(1691,98967590600734),(1695,864790096045736000),(1704,91276150149420264703877134),(1708,224308023312483),(1711,111225640025577860217970735),(1714,102815948316811),(1720,2028466291749516073564784185065478),(1721,1099010266178748588),(1726,788210208870621214),(1729,1058466873409249419),(1731,13577348635934797389872),(1734,7969898747490334834833),(1735,26599578134329822517215302),(1736,106115422945456),(1742,15705047146),(1744,990912328639144093),(1750,13355929156955920621615),(1751,990887036314665105),(1752,4787193425973211725245750300614796),(1760,131954281152609),(1761,106115221299230),(1763,972895727415115923),(1764,8597218685024632193230),(1770,1085473625149415454),(1771,1121502422503882782),(1774,1053939631262097546),(1776,224308023345251),(1779,101167351849095),(1784,1035890043547951183),(1787,1117010367815032890),(1791,9002839832431151603742),(1805,1121502422705234089),(1808,11437373169657520111647),(1819,136903225057464),(1823,1080943078694838302),(1826,1035941169831927838),(1827,11437499272096421175318),(1830,856757874586225719177231654943),(1831,810742502202212376),(1832,1053941280395296874),(1834,963870385950048399),(1835,8486430115490425069607),(1838,106114617516185),(1839,981897975645864011),(1842,950361788171845811),(1849,594274090083935937876026572940),(1857,6863017558368784269427),(1858,411078048925814595148352666896638757109794),(1859,123617129618052973334986786),(1860,120410617389210),(1862,8117490716677812420753),(1874,14631305306),(1875,12765628834200420605963),(1876,112443752355270242096021554),(1884,13872496542763753201720),(1886,990891434361176217),(1893,842259452384034912),(1894,503637843795665278203456558679590902759458),(1897,7674552679528794251400),(1900,8634098644228005576842),(1902,113643491624268673533354039),(1906,1085497266528452713),(1907,1121530463137374361),(1908,103915124400186),(1913,111829881506892948957519927),(1915,435802349553976100503210213406),(1919,15771418720),(1921,16173875230),(1923,108203104088588605979025455),(1926,102265051160634),(1929,128653330301025),(1941,927843781712404495),(1947,132504104665261),(1950,6789108968389319221384),(1958,810742502202146832),(1965,869295894763380881),(1990,1573020),(1996,7969961800084342595720),(1997,1080977166776803358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6004800d0145 0xf4403f83e106e6 0xdc39a801b0fc2 0xb401180e5015a) (w 0x7a01bc0250e6a 0x255200fc02d022e 0x29ba020c9bd075e 0x1e543bb8021030a)) (q (w 0x279c03e80408043 0x10e43c80e310d6 0x19e44dd818b10f1 0x8c01088eb0086) (w 0x1f840168735015a 0xdc4df80250036 0x21ac5b48a4c8087 0x10e01280ad0086))) (q (q (w 0x29bc43b85a100ed 0x219c4378283140e 0x5ec1eb81b110f6 0x136c010801b0fc2) (w 0x154427182c910d6 0xdcc02180e707ce 0x4ec00f80ad006e 0x9439a83d107ca)) (q (w 0x1c3200fc02d0046 0xdcc4c0801f00f2 0x39c01b83e507ce 0x9439a83d10086) (w 0x3bfc020401f805a 0x2ca010c7e11006 0x1b2011c0bb092e 0x22945d18c0102e2)))) (q (q (q (w 0x965058751003e 0x9406f85771745 0x9600f8f8d0ea2 0x2e8c7c683fd01bd) (w 0x361c6f8402d803e 0x165c24e86590c66 0xa40138c170bc2 0x3bc0d58008806f)) (q (w 0xdc26f86710586 0xa401381170bc2 0x127413a84e1104a 0x34c5418c170b2e) (w 0x15e43168099156a 0x25c435816f004a 0xb405a807b052a 0x3e340368073017a))) (q (q (w 0x7c6008ba30066 0x9434f8cf4804b 0xb460b8597093a 0x1cc05a80bd0af2) (w 0x2e8c0198f8d00da 0x1bf2012c01f1802 0x306c6e04037803e 0x1f1c1728041089e)) (q (w 0xb0c01b86c316f6 0x64c07482710012 0x21ac55a8025158e 0x1ec04b8099052a) (w 0x1b403980b5017a 0xcc7c6802d0aee 0x9600f8ba31802 0x64c11582710011))))) (q (q (q (q (w 0x1084572402d817a 0x1cc038805b0012 0x10e60980b4806f 0x5040a380eb006e) (w 0x45c01980250376 0x7c5d18f8d1802 0x30040198042804b 0x10e00f8ba3003e)) (q (w 0xda02ac01f1745 0x6ec0a3814101d6 0x15408b8c010066 0x7c7c6801f0086) (w 0x10e5f889ba806f 0x6ac05483170329 0xaf4161800901d2 0xcc05e8579022e))) (q (q (w 0x30047c6806d00e6 0x379a03ac01f006e 0x144c38179005a 0x25c05e8833000e) (w 0x30047c68073016a 0x28dc5fd8988805b 0x367406985751506 0x14c402186790c26)) (q (w 0x1d467a802d0fc2 0x1c60b84ad00b2 0x9c03d8579004a 0x21ac05e82950052) (w 0xcc05a8099012e 0x30047c6806d00e6 0x7c5d18037003e 0x9e00f8c00804b)))) (q (q (q (w 0x7c01380331745 0xb624a870c8053 0x51c115800904e2 0xff402d80230376) (w 0x45c0a080eb1826 0x947c68ba30052 0x16c02c801f1802 0x10f400383fd0f4e)) (q (w 0xa408b814101d6 0x7c6008f8d1746 0x2843834023804a 0x2e8c011806d092a) (w 0x187a014c01f004a 0x184c30a84e1108a 0x15e431685590412 0x15d400f8ba30046))) (q (q (w 0x20dc02184290aae 0xc7426183d50012 0x45c7c680290d8e 0x137c2bc862d0ab2) (w 0x2e8c011857302a6 0xb400f80251802 0x8c012806d0142 0x2c82004c01f1746)) (q (w 0xa542548667080e 0x8e05a80bd00f6 0x3e3428181690b25 0xec40f44025803e) (w 0x7c7c68009004a 0x88c2f086848053 0x54c222843b0562 0x3401e80b50166)))))) (q (q (q (q (q (w 0x3a40758daf00b6 0x11c402f8469012a 0x1a4031805302da 0x2401281e90b6a) (w 0x7c6008f8d1746 0x19a473940258052 0x50401d83168053 0x2804479402d8286)) (q (w 0xf64520403791be 0x20642874059903e 0x18e1ff8493092e 0x1d61ea83d30019) (w 0x18e03180dd0a1d 0xb5c03bc6791b39 0x2ad425d8407012f 0x10ec004842b1d4a))) (q (q (w 0x1af204cc025003e 0xaa04ec34d161e 0xfb438b89f707ba 0x1564004804305c2) (w 0x7c5d185790c5a 0x1c345cf80748147 0x7a404e87e10146 0x242ab80630a0a)) (q (w 0x18b42ac8f8d0976 0x30040a980a10af2 0x2e8c03684950ae6 0xa542a94063803e) (w 0xd341d385130606 0x4bc3f08175031e 0x18c09981190226 0x18b404c8f8d004a)))) (q (q (q (w 0x1b424b80a10af2 0x1532031c01f1746 0x1f9c02c409d89f6 0x15542a680f10a42) (w 0x54c02cc0eb013a 0x1a45d18c370fc2 0x27600f8c011f1a 0xa54051c29310d5)) (q (w 0x144c0308303056a 0x1e8c0ba818f074e 0x7d42dd406189c2 0x21ac2f7821b0756) (w 0xa54158802b07be 0x19e416540a9808e 0x24c47b886b1b3a 0x4ac05480b300f6))) (q (q (w 0x2e8c26f806101d2 0x3e340348ea51312 0x1f1c27087a31802 0xcb40f685d70d86) (w 0x1f84078862d069a 0x2ad425d80d30f0e 0x2745d18c370442 0x15544c4800903d2)) (q (w 0x18c2a681d90d76 0x1640128099003e 0x3e3400481e900d2 0x30dc3f089891802) (w 0x7c5d1809900c6 0x164089855480b3 0x7c5d1809900c6 0x124c6e3818e80b3))))) (q (q (q (q (w 0x3e646c680af00b6 0x832030c0e50226 0x3672031c57109ce 0x10ac03185e305ae) (w 0x3a9425d8009080e 0x238401284d9156a 0xe9c0c7857700b2 0x1b424b80a1032a)) (q (w 0x7c7c68ba301ca 0x125c0c780dd0aae 0x394030806d0142 0x30047c68ba30226) (w 0x1dc0214061803e 0x21ac694809f10a2 0x144c2a982950562 0x5d42ca80e90272))) (q (q (w 0x2ad475289891746 0x18e6008f8d00d2 0x1de33c83cb0911 0x1cec12e8a4b0b75) (w 0x2044015821d064e 0x1c5c3f086c30eea 0x18b402182e10c2e 0x1ec0588552813b)) (q (w 0x4bc50088d310d6 0x138c2ab80f10266 0x27433c80771b3a 0x262425d8063074e) (w 0x9426c896d12d6 0x1640a9897511c2 0x7a40348047156a 0x30047c6800900c2)))) (q (q (q (w 0x15e431680a10ab2 0x3a92023c01f1746 0x101c2158ab5012e 0x2e8c25d8577008e) (w 0x11e00f8009004a 0x1224030c67d10d5 0x1b0c46987e51a52 0x164470802509b2)) (q (w 0x138c2aa80f1003e 0x11e04c80470a9a 0x1d401d82c30aa5 0x2e8c0ba818f0a26) (w 0x240f48069004a 0x7400f8c011f1a 0x3e345d180eb159a 0xfec1ff84dd003e))) (q (q (w 0x48c7c64047808e 0x11c6008ba3087a 0x2bc2464059803e 0xe9c08f8175032a) (w 0x16420c82e10ae2 0x24470896b09b2 0x3ac26a84d7004a 0x1b42328f8d087a)) (q (w 0x11c5d18c0109a6 0x440164059803e 0x1b1c08f870f0a66 0x211431a8eb90cb2) (w 0x215c30b84e1104a 0x3ac600862d05c2 0x37040d98f8d1746 0x119400484190086))))))) (q (q (q (q (q (q (w 0x119420c402d803e 0x15bc2198ab680c7 0xa9414987dd03da 0x204444783070472) (w 0xa541ed83dd0eea 0x21ac33384350136 0x18c31682cb13ee 0x1afc41288451092)) (q (w 0x23ac4df815f09c2 0x1640168913136e 0x1b428884650086 0x134c26b84d5087a) (w 0x30044c48ea50252 0x9400f85351746 0x3e32016c0470976 0x19647724047823e))) (q (q (w 0x18e38d880680b3 0x137c03181050fc1 0x3940a183430cea 0x3e3400483150226) (w 0x1afc42480d30f0e 0x21ac00f80430c5a 0x25e282855080ef 0x1f841a181f71612)) (q (w 0x44c07280630286 0x23aa031c86b0012 0x464068880717e6 0x367414a8ba70fc2) (w 0x7a4034867b0172 0x1a0c435807700c6 0x34c5328a830f0e 0xb401380091346)))) (q (q (q (w 0x9475289891f1a 0x18e00f80430c5a 0x1f840f68119067d 0x1b1c23a8f071462) (w 0x185c38b88470686 0x21ac26f88451092 0x138435f8d9d0bca 0x10c33d86830cea)) (q (w 0x18c3168559003e 0x47c0c74077803e 0xbfc0f480e501ba 0x16c039807706ba) (w 0x18c2b985771f1a 0x2e8c0138009003e 0x13cc37a4027803e 0x1b2439985a880c7))) (q (q (w 0xb6c15386b10d96 0x101c2058c370fc2 0x176c32d865d177e 0x1afc424861713de) (w 0x176c22b86430be2 0x33146af896a80ef 0x18c01040998c2e 0x297c21382a101e2)) (q (w 0x262400488eb12d6 0x1b0c39d80251d4a 0x21ac013801f156a 0xb2c14188e08043) (w 0x8406884c50fc2 0x19f443580990be2 0x3e340bd89890012 0x185c4f784e1104a))))) (q (q (q (q (w 0x2ad435f88490c5a 0x367400f8043004e 0x2ce43168ea500ee 0x2ad402189a315e6) (w 0x9c02a801f1312 0x8600f84df004a 0x367411382430805 0x268c59c8ea50ce2)) (q (w 0x2e2031cab50086 0xf4c2b5847b0562 0x19644358db1093a 0x115c11386430486) (w 0x3a944c48d9d0bb6 0x3e346008073156a 0x1dc33286b680ef 0x15cc2bb806d023e))) (q (q (w 0x268c59c80630042 0x7c7c689890086 0x154013802d004a 0x18e08981548043) (w 0xc0a03bc46b1685 0x34456c8857052a 0x238447583a70296 0x115c23989270b1e)) (q (w 0x2403680771b3a 0x1a431686c30fca 0x3203bc01f1802 0xc6411585131b5e) (w 0x11040a380bd016a 0x138c03b85550856 0x262417b802d0c7e 0x1a455a80251d4a)))) (q (q (q (w 0x9c02a806303d2 0x30040108f8d0012 0x200c4354077803e 0x2d414a82b100f6) (w 0x1a4074812b017a 0x2d401d80748133 0x63c0ca85130137 0x4643f08099013b)) (q (w 0x10c0f4806900ee 0x3e3401680091802 0x18c01282f7003e 0x8601380550042) (w 0x3e345d1854913a5 0x44c04b40279802 0x2417b802703d2 0x9e00f8ba30af2))) (q (q (w 0x7c7c68125023d 0x29043f04055804e 0x1bec07881190686 0x1aec246843f1122) (w 0xe6423383f9007a 0x3e34004802700aa 0x7c5d185791802 0x25bc6e48a48804f)) (q (w 0x4643f08a410686 0x15e4004889101e2 0x18fc6c6847680ab 0x15408980e5159a) (w 0x15e46008f8d0012 0x3a3202ac01f1746 0x2b342a8805b01ba 0x1bca031c11301ca)))))) (q (q (q (q (q (w 0x15544d38407168e 0x1d40ba40778aa2 0x1afc42480770256 0x274c6ce803b0bb6) (w 0x49403181e90cf6 0x30047c6800900aa 0x9c5d185790086 0xb4010801f1312)) (q (w 0x940138221004a 0xb45d185791312 0x13d2010c021003e 0x14f42c786430a2a) (w 0x1b0c4d187e51672 0x11ec22b849d0cb2 0x2c2fe85e31b3a 0x2ad4752814b017e))) (q (q (w 0x2a2c0528028804f 0x2413c881f0fc2 0x297a014c01f074e 0x1e243e387e50b16) (w 0x207c3f040558d86 0x113c02a886b1516 0x101c0138029093a 0x26247528557156a)) (q (w 0x37406d8cd7074e 0x1cc0c781950296 0x14d40f3805b023e 0x2c0168025003e) (w 0x3940108acd0226 0x7c7c6801f1802 0xbdc36e811e804f 0x119400f80251f1a)))) (q (q (q (w 0xb404e40298042 0x9c0f48069004a 0x7c6008f8d0012 0x131442840558052) (w 0xb0c6ce850b0082 0x1ec03a886b0cf2 0x2f405a82950562 0x3a944c4802d0256)) (q (w 0x842328ab5004a 0x2401381e900d2 0x3e3402a80e91802 0x8ac0a34021803e) (w 0x8403a803b017a 0x9c0f48069005a 0x7c7c68c010012 0x16c13a8db08043))) (q (q (w 0x2e401d803d001a 0x842ca8513016a 0xa402a80e901d6 0x3e3460081e900d2) (w 0xb40128009003e 0x144c5424021804e 0x30047c68595032a 0x942bb802d023e)) (q (w 0x2401381e900d2 0x7c0108c011f1a 0x19944978d9c8053 0x2ce4023849d0cb2) (w 0x3e3403489891346 0x24c55a886b1802 0x3a94016831500be 0x15cc2bb805b004a))))) (q (q (q (q (w 0x3004004802703d2 0xa404d801f0042 0x3e3460081e900d2 0xb4004801f004e) (w 0x3b4a010c01f1746 0x7a401e878100be 0x1a345c1822f01be 0x240b783b9012a)) (q (w 0x7c6008f8d1746 0xbdc0c940258042 0x840b5867b00d2 0x59c07280e0804f) (w 0x8400481e90a02 0xa600f8f8d1746 0x300401283c7004d 0x8400f8f8d0052))) (q (q (w 0xb61e38594804f 0x19c18a804785ee 0x5ac012800b0012 0x84600802900d2) (w 0x63202ac01f1f1a 0x11a031c0e9077e 0x8ac1cf80eb087a 0x3401d8adf016a)) (q (w 0x18c012824b00ba 0xa40b58c0100d2 0x8400f8ba31f1a 0x10f4075839e808f) (w 0x2d405980c70456 0x106c02d40678076 0x4c417b80eb05fe 0x341e18193031a)))) (q (q (q (w 0x11c02a805f00ce 0x5ac034802700c6 0x2e8c01080250052 0x9600f8c011f1a) (w 0xf0c3908d6503d1 0x2e8c010800900e2 0x9e00f8c011f1a 0x3242014c3a10041)) (q (w 0xf1c01440478232 0x8400f8f8d02d6 0x10c57e86dc8053 0x11c3f0880103ee) (w 0x3e345d180210886 0x96012801f1802 0x9402d84930059 0xa54115839f01d6))) (q (q (w 0x17456f886b016a 0xa411c824f00ca 0x5ac031800d0076 0x30047c68ba30042) (w 0xcda006c027003e 0x3c01d8a470456 0x44c0728063031e 0x2400681e902ce)) (q (w 0x30047c68ba30042 0x12ca006c027003e 0xec02d800f05d6 0x59c08980e51b1a) (w 0x1cc0f4806d091a 0x3004013800d00d2 0x2400f8ba31f1a 0x199434840098042)))))))) (q (q (q (q (q (q (q (w 0x8ec192838c801b 0x172414d872b133a 0xf741a5834507b2 0xf446ce401f9506) (w 0x1c46908e508043 0x966ce80210c1e 0x2eb2013ce5512f9 0x2ac47984b90846)) (q (w 0x251c013813f0066 0x50a013cadb0036 0x3d6c00d82ef024e 0x9c50689908053) (w 0x168401485590142 0x3a44ee818d032a 0x3d6c1f08e51058a 0x3674010860f0012))) (q (q (w 0x4f405e4027804a 0x2f8c72840298142 0x84307802706da 0xa415640279b3a) (w 0x183c1b68e510572 0xc8453083e28053 0x50c7288559199e 0x4240148f5b085e)) (q (w 0x36c06a88f31362 0x394692818d02d2 0x843078025004e 0x6c4a380090e72) (w 0x6b447940219b3a 0x23ca010c0211152 0x3c4c01088810362 0x9610a886a8043)))) (q (q (q (w 0x6600b80190e29 0x1ba013c24910d5 0xa6110893d0c56 0x1d3419782cf0d39) (w 0x12bc4e1402d83ee 0x15ec6f081bc808f 0x1b9c47440559ae2 0x17647388f111ca)) (q (w 0x1eea02fc0211379 0x159c3b340638b06 0x19e4ff89a880cb 0x16bc041815b11a5) (w 0xcbc1a781fd0eca 0x34c3c382db1c8e 0x1be08483ac80db 0x1c60e481c70515))) (q (q (w 0x22d2007c00f0071 0x15643b04039898a 0x177c2bd87fe80e7 0xcc06c812680eb) (w 0x137a03bc1490286 0x168c14740958ce6 0x2439c84c50982 0x266340886a812f)) (q (w 0x1ce455a8d9d0a76 0x262433c815f0012 0x1da204dc67f1d4a 0x424520409d8ace) (w 0x43a04fc7e10ea6 0x1940ff40a18066 0x262404f873880cb 0xa84020409f8012))))) (q (q (q (q (w 0x1a04435808d014b 0x2ad40d98673137e 0x17ec52240a98cf2 0x138c278841100da) (w 0x1f6408485cd0d5a 0x1b600487390d86 0xfc40ff8a2d0ec5 0x114c22d84090822)) (q (w 0x2bdc273829d0532 0x25d45a28a371836 0x1f8410686731a52 0x2439c856100da) (w 0x1b0c06987c71506 0x25e44b9896b12ca 0x2a4481896d129a 0x1b633c809b0bfa))) (q (q (w 0x1b2054c23f0719 0x297c052406d8cfe 0x19cc4df868110d6 0x29633f86790366) (w 0x2ae0e3899f1245 0x56c0ab841100c9 0x2032c71f0a82 0x28044e88263060a)) (q (w 0xa2c10b8065032e 0x1cec3ec8a83050e 0x1ce42b0877f01a6 0x17f44b28d290012) (w 0x25e44b6890300da 0x834121832312d6 0x19e40528973129a 0x11f42c440018cfe)))) (q (q (q (w 0x28342d08515171a 0x138c204867312ea 0x69c2b085cd0d5a 0x1b0c3ec80090e72) (w 0x25b404d858512ca 0x24e44b5867912f2 0x633f80a50002 0x131a032c4e30945)) (q (w 0x138c22783c5033a 0x231c2da8e890b3a 0x1b6207814b029a 0xe14322878b05e1) (w 0x1ccc41088411d52 0x1afc56e83a90756 0x52c2ce84d88137 0x22f42da8e8900ca))) (q (q (w 0x25340a584d9029a 0x268c59c86bf15ba 0x142408384b680cb 0x1cec373840f067a) (w 0x1b0c3f287d90f8e 0x64083819e814b 0xb7c2d587e90b5a 0x2b041c38ea702ba)) (q (w 0x29455a867b137a 0x1f9456e8be50902 0x1b0c35f89050e76 0x25540008043034a) (w 0x6cc4db89130c5a 0x19c004873909da 0x131a00cc1b31d4a 0x2ec4de807b08ae)))))) (q (q (q (q (q (w 0x3672056c98b0ce2 0x54c45a8591162a 0xb0c01d80ad0976 0x7465889cf101a) (w 0x3a947c680090e72 0x2b64c58c011746 0x20c4b385650f91 0x163c263819b0112)) (q (w 0x2b2057c0090e72 0x153c36a40ad8366 0x1ae429e84e508a2 0x1b0c3f284e1108a) (w 0x2c63da883d0ffa 0x2bc2a7858715c5 0x1f1c3fe80b10fbe 0x103c36187e50fb2))) (q (q (w 0x2ba058c0090e72 0x103c2e084570fbe 0x177a059c0090e72 0x185c5df80b30162) (w 0x262c20780ad137e 0x244c75280090e72 0x1f943e381b3136e 0x2b635f88490d86)) (q (w 0x2c6021862d0cea 0x1ebc2c685650da9 0x1fb205ac5ab0fd6 0x18d205cc5ab07ee) (w 0x2d405dc65b090a 0x20942c7853d0a2a 0x1b0c3f284e1108a 0x1f2400b8ab6816b)))) (q (q (q (w 0x14e42b28537033e 0x5c2588846802f 0x5e4db891309c6 0x2f62b2855d0171) (w 0x126428e840d0171 0x5c35c80bd108e 0x26f405a845508ba 0x69439c867b0bca)) (q (w 0x138442281b3136e 0x212436187d90e76 0x18b430b80090d7e 0x2c44df80010086) (w 0x10c7528019015a 0x6cc033862d0002 0x1ce42b28186802f 0x1545ab40198012))) (q (q (w 0x259c22c819b020e 0x1f943e384cf0166 0x13bc35f88490d86 0x7a202ac0090e72) (w 0x8cc21e805b028a 0x5040a3810f01ca 0xec02980110ab2 0x203455a84630a7e)) (q (w 0x36bc036859d09c6 0x1ce451a85931d7a 0x2e8c36187d90012 0x65c0a58c011f1a) (w 0x460d98043034a 0x1b639d871f0805 0x43c0b6803303d1 0x1b7c2ce8d130b32))))) (q (q (q (q (w 0x3c40cd84c7089e 0x3e345d186c300da 0x28d44aa80111802 0x6cc4c58017034a) (w 0x2439c80010086 0x138c3388b8c80db 0x1f6400487390a86 0x60c09f40ad9026)) (q (w 0x113c1b38c470b3a 0x2d5c26387e10976 0x2b4078819b0212 0x273c406803b0586) (w 0x1b0c3e38cb100da 0x28d46008f8d1746 0x262c2078017034a 0x1ce400080430366))) (q (q (w 0x12fc21a403b8012 0x150c04183f10d4e 0x2439c819f1496 0x1cec2708845104a) (w 0x1b600c86c30fb2 0x344c2cc80a103d1 0x66c263844f0dbe 0x2b046c1806d01e2)) (q (w 0x244c6008f8d1746 0x6cc0d28a35136e 0x1afc4248bbf0c2e 0x2439c8043081e) (w 0x1ff431e85de80db 0x12fc543854f171a 0x113c0f484a50066 0x138c2c9859902da)))) (q (q (q (w 0x67c4b3854300f6 0x1b0c3ec87c70e76 0x21245df8c011746 0x2439c840f0d7e) (w 0x177a041cf8d0dd6 0x17fc3fe857b08b6 0x12fc07e855d0a9e 0x41c0808b57098e)) (q (w 0x176403680830336 0x103c01d89bf177e 0x138442287391316 0x212436187d90f8e) (w 0x18b402180090d7e 0x255400889b71226 0x6cc0d28a350002 0xd9c12a403b802e))) (q (q (w 0x11fc0888ebd027e 0xc40f4816901ca 0x14c6008f8d1746 0x1d141d58c6a80db) (w 0x26fc02586171022 0xb4416c86750122 0xcac0cf8b3d03f6 0x1d4c08481f31c42)) (q (w 0x127c036809f1286 0x6bc39c8a350076 0x1cec2708845034a 0x2435f8a630d86) (w 0x26dc489862d0086 0x5c0d989550022 0x15405740118002 0x1584052827715c6))))))) (q (q (q (q (q (q (w 0x13843f880090e72 0x5e36187e50fb2 0xee4b580310f85 0x5da02ac4b51605) (w 0x1542d285c50102 0x1ab403d8407082a 0xec49c810911a6 0x1f643f28017156a)) (q (w 0x240c4b484d90d86 0x1584000897112da 0x1ce4008897912d6 0x334411b40178012) (w 0xd9c1028c910a56 0x6ac69f877d0586 0x12ec5a28033057a 0x66c3f08b570f86))) (q (q (w 0x259c35687c701e2 0x30045d189710d86 0x1ce44bc896b0ac2 0x3e340048d0112ca) (w 0x5da02ac0110002 0x25c44a6806f03ee 0x24e424f80090e72 0x1b600880010076)) (q (w 0x286c13e80bb12e5 0x20dc28b85b50b66 0x1b433a89750c2e 0x298c20685cd09c6) (w 0x1fc441288450fb2 0x138436186bf0d5a 0x25ac2b089711f1a 0x5c004873912f2)))) (q (q (q (w 0x402a803b1272 0x2d644a740018022 0x5e1e9844a8023 0x1c1a02ac11b02a9) (w 0x1b1c2718bdb193e 0x21aa036c6b10d6a 0x19845e9407b81c6 0xbc42bd8d588107)) (q (w 0x1b0459c82430dde 0x28dc01080408123 0xaac14f800e8043 0x3e1f482af0566) (w 0x11201fc5b5007d 0x2b741438a370bba 0x1060698a830d7e 0xa54140851b07c1))) (q (q (w 0x177418586b0808b 0x1ffc0228a370082 0x1bc0fa81ef0b62 0x2a0c39e83430662) (w 0x6640ab8a6315ba 0xd435f80d30bae 0x1f8408485fd05b6 0x19fc00487390036)) (q (w 0x173424080c88083 0x1ab450684090822 0x27e02886c30fb2 0x1bdc16e86c70d5d) (w 0x14dc208837702ca 0x27c53d85591bee 0x1b0c3e38c1b00a2 0x13140d389df006a))))) (q (q (q (q (w 0x253c4af8f2b12aa 0x424020895711fe 0x2439c801b0fc2 0x156c29340a18cfe) (w 0x25540088a6102b2 0x255c47f894f1e56 0x42402080a1006a 0x2439c801b0fc2)) (q (w 0xada01ac0990cfe 0x16c411d85670ffe 0x58c027838d02ae 0x1afc56e82db103e) (w 0x7d40e380d30e7a 0x13e0cc8d508083 0x10602280410182 0x10201ac6730069))) (q (q (w 0xd0c069873d1506 0x1bc16d81090bae 0x2439c86bf14c6 0x2f5a020c01b0fc2) (w 0x16ec30585bf0dd2 0x232410b829903ea 0x56c198828715ee 0x298c0848199029a)) (q (w 0x34c39e8a830d7e 0x11612180090e72 0xf842dd834317ad 0xa5414e829903ea) (w 0x8457b89ab07a2 0x6640af815b066a 0x34c54186bf14c6 0x6c3f080090e72)))) (q (q (q (w 0x11427c40a180be 0x244227859d0b6a 0x56c0ab8af703ea 0x34c541814b0332) (w 0xed412d890a808b 0x16b444d87990c1e 0xb4416c81a7035a 0x21c0408909074e)) (q (w 0x1c7c50089d114be 0xe04022805711a6 0xd408485fd07ae 0x1cec02f886b0cfe) (w 0x1f8400487390d86 0x2840a740ad8036 0x7ac12d82fa8143 0x1e643ff860f076a))) (q (q (w 0x6b42d6857b1136 0xe9c16882d9034e 0x297c04380811212 0x234c38f8a0113a2) (w 0x2b41c080a100ae 0x1b04121873b1672 0x17f41eb805f0d86 0x1ce400d87e10212)) (q (w 0x21ac33f80350012 0x15e33986810cf2 0x15646fb862b18f5 0x306c227809f05ca) (w 0x2439c86c30f8e 0x23fc4ab801b0fc2 0x15c4aa89df1e1a 0x253c79588d30296)))))) (q (q (q (q (q (w 0x6c3f081090cfe 0x15c056c0090e72 0x19fc00840af90d6 0xddc0fc89611606) (w 0x183c1cb8f5b0572 0x257c0578a4f0702 0xd4004873907ae 0x3c344ef81b110de)) (q (w 0xd6339805712aa 0x21ac02b80ad12bd 0x2be33d8034815b 0x306c1a3855b013d) (w 0x1b0c46987c702b2 0x3cac00880b18212 0x2b44a980af129e 0x1ce400d87e112be))) (q (q (w 0x255447f89570012 0xd4338886b00ae 0x16d464040118d02 0x1040fb806e806b) (w 0x6c00487390fc2 0x15e35f8a630083 0x16d401a8b5d0b39 0xa7414c85ba80df)) (q (w 0xa545fe832c815b 0x112057cba703ee 0x11612181990ee2 0x24427b83f508bd) (w 0x2bc3e687bd0f6e 0xe9c001855f0b5e 0x21c04081cb05b2 0x1c7c46989d11402)))) (q (q (q (w 0x2a0c3f08109008a 0x34c39d87d914c6 0x33439c86c30d7e 0x442f2801b0b0a) (w 0x116435805700be 0x69c6d6865d0769 0x1e7c4dd89d903d6 0x2ce423680af0ffa)) (q (w 0xb641d38a631506 0x1b0446981cb05a2 0x274450086bf01a6 0x1ce43f080a10212) (w 0x21ac02b80450012 0x17c008801b07ae 0x123c4a8866e808b 0x2b3c2da80350b3a))) (q (q (w 0x271a048c14b0022 0x233469089511cba 0x4404889ae8143 0x120c22f409182be) (w 0x103c30086450c92 0x16c43df87d109ee 0x72c1c5809103f6 0xd0c5eb8e211c8e)) (q (w 0x57c0ad8157001e 0x1ce4084804500be 0x298c36187d90fc2 0x243608b390d7e) (w 0x2845be40918036 0x2ce08483628143 0xdd41b781a11c9d 0x2ee00783d706ee))))) (q (q (q (q (w 0x13e445589510a45 0x39744ea40bd801e 0x2f41a1826b008e 0xe04544800f0176) (w 0x6b404880a10166 0x2439c87e1034e 0x4400d804501c6 0x1d2023c67d008b)) (q (w 0x15c4354075839a 0x27c60d40578cfa 0x27644ed898f0ac2 0x8a048c9c51236) (w 0x1dc01e8e370312 0x167c2ce82e50ab2 0x131460d844f013e 0x2b3c4c7887f06ee))) (q (q (w 0x1ce44e289d916fa 0x138441281b10fc2 0x6c00486c30f8e 0x8e0cc814b0022) (w 0xf60fb8a590ee1 0x1f8439c80230121 0x6c00486c30f8e 0xf433d81990022)) (q (w 0x1ce408481990662 0x298c43580450fc2 0x6c00480470d7e 0x86430b83588047) (w 0x11b403a878d0c0a 0xcbc1968b9705a2 0x14bc4c789091cae 0x2124531801b07ae)))) (q (q (q (w 0x1b0c39d871f0d7e 0x4244698081010e 0x21ac01180778cf6 0x18f40d68057008e) (w 0x2439c8011008a 0xf2011c01b0fc2 0x2439c81090332 0x234c33d8a5e808f)) (q (w 0x298c33e886b008e 0x11401189bb0d7e 0x2439c81090022 0x182011c01b0fc2) (w 0x1afc53180450082 0x281401e80608083 0x1ce408480450332 0x1afc53180230fc2))) (q (q (w 0xf6008801b0012 0xf433e807710d5 0x44022863d0082 0x6c3f080090e72) (w 0x8642dd403d835a 0xcb440080750476 0x21c04080ad05b2 0x19f443580ed167a)) (q (w 0x1044698a631092 0x26ec4df80670d7e 0x18f4011803d136e 0x1ce40848011008a) (w 0x8e00d87e10012 0xf63608b3900dd 0x11c567806f1409 0x298c12187e10296))))))))) (q (q (q (q (q (q (q (q (w 0x6c3608b390d7e 0x19d44c740418022 0x280438f83a7015e 0x1cec5318a830082) (w 0x21ac36186bf01a6 0x44011805f0cee 0x1f8400487390212 0x8e01186710036)) (q (w 0x293c1c0860f1a65 0x1061a18f5b07ae 0x1ce435f8a631c42 0x3c3400d89370012) (w 0x25540d8886f13be 0x10413540458046 0x7dc435821512c2 0x6c49b895b008a))) (q (q (w 0x2439c895f0022 0x6c443789df1e1a 0x152a020c02312aa 0xb741698431082a) (w 0xcbc50f80458c36 0x23fc4ab81f71466 0x298c4ae893712b6 0x9aa023c6bf1092)) (q (w 0x21ac10a8961097a 0x4244378041008e 0x1ce40d88f0d13be 0x24dc4ad895f0012) (w 0x4401189550036 0xcb41a18c348083 0x21bc43582c503ee 0x6c478686770212)))) (q (q (q (w 0x298c02080090e72 0x24dc008895b0d7e 0x10601189550036 0x3cac01240478cf6) (w 0x253c4b389f91bee 0x277c084886f008e 0x1f1c00487390362 0x444ad895f0d86)) (q (w 0x8c4aa801b126e 0x1d02008c0410ce2 0xf2011c08f0b5e 0x87c57840258486) (w 0x23c451585db03ee 0x1b0459c86bf1092 0xf612188d711da 0x1d4085802d0789))) (q (q (w 0x103c3a689e5172e 0x34c3c3863d03ee 0x34da016c6bf1092 0x23c41b2842d1a3e) (w 0x4400d88e511f2 0x2c4c06540418802 0x1a0443582430f72 0x3994495404785b6)) (q (w 0x2cac57840578e4a 0x38fc593880280cf 0x1de32c8c9280eb 0x95a047c25110d5) (w 0x93c435409184fe 0x24e049886a813f 0x1bd2050c5e910d5 0x337443540ad84fe))))) (q (q (q (q (w 0x2ce70d886a815f 0x209a05ec27f1ce5 0x2a2443540bf84fe 0x31e13f8b9a8183) (w 0x16f2064c27f120d 0x9fc48e40cd84fe 0x366146886a81ab 0x21aa06dc27f1bb9)) (q (w 0x35f443540dd8406 0x386415886a81bf 0x21aa071cb9910d5 0x11e443540e79452) (w 0x3b6105886a81d7 0x21aa077c8c110d5 0x2ec43540f78682 0x3e007886a8177))) (q (q (w 0x195207ec0090e71 0x212403081f70cf6 0x4447880090d7e 0x375c00741018ce2) (w 0xd0c6e140c18182 0x237c33d8b0900ea 0x1d600888f103ee 0x17646eb8dff0345)) (q (w 0x1d42c184a100c6 0x23c400d80c103ee 0x23d408080d30f0e 0x18bc02d40638022) (w 0x404200806280b7 0x3c63f8ba680c7 0x23ac47a826b0686 0x34c54188f311e2)))) (q (q (q (w 0x23e446f806301fa 0x19d402040758022 0x10603a800900fe 0x1d600d838100ad) (w 0x17944798439007a 0x4402088df00c6 0xf841d3860a807b 0x22c14a8299053a)) (q (w 0xddc0078243174e 0x2f742b1804d1116 0xf44728e4513f2 0x23c447588ed11ea) (w 0x34c39e8a8311e6 0x1b0c3e386bf0faa 0x4446f806301fa 0x3e02084010082))) (q (q (w 0x3a01ec4ed094d 0x26400740418cf2 0x22c40a58024809b 0x3754139849a804b) (w 0x3af40c9870f07ce 0x23a417c80790d8e 0xe9c0be88b1004a 0x2dc3dc814b1116)) (q (w 0x158402f82db148a 0x9607e88eb11f2 0xc9c2e184e30725 0x1b1c6d686bd0bb2) (w 0x5a4385865913a2 0x1bc03c80350296 0x2400d83d714ae 0x1b0459c805f0486)))))) (q (q (q (q (q (w 0x3f447588f90ac2 0x13446f8041004a 0x5fc01b40258022 0x3e6a01bc0110302) (w 0x19fc01b8b030ce6 0x3c07e80251162 0x13402088f911d6 0x6dc1aa40258022)) (q (w 0x295c03c870d0cb2 0xde475824307ae 0x22c42d3867f09d1 0x23a447586c11542) (w 0x3c01288e9006e 0x104026805f11be 0xfc02340258022 0xd42be8160806f))) (q (q (w 0x17646d6865904d2 0x100401b80750052 0x2ce402f88df001e 0x10402680110d82) (w 0x31e44f4400f804a 0xb6c522803d0ada 0x270201ac8e901fa 0x1a443ae8079074e)) (q (w 0x1d42ec8dad0cb2 0x90c4758401006a 0x1b0459c88df00be 0x23a40128041009a) (w 0x6c46e8011001e 0x9ac07e400f8022 0x23c4191885711ea 0x3c00088eb11f2)))) (q (q (q (w 0x7a012c6710023 0x22dc226401f972e 0x3cc2dc800c806b 0x17b4358400d806a) (w 0x42c2d640378be6 0x25c401689648083 0x2762016c00f129a 0x30c04e404780ce)) (q (w 0x540e4825f048e 0x2c24194832d0096 0x560fb8803144e 0x2c241d481ef1d99) (w 0x256c48d82db0756 0x13615082b5002a 0x18e1c6823b1d99 0x3cc1a18231041d))) (q (q (w 0x3f449e876d0ab2 0x259469489f880cf 0x3c4b8896b12ea 0xad2037c6c30f8e) (w 0x2f7200ac2a1002a 0x25544a785c700ee 0xcbc020872a80eb 0xb6c5cb823b006e)) (q (w 0x541a5834500ea 0x289c02581c90472 0x179c31e81f71006 0xd1403140418542) (w 0xb6c02683d90696 0x1044ad891b138a 0x3f401286e10c7a 0x264c00f8b088083))))) (q (q (q (q (w 0x248c4e6895f1282 0x1e8c191806f0082 0x1e1c54184e1104a 0x1b0c3e380d30e7a) (w 0x3f403086bf15ba 0x1d3455a401f8cf6 0x3f435f8849001e 0x1a442be811e8083)) (q (w 0x171c2558659006a 0x26ec067898f0382 0x1384412800f0082 0x12842ec80fd005a) (w 0x176402380250646 0x3f433d801f0942 0xc8c03086bf1092 0x224275401f804a))) (q (q (w 0x25d447089f90212 0x1f1c07e896d12d6 0x16c37d40258d86 0x7a016c0f30106) (w 0xcba00fc6790ce2 0x111a01ac10b03ea 0xa843264041844a 0x1360078988808f)) (q (w 0x3bcc752803f00d9 0x10c02685db05b6 0x2b7400780fd1b3a 0xfe04c801f0d7e) (w 0x16d438586c70195 0x53444283a7117a 0xb6c1218a450f72 0x3c4a6897311c2)))) (q (q (q (w 0x7c01f80d30e7a 0x18e0e480aa80b7 0x64429280e50a19 0xe22036c5b51d12) (w 0xea41d5810303de 0x1ee40248357133e 0x17c0108243148a 0x1afc56e80371506)) (q (w 0x34c3c382db006a 0xd615080fd003e 0x1ee41ed804f11e9 0xb6c01a89dd148a) (w 0x2a0c02d8063009a 0xd600f803f01a6 0xc8c392862700ad 0x28401fc035003e))) (q (q (w 0xecc12d8d728093 0x18ac033404f874e 0x3ba43ed811f0b72 0x184202dc5831dce) (w 0x2640084067840e 0x14743448b0280df 0x20f40f586cd1b5a 0xeac39587590ebe)) (q (w 0xad431186bd0752 0x235c4768edd0ac2 0x2384475862d10ae 0x21143d180fd0646) (w 0x1bc3608b3909c2 0x17f40078001009a 0x7c02f80350022 0x46007800111ea))))))) (q (q (q (q (q (q (w 0x19fc2f240498092 0x1be00f8011007e 0x115c2ac802912d1 0x25d44b58965141a) (w 0xf7c19288008053 0xb44037802904ca 0x16841d381630396 0x196424186910eba)) (q (w 0x1e8c39e8b391b5a 0x138406986c105e2 0x1794024805f0486 0x3c008803f0bb2) (w 0x460268035003e 0x302c32540298806 0x191c5008ab5089e 0x1c2c32c83a70cea))) (q (q (w 0x158435e86c70e0e 0x215c47580fd003a 0x237c12188f90646 0xa447989a31672) (w 0x7c00780010022 0x8f414b8a268053 0x26c05481b4806b 0x2124069873d0bb6)) (q (w 0xb6c01b86c11672 0xfe1a586bf15ba 0x8fc50e82670719 0x3aa410c883d0eb2) (w 0x4844b882cd0616 0x34c39e890312e6 0x1afc56e80371092 0x1fc5eb8d10806f)))) (q (q (q (w 0xa406987870022 0x12602682db01fa 0xe340e4803f0085 0xb6c024803707b2) (w 0x3c069873d009a 0xa437080110d0e 0x249201bc01f00be 0x147c1878b1b03c6)) (q (w 0x24ac392805710ea 0xc8c2f280370b06 0x19cc0048029003e 0x34447540118022) (w 0xa647c801f8062 0xa201bc0110fc1 0x19fc01b800f0002 0xfe29484188053))) (q (q (w 0xa14236829d03ad 0x141a024c5b715ee 0x74c212404d85ea 0xbc029804d03aa) (w 0x7c4145402f8b06 0x1243cd80810eae 0x280416f82d5076a 0x3c481806513a2)) (q (w 0x17c42ed80d31506 0x10e41218a1d0cba 0x267c0f68e828093 0x5ec021835f0092) (w 0xdc5d1836b037e 0x2a0c4c48d9d0486 0x137c21c867b01a6 0x12633f800f0052))))) (q (q (q (q (w 0x1794017803f1249 0x19b400b402f8012 0xa8c20987cf19b2 0xbc00bc36b0b06) (w 0x3c5d18049005f 0xdc0df867b0052 0x2e8c1b58a3c807f 0x90c40081ed006e)) (q (w 0x19ec01488df11e6 0x3c47088f50542 0xbc33f803f0872 0xa401b8ba31f1a) (w 0xa633a867b001e 0x38403082590145 0x1406f80e301da 0x45401981ab000e))) (q (q (w 0xb8416580110fc2 0x2e8c7c68c011f36 0x238400887e111d6 0x3c00088f90052) (w 0xd4c1d48302800b 0xac32e86231d0a 0x26415085c70486 0x3674368882914e6)) (q (w 0x444758f9b0cf2 0x23b446b88df11f2 0x3c00088e511c2 0x23d400285fd0052) (w 0x259a002c00f0002 0x18540788a09142e 0x180c19f833905ce 0x367438a85db03da)))) (q (q (q (w 0x103c5d1836b00c2 0x10c3688a13156a 0x1401480fd001e 0xcfa015c0110fc2) (w 0xfac3b0888900d6 0x24c00887e106d6 0x2e8c1b580e703d2 0x151400780110fc2)) (q (w 0x3c5d1836b0056 0xae00280110fc2 0x138c238816d0b3d 0x3c428483c51d4a) (w 0x443f080ad03d2 0xa455a840f1f1a 0x3c02186c30fb2 0x6ac05f402f81fa))) (q (q (w 0x1f8408a80331742 0x216c03640338022 0x1c5475281ed02da 0xbc0788d9d0a12) (w 0x3e3400480ad03d2 0x443f08ba306d6 0x1f640148ab5081e 0x3f400780430d86)) (q (w 0x4440648f3c805f 0x3e34019802f05ce 0x1f840078ba306d6 0xbe01580050022) (w 0x23844b58b4509cd 0xce0078029156a 0xde6958bdd11d5 0xcfc078807312cd)))))) (q (q (q (q (q (w 0xfe07e8ba306d6 0x367432b86590b8d 0x8e412185d914be 0x262462f86090512) (w 0x3c0148ab5081e 0xfa024c2a101fa 0xdc227804903da 0x284c015802f0066)) (q (w 0x1b444148a730f8a 0x3c55a8043081e 0x1400887e101fa 0x3c600402b8052) (w 0x137c04c802a805f 0xaa019c00f005e 0x3c01784df0cf2 0x1a407c89d0806f))) (q (q (w 0xb9c07481dd059e 0x7b442d8e830672 0xdc6ce824318be 0x3e34017802b136a) (w 0x1f845d1836b1312 0x1b4453980330022 0x1400784df0052 0x1f845d18f8d002e)) (q (w 0x1426f802b0022 0x19cc002c02f001e 0xae2018004802f 0x131c1ed80511021) (w 0xc1208085050e 0x2b8c062810d0e92 0x34c4b387d91506 0x3f4008800f0efe)))) (q (q (q (w 0x23ac06885610026 0x237c00888dd11f2 0xa447288e111ae 0x4478802b01fa) (w 0x3c5d18129001e 0x1643014001802e 0x842ed8dad052a 0x3c4c480051b3a)) (q (w 0x103c5ab84bb0ce2 0x2ce43bf87c70086 0x2a0c3688a131346 0x2ad404680fd01a6) (w 0xa40158005001e 0x5e07a8d108007 0xc0028f8d1802 0x143398001001e))) (q (q (w 0xfe400e89488007 0x2e8c1b5802d0106 0x3c00087e10006 0x29b2000c0050022) (w 0xe0c000400381a2 0x4004837e800b 0x213c108870e801f 0x18c42da8e8914e2)) (q (w 0x46000816f078e 0x16d47448653197d 0x5bc1e38afd0c62 0x3e3400880218002) (w 0x3e32008c061001e 0x44014c0011a16 0x6b405d4011801e 0xef405987768057))))) (q (q (q (q (w 0x9c016c00101f6 0xb2017c0010022 0x440178001039e 0xb61e080008023) (w 0x2017c24d0001 0x23c000403384a6 0xfe0b78000806f 0x2024c39d0001)) (q (w 0xe8c000404d8742 0x14e1e3800080a3 0x202bc3a50001 0x9c000405985e6) (w 0x19604f8000804f 0x2035c3bd0001 0x14533406f872a 0x1d656b800080e7))) (q (q (w 0x203bc6930001 0x36440004079989e 0x20e6d0800080ff 0x2042cd0b0001) (w 0x141d9408993f6 0x23e76580008117 0x2049c3110001 0xdec000409b88c2)) (q (w 0x27e3b58000813b 0x2050c4050001 0x36400040a381aa 0x2b608e80008153) (w 0x2059ca510001 0x9bc00040b78c62 0x2fe00282e28177 0x2061c9870001)))) (q (q (q (w 0x73c00040c58cbe 0x33e06e80008197 0x206acbfb0001 0x5cc00040d9952e) (w 0x37e1bf800081bb 0x2070cd070001 0x3bc00040e381d6 0x3a607b800081cb)) (q (w 0x2075c1510001 0xa4400040ed87de 0x3ce114800081df 0x207acafd0001) (w 0x321400040f78a5a 0x13e002804e8003 0x3d2002c00500b5 0x3e3402187f5089e))) (q (q (w 0x44030823900be 0x1c3a008c0110052 0x29c47448cc30c42 0xfc02980b70b6a) (w 0x1c940378d7280b7 0x16c042406f8b06 0x18400480df1f1a 0x847c6405b8022)) (q (w 0x8602d800901be 0x86010800f0051 0x1ea013c02700dd 0x9c01480c10056) (w 0x1842f280110042 0xda410080ba8023 0x6c05b8f8c8043 0xa621c8ab4804f)))))))) (q (q (w 0x18b4013805913e6 0x1b44509805f0152 0x4400d804301fa 0x39c072402780c2) (w 0x841b580a100ea 0x6c5d18f8d004e 0x210a008c4030022 0x14c7c640038006)) (w 0xe46e04021809a 0x17c55a80431d4a 0x10e4008800f01fa 0x27806e))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16376365237),(1,9150620989089345781894),(2,75264155531550170324811831),(4,215),(6,1121525510368862322),(7,193),(8,15436832814),(10,435612943369210359391100203294945976967215),(11,1121528808903680030),(12,544997682620997697),(13,1581239),(14,1974493),(15,1035941726030602270),(16,12886294682),(17,193128923104871765245213884422),(18,594269251096763184337228587042),(19,1080990365882523694),(20,12885540910),(21,1121502416597270559),(22,1548469),(23,15772000427),(24,13893034119),(25,15771984011),(26,91277847448042775972798509),(27,15771983918),(29,9150621002286572691520),(30,75259875432023017860251670),(31,14698127515),(32,101716906573991),(33,15436611686),(34,10505803156077882953738624367122275008883296878626),(35,13577312604388730609711),(36,12617924778),(38,12617859226),(39,4949502225235714636993796780605468),(40,103366039781530),(41,1548445),(42,8486470661088258187378),(43,11946770586),(44,12282388594),(46,69521278372140892583297054),(47,1917034),(48,1925166),(49,1360219033223684131),(50,11476754478),(51,511825890785308596770602105614406819569751),(53,1581245),(54,66196584677127546947706995),(56,166029410197518),(57,12684861536),(58,101167351931027),(59,100616455241842),(60,12953403546),(61,128655813247022),(63,12953518256),(65,120960977617053),(66,14698234013),(68,12617703571),(69,30225396227354094496661532),(71,86322065752160),(72,1053936882281431087),(73,100616589492363),(74,15503720560),(75,3813882065300887530300500944554509637148467218),(76,1892398),(77,105563519238241),(78,103366375071858),(79,846777345796784242),(81,1053945678844493871),(82,2454456319384417372527687511588895),(84,131953677172782),(85,11142914320168420458531),(86,12281856078),(87,968374537145081902),(88,1260128232782483946473938960096592820500160526),(89,120959165169803),(90,1349350272047934563813532546852052300195921946),(92,30226687684108831536250908),(93,136901547188390),(94,594274090083926915833163513903),(95,282280554021248159845097685010),(96,136902150045726),(97,100614911615090),(98,109413688991858),(99,1035925232282550319),(100,126455045496879),(101,100067169353843),(102,8633846428353745231919),(103,9731162142),(104,1035928528602734689),(105,432),(106,16376365213),(108,12953469082),(109,1053939631060500527),(110,1017933376915955826),(111,1753281),(112,12148097178),(113,824244503044833326),(114,94018043166766),(116,4362453022),(117,100617327558790),(118,14362083392),(119,100616723734642),(121,8670798477591716356242),(122,14698496157),(123,12282208403),(126,86),(207,1288046537603203086),(209,57181517660198),(212,6288161053426657768778425201737759),(220,1666451723256750181),(232,94018043199622),(235,14905419600110310195234),(244,105562915291270),(249,11437526317883373985814),(259,113643491678320666228826199),(265,98968060395688),(310,846816881224440323224990384150),(327,55497297290311987246705503494408912910),(340,2271877482961575959455378239143952),(346,11806425149670160793647),(357,74962256289195862197280815),(368,9150666050926625734753),(372,824258247879999602),(374,134704738541683),(380,522480784801194034),(382,819754100241612915),(394,932350685781024902),(397,517972787999858726),(414,856757880895007686586643243027),(440,12765664863547799822362),(444,257522661221303457866307723295),(451,111829881547431942942285874),(482,47834259308566),(513,1974318),(523,11437499269896189689875),(540,1695790),(566,14942074387581001416719),(567,4243188036150804275226),(611,463918595677175822),(612,369),(616,247617025176164644919093821456),(623,16107700336),(624,413),(638,8486326530504804843567),(644,103367400792108542871592982),(681,864787895008985224),(691,1823976541990764550),(704,412439344547089440561368749610893110755334),(711,1558295504352788506),(714,990897483755503756),(729,930967483754975380807849967688),(739,111225344855148633803726895),(741,34760565381070958293868591),(742,12617969311018801094687),(743,27506272499040244306853919),(751,194621209395299),(754,15705358563),(757,1693419988130136120),(763,117110606110834),(764,1693419987324829752),(776,931005871798895162593184219232),(790,16644571256),(799,8486470663288824971398),(819,1657386792259289136),(850,950359589014364275),(854,396364600662482975),(860,50583642456090),(862,66528238829624),(863,420),(865,428),(872,424),(883,4243215057748501389391),(905,34155991687194967395319822),(906,517972787932479526),(911,10551893420373029634070),(914,136904365719666),(925,3514655),(927,1914056233065988110),(937,1116998272918749241),(938,3547423),(952,463901001343385614),(959,3506368),(963,3547447),(971,1121528264315601077),(976,31435871654542306642878486),(978,3547457),(995,3514703),(1002,3449175),(1004,3514711),(1005,136903963148402),(1008,1490998),(1010,3514715),(1017,8338910223695174844530),(1024,26391433527334),(1025,463901001410535438),(1038,36573843430029008950460454),(1044,3481969),(1067,1116998272918429726),(1081,864791192133902366),(1095,66527433523256),(1114,3948067152569081397327),(1129,17044175241230),(1147,12322906976431257542670),(1149,8634058124470709272606),(1170,9187496482084272898162),(1184,8855473083357954695207),(1203,463919145969901590),(1228,9150666030035837517881),(1231,11142342363015744405542),(1233,3408064),(1259,59847953079089831810809991),(1270,16643981377),(1273,886401642377635721902182555727),(1275,1117019159009239136),(1278,3449209),(1289,3481959),(1299,11142297321521979711530),(1304,108203325485551235583762470),(1313,1099006964556718218),(1327,113256140496911),(1329,3449143),(1337,3481903),(1340,1697887849535553558),(1345,3547439),(1351,2941271),(1370,13825998926),(1386,203417369329699),(1390,3449203),(1401,3416435),(1410,1400676665629884454),(1421,14765433011),(1438,1035927976296177703),(1440,16617195862012035674647215643683971087),(1442,8855365002463449587776),(1457,12618090910408166268950),(1489,1573016),(1499,886401642377635721902182293551),(1504,864753254150823966),(1522,12765664862997775466522),(1536,1573008),(1543,132506923532469),(1567,828762946549137542),(1664,8486466157489234174016),(1684,927847080649941007),(1711,111225640025577860217970735),(1731,13577348635934797389872),(1735,26599578134329822517215302),(1808,11437373169657520111647),(1826,1035941169831927838),(1830,856757874586225719177231654943),(1839,981897975645864011),(1859,123617129618052973334986786),(1874,14631305306),(1900,8634098644228005576842),(1902,113643491624268673533354039),(1915,435802349553976100503210213406),(1921,16173875230),(1923,108203104088588605979025455),(1947,132504104665261),(1958,810742502202146832),(1990,1573020),(1997,1080977166776803358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568132 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1b1c7c680531485 0x1ec27088450c22 0x9e01b8065004e 0x8601380790041) (w 0x158420786ad019d 0x18b40218ab51802 0x243f080df01fa 0x29405a40278872)) (q (w 0x69403089bd1cbe 0x26ec475814b01da 0x262c4d48913136e 0x27dc21c80fd0012) (w 0x8401389bf1386 0x30447040218022 0x94014402781d2 0x6cc0218ea51206))) (q (q (w 0x443f080270056 0x12fc5a040218042 0x259c26385cf086e 0x262c72f840f116a) (w 0x42403089bd0872 0x26dc48989a901fa 0x250c4df88eb1376 0x8620180110042)) (q (w 0x10c55a89f30c59 0x6c05480fd00be 0x8420186d11426 0x38a012c43900c2) (w 0x15400180e501de 0x16406e849f015e 0x1842f28025015a 0x173a001c0210022)))) (q (q (q (w 0x9c20784ed08ae 0x17c0218ea5156a 0x44030843901fa 0x4600180210036) (w 0x16403085e50e49 0xe01080030022 0x132008cb05065d 0x26400140218472)) (q (w 0x960d489428007 0x15c06580e10425 0xa601f8f8c804f 0x36c52182ed00fd) (w 0x2c2a8863f0cf6 0xbf435280d7000e 0xc06c80df00d6 0x2664710400780f2))) (q (q (w 0x25ca005c8f51282 0x25c44bc8939176e 0x68c35480668057 0x4240fb8617065e) (w 0x2114470897112f2 0xc35f8a6309c2 0x26ec3a98014806f 0xe63f080030366)) (q (w 0x23c447c88730029 0x29cc53180370072 0x138436886bf0f46 0x563f080fd0006) (w 0x2ad201bc2cf00a1 0x3f408485090cf6 0x3a94021877f0fb2 0x247c6805300da))))) (q (q (q (q (w 0x844cf40399746 0x29cc26f803911c2 0x7dc7c680530da2 0xe1a010c7e10086) (w 0x17c38a831b008a 0x3a942768ad50042 0x14c03681f70372 0x247c68ba30086)) (q (w 0x2bcc26f87e101fa 0x1e00380031346 0x3e345d1805300d9 0x8e401b40218012) (w 0x9744b682a8806f 0x200c3b883dd043a 0xa541f48c01014e 0x1161a186871006))) (q (q (w 0xfa416282c11e99 0x19d455a40559e6e 0x114046807d00aa 0xcbc1a181cb05a6) (w 0x1f8408481f7065a 0xc35f8a6301fa 0x15606f8042808b 0x1160048007008a)) (q (w 0x19c447985cb1e05 0x3f43f0804511e2 0x2002003c0070006 0x1cfc368404583ee) (w 0x16e07f841680af 0x242013c1e1004d 0x4028831f0166 0x37c00e8c0f1636)))) (q (q (q (w 0x1c0f28003005a 0x2402a40018012 0x9e013800680a3 0x11426f80391781) (w 0x1f8400180270472 0x14400480df0002 0x23e402d8566804f 0x17bc30d81d7082a)) (q (w 0x1c541228a3100c6 0xac4cf8f07006a 0x1e5c0fb800b002a 0x298c01680df00a2) (w 0x1b4435f8a731426 0x3f43f08001004e 0xc00383010012 0x72405589028003))) (q (q (w 0x17c402389cc800f 0x22427e400b8bde 0x5600180eb187e 0xda010c0290041) (w 0x1c7c01e80570296 0x2ad4752807314be 0x1b0c39d81091f1a 0xf5c010402781fa)) (q (w 0x15c12f808a8053 0xa8415a82d303de 0x26fc52f80251c42 0x6cc1eb87e10ea6) (w 0x18c3c387a5034a 0x209400580d31506 0x82005c0fd09c2 0x23da015c00901be)))))) (q (q (q (q (q (w 0x25a413680ed0baa 0x244b28d2912e6 0x1f84084800901be 0x19e436187d90f8e) (w 0xb6015800301fa 0xa8401340298052 0x6cc1eb800309be 0xc01680290016)) (q (w 0x234a005c6730fc2 0x234a013c1091a52 0x42401381b314be 0x52c00180fd0fc2) (w 0x2e007800b0002 0x9e005801b0041 0x25c147855b1c99 0x25d44b280fd168a))) (q (q (w 0x34a44b4833d12d6 0x1f643e3873b12ca 0x2a0c00386c30fca 0x6e4005801b01a6) (w 0x3f400186bf15ba 0x2ea003c009004e 0x147405c402986d6 0x163c35c82f908a2)) (q (w 0x134024814b059e 0x13b436187e500a6 0x7b401489ed0032 0xa8402b82890472) (w 0x2e8c75289bf14be 0x2a0c00d8f8d156a 0x1afc56e81b901a6 0x6940d9800901fa)))) (q (q (q (w 0xc0058027000e 0x3240a340078ce6 0x3c42ac836b0052 0x29428486e70c5a) (w 0x10c55a8ba31d4a 0x6e436187d90036 0x2407e86bf15ba 0x9c0698a8300e2)) (q (w 0x6c0038ab5011a 0x19fc003c0030016 0x146424080b88017 0xdc45f284330ba2) (w 0x4242e6814b078a 0x1f943ec87e10002 0x1afc56e81b90d86 0x13b4004802b0016))) (q (q (w 0x1a42a9401981fa 0x5406480c7062a 0xc41b5802901ee 0x1c00180530032) (w 0x3a945d18c010016 0x567c6817b0056 0x1a404981df0179 0x7a418a808f0976)) (q (w 0xec07b80d10596 0x1c00180190062 0xac7528c010016 0x543168f8d02f6) (w 0x19d4003400b801e 0x14c38640078016 0x3e3433c88fb0b42 0x171c32c88e909da))))) (q (q (q (q (w 0x3f401084e1104a 0x23ac47088e50006 0x172005c00711ea 0x52c01f88e908de) (w 0x13200ac0fd0012 0x1c5447980f300a6 0xdac014807503da 0x66000800711e2)) (q (w 0xb2a005c67f0015 0x3e6c72280150032 0x3e3447588e101fa 0x2c00180071746) (w 0x17440818b628033 0x23a400983710046 0x52c01f809b0096 0x1f840008803008a))) (q (q (w 0x23ac0e18f8d11ae 0x1f943ec88e10542 0x3f400188f50d86 0x127c003800b11e2) (w 0xc5477b40138032 0xa403a80c9018e 0x2e8c7c68c0106d6 0x4c01882e10062)) (q (w 0x23ac001800b0032 0x7406a400b800e 0x662f586c70027 0x23ca00dc6730015) (w 0xa433881ed0e2a 0x1584010805c804f 0x54000802711f2 0x3e3447580091c8a)))) (q (q (q (w 0x6c478800b1746 0x3e32000c0fd000e 0x30040058007002e 0x7c42b8018802b) (w 0x400a88f90ac2 0x2c00d84e1108a 0x1c07e88eb1f1a 0x2e8a000c00901be)) (q (w 0x40064007801e 0x34046c7400b800e 0x138c2278ab5168a 0x20c07a86710cf6) (w 0x25ac2b080090b6a 0x3e34005862d01fa 0x5653c85f8801b 0x2fc3aa8159033d))) (q (q (w 0x177c30280111012 0xd241a78e870ffe 0x16cc28b85cc8023 0x1dbc4fe87d5040e) (w 0x1c4c14484cd0996 0x5400080110532 0x158400181f70c2e 0x2a3c2e640118212)) (q (w 0x11b42ef84ef0c0a 0x474381d70ffe 0x7dc00a8349069e 0x289a00bc1090006) (w 0x199c13084870b02 0x5c14c84c91b0e 0x185c00880870102 0x4600185610212))))))) (q (q (q (q (q (w 0x5e331801d0e19 0x10c00680111d49 0x240c4b6896b0cf2 0x2c31680fd0c7a) (w 0x3e34029801709be 0x199c24384d0801b 0x1e0c2ae88291abe 0xcb400a8379081a)) (q (w 0x10c59e89f70f42 0xd3415089b70cf2 0x29c084800d0366 0x18b407e87e11802) (w 0x14c00b84df0016 0x8a006c0031f1a 0x2a0c1448a270096 0x212c0858103081e))) (q (q (w 0x185c76e8015103a 0x215c150856103ee 0x238433c88eb11e2 0x5c26f800d11ae) (w 0xc029800b0c5a 0x1f8460080a71f1a 0x34a4058400b81fa 0x240c07e8ab5168a)) (q (w 0x742006c96b12da 0x460038111022a 0x1dc19d82e90081 0x3bc019802f0022) (w 0x2c003800100b2 0x16d43ed400b9f1a 0x1794492401580a6 0x5402985f7000a)))) (q (q (q (w 0x3e3400480070002 0x212002c7e10016 0x14c2da8595019a 0xfc600800b0006) (w 0x19fc00640159f1a 0xc00a8ea509be 0x28a006c6730fc2 0xb3c05f801784b6)) (q (w 0x7cc710832f0692 0x13bc006804303ee 0x25b44b585610b9a 0x424002862d1206) (w 0xc35f87d514c6 0x3a9407e87e10016 0x47c68053002a 0xc1400b808a801b))) (q (q (w 0x13843d18003056a 0x2541678913136e 0x9471081ef167a 0x14c00681b3069a) (w 0x143168f8d02f6 0x2c00186bf14c6 0x13a006c0fd0fc2 0x137c15a8623061a)) (q (w 0x23b446b8f8d02f6 0x1b1c27087a311c2 0xc42b888f0d7a 0x3447585610016) (w 0x4c07e80050c5a 0x215c7c686bd0d8e 0x18b400688eb0ac2 0x275a001c0fd000a))))) (q (q (w 0x3b6400880c3018a 0x5404e809f0fe6 0x2c003805301ee 0x3bc02c8c010012) (w 0x3c0008f8d0006 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h31 h55 h59 h61 h79 h95 h97 h112 h119 h123 h125 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,Z948,(R u98 Z1740 98),Z2610⟩,⟨⟨Z314,Z3913,Z314,Z314⟩,Z1130,(R u34 Z1910 34),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z525,Z3986,Z525,Z525⟩,Z1288,Z2102,(R u126 Z3221 126)⟩,⟨⟨(R u16 Z687 16),Z4088,(R u16 Z687 16),(R u16 Z687 16)⟩,Z1446,(R Z2271 u112 112),Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),Z1781,Z2664⟩,⟨⟨(R Z350 u79 79),(R Z3931 u112 112),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1191,Z1962,Z2901⟩,⟨⟨(R Z560 u79 79),Z4008,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1337,(R u98 Z2148 98),(R u63 Z3274 63)⟩,⟨⟨(R u16 Z778 16),Z4119,(R u16 Z778 16),(R u16 Z778 16)⟩,(R (R Z1497 u95 95) u125 125),Z2329,Z3613⟩⟩,⟨⟨⟨Z187,Z3849,Z187,Z187⟩,Z1037,(R u98 Z1829 98),Z2719⟩,⟨⟨(R u1 Z417 1),Z3949,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1226,Z2016,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z613 u80 80),Z4040,(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R Z1393 u95 95) u123 123),(R Z2195 u59 59),Z3384⟩,⟨⟨(R u16 Z796 16),(R Z4138 u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u126 Z1533 126),(R u63 Z2390 63),Z3680⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3895,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),Z1875,(R Z2779 u62 62)⟩,⟨⟨Z455,(R Z3966 u79 79),Z455,Z455⟩,Z1259,(R Z2062 u112 112),Z3071⟩,⟨⟨Z637,Z4063,Z637,Z637⟩,Z1425,Z2229,Z3496⟩,⟨⟨(R u82 Z907 82),Z4162,(R u82 Z907 82),(R u82 Z907 82)⟩,(R (R Z1653 u80 80) u95 95),Z2513,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3792,(R u65 Z26 65),(R u65 Z26 65)⟩,Z953,Z1751,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z318,Z3918,Z318,Z318⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z1922 34),Z2871⟩,⟨⟨Z531,Z3993,Z531,Z531⟩,(R u18 Z1299 18),(R Z2111 u97 97),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z715,Z4104,Z715,Z715⟩,Z1455,(R Z2297 u61 61),Z3582⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),Z1792,Z2673⟩,⟨⟨Z380,Z3935,Z380,Z380⟩,Z1208,(R Z1983 u55 55),Z2921⟩,⟨⟨Z565,Z4014,Z565,Z565⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2157 98),Z3321⟩,⟨⟨(R u16 Z782 16),(R Z4124 u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,Z1501,(R Z2354 u62 62),Z3632⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3861,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1051,(R u98 Z1840 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u1 Z424 1),Z3953,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1231,Z2021,Z2968⟩,⟨⟨(R Z617 u80 80),Z4046,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1398,Z2205,Z3427⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4143,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1538,(R u63 Z2398 63),Z3691⟩⟩,⟨⟨⟨Z275,Z3899,Z275,Z275⟩,(R u82 Z1103 82),Z1887,(R u126 Z2793 126)⟩,⟨⟨Z497,(R Z3971 u79 79),Z497,Z497⟩,Z1265,Z2070,(R Z3093 u59 59)⟩,⟨⟨Z651,Z4069,Z651,Z651⟩,Z1429,Z2235,Z3524⟩,⟨(R u82 Z914 82),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2539 u97 97),Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3801,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z966,Z1764,(R u119 Z2639 119)⟩,⟨⟨Z323,Z3922,Z323,Z323⟩,(R u119 Z1168 119),(R u98 Z1938 98),(R Z2883 u55 55)⟩,⟨⟨Z541,Z3998,Z541,Z541⟩,(R u82 Z1319 82),Z2117,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R Z720 u80 80),Z4109,(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R Z1471 u31 31) u61 61),Z2307,Z3593⟩⟩,⟨⟨⟨Z139,Z3835,Z139,Z139⟩,(R u82 Z1010 82),(R u34 Z1800 34),Z2691⟩,⟨⟨Z395,(R Z3940 u79 79),Z395,Z395⟩,Z1214,(R u119 Z1990 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z599,(R Z4025 u112 112),Z599,Z599⟩,Z1369,(R u98 Z2163 98),Z3327⟩,⟨⟨(R u16 Z786 16),Z4128,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1508,(R u126 Z2363 126),Z3639⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3875,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,Z1854,Z2733⟩,⟨⟨(R u65 Z437 65),Z3957,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1236,Z2033,(R u126 Z2992 126)⟩,⟨⟨Z624,Z4054,Z624,Z624⟩,Z1404,(R (R Z2219 u111 111) u123 123),Z3463⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4147,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u126 Z1542 126),(R u16 Z2448 16),Z3706⟩⟩,⟨⟨⟨Z287,Z3903,Z287,Z287⟩,(R u82 Z1113 82),Z1898,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z512,(R Z3975 u79 79),Z512,Z512⟩,Z1273,Z2080,Z3113⟩,⟨⟨Z664,Z4073,Z664,Z664⟩,Z1436,Z2252,Z3540⟩,⟨Z924,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3808,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z972 18),Z1769,Z2653⟩,⟨⟨Z333,Z3926,Z333,Z333⟩,Z1186,(R u98 Z1948 98),(R u119 Z2889 119)⟩,⟨⟨Z548,Z4004,Z548,Z548⟩,(R u82 Z1328 82),(R u34 Z2128 34),(R u63 Z3270 63)⟩,⟨⟨(R u16 Z726 16),(R Z4115 u112 112),(R u16 Z726 16),(R u16 Z726 16)⟩,Z1481,(R (R Z2323 u111 111) u125 125),Z3598⟩⟩,⟨⟨⟨Z176,Z3841,Z176,Z176⟩,Z1023,(R u34 Z1811 34),Z2697⟩,⟨⟨(R Z403 u80 80),Z3944,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1222,(R Z2006 u111 111),Z2947⟩,⟨⟨Z606,Z4035,Z606,Z606⟩,(R (R Z1389 u95 95) u123 123),Z2174,Z3335⟩,⟨⟨(R u16 Z791 16),(R Z4134 u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,Z1528,(R u126 Z2375 126),Z3651⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1074,Z1867,Z2753⟩,⟨⟨(R u65 Z447 65),(R Z3962 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1247,Z2053,(R u126 Z2998 126)⟩,⟨⟨Z631,Z4058,Z631,Z631⟩,Z1420,Z2223,Z3489⟩,⟨⟨(R u82 Z901 82),Z4154,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u16 Z1618 16),Z2488,Z3722⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3909 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1120 82),(R Z1903 u97 97),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z519,(R Z3979 u79 79),Z519,Z519⟩,Z1282,Z2091,(R Z3121 u123 123)⟩,⟨⟨(R Z670 u79 79),Z4077,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1440,Z2259,Z3553⟩,⟨Z936,(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3786,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z949,(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z315,Z3914,Z315,Z315⟩,Z1141,(R u34 Z1911 34),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z528,Z3987,Z528,Z528⟩,(R u18 Z1290 18),Z2103,(R u126 Z3222 126)⟩,⟨⟨Z702,Z4091,Z702,Z702⟩,Z1447,(R Z2275 u112 112),Z3577⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),Z1789,Z2665⟩,⟨⟨(R Z351 u79 79),Z3932,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1192,Z1971,(R Z2911 u128 128)⟩,⟨⟨(R Z561 u79 79),Z4009,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1341,(R u98 Z2151 98),Z3317⟩,⟨⟨(R u16 Z779 16),Z4120,(R u16 Z779 16),(R u16 Z779 16)⟩,(R Z1498 u125 125),Z2330,Z3614⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3854,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1038,(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u1 Z420 1),Z3950,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1227,Z2017,(R Z2963 u125 125)⟩,⟨⟨(R Z614 u80 80),(R Z4041 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1394,(R Z2196 u59 59),Z3385⟩,⟨⟨(R u16 Z797 16),(R Z4139 u112 112),(R u16 Z797 16),(R u16 Z797 16)⟩,Z1534,(R u63 Z2392 63),Z3683⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3896,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),Z1880,(R u126 Z2781 126)⟩,⟨⟨Z472,(R Z3967 u79 79),Z472,Z472⟩,Z1260,Z2064,Z3086⟩,⟨⟨Z638,Z4065,Z638,Z638⟩,Z1426,Z2230,Z3498⟩,⟨⟨(R u82 Z909 82),Z4163,(R u82 Z909 82),(R u82 Z909 82)⟩,(R (R Z1654 u95 95) u128 128),Z2525,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,Z960,Z1752,(R u119 Z2621 119)⟩,⟨⟨Z319,(R Z3919 u79 79),Z319,Z319⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z1932 98),Z2872⟩,⟨⟨Z532,Z3994,Z532,Z532⟩,(R u18 Z1303 18),(R Z2112 u97 97),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z717,(R Z4105 u112 112),Z717,Z717⟩,Z1464,(R Z2299 u61 61),Z3585⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R Z1795 u97 97),Z2681⟩,⟨⟨Z385,Z3936,Z385,Z385⟩,Z1210,(R Z1984 u55 55),Z2922⟩,⟨⟨Z593,Z4019,Z593,Z593⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2158 98),Z3323⟩,⟨⟨(R u16 Z783 16),Z4125,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1502,(R Z2355 u62 62),Z3633⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3864,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,(R u98 Z1841 98),(R u119 Z2727 119)⟩,⟨⟨(R u1 Z426 1),Z3954,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1232,Z2025,Z2969⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,Z1399,Z2211,Z3428⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4144,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u126 Z1539 126),(R u63 Z2399 63),Z3697⟩⟩,⟨⟨⟨Z277,Z3900,Z277,Z277⟩,(R u82 Z1107 82),Z1888,(R u126 Z2794 126)⟩,⟨⟨Z498,(R (R Z3972 u79 79) u112 112),Z498,Z498⟩,Z1267,Z2074,(R Z3094 u59 59)⟩,⟨⟨Z652,(R Z4070 u112 112),Z652,Z652⟩,Z1430,Z2240,Z3536⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1658 u80 80) u128 128),Z2541,Z3745⟩⟩⟩,⟨⟨⟨⟨Z88,Z3803,Z88,Z88⟩,Z967,Z1765,(R Z2644 u123 123)⟩,⟨⟨Z329,Z3923,Z329,Z329⟩,(R Z1176 u95 95),(R u98 Z1942 98),(R Z2884 u55 55)⟩,⟨⟨Z542,(R Z3999 u112 112),Z542,Z542⟩,(R u82 Z1322 82),(R u34 Z2119 34),(R u63 Z3235 63)⟩,⟨⟨(R Z721 u80 80),Z4110,(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z1473 u31 31) u61 61),Z2309,Z3594⟩⟩,⟨⟨⟨Z172,Z3837,Z172,Z172⟩,(R u82 Z1011 82),(R u34 Z1801 34),Z2692⟩,⟨⟨(R Z400 u80 80),Z3941,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1216,(R u119 Z1996 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z600,Z4027,Z600,Z600⟩,Z1370,Z2166,Z3328⟩,⟨⟨(R u16 Z787 16),Z4129,(R u16 Z787 16),(R u16 Z787 16)⟩,(R Z1525 u62 62),Z2364,Z3641⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,Z1855,Z2736⟩,⟨⟨(R u65 Z440 65),Z3958,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1239,Z2041,Z2994⟩,⟨⟨Z626,Z4055,Z626,Z626⟩,Z1407,(R Z2220 u123 123),Z3465⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4148,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u126 Z1545 126),(R u16 Z2450 16),Z3718⟩⟩,⟨⟨⟨Z288,Z3906,Z288,Z288⟩,(R u82 Z1114 82),(R Z1899 u97 97),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z513,(R Z3976 u79 79),Z513,Z513⟩,Z1274,Z2086,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z666 u79 79),Z4074,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1437,Z2253,Z3542⟩,⟨Z926,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3809,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z974 18),Z1777,Z2654⟩,⟨⟨Z336,Z3928,Z336,Z336⟩,Z1187,(R u98 Z1950 98),(R u119 Z2892 119)⟩,⟨⟨Z554,Z4005,Z554,Z554⟩,(R u82 Z1329 82),(R u34 Z2131 34),(R u63 Z3271 63)⟩,⟨⟨(R u16 Z729 16),Z4116,(R u16 Z729 16),(R u16 Z729 16)⟩,(R Z1494 u95 95),(R (R Z2325 u111 111) u125 125),Z3601⟩⟩,⟨⟨⟨Z184,Z3845,Z184,Z184⟩,Z1025,(R u98 Z1826 98),Z2699⟩,⟨⟨(R Z404 u80 80),Z3945,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1223,Z2011,Z2948⟩,⟨⟨Z607,Z4036,Z607,Z607⟩,(R (R Z1390 u95 95) u123 123),Z2185,Z3337⟩,⟨⟨(R u16 Z792 16),(R Z4135 u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,Z1529,(R Z2377 u112 112),Z3661⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3884,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,Z1868,Z2756⟩,⟨⟨(R u65 Z449 65),(R Z3963 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1248,Z2056,(R u126 Z3003 126)⟩,⟨⟨Z632,Z4059,Z632,Z632⟩,Z1421,Z2224,Z3491⟩,⟨⟨(R u82 Z902 82),Z4156,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u16 Z1620 16),Z2499,Z3724⟩⟩,⟨⟨⟨Z300,Z3910,Z300,Z300⟩,(R u82 Z1121 82),(R Z1904 u97 97),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z520,Z3982,Z520,Z520⟩,Z1283,Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z671,Z4079,Z671,Z671⟩,Z1441,Z2265,Z3559⟩,⟨Z937,(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3787,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z316,Z3915,Z316,Z316⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z1916 34),(R u119 Z2855 119)⟩,⟨⟨Z529,Z3988,Z529,Z529⟩,(R u18 Z1293 18),Z2106,(R u126 Z3223 126)⟩,⟨⟨Z704,Z4095,Z704,Z704⟩,Z1452,Z2276,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),Z1790,Z2670⟩,⟨⟨(R Z352 u79 79),Z3933,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1197,(R Z1979 u55 55),Z2912⟩,⟨⟨(R Z563 u79 79),Z4010,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1343,(R u98 Z2152 98),Z3318⟩,⟨⟨(R u16 Z780 16),Z4121,(R u16 Z780 16),(R u16 Z780 16)⟩,(R (R Z1499 u95 95) u125 125),Z2331,Z3619⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3858,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1039,(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u1 Z421 1),Z3951,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1228,Z2019,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z615,Z4043,Z615,Z615⟩,Z1395,Z2198,Z3390⟩,⟨⟨Z830,Z4141,Z830,Z830⟩,(R u126 Z1535 126),(R u63 Z2394 63),Z3684⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3897 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),Z1882,(R u126 Z2787 126)⟩,⟨⟨Z486,(R Z3969 u79 79),Z486,Z486⟩,Z1262,Z2065,Z3087⟩,⟨⟨Z643,Z4067,Z643,Z643⟩,Z1427,Z2231,Z3500⟩,⟨(R u82 Z910 82),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2537 u97 97),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,Z961,Z1754,Z2623⟩,⟨⟨Z320,Z3920,Z320,Z320⟩,Z1156,(R u98 Z1936 98),(R Z2880 u55 55)⟩,⟨⟨Z533,Z3995,Z533,Z533⟩,(R u18 Z1306 18),(R Z2114 u97 97),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨(R Z718 u80 80),Z4107,(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R Z1469 u31 31) u61 61),(R Z2300 u61 61),Z3586⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R Z1796 u97 97),Z2682⟩,⟨⟨Z391,Z3937,Z391,Z391⟩,Z1211,Z1985,Z2932⟩,⟨⟨Z594,Z4020,Z594,Z594⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2160 98),Z3324⟩,⟨⟨(R u16 Z784 16),Z4126,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1503,(R u126 Z2361 126),Z3635⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3866,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,Z1850,(R u119 Z2729 119)⟩,⟨⟨Z429,Z3955,Z429,Z429⟩,Z1233,Z2028,(R Z2990 u62 62)⟩,⟨⟨Z621,Z4050,Z621,Z621⟩,Z1401,(R (R Z2217 u111 111) u123 123),Z3445⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4145,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1540,(R u63 Z2401 63),Z3703⟩⟩,⟨⟨⟨Z281,Z3901,Z281,Z281⟩,(R u82 Z1108 82),Z1892,(R u126 Z2799 126)⟩,⟨⟨(R Z509 u66 66),(R Z3973 u79 79),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1268,Z2076,(R Z3096 u59 59)⟩,⟨⟨Z653,Z4071,Z653,Z653⟩,Z1432,Z2242,Z3538⟩,⟨Z917,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3805,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,Z1766,Z2647⟩,⟨⟨Z330,Z3924,Z330,Z330⟩,Z1182,(R u98 Z1943 98),(R u119 Z2886 119)⟩,⟨⟨Z546,(R Z4000 u112 112),Z546,Z546⟩,(R u82 Z1323 82),(R u34 Z2122 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z723 u80 80),Z4112,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1478,Z2311,Z3595⟩⟩,⟨⟨⟨Z174,Z3839,Z174,Z174⟩,(R u82 Z1012 82),(R u34 Z1802 34),Z2693⟩,⟨⟨(R Z401 u80 80),Z3942,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1217,(R u119 Z2000 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z601,Z4032,Z601,Z601⟩,Z1381,Z2170,Z3331⟩,⟨⟨(R u16 Z789 16),Z4131,(R u16 Z789 16),(R u16 Z789 16)⟩,(R Z1526 u62 62),(R u126 Z2365 126),Z3642⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,Z1860,(R u119 Z2739 119)⟩,⟨⟨(R u65 Z443 65),Z3959,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1242,Z2044,Z2995⟩,⟨⟨Z628,(R Z4056 u112 112),Z628,Z628⟩,Z1413,(R (R Z2221 u111 111) u123 123),Z3467⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4150,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u126 Z1546 126),(R u16 Z2453 16),Z3719⟩⟩,⟨⟨⟨Z293,Z3907,Z293,Z293⟩,(R u82 Z1115 82),(R Z1900 u97 97),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z515,(R Z3977 u79 79),Z515,Z515⟩,Z1277,Z2088,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z667 u79 79),Z4075,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1438,Z2257,Z3543⟩,⟨Z934,(R u34 Z1719 34),(R u98 (R u82 Z2577 82) 98),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),Z1779,Z2655⟩,⟨⟨Z342,Z3929,Z342,Z342⟩,Z1189,Z1955,(R u119 Z2895 119)⟩,⟨⟨Z558,Z4006,Z558,Z558⟩,(R u82 Z1332 82),(R u34 Z2134 34),(R u63 Z3272 63)⟩,⟨⟨Z735,Z4117,Z735,Z735⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3602⟩⟩,⟨⟨⟨Z185,Z3847,Z185,Z185⟩,Z1027,(R u98 Z1827 98),Z2700⟩,⟨⟨(R Z405 u80 80),Z3946,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1224,Z2013,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z611,Z4038,Z611,Z611⟩,(R Z1391 u123 123),(R Z2191 u59 59),Z3339⟩,⟨⟨(R u16 Z793 16),(R Z4136 u112 112),(R u16 Z793 16),(R u16 Z793 16)⟩,(R u126 Z1530 126),(R u63 Z2385 63),Z3665⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),Z1872,Z2757⟩,⟨⟨(R u65 Z450 65),(R Z3964 u79 79),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1251,(R Z2058 u112 112),(R u126 Z3004 126)⟩,⟨⟨Z633,Z4060,Z633,Z633⟩,Z1423,Z2226,Z3493⟩,⟨⟨(R u82 Z903 82),Z4158,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u16 Z1623 16),Z2511,Z3732⟩⟩,⟨⟨⟨Z308,Z3911,Z308,Z308⟩,Z1126,Z1905,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z522,Z3984,Z522,Z522⟩,Z1285,Z2094,(R Z3123 u128 128)⟩,⟨⟨(R u16 Z674 16),Z4081,(R u16 Z674 16),(R u16 Z674 16)⟩,Z1442,Z2269,Z3572⟩,⟨Z940,(R u98 Z1737 98),Z2594,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z1746,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z317,Z3916,Z317,Z317⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z1917 34),Z2859⟩,⟨⟨Z530,Z3991,Z530,Z530⟩,(R u18 Z1297 18),Z2109,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z706,Z4103,Z706,Z706⟩,Z1453,Z2281,Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),Z1791,Z2671⟩,⟨⟨Z353,Z3934,Z353,Z353⟩,Z1200,(R Z1982 u55 55),Z2920⟩,⟨⟨(R Z564 u79 79),Z4012,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1344,(R u98 Z2154 98),Z3319⟩,⟨⟨(R u16 Z781 16),Z4122,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1500,Z2333,Z3620⟩⟩,⟨⟨⟨Z194,Z3860,Z194,Z194⟩,Z1048,(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u1 Z423 1),(R Z3952 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1230,Z2020,Z2965⟩,⟨⟨(R Z616 u80 80),Z4045,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1397,Z2200,Z3408⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4142,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u126 Z1536 126),(R u63 Z2396 63),Z3686⟩⟩,⟨⟨⟨Z244,Z3898,Z244,Z244⟩,(R u18 Z1094 18),Z1886,(R u126 Z2788 126)⟩,⟨⟨Z489,(R Z3970 u79 79),Z489,Z489⟩,Z1264,Z2067,(R Z3092 u59 59)⟩,⟨⟨Z650,Z4068,Z650,Z650⟩,Z1428,Z2233,Z3505⟩,⟨(R u82 Z912 82),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2538 u97 97),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,Z963,Z1763,(R u119 Z2633 119)⟩,⟨⟨Z322,Z3921,Z322,Z322⟩,(R u119 Z1162 119),(R u98 Z1937 98),(R Z2881 u55 55)⟩,⟨⟨Z534,Z3996,Z534,Z534⟩,(R u82 Z1316 82),(R Z2115 u97 97),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R Z719 u80 80),Z4108,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R Z1470 u31 31) u61 61),(R Z2302 u61 61),Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3833,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),Z1799,Z2690⟩,⟨⟨Z392,Z3938,Z392,Z392⟩,Z1213,(R u119 Z1987 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z595,Z4023,Z595,Z595⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2161 98),Z3325⟩,⟨⟨(R u16 Z785 16),Z4127,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1506,Z2362,Z3637⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3868,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,Z1852,(R u119 Z2730 119)⟩,⟨⟨(R u65 Z434 65),Z3956,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2031,(R Z2991 u62 62)⟩,⟨⟨Z622,Z4053,Z622,Z622⟩,Z1403,(R Z2218 u111 111),Z3462⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4146,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u126 Z1541 126),(R u63 Z2402 63),Z3704⟩⟩,⟨⟨⟨Z282,Z3902,Z282,Z282⟩,(R u82 Z1109 82),Z1893,Z2802⟩,⟨⟨(R Z510 u66 66),(R Z3974 u79 79),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1271,Z2077,Z3111⟩,⟨⟨Z654,Z4072,Z654,Z654⟩,Z1433,Z2245,Z3539⟩,⟨Z922,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3806,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),Z1768,Z2652⟩,⟨⟨Z332,Z3925,Z332,Z332⟩,Z1184,(R u98 Z1944 98),(R u119 Z2888 119)⟩,⟨⟨Z547,Z4003,Z547,Z547⟩,(R u82 Z1325 82),(R u34 Z2125 34),(R u63 Z3269 63)⟩,⟨⟨(R u16 Z725 16),Z4114,(R u16 Z725 16),(R u16 Z725 16)⟩,Z1479,Z2320,Z3596⟩⟩,⟨⟨⟨Z175,Z3840,Z175,Z175⟩,Z1021,(R u34 Z1810 34),Z2696⟩,⟨⟨Z402,Z3943,Z402,Z402⟩,Z1218,(R u119 Z2003 119),Z2946⟩,⟨⟨Z605,Z4034,Z605,Z605⟩,(R Z1388 u95 95),Z2172,Z3333⟩,⟨⟨(R u16 Z790 16),(R Z4133 u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,Z1527,(R u126 Z2374 126),Z3644⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1072,Z1866,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z446 65),(R Z3961 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1245,Z2047,(R u126 Z2997 126)⟩,⟨⟨Z630,Z4057,Z630,Z630⟩,Z1415,(R (R Z2222 u111 111) u123 123),Z3488⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4153,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1606,Z2456,Z3721⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3908,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1119 82),(R Z1901 u97 97),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z518,(R Z3978 u79 79),Z518,Z518⟩,Z1280,Z2089,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z668 u79 79),Z4076,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1439,Z2258,Z3547⟩,⟨Z935,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),Z1780,Z2656⟩,⟨⟨(R Z347 u79 79),Z3930,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1190,Z1958,Z2898⟩,⟨⟨(R Z559 u79 79),Z4007,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1334 82),(R u98 Z2145 98),(R u63 Z3273 63)⟩,⟨⟨(R Z750 u31 31),Z4118,(R Z750 u31 31),(R Z750 u31 31)⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3603⟩⟩,⟨⟨⟨Z186,Z3848,Z186,Z186⟩,Z1032,(R u98 Z1828 98),Z2707⟩,⟨⟨Z406,Z3947,Z406,Z406⟩,Z1225,Z2014,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z612 u80 80),Z4039,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1392 u95 95) u123 123),(R Z2193 u59 59),Z3341⟩,⟨⟨(R u16 Z795 16),(R Z4137 u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,Z1532,(R u63 Z2388 63),Z3670⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),Z1874,(R Z2778 u62 62)⟩,⟨⟨(R u65 Z452 65),(R Z3965 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1254,(R Z2061 u112 112),Z3015⟩,⟨⟨Z634,Z4061,Z634,Z634⟩,Z1424,Z2228,Z3495⟩,⟨⟨(R u82 Z906 82),Z4160,(R u82 Z906 82),(R u82 Z906 82)⟩,(R Z1628 u31 31),Z2512,Z3735⟩⟩,⟨⟨⟨Z310,Z3912,Z310,Z310⟩,Z1129,(R u34 Z1906 34),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z524,Z3985,Z524,Z524⟩,Z1286,Z2096,(R u126 Z3220 126)⟩,⟨⟨(R u16 Z675 16),(R Z4085 u112 112),(R u16 Z675 16),(R u16 Z675 16)⟩,Z1444,(R Z2270 u112 112),Z3574⟩,⟨Z941,(R u98 Z1739 98),Z2597,Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
