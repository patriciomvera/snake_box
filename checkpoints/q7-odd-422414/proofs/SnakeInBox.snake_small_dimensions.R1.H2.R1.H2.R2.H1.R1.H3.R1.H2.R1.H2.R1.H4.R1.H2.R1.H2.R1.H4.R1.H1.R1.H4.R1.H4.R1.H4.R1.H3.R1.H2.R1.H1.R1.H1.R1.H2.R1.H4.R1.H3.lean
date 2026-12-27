import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 128656685744206) (lf 286727) (lf 286727)) (lf 8633913991695749628042) (lf 1504245711217672206) (lf 3490079)) (node (lf 113809185431691) (lf 102816485367955) (lf 51133398212635) (lf 3514795)) (node (lf 50031738724379) (lf 102816283967642) (lf 13282128667113555558440) (lf 131951596797976)) (node (lf 1400995) (lf 56630151028807) (lf 134156727763122) (lf 119858445107246))) (node (node (node (lf 1122439) (lf 16241279077) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 114912858284177) (lf 3522863)) (node (lf 1812111379) (lf 7852236853) (lf 8389369947) (lf 3285391)) (node (lf 102815008776339) (lf 106115557187757) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 1876149) (lf 14564335817) (lf 843831) (lf 12214648886))) (node (node (lf 5033287691) (lf 35737416622097) (lf 16309248211) (lf 3506497)) (node (lf 46731190542357) (lf 101167352135846) (lf 995415378645057692) (lf 3416479)) (node (lf 12684861595) (lf 9298023808194401697964) (lf 130307900154029) (lf 131951999451166)) (node (lf 3825606697) (lf 113813212455051) (lf 139104664527037) (lf 138550948364346))) (node (node (lf 112709673787531) (lf 106114751766673) (lf 16443449557) (lf 3539279)) (node (lf 1253401) (lf 12953526425) (lf 893029) (lf 128652524994576)) (node (lf 12953313437) (lf 1630403) (lf 1657386792527921232) (lf 835619)) (node (lf 58827831894059) (lf 5436448781) (lf 3383707) (lf 1597541)))) (node (node (node (node (lf 1204359) (lf 14630559834) (lf 1204359) (lf 1204359)) (lf 3020251149) (lf 936862535504150670) (lf 3260709)) (node (lf 113811198713999) (lf 133602945163411) (lf 1558295504352788506) (lf 3211625)) (node (lf 50029859659787) (lf 35738222026781) (lf 1080992018976014504) (lf 10940022812)) (node (lf 368681) (lf 13490512007) (lf 13724904574675183108148) (lf 128654538260526))) (node (node (node (lf 1368199) (lf 15704342630) (lf 1368199) (lf 1368199)) (lf 1360113478899417126) (lf 1080978823360118984) (lf 3359031)) (node (lf 10109185075051814354963) (lf 12685090997) (lf 6241820701) (lf 3482023)) (node (lf 120409073901723) (lf 139100906021045) (lf 62129722712109) (lf 95668115193886)) (node (lf 56628540203047) (lf 15638012041) (lf 16443449529) (lf 138550679928886))) (node (node (lf 11476770955) (lf 62126769446957) (lf 8929206032956583854226) (lf 3195205)) (node (lf 1302681) (lf 35737953443865) (lf 193520221225040) (lf 3383707)) (node (lf 14832607389) (lf 35738222010417) (lf 9298240007368016167116) (lf 12214255651)) (node (lf 11342766217) (lf 120410416439435) (lf 139104597278908) (lf 119859653066816))) (node (node (lf 1171471) (lf 132504104607913) (lf 1728711) (lf 3211609)) (node (lf 1261056277933662216) (lf 33539064422427) (lf 1941733) (lf 85772107743256)) (node (lf 12953297049) (lf 11953940565911115726914) (lf 16175145137) (lf 16107044899)) (node (lf 90068884532266470469812234) (lf 15906480331) (lf 3490065) (lf 15704342595)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 7315267629) (lf 7583965263) (lf 3309863)) (node (lf 6420178585566483398790) (lf 8929061900174174208146) (lf 120960977617098) (lf 3391851)) (node (lf 85231410240267290920763402) (lf 68723570860077) (lf 1630362445917470762) (lf 105563585773596)) (node (lf 1384611) (lf 7047028807) (lf 139104664576213) (lf 102266795671606))) (node (node (node (lf 9740205152083120300038) (lf 131957099724906) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 97318524510375) (lf 1728595) (lf 3522875)) (node (lf 1728659) (lf 1499191) (lf 139103053766869) (lf 3342709)) (node (lf 8043492070650799079562) (lf 106115557138589) (lf 68726792233005) (lf 10603749406)) (node (lf 100617059377319) (lf 58829979623499) (lf 134155989614776) (lf 113262180548666))) (node (node (lf 13624270987) (lf 106114751783085) (lf 6241853525) (lf 3162439)) (node (lf 12282224787) (lf 12953526455) (lf 23623041104) (lf 95667175669776)) (node (lf 19193389082) (lf 12953559225) (lf 1974507) (lf 12885426211)) (node (lf 15637815465) (lf 8043708269824413548682) (lf 3227907) (lf 128655746220096))) (node (node (lf 43433863553039) (lf 8855301943827497287824) (lf 5973286937) (lf 3490139)) (node (lf 1269787) (lf 1414162721943142426) (lf 7047274535) (lf 102264782405656)) (node (lf 105563720745112) (lf 1679561) (lf 1990771) (lf 16912449571)) (node (lf 129205167038635) (lf 14027432077) (lf 3244315) (lf 16241279043)))) (node (node (node (node (lf 873787397950750854) (lf 1876070) (lf 873787397950750854) (lf 873787397950750854)) (lf 11611234445) (lf 5436448785) (lf 3359023)) (node (lf 44533509398541) (lf 4094107701) (lf 120410617757850) (lf 3178861)) (node (lf 120407060603027) (lf 68723839311901) (lf 15906726059) (lf 119857237147676)) (node (lf 1482921) (lf 5973286921) (lf 16443416757) (lf 113261912113206))) (node (node (node (lf 900812294652502150) (lf 138554572243056) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 12470512450370236071954) (lf 3375425)) (node (lf 15944596496403) (lf 101717107957927) (lf 139103053766813) (lf 3187075)) (node (lf 51131384569883) (lf 139101174472861) (lf 132507057873101) (lf 10604027934)) (node (lf 819747502366670982) (lf 99739700883462732043010058) (lf 1711436585663037500) (lf 12483084346))) (node (node (lf 7453250302387237781643) (lf 97318524493969) (lf 14564368595) (lf 3359055)) (node (lf 1302663) (lf 12953526453) (lf 1053967672365564066) (lf 13087408144)) (node (lf 10671579279) (lf 581699) (lf 1925295) (lf 13825761358)) (node (lf 8560118009301034123400) (lf 1679437) (lf 3416479) (lf 13825065027))) (node (node (lf 43432789794823) (lf 92487031301390908245950482) (lf 1777865) (lf 3375457)) (node (lf 50029859676187) (lf 103366643826858) (lf 13208337187768711561254) (lf 119856968712216)) (node (lf 352291) (lf 1876173) (lf 134706483716275) (lf 105564793733166)) (node (lf 129205167022219) (lf 1695823) (lf 3359007) (lf 119860592590926))))) (node (node (node (node (node (lf 548871) (lf 131955220676686) (lf 548871) (lf 548871)) (lf 1417261) (lf 14027448519) (lf 3522847)) (node (lf 87420906365063) (lf 133603213615283) (lf 1558296054712647754) (lf 3539297)) (node (lf 32437673615379) (lf 1548349) (lf 16175145161) (lf 133051108442136)) (node (lf 1466531) (lf 56630151012359) (lf 133605831098546) (lf 11677769774))) (node (node (node (lf 11208302727) (lf 16242221170) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488486540) (lf 132505178595473) (lf 3162419)) (node (lf 3422773267) (lf 12416622771) (lf 6241869853) (lf 3375473)) (node (lf 120407194820755) (lf 106115557187741) (lf 1941613) (lf 138548935098396)) (node (lf 1026919682631073954) (lf 15638077641) (lf 205616325640246) (lf 128655075131446))) (node (node (lf 2885902347) (lf 62126769446959) (lf 14698569875) (lf 3522881)) (node (lf 954862087250813074) (lf 1515577) (lf 1135028616763703452) (lf 3473789)) (node (lf 14832345243) (lf 9298010295745849426076) (lf 139104396091597) (lf 133051511095326)) (node (lf 7046897705) (lf 129207314784459) (lf 139104664395965) (lf 12885450816))) (node (node (lf 95118293049483) (lf 132504104607917) (lf 16443482325) (lf 3162451)) (node (lf 48932092846089) (lf 12416524441) (lf 958565) (lf 131951059927056)) (node (lf 12953313433) (lf 1663171) (lf 1657386792527921200) (lf 1335398)) (node (lf 58827831861259) (lf 7315628109) (lf 3293449) (lf 1876163)))) (node (node (node (node (lf 1335431) (lf 15369715802) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 1712209) (lf 3309861)) (node (lf 96217938911371) (lf 133603213598867) (lf 121510733439179) (lf 3309929)) (node (lf 50031738740763) (lf 68723839311931) (lf 1925227) (lf 95667980976156)) (node (lf 434217) (lf 13893165191) (lf 16980549875) (lf 131953073193006))) (node (node (node (lf 1630343) (lf 16107044966) (lf 1630343) (lf 1630343)) (lf 1360113478899417102) (lf 941365585509941392) (lf 3359035)) (node (lf 14161191059) (lf 16443187381) (lf 8389369933) (lf 3506545)) (node (lf 120409073868947) (lf 103916399599773) (lf 68726792478765) (lf 100066161770526)) (node (lf 56628003266567) (lf 8560262142083443769480) (lf 16376463576) (lf 105565599039546))) (node (node (lf 13624254603) (lf 35737416572945) (lf 5973385299) (lf 3227973)) (node (lf 12282175623) (lf 106115288719541) (lf 193520221225040) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 175926223011896) (lf 9298240007368016167084) (lf 12215148598)) (node (lf 15637749927) (lf 129206509461643) (lf 139104060407996) (lf 12885729344))) (node (node (lf 43431850270727) (lf 132503030800529) (lf 14497235142) (lf 3359067)) (node (lf 1515673) (lf 1414163272303001642) (lf 2007269) (lf 86871619387416)) (node (lf 12953297041) (lf 1646787) (lf 132507057856721) (lf 16107462768)) (node (lf 102816082665643) (lf 13758980237) (lf 3424531) (lf 15705071722)))) (node (node (node (node (lf 1597579) (lf 133055537627226) (lf 1597579) (lf 1597579)) (lf 7315365933) (lf 5436465169) (lf 3162411)) (node (lf 7600770206283894702214) (lf 1482805) (lf 120960977617050) (lf 3457387)) (node (lf 102815008792731) (lf 68723570860061) (lf 1630362445917274154) (lf 10469531676)) (node (lf 1417379) (lf 5973352521) (lf 139104664576181) (lf 105565330604086))) (node (node (node (lf 9740205152083657170950) (lf 133056611369066) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879702695) (lf 63228026200147) (lf 3277117)) (node (lf 12013756563) (lf 3825655859) (lf 121510733455517) (lf 3252619)) (node (lf 8043618172539944263826) (lf 139101174472885) (lf 110016382146554406048989228) (lf 13087522846)) (node (lf 100616656707719) (lf 58829979639883) (lf 15571026104) (lf 119859250413626))) (node (node (lf 11476885643) (lf 97318524526737) (lf 7852466261) (lf 3342663)) (node (lf 1302675) (lf 12416639145) (lf 193520221225040) (lf 100065222246416)) (node (lf 157232243359758) (lf 12953559217) (lf 1974479) (lf 12886237248)) (node (lf 12416524425) (lf 8634004080183119200394) (lf 3293443) (lf 131954281152576))) (node (node (lf 25840603750411) (lf 1466419) (lf 1549287205720621080) (lf 3539291)) (node (lf 17044376608787) (lf 103916399648939) (lf 6913024071) (lf 105563317338136)) (node (lf 105563720712336) (lf 1745097) (lf 64329148424243) (lf 16912769148)) (node (lf 129204227498123) (lf 15906611405) (lf 3391773) (lf 16241942642)))) (node (node (node (node (lf 2617319431) (lf 15705350250) (lf 2617319431) (lf 2617319431)) (lf 15906218155) (lf 7583965257) (lf 3408175)) (node (lf 10035389090457605750796) (lf 3825639445) (lf 1810525) (lf 3244397)) (node (lf 102814874558603) (lf 68723570810909) (lf 130307900334251) (lf 10469818396)) (node (lf 1876137) (lf 14027399367) (lf 9298262528114529304756) (lf 119858981978166))) (node (node (node (lf 1138699) (lf 138554706460786) (lf 1138699) (lf 1138699)) (lf 35737416622125) (lf 14698586323) (lf 3408193)) (node (lf 29138736029715) (lf 12416639155) (lf 139103053717661) (lf 3219847)) (node (lf 10478164998020038606868) (lf 139100905971869) (lf 132507057873069) (lf 15369224222)) (node (lf 1384489) (lf 99740291179273090748661770) (lf 1711436585662906428) (lf 128655343566906))) (node (node (lf 9887797121270329483274) (lf 132503030849705) (lf 14832804051) (lf 3408207)) (node (lf 1499295) (lf 12416622745) (lf 1089996469384528034) (lf 113259361976336)) (node (lf 1302671) (lf 614467) (lf 1695919) (lf 14630469667)) (node (lf 1400875) (lf 6241755211) (lf 3482023) (lf 13826023502))) (node (node (lf 43433863667727) (lf 92487031319405306755432466) (lf 14564270233) (lf 3408225)) (node (lf 32437539397651) (lf 103366643826842) (lf 1908841) (lf 15369175064)) (node (lf 417827) (lf 1876181) (lf 134706483585203) (lf 11677491246)) (node (lf 8633913991695816810658) (lf 1504246261309063238) (lf 3408159) (lf 13825253454))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133054732320846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 13893198023) (lf 3178789)) (node (lf 96216999387271) (lf 102816619585683) (lf 1558296054712647706) (lf 3359079)) (node (lf 50029859659795) (lf 35738222026805) (lf 16175145129) (lf 138548666662936)) (node (lf 1859747) (lf 12027736542807803314182) (lf 2007157) (lf 15369355310))) (node (node (node (lf 13355786375) (lf 16912449637) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 132505178579089) (lf 3309875)) (node (lf 5570256915) (lf 12685058227) (lf 68725718605853) (lf 3408241)) (node (lf 102815008776331) (lf 139101174472891) (lf 68727060930667) (lf 10603487262)) (node (lf 1368103) (lf 15638143177) (lf 16443580633) (lf 131953610063926))) (node (node (lf 9597722763) (lf 62125695688721) (lf 16309182611) (lf 3547567)) (node (lf 12282175635) (lf 35737953558553) (lf 1135028616763637916) (lf 3506557)) (node (lf 121508719730843) (lf 9298023808193998979228) (lf 139104396091565) (lf 138549069316126)) (node (lf 11879653543) (lf 120410282221707) (lf 139104597410012) (lf 13087801408))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 1777875) (lf 3277139)) (node (lf 1261056275853246472) (lf 7084382990303170461848) (lf 1876195) (lf 133050571571216)) (node (lf 12953313425) (lf 1728707) (lf 1657386792527724592) (lf 15704342563)) (node (lf 90067113590792198824411146) (lf 14027432139) (lf 3326221) (lf 835651)))) (node (node (node (node (lf 1597575) (lf 14630568026) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 5436465229) (lf 3326245)) (node (lf 113810124955787) (lf 6863008549520194945170) (lf 121510733439131) (lf 3342697)) (node (lf 50031738707987) (lf 33539064504349) (lf 58830516477995) (lf 100066027552796)) (node (lf 434221) (lf 927851487757353094) (lf 16443662549) (lf 133052584837166))) (node (node (node (lf 13745036271623) (lf 16241279078) (lf 13745036271623) (lf 13745036271623)) (lf 1360113478899384334) (lf 1080978823360118928) (lf 3391803)) (node (lf 1269907) (lf 16443220149) (lf 8389369885) (lf 3539313)) (node (lf 120409073868939) (lf 139100906021037) (lf 68727060930637) (lf 102265185058846)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 16376463544) (lf 12482797626))) (node (node (lf 10403045515) (lf 62126769446953) (lf 7852433491) (lf 3293509)) (node (lf 1253511) (lf 12416639157) (lf 23623073880) (lf 86871082516496)) (node (lf 1302559) (lf 175926223011888) (lf 8855504637150434525356) (lf 12482723875)) (node (lf 12416589993) (lf 129207314768011) (lf 3162371) (lf 15369502784))) (node (node (lf 25840603766799) (lf 8855234388183685070992) (lf 1777753) (lf 3391835)) (node (lf 1777817) (lf 1414163272303001626) (lf 7047274595) (lf 10939990040)) (node (lf 12953264273) (lf 1679555) (lf 132507057856689) (lf 16241279011)) (node (lf 96218878664843) (lf 14832771277) (lf 3424537) (lf 16107044931)))) (node (node (node (node (lf 1335443) (lf 138553095848026) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 62127843434513) (lf 3244331)) (node (lf 1187857) (lf 3825639475) (lf 120960977551514) (lf 3506539)) (node (lf 120407194837147) (lf 68723839311925) (lf 1630361895557480490) (lf 13087506460)) (node (lf 1482915) (lf 7047094345) (lf 16980549845) (lf 12214362166))) (node (node (node (lf 110511187435657) (lf 138554169589866) (lf 110511187435657) (lf 110511187435657)) (lf 11745452199) (lf 50033483997203) (lf 3326269)) (node (lf 14161240211) (lf 3825655847) (lf 139103053766861) (lf 3342711)) (node (lf 8043618172539944263818) (lf 106115557073053) (lf 110016824868412175078228012) (lf 113260301500446)) (node (lf 100617059360903) (lf 50033081278475) (lf 2072701) (lf 12483076154))) (node (node (lf 13624369291) (lf 132503030849709) (lf 5973385237) (lf 3162443)) (node (lf 1499283) (lf 12416639129) (lf 1859683) (lf 102264245534736)) (node (lf 19193389070) (lf 106115490054320) (lf 1974447) (lf 1335363)) (node (lf 15637881001) (lf 8634058123378647646346) (lf 3326211) (lf 133053792796736))) (node (node (lf 43432789794827) (lf 63225878454323) (lf 1777877) (lf 3244381)) (node (lf 17044376608779) (lf 103916399648923) (lf 6913024039) (lf 13087473688)) (node (lf 105563586494608) (lf 1876169) (lf 7718330451) (lf 100067235512366)) (node (lf 102816082649227) (lf 14832738445) (lf 3490077) (lf 16912449603)))) (node (node (node (node (lf 2617368583) (lf 16107044965) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 7583965201) (lf 3457327)) (node (lf 10035389090457605750792) (lf 7852204085) (lf 6241869909) (lf 3309933)) (node (lf 120407060603019) (lf 95509714816837451367415836) (lf 15772442827) (lf 128653330300956)) (node (lf 1482925) (lf 15638012103) (lf 942183) (lf 12214640694))) (node (node (lf 1812062219) (lf 35737416622121) (lf 16309199059) (lf 3440961)) (node (lf 46730922074131) (lf 12416639143) (lf 139103053652125) (lf 3375485)) (node (lf 10478164998020038606860) (lf 139100905906333) (lf 139104127639757) (lf 10604036126)) (node (lf 3825541159) (lf 99740291233316286277107722) (lf 1711436585126035516) (lf 131953878499386))) (node (node (lf 86321394720907) (lf 106114751783057) (lf 16443416787) (lf 3457359)) (node (lf 1499271) (lf 106115288604825) (lf 827491) (lf 119856431841296)) (node (lf 10671595673) (lf 680003) (lf 131957100495022) (lf 14631067738)) (node (lf 58827026571307) (lf 6241787981) (lf 3514795) (lf 14630469699))) (node (node (lf 87420906365067) (lf 102816619602099) (lf 1777817) (lf 3473761)) (node (lf 50029725442067) (lf 103366643761306) (lf 62129454243913) (lf 10201382936)) (node (lf 811043) (lf 1026937276964864194) (lf 134156727894226) (lf 13087653934)) (node (lf 8633859947400709554314) (lf 1504246261309063182) (lf 3440927) (lf 15369617486))))) (node (node (node (node (node (lf 1138823) (lf 138552290541646) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 13893165199) (lf 3227941)) (node (lf 113809185431687) (lf 133603213631667) (lf 1558296054712582170) (lf 3178857)) (node (lf 32437673615371) (lf 35738222026797) (lf 15638012073) (lf 86871887822876)) (node (lf 368675) (lf 13893181639) (lf 68727329415221) (lf 11677777966))) (node (node (node (lf 1171591) (lf 16913309820) (lf 1171591) (lf 1171591)) (lf 26941189349391) (lf 132505178546321) (lf 3326259)) (node (lf 5570453523) (lf 16443154611) (lf 8389369941) (lf 3457393)) (node (lf 120407194820747) (lf 103916399665309) (lf 62129722712141) (lf 10940039198)) (node (lf 56628003282983) (lf 14564270217) (lf 16443580601) (lf 133053121708086))) (node (node (lf 10403029131) (lf 35737416605713) (lf 133605361344659) (lf 3178821)) (node (lf 1253523) (lf 35737953542169) (lf 1135028616360984732) (lf 3539325)) (node (lf 12684861581) (lf 1581121) (lf 132507057627309) (lf 11678277678)) (node (lf 12416524455) (lf 129206375243915) (lf 139104597409980) (lf 113262583201856))) (node (node (lf 774704907479523466) (lf 106114751733905) (lf 1777863) (lf 3342675)) (node (lf 1261056277933662228) (lf 1531963) (lf 1908965) (lf 138548129792016)) (node (lf 10537345169) (lf 1859779) (lf 1657386792259289136) (lf 15704809578)) (node (lf 90068884478223274941366282) (lf 14832738507) (lf 3457297) (lf 1597542)))) (node (node (node (node (lf 1204363) (lf 128657491050586) (lf 1204363) (lf 1204363)) (lf 3288702989) (lf 5436465225) (lf 3162407)) (node (lf 113811198697611) (lf 8929043885775664726162) (lf 121510733373595) (lf 3359083)) (node (lf 50031738707979) (lf 68723570860085) (lf 1630362445917470794) (lf 102265050841116)) (node (lf 10773348927599370633250) (lf 1646665) (lf 16443662517) (lf 138550143057966))) (node (node (node (lf 40133852274697) (lf 16912449638) (lf 40133852274697) (lf 40133852274697)) (lf 1360112928808026126) (lf 1080978823360086160) (lf 3506491)) (node (lf 1466515) (lf 16443154581) (lf 105181121517887267174711324) (lf 3309941)) (node (lf 6862900449933387776138) (lf 139100906021021) (lf 68727060930605) (lf 105563719991326)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 16376332472) (lf 13087752250))) (node (node (lf 11476787339) (lf 62126769446929) (lf 5704933397) (lf 3342661)) (node (lf 1499289) (lf 106115288719529) (lf 23623073872) (lf 10939924496)) (node (lf 157232243359758) (lf 175926222979120) (lf 9298240007367613317292) (lf 12483584058)) (node (lf 11879653513) (lf 8634058124478226456770) (lf 3187075) (lf 12885737536))) (node (node (lf 43432789811215) (lf 8855301943827497320592) (lf 5973385241) (lf 3473755)) (node (lf 14563877001) (lf 1414163272302936090) (lf 7047274567) (lf 100065759117336)) (node (lf 86871888822416) (lf 1745091) (lf 1085497268139327664) (lf 16241680498)) (node (lf 102815948431499) (lf 15906513101) (lf 3522841) (lf 16107724912)))) (node (node (node (node (lf 1597587) (lf 835685) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 7583965261) (lf 3309867)) (node (lf 44531361898509) (lf 7852171315) (lf 990912328639266970) (lf 3539307)) (node (lf 102814874558611) (lf 68723839311917) (lf 15906726115) (lf 113260167282716)) (node (lf 1417385) (lf 7047159881) (lf 16980549813) (lf 13087719478))) (node (node (node (lf 900803498022609030) (lf 133057014022256) (lf 900803498022609030) (lf 900803498022609030)) (lf 792729753094504590) (lf 63228026183699) (lf 3350935)) (node (lf 14161436819) (lf 1396146674501828646) (lf 121510733389981) (lf 3449251)) (node (lf 1286173) (lf 139101174472877) (lf 110016824881924623227781164) (lf 119857371365406)) (node (lf 783718705347707014) (lf 58829979607051) (lf 1711436585663037532) (lf 15369453626))) (node (node (lf 13624500363) (lf 106114751783081) (lf 6241820693) (lf 3293515)) (node (lf 12282224775) (lf 106115288703129) (lf 63229100089443) (lf 105562780467216)) (node (lf 1302683) (lf 1597507) (lf 1925327) (lf 1597603)) (node (lf 15637749897) (lf 8634058124478159274122) (lf 3350935) (lf 138551351017536))) (node (node (lf 25840603750407) (lf 63225878437907) (lf 14564368537) (lf 3318163)) (node (lf 32437673631771) (lf 102816351084699) (lf 6912794663) (lf 113259898847256)) (node (lf 319523) (lf 1745101) (lf 134706483716307) (lf 102266258800686)) (node (lf 129205167055019) (lf 8707854109071898132620) (lf 3522845) (lf 16913031292)))) (node (node (node (node (lf 4764852231) (lf 16108003440) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 114912858316945) (lf 3506479)) (node (lf 7674638247921714299016) (lf 4094074901) (lf 6241869901) (lf 3342701)) (node (lf 120409073885339) (lf 106115557187765) (lf 15772442795) (lf 131951865233436)) (node (lf 1876141) (lf 13490512009) (lf 942135) (lf 15369420854))) (node (node (lf 2885804043) (lf 62125695688745) (lf 133605361361107) (lf 3473729)) (node (lf 29139004497941) (lf 12282388647) (lf 1135028616763703500) (lf 3391869)) (node (lf 10478164998020038557708) (lf 7084401006900703232156) (lf 139104127639725) (lf 128653464518686)) (node (lf 7046766631) (lf 120410416455883) (lf 139104664527069) (lf 133053390143546))) (node (node (lf 95117487743115) (lf 132503030849681) (lf 14832836821) (lf 3490127)) (node (lf 819742003801768070) (lf 12953526441) (lf 860261) (lf 9664512016)) (node (lf 10671595665) (lf 811075) (lf 1974385) (lf 1335397)) (node (lf 58827831877675) (lf 7315529805) (lf 3547567) (lf 14631329882))) (node (node (lf 96216999387275) (lf 133602945179827) (lf 1794139) (lf 3490145)) (node (lf 32437539397643) (lf 846779546229620890) (lf 62129454243881) (lf 128653061865496)) (node (lf 1368227) (lf 1630279) (lf 134156727894194) (lf 113261375242286)) (node (lf 8633913990596238000266) (lf 1504246261309030414) (lf 3473695) (lf 13825261646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14d241ec44108d5 0x93c3bc483f89c2 0x90c36b4841848a 0xfea420c8410da2) (w 0xe841be48438822 0x1a163648684908b 0x18e4423c6c90bf1 0x18e2425c1511093)) (q (w 0x42c0a8484d8d92 0x214605682fa909f 0x1902321c5df0c85 0x214e300834f0bba) (w 0xdf242ac0f105f5 0x1b2430c447b88f6 0x203408587b890af 0x216e423867890b3))) (q (q (w 0x217e268885d82aa 0x18aa430c85b09a1 0x107436f462b8d92 0x19dc30548639056) (w 0xda4432c18f0c9a 0x21a6430815090cf 0x213430c486b8216 0x21b622084908c33)) (q (w 0x1a8a437c3e51089 0x10841be48718d92 0x177c301441f883e 0x192c359869a90e7) (w 0x17a229ac3690a6a 0x1a8a2f4c6ab0d02 0x90c1a7487590ae 0x2044251871e90ef)))) (q (q (q (w 0x187435485fe90f3 0x21f620e84d090f7 0x6243fc10b02a5 0x188a440c1830516) (w 0x63c13c86050d72 0x8e01180388c47 0x2152441c87b02a5 0xa8c14648558606)) (q (w 0x221e3158638910b 0x2226185834b05d6 0x222e2ed861d0459 0x16ca446c1550bfe) (w 0x21240aa488f88fa 0xc8c3e04891869a 0xb5c0d148938fae 0xce419787aa85af))) (q (q (w 0x217426748939126 0x1afc360867a912b 0x6244cc4cf112f 0x1dcc3fb878f0116) (w 0x2276340867e9137 0x2286267889f8c82 0x197a32ec6a90cb9 0xffc32fc61f0d02)) (q (w 0x216c26748a3845a 0x1afc360863a914b 0x1774320834c914f 0x47400c48a98cfe) (w 0x1b2433548ab8232 0x18ba457c679115b 0x1b0431648b18bba 0x19c245ac5fb1167))))) (q (q (q (q (w 0x1d7400c48b19162 0x1fdc00c475d8fbe 0x1d4c00c48b78ee6 0x1d3c00c47538f8a) (w 0xb7416b474f8f5e 0xb7623b847a85af 0x18fa23bc5db0c39 0x3c099447b9116)) (q (w 0x5c0974133826a 0x49c00c41358026 0xd9424841238246 0x1b24314461d86c6) (w 0x222e13982ec8c53 0x22e627484eb0b89 0x622fcc8710bf1 0x18823a5c7970e96))) (q (q (w 0x12d41be46218bbe 0x22f636086be9177 0x16ba2eec5dd0c01 0x72c0d1460188fa) (w 0x23063238368917f 0x230e0c0818305f1 0x231627484eb0b8d 0x68a16bc8c305ae)) (q (w 0x18323b9c8270ee6 0x21922ebc18f0bae 0x16ba14dc3690536 0x85417c460d8b16) (w 0x22fa432c32106aa 0x16bc2d984eb0b1e 0x13ac2bf48bf82fe 0xbea463c4e51187)))) (q (q (q (w 0x215c33c48c9864a 0x225c26948cb845a 0x233e2c5857e919b 0x1962468c47b0699) (w 0x235633c88d38d92 0x16aa46bc6c10cd9 0x19742ff48d98b16 0x4ce099805891b7)) (q (w 0x1c8a46ec3c90921 0x1c6a46fc30b0612 0x552470c7b90612 0x1df400c48e390a6) (w 0x1d6400c48e58e8e 0x13ac2be47598fb6 0x5fc0db48e789ca 0x1cf407b871a91d3))) (q (q (w 0x9f417c48eb8f72 0x13ac2d648ed863e 0x176c35348ef89ce 0x1b26364868e91e3) (w 0x23ce18981e105dd 0x14442b188710d1d 0x23d6453834a8d1f 0x181447bc6b90b99)) (q (w 0x8ba47cc18f000a 0x18641a648fb83c2 0x173400248fd8456 0x22f435245cd8b9e) (w 0x23fe181834a8b9f 0x124a443c88705dd 0x177c31849018252 0x61427284da8bbf)))))) (q (q (q (q (q (w 0x18c631586bc89b7 0x21c432c490385da 0x1a9c2ed863e8cb3 0x22ea438c34f0bb7) (w 0x241624888bb8962 0x1a42483c6a90d25 0xb3c1aa46918d82 0xc0c31682ee9213)) (q (w 0x177c17545d98bb2 0x21d643a822a8c5b 0x242e1b183650931 0x198e32386b90cc5) (w 0x191c32ac6b90ca9 0x1722486c3690772 0x904371490f864a 0x89412189118f16))) (q (q (w 0x244642089109227 0x126248ac5250b79 0x14942b249178882 0x246e18987109233) (w 0xdf248ec45f06f9 0xe9c1be491f877e 0x7843d5492188c2 0x16cc155859a9247)) (q (w 0x65c13749258b56 0x16142d5426f84e2 0x13ec2d9427189f6 0x24a615182e4924f) (w 0x16ac2d781d50a11 0x1bd437680189257 0x178435e85bc8ddb 0x1447b86468bc3)))) (q (q (q (w 0xbc016864786d2 0x39c07480c10172 0xbe2ac84d8805b 0xc02074c1910031) (w 0x6dc1604191850e 0xbf20dbc1990596 0x139426c46f58642 0x22a645484cc89b3)) (q (w 0x130e26183770989 0x15f2262c6810d55 0x10fc24988f788c6 0x141c23c85aa925b) (w 0x16ac0ea85ae925f 0xfb41fa809e83ab 0x35406e801887eb 0x24ce42d84cc9263))) (q (q (w 0x3c424d893582a2 0x24de22089170922 0x24e624c83e70925 0x17ea49dc2870b05) (w 0x22d40a9493d8d82 0xebc1da8646927f 0x250e45a82ee9283 0xf4a4a2c2210b89)) (q (w 0x251e249849100aa 0x19aa4a4c3190695 0x13222f0c4830bc2 0x252e20883fd11aa) (w 0x19b24a6c5250a1d 0x121c427866d927a 0x3e4243493d8216 0x1aa4337494f8766))))) (q (q (q (q (w 0xecc28a84830d26 0x218643081528d27 0x121a4a8c0f702a1 0x22bc26649538942) (w 0x19fa4abc48512ab 0xa1c2bf44c5898a 0x13f420d85608cff 0x256e220878092b3)) (q (w 0x13444aec8d507f5 0xa8c29d81a292bf 0x14ee2d781d51256 0x25863ba85a10f0d) (w 0x163423a853b0b01 0x258e20885608a77 0x6424b2c5a10ee9 0x1e1429d496783f2))) (q (q (w 0x19ec266453b8e8e 0x25ae35f86c112d3 0x25be250896d8b6e 0x25c626684c50ac1) (w 0x542327c64f06d1 0x229c2de497381e2 0x25de20583fa92eb 0xc4c17686310b79)) (q (w 0x2cc00c812d0eee 0x22ac38580f104e6 0x542455c7470efa 0x190c4a4485b90b6) (w 0xac23549798d06 0x25e64bc84cc92f7 0x25f636086bf0b79 0x11aa4bfc2f90eed)))) (q (q (q (w 0x11b44c0c97b071a 0x155c3bf84110992 0x104426749838efa 0x1b0433d8982930b) (w 0x15f42c285b70d7e 0x21ac39449838f1e 0x1ddc235846d01b6 0x21ac015838c90d7)) (q (w 0x148c28b89828057 0x1e3c25085390f16 0x1df429d837d0a7a 0x10442b249838f0a) (w 0x11b427d8970930f 0x262649582d30b5a 0x262e160802911d1 0xfa44c184910f01))) (q (q (w 0x1df429d837d07e6 0x26240d1453b8f0a 0x13224c1c57b04fe 0xb0445f867b08da) (w 0x68c35f82d30d82 0x15fc2c2858f0b6e 0x155c3bf84111306 0x148c3c287470a2e)) (q (w 0x133a35fc78b0a76 0x42c2428983915e 0xc0c185897e9313 0x263644c85bc92ff) (w 0x1e3c25086bf12c1 0xdf22a0c53d0a82 0x1e142a086bf887a 0x133a2a0c53b0efa))))))) (q (q (q (q (q (q (w 0x263e35386a90cfa 0x19f426849918ac2 0x1a9e2b086a70d52 0x1e142a085390d7d) (w 0x14ec4ad853b0efa 0x14ee16782c08a73 0x15062c7827f0afd 0x25ba325c64b06d1)) (q (w 0x19e426646bf8b0a 0x25be4aa848292b7 0x264e2b085cf0b6d 0x25943be82870055) (w 0x1dfc20885830f0e 0x1ca2015c78b0aae 0x259c06d80f110d2 0x1d1c1c6801910d6))) (q (q (w 0x1dd43be898108da 0x1dd406e87870b42 0x1dfc20887870b42 0x1dda435c5570f16) (w 0x1ca418088690216 0x21ac05780d3015a 0x1dfc4c0841108da 0xac3c585570a3e)) (q (w 0x162c2e2402b8efa 0x48c49b872890d7 0x1df44c0846d0e8e 0x1e1c2d0877501ba) (w 0x1e0449c83c30aae 0x1e143be837d0056 0x48e08582f08057 0x68c16988bf0581)))) (q (q (q (w 0x265628f8582926f 0x16024cbc1cb0a11 0x121a4ccc58f04fe 0x19341b4499b8216) (w 0x26761e184908c9b 0xaa4cfc5db0699 0x180c0aa402b8aa2 0x235426746038c8a)) (q (w 0x1bc4d1c3fd1343 0x198c1b449a58826 0x19c634086708cc7 0x133a4d3c12d0931) (w 0xaec3ba49a98936 0x11d42d785a11357 0x1e1c015858d0b02 0xd2c426866a8057))) (q (q (w 0x12842e2878e8cd7 0x18c42dd484d8936 0x26be0378152935b 0x163c49881f3126d) (w 0x1e143a385a10eea 0xd3a3a3c7870efa 0xb442d74931858a 0x136e1b384da926f)) (q (w 0x1362011c1c90045 0x60c14841c9830a 0x1366275859a8523 0x1122147c183051d) (w 0x6040fd444986ca 0x7fe0c081fe83f7 0xf420fec18103f9 0x5fc0dc43d186c6))))) (q (q (q (q (w 0xe361b0838c8373 0x802146c1830519 0xd8c1ea42018302 0x1536274854c87ab) (w 0xf3a1e9c36307a5 0xd8c1eb43cf86c6 0x166e1b1886e87af 0x153a284c4e70a11)) (q (w 0x13a42a4454f89d2 0x152e274854a8a93 0x2442437c1831109 0x13ac4904885868e) (w 0xbe0c2802e9223 0xe120f3c17903cd 0xd6c1de438586b2 0xeee1ad83ba877b))) (q (q (w 0x7a21dcc35b0771 0x137c28041e982f2 0x162627185888a03 0x9e213dc17b04f5) (w 0x5dc0d6427982f6 0x14de2708536835b 0x10e2299c4e10a65 0x5e40f2443986ba)) (q (w 0x6be0bb81ae83cb 0x6da0bdc17b0c45 0xd6c4a041b7832a 0x174e2e980048c47) (w 0x122eac5d50009 0x17ac05440058ba2 0x1746302818e8153 0x63a2f5c607031d)))) (q (q (q (w 0x182c0c746058c12 0xda63248368831f 0x17ca2d1c6b50b45 0x1adc2f645f38d82) (w 0x2a635b80a88bdb 0x17d22f3c6a90bcd 0x19142f745f58d02 0x17de32285f68bdf)) (q (w 0x183a303c6b90ca1 0x1ae430946098d72 0xda635d83688c17 0x17aa002c6b30009) (w 0x1acc32545eb8d66 0x181635086048c1f 0x195a2f1c6770bc5 0x19dc2e946138cee))) (q (q (w 0x191633b864c8ba7 0x189a2f2c6370bc9 0x18dc31a46278c6e 0x175631b85d48c6b) (w 0x620bfc17f0031 0x61400c4195832a 0x6060c08018830b 0x620c1c1830031)) (q (w 0x1d5400c41938326 0x19263af80188c6f 0x62325c7270031 0x1dbc00c464d8ec6) (w 0x195e3b580188ca3 0x6233bc7090031 0x1b3c00c46818ece 0x2e00581a28033)))))) (q (q (q (q (q (w 0x68a008c0110345 0x1d5c0d14015802a 0x1a861b381c88347 0x612017c4e5005d) (w 0xd5c31b418586ce 0x19263f086488c6f 0x192a0d1c7e30345 0x1f9c326464b8e66)) (q (w 0x19463f986508c9b 0x19da32bc7ef0cad 0x1fac34046778e2a 0x6636c80188d03) (w 0x196a16bc32505ad 0x22cc17646a991ae 0x1ad6439884e8d67 0x15f235bc2bb10dd))) (q (q (w 0x18c42dc46b98392 0x2c0c146bb85da 0xc241a546c18022 0x1b66080870a8d9f) (w 0x7f2384c05303f9 0x1c5618082fb042e 0x1c9e2dd88550909 0x15923aac2e90a25)) (q (w 0x54a3abc34d0bb6 0x1acc2fd475f8cda 0x1d8e22d88f68d67 0x1d9e2bf845d0b05) (w 0x10043b5c8db02a5 0x1f8633684888edf 0x1f8e2e482210a99 0x267a42ac3170bad)))) (q (q (q (w 0x12944a748f78616 0x250647885649243 0x16e226ac4d50b05 0x24fc177499f8b9e) (w 0x5400588e4927f 0x10c42c049b18022 0xff24dac2731367 0x26de037876b8ed6)) (q (w 0x1356139843109a9 0x23924dcc3250b95 0xb024ddc0d501ba 0x10dc31149bd838a) (w 0x26fe321834a8c47 0x27063c6859d0f0d 0x5444e1c8490695 0x158432c83fa938b))) (q (q (w 0x271e19785c88cb3 0x1a724e4c6450d15 0x239234ec5330c8a 0x124424980ad00aa) (w 0x14b443349cb92f6 0x14942b049cd8a5e 0x1f8e3f185c4939f 0x16142d749d18b2a)) (q (w 0x129424249d38586 0x82c29b49d581f2 0x1e144d849d78a1e 0x198e33184389363) (w 0x10c44ecc3b30905 0x12ec25e837c93b7 0x277e218848293bb 0x16da34fc5d70d3d))))) (q (q (q (q (w 0x2c422449e18a4a 0x1a6c29949e388d6 0x279644e84cc8a67 0x279e2c8843d0af9) (w 0x27a613f85930afd 0x12be3078675095d 0xffc1fd80410779 0xef620884d08083)) (q (w 0x1a3233ac4411395 0x474263468d8bae 0x25ac2dd49cb922e 0x27b644f84cc93d7) (w 0xf341b883731395 0x245a4e5c4410056 0xf3424a49ef823a 0xc9417e49f1825a))) (q (q (w 0x27d625684cc93e7 0xc0417e82a5051d 0x27e6452815093ef 0x26861d689a11085) (w 0x27ee0fc811b05f9 0x27f619081f105f9 0x2752296c52d0ac1 0xb024eac5fb11ae)) (q (w 0x236c1fe49ff850e 0x280e2eb86b09403 0xdf2502c2c30695 0x16b2259c4b70966) (w 0x18540f34a078b0a 0xe7449241e78bd6 0x282616883548c2b 0x263625683131319)))) (q (q (q (w 0x16ba505c5430b89 0xb0c1a74a0d88da 0x11e423a837c941f 0x117c1f688449423) (w 0xdcc2818924908b 0x16ec4e9834a9427 0x13642d749d38616 0x285e185834a942b)) (q (w 0x5c250cc30b0699 0xb342d64a1b819e 0xcb42e54a1d8b2e 0xdfc4214a1f8a7e) (w 0x9c42b04a2188d6 0x22f433e88f10b6e 0xb342d742718cf6 0x289615684d89447))) (q (q (w 0x159a513c2d30b65 0x66426c48f791ee 0x1b244a64a298a12 0x149413884ce9457) (w 0xcf44d84a2d8822 0x10cc3114a2f8676 0x188e18588a88867 0xaa518c4310911)) (q (w 0x28d61d28a3388ca 0x28ce4e084791465 0x11aa51bc4111305 0x288a51cc02b073a) (w 0x260c2414a238b1e 0x1d1c0ea89b09477 0x288c143819103e2 0x1d1e3c385a10eea)))))))) (q (q (q (q (q (q (q (w 0x28f608580db0e51 0x3c43a38a3f8eee 0x28e42188983090a 0x28cc2a8878b0822) (w 0x16843ba878f0942 0x16ea3a3c9c10f0e 0x7c417c4a4191ea 0xc2c3bb8a43850e)) (q (w 0x1de44d88a410606 0x258416182d105a6 0x16ac2d985850b1e 0x28cc4e084a10e8e) (w 0x110451c47478f1e 0x1e1c4dd8964948b 0x160a4b2c6751396 0x25943c04447888e))) (q (q (w 0x1d1e4e08a330e8e 0x12f43bb86d912ad 0x171c4268431065a 0x14f401589b110d6) (w 0x284423c8a1d05a6 0x16b43c385a10eea 0x1e143be846d146a 0xdc4260402b8b16)) (q (w 0xcf451c892b087a 0x14fc43585c70aa2 0x11fc3c28a231362 0x162c01581d50b56) (w 0xae3c385a10eea 0x14e436cc8bb10d5 0x16aa29cc7850efa 0x1e0429c8479148a)))) (q (q (q (w 0x27043a3858b0056 0x104429289708057 0x15f4218896e8a73 0xecc4e0877d0392) (w 0x1e2423684a10b4a 0x13b451586788e8f 0x259620885390992 0x16ec27982e90a29)) (q (w 0x1b2445e83fb090e 0x19e433d88d3115a 0x25c625083b30992 0x120c3bb830b0cd5) (w 0xb4421882870ef2 0x272e2be857f0586 0x28ae25089c10b5a 0x151c519c2650add))) (q (q (w 0x15bc291896c8a8f 0x1b442a389b104d6 0x1e2c4b8840b0826 0x25961d984a112ca) (w 0x1ddc4b6c4651275 0x28ac2c2858f12ca 0x1df43c28a111382 0x11b43c385a10eea)) (q (w 0x1e243be81c90766 0x1d1e015878f0e8e 0x128c2e48a2f0e15 0x11b44b749658936) (w 0x150c2ae49718862 0x7242be8971109a 0x1e241d983f90efa 0x162c3c2877d1422))))) (q (q (q (q (w 0x1d1e01587471382 0x12844e089cb0b5d 0x25c62508a2c909b 0x169c4c0857b1315) (w 0x7242d08775109a 0x1e2c28285030f0e 0x27041fc877d12e2 0x2642426c7890766)) (q (w 0x25da4c8c4110a4a 0x1a4c2b7865d09e6 0x76c10d82150cde 0xa1c218897f0906) (w 0x290418587771276 0xb4c16889b10ef2 0x1e1c2d081c90eea 0x163c16189710f16))) (q (q (w 0x1df42d585b30b0a 0x12843c483b31382 0x171a349c78f109a 0xd2c2b083030a46) (w 0x1a0c33e864311e2 0xb0c1688779099e 0x13ec2d7841112c2 0x21364e0858b0b56)) (q (w 0x171c3398303137d 0xb442a184830ef2 0x15f43ba837d0862 0x1e1c0e485a113ce) (w 0x1df4426878b0a06 0x16ac3c483b30f0a 0x1a4c2c585af0586 0x162c0ea89651382)))) (q (q (q (w 0xac4e087470d26 0x1df42d286b88d27 0x16dc2c286b88e8f 0x1494264867b117a) (w 0x4744dd47798822 0x177c17683130e16 0x213607884c90d06 0xfa61f983e90921)) (q (w 0x1b4413585471361 0x258620584130ade 0x9cc1438777109a 0x7242d085830eea) (w 0x1e2c35c858f0f0e 0x11b43c487470ef2 0x1e1450883e91272 0x1de64e084410efa))) (q (q (w 0x1e3c426c4b510d5 0x110450883e90ef2 0xac4e087850efa 0x21a23bcc6930f02) (w 0x25c624980f108da 0x1e2c35c858f12c1 0x1ca43a389710822 0x284424983e9022a)) (q (w 0x4563c2877d0882 0x1c2a35cc89d0d29 0x27043c784ad022a 0x126c34987810056) (w 0xfa450841158ef2 0x45443583e98882 0x1e143be87790936 0x4564e086930f02)))))) (q (q (q (q (q (w 0x1df4385c39d1301 0xdf23a3c46b07f2 0x26ac2c1477987da 0x16cc3c381c90b42) (w 0x1d1e3be84410e8e 0x27024b0c28705f5 0x1a4c3c081150e8e 0x10444e7402b8056)) (q (w 0x28441f4884c822b 0x171c19784c087d3 0xd52349c58b10d6 0xa1c4c547478642) (w 0x25c600380de909b 0x25de01585570efd 0x24aa4bfc1d10a11 0xdf24d8c3730b2a))) (q (q (w 0x20447249bb88ba 0x19541dd48e5810e 0x14fc2e343bb9182 0x92e12585d69397) (w 0x15924e7c9d106f9 0x12cc24a49d1898a 0xdcc1c389e293cf 0x28be1b984c09457)) (q (w 0x28d6124824d0bad 0x158a0bdc29502f5 0x16b41aa84fb0472 0x1ddc51e8956852b) (w 0x10c422082870f02 0x16842be857f0eea 0x16143be87870392 0x149433d88bd0b6e)))) (q (q (q (w 0x16224abc78f0f12 0x1332357c6450d5e 0x1e2c4e0897712ae 0x1dd41438a3e92af) (w 0x11043c084850b42 0x7242be857f0862 0x1df433c88ad0f0e 0x27044ab89770b16)) (q (w 0xf9c48e4957899a 0x1ad635a86c6923b 0x1aba501ca030b11 0x105c150c2a108a6) (w 0x9c44ac85bd0b6e 0x1e0c2ab87890a4a 0x19f4478846d0ef6 0xac3bf867b117a))) (q (q (w 0x1e1c3c7878b0ae2 0x259a51cc9c112ae 0x16342be4a3d825a 0x16da522c43d147f) (w 0x16143bb87290d6a 0x1ca62be893b01b6 0xa862de82a10b6d 0x120c1d684690811)) (q (w 0x35447287290862 0x160c45589168e53 0x20f4220838b080a 0x1af445687290f02) (w 0x107420b86d10542 0x1494267840b0726 0x1dd42ab87890392 0x1dec3c1877d0b42))))) (q (q (q (q (w 0x1e1c236878b0ae2 0xac3bf878f1472 0x15fa368c9571382 0x1e1c0e485a11356) (w 0x1b442c585af0efa 0x25dc4ab846d1382 0xac2a9877e8da3 0xa9414646d18da2)) (q (w 0x12441df8a108e53 0x1e143be86750882 0x2704015877f0936 0x1b443c784a10f02) (w 0x1e0e22c84488eef 0x25942be846503a9 0x72436887771382 0x162c3bb41c98efa))) (q (q (w 0x1dfc2ab81c91382 0x19d2015c7810056 0x126c3c2877d07d2 0xac3bb89c10da2) (w 0x72626285668057 0xbba33ac41d10fa 0xe1c23546d19162 0x165c2d747778882)) (q (w 0x1dfe2c985c88efb 0x19a3c2c2df0b65 0x118426c4045808a 0x21f23c3c5ad00cf) (w 0x13423c4c41d13a2 0x404242478b8392 0xa4058817e8f1f 0x1ea4197870c9157)))) (q (q (q (w 0x188a458c4a10946 0x7d417e46238942 0xf8422a829a92af 0x4f409d81c1041e) (w 0xa6e0ed822a841f 0x1c321f0c4ad12f1 0x16743d044558632 0x14c0c049658f4e)) (q (w 0x12844508a1892ef 0x25d64ba8a189143 0x17524bcc5db1231 0x16ea4d5c103020e) (w 0x270618a834b053a 0x274611d823d0ba1 0x28e618588871431 0x291e08281090ba5))) (q (q (w 0x292618282c70695 0x292e11d823d031d 0x293617e82a50601 0x1e7c00a80110e95) (w 0x294608f82fc949f 0x91e32782470495 0x15f2125c00b149d 0x172a22cc46108b2)) (q (w 0x9044504a4f865e 0x494090874a94a7 0x235646a83fc94ab 0xbea125c79f0495) (w 0x72c0dc4a578516 0x1d2c440844694b3 0x163c2bf4a5b8f2e 0x2cc17c4a5d8506))))))) (q (q (q (q (q (q (w 0x22642dd40b385fa 0x297e07c81529133 0x21e1c580870811 0x24964928a291255) (w 0x21d648c81e110e9 0xd32514c3e50855 0xa941a24887910e 0xc02531c21d14c3)) (q (w 0x2bc0c14a65857e 0x125422d877894cf 0xa9c14647798932 0x160a534c5830afa) (w 0xa9c2c14a6b8882 0x23e2536c4410afa 0xa342c14a6f840e 0x27da538c44114da))) (q (q (w 0x25e450c49f783ea 0xc7c1474979849e 0x1bb2147c2fd0602 0x69c47c4a7381a6) (w 0x131426941ab8356 0xfcc26044d39232 0x158a47cc5c90b8e 0x16bc27d8585133e)) (q (w 0x182c2e8499f8b66 0x24c612189308c17 0x1d1a30cc6190451 0xd441724a7584c6) (w 0x29de2d781d50552 0x4ea512c5c31449 0x19fa05cc0fd0172 0xbcc14640fd8b16)))) (q (q (q (w 0x171c1f382a50a42 0x148253cc53d0b8a 0x17142e3848b05e6 0x29e41b28a108917) (w 0x162c2bf857d016e 0xa34245869294f7 0x116453d81a109d2 0x15fc2be80b714f2)) (q (w 0xcb42e3448b8b16 0xa8c27386c10a7e 0x16bc0ea85ab10de 0x15f41b280b70916) (w 0x1b32151c58b0afe 0x1b6a245c07100f6 0x122e245873500da 0x29e63e785a10f25))) (q (q (w 0x29ee3cc85a10ffd 0x20aa53ec4150acd 0x1a9a53fc7a50b42 0x235426846a78822) (w 0x11942be48d58822 0x2a0e2d088189503 0x11042be4a858f3e 0x1cd407b8716950f)) (q (w 0x3dc38f4a898f62 0x21c2545c7bd0e82 0x168439e48718486 0x16843d44a8d8e56) (w 0xff2548c82f151f 0x1ec3974a938822 0x174c30b4a958f8e 0x2c32841e583ca))))) (q (q (q (q (w 0x2a30bc8230022 0x185a54bc25704a2 0x1b0254cc25704a2 0x7fa54dc25704a2) (w 0x2c3a74a9d842e 0xc0254fc7b70022 0x6e411b4aa18252 0x2a7e00a8a9e8373)) (q (w 0x1122551c12505f9 0x192a552c48d08b6 0x5439d800b0022 0x543a94aa78e76) (w 0x2aa63e6800b0022 0x71e0e681c7046d 0x2aae209841d1005 0x2ab625084a30e45))) (q (q (w 0x15fa4c7c98f0acd 0x234c1fe4aaf805e 0x2ace1d983fa9563 0xf4a55ac3b307f9) (w 0x6021e9c4991272 0x4a448580d901a6 0x4a417e4ab783ea 0x1c6425688149573)) (q (w 0x15443504abb955a 0x2afe2c585c6957b 0x68a2a6c3f30a99 0x16144d94ac184ae) (w 0x2b0e292873e9367 0x15362e3854d0b91 0x10a2562c97b01bd 0x15ae1f783a30ad6)))) (q (q (q (w 0x27741f688bb0981 0xe944cb4ac788c6 0x16ca564c5ad0b5e 0x13642308373132e) (w 0x6c01944619592 0x178c0c7401b8732 0x26c04e82090036 0x10b41b8842e8037)) (q (w 0x26e2bc84da8067 0x172a104c32506a9 0x1cf2216c5c7158e 0x154097442f8b3a) (w 0x165c19485c68af3 0x2b2e2ce8742958f 0x1cda566c42f0e85 0xecc2434acf8766))) (q (q (w 0x2b4e08f849295a3 0x11244f180090719 0x8ac01e82ee95ab 0x2b5e0f088570c56) (w 0x172a56cc4a10e6d 0xb443a34adb8936 0x2b7e2a9850895bb 0xa42570c2d10b65)) (q (w 0x2b8e153857b016e 0x2b961d185550a11 0xb02573c3b31069 0x1c2c2354ae9854e) (w 0x94419b83548e17 0xb04057829095d7 0xcd41988aa695db 0x9a41318aa695df)))))) (q (q (q (q (q (w 0x11ac1ce85b295e3 0xbf40fa8a6695e7 0x124c55d4af585f6 0xc0d74af78936) (w 0x1a1c344860906d2 0xe26f81bf0a02 0x1a1e13482630495 0x2be63d284110f31)) (q (w 0xba57dc07b0f31 0xd94455402f86ce 0x28962318a249157 0x265a05ac0b51549) (w 0x224472499789ce 0x23961b1891c8113 0x1b022a3c4250a8d 0xdd450946c1802a))) (q (q (w 0x247623c8af286eb 0x198a4a3c61d128d 0xdec4d8466386ba 0x1abe27186ae9363) (w 0x1de21ddc35b0775 0x5e40f247799216 0x284e4778ac883cb 0x6aa4e6c4e11399)) (q (w 0x68c36041ab82ee 0x2a9623c8a2a8d83 0xf524fbc00f13ed 0x2a7a564c055091e) (w 0x240974a9f8f6e 0xc645204af3800e 0x2a7654e823695fb 0x1b4a433c21310cd)))) (q (q (q (w 0x279257fc165083a 0x104c37349e5895a 0xb2c1aa4b01900e 0x4c00b87529607) (w 0xa4400488e8960b 0x19ec45e8914960f 0x2aa40f681929613 0x2c16582827f0512)) (q (w 0x2c2e00881a302fd 0x16b2346c68d0a01 0x13ec2d64b0d855a 0x2c462928788961f) (w 0x1452244c3b30911 0xecc5004b138766 0xea401c414f829e 0x2c561318adc9403))) (q (q (w 0x23b4384c70905f5 0x242258bc31f033a 0x15142e5490984d2 0x2c6e0b587069633) (w 0x2c7642681c513fd 0xae611b82b905f1 0x6122f4c5e90139 0x13940058011002a)) (q (w 0x2c8613e86c0963f 0x68c008801502fd 0x2c9612887469647 0xd52593c45d09b1) (w 0x8c618f88ed0462 0xd52319c6050c65 0x4c2476c2df04ae 0x2ca605982fd00aa))))) (q (q (q (q (w 0x2612595c4631249 0x11044bd4b2d912e 0x3d407985d4965f 0x2cc6584898481eb) (w 0x2462599c3cd134d 0x2c822e7c9150b9e 0x2cd618082fd0656 0x2c8259bc4db0a41)) (q (w 0xbe259cc26104ce 0x9c44c24b3b850e 0x2cfe590898a967b 0x2ca25a0c02913fd) (w 0xe842d94b43891e 0x9f426c4b458746 0x33c3754b47850e 0x2d2e12286cc9693))) (q (q (w 0x2656455899503f9 0x26540fc86a112d9 0xc9457085ad00ce 0x2a9c16781cb0362) (w 0x16ea4cac321063e 0x27aa4d9c4851366 0x16b45a6c46d0b0a 0x4b439b84a515c2)) (q (w 0x265418080ad0c96 0x1d1419187070606 0x72c0d982cf064a 0xb04190831f154e) (w 0xc8418f8aa7059e 0x1e1e3c38ae0932b 0xa1c5664b4f8a0a 0x2656546899516a3)))) (q (q (q (w 0x2d4e2d680670b65 0x2d5616682d3163d 0x19c26c845d12f5 0x2d6619482fa96af) (w 0x1bb2539c0d914e5 0x2c37d8011002a 0x25142e446ed8df6 0x4400586808df7)) (q (w 0x2ca4a2c81b002a 0x2c0c040b383d6 0x2c3ac4b5b802a 0x2d763fe80150022) (w 0x2d7e3ff81a90f31 0x1d2a5b0c26906a9 0x2d963268b638b42 0x2d9e0068013002e))) (q (q (w 0x15b62e3856d0b59 0x19445b4c59d0c99 0x2db62ce880c96d7 0x54c43f80f70e31) (w 0x2dc62ce87b896df 0x1a1a2b6c56d06a9 0x68c0bf859f0582 0x44005861704c6)) (q (w 0x162c2cb86c1002a 0x98c5b0856d09d6 0x13ec503456d86aa 0x233c2cf86168d0f) (w 0x23bc00a8b1f0d82 0x281e2b68333066e 0x5fc50382c10495 0x4436080150016))))))))) (q (q (q (q (q (q (q (q (w 0xccc19b81a311de 0x34c0b74a078ada 0x2d141be842508fa 0x16cc2e085950ade) (w 0x66c19c80170b5a 0x281c134856d0a0a 0x2dce2c585ac96c3 0x281c282888f02dd)) (q (w 0x20325bac56d0672 0x1454080881309ae 0x19e42ef86c905de 0x128c26544d78d06) (w 0x56c02c44cb89ae 0x135c06c80e889af 0x2dde27b83fe89af 0x20cc5bcc59d1051))) (q (q (w 0xfc40ab84d696f7 0x28a40fd842b06da 0x17042b78555168a 0xc945ba85530b5a) (w 0x9a42b68551066e 0x10ae503850516c2 0x15bc5a2842506f9 0x66c2b685c10b2a)) (q (w 0x135e503850504d2 0x10ac2a887eb0b5a 0x16b2514ca070a0a 0x132a5baca070a0a) (w 0xac1d9846d03c2 0x1d743a786770b66 0x154c20589470eb2 0xd94009836d0aaa)))) (q (q (q (w 0x170426b856f001a 0x10ac5148b750b86 0x154419c83250606 0x2dcc5b082690ada) (w 0x92a215ca070a0a 0x2c32882d10b3e 0x1b044678011002a 0xb642a28b1f09d2)) (q (w 0x24f2265c42b05be 0xc9417c44d78766 0x17062d0864c8adb 0xb6416f82d10496) (w 0x16841254a078856 0xb6416f8a2985a2 0xc942e34b618856 0x2c5b0881896eb))) (q (q (w 0x10ac16f82d9140e 0x281c5418010940f 0xb6416f82d10496 0x28a440c424b8856) (w 0xb6416f824b002a 0x1554015424b8856 0x167c2d0882c940f 0xb444b2c9651453)) (q (w 0x92c19b8abf0856 0x168437e424b8996 0x2a0e2d0880c8997 0x2d862ce859f0f41) (w 0x2df63c881e10f45 0x2dfe080810b0e0d 0x21fa5c0c0f90e1d 0x19325c1c22b10f6))))) (q (q (q (q (w 0x206400880150016 0x185e00a8616970b 0x197e115865f07f9 0x21fa5c3c06d1705) (w 0x7845c34b8980da 0xe741d2883c970f 0xe6c1d0883c9717 0x60c1e4870a971b)) (q (w 0x118c5978581015e 0x245c5c5837d11ca 0x110424989391216 0x261403d885c9717) (w 0x100603d8400971f 0x8b4114803f14dd 0x2e46121834c94df 0x14025c9c2c50695))) (q (q (w 0xb020dfc4f1037e 0x1ec4464b9585a2 0x2e6603d8154972f 0x2e6e120806d11c5) (w 0x9e42c486270d61 0x139c2d54279852e 0x21043e9458989d6 0xa1c2c046279226)) (q (w 0xbc28f81fc8d63 0x2e7636884869227 0x21525cfc4a70c89 0x105c2964855862a) (w 0xfe01f81e88a5b 0x7a625584a70c9d 0xfe114803f0459 0x6ba5cfc4ab173d)))) (q (q (q (w 0x76114822b003a 0x6be08b828105f5 0x106c2b0839709a1 0x129c208890c8503) (w 0x246414084a10956 0x22f4478889d122a 0xd3431d863f0c82 0x182400e45618a4a)) (q (w 0x23d42dc401d8ba2 0x14d61f185348ba3 0x182614480b10b05 0xe1247ac4a1099d) (w 0x1732329c5d50ca6 0x17ac299490d820e 0x24ce499884e8a67 0x26ce45e88d71365))) (q (q (w 0x16ba5d0c6791309 0x23d25d1c58f05b2 0x17740a848f5883a 0x3dc176862f174b) (w 0x12844fc4ba78626 0x148c56d4ba98216 0x23c444e8565099e 0x253a56dc63f0c82)) (q (w 0xe94284494f8cda 0x13325d6c5af1757 0x128c3c74a0d941a 0x2ec607b82ec975f) (w 0xbb25d9c58b0b91 0x24325dac34b0566 0x12842dd490d8206 0x1dc03985d2976f)))))) (q (q (q (q (q (w 0x2eee05b828c9773 0x26ca5dec87b0455 0x42c44584a10216 0x2f061d9899a977f) (w 0x11ce1b4866908e5 0x144a334c6870b71 0x7842928ad70ac2 0x90c1a686390d92)) (q (w 0x78417545618616 0x63414b869d0d0f 0x16ec1ef84530d5e 0xe4c31588bd0b7a) (w 0x228431186390c76 0x636250830b069a 0xbbc17580a302f5 0x2b5e423884e82f7))) (q (q (w 0xaa42e34bc38c72 0xe944bf42ab8556 0x27722e3c60d16e6 0x18345b98bb3074a) (w 0x28742cb8bac92ff 0x14de34f8536943b 0x153232fc3b30cbd 0xaa4160469f8b2e)) (q (w 0x1ec43f4bad854a 0x2f1e25289b2978b 0x2bb2223c289088d 0x13b42b14bc98362) (w 0x2f36278822c9797 0x2f3e341887312a1 0xd125e8c11b1669 0x2f4e17d8301042e)))) (q (q (q (w 0x21ee0aa887b045d 0x193a5eac46d12b5 0x11b445444198832 0x18ce319831c97af) (w 0x22425ecc41d1071 0xc6438b4bdb80da 0x2f6e1208bda97bb 0x2aac36d84110dc5)) (q (w 0x2f7e07c89349557 0xbea5f0c077148d 0x1fe25f1c1490286 0x133426884a10826) (w 0x197e038865e97cb 0x1caa5f3c01303f9 0xb240c74afb95f6 0x68c0088b5a97d3))) (q (q (w 0x54008813096b7 0x2fb612188a897d7 0x27741be85430b95 0x99413586c097df) (w 0x1b943c4883697e3 0x2f7e2518bde97e7 0xbe25fac8e71045 0x208c30b47098e12)) (q (w 0x90403888fc8c2f 0x261e121898697ef 0xb025fcc59d0ca1 0x2c0088bfb82fe) (w 0x261c262898497fb 0x2614262896297ff 0x300e1218a949803 0x72620881c91309))))) (q (q (q (q (w 0x301637384a10db9 0x1d12603c2430391 0x227c43b4ad995b2 0x168436f4c09930a) (w 0x16843e74c0b8da6 0x128c4a78a5e981b 0x2d6c5f58300929f 0x303e4398a5e97d7)) (q (w 0x1b4c3d4841314a5 0x2c6619e8b1894a7 0x3046459830b177d 0xbba609c5a10f71) (w 0x1904317834d044e 0x305e2ee884e982b 0x4c600380090261 0x2d660088b2116b1))) (q (q (w 0x1d625f5c6c117d5 0x125a60cc12d0256 0xdbc1b1836d098e 0xc0c111449786ca) (w 0x307608587909837 0x2ff260fc5050b65 0x60c5fd4bfd8d82 0x308615a8b9697f7)) (q (w 0x211c45986391769 0xcf455f4bb58bf6 0x2d1c2d74c238a7e 0x142f88110968f) (w 0xecc38e4005814a 0x121c2198484814b 0xb8e1718c1e8223 0x1932219c28305f5)))) (q (q (q (w 0x200a2f8c013002e 0x172a38ec8010a4a 0x5432b4c1f8972 0x203a612c0110016) (w 0x21ba613c8350942 0x30a62be857f016e 0x1b02615c50706f9 0x163c2d64c2d865a)) (q (w 0x48e0f08122985f 0x2d6a618c4a30e21 0x3dc0a94c33842a 0x303e6078672986b) (w 0x2dba61bc07b129d 0x1ecc3fc873700f6 0xcdc1998b1e96df 0x128c4528a5e9873))) (q (q (w 0x674199854c9877 0x2d2e5a58740987b 0x1884439822d02a6 0x3106156857e987f) (w 0x20c252fca5f16dd 0x1d12621c7bd03c2 0x2482622c7c110fe 0x545fe4c0f981e)) (q (w 0x78431641a38346 0x674136462d8d06 0x1ec3964bfd8332 0x297c3874c478f62) (w 0xb8e23e82e294bf 0x1aca44acaab1129 0x1ace189815501ee 0x31261b183cd01d1))))))) (q (q (q (q (q (q (w 0x1d72265c4cb0ddd 0x2e00a80110016 0x2012612c81f1849 0x2a625c7ff0b3a) (w 0x16743e7400b9016 0x313e166877c989b 0x1b5a628cb5b0ad9 0x311c52f4c5382be)) (q (w 0x12b44034a5f8e5a 0x1b40aa4c558e2e 0x316603d860298af 0x7140e889ff0f0d) (w 0x125e09a849698b7 0x31120d1c8ef0345 0x19ec43988bd176e 0x66462d4c458d06))) (q (q (w 0xc40724c5b859e 0x317e5d68aec98bb 0x3186403871d0b79 0x318e0a9866d15a1) (w 0x2af44c585410d81 0x319e0b586de98cb 0x31a62458aab10bd 0x309c40882451621)) (q (w 0x2c462da84a1180a 0x30e4635c6c1119d 0x162c5d986fb0666 0x30e6168884c8df7) (w 0x98410f8c1f02dd 0xc845214c1f86aa 0x231460f8b3e98db 0x16942a34c1f864a)))) (q (q (q (w 0x2474522898106fa 0x125c0b7854789d6 0x1b041318355066a 0x9fc543844109d6) (w 0x31be2a886a11316 0x247401c4c7185a2 0x1344fc840b013e 0x4bc579826100be)) (q (w 0x3c424d814302de 0x64a639c4990922 0xd8c1e68c7581ba 0x110447386c118e6) (w 0x3844c5827f0512 0x8942ae4c73844a 0x54403d8a8898ef 0x31cc63b4c7982aa))) (q (q (w 0xb4411280e118e2 0x31ce220849298e3 0xd541a181410292 0xb3c0cb819904d2) (w 0x211c5ea883c98f7 0x126c48e8151071a 0x312448b849101e2 0x31f622080dd01aa)) (q (w 0x31ec63b8c7f859e 0x91443a4c7198e2 0x27a43ac06d083a 0x11c026803904c2) (w 0x4bc579816f108a 0x245c2488143092e 0xd8c48f412f8882 0x2b7c570812f092f))))) (q (q (q (q (w 0x1b04144891d148a 0x29b422088e714d6 0x20f42028490825f 0x247e22084590ec6) (w 0x4be35082d1025d 0x99c0b74af38aae 0x65c0cc834306aa 0x245c0a184909903)) (q (w 0x247464084970882 0x239c2ab86a1123e 0x2bcc24bc2cf0882 0x16b248fc0e118e2) (w 0xb4449b8af39756 0x297c4278b6e9757 0x2aec266868310e6 0x2b842368c6902d6))) (q (q (w 0x2eac571891d0a12 0x154411282d11316 0x88410f835494bf 0x2e3a0f9c1f30a42) (w 0x247c52f4c718942 0x2b8c232893694bf 0x3216168898b1907 0x4c3d78bcf0ced)) (q (w 0x5bc23684cd0a8e 0xe3419a846b1576 0x98c14480dd06aa 0x2af4632898b0afa) (w 0xb4448e88ef01c2 0x89452f8c850aba 0x2af42c14263923e 0x22fc236846518d2)))) (q (q (q (w 0xa2616781970a76 0x31a4134850503b1 0xe3401b846b08da 0xa2415f8c83123a) (w 0x32040b582cf01ba 0x5ac6404289859e 0x38414482628a8f 0x30145888bd884c7)) (q (w 0x1b82144c4d1099a 0x1b436e86d50246 0x1a0c43985df02aa 0x42c40a42898512) (w 0x5442dd8a5f8f82 0x1a0c33d8873117a 0x282455d8303099a 0x11b4144826102d6))) (q (q (w 0x161448e8adf15c2 0x9cc13f86c11906 0x8942a9898b1756 0x247c13188ef0aae) (w 0x2f3e112898a9623 0x160a588c2d11621 0x14ec45f86a108ca 0x2f662ab82cf032e)) (q (w 0x101c0a3814100b1 0xd8450480e9080a 0x11b4570846b03a2 0x9cc64185530512) (w 0x65c2ab81fb17b2 0x247c06a80dd044a 0xb3c2a38c8104c6 0x6420fdc0e11622)))))) (q (q (q (q (q (w 0x1a0c28f887312e6 0x11b423284cd1276 0x72c1918abb15c2 0x213458e8c7f06aa) (w 0x98e16889ff0aae 0x72c350896d15c1 0xa1c1318c390a76 0x7ee11281fb04c7)) (q (w 0x2eaa144c2d1179d 0x15a45d544058aa2 0xa941538a090b5a 0xb4414480af0522) (w 0x104c372428983f6 0x104462a4407900a 0x20d229dc4cd09a2 0x1e1a2b4c7c103c2))) (q (q (w 0x6641678aed0396 0x2cfa144c1fb0512 0x247e16888ef162a 0x217a4b9c289044a) (w 0x2c5a42fc07b0822 0x2ce43a34b1184fa 0x21945854b159642 0x2852432cb150582)) (q (w 0x1e1c2848373074a 0x2856168898b04fa 0xa240fd8973044a 0xb3c0cc8b4e92e7) (w 0x2c562ce882a9617 0x2e646254b17906e 0x2c5c29d868310e6 0x12b458484cc8a77)))) (q (q (q (w 0x20ec41987211613 0x20a4584871a963b 0x2c5c58e859d105e 0xc0c191853b0aae) (w 0x25cc5858c5b1412 0x2ac229dc1fb0512 0x2c2a558c6790826 0x1c2a584c97303f6)) (q (w 0x41438c4b1d88da 0x137432780f50baa 0x89c288817d06be 0x14b403b85250ac6) (w 0x1b24478815102aa 0x1b1c35e86c310e6 0x1674417417d8b76 0x2dec0be883b044f))) (q (q (w 0x2d5c074803b162e 0x2bdc2498b1d0aae 0xbd41b7845d050a 0x2e541818323144a) (w 0xd5427d858509b2 0x316c57085af08c2 0xb3c0cd819908da 0x11bc23889731612)) (q (w 0x5f60fd82890a76 0x7ee0a1848d0261 0x1c5a144c24b02f9 0x104426cc7f917be) (w 0x42c3fc44dd90f2 0x5540a8807b188e 0x157463e86fa8a5b 0x134424d84dd1172))))) (q (q (q (q (w 0x31e44238679099a 0x14ee1128c6902d6 0x1bee2c58a810c19 0x21e638d8bdf1019) (w 0x155c4b9c6a10df5 0xb4429dc53b1503 0x272a584c17d0512 0x162c50949cb866e)) (q (w 0xb44236860c963b 0x1342584c17d1612 0x211c33c84cd09ba 0x1376634852d02d6) (w 0x262c20282a70521 0x72c2328ae0880b 0x6646248aed0922 0x19e4266849b080a))) (q (q (w 0x13740b58c79108e 0x89406e80d518d2 0x101616882250aba 0x23a44c580090521) (w 0x16bc2cb8aed0396 0x11b4168800995c2 0xa240be8225080a 0x165c14841cb9612)) (q (w 0x5fa148c98b1756 0x1c82202c8dd0c3a 0x21e42ce881317be 0x282419c8a25080a) (w 0x6645768a13038a 0x37406a84650522 0x22148c2250012 0xb44112829108da)))) (q (q (q (w 0xa240be8b090396 0xb3c5a081808013 0x24ec5ad83650162 0x1574636851f13d2) (w 0xa1c17d8053118a 0x72e11283251676 0x2c44dc81fb0301 0x7f449d821b06ca)) (q (w 0x14c0e585570d42 0x8941438b3b05f6 0x5f400483250512 0x2cd40a189b88397) (w 0x2c840b78215043e 0xa4615d82f883f7 0x99c59c81b710c9 0x282463480dd01aa))) (q (q (w 0xc94462822505a2 0x287c0a189fc836f 0x262c59c8b2102de 0xb445048ae103a2) (w 0x11b42ae8325118a 0xa240708225036e 0x7ea0dbc17d0012 0xb44462898b10ca)) (q (w 0x1b7a0fdc3251412 0x2c5c5f987890b3a 0x27745f389f2880b 0x137619288c50286) (w 0x13744dc85230809 0x7440b78ae108f2 0x3540fd819704ce 0x8e42ab8b1101ba)))))))) (q (q (q (q (q (q (q (w 0x7ee11283251412 0x7442848c1f1549 0xc941688a0915c2 0x72c0fd846d044a) (w 0x6dc00480e10512 0x2794317400982fa 0xc0c57786870e0e 0x9cc13f8af11412)) (q (w 0x1cfc16882251316 0x31145f2417d8aa2 0x122c39b83030b0a 0x31ec50485ad0d9a) (w 0x5f413485050a8e 0xb443a2872d01c2 0x5f60048acd0012 0x24644c68b1b1695))) (q (q (w 0xffa0dbc7410a4a 0x2d2c245856709de 0x7ca0e5c7410e6a 0x374533837d078e) (w 0x2b8c04d8aa7123a 0x2eac4c5858f0b1a 0x89439e81cb0a8e 0x2b3416887330e76)) (q (w 0x1cb407081b70e7e 0x1cd43a084110e8a 0x19f446988f10012 0x104426881b78cf2) (w 0x2439a817d0e82 0x262c571898082fb 0x26120e5c5050a06 0x16bc0e58741036e)))) (q (q (q (w 0x5f423682d115c2 0x2439a82250e66 0x16742208742836f 0x6dc56c873d0e16) (w 0x1ccc0be846d15c2 0x6de2a9817d8012 0x1d045a587890d99 0xc4c31684cc8397)) (q (w 0x262c3838273095a 0x14940e5854702d6 0x1cb43a280e1044a 0x240db874105a2) (w 0x6dc2ab873e836f 0x4ba0dbc17d0012 0x23d42ab8737092e 0x1aac2ce889d0e86))) (q (q (w 0x2d2c366841d0ace 0x1d0457084fb0e8a 0x6dc236873d0aa6 0x4be00480e102fa) (w 0x262c2848ae31239 0x16bc2a9812f0a8e 0xb440db846d15c2 0x3860be80e1044a)) (q (w 0x177c39b8b7f05d9 0x134429186830db2 0x1ccc39d84110d4e 0x2a0439a412f8e5a) (w 0xc0c19c8273025e 0x11b41d28a09172a 0x18342e38b1d161e 0x10ac3a0858b16e6))))) (q (q (q (q (w 0x2439e8acb05a2 0x2b44bb40e181c2 0x2d044ca82fb05f2 0x3845668733050e) (w 0x1ba2004c2d10012 0x91446540e182d6 0x9b2097c06d10fa 0x17641aa417d843e)) (q (w 0x2e1c5c482390bf6 0x23ca0dbc10b03c2 0x28220e5c5fb1166 0x1b2a0fdcbfd055a) (w 0x1c1438086ff10ea 0x167438142898de2 0x4bc2788674878f 0x2ddc116412f848a))) (q (q (w 0x1ab4351862111a6 0x10ae1228a7d080b 0x10ac24bc5570ded 0x4bc2368ae109f6) (w 0x1b42a88701083a 0x4be00486cb0dfa 0x15433c8af7099d 0x299c63c81f3108e)) (q (w 0x2b8c04d836b0196 0x23bc4c586c10a12 0x5a451185af1556 0x155c634846d15c2) (w 0x26e09782250aa2 0x65c0e883431411 0x2b8451181690136 0x15442ab8c6908da)))) (q (q (q (w 0x1184576409b825e 0x3b449b40cb91de 0x154404d80cb03f6 0x38204dc225025e) (w 0x151c4c58273174e 0x26c0b686f10e0a 0x1ba204dc009044a 0x2c1c57640e192a2)) (q (w 0x894637412f9316 0x1b2c0db86f90aa6 0x26c14486f10dfe 0x6dc37c8c7b0012) (w 0x1bfc37882890d96 0x6de0b580090136 0x1ba407080f70395 0x3840db83c681c3))) (q (q (w 0x1bc438286ff0dfa 0x26e067809b0012 0x26c070c0091691 0x3de125809b85a2) (w 0x26c306846d0a75 0x26e07b80090dd6 0x3de381859d0df9 0x33c16880090136)) (q (w 0x254442787188137 0x1bf413183c6836f 0x33c04d8009044a 0x7ce441822a8397) (w 0x26e40fdc14313e5 0x92c136817d042a 0x3da0bec16f0412 0x8940be81c513fe)))))) (q (q (q (q (q (w 0x26c0e582090012 0x1ec24b40f7819e 0x2c440ed80f103e6 0x2ce4376856d05f6) (w 0x3dc0b6826104ce 0x2411282090472 0x72c04d8325118a 0x36c004c0e105a2)) (q (w 0xd8c1e48bfa8137 0x3de48a881081c3 0x2b220bec5251319 0x75c50041cb87ce) (w 0x986112862683e7 0x2e2a131c0c914e5 0xc9c0d7426789ce 0x9b60578850835f))) (q (q (w 0x1a32144c24b1615 0x138434e432789be 0xf1e270853286c7 0x14da24bc4e10a69) (w 0x242c4f344dd89c2 0x14ce168878689c3 0x118229acb4305f9 0x5e400d446191de)) (q (w 0x8c616582308037 0x1b8229bc41307f9 0x86c5ad453b8a4a 0x15b63608c508a8f) (w 0x1a82070c0e10929 0x8540fe45d98a2e 0x18b61b2857c8c4f 0x203233ac32314a1)))) (q (q (q (w 0x1c6a346c71b0202 0x1284266469d82d6 0x20ac12286de8d97 0x1ba607c814e8db3) (w 0x1e3a376c07f046d 0x18ac45682ed136a 0x1c060cc8bc88dff 0xcd619a825106a9)) (q (w 0x262a167c2cf0e01 0xccc5814787937a 0x2196037815490a3 0x21d639e89510e35) (w 0x21e604f805d02e1 0x220e1148c03045d 0x25de250896b176d 0x265617e832d16b1))) (q (q (w 0x22ec4dac4210811 0xf2424c849508d2 0x7bc5ac49bd8102 0x4c4de4995932a) (w 0xbec1428180937b 0x18641a649e585fa 0x279e0b386de8c33 0x121c242844d0775)) (q (w 0x121e61887c88777 0x1f1a4f4c4b90925 0x12263e887c90912 0x228e27784f11145) (w 0x2792354c6a91565 0x9cc343495792ae 0x28060fa830093cb 0x1242528c507144d))))) (q (q (q (q (w 0xd842354a73878a 0x90c23d436186ca 0x29cc4a3447b90ee 0x29f6121856294e7) (w 0xc02540cb2b1255 0x3fc2e64aa7956e 0x24a42bf40fb81f6 0x195a07fc5af03aa)) (q (w 0x11aa494c121024a 0x1fbc1be439b8736 0x5c5344ac9903e 0x30a565c36706ca) (w 0x7e40c040ab8156 0x20542b4865e95c7 0x197e41a86e7100e 0x2052354c6a915a1))) (q (q (w 0x2bbe41a880715a2 0x203a578cc130f21 0x2bbc24280f781ee 0x1812581c8bd11ae) (w 0x81427186650382 0x113421c8a191382 0x1816053834b0b76 0x19b4332c10b0909)) (q (w 0x29e2583c84f0cdb 0x120c33986431432 0x104c4504b098766 0x2c2658487d10dc2) (w 0x20a2541ca830f35 0x1aa2585c7a30b42 0xc4c5ce46a98216 0x2c461d98b0f8202)))) (q (q (q (w 0x1c1258dc1610985 0x144c26e82c908fa 0x1b241a78aef05d2 0xc1c1828643115a) (w 0x133445486830cf2 0x13763b8883508da 0x1f1c185896b18c1 0x1f4c20884d292d7)) (q (w 0x14ac50144d38c46 0x7043b4881d089a 0x285c48a8bb70b7a 0x1d52226c30b1382) (w 0x11343e989150a4a 0x2b441d9848309a6 0x1b2445686830c86 0x133433d88bd0cf2))) (q (q (w 0x1f2418580f6889b 0x134e0af86e081ef 0x1044466452b849e 0x1cba311c81101ee) (w 0x28643e487d11782 0x1a0c33c8643115a 0x213c39f46e1899a 0x13343418873089a)) (q (w 0x1d5456848cd8c46 0x1d5636488ad0766 0x21cc0b588650db9 0x3645334a038d06) (w 0x2cae2d0879a9643 0x632445c88b1365 0x1fec0af86db0482 0xdcc25f49b38fb2))))))) (q (q (q (q (q (q (w 0x15c44d94b3f86e2 0xac3fc84c30abe 0x302a4d9c7c70aaa 0x2fda584cb090482) (w 0x2c2440786dd03c2 0x57c4c080db0862 0x26cc59f84c30936 0x2c2618585550056)) (q (w 0x1a1c28a84d50905 0x22b431583b303c2 0x1fa40c644d58d92 0x22f42dd84e309aa) (w 0x15c450c86390c76 0x2ac42674b438616 0x314c558c41300e2 0x155401584c30936))) (q (q (w 0x2c243e487d10766 0x130c0b085511366 0x1b9c120865e9367 0x130c0af82e71602) (w 0x26cc2aa802b0fae 0x197e26181610aa2 0x19c44398c1510fd 0x26ce08586650ce6)) (q (w 0x2c0650b85df02f5 0x8ec24186390ce6 0x78426a85a1047a 0x1cfc39e818d0766) (w 0x26cc39c87310e6a 0x15544c0802b0862 0x2cfc2af85710936 0x22220c6c30b0cbe)))) (q (q (q (w 0x114c357829d052e 0x133c26685bb081e 0xa5e18586830d8e 0x168414b86431601) (w 0x1ec47e823d0476 0xf642aa802b03c2 0x1a844068763097e 0x202439b880f0ff2)) (q (w 0x126c185818d0fba 0x281a0c6c65f0ae2 0xa5e3398873178a 0x1cbc3e8810b15a2) (w 0x126c0c687c90f8e 0x18ac445418d8cbe 0x26ba229c6390c76 0x632444c413114a))) (q (q (w 0x1b44332418d8aa2 0x26c54646d18216 0x197c2aa802b1117 0x26c3cc49b3831a) (w 0x1ffc2aa802b0b42 0x19b63368bc49603 0x15544c0802b0862 0x26cc59f849b1602)) (q (w 0x141400549b3831a 0x288c570802b066a 0x2034595809b05a2 0x636261818d1366) (w 0x2054085829715dd 0xa5e24d88070e8a 0xa5a4d9c505144d 0x6360c6865f0aa2))))) (q (q (q (q (w 0xa3214bc67b1309 0x222436f465f888a 0x23d436b4a2782d6 0x90c50c4b018fa6) (w 0xbbc30282ec9613 0x1a0c33d85df1606 0x18164c28897130a 0x112c206840f0cc5)) (q (w 0x2d3e2fd884e9697 0x2d663a08b579822 0x1cfc08584530c09 0x15c43b288310fa2) (w 0x18161858a7888a7 0x28623b2c0af0d6d 0x57c580815f110a 0x120c1d98b0b0ab2))) (q (q (w 0x1b1432188ad113a 0x16142dd86c70d7a 0x63449584310936 0x260422d84bf06f2) (w 0x130c59f80db14f6 0x1cd2302c0db0c0a 0x2d62442c7c716ae 0x159a229c453145a)) (q (w 0xac441824309e2 0x1d042ac81db0822 0x15dc33285210e7a 0x23c44c0849b0862) (w 0xfcc1f38621115a 0x12fc36386bd0d86 0x2cfc2c284630b76 0x634302888508a6)))) (q (q (q (w 0x162449544538936 0x63459f84530d87 0x24ae44e898488a7 0x1614516cb2d0b75) (w 0x114c3e986c30936 0x6343028885167e 0x10c451b866488a7 0x1f4c59f89810936)) (q (w 0x114c185872f031a 0x2c6c229c605110a 0x22164598bbe8c0b 0x2b0c3a04b018bf6) (w 0x15fc16c865e9587 0x2c6e49b85af0afa 0x1b6c555827111e9 0x2cf236dc8030e3a))) (q (q (w 0x2cf63a084111586 0x26bc2db853b0dc5 0x19cc45688730d7a 0x1b6c59e810b0cca) (w 0x26c53d453b82d6 0x1b6c336888a8db7 0x10c429d85590056 0x14ee36185851302)) (q (w 0x289c44485a10da5 0x14ea336c16b0216 0x126c30284c3167e 0x2262229c453031a) (w 0x2cfc20886c30b0a 0x1fe424d87c90616 0x14ee0c684531022 0x180a302c5590055)))))) (q (q (q (q (q (w 0x1b7434186db80de 0x5840b584cf0e6e 0x1fe420884c30936 0x14ec0c684531022) (w 0x14ee4c1899a88a7 0x222e41780db151d 0x10c444589890e89 0x126c59f89810822)) (q (w 0x114c41c8807102a 0x42c4fc418d831a 0x2eda229c7450822 0x25544cd488b8d7a) (w 0x1cd460889689133 0x15fc2ef89e492ab 0x15542c286830056 0x25a618589eb099a))) (q (q (w 0x25ae3e3880112d6 0x134a26ac4d512b5 0xc2c26a8b430482 0x36c3c944d38abe) (w 0x134c26ac7cf0b42 0x1a844b585550056 0x22a4295883089a7 0x15c424d830b089a)) (q (w 0x11343e8452b88da 0x130c2b884d30a56 0x63423686a112d6 0x25a4311444d8936) (w 0x25ac22687c9101e 0x1a840c6846d0936 0x1fe44aa87c6889b 0x10c44ec873e89a7)))) (q (q (q (w 0x1694015857d178a 0x21cc456856f0aaa 0x1b8434186790472 0x126c23684d3099a) (w 0x1f244b4880e8a57 0x113426988cd0a56 0x11b42b8849b0d42 0x117c25f83f307da)) (q (w 0xacc0bd444d831a 0x90c302452b85d6 0x14ac0bc83c70c47 0x27042de81c10422) (w 0x190c2ef88bd142e 0x27ac341867b09c6 0xc2c28584cd1152 0x1354236849b078f))) (q (q (w 0x12fc22683d90ae2 0xf1a26ac18d08be 0xf1e24d846d07b2 0x1f243978bc50c09) (w 0x13343418873078e 0x126c22684d509a6 0x117c25f846d0ae2 0x24cc39a43c7831a)) (q (w 0x1b32226c46d0936 0x234c1d9887f0a6e 0x1a0c33c8b0b10e6 0xac266809b0916) (w 0x134e24d816b0aaa 0x19e433d875512f9 0x29fc20885250992 0x52447644d59616))))) (q (q (q (q (w 0x2462295c335184a 0x23b450489450472 0x132433e88f10292 0xcd42a0852b0822) (w 0xac168849b005e 0x113426984d50012 0x130c236849b02c2 0x1cdc50184cc889b)) (q (w 0x126c22687f902c2 0xf1c0c684c308da 0x1fe42088810889b 0x1356004860489a7) (w 0x126c53d866d1519 0x130c0b084d51506 0x25321e3c3c7089a 0x16942b7444d8766))) (q (q (w 0x137435082390afa 0xecc24184310abe 0x22b440a8807106a 0x126c23684cd0cf2) (w 0x39c227843889bb 0x17543d48667058a 0x252c421801f01b6 0x120c3a284dd1072)) (q (w 0xecc087810b021a 0x1dc42b8883515de 0x17bc40a88070fea 0x19e445688d30d06) (w 0x11b423e8705099a 0x36c229410d8936 0x1ea440a85511072 0x20bc24d88070b42)))) (q (q (q (w 0xf641f987d7021a 0x209c422845f097e 0x1d12086c3c7031a 0xecc24d81611132) (w 0x11b44038815106a 0x58426a8a8e821f 0x130c086810f105e 0x1cd2086c18d078e)) (q (w 0x2e72087c7f9160e 0x1c5a0c6c1010612 0x160a1e3c7f9175e 0x28ba21cca69015e) (w 0x111435b444f86e2 0xb9c350870b0afe 0x4342c585ab0c1a 0xb9428b82aa88a7))) (q (q (w 0x1b0a155c0db0546 0x13762c5844f0aa2 0x1812155c0c90555 0x1cbc3a085179812) (w 0x43e1618b07021e 0x1fe43e485171021 0x140c15582c3021e 0x1c2c21884dd13ba)) (q (w 0x1624306849b08a6 0x4342c585ab03aa 0x2c7c4e586a0821f 0x18340ea8b1b05b2) (w 0x434173810f0b16 0x29ec4ed857c821f 0xf1a155c6a11616 0x10c43c78483014a)))))))))) (q (q (q (w 0x19e445686a10afa 0x43c2c5846d099a 0x1bfa052c49b021a 0x36c5b743c78202) (w 0x21cc17385550056 0x190c1a582c50f36 0x126c23684cd0d06 0x162c22f88f90606)) (q (w 0x43c23e86f9021a 0xb0c4b944538f92 0x133434186430696 0xc0c236849b0f92) (w 0x4342c5845f11f2 0x25ca26ec10f014a 0x30f419b800b05be 0x23e405284dd0496))) (w 0x4342c5810f08be 0x14b 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,31738066279019207557824551),(2,1683603422718953213516427619811334),(4,106115154296879),(5,981883686357368922),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,3033037474736217297269997036726999103628779534),(14,411078048925814595148352666896638757109794),(17,109962371203209),(21,1425454),(22,381132868086438622484051445136945460682762),(23,1859759),(25,131955422773392),(31,747805852612901954708832616486),(32,827043686533867342118183862342),(34,774704907479539853),(51,1135041812513890484),(67,936862535503716487),(68,932325396946477102),(77,12953509935),(82,601709589407585047968801325115),(84,15532527832722422530067),(85,954879131560116373),(89,846779546028318867),(90,133055739748507),(92,85837127803408787347546131),(101,76171255940819490929303732),(112,544759813611972031365770264710),(116,873791246241448070),(122,123615100178952994481725446),(123,7707909931336695836263705259753531),(125,117570471193471488559898630),(126,1139544311555645623),(127,73753441132044478427087000),(134,76171292748756839090896955),(135,73450397984372781833797691),(136,57491443542417847953778846112267059206),(138,13577366650333239771215),(145,94904624852840169098043423),(151,73146875104243433854058664),(152,981871590655615111),(153,4422065477593258662771390460035211),(154,878304192523108507),(167,32342123342444148541308942),(189,52174511276858908223245567086349860904),(190,4612194984014522048541),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(198,27808651491859996669722653),(199,14905419600110310195234),(200,1094477526070542490),(201,873793445264703622),(202,873797843311214726),(209,828762948831117480),(213,2089335797133173826439968242941962),(214,10846928735012546469894),(215,102816485187731),(219,1288149350664855583),(220,55012618834602977764950150),(223,197919140020263),(227,833262149740863630),(228,508963938672173104),(229,128657693171867),(234,16376332457),(242,163425616307353245215308726278),(243,2150183021712667094620374800023562),(244,15053106169082238533698),(249,128103306305670),(253,9335047902930104828061),(254,1053937981860438154),(255,1053944578930204810),(256,1053944579064422538),(260,1139516821147680944),(263,25942769225122153660684405521167855167062856146970),(275,16912449651),(280,7121285486199667286183),(291,16617053857906804223007045228454756369),(293,16980517057),(304,1080969473349263407),(305,10671439896),(307,133606300934298),(310,12617998483),(311,1080969475564880016),(312,106695673137442950270910544),(316,4317051569788667977746),(317,11289920815357093109778),(320,1657518184503017545),(324,1090003613928317097),(326,837769598330101906),(327,73147133372170714242826386),(328,846779546699489450),(330,111230178284951948858630252),(331,228706002632783),(333,1360181098931675150),(336,63140865383266934065693321275441217602),(337,1139544312159944886),(341,856728260626651218007410049115),(348,465521978879489530049099808910),(359,8929093428670369226921),(363,9334921798841869369497),(366,1026940025743884441),(369,16174620825),(403,31738066224962816010682402),(410,869295894897729693),(432,1769667),(433,277331515939597768003812868140),(436,14499591248083033849922),(442,1135040163179331785),(450,1468229558448218118),(454,113263121064070),(461,118761350373577),(476,12175256455500821782538),(477,470970237928200221631537325737655631298570),(478,193521630511183),(483,1022612225890252600466699935773),(487,1053962173398221003),(488,981897982156300426),(489,8634062630277010899082),(490,1053962173263995018),(491,1053962173398212746),(496,562998336295469085),(500,9335147001365508333762),(506,8154384215269987958920),(512,12322780866295170981919),(514,111527207249060129654824974),(515,1089984369185931345),(524,123314123327853821482778641),(527,8412670175645416308881),(533,279805884750195533073965260814),(534,76473265980763713637466300),(535,10604142622),(537,1094478076094881946),(540,1094498968359354550),(547,1094498968963309715),(548,1089990970819895442),(550,109412398870107956041179215),(551,121510666248348),(553,40380188979916691114264751798640918587),(554,6715317473095985897526),(556,133605831155925),(560,9298249016213182513319),(569,30226429389155004641198104),(571,3481903),(573,4169256925423617753102),(579,981890282352779328),(580,856725237389638869256136818714),(581,927828394320977935),(587,307042076882487431396084695084),(599,2515266406971510306941989988876316),(601,8412710713539151020189),(609,138553297944732),(610,3023201),(613,12215058456),(617,1080983771161509969),(618,129205569773726),(619,3948017612972643278879),(620,8043708243428416012319),(621,1982691),(624,8412701696994047139994),(640,1621353597059530792),(644,131957033337000),(662,86446239810705911779287071),(665,9298249011815740006580),(666,66800641758581733673123996),(667,1504245711217238030),(668,37783101309060160976257103),(669,3394610781114079862815),(672,133605830877365),(675,1067478468093370536),(676,1135039063399416012),(677,1135039063399415980),(678,9335151511563211866284),(679,1135039063399170220),(688,309519165923802810023793877039),(692,9298212957725321977899),(693,130307765969102),(694,76472970675220451356410024),(700,7490215850328657715346),(708,1876184),(717,1026940026280878283),(721,224308023312438),(736,80273610948663),(739,1139544312495145137),(742,14351864145614343323654),(743,37783101309053563100954672),(744,4612208495362153349176),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,1941731),(749,3023169),(750,3514655),(751,3547451),(752,37782916774058281973399612),(753,3318025),(754,3350797),(755,3481873),(756,13614057440757258764296),(757,14647165183078376472610),(758,3449113),(759,3547417),(760,13087326310),(761,3416349),(762,3514653),(763,3547421),(764,3023135),(768,16376070297),(769,29058392078),(770,1925166),(771,3187015),(772,133605830877331),(773,11031603344631304355874),(774,139104530137272),(775,14647165200672710262850),(777,3318091),(778,76171255886792789954470087),(779,1089970077414260850),(780,2398346971951317467174),(782,14765744323),(784,3547439),(785,129200200097841),(787,1053939631262097546),(788,3383607),(789,3383611),(790,134156727894211),(792,3121467),(793,2515266397298923014271456770277404),(794,3350845),(795,80273610948675),(801,3547457),(802,14942313105852063088706),(803,2028448957264014187361744988487686),(804,80273610948709),(805,711649014735487006),(806,80273610948710),(807,15052993570294320398402),(808,1089951383434608754),(809,252561531298705554139634548742),(810,3187019),(811,1080944184179867760),(812,34156139369251542462447686),(814,3481935),(815,8966067981611013931187),(817,34458075586179676921987090),(818,12765561280206010277919),(820,14020354227077420752956),(821,190769629986872),(824,3514715),(826,986394433816969373),(827,702641815480746012),(831,1099011914909311159),(832,1053922586415644778),(834,3383655),(835,11585037196439035723823),(838,981870487519322139),(839,34156139382775536758947882),(840,3416427),(841,76473524271214491197866171),(846,106112603701276),(847,9335133493863080435884),(848,1917155),(851,508966138500808783),(852,264946977058590268120166260767),(855,35365286459720864111280180),(856,1099011913835569335),(857,4611951758295274070030),(858,209463072481311),(860,2974049),(861,37783211994004011390222362),(863,1103450635431010392),(864,1026919683100868776),(865,134156526485704),(868,3383659),(869,193522435842136),(871,1441187618846343197),(872,27808651527886044909617183),(876,1080943082251624495),(877,238049569267729),(884,32342123342444148541333518),(886,6494042137350181625995),(890,869297544030929050),(893,139104530219192),(896,8929061902373466005673),(900,8633923006042299809964),(901,1049457474527674562),(906,8633918497494601515146),(910,8855491110951476633678),(915,7708172360418669915138071471022162),(916,851282596369686674),(931,869297544769175725),(933,819735405792378934),(935,837749804301860922),(937,864771402066083904),(939,4169450593402942357552),(940,927821796849270862),(942,981864992377716826),(943,190767348006926),(945,133605831188693),(946,12483764403),(947,133605831123122),(949,2951834876848101343246),(951,2914918868503522131982),(953,1135006073687965820),(955,1094495120471482569),(956,8412701700842472407194),(958,139102717935797),(959,1139544311153000629),(961,1089990971155439762),(962,127557845917865),(963,828762948696940718),(964,508966137426739217),(965,508963938403745840),(1008,1292583126337929242),(1009,9335151511563212128460),(1054,133605361385670),(1055,13429788191944845393964),(1056,864786795631353905),(1057,1504264403250921542),(1058,1026942225639678146),(1059,3383583),(1060,2629919),(1061,21542199322),(1062,8965959894120512471208),(1063,157236270161951),(1064,1139516820879220912),(1065,157784281120816),(1066,123617277192009961460531234),(1067,3383599),(1068,981886980193509403),(1069,23689682970),(1070,23689682958),(1071,508955141706473503),(1072,396360749754302478),(1073,131951059845201),(1074,157235464626193),(1075,18112759891526742782501747786997104674),(1076,48383880585242),(1077,139104530301148),(1078,133605428519114),(1079,837771247731761298),(1080,1661890389269217327),(1081,3547423),(1082,1288116365316374587),(1083,1441214007528063023),(1084,4219216619733198953004432920502408),(1085,211692274780987406),(1086,193521630511121),(1087,1288079525166702606),(1088,8965991420966902775942),(1089,747778050492341194612722188326),(1090,126039482375444899532595231),(1091,2398346977998698528794),(1092,414374598507970577),(1093,1855551773738754108),(1094,216198623187427342),(1095,15570763929),(1096,292766964349394958),(1097,851266649557827642),(1098,8855364976074834567182),(1099,3121505),(1100,3394610785512126373919),(1101,76168193357941247314985006),(1102,3514721),(1103,2892097),(1104,4612095889978306289712),(1105,31738103154494604124217358),(1106,19260997712),(1107,3121473),(1108,414379548592275504),(1109,14161338506),(1110,3383643),(1111,2892123),(1112,6973711533054328791094),(1113,3416379),(1114,2580767),(1115,1134987379708313724),(1116,16980418780),(1117,9335079443522806939842),(1118,3416445),(1119,1094493469056270503),(1120,14315123807345938333762),(1121,133606032556210),(1122,16980418748),(1123,16309330098),(1124,1139516821147631770),(1125,1589797059895279630),(1127,139104530219186),(1128,2398346971951317434382),(1129,3383631),(1130,508955141706694670),(1131,3416411),(1132,139104530268376),(1133,2744607),(1134,990912328639307915),(1135,1134992872366907451),(1136,837755299443515453),(1137,292764765326139406),(1138,1026942225639629000),(1139,16309330130),(1140,95668787273862),(1141,837756402579324955),(1142,106115489980585),(1143,1876152),(1144,3481969),(1145,94905289007684416478355482),(1146,1585335795895197713),(1147,37783101295536166142435376),(1148,9335151499467107565724),(1149,11142315338119445266446),(1150,2398346971951317467150),(1151,175934544551992),(1152,990912328639144095),(1153,1715904447336824858),(1154,76472970792326687528386754),(1155,3481963),(1156,1085473625686335657),(1157,14698438810),(1158,117570471193471488694116358),(1159,1139544860908855483),(1160,1103501219409182857),(1161,124806113878154),(1162,14020088508102268911676),(1163,133605361270938),(1164,13577366650333239574576),(1165,7084252354570109820987),(1166,14094508216),(1167,8892199941072705929384),(1168,104576695564619044209549341),(1169,7084387452663326171179),(1170,76171255940842582821208264),(1171,14497022057),(1172,8855279415932480438384),(1173,235852828213327),(1174,1094498968963555482),(1175,16376209577),(1176,11806425149669825175577),(1178,50583440711706),(1179,134154915684535),(1180,120410617782426),(1181,1094498968359362743),(1182,414381198463688735),(1183,2213875024314985824270),(1184,1914091971287842864),(1185,1292566082363932698),(1187,8634067138824709456076),(1188,1441220604597829661),(1190,13356005721448725102666),(1191,3948013102772724670478),(1192,157234122448925),(1193,1558314196654440474),(1195,58639839069354977142194310),(1196,1657386792527913033),(1197,27649605720),(1198,1589814654229102662),(1199,396360752975921222),(1200,1094478076094898330),(1201,1657386792527921231),(1202,1982646),(1203,8966176068551893532811),(1206,1094498968829124791),(1207,414381199403401290),(1208,819742003801768075),(1209,139104530284728),(1210,37782916774043986845720624),(1211,563013731203350588),(1212,37783101309046965024546833),(1213,14497235079),(1215,76473524235172498428592285),(1216,972892982059008194),(1218,193521630543951),(1219,13577312604387052888111),(1221,828762948696916136),(1222,563009332418404381),(1223,508963938672181296),(1224,4612194984016132931663),(1225,37783212016548400826384464),(1226,76472970648196653763477643),(1227,131957033336999),(1228,133604757135541),(1230,1058466873409683661),(1231,65288783224021183625658416),(1232,7489887051266875056198),(1233,414375151485403150),(1234,414374601393692689),(1235,986403780672577675),(1236,23624130640),(1237,123615100291544634567647238),(1238,1418702609883824188),(1239,1288072926217846801),(1240,139104328810709),(1241,132505648160937),(1242,7637861884154690543758),(1243,2951834876848101343249),(1244,1139540462862344379),(1245,9039931532844889342146),(1246,76472970792325035039269003),(1247,238048629981240),(1248,14020966716625669070901),(1249,157784281153592),(1250,292766964886265882),(1251,1139544860908806301),(1252,13318999627365622546498),(1253,1139544861915488429),(1254,2535581007851665260734022372622370),(1255,626470204061682465020520759490),(1256,117269494144196338226946082),(1257,114859759752443190873432123),(1258,10588994098295986184221),(1259,7383693401798483610300883088785451),(1260,12765628834750780817487),(1262,9335079443521531822237),(1263,1558361475721683018),(1264,14020088509751939129436),(1265,1089990971088339142),(1267,86321931272208),(1268,1139531116342124698),(1269,563013731270459452),(1270,21542699096),(1271,1094495119531548811),(1272,1058466873409495179),(1273,1139516821147566234),(1274,193522435817501),(1275,8929066404873044705419),(1276,50582903840794),(1277,1058449279075721355),(1278,1058452027854921882),(1279,1094477526137757862),(1280,842270998598467723),(1282,175934276116540),(1283,1974318),(1284,106115490046128),(1285,1139544862318362829),(1286,193530422558812),(1287,175934276116528),(1288,125358889861314),(1289,134156526223527),(1290,623994928667224796539515158696),(1291,1441220604597854264),(1292,1441220604597854256),(1293,105565398483100),(1294,9335133466374954197160),(1295,1139539913106481325),(1296,12323397934213797371978),(1297,133605159788725),(1298,134706416558269),(1300,1982519),(1301,1089990971088298185),(1302,4612208498112744513596),(1304,1558361475654434842),(1305,8892393620597372199057),(1306,123616834470152191827386402),(1307,190772851474511),(1308,4611978784841981575194),(1309,414381199000731722),(1310,8966176086144348250251),(1311,133605831123154),(1312,4612208486566060326968),(1313,8966176069101918019757),(1314,16309305557),(1315,122407096840658888262115334),(1316,1441187618846318617),(1317,122105197422654854925770786),(1318,102816485294234),(1319,1139540462862295197),(1320,118760746180777),(1321,5111617873819207994622944683147311),(1322,6899902026121131114550),(1323,1094478076094660755),(1324,128105319817350),(1325,601707171482019217629267410998),(1326,133605830910133),(1327,9298140900131283918875),(1328,9298023808193931870364),(1329,9298023808193931911324),(1330,842273747042099354),(1331,106664641511558),(1333,133605831172274),(1334,133605831172277),(1335,3367548648892260790728930442054176270729756678),(1336,8966135553747634798738),(1337,8634067138824709456011),(1338,1085473625619234989),(1339,1098997069019267224),(1340,12886392896),(1341,13825917006),(1342,13577312604388730609711),(1343,16107618416),(1344,76171255940842583156785352),(1345,14631223386),(1346,1876150),(1347,134156727894235),(1348,7600896314770914394139),(1349,8855274911783164182555),(1350,12215107614),(1352,16912924796),(1353,1504264403250921486),(1354,7600923336362504347663),(1355,8412584591307564245127),(1356,73147133340642768407642226),(1357,564559297937638673671957897362),(1358,579413066993516285054074077322),(1359,837768498281513018),(1360,986391134678106271),(1361,846779545692659851),(1362,133055538389193),(1363,8080516175283382116506),(1364,864790096045736000),(1365,131955220938833),(1366,138548934844507),(1367,1099011912761753775),(1368,414374601393823761),(1369,12322906976431257542726),(1370,12322906976431257542670),(1371,986391134476787871),(1372,986391685037899935),(1373,138553096110173),(1374,1974499),(1375,139104530301116),(1376,7195099482442733838508),(1377,8855491084563197567006),(1378,7969939295830436675730),(1379,139104060137653),(1380,1080980472493310064),(1381,133603750527158),(1382,16241639454),(1383,8043492043707663343646),(1384,12765628834750780792858),(1385,990912328639144093),(1386,73148055839995284340457672),(1387,227055258525727),(1388,1135026963468754974),(1389,11843949209388933840944),(1390,869297544702066861),(1391,128106997809320),(1392,127557845917879),(1393,8670843515787013144710),(1394,128107131822248),(1395,9298212923638247186507),(1396,1103483076057931942),(1397,1139516820946280621),(1398,8929061902373466046630),(1400,12483739706),(1401,1099010265037865128),(1402,7158183480145334190214),(1403,1135022565288525917),(1404,1080977172481056822),(1405,7600878300365559554063),(1406,4612208486566060294173),(1407,7121262955002826727478),(1408,86749393237969451354644511),(1409,69291121041790809157195973726378098714),(1410,4929100957977402469016370397888576),(1411,414381199000559647),(1412,11806479219254303875119),(1413,15704965226),(1414,127556033904821),(1415,37782326473734976247775261),(1416,309517351981630540618521722909),(1417,13355924648408021327914),(1418,16107069552),(1419,16242311280),(1420,1139543211641249949),(1422,1139544312495145127),(1423,124806650757288),(1424,106664641683594),(1425,8412526040113757872262),(1426,869297544769167533),(1427,1135041812513841332),(1428,65893947393870761792094364),(1429,119858982084698),(1430,209464549146703),(1431,133605361385607),(1432,4612194984015327518780),(1433,1058466323049701515),(1434,68915671624569631903293594),(1435,1090000867967975594),(1436,68915893003520062491336849),(1437,1094478076094898346),(1439,138553297944777),(1440,1094477526137757831),(1442,14027399352),(1443,76170296584027418222059699),(1444,100615917387800),(1445,34458075608697675394441234),(1446,1103501214106746940),(1447,228704525967391),(1448,842273747646005278),(1449,1135040162575089844),(1450,124806986391724),(1453,1026919682631098536),(1454,927840490828922958),(1455,927841584031326247),(1456,1491059),(1457,819735405792378983),(1458,100065357152390),(1459,1597622),(1460,80273610948723),(1461,133050705985670),(1462,14630674522),(1464,12483190842),(1465,139104530268344),(1466,1139544861982597307),(1468,15704416362),(1469,16242262122),(1470,8633913996085943459883),(1472,6862891406993494630427),(1473,27505239328232134907518990),(1474,98967590600806),(1478,133605361328329),(1479,508957340729729055),(1480,1441214007528095791),(1481,1441187618913443865),(1482,106115154460838),(1483,355810761995763743),(1484,157235464757279),(1485,292764765259030545),(1486,27808651491857247890653210),(1487,14942425704639981224002),(1488,226506979377231),(1489,133605159870645),(1490,28789956634),(1492,562999986569568287),(1494,103916131229862),(1495,1558295504352665629),(1496,11584825526706189361181),(1497,139104530170044),(1498,10588723865274370416666),(1499,1711436585662898236),(1500,122406174417886809864421391),(1501,950361788171845811),(1502,1292559484488859662),(1505,176477723648031),(1506,10551947481162623344671),(1507,1032515441575152628214060523546),(1509,13577312604388663779376),(1510,11142306355109513519118),(1512,68915671624569631903293579),(1513,76169411027718040785748122),(1514,27650629724),(1515,977331701036843056),(1517,292766964282286097),(1518,7600761188634916823101),(1519,50033684897821),(1520,1002758937318736161087940681743),(1521,121508585685149),(1524,1000285777286411091199117246489),(1525,564566551271195428713596698780),(1526,4169378540206950940719),(1527,626470506071704371203474423965),(1528,8892357563211104788625),(1530,15369650290),(1531,2914878330610391531537),(1532,1089951383434608743),(1533,7158165463545855164550),(1535,4169450600000951689263),(1536,508966138500841551),(1539,4169432585602442207279),(1540,4169378535259148582959),(1541,12214992912),(1542,12885426231),(1543,37782879876059934434238478),(1546,129357461045743320324849679),(1547,235851351547935),(1548,8080601748622762098766),(1549,8707655931444491026493),(1550,6863008500583537827867),(1552,2914842299064660647967),(1553,1139544312159510685),(1554,1080962878159519856),(1555,1135035763588415581),(1556,9003105606937009922230),(1557,8597209675625615868073),(1558,76472970657206052846985384),(1559,133606233538741),(1561,1026919682966642856),(1562,1288061931101593614),(1563,3948013102773798428701),(1565,409871548636438542),(1566,9335151511563211907253),(1567,1072128615400135867292757213198),(1568,1094498966950027442),(1569,8855491099955487432747),(1571,7600896314764337471503),(1573,16242032718),(1574,12885844032),(1575,139102717927605),(1578,1135020366264770638),(1579,157233317142545),(1580,238049569398815),(1582,5679728347962234942316563449118726),(1583,8929075414271926919334),(1584,940910601039015841510602686524),(1585,32342160285471891861487630),(1587,106113409007632),(1589,76473524235190090077667496),(1592,4612194975218361819167),(1593,133605428519066),(1594,873798944634847370),(1595,131957100494895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce4241866b0f99 0x10c416183b30606 0x239c477881b118a 0x2944ee880b0ffa) (w 0x43c23c810d0936 0x1c445f6871e814b 0x19e42ac802b078e 0x162c2368551099a)) (q (w 0x168438643378606 0x256c1e3871b0136 0x162c23683370c0a 0x188c40843378606) (w 0x11b43e484531152 0x117c47c83370606 0x126c08680a50b16 0x3ec09d4453821e))) (q (q (w 0x17ac02080bf0706 0x20fc34c869b0caa 0x13ec4b181c90422 0x2dcc2fb88d311e2) (w 0xb7c34186790cfa 0x2c20889850376 0x92c4e583331022 0x1be438c880d08a6)) (q (w 0x1f74404875b0ff2 0x23e41ec8303066e 0x117c2da849b0982 0x43c23e810d0b16) (w 0x1f32020c0a50a16 0xc0c19c802b17da 0x15444628ac90ab2 0x29402084bd13ba)))) (q (q (q (w 0x43c236845f08f2 0x12fa020c49b021a 0x15f42c5836d06de 0x104052c36706ca) (w 0x3ee5ee88068083 0x15ba086c0f902a1 0x229c5c8410f83e6 0x1b7c0d486d28423)) (q (w 0xcde1d98ab085bf 0x1ec43dd802b0daa 0xdb61d989a48673 0x12229c9c113a1) (w 0x120c568803d00d6 0x19e446988ad07fa 0x1b341d98413099e 0x1639f87310e4a))) (q (q (w 0x1f1c3e883370dad 0x1376440871480d7 0x120c1fe8b4b0999 0x211c46b865d0cf2) (w 0x60228bc5fb0bfe 0x2cec4b08053022e 0x126c0af8338822f 0x41428b8b988673)) (q (w 0xce43968c4718c6 0x1eec3da802b0766 0x1042b8849b0f62 0x2eda19cc5550986) (w 0x15ec2c282fb0606 0x1af4548898101fe 0x120c4b788ad08da 0xbee3508b0b0766))))) (q (q (q (q (w 0xd3c55882c50da5 0x2c2c26586430766 0x8e45f884cd0d06 0x15f423685a50ade) (w 0xbec21889810b06 0x1aa17dc6a114ba 0xac53d82fb02be 0xde459f85550936)) (q (w 0x1d8c25f83f307da 0x130c089815d0d42 0x19ca035c0db0672 0x576546848318b2) (w 0x21cc24581550009 0x13342b7868317e2 0x160c2be846d0b4a 0xecc0ae84311302))) (q (q (w 0xac53d86a11616 0x4dc020849b000b 0xfb41bc8b3f14ba 0x130c19c84bf07e6) (w 0x155403586a10ec6 0xcac008871480d7 0x26cc06e8117028a 0x1ac143893b08ca)) (q (w 0xce452e84bf06f2 0x1a843b184c30aaa 0xbe410a856e80d7 0x2c426832b0b4e) (w 0x24ec33f84651366 0x15542d0879b050e 0x297425f83ed07e6 0x1d8c03587b3101a)))) (q (q (q (w 0x2e26180410d42 0x1ae015809b15e1 0x4dc24d81610009 0xfb41bc8b3f14ba) (w 0x1d8c03584bf07e6 0x130c02085550d42 0x242448f40058016 0x15540358323000a)) (q (w 0x1600584c30082 0x15543c0809b1655 0x160058005101a 0x24c2005c92b0d29) (w 0x200c3cc86f713da 0x84448a406b8f8e 0x84c15a801c826f 0x2ffc5c884df0532))) (q (q (w 0x5dc12181c91812 0x210c279844c82bb 0x261433c88d30d92 0x1ec43dd83b30936) (w 0x8463dc87c10f7a 0x60217dc8810601 0x15ec361433983ea 0x19e41de44df9302)) (q (w 0xaae23682ab115a 0xaac2c28b2d0b6d 0x2c2c5488a7f0a4a 0x120c51b8a7e8557) (w 0x26042188b0b0766 0x1453d8b3f0556 0xce418042ab8936 0xa1c06e8117028a)))))) (q (q (q (q (q (w 0xaac1438be2822f 0x10426180050422 0x2cac30481168423 0x8443d9880d0986) (w 0x1f2208bc6a10082 0x14943fc849b17fe 0x2e3c39b42ab902a 0x45c3c082ab02c2)) (q (w 0x8443fc880f1022 0x16261849b000a 0x45e22d845f1301 0x8463cc89850f49) (w 0xaae1bc837b097d 0x117e22d84630d61 0x145e1438be30985 0x1c9a295c04115e1))) (q (q (w 0x220a2d2c8d7117a 0x84453f85a102ba 0x169431d861b0cf6 0x36453c8a7b1522) (w 0x7c45ad81810376 0x15dc29081db03f2 0x10c422285850b1e 0x5764c086c309be)) (q (w 0x44e089814905f9 0x3640c0814904d9 0x20ac0d487a483e3 0x44c0fc81f08353) (w 0x29fc5c78a8c8227 0x11f4035811303e3 0xac24d815d08da 0x26042bb86c28227)))) (q (q (q (w 0x846495861e82bb 0x44a26fc2c51811 0xfcc15584c30aa2 0x12fc295855907ce) (w 0x44e0028b3f022e 0x154401581f114f5 0x126c089855902c2 0x1b0a089c0050986)) (q (w 0x2cfc25f8a1108c6 0x154400241f18556 0x76c108822a8557 0x57406d8521188e) (w 0xac12187b10936 0xfa108c7bd0ab2 0xb2416384f10c16 0x30240e486210a5e))) (q (q (w 0x1324378868317fe 0x90c108846d08fa 0x142c24d85590056 0x1eac3dc87b50e9a) (w 0xf9c3d887bd0822 0x1f0415581f107e6 0x44c0028b3f0082 0x3745718520807f)) (q (w 0x6420aec15d01aa 0x25b428f8b3b028a 0xfcc59f84c302ba 0x117c25f855107ce) (w 0xfe01f80050226 0xfc0a2c09b0c09 0x2a0c002c0050226 0x1402087b30a2e))))) (q (q (q (q (w 0xfe16289be800b 0x44e037824f11c5 0x1cfa0aec5ed0c79 0x7342e341f1959e) (w 0x15f423286c2839b 0x113c2c585550d42 0x119407f4211800a 0x142c58abd0afa)) (q (w 0x23e2108c2110aba 0x1a8408b88cf185a 0x113c002858b0a56 0x117e58f8c6a8557) (w 0x18340ea82db0555 0x162c108847d0b12 0x7243e94211800a 0x11b403582611152))) (q (q (w 0x56404182fa80d7 0x1ac03ec3f500fa 0x1ae24d84fb03ae 0x2dcc0e9807d02e9) (w 0x15440e6851f00d6 0x130418185590056 0xcb458f81d508fa 0x113c08b88f90652)) (q (w 0x162c10882a30a56 0x75423e8171000a 0x23e4194832d163e 0x162c295844f022e) (w 0x1ae00282110546 0xfcc508844f0d85 0x92c1928b75118a 0x142c5852b00d6)))) (q (q (q (w 0x1a8407580fe80d7 0xcbc4628a1112fe 0x50c17f407d8b16 0x14fc28d8b1f0506) (w 0x12f4497807d0546 0xcbc46289dd0b16 0xb642a381fa80fb 0x27744bf892f00fa)) (q (w 0x12ec1978693118a 0x14ac2c5806b097a 0x14c59d406b800a 0x21245c8407d92c2) (w 0x1cd4401808382a2 0xcb452140eb8f8e 0x566350860881ff 0x11b43218a050c19))) (q (q (w 0xc0c241896f0ce6 0x45c2be88f90862 0x162c24d844f0d42 0x1ecc3dd83b30f56) (w 0x5d602080050f62 0x183435082bb119d 0x1ac0ba84bd1422 0x5d602087b7000a)) (q (w 0x1ef4361824317ad 0x45c47c83030aa2 0x1eac2c5849b089e 0x5d42ac802b0082) (w 0x288c54f41d3800a 0x308c4ee8a11125e 0x74c3db858b097a 0x14035804102ea))))))) (q (q (q (q (q (q (w 0x2d54232860c8083 0x3f435886a101fe 0xbc37d40ff8b16 0x104168809b0056) (w 0x16002806b01fe 0x12020c58b0af9 0x45c56a4005814a 0x1e12035c0051302)) (q (w 0xd9c31640a58a0a 0x162c2a1837d01ff 0x2c3a08bc8b910d6 0x235c4904175894a) (w 0x7ee2c681d483a7 0x84638d83130f71 0x2e0209ac1351215 0x2232151c151109e))) (q (q (w 0x90c47142ab834a 0xb6e03d82431842 0xbee037824f1121 0xbfe23784710c9d) (w 0x118e1668ae90b5d 0x1f521f7c3ef0859 0x28a43d3809b0486 0x12ee06a8650885b)) (q (w 0x1e9c042c07f010a 0x7d438044bd9452 0x8c01c823705a6 0x3543288061013e) (w 0x12f406e8a290f4e 0x208c23e8a1108f2 0x8e51487a70fe6 0x7b425ec2bd046d)))) (q (q (q (w 0x28a43d382cd0c2e 0x282451284948a2f 0x27c43c804b008e 0xea44f180db019e) (w 0x1c2c284839d08ba 0x1fcc28b85b30b5e 0x8da1d4ca290f4e 0xb4c0d8870103ea)) (q (w 0xea651487a70752 0x19604f806502e1 0x1e9c06e83a90975 0x156c01180851452) (w 0x8e51487a70aaa 0x1592042c44b0cc5 0x19e435184cf07c6 0x33c3d343e3882e))) (q (q (w 0x26f441d444b9452 0x8a427888f70a37 0xf2420b805903b6 0x204c46085a300ba) (w 0x213c48689ab0e42 0x1fc4410882312a2 0x1b9403b80690eda 0x3c403d880500da)) (q (w 0x1e9c04d87d502a2 0x13d4288451f9452 0x8a44198527105a 0xbf2290c1db03f2) (w 0x1ab43218b910606 0x28a43d3809b0faa 0x149c2ab88328a57 0x105c290852b0aca))))) (q (q (q (q (w 0x138423489b48a43 0x1c8440983c9134e 0x193c2e680f5020a 0x147c3df85211182) (w 0x3540a8865101e2 0x208c42388570d92 0x1a43b687f11042 0x1b4372807300ee)) (q (w 0x1d0c03d880501ba 0x158a039ca290f4e 0xb240c78213124e 0x2e4432282c3058e) (w 0x18e435183e310ee 0x1f543b687f11042 0x3d651487a70136 0x3d4423807302a9))) (q (q (w 0x1d0c236844b0e06 0x16bc28189ba80e7 0x1ec1ff40f58b66 0x165c10186168a3f) (w 0x21542d785d71076 0xd3416182c70592 0x14863b68821069e 0x1ec295c5531009)) (q (w 0x1f5416188e30a5f 0x14fe51487a70136 0x21e2297c52f0e85 0x108c040861704ca) (w 0x3d41be870b0b32 0x18e4290864f07b2 0x208c2978155108e 0x1f543f888210fe6)))) (q (q (q (w 0x1e9c4d987430136 0x140c2d787031452 0x148420c44238b66 0x211c2f38639013a) (w 0x2e6c0aa80e30bfe 0x7cc21186e500da 0x354328853f0b66 0x1d0c04d87d501ba)) (q (w 0x33c381846d1366 0x28a43d38073106e 0x133a039c8210fe2 0x281a20cc40d093e) (w 0xb2442a442380e6 0x10442ad88048a43 0x219c2b2452f906e 0xb1c16488f107c6))) (q (q (w 0x238c44885ff108e 0x1fc4410853f82aa 0x1d0c21188370eda 0x1cc01584230a5e) (w 0x14bc06787028a5f 0x185a297ca290f4e 0x8cc5ca454795d6 0xac15682a71412)) (q (w 0x28a43d387d50136 0x15dc2a380668aef 0xac23c85090b5a 0x1f54168855f0136) (w 0x185a033ca290f4e 0xac57582090e02 0x151e51487a70136 0x151c593855b0e15)))))) (q (q (q (q (q (w 0xac3f980d51532 0x2b8449b82d10136 0x28222a3ca290f4e 0x151c23182ad0466) (w 0x1f5449b809b0056 0x5ba2a3ca290f4e 0x37453382f30dda 0xb04076832301b6)) (q (w 0x6c412b870111da 0x1fcc168854700ce 0x1e9c3ea809b0056 0x155441b40679452) (w 0x1f5404d802b00ce 0x108a033ca290f4e 0xe0423783db048e 0x14dc1ff84d1099e))) (q (q (w 0x17fc423865d0cf2 0x208406781550e06 0x28a43d3876d0fe2 0x91e3a1882d00ce) (w 0x19e404e80e309a1 0x211c12781130bce 0x1b9420388050bfe 0x1a403f808f02aa)) (q (w 0x1bc297409d80ce 0x38e3a18067049e 0x2d143bc83e50851 0x208c08588130046) (w 0x2194372886901e2 0x1044268868310e6 0x156c4028555106e 0x28a43d380db0e86)))) (q (q (q (w 0x44e53282368047 0x3c401187bf03ea 0x354328809d10d2 0x1d0c067870301ba) (w 0x104451487a701b6 0x155441b855b100a 0x7d409681128047 0x1b945a283a88227)) (q (w 0x44c38080e30a12 0x1c2c234845d13c6 0x11c423785b30b5e 0x156c402802308da) (w 0x1d0c3818651013a 0x36c06780dd01aa 0x20dc3f98a290f4e 0x236c54940238aaa))) (q (q (w 0x28a406d87a6813b 0xea606e84ba81c7 0x31721f2ca290f4e 0x174c2f184238142) (w 0x1e410984fd031e 0x15942b382990592 0xd341a7815510ca 0x190c43985ef11e2)) (q (w 0x21a426886830cfa 0xabc2d744298822 0x3c4390805d0296 0xd340a883030272) (w 0x94c32188730c2e 0x72437286ad0936 0x13ec0e8806f0ace 0x11bc23885b30a7e))))) (q (q (q (q (w 0x2084208842908da 0x8c11c876d0fe2 0xec40280670e86 0x156c1f280cf0e06) (w 0x20b451487a701c6 0x1bc14982468273 0x96c37284070c2e 0x4e441b825f04aa)) (q (w 0x1d0c011855b100a 0x2b6c1a7402381c6 0x7b4196829081c7 0x8c16982cd0c2e) (w 0x145a09cca290f4e 0x8e412786e500fe 0x155441b841101c6 0xb4c1f280670586))) (q (q (w 0x201451487a70046 0x30d43a140e38ab6 0x211c25e80690116 0xcf41a587210c72) (w 0x1efc0718303043a 0xb0c1f281ed0272 0x8c16982cd0c2e 0x38e0338a290f4e)) (q (w 0x26404b80db0a5d 0x179405f813f00b6 0x133c1ef82ff0d5e 0x17cc45e889d0b7a) (w 0x11bc520863b0c82 0xf84256894908e2 0x1e9c3f888210632 0x101a04bc0671452)))) (q (q (q (w 0x145a04cc0950ab6 0x185c04c86e504a6 0x1e9c01182d3059a 0x8740a540999452) (w 0xaf421d82370186 0x18c0f6800f08d6 0xdcc30a40bf823a 0x1641e480bf071a)) (q (w 0x126c2508813023a 0x208c26884cf08da 0x25c3908063000e 0x38c41d803b03da) (w 0xb0c16a87030406 0x8c16982cd0c2e 0x18e04c8a290f4e 0x8e43df83030571))) (q (q (w 0x190c1a78a170696 0x19c16180630d06 0x185c0f680e31076 0x1e9c01182d3059a) (w 0x22c0b940639452 0xb541a3806300fe 0x19c51487a70046 0x47c59a402387ca)) (q (w 0x36c471874280c7 0x25e0338a290f4e 0x1b404ccbbd02a9 0x38e06d8742817f) (w 0x102c291810f013d 0x13dc27a851f0a22 0x20dc2a8882d1066 0x8e4120842d0dca)))))))) (q (q (q (q (q (q (q (w 0x1a4423b865d0456 0x2e6443d85fb0bfe 0x8c3c6806700f6 0x12402780dd03b6) (w 0x28a43d3844b0752 0x184c52383b88093 0x144428a8213031e 0x291c4de8812821f)) (q (w 0x84c292818f1076 0xb2408784ed0ac6 0x5441a7834d0532 0x177431c86a307c6) (w 0x186c30f88570d22 0x1db43f888211046 0xea4029803b00ce 0x28a43d3844b0e06))) (q (q (w 0x1b942ab8833105a 0x10b404c8077017e 0x1244028553106e 0x43e011878d03b6) (w 0x1c843df89dd149d 0x204c55280f90216 0x148c292883b137a 0x155c41987f31046)) (q (w 0x5c209cc553106e 0xd3418185cb13ba 0x26f44238aa50c72 0x149409c883b02a2) (w 0x13d4278868f0a46 0x2fc372810f0452 0x20b44198837085a 0x12440285570aa6)))) (q (q (q (w 0x208c0a683a900a6 0xd1c51487a70fe6 0x76c011878d00ce 0x28a43d380e30896) (w 0x28a407187a68093 0x38e0de822880a7 0x1e34238846f00e5 0x3cc31940738046)) (q (w 0xa64537820705d2 0xd3c1a682291232 0x13fc321862111e2 0x1e2c341867d09e2) (w 0x2ee2079c4d110d2 0x43e03b85e30846 0x63c18382fd0f7d 0xb2418180f1021e))) (q (q (w 0xd3c1a681510532 0x208432188730bde 0x1e34033876d0fe2 0x1cc04a80490046) (w 0x28a43d380cf0e06 0x1442087c053029a 0x4e60ee85291796 0x291c5cf851b1025)) (q (w 0x1db43f888211046 0x284323413f81e2 0x57407340a188ae 0xb1c5f4415d90ee) (w 0x208409f80a102ba 0xec033876d0fe2 0x1ec40280770752 0x1cc0878683099a))))) (q (q (q (q (w 0x1c0c011878d085a 0x53451487a7019e 0x2f407240a180a6 0x178c5dc86450062) (w 0xd3c16382c9031e 0x17f442385ed0c72 0x1ab409c80a102a2 0x106c20b810f0d2e)) (q (w 0x2084216807301e6 0x534033876d0fe2 0x1dc0678703012a 0x28a43d385571066) (w 0x8c3c6807b100a 0x154c41b403180a6 0x20144168031012b 0x14c011878d00f6))) (q (q (w 0x39c14f8a4a8063 0x217c07a88368143 0x12542328805078a 0x4744f482c3137a) (w 0x204c39080e71076 0x12742548457094e 0x8c3c687f31046 0x1e9c06787030752)) (q (w 0x126c2fe85ed1452 0x5544238679099a 0x26205ec0530062 0x292c0c78891040e) (w 0xd2a072c2c70592 0x208407280970142 0x8c3c680670eda 0x28a43d380cf0e06)))) (q (q (q (w 0x211c31c85fd0bda 0x25e029803102aa 0x103c20d80951009 0xf7405e80970c8a) (w 0x1fc441084d1099a 0xc40aa88470cf2 0x7a42dd409580a6 0xf641be85951076)) (q (w 0x175c32285030b0a 0x3941a485b30b5e 0x1fcc41182c3058e 0x22f43b687f11042) (w 0x11b401881550bf6 0x8ec11e846f08e2 0x1cc216883700ce 0x1e9c0678703012a))) (q (q (w 0x1e34029814d1452 0x103429540978046 0xf6c1fe852a8143 0x17fc32e80a1099e) (w 0xc40aa88470cf2 0x254039842d106e 0x28a43d380cf0e06 0x8c3c68053029a)) (q (w 0x151402f82228143 0x2154149883b0c2e 0xc0c05082ff0bae 0x20dc4d980970696) (w 0x8e4216823d0476 0x18e404a846d00e6 0x1c0c0188155108e 0x1fc441083a9019e)))))) (q (q (q (q (q (w 0x19c51487a70eda 0x53402480230f1a 0x154c203403180a6 0x33c381807309a2) (w 0x9040a68a290f4e 0x554423867900ce 0x1e3401886e500da 0x6a024c0530046)) (q (w 0x208443e841d00e6 0x2f6c14c80bf029a 0x2e6c120888d037a 0x19e42ff85e700ce) (w 0x1b940368155108e 0x14c011878d0062 0x6c02488368037 0x8e4238b988037))) (q (q (w 0x72018c1c3064d 0xe9c01c404981c6 0x14e10285d68073 0x2fb2033c3191721) (w 0x14d459b40738946 0x25e2508482812b 0x28614280ad0601 0x2f609580b107a5)) (q (w 0x72a071c3b312dd 0x6e2072c4090aae 0x39e5308a63032e 0xf42079c6b90899) (w 0x155c350410f87ce 0x84c10582ee8273 0x57638585aa827f 0x5ca0dcc59d1709)))) (q (q (q (w 0x22ec2e441bd90f2 0x7264ee88f88387 0x72e0db82a30f65 0x16ac2e285031175) (w 0x16ac28185c500d6 0x2d742a287fd0fb6 0x262a035c9b3189e 0x162c62542038b4e)) (q (w 0x154c53d855300d6 0x82e528837c80d7 0x30ba115c2a91619 0x11640fd424185b2) (w 0x91e250898483f7 0x2d6a127c41d099d 0x7ac2a682a711da 0x97e0ce869e84ab))) (q (q (w 0x154455e8c410e11 0x124a141c283033a 0x26da148c4910af2 0x20c44018aab0766) (w 0x2cec58b42938dc6 0xa8e0c88b16853f 0x35c32b89291401 0xc0c4e142af81a2)) (q (w 0xb341698c248573 0xc0c07889c485ab 0xbe4180874105d3 0x7ac15d82c3055e) (w 0xabe16887d305aa 0x27fc45586a11275 0x195a16ac1f503ee 0x2c5a193c0d501ba))))) (q (q (q (q (w 0xa8a1a4c2af13fe 0xa8e19381f5009a 0x54441c81d30bf5 0xab438f8c25065a) (w 0x20c4078811b1022 0x200c18081131426 0x7d4157855b0ab2 0x6c415f8741064e)) (q (w 0x44e15180db0692 0xc041a680f11095 0x7d418181130472 0xd2415f8741064e) (w 0x7d414f80db0fa6 0x163c58b4113864e 0x44c5928a13184a 0x44e15783490362))) (q (q (w 0x74e408810b0f79 0x8a214fc44112c9 0x275408642a38486 0xabe2ce801a821b) (w 0xd265c885db130d 0x27a1d4c1f91545 0x82a1dcc1f315ca 0xcc02883f71422)) (q (w 0x9c049854b03f6 0x8dc2ac802f0ab6 0x2a6c0a381610292 0xd0c1a08aed02d6) (w 0x1b040d880af0aaa 0x2a020fdc7f711de 0x205424a849908ca 0x14cc39185070dd2)))) (q (q (q (w 0x105417d87d71126 0x1d1403f80510dce 0x1a4013889b14ce 0x1fdc0578303044a) (w 0xbd414382e71072 0x156c4038559106a 0xa1c5a981d1046e 0x1b040d8855503f6)) (q (w 0xbec36f41fb91de 0x82e1578c4b0f9e 0x82c56186a70e69 0xbec03f8b6a85f7) (w 0xbee06d846d004e 0x2bdc3ac85390d01 0x3b40b7846500fe 0x11b417d832302b6))) (q (q (w 0x44c2ac830309f6 0x3b65a980270a0a 0x1b1444e8aab099d 0x1fc2ad8af70b76) (w 0xaa17dc3230606 0xbec0fd43418136 0xbd41b78a670682 0xd544928b2705e6)) (q (w 0xa240e885070412 0x9c13e8287032e 0x161457082bb11de 0x27cc50a42fb926e) (w 0x85459c8091009a 0x1b043a38b2514ea 0x9c13e828705f6 0x1bd217dc2bb11de))))))) (q (q (q (q (q (q (w 0x85459c8091009a 0x9f43608747164a 0x24615d88ef004e 0xbd40fd855b01d9) (w 0x95c476820905e6 0xbec04881970682 0xaec13e8285050e 0x3b61058acc8123)) (q (w 0xa1c0fdc9570606 0x23c0268013004e 0x44c045809100fe 0xe945a3420b8aaa) (w 0xa1c5a9850906e6 0x2fe42f8421584fa 0xbee1428183050e 0x247a1e8cb8f0eb1))) (q (q (w 0x37417d42898512 0x172c0a1817085f7 0x194619821f05fa 0x2ce41044065865a) (w 0x10aa032c27d00ca 0x229c5db43dd882a 0x4543a243df869a 0xf9639f87350e82)) (q (w 0xd52203c2431231 0x108e54d823705e6 0x7f2214c1d10429 0x312a10cc09f0432) (w 0x20340368c630aa6 0x9941578b7b0dbe 0x11c24d802b0446 0x172c2aa80f1025a)))) (q (q (q (w 0x151419681ef132a 0x1b7a132c8ef032e 0x102c209856f04d6 0x2e64423867909a2) (w 0x28442a185531896 0x26cc2368505055e 0x150c212856e84d7 0xe9c0778911006e)) (q (w 0x9ac015403783b2 0x26cc2d6803704b6 0xa1c13286c10a0a 0x4c00382bf04fa) (w 0x2d4415d88ef05f6 0xa2450d40378aa2 0x141436081ef17a2 0xa1c13e803716a6))) (q (q (w 0xbec15d88ef0aaa 0x1b7c18c8bda806f 0xabc3e7882f0e36 0xde06d803681df) (w 0x3b20ecc319026d 0xc0c10e86c104b2 0x108c01b82870226 0x9f415d801311de)) (q (w 0x7d411b80db050a 0x1cf2076c2bf05f6 0x312c20882af10d2 0x7be0e885b308da) (w 0x312c20889f91599 0x85410f85cb0936 0x2bd407881ef0d82 0xafc13e823701da))))) (q (q (q (q (w 0x23bc06d8013000e 0xbec0fa81130576 0x7ea076c037050e 0x3b4026809100fe) (w 0x36c17d8013000e 0x3b614380370226 0xaa0f7c45d0891 0x10a411b40ed81da)) (q (w 0x9f41438b530416 0x7d401b82bf0576 0x27ec2ae41fb85f6 0x15740fc8b368417) (w 0x157212dc3e707e6 0x284412d85cb0a7a 0x253c38d425b8026 0xabc5bd880d0e7a))) (q (q (w 0xdc63b80ec84cb 0x312c245826484d7 0x1b02144c09f04cb 0x9ac50f853d1856) (w 0x16542d980130b96 0x89413e825b0b5e 0xbec01b88ef01da 0x2521d3c2bb050e)) (q (w 0x75c144409583f2 0x192144c5b303a2 0x33c13e86c103e6 0x88c04d82bb04de) (w 0x13041f682890d82 0xbf4026812d008e 0x2542d98595000e 0x23bc12d85af0b7e)))) (q (q (q (w 0x3b4112820b074e 0x36c13e82bb006e 0x992032c28705f6 0x75c1be88bb07ea) (w 0xbdc4ca81d10a0e 0x16fc04a8065009e 0x16bc2d98595074e 0x4c143820b04b6)) (q (w 0x89415d88ef05f6 0x19601b80ed01b6 0x1cd43e380fb1121 0x3bc353874081f7) (w 0x122c49280fb08da 0xd5404f837704c2 0x74428381d70a9e 0x148c2b58215032e))) (q (q (w 0x13402a8047166e 0x9ac0fc89fb05fa 0xa1c0328b5309f6 0xaec47782fb04fa) (w 0x11e01b80ed01b6 0x19641c82430fad 0xf9c1f98b370ab9 0x4c51285af1422)) (q (w 0x27c42ae40ef91de 0x1e0c0f785ae81f7 0x7e4009870a83f3 0x11c17980ef01f6) (w 0xbec01b80ed044a 0xaec2d98287050a 0x1cd4603872e8417 0x2f7c40842238e82)))))) (q (q (q (q (q (w 0x65c10a425b8e3e 0xaec01b804714c2 0x99607682250682 0x96e12d885f09b1) (w 0x1cbc38380730e6d 0x994192825b0e82 0x3ec181820b08da 0x89402382f301de)) (q (w 0xbec01b80db01da 0x88a039c2870576 0x2e3c625420b95b2 0x18e45c887ce8447) (w 0x96e5cc8847055e 0x201c3fc84a10445 0x13ec1058b1704b6 0x1cc191832f16a6))) (q (q (w 0x3bc181827d01f6 0x3b4112804705e6 0xaec17d803701b6 0x236c2004047850e) (w 0x90c1ef40739732 0x1d0439787450e6e 0x4b408d8aba81db 0x108c004802a81df)) (q (w 0x4c47780db0122 0xaec14282bf05f6 0x3944ca400984fa 0x23bc5a28507073a) (w 0x1cf443189f88123 0x2fc36f40fb855e 0xbf40ed82af0e7a 0xfd413080fb01e2)))) (q (q (q (w 0x2b7c1be81d103ae 0x4c2ad802b0122 0x16bc2ca85b311de 0x4b407040918936) (w 0x7440de40e1800e 0x28ac4f18adf0806 0x384067800703e6 0x16bc2d985950122)) (q (w 0xa1c15d80370012 0xa1417d80db008e 0x119c1f784088123 0x24450883710782) (w 0xbec02388ef0026 0xfc420440918576 0x28441e0846700b2 0x2f6c36f40e18026))) (q (q (w 0x3ee15787cf0e7a 0xdf41e0805900c2 0x3842d989b10a0e 0x156c01583030026) (w 0xbcc17a88ef132a 0x36c02380090122 0xa1c15d82fb006e 0x38618180fa8123)) (q (w 0x20404782fd0056 0xa1c048804d009e 0x36c004804705f6 0x20414380e0811f) (w 0xbec026804f05fa 0x11c06d80090056 0x2032048c08f03f6 0x76c52380590792))))) (q (q (q (q (w 0x1b7c00e818f00ba 0x1c6c18a831701e2 0xd340a88c5700ee 0x1884439860300ce) (w 0x14942b186ad0c86 0x1f943b088170486 0x2dec3e7882f0e7a 0x8540dd82af162e)) (q (w 0x2d4c27d82fb0562 0x24015827d0576 0x11c2ab828701b6 0x24401b808f03f6) (w 0x76250836c8013 0xde0e281cd15d9 0xc2023c41507fd 0x1cd2033c563072a))) (q (q (w 0x8dc034815b0d66 0x1cd203bc273057e 0x21cc06d8a6b036e 0x284c2c285b90d8e) (w 0x1c743508077172a 0x1c5c18182170ab2 0xcd41aa80cb100e 0xb440ce825115d6)) (q (w 0x163c15740778f62 0x6c450987ff16ba 0x2bca047c07705a2 0x2a6c048c463054e) (w 0x1f6c16888ef04ae 0x1fe2070cb95015e 0x1cd45558ba918e6 0x5ac0b081410292)))) (q (q (q (w 0x1bec3d888070686 0x2eb462f85590d42 0x1dc04780e106aa 0x1de1a0855b05a2) (w 0x265a047c5971879 0x2e8c1208b95074a 0x15cc5db40e184fe 0x235c45e82ed0cca)) (q (w 0x21fc08585fb1166 0x15541a040fb8942 0x1e1a03bc077036f 0x6f6428827d0596) (w 0x6c40da82311645 0xd0459280090582 0x1dc16881cd91de 0x75e0048b9480ef))) (q (q (w 0x172c4b0848d0009 0x7ce49d832d0a8a 0x1f6c304807d18e9 0x29020fdc553157a) (w 0x7ec181832b18aa 0x262c16181f3100e 0x154c3e38555032e 0x2af42bf858500ee)) (q (w 0x11944d941f3850e 0x155414181f316ba 0x7ce2a98abd1276 0x7ee050821704d9) (w 0x24ea105cb1f1185 0x8560c0818506ca 0x24ea10bcb3b04da 0x28405881fb1226))))))))) (q (q (q (q (q (q (q (q (w 0xb0c5a041fb801e 0x18e43fc88ff1832 0x5442fd8847178e 0x1f1c38b88070e6a) (w 0xcac5e980f10606 0x1dc0ce832d050e 0x3bc4fc80ec8447 0x13423484090816)) (q (w 0x3740c9812d00aa 0x24ec2bf83650b0a 0x156c2ab802b0d42 0x3c418181fb0446) (w 0xcb4143832b17a6 0x3b606d8077033a 0x2eb407f8aaf11d1 0x3aa077c199055a))) (q (q (w 0xbc350802b0aae 0x1dc08d834501fa 0x36c0f980ed0606 0x3ae078828701de) (w 0x1d642ad80830055 0x3ac3a986570c96 0x7ec0f9807701e2 0x27fa041c0db0606)) (q (w 0x3ae30c81a505a6 0x3ac39780bf0dad 0x11a4204841f04c2 0x15fc3b384eb16b6) (w 0x1a84015855d1276 0x15c009896703ea 0x6440ed8215009e 0xc0c0fd80770106)))) (q (q (q (w 0x3bc06d81f301da 0x85a027c0dd050e 0x13e027807d01ba 0x2a9a041c5070405) (w 0x16540e140bf8252 0x2416040eb86e6 0x3be0d982d301db 0xa0a0d9c20b16b5)) (q (w 0x1f410b41c38aaa 0x3ae1bd80ea83f7 0x2c42101c8dd14e5 0x3c05e420b894a) (w 0x2f61b08980801f 0x14b210bc3610e15 0x5e40f34223829a 0x3d61b280f483cf))) (q (q (w 0x252118c5891249 0x138c1dd409593f6 0x7de0fb82548483 0x3aa12ac07107b9) (w 0xb3450e40eb86de 0x2561d4809484af 0x280212dc47d165d 0x2740aa4261825a)) (q (w 0x208c00285c4813b 0x1dfa132c4eb09d2 0x23142b6426b8666 0xb4401b426d864a) (w 0xb440d140378332 0x68c4b982ce8347 0x9be1688aeb0ab2 0x2b74504831f0345))))) (q (q (q (q (w 0x68c575812e84fb 0xb442e3803704ae 0x8241378340806f 0xdc097c2d110a2) (w 0x254247810e806f 0x87c4dc855d166e 0x30cc0d189f31676 0xc940e28233037a)) (q (w 0xfe4097803701da 0xde16888ef00ee 0xb4406582cf0121 0x75c5ca8341006e) (w 0x25654e8a088123 0x23bc0138145152e 0x24407081d705a2 0x75c04a410f8682))) (q (q (w 0x4be1288ac0812b 0x2634049816b0ced 0x1494097809502b6 0x1d3c32b86810822) (w 0x43c2ac8bfb116e 0x75c057809101c2 0xb4403b83f9172a 0x5f2048c341006e)) (q (w 0x1d3c33b80938822 0x182445b86570d02 0x3840d18335164a 0x6c401b82d100ee) (w 0xd043508091036a 0x1e242368230812b 0x1a0400c836b0a4a 0x3540bf88b70cae)))) (q (q (q (w 0x16641aa823904ba 0xdc04a8461055a 0x2440da82d11426 0x661a085590682) (w 0x33c1be84b702dd 0x1104522891d0406 0x6400982d111de 0x180c35640918d42)) (q (w 0xcc41aa82391232 0xabc417817d0e36 0x36c16880910196 0x1bc01b83f91556) (w 0x244157409580ee 0x36c04a882901c3 0x25604d802b0ab2 0x43e03b86db0cc1))) (q (q (w 0xecc27d81151029 0x93c2368c270b66 0x211c4788679077a 0x43c54981550bfe) (w 0x36c168809509aa 0x25603b806f006e 0x20440e984d50525 0x25403b80db07f2)) (q (w 0xabc26a8090825f 0x254415812f028b 0x36c070409581b6 0x26c01585590dbe) (w 0x26c5d486dc8137 0xfe455580950dce 0x2aca04ac03700ee 0x13541f2873f09de)))))) (q (q (q (q (q (w 0x19e433e88d311e2 0xfe456c8737099e 0x1cf204dc03700ee 0x25439e809b028a) (w 0x1dc1fc8aab01b6 0x1eec1d987b2812b 0x43c26a80911526 0x1bc3dc87bd055e)) (q (w 0x25439680770daa 0x1de16881cd01b6 0xd040d8825d04f9 0x24603b82d101da) (w 0x21142cd886d0265 0xee45708039013e 0x68c2c6823500be 0x284c0d882ad0196))) (q (q (w 0x4c003803711de 0x282400c807f0122 0x9740b6816b02ca 0xd0a01cc07705a2) (w 0xe45d6823703da 0x97403f8a0902d6 0x24403b8019006e 0x12b444440198682)) (q (w 0x23ac39e86df0e36 0x6dc00c4037905e 0xe60af86de8033 0x17e06e80d50325) (w 0x30402d85e50c9d 0x4ec09e81df03c6 0x1d7c242405b85de 0xc2c580887e80ef)))) (q (q (q (w 0x1114145858280ff 0x25602883d68123 0x2c4a04dcae71029 0x212060c5fb0d22) (w 0x88443540cb8726 0x128440340e19766 0x1d0403d8802821f 0x1c3c18c87c0825f)) (q (w 0x43c3fc413391be 0x4ee1858974821f 0x4f63e984110f8d 0x1ef20a2c3cd13dd) (w 0x6142c1415b8822 0xf342498a67015a 0x5be436844112f6 0x1334268840f03d1))) (q (q (w 0x68e1e18a1082ff 0x9cc53586a102de 0x21b424980f105da 0x6de22087e71032) (w 0x2bc0c18a11165d 0x3c448b8939079a 0x1604350827305da 0x126c2dd85850afa)) (q (w 0x1f9c40c8441036e 0x79a0dbc8bd1166 0xbb41758043040a 0x6f606d8b488087) (w 0x2cea0e2c393041d 0xbba0e6c07d03fa 0x1f9a0ebc5bd0c62 0x162c0ea41df8b3a))))) (q (q (q (q (w 0x79e60e879a83c7 0x1b2a0f6c1e308bd 0x71426641fd88da 0x19e41a6834b099e) (w 0x17ec42385f30c72 0x245c00241c58612 0x83e2b88374840b 0xe5c1cc85e90acd)) (q (w 0x1624154845e843f 0x8c65d9860d03c6 0x16ba119c41112bd 0x50c47c42359852) (w 0x2dc43782fd091a 0x162c02088cf08b6 0x86c2ec896501c2 0x26b417741438442))) (q (q (w 0x88607082308437 0x194a128c31f0865 0x120c00f803d086e 0x22b455a83fb15a2) (w 0x86200fc3b311a6 0xc6438d403d8c4e 0x15844174219905e 0x9763f288170f72)) (q (w 0xd3c1a582391835 0x21dc44f83bc84df 0x9fe44f8a1684fb 0x9142b381bf0459) (w 0x8b41cb8566845b 0xc2c5da4283848a 0x110455e8438850b 0x8440db867a8513)))) (q (q (q (w 0xac41738288836f 0x12144c59f0036 0x167c00d82890aa6 0x22b4185888a8527) (w 0xecc05284830f9e 0x163c5418b850942 0x8d421884410b0a 0x154455e8b0b0872)) (q (w 0x167c00d8221105e 0xa4c2a987ff05ce 0x38a052c5a10562 0x10c42208a830942) (w 0x20bc23685530ffe 0x167c00d8475022e 0x2c2c2d084790526 0x2af421c82b10aa2))) (q (q (w 0xac4173859f0036 0x5a401b40a5814a 0x16843ff816d02c6 0x23ac1428874806f) (w 0x279a071c5a105ce 0x1cf43ff8285135e 0x154c01b87cf01c6 0x294070882f05ce)) (q (w 0x1684149859f0036 0x42c6398a82806f 0x168439e803701e2 0xa4c2cf801b0562) (w 0x227450640378192 0xd2c52086410b0a 0xd1c18582c505ca 0x3844178197033a))))))) (q (q (q (q (q (q (w 0x167c00d8293014a 0xac401b84cb0b42 0x1c6c108805a81c7 0x1064238841318ce) (w 0x177c33c84cd099e 0x2b4433988ad0bee 0x38c3e785511616 0x205c3f282e70942)) (q (w 0x38441785530ffe 0x167c00d8293014a 0xac401b84cb0b42 0xdc0b0868c806f) (w 0x2a0c25080e30f9e 0x6c070882f0512 0x168415882930b3e 0x15445854037814a))) (q (q (w 0x128401b873d09ae 0x38441782891506 0xac42cf801b014a 0x16842a987ff0526) (w 0x11d421e80bc806f 0xe6c05e405b86e6 0x38e1858b92814b 0x126c25b81b70991)) (q (w 0xfa41e1882f10da 0x1f9c40c846d1422 0x29fc2d087ff0822 0x110421c86a1006e) (w 0xac42cf801b05ce 0x4644d08204822f 0x236426381450c9a 0x85c1bf849b06e2)))) (q (q (q (w 0x20f4597816f017a 0x10e420886a1022e 0xdc53f82e70ffe 0x6c15884410fce) (w 0x10e208bc5a10b3e 0x45c22081198272 0x167c00d82b105ce 0x16c09c8a44822f)) (q (w 0x45e2cf801b022e 0x190c07181610f9d 0x32426589850d06 0x12843ff803714fe) (w 0x14110882f1506 0x6c15885a1022e 0x2ea439e41b78b3e 0x8844178a83036e))) (q (q (w 0x167c00d8117000a 0xac401b8a7f0822 0x28b20dbc5a10ffe 0xb9c2c281b70422) (w 0x12843ff803714fe 0x14110882f1506 0xac42cf801b022e 0xf1c5d041b78b42)) (q (w 0x6c2d0871b0422 0xdc53f82e70b3e 0xac408b8a830942 0x9341598042850b) (w 0xd2c4e08b91122a 0xdc53f830b1142 0x2a0c25085a1102e 0x1cf2021c2b1022e))))) (q (q (q (q (w 0x85c218866502c2 0x22f402187cf0b56 0x19ec32185df115a 0xa144c286830cf2) (w 0x20bc20884a1036e 0x2a0c01b8a7f0442 0x45c00285a10ffe 0x10e158859f0036)) (q (w 0x2ea439e81610509 0x1a0c32180e30f9e 0x45c54184a10992 0xdc53f841108da) (w 0x10c23e84cb0ffe 0x8420dbc5a10562 0x6dc2c285bb02c2 0x38c3e78ba90e7a))) (q (q (w 0x190c23e84cb05ce 0x132433d88bd0d06 0x11b408b8a830942 0x1ffc01b8a7f0822) (w 0x6de2d082b10086 0x1042bf822b0cbd 0x14f435386a109f6 0x21ac5d9858b0a46)) (q (w 0x11b450881b71522 0x6c3ff80050086 0xdc53f82e70b3e 0x16843f388190562) (w 0x11143944043822e 0x6de2c580410afe 0x6c02182e70272 0x2eca115c2b10b3e)))) (q (q (q (w 0x11e423a822b0392 0x45c2d087e71032 0x7262cf801b0b16 0x724115c1390469) (w 0x6c2c5804305ce 0x6a0e4c2b10b3e 0xac4173859f0456 0x1114437422b8086)) (q (w 0x15fc18182950afa 0x2c2c3508525122a 0x22f407187cf0aae 0x19f433d864311e2) (w 0x11f426684cb0d06 0x6c250822b08da 0xdc53f82e70b3e 0x10c15881171506))) (q (q (w 0x38e2d081c9105e 0x218c42781650e79 0xdc50b84cf0f9e 0xac408b8a830942) (w 0xb0c2d081c9105e 0x1b1c43986430b66 0x12842db86c5113a 0x161415881171506)) (q (w 0x16840e4882f01c6 0x8d62ab8b0a8457 0x29fc11582858a4a 0x7244178043006e) (w 0x29fa115c2b10b42 0x20bc0218037050a 0xa2615885a10392 0x22b433284310231)))))) (q (q (q (q (q (w 0x1cf414485b70d7a 0x6c2c2804305ce 0x2a0c25080e30b3e 0x72441782b1022e) (w 0x59443141198b42 0xdc53f82891326 0x38c11584fb0b0a 0xac408b8a830942)) (q (w 0x4642d081c9105e 0xa262ad802a8233 0xac453f899f0486 0x4643e7830b050a) (w 0x20bc021803714fe 0x8ac2d385a10392 0x8d208cc0e30562 0x133433d88bd13c2))) (q (q (w 0x161408c846d0942 0x10c0e4882f01c6 0x168453f81171506 0xfda021c0370562) (w 0x2eca022c095008a 0x15843a94095836e 0x195c32486370d02 0x232c12740e3916e)) (q (w 0x126c4d14117848a 0x46624c8493075a 0xeb433c89a90921 0x3c40a9876b108e) (w 0x3543a941198232 0x16ca0dbc01901ba 0x2a1c00241c98eca 0x2302115c55b005e)))) (q (q (q (w 0x6a11ac49d093e 0x221400d428594d6 0xa562c1801a8527 0xbb2153c5931879) (w 0x1df213ac30d04ea 0x2dc55042ad9422 0x1ec3ed40b787a6 0x14f415642af8e66)) (q (w 0xb640d0808f158e 0xab6220801a811f 0x6a159c57f0035 0x160400d42bf8afa) (w 0xb2e440801a8583 0x6a167c5710891 0x164400d42d18b16 0xbce21e801a85b3))) (q (q (w 0x6a17dc43f0035 0x15ec00d430d888a 0xa1e143801a863f 0x6a145c28b0035) (w 0x245c00d4331917e 0xcd62b884da8667 0x6a1a0c93b0035 0x21ac00d4343925a)) (q (w 0xdae4cc801a868f 0x6a1b6c57113c5 0x20f400d436f948a 0xdee1f4801a86eb) (w 0x6a1c9ca230035 0x15c45154399909a 0xe7622c801a8737 0x2a921d2c7770035))))) (q (q (q (q (w 0x29c400d43a78ae2 0xeee536801a8773 0x6a07ec0fd0035 0x15c414743c394ba) (w 0xf1e2b889f6851f 0x2d21ebca5b0035 0x15c423040b58ae2 0xf9652b801a87bb)) (q (w 0x6a1f4c8cf0035 0x2cbc00d43ef960a 0xfce543801a87e3 0x6a1facb410035) (w 0x2cec00d43f78cfe 0x100e4ff801a87f7 0x6a20acabf0035 0x2e3400d426784ce))) (q (q (w 0x10962a0801a8847 0x6a214cbb30035 0x15c4625442b8c1a 0x10ce58e801a885b) (w 0x6a21cc6090035 0x1400d443d888e 0x10fe436801a800b 0x6a03ec07d0035)) (q (w 0x137400d44419596 0x6460c8801a888b 0x6a020c0410035 0x236400d40ff81fe) (w 0x112637d801a888f 0x6a16ac2d50035 0x13c00d41c38386 0x7ce0f9801a809f)))) (q (q (q (w 0x6a0fcc57103f1 0x85400d41b38366 0x7ee0fd801a842b 0x6a12dc25b0035) (w 0x15c40f7444b918e 0x115e51f801a83df 0x6a070c0e10035 0x117c00d42318462)) (q (w 0x7b60f6801a88b3 0x6a0b7c16f0035 0x9ac00d4205840a 0x7360e6801a84d7) (w 0x6a0f1c1e30035 0x56400d4145828a 0x246048801a82b3 0x6a03fc07f0035))) (q (q (w 0x94400d4095812a 0x886110801a84a3 0x6a22dca3d0035 0x8ac00d405b80b6) (w 0x6e153801a8457 0x1cbc3d581230fa1 0x7dc46442a78f92 0x15544f98325118a)) (q (w 0xf9419c82fc83ef 0xa3c1e380b687cb 0x2de2ac8019156e 0x234c00f83911565) (w 0x133c29286791802 0x1e6c3d287a30f52 0x167c3ca87490f32 0x6405b8abb0b3a)))))))) (q (q (q (q (q (w 0x59455581610ab2 0x240200fc55503ee 0xab40c183c5098e 0x36405f890b0666) (w 0x141c0d98300816f 0x247453b85b3063e 0x2fe477837d1422 0x8dc5098b4d0661)) (q (w 0x152c05f80450672 0xc0c190835106a6 0xcc0b180d907ca 0x2aec548800504a2) (w 0x16c3508091016e 0x15540b2801f02c2 0x2d9c00c81f70ab2 0x7e0ab855b0032))) (q (q (w 0x48406d85c114a9 0xf4a022c12501b2 0x11b42d840b7855a 0x1684069864c817f) (w 0x36c3a5415781b2 0x55e06c815701a6 0x52407385c30455 0x7c06c82ad1202)) (q (w 0xc0406d83c70116 0x1140ab81f505fa 0x29fc25085ce8367 0x8e45858a911506) (w 0x1614236897683ef 0x2a445418a130b66 0x71c0fb823714b2 0xf3c55583790022)))) (q (q (q (w 0xcac02c855b0aaa 0x7c073815f028e 0xc040d98a4d0116 0x15640fa82fd0606) (w 0x364022815701b6 0x440e38448803f 0xf1c2ad8265005e 0x36c04581b3149a)) (q (w 0x7d417e801f065a 0x4200fc04502ae 0x1c42022c25904a6 0x1663e887c70416) (w 0x95a033c0670ac9 0x645b0408b8332 0x51e0b5870c81cf 0xafa0abc2730581))) (q (q (w 0xb441f941b38862 0x105419687b8838f 0xdc2d0859f0a8a 0x7de2138a32806f) (w 0x155c002420b8a06 0xee405782848457 0x1e7c3cb8a10815f 0x27a129c2ad1272)) (q (w 0x104c3d286d317e2 0x133a12bc79f0822 0x144025825712ba 0x1d2c1bf839f0f32) (w 0x94c1f88375074a 0xdf424d83ad0846 0xd0c24983331272 0xa2c1dd82ad0f2e))))) (q (q (q (q (w 0x27d2028c0af050a 0x1cac0e387a910b6 0x124c480870d01e2 0xdd423682ad15a6) (w 0x1e7c02841c7815e 0xfc4236893480a3 0x4b409483d70e56 0x144078849b015e)) (q (w 0xfac12b895e80a3 0xe742cd837d0f32 0xe241c5802508da 0xdfc1eb802707e2) (w 0x124c0e383ad025a 0xeec0578051087e 0xab43cf8797050a 0x1e5c0d186a0804b))) (q (q (w 0xfc421f80250f3e 0x144056874a80a3 0xab421f849300aa 0xbb42c2815680a3) (w 0x1ea43c8831313d6 0x4a44fc872a82af 0x1c3410280f102ae 0xab425988bb11ca)) (q (w 0x1a0c2ef84110936 0x1e5c3cf8051077a 0x1e9423c846d0f32 0x55c55e802482af) (w 0x920abc0250272 0x2e3c39541398272 0x814056874b024e 0x1e943ba86a10a3a)))) (q (q (q (w 0x4e43cc8abd005e 0x14424d815707e2 0x14943344025804a 0x22f433e88f1022a) (w 0x246c3eb40518cf6 0x1af44e940ad8266 0x66c0dc41158c86 0x2a1209cc1a1033e)) (q (w 0x13ac272813907ee 0x112c5dd8bf482af 0x18e450241a38342 0x9cc343862b11de) (w 0x66c554830b0896 0x16743db819f0342 0xac2a8881b170a 0x66c3b981570aaa))) (w 0xdcc19f0342 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,31738066279019207557824551),(2,121510666289266),(4,12550856883),(5,199568944496719),(7,1053962723153895571),(8,1026919682631073931),(10,1026919682631073939),(12,1581239),(13,9335133493863415980146),(14,4612167953620597465105),(15,12550791327),(17,227054453121055),(18,120408737988662),(21,1425454),(22,381132868086438622484051445136945460682762),(23,1859759),(24,31738066224965565326655522),(25,131955422773392),(27,139104395567159),(28,87421711335440),(30,579418808948415062281202778248),(31,1950094376806309913),(32,139103389237362),(33,483383),(34,8412526042863006523531),(35,12322933991431280402446),(36,411078048925822023393198867443441444667426),(39,102816619053134),(40,106694492545822232792391740),(41,123616354638624696568184866),(44,4746593936584871744530098501935146),(45,14295875698),(47,106664910233738),(49,68916852234211894783967389),(50,9298239982621621100591),(51,7464206541237453734074509424951330),(53,139104395919438),(57,355825057190502431),(59,3394610782210705539086),(62,846779546564911218),(63,37783138130469271665631246),(65,9039954045344058589358),(66,34458075608697675058839570),(67,936862535503716487),(68,932325396946477102),(69,139104328540341),(71,9335133471873183473845),(72,124257364500594),(73,4612194984014454939677),(74,9335070435771581644914),(75,1558314196654506058),(76,216198623455862798),(77,9298212975317508284491),(78,508950193568473102),(80,102816619511955),(82,118761350373582),(84,15532527832722422530067),(85,954879131560116373),(86,9298023806543120015419),(87,1017933924792713330),(89,846779546028318867),(90,121510196109427),(91,8634062628074497851506),(92,85837127803408787347546131),(94,118761350349000),(95,134155989352537),(96,10588913037351588585514),(101,34458075608697675394416658),(112,139102986281074),(113,5111761502068322584148190983315503),(114,8154397743114857177230),(115,1581171),(116,873791246241448070),(117,139102919499964),(118,102816686727334),(119,102816619503751),(121,106692315775975040398090319),(122,8892357583004461793464),(123,7707909931336695836263705259753531),(125,37783175023954670305665038),(126,1139534963089530994),(127,16376160370),(134,562999986703556637),(135,1135026966689980494),(136,57491443542417847953778846112267059206),(137,1080966727188471920),(138,130881421063246589995786299),(139,4169378517665150279694),(140,8080619704192298377230),(145,94904624852840169098043423),(151,8855364983772758269967),(152,981871590655615111),(153,1135009371148263485),(154,986395533261389980),(155,37783101309053562094321711),(156,1876083),(157,4612172457769041354800),(158,1080977173152145472),(159,1414190210337841178),(161,1139541010269257901),(162,1058466319492538482),(163,869294793371861020),(167,32342123342444148541308942),(171,1876155),(172,128655142576242),(173,1080966170586767418),(174,1098997070428750018),(183,8670960626972531114098),(186,4612095886679368613917),(189,52174511276858908223245567086349860904),(190,4612194984014522048541),(191,123323420671525002253295682),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(198,27808651491859996669722653),(199,14905419600110310195234),(200,842273747041992818),(201,873793445264703622),(202,873797843311214726),(209,125906565120114),(212,1080963973643624487),(213,2089335797133173826439968242941962),(214,10846928735012546469894),(215,102816485187731),(217,134155586125907),(219,12282052672),(220,138554640212160),(222,12281167896),(223,197919140020263),(225,132503701987442),(226,5821299172063615601848455277027354),(228,127557845860531),(229,1288149352678916127),(230,70729097265501268822294642),(233,8855419042361449373723),(234,16376332457),(235,37782916774041237999403034),(236,37783101309053562094215197),(239,1597555),(241,139102717812850),(242,163425616307353245215308726278),(243,8043618185727237677083),(244,15053106169082238533698),(246,9335079440771410395250),(247,1103501769634365555),(248,8634058098081557733406),(249,1085470326815342670),(251,8892393620596902437009),(252,981900729592725619),(253,846779546564870258),(254,193528610136155),(255,1053944578930204810),(256,1053944579064422538),(257,1053963273782313099),(260,1139516821147680944),(261,1085497266058666129),(263,1135039611745673331),(264,837755300987322429),(266,56524034345510701504708722),(267,128107601871054),(268,1134992874849968189),(269,37783211921946417352228890),(271,34155438284886500071055374),(272,139102986633330),(273,10552519508142810587167),(275,16912449651),(277,129207449108594),(278,7464818142250168895203232654172174),(280,1139531666500714610),(281,508955141706694726),(282,14315123812294747291714),(288,57491484122092335728539755907505143818),(291,1585335795895197775),(293,16980517057),(295,193521630543889),(296,869297544567668850),(298,4169432591649756012561),(301,120406792003698),(302,76169189333482646570278959),(303,1139542662825083061),(304,986391134678147211),(305,10671439896),(306,1139536614437535858),(307,128107802738802),(309,1139531664957284466),(310,9334921798841533825192),(311,96722773211589328304087096),(312,106695673137442950270910544),(314,11585073224685896048666),(316,4317051569788667977746),(317,11289920815357093109778),(318,4169360520860639100975),(319,1589839392301080632),(320,1657518184503017545),(321,7464818142250168935740027347017742),(322,124259512238194),(323,102816619585650),(324,1695790),(326,837769598330101906),(328,66499000698567076326113426),(329,126035128894303908177338399),(330,124258908258418),(331,228706002632783),(333,1360181098931675150),(335,14698569910),(336,63140865383266934065693321275441217602),(337,11142342363015744405542),(339,6369256037378551627566080588136495),(341,752127529204310030),(342,14698569842),(343,927848736225615887),(345,134155586650226),(348,157792602693688),(351,134155586912370),(357,7158178972145177116786),(359,981901281160478835),(360,16980549746),(362,6899911046515867869298),(363,9334921798841869369497),(364,139104664330354),(365,4169319980766740209695),(366,1026940025743884441),(367,819734300173066256),(369,16174620825),(372,851265546086711327),(377,14295916658),(381,120410819158130),(383,15052993573043099418649),(390,14161174642),(399,134704335839346),(403,131953677385840),(409,120410080493682),(410,1859699),(411,3948017612972643180561),(412,7158178969948368552070),(416,1017928977057505394),(419,139104060407922),(420,4169450592853186543663),(432,1769667),(433,277331515939597768003812868140),(436,14499591248083033849922),(437,115461003321458),(438,981903480251269235),(439,15168348274),(442,120411020378226),(445,9335079442423161045106),(450,1468229558448218118),(454,113263121064070),(457,118759538204786),(460,6899911046515800735858),(461,981903479915749491),(467,119860660609139),(468,1058449279075737739),(477,124259512262770),(478,193521630511183),(481,124257364779122),(488,510075427069897516045801218079),(490,1053962173263995018),(494,9298239978227333652595),(495,4612208486016304513072),(496,562998336295469085),(497,226506979254320),(500,139103388975218),(503,3894675784061386728966843488157760),(504,120411019862130),(505,134155586986098),(506,842274297670066290),(507,1099002566443196530),(509,846779546565165170),(512,12322780866295170981919),(513,842274297670320242),(514,111527207249060129654824974),(515,111225787599529898595065903),(522,139104060145778),(524,193520154042445),(527,8412670175645416308881),(530,124257096343666),(532,139102986403954),(533,139102717935730),(534,13825368142),(535,10604142622),(537,1139542659469467762),(540,124257096065138),(542,1017933924591100018),(543,120960977551474),(544,107214867447922),(546,579414578187675272741955616882),(547,139103791939698),(550,109412398870107956041179215),(551,121510666248348),(553,64475265903537215234865257121279500322),(554,6715317473095985897526),(555,124259109847154),(556,9335079420979664191602),(557,8670956105778502656114),(561,118759538204838),(569,30226429389155004641198104),(571,3481903),(573,4169256925423617753102),(579,981890282352779328),(580,856725237389638869256136818714),(581,927828394320977935),(587,307042076882487431396084695084),(599,2515266406971510306941989988876316),(601,8412710713539151020189),(609,138553297944732),(610,3023201),(613,12215058456),(617,1080983771161509969),(619,3948017612972643278879),(623,34155548960842945124491289),(624,8412701696994047139994),(640,1621353597059530792),(656,1012672734756945604285812719641),(669,3394610781114079862815),(676,1135039063399416012),(688,309519165923802810023793877039),(692,9298212957725321977899),(721,224308023312438),(742,14351864145614343323654),(744,4612208495362153349176),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(750,3514655),(751,3547451),(752,37782916774058281973399612),(759,3547417),(762,3514653),(764,3023135),(768,16376070297),(769,29058392078),(770,1925166),(771,3187015),(775,14647165200672710262850),(780,2398346971951317467174),(782,14765744323),(784,3547439),(788,3383607),(789,3383611),(794,3350845),(795,80273610948675),(801,3547457),(802,14942313105852063088706),(805,711649014735487006),(806,80273610948710),(807,15052993570294320398402),(811,1080944184179867760),(812,34156139369251542462447686),(814,3481935),(818,12765561280206010277919),(824,3514715),(826,986394433816969373),(832,1053922586415644778),(834,3383655),(835,11585037196439035723823),(839,34156139382775536758947882),(840,3416427),(846,106112603701276),(848,1917155),(852,264946977058590268120166260767),(855,35365286459720864111280180),(858,209463072481311),(861,37783211994004011390222362),(863,1103450635431010392),(864,1026919683100868776),(865,134156526485704),(868,3383659),(869,193522435842136),(871,1441187618846343197),(872,27808651527886044909617183),(876,1080943082251624495),(906,8633918497494601515146),(910,8855491110951476633678),(933,819735405792378934),(935,837749804301860922),(937,864771402066083904),(939,4169450593402942357552),(940,927821796849270862),(942,981864992377716826),(946,12483764403),(949,2951834876848101343246),(951,2914918868503522131982),(953,1135006073687965820),(965,508963938403745840),(1008,1292583126337929242),(1009,9335151511563212128460),(1056,864786795631353905),(1057,1504264403250921542),(1058,1026942225639678146),(1059,3383583),(1063,157236270161951),(1065,157784281120816),(1066,123617277192009961460531234),(1067,3383599),(1068,981886980193509403),(1070,23689682958),(1072,396360749754302478),(1073,131951059845201),(1076,48383880585242),(1079,837771247731761298),(1080,1661890389269217327),(1081,3547423),(1082,1288116365316374587),(1083,1441214007528063023),(1084,4219216619733198953004432920502408),(1085,211692274780987406),(1086,193521630511121),(1087,1288079525166702606),(1091,2398346977998698528794),(1094,216198623187427342),(1095,15570763929),(1098,8855364976074834567182),(1099,3121505),(1100,3394610785512126373919),(1102,3514721),(1104,4612095889978306289712),(1105,31738103154494604124217358),(1106,19260997712),(1108,414379548592275504),(1110,3383643),(1111,2892123),(1112,6973711533054328791094),(1113,3416379),(1114,2580767),(1115,1134987379708313724),(1117,9335079443522806939842),(1118,3416445),(1120,14315123807345938333762),(1122,16980418748),(1128,2398346971951317434382),(1129,3383631),(1130,508955141706694670),(1131,3416411),(1136,837755299443515453),(1137,292764765326139406),(1140,95668787273862),(1141,837756402579324955),(1142,106115489980585),(1144,3481969),(1145,94905289007684416478355482),(1146,1585335795895197713),(1148,9335151499467107565724),(1149,11142315338119445266446),(1150,2398346971951317467150),(1153,1715904447336824858),(1154,76472970792326687528386754),(1155,3481963),(1157,14698438810),(1158,117570471193471488694116358),(1159,1139544860908855483),(1162,14020088508102268911676),(1164,13577366650333239574576),(1166,14094508216),(1169,7084387452663326171179),(1176,11806425149669825175577),(1180,120410617782426),(1182,414381198463688735),(1183,2213875024314985824270),(1184,1914091971287842864),(1185,1292566082363932698),(1187,8634067138824709456076),(1188,1441220604597829661),(1190,13356005721448725102666),(1191,3948013102772724670478),(1192,157234122448925),(1193,1558314196654440474),(1196,1657386792527913033),(1199,396360752975921222),(1201,1657386792527921231),(1207,414381199403401290),(1208,819742003801768075),(1211,563013731203350588),(1212,37783101309046965024546833),(1218,193521630543951),(1219,13577312604387052888111),(1223,508963938672181296),(1224,4612194984016132931663),(1225,37783212016548400826384464),(1226,76472970648196653763477643),(1230,1058466873409683661),(1235,986403780672577675),(1237,123615100291544634567647238),(1240,139104328810709),(1241,132505648160937),(1244,1139540462862344379),(1250,292766964886265882),(1251,1139544860908806301),(1252,13318999627365622546498),(1254,2535581007851665260734022372622370),(1255,626470204061682465020520759490),(1257,114859759752443190873432123),(1259,7383693401798483610300883088785451),(1260,12765628834750780817487),(1262,9335079443521531822237),(1263,1558361475721683018),(1264,14020088509751939129436),(1273,1139516821147566234),(1274,193522435817501),(1276,50582903840794),(1278,1058452027854921882),(1283,1974318),(1285,1139544862318362829),(1287,175934276116528),(1288,125358889861314),(1291,1441220604597854264),(1292,1441220604597854256),(1293,105565398483100),(1295,1139539913106481325),(1296,12323397934213797371978),(1304,1558361475654434842),(1306,123616834470152191827386402),(1308,4611978784841981575194),(1309,414381199000731722),(1312,4612208486566060326968),(1316,1441187618846318617),(1317,122105197422654854925770786),(1321,5111617873819207994622944683147311),(1327,9298140900131283918875),(1329,9298023808193931911324),(1331,106664641511558),(1338,1085473625619234989),(1340,12886392896),(1341,13825917006),(1342,13577312604388730609711),(1343,16107618416),(1345,14631223386),(1346,1876150),(1348,7600896314770914394139),(1349,8855274911783164182555),(1350,12215107614),(1352,16912924796),(1354,7600923336362504347663),(1357,564559297937638673671957897362),(1359,837768498281513018),(1360,986391134678106271),(1364,864790096045736000),(1365,131955220938833),(1366,138548934844507),(1368,414374601393823761),(1369,12322906976431257542726),(1370,12322906976431257542670),(1372,986391685037899935),(1373,138553096110173),(1374,1974499),(1377,8855491084563197567006),(1378,7969939295830436675730),(1387,227055258525727),(1388,1135026963468754974),(1400,12483739706),(1404,1080977172481056822),(1405,7600878300365559554063),(1406,4612208486566060294173),(1407,7121262955002826727478),(1409,69291121041790809157195973726378098714),(1411,414381199000559647),(1412,11806479219254303875119),(1413,15704965226),(1417,13355924648408021327914),(1418,16107069552),(1420,1139543211641249949),(1424,106664641683594),(1428,65893947393870761792094364),(1432,4612194984015327518780),(1433,1058466323049701515),(1447,228704525967391),(1453,1026919682631098536),(1455,927841584031326247),(1456,1491059),(1457,819735405792378983),(1458,100065357152390),(1460,80273610948723),(1462,14630674522),(1464,12483190842),(1466,1139544861982597307),(1468,15704416362),(1470,8633913996085943459883),(1473,27505239328232134907518990),(1474,98967590600806),(1480,1441214007528095791),(1483,355810761995763743),(1484,157235464757279),(1486,27808651491857247890653210),(1490,28789956634),(1492,562999986569568287),(1495,1558295504352665629),(1496,11584825526706189361181),(1500,122406174417886809864421391),(1505,176477723648031),(1506,10551947481162623344671),(1510,11142306355109513519118),(1513,76169411027718040785748122),(1514,27650629724),(1517,292766964282286097),(1520,1002758937318736161087940681743),(1525,564566551271195428713596698780),(1527,626470506071704371203474423965),(1530,15369650290),(1531,2914878330610391531537),(1533,7158165463545855164550),(1535,4169450600000951689263),(1540,4169378535259148582959),(1541,12214992912),(1542,12885426231),(1543,37782879876059934434238478),(1546,129357461045743320324849679),(1547,235851351547935),(1552,2914842299064660647967),(1555,1135035763588415581),(1562,1288061931101593614),(1563,3948013102773798428701),(1565,409871548636438542),(1567,1072128615400135867292757213198),(1569,8855491099955487432747),(1571,7600896314764337471503),(1574,12885844032),(1575,139102717927605),(1584,940910601039015841510602686524),(1585,32342160285471891861487630),(1592,4612194975218361819167),(1595,131957100494895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc25c855304c9 0xb9c09c85c5118a 0x13a40cf84eb0342 0x55c3db41b98372) (w 0x36c39d41578372 0x8ac40d81e10da2 0xc0c19f84b91016 0xac2e288c50936)) (q (w 0x13a40cf84eb0342 0x68c5fa84310f6e 0xcfc25c82648347 0x6842ad85c5118a) (w 0x68c274819f09d6 0x6e624d89848347 0x202a0d1c1390345 0x1ff420883f31142))) (q (q (w 0x1edc27584e50aae 0xac12181a30ee6 0x67c0d0819b1552 0x156409c8157103e) (w 0x133416180be838f 0x1b14321889d142e 0x202c25089150d8e 0x139c27584e507e6)) (q (w 0x1dcc1858157103e 0x6840cd8aa90346 0x71c40d87b7033e 0x4e41fb40bf8272) (w 0x2a1405f84eb09ca 0x2fc00c8a84817f 0x4e621782f2817f 0x55e067801902e5)))) (q (q (q (w 0x1d1421582bb07d1 0x1a842ad802b0ac2 0x6439787310e72 0x1cb439f85530e82) (w 0x15c02a82cf0322 0x192c09c83c90796 0x5ce058846501ba 0x66e040841f0811)) (q (w 0x192c09c817302ae 0x2c41b280dd08d2 0x11743614139817e 0x154c204841f0842) (w 0x22da0b9c0bf06ca 0x154c22c83271612 0x167431c804f0e9e 0x6543268155108e))) (q (q (w 0x224074875300be 0xfe40b980690102 0x37400c80b106ca 0x2de2044c0bf08ca) (w 0x16743dc855703c2 0x4e4044815681d3 0x213c08587e08113 0x1d3c427875c82af)) (q (w 0x18e402782ad108e 0xac19388770b3a 0x1d4c326855b0aa6 0x4e400c80b107f2) (w 0x309a0b9c2c301ba 0xc0c52085b90a4a 0x297c0e984bf0296 0x211c45e81510396))))) (q (q (q (q (w 0x161413786390c76 0xfa415980ab0a92 0x7bc361419585e6 0xb4c00881950736) (w 0xc042a982c308c6 0x1eaa0cac0bf0d42 0x10c40ca87c902ae 0xf041d683010032)) (q (w 0x15402583cb0792 0x33c23281390162 0x2240b982bb057a 0x4e6044817300ae) (w 0x16bc2d9831f0105 0xd940fc82f306fa 0xf041e4855b017e 0x4e404484650162))) (q (q (w 0xd9406e813917f6 0x2fc0cd40838162 0x20e23480828113 0x2b605681330f55) (w 0x22342ff89410351 0xf2c5b2413382aa 0x5ce0418b608273 0x20c5464195855a)) (q (w 0x20540ab87c08337 0x1e6c0ab8790833f 0x149420e81328343 0x884122806d1522) (w 0x156c53f8b0b0056 0x155c23281671816 0x1c06f85530336 0x4ce0b980b10106)))) (q (q (q (w 0x2aec4238679049d 0x29fc036822102aa 0x68e2ad802b1816 0x6a618f87e314c5) (w 0x5b40d480550601 0xdf45948035013e 0x2241e080570096 0x2fc1b2841f0102)) (q (w 0x65423281330346 0xbcc2a9819b0aae 0x1c06f846902e6 0x302a01ac0b10106) (w 0xc0c1918a7917b6 0x156c02b82fd0056 0x111a025c11b0812 0xfb41be84bf0746))) (q (q (w 0x2fc1b282f30096 0x302c1278a7e8097 0x1a40aa88470cf2 0x126c2a981670096) (w 0x113c16886c28097 0x119401a804b0986 0x5cc2a9819b032a 0x20c00380df08d2)) (q (w 0x2c1c54140078162 0x126c01ac43115e2 0x20c0ca8a828097 0x27e1108a908103) (w 0x12c01a80810942 0x6540cd8173000e 0x2bc2003c08308ca 0x126c04f40358086)))))) (q (q (q (q (q (w 0x8b423789c88097 0x218c1f1887d043e 0x19e440b87e50db2 0x1e5424f89c88103) (w 0x11c423782830f3a 0x21f420e85a1049e 0x19e42a98a7f0102 0x17fc42388f108ee)) (q (w 0x2a0c605806d02aa 0x3342ad802b0996 0x65404180b116ca 0x4c2040c0070336) (w 0xc7c18082f90282 0x10c42d086c30342 0xc0418f86c2813f 0x3c43f08150819b))) (q (q (w 0x20340ab87b9019a 0xeb41ea8371013e 0x154c043855b007a 0x20c2188021004e) (w 0x66c2ab819508ca 0xd94040841f000e 0x2d9405f817305e6 0x1e00380830162)) (q (w 0x1a010cb6105e5 0x5f43eb403d81b6 0x1c443e887d30f56 0xf40588b648103) (w 0x21e003808381b2 0x27e48c84c511e9 0x126c29183471521 0x23c424185651232)))) (q (q (q (w 0x2d8433c867d115a 0x133c47a804a819b 0x302c420841d019a 0xbf4056404b96c2) (w 0x2a4429285e10606 0x57c2278221155a 0x156c0258b611506 0x29fc5b082f306fa)) (q (w 0xf0402b8b0b1506 0x21c1e483cb00aa 0x1c218836508ca 0x2fc2a983ad007a) (w 0x21e01e829e8097 0x158c28784ed0421 0xc0c478890705fa 0x149424185e10cde))) (q (q (w 0x8841228a911576 0x2a0c53f8c0b0056 0x5840b28b0b0ab6 0x15c1be8161089e) (w 0x154c5b280550782 0x2c4218836506da 0x119406c83ad007a 0x1c025808708d2)) (q (w 0x4e401e8021017e 0xf400380b101b2 0xb940a18b748043 0x10ac0f183c303da) (w 0xfa443780bf05a2 0x91404f8a910856 0x32417980891816 0x1a845858a8314fe))))) (q (q (q (q (w 0x154c20485570816 0xf40588365011a 0x156c015808708ca 0x20c003802108d2) (w 0xf45b04007800e 0x107404f4007800e 0x2a0c6058a910043 0x1ea201eca7f1616)) (q (w 0x1cac3cd87911752 0x15605f837c8097 0x22ea041c0bf05b9 0x2fc00a4087817e) (w 0x4605f8010802b 0x273a044c0bf1421 0x2fc1bd408d817e 0x2b605f8844813f))) (q (q (w 0x2772058c0bf0965 0x2fc36040cd817e 0x4c605f890481bf 0x2d6a099c0bf1535) (w 0x2fc2704139817e 0x5ce05f89948287 0x18a0cac0bf17d5 0x2fc07a4063817e)) (q (w 0x66e05f81ec81eb 0x1120d0c0bf17dd 0x21541a54045817e 0xb3401480ec817f) (w 0xd741ad80968053 0x68e2d087e4812f 0x221a01ac2b10069 0x1eb438981e10612)))) (q (q (q (w 0x1f0c078812d023a 0x1fa40d187950032 0x71e258808c8353 0x1c4a0e5c2fb08ad) (w 0x51439887ad12a2 0x35431b80db08b6 0x8ca0f1c1a30f2a 0xd6c1ac83f108da)) (q (w 0x1043fa41ed8fda 0x78c3f486a1129a 0x198443982ad06be 0xd6c421865b0d22) (w 0x78e0f683590fda 0x7b60f185570fb1 0x156c3bd82430351 0x37431b83c90666))) (q (q (w 0x78c3ec81ed02b2 0x1e5400c87c30fda 0x78e2a981a98346 0x1cc403985550ef5) (w 0x1f640d4835b06b2 0x68c3ca80db03c6 0xd741ad8a3a8353 0x884505808883c7)) (q (w 0x2f5403541ed85a2 0x1424183f9115a 0xd5c1ad81ed0936 0x1ae0d487dd06ba) (w 0x1b2c3d6846d13a5 0xd6c1ac840103e6 0x68c3ca80190f86 0x197433986430942))))))) (q (q (q (q (q (q (w 0x22b435e86790cde 0x25e0d487dd012e 0x1dec04b80db0e61 0x25e0d187950aaa) (w 0x1fd20f7c1fd13a5 0x1fd2035c06b012e 0x78c23684a10442 0xd64002841112be)) (q (w 0x1ac3f687dd06b6 0x68c3ca804f07f2 0x36c3ca406b8352 0x55c39840978346) (w 0x1eb41ae835b012e 0x1ae0d487dd00d6 0x2ec204bc59d0fc9 0x25c03541a38612))) (q (q (w 0xa4077813880d7 0x25e26389468053 0x3be03a810902a5 0x241c20084f31625) (w 0x6a61d9866f0cba 0x10c402089530fad 0x1cbc08581a90912 0x1a843e7847f07f2)) (q (w 0xecc0f08c4d0a16 0x142c1fc8c768353 0x7b600281ec83c7 0x313423f83f90f8a) (w 0x128455841e383c6 0x1f5c02c815f0dae 0x78428583f903c6 0xfea02cc1a90766)))) (q (q (q (w 0x214c0a941418282 0x78e21d80548353 0x7ce06c80d3116d 0x1ac0aa8be102a1) (w 0x7f619682fc83f3 0x29241a682c900a5 0x10e40c140538d9e 0x16742d08025050a)) (q (w 0x84606a8a7e840b 0xd341a581c102f5 0x68a0e0c6430bbe 0x29fa0d1c951116a) (w 0x275c589421f8032 0x1ac016422d8766 0x8ce03585d2805b 0x12ba127c06b0ba9))) (q (q (w 0x1ac307425380d6 0x966035864484af 0x193a132c06b1181 0x1ac1b4426f80d6) (w 0xa2e03585cc8507 0x1aba147c06b0541 0x1ac4e642a180d6 0xaf603589aa8567)) (q (w 0x6aa0f2c06b03c9 0x1ac1b141ab80d6 0x7a603581e88583 0x2ee2167c06b0ac1) (w 0x1ac48642dd80d6 0xbce035849685cb 0x11ca17dc06b05fd 0x1ac0bf42ff80d6))))) (q (q (q (q (w 0x71603581c482ff 0x29fa035c06b0469 0x64211ac3f9009e 0xd140ed81418282) (w 0x6640cb81fb10f6 0x100c1cc81a50866 0x44c01582c307ea 0xae45cc43098032)) (q (w 0x4bc18480dd03f6 0x44c06d802b0e82 0x1f4c11a880314fe 0x6457f412f843e) (w 0x8d600c83ee843f 0x49c15cc0070931 0xf2419941278792 0x1f0409b87ba8613))) (q (q (w 0x286a18fc7ab0f7a 0x49c184811d0032 0x1a0c4398874824f 0x90c51c4309899e) (w 0x2c5407487b9105e 0x154c09380f10b3a 0x49c626855b0056 0xf2415c40e98032)) (q (w 0x269a074c0e90573 0x3a607483c9000e 0xe1c07283a108d5 0x1242043c0b5010e) (w 0xf240098087000e 0xae402680e9024e 0x1ea44bc86d2809b 0x1e943d187930f22)))) (q (q (q (w 0x2d65b080ae810f 0x4b42ab80e58d42 0x124a026c04d0572 0x24405740e9855a) (w 0x26c52f876e815f 0xae61698772824f 0xc8620288a30acd 0x1f5c1cc82c31389)) (q (w 0xcac5e980f10032 0x64143819d032e 0xaa415c419d8606 0x1ec2a988068553) (w 0x76c30c887b00ca 0x23a40cc83450282 0xaa420183f5034a 0x643eb8303033a))) (q (q (w 0xfd40fd40658056 0x1f43fb805e833b 0x67416682d30ee6 0x28c414a406580ca) (w 0x235c2ac86a10136 0x54413085fb102a 0x64405080f1116e 0x19414383f505aa)) (q (w 0xbe417481908143 0xb34169877303d6 0x1f5c14380a10586 0x19602780650032) (w 0x22dc195812517a5 0x6406880d703f6 0xb341698773050e 0xe62050c0650e8a)))))) (q (q (q (q (q (w 0x1b9c0af8bd30332 0x76c0fa802b17ee 0x22dc18181250602 0x28406883f5033a) (w 0xa1c0328745009e 0x6ca032c0190fae 0x4fc2de40a18b0a 0x248c3e840d18622)) (q (w 0x4fe208811881af 0x1674326821516c5 0xc2c02841b38c9a 0x11b402083bd116e) (w 0xa5411a83610576 0x195c0cb8b690882 0x15543ac81ff0d02 0xd940c2855b0ab2))) (q (q (w 0x7fe0d9874f0302 0x36c32582af0131 0x110400c87530486 0x15442ab859d0cae) (w 0x6cc0ff802b0402 0x266326818103b6 0x60625088a510fd 0x4d630e84b90269)) (q (w 0xef414c83970061 0x18e433c834d069e 0x140417989628063 0xc20d9c24d0492) (w 0xd342b385650426 0x211c00086390366 0x181c3448153070a 0x99414184a10902)))) (q (q (q (w 0xff455a8419099e 0x198434186ad07fe 0x1044238846f0c06 0x2acc17985648003) (w 0xc720d9c6610d5a 0xd341a782c7109e 0x6ce0d9864310e6 0x4142b385f902a1)) (q (w 0x61c0c4824f0a02 0x18d434483850366 0x1ac17d82830c0e 0x11bc25084a3093e) (w 0x1e403a841108e2 0x22bc08841878002 0x2a42fe4111899e 0x42c3d540a98176))) (q (q (w 0x242c59040bb8f92 0x50e1e281428313 0x4619e833b0021 0xaa0d9c47d0441) (w 0x1c23541ff846e 0x84e1c380548403 0xd1a0c4c1891541 0x6458542158a7a)) (q (w 0x45c15a802c846b 0x45e0f5802a805b 0x1b2a0f5c3070699 0x1441de424f84fe) (w 0x9fe108865680a3 0x5de0bc8177045d 0x1c343d180930f49 0x1f1a049c7990f22))))) (q (q (q (q (w 0x159a0bcc7c9178a 0x133a018c4110062 0x5fa141c40d0956 0xb1c2eb817f85f6) (w 0x1a8c01842a98506 0x78a018c63903d6 0x50e08e84930286 0x7120f1c2a9142d)) (q (w 0x2a2c1488c350936 0x1da440e82110e3e 0x53403d81190822 0x60c0c2828483d7) (w 0x636251818c830b 0x846121807b0641 0x60e14a82030305 0x2614236849b02dd))) (q (q (w 0xf343a74291877a 0xabe19980d501ba 0x49a0e2c1c502a5 0x2a2093c80700f6) (w 0x54451a843704ee 0x127c035826f0516 0x1d403c8111030e 0x6238800108de)) (q (w 0x6ca035c15b0f61 0xa4c31d4075800a 0x133c44b80f68153 0x95c34d822c81ef) (w 0x17ec24e85750d22 0xecc427893d02ae 0x157c2ce8b79102e 0x281a088c40d081e)))) (q (q (q (w 0xecc3b5815780f6 0x10b4088810b16f2 0x4462da855116e2 0xc2c07d81570859) (w 0x3ee0888b71044e 0x44616880ff03d9 0x55e4d98393153d 0x18e4446828b08a5)) (q (w 0x211c27b8383117a 0x41411180730bf6 0xac6238c630212 0x15443dd83b30aaa) (w 0x1ec43dc874d0f6a 0x53408887c10942 0x2f1427980c08213 0x15540158569024e))) (q (q (w 0x3064178807106a 0x2d3a088c1110aa2 0x424088830b0526 0x4265b680fb81f6) (w 0x1be2088c7df03d9 0x1d6c093c2a9019e 0x211c111415b9012 0x1a0c0ad8a170c72)) (q (w 0x23f411e823b0382 0x1554015807b03c2 0xc2c3fc88090562 0x203c3d98111102a) (w 0x3ee07d81090aa2 0x2c543b082430061 0x4265e288470b3a 0x1812088c4111751)))))))) (q (q (q (q (q (q (q (w 0x4262168b710212 0xe3c1c689b106d9 0xef4236800105fe 0x127424f8ad70cf2) (w 0x1d8420883b30a76 0x167458a8b79102e 0x128429d40018216 0x20bc208815b8766)) (q (w 0x167458a8b790002 0x42406e842d16e2 0xc82000cb6d01f6 0x53462381098486) (w 0x1ac30287bd0f62 0x22411041878f72 0x1fbc41c81b3842a 0x90c1908030842b))) (q (q (w 0x11dc0bb82150822 0x1ec2ff884700fe 0x2a450c407f978a 0x90c0d988070616) (w 0xac03f88030fb6 0x3ec0c380050ab2 0x1194020407f8002 0x13b407940a98442)) (q (w 0x1f042508991099e 0x1ac3dd80050152 0x1a843dc87b10f7a 0x10c432e8a2081e7) (w 0x11b4427819f0bfe 0x20e456b8679077a 0x135c418409b8136 0x2a404d84a10222)))) (q (q (q (w 0x26e00280f30d42 0x43c18586b51229 0x2a44008803100e 0x3cc35080050136) (w 0x1fe00080fb00fe 0x1fe440882110c09 0xa8204dc80d09a6 0x16e41408a17053a)) (q (w 0x211c45e88f10c72 0x55442e85fb0bfe 0x143427c40f38616 0x1ab435181c10d0a) (w 0xe044ac81ad0cb2 0x8cc132861109fa 0x924126821105ca 0x40e08181070eae))) (q (q (w 0x49a079c07901e5 0x5444e288470cf2 0x40c18588090eb6 0x1d5c126824901e6) (w 0x3dc29284ab094e 0x1405488150616 0x1fe440887b30562 0x20343ad880909a6)) (q (w 0x1fc04d86a1101e 0x2d84000c0fb0002 0x1284149829680ff 0x29ec53f8a910616) (w 0x2bc422080050366 0x403f85511506 0x22b423681148137 0x12844a988990ce6))))) (q (q (q (q (w 0x2c2c53d80c10766 0x1404a8af10216 0x56a060ca830d42 0x2c2c53d8a9115f2) (w 0x1a8400280950086 0x1fc54180c115e2 0x712000c0010136 0x205c3b0871b11d6)) (q (w 0x12e42ce8043829a 0x3ac0d0407f8936 0x193204dc30311c2 0x3ae0a180c181ba) (w 0x1c6c47589431869 0x1ec0a6809b01d6 0x15445bc81e10b3a 0x1b7a04dc5550056))) (q (q (w 0x2c640fb88e117ee 0x26cc6278b850a8a 0x78404d84790a06 0x1544015859d16f2) (w 0x2dc406a807f0aaa 0x1fe2aa802b00f6 0x26e02184ad0e35 0x3aa079c479041d)) (q (w 0x1674417809b0162 0xac03d80f301aa 0x403f8b710aaa 0x126c25c804280ff) (w 0x3ae42e89848087 0x211c17d863900a5 0x23ac61a893f10c2 0x50c1ec88e10e36)))) (q (q (q (w 0x1d8440b814d011a 0xeb404e40538086 0x28d2046c0f1092a 0xc4137825304ea) (w 0x17ec42383db1166 0x114404681530ed6 0x14c1c7885d077a 0x33c37e804301d6)) (q (w 0x1d8440b847f0b6a 0x19342ac8b150822 0x3aa021c59d01ba 0xb1c2e840538936) (w 0x33c51a86fd0b0e 0x2360a1838f03d2 0x26c3ab80531662 0x10c417830b0a4a))) (q (q (w 0x2c542088761102e 0x374326855916f2 0xc22021c0d50b3a 0x14e208849b0972) (w 0x15c00881b1046d 0x47402e84950296 0x33c21d80ab02e2 0x22c02980450406)) (q (w 0x3743268559162a 0x126c04640118b3a 0x5f459887570e36 0x44417830b0a4a) (w 0x10c034806f0dbe 0x374326855916f2 0x406a8b71029a 0x10442ce8761102e)))))) (q (q (q (q (q (w 0xc2008c07f162a 0x4401582430046 0x2dc42ce8b150ec2 0x460ef842d00fe) (w 0x21e2018c02f0081 0xdd40528045073e 0x33c04480b700aa 0xdac02d82af1272)) (q (w 0xfc40c14043855a 0x27e4434849b08da 0x15643508045855a 0x1b5402180f100a7) (w 0x35409f806900de 0x5343de806b055a 0xaf402940438aaa 0x168c208813f00f2))) (q (q (w 0x155415887611056 0xc9a029c2ad01aa 0x1d9448e405d823a 0x2c42ac86a1050a) (w 0x16c2498939098e 0x1c7a018c2ad0062 0x4740d180450822 0xa1413980f1040a)) (q (w 0xc42ac80dd0d42 0x10c2aa80d500a6 0x1aea021c0010022 0x124c139858501e2) (w 0x1faa022c295057e 0x156424d830b1662 0x187409a87ef116e 0x3400980170f5e)))) (q (q (q (w 0x40a685550086 0x24e404481c88087 0x2f2029c2ad04ce 0x11b429181570416) (w 0x60a034c4cd0b6e 0x19e4034849b01ba 0x54c2fd8847117a 0x16143e0805301e2)) (q (w 0x1a841f98041052a 0x1ef420986d50aa2 0xab406a813f0232 0x27c0ae406980f6) (w 0xdd2035c2ad05a2 0xeb4044807306fe 0x1be15684991272 0xbb4178830b0ad1))) (q (q (w 0x1544350829504e6 0x7aa03fc2ad00d6 0x17ec459807f00ba 0x4fc03780f102a6) (w 0x176034807b055a 0x126c0f0830b0435 0x1a0445b858501e2 0x4d409f827f0aa2)) (q (w 0x1ebc07f890b0c3a 0x341b28013002e 0x10c015807b00ba 0x360008011029a) (w 0x1f6c0298abd0509 0x7842a888008027 0x1ec42fd88b305de 0xc2c00980f102a2))))) (q (q (q (q (w 0x1554035802b100e 0x3182009c7b10fb6 0x1d642fd8145117a 0x3a406e849b02aa) (w 0x10e0a680f11512 0x9cc015802f0509 0x22cc31c82ed1722 0x10c0a985fb108e)) (q (w 0x1ec4403830b1006 0xb3c0a288008087 0xc406e802b0eb2 0x1ec43fd80f11512) (w 0x1f6c035880701aa 0x126c48185ba80bb 0xa54022858504e6 0xab4350871d07e6))) (q (q (w 0x1a63ed806b100e 0x15640158ba51829 0xc2c021805d00d2 0x4c401806b100e) (w 0x1ec43ed814d01aa 0x360008011001a 0x462d980f5042d 0x3400083350169)) (q (w 0x10e00c80e48027 0x1041f4830d0519 0x19e414786ca80bb 0x211c20d8417117a) (w 0x54402580698bf6 0x5343d484a10a4a 0x1e6c3d2879d046a 0x1e842ce804303ce)))) (q (q (q (w 0x6c02e404b8032 0x1e842ce804b0037 0x12e01a86a10032 0x6cc548407f8ab2) (w 0x2be457d80050302 0x155c3cd8797029a 0x6401a80e7004a 0x12e03f802b0096)) (q (w 0x2d40f3407f8aaa 0x23601a86a10032 0x6aa04dc55315f5 0x254c47d80a7076e) (w 0x22cc46b847705e2 0x17ec2ff820d061e 0x21fc5c18077127e 0x1e6c3d484a10136))) (q (q (w 0x1e7404680b50496 0xac0f080350f42 0x64350823500fe 0x12a03bc04b029a) (w 0x2bc2025c0770aa2 0x802025c04b0032 0x1de02a83870106 0x2f3203fc2450041)) (q (w 0x23612a824500e2 0xaa04dc1e1140d 0x6d4015409d8362 0x2960fa802a813f) (w 0xaa055c22511d1 0x8941cc402f805e 0x2d6099802a8163 0xaa072c8ed0055))))))) (q (q (q (q (q (q (w 0x89438a40b38166 0x3ae112844481cf 0xaa079c1130055 0x8940e640f584c2) (w 0x3ee19c802a81ef 0xaa00fc01f0055 0x6400d402b8062 0x91403883208037)) (q (w 0x1e843d28af90f32 0x6430285510aae 0x1cac0b286d30f46 0xc600c80350096) (w 0x10e018850b0085 0x1a845b0824b0035 0x6e00c80310a16 0x584386821f02f9))) (q (q (w 0x32c26740ff8032 0x227405c8baf13ea 0xec431785f50ce2 0x2d8404d817505de) (w 0xc4c0b186ef0f3a 0x5843868101095a 0xc43d480ff0f4a 0x643c8804b0e56)) (q (w 0x6c021879b006a 0x1200dc019006a 0x152018c1b300d6 0x10e1d380891362) (w 0x227431c86bd03dd 0xa3a025c62f0c56 0xdcc0e3409b8582 0x2e4109846a8173)))) (q (q (q (w 0xefc09840b98112 0x19a05cc0b906e2 0x97a033c525062e 0x1761f4805d054a) (w 0x148c44e81b9068d 0x32e5c883490c82 0x105424d852317fd 0x32e06583030852)) (q (w 0x3fe39787410e6a 0x21a080c06b03d9 0x1e9400d86d3083a 0x6c06b4087806a) (w 0x1a845b0805c81af 0x1e8c16780350f52 0x1e743c887930aae 0xa2401a87a50036))) (q (q (w 0x3132081c55300bb 0x110c32641078036 0x13406e859d0172 0x20ba05cc1030aae) (w 0x167412e410f859e 0xa2408380b916f2 0x40c06e827f0aae 0x4d407140b9809a)) (q (w 0x13405c80170f5e 0x40c06e82890036 0x9dc09140178aae 0x63c30d82dd1166) (w 0x2f0c43b82c90092 0x1bf44438305060e 0x205c40688591706 0x90c0f080cf0ec2))))) (q (q (q (q (w 0xd458a8b790b3a 0x2dc414485570206 0x5e2178017020e 0x193407181350409) (w 0x6c026843d0e9e 0x1a8408180dd0512 0x102024c0170aae 0x44635080b9800e)) (q (w 0x63a089c557002e 0x23ec11482dd047e 0x22cc15341158356 0x54458385fb014e) (w 0x6c3e480bb0f56 0x25641d88084814f 0x1a8c2428953099a 0x187c42b88d7113a))) (q (q (w 0xc3c05381150c36 0x149425081d70622 0x1d4c01d81130fae 0x35c05d87c902b2) (w 0x1f2c3e987cf0fa2 0x37400d87ab0ea2 0x155c00b80490512 0x13d434740858206)) (q (w 0x29e12182a309e2 0x22f406bc28f0999 0x1a9420d8417113a 0x4662b1898f0d56) (w 0x35a091c84703f1 0x35e33c86bd07c6 0x13fc27e818f0246 0x49e18b83150232)))) (q (q (q (w 0x1f0429284a1063e 0x1ee43d982430222 0x1d343da87bb0f7a 0x902098c2890036) (w 0xf7c20d8417115a 0x228401d810b0c72 0x309c4078a190616 0x1992085c8350d02)) (q (w 0x9bc46b849d086a 0x1e2c0a8841b0bf6 0x175c067870505f6 0x45429384f1034e) (w 0x1dc401d80a70546 0xee12181e1104a 0xc1c01d8c170c3d 0x297c40a8887060a))) (q (q (w 0xee14481e10486 0xc2c27183df1011 0x6c071803b059e 0x564144824301ba) (w 0xec40b810e8077 0x90c08981590216 0x4c406e828907f2 0x155c00b8049010a)) (q (w 0x284368403b8206 0x20e418584a10436 0x310c40881d30172 0x12404281310076) (w 0x5c2ab86a10512 0xb3c05c87448077 0x1ce439787410e7e 0x1a8400b803b0e5a)))))) (q (q (q (q (q (w 0x5e14485570036 0x5a01dc29900cd 0x154c02e80db0aa6 0x1e4c009872a802f) (w 0x12600b80350036 0x5c00d800d085d 0x2024c1070092 0x6c3c9872b004a)) (q (w 0xc202ec017006a 0x19e00d87c5002e 0x1f24042c2ad027d 0x2a5403387d70302) (w 0x1f4c39787c7027a 0x5c302801b0f56 0x227414840678092 0x286445086410e6e))) (q (q (w 0x104412180ff0e8a 0x1cb439987350e82 0x12402e8067001a 0x19e00b801b0c0a) (w 0x1f1c05d814f0f91 0x2a2071c01b002e 0x1f1400b806b000a 0x4740db41038036)) (q (w 0x343e2802b020f 0x1aa2015c0170036 0x1f24250899109de 0x40c3eb80810056) (w 0x1f4409e87cf0d42 0x343d587d30f8e 0x17400b80670036 0xfcc002402b8092)))) (q (q (q (w 0xbe168802f0152 0xc2c15686a10089 0xc2c598849b15b2 0x1cfc01787451586) (w 0x1cb439787350e82 0x5c033801b0056 0x214071402b8092 0x1f1c3e8813d152a)) (q (w 0x19c00d800d0fa6 0xac024805d002e 0xb3c07f8744805f 0x1ce439787410e7e) (w 0x124015802f0e5a 0xae00b801b00ce 0x1ea4043815f0125 0xbe0158017006a))) (q (q (w 0x1165b080db0055 0x252024c0db16c1 0x143cb80310d42 0xbc00b8035004a) (w 0xac06d80450c0a 0x228406587a8805f 0x2be401282430f36 0x6c3c987910f32)) (q (w 0xac06d8017006a 0x1e92017c02f008a 0xac01a802f01b6 0x1e842ce80248057) (w 0x5e4397402f806a 0x11600b801b0f56 0x9202eca070055 0x6c00680010026))))) (q (q (q (q (w 0x1e4a000c017006a 0xd400d8001019e 0x23cc2a887d08027 0x17ec45981070e22) (w 0x1eac03780f102a6 0xd43c98a950f8e 0x1f3c2ce81010fae 0x174000801b0056)) (q (w 0x11bc04d4067802e 0x1334068840d081e 0x60445988bd0cf2 0x17ec42380590942) (w 0x19c02280bb0f92 0x157c2ce81010fae 0x1f1c3e587ab0056 0x1f3c00986f3152a))) (q (q (w 0x6c00b805d0002 0x4e2a8802a8003 0x18e411d823d03c5 0x18bc3158a39113a) (w 0x9cc02982eb01e2 0x1a8439f828503c2 0x1cd439c87250026 0xd4395805d037a)) (q (w 0x167408087450616 0x1cb401580170e7a 0x11600d80010e5e 0x11c423785310541) (w 0x8ec454813b07be 0x11bc13c40538616 0x166185824f1482 0xb24163805302f5)))) (q (q (q (w 0x1a1c5ce80a300b2 0x154439f81f103c2 0x11439b8ad90096 0x167408087450616) (w 0x6c39787390e5a 0x6f439e80170e6a 0x401a872b00ba 0xa0c0bf40018056)) (q (w 0x12e12c8a4a808b 0x294a029c0490001 0x4015810102be 0x1e4400d879300a6) (w 0xbc3cd80170f32 0x281a029c05d006a 0x1e8c1d9818d16fa 0x1c34017879b0026))) (q (q (w 0x6c3c9802b00a6 0xd400b87990f22 0x1cca000c00101b6 0xd43cb8017001a) (w 0x36000801b0f8a 0x401a80db0f2d 0x361738001801a 0x9b2009c6750001)) (q (w 0x4047832501ca 0x6e1948000802f 0x2015c2cb0001 0x4ac000402f825a) (w 0x14e08f8000806b 0x202cc1290001 0xbdc000405d824a 0x1be17a800080cf))))))))) (q (q (q (q (q (q (q (w 0x2040c11b0001 0xbe400040858242 0x23e17e8000810f 0x2049c32f0001) (w 0x3413d40958602 0x28e14380008137 0x2054c1170001 0xc9400040a5814a)) (q (w 0x34619680008177 0x2071c2d70001 0x2c400040e58682 0x3fe4fe80008163) (w 0x2081ca1f0001 0x3f400041079162 0x42e4dc800081fb 0x2087c9a70001))) (q (q (w 0x27cc00041138786 0x3600681e4822b 0x208bcab90001 0x2ccc000411b8412) (w 0x47e1fd8000823b 0x2090c4030001 0x6bc00040b38166 0x4a653a8000824b)) (q (w 0x2095c1730001 0x39c000407d80fa 0x3ae075800081cf 0x2096c1910001) (w 0x243c0004131832a 0x3e00780008267 0x2031c0630001 0x70c00040f381e6)))) (q (q (q (w 0x4ee1d48000826b 0x2027c04f0001 0x3b400040f581ea 0x26004800081db) (w 0x209ec1fb0001 0x3dc000414384da 0x246048800081ef 0x20a2c9c70001)) (q (w 0x3ec000414d84a2 0x7e00f800081f7 0x2014c0290001 0x7f400041418282) (w 0x1960328000829f 0x2097c12f0001 0x6240004153833a 0xa1403380b68003))) (q (q (w 0x181435080a50512 0x2d84035406796c2 0x16a41aa406b8512 0xdc449c80bd00de) (w 0x4e00980b5012e 0x3a449c8149012d 0x142047c2ad011e 0x2a4458587cf0432)) (q (w 0x11b42d485a114f6 0x14c017802b07e2 0xeec0e58013011e 0xab4057828507e6) (w 0x1814350812f004a 0x1ac144806716c2 0xb4c04e80ec8027 0x4940628170805f))))) (q (q (q (q (w 0x2a401480fb0272 0x146009802f0032 0x3d401a859d0181 0x240098051012a) (w 0x9c0ff40358026 0xd140c9821d013e 0x10f408f842501ea 0x18c01a80a301fa)) (q (w 0x1814350802f00a2 0x4e50380130032 0x5e08a80a9002d 0x1a0c083803f090d) (w 0x132c1de83b312de 0x11b453d8b0b1506 0x38411881450606 0x4bc03a80050852))) (q (q (w 0x2d8416880410862 0x5c14486050d42 0x1421440178026 0x5c5b083e900de) (w 0x4c14486050d42 0x414103800c800b 0x2ad44a9851300f2 0x234c45686c901de)) (q (w 0x2cc4341867910e6 0x14941d984a1099e 0x2c2c5488a830822 0x2a343028a7f14f6) (w 0x1600980050512 0x12006c0cd0295 0xa407d4005940e 0x34405940178152)))) (q (q (q (w 0x240434015802a 0x5c2ce8b8501a2 0x56017808b002a 0x113445685750905) (w 0x12844c2800b0cf2 0x2de4406882f0766 0x3cc00a859d085a 0x1430282890026)) (q (w 0x2c0c14b400b940e 0x50407883031576 0x10c400b812d023e 0x1a841f480e501aa) (w 0xfe405180130c0a 0x2c50380f3009e 0x3132002c01f000a 0xec23d400b8032))) (q (q (w 0x12009c24311a2 0x6c12f401598ee 0x8bc0d280ec802f 0x25409581db05a6) (w 0x35406e80090c9a 0x17740aa4009800a 0x167403d80090c3e 0x5c2004c00516c2)) (q (w 0x374067864d0102 0x3542ce80090032 0x215c14d400996c2 0x2e140788639029e) (w 0xb4c16681a9069e 0x24216401b8586 0x8f415480be8013 0xd3200fc0450476)))))) (q (q (q (q (q (w 0x11400f834f0a42 0x1bf442386390cf2 0x1d8403d80cf02aa 0x19e400f4029902e) (w 0xa4417402f8c72 0x24005842d0b3a 0x262178b61000a 0x20400640298aae)) (q (w 0x30c03081710126 0x6c15580ec801b 0xa00dc82b0486 0x1b2c20b86fd08de) (w 0x101c53e80cf072a 0x6c41785250026 0xac430186830d5a 0x1934026880d0ec2))) (q (q (w 0xe41580dd01aa 0x5c06783770019 0x2d8406a80190086 0x36004804d074e) (w 0x278423685850d85 0x22f444e84a10d96 0x20ac417863b0c82 0xf740cc80aa8027)) (q (w 0x4c43b82c301da 0x1b436f800d1056 0xa45bc800b0006 0x193402683a7101a) (w 0x3742ce800501aa 0x242a9800916c2 0x762001c049085e 0x299c0734009895a)))) (q (q (q (w 0x2e06c8005009a 0x12006c0030061 0x4e001804f1732 0x5e37b82c50f31) (w 0x21dc31c802314f5 0x4bc0028a79151a 0x2be4190401b8006 0x90c03d8c210f42)) (q (w 0x5c0028003025e 0x1bac162872a802f 0x5e00d8a79002e 0x1e74377801f0f51) (w 0x132c40b802e8037 0x5dc00d85a11522 0x211c23b86390cf2 0x1ec4718b990bfe))) (q (q (w 0x5e2a880168037 0x4bc14882470f91 0x4c42386790aa2 0xc032804f0e5e) (w 0x50200fc00d002e 0x6941a2822f03b6 0x4840a98199032e 0x8e00280030162)) (q (w 0xd2c18180dd0279 0x11dc31c80230586 0x1ec00985ff108e 0xa60028003009e) (w 0x126c56c846d02dd 0x15440978c0904fa 0xd6001804f000a 0x90c0a081db0c31))))) (q (q (q (q (w 0x6941818741068a 0x54c2a88199032e 0xd416180b10242 0x14001801f0052) (w 0x4ba00bc00d002e 0x1400181010196 0x2dc0078970803f 0x29e400f8a7a801f)) (q (w 0x6e162801a803f 0x211c27b802f172d 0x2a0c1d98b9900e6 0x1d243ce80250f42) (w 0x2c2c54884cb0036 0x7c53d8003000a 0x261a00dca79002e 0x14561812f10e2))) (q (q (w 0x6c546401f8006 0xc35080fc8037 0x2762014c01b002e 0xa1421887c90942) (w 0x1a8402780a301ca 0xa403280170fa2 0x4c2fd88d70006 0x17c07b40358036)) (q (w 0xb0c1a5830300fa 0x13c002807b0046 0x18e42ff84770006 0x5c01a8013108e) (w 0x54a009c01b0052 0x7c1a482c30606 0x13c0028ac3025e 0x283c058401f8006)))) (q (q (q (w 0x22b44d98643005e 0x25bc241846d0ce6 0x10c439b8ad903e2 0x1455e80e5050a) (w 0x1ce4392804f0146 0x1bac0018065003e 0x5c01480130e5e 0x5e06d80138036)) (q (w 0x264000401b94f2 0xab4069811d01b2 0x128426f400180b2 0x1d7413181f30e96) (w 0x2a0a00fc0d301b2 0x190444e8a91048e 0x7c09d83031722 0xc4097801b000a))) (q (q (w 0x29ec00180130002 0x25c0a48116803f 0x3a405b893900ae 0x8e02c82ad0666) (w 0x86200ac01f0029 0x277c15f401f8072 0x290431c8585115a 0x1284558801f0696)) (q (w 0x2a0c2d082c50766 0x1458584cb1522 0x277c0ae40298006 0x18e42368585115a) (w 0x12844a483e115fa 0xf6402583de805f 0x11c42d780110b0a 0x25da008c46d08de))))))) (q (q (q (q (q (q (w 0xb1c008896f0142 0x1c3418c802f0586 0x128455886d302be 0x1bbc3d4879b0766) (w 0xa43a4879d0f46 0x16c0118abd000a 0x29ec00185510202 0x5c00a801b0026)) (q (w 0x29e2009c5570023 0xc00883f9009e 0x1a8405c8010802b 0x10fa00bc0030026) (w 0x9c1df8409015a 0x2b1401580890716 0x13c1568091050a 0x6e026800307f2))) (q (q (w 0x9e00880130d42 0x140415b818b0135 0x18943458395037e 0x7e448c8a7d020a) (w 0x211c31488f102a2 0x24c43b086390c7e 0x90c00185a1058a 0x4da014c525000a)) (q (w 0x63c4a683150902 0x29f40ee84ed09fe 0x23c40a881f9014e 0x18fc42388570d92) (w 0x35a017c5250c72 0x128408c812309fa 0xb241638317031e 0xc017834f069a)))) (q (q (q (w 0x1d2429280050486 0x2a0c01487a10f3a 0x13c5858a910996 0x2a34001801107f2) (w 0x13c00a812f0026 0x5c001801107f2 0x5e0088553004e 0x3aa013c0030221)) (q (w 0x1402c804d01b2 0x4400b80130006 0x128400f81368053 0x2c2c0138a910042) (w 0x90c0148a830026 0x154c1fc804f14fe 0x540018011002e 0x4da00fc5a1000a))) (q (q (w 0xf4250815f08aa 0x4c58580271522 0x29fc12180291506 0x5c2a983f9009e) (w 0x1400a80030022 0x1ec09f4011803e 0x4e002873d0ffe 0x44002824b18ed)) (q (w 0x1684009400d801a 0xc1568551025e 0x2a446388a828027 0x3400c800514f6) (w 0xc0088551025e 0x4400c8a8d0026 0x9140b58c0a8027 0x2be461d83210e1a))))) (q (q (q (q (w 0x1e643d080250f36 0x64009872b15f6 0x442a8812f000a 0x9a406f40138006) (w 0x1bc2d4812906aa 0xab414283f3158a 0x24409a8019001e 0x303c34e8c0a801f)) (q (w 0x2a4454185a1003a 0x31dc006800f0032 0x1403d86a10006 0x29ec0088013046a) (w 0x302a007c0110032 0x6400e8c0f028e 0x54012879a802b 0x1e643d487a30032))) (q (q (w 0x3400c800f15f6 0x4c00280030022 0x360088019151a 0x3e00185570221) (w 0x43434e4013801a 0xafc23686be802b 0x302c00a8431158a 0x149439e880d00fe)) (q (w 0x29fc2d080910036 0x6400282351522 0x155c35085530026 0x56008800d0006) (w 0x5e00c80f9028d 0x12840a8806913f1 0x1403f8c0b002e 0x64292879d0006)))) (q (q (q (w 0x1e8c3d2801b0f36 0x1a8400a872b0f52 0x4400c85530aae 0x1b7a006c013001a) (w 0x20ac46a807102ca 0x2ac436f40138ffe 0x1c6c41784ad02ca 0xc6c2dd40158ffe)) (q (w 0x9c40ea82b30b0a 0x22f4236846f08e2 0xb200bc1bb0cf6 0xed40b28c0b00e2) (w 0x2e1400b8013075e 0x154400280ff029a 0x1c6c3b088170822 0x1a0c2f781610b42))) (q (q (w 0x155c00c8a7b130a 0x36432640138006 0x302a00bc05d010a 0x5c009401b82ca) (w 0x2a4426585a11506 0xc4000812f1576 0x155c00681610032 0x600180110aa2)) (q (w 0x2ec16883f311f1 0x2c011401386de 0x52005c00300b2 0x29ec2d08a830766) (w 0xdbc00582350032 0x340b086a10026 0x400280030022 0x168436c803c802b)))))) (q (q (q (q (q (w 0x154c002801902ca 0xdbc009800b002a 0x44001800d02c2 0x6a000c0010d42) (w 0x18843d08005011a 0x155c3cc89850d06 0x1e6c25185510f4a 0xc0b0870d004a)) (q (w 0x4400680010032 0x154c19b87988017 0x594369807f025e 0x128c00280130f52) (w 0x58438680250f36 0x8d435080190006 0x4008800d0016 0x126c1e8864a8003))) (q (q (w 0x31c08e81848017 0xc000825b055a 0xfc4005816e801b 0xc156811d000a) (w 0x20c25a899c8017 0xab409780c70016 0x29ea005c0010006 0x4bc0028c0d05b6)) (q (w 0x2be408440118006 0x1e4c3cc8afb0f42 0x14001812f0022 0x2008c557151a) (w 0x15440088013819e 0xc14f80408023 0xf9c26340158d42 0xa140158183021e)))) (q (q (q (w 0x412d82ad018e 0x1a8400bc0030396 0x1cc53d4015802a 0x24e41bf83ad00ee) (w 0x11f415683750666 0x1a840e580050002 0x4400a80530006 0x6e0b38000802b)) (q (w 0xc020800700e9 0x6c38d40078002 0xf454885a10012 0xc09782431616) (w 0x1a840038a79000a 0x66a004c011002a 0x44c000803708fa 0x30dc53d401b8006))) (q (q (w 0x7e002871b0aa6 0x29ec00e81671815 0x154c00eca830002 0x2a0c54885a1003e) (w 0x1a84004801b1616 0x4da004c0150022 0x1ea42508525024e 0xc3d280070486)) (q (w 0x143cd879d0e92 0x154c03a40078f42 0x1c3200dc0010006 0x2bec3cc801d129e) (w 0x1ea42a9879b000a 0x1e8c35080070036 0x4400a80090f26 0x2003c013151a))))) (q (q (q (q (w 0xb7a003c0070192 0x30fc4698b5f008e 0x15941bf86ad0d46 0x73c07882390756) (w 0x15408a811b03a2 0x146407181430106 0x9ac16c85230a7a 0x8ac099810b0206)) (q (w 0x2aac019812f0016 0x122c00180190aa2 0x4003816d000a 0x240808c768013) (w 0x40b18003000a 0x2004c00f000e 0x5a005c00702da 0x1a84004800102d2))) (q (q (w 0x2a32006c007001a 0x40b48abb112a 0x3400480070032 0x1600580050916) (w 0xb8c098400f8aa2 0x5a417081130252 0x14350800d0002 0x58c0078003000e)) (q (w 0x302a002c0070002 0x13ec2c28993083a 0x223c3008a910a4a 0x2c0048019025e) (w 0x155c11a800105c2 0x2aec00380050006 0x1c0b48009001a 0x600285530002)))) (q (w 0xd94000400386ce 0x16840728796800b 0x400180050b3a 0x10fce) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h48 h59 h75 h80 h95 h107 h112 h115 h119 h124 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4109,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1075,(R (R Z1984 u47 47) u55 55),Z3465⟩,⟨Z330,Z1267,Z2285,Z3763⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),(R Z2671 u60 60),Z3936⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,(R (R Z2961 u123 123) u125 125),Z4024⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4147,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u82 Z1120 82),Z2044,Z3543⟩,⟨(R u1 Z411 1),(R u18 Z1306 18),(R u48 Z2332 48),Z3823⟩,⟨Z656,Z1528,(R Z2751 u125 125),Z3958⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),(R u63 (R u59 Z3036 59) 63),(R Z4044 u115 115)⟩⟩,⟨⟨(R u1 Z207 1),Z1190,(R u107 Z2102 107),Z3618⟩,⟨Z472,(R (R Z1389 u95 95) u123 123),(R Z2377 u112 112),Z3875⟩,⟨(R u80 Z700 80),Z1548,Z2789,Z3977⟩,⟨(R u18 Z981 18),Z1882,Z3221,Z4064⟩⟩,⟨⟨Z277,Z1222,(R u98 Z2157 98),Z3688⟩,⟨Z565,(R u124 Z1439 124),(R u34 (R u18 Z2560 18) 34),Z3913⟩,⟨(R u80 Z806 80),(R u98 (R u65 Z1689 65) 98),(R (R Z2880 u55 55) u64 64),(R Z4005 u115 115)⟩,⟨Z1038,(R u34 Z1918 34),Z3341,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1082 18),(R Z2006 u111 111),Z3493⟩,⟨Z336,Z1277,(R (R Z2302 u47 47) u61 61),Z3794⟩,⟨Z633,Z1503,(R Z2696 u115 115),Z3942⟩,⟨(R u18 Z890 18),(R u107 Z1781 107),(R Z2989 u60 60),Z4029⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z4153 u115 115),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R (R Z1151 u31 31) u55 55),(R Z2058 u112 112),Z3572⟩,⟨(R Z429 u11 11),(R u82 Z1325 82),(R u48 Z2342 48),Z3830⟩,⟨Z660,Z1533,Z2757,Z3963⟩,⟨Z935,(R u98 Z1841 98),(R u124 Z3113 124),Z4049⟩⟩,⟨⟨(R u65 Z226 65),Z1197,Z2115,Z3633⟩,⟨(R u107 (R u75 Z545 75) 107),Z1411,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3881⟩,⟨(R u80 Z713 80),Z1617,Z2800,Z3983⟩,⟨(R u82 Z999 82),Z1893,(R (R Z3226 u125 125) u128 128),Z4069⟩⟩,⟨⟨Z300,Z1226,(R u107 (R u75 Z2211 75) 107),Z3726⟩,⟨(R (R Z590 u11 11) u16 16),Z1455,(R u98 (R u82 Z2586 82) 98),Z3918⟩,⟨(R u80 Z815 80),(R u34 (R Z1729 u2 2) 34),(R u119 Z2892 119),Z4009⟩,⟨Z1048,(R u98 Z1937 98),Z3397,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1089 18),(R u48 Z2019 48),Z3505⟩,⟨Z347,Z1286,(R (R Z2323 u111 111) u125 125),Z3803⟩,⟨Z639,Z1509,(R (R Z2722 u55 55) u61 61),Z3946⟩,⟨(R u82 Z901 82),(R u34 Z1802 34),Z2997,Z4034⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4158,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1156,Z2064,Z3596⟩,⟨(R u75 (R u65 Z447 65) 75),Z1341,Z2361,Z3849⟩,⟨Z666,Z1538,Z2773,Z3967⟩,⟨Z948,Z1860,(R u124 (R Z3121 u123 123) 124),Z4053⟩⟩,⟨⟨(R u65 Z233 65),Z1210,(R u34 Z2128 34),Z3642⟩,⟨(R u75 Z550 75),(R u124 Z1427 124),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3900⟩,⟨(R (R (R (R Z747 u11 11) u16 16) u31 31) u47 47),(R u80 Z1644 80),(R u127 (R u119 Z2834 119) 127),Z3987⟩,⟨(R u82 Z1009 82),Z1900,Z3321,Z4074⟩⟩,⟨⟨Z310,Z1233,(R u48 Z2241 48),Z3739⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R u59 Z2603 59),Z3924⟩,⟨(R (R u80 Z826 80) u112 112),(R u98 Z1735 98),Z2912,Z4015⟩,⟨Z1058,(R u98 Z1944 98),Z3445,Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4142 u115 115),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1108 82),(R u48 Z2026 48),Z3536⟩,⟨Z369,(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3810⟩,⟨Z651,Z1516,(R u119 Z2730 119),Z3951⟩,⟨(R u82 Z907 82),(R u34 Z1814 34),(R u124 Z3007 124),Z4038⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4164,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,(R Z2088 u43 43),Z3614⟩,⟨Z460,Z1369,Z2365,Z3866⟩,⟨Z681,Z1542,Z2782,Z3973⟩,⟨(R Z967 u115 115),Z1874,(R (R Z3199 u61 61) u64 64),(R Z4059 u115 115)⟩⟩,⟨⟨Z244,Z1214,(R u98 Z2145 98),Z3680⟩,⟨(R u107 (R u75 Z556 75) 107),(R u124 Z1433 124),(R Z2537 u115 115),Z3905⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2847 119) 127),Z3994⟩,⟨Z1021,Z1905,Z3331,Z4079⟩⟩,⟨⟨Z318,Z1259,(R u124 (R u107 Z2257 107) 124),Z3758⟩,⟨Z622,(R (R Z1495 u95 95) u125 125),(R Z2617 u55 55),Z3930⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),Z2947,Z4019⟩,⟨Z1069,Z1958,Z3460,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4110,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,(R u119 Z1990 119),Z3467⟩,⟨Z331,Z1268,(R (R Z2297 u47 47) u61 61),Z3764⟩,⟨Z630,Z1500,(R u124 Z2690 124),Z3937⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,(R (R Z2964 u123 123) u125 125),Z4026⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4148,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1126,Z2047,Z3553⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),(R u48 Z2333 48),Z3826⟩,⟨Z657,Z1529,Z2753,Z3960⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),(R (R u59 (R Z3042 u43 43) 59) u60 60),Z4045⟩⟩,⟨⟨(R u1 Z211 1),Z1191,(R u107 Z2103 107),Z3619⟩,⟨(R Z509 u66 66),Z1394,(R Z2378 u112 112),Z3877⟩,⟨(R u80 Z701 80),Z1551,Z2793,Z3978⟩,⟨(R u18 Z985 18),Z1886,Z3222,Z4065⟩⟩,⟨⟨Z281,Z1223,(R u98 Z2160 98),Z3697⟩,⟨Z585,(R u124 Z1440 124),(R u34 (R u18 Z2561 18) 34),Z3914⟩,⟨(R u80 Z809 80),(R u98 (R u65 Z1692 65) 98),(R (R Z2881 u55 55) u64 64),(R Z4006 u115 115)⟩,⟨Z1043,(R u34 Z1922 34),Z3357,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),Z2011,Z3495⟩,⟨Z340,Z1280,Z2307,Z3799⟩,⟨Z634,Z1504,Z2700,Z3943⟩,⟨(R u18 Z891 18),(R u107 Z1790 107),(R u124 Z2992 124),Z4030⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R Z4154 u115 115),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R (R Z1153 u31 31) u55 55),(R Z2059 u112 112),Z3589⟩,⟨(R u65 Z441 65),(R u82 Z1329 82),(R u48 Z2343 48),Z3831⟩,⟨Z663,Z1534,Z2762,Z3964⟩,⟨Z936,Z1850,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4050⟩⟩,⟨⟨(R u65 Z227 65),Z1199,(R u34 Z2119 34),Z3635⟩,⟨(R u75 Z546 75),Z1421,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3895⟩,⟨Z722,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2801,Z3984⟩,⟨(R u82 Z1000 82),Z1894,(R (R Z3227 u125 125) u128 128),Z4071⟩⟩,⟨⟨Z307,Z1227,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3733⟩,⟨(R u80 (R u75 Z597 75) 80),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨(R u80 Z817 80),(R u98 Z1730 98),Z2897,Z4010⟩,⟨Z1051,(R u98 Z1938 98),Z3405,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4130,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1094 18),(R u48 Z2020 48),Z3517⟩,⟨Z348,Z1288,(R (R Z2325 u111 111) u125 125),Z3806⟩,⟨Z647,Z1510,(R (R Z2724 u55 55) u61 61),Z3947⟩,⟨(R u82 Z902 82),(R u34 Z1810 34),Z2998,Z4035⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4159,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u119 Z1162 119),Z2070,Z3602⟩,⟨(R u65 Z449 65),(R u59 Z1345 59),Z2362,Z3854⟩,⟨Z667,Z1539,Z2776,Z3968⟩,⟨Z951,Z1866,(R (R u124 (R Z3122 u123 123) 124) u128 128),Z4055⟩⟩,⟨⟨(R u65 Z237 65),Z1211,(R u34 Z2131 34),Z3651⟩,⟨(R u107 (R u75 Z551 75) 107),(R u124 Z1429 124),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3901⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u80 Z1646 80),(R u127 (R u119 Z2840 119) 127),Z3988⟩,⟨(R u82 Z1010 82),Z1901,Z3325,Z4075⟩⟩,⟨⟨Z314,Z1235,(R (R Z2247 u43 43) u60 60),Z3741⟩,⟨Z619,Z1478,(R u59 Z2608 59),Z3925⟩,⟨(R (R u80 Z828 80) u112 112),(R u98 Z1736 98),Z2922,Z4016⟩,⟨Z1059,(R u98 Z1948 98),Z3452,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4144,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1109 82),(R u48 Z2028 48),Z3538⟩,⟨(R Z377 u16 16),(R u18 Z1302 18),Z2329,Z3813⟩,⟨Z652,Z1519,Z2733,(R Z3955 u115 115)⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),Z3016,Z4040⟩⟩,⟨⟨⟨Z194,Z4166,Z194,Z194⟩,Z1184,(R u107 Z2091 107),Z3615⟩,⟨Z462,(R u75 Z1370 75),Z2374,Z3868⟩,⟨(R Z694 u16 16),Z1545,Z2783,Z3974⟩,⟨Z970,Z1875,(R (R Z3200 u61 61) u64 64),Z4060⟩⟩,⟨⟨(R Z270 u2 2),Z1215,(R u98 Z2148 98),Z3682⟩,⟨(R u107 (R u75 Z557 75) 107),(R u124 Z1436 124),(R Z2538 u115 115),Z3906⟩,⟨(R u80 (R u75 Z755 75) 80),(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2852 119) 127),Z3997⟩,⟨Z1023,(R u34 Z1910 34),Z3335,Z4080⟩⟩,⟨⟨Z320,Z1260,(R u107 Z2258 107),Z3759⟩,⟨Z624,(R (R Z1496 u95 95) u125 125),Z2647,Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z2948,Z4020⟩,⟨Z1071,(R (R Z1979 u47 47) u55 55),Z3462,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4111,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R u119 Z1996 119),Z3488⟩,⟨Z332,Z1273,(R (R Z2299 u47 47) u61 61),Z3784⟩,⟨Z631,Z1501,(R u124 Z2691 124),Z3939⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1770 u43 43),Z2965,Z4027⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z2053,Z3560⟩,⟨(R u1 Z424 1),(R u82 Z1319 82),Z2339,Z3827⟩,⟨Z658,Z1530,Z2755,Z3961⟩,⟨Z917,(R u98 Z1839 98),(R u124 Z3111 124),Z4046⟩⟩,⟨⟨(R u65 Z221 65),Z1192,(R u107 Z2106 107),Z3620⟩,⟨(R u75 Z541 75),Z1400,(R Z2379 u112 112),Z3878⟩,⟨Z707,Z1552,Z2794,Z3980⟩,⟨(R u82 Z997 82),Z1887,(R (R Z3224 u125 125) u128 128),Z4066⟩⟩,⟨⟨Z287,Z1224,(R u107 (R u75 Z2200 75) 107),Z3703⟩,⟨(R (R Z587 u11 11) u16 16),Z1441,(R u98 (R u82 Z2577 82) 98),Z3915⟩,⟨(R u80 Z811 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2883 u55 55) u64 64),Z4007⟩,⟨Z1044,(R u98 Z1932 98),Z3380,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4127 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1087 18),(R u48 Z2013 48),Z3496⟩,⟨Z341,Z1282,Z2309,Z3800⟩,⟨Z637,Z1506,Z2719,Z3944⟩,⟨(R u18 Z894 18),(R Z1795 u115 115),(R u124 Z2994 124),Z4031⟩⟩,⟨⟨⟨Z146,(R Z4155 u115 115),Z146,Z146⟩,(R (R Z1154 u31 31) u55 55),(R Z2061 u112 112),Z3591⟩,⟨(R u75 (R u65 Z443 65) 75),(R u82 Z1332 82),(R u48 Z2345 48),Z3832⟩,⟨Z664,Z1535,Z2767,Z3965⟩,⟨Z938,Z1852,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4051⟩⟩,⟨⟨(R u65 Z231 65),Z1200,(R u34 Z2125 34),Z3639⟩,⟨(R u107 (R u75 Z547 75) 107),(R u124 Z1424 124),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3897⟩,⟨Z724,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2802,Z3985⟩,⟨(R u82 Z1007 82),Z1898,Z3317,Z4072⟩⟩,⟨⟨Z308,Z1231,Z2223,Z3735⟩,⟨(R u80 (R u75 Z598 75) 80),(R (R Z1470 u31 31) u61 61),(R u59 Z2596 59),Z3921⟩,⟨(R u80 Z820 80),(R u98 Z1731 98),Z2898,Z4011⟩,⟨Z1052,(R u98 Z1942 98),Z3434,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),Z2021,Z3521⟩,⟨Z353,(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3808⟩,⟨Z648,Z1513,(R (R Z2726 u55 55) u61 61),Z3948⟩,⟨(R u82 Z903 82),(R u34 Z1811 34),(R u124 Z3003 124),Z4036⟩⟩,⟨⟨⟨Z185,Z4161,Z185,Z185⟩,(R u119 Z1168 119),Z2071,Z3604⟩,⟨(R u65 Z450 65),(R u59 Z1350 59),Z2363,Z3857⟩,⟨Z668,Z1540,Z2778,Z3969⟩,⟨Z960,Z1867,Z3177,Z4057⟩⟩,⟨⟨(R u65 Z238 65),Z1212,(R u34 Z2132 34),Z3661⟩,⟨(R u107 (R u75 Z554 75) 107),(R u124 Z1430 124),Z2488,Z3902⟩,⟨(R (R (R (R Z749 u11 11) u16 16) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),(R u127 (R u119 Z2841 119) 127),Z3991⟩,⟨(R u82 Z1011 82),Z1903,Z3327,Z4076⟩⟩,⟨⟨Z315,Z1242,(R u124 (R u107 Z2252 107) 124),Z3745⟩,⟨Z620,Z1479,(R u59 Z2609 59),Z3927⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1737 98),(R u59 Z2926 59),Z4017⟩,⟨Z1063,(R u98 Z1949 98),Z3456,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4145,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),(R u48 Z2031 48),Z3540⟩,⟨(R Z378 u16 16),(R u18 Z1303 18),(R u48 Z2330 48),Z3816⟩,⟨Z653,Z1525,(R u119 Z2738 119),Z3956⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R u63 (R u59 Z3029 59) 63),Z4042⟩⟩,⟨⟨(R u1 Z205 1),Z1187,(R u107 Z2093 107),Z3616⟩,⟨Z463,(R u75 Z1375 75),Z2375,Z3873⟩,⟨(R Z695 u16 16),Z1546,Z2787,(R Z3975 u115 115)⟩,⟨(R u18 Z972 18),Z1877,(R (R Z3201 u61 61) u64 64),Z4061⟩⟩,⟨⟨Z275,Z1216,(R u98 Z2151 98),Z3684⟩,⟨(R u107 (R u75 Z558 75) 107),Z1437,(R u34 (R u18 Z2551 18) 34),Z3908⟩,⟨(R u80 Z804 80),(R u34 (R u1 Z1668 1) 34),(R u119 (R Z2855 u115 115) 119),Z3998⟩,⟨Z1027,(R u34 Z1916 34),Z3337,Z4083⟩⟩,⟨⟨Z328,Z1262,(R u124 (R u107 Z2259 107) 124),Z3761⟩,⟨Z625,(R (R Z1497 u95 95) u125 125),Z2653,(R Z3934 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R Z1745 u66 66) 98),(R (R Z2959 u123 123) u125 125),Z4021⟩,⟨Z1072,(R (R Z1982 u47 47) u55 55),Z3463,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4113,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),(R u119 Z2003 119),Z3491⟩,⟨Z333,Z1274,(R (R Z2300 u47 47) u61 61),Z3793⟩,⟨Z632,Z1502,(R u124 Z2693 124),Z3940⟩,⟨(R u18 Z886 18),(R u107 Z1777 107),Z2972,(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4152,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1132,Z2056,Z3561⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),(R u48 Z2341 48),Z3829⟩,⟨Z659,Z1532,Z2756,Z3962⟩,⟨Z924,(R u98 Z1840 98),(R u124 Z3112 124),Z4047⟩⟩,⟨⟨(R u65 Z225 65),Z1196,Z2109,Z3632⟩,⟨(R u107 (R u75 Z542 75) 107),Z1406,(R Z2381 u112 112),Z3879⟩,⟨(R u80 Z711 80),Z1606,Z2795,Z3982⟩,⟨(R u82 Z998 82),Z1888,(R (R Z3225 u125 125) u128 128),Z4067⟩⟩,⟨⟨(R Z294 u66 66),Z1225,(R u107 (R u75 Z2205 75) 107),Z3706⟩,⟨(R (R Z588 u11 11) u16 16),Z1447,(R u98 (R u82 Z2583 82) 98),Z3917⟩,⟨(R u80 Z814 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2884 u55 55) u64 64),Z4008⟩,⟨Z1046,(R u98 Z1936 98),Z3395,(R Z4092 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1088 18),(R u48 Z2016 48),Z3498⟩,⟨Z342,Z1285,Z2311,Z3801⟩,⟨Z638,Z1507,(R (R Z2721 u55 55) u61 61),Z3945⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R u124 Z2995 124),Z4033⟩⟩,⟨⟨⟨Z159,(R Z4157 u115 115),Z159,Z159⟩,(R (R Z1155 u31 31) u55 55),(R Z2062 u112 112),Z3595⟩,⟨(R u75 (R u65 Z446 65) 75),(R u82 Z1334 82),Z2354,Z3848⟩,⟨Z665,Z1536,Z2768,Z3966⟩,⟨Z941,Z1854,(R (R u124 (R Z3120 u123 123) 124) u128 128),Z4052⟩⟩,⟨⟨(R u65 Z232 65),Z1202,(R u34 Z2126 34),Z3641⟩,⟨(R u107 (R u75 Z548 75) 107),Z1425,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3899⟩,⟨(R (R (R Z746 u11 11) u16 16) u47 47),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2805,Z3986⟩,⟨(R u82 Z1008 82),Z1899,Z3318,(R Z4073 u115 115)⟩⟩,⟨⟨Z309,Z1232,(R u48 Z2236 48),Z3738⟩,⟨(R u75 Z600 75),(R (R Z1471 u31 31) u61 61),(R u59 Z2602 59),Z3923⟩,⟨(R (R u80 Z825 80) u112 112),(R u98 Z1732 98),(R Z2911 u128 128),Z4012⟩,⟨Z1057,(R u98 Z1943 98),Z3439,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4141 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1107 82),(R u48 Z2025 48),Z3524⟩,⟨Z357,(R u18 Z1297 18),(R Z2327 u125 125),Z3809⟩,⟨Z650,Z1515,(R u119 Z2727 119),Z3949⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),(R u124 Z3004 124),Z4037⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4162,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1176 u95 95),Z2083,Z3613⟩,⟨(R u65 Z452 65),(R (R Z1362 u11 11) u31 31),Z2364,Z3861⟩,⟨Z671,Z1541,Z2779,Z3971⟩,⟨(R Z966 u115 115),Z1872,(R (R Z3198 u61 61) u64 64),Z4058⟩⟩,⟨⟨(R u65 Z239 65),Z1213,(R u34 Z2135 34),Z3668⟩,⟨(R u75 Z555 75),Z1432,Z2499,Z3903⟩,⟨(R u80 (R u75 Z751 75) 80),Z1659,(R u127 (R u119 Z2846 119) 127),Z3992⟩,⟨(R u82 Z1012 82),Z1904,Z3328,Z4078⟩⟩,⟨⟨Z317,Z1254,(R u107 Z2253 107),Z3756⟩,⟨Z621,Z1490,(R u59 Z2614 59),Z3928⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z2946,Z4018⟩,⟨Z1064,Z1955,Z3458,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4146,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),Z2041,Z3542⟩,⟨Z402,(R u18 Z1305 18),(R u48 Z2331 48),Z3817⟩,⟨Z654,Z1527,(R u119 Z2739 119),Z3957⟩,⟨(R u82 Z912 82),(R u98 Z1829 98),(R u63 (R u59 Z3031 59) 63),Z4043⟩⟩,⟨⟨(R u1 Z206 1),Z1189,Z2096,Z3617⟩,⟨Z471,(R u75 Z1381 75),(R Z2376 u112 112),Z3874⟩,⟨(R Z697 u16 16),Z1547,Z2788,Z3976⟩,⟨(R u18 Z974 18),Z1880,Z3220,Z4062⟩⟩,⟨⟨Z276,Z1218,(R u98 Z2154 98),Z3686⟩,⟨(R u75 Z559 75),(R u124 Z1438 124),(R u34 (R u18 Z2557 18) 34),(R Z3912 u115 115)⟩,⟨(R u80 Z805 80),(R u34 (R u1 Z1669 1) 34),Z2859,Z4003⟩,⟨Z1032,(R u34 Z1917 34),Z3339,Z4084⟩⟩,⟨⟨Z329,Z1265,Z2276,Z3762⟩,⟨Z626,(R Z1498 u125 125),Z2654,Z3935⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,(R (R Z2960 u123 123) u125 125),Z4022⟩,⟨Z1074,(R (R Z1983 u47 47) u55 55),Z3464,(R Z4108 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
